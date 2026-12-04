module

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent

/-! # The Bateman–Horn Conjecture and Prime-Power Sums

Formalization (under standard Lean axioms) of the univariate and homogeneous multivariate
Bateman–Horn conjectures, `PaperLib.Real.invPosLog`, Abel-summation prime-power sums from
`TauCeti`'s prime number theorem, unconditional linear base cases, and explicit witnesses.

## Main definitions & results
- `PaperLib.Real.invPosLog`, `PaperLib.tendsto_integral_Icc_rpow_invPosLog_self`,
  `PaperLib.tendsto_integral_Icc_rpow_invPosLog`, `PaperLib.tendsto_sum_prime_rpow_div`,
  `PaperLib.tendsto_sum_prime_modEq_rpow_div`, `PaperLib.sum_prime_weighted_isEquivalent`,
  `PaperLib.sum_prime_modEq_weighted_isEquivalent`.
- `PaperLib.Polynomial.{batemanHornLocalFactor, batemanHornSingularSeries, primeValCount,
  batemanHornIntegral, SatisfiesBatemanHorn, BatemanHornConjecture}`,
  `PaperLib.Polynomial.batemanHornIntegral_isEquivalent_div_log`,
  `PaperLib.Polynomial.satisfiesBatemanHorn_X`,
  `PaperLib.Polynomial.not_satisfiesBatemanHorn_two_mul_X`,
  `PaperLib.Polynomial.BatemanHornConjecture.hasInfinitelyManyPrimeValues_of_singularSeries_pos`.
- `PaperLib.Set.coneDilate`, `PaperLib.Set.coneDilate_Icc_real`.
- `PaperLib.MvPolynomial.{HasNoFixedPrimeDivisor, batemanHornLocalFactor,
  batemanHornSingularSeries, primeValCount, primeIdealValCount, batemanHornIntegral,
  batemanHornAbsIntegral, SatisfiesHomogeneousBatemanHorn, HomogeneousBatemanHornConjecture}`,
  `PaperLib.MvPolynomial.satisfiesHomogeneousBatemanHorn_X_zero`,
  `PaperLib.MvPolynomial.not_satisfiesHomogeneousBatemanHorn_two_mul_X_zero`.

## References
- P. T. Bateman & R. A. Horn (1962), Math. Comp. 16, `doi:10.1090/s0025-5718-1962-0148632-7`.
- G. H. Hardy & J. E. Littlewood (1923), Acta Math. 44, `doi:10.1007/bf02403921`.
- A. Schinzel & W. Sierpiński (1958), Acta Arith. 4, `doi:10.4064/aa-4-3-185-208`.
- H. L. Montgomery & R. C. Vaughan (2007), Mult. Number Theory I, `doi:10.1017/cbo9780511618314`. -/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology

namespace PaperLib

private lemma two_le_log_of_exp_le {x : ℝ} (hx : Real.exp 2 ≤ x) : 2 ≤ Real.log x :=
  (Real.log_exp 2).symm ▸ Real.log_le_log (Real.exp_pos 2) hx

private lemma abs_sub_mul_le_of_div_le {x y m ε : ℝ} (hm : 0 < m) (h : |x / m - y| ≤ ε) :
    |x - y * m| ≤ ε * m := by
  have h1 := mul_le_mul_of_nonneg_right h (abs_nonneg m)
  rwa [← abs_mul, sub_mul, div_mul_cancel₀ _ hm.ne', abs_of_pos hm] at h1

private lemma eventually_div_atTop_lt {f : ℝ → ℝ} (hf : Tendsto f atTop atTop)
    (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in atTop, c / f x < ε :=
  (tendsto_const_nhds.div_atTop hf).eventually_lt_const hε

private lemma setIntegral_Icc_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Set.Icc a c)) :
    (∫ x in Set.Icc a c, f x) = (∫ x in Set.Icc a b, f x) + ∫ x in Set.Icc b c, f x := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hf.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hbc)))
      (hf.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hab))),
    Set.Ioc_union_Ioc_eq_Ioc hab hbc]

/-! ### 1. Positive-Value Truncated Reciprocal Logarithm -/

namespace Real
/-- Positive-value truncated reciprocal logarithm `max 2 (log y)⁻¹` on `y > 0`, else `0`. -/
@[expose] noncomputable def invPosLog (y : ℝ) : ℝ :=
  if 0 < y then (max 2 (_root_.Real.log y))⁻¹ else 0
lemma invPosLog_def (y : ℝ) :
    invPosLog y = if 0 < y then (max 2 (_root_.Real.log y))⁻¹ else 0 := rfl
@[simp] theorem invPosLog_of_nonpos {y : ℝ} (hy : y ≤ 0) : invPosLog y = 0 := by
  simp [invPosLog, not_lt.mpr hy]
@[simp] theorem invPosLog_of_pos {y : ℝ} (hy : 0 < y) :
    invPosLog y = (max 2 (_root_.Real.log y))⁻¹ := by simp [invPosLog, hy]
@[simp] theorem invPosLog_nonneg (y : ℝ) : 0 ≤ invPosLog y := by
  by_cases hy : 0 < y
  · rw [invPosLog_of_pos hy]; positivity
  · simp [invPosLog_of_nonpos (not_lt.mp hy)]
@[simp] theorem invPosLog_le_half (y : ℝ) : invPosLog y ≤ 2⁻¹ := by
  by_cases hy : 0 < y
  · rw [invPosLog_of_pos hy]; exact inv_anti₀ (by norm_num) (le_max_left 2 _)
  · rw [invPosLog_of_nonpos (not_lt.mp hy)]; norm_num
@[simp] theorem invPosLog_eq_inv_log_of_le {y : ℝ} (hy : _root_.Real.exp 2 ≤ y) :
    invPosLog y = (_root_.Real.log y)⁻¹ := by
  rw [invPosLog_of_pos (lt_of_lt_of_le (_root_.Real.exp_pos 2) hy),
    max_eq_right (two_le_log_of_exp_le hy)]
@[simp, fun_prop] theorem measurable_invPosLog : Measurable invPosLog :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.max _root_.Real.measurable_log).inv measurable_const
@[simp, fun_prop] theorem aestronglyMeasurable_invPosLog {μ : Measure ℝ} :
    AEStronglyMeasurable invPosLog μ := measurable_invPosLog.aestronglyMeasurable

end Real

/-! ### 2. Asymptotic Integral of `r ^ (α - 1) * Real.invPosLog r` -/

private lemma integrableOn_invPosLog_comp {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    IntegrableOn (fun x ↦ Real.invPosLog (f x)) (Set.Icc a b) :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (2 : ℝ)⁻¹)).mono'
    (Real.measurable_invPosLog.comp hf).aestronglyMeasurable (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.invPosLog_nonneg _)]; exact Real.invPosLog_le_half _)

private lemma integrableOn_rpow_invPosLog {α : ℝ} (hα : 0 < α) (X : ℝ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * Real.invPosLog r) (Set.Icc 0 X) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rcases le_or_gt X 0 with hX | hX
  · rw [Set.Ioc_eq_empty_of_le hX]; exact integrableOn_empty
  · refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hX.le).mp
      ((intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < α - 1)).const_mul (2 : ℝ)⁻¹)).mono'
      ((measurable_id.pow_const _).mul Real.measurable_invPosLog).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _) (Real.invPosLog_nonneg r)),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.invPosLog_le_half r) (Real.rpow_nonneg hr.1.le _)

private lemma integral_Ioc_const_mul_rpow {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) (c : ℝ) :
    (∫ r in Set.Ioc a b, r ^ (α - 1) * c) = c * ((b ^ α - a ^ α) / α) := by
  rw [← intervalIntegral.integral_of_le hab]; simp_rw [mul_comm _ c]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel]

private lemma integral_Icc_rpow_invPosLog_le {α a b c : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hab : a ≤ b)
    (hint : IntegrableOn (fun r : ℝ ↦ r ^ (α - 1) * Real.invPosLog r) (Set.Icc 0 b))
    (hc : ∀ r ∈ Set.Ioc a b, Real.invPosLog r ≤ c) :
    (∫ r in Set.Icc a b, r ^ (α - 1) * Real.invPosLog r) ≤ c * ((b ^ α - a ^ α) / α) := by
  rw [integral_Icc_eq_integral_Ioc, ← integral_Ioc_const_mul_rpow hα hab c]
  refine setIntegral_mono_on
    (hint.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left ha)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_const c))
    measurableSet_Ioc fun r hr ↦
      mul_le_mul_of_nonneg_left (hc r hr) (Real.rpow_nonneg (ha.trans hr.1.le) _)

private lemma tendsto_rpow_div_log_atTop {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun X : ℝ ↦ X ^ β / Real.log X) atTop atTop :=
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (isLittleO_log_rpow_atTop hβ).tendsto_div_nhds_zero
    (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
        exact div_pos (Real.log_pos hX) (Real.rpow_pos_of_pos (by linarith) _)))
    |>.inv_tendsto_nhdsGT_zero.congr fun _ ↦ inv_div _ _

private lemma integral_Icc_rpow_invPosLog_sandwich {α X Y : ℝ} (hα : 0 < α) (hX : 1 < X)
    (hYexp : Real.exp 2 ≤ Y) (hYX : Y ≤ X) :
    1 - (Y / X) ^ α ≤ (∫ r in Set.Icc (0 : ℝ) X, r ^ (α - 1) * Real.invPosLog r) /
        (X ^ α / (α * Real.log X)) ∧
      (∫ r in Set.Icc (0 : ℝ) X, r ^ (α - 1) * Real.invPosLog r) /
        (X ^ α / (α * Real.log X)) ≤
        (2 : ℝ)⁻¹ * (Y / X) ^ α * Real.log X + Real.log X / Real.log Y := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hYexp
  have hlogY : 0 < Real.log Y := by linarith [two_le_log_of_exp_le hYexp]
  have hintX := integrableOn_rpow_invPosLog hα X
  have hYb_low : (Real.log X)⁻¹ * ((X ^ α - Y ^ α) / α) ≤
      ∫ r in Set.Icc Y X, r ^ (α - 1) * Real.invPosLog r := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_Ioc_const_mul_rpow hα hYX (Real.log X)⁻¹]
    refine setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioc_of_le hYX).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1)).mul_const _))
      (hintX.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hY0.le)))
      measurableSet_Ioc fun r hr ↦ ?_
    have hr_exp := hYexp.trans hr.1.le
    rw [Real.invPosLog_eq_inv_log_of_le hr_exp]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith [two_le_log_of_exp_le hr_exp])
      (Real.log_le_log (hY0.trans hr.1) hr.2)) (Real.rpow_nonneg (hY0.trans hr.1).le _)
  have hYb_upp := integral_Icc_rpow_invPosLog_le hα hY0.le hYX hintX fun r hr ↦
    Real.invPosLog_eq_inv_log_of_le (hYexp.trans hr.1.le) ▸
      inv_anti₀ hlogY (Real.log_le_log hY0 hr.1.le)
  have h0Y_upp := integral_Icc_rpow_invPosLog_le hα le_rfl hY0.le
    (integrableOn_rpow_invPosLog hα Y) fun r _ ↦ Real.invPosLog_le_half r
  rw [Real.zero_rpow hα.ne', sub_zero] at h0Y_upp
  have hsp := setIntegral_Icc_split hY0.le hYX hintX
  have hden : 0 < X ^ α / (α * Real.log X) :=
    div_pos (Real.rpow_pos_of_pos hX0 α) (mul_pos hα (Real.log_pos hX))
  have hlogX0 : Real.log X ≠ 0 := (Real.log_pos hX).ne'; have hlogY0 : Real.log Y ≠ 0 := hlogY.ne'
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · calc (1 - (Y / X) ^ α) * (X ^ α / (α * Real.log X))
        = (Real.log X)⁻¹ * ((X ^ α - Y ^ α) / α) := by rw [Real.div_rpow hY0.le hX0.le]; field_simp
      _ ≤ _ := hYb_low.trans (hsp ▸ le_add_of_nonneg_left (setIntegral_nonneg measurableSet_Icc
            fun r hr ↦ mul_nonneg (Real.rpow_nonneg hr.1 _) (Real.invPosLog_nonneg r)))
  · calc (∫ r in Set.Icc (0 : ℝ) X, r ^ (α - 1) * Real.invPosLog r)
        ≤ (2 : ℝ)⁻¹ * (Y ^ α / α) + (Real.log Y)⁻¹ * ((X ^ α - Y ^ α) / α) :=
          hsp ▸ add_le_add h0Y_upp hYb_upp
      _ ≤ (2 : ℝ)⁻¹ * (Y ^ α / α) + (Real.log Y)⁻¹ * (X ^ α / α) := by
          gcongr; exact sub_le_self _ (Real.rpow_nonneg hY0.le α)
      _ = ((2 : ℝ)⁻¹ * (Y / X) ^ α * Real.log X + Real.log X / Real.log Y) *
            (X ^ α / (α * Real.log X)) := by rw [Real.div_rpow hY0.le hX0.le]; field_simp

/-- Asymptotic evaluation of `∫ r in Icc 0 X, r ^ (α - 1) * Real.invPosLog r` for `α > 0`. -/
theorem tendsto_integral_Icc_rpow_invPosLog_self {α : ℝ} (hα : 0 < α) :
    Tendsto (fun X : ℝ ↦ (∫ r in Set.Icc (0 : ℝ) X, r ^ (α - 1) * Real.invPosLog r) /
        (X ^ α / (α * Real.log X))) atTop (𝓝 1) := by
  set p : ℝ := 2 / α; have hp : 0 < p := div_pos zero_lt_two hα
  let Y : ℝ → ℝ := fun X ↦ X * (Real.log X) ^ (-p)
  have hY_atTop : Tendsto Y atTop atTop := by
    refine ((tendsto_rpow_atTop hp).comp (tendsto_rpow_div_log_atTop (half_pos hα))).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlog0 : 0 ≤ Real.log X := (Real.log_pos hX).le
    have hp1 : α / 2 * p = 1 := by dsimp [p]; field_simp
    dsimp [Y]; rw [Real.div_rpow (Real.rpow_nonneg (by linarith) _) hlog0,
      ← Real.rpow_mul (by linarith), hp1, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hlog0]
  have hlog_ratio : Tendsto (fun X : ℝ ↦ Real.log (Y X) / Real.log X) atTop (𝓝 1) := by
    have hll := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
    have h1 : Tendsto (fun X : ℝ ↦ 1 - p * (Real.log (Real.log X) / Real.log X)) atTop (𝓝 1) :=
      by simpa using tendsto_const_nhds.sub (hll.const_mul p)
    refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlog0 : 0 < Real.log X := Real.log_pos hX
    dsimp [Y]; rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hlog0 _).ne',
      Real.log_rpow hlog0]; field_simp; ring
  have hYX_pow_eq : ∀ᶠ X : ℝ in atTop, (Y X / X) ^ α = (Real.log X) ^ (-2 : ℝ) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hp_mul : -p * α = -2 := by dsimp [p]; field_simp
    dsimp [Y]; rw [mul_div_cancel_left₀ _ (by linarith), ← Real.rpow_mul (Real.log_pos hX).le,
      hp_mul]
  have hupp : Tendsto (fun X : ℝ ↦
      (2 : ℝ)⁻¹ * (Y X / X) ^ α * Real.log X + Real.log X / Real.log (Y X)) atTop (𝓝 1) := by
    have h2 : Tendsto
        (fun X : ℝ ↦ (2 : ℝ)⁻¹ * (Real.log X)⁻¹ + Real.log X / Real.log (Y X)) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2 : ℝ)⁻¹).add
        ((hlog_ratio.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _)
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hYX_pow_eq] with X hX hpow
    have hlogX : 0 < Real.log X := Real.log_pos hX
    rw [hpow, show (-2 : ℝ) = -1 + -1 by norm_num, Real.rpow_add hlogX, Real.rpow_neg_one,
      mul_assoc, inv_mul_cancel_right₀ hlogX.ne']
  have hlow : Tendsto (fun X : ℝ ↦ 1 - (Y X / X) ^ α) atTop (𝓝 1) := by
    have h3 : Tendsto (fun X : ℝ ↦ (1 : ℝ) - (Real.log X) ^ (-2 : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_rpow_neg_atTop zero_lt_two).comp Real.tendsto_log_atTop)
    exact h3.congr' (hYX_pow_eq.mono fun _ h ↦ by rw [← h])
  have hp_ev :=
    ((tendsto_rpow_neg_atTop hp).comp Real.tendsto_log_atTop).eventually_le_const zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_ <;>
    filter_upwards [(eventually_gt_atTop (1 : ℝ)).and
      ((hY_atTop.eventually_ge_atTop (Real.exp 2)).and hp_ev)] with X ⟨hX, hYexp, hpow1⟩
  · exact (integral_Icc_rpow_invPosLog_sandwich hα hX hYexp
      (by simpa [Y] using mul_le_of_le_one_right (by linarith) hpow1)).1
  · exact (integral_Icc_rpow_invPosLog_sandwich hα hX hYexp
      (by simpa [Y] using mul_le_of_le_one_right (by linarith) hpow1)).2

/-- Power-rescaled asymptotic integral over `[0, T ^ d]` for `α > 0` and `d > 0`. -/
theorem tendsto_integral_Icc_rpow_invPosLog {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    Tendsto (fun T : ℝ ↦ (∫ r in Set.Icc (0 : ℝ) (T ^ d), r ^ (α - 1) * Real.invPosLog r) /
        (T ^ (d * α) / (d * α * Real.log T))) atTop (𝓝 1) := by
  refine ((tendsto_integral_Icc_rpow_invPosLog_self hα).comp (tendsto_rpow_atTop hd)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp only [Function.comp_apply]; rw [← Real.rpow_mul hT.le, Real.log_rpow hT]; ring

private lemma tendsto_integral_Ioc_div_of_sub_le (a : ℝ) {g h M : ℝ → ℝ} {δ : ℝ}
    (hM : Tendsto M atTop atTop) (hg : ∀ X, IntegrableOn g (Set.Ioc a X))
    (hh : ∀ X, IntegrableOn h (Set.Ioc a X)) (hh_nn : ∀ t, a ≤ t → 0 ≤ h t)
    (hh_lim : Tendsto (fun X : ℝ ↦ (∫ t in Set.Ioc a X, h t) / M X) atTop (𝓝 1))
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, |g t - δ * h t| ≤ ε * h t) :
    Tendsto (fun X : ℝ ↦ (∫ t in Set.Ioc a X, g t) / M X) atTop (𝓝 δ) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let ε₁ : ℝ := min (ε / (3 * (|δ| + 2))) 1
  have hε₁_eq : ε₁ = min (ε / (3 * (|δ| + 2))) 1 := rfl
  have hε₁ : 0 < ε₁ := lt_min (by positivity) zero_lt_one; have hε₁_le : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_mul : ε₁ * (3 + |δ|) ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 3 * (|δ| + 2))).mp (hε₁_eq ▸ min_le_left _ _)
    nlinarith [mul_nonneg hε₁.le (abs_nonneg δ)]
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hsub ε₁ hε₁)
  set T : ℝ := max T₀ a; have haT : a ≤ T := le_max_right _ _
  let I : ℝ → (ℝ → ℝ) → ℝ := fun X u ↦ ∫ t in Set.Ioc a X, u t
  let J : ℝ → (ℝ → ℝ) → ℝ := fun X u ↦ ∫ t in Set.Ioc T X, u t
  filter_upwards [eventually_ge_atTop T, hM.eventually_gt_atTop 0,
    eventually_div_atTop_lt hM (I T fun t ↦ |g t - δ * h t|) hε₁,
    Metric.tendsto_nhds.mp hh_lim ε₁ hε₁] with X hTX hMX hKX hBX
  have hsplit : ∀ u, IntegrableOn u (Set.Ioc a X) → I X u = I T u + J X u := fun u hu ↦ by
    dsimp [I, J]; rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hu.mono_set (Set.Ioc_subset_Ioc_right hTX)) (hu.mono_set (Set.Ioc_subset_Ioc_left haT)),
      Set.Ioc_union_Ioc_eq_Ioc haT hTX]
  have hint_diff := (hg X).sub ((hh X).const_mul δ)
  have hsub_eq : I X (fun t ↦ g t - δ * h t) = I X g - δ * I X h := by
    dsimp [I]; rw [integral_sub (hg X) ((hh X).const_mul δ), integral_const_mul]
  have habs_int : |I X (fun t ↦ g t - δ * h t)| ≤ I T (fun t ↦ |g t - δ * h t|) + ε₁ * I X h :=
    calc |I X (fun t ↦ g t - δ * h t)| ≤ I X (fun t ↦ |g t - δ * h t|) :=
          abs_integral_le_integral_abs
      _ = I T (fun t ↦ |g t - δ * h t|) + J X (fun t ↦ |g t - δ * h t|) := hsplit _ hint_diff.abs
      _ ≤ I T (fun t ↦ |g t - δ * h t|) + J X (fun t ↦ ε₁ * h t) :=
          add_le_add le_rfl (setIntegral_mono_on
            (IntegrableOn.mono_set hint_diff.abs (Set.Ioc_subset_Ioc_left haT))
            (IntegrableOn.mono_set ((hh X).const_mul ε₁) (Set.Ioc_subset_Ioc_left haT))
            measurableSet_Ioc fun t ht ↦ hT₀ t ((le_max_left T₀ a).trans ht.1.le))
      _ = I T (fun t ↦ |g t - δ * h t|) + ε₁ * J X h := by dsimp [J]; rw [integral_const_mul]
      _ ≤ I T (fun t ↦ |g t - δ * h t|) + ε₁ * I X h := by
          gcongr; exact (hsplit h (hh X)) ▸ le_add_of_nonneg_left
            (setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hh_nn t ht.1.le)
  have hB_dist : |I X h / M X - 1| < ε₁ := Real.dist_eq _ _ ▸ hBX
  have hterm1 : |I X (fun t ↦ g t - δ * h t)| / M X < ε₁ + ε₁ * (1 + ε₁) :=
    calc |I X (fun t ↦ g t - δ * h t)| / M X
        ≤ (I T (fun t ↦ |g t - δ * h t|) + ε₁ * I X h) / M X :=
          div_le_div_of_nonneg_right habs_int hMX.le
      _ = I T (fun t ↦ |g t - δ * h t|) / M X + ε₁ * (I X h / M X) := by ring
      _ < ε₁ + ε₁ * (1 + ε₁) := add_lt_add hKX (mul_lt_mul_of_pos_left
          (sub_lt_iff_lt_add'.mp (abs_lt.mp hB_dist).2) hε₁)
  rw [Real.dist_eq, show (∫ t in Set.Ioc a X, g t) / M X - δ =
      I X (fun t ↦ g t - δ * h t) / M X + δ * (I X h / M X - 1) by rw [hsub_eq]; dsimp [I]; ring]
  calc |I X (fun t ↦ g t - δ * h t) / M X + δ * (I X h / M X - 1)|
      ≤ |I X (fun t ↦ g t - δ * h t)| / M X + |δ| * |I X h / M X - 1| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_div, abs_of_pos hMX, abs_mul]
    _ < ε₁ + ε₁ * (1 + ε₁) + |δ| * ε₁ :=
        add_lt_add_of_lt_of_le hterm1 (mul_le_mul_of_nonneg_left hB_dist.le (abs_nonneg δ))
    _ ≤ ε := by nlinarith

/-! ### 3. Prime-Power Sum Asymptotics via Abel Summation -/

section PrimePowerSums
open scoped NumberField

private lemma tendsto_rpow_add_one_div_mul_log {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦ X ^ (β + 1) / ((β + 1) * Real.log X)) atTop atTop := by
  have hβ1 : 0 < β + 1 := by linarith
  refine ((tendsto_rpow_div_log_atTop hβ1).const_mul_atTop (inv_pos.mpr hβ1)).congr fun X ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma eventually_rpow_add_one_div_mul_log_ne_zero {β : ℝ} (hβ : 0 ≤ β) :
    ∀ᶠ X : ℝ in atTop, X ^ (β + 1) / ((β + 1) * Real.log X) ≠ 0 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
  exact (div_pos (Real.rpow_pos_of_pos (by linarith) _)
    (mul_pos (by linarith) (Real.log_pos hX))).ne'

private lemma one_div_totient_ne_zero {m : ℕ} (hm : 1 ≤ m) : (1 / (Nat.totient m : ℝ)) ≠ 0 :=
  one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne')

private lemma card_filter_prime_modEq_eq_primeCount (m a : ℕ) (X : ℝ) :
    (((Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m)).card : ℝ) =
      TauCeti.primeCount ℚ
        {p : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm p.asIdeal % m = a % m} X := by
  classical
  have hinj : Function.Injective (Rat.HeightOneSpectrum.natGenerator (R := 𝓞 ℚ)) := fun v w h ↦
    IsDedekindDomain.HeightOneSpectrum.ext <| by
      rw [Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator,
        Rat.HeightOneSpectrum.asIdeal_eq_span_natGenerator, h]
  have himg : ((TauCeti.primesLE ℚ X).filter (fun v ↦
      Ideal.absNorm v.asIdeal % m = a % m)).image Rat.HeightOneSpectrum.natGenerator =
      (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m) := by
    ext p; simp only [Finset.mem_image, Finset.mem_filter, TauCeti.mem_normLE, Finset.mem_Icc]
    refine ⟨fun ⟨v, ⟨hv, hmod⟩, hgen⟩ ↦ ?_, fun ⟨⟨_, hp_le⟩, hp, hmod⟩ ↦ ?_⟩
    · subst hgen; rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv hmod
      exact ⟨⟨(Rat.HeightOneSpectrum.prime_natGenerator v).pos, Nat.le_floor hv⟩,
        Rat.HeightOneSpectrum.prime_natGenerator v, hmod⟩
    · have hX0 : 0 ≤ X := by by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hp_le; omega
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
      exact ⟨v, ⟨hv ▸ (Nat.cast_le.mpr hp_le).trans (Nat.floor_le hX0), hv ▸ hmod⟩,
        (Rat.HeightOneSpectrum.absNorm_asIdeal v).symm ▸ hv⟩
  rw [TauCeti.primeCount_eq_card]; simp only [Set.mem_ofPred_eq]
  rw [← Finset.card_image_of_injective _ hinj, himg]

private lemma sum_Icc_eq_sum_Icc_one {c : ℕ → ℝ} (hc0 : c 0 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, c k = ∑ k ∈ Finset.Icc 1 N, c k := by
  have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by ext k; simp; omega
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, hc0, zero_add, hIoc]

private lemma tendsto_sum_rpow_div_of_tendsto_sum_div_log {c : ℕ → ℝ} (hc0 : c 0 = 0) {δ : ℝ}
    (hc : Tendsto (fun X : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, c k) / (X / Real.log X)) atTop (𝓝 δ))
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, c k * (k : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 δ) := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · simpa using hc
  let C : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k
  let M : ℝ → ℝ := fun X ↦ X ^ (β + 1) / ((β + 1) * Real.log X)
  have hM_atTop : Tendsto M atTop atTop := tendsto_rpow_add_one_div_mul_log hβ
  have hC_int : ∀ X : ℝ, IntegrableOn (fun t : ℝ ↦ t ^ (β - 1) * C t) (Set.Ioc 1 X) := fun X ↦ by
    rcases le_or_gt X 1 with hX | _hX
    · rw [Set.Ioc_eq_empty_of_le hX]; exact integrableOn_empty
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (β - 1)) (Set.Icc 1 X) := fun t ht ↦
        (Real.continuousAt_rpow_const t (β - 1) (Or.inl (by linarith [ht.1]))).continuousWithinAt
      exact ((integrableOn_mul_sum_Icc c (m := 0) zero_le_one hcont.integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self).congr_fun
        (fun t _ ↦ by dsimp [C]; rw [sum_Icc_eq_sum_Icc_one hc0]) measurableSet_Ioc
  have hh_lim :
      Tendsto (fun X : ℝ ↦ (∫ t in Set.Ioc 1 X, t ^ β * Real.invPosLog t) / M X) atTop (𝓝 1) := by
    let I1 : ℝ → ℝ := fun X ↦ ∫ r in Set.Icc (0 : ℝ) X, r ^ ((β + 1) - 1) * Real.invPosLog r
    have hsub : Tendsto (fun X : ℝ ↦ (I1 X - I1 1) / M X) atTop (𝓝 1) := by
      simpa [I1, M, sub_div] using (tendsto_integral_Icc_rpow_invPosLog_self
        (by linarith : 0 < β + 1)).sub ((tendsto_const_nhds (x := I1 1)).div_atTop hM_atTop)
    refine hsub.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    have hsp := setIntegral_Icc_split zero_le_one hX
      (integrableOn_rpow_invPosLog (by linarith : 0 < β + 1) X)
    dsimp [I1]; simp only [add_sub_cancel_right] at hsp ⊢
    rw [← integral_Icc_eq_integral_Ioc, hsp, add_sub_cancel_left]
  have hJ_lim :
      Tendsto (fun X : ℝ ↦ (∫ t in Set.Ioc 1 X, t ^ (β - 1) * C t) / M X) atTop (𝓝 δ) := by
    have hint_base : ∀ X : ℝ,
        IntegrableOn (fun t : ℝ ↦ t ^ β * Real.invPosLog t) (Set.Icc 0 X) := fun X ↦ by
      simpa using integrableOn_rpow_invPosLog (by linarith : 0 < β + 1) X
    refine tendsto_integral_Ioc_div_of_sub_le 1 hM_atTop hC_int
      (fun X ↦ (hint_base X).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left
        zero_le_one)))
      (fun t _ ↦ mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.invPosLog_nonneg t))
      hh_lim fun ε hε ↦ ?_
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hc ε hε)
    filter_upwards [eventually_ge_atTop (max T₀ (Real.exp 2))] with t ht
    have ht_exp : Real.exp 2 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos 2) ht_exp
    have hrpow_eq : t ^ (β - 1) * (t / Real.log t) = t ^ β * Real.invPosLog t := by
      rw [Real.invPosLog_eq_inv_log_of_le ht_exp, ← div_eq_mul_inv, ← mul_div_assoc]
      congr 1; rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
    have hpt := abs_sub_mul_le_of_div_le (div_pos ht0 (by linarith [two_le_log_of_exp_le ht_exp]))
      (Real.dist_eq _ _ ▸ (hT₀ t ((le_max_left _ _).trans ht)).le)
    calc |t ^ (β - 1) * C t - δ * (t ^ β * Real.invPosLog t)|
        = |t ^ (β - 1)| * |C t - δ * (t / Real.log t)| := by
            rw [← hrpow_eq, ← abs_mul]; congr 1; ring
      _ ≤ t ^ (β - 1) * (ε * (t / Real.log t)) := by
            rw [abs_of_nonneg (Real.rpow_nonneg ht0.le _)]; gcongr
      _ = ε * (t ^ β * Real.invPosLog t) := by rw [← hrpow_eq]; ring
  have hcomb : Tendsto (fun X : ℝ ↦ (β + 1) * (C X / (X / Real.log X)) -
      β * ((∫ t in Set.Ioc 1 X, t ^ (β - 1) * C t) / M X)) atTop (𝓝 δ) := by
    simpa [show (β + 1) * δ - β * δ = δ by ring] using
      (hc.const_mul (β + 1)).sub (hJ_lim.const_mul β)
  refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
  have hX0 : 0 < X := by linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ β * t ^ (β - 1)) (Set.Icc 1 X) := fun t ht ↦
    ((Real.continuousAt_rpow_const t (β - 1)
      (Or.inl (by linarith [ht.1]))).const_mul β).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 X
    (fun t ht ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))).differentiableAt)
    (hcont.integrableOn_Icc.congr_fun (fun t ht ↦
      ((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))).deriv).symm)
      measurableSet_Icc)
  have hsum_lhs : (∑ k ∈ Finset.Icc 0 ⌊X⌋₊, (k : ℝ) ^ β * c k) =
      ∑ k ∈ Finset.Icc 1 ⌊X⌋₊, c k * (k : ℝ) ^ β := by
    rw [sum_Icc_eq_sum_Icc_one (by simp [hc0])]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hsum_int :
      (∫ t in Set.Ioc 1 X, deriv (fun u : ℝ ↦ u ^ β) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      β * ∫ t in Set.Ioc 1 X, t ^ (β - 1) * C t := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [(Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0))).deriv,
      sum_Icc_eq_sum_Icc_one hc0]; ring
  rw [hsum_lhs, sum_Icc_eq_sum_Icc_one hc0, hsum_int] at habel
  have hfirst : X ^ β * C X / M X = (β + 1) * (C X / (X / Real.log X)) := by
    dsimp [M]; rw [Real.rpow_add_one hX0.ne']; field_simp
  rw [habel, sub_div, hfirst]; ring

private lemma tendsto_sum_prime_modEq_rpow_div_unnorm {m a : ℕ} (hm : 1 ≤ m)
    (ha : IsUnit (a : ZMod m)) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m), (p : ℝ) ^ β) /
        (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 (1 / (Nat.totient m : ℝ))) := by
  have hne : NeZero m := ⟨by omega⟩
  let c : ℕ → ℝ := fun p ↦ if p.Prime ∧ p % m = a % m then 1 else 0
  have hc_lim : Tendsto (fun X : ℝ ↦ (∑ k ∈ Finset.Icc 1 ⌊X⌋₊, c k) / (X / Real.log X))
      atTop (𝓝 (1 / (Nat.totient m : ℝ))) := by
    refine (NumberField.Chebotarev.tendsto_primeCount_primesCongruent m a ha).congr fun X ↦ ?_
    simp only [c, Finset.sum_boole, card_filter_prime_modEq_eq_primeCount]
  refine (tendsto_sum_rpow_div_of_tendsto_sum_div_log
    (by simp [c, Nat.not_prime_zero]) hc_lim hβ).congr fun X ↦ by simp [c, Finset.sum_filter]

/-- Prime-power sum asymptotic in invertible residue classes `p ≡ a [MOD m]` for `β ≥ 0`. -/
theorem tendsto_sum_prime_modEq_rpow_div {m a : ℕ} (hm : 1 ≤ m)
    (ha : IsUnit (a : ZMod m)) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m), (p : ℝ) ^ β) /
        ((1 / (Nat.totient m : ℝ)) * (X ^ (β + 1) / ((β + 1) * Real.log X)))) atTop (𝓝 1) := by
  have hdiv :=
    (tendsto_sum_prime_modEq_rpow_div_unnorm hm ha hβ).div_const (1 / (Nat.totient m : ℝ))
  rw [div_self (one_div_totient_ne_zero hm)] at hdiv; exact hdiv.congr fun X ↦ by ring

/-- Prime-power sum asymptotic over all primes for real `β ≥ 0`. -/
theorem tendsto_sum_prime_rpow_div {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 1) := by
  simpa [Nat.totient_one, Nat.mod_one] using
    tendsto_sum_prime_modEq_rpow_div (m := 1) (a := 1) le_rfl isUnit_one hβ

private lemma tendsto_sum_prime_filter_weighted_div_rpow
    (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hsum : Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 δ))
    {w : ℕ → ℝ} {c : ℝ} (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | P p}) (𝓝 c)) :
    Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, w p * (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 (c * δ)) := by
  let M : ℝ → ℝ := fun X ↦ X ^ (β + 1) / ((β + 1) * Real.log X)
  have hM_atTop : Tendsto M atTop atTop := tendsto_rpow_add_one_div_mul_log hβ
  have herr : Tendsto (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (w p - c) * (p : ℝ) ^ β) / M X) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let ε₁ : ℝ := ε / (2 * (|δ| + 1))
    have hε₁_eq : ε₁ = ε / (2 * (|δ| + 1)) := rfl; have hε₁ : 0 < ε₁ := by positivity
    have hmem : {p : ℕ | |w p - c| < ε₁} ∈ atTop ⊓ Filter.principal {p : ℕ | P p} :=
      Metric.tendsto_nhds.mp hw ε₁ hε₁
    rw [Filter.mem_inf_principal] at hmem; obtain ⟨N, hN⟩ := eventually_atTop.mp hmem
    set B₀ : ℝ := ∑ p ∈ (Finset.range N).filter P, |w p - c| * (p : ℝ) ^ β
    have hε₁δ : ε₁ * δ < ε / 2 := by
      have hle : ε₁ * (2 * (|δ| + 1)) ≤ ε := by rw [hε₁_eq, div_mul_cancel₀ _ (by positivity)]
      nlinarith [le_abs_self δ]
    filter_upwards [hM_atTop.eventually_gt_atTop 0,
      eventually_div_atTop_lt hM_atTop B₀ (half_pos hε),
      Tendsto.eventually_lt_const hε₁δ (hsum.const_mul ε₁)] with X hMX hBX hSX
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hMX]
    set s := (Finset.Icc 1 ⌊X⌋₊).filter P
    have hhead : (∑ p ∈ s, if p < N then |w p - c| * (p : ℝ) ^ β else 0) ≤ B₀ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      simp only [s, Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_range.mpr hp.2, hp.1.2⟩
    have htri : |∑ p ∈ s, (w p - c) * (p : ℝ) ^ β| ≤ B₀ + ε₁ * ∑ p ∈ s, (p : ℝ) ^ β :=
      calc |∑ p ∈ s, (w p - c) * (p : ℝ) ^ β| ≤ ∑ p ∈ s, |(w p - c) * (p : ℝ) ^ β| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ s, |w p - c| * (p : ℝ) ^ β := Finset.sum_congr rfl fun p _ ↦ by
            rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        _ ≤ (∑ p ∈ s, if p < N then |w p - c| * (p : ℝ) ^ β else 0) +
              ∑ p ∈ s, ε₁ * (p : ℝ) ^ β := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_nn : 0 ≤ (p : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
            by_cases hpN : p < N
            · simp only [hpN, ↓reduceIte]; exact le_add_of_nonneg_right (mul_nonneg hε₁.le hp_nn)
            · simp only [hpN, ↓reduceIte, zero_add]
              exact mul_le_mul_of_nonneg_right
                (hN p (not_lt.mp hpN) (Finset.mem_filter.mp hp).2).le hp_nn
        _ ≤ B₀ + ε₁ * ∑ p ∈ s, (p : ℝ) ^ β := by rw [← Finset.mul_sum]; gcongr
    calc |∑ p ∈ s, (w p - c) * (p : ℝ) ^ β| / M X ≤ (B₀ + ε₁ * ∑ p ∈ s, (p : ℝ) ^ β) / M X :=
          div_le_div_of_nonneg_right htri hMX.le
      _ = B₀ / M X + ε₁ * ((∑ p ∈ s, (p : ℝ) ^ β) / M X) := by ring
      _ < ε / 2 + ε / 2 := add_lt_add hBX hSX
      _ = ε := add_halves ε
  have hcomb : Tendsto (fun X : ℝ ↦
      c * ((∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (p : ℝ) ^ β) / M X) +
        (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (w p - c) * (p : ℝ) ^ β) / M X)
      atTop (𝓝 (c * δ)) := by simpa using (hsum.const_mul c).add herr
  refine hcomb.congr fun X ↦ ?_
  have hsplit : (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, w p * (p : ℝ) ^ β) =
      c * (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (p : ℝ) ^ β) +
        ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (w p - c) * (p : ℝ) ^ β := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsplit]; dsimp [M]; ring

private lemma tendsto_sum_prime_filter_weighted_div
    (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} {β : ℝ} (hβ : 0 ≤ β) (hδ0 : δ ≠ 0)
    (hsum : Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 δ))
    {w : ℕ → ℝ} {c : ℝ} (hc0 : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | P p}) (𝓝 c)) :
    Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, w p * (p : ℝ) ^ β) /
      (c * δ * (X ^ (β + 1) / ((β + 1) * Real.log X)))) atTop (𝓝 1) := by
  have h := (tendsto_sum_prime_filter_weighted_div_rpow P hβ hsum hw).div_const (c * δ)
  rw [div_self (mul_ne_zero hc0 hδ0)] at h; exact h.congr fun X ↦ by ring

private lemma sum_prime_filter_weighted_isEquivalent
    (P : ℕ → Prop) [DecidablePred P] {δ : ℝ} {β : ℝ} (hβ : 0 ≤ β) (hδ0 : δ ≠ 0)
    (hsum : Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 δ))
    {w : ℕ → ℝ} {c : ℝ} (hc0 : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | P p}) (𝓝 c)) :
    (fun X : ℝ ↦ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter P, w p * (p : ℝ) ^ β) ~[atTop]
      (fun X : ℝ ↦ c * δ * (X ^ (β + 1) / ((β + 1) * Real.log X))) :=
  (isEquivalent_iff_tendsto_one ((eventually_rpow_add_one_div_mul_log_ne_zero hβ).mono fun _ h ↦
    mul_ne_zero (mul_ne_zero hc0 hδ0) h)).mpr
    (tendsto_sum_prime_filter_weighted_div P hβ hδ0 hsum hc0 hw)

/-- Weighted prime-power sum asymptotic (unnormalized ratio, allowing `c = 0`). -/
theorem tendsto_sum_prime_weighted_div_rpow {w : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c)) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w p * (p : ℝ) ^ β) /
      (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 c) := by
  simpa using
    tendsto_sum_prime_filter_weighted_div_rpow Nat.Prime hβ (tendsto_sum_prime_rpow_div hβ) hw

/-- Weighted prime-power sum asymptotic when `w p → c ≠ 0` along primes. -/
theorem tendsto_sum_prime_weighted_div {w : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c)) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w p * (p : ℝ) ^ β) /
      (c * (X ^ (β + 1) / ((β + 1) * Real.log X)))) atTop (𝓝 1) := by
  simpa using tendsto_sum_prime_filter_weighted_div
    Nat.Prime hβ one_ne_zero (tendsto_sum_prime_rpow_div hβ) hc hw

/-- Little-o remainder form for weighted prime-power sums (allowing `c = 0`). -/
theorem sum_prime_weighted_sub_isLittleO {w : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c)) {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦ (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w p * (p : ℝ) ^ β) -
      c * (X ^ (β + 1) / ((β + 1) * Real.log X))) =o[atTop]
      (fun X : ℝ ↦ X ^ (β + 1) / ((β + 1) * Real.log X)) :=
  (isLittleO_sub_mul_iff_tendsto_div (eventually_rpow_add_one_div_mul_log_ne_zero hβ)).mpr
    (tendsto_sum_prime_weighted_div_rpow hw hβ)

/-- Zero-limit `o(...)` form for weighted prime-power sums when `w p → 0` along primes. -/
theorem sum_prime_weighted_isLittleO {w : ℕ → ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 0)) {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w p * (p : ℝ) ^ β) =o[atTop]
      (fun X : ℝ ↦ X ^ (β + 1) / ((β + 1) * Real.log X)) := by
  simpa using sum_prime_weighted_sub_isLittleO hw hβ

/-- Asymptotic equivalence `~[atTop]` for weighted prime-power sums when `c ≠ 0`. -/
theorem sum_prime_weighted_isEquivalent {w : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (𝓝 c)) {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, w p * (p : ℝ) ^ β) ~[atTop]
      (fun X : ℝ ↦ c * (X ^ (β + 1) / ((β + 1) * Real.log X))) := by
  simpa using sum_prime_filter_weighted_isEquivalent
    Nat.Prime hβ one_ne_zero (tendsto_sum_prime_rpow_div hβ) hc hw

/-- Weighted prime-power sum asymptotic in invertible residue classes (allowing `c = 0`). -/
theorem tendsto_sum_prime_modEq_weighted_div_rpow {m a : ℕ} (hm : 1 ≤ m)
    (ha : IsUnit (a : ZMod m)) {w : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % m = a % m}) (𝓝 c))
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m), w p * (p : ℝ) ^ β) /
        (X ^ (β + 1) / ((β + 1) * Real.log X))) atTop (𝓝 (c * (1 / (Nat.totient m : ℝ)))) :=
  tendsto_sum_prime_filter_weighted_div_rpow (fun p ↦ p.Prime ∧ p % m = a % m)
    hβ (tendsto_sum_prime_modEq_rpow_div_unnorm hm ha hβ) hw

/-- Weighted prime-power sum asymptotic in invertible residue classes when `c ≠ 0`. -/
theorem tendsto_sum_prime_modEq_weighted_div {m a : ℕ} (hm : 1 ≤ m) (ha : IsUnit (a : ZMod m))
    {w : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % m = a % m}) (𝓝 c))
    {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m), w p * (p : ℝ) ^ β) /
        (c * (1 / (Nat.totient m : ℝ)) * (X ^ (β + 1) / ((β + 1) * Real.log X)))) atTop (𝓝 1) :=
  tendsto_sum_prime_filter_weighted_div (fun p ↦ p.Prime ∧ p % m = a % m)
    hβ (one_div_totient_ne_zero hm) (tendsto_sum_prime_modEq_rpow_div_unnorm hm ha hβ) hc hw

/-- Little-o remainder form for weighted prime-power sums in invertible residue classes. -/
theorem sum_prime_modEq_weighted_sub_isLittleO {m a : ℕ} (hm : 1 ≤ m) (ha : IsUnit (a : ZMod m))
    {w : ℕ → ℝ} {c : ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % m = a % m}) (𝓝 c))
    {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m), w p * (p : ℝ) ^ β) -
        (c * (1 / (Nat.totient m : ℝ))) * (X ^ (β + 1) / ((β + 1) * Real.log X))) =o[atTop]
      (fun X : ℝ ↦ X ^ (β + 1) / ((β + 1) * Real.log X)) :=
  (isLittleO_sub_mul_iff_tendsto_div (eventually_rpow_add_one_div_mul_log_ne_zero hβ)).mpr
    (tendsto_sum_prime_modEq_weighted_div_rpow hm ha hw hβ)

/-- Zero-limit `o(...)` form for weighted prime-power sums in invertible residue classes. -/
theorem sum_prime_modEq_weighted_isLittleO {m a : ℕ} (hm : 1 ≤ m) (ha : IsUnit (a : ZMod m))
    {w : ℕ → ℝ}
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % m = a % m}) (𝓝 0))
    {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m),
      w p * (p : ℝ) ^ β) =o[atTop] (fun X : ℝ ↦ X ^ (β + 1) / ((β + 1) * Real.log X)) := by
  simpa using sum_prime_modEq_weighted_sub_isLittleO hm ha hw hβ

/-- Asymptotic equivalence `~[atTop]` for weighted prime-power sums in residue classes. -/
theorem sum_prime_modEq_weighted_isEquivalent {m a : ℕ} (hm : 1 ≤ m) (ha : IsUnit (a : ZMod m))
    {w : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hw : Tendsto w (atTop ⊓ Filter.principal {p : ℕ | p.Prime ∧ p % m = a % m}) (𝓝 c))
    {β : ℝ} (hβ : 0 ≤ β) :
    (fun X : ℝ ↦ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun p ↦ p.Prime ∧ p % m = a % m),
      w p * (p : ℝ) ^ β) ~[atTop]
      (fun X : ℝ ↦ c * (1 / (Nat.totient m : ℝ)) * (X ^ (β + 1) / ((β + 1) * Real.log X))) :=
  sum_prime_filter_weighted_isEquivalent (fun p ↦ p.Prime ∧ p % m = a % m)
    hβ (one_div_totient_ne_zero hm) (tendsto_sum_prime_modEq_rpow_div_unnorm hm ha hβ) hc hw

end PrimePowerSums

private lemma eulerRatio_nonneg {p k : ℕ} (hp : p.Prime) {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (hcard : Fintype.card α = p ^ k) :
    0 ≤ (1 - (Fintype.card {x // P x} : ℝ) / (p : ℝ) ^ k) / (1 - (p : ℝ)⁻¹) :=
  div_nonneg (sub_nonneg.mpr ((div_le_one (pow_pos (Nat.cast_pos.mpr hp.pos) k)).mpr
    (by exact_mod_cast (Fintype.card_subtype_le _).trans_eq hcard)))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))).le

private lemma eulerRatio_eq_zero_iff {p k : ℕ} (hp : p.Prime) {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (hcard : Fintype.card α = p ^ k) :
    (1 - (Fintype.card {x // P x} : ℝ) / (p : ℝ) ^ k) / (1 - (p : ℝ)⁻¹) = 0 ↔ ∀ x, P x := by
  have hden : (0 : ℝ) < 1 - (p : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))
  have hsub : Fintype.card {x // P x} = Fintype.card α ↔ ∀ x, P x := by
    rw [Fintype.card_subtype]; refine ⟨fun h x ↦ ?_, fun h ↦ by simp [h]⟩
    exact (Finset.mem_filter.mp
      ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge).ge
        (Finset.mem_univ x))).2
  rw [div_eq_zero_iff, or_iff_left hden.ne', sub_eq_zero, eq_comm (a := (1 : ℝ)),
    div_eq_one_iff_eq (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)), ← Nat.cast_pow,
    Nat.cast_inj, ← hcard, hsub]

private lemma eulerRatio_pos_iff {p k : ℕ} (hp : p.Prime) {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (hcard : Fintype.card α = p ^ k) :
    0 < (1 - (Fintype.card {x // P x} : ℝ) / (p : ℝ) ^ k) / (1 - (p : ℝ)⁻¹) ↔ ∃ x, ¬ P x := by
  rw [lt_iff_le_and_ne, and_iff_right (eulerRatio_nonneg hp P hcard), ne_comm, ne_eq,
    eulerRatio_eq_zero_iff hp P hcard, not_forall]

private lemma eulerRatio_eq_one_of_unique {p : ℕ} (hp : p.Prime) {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (x₀ : α) (hx₀ : P x₀) (huniq : ∀ x, P x → x = x₀) :
    (1 - (Fintype.card {x // P x} : ℝ) / (p : ℝ)) / (1 - (p : ℝ)⁻¹) = 1 := by
  have hcard : Fintype.card {x // P x} = 1 :=
    (Fintype.card_congr
      ({ toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨x₀, hx₀⟩
         left_inv := fun x ↦ Subtype.ext (huniq x.1 x.2).symm
         right_inv := fun _ ↦ rfl } : {x // P x} ≃ Unit)).trans Fintype.card_unit
  rw [hcard, Nat.cast_one, one_div]
  exact div_self (sub_pos.mpr (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt))).ne'

private lemma tprod_eq_zero_of_not_forall_prime_pos {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p)
    (h : ¬ ∀ p : ℕ, p.Prime → 0 < f p) : (∏' p : Nat.Primes, f p) = 0 := by
  push Not at h; obtain ⟨p, hp, hle⟩ := h
  exact tprod_of_exists_eq_zero ⟨⟨p, hp⟩, le_antisymm hle (hf p)⟩

private lemma isEquivalent_of_tendsto_div_const {f g h : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto (fun T ↦ f T / h T) atTop (𝓝 c)) (hg : Tendsto (fun T ↦ g T / h T) atTop (𝓝 c))
    (hh : ∀ᶠ T in atTop, 0 < h T) : f ~[atTop] g := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [hh, hg (Ioi_mem_nhds (half_lt_self hc))] with T hT hgT
    exact ((div_pos_iff_of_pos_right hT).mp ((half_pos hc).trans hgT)).ne'
  · have hdiv := hf.div hg hc.ne'; rw [div_self hc.ne'] at hdiv
    refine hdiv.congr' ?_; filter_upwards [hh] with T hT
    dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hT.ne']

/-! ### 4. The Univariate Bateman–Horn Conjecture -/

namespace Polynomial

open _root_.Polynomial

/-- Local Euler factor `(1 - ω_f(p) / p) / (1 - 1 / p)` for `f : ℤ[X]`, else `1`. -/
@[expose] noncomputable def batemanHornLocalFactor (f : ℤ[X]) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    let _ : NeZero p := ⟨hp.ne_zero⟩
    (1 - (Fintype.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).eval r = 0} : ℝ) /
      (p : ℝ)) / (1 - (p : ℝ)⁻¹)
  else 1
lemma batemanHornLocalFactor_def (f : ℤ[X]) (p : ℕ) : batemanHornLocalFactor f p =
    if hp : p.Prime then
      let _ : NeZero p := ⟨hp.ne_zero⟩
      (1 - (Fintype.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).eval r = 0} : ℝ) /
        (p : ℝ)) / (1 - (p : ℝ)⁻¹)
    else 1 := rfl
@[simp] theorem batemanHornLocalFactor_of_not_prime (f : ℤ[X]) {p : ℕ} (hp : ¬ p.Prime) :
    batemanHornLocalFactor f p = 1 := by simp [batemanHornLocalFactor, hp]
/-- Nonnegativity of `PaperLib.Polynomial.batemanHornLocalFactor`. -/
theorem batemanHornLocalFactor_nonneg (f : ℤ[X]) (p : ℕ) : 0 ≤ batemanHornLocalFactor f p := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
    simpa using eulerRatio_nonneg hp _ (by simp [ZMod.card] : Fintype.card (ZMod p) = p ^ 1)
  · simp [hp]
theorem batemanHornLocalFactor_eq_zero_iff (f : ℤ[X]) (p : ℕ) :
    batemanHornLocalFactor f p = 0 ↔ ∃ hp : p.Prime, let _ : NeZero p := ⟨hp.ne_zero⟩
      ∀ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r = 0 := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩
    simp only [batemanHornLocalFactor, hp, ↓reduceDIte, exists_true_left]
    simpa using eulerRatio_eq_zero_iff hp _ (by simp [ZMod.card] : Fintype.card (ZMod p) = p ^ 1)
  · simp [hp]
theorem batemanHornLocalFactor_pos_iff (f : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    0 < batemanHornLocalFactor f p ↔
      ∃ r : ZMod p, (f.map (Int.castRingHom (ZMod p))).eval r ≠ 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
  simpa using eulerRatio_pos_iff hp _ (by simp [ZMod.card] : Fintype.card (ZMod p) = p ^ 1)
/-- Equivalence between having no fixed prime divisor and positivity of every local factor. -/
theorem hasNoFixedPrimeDivisor_iff_forall_localFactor_pos {f : ℤ[X]} :
    HasNoFixedPrimeDivisor f ↔ ∀ p : ℕ, p.Prime → 0 < batemanHornLocalFactor f p :=
  hasNoFixedPrimeDivisor_iff_zmod.trans
    (forall₂_congr fun _ hp ↦ (batemanHornLocalFactor_pos_iff f hp).symm)

/-- Bateman–Horn singular series `∏' p : Nat.Primes, batemanHornLocalFactor f p`. -/
@[expose] noncomputable def batemanHornSingularSeries (f : ℤ[X]) : ℝ :=
  ∏' p : Nat.Primes, batemanHornLocalFactor f p
lemma batemanHornSingularSeries_def (f : ℤ[X]) :
    batemanHornSingularSeries f = ∏' p : Nat.Primes, batemanHornLocalFactor f p := rfl
/-- Nonnegativity of `PaperLib.Polynomial.batemanHornSingularSeries`. -/
theorem batemanHornSingularSeries_nonneg (f : ℤ[X]) : 0 ≤ batemanHornSingularSeries f :=
  tprod_nonneg fun p ↦ batemanHornLocalFactor_nonneg f p
/-- Vanishing of `batemanHornSingularSeries` when `f` has a fixed prime divisor. -/
theorem batemanHornSingularSeries_eq_zero_of_not_hasNoFixedPrimeDivisor
    {f : ℤ[X]} (hf : ¬ HasNoFixedPrimeDivisor f) : batemanHornSingularSeries f = 0 :=
  tprod_eq_zero_of_not_forall_prime_pos (batemanHornLocalFactor_nonneg f)
    (hasNoFixedPrimeDivisor_iff_forall_localFactor_pos.not.mp hf)

/-- Number of positive integers `1 ≤ n ≤ X` where `f(n)` is a positive prime integer. -/
@[expose] noncomputable def primeValCount (f : ℤ[X]) (X : ℝ) : ℕ :=
  Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}
lemma primeValCount_def (f : ℤ[X]) (X : ℝ) : primeValCount f X =
    Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))} := rfl
/-- Finite-sum filter representation of `PaperLib.Polynomial.primeValCount`. -/
theorem primeValCount_eq_card_filter (f : ℤ[X]) (X : ℝ) :
    primeValCount f X = ((Finset.Icc 1 ⌊X⌋₊).filter
      (fun n : ℕ ↦ 0 < f.eval (n : ℤ) ∧ Nat.Prime (f.eval (n : ℤ)).natAbs)).card := by
  rw [primeValCount, ← Set.ncard_coe_finset]; congr 1; ext n
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
  have hp_iff : ∀ z : ℤ, (0 < z ∧ Prime z) ↔ (0 < z ∧ Nat.Prime z.natAbs) := fun z ↦
    ⟨fun ⟨hz, hp⟩ ↦ ⟨hz, Int.prime_iff_natAbs_prime.mp hp⟩, fun ⟨hz, hp⟩ ↦
      ⟨hz, (Int.natAbs_of_nonneg hz.le : ((z.natAbs : ℕ) : ℤ) = z) ▸
        Nat.prime_iff_prime_int.mp hp⟩⟩
  rw [hp_iff]; refine ⟨fun ⟨hn1, hnX, h⟩ ↦ ⟨⟨hn1, Nat.le_floor hnX⟩, h⟩, fun ⟨⟨hn1, hnX⟩, h⟩ ↦ ?_⟩
  have hX0 : 0 ≤ X := by by_contra! hneg; rw [Nat.floor_of_nonpos hneg.le] at hnX; omega
  exact ⟨hn1, (Nat.cast_le.mpr hnX).trans (Nat.floor_le hX0), h⟩

/-- Univariate Bateman–Horn logarithmic integral `∫ x in Icc 0 X, Real.invPosLog (aeval x f)`. -/
@[expose] noncomputable def batemanHornIntegral (f : ℤ[X]) (X : ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) X, Real.invPosLog (aeval x f)
lemma batemanHornIntegral_def (f : ℤ[X]) (X : ℝ) :
    batemanHornIntegral f X = ∫ x in Set.Icc (0 : ℝ) X, Real.invPosLog (aeval x f) := rfl

/-- An integer polynomial `f : ℤ[X]` satisfies the Bateman–Horn asymptotic if
`primeValCount f ~[atTop] (fun X ↦ batemanHornSingularSeries f * batemanHornIntegral f X)`. -/
@[expose] def SatisfiesBatemanHorn (f : ℤ[X]) : Prop :=
  (fun X : ℝ ↦ (primeValCount f X : ℝ)) ~[atTop]
    (fun X : ℝ ↦ batemanHornSingularSeries f * batemanHornIntegral f X)
lemma satisfiesBatemanHorn_def (f : ℤ[X]) : SatisfiesBatemanHorn f =
    ((fun X : ℝ ↦ (primeValCount f X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ batemanHornSingularSeries f * batemanHornIntegral f X)) := rfl
@[simp, grind =] theorem satisfiesBatemanHorn_iff {f : ℤ[X]} : SatisfiesBatemanHorn f ↔
    (fun X : ℝ ↦ (primeValCount f X : ℝ)) ~[atTop]
      (fun X : ℝ ↦ batemanHornSingularSeries f * batemanHornIntegral f X) := Iff.rfl

/-- **Bateman–Horn Conjecture (1962)**: every Bunyakovsky `f ∈ ℤ[X]` satisfies Bateman–Horn. -/
@[expose] def BatemanHornConjecture : Prop :=
  ∀ f : ℤ[X], IsBunyakovsky f → SatisfiesBatemanHorn f
lemma batemanHornConjecture_def :
    BatemanHornConjecture = (∀ f : ℤ[X], IsBunyakovsky f → SatisfiesBatemanHorn f) := rfl
@[grind =] theorem batemanHornConjecture_iff :
    BatemanHornConjecture ↔ ∀ f : ℤ[X], IsBunyakovsky f → SatisfiesBatemanHorn f := Iff.rfl

/-- Asymptotic evaluation `batemanHornIntegral f ~[atTop] fun X ↦ X / (f.natDegree * log X)`. -/
theorem batemanHornIntegral_isEquivalent_div_log {f : ℤ[X]}
    (hdeg : 0 < f.natDegree) (hlc : 0 < f.leadingCoeff) :
    batemanHornIntegral f ~[atTop] fun X : ℝ ↦ X / ((f.natDegree : ℝ) * Real.log X) := by
  set d : ℕ := f.natDegree; set a : ℝ := (f.leadingCoeff : ℝ)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hdeg; have ha_pos : 0 < a := Int.cast_pos.mpr hlc
  let F : ℝ → ℝ := fun x ↦ aeval x f
  let q : ℝ → ℝ := fun x ↦ F x / (a * x ^ d)
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    have h0 : ∀ s : Finset ℕ, (∀ k ∈ s, d - k ≠ 0) →
        Tendsto (fun x : ℝ ↦ ∑ k ∈ s, ((f.coeff k : ℝ) / a) * (x ^ (d - k))⁻¹)
          atTop (𝓝 0) := by
      intro s hs; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          simpa using ((tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (hs k (Finset.mem_insert_self k s)))).const_mul
            ((f.coeff k : ℝ) / a)).add (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    have hq1 : Tendsto (fun x : ℝ ↦ 1 + ∑ k ∈ Finset.range d,
        ((f.coeff k : ℝ) / a) * (x ^ (d - k))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (h0 (Finset.range d) fun k hk ↦ by have := Finset.mem_range.mp hk; omega)
    refine hq1.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hev : F x = a * x ^ d + ∑ k ∈ Finset.range d, (f.coeff k : ℝ) * x ^ k := by
      dsimp [F]; rw [aeval_def, eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [a, d]; rw [← leadingCoeff]; simp
    dsimp [q]; rw [hev, add_div, div_self (mul_ne_zero ha_pos.ne' (pow_ne_zero d hx.ne')),
      Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hxd : x ^ d = x ^ k * x ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_range.mp hk).le]
    rw [hxd]; field_simp
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log (F x) / Real.log x) atTop (𝓝 (d : ℝ)) := by
    have hsum : Tendsto (fun x : ℝ ↦
        Real.log (q x) / Real.log x + Real.log a / Real.log x + (d : ℝ)) atTop (𝓝 (d : ℝ)) := by
      simpa [Function.comp_def] using
        (((Real.continuousAt_log one_ne_zero).tendsto.comp hq_lim).div_atTop
          Real.tendsto_log_atTop |>.add
          (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).add tendsto_const_nhds
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ), hq_lim (Ioi_mem_nhds zero_lt_one)] with x hx hrat
    have hx0 : 0 < x := by linarith
    have hlog_eq : Real.log (F x) = Real.log (q x) + Real.log a + d * Real.log x := by
      calc Real.log (F x) = Real.log (q x * a * x ^ d) := by
            dsimp [q]; rw [mul_assoc, div_mul_cancel₀ _ (mul_pos ha_pos (pow_pos hx0 d)).ne']
        _ = Real.log (q x) + Real.log a + d * Real.log x := by
            rw [Real.log_mul (mul_pos hrat ha_pos).ne' (pow_ne_zero d hx0.ne'),
              Real.log_mul hrat.ne' ha_pos.ne', Real.log_pow]
    rw [hlog_eq, add_div, add_div, mul_div_cancel_right₀ _ (Real.log_pos hx).ne']
  have hinv_ratio : Tendsto (fun x : ℝ ↦ Real.invPosLog (F x) / Real.invPosLog x)
      atTop (𝓝 (d : ℝ)⁻¹) := by
    refine ((hlog_ratio.inv₀ hd_pos.ne').congr fun _ ↦ inv_div _ _).congr' ?_
    have hlog_ge : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log (F x) := by
      refine ((Tendsto.pos_mul_atTop hd_pos hlog_ratio Real.tendsto_log_atTop).eventually_ge_atTop
        2).mp ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h2
      rwa [div_mul_cancel₀ _ (Real.log_pos hx).ne'] at h2
    have hpos_ev : ∀ᶠ x : ℝ in atTop, 0 < F x := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hq_lim (Ioi_mem_nhds zero_lt_one)] with x hx hrat
      exact (div_pos_iff_of_pos_right (mul_pos ha_pos (pow_pos hx d))).mp hrat
    filter_upwards [eventually_ge_atTop (Real.exp 2), hlog_ge, hpos_ev] with x hx hfx hp
    have hfx_exp : Real.exp 2 ≤ F x := by rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr hfx
    rw [Real.invPosLog_eq_inv_log_of_le hfx_exp, Real.invPosLog_eq_inv_log_of_le hx, inv_div_inv]
  have hI_div : Tendsto (fun X : ℝ ↦ batemanHornIntegral f X / (X / Real.log X))
      atTop (𝓝 (d : ℝ)⁻¹) := by
    simp only [batemanHornIntegral, integral_Icc_eq_integral_Ioc]
    refine tendsto_integral_Ioc_div_of_sub_le 0
      (by simpa using tendsto_rpow_div_log_atTop zero_lt_one)
      (fun X ↦ (integrableOn_invPosLog_comp (_root_.Polynomial.continuous_aeval f).measurable 0
        X).mono_set Set.Ioc_subset_Icc_self)
      (fun X ↦ (by simpa using integrableOn_rpow_invPosLog zero_lt_one X :
        IntegrableOn Real.invPosLog (Set.Icc 0 X)).mono_set Set.Ioc_subset_Icc_self)
      (fun x _ ↦ Real.invPosLog_nonneg x)
      (by simpa [integral_Icc_eq_integral_Ioc] using
        tendsto_integral_Icc_rpow_invPosLog_self zero_lt_one)
      fun ε hε ↦ ?_
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hinv_ratio ε hε)
    filter_upwards [eventually_ge_atTop (max X₀ 1)] with x hx
    have hx_pos : 0 < Real.invPosLog x := by
      rw [Real.invPosLog_of_pos (by linarith [(le_max_right X₀ 1).trans hx])]; positivity
    exact abs_sub_mul_le_of_div_le hx_pos
      (Real.dist_eq _ _ ▸ (hX₀ x ((le_max_left X₀ 1).trans hx)).le)
  refine (isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    exact (div_pos (by linarith) (mul_pos hd_pos (Real.log_pos hX))).ne'
  · have hmul := hI_div.const_mul (d : ℝ); rw [mul_inv_cancel₀ hd_pos.ne'] at hmul
    refine hmul.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have hlogX : Real.log X ≠ 0 := (Real.log_pos hX).ne'; dsimp; field_simp

/-- Equivalent asymptotic formulation of `PaperLib.Polynomial.SatisfiesBatemanHorn`. -/
theorem satisfiesBatemanHorn_iff_div_log {f : ℤ[X]}
    (hdeg : 0 < f.natDegree) (hlc : 0 < f.leadingCoeff) :
    SatisfiesBatemanHorn f ↔
      (fun X : ℝ ↦ (primeValCount f X : ℝ)) ~[atTop]
        (fun X : ℝ ↦ batemanHornSingularSeries f * (X / ((f.natDegree : ℝ) * Real.log X))) := by
  have hmul := (IsEquivalent.refl (u := fun _ : ℝ ↦ batemanHornSingularSeries f)).mul
    (batemanHornIntegral_isEquivalent_div_log hdeg hlc)
  exact ⟨fun h ↦ h.trans hmul, fun h ↦ h.trans hmul.symm⟩

/-- Under `BatemanHornConjecture`, positive singular series yields infinitely many primes. -/
theorem BatemanHornConjecture.hasInfinitelyManyPrimeValues_of_singularSeries_pos
    (hBH : BatemanHornConjecture) {f : ℤ[X]} (hf : IsBunyakovsky f)
    (hpos : 0 < batemanHornSingularSeries f) : HasInfinitelyManyPrimeValues f := by
  have heq := (satisfiesBatemanHorn_iff_div_log hf.natDegree_pos hf.leadingCoeff_pos).mp (hBH f hf)
  have hc_pos : 0 < batemanHornSingularSeries f / (f.natDegree : ℝ) :=
    div_pos hpos (Nat.cast_pos.mpr hf.natDegree_pos)
  let R : ℝ → ℝ := fun X ↦ batemanHornSingularSeries f * (X / ((f.natDegree : ℝ) * Real.log X))
  have hrhs_atTop : Tendsto R atTop atTop :=
    ((tendsto_rpow_div_log_atTop zero_lt_one).const_mul_atTop hc_pos).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with X _
          dsimp [R]; rw [Real.rpow_one]; ring)
  have hcnt_atTop : Tendsto (fun X : ℝ ↦ (primeValCount f X : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one
      ((isEquivalent_iff_tendsto_one
        (hrhs_atTop.eventually_gt_atTop 0 |>.mono fun _ h ↦ h.ne')).mp heq)
      hrhs_atTop).congr' ?_
    filter_upwards [hrhs_atTop.eventually_gt_atTop 0] with X hX; exact div_mul_cancel₀ _ hX.ne'
  by_contra hfin; rw [hasInfinitelyManyPrimeValues_iff, Set.not_infinite] at hfin
  let S_all : Set ℕ := {n : ℕ | 1 ≤ n ∧ 0 < f.eval (n : ℤ) ∧ Prime (f.eval (n : ℤ))}
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hcnt_atTop.eventually_gt_atTop (S_all.ncard : ℝ))
  have hle_real : (primeValCount f X : ℝ) ≤ (S_all.ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (fun n hn ↦ ⟨hn.1, hn.2.2.1, hn.2.2.2⟩) hfin)
  linarith [hX X le_rfl]

/-- Local Bateman–Horn factor of `f(X) = X` equals `1` at every natural number `p`. -/
theorem batemanHornLocalFactor_X (p : ℕ) : batemanHornLocalFactor (X : ℤ[X]) p = 1 := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
    exact eulerRatio_eq_one_of_unique hp _ 0 (by simp) fun r hr ↦ by simpa [eq_comm] using hr
  · exact batemanHornLocalFactor_of_not_prime X hp

/-- Bateman–Horn singular series of `f(X) = X` equals `1`. -/
theorem batemanHornSingularSeries_X : batemanHornSingularSeries (X : ℤ[X]) = 1 := by
  simp [batemanHornSingularSeries, batemanHornLocalFactor_X]

/-- Unconditional verification of `SatisfiesBatemanHorn` for `f(X) = X`. -/
theorem satisfiesBatemanHorn_X : SatisfiesBatemanHorn (X : ℤ[X]) := by
  rw [satisfiesBatemanHorn_iff, batemanHornSingularSeries_X]; simp only [one_mul]
  have hcnt :
      Tendsto (fun T : ℝ ↦ (primeValCount (X : ℤ[X]) T : ℝ) / (T / Real.log T)) atTop (𝓝 1) := by
    refine (tendsto_sum_prime_rpow_div (β := 0) le_rfl).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T _; rw [primeValCount_eq_card_filter]
    have hfilt : (Finset.Icc 1 ⌊T⌋₊).filter (fun n : ℕ ↦
        0 < (X : ℤ[X]).eval (n : ℤ) ∧ Nat.Prime ((X : ℤ[X]).eval (n : ℤ)).natAbs) =
        (Finset.Icc 1 ⌊T⌋₊).filter Nat.Prime := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, eval_X, Int.natAbs_natCast]
      exact ⟨fun ⟨hn, _, hp⟩ ↦ ⟨hn, hp⟩, fun ⟨hn, hp⟩ ↦ ⟨hn, by omega, hp⟩⟩
    rw [hfilt]; simp
  refine isEquivalent_of_tendsto_div_const zero_lt_one hcnt
    (by simpa [batemanHornIntegral] using tendsto_integral_Icc_rpow_invPosLog_self zero_lt_one) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact div_pos (by linarith) (Real.log_pos hT)

/-- The fixed-divisor polynomial `X ^ 2 + X + 2` has local factor `0` at `p = 2`. -/
theorem batemanHornLocalFactor_bunyakovskyFixedDivisorPoly_two :
    batemanHornLocalFactor bunyakovskyFixedDivisorPoly 2 = 0 := by
  rw [batemanHornLocalFactor_eq_zero_iff]; refine ⟨Nat.prime_two, fun r ↦ ?_⟩
  have hev : (bunyakovskyFixedDivisorPoly.map (Int.castRingHom (ZMod 2))).eval r =
      ((bunyakovskyFixedDivisorPoly.eval (r.val : ℤ) : ℤ) : ZMod 2) := by
    conv_lhs => rw [← (by simp : ((r.val : ℤ) : ZMod 2) = r)]
    rw [eval_map, eval₂_at_intCast]; rfl
  rw [hev, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact two_dvd_eval_bunyakovskyFixedDivisorPoly (r.val : ℤ)

/-- Because `X ^ 2 + X + 2` vanishes mod `2`, its Bateman–Horn singular series is `0`. -/
theorem batemanHornSingularSeries_bunyakovskyFixedDivisorPoly :
    batemanHornSingularSeries bunyakovskyFixedDivisorPoly = 0 :=
  tprod_of_exists_eq_zero
    ⟨⟨2, Nat.prime_two⟩, batemanHornLocalFactor_bunyakovskyFixedDivisorPoly_two⟩

/-- Negative witness: `2 * X` fails `SatisfiesBatemanHorn` since its `2`-local factor vanishes. -/
theorem not_satisfiesBatemanHorn_two_mul_X : ¬ SatisfiesBatemanHorn (2 * X : ℤ[X]) := by
  let f : ℤ[X] := 2 * X
  have hf2 : batemanHornLocalFactor f 2 = 0 := by
    rw [batemanHornLocalFactor_eq_zero_iff]; refine ⟨Nat.prime_two, fun r ↦ ?_⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    simp [f, h2]
  have hS : batemanHornSingularSeries f = 0 :=
    tprod_of_exists_eq_zero ⟨⟨2, Nat.prime_two⟩, hf2⟩
  intro hsat
  rw [satisfiesBatemanHorn_iff, hS] at hsat
  simp only [zero_mul] at hsat
  have hzero : ∀ᶠ T : ℝ in atTop, (primeValCount f T : ℝ) = 0 := by
    have hbd := hsat.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hbd] with T hT
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, norm_zero, mul_zero,
      norm_le_zero_iff] using hT
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hzero
  set T : ℝ := max T₀ 1
  have hT1 : (1 : ℝ) ≤ T := le_max_right T₀ 1
  have hmem : 1 ∈ (Finset.Icc 1 ⌊T⌋₊).filter
      (fun n : ℕ ↦ 0 < f.eval (n : ℤ) ∧ Nat.Prime (f.eval (n : ℤ)).natAbs) := by
    simp only [Finset.mem_filter, Finset.mem_Icc, le_rfl, true_and, f, eval_mul,
      eval_ofNat, eval_X, Int.natCast_one, mul_one]
    exact ⟨Nat.le_floor (by exact_mod_cast hT1), by decide, by decide⟩
  have hpos : 0 < primeValCount f T := by
    rw [primeValCount_eq_card_filter f T]; exact Finset.card_pos.mpr ⟨1, hmem⟩
  exact hpos.ne' (Nat.cast_eq_zero.mp (hT₀ T (le_max_left T₀ 1)))

end Polynomial

/-! ### 5. The Homogeneous Multivariate Bateman–Horn Conjecture -/

namespace Set

/-- Cone dilation `PaperLib.Set.coneDilate T R = {t • x | 0 ≤ t ≤ T, x ∈ R}` up to scale `T`. -/
@[expose] def coneDilate {E : Type*} [SMul ℝ E] (T : ℝ) (R : _root_.Set E) : _root_.Set E :=
  {v | ∃ t ∈ _root_.Set.Icc (0 : ℝ) T, ∃ x ∈ R, v = t • x}
lemma coneDilate_def {E : Type*} [SMul ℝ E] (T : ℝ) (R : _root_.Set E) :
    coneDilate T R = {v | ∃ t ∈ _root_.Set.Icc (0 : ℝ) T, ∃ x ∈ R, v = t • x} := rfl
@[simp, grind =] theorem mem_coneDilate {E : Type*} [SMul ℝ E] {T : ℝ} {R : _root_.Set E}
    {v : E} : v ∈ coneDilate T R ↔ ∃ t ∈ _root_.Set.Icc (0 : ℝ) T, ∃ x ∈ R, v = t • x := Iff.rfl
@[simp] theorem coneDilate_empty {E : Type*} [SMul ℝ E] (T : ℝ) :
    coneDilate T (∅ : _root_.Set E) = ∅ := by ext v; simp
@[simp] theorem coneDilate_of_neg {E : Type*} [SMul ℝ E] {T : ℝ} (hT : T < 0)
    (R : _root_.Set E) : coneDilate T R = ∅ := by
  ext v
  simp only [mem_coneDilate, _root_.Set.mem_Icc, _root_.Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro t ht0 htT; linarith
/-- Monotonicity of `PaperLib.Set.coneDilate` in the radius and base set. -/
theorem coneDilate_mono {E : Type*} [SMul ℝ E] {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {R₁ R₂ : _root_.Set E} (hR : R₁ ⊆ R₂) : coneDilate T₁ R₁ ⊆ coneDilate T₂ R₂ := by
  rintro v ⟨t, ht, x, hx, rfl⟩; exact ⟨t, _root_.Set.Icc_subset_Icc_right hT ht, x, hR hx, rfl⟩

/-- Explicit interval formula `coneDilate T (Icc a b) = Icc (-T * max (-a) 0) (T * max b 0)`. -/
theorem coneDilate_Icc_real {T : ℝ} (hT : 0 ≤ T) {a b : ℝ} (hab : a ≤ b) :
    coneDilate T (_root_.Set.Icc a b) = _root_.Set.Icc (-T * max (-a) 0) (T * max b 0) := by
  ext v; simp only [mem_coneDilate, _root_.Set.mem_Icc, smul_eq_mul]; constructor
  · rintro ⟨t, ⟨ht0, htT⟩, x, ⟨hax, hxb⟩, rfl⟩
    refine ⟨?_, (mul_le_mul_of_nonneg_left (hxb.trans (le_max_left b 0)) ht0).trans
      (mul_le_mul_of_nonneg_right htT (le_max_right b 0))⟩
    calc -T * max (-a) 0 = -(T * max (-a) 0) := by ring
      _ ≤ -(t * max (-a) 0) := neg_le_neg (mul_le_mul_of_nonneg_right htT (le_max_right (-a) 0))
      _ = t * -max (-a) 0 := by ring
      _ ≤ t * x := mul_le_mul_of_nonneg_left (by linarith [le_max_left (-a) 0]) ht0
  · rintro ⟨hv_low, hv_upp⟩; rcases lt_trichotomy v 0 with hv | rfl | hv
    · have ha_neg : a < 0 := by
        by_contra! ha0; rw [max_eq_right (neg_nonpos.mpr ha0), mul_zero] at hv_low; linarith
      rw [max_eq_left (by linarith)] at hv_low
      exact ⟨v / a, ⟨div_nonneg_of_nonpos hv.le ha_neg.le,
        (div_le_iff_of_neg ha_neg).mpr (by linarith)⟩, a, ⟨le_rfl, hab⟩,
        (div_mul_cancel₀ v ha_neg.ne).symm⟩
    · exact ⟨0, ⟨le_rfl, hT⟩, a, ⟨le_rfl, hab⟩, (zero_mul a).symm⟩
    · have hb_pos : 0 < b := by
        by_contra! hb0; rw [max_eq_right hb0, mul_zero] at hv_upp; linarith
      rw [max_eq_left hb_pos.le] at hv_upp
      exact ⟨v / b, ⟨div_nonneg hv.le hb_pos.le, (div_le_iff₀ hb_pos).mpr hv_upp⟩,
        b, ⟨hab, le_rfl⟩, (div_mul_cancel₀ v hb_pos.ne').symm⟩

end Set

namespace MvPolynomial

/-- `F` has *no fixed prime divisor* if `F` does not vanish mod any prime `p`. -/
@[expose] def HasNoFixedPrimeDivisor {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ x : Fin n → ZMod p, MvPolynomial.aeval x F ≠ 0
lemma hasNoFixedPrimeDivisor_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    HasNoFixedPrimeDivisor F =
      (∀ p : ℕ, p.Prime → ∃ x : Fin n → ZMod p, MvPolynomial.aeval x F ≠ 0) := rfl
@[grind =] theorem hasNoFixedPrimeDivisor_iff {n : ℕ} {F : MvPolynomial (Fin n) ℤ} :
    HasNoFixedPrimeDivisor F ↔
      ∀ p : ℕ, p.Prime → ∃ x : Fin n → ZMod p, MvPolynomial.aeval x F ≠ 0 := Iff.rfl

private lemma aeval_intCast_zmod {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (p : ℕ) (v : Fin n → ℤ) :
    MvPolynomial.aeval (fun i ↦ (v i : ZMod p)) F = ((MvPolynomial.eval v F : ℤ) : ZMod p) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- Characterization of `HasNoFixedPrimeDivisor` via integer non-divisibility witnesses. -/
theorem hasNoFixedPrimeDivisor_iff_forall_prime_int {n : ℕ} {F : MvPolynomial (Fin n) ℤ} :
    HasNoFixedPrimeDivisor F ↔
      ∀ p : ℕ, p.Prime → ∃ v : Fin n → ℤ, ¬ ((p : ℤ) ∣ MvPolynomial.eval v F) := by
  refine forall₂_congr fun p hp ↦ ?_; have hne : NeZero p := ⟨hp.ne_zero⟩; constructor
  · rintro ⟨x, hx⟩; refine ⟨fun i ↦ ((x i).val : ℤ), ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← aeval_intCast_zmod]; simpa using hx
  · rintro ⟨v, hv⟩; refine ⟨fun i ↦ (v i : ZMod p), ?_⟩
    rwa [aeval_intCast_zmod, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Local Euler factor `(1 - ω_F(p) / p ^ n) / (1 - 1 / p)` for `F : MvPolynomial (Fin n) ℤ`. -/
@[expose] noncomputable def batemanHornLocalFactor {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (p : ℕ) :
    ℝ :=
  if hp : p.Prime then
    let _ : NeZero p := ⟨hp.ne_zero⟩
    (1 - (Fintype.card {x : Fin n → ZMod p // MvPolynomial.aeval x F = 0} : ℝ) / (p : ℝ) ^ n) /
      (1 - (p : ℝ)⁻¹)
  else 1
lemma batemanHornLocalFactor_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (p : ℕ) :
    batemanHornLocalFactor F p = if hp : p.Prime then
      let _ : NeZero p := ⟨hp.ne_zero⟩
      (1 - (Fintype.card {x : Fin n → ZMod p // MvPolynomial.aeval x F = 0} : ℝ) / (p : ℝ) ^ n) /
        (1 - (p : ℝ)⁻¹)
    else 1 := rfl
@[simp] theorem batemanHornLocalFactor_of_not_prime {n : ℕ} (F : MvPolynomial (Fin n) ℤ) {p : ℕ}
    (hp : ¬ p.Prime) : batemanHornLocalFactor F p = 1 := by simp [batemanHornLocalFactor, hp]
/-- Nonnegativity of `PaperLib.MvPolynomial.batemanHornLocalFactor F p` for every `p`. -/
theorem batemanHornLocalFactor_nonneg {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (p : ℕ) :
    0 ≤ batemanHornLocalFactor F p := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
    exact eulerRatio_nonneg hp _ (by simp [ZMod.card] : Fintype.card (Fin n → ZMod p) = p ^ n)
  · simp [hp]
theorem batemanHornLocalFactor_eq_zero_iff {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (p : ℕ) :
    batemanHornLocalFactor F p = 0 ↔ ∃ hp : p.Prime, let _ : NeZero p := ⟨hp.ne_zero⟩
      ∀ x : Fin n → ZMod p, MvPolynomial.aeval x F = 0 := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩
    simp only [batemanHornLocalFactor, hp, ↓reduceDIte, exists_true_left]
    exact eulerRatio_eq_zero_iff hp _ (by simp [ZMod.card] : Fintype.card (Fin n → ZMod p) = p ^ n)
  · simp [hp]
theorem batemanHornLocalFactor_pos_iff {n : ℕ} (F : MvPolynomial (Fin n) ℤ) {p : ℕ} (hp : p.Prime) :
    0 < batemanHornLocalFactor F p ↔ ∃ x : Fin n → ZMod p, MvPolynomial.aeval x F ≠ 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
  exact eulerRatio_pos_iff hp _ (by simp [ZMod.card] : Fintype.card (Fin n → ZMod p) = p ^ n)
/-- Equivalence between having no fixed prime divisor and positivity of every local factor. -/
theorem hasNoFixedPrimeDivisor_iff_forall_localFactor_pos
    {n : ℕ} {F : MvPolynomial (Fin n) ℤ} :
    HasNoFixedPrimeDivisor F ↔ ∀ p : ℕ, p.Prime → 0 < batemanHornLocalFactor F p :=
  hasNoFixedPrimeDivisor_iff.trans
    (forall₂_congr fun _ hp ↦ (batemanHornLocalFactor_pos_iff F hp).symm)

/-- Multivariate Bateman–Horn singular series `∏' p : Nat.Primes, batemanHornLocalFactor F p`. -/
@[expose] noncomputable def batemanHornSingularSeries {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : ℝ :=
  ∏' p : Nat.Primes, batemanHornLocalFactor F p
lemma batemanHornSingularSeries_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    batemanHornSingularSeries F = ∏' p : Nat.Primes, batemanHornLocalFactor F p := rfl
/-- Nonnegativity of `PaperLib.MvPolynomial.batemanHornSingularSeries`. -/
theorem batemanHornSingularSeries_nonneg {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    0 ≤ batemanHornSingularSeries F := tprod_nonneg fun p ↦ batemanHornLocalFactor_nonneg F p
/-- Vanishing of `batemanHornSingularSeries` when `F` has a fixed prime divisor. -/
theorem batemanHornSingularSeries_eq_zero_of_not_hasNoFixedPrimeDivisor {n : ℕ}
    {F : MvPolynomial (Fin n) ℤ} (hF : ¬ HasNoFixedPrimeDivisor F) :
    batemanHornSingularSeries F = 0 :=
  tprod_eq_zero_of_not_forall_prime_pos (batemanHornLocalFactor_nonneg F)
    (hasNoFixedPrimeDivisor_iff_forall_localFactor_pos.not.mp hF)

/-- Number of integer lattice points `v ∈ S` with `F(v) > 0` and `|F(v)|` prime. -/
@[expose] noncomputable def primeValCount {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (S : _root_.Set (Fin n → ℝ)) : ℕ :=
  _root_.Set.ncard {v : Fin n → ℤ |
    (fun i ↦ (v i : ℝ)) ∈ S ∧ 0 < MvPolynomial.eval v F ∧ Nat.Prime (MvPolynomial.eval v F).natAbs}
lemma primeValCount_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (S : _root_.Set (Fin n → ℝ)) :
    primeValCount F S = _root_.Set.ncard {v : Fin n → ℤ | (fun i ↦ (v i : ℝ)) ∈ S ∧
      0 < MvPolynomial.eval v F ∧ Nat.Prime (MvPolynomial.eval v F).natAbs} := rfl

/-- Number of integer lattice points `v ∈ S` for which `F(v)` is prime in `ℤ`. -/
@[expose] noncomputable def primeIdealValCount {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (S : _root_.Set (Fin n → ℝ)) : ℕ :=
  _root_.Set.ncard {v : Fin n → ℤ | (fun i ↦ (v i : ℝ)) ∈ S ∧ Prime (MvPolynomial.eval v F)}
lemma primeIdealValCount_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (S : _root_.Set (Fin n → ℝ)) :
    primeIdealValCount F S =
      _root_.Set.ncard {v : Fin n → ℤ |
        (fun i ↦ (v i : ℝ)) ∈ S ∧ Prime (MvPolynomial.eval v F)} := rfl

/-- Multivariate Bateman–Horn logarithmic integral `∫ x in S, Real.invPosLog (aeval x F)`. -/
@[expose] noncomputable def batemanHornIntegral {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (S : _root_.Set (Fin n → ℝ)) : ℝ :=
  ∫ x in S, Real.invPosLog (MvPolynomial.aeval x F)
lemma batemanHornIntegral_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (S : _root_.Set (Fin n → ℝ)) :
    batemanHornIntegral F S = ∫ x in S, Real.invPosLog (MvPolynomial.aeval x F) := rfl

/-- Sign-symmetric multivariate Bateman–Horn integral `∫ x in S, Real.invPosLog |aeval x F|`. -/
@[expose] noncomputable def batemanHornAbsIntegral {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (S : _root_.Set (Fin n → ℝ)) : ℝ :=
  ∫ x in S, Real.invPosLog |MvPolynomial.aeval x F|
lemma batemanHornAbsIntegral_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (S : _root_.Set (Fin n → ℝ)) :
    batemanHornAbsIntegral F S = ∫ x in S, Real.invPosLog |MvPolynomial.aeval x F| := rfl

/-- Homogeneous Bateman–Horn asymptotic for `F : MvPolynomial (Fin n) ℤ` on `R₀`. -/
@[expose] def SatisfiesHomogeneousBatemanHornOn {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (R₀ : _root_.Set (Fin n → ℝ)) : Prop :=
  (fun T : ℝ ↦ (primeIdealValCount F (Set.coneDilate T R₀) : ℝ)) ~[atTop]
    (fun T : ℝ ↦ batemanHornSingularSeries F * batemanHornAbsIntegral F (Set.coneDilate T R₀))
lemma satisfiesHomogeneousBatemanHornOn_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ)
    (R₀ : _root_.Set (Fin n → ℝ)) : SatisfiesHomogeneousBatemanHornOn F R₀ =
      ((fun T : ℝ ↦ (primeIdealValCount F (Set.coneDilate T R₀) : ℝ)) ~[atTop]
        (fun T : ℝ ↦
          batemanHornSingularSeries F * batemanHornAbsIntegral F (Set.coneDilate T R₀))) := rfl
@[simp, grind =] theorem satisfiesHomogeneousBatemanHornOn_iff {n : ℕ}
    {F : MvPolynomial (Fin n) ℤ} {R₀ : _root_.Set (Fin n → ℝ)} :
    SatisfiesHomogeneousBatemanHornOn F R₀ ↔
      (fun T : ℝ ↦ (primeIdealValCount F (Set.coneDilate T R₀) : ℝ)) ~[atTop]
        (fun T : ℝ ↦
          batemanHornSingularSeries F * batemanHornAbsIntegral F (Set.coneDilate T R₀)) := Iff.rfl

/-- `F` satisfies homogeneous Bateman–Horn on all compact convex `R₀` with nonempty interior. -/
@[expose] def SatisfiesHomogeneousBatemanHorn {n : ℕ} (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ R₀ : _root_.Set (Fin n → ℝ), Convex ℝ R₀ → IsCompact R₀ → (interior R₀).Nonempty →
    SatisfiesHomogeneousBatemanHornOn F R₀
lemma satisfiesHomogeneousBatemanHorn_def {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    SatisfiesHomogeneousBatemanHorn F =
      (∀ R₀ : _root_.Set (Fin n → ℝ), Convex ℝ R₀ → IsCompact R₀ → (interior R₀).Nonempty →
        SatisfiesHomogeneousBatemanHornOn F R₀) := rfl
@[grind =] theorem satisfiesHomogeneousBatemanHorn_iff {n : ℕ}
    {F : MvPolynomial (Fin n) ℤ} : SatisfiesHomogeneousBatemanHorn F ↔
      ∀ R₀ : _root_.Set (Fin n → ℝ), Convex ℝ R₀ → IsCompact R₀ → (interior R₀).Nonempty →
        SatisfiesHomogeneousBatemanHornOn F R₀ := Iff.rfl

/-- **Homogeneous Bateman–Horn Conjecture**: primitive irreducible homogeneous `F` satisfy it. -/
@[expose] def HomogeneousBatemanHornConjecture : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ F : MvPolynomial (Fin n) ℤ,
    F.IsHomogeneous d → Irreducible F → HasNoFixedPrimeDivisor F →
      SatisfiesHomogeneousBatemanHorn F
lemma homogeneousBatemanHornConjecture_def : HomogeneousBatemanHornConjecture =
    (∀ (n d : ℕ), 1 ≤ n → 1 ≤ d → ∀ F : MvPolynomial (Fin n) ℤ,
      F.IsHomogeneous d → Irreducible F → HasNoFixedPrimeDivisor F →
        SatisfiesHomogeneousBatemanHorn F) := rfl
@[grind =] theorem homogeneousBatemanHornConjecture_iff :
    HomogeneousBatemanHornConjecture ↔ ∀ (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous d → Irreducible F →
        HasNoFixedPrimeDivisor F → SatisfiesHomogeneousBatemanHorn F := Iff.rfl

/-- Positive witness that `X₀ : MvPolynomial (Fin 1) ℤ` has no fixed prime divisor. -/
theorem hasNoFixedPrimeDivisor_X_zero :
    HasNoFixedPrimeDivisor (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :=
  fun p hp ↦ ⟨fun _ ↦ 1, by have hfact : Fact p.Prime := ⟨hp⟩; simp⟩
/-- Local Bateman–Horn factor of `X₀ : MvPolynomial (Fin 1) ℤ` equals `1` everywhere. -/
theorem batemanHornLocalFactor_X_zero (p : ℕ) :
    batemanHornLocalFactor (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) p = 1 := by
  by_cases hp : p.Prime
  · let _ : NeZero p := ⟨hp.ne_zero⟩; simp only [batemanHornLocalFactor, hp, ↓reduceDIte]
    simpa using eulerRatio_eq_one_of_unique hp
      (fun x : Fin 1 → ZMod p ↦
        MvPolynomial.aeval x (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = 0)
      0 (by simp) fun x hx ↦ funext fun i ↦ by fin_cases i; simpa [eq_comm] using hx
  · exact batemanHornLocalFactor_of_not_prime _ hp
/-- Bateman–Horn singular series of `X₀ : MvPolynomial (Fin 1) ℤ` equals `1`. -/
theorem batemanHornSingularSeries_X_zero :
    batemanHornSingularSeries (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = 1 := by
  simp [batemanHornSingularSeries, batemanHornLocalFactor_X_zero]
/-- Negative witness: `2 * X₀` has the fixed prime divisor `p = 2`. -/
theorem not_hasNoFixedPrimeDivisor_two_mul_X_zero :
    ¬ HasNoFixedPrimeDivisor (2 * MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) := by
  intro h; obtain ⟨x, hx⟩ := h 2 Nat.prime_two; apply hx
  have h2 : (2 : ZMod 2) = 0 := rfl; rw [map_mul, map_ofNat, h2, zero_mul]
/-- Local Bateman–Horn factor of `2 * X₀` vanishes at `p = 2`. -/
theorem batemanHornLocalFactor_two_mul_X_zero_two :
    batemanHornLocalFactor (2 * MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) 2 = 0 := by
  rw [batemanHornLocalFactor_eq_zero_iff]; refine ⟨Nat.prime_two, fun x ↦ ?_⟩
  have h2 : (2 : ZMod 2) = 0 := rfl; rw [map_mul, map_ofNat, h2, zero_mul]
/-- Vanishing of the Bateman–Horn singular series for `2 * X₀`. -/
theorem batemanHornSingularSeries_two_mul_X_zero :
    batemanHornSingularSeries (2 * MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = 0 :=
  batemanHornSingularSeries_eq_zero_of_not_hasNoFixedPrimeDivisor
    not_hasNoFixedPrimeDivisor_two_mul_X_zero

private lemma tendsto_mul_const_div_log {F : ℝ → ℝ}
    (hF : Tendsto (fun X : ℝ ↦ F X / (X / Real.log X)) atTop (𝓝 1)) {c : ℝ} (hc_pos : 0 < c) :
    Tendsto (fun T : ℝ ↦ F (T * c) / (T / Real.log T)) atTop (𝓝 c) := by
  have hr : Tendsto (fun T : ℝ ↦ Real.log (T * c) / Real.log T) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ 1 + Real.log c / Real.log T) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    refine h1.congr' ?_; filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    rw [Real.log_mul (by linarith) hc_pos.ne', add_div, div_self (Real.log_pos hT).ne']
  have hlog : Tendsto (fun T : ℝ ↦ c * (Real.log T / Real.log (T * c))) atTop (𝓝 c) := by
    simpa using ((hr.inv₀ one_ne_zero).congr fun _ ↦ inv_div _ _).const_mul c
  have hprod : Tendsto (fun T : ℝ ↦
      (F (T * c) / (T * c / Real.log (T * c))) * (c * (Real.log T / Real.log (T * c))))
      atTop (𝓝 c) := by simpa using (hF.comp (tendsto_id.atTop_mul_const hc_pos)).mul hlog
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_gt_atTop c⁻¹] with T hT hTc
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hlogTc : Real.log (T * c) ≠ 0 := (Real.log_pos ((inv_lt_iff_one_lt_mul₀ hc_pos).mp hTc)).ne'
  field_simp

private lemma primeIdealValCount_X_zero_Icc {S : _root_.Set (Fin 1 → ℝ)} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hmem : ∀ x : Fin 1 → ℝ, x ∈ S ↔ x 0 ∈ _root_.Set.Icc (-A) B) :
    primeIdealValCount (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) S =
      ((Finset.Icc 1 ⌊B⌋₊).filter Nat.Prime).card +
        ((Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime).card := by
  classical
  let sPos :=
    ((Finset.Icc 1 ⌊B⌋₊).filter Nat.Prime).image (fun p : ℕ ↦ (fun _ : Fin 1 ↦ (p : ℤ)))
  let sNeg :=
    ((Finset.Icc 1 ⌊A⌋₊).filter Nat.Prime).image (fun p : ℕ ↦ (fun _ : Fin 1 ↦ -(p : ℤ)))
  have hdisj : Disjoint sPos sNeg := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    simp only [sPos, sNeg, Finset.mem_image] at h1 h2
    rcases h1 with ⟨p, hp, rfl⟩; rcases h2 with ⟨q, _, hq⟩
    have hp_pos := (Finset.mem_filter.mp hp).2.pos
    have : (p : ℤ) = -(q : ℤ) := (congr_fun hq 0).symm; omega
  have hset : ((sPos.disjUnion sNeg hdisj : Finset (Fin 1 → ℤ)) : _root_.Set (Fin 1 → ℤ)) =
      {v : Fin 1 → ℤ |
        (fun i ↦ (v i : ℝ)) ∈ S ∧ Prime (MvPolynomial.eval v (MvPolynomial.X 0))} := by
    ext v; simp only [Finset.coe_disjUnion, _root_.Set.mem_union, Finset.mem_coe, sPos, sNeg,
      Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, _root_.Set.mem_ofPred_eq, hmem,
      MvPolynomial.eval_X, _root_.Set.mem_Icc]
    constructor
    · rintro (⟨p, ⟨⟨_, hpB⟩, hp⟩, rfl⟩ | ⟨p, ⟨⟨_, hpA⟩, hp⟩, rfl⟩)
      · have hpB' : (p : ℝ) ≤ B := (Nat.cast_le.mpr hpB).trans (Nat.floor_le hB)
        exact ⟨⟨by simp; linarith, by simpa using hpB'⟩, Nat.prime_iff_prime_int.mp hp⟩
      · have hpA' : (p : ℝ) ≤ A := (Nat.cast_le.mpr hpA).trans (Nat.floor_le hA)
        exact ⟨⟨by simp; linarith, by simp; linarith⟩,
          Int.prime_iff_natAbs_prime.mpr (by simpa using hp)⟩
    · rintro ⟨⟨hv_low, hv_upp⟩, hv_prime⟩
      have hp_abs : (v 0).natAbs.Prime := Int.prime_iff_natAbs_prime.mp hv_prime
      rcases Int.natAbs_eq (v 0) with hpos | hneg
      · have hcast : ((v 0).natAbs : ℝ) = (v 0 : ℝ) := by rw [← Int.cast_natCast, ← hpos]
        exact Or.inl ⟨(v 0).natAbs, ⟨⟨hp_abs.pos, Nat.le_floor (hcast ▸ hv_upp)⟩, hp_abs⟩,
          funext fun i ↦ by fin_cases i; exact hpos.symm⟩
      · have hneg' : ((v 0).natAbs : ℤ) = -(v 0) := by omega
        have hcast : ((v 0).natAbs : ℝ) = -(v 0 : ℝ) := by
          rw [← Int.cast_natCast, hneg', Int.cast_neg]
        exact Or.inr ⟨(v 0).natAbs, ⟨⟨hp_abs.pos, Nat.le_floor (by linarith)⟩, hp_abs⟩,
          funext fun i ↦ by fin_cases i; exact hneg.symm⟩
  rw [primeIdealValCount, ← hset, _root_.Set.ncard_coe_finset, Finset.card_disjUnion,
    Finset.card_image_of_injective _ fun _ _ h ↦ Int.ofNat.inj (congr_fun h 0),
    Finset.card_image_of_injective _ fun _ _ h ↦ Int.ofNat.inj (neg_inj.mp (congr_fun h 0))]

private lemma integral_Icc_neg_pos_abs {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ u in _root_.Set.Icc (-A) B, Real.invPosLog |u|) =
      (∫ u in _root_.Set.Icc 0 B, Real.invPosLog u) +
        ∫ u in _root_.Set.Icc 0 A, Real.invPosLog u := by
  have hneg_int :
      (∫ u in _root_.Set.Icc (-A) 0, Real.invPosLog |u|) =
        ∫ u in _root_.Set.Icc 0 A, Real.invPosLog u := by
    have h1 : (∫ u in (-A)..0, Real.invPosLog |u|) = ∫ u in (-A)..0, Real.invPosLog |-u| :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [abs_neg]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_nonpos.mpr hA), h1,
      intervalIntegral.integral_comp_neg (fun u : ℝ ↦ Real.invPosLog |u|), neg_zero, neg_neg,
      intervalIntegral.integral_of_le hA, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [abs_of_nonneg hu.1]
  have hpos_int :
      (∫ u in _root_.Set.Icc 0 B, Real.invPosLog |u|) =
        ∫ u in _root_.Set.Icc 0 B, Real.invPosLog u :=
    setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [abs_of_nonneg hu.1]
  rw [setIntegral_Icc_split (neg_nonpos.mpr hA) hB
    (integrableOn_invPosLog_comp continuous_abs.measurable (-A) B), hneg_int, hpos_int, add_comm]

/-- Homogeneous Bateman–Horn asymptotic for `X₀` on compact convex `R₀` with nonempty interior. -/
theorem satisfiesHomogeneousBatemanHornOn_X_zero {R₀ : _root_.Set (Fin 1 → ℝ)}
    (hconv : Convex ℝ R₀) (hcomp : IsCompact R₀) (hint : (interior R₀).Nonempty) :
    SatisfiesHomogeneousBatemanHornOn (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ)
      R₀ := by
  let F : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
  let e : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
  let S₀ : _root_.Set ℝ := e '' R₀
  have hS₀_int : (interior S₀).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hint
    exact ⟨e x₀, interior_maximal (_root_.Set.image_mono interior_subset)
      (e.toHomeomorph.isOpenMap _ isOpen_interior) ⟨x₀, hx₀, rfl⟩⟩
  set a : ℝ := sInf S₀; set b : ℝ := sSup S₀
  have hS₀_eq : S₀ = _root_.Set.Icc a b :=
    eq_Icc_csInf_csSup_of_connected_bdd_closed
      ⟨hS₀_int.mono interior_subset, (hconv.linear_image e.toLinearMap).isPreconnected⟩
      (hcomp.image e.continuous).bddBelow (hcomp.image e.continuous).bddAbove
      (hcomp.image e.continuous).isClosed
  have hab : a < b := by
    obtain ⟨y₀, hy₀⟩ := hS₀_eq ▸ hS₀_int; rw [interior_Icc] at hy₀; exact hy₀.1.trans hy₀.2
  set A : ℝ := max (-a) 0; set B : ℝ := max b 0
  have hA : 0 ≤ A := le_max_right _ _; have hB : 0 ≤ B := le_max_right _ _
  have hAB : 0 < B + A := by
    by_cases hb : 0 < b
    · exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le hb (le_max_left b 0)) hA
    · exact add_pos_of_nonneg_of_pos hB (lt_of_lt_of_le (by linarith) (le_max_left (-a) 0))
  have hcone_mem : ∀ T : ℝ, 0 ≤ T → ∀ x : Fin 1 → ℝ,
      x ∈ Set.coneDilate T R₀ ↔ x 0 ∈ _root_.Set.Icc (-T * A) (T * B) := fun T hT x ↦ by
    rw [← Set.coneDilate_Icc_real hT hab.le, ← hS₀_eq]; constructor
    · rintro ⟨t, ht, y, hy, rfl⟩
      exact ⟨t, ht, e y, _root_.Set.mem_image_of_mem e hy, by simp [e]⟩
    · rintro ⟨t, ht, u, hu, hxu⟩; rcases (_root_.Set.mem_image e R₀ u).mp hu with ⟨y, hy, rfl⟩
      exact ⟨t, ht, y, hy, funext fun i ↦ by fin_cases i; exact hxu⟩
  have hprime_lim : ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℝ ↦
      (((Finset.Icc 1 ⌊T * c⌋₊).filter Nat.Prime).card : ℝ) / (T / Real.log T)) atTop (𝓝 c) :=
    fun c hc ↦ hc.eq_or_lt.elim (fun h ↦ h ▸ by simp)
      (tendsto_mul_const_div_log (by simpa using tendsto_sum_prime_rpow_div (β := 0) le_rfl))
  have hint_c : ∀ c : ℝ, 0 ≤ c → Tendsto (fun T : ℝ ↦
      (∫ u in _root_.Set.Icc (0 : ℝ) (T * c), Real.invPosLog u) / (T / Real.log T))
      atTop (𝓝 c) :=
    fun c hc ↦ hc.eq_or_lt.elim (fun h ↦ h ▸ by simp)
      (tendsto_mul_const_div_log
        (by simpa using tendsto_integral_Icc_rpow_invPosLog_self zero_lt_one))
  have hcnt_lim : Tendsto
      (fun T : ℝ ↦ (primeIdealValCount F (Set.coneDilate T R₀) : ℝ) / (T / Real.log T))
      atTop (𝓝 (B + A)) := by
    refine ((hprime_lim B hB).add (hprime_lim A hA)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    rw [← add_div, ← Nat.cast_add, primeIdealValCount_X_zero_Icc (mul_nonneg hT hA)
      (mul_nonneg hT hB) (fun x ↦ by simpa [neg_mul] using hcone_mem T hT x)]
  have hint_lim : Tendsto
      (fun T : ℝ ↦ batemanHornAbsIntegral F (Set.coneDilate T R₀) / (T / Real.log T))
      atTop (𝓝 (B + A)) := by
    refine ((hint_c B hB).add (hint_c A hA)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hpre : Set.coneDilate T R₀ =
        (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' _root_.Set.Icc (-T * A) (T * B) := by
      ext x; exact hcone_mem T hT x
    have hint_emb := (volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding (MeasurableEquiv.funUnique (Fin 1) ℝ))
      (fun u : ℝ ↦ Real.invPosLog |u|) (_root_.Set.Icc (-T * A) (T * B))
    have hint_val : batemanHornAbsIntegral F (Set.coneDilate T R₀) =
        (∫ u in _root_.Set.Icc (0 : ℝ) (T * B), Real.invPosLog u) +
          ∫ u in _root_.Set.Icc (0 : ℝ) (T * A), Real.invPosLog u := by
      rw [batemanHornAbsIntegral, hpre,
        show (fun x : Fin 1 → ℝ ↦ Real.invPosLog |MvPolynomial.aeval x F|) =
          fun x : Fin 1 → ℝ ↦ Real.invPosLog |(MeasurableEquiv.funUnique (Fin 1) ℝ) x| from
          funext fun x ↦ by simp [F]]
      exact hint_emb.trans
        (by simpa [neg_mul] using integral_Icc_neg_pos_abs (mul_nonneg hT hA) (mul_nonneg hT hB))
    rw [hint_val, ← add_div]
  rw [satisfiesHomogeneousBatemanHornOn_iff, batemanHornSingularSeries_X_zero]; simp only [one_mul]
  refine isEquivalent_of_tendsto_div_const hAB hcnt_lim hint_lim ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
  exact div_pos (by linarith) (Real.log_pos hT)

/-- Unconditional verification of `SatisfiesHomogeneousBatemanHorn` for `F(X₀) = X₀`. -/
theorem satisfiesHomogeneousBatemanHorn_X_zero :
    SatisfiesHomogeneousBatemanHorn (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :=
  fun _ hconv hcomp hint ↦ satisfiesHomogeneousBatemanHornOn_X_zero hconv hcomp hint

/-- Negative witness: `2 * X₀` fails `SatisfiesHomogeneousBatemanHornOn` on `closedBall 0 1`. -/
theorem not_satisfiesHomogeneousBatemanHornOn_two_mul_X_zero :
    ¬ SatisfiesHomogeneousBatemanHornOn
      (2 * MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) (Metric.closedBall 0 1) := by
  let F : MvPolynomial (Fin 1) ℤ := 2 * MvPolynomial.X 0
  intro hsat
  rw [satisfiesHomogeneousBatemanHornOn_iff, batemanHornSingularSeries_two_mul_X_zero] at hsat
  simp only [zero_mul] at hsat
  have hzero : ∀ᶠ T : ℝ in atTop,
      (primeIdealValCount F (Set.coneDilate T (Metric.closedBall 0 1)) : ℝ) = 0 := by
    have hbd := hsat.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hbd] with T hT
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, norm_zero, mul_zero,
      norm_le_zero_iff] using hT
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hzero
  set T : ℝ := max T₀ 1; have hT1 : 1 ≤ T := le_max_right T₀ 1
  let S : _root_.Set (Fin 1 → ℤ) := {v : Fin 1 → ℤ |
    (fun i ↦ (v i : ℝ)) ∈ Set.coneDilate T (Metric.closedBall 0 1) ∧ Prime (MvPolynomial.eval v F)}
  have hSfin : S.Finite := by
    refine ((_root_.Set.finite_Icc (-⌈T⌉ : ℤ) ⌈T⌉).preimage
      (fun a _ b _ hab ↦ funext fun i ↦ by fin_cases i; exact hab)).subset ?_
    rintro v ⟨⟨t, ⟨ht0, htT⟩, x, hx, hxv⟩, -⟩
    have hx1 : |x 0| ≤ 1 := (norm_le_pi_norm x 0).trans
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    have hle : |(v 0 : ℝ)| ≤ T := by
      rw [show (v 0 : ℝ) = t * x 0 by simpa using congr_fun hxv 0, abs_mul, abs_of_nonneg ht0]
      exact (mul_le_mul htT hx1 (abs_nonneg _) (by linarith)).trans_eq (mul_one T)
    rw [abs_le] at hle; have hceil := Int.le_ceil T
    have hlow : (-⌈T⌉ : ℤ) ≤ v 0 := Int.cast_le (R := ℝ).mp (by rw [Int.cast_neg]; linarith [hle.1])
    exact ⟨hlow, Int.cast_le (R := ℝ).mp (hle.2.trans hceil)⟩
  have hv_mem : (fun _ : Fin 1 ↦ ((1 : ℤ) : ℝ)) ∈ Set.coneDilate T (Metric.closedBall 0 1) :=
    ⟨1, ⟨zero_le_one, hT1⟩, fun _ ↦ 1, by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; norm_num, by simp⟩
  have hv_prime : Prime (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ)) F) := by
    have hp2 : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
    simpa [F] using hp2
  have hpos : 0 < primeIdealValCount F (Set.coneDilate T (Metric.closedBall 0 1)) := by
    rw [primeIdealValCount_def]; exact Nat.pos_of_ne_zero fun h0 ↦ by
      have hempty := (_root_.Set.ncard_eq_zero hSfin).mp h0
      have hmem : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ S := ⟨hv_mem, hv_prime⟩
      rw [hempty] at hmem; exact hmem
  exact hpos.ne' (Nat.cast_eq_zero.mp (hT₀ T (le_max_left T₀ 1)))

/-- Negative witness: `2 * X₀` fails `SatisfiesHomogeneousBatemanHorn`. -/
theorem not_satisfiesHomogeneousBatemanHorn_two_mul_X_zero :
    ¬ SatisfiesHomogeneousBatemanHorn (2 * MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :=
  fun h ↦ not_satisfiesHomogeneousBatemanHornOn_two_mul_X_zero
    (h (Metric.closedBall 0 1) (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      ⟨0, by rw [interior_closedBall _ one_ne_zero]; exact Metric.mem_ball_self zero_lt_one⟩)

end MvPolynomial
end PaperLib

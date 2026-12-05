/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Weighted Hölder–Young Splitting, Damped Convolution Bounds, and Bootstrap Closure

Reusable analytic estimates for time-weighted evolution inequalities:
1. Truncated time weight `timeWeight t = min 1 t` and time-weighted Hölder–Young splitting.
2. Uniform-in-time supremum and `L^4` bounds for exponentially damped convolutions (`r < 3`).
3. Exponentially damped scalar transport-ODE decay (`z' + g z = h`, `ν_low ≤ g`, `|h| ≤ K m |z|`).
4. Measure-space `L^4 ∩ L^∞ ≤ L^2 ∩ L^∞` interpolation (`∫ ‖g‖^4 ≤ M^2 * ∫ ‖g‖^2`).
5. Connectedness bootstrap closure on `[0, T_star)` and quadratic absorption (`4 a b < 1`).
6. Under standard Lean axioms, non-vacuity witnesses and hypothesis-sharpness counterexamples.
-/

@[expose] public section
noncomputable section
namespace MeasureTheory
open Filter Metric Set Topology
open scoped BigOperators ENNReal

/-! ### Section 1: Time Weight and Time-Weighted Hölder–Young Splitting -/

/-- Truncated time weight `σ(t) = min 1 t` on `ℝ`. -/
def timeWeight (t : ℝ) : ℝ := min 1 t

lemma timeWeight_def (t : ℝ) : timeWeight t = min 1 t := rfl

lemma timeWeight_zero : timeWeight 0 = 0 := by simp [timeWeight]

lemma timeWeight_one : timeWeight 1 = 1 := by simp [timeWeight]

@[simp] lemma timeWeight_of_le_one {t : ℝ} (ht : t ≤ 1) : timeWeight t = t := min_eq_right ht

@[simp] lemma timeWeight_of_one_le {t : ℝ} (ht : 1 ≤ t) : timeWeight t = 1 := min_eq_left ht

lemma timeWeight_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ timeWeight t := le_min zero_le_one ht

lemma timeWeight_pos {t : ℝ} (ht : 0 < t) : 0 < timeWeight t := lt_min zero_lt_one ht

@[simp] lemma timeWeight_le_one (t : ℝ) : timeWeight t ≤ 1 := min_le_left 1 t

@[simp] lemma timeWeight_le_self (t : ℝ) : timeWeight t ≤ t := min_le_right 1 t

lemma measurable_timeWeight : Measurable timeWeight := measurable_const.min measurable_id

/-- Integrability of `(timeWeight τ) ^ (-α)` on `(0, t)` for any `α < 1`. -/
theorem integrableOn_timeWeight_rpow_neg {α : ℝ} (hα : α < 1) (t : ℝ) :
    IntegrableOn (fun τ ↦ (timeWeight τ) ^ (-α)) (Ioo 0 t) volume := by
  rcases le_or_gt t 0 with ht0 | ht0
  · simp [Ioo_eq_empty_of_le ht0]
  have h1 : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (-α)) (Ioo 0 (min 1 t)) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_min zero_le_one ht0.le)).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -α) (by linarith))).congr_set_ae
      Ioo_ae_eq_Ioc).congr_fun (fun _ hτ ↦ by
        rw [timeWeight_of_le_one (hτ.2.le.trans (min_le_left _ _))]) measurableSet_Ioo
  rcases le_or_gt t 1 with ht1 | ht1
  · simpa [min_eq_right ht1] using h1
  · rw [min_eq_left ht1.le] at h1; rw [← Ioo_union_Ico_eq_Ioo zero_lt_one ht1.le]
    exact h1.union ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
      (fun _ hτ ↦ by rw [timeWeight_of_one_le hτ.1, Real.one_rpow]) measurableSet_Ico)

/-- Exact integral of `(timeWeight τ) ^ (-α)` on `(0, t)` when `0 ≤ t ≤ 1` and `α < 1`. -/
theorem setIntegral_timeWeight_rpow_neg_of_le_one {α t : ℝ} (hα : α < 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)) = t ^ (1 - α) / (1 - α) := by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hτ ↦ by
      rw [timeWeight_of_le_one (hτ.2.le.trans ht1)]), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht0, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), sub_zero]; ring_nf

/-- Exact integral of `(timeWeight τ) ^ (-α)` on `(0, t)` when `1 ≤ t` and `α < 1`. -/
theorem setIntegral_timeWeight_rpow_neg_of_one_le {α t : ℝ} (hα : α < 1) (ht1 : 1 ≤ t) :
    (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)) = 1 / (1 - α) + (t - 1) := by
  rw [← Ioo_union_Ico_eq_Ioo zero_lt_one ht1, setIntegral_union (disjoint_left.mpr fun _
      (h1 : _ ∈ Ioo 0 1) (h2 : _ ∈ Ico 1 t) ↦ not_le_of_gt h1.2 h2.1) measurableSet_Ico
      (integrableOn_timeWeight_rpow_neg hα 1)
      ((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
        (fun _ hτ ↦ by rw [timeWeight_of_one_le hτ.1, Real.one_rpow]) measurableSet_Ico),
    setIntegral_timeWeight_rpow_neg_of_le_one hα zero_le_one le_rfl, Real.one_rpow,
    setIntegral_congr_fun measurableSet_Ico (fun _ hτ ↦ by
      rw [timeWeight_of_one_le hτ.1, Real.one_rpow]),
    setIntegral_const, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    smul_eq_mul, mul_one]

/-- Sharp bound on `∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)` for `0 ≤ t`, `0 ≤ α < 1`. -/
theorem setIntegral_timeWeight_rpow_neg_le {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ht : 0 ≤ t) :
    (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)) ≤ max t (t ^ (1 - α)) / (1 - α) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [setIntegral_timeWeight_rpow_neg_of_le_one hα1 ht ht1]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
  · rw [setIntegral_timeWeight_rpow_neg_of_one_le hα1 ht1.le]
    have hpos : 0 < 1 - α := sub_pos.mpr hα1
    exact (show 1 / (1 - α) + (t - 1) ≤ t / (1 - α) by
      rw [le_div_iff₀ hpos, add_mul, one_div_mul_cancel hpos.ne']; nlinarith).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hpos.le)

/-- Linear-in-`t` bound on `∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)` for `1 ≤ t`, `0 ≤ α < 1`. -/
theorem setIntegral_timeWeight_rpow_neg_le_of_one_le {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ht : 1 ≤ t) : (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)) ≤ t / (1 - α) := by
  simpa [max_eq_left ((Real.rpow_le_rpow_of_exponent_le ht (show 1 - α ≤ 1 by linarith)).trans_eq
    (Real.rpow_one t))] using setIntegral_timeWeight_rpow_neg_le hα0 hα1 (zero_le_one.trans ht)

/-- Uniform `max 1 t` bound on `∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)` for `0 ≤ t`, `0 ≤ α < 1`. -/
theorem setIntegral_timeWeight_rpow_neg_le_max_one {α t : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (ht : 0 ≤ t) : (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-α)) ≤ max 1 t / (1 - α) := by
  refine (setIntegral_timeWeight_rpow_neg_le hα0 hα1 ht).trans
    (div_le_div_of_nonneg_right (max_le (le_max_right _ _) ?_) (by linarith))
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (Real.rpow_le_one ht ht1 (by linarith)).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)).trans_eq
      (Real.rpow_one t)).trans (le_max_right _ _)

/-- **Time-weighted Hölder–Young splitting (exact weight integral form, `\label{v.24}`).** -/
theorem setIntegral_le_mul_setIntegral_timeWeight_add_mul {h : ℝ → ℝ} {q s t ε : ℝ}
    (hq : 1 < q) (hsq' : s * (q / (q - 1)) < 1) (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hh_nn : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 t) volume) :
    (∫ τ in Ioo 0 t, h τ) ≤ ε * (∫ τ in Ioo 0 t, (timeWeight τ) ^ (-(s * (q / (q - 1))))) +
      (1 / (q * (ε * (q / (q - 1))) ^ (q - 1))) *
        ∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q := by
  let q' : ℝ := q / (q - 1)
  have hq_pos : 0 < q := zero_lt_one.trans hq; have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq
  have hq'_pos : 0 < q' := div_pos hq_pos hqm1_pos
  have hconj : q'.HolderConjugate q := ((Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl).symm
  let δ : ℝ := (ε * q') ^ (q'⁻¹); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (mul_pos hε hq'_pos) _
  have hδq' : δ ^ q' = ε * q' := by
    rw [← Real.rpow_mul (mul_pos hε hq'_pos).le, inv_mul_cancel₀ hq'_pos.ne', Real.rpow_one]
  have hδq : δ ^ (-q) = ((ε * q') ^ (q - 1))⁻¹ := by
    rw [← Real.rpow_mul (mul_pos hε hq'_pos).le, show q'⁻¹ * -q = -(q - 1) by
      dsimp [q']; field_simp [hq_pos.ne', hqm1_pos.ne'], Real.rpow_neg (mul_pos hε hq'_pos).le]
  let c₂ : ℝ := 1 / (q * (ε * q') ^ (q - 1))
  let rhs : ℝ → ℝ := fun τ ↦
    ε * (timeWeight τ) ^ (-(s * q')) + c₂ * ((timeWeight τ) ^ (s * q) * (h τ) ^ q)
  have h_pt : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), h τ ≤ rhs τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hh_nn] with τ hτ hhτ
    have hw_pos : 0 < timeWeight τ := timeWeight_pos hτ.1
    have hyoung := Real.young_inequality_of_nonneg (show 0 ≤ δ * (timeWeight τ) ^ (-s) by
      positivity) (show 0 ≤ δ⁻¹ * (timeWeight τ) ^ s * h τ by positivity) hconj
    have hlhs : (δ * (timeWeight τ) ^ (-s)) * (δ⁻¹ * (timeWeight τ) ^ s * h τ) = h τ := by
      rw [mul_assoc, mul_left_comm ((timeWeight τ) ^ (-s)), mul_assoc (δ⁻¹), ← mul_assoc δ,
        mul_inv_cancel₀ hδ_pos.ne', one_mul, ← mul_assoc, ← Real.rpow_add hw_pos, add_neg_cancel,
        Real.rpow_zero, one_mul]
    have hterm1 : (δ * (timeWeight τ) ^ (-s)) ^ q' / q' = ε * (timeWeight τ) ^ (-(s * q')) := by
      rw [Real.mul_rpow hδ_pos.le (Real.rpow_nonneg hw_pos.le _), hδq',
        ← Real.rpow_mul hw_pos.le, neg_mul]; field_simp [hq'_pos.ne']
    have hterm2 : (δ⁻¹ * (timeWeight τ) ^ s * h τ) ^ q / q =
        c₂ * ((timeWeight τ) ^ (s * q) * (h τ) ^ q) := by
      rw [Real.mul_rpow (by positivity) hhτ, Real.mul_rpow (inv_nonneg.mpr hδ_pos.le)
        (Real.rpow_nonneg hw_pos.le _), ← Real.rpow_neg_one δ, ← Real.rpow_mul hδ_pos.le,
        neg_one_mul, hδq, ← Real.rpow_mul hw_pos.le]; dsimp [c₂]; ring
    linarith [hyoung, hlhs, hterm1, hterm2]
  have hw_int := integrableOn_timeWeight_rpow_neg hsq' t
  have hrhs_int : IntegrableOn rhs (Ioo 0 t) volume :=
    (hw_int.const_mul ε).add (hh_int.const_mul c₂)
  refine (integral_mono_ae (Integrable.mono' hrhs_int hh_meas (Eventually.mono (hh_nn.and h_pt)
    fun _ ⟨h0, hle⟩ ↦ (Real.norm_of_nonneg h0).symm ▸ hle)) hrhs_int h_pt).trans_eq ?_
  dsimp only [rhs]
  rw [integral_add (hw_int.const_mul ε) (hh_int.const_mul c₂), integral_const_mul,
    integral_const_mul]

/-- **Time-weighted Hölder–Young splitting for all `0 ≤ t`**, with `max t (t ^ (1 - s * q'))`. -/
theorem setIntegral_le_mul_max_rpow_add_mul_setIntegral_timeWeight {h : ℝ → ℝ} {q s t ε : ℝ}
    (hq : 1 < q) (hs0 : 0 ≤ s) (hsq' : s * (q / (q - 1)) < 1) (ht : 0 ≤ t) (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hh_nn : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 t) volume) :
    (∫ τ in Ioo 0 t, h τ) ≤ (ε / (1 - s * (q / (q - 1)))) * max t (t ^ (1 - s * (q / (q - 1)))) +
      (1 / (q * (ε * (q / (q - 1))) ^ (q - 1))) *
        ∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q :=
  ((setIntegral_le_mul_setIntegral_timeWeight_add_mul hq hsq' hε hh_meas hh_nn hh_int).trans
    (add_le_add (mul_le_mul_of_nonneg_left (setIntegral_timeWeight_rpow_neg_le (mul_nonneg hs0
      (div_nonneg (zero_lt_one.trans hq).le (sub_pos.mpr hq).le)) hsq' ht) hε.le) le_rfl)).trans_eq
    (by ring)

/-- **Time-weighted Hölder–Young splitting for all `0 ≤ t`** with `max 1 t` envelope. -/
theorem setIntegral_le_mul_max_one_add_mul_setIntegral_timeWeight {h : ℝ → ℝ} {q s t ε : ℝ}
    (hq : 1 < q) (hs0 : 0 ≤ s) (hsq' : s * (q / (q - 1)) < 1) (ht : 0 ≤ t) (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hh_nn : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 t) volume) :
    (∫ τ in Ioo 0 t, h τ) ≤ (ε / (1 - s * (q / (q - 1)))) * max 1 t +
      (1 / (q * (ε * (q / (q - 1))) ^ (q - 1))) *
        ∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q :=
  ((setIntegral_le_mul_setIntegral_timeWeight_add_mul hq hsq' hε hh_meas hh_nn hh_int).trans
    (add_le_add (mul_le_mul_of_nonneg_left (setIntegral_timeWeight_rpow_neg_le_max_one
      (mul_nonneg hs0 (div_nonneg (zero_lt_one.trans hq).le (sub_pos.mpr hq).le)) hsq' ht) hε.le)
      le_rfl)).trans_eq (by ring)

/-- **Time-weighted Hölder–Young splitting for `1 ≤ t`**, with linear-in-`t` leading term. -/
theorem setIntegral_le_mul_add_mul_setIntegral_timeWeight_of_one_le {h : ℝ → ℝ} {q s t ε : ℝ}
    (hq : 1 < q) (hs0 : 0 ≤ s) (hsq' : s * (q / (q - 1)) < 1) (ht : 1 ≤ t) (hε : 0 < ε)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Ioo 0 t)))
    (hh_nn : ∀ᵐ τ ∂volume.restrict (Ioo 0 t), 0 ≤ h τ)
    (hh_int : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 t) volume) :
    (∫ τ in Ioo 0 t, h τ) ≤ (ε / (1 - s * (q / (q - 1)))) * t +
      (1 / (q * (ε * (q / (q - 1))) ^ (q - 1))) *
        ∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q := by
  simpa [max_eq_right ht] using setIntegral_le_mul_max_one_add_mul_setIntegral_timeWeight hq hs0
    hsq' (zero_le_one.trans ht) hε hh_meas hh_nn hh_int

/-! ### Section 2: Damped Exponential Convolution Supremum and `L^4` Bounds -/

private lemma exp_mul_sub_le_one {c τ' τ : ℝ} (hc : 0 ≤ c) (h : τ' ≤ τ) :
    Real.exp (c * (τ' - τ)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr h))

private lemma integrableOn_exp_mul_of_nonneg {f : ℝ → ℝ} {c τ : ℝ} (hc : 0 ≤ c)
    (hf_nn : ∀ᵐ τ' ∂volume.restrict (Ioo 0 τ), 0 ≤ f τ')
    (hf_int : IntegrableOn f (Ioo 0 τ) volume) :
    IntegrableOn (fun τ' ↦ Real.exp (c * (τ' - τ)) * f τ') (Ioo 0 τ) volume :=
  Integrable.mono' hf_int (((Real.continuous_exp.comp (continuous_const.mul
    (continuous_id.sub continuous_const))).aestronglyMeasurable).mul hf_int.aestronglyMeasurable)
    (Eventually.mono ((ae_restrict_mem measurableSet_Ioo).and hf_nn) fun _ ⟨hτ', hfτ'⟩ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hfτ')]
      exact (mul_le_mul_of_nonneg_right (exp_mul_sub_le_one hc hτ'.2.le) hfτ').trans_eq (one_mul _))

private lemma integral_exp_sub_le {c a b τ₀ : ℝ} (hc : 0 < c) (hab : a ≤ b) (hb : b ≤ τ₀) :
    (∫ x in Ioo a b, Real.exp (c * (x - τ₀))) ≤ 1 / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ (1 / c) * Real.exp (c * (x - τ₀))) (fun x _ ↦ by
        convert ((((hasDerivAt_id' x).sub_const τ₀).const_mul c).exp).const_mul (1 / c) using 1
        field_simp [hc.ne']) (Continuous.intervalIntegrable (by fun_prop) a b)]
  nlinarith [one_div_pos.mpr hc, Real.exp_pos (c * (a - τ₀)), exp_mul_sub_le_one hc.le hb]

private lemma integral_sub_exp_le {c a b τ₀ : ℝ} (hc : 0 < c) (hab : a ≤ b) (ha : τ₀ ≤ a) :
    (∫ x in Ioo a b, Real.exp (c * (τ₀ - x))) ≤ 1 / c := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x ↦ -(1 / c) * Real.exp (c * (τ₀ - x))) (fun x _ ↦ by
        convert ((by simpa using ((hasDerivAt_const x τ₀).sub (hasDerivAt_id' x)).const_mul c :
          HasDerivAt (fun t ↦ c * (τ₀ - t)) (-c) x).exp).const_mul (-(1 / c)) using 1
        field_simp [hc.ne']) (Continuous.intervalIntegrable (by fun_prop) a b)]
  nlinarith [one_div_pos.mpr hc, Real.exp_pos (c * (τ₀ - b)), exp_mul_sub_le_one hc.le ha]

private lemma pow_four_setIntegral_mul_le {a b : ℝ → ℝ} {s : Set ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict s))
    (hb_meas : AEStronglyMeasurable b (volume.restrict s))
    (ha_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ a x) (hb_nn : ∀ᵐ x ∂volume.restrict s, 0 ≤ b x)
    (ha_int : IntegrableOn (fun x ↦ a x ^ (4 / 3 : ℝ)) s volume)
    (hb_int : IntegrableOn (fun x ↦ b x ^ (4 : ℕ)) s volume) :
    (∫ x in s, a x * b x) ^ 4 ≤ (∫ x in s, a x ^ (4 / 3 : ℝ)) ^ 3 * ∫ x in s, b x ^ (4 : ℕ) := by
  refine (pow_le_pow_left₀ (integral_nonneg_of_ae (Eventually.mono (ha_nn.and hb_nn)
    fun _ ⟨hx, hy⟩ ↦ mul_nonneg hx hy)) (integral_mul_le_Lp_mul_Lq_of_nonneg (p := 4 / 3) (q := 4)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) ha_nn hb_nn
    ((integrable_norm_rpow_iff ha_meas (by simp) (by simp)).mp (ha_int.congr (ha_nn.mono fun _ hx ↦
      by simp [Real.norm_of_nonneg hx, show ENNReal.toReal (ENNReal.ofReal (4 / 3)) = 4 / 3 by
        norm_num])))
    ((integrable_norm_rpow_iff hb_meas (by simp) (by simp)).mp (hb_int.congr (hb_nn.mono fun _ hx ↦
      by simp [Real.norm_of_nonneg hx])))) 4).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 / (4 / 3 : ℝ))) 4,
    ← Real.rpow_natCast (_ ^ (1 / (4 : ℝ))) 4,
    ← Real.rpow_mul (integral_nonneg_of_ae (ha_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)),
    ← Real.rpow_mul (integral_nonneg_of_ae (hb_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _))]
  norm_num

private lemma setIntegral_exp_mul_timeWeight_rpow_neg_le {ν r τ : ℝ} (hν : 0 < ν) (hr3 : r < 3)
    (hτ : 0 ≤ τ) :
    IntegrableOn (fun τ' ↦ (Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (-(r / 4))) ^
        (4 / 3 : ℝ)) (Ioo 0 τ) volume ∧
      (∫ τ' in Ioo 0 τ, (Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (-(r / 4))) ^
        (4 / 3 : ℝ)) ≤ 1 / (1 - r / 3) + 3 / (2 * ν) := by
  have hr3' : r / 3 < 1 := by linarith
  have h_eq : EqOn (fun τ' ↦ (Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (-(r / 4))) ^
      (4 / 3 : ℝ)) (fun τ' ↦ Real.exp ((2 / 3) * ν * (τ' - τ)) * (timeWeight τ') ^ (-(r / 3)))
      (Ioo 0 τ) := fun _ hτ' ↦ by
    dsimp only; have hw_nn : 0 ≤ timeWeight _ := (timeWeight_pos hτ'.1).le
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hw_nn _), ← Real.exp_mul,
      ← Real.rpow_mul hw_nn]; congr 2 <;> ring
  have h_dom := integrableOn_exp_mul_of_nonneg (c := (2 / 3) * ν) (by positivity)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hτ' ↦ Real.rpow_nonneg (timeWeight_pos
      hτ'.1).le _) (integrableOn_timeWeight_rpow_neg hr3' τ)
  refine ⟨h_dom.congr_fun h_eq.symm measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo h_eq]
  rcases le_or_gt τ 1 with hτ1 | hτ1
  · linarith [setIntegral_mono_on h_dom (integrableOn_timeWeight_rpow_neg hr3' τ) measurableSet_Ioo
        fun _ hτ' ↦ (mul_le_mul_of_nonneg_right (exp_mul_sub_le_one (by positivity) hτ'.2.le)
          (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _)).trans_eq (one_mul _),
      (setIntegral_timeWeight_rpow_neg_of_le_one hr3' hτ hτ1).le,
      div_le_div_of_nonneg_right (Real.rpow_le_one hτ hτ1 (by linarith : 0 ≤ 1 - r / 3))
        (by linarith : 0 ≤ 1 - r / 3), show (0 : ℝ) ≤ 3 / (2 * ν) by positivity]
  · have h1 := h_dom.mono_set (Ioo_subset_Ioo_right hτ1.le)
    rw [← Ioo_union_Ico_eq_Ioo zero_lt_one hτ1.le, setIntegral_union (disjoint_left.mpr fun _
        (h1 : _ ∈ Ioo 0 1) (h2 : _ ∈ Ico 1 τ) ↦ not_le_of_gt h1.2 h2.1) measurableSet_Ico h1
        (h_dom.mono_set fun _ hx ↦ ⟨zero_lt_one.trans_le hx.1, hx.2⟩)]
    refine add_le_add ((setIntegral_mono_on h1 (integrableOn_timeWeight_rpow_neg hr3' 1)
      measurableSet_Ioo fun _ hτ' ↦ (mul_le_mul_of_nonneg_right (exp_mul_sub_le_one (by positivity)
        (hτ'.2.le.trans hτ1.le)) (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _)).trans_eq
        (one_mul _)).trans_eq (by
          rw [setIntegral_timeWeight_rpow_neg_of_le_one hr3' zero_le_one le_rfl, Real.one_rpow])) ?_
    rw [setIntegral_congr_fun measurableSet_Ico (fun _ hτ' ↦ by
      rw [timeWeight_of_one_le hτ'.1, Real.one_rpow (-(r / 3)), mul_one]),
      integral_Ico_eq_integral_Ioo]
    exact (integral_exp_sub_le (by positivity : 0 < (2 / 3) * ν) hτ1.le le_rfl).trans_eq
      (by field_simp [hν.ne'])

private lemma dampedConv_pow_four_le {F : ℝ → ℝ} {ν r τ t : ℝ} (hν : 0 < ν) (hr3 : r < 3)
    (hτ : τ ∈ Icc 0 t) (hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo 0 t)))
    (hF_nn : ∀ᵐ τ' ∂volume.restrict (Ioo 0 τ), 0 ≤ F τ')
    (hF_int : IntegrableOn (fun τ' ↦ (timeWeight τ') ^ r * (F τ') ^ 4) (Ioo 0 t) volume) :
    (∫ τ' in Ioo 0 τ, Real.exp (ν * (τ' - τ)) * F τ') ^ 4 ≤
      (1 / (1 - r / 3) + 3 / (2 * ν)) ^ 3 * ∫ τ' in Ioo 0 τ,
        Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4) := by
  let a : ℝ → ℝ := fun τ' ↦ Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (-(r / 4))
  let b : ℝ → ℝ := fun τ' ↦ Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (r / 4) * F τ'
  have hexp_meas : AEStronglyMeasurable (fun τ' ↦ Real.exp ((ν / 2) * (τ' - τ)))
      (volume.restrict (Ioo 0 τ)) := (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).aestronglyMeasurable
  have ha_nn : ∀ᵐ τ' ∂volume.restrict (Ioo 0 τ), 0 ≤ a τ' :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ' ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _)
  have ha_bound := setIntegral_exp_mul_timeWeight_rpow_neg_le (τ := τ) hν hr3 hτ.1
  have hb_eq : EqOn (fun τ' ↦ b τ' ^ (4 : ℕ)) (fun τ' ↦ Real.exp (2 * ν * (τ' - τ)) *
      ((timeWeight τ') ^ r * (F τ') ^ 4)) (Ioo 0 τ) := fun _ hτ' ↦ by
    dsimp only [b]; have hw_nn : 0 ≤ timeWeight _ := (timeWeight_pos hτ'.1).le
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast ((timeWeight _) ^ (r / 4)) 4,
      ← Real.rpow_mul hw_nn, mul_assoc]; congr 1; · congr 1; ring
    · congr 1; congr 1; ring
  have hF_sub_nn : ∀ᵐ τ' ∂volume.restrict (Ioo 0 τ), 0 ≤ (timeWeight τ') ^ r * (F τ') ^ 4 :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hτ' ↦
      mul_nonneg (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _) (by positivity)
  have hholder := pow_four_setIntegral_mul_le
    (hexp_meas.mul (measurable_timeWeight.pow_const _).aestronglyMeasurable)
    ((hexp_meas.mul (measurable_timeWeight.pow_const _).aestronglyMeasurable).mul
      (hF_meas.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hτ.2) le_rfl))) ha_nn
    (Eventually.mono ((ae_restrict_mem measurableSet_Ioo).and hF_nn) fun _ ⟨hτ', hFτ'⟩ ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _))
        hFτ') ha_bound.1 ((integrableOn_exp_mul_of_nonneg (c := 2 * ν) (by positivity) hF_sub_nn
      (hF_int.mono_set (Ioo_subset_Ioo_right hτ.2))).congr_fun hb_eq.symm measurableSet_Ioo)
  have hab_eq : EqOn (fun τ' ↦ a τ' * b τ')
      (fun τ' ↦ Real.exp (ν * (τ' - τ)) * F τ') (Ioo 0 τ) := fun τ' hτ' ↦ by
    dsimp only [a, b]
    rw [show (Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (-(r / 4))) *
        (Real.exp ((ν / 2) * (τ' - τ)) * (timeWeight τ') ^ (r / 4) * F τ') =
        (Real.exp ((ν / 2) * (τ' - τ)) * Real.exp ((ν / 2) * (τ' - τ))) *
        ((timeWeight τ') ^ (-(r / 4)) * (timeWeight τ') ^ (r / 4)) * F τ' by ring,
      ← Real.exp_add, ← Real.rpow_add (timeWeight_pos hτ'.1), neg_add_cancel, Real.rpow_zero,
      mul_one]; congr 2; ring
  change (∫ τ' in Ioo 0 τ, a τ' * b τ') ^ 4 ≤
    (∫ τ' in Ioo 0 τ, a τ' ^ (4 / 3 : ℝ)) ^ 3 * ∫ τ' in Ioo 0 τ, b τ' ^ (4 : ℕ) at hholder
  rw [setIntegral_congr_fun measurableSet_Ioo hab_eq,
    setIntegral_congr_fun measurableSet_Ioo hb_eq] at hholder
  exact hholder.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg_of_ae
    (ha_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _)) ha_bound.2 3)
    (integral_nonneg_of_ae (hF_sub_nn.mono fun _ hx ↦ mul_nonneg (Real.exp_pos _).le hx)))

private lemma dampedConv_l4_integral_le {F : ℝ → ℝ} {ν r t : ℝ} (hν : 0 < ν)
    (hF_int : IntegrableOn (fun τ' ↦ (timeWeight τ') ^ r * (F τ') ^ 4) (Ioo 0 t) volume) :
    IntegrableOn (fun τ ↦ ∫ τ' in Ioo 0 τ,
      Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4)) (Ioo 0 t) volume ∧
      (∫ τ in Ioo 0 t, ∫ τ' in Ioo 0 τ,
        Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4)) ≤
        (1 / (2 * ν)) * ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4 := by
  let μt := volume.restrict (Ioo 0 t)
  let G : ℝ → ℝ → ℝ := fun τ τ' ↦ ({p : ℝ × ℝ | p.2 < p.1}).indicator
    (fun p ↦ Real.exp (2 * ν * (p.2 - p.1)) * ((timeWeight p.2) ^ r * (F p.2) ^ 4)) (τ, τ')
  have hG_int : Integrable (Function.uncurry G) (μt.prod μt) := by
    refine Integrable.mono' (((integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mul_prod
        hF_int).congr (ae_of_all _ fun _ ↦ one_mul _))
      ((((Real.continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))
        |>.aestronglyMeasurable).mul hF_int.aestronglyMeasurable.comp_snd).indicator
        (isOpen_lt continuous_snd continuous_fst).measurableSet) ?_
    rw [show μt.prod μt = (volume.prod volume).restrict (Ioo 0 t ×ˢ Ioo 0 t) from
      Measure.prod_restrict (Ioo 0 t) (Ioo 0 t)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
    have hwnn : 0 ≤ (timeWeight p.2) ^ r * (F p.2) ^ 4 :=
      mul_nonneg (Real.rpow_nonneg (timeWeight_pos hp.2.1).le _) (by positivity)
    by_cases hlt : p.2 < p.1
    · simp only [Function.uncurry, G, indicator, mem_ofPred_eq, hlt, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hwnn)]
      exact (mul_le_mul_of_nonneg_right (exp_mul_sub_le_one (by positivity) hlt.le) hwnn).trans_eq
        (one_mul _)
    · simpa [Function.uncurry, G, indicator, mem_ofPred_eq, hlt] using hwnn
  have hrow : ∀ τ ∈ Ioo 0 t,
      (∫ τ' in Ioo 0 τ, Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4)) =
        ∫ τ', G τ τ' ∂μt := fun τ hτ ↦ by
    rw [show (fun τ' ↦ G τ τ') = (Iio τ).indicator (fun τ' ↦ Real.exp (2 * ν * (τ' - τ)) *
        ((timeWeight τ') ^ r * (F τ') ^ 4)) from by ext τ'; by_cases h : τ' < τ <;> simp [G, h],
      setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, min_eq_right hτ.2.le]
  refine ⟨IntegrableOn.congr_fun hG_int.integral_prod_left (fun τ hτ ↦ (hrow τ hτ).symm)
    measurableSet_Ioo, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioo hrow, integral_integral_swap hG_int]
  refine (setIntegral_mono_on hG_int.integral_prod_right (hF_int.const_mul _) measurableSet_Ioo
    fun τ' hτ' ↦ ?_).trans_eq (integral_const_mul _ _)
  dsimp only [Function.uncurry]
  rw [show (fun τ ↦ G τ τ') = (Ioi τ').indicator (fun τ ↦ Real.exp (2 * ν * (τ' - τ)) *
      ((timeWeight τ') ^ r * (F τ') ^ 4)) from by ext τ; by_cases h : τ' < τ <;> simp [G, h],
    setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, max_eq_right hτ'.1.le,
    integral_mul_const]
  exact mul_le_mul_of_nonneg_right (integral_sub_exp_le (by positivity : 0 < 2 * ν) hτ'.2.le
    le_rfl) (mul_nonneg (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _) (by positivity))

/-- **Damped exponential convolution supremum and `L^4` bounds** (`\label{c1.6}`,`\label{c2.2}`). -/
theorem exists_pos_sup_and_l4_bound_of_le_exp_add_setIntegral {ν r : ℝ} (hν : 0 < ν) (hr3 : r < 3) :
    ∃ C > 0, ∀ {t y₀ : ℝ} {y F : ℝ → ℝ}, AEStronglyMeasurable y (volume.restrict (Ioo 0 t)) →
      AEStronglyMeasurable F (volume.restrict (Ioo 0 t)) → (∀ τ ∈ Icc 0 t, 0 ≤ y τ) →
      (∀ᵐ τ' ∂volume.restrict (Ioo 0 t), 0 ≤ F τ') →
      IntegrableOn (fun τ' ↦ (timeWeight τ') ^ r * (F τ') ^ 4) (Ioo 0 t) volume →
      (∀ τ ∈ Icc 0 t, y τ ≤ Real.exp (-ν * τ) * y₀ +
        ∫ τ' in Ioo 0 τ, Real.exp (ν * (τ' - τ)) * F τ') →
      (∀ τ ∈ Icc 0 t, y τ ^ 4 ≤
        C * (y₀ ^ 4 + ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4)) ∧
      ((∫ τ in Ioo 0 t, y τ ^ 4) ≤
        C * (y₀ ^ 4 + ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4)) := by
  let K : ℝ := 1 / (1 - r / 3) + 3 / (2 * ν)
  have hK : 0 < K := add_pos (one_div_pos.mpr (by linarith)) (by positivity)
  let C : ℝ := max (max 8 (8 * K ^ 3)) (max (2 / ν) (4 * K ^ 3 / ν))
  refine ⟨C, by positivity, fun {t y₀ y F} hy_meas hF_meas hy_nn hF_nn hF_int hy_le ↦ ?_⟩
  rcases lt_or_ge t 0 with ht0 | ht0
  · refine ⟨fun _ hτ ↦ absurd (hτ.1.trans hτ.2) (not_le_of_gt ht0), ?_⟩
    rw [Ioo_eq_empty_of_le ht0.le, setIntegral_empty]
    exact mul_nonneg (by positivity) (by rw [setIntegral_empty, add_zero]; positivity)
  have h_pt4 : ∀ τ ∈ Icc 0 t, y τ ^ 4 ≤ 8 * Real.exp (-4 * ν * τ) * y₀ ^ 4 + 8 * K ^ 3 *
      ∫ τ' in Ioo 0 τ, Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4) := by
    intro τ hτ
    have hpow4 : (Real.exp (-ν * τ) * |y₀|) ^ 4 = Real.exp (-4 * ν * τ) * y₀ ^ 4 := by
      rw [mul_pow, ← Real.exp_nat_mul, show (|y₀| : ℝ) ^ 4 = y₀ ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]; congr 2; ring
    have hconv := dampedConv_pow_four_le hν hr3 hτ hF_meas
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hτ.2) le_rfl) hF_nn) hF_int
    have h8b : y τ ^ 4 ≤ 8 * (Real.exp (-ν * τ) * |y₀|) ^ 4 +
        8 * (∫ τ' in Ioo 0 τ, Real.exp (ν * (τ' - τ)) * F τ') ^ 4 :=
      (pow_le_pow_left₀ (hy_nn τ hτ) ((hy_le τ hτ).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (le_abs_self y₀) (Real.exp_pos _).le) _)) 4).trans (by
        set u := Real.exp (-ν * τ) * |y₀|; set v := ∫ τ' in Ioo 0 τ, Real.exp (ν * (τ' - τ)) * F τ'
        nlinarith [sq_nonneg (u - v), sq_nonneg (u + v), sq_nonneg (u ^ 2 - v ^ 2)])
    rw [hpow4] at h8b; linarith [h8b, mul_le_mul_of_nonneg_left hconv (by norm_num : (0 : ℝ) ≤ 8)]
  have hF_nn_int : 0 ≤ ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4 :=
    setIntegral_nonneg measurableSet_Ioo fun _ hτ' ↦
      mul_nonneg (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _) (by positivity)
  have h_sup : ∀ τ ∈ Icc 0 t, y τ ^ 4 ≤
      C * (y₀ ^ 4 + ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4) := fun τ hτ ↦ by
    have hsub_nn : ∀ τ' ∈ Ioo 0 t, 0 ≤ (timeWeight τ') ^ r * (F τ') ^ 4 := fun _ hτ' ↦
      mul_nonneg (Real.rpow_nonneg (timeWeight_pos hτ'.1).le _) (by positivity)
    have hint_le : (∫ τ' in Ioo 0 τ, Real.exp (2 * ν * (τ' - τ)) *
        ((timeWeight τ') ^ r * (F τ') ^ 4)) ≤
        ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4 :=
      (setIntegral_mono_on (integrableOn_exp_mul_of_nonneg (by positivity)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ' ↦ hsub_nn _ (Ioo_subset_Ioo_right
          hτ.2 hτ')) (hF_int.mono_set (Ioo_subset_Ioo_right hτ.2)))
        (hF_int.mono_set (Ioo_subset_Ioo_right hτ.2)) measurableSet_Ioo fun _ hτ' ↦
        (mul_le_mul_of_nonneg_right (exp_mul_sub_le_one (by positivity) hτ'.2.le)
          (hsub_nn _ (Ioo_subset_Ioo_right hτ.2 hτ'))).trans_eq (one_mul _)).trans
        (setIntegral_mono_set hF_int (ae_restrict_of_forall_mem measurableSet_Ioo hsub_nn)
          (Eventually.of_forall (Ioo_subset_Ioo_right hτ.2)))
    have h8C : 8 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have h8KC : 8 * K ^ 3 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hexp1 : Real.exp (-4 * ν * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hν, hτ.1])
    calc y τ ^ 4 ≤ 8 * Real.exp (-4 * ν * τ) * y₀ ^ 4 + _ := h_pt4 τ hτ
      _ ≤ 8 * 1 * y₀ ^ 4 + 8 * K ^ 3 * ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4 := by
          gcongr
      _ ≤ C * (y₀ ^ 4 + ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4) := by
          rw [mul_one, mul_add]; gcongr
  refine ⟨h_sup, ?_⟩
  obtain ⟨hrow_int, hFub⟩ := dampedConv_l4_integral_le hν hF_int
  have hExp_int : (∫ τ in Ioo 0 t, Real.exp (-4 * ν * τ)) ≤ 1 / (4 * ν) := by
    simpa [zero_sub, mul_neg] using integral_sub_exp_le (c := 4 * ν) (by positivity) ht0 le_rfl
  have hy4_int : IntegrableOn (fun τ ↦ y τ ^ 4) (Ioo 0 t) volume := Integrable.mono'
    (integrableOn_const (hs := by simp) (C := C * (y₀ ^ 4 +
      ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4))) (hy_meas.pow 4)
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hy_nn τ (Ioo_subset_Icc_self hτ)) 4)]
      exact h_sup τ (Ioo_subset_Icc_self hτ))
  have h2νC : 2 / ν ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h4KC : 4 * K ^ 3 / ν ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h_exp_int : IntegrableOn (fun τ ↦ 8 * y₀ ^ 4 * Real.exp (-4 * ν * τ)) (Ioo 0 t) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc ∫ τ in Ioo 0 t, y τ ^ 4
      ≤ ∫ τ in Ioo 0 t, (8 * y₀ ^ 4 * Real.exp (-4 * ν * τ) + 8 * K ^ 3 * ∫ τ' in Ioo 0 τ,
            Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4)) :=
        setIntegral_mono_on hy4_int (h_exp_int.add (hrow_int.const_mul _)) measurableSet_Ioo
          fun τ hτ ↦ by linarith [h_pt4 τ (Ioo_subset_Icc_self hτ)]
    _ = 8 * y₀ ^ 4 * (∫ τ in Ioo 0 t, Real.exp (-4 * ν * τ)) + 8 * K ^ 3 * ∫ τ in Ioo 0 t,
          ∫ τ' in Ioo 0 τ, Real.exp (2 * ν * (τ' - τ)) * ((timeWeight τ') ^ r * (F τ') ^ 4) := by
        rw [integral_add h_exp_int (hrow_int.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 8 * y₀ ^ 4 * (1 / (4 * ν)) + 8 * K ^ 3 * ((1 / (2 * ν)) *
          ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4) := by gcongr
    _ = (2 / ν) * y₀ ^ 4 + (4 * K ^ 3 / ν) * ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4 := by
        ring
    _ ≤ C * (y₀ ^ 4 + ∫ τ' in Ioo 0 t, (timeWeight τ') ^ r * (F τ') ^ 4) := by rw [mul_add]; gcongr

/-! ### Section 3: Exponentially Damped Scalar Transport-ODE Decay -/

private lemma abs_le_abs_of_no_zero_on_Icc {z g h m : ℝ → ℝ} {a b ν_low K : ℝ} (hab : a ≤ b)
    (hz_cont : ContinuousOn z (Icc a b)) (hz_diff : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ z τ)
    (hz_nz : ∀ τ ∈ Icc a b, z τ ≠ 0) (hm_int : IntegrableOn m (Ioo a b) volume)
    (h_ode : ∀ τ ∈ Ioo a b, deriv z τ + g τ * z τ = h τ) (hg : ∀ τ ∈ Ioo a b, ν_low ≤ g τ)
    (hh : ∀ τ ∈ Ioo a b, |h τ| ≤ K * m τ * |z τ|) :
    |z b| ≤ |z a| * Real.exp (-ν_low * (b - a) + K * ∫ τ in Ioo a b, m τ) := by
  let L : ℝ → ℝ := fun τ ↦ (1 / 2 : ℝ) * Real.log (z τ ^ 2)
  have hL_deriv : ∀ τ ∈ Ioo a b, HasDerivWithinAt L ((z τ * deriv z τ) / (z τ ^ 2)) (Ioi τ) τ :=
    fun τ hτ ↦ by
      have hnz := hz_nz τ (Ioo_subset_Icc_self hτ)
      convert ((((hz_diff τ hτ).hasDerivAt.pow 2).log (pow_ne_zero 2 hnz)).const_mul
        (1 / 2 : ℝ)).hasDerivWithinAt using 1
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hnz]
  have hφ_le : ∀ τ ∈ Ioo a b, (z τ * deriv z τ) / (z τ ^ 2) ≤ K * m τ - ν_low := fun τ hτ ↦ by
    have hdz : deriv z τ = h τ - g τ * z τ := by linarith [h_ode τ hτ]
    have h1 : z τ * h τ ≤ |z τ| * |h τ| := (le_abs_self _).trans_eq (abs_mul (z τ) (h τ))
    have h2 : |z τ| * |h τ| ≤ K * m τ * z τ ^ 2 := (mul_le_mul_of_nonneg_left (hh τ hτ)
      (abs_nonneg _)).trans_eq (by rw [mul_left_comm, ← sq, sq_abs, mul_comm])
    have h3 : ν_low * z τ ^ 2 ≤ g τ * z τ ^ 2 := mul_le_mul_of_nonneg_right (hg τ hτ) (sq_nonneg _)
    exact (div_le_iff₀ (sq_pos_of_ne_zero (hz_nz τ (Ioo_subset_Icc_self hτ)))).mpr
      (by rw [hdz]; nlinarith [h1, h2, h3])
  have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (continuousOn_const.mul (ContinuousOn.log (hz_cont.pow 2) fun τ hτ ↦ pow_ne_zero 2
      (hz_nz τ hτ))) hL_deriv (((hm_int.congr_set_ae Ioo_ae_eq_Icc.symm).const_mul K).sub
      (integrableOn_const (hs := by simp))) hφ_le
  have hL_eq : ∀ τ, L τ = Real.log |z τ| := fun τ ↦ by
    dsimp only [L]; rw [← sq_abs (z τ), Real.log_pow, Nat.cast_ofNat]; ring
  change L b - L a ≤ ∫ τ in a..b, (K * m τ - ν_low) at hsub
  rw [hL_eq b, hL_eq a, show (∫ τ in a..b, (K * m τ - ν_low)) = -ν_low * (b - a) +
      K * ∫ τ in Ioo a b, m τ by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_sub (hm_int.const_mul K) (integrableOn_const (hs := by simp)), integral_const_mul,
      setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      smul_eq_mul]; ring] at hsub
  have hza_pos : 0 < |z a| := abs_pos.mpr (hz_nz a ⟨le_rfl, hab⟩)
  have hzb_pos : 0 < |z b| := abs_pos.mpr (hz_nz b ⟨hab, le_rfl⟩)
  rw [← Real.log_div hzb_pos.ne' hza_pos.ne'] at hsub
  have hexp := Real.exp_le_exp.mpr hsub; rw [Real.exp_log (div_pos hzb_pos hza_pos)] at hexp
  exact ((div_le_iff₀ hza_pos).mp hexp).trans_eq (mul_comm _ _)

/-- **Exponentially damped scalar transport-ODE decay (`\label{propp3}` scalar core).** -/
theorem abs_le_abs_zero_mul_exp_of_deriv_add_le {z g h m : ℝ → ℝ} {t ν_low K : ℝ} (ht : 0 ≤ t)
    (hz_cont : ContinuousOn z (Icc 0 t)) (hz_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ z τ)
    (hm_int : IntegrableOn m (Ioo 0 t) volume)
    (h_ode : ∀ τ ∈ Ioo 0 t, deriv z τ + g τ * z τ = h τ)
    (hg : ∀ τ ∈ Ioo 0 t, ν_low ≤ g τ) (hh : ∀ τ ∈ Ioo 0 t, |h τ| ≤ K * m τ * |z τ|) :
    |z t| ≤ |z 0| * Real.exp (-ν_low * t + K * ∫ τ in Ioo 0 t, m τ) := by
  by_cases hzt : z t = 0
  · rw [hzt, abs_zero]; positivity
  by_cases hnz : ∀ τ ∈ Icc 0 t, z τ ≠ 0
  · simpa only [sub_zero] using
      abs_le_abs_of_no_zero_on_Icc ht hz_cont hz_diff hnz hm_int h_ode hg hh
  push Not at hnz
  let S : Set ℝ := Icc 0 t ∩ z ⁻¹' {0}; have hS_bdd : BddAbove S := ⟨t, fun _ hx ↦ hx.1.2⟩
  let s₀ : ℝ := sSup S; have hs₀_mem : s₀ ∈ S :=
    (hz_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem hnz hS_bdd
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ hzt (heq ▸ hs₀_mem.2))
  let M : ℝ := ∫ τ in Ioo 0 t, |K * m τ - ν_low|
  have hm_abs_int : IntegrableOn (fun τ ↦ |K * m τ - ν_low|) (Ioo 0 t) volume :=
    ((hm_int.const_mul K).sub (integrableOn_const (hs := by simp))).abs
  have h_bound_s₁ : ∀ s₁ ∈ Ioo s₀ t, |z t| ≤ |z s₁| * Real.exp M := fun s₁ hs₁ ↦ by
    have hsub_ioo : Ioo s₁ t ⊆ Ioo 0 t := Ioo_subset_Ioo (hs₀_mem.1.1.trans hs₁.1.le) le_rfl
    have hexp_le : -ν_low * (t - s₁) + K * ∫ τ in Ioo s₁ t, m τ ≤ M := by
      rw [show -ν_low * (t - s₁) + K * ∫ τ in Ioo s₁ t, m τ =
          ∫ τ in Ioo s₁ t, (K * m τ - ν_low) from by
        rw [integral_sub ((hm_int.mono_set hsub_ioo).const_mul K) (integrableOn_const (hs := by
          simp)), integral_const_mul, setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hs₁.2.le), smul_eq_mul]; ring]
      exact (setIntegral_mono_on ((hm_int.mono_set hsub_ioo).const_mul K |>.sub
        (integrableOn_const (hs := by simp))) (hm_abs_int.mono_set hsub_ioo) measurableSet_Ioo
        fun _ _ ↦ le_abs_self _).trans (setIntegral_mono_set hm_abs_int
        (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_ioo.eventuallySubset)
    exact (abs_le_abs_of_no_zero_on_Icc hs₁.2.le
      (hz_cont.mono (Icc_subset_Icc (hs₀_mem.1.1.trans hs₁.1.le) le_rfl))
      (fun τ hτ ↦ hz_diff τ (hsub_ioo hτ)) (fun τ hτ hτz ↦ by
        linarith [le_csSup hS_bdd (⟨⟨hs₀_mem.1.1.trans (hs₁.1.le.trans hτ.1), hτ.2⟩, hτz⟩ : τ ∈ S),
          hs₁.1, hτ.1]) (hm_int.mono_set hsub_ioo)
      (fun τ hτ ↦ h_ode τ (hsub_ioo hτ)) (fun τ hτ ↦ hg τ (hsub_ioo hτ))
      (fun τ hτ ↦ hh τ (hsub_ioo hτ))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (abs_nonneg _))
  have h_tend : Tendsto (fun s₁ ↦ |z s₁| * Real.exp M) (𝓝[>] s₀) (𝓝 (|z s₀| * Real.exp M)) :=
    (((hz_cont.abs).continuousWithinAt hs₀_mem.1).mul_const _).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Eventually.mono (Ioo_mem_nhdsGT hs₀_lt) fun _ hs₁ ↦
        ⟨hs₀_mem.1.1.trans hs₁.1.le, hs₁.2.le⟩))
  rw [show z s₀ = 0 from hs₀_mem.2, abs_zero, zero_mul] at h_tend
  exact absurd (le_antisymm (ge_of_tendsto h_tend (Eventually.mono (Ioo_mem_nhdsGT hs₀_lt)
    fun s₁ hs₁ ↦ h_bound_s₁ s₁ hs₁)) (abs_nonneg _)) (abs_pos.mpr hzt).ne'

/-- `DifferentiableOn` specialization of `abs_le_abs_zero_mul_exp_of_deriv_add_le`. -/
theorem abs_le_abs_zero_mul_exp_of_differentiableOn {z g h m : ℝ → ℝ} {t ν_low K : ℝ} (ht : 0 ≤ t)
    (hz_diff : DifferentiableOn ℝ z (Icc 0 t)) (hm_int : IntegrableOn m (Ioo 0 t) volume)
    (h_ode : ∀ τ ∈ Ioo 0 t, deriv z τ + g τ * z τ = h τ)
    (hg : ∀ τ ∈ Ioo 0 t, ν_low ≤ g τ) (hh : ∀ τ ∈ Ioo 0 t, |h τ| ≤ K * m τ * |z τ|) :
    |z t| ≤ |z 0| * Real.exp (-ν_low * t + K * ∫ τ in Ioo 0 t, m τ) :=
  abs_le_abs_zero_mul_exp_of_deriv_add_le ht hz_diff.continuousOn
    (fun _τ hτ ↦ hz_diff.differentiableAt (Icc_mem_nhds hτ.1 hτ.2)) hm_int h_ode hg hh

/-! ### Section 4: `L^4 ∩ L^∞ ≤ L^2 ∩ L^∞` Interpolation -/

/-- **`L^4 ∩ L^∞ ≤ L^2 ∩ L^∞` interpolation (normed-space form).** -/
theorem integral_norm_pow_four_le_mul_integral_norm_sq
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {g : α → E} {M : ℝ}
    (hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ M) (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) μ) :
    Integrable (fun x ↦ ‖g x‖ ^ 4) μ ∧ (∫ x, ‖g x‖ ^ 4 ∂μ) ≤ M ^ 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h_pt : ∀ᵐ x ∂μ, ‖g x‖ ^ 4 ≤ M ^ 2 * ‖g x‖ ^ 2 := hg_bdd.mono fun x hx ↦ by
    calc ‖g x‖ ^ 4 = ‖g x‖ ^ 2 * ‖g x‖ ^ 2 := by ring
      _ ≤ M ^ 2 * ‖g x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
  have h4_int : Integrable (fun x ↦ ‖g x‖ ^ 4) μ := Integrable.mono' (hg_sq.const_mul (M ^ 2))
    (((continuous_pow 2).comp_aestronglyMeasurable hg_sq.aestronglyMeasurable).congr
      (ae_of_all _ fun _ ↦ by ring))
    (h_pt.mono fun x hx ↦ by rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)])
  exact ⟨h4_int, (integral_mono_ae h4_int (hg_sq.const_mul (M ^ 2)) h_pt).trans_eq
    (integral_const_mul _ _)⟩

/-- **`L^4 ∩ L^∞ ≤ L^2 ∩ L^∞` interpolation (real-valued form).** Works on any measure space,
including `[IsFiniteMeasure μ]`. -/
theorem integral_pow_four_le_mul_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} {M : ℝ} (hg_bdd : ∀ᵐ x ∂μ, |g x| ≤ M) (hg_sq : Integrable (fun x ↦ (g x) ^ 2) μ) :
    (∫ x, (g x) ^ 4 ∂μ) ≤ M ^ 2 * ∫ x, (g x) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs, show ∀ x, |g x| ^ 4 = (g x) ^ 4 by
    intro x; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] using
    (integral_norm_pow_four_le_mul_integral_norm_sq (E := ℝ) hg_bdd
      (by simpa only [Real.norm_eq_abs, sq_abs] using hg_sq)).2

/-! ### Section 5: Abstract Continuity / Bootstrap Closure and Quadratic Absorption -/

/-- **Abstract continuity bootstrap closure (`\label{lem4.9}` core, general threshold).** -/
theorem le_of_continuousOn_Ico_of_forall_le_imp_le {X : ℝ → ℝ} {T_star M M' : ℝ} (hT : 0 < T_star)
    (hX_cont : ContinuousOn X (Ico 0 T_star)) (hMM' : M' < M) (hX0 : X 0 < M)
    (hboot : ∀ t ∈ Ico 0 T_star, (∀ τ ∈ Icc 0 t, X τ ≤ M) → X t ≤ M') :
    ∀ t ∈ Ico 0 T_star, X t ≤ M' := by
  let S : Set (Ico 0 T_star) := {t | ∀ τ ∈ Icc 0 (t : ℝ), X τ ≤ M'}
  have h0_mem : (⟨0, ⟨le_rfl, hT⟩⟩ : Ico 0 T_star) ∈ S := fun _ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1]
    exact hboot 0 ⟨le_rfl, hT⟩ fun _ hs ↦ (le_antisymm hs.2 hs.1) ▸ hX0.le
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
    simp only [S, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨τ, hτ_icc, hτ_gt⟩ := hx
    rcases eq_or_lt_of_le hτ_icc.2 with hτ_eq | hτ_lt
    · rw [hτ_eq] at hτ_gt
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hX_cont.continuousWithinAt x.2) (X x - M') (sub_pos.mpr hτ_gt)
      refine ⟨δ, hδ_pos, fun y hy hyS ↦ ?_⟩
      have hXy := hδ y.2 (by simpa [Subtype.dist_eq] using hy); rw [Real.dist_eq] at hXy
      linarith [neg_le_abs (X (y : ℝ) - X x), hyS (y : ℝ) ⟨y.2.1, le_rfl⟩]
    · refine ⟨(x : ℝ) - τ, sub_pos.mpr hτ_lt, fun y hy hyS ↦ ?_⟩
      have hdist : |(y : ℝ) - (x : ℝ)| < (x : ℝ) - τ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hy
      exact not_lt_of_ge (hyS τ ⟨hτ_icc.1, by linarith [neg_le_abs ((y : ℝ) - (x : ℝ))]⟩) hτ_gt
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro x hx
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hX_cont.continuousWithinAt x.2)
      (M - X x) (sub_pos.mpr ((hx x ⟨x.2.1, le_rfl⟩).trans_lt hMM'))
    refine ⟨δ, hδ_pos, fun y hy τ hτ ↦ ?_⟩
    rcases le_or_gt τ x with hτx | hxτ
    · exact hx τ ⟨hτ.1, hτx⟩
    · refine hboot τ ⟨hτ.1, hτ.2.trans_lt y.2.2⟩ fun s hs ↦ ?_
      rcases le_or_gt s x with hsx | hxs
      · exact (hx s ⟨hs.1, hsx⟩).trans hMM'.le
      · have hXs := hδ ⟨hs.1, (hs.2.trans hτ.2).trans_lt y.2.2⟩ (by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxs)]
          have hyx : (y : ℝ) - (x : ℝ) < δ :=
            lt_of_le_of_lt (le_abs_self _) (by simpa [Subtype.dist_eq, Real.dist_eq] using hy)
          linarith [hs.2, hτ.2])
        rw [Real.dist_eq] at hXs; linarith [le_abs_self (X s - X x)]
  have : PreconnectedSpace (Ico (0 : ℝ) T_star) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have hS_univ : S = univ := (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
    (Set.Nonempty.ne_empty ⟨⟨0, ⟨le_rfl, hT⟩⟩, h0_mem⟩)
  exact fun t ht ↦ ((by rw [hS_univ]; trivial : (⟨t, ht⟩ : Ico 0 T_star) ∈ S) t ⟨ht.1, le_rfl⟩)

/-- **Half-threshold continuity bootstrap closure (`\label{lem4.9}`).** -/
theorem le_half_of_continuousOn_Ico_of_forall_le_imp_le_half {X : ℝ → ℝ} {T_star M : ℝ}
    (hT : 0 < T_star) (hX_cont : ContinuousOn X (Ico 0 T_star)) (hM : 0 < M) (hX0 : X 0 < M)
    (hboot : ∀ t ∈ Ico 0 T_star, (∀ τ ∈ Icc 0 t, X τ ≤ M) → X t ≤ M / 2) :
    ∀ t ∈ Ico 0 T_star, X t ≤ M / 2 :=
  le_of_continuousOn_Ico_of_forall_le_imp_le hT hX_cont (half_lt_self hM) hX0 hboot

/-- **Algebraic quadratic absorption.** -/
theorem le_quadratic_root_of_le_add_mul_sq {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h4 : 4 * a * b < 1) (hx_le : x ≤ a + b * x ^ 2) (hx2a : x ≤ 2 * a) :
    x ≤ 2 * a / (1 + Real.sqrt (1 - 4 * a * b)) := by
  by_cases ha0 : a = 0
  · subst ha0; simpa using hx2a
  by_cases hb0 : b = 0
  · subst hb0; norm_num; linarith [hx_le]
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let s : ℝ := Real.sqrt (1 - 4 * a * b)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr h4)
  have hs_sq : s ^ 2 = 1 - 4 * a * b := Real.sq_sqrt (sub_pos.mpr h4).le
  let r₁ : ℝ := 2 * a / (1 + s); let r₂ : ℝ := (1 + s) / (2 * b)
  have hr₁_eq : r₁ = (1 - s) / (2 * b) := by
    dsimp [r₁]; rw [div_eq_div_iff (by positivity) (by positivity)]; linarith [hs_sq]
  have h_fac : b * (x - r₁) * (x - r₂) = b * x ^ 2 - x + a := by
    rw [hr₁_eq]; dsimp [r₂]; field_simp [hb_pos.ne']; ring_nf; rw [hs_sq]; ring
  have hr₂_gt : 2 * a < r₂ := by dsimp [r₂]; rw [lt_div_iff₀ (by positivity)]; nlinarith [hs_pos]
  by_contra hgt; push Not at hgt
  linarith [h_fac, hx_le, mul_neg_of_pos_of_neg (mul_pos hb_pos (sub_pos.mpr hgt))
    (by linarith : x - r₂ < 0)]

/-- **Continuous quadratic absorption bootstrap on `[0, T_star)`.** -/
theorem le_two_mul_of_continuousOn_Ico_of_le_add_mul_sq {X : ℝ → ℝ} {T_star a b : ℝ}
    (hT : 0 < T_star) (ha : 0 ≤ a) (hb : 0 ≤ b) (h4 : 4 * a * b < 1)
    (hX_cont : ContinuousOn X (Ico 0 T_star)) (hX_nn : ∀ t ∈ Ico 0 T_star, 0 ≤ X t)
    (hX_quad : ∀ t ∈ Ico 0 T_star, X t ≤ a + b * (X t) ^ 2) (hX0 : X 0 ≤ 2 * a) :
    ∀ t ∈ Ico 0 T_star, X t ≤ 2 * a / (1 + Real.sqrt (1 - 4 * a * b)) ∧ X t ≤ 2 * a := by
  let r₁ : ℝ := 2 * a / (1 + Real.sqrt (1 - 4 * a * b))
  have hs_pos : 0 < Real.sqrt (1 - 4 * a * b) := Real.sqrt_pos.mpr (sub_pos.mpr h4)
  by_cases ha0 : a = 0
  · subst ha0
    let M : ℝ := 1 / (2 * max 1 b); have hM_pos : 0 < M := by positivity
    have hbM : b * M ≤ 1 / 2 := by
      dsimp [M]; rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [le_max_right (1 : ℝ) b]
    have h_zero : ∀ t ∈ Ico 0 T_star, X t ≤ M → X t = 0 := fun t ht hXtM ↦ by
      have h1 : X t ≤ (1 / 2 : ℝ) * X t := (hX_quad t ht).trans (by
        rw [zero_add, sq, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hXtM hb).trans hbM)
          (hX_nn t ht))
      exact le_antisymm (by linarith) (hX_nn t ht)
    have h_all := le_half_of_continuousOn_Ico_of_forall_le_imp_le_half hT hX_cont hM_pos
      (by linarith [le_antisymm (by simpa using hX0) (hX_nn 0 ⟨le_rfl, hT⟩), hM_pos])
      fun t ht hτM ↦ by rw [h_zero t ht (hτM t ⟨ht.1, le_rfl⟩)]; positivity
    exact fun t ht ↦ by simp [h_zero t ht ((h_all t ht).trans (half_le_self hM_pos.le))]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hr₁_lt : r₁ < 2 * a := div_lt_self (by positivity) (by linarith)
    have h_all := le_of_continuousOn_Ico_of_forall_le_imp_le hT hX_cont hr₁_lt
      ((le_quadratic_root_of_le_add_mul_sq ha hb h4 (hX_quad 0 ⟨le_rfl, hT⟩) hX0).trans_lt hr₁_lt)
      fun t ht hτ ↦ le_quadratic_root_of_le_add_mul_sq ha hb h4 (hX_quad t ht) (hτ t ⟨ht.1, le_rfl⟩)
    exact fun t ht ↦ ⟨h_all t ht, (h_all t ht).trans hr₁_lt.le⟩

/-! ### Section 6: standard Lean axioms Non-Vacuity Witnesses and Sharpness Counterexamples -/

private lemma eqOn_timeWeight_rpow_one_fourth {t : ℝ} (ht : t ≤ 1) :
    EqOn (fun τ ↦ (timeWeight τ) ^ ((1 / 4 : ℝ) * 4) * (τ ^ (-1 / 4 : ℝ)) ^ (4 : ℝ))
      (fun _ ↦ (1 : ℝ)) (Ioo 0 t) := fun _ hτ ↦ by
  dsimp only; rw [show (1 / 4 : ℝ) * 4 = 1 by norm_num, timeWeight_of_le_one (hτ.2.le.trans ht),
    Real.rpow_one, ← Real.rpow_mul hτ.1.le, show (-1 / 4 : ℝ) * 4 = -1 by norm_num,
    Real.rpow_neg_one, mul_inv_cancel₀ hτ.1.ne']

/-- **Active witness for `\label{v.24}`** (`q = 4`, `s = 1 / 4`, `h τ = τ ^ (-1 / 4)`). -/
theorem weightedSplitting_witness_rpow {ε : ℝ} (hε : 0 < ε) :
    let q : ℝ := 4; let s : ℝ := 1 / 4; let q' : ℝ := q / (q - 1)
    let h : ℝ → ℝ := fun τ ↦ τ ^ (-1 / 4 : ℝ)
    1 < q ∧ 0 ≤ s ∧ s * q' < 1 ∧
      IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 1) volume ∧
      (∫ τ in Ioo 0 1, (timeWeight τ) ^ (s * q) * (h τ) ^ q) = 1 ∧ (∫ τ in Ioo 0 1, h τ) = 4 / 3 ∧
      (∫ τ in Ioo 0 1, h τ) ≤ (ε / (1 - s * q')) * 1 + (1 / (q * (ε * q') ^ (q - 1))) *
        ∫ τ in Ioo 0 1, (timeWeight τ) ^ (s * q) * (h τ) ^ q := by
  intro q s q' h
  have h_int1 : IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 1) volume :=
    (integrableOn_const (hs := by simp)).congr_fun (eqOn_timeWeight_rpow_one_fourth le_rfl).symm
      measurableSet_Ioo
  refine ⟨by norm_num [q], by norm_num [s], by norm_num [s, q, q'], h_int1, ?_, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo (eqOn_timeWeight_rpow_one_fourth le_rfl),
      setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one,
      smul_eq_mul, mul_one]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), Real.one_rpow]; norm_num
  · exact setIntegral_le_mul_add_mul_setIntegral_timeWeight_of_one_le (h := h) (q := q) (s := s)
      (t := 1) (ε := ε) (by norm_num [q]) (by norm_num [s]) (by norm_num [s, q]) le_rfl hε
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := -1 / 4) (by norm_num))).congr_set_ae
        Ioo_ae_eq_Ioc).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦ Real.rpow_nonneg hτ.1.le _) h_int1

/-- **Sharpness of small-time factor `max t (t ^ (1 - s * q'))` for `t < 1`.** -/
theorem weightedSplitting_counterexample_small_time :
    let q : ℝ := 4; let s : ℝ := 1 / 4; let q' : ℝ := q / (q - 1)
    let t : ℝ := 1 / 16; let ε : ℝ := 1; let h : ℝ → ℝ := fun τ ↦ τ ^ (-1 / 4 : ℝ)
    (ε / (1 - s * q')) * t + (1 / (q * (ε * q') ^ (q - 1))) *
      (∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q) < ∫ τ in Ioo 0 t, h τ := by
  intro q s q' t ε h
  rw [show (∫ τ in Ioo 0 t, (timeWeight τ) ^ (s * q) * (h τ) ^ q) = 1 / 16 by
      rw [setIntegral_congr_fun measurableSet_Ioo (eqOn_timeWeight_rpow_one_fourth (by norm_num
          [t])), setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by norm_num [t]), smul_eq_mul, mul_one],
    show (∫ τ in Ioo 0 t, h τ) = 1 / 6 by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num [t]),
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), show (-1 / 4 : ℝ) + 1 =
        3 / 4 by norm_num, show t = 1 / 16 by rfl, show (1 / 16 : ℝ) ^ (3 / 4 : ℝ) = 1 / 8 by
          rw [show (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num]; norm_num]
  norm_num [q, s, q', t, ε]

/-- **Sharpness of `s * q' < 1`** (`q = 2`, `s = 1`, `h τ = τ⁻¹`). -/
theorem weightedSplitting_counterexample_exponent_ge_one :
    let q : ℝ := 2; let s : ℝ := 1; let q' : ℝ := q / (q - 1); let h : ℝ → ℝ := fun τ ↦ τ⁻¹
    1 ≤ s * q' ∧ IntegrableOn (fun τ ↦ (timeWeight τ) ^ (s * q) * (h τ) ^ q) (Ioo 0 1) volume ∧
      ¬ IntegrableOn h (Ioo 0 1) volume := by
  intro q s q' h
  refine ⟨by norm_num [s, q, q'], (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).congr_fun
    (fun τ hτ ↦ Eq.symm (by dsimp [q, s, h]; rw [show (1 : ℝ) * 2 = 2 by norm_num,
      timeWeight_of_le_one hτ.2.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_natCast, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hτ.1.ne')])) measurableSet_Ioo,
    fun hint ↦ ?_⟩
  let I : ℝ := ∫ τ in Ioo (0 : ℝ) 1, h τ; let δ : ℝ := Real.exp (-(I + 1))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt : δ < 1 := Real.exp_lt_one_iff.mpr (by
    linarith [show 0 ≤ I from setIntegral_nonneg measurableSet_Ioo fun _ hτ ↦
      inv_nonneg.mpr hτ.1.le])
  have hle : (∫ τ in Ioo δ 1, h τ) ≤ I := setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hτ ↦ inv_nonneg.mpr hτ.1.le)
    (Eventually.of_forall (Ioo_subset_Ioo_left hδ_pos.le))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ hτ ↦ by
    rw [uIcc_of_le hδ_lt.le] at hτ; exact Real.hasDerivAt_log (hδ_pos.trans_le hτ.1).ne')
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ_lt.le).mpr
      (hint.mono_set (Ioo_subset_Ioo_left hδ_pos.le)))
  rw [intervalIntegral.integral_of_le hδ_lt.le, integral_Ioc_eq_integral_Ioo, Real.log_one,
    Real.log_exp] at hFTC; linarith

/-- **Active equality witness for `\label{propp3}`.** -/
theorem transportODE_exp_witness {ν t : ℝ} (ht : 0 ≤ t) :
    let z : ℝ → ℝ := fun τ ↦ Real.exp (-ν * τ)
    0 ∈ Icc 0 t ∧ ContinuousOn z (Icc 0 t) ∧ (∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ z τ) ∧
      (∀ τ ∈ Ioo 0 t, deriv z τ + ν * z τ = 0) ∧
      |z t| = |z 0| * Real.exp (-ν * t + 0 * ∫ _τ in Ioo 0 t, (0 : ℝ)) := by
  intro z; refine ⟨⟨le_rfl, ht⟩, Continuous.continuousOn (by fun_prop), fun _ _ ↦ by fun_prop,
    fun τ _ ↦ ?_, by simp [z, abs_of_pos (Real.exp_pos _)]⟩
  rw [(by convert ((hasDerivAt_id' τ).const_mul (-ν)).exp using 1; ring :
    HasDerivAt z (-ν * z τ) τ).deriv]; ring

/-- **Sharpness of `4 * a * b < 1` in quadratic absorption.** -/
theorem bootstrap_counterexample_without_smallness :
    let X : ℝ → ℝ := fun τ ↦ (1 - τ)⁻¹
    ContinuousOn X (Ico 0 1) ∧ (∀ τ ∈ Ico 0 1, 0 ≤ X τ) ∧
      (∀ τ ∈ Ico 0 1, X τ ≤ 1 + 1 * (X τ) ^ 2) ∧ X 0 ≤ 2 * 1 ∧
      ¬ (∀ τ ∈ Ico 0 1, X τ ≤ 2 * 1) := by
  intro X; refine ⟨continuousOn_inv₀.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hτ ↦ sub_ne_zero.mpr hτ.2.ne'),
    fun _ hτ ↦ inv_nonneg.mpr (sub_nonneg.mpr hτ.2.le), fun τ _ ↦ ?_, by norm_num [X],
    fun hle ↦ by have h34 := hle (3 / 4) ⟨by norm_num, by norm_num⟩; norm_num [X] at h34⟩
  rcases le_total (X τ) 1 <;> nlinarith [sq_nonneg (X τ), sq_nonneg (X τ - 1)]

end MeasureTheory

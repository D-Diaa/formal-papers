/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Aumann Interval Integrals and Strongly Convex Set-Valued Functions

This module develops foundational results for Aumann interval integrals of set-valued maps in
real normed spaces, closed-convex Minkowski ball cancellation (Rådström cancellation), and the
Hermite–Hadamard inequalities for strongly convex set-valued functions:

1. **Aumann interval integral**: `Set.aumannIntervalIntegral F a b` as the set of Bochner
   interval integrals `∫ x in a..b, f x` over interval-integrable selections `f` with
   `f x ∈ F x` on `Set.Ioo (min a b) (max a b)`, together with monotonicity, congruence,
   nonemptiness, endpoint reversal, affine parametrization on `[0, 1]`, and reciprocal
   substitution `x ↦ x⁻¹` on intervals away from `0`.
2. **Closed-convex interval mean values & Rådström ball cancellation**:
   `Convex.intervalIntegral_mem_of_isClosed` and `Set.add_closedBall_subset_add_closedBall_iff`,
   showing that `A + r • Metric.closedBall 0 1 ⊆ C + r • Metric.closedBall 0 1 ↔ A ⊆ C` whenever
   `C` is closed and convex and `0 ≤ r`.
3. **Strongly convex set-valued maps & Hermite–Hadamard inequalities**:
   `Set.IsStronglyConvexSetValuedOn`, `Set.IsStronglyMidConvexSetValuedOn`, closed-value
   convexity, and the midpoint and endpoint Hermite–Hadamard inclusions of Nikodem, Sánchez, and
   Sánchez (2014).

## Main declarations

* `Set.aumannIntervalIntegral`, `Set.mem_aumannIntervalIntegral_iff`,
  `Set.aumannIntervalIntegral_congr`, `Set.aumannIntervalIntegral_mono`,
  `Set.aumannIntervalIntegral_nonempty`, `Set.aumannIntervalIntegral_symm`,
  `Set.aumannIntervalIntegral_comp_affine`, `Set.aumannIntervalIntegral_comp_inv`
* `Convex.intervalIntegral_mem_of_isClosed`
* `Set.subset_of_add_closedBall_subset`, `Set.add_closedBall_subset_add_closedBall_iff`
* `Set.IsStronglyConvexSetValuedOn`, `Set.isStronglyConvexSetValuedOn_iff`,
  `Set.IsStronglyMidConvexSetValuedOn`, `Set.isStronglyMidConvexSetValuedOn_iff`,
  `Set.IsStronglyConvexSetValuedOn.convex_apply`,
  `Set.IsStronglyConvexSetValuedOn.hermiteHadamard_midpoint`,
  `Set.IsStronglyConvexSetValuedOn.hermiteHadamard_endpoints`
-/

public section

open MeasureTheory Set
open scoped Pointwise Interval

namespace Convex

/-- If `s` is closed and convex, `a < b`, and `f : ℝ → Y` is interval-integrable on `a..b` with
`f x ∈ s` for all `x ∈ Set.Ioo a b`, then `(b - a)⁻¹ • ∫ x in a..b, f x ∈ s`. -/
theorem intervalIntegral_mem_of_isClosed {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {s : Set Y} (hs : Convex ℝ s) (hsc : IsClosed s) {a b : ℝ} (hab : a < b)
    {f : ℝ → Y} (hf_int : IntervalIntegrable f volume a b) (hf_mem : ∀ x ∈ Ioo a b, f x ∈ s) :
    (b - a)⁻¹ • ∫ x in a..b, f x ∈ s := by
  have h_pos : 0 < b - a := sub_pos.mpr hab
  have h_meas_ne_zero : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr h_pos).ne'
  have h_meas_ne_top : volume (Ioo a b) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have h_avg : (⨍ x in Ioo a b, f x) ∈ s := by
    refine hs.set_average_mem hsc h_meas_ne_zero h_meas_ne_top ?_
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hf_int)
    exact (ae_restrict_mem measurableSet_Ioo).mono hf_mem
  rw [setAverage_eq, Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal h_pos.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le] at h_avg
  exact h_avg

end Convex

namespace Set

section ClosedBallCancellation

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Rådström closed-ball cancellation: if `C` is closed and convex and `0 ≤ r`, then
`A + r • Metric.closedBall 0 1 ⊆ C + r • Metric.closedBall 0 1` implies `A ⊆ C`. -/
theorem subset_of_add_closedBall_subset {A C : Set Y} (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {r : ℝ} (hr : 0 ≤ r)
    (hsub : A + r • Metric.closedBall (0 : Y) 1 ⊆ C + r • Metric.closedBall (0 : Y) 1) :
    A ⊆ C := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · intro a ha
    have ha0 : a + (0 : ℝ) • (0 : Y) ∈ A + (0 : ℝ) • Metric.closedBall (0 : Y) 1 :=
      add_mem_add ha ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    rcases hsub ha0 with ⟨c, hc, _, ⟨w, _, rfl⟩, hca⟩
    have hca' : c = a := by simpa using hca
    rwa [← hca']
  · intro a ha
    by_contra haC
    obtain ⟨ℓ, u, hua, hCu⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed haC
    set ε : ℝ := (u - ℓ a) / (2 * r)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hua) (mul_pos two_pos hr_pos)
    let ℓ' : Y →L[ℝ] ℝ := ℓ
    obtain ⟨x, hx_norm, hx_lt⟩ :=
      ContinuousLinearMap.exists_lt_apply_of_lt_opNorm ℓ' (sub_lt_self _ hε_pos)
    let v : Y := if 0 ≤ ℓ x then -x else x
    have hv_mem : v ∈ Metric.closedBall (0 : Y) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [v]
      split_ifs <;> simp [hx_norm.le]
    have hℓv : ℓ v < -(‖ℓ‖ - ε) := by
      rw [Real.norm_eq_abs] at hx_lt
      dsimp [v]
      split_ifs with h0
      · rw [abs_of_nonneg h0] at hx_lt
        rw [map_neg]
        linarith
      · push Not at h0
        rw [abs_of_neg h0] at hx_lt
        linarith
    have h_in : a + r • v ∈ C + r • Metric.closedBall (0 : Y) 1 :=
      hsub (add_mem_add ha ⟨v, hv_mem, rfl⟩)
    rcases h_in with ⟨c, hc, _, ⟨w, hw, rfl⟩, heq⟩
    have hw_norm : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hℓw : -‖ℓ‖ ≤ ℓ w := by
      have h1 : |ℓ w| ≤ ‖ℓ‖ := by
        calc |ℓ w| ≤ ‖ℓ‖ * ‖w‖ := ℓ.le_opNorm w
          _ ≤ ‖ℓ‖ * 1 := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg ℓ)
          _ = ‖ℓ‖ := mul_one _
      exact (abs_le.mp h1).1
    have h_apply := congrArg ℓ heq
    simp only [map_add, map_smul, smul_eq_mul] at h_apply
    have hCu_c : u < ℓ c := hCu c hc
    have hrε : r * ε = (u - ℓ a) / 2 := by
      dsimp [ε]
      field_simp [hr_pos.ne']
    nlinarith

/-- Equivalence form of Rådström closed-ball cancellation for closed convex sets `C`. -/
@[simp]
theorem add_closedBall_subset_add_closedBall_iff {A C : Set Y} (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) {r : ℝ} (hr : 0 ≤ r) :
    A + r • Metric.closedBall (0 : Y) 1 ⊆ C + r • Metric.closedBall (0 : Y) 1 ↔ A ⊆ C :=
  ⟨subset_of_add_closedBall_subset hC_conv hC_closed hr,
    fun h ↦ add_subset_add_right h⟩

end ClosedBallCancellation

section AumannIntegral

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Aumann interval integral of a set-valued map `F : ℝ → Set Y` over `a..b`, defined as
the set of Bochner interval integrals `∫ x in a..b, f x` of all interval-integrable selections
`f` satisfying `f x ∈ F x` for every `x ∈ Set.Ioo (min a b) (max a b)`. -/
def aumannIntervalIntegral (F : ℝ → Set Y) (a b : ℝ) : Set Y :=
  {y : Y | ∃ f : ℝ → Y, IntervalIntegrable f volume a b ∧
    (∀ x ∈ Ioo (min a b) (max a b), f x ∈ F x) ∧ ∫ x in a..b, f x = y}

/-- Membership characterization for `Set.aumannIntervalIntegral`. -/
@[simp]
theorem mem_aumannIntervalIntegral_iff {F : ℝ → Set Y} {a b : ℝ} {y : Y} :
    y ∈ aumannIntervalIntegral F a b ↔
      ∃ f : ℝ → Y, IntervalIntegrable f volume a b ∧
        (∀ x ∈ Ioo (min a b) (max a b), f x ∈ F x) ∧ ∫ x in a..b, f x = y :=
  Iff.rfl

/-- Congruence of Aumann interval integrals under pointwise set equality on
`Set.Ioo (min a b) (max a b)`. -/
theorem aumannIntervalIntegral_congr {F G : ℝ → Set Y} {a b : ℝ}
    (h : ∀ x ∈ Ioo (min a b) (max a b), F x = G x) :
    aumannIntervalIntegral F a b = aumannIntervalIntegral G a b := by
  ext y
  simp only [mem_aumannIntervalIntegral_iff]
  constructor
  · rintro ⟨f, hf_int, hf_mem, rfl⟩
    exact ⟨f, hf_int, fun x hx ↦ h x hx ▸ hf_mem x hx, rfl⟩
  · rintro ⟨f, hf_int, hf_mem, rfl⟩
    exact ⟨f, hf_int, fun x hx ↦ (h x hx).symm ▸ hf_mem x hx, rfl⟩

/-- Monotonicity of Aumann interval integrals under pointwise inclusion on
`Set.Ioo (min a b) (max a b)`. -/
theorem aumannIntervalIntegral_mono {F G : ℝ → Set Y} {a b : ℝ}
    (h : ∀ x ∈ Ioo (min a b) (max a b), F x ⊆ G x) :
    aumannIntervalIntegral F a b ⊆ aumannIntervalIntegral G a b := by
  rintro y ⟨f, hf_int, hf_mem, rfl⟩
  exact ⟨f, hf_int, fun x hx ↦ h x hx (hf_mem x hx), rfl⟩

/-- Nonemptiness of the Aumann interval integral whenever an interval-integrable selection
exists. -/
theorem aumannIntervalIntegral_nonempty {F : ℝ → Set Y} {a b : ℝ} {f : ℝ → Y}
    (hf_int : IntervalIntegrable f volume a b)
    (hf_mem : ∀ x ∈ Ioo (min a b) (max a b), f x ∈ F x) :
    (aumannIntervalIntegral F a b).Nonempty :=
  ⟨∫ x in a..b, f x, f, hf_int, hf_mem, rfl⟩

/-- Reversing the endpoints negates the Aumann interval integral. -/
theorem aumannIntervalIntegral_symm (F : ℝ → Set Y) (a b : ℝ) :
    aumannIntervalIntegral F b a = -aumannIntervalIntegral F a b := by
  ext y
  simp only [mem_aumannIntervalIntegral_iff, mem_neg, min_comm b a, max_comm b a]
  constructor
  · rintro ⟨f, hf_int, hf_mem, rfl⟩
    refine ⟨f, hf_int.symm, hf_mem, ?_⟩
    rw [intervalIntegral.integral_symm]
  · rintro ⟨f, hf_int, hf_mem, hy⟩
    refine ⟨f, hf_int.symm, hf_mem, ?_⟩
    rw [intervalIntegral.integral_symm, hy, neg_neg]

/-- Affine change of variables on `[0, 1]`: for `a < b`,
`(b - a)⁻¹ • aumannIntervalIntegral F a b` coincides with the Aumann interval integral of
`fun t ↦ F (t * a + (1 - t) * b)` over `0..1`. -/
theorem aumannIntervalIntegral_comp_affine (F : ℝ → Set Y) {a b : ℝ} (hab : a < b) :
    (b - a)⁻¹ • aumannIntervalIntegral F a b =
      aumannIntervalIntegral (fun t ↦ F (t * a + (1 - t) * b)) 0 1 := by
  have hab_ne : a - b ≠ 0 := by linarith
  have h_aff : ∀ t : ℝ, t * a + (1 - t) * b = (a - b) * t + b := fun t ↦ by ring
  ext y
  simp only [mem_smul_set, mem_aumannIntervalIntegral_iff]
  constructor
  · rintro ⟨_, ⟨f, hf_int, hf_mem, rfl⟩, rfl⟩
    refine ⟨fun t ↦ f (t * a + (1 - t) * b), ?_, ?_, ?_⟩
    · have hsub : IntervalIntegrable (fun u ↦ f (u + b)) volume 0 (a - b) := by
        simpa using hf_int.symm.comp_add_right b
      have hmul : IntervalIntegrable (fun t ↦ f ((a - b) * t + b)) volume 0 1 := by
        have h0 := hsub.comp_mul_left (c := a - b)
        rwa [zero_div, div_self hab_ne] at h0
      simpa [h_aff] using hmul
    · intro t ht
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      rw [min_eq_left hab.le, max_eq_right hab.le] at hf_mem
      apply hf_mem
      exact ⟨by nlinarith [ht.1, ht.2, hab], by nlinarith [ht.1, ht.2, hab]⟩
    · simp_rw [h_aff]
      rw [intervalIntegral.integral_comp_mul_add f hab_ne b]
      have h0 : (a - b) * 0 + b = b := by ring
      have h1 : (a - b) * 1 + b = a := by ring
      rw [h0, h1, intervalIntegral.integral_symm, smul_neg, ← neg_smul, ← inv_neg, neg_sub]
  · rintro ⟨g, hg_int, hg_mem, rfl⟩
    let f : ℝ → Y := fun x ↦ g ((a - b)⁻¹ * (x - b))
    refine ⟨∫ x in a..b, f x, ⟨f, ?_, ?_, rfl⟩, ?_⟩
    · have hmul : IntervalIntegrable (fun u ↦ g ((a - b)⁻¹ * u)) volume 0 (a - b) := by
        have h0 := hg_int.comp_mul_left (c := (a - b)⁻¹)
        simpa [inv_inv, hab_ne] using h0
      have hadd := hmul.symm.comp_add_right (-b)
      have hba : a - b - -b = a := by ring
      have hbb : (0 : ℝ) - -b = b := by ring
      rw [hba, hbb] at hadd
      simpa [f, sub_eq_add_neg] using hadd
    · intro x hx
      rw [min_eq_left hab.le, max_eq_right hab.le] at hx
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hg_mem
      set t : ℝ := (a - b)⁻¹ * (x - b)
      have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
        have h_ab_neg : a - b < 0 := sub_neg.mpr hab
        have h_inv_neg : (a - b)⁻¹ < 0 := inv_lt_zero.mpr h_ab_neg
        constructor
        · dsimp [t]
          exact mul_pos_of_neg_of_neg h_inv_neg (sub_neg.mpr hx.2)
        · dsimp [t]
          have h1 : x - b > a - b := sub_lt_sub_right hx.1 b
          calc (a - b)⁻¹ * (x - b) < (a - b)⁻¹ * (a - b) :=
                mul_lt_mul_of_neg_left h1 h_inv_neg
            _ = 1 := inv_mul_cancel₀ hab_ne
      have h_back : t * a + (1 - t) * b = x := by
        dsimp [t]
        calc ((a - b)⁻¹ * (x - b)) * a + (1 - (a - b)⁻¹ * (x - b)) * b
            = ((a - b) * (a - b)⁻¹) * (x - b) + b := by ring
          _ = 1 * (x - b) + b := by rw [mul_inv_cancel₀ hab_ne]
          _ = x := by ring
      simpa [f, h_back] using hg_mem t ht_mem
    · have hf_eq : ∀ x : ℝ, f x = g ((a - b)⁻¹ * x + (-(a - b)⁻¹ * b)) := fun x ↦ by
        dsimp [f]; ring_nf
      simp_rw [hf_eq]
      rw [intervalIntegral.integral_comp_mul_add g (inv_ne_zero hab_ne) (-(a - b)⁻¹ * b),
        inv_inv]
      have ha_pt : (a - b)⁻¹ * a + -(a - b)⁻¹ * b = 1 := by
        calc (a - b)⁻¹ * a + -(a - b)⁻¹ * b = (a - b)⁻¹ * (a - b) := by ring
          _ = 1 := inv_mul_cancel₀ hab_ne
      have hb_pt : (a - b)⁻¹ * b + -(a - b)⁻¹ * b = 0 := by ring
      rw [ha_pt, hb_pt, intervalIntegral.integral_symm, smul_neg, ← neg_smul, neg_sub,
        inv_smul_smul₀ (sub_pos.mpr hab).ne']

private lemma inv_lt_inv_of_neg {x y : ℝ} (hy : y < 0) (hxy : x < y) : y⁻¹ < x⁻¹ := by
  have h1 : (-x)⁻¹ < (-y)⁻¹ := inv_strictAnti₀ (neg_pos.mpr hy) (neg_lt_neg hxy)
  simpa [inv_neg] using h1

/-- Reciprocal substitution for Aumann interval integrals: if `a ≤ b` and `0 ∉ Set.Icc a b`,
then `aumannIntervalIntegral (fun t ↦ F t⁻¹) b⁻¹ a⁻¹` equals
`aumannIntervalIntegral (fun x ↦ (x ^ 2)⁻¹ • F x) a b`. -/
theorem aumannIntervalIntegral_comp_inv (F : ℝ → Set Y) {a b : ℝ} (hab : a ≤ b)
    (h0 : (0 : ℝ) ∉ Icc a b) :
    aumannIntervalIntegral (fun t ↦ F t⁻¹) b⁻¹ a⁻¹ =
      aumannIntervalIntegral (fun x ↦ (x ^ 2)⁻¹ • F x) a b := by
  have hx_ne : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx hxz ↦ h0 (hxz ▸ hx)
  have hinv_le : b⁻¹ ≤ a⁻¹ := by
    rcases lt_or_gt_of_ne (hx_ne a (left_mem_Icc.mpr hab)) with ha_neg | ha_pos
    · have hb_neg : b < 0 := by
        by_contra hb_nonneg
        push Not at hb_nonneg
        exact h0 ⟨ha_neg.le, hb_nonneg⟩
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (inv_lt_inv_of_neg hb_neg hlt).le
    · exact inv_anti₀ ha_pos hab
  have h_deriv : ∀ x ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(x ^ 2)⁻¹) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact hasDerivAt_inv (hx_ne x hx)
  have h_cont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (uIcc a b) :=
    fun x hx ↦ (h_deriv x hx).continuousAt.continuousWithinAt
  have h_nonpos : ∀ x ∈ Ioo (min a b) (max a b), -(x ^ 2)⁻¹ ≤ 0 := by
    intro x _
    exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))
  ext y
  simp only [mem_aumannIntervalIntegral_iff]
  constructor
  · rintro ⟨g, hg_int, hg_mem, rfl⟩
    refine ⟨fun x ↦ (x ^ 2)⁻¹ • g x⁻¹, ?_, ?_, ?_⟩
    · have h1 := (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
        (g := g) h_cont (fun x hx ↦ h_deriv x (Ioo_subset_Icc_self hx)) h_nonpos).mpr hg_int.symm
      convert h1.neg using 1
      ext x
      simp [neg_smul]
    · intro x hx
      rw [min_eq_left hab, max_eq_right hab] at hx
      rw [min_eq_left hinv_le, max_eq_right hinv_le] at hg_mem
      refine ⟨g x⁻¹, ?_, rfl⟩
      have h_mem_inv : g x⁻¹ ∈ F x⁻¹⁻¹ := by
        apply hg_mem x⁻¹
        rcases lt_or_gt_of_ne (hx_ne a (left_mem_Icc.mpr hab)) with ha_neg | ha_pos
        · have hb_neg : b < 0 := by
            by_contra hb_nonneg
            push Not at hb_nonneg
            exact h0 ⟨ha_neg.le, hb_nonneg⟩
          have hx_neg : x < 0 := lt_trans hx.2 hb_neg
          exact ⟨inv_lt_inv_of_neg hb_neg hx.2, inv_lt_inv_of_neg hx_neg hx.1⟩
        · have hx_pos : 0 < x := lt_trans ha_pos hx.1
          exact ⟨inv_strictAnti₀ hx_pos hx.2, inv_strictAnti₀ ha_pos hx.1⟩
      rwa [inv_inv] at h_mem_inv
    · have h_sub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
        (g := g) h_cont (fun x hx ↦ h_deriv x (Ioo_subset_Icc_self hx)) h_nonpos
      simp only [Function.comp_def, neg_smul, intervalIntegral.integral_neg] at h_sub
      rw [intervalIntegral.integral_symm b⁻¹ a⁻¹] at h_sub
      exact neg_inj.mp h_sub
  · rintro ⟨f, hf_int, hf_mem, rfl⟩
    refine ⟨fun t ↦ (t ^ 2)⁻¹ • f t⁻¹, ?_, ?_, ?_⟩
    · have h_sub_int : IntervalIntegrable (fun x ↦ -(x ^ 2)⁻¹ • ((x⁻¹ ^ 2)⁻¹ • f (x⁻¹)⁻¹))
          volume a b := by
        refine hf_int.neg.congr fun x hx ↦ ?_
        rw [uIoc_of_le hab] at hx
        have hxn : x ≠ 0 := hx_ne x (Ioc_subset_Icc_self hx)
        simp [inv_inv, hxn]
      exact ((intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonpos
        (g := fun t ↦ (t ^ 2)⁻¹ • f t⁻¹) h_cont
        (fun x hx ↦ h_deriv x (Ioo_subset_Icc_self hx)) h_nonpos).mp h_sub_int).symm
    · intro t ht
      rw [min_eq_left hinv_le, max_eq_right hinv_le] at ht
      rw [min_eq_left hab, max_eq_right hab] at hf_mem
      have ht_inv_mem : t⁻¹ ∈ Ioo a b := by
        rcases lt_or_gt_of_ne (hx_ne a (left_mem_Icc.mpr hab)) with ha_neg | ha_pos
        · have hb_neg : b < 0 := by
            by_contra hb_nonneg
            push Not at hb_nonneg
            exact h0 ⟨ha_neg.le, hb_nonneg⟩
          have hb_inv_neg : b⁻¹ < 0 := inv_lt_zero.mpr hb_neg
          have ha_inv_neg : a⁻¹ < 0 := inv_lt_zero.mpr ha_neg
          have ht_neg : t < 0 := lt_trans ht.2 ha_inv_neg
          refine ⟨?_, ?_⟩
          · simpa using inv_lt_inv_of_neg ha_inv_neg ht.2
          · simpa using inv_lt_inv_of_neg ht_neg ht.1
        · have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
          have hb_inv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
          have ht_pos : 0 < t := lt_trans hb_inv_pos ht.1
          refine ⟨?_, ?_⟩
          · simpa using inv_strictAnti₀ ht_pos ht.2
          · simpa using inv_strictAnti₀ hb_inv_pos ht.1
      rcases hf_mem t⁻¹ ht_inv_mem with ⟨y₀, hy₀, h_eq⟩
      have ht_ne : t ≠ 0 := by
        intro htz
        rw [htz, inv_zero] at ht_inv_mem
        exact h0 (Ioo_subset_Icc_self ht_inv_mem)
      have h_pow : (t ^ 2)⁻¹ * ((t⁻¹) ^ 2)⁻¹ = 1 := by
        field_simp [ht_ne]
      have h_val : (t ^ 2)⁻¹ • f t⁻¹ = y₀ := by
        calc (t ^ 2)⁻¹ • f t⁻¹ = (t ^ 2)⁻¹ • (((t⁻¹) ^ 2)⁻¹ • y₀) := by rw [← h_eq]
          _ = ((t ^ 2)⁻¹ * ((t⁻¹) ^ 2)⁻¹) • y₀ := smul_smul _ _ _
          _ = y₀ := by rw [h_pow, one_smul]
      dsimp only
      rwa [h_val]
    · have h_sub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
        (g := fun t ↦ (t ^ 2)⁻¹ • f t⁻¹) h_cont
        (fun x hx ↦ h_deriv x (Ioo_subset_Icc_self hx)) h_nonpos
      simp only [Function.comp_def, neg_smul, intervalIntegral.integral_neg] at h_sub
      rw [intervalIntegral.integral_symm b⁻¹ a⁻¹] at h_sub
      have h_congr : (∫ x in a..b, (x ^ 2)⁻¹ • ((x⁻¹ ^ 2)⁻¹ • f x⁻¹⁻¹)) =
          ∫ x in a..b, f x := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hab] at hx
        have hxn : x ≠ 0 := hx_ne x hx
        simp [inv_inv, hxn]
      rw [h_congr] at h_sub
      exact (neg_inj.mp h_sub).symm

end AumannIntegral

section StronglyConvexSetValued

/-- A set-valued function `F : X → Set Y` on a subset `D ⊆ X` of a real normed space is
*strongly convex with modulus `c`* if for all `x, y ∈ D` and `t ∈ [0, 1]`,
`t • F y + (1 - t) • F x + (c * t * (1 - t) * ‖x - y‖ ^ 2) • Metric.closedBall 0 1 ⊆`
`F (t • y + (1 - t) • x)`. -/
def IsStronglyConvexSetValuedOn {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Set Y) (D : Set X) (c : ℝ) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ D → y ∈ D → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    t • F y + (1 - t) • F x +
      (c * t * (1 - t) * ‖x - y‖ ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
      F (t • y + (1 - t) • x)

/-- Unfolding lemma for `Set.IsStronglyConvexSetValuedOn`. -/
@[simp]
theorem isStronglyConvexSetValuedOn_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} {D : Set X} {c : ℝ} :
    IsStronglyConvexSetValuedOn F D c ↔
      ∀ ⦃x y : X⦄, x ∈ D → y ∈ D → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        t • F y + (1 - t) • F x +
          (c * t * (1 - t) * ‖x - y‖ ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
          F (t • y + (1 - t) • x) :=
  Iff.rfl

/-- A set-valued function `F : X → Set Y` on `D ⊆ X` is *strongly mid-convex with modulus `c`* if
for all `x, y ∈ D`,
`(1 / 2 : ℝ) • (F y + F x) + ((c / 4) * ‖x - y‖ ^ 2) • Metric.closedBall 0 1 ⊆`
`F ((1 / 2 : ℝ) • (x + y))`. -/
def IsStronglyMidConvexSetValuedOn {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (F : X → Set Y) (D : Set X) (c : ℝ) : Prop :=
  ∀ ⦃x y : X⦄, x ∈ D → y ∈ D →
    (1 / 2 : ℝ) • (F y + F x) +
      ((c / 4) * ‖x - y‖ ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
      F ((1 / 2 : ℝ) • (x + y))

/-- Unfolding lemma for `Set.IsStronglyMidConvexSetValuedOn`. -/
@[simp]
theorem isStronglyMidConvexSetValuedOn_iff {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} {D : Set X} {c : ℝ} :
    IsStronglyMidConvexSetValuedOn F D c ↔
      ∀ ⦃x y : X⦄, x ∈ D → y ∈ D →
        (1 / 2 : ℝ) • (F y + F x) +
          ((c / 4) * ‖x - y‖ ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
          F ((1 / 2 : ℝ) • (x + y)) :=
  Iff.rfl

/-- Every strongly convex set-valued map has convex values at points of `D`. -/
theorem IsStronglyConvexSetValuedOn.convex_apply {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Y} {D : Set X} {c : ℝ} (hF : IsStronglyConvexSetValuedOn F D c)
    {x : X} (hx : x ∈ D) : Convex ℝ (F x) := by
  intro u hu v hv a b ha hb hab
  have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have h_sub := hF hx hx ha_mem
  have h1m : 1 - a = b := by linarith
  have hpt : a • x + (1 - a) • x = x := by
    rw [← add_smul, add_sub_cancel, one_smul]
  rw [hpt, h1m] at h_sub
  have h_in : a • u + b • v + (c * a * b * ‖x - x‖ ^ 2) • (0 : Y) ∈
      a • F x + b • F x + (c * a * b * ‖x - x‖ ^ 2) • Metric.closedBall (0 : Y) 1 :=
    add_mem_add (add_mem_add ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩)
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  simpa [smul_zero, add_zero] using h_sub h_in

/-- **Nikodem–Sánchez–Sánchez (2014) Midpoint Hermite–Hadamard Inequality**: if `F : ℝ → Set Y`
is strongly convex with modulus `c` on `Icc a b` (`a < b`) and `F ((a + b) / 2)` is closed, then
`(b - a)⁻¹ • aumannIntervalIntegral F a b + ((c / 12) * (b - a) ^ 2) • Metric.closedBall 0 1 ⊆`
`F ((a + b) / 2)`. -/
theorem IsStronglyConvexSetValuedOn.hermiteHadamard_midpoint {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : ℝ → Set Y} {a b c : ℝ}
    (hab : a < b) (hF : IsStronglyConvexSetValuedOn F (Icc a b) c)
    (hF_mid_closed : IsClosed (F ((a + b) / 2))) :
    (b - a)⁻¹ • aumannIntervalIntegral F a b +
      ((c / 12) * (b - a) ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
      F ((a + b) / 2) := by
  rw [aumannIntervalIntegral_comp_affine F hab]
  rintro _ ⟨_, ⟨g, hg_int, hg_mem, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  let h : ℝ → Y := fun t ↦ (1 / 2 : ℝ) • (g t + g (1 - t)) +
    ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) • w
  have hh_int : IntervalIntegrable h volume 0 1 := by
    have hg_rev : IntervalIntegrable (fun t ↦ g (1 - t)) volume 0 1 := by
      simpa using (hg_int.comp_sub_left 1).symm
    have h_poly : IntervalIntegrable
        (fun t : ℝ ↦ ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) • w) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) • w).intervalIntegrable 0 1
    exact ((hg_int.add hg_rev).smul (1 / 2 : ℝ)).add h_poly
  have hmid_mem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hh_mem : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∈ F ((a + b) / 2) := by
    intro t ht
    have h1t_mem : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht_ioo : t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) := by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact ht
    have h1t_ioo : 1 - t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1) := by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact h1t_mem
    set x₁ : ℝ := t * a + (1 - t) * b
    set x₂ : ℝ := (1 - t) * a + (1 - (1 - t)) * b
    have hx₁_mem : x₁ ∈ Icc a b := ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hx₂_mem : x₂ ∈ Icc a b := ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have h_sub := hF hx₂_mem hx₁_mem (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have h_mid_eq : (1 / 2 : ℝ) • x₁ + (1 - (1 / 2 : ℝ)) • x₂ = (a + b) / 2 := by
      dsimp [x₁, x₂]; ring
    have h_diff_sq : ‖x₂ - x₁‖ ^ 2 = (2 * t - 1) ^ 2 * (b - a) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      dsimp [x₁, x₂]; ring
    rw [h_mid_eq, h_diff_sq] at h_sub
    have h_in : (1 / 2 : ℝ) • g t + (1 - (1 / 2 : ℝ)) • g (1 - t) +
        (c * (1 / 2) * (1 - 1 / 2) * ((2 * t - 1) ^ 2 * (b - a) ^ 2)) • w ∈
        (1 / 2 : ℝ) • F x₁ + (1 - (1 / 2 : ℝ)) • F x₂ +
          (c * (1 / 2) * (1 - 1 / 2) * ((2 * t - 1) ^ 2 * (b - a) ^ 2)) •
            Metric.closedBall (0 : Y) 1 :=
      add_mem_add (add_mem_add ⟨g t, hg_mem t ht_ioo, rfl⟩
        ⟨g (1 - t), hg_mem (1 - t) h1t_ioo, rfl⟩) ⟨w, hw, rfl⟩
    convert h_sub h_in using 1
    dsimp [h]
    module
  have h_avg := (hF.convex_apply hmid_mem).intervalIntegral_mem_of_isClosed
    hF_mid_closed zero_lt_one hh_int hh_mem
  have h_eval : (1 - (0 : ℝ))⁻¹ • ∫ t in (0 : ℝ)..1, h t =
      (∫ t in (0 : ℝ)..1, g t) + ((c / 12) * (b - a) ^ 2) • w := by
    simp only [sub_zero, inv_one, one_smul]
    have hg_rev : IntervalIntegrable (fun t ↦ g (1 - t)) volume 0 1 := by
      simpa using (hg_int.comp_sub_left 1).symm
    have h_half_int : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) • (g t + g (1 - t)))
        volume 0 1 :=
      (hg_int.add hg_rev).smul (1 / 2 : ℝ)
    have h_poly : IntervalIntegrable
        (fun t : ℝ ↦ ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) • w) volume 0 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) • w).intervalIntegrable 0 1
    dsimp only [h]
    rw [intervalIntegral.integral_add h_half_int h_poly,
      intervalIntegral.integral_smul, intervalIntegral.integral_add hg_int hg_rev,
      intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero,
      intervalIntegral.integral_smul_const]
    have h_scal : (∫ t in (0 : ℝ)..1, (c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) =
        (c / 12) * (b - a) ^ 2 := by
      have h_antideriv : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ (c / 24) * (2 * u - 1) ^ 3 * (b - a) ^ 2)
            ((c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2) t := by
        intro t _
        have h1 : HasDerivAt (fun u : ℝ ↦ (2 * u - 1) ^ 3) (3 * (2 * t - 1) ^ 2 * 2) t := by
          have h_inner : HasDerivAt (fun u : ℝ ↦ 2 * u - 1) 2 t := by
            simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
          have h_comp := (hasDerivAt_pow 3 (2 * t - 1)).comp t h_inner
          norm_num at h_comp
          exact h_comp
        convert (h1.const_mul (c / 24)).mul_const ((b - a) ^ 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_antideriv
        ((by fun_prop : Continuous fun t : ℝ ↦
          (c / 4) * (2 * t - 1) ^ 2 * (b - a) ^ 2).intervalIntegrable 0 1)]
      ring
    rw [h_scal]
    module
  rwa [h_eval] at h_avg

/-- **Nikodem–Sánchez–Sánchez (2014) Endpoint Hermite–Hadamard Inequality**: if `F : ℝ → Set Y`
is strongly convex with modulus `c` on `Icc a b` (`a < b`), then
`(1 / 2 : ℝ) • (F a + F b) + ((c / 6) * (b - a) ^ 2) • Metric.closedBall 0 1 ⊆`
`(b - a)⁻¹ • aumannIntervalIntegral F a b`. -/
theorem IsStronglyConvexSetValuedOn.hermiteHadamard_endpoints {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : ℝ → Set Y} {a b c : ℝ}
    (hab : a < b) (hF : IsStronglyConvexSetValuedOn F (Icc a b) c) :
    (1 / 2 : ℝ) • (F a + F b) +
      ((c / 6) * (b - a) ^ 2) • Metric.closedBall (0 : Y) 1 ⊆
      (b - a)⁻¹ • aumannIntervalIntegral F a b := by
  rw [aumannIntervalIntegral_comp_affine F hab]
  rintro _ ⟨_, ⟨_, ⟨ua, hua, ub, hub, rfl⟩, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  let g : ℝ → Y := fun t ↦ t • ua + (1 - t) • ub + (c * t * (1 - t) * (b - a) ^ 2) • w
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t • ua) volume 0 1 :=
    (continuous_id'.smul continuous_const).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) • ub) volume 0 1 :=
    ((continuous_const.sub continuous_id').smul continuous_const).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun t : ℝ ↦ (c * t * (1 - t) * (b - a) ^ 2) • w) volume 0 1 :=
    ((((continuous_const.mul continuous_id').mul (continuous_const.sub continuous_id')).mul
      continuous_const).smul continuous_const).intervalIntegrable 0 1
  refine ⟨g, (h1.add h2).add h3, ?_, ?_⟩
  · intro t ht
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h_sub := hF (right_mem_Icc.mpr hab.le) (left_mem_Icc.mpr hab.le) ht_icc
    have h_norm_sq : ‖b - a‖ ^ 2 = (b - a) ^ 2 := Real.norm_eq_abs _ ▸ sq_abs _
    rw [h_norm_sq] at h_sub
    have h_in : t • ua + (1 - t) • ub + (c * t * (1 - t) * (b - a) ^ 2) • w ∈
        t • F a + (1 - t) • F b +
          (c * t * (1 - t) * (b - a) ^ 2) • Metric.closedBall (0 : Y) 1 :=
      add_mem_add (add_mem_add ⟨ua, hua, rfl⟩ ⟨ub, hub, rfl⟩) ⟨w, hw, rfl⟩
    exact h_sub h_in
  · dsimp [g]
    rw [intervalIntegral.integral_add (h1.add h2) h3,
      intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const]
    have h_int1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
      have h_ad : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        intro t _
        convert (hasDerivAt_pow 2 t).div_const 2 using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ad
        (continuous_id'.intervalIntegrable 0 1)]
      norm_num
    have h_int2 : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
      have h_ad : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - t) t := by
        intro t _
        convert (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ad
        ((continuous_const.sub continuous_id').intervalIntegrable 0 1)]
      norm_num
    have h_int3 : (∫ t in (0 : ℝ)..1, c * t * (1 - t) * (b - a) ^ 2) =
        (c / 6) * (b - a) ^ 2 := by
      have h_ad : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ c * (u ^ 2 / 2 - u ^ 3 / 3) * (b - a) ^ 2)
            (c * t * (1 - t) * (b - a) ^ 2) t := by
        intro t _
        have h_poly : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 - u ^ 3 / 3) (t - t ^ 2) t := by
          convert ((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 3 t).div_const 3) using 1
          ring
        convert (h_poly.const_mul c).mul_const ((b - a) ^ 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_ad
        ((((continuous_const.mul continuous_id').mul (continuous_const.sub continuous_id')).mul
          continuous_const).intervalIntegrable 0 1)]
      ring
    rw [h_int1, h_int2, h_int3]
    norm_num

end StronglyConvexSetValued

section Witnesses

/-- Concrete intended-domain witness: `F(x) = Metric.closedBall x (1 - x ^ 2)` on `[-1/2, 1/2]`
is strongly convex with modulus `1` and has closed values. -/
theorem isStronglyConvexSetValuedOn_closedBall_witness :
    IsStronglyConvexSetValuedOn
      (fun x : ℝ ↦ Metric.closedBall x (1 - x ^ 2)) (Icc (-1 / 2 : ℝ) (1 / 2)) 1 := by
  intro x y hx hy t ht
  rintro _ ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs] at hu hv hw ⊢
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h_tri : |t * u + (1 - t) * v + 1 * t * (1 - t) * ‖x - y‖ ^ 2 * w -
      (t • y + (1 - t) • x)| ≤
      t * |u - y| + (1 - t) * |v - x| + t * (1 - t) * (x - y) ^ 2 * |w| := by
    have h_eq : t * u + (1 - t) * v + 1 * t * (1 - t) * ‖x - y‖ ^ 2 * w -
        (t • y + (1 - t) • x) =
        t * (u - y) + (1 - t) * (v - x) + t * (1 - t) * (x - y) ^ 2 * w := by
      rw [Real.norm_eq_abs, sq_abs]
      simp only [smul_eq_mul]; ring
    rw [h_eq]
    calc |t * (u - y) + (1 - t) * (v - x) + t * (1 - t) * (x - y) ^ 2 * w|
        ≤ |t * (u - y) + (1 - t) * (v - x)| + |t * (1 - t) * (x - y) ^ 2 * w| := abs_add_le _ _
      _ ≤ |t * (u - y)| + |(1 - t) * (v - x)| + |t * (1 - t) * (x - y) ^ 2 * w| := by
          gcongr; exact abs_add_le _ _
      _ = t * |u - y| + (1 - t) * |v - x| + t * (1 - t) * (x - y) ^ 2 * |w| := by
          rw [abs_mul, abs_of_nonneg ht0, abs_mul, abs_of_nonneg h1t,
            abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg ht0 h1t) (sq_nonneg _))]
  have h_id : t * (1 - y ^ 2) + (1 - t) * (1 - x ^ 2) + t * (1 - t) * (x - y) ^ 2 =
      1 - (t • y + (1 - t) • x) ^ 2 := by
    simp only [smul_eq_mul]; ring
  calc |t * u + (1 - t) * v + 1 * t * (1 - t) * ‖x - y‖ ^ 2 * w - (t • y + (1 - t) • x)|
      ≤ t * |u - y| + (1 - t) * |v - x| + t * (1 - t) * (x - y) ^ 2 * |w| := h_tri
    _ ≤ t * (1 - y ^ 2) + (1 - t) * (1 - x ^ 2) + t * (1 - t) * (x - y) ^ 2 * 1 := by
        have hw1 : |w| ≤ 1 := by simpa using hw
        gcongr
    _ = 1 - (t • y + (1 - t) • x) ^ 2 := by linarith [h_id]

end Witnesses

end Set

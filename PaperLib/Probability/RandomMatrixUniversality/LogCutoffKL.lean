/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# 1D Log-Cutoff Profile and KL Bounds for Short-Range Shift Invariance

Constructs the `C¹` cubic-Hermite log-cutoff `logCutoff E₀ d₁ d₂` supported on
`[E₀ - d₂, E₀ + d₂]` and equal to `1` on `[E₀ - d₁, E₀ + d₁]`, along with its global `HasDerivAt`
and derivative decay `O(1 / (log(d₂/d₁) * |t - E₀|))`.
-/

public section
noncomputable section

open Real Set Filter
open scoped Topology

namespace ProbabilityTheory

/-- Cubic Hermite step from `1` (on `(-∞, 0]`) to `0` (on `[1, ∞)`). -/
@[expose] def hermiteStep (x : ℝ) : ℝ :=
  if x ≤ 0 then 1 else if 1 ≤ x then 0 else 1 - 3 * x ^ 2 + 2 * x ^ 3

theorem hermiteStep_def (x : ℝ) :
    hermiteStep x = if x ≤ 0 then 1 else if 1 ≤ x then 0 else 1 - 3 * x ^ 2 + 2 * x ^ 3 := rfl

@[simp] theorem hermiteStep_zero : hermiteStep 0 = 1 := by simp [hermiteStep_def]

@[simp] theorem hermiteStep_one : hermiteStep 1 = 0 := by simp [hermiteStep_def]

theorem hermiteStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : hermiteStep x = 1 := by
  simp [hermiteStep_def, hx]

theorem hermiteStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : hermiteStep x = 0 := by
  have hnot : ¬ x ≤ 0 := by linarith
  simp [hermiteStep_def, hnot, hx]

theorem hermiteStep_nonneg (x : ℝ) : 0 ≤ hermiteStep x := by
  rw [hermiteStep_def]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have hx0 : 0 < x := lt_of_not_ge h0
    have hx1 : x < 1 := lt_of_not_ge h1
    nlinarith [sq_nonneg (1 - x), sq_nonneg x]

theorem hermiteStep_le_one (x : ℝ) : hermiteStep x ≤ 1 := by
  rw [hermiteStep_def]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · have hx0 : 0 < x := lt_of_not_ge h0
    have hx1 : x < 1 := lt_of_not_ge h1
    nlinarith [sq_nonneg x]

/-- Derivative of `hermiteStep`. -/
@[expose] def hermiteStepDeriv (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if 1 ≤ x then 0 else -6 * x * (1 - x)

theorem hermiteStepDeriv_def (x : ℝ) :
    hermiteStepDeriv x = if x ≤ 0 then 0 else if 1 ≤ x then 0 else -6 * x * (1 - x) := rfl

@[simp] theorem hermiteStepDeriv_zero : hermiteStepDeriv 0 = 0 := by simp [hermiteStepDeriv_def]

@[simp] theorem hermiteStepDeriv_one : hermiteStepDeriv 1 = 0 := by simp [hermiteStepDeriv_def]

theorem abs_hermiteStepDeriv_le (x : ℝ) : |hermiteStepDeriv x| ≤ 3 / 2 := by
  rw [hermiteStepDeriv_def]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have hx0 : 0 < x := lt_of_not_ge h0
    have hx1 : x < 1 := lt_of_not_ge h1
    have hnonpos : -6 * x * (1 - x) ≤ 0 := by nlinarith
    rw [abs_of_nonpos hnonpos]
    nlinarith [sq_nonneg (x - 1 / 2)]

theorem hasDerivAt_hermiteStep (x : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv x) x := by
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3) (-6 * t * (1 - t)) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 3)).add
      ((hasDerivAt_pow 3 t).const_mul 2)
    refine h1.congr_deriv ?_
    ring
  rcases lt_trichotomy x 0 with hlt0 | rfl | hgt0
  · rw [hermiteStepDeriv_def, ite_eq_left hlt0.le]
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt0] with t ht
    exact hermiteStep_of_nonpos (le_of_lt ht)
  · rw [hermiteStepDeriv_zero]
    have hl : HasDerivWithinAt hermiteStep 0 (Iic 0) 0 := by
      refine (hasDerivAt_const 0 (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
        (mem_Iic.mpr le_rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hermiteStep_of_nonpos ht
    have hr : HasDerivWithinAt hermiteStep 0 (Ici 0) 0 := by
      have hpr := (hpoly 0).hasDerivWithinAt (s := Ici 0)
      have heq : (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) =ᶠ[𝓝[Ici 0] 0] hermiteStep := by
        filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))]
          with t ⟨ht0, ht1⟩
        rcases eq_or_lt_of_le (mem_Ici.mp ht0) with rfl | hpos
        · simp [hermiteStep_zero]
        · have hnot0 : ¬ t ≤ 0 := not_le.mpr hpos
          have hnot1 : ¬ 1 ≤ t := not_le.mpr ht1
          rw [hermiteStep_def, ite_eq_right hnot0, ite_eq_right hnot1]
      refine (hpr.congr_of_eventuallyEq heq.symm (by simp)).congr_deriv (by ring)
    have hun := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
    exact hun
  · rcases lt_trichotomy x 1 with hlt1 | rfl | hgt1
    · have hnot0 : ¬ x ≤ 0 := not_le.mpr hgt0
      have hnot1 : ¬ 1 ≤ x := not_le.mpr hlt1
      rw [hermiteStepDeriv_def, ite_eq_right hnot0, ite_eq_right hnot1]
      refine (hpoly x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨hgt0, hlt1⟩] with t ht
      rw [hermiteStep_def, ite_eq_right (not_le.mpr ht.1), ite_eq_right (not_le.mpr ht.2)]
    · rw [hermiteStepDeriv_one]
      have hl : HasDerivWithinAt hermiteStep 0 (Iic 1) 1 := by
        have hpr := (hpoly 1).hasDerivWithinAt (s := Iic 1)
        have heq : (fun t : ℝ ↦ 1 - 3 * t ^ 2 + 2 * t ^ 3) =ᶠ[𝓝[Iic 1] 1] hermiteStep := by
          filter_upwards [inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
            with t ⟨ht1, ht0⟩
          rcases eq_or_lt_of_le (mem_Iic.mp ht1) with rfl | hlt
          · norm_num [hermiteStep_one]
          · have hnot0 : ¬ t ≤ 0 := not_le.mpr ht0
            have hnot1 : ¬ 1 ≤ t := not_le.mpr hlt
            rw [hermiteStep_def, ite_eq_right hnot0, ite_eq_right hnot1]
        refine (hpr.congr_of_eventuallyEq heq.symm (by norm_num)).congr_deriv (by ring)
      have hr : HasDerivWithinAt hermiteStep 0 (Ici 1) 1 := by
        refine (hasDerivAt_const 1 (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_
          (mem_Ici.mpr le_rfl)
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact hermiteStep_of_one_le ht
      have hun := hl.union hr
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun
      exact hun
    · have hnot0 : ¬ x ≤ 0 := not_le.mpr (zero_lt_one.trans hgt1)
      rw [hermiteStepDeriv_def, ite_eq_right hnot0, ite_eq_left hgt1.le]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds hgt1] with t ht
      exact hermiteStep_of_one_le (le_of_lt ht)

/-- 1D log-cutoff profile supported on `[E₀ - d₂, E₀ + d₂]` and equal to `1` on
`[E₀ - d₁, E₀ + d₁]`. -/
@[expose] def logCutoff (E₀ d₁ d₂ t : ℝ) : ℝ :=
  if |t - E₀| ≤ d₁ then 1
  else hermiteStep (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁))

theorem logCutoff_def (E₀ d₁ d₂ t : ℝ) :
    logCutoff E₀ d₁ d₂ t =
      if |t - E₀| ≤ d₁ then 1
      else hermiteStep (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) := rfl

@[simp] theorem logCutoff_center (E₀ d₁ d₂ : ℝ) (hd₁ : 0 ≤ d₁) :
    logCutoff E₀ d₁ d₂ E₀ = 1 := by
  simp [logCutoff_def, hd₁]

theorem logCutoff_eq_one {E₀ d₁ d₂ t : ℝ} (ht : |t - E₀| ≤ d₁) :
    logCutoff E₀ d₁ d₂ t = 1 := by
  rw [logCutoff_def, ite_eq_left ht]

theorem logCutoff_eq_zero {E₀ d₁ d₂ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (ht : d₂ ≤ |t - E₀|) : logCutoff E₀ d₁ d₂ t = 0 := by
  have hnot : ¬ |t - E₀| ≤ d₁ := not_le.mpr (hd.trans_le ht)
  rw [logCutoff_def, ite_eq_right hnot]
  refine hermiteStep_of_one_le ?_
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rw [le_div_iff₀ hL, one_mul]
  exact Real.log_le_log (div_pos (hd₁.trans hd) hd₁) (div_le_div_of_nonneg_right ht hd₁.le)

theorem logCutoff_nonneg (E₀ d₁ d₂ t : ℝ) : 0 ≤ logCutoff E₀ d₁ d₂ t := by
  rw [logCutoff_def]
  split_ifs
  · exact zero_le_one
  · exact hermiteStep_nonneg _

theorem logCutoff_le_one (E₀ d₁ d₂ t : ℝ) : logCutoff E₀ d₁ d₂ t ≤ 1 := by
  rw [logCutoff_def]
  split_ifs
  · exact le_rfl
  · exact hermiteStep_le_one _

/-- Derivative of `logCutoff E₀ d₁ d₂`. -/
@[expose] def logCutoffDeriv (E₀ d₁ d₂ t : ℝ) : ℝ :=
  if |t - E₀| ≤ d₁ then 0
  else hermiteStepDeriv (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) /
    (Real.log (d₂ / d₁) * (t - E₀))

theorem logCutoffDeriv_def (E₀ d₁ d₂ t : ℝ) :
    logCutoffDeriv E₀ d₁ d₂ t =
      if |t - E₀| ≤ d₁ then 0
      else hermiteStepDeriv (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) /
        (Real.log (d₂ / d₁) * (t - E₀)) := rfl

theorem abs_logCutoffDeriv_le (E₀ d₁ d₂ t : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    |logCutoffDeriv E₀ d₁ d₂ t| ≤ 3 / (2 * Real.log (d₂ / d₁) * |t - E₀|) := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rw [logCutoffDeriv_def]
  split_ifs with h
  · rw [abs_zero]
    positivity
  · have hpos : 0 < |t - E₀| := hd₁.trans (lt_of_not_ge h)
    rw [abs_div, abs_mul, abs_of_pos hL]
    calc |hermiteStepDeriv _| / (Real.log (d₂ / d₁) * |t - E₀|)
        ≤ (3 / 2) / (Real.log (d₂ / d₁) * |t - E₀|) :=
          div_le_div_of_nonneg_right (abs_hermiteStepDeriv_le _) (by positivity)
      _ = 3 / (2 * Real.log (d₂ / d₁) * |t - E₀|) := by ring

theorem logCutoffDeriv_eq_zero_of_ge {E₀ d₁ d₂ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (ht : d₂ ≤ |t - E₀|) : logCutoffDeriv E₀ d₁ d₂ t = 0 := by
  have hnot : ¬ |t - E₀| ≤ d₁ := not_le.mpr (hd.trans_le ht)
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  have harg : 1 ≤ Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁) := by
    rw [le_div_iff₀ hL, one_mul]
    exact Real.log_le_log (div_pos (hd₁.trans hd) hd₁) (div_le_div_of_nonneg_right ht hd₁.le)
  have hnot0 : ¬ Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁) ≤ 0 := by linarith
  rw [logCutoffDeriv_def, ite_eq_right hnot, hermiteStepDeriv_def,
    ite_eq_right hnot0, ite_eq_left harg, zero_div]

private lemma hasDerivAt_log_abs_sub_div {E₀ d₁ d₂ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hne : t - E₀ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁))
      (1 / (Real.log (d₂ / d₁) * (t - E₀))) t := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hval : HasDerivAt (fun s : ℝ ↦ (E₀ - s) / d₁) (-1 / d₁) t :=
      (((hasDerivAt_const t E₀).sub (hasDerivAt_id t)).div_const d₁).congr_deriv (by ring)
    have hlog :=
      (Real.hasDerivAt_log (div_pos (sub_pos.mpr (sub_lt_zero.mp hneg)) hd₁).ne').comp t hval
    have hev : (fun s : ℝ ↦ Real.log ((E₀ - s) / d₁)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.log (|s - E₀| / d₁) := by
      filter_upwards [isOpen_Iio.mem_nhds (sub_lt_zero.mp hneg)] with s hs
      have hs0 : s - E₀ < 0 := sub_lt_zero.mpr hs
      rw [abs_of_neg hs0, neg_sub]
    refine ((hlog.congr_of_eventuallyEq hev.symm).div_const (Real.log (d₂ / d₁))).congr_deriv ?_
    have hne' : E₀ - t ≠ 0 := by linarith
    field_simp [hne, hne', hd₁.ne', hL.ne']
    ring
  · have hval : HasDerivAt (fun s : ℝ ↦ (s - E₀) / d₁) (1 / d₁) t :=
      (((hasDerivAt_id t).sub_const E₀).div_const d₁).congr_deriv (by ring)
    have hlog := (Real.hasDerivAt_log (div_pos hpos hd₁).ne').comp t hval
    have hev : (fun s : ℝ ↦ Real.log ((s - E₀) / d₁)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Real.log (|s - E₀| / d₁) := by
      filter_upwards [isOpen_Ioi.mem_nhds (sub_pos.mp hpos)] with s hs
      have hs0 : 0 < s - E₀ := sub_pos.mpr hs
      rw [abs_of_pos hs0]
    refine ((hlog.congr_of_eventuallyEq hev.symm).div_const (Real.log (d₂ / d₁))).congr_deriv ?_
    field_simp [hne, hd₁.ne', hL.ne']

theorem hasDerivAt_logCutoff {E₀ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) (t : ℝ) :
    HasDerivAt (logCutoff E₀ d₁ d₂) (logCutoffDeriv E₀ d₁ d₂ t) t := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rcases lt_or_ge d₁ |t - E₀| with hgt | hle
  · have hne : t - E₀ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hgt; linarith
    have hnot : ¬ |t - E₀| ≤ d₁ := not_le.mpr hgt
    rw [logCutoffDeriv_def, ite_eq_right hnot]
    have hlog_der := hasDerivAt_log_abs_sub_div hd₁ hd hne
    have hcomp := (hasDerivAt_hermiteStep _).comp t hlog_der
    have hcomp' : HasDerivAt
        (fun s : ℝ ↦ hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁)))
        (hermiteStepDeriv (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) /
          (Real.log (d₂ / d₁) * (t - E₀))) t := by
      refine hcomp.congr_deriv ?_
      ring
    refine hcomp'.congr_of_eventuallyEq ?_
    have hopen : IsOpen {s : ℝ | d₁ < |s - E₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    filter_upwards [hopen.mem_nhds hgt] with s hs
    rw [logCutoff_def, ite_eq_right (not_le.mpr hs)]
  · rw [logCutoffDeriv_def, ite_eq_left hle]
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      have hopen : IsOpen {s : ℝ | |s - E₀| < d₁} :=
        isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds hlt] with s hs
      exact logCutoff_eq_one (le_of_lt hs)
    · have hnot0 : t - E₀ ≠ 0 := fun h ↦ by rw [h, abs_zero] at heq; linarith
      have hlog_der := hasDerivAt_log_abs_sub_div hd₁ hd hnot0
      have hval : Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁) = 0 := by
        rw [heq, div_self hd₁.ne', Real.log_one, zero_div]
      have hcomp := (hasDerivAt_hermiteStep _).comp t hlog_der
      rw [hval, hermiteStepDeriv_zero, zero_mul] at hcomp
      have hderiv_1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
      rw [hasDerivAt_iff_tendsto_slope] at hcomp hderiv_1 ⊢
      have heq_pt : logCutoff E₀ d₁ d₂ t = 1 := logCutoff_eq_one heq.le
      have hle_comp : ∀ s : ℝ,
          hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁)) ≤ logCutoff E₀ d₁ d₂ s := by
        intro s
        rw [logCutoff_def]
        split_ifs with hs
        · exact hermiteStep_le_one _
        · exact le_rfl
      have hge_comp : ∀ s : ℝ, logCutoff E₀ d₁ d₂ s ≤ 1 := logCutoff_le_one E₀ d₁ d₂
      have hval_comp : hermiteStep (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) = 1 := by
        rw [hval, hermiteStep_zero]
      have hsand : ∀ᶠ s in 𝓝[≠] t,
          min (slope (fun s ↦ hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁))) t s)
            (slope (fun _ : ℝ ↦ (1 : ℝ)) t s) ≤
          slope (logCutoff E₀ d₁ d₂) t s ∧
          slope (logCutoff E₀ d₁ d₂) t s ≤
          max (slope (fun s ↦ hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁))) t s)
            (slope (fun _ : ℝ ↦ (1 : ℝ)) t s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : s ≠ t := hs
        rw [slope_def_field, slope_def_field, slope_def_field, heq_pt, hval_comp]
        rcases lt_or_gt_of_ne hs' with hst | hst
        · have hneg : s - t < 0 := sub_neg.mpr hst
          have h1 : (1 - 1) / (s - t) ≤ (logCutoff E₀ d₁ d₂ s - 1) / (s - t) :=
            div_le_div_of_nonpos_of_le hneg.le (by linarith [hge_comp s])
          have h2 : (logCutoff E₀ d₁ d₂ s - 1) / (s - t) ≤
              (hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁)) - 1) / (s - t) :=
            div_le_div_of_nonpos_of_le hneg.le (by linarith [hle_comp s])
          exact ⟨le_trans (min_le_right _ _) h1, le_trans h2 (le_max_left _ _)⟩
        · have hpos : 0 < s - t := sub_pos.mpr hst
          have h1 : (hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁)) - 1) / (s - t) ≤
              (logCutoff E₀ d₁ d₂ s - 1) / (s - t) :=
            div_le_div_of_nonneg_right (by linarith [hle_comp s]) hpos.le
          have h2 : (logCutoff E₀ d₁ d₂ s - 1) / (s - t) ≤ (1 - 1) / (s - t) :=
            div_le_div_of_nonneg_right (by linarith [hge_comp s]) hpos.le
          exact ⟨le_trans (min_le_left _ _) h1, le_trans h2 (le_max_right _ _)⟩
      have hmin : Filter.Tendsto (fun s ↦
          min (slope (fun s ↦ hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁))) t s)
            (slope (fun _ : ℝ ↦ (1 : ℝ)) t s)) (𝓝[≠] t) (𝓝 0) := by
        simpa only [Function.comp_def, min_self] using hcomp.min hderiv_1
      have hmax : Filter.Tendsto (fun s ↦
          max (slope (fun s ↦ hermiteStep (Real.log (|s - E₀| / d₁) / Real.log (d₂ / d₁))) t s)
            (slope (fun _ : ℝ ↦ (1 : ℝ)) t s)) (𝓝[≠] t) (𝓝 0) := by
        simpa only [Function.comp_def, max_self] using hcomp.max hderiv_1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
        (hsand.mono fun _ h ↦ h.1) (hsand.mono fun _ h ↦ h.2)

private lemma sq_sub_one_le_kl_mul_pos {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 ≤ (2 / 3 * t + 4 / 3) * (t * Real.log t - t + 1) := by
  let φ : ℝ → ℝ := fun u ↦ (2 * u + 4) * (u * Real.log u - u + 1) - 3 * (u - 1) ^ 2
  suffices hφ : 0 ≤ φ t by dsimp only [φ] at hφ; linarith
  have hφ1 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt φ ((4 * u + 4) * Real.log u - 8 * (u - 1)) u := fun u hu ↦ by
    have hu' : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v + 4) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).add_const 4
    have h2 : HasDerivAt (fun v : ℝ ↦ v * Real.log v - v + 1) (Real.log u) u := by
      have hm := (hasDerivAt_id u).mul (Real.hasDerivAt_log hu')
      have hs := (hm.sub (hasDerivAt_id u)).add_const (1 : ℝ)
      exact hs.congr_deriv (by dsimp only [id_eq]; field_simp [hu']; ring)
    have h3 : HasDerivAt (fun v : ℝ ↦ 3 * (v - 1) ^ 2) (6 * (u - 1)) u := by
      have hp := ((hasDerivAt_id u).sub_const 1).pow 2
      exact (hp.const_mul 3).congr_deriv (by dsimp only [id_eq]; ring)
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hφ2 : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt (fun v ↦ (4 * v + 4) * Real.log v - 8 * (v - 1))
        (4 * (Real.log u + u⁻¹ - 1)) u := fun u hu ↦ by
    have hu' : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun v : ℝ ↦ 4 * v + 4) 4 u := by
      simpa using ((hasDerivAt_id u).const_mul 4).add_const 4
    have h2 := Real.hasDerivAt_log hu'
    have h3 : HasDerivAt (fun v : ℝ ↦ 8 * (v - 1)) 8 u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul 8
    exact ((h1.mul h2).sub h3).congr_deriv (by field_simp [hu']; ring)
  have hdd_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ 4 * (Real.log u + u⁻¹ - 1) := fun u hu ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [Real.log_inv] at hlog
    linarith
  have hd_mono : MonotoneOn (fun v ↦ (4 * v + 4) * Real.log v - 8 * (v - 1)) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hφ2 u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hφ2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hφ2 u (interior_subset hu)).deriv]
        exact hdd_nn u (interior_subset hu))
  have hd_one : (4 * (1 : ℝ) + 4) * Real.log 1 - 8 * (1 - 1) = 0 := by simp
  have hφ_one : φ 1 = 0 := by simp [φ]
  rcases le_total 1 t with h1t | ht1
  · have hmono : MonotoneOn φ (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun u hu ↦ (hφ1 u (lt_of_lt_of_le zero_lt_one hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦
          (hφ1 u (lt_of_lt_of_le zero_lt_one (interior_subset hu)))
            |>.differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu1 : (1 : ℝ) ≤ u := interior_subset hu
          rw [(hφ1 u (lt_of_lt_of_le zero_lt_one hu1)).deriv, ← hd_one]
          exact hd_mono zero_lt_one (lt_of_lt_of_le zero_lt_one hu1) hu1)
    rw [← hφ_one]
    exact hmono le_rfl h1t h1t
  · have hanti : AntitoneOn φ (Ioc 0 1) :=
      antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hφ1 u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hφ1 u (interior_subset hu).1).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          have hu' : u ∈ Ioc (0 : ℝ) 1 := interior_subset hu
          rw [(hφ1 u hu'.1).deriv, ← hd_one]
          exact hd_mono hu'.1 zero_lt_one hu'.2)
    rw [← hφ_one]
    exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1

/-- **`L²`-Pinsker inequality** for positive probability densities `u` on a probability space
`(α, ν)`:
`|∫ f u dν - ∫ f dν| ≤ √((2/3) ∫ f² u dν + (4/3) ∫ f² dν) * √(∫ u log u dν)`. -/
theorem abs_integral_mul_sub_integral_le_l2_pinsker {α : Type*} [MeasurableSpace α]
    {ν : MeasureTheory.Measure α} [MeasureTheory.IsProbabilityMeasure ν] {u f : α → ℝ}
    (hu_pos : ∀ a, 0 < u a) (hu_int : MeasureTheory.Integrable u ν)
    (hu_one : ∫ a, u a ∂ν = 1)
    (hkl_int : MeasureTheory.Integrable (fun a ↦ u a * Real.log (u a)) ν)
    (hf_sq_int : MeasureTheory.Integrable (fun a ↦ f a ^ 2) ν)
    (hfu_sq_int : MeasureTheory.Integrable (fun a ↦ f a ^ 2 * u a) ν)
    (hf_int : MeasureTheory.Integrable f ν)
    (hfu_int : MeasureTheory.Integrable (fun a ↦ f a * u a) ν) :
    |(∫ a, f a * u a ∂ν) - ∫ a, f a ∂ν| ≤
      Real.sqrt ((2 / 3 : ℝ) * ∫ a, f a ^ 2 * u a ∂ν + (4 / 3 : ℝ) * ∫ a, f a ^ 2 ∂ν) *
        Real.sqrt (∫ a, u a * Real.log (u a) ∂ν) := by
  have hmain : |∫ a, f a * u a ∂ν - ∫ a, f a ∂ν| ≤ ∫ a, |f a| * |u a - 1| ∂ν := by
    rw [← MeasureTheory.integral_sub hfu_int hf_int]
    refine MeasureTheory.abs_integral_le_integral_abs.trans
      (MeasureTheory.integral_mono_of_nonneg (MeasureTheory.ae_of_all _ fun _ ↦ abs_nonneg _)
        (hfu_int.abs.add hf_int.abs |>.mono
          ((continuous_abs.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
            (continuous_abs.comp_aestronglyMeasurable
              (hu_int.aestronglyMeasurable.sub MeasureTheory.aestronglyMeasurable_const)))
          (MeasureTheory.ae_of_all _ fun a ↦ ?_))
        (MeasureTheory.ae_of_all _ fun a ↦ ?_))
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply,
        Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      have htri : |u a - 1| ≤ u a + 1 := by
        have := abs_sub (u a) 1
        rwa [abs_of_pos (hu_pos a), abs_one] at this
      calc |f a| * |u a - 1| ≤ |f a| * (u a + 1) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
        _ = |f a * u a| + |f a| := by
            rw [abs_mul, abs_of_pos (hu_pos a)]; ring
    · dsimp only
      rw [show f a * u a - f a = f a * (u a - 1) by ring, abs_mul]
  let A : α → ℝ := fun a ↦ |f a| * Real.sqrt (2 / 3 * u a + 4 / 3)
  let B : α → ℝ := fun a ↦ |u a - 1| / Real.sqrt (2 / 3 * u a + 4 / 3)
  have hden_pos : ∀ a, 0 < 2 / 3 * u a + 4 / 3 := fun a ↦ by linarith [hu_pos a]
  have hA_sq : ∀ a, A a ^ 2 = 2 / 3 * (f a ^ 2 * u a) + 4 / 3 * f a ^ 2 := fun a ↦ by
    dsimp only [A]
    rw [mul_pow, sq_abs, Real.sq_sqrt (hden_pos a).le]
    ring
  have hkl_pt : ∀ a, 0 ≤ u a * Real.log (u a) - u a + 1 := fun a ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (hu_pos a))
    rw [Real.log_inv] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog (hu_pos a).le
    rw [mul_sub, mul_inv_cancel₀ (hu_pos a).ne', mul_one] at hm
    linarith
  have hB_sq : ∀ a, B a ^ 2 ≤ u a * Real.log (u a) - u a + 1 := fun a ↦ by
    dsimp only [B]
    rw [div_pow, sq_abs, Real.sq_sqrt (hden_pos a).le, div_le_iff₀ (hden_pos a)]
    rw [mul_comm]
    exact sq_sub_one_le_kl_mul_pos (hu_pos a)
  have hAB : ∀ a, A a * B a = |f a| * |u a - 1| := fun a ↦ by
    dsimp only [A, B]
    have hsq_pos : 0 < Real.sqrt (2 / 3 * u a + 4 / 3) := Real.sqrt_pos.mpr (hden_pos a)
    calc |f a| * Real.sqrt (2 / 3 * u a + 4 / 3) *
          (|u a - 1| / Real.sqrt (2 / 3 * u a + 4 / 3))
        = |f a| * |u a - 1| *
          (Real.sqrt (2 / 3 * u a + 4 / 3) / Real.sqrt (2 / 3 * u a + 4 / 3)) := by ring
      _ = |f a| * |u a - 1| := by rw [div_self hsq_pos.ne', mul_one]
  have hA_sq_int : MeasureTheory.Integrable (fun a ↦ A a ^ 2) ν := by
    have heq : (fun a ↦ A a ^ 2) = fun a ↦ 2 / 3 * (f a ^ 2 * u a) + 4 / 3 * f a ^ 2 :=
      funext hA_sq
    rw [heq]
    exact (hfu_sq_int.const_mul _).add (hf_sq_int.const_mul _)
  have hkl_sub_int : MeasureTheory.Integrable (fun a ↦ u a * Real.log (u a) - u a + 1) ν :=
    (hkl_int.sub hu_int).add (MeasureTheory.integrable_const 1)
  have hB_sq_int : MeasureTheory.Integrable (fun a ↦ B a ^ 2) ν := by
    refine hkl_sub_int.mono ?_ (MeasureTheory.ae_of_all _ fun a ↦ ?_)
    · let gB : ℝ → ℝ := fun x ↦ (|x - 1| / Real.sqrt (2 / 3 * x + 4 / 3)) ^ 2
      have hgB : Measurable gB :=
        (((continuous_abs.measurable.comp (measurable_id.sub_const 1)).div
          (Real.continuous_sqrt.measurable.comp
            ((measurable_const.mul measurable_id).add_const _))).pow_const 2)
      exact (hgB.comp_aemeasurable hu_int.aemeasurable).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hkl_pt a)]
      exact hB_sq a
  have hAB_int : MeasureTheory.Integrable (fun a ↦ A a * B a) ν := by
    have heq : (fun a ↦ A a * B a) = fun a ↦ |f a| * |u a - 1| := funext hAB
    rw [heq]
    refine (hfu_int.abs.add hf_int.abs).mono
      ((continuous_abs.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
        (continuous_abs.comp_aestronglyMeasurable
          (hu_int.aestronglyMeasurable.sub MeasureTheory.aestronglyMeasurable_const)))
      (MeasureTheory.ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)), Pi.add_apply,
      Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have htri : |u a - 1| ≤ u a + 1 := by
      have := abs_sub (u a) 1
      rwa [abs_of_pos (hu_pos a), abs_one] at this
    calc |f a| * |u a - 1| ≤ |f a| * (u a + 1) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |f a * u a| + |f a| := by rw [abs_mul, abs_of_pos (hu_pos a)]; ring
  have hIA : ∫ a, A a ^ 2 ∂ν =
      (2 / 3 : ℝ) * ∫ a, f a ^ 2 * u a ∂ν + (4 / 3 : ℝ) * ∫ a, f a ^ 2 ∂ν := by
    have heq : (fun a ↦ A a ^ 2) = fun a ↦ 2 / 3 * (f a ^ 2 * u a) + 4 / 3 * f a ^ 2 :=
      funext hA_sq
    rw [heq, MeasureTheory.integral_add (hfu_sq_int.const_mul _) (hf_sq_int.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hIB : ∫ a, B a ^ 2 ∂ν ≤ ∫ a, u a * Real.log (u a) ∂ν := by
    have hval : ∫ a, (u a * Real.log (u a) - u a + 1) ∂ν = ∫ a, u a * Real.log (u a) ∂ν := by
      rw [MeasureTheory.integral_add (f := fun a ↦ u a * Real.log (u a) - u a)
          (g := fun _ ↦ (1 : ℝ)) (hkl_int.sub hu_int) (MeasureTheory.integrable_const 1),
        MeasureTheory.integral_sub hkl_int hu_int, hu_one, MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, one_smul]
      ring
    rw [← hval]
    exact MeasureTheory.integral_mono hB_sq_int hkl_sub_int hB_sq
  have hIA_nn : 0 ≤ ∫ a, A a ^ 2 ∂ν := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hIB_nn : 0 ≤ ∫ a, B a ^ 2 ∂ν := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hIAB_nn : 0 ≤ ∫ a, A a * B a ∂ν := MeasureTheory.integral_nonneg fun a ↦ by
    rw [hAB a]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ∫ a, A a ^ 2 ∂ν - 2 * t * ∫ a, A a * B a ∂ν +
      ∫ a, B a ^ 2 ∂ν := fun t ↦ by
    have h0 : 0 ≤ ∫ a, (t * A a - B a) ^ 2 ∂ν := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ a, (t * A a - B a) ^ 2 = t ^ 2 * A a ^ 2 - 2 * t * (A a * B a) + B a ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp] at h0
    rw [MeasureTheory.integral_add (f := fun a ↦ t ^ 2 * A a ^ 2 - 2 * t * (A a * B a))
          (g := fun a ↦ B a ^ 2) ((hA_sq_int.const_mul (t ^ 2)).sub (hAB_int.const_mul (2 * t)))
          hB_sq_int,
      MeasureTheory.integral_sub (f := fun a ↦ t ^ 2 * A a ^ 2)
        (g := fun a ↦ 2 * t * (A a * B a))
        (hA_sq_int.const_mul (t ^ 2)) (hAB_int.const_mul (2 * t)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h0
    exact h0
  have hcs : (∫ a, A a * B a ∂ν) ^ 2 ≤ (∫ a, A a ^ 2 ∂ν) * (∫ a, B a ^ 2 ∂ν) := by
    by_cases hIA0 : ∫ a, A a ^ 2 ∂ν = 0
    · have hlin := hquad (∫ a, A a * B a ∂ν)
      rw [hIA0, mul_zero, zero_sub] at hlin
      by_cases hIAB0 : ∫ a, A a * B a ∂ν = 0
      · rw [hIAB0, zero_pow two_ne_zero]; exact mul_nonneg hIA_nn hIB_nn
      · have hpos : 0 < ∫ a, A a * B a ∂ν := lt_of_le_of_ne hIAB_nn (Ne.symm hIAB0)
        have hbad := hquad ((∫ a, B a ^ 2 ∂ν + 1) / (2 * ∫ a, A a * B a ∂ν))
        rw [hIA0, mul_zero, zero_sub] at hbad
        have hcancel : 2 * ((∫ a, B a ^ 2 ∂ν + 1) / (2 * ∫ a, A a * B a ∂ν)) *
            ∫ a, A a * B a ∂ν = ∫ a, B a ^ 2 ∂ν + 1 := by
          field_simp [hpos.ne']
        linarith
    · have hIA_pos : 0 < ∫ a, A a ^ 2 ∂ν := lt_of_le_of_ne hIA_nn (Ne.symm hIA0)
      have hq := hquad ((∫ a, A a * B a ∂ν) / (∫ a, A a ^ 2 ∂ν))
      have hmul := mul_le_mul_of_nonneg_left hq hIA_pos.le
      rw [mul_zero] at hmul
      have hid : (∫ a, A a ^ 2 ∂ν) * (((∫ a, A a * B a ∂ν) / (∫ a, A a ^ 2 ∂ν)) ^ 2 *
          ∫ a, A a ^ 2 ∂ν - 2 * ((∫ a, A a * B a ∂ν) / (∫ a, A a ^ 2 ∂ν)) *
          ∫ a, A a * B a ∂ν + ∫ a, B a ^ 2 ∂ν) =
          (∫ a, A a ^ 2 ∂ν) * (∫ a, B a ^ 2 ∂ν) - (∫ a, A a * B a ∂ν) ^ 2 := by
        field_simp [hIA_pos.ne']; ring
      linarith
  have hsq_le : (∫ a, |f a| * |u a - 1| ∂ν) ^ 2 ≤
      ((2 / 3 : ℝ) * ∫ a, f a ^ 2 * u a ∂ν + (4 / 3 : ℝ) * ∫ a, f a ^ 2 ∂ν) *
        ∫ a, u a * Real.log (u a) ∂ν := by
    have heq : (fun a ↦ |f a| * |u a - 1|) = fun a ↦ A a * B a := funext fun a ↦ (hAB a).symm
    rw [heq, ← hIA]
    exact hcs.trans (mul_le_mul_of_nonneg_left hIB hIA_nn)
  have hkl_nn : 0 ≤ ∫ a, u a * Real.log (u a) ∂ν := hIB_nn.trans hIB
  calc |∫ a, f a * u a ∂ν - ∫ a, f a ∂ν|
      ≤ ∫ a, |f a| * |u a - 1| ∂ν := hmain
    _ ≤ Real.sqrt (((2 / 3 : ℝ) * ∫ a, f a ^ 2 * u a ∂ν + (4 / 3 : ℝ) * ∫ a, f a ^ 2 ∂ν) *
          ∫ a, u a * Real.log (u a) ∂ν) := Real.le_sqrt_of_sq_le hsq_le
    _ = Real.sqrt ((2 / 3 : ℝ) * ∫ a, f a ^ 2 * u a ∂ν + (4 / 3 : ℝ) * ∫ a, f a ^ 2 ∂ν) *
          Real.sqrt (∫ a, u a * Real.log (u a) ∂ν) :=
        Real.sqrt_mul (by rw [← hIA]; exact hIA_nn) _

end ProbabilityTheory

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.ODE.GinzburgLandauVortexProfile.ShootingFamily

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Existence, Smoothness, Monotonicity, and Global Uniqueness of the Ginzburg--Landau Vortex Profile

Connects `(0, 5]` shooting to obtain `PaperLib.ODE.glVortexProfile` (`ρ = ρ̃_{a_*}`), proving
`0 < ρ(r) < 1`, `ρ'(r) > 0`, `C^∞(ℝ)` smoothness, `ρ(r) → 1` at `+∞`, near-zero Taylor bounds,
origin regularity, and global uniqueness for `PaperLib.ODE.IsGinzburgLandauVortexProfile`.

## Main results

* Shooting & existence (`glShooting_sets_open_disjoint`, `exists_glShootingSlope`), positivity and
  monotonicity (`glVortexProfile_pos`, `glVortexProfile_lt_one`, `deriv_glVortexProfile_pos`),
  far-field limit `tendsto_glVortexProfile_atTop`, `contDiff_glVortexProfile`, near-zero bounds,
  origin regularity (`glOriginReg_*`), and `eq_glVortexProfile_of_isGinzburgLandauVortexProfile`.

## References

* R.-M. Hervé and M. Hervé, Ann. Inst. H. Poincaré Anal. Non Linéaire **11** (1994), 427–440.
* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS, 2012.

## Axioms

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace PaperLib.ODE

open Filter Metric Set Topology
open scoped ContDiff MeasureTheory

section Shooting

/-- Subcritical shooting parameters `a ∈ (0, 5]` whose shooting profile stays in `(0, 1)` on
`(0, r₁]` and attains a negative derivative at `r₁`. -/
def glSubcriticalSet : Set ℝ :=
  { a ∈ Ioc (0 : ℝ) 5 |
    ∃ r₁ > 0, (∀ s ∈ Ioc 0 r₁, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1) ∧
      deriv (glShootingProfile a) r₁ < 0 }

/-- Supercritical shooting parameters `a ∈ (0, 5]` whose shooting profile has strictly positive
derivative on `[0, r₁]` and exceeds `1` at `r₁`. -/
def glSupercriticalSet : Set ℝ :=
  { a ∈ Ioc (0 : ℝ) 5 |
    ∃ r₁ > 0, (∀ s ∈ Icc 0 r₁, 0 < deriv (glShootingProfile a) s) ∧
      1 < glShootingProfile a r₁ }

private lemma mul_abs_sub_lt_half {L d t : ℝ} (hL : 0 ≤ L) (hd0 : 0 ≤ d)
    (hd : d < t / (2 * (L + 1))) : L * d < t / 2 := by
  have h1 : (L + 1) * (t / (2 * (L + 1))) = t / 2 := by field_simp [(by linarith : L + 1 ≠ 0)]
  nlinarith [mul_lt_mul_of_pos_left hd (by linarith : 0 < L + 1)]

/-- `A_-` and `A_+` are open in `(0, 5]` and disjoint. -/
theorem glShooting_sets_open_disjoint :
    IsOpen (((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSubcriticalSet) ∧
      IsOpen (((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSupercriticalSet) ∧
      Disjoint glSubcriticalSet glSupercriticalSet := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Metric.isOpen_iff]
    rintro ⟨a, ha_mem⟩ ⟨_, r₁, hr₁, h01, hdneg⟩
    dsimp only at h01 hdneg
    have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
    have hr0 : (0 : ℝ) < glMatchRadius := by rw [glMatchRadius_eq]; norm_num
    let δ : ℝ := min glMatchRadius r₁ / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_r0 : δ ≤ glMatchRadius := by dsimp [δ]; linarith [min_le_left glMatchRadius r₁]
    have hδ_r1 : δ ≤ r₁ := by dsimp [δ]; linarith [min_le_right glMatchRadius r₁]
    have hg_cont : ContinuousOn (fun s ↦ glSeries a (s ^ 2)) (Icc 0 δ) :=
      (contDiffOn_glSeries ha5).continuousOn.comp (continuous_pow 2).continuousOn fun s hs ↦ by
        have hs_r0 := hs.2.trans hδ_r0; rw [glMatchRadius_eq] at hs_r0
        exact ⟨by nlinarith [sq_nonneg s], by nlinarith [hs.1]⟩
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hδ_pos.le⟩ hg_cont
    have hm₀_pos : 0 < glSeries a (s₀ ^ 2) := by
      rcases eq_or_lt_of_le hs₀_mem.1 with h0 | hs₀_pos
      · rw [← h0, zero_pow (by norm_num), glSeries_zero]; exact ha_mem.1
      · have hρ := (h01 s₀ ⟨hs₀_pos, hs₀_mem.2.trans hδ_r1⟩).1
        rw [glShootingProfile_eqOn_loc a ⟨by linarith [hs₀_mem.1], hs₀_mem.2.trans hδ_r0⟩,
          glLocalProfile_eq] at hρ
        exact (mul_pos_iff.mp hρ).elim (·.2) (fun h ↦ absurd hs₀_pos (not_lt.mpr h.1.le))
    have hρ_cont : ContinuousOn (glShootingProfile a) (Icc 0 r₁) :=
      (contDiff_one_glShootingProfile ha5).continuous.continuousOn
    obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨δ, le_rfl, hδ_r1⟩ (hρ_cont.mono (Icc_subset_Icc hδ_pos.le le_rfl))
    have hm₁_pos : 0 < glShootingProfile a s₁ := (h01 s₁ ⟨hδ_pos.trans_le hs₁_mem.1, hs₁_mem.2⟩).1
    obtain ⟨s₂, hs₂_mem, hs₂_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hr₁.le⟩ hρ_cont
    have hM₀_lt : glShootingProfile a s₂ < 1 := by
      rcases eq_or_lt_of_le hs₂_mem.1 with h0 | hs₂_pos
      · rw [← h0, glShootingProfile_zero]; norm_num
      · exact (h01 s₂ ⟨hs₂_pos, hs₂_mem.2⟩).2
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_glSeries_lipschitz
    obtain ⟨K, hK_nn, hK⟩ := exists_glShootingProfile_lipschitz hr₁
    let η : ℝ := -deriv (glShootingProfile a) r₁
    let ε : ℝ := min (glSeries a (s₀ ^ 2) / (2 * (C₀ + 1)))
      (min (glShootingProfile a s₁ / (2 * (K + 1)))
        (min ((1 - glShootingProfile a s₂) / (2 * (K + 1))) (η / (2 * (K + 1)))))
    refine ⟨ε, lt_min (div_pos hm₀_pos (by positivity))
      (lt_min (div_pos hm₁_pos (by positivity))
        (lt_min (div_pos (by linarith) (by positivity))
          (div_pos (by dsimp [η]; linarith) (by positivity)))),
      fun ⟨b, hb_mem⟩ hba ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hba; change |b - a| < ε at hba
    have hb5 : |b| ≤ 5 := abs_le.mpr ⟨by linarith [hb_mem.1], hb_mem.2⟩
    have hK_val : ∀ s ∈ Icc 0 r₁,
        |glShootingProfile b s - glShootingProfile a s| ≤ K * |b - a| := fun s hs ↦
      le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (hK ⟨hb_mem.1.le, hb_mem.2⟩ ⟨ha_mem.1.le, ha_mem.2⟩ s hs)
    have hba1 := mul_abs_sub_lt_half hC₀_pos.le (abs_nonneg _) (hba.trans_le (min_le_left _ _))
    have hba2 := mul_abs_sub_lt_half hK_nn (abs_nonneg _)
      (hba.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hba3 := mul_abs_sub_lt_half hK_nn (abs_nonneg _)
      (hba.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hba4 := mul_abs_sub_lt_half hK_nn (abs_nonneg _)
      (hba.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    refine ⟨hb_mem, r₁, hr₁, fun s hs ↦ ⟨?_, ?_⟩, ?_⟩
    · rcases le_or_gt s δ with hsδ | hsδ
      · have hs2 : |s ^ 2| ≤ 1 / 100 := by
          rw [abs_pow, abs_of_pos hs.1]
          have hsr0 := hsδ.trans hδ_r0; rw [glMatchRadius_eq] at hsr0; nlinarith [hs.1]
        have hle1 : |glSeries b (s ^ 2) - glSeries a (s ^ 2)| ≤ C₀ * |b - a| :=
          le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hC₀ hb5 ha5 hs2)
        have hga : glSeries a (s₀ ^ 2) ≤ glSeries a (s ^ 2) := hs₀_min ⟨hs.1.le, hsδ⟩
        rw [glShootingProfile_eqOn_loc b ⟨by linarith [hs.1], hsδ.trans hδ_r0⟩, glLocalProfile_eq]
        exact mul_pos hs.1 (by linarith [(abs_lt.mp (hle1.trans_lt hba1)).1])
      · have hmin : glShootingProfile a s₁ ≤ glShootingProfile a s := hs₁_min ⟨hsδ.le, hs.2⟩
        linarith [(abs_lt.mp ((hK_val s ⟨hs.1.le, hs.2⟩).trans_lt hba2)).1]
    · have hmax : glShootingProfile a s ≤ glShootingProfile a s₂ := hs₂_max ⟨hs.1.le, hs.2⟩
      linarith [(abs_lt.mp ((hK_val s ⟨hs.1.le, hs.2⟩).trans_lt hba3)).2]
    · have hsub : |deriv (glShootingProfile b) r₁ - deriv (glShootingProfile a) r₁| < η / 2 :=
        lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (hK ⟨hb_mem.1.le, hb_mem.2⟩ ⟨ha_mem.1.le, ha_mem.2⟩ r₁ ⟨hr₁.le, le_rfl⟩)) hba4
      linarith [(abs_lt.mp hsub).2]
  · rw [Metric.isOpen_iff]; rintro ⟨a, ha_mem⟩ ⟨_, r₁, hr₁, hdpos, hgt1⟩
    dsimp only at hdpos hgt1
    have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha_mem.1], ha_mem.2⟩
    obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hr₁.le⟩
      ((contDiff_one_iff_deriv.mp (contDiff_one_glShootingProfile ha5)).2).continuousOn
    obtain ⟨K, hK_nn, hK⟩ := exists_glShootingProfile_lipschitz hr₁
    let ε : ℝ := min (deriv (glShootingProfile a) s₀ / (2 * (K + 1)))
      ((glShootingProfile a r₁ - 1) / (2 * (K + 1)))
    refine ⟨ε, lt_min (div_pos (hdpos s₀ hs₀_mem) (by positivity))
      (div_pos (by linarith) (by positivity)), fun ⟨b, hb_mem⟩ hba ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hba; change |b - a| < ε at hba
    have hba1 := mul_abs_sub_lt_half hK_nn (abs_nonneg _) (hba.trans_le (min_le_left _ _))
    have hba2 := mul_abs_sub_lt_half hK_nn (abs_nonneg _) (hba.trans_le (min_le_right _ _))
    refine ⟨hb_mem, r₁, hr₁, fun s hs ↦ ?_, ?_⟩
    · have hmin : deriv (glShootingProfile a) s₀ ≤ deriv (glShootingProfile a) s := hs₀_min hs
      have hsub : |deriv (glShootingProfile b) s - deriv (glShootingProfile a) s| <
          deriv (glShootingProfile a) s₀ / 2 :=
        lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (abs_nonneg _))
          (hK ⟨hb_mem.1.le, hb_mem.2⟩ ⟨ha_mem.1.le, ha_mem.2⟩ s hs)) hba1
      dsimp only; linarith [(abs_lt.mp hsub).1, hdpos s₀ hs₀_mem]
    · have hsub : |glShootingProfile b r₁ - glShootingProfile a r₁| <
          (glShootingProfile a r₁ - 1) / 2 :=
        lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (abs_nonneg _))
          (hK ⟨hb_mem.1.le, hb_mem.2⟩ ⟨ha_mem.1.le, ha_mem.2⟩ r₁ ⟨hr₁.le, le_rfl⟩)) hba2
      dsimp only; linarith [(abs_lt.mp hsub).1]
  · rw [Set.disjoint_left]; rintro a ⟨_, r_neg, hr_neg, h01, hdneg⟩ ⟨_, r_pos, hr_pos, hdpos, hgt1⟩
    rcases le_or_gt r_neg r_pos with hle | hgt
    · exact absurd (hdpos r_neg ⟨hr_neg.le, hle⟩) (not_lt.mpr hdneg.le)
    · exact absurd (h01 r_pos ⟨hr_pos, hgt.le⟩).2 (not_lt.mpr hgt1.le)

private lemma hasDerivAt_glShootingProfile' {a : ℝ} (ha : |a| ≤ 5) (r : ℝ) :
    HasDerivAt (glShootingProfile a) (deriv (glShootingProfile a) r) r := by
  have hd := hasDerivAt_glShootingProfile ha r; rwa [← hd.deriv] at hd

private lemma continuous_deriv_glShootingProfile {a : ℝ} (ha : |a| ≤ 5) :
    Continuous (deriv (glShootingProfile a)) :=
  (contDiff_one_iff_deriv.mp (contDiff_one_glShootingProfile ha)).2

private noncomputable def glShootingQuot (a r : ℝ) : ℝ :=
  if r = 0 then a else glShootingProfile a r / r

private lemma glShootingQuot_continuous {a : ℝ} (ha : |a| ≤ 5) :
    Continuous (glShootingQuot a) := by
  rw [continuous_iff_continuousAt]; intro r
  have hr0_pos : (0 : ℝ) < glMatchRadius := by rw [glMatchRadius_eq]; norm_num
  rcases eq_or_ne r 0 with rfl | hr0
  · have hnhds : Ioo (-glMatchRadius) glMatchRadius ∈ 𝓝 (0 : ℝ) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, hr0_pos⟩
    have hev : glShootingQuot a =ᶠ[𝓝 (0 : ℝ)] (fun u : ℝ ↦ glSeries a (u ^ 2)) := by
      filter_upwards [hnhds] with u hu
      by_cases hu0 : u = 0
      · subst hu0; simp [glShootingQuot, glSeries_zero]
      · simp only [glShootingQuot, hu0, ↓reduceIte,
          glShootingProfile_eqOn_loc a ⟨hu.1.le, hu.2.le⟩, glLocalProfile_eq]; field_simp [hu0]
    have hc : ContinuousAt (fun u : ℝ ↦ glSeries a (u ^ 2)) 0 :=
      ((contDiffOn_glSeries ha).continuousOn.comp (continuous_pow 2).continuousOn fun u hu ↦ by
        have hua := abs_lt.mpr hu; rw [glMatchRadius_eq] at hua
        exact ⟨by nlinarith [sq_nonneg u], by nlinarith [abs_nonneg u, sq_abs u]⟩).continuousAt
        hnhds
    exact hc.congr hev.symm
  · refine ((contDiff_one_glShootingProfile ha).continuous.continuousAt.div
      continuousAt_id hr0).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hr0] with u hu; simp [glShootingQuot, hu]

private lemma hasDerivAt_glShootingQuot {a r : ℝ} (ha : |a| ≤ 5) (hr : 0 < r) :
    HasDerivAt (glShootingQuot a)
      ((r * deriv (glShootingProfile a) r - glShootingProfile a r) / r ^ 2) r := by
  have hev : glShootingQuot a =ᶠ[𝓝 r] fun u ↦ glShootingProfile a u / u := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with u hu; simp [glShootingQuot, hu.ne']
  exact (((hasDerivAt_glShootingProfile' ha r).div (hasDerivAt_id r)
    hr.ne').congr_of_eventuallyEq hev).congr_deriv (by dsimp only [id_eq]; ring)

private lemma hasDerivAt_r2_sub_r {a r : ℝ} (ha : |a| ≤ 5) (hr : 0 < r)
    (hle : |glShootingProfile a r| ≤ 2) :
    HasDerivAt (fun t ↦ t ^ 2 * deriv (glShootingProfile a) t - t * glShootingProfile a t)
      (-(r ^ 2 * (1 - glShootingProfile a r ^ 2) * glShootingProfile a r)) r := by
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  refine ((hp2.mul (hasDerivAt_deriv_glShootingProfile_pos ha hr)).sub
    ((hasDerivAt_id r).mul (hasDerivAt_glShootingProfile' ha r))).congr_deriv ?_
  rw [glClampCubic_eq_pow hle]; dsimp only [id_eq]; field_simp [hr.ne']; ring

private lemma shooting_lt_linear_on {a R : ℝ} (ha : |a| ≤ 5) (hR : 0 < R)
    (h01 : ∀ s ∈ Ioc 0 R, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1) :
    (∀ s ∈ Ioc 0 R, s ^ 2 * deriv (glShootingProfile a) s - s * glShootingProfile a s < 0) ∧
    (∀ s ∈ Ioc 0 R, glShootingProfile a s < a * s) ∧ (AntitoneOn (glShootingQuot a) (Icc 0 R)) := by
  let h : ℝ → ℝ := fun t ↦ t ^ 2 * deriv (glShootingProfile a) t - t * glShootingProfile a t
  have hh_anti : StrictAntiOn h (Icc 0 R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 R)
      (((continuousOn_id.pow 2).mul (continuous_deriv_glShootingProfile ha).continuousOn).sub
        (continuousOn_id.mul (contDiff_one_glShootingProfile ha).continuous.continuousOn))
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; have h01t := h01 t ⟨ht.1, ht.2.le⟩
    rw [(hasDerivAt_r2_sub_r ha ht.1 (by rw [abs_of_pos h01t.1]; linarith [h01t.2])).deriv]
    have h1m : 0 < 1 - glShootingProfile a t ^ 2 := by nlinarith [h01t.1, h01t.2]
    linarith [mul_pos (mul_pos (sq_pos_of_pos ht.1) h1m) h01t.1]
  have hh_neg : ∀ s ∈ Ioc 0 R, h s < 0 := fun s hs ↦ by
    rw [← show h 0 = 0 by dsimp [h]; ring]
    exact hh_anti (left_mem_Icc.mpr hR.le) ⟨hs.1.le, hs.2⟩ hs.1
  have hq_anti : StrictAntiOn (glShootingQuot a) (Icc 0 R) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 R) (glShootingQuot_continuous ha).continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hasDerivAt_glShootingQuot ha ht.1).deriv,
      show (t * deriv (glShootingProfile a) t - glShootingProfile a t) / t ^ 2 = h t / t ^ 3 by
        dsimp [h]; field_simp [ht.1.ne']]
    exact div_neg_of_neg_of_pos (hh_neg t ⟨ht.1, ht.2.le⟩) (pow_pos ht.1 3)
  refine ⟨hh_neg, fun s hs ↦ ?_, hq_anti.antitoneOn⟩
  simpa [glShootingQuot, hs.1.ne', div_lt_iff₀ hs.1] using
    hq_anti (left_mem_Icc.mpr hR.le) ⟨hs.1.le, hs.2⟩ hs.1

private lemma exists_pos_between_zero_one_near_zero {a : ℝ} (ha_pos : 0 < a) (ha5 : |a| ≤ 5) :
    ∃ δ > 0, ∀ s ∈ Ioc 0 δ, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1 := by
  obtain ⟨δ₁, _, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hasDerivAt_glShootingProfile_zero ha5).tendsto_slope_zero_right
      (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : a ∈ Ioo (a / 2) (3 * a / 2))))
  refine ⟨min (δ₁ / 2) (1 / (3 * a)), by positivity, fun s hs ↦ ?_⟩
  have hslope := hδ₁_spec ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact (hs.2.trans (min_le_left _ _)).trans_lt (by linarith)), hs.1⟩
  simp only [zero_add, glShootingProfile_zero, sub_zero, smul_eq_mul] at hslope
  have hs1 : s * (s⁻¹ * glShootingProfile a s) = glShootingProfile a s := by
    rw [← mul_assoc, mul_inv_cancel₀ hs.1.ne', one_mul]
  have hρ_gt : (a / 2) * s < glShootingProfile a s := by
    nlinarith [mul_lt_mul_of_pos_left hslope.1 hs.1]
  have hρ_lt : glShootingProfile a s < (3 * a / 2) * s := by
    nlinarith [mul_lt_mul_of_pos_left hslope.2 hs.1]
  have hmul : (3 * a / 2) * s ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) (by positivity)).trans_eq
      (by field_simp [ha_pos.ne'])
  exact ⟨lt_trans (mul_pos (by linarith) hs.1) hρ_gt, by linarith⟩

private lemma first_exit_zero_one {a B : ℝ} (ha : a ∈ Ioc (0 : ℝ) 5) (_hB : 0 < B)
    (hnot_sub : a ∉ glSubcriticalSet)
    (hne : ({ s ∈ Ioc 0 B | glShootingProfile a s ≤ 0 ∨ 1 ≤ glShootingProfile a s }).Nonempty) :
    ∃ R ∈ Ioc 0 B, glShootingProfile a R = 1 ∧
      ∀ s ∈ Ioo 0 R, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1 := by
  let S : Set ℝ := { s ∈ Ioc 0 B | glShootingProfile a s ≤ 0 ∨ 1 ≤ glShootingProfile a s }
  have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := exists_pos_between_zero_one_near_zero ha.1 ha5
  have hδ_lb : ∀ s ∈ S, δ ≤ s := fun s hs ↦ by
    by_contra hlt; have h01 := hδ_spec s ⟨hs.1.1, le_of_not_ge hlt⟩
    rcases hs.2 with h0 | h1 <;> linarith [h01.1, h01.2]
  let R : ℝ := sInf S
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos (le_csInf hne hδ_lb)
  have hR_leB : R ≤ B :=
    csInf_le_of_le ⟨0, fun t (ht : t ∈ S) ↦ ht.1.1.le⟩ hne.some_mem hne.some_mem.1.2
  have h01_lt : ∀ s ∈ Ioo 0 R, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1 :=
    fun s hs ↦ by
      have hs_not : s ∉ S :=
        fun h ↦ absurd (csInf_le ⟨0, fun t (ht : t ∈ S) ↦ ht.1.1.le⟩ h) (not_le.mpr hs.2)
      simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hs_not
      exact hs_not ⟨hs.1, hs.2.le.trans hR_leB⟩
  have hρ_cont : Continuous (glShootingProfile a) := (contDiff_one_glShootingProfile ha5).continuous
  have hR_ge0 : 0 ≤ glShootingProfile a R := ge_of_tendsto hρ_cont.continuousAt.continuousWithinAt
    (Eventually.mono (Ioo_mem_nhdsLT hR_pos) fun s hs ↦ (h01_lt s hs).1.le)
  have hR_le1 : glShootingProfile a R ≤ 1 := le_of_tendsto hρ_cont.continuousAt.continuousWithinAt
    (Eventually.mono (Ioo_mem_nhdsLT hR_pos) fun s hs ↦ (h01_lt s hs).2.le)
  have hR_mem : R ∈ S := by
    by_contra hnot; simp only [S, mem_ofPred_eq, not_and, not_or, not_le] at hnot
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
      ((hρ_cont.continuousAt (x := R)).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (hnot ⟨hR_pos, hR_leB⟩)))
    obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : R < R + ε)
    have h01s := hε_sub (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (csInf_le ⟨0, fun t (ht : t ∈ S) ↦ ht.1.1.le⟩ hs_S))]; linarith))
    rcases hs_S.2 with h0 | h1 <;> linarith [h01s.1, h01s.2]
  rcases hR_mem.2 with hR_le0 | hR_ge1
  · have hR_eq0 : glShootingProfile a R = 0 := le_antisymm hR_le0 hR_ge0
    have hmid_pos := (h01_lt (R / 2) ⟨by linarith, by linarith⟩).1
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := exists_deriv_eq_slope (glShootingProfile a)
      (by linarith : R / 2 < R) hρ_cont.continuousOn
      fun x _ ↦ (hasDerivAt_glShootingProfile ha5 x).differentiableAt.differentiableWithinAt
    exact absurd ⟨ha, r₁, by linarith [hr₁_mem.1],
      fun s hs ↦ h01_lt s ⟨hs.1, hs.2.trans_lt hr₁_mem.2⟩,
      by rw [hr₁_eq, hR_eq0]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)⟩ hnot_sub
  · exact ⟨R, ⟨hR_pos, hR_leB⟩, le_antisymm hR_le1 hR_ge1, h01_lt⟩

/-- Subcritical endpoint inclusion `(0, 1/8] ⊆ A_-`. -/
theorem Ioc_subset_glSubcriticalSet : Ioc (0 : ℝ) (1 / 8) ⊆ glSubcriticalSet := by
  intro a ha; by_contra ha_not
  have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have ha_mem5 : a ∈ Ioc (0 : ℝ) 5 := ⟨ha.1, by linarith [ha.2]⟩
  let S : Set ℝ := { s ∈ Ioc 0 4 | glShootingProfile a s ≤ 0 ∨ 1 ≤ glShootingProfile a s }
  have hS_empty : S = ∅ := by
    by_contra hne
    obtain ⟨R, hR_mem, hR_eq1, h01_lt⟩ :=
      first_exit_zero_one ha_mem5 (by norm_num) ha_not (Set.nonempty_iff_ne_empty.mpr hne)
    have hρ_cont : Continuous (glShootingProfile a) :=
      (contDiff_one_glShootingProfile ha5).continuous
    have hle_lin : ∀ᶠ s in 𝓝[<] R, glShootingProfile a s ≤ a * s := by
      filter_upwards [Ioo_mem_nhdsLT hR_mem.1] with s hs
      exact (shooting_lt_linear_on ha5 hs.1
        (fun t ht ↦ h01_lt t ⟨ht.1, ht.2.trans_lt hs.2⟩)).2.1 s ⟨hs.1, le_rfl⟩ |>.le
    have hR_le_aR := le_of_tendsto_of_tendsto hρ_cont.continuousAt.continuousWithinAt
      (continuous_const.mul continuous_id).continuousAt.continuousWithinAt hle_lin
    dsimp only [Pi.mul_apply, id_eq] at hR_le_aR; nlinarith [ha.1, ha.2, hR_mem.1, hR_mem.2]
  have h01 : ∀ s ∈ Ioc 0 4, 0 < glShootingProfile a s ∧ glShootingProfile a s < 1 := fun s hs ↦ by
    by_contra hnot; simp only [not_and, not_lt] at hnot
    have hm : s ∈ S := ⟨hs, if h0 : 0 < glShootingProfile a s then Or.inr (hnot h0)
      else Or.inl (not_lt.mp h0)⟩
    rw [hS_empty] at hm; exact hm
  have hd_nn : ∀ s ∈ Ioc 0 4, 0 ≤ deriv (glShootingProfile a) s := fun s hs ↦ by
    by_contra hneg
    exact ha_not ⟨ha_mem5, s, hs.1, fun t ht ↦ h01 t ⟨ht.1, ht.2.trans hs.2⟩, not_le.mp hneg⟩
  have hshoot := shooting_lt_linear_on ha5 (by norm_num : (0 : ℝ) < 4) h01
  have hmono_ρ : MonotoneOn (glShootingProfile a) (Icc 2 4) := monotoneOn_of_deriv_nonneg
    (convex_Icc 2 4) (contDiff_one_glShootingProfile ha5).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_glShootingProfile ha5 x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by rw [interior_Icc] at hx; exact hd_nn x ⟨by linarith [hx.1], hx.2.le⟩
  let G : ℝ → ℝ := fun s ↦ s * deriv (glShootingProfile a) s + glShootingProfile a 2 * s
  have hG_deriv : ∀ s ∈ Ioo 2 4, HasDerivAt G
      (glShootingProfile a s / s - s * (1 - glShootingProfile a s ^ 2) * glShootingProfile a s +
        glShootingProfile a 2) s := fun s hs ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have h01s := h01 s ⟨hs_pos, hs.2.le⟩
    refine (((hasDerivAt_id s).mul (hasDerivAt_deriv_glShootingProfile_pos ha5 hs_pos)).add
      ((hasDerivAt_id s).const_mul (glShootingProfile a 2))).congr_deriv ?_
    dsimp only [id_eq]; rw [glClampCubic_eq_pow (by rw [abs_of_pos h01s.1]; linarith [h01s.2])]
    field_simp [hs_pos.ne']; ring
  have hG_anti : AntitoneOn G (Icc 2 4) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 2 4)
      ((continuousOn_id.mul (continuous_deriv_glShootingProfile ha5).continuousOn).add
        (continuousOn_const.mul continuousOn_id))
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hG_deriv x hx).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hG_deriv s hs).deriv]
    have hs_pos : 0 < s := by linarith [hs.1]
    have h01s := h01 s ⟨hs_pos, hs.2.le⟩
    have hq_le : glShootingProfile a s / s ≤ glShootingProfile a 2 / 2 := by
      simpa [glShootingQuot, hs_pos.ne'] using
        hshoot.2.2 ⟨by norm_num, by norm_num⟩ ⟨hs_pos.le, hs.2.le⟩ hs.1.le
    have hρ_ge := hmono_ρ ⟨le_rfl, by norm_num⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
    have h12s : glShootingProfile a s < 1 / 2 := by
      have := hshoot.2.1 s ⟨hs_pos, hs.2.le⟩; nlinarith [ha.1, ha.2, hs.1, hs.2]
    have h1_sub : 3 / 4 ≤ 1 - glShootingProfile a s ^ 2 := by nlinarith [h01s.1, h12s]
    have hpos2 := (h01 2 ⟨by norm_num, by norm_num⟩).1
    have hprod : 2 * (3 / 4) * glShootingProfile a 2 ≤
        s * (1 - glShootingProfile a s ^ 2) * glShootingProfile a s := by
      linarith [mul_le_mul hs.1.le (mul_le_mul h1_sub hρ_ge hpos2.le (by linarith))
        (by positivity) hs_pos.le]
    linarith
  have hG_le := hG_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (2 : ℝ) ≤ 4)
  have hF2_lt : 2 * deriv (glShootingProfile a) 2 < glShootingProfile a 2 := by
    have := hshoot.1 2 ⟨by norm_num, by norm_num⟩; linarith
  have hρ2_pos := (h01 2 ⟨by norm_num, by norm_num⟩).1
  exact absurd (hd_nn 4 ⟨by norm_num, le_rfl⟩) (not_le.mpr (by dsimp [G] at hG_le; linarith))

private lemma supercritical_quot_lower_on {a r : ℝ} (ha : a ∈ Icc (4 : ℝ) 5) (hr : r ∈ Ioc 0 1)
    (h01 : ∀ s ∈ Icc 0 r, 0 ≤ glShootingProfile a s ∧ glShootingProfile a s ≤ 1) :
    (∀ s ∈ Ioc 0 r, 11 / 3 ≤ glShootingProfile a s / s) ∧
    (∀ s ∈ Icc 0 r, 10 / 3 ≤ deriv (glShootingProfile a) s) := by
  have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  let g₁ : ℝ → ℝ := fun t ↦
    t ^ 2 * deriv (glShootingProfile a) t - t * glShootingProfile a t + t ^ 3 / 3
  have hg₁_deriv : ∀ t ∈ Ioo 0 r, HasDerivAt g₁
      (t ^ 2 * (1 - (1 - glShootingProfile a t ^ 2) * glShootingProfile a t)) t := fun t ht ↦ by
    have hsub := hasDerivAt_r2_sub_r ha5 ht.1
      (by rw [abs_of_nonneg (h01 t ⟨ht.1.le, ht.2.le⟩).1]; linarith [(h01 t ⟨ht.1.le, ht.2.le⟩).2])
    have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
    exact (hsub.add h3).congr_deriv (by ring)
  have hg₁_mono : MonotoneOn g₁ (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      ((((continuousOn_id.pow 2).mul (continuous_deriv_glShootingProfile ha5).continuousOn).sub
        (continuousOn_id.mul (contDiff_one_glShootingProfile ha5).continuous.continuousOn)).add
        ((continuousOn_id.pow 3).div_const 3))
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hg₁_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg₁_deriv t ht).deriv]
    exact mul_nonneg (sq_nonneg t)
      (by nlinarith [(h01 t ⟨ht.1.le, ht.2.le⟩).1, (h01 t ⟨ht.1.le, ht.2.le⟩).2])
  have hg₁_nn : ∀ s ∈ Ioc 0 r,
      -(s ^ 3 / 3) ≤ s ^ 2 * deriv (glShootingProfile a) s - s * glShootingProfile a s :=
    fun s hs ↦ by
      have hle := hg₁_mono (left_mem_Icc.mpr hr.1.le) ⟨hs.1.le, hs.2⟩ hs.1.le
      dsimp [g₁] at hle; rw [show (0 : ℝ) ^ 2 * deriv (glShootingProfile a) 0 -
        0 * glShootingProfile a 0 + 0 ^ 3 / 3 = 0 by ring] at hle; linarith
  let g₂ : ℝ → ℝ := fun t ↦ glShootingQuot a t + t / 3
  have hg₂_mono : MonotoneOn g₂ (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (((glShootingQuot_continuous ha5).continuousOn).add (continuousOn_id.div_const 3))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((hasDerivAt_glShootingQuot ha5 ht.1).fun_add
          ((hasDerivAt_id' t).div_const 3)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [((hasDerivAt_glShootingQuot ha5 ht.1).fun_add ((hasDerivAt_id' t).div_const 3)).deriv,
      show (t * deriv (glShootingProfile a) t - glShootingProfile a t) / t ^ 2 + 1 / 3 =
        ((t ^ 2 * deriv (glShootingProfile a) t - t * glShootingProfile a t + t ^ 3 / 3) /
          t ^ 3) from by field_simp [ht.1.ne']]
    exact div_nonneg (by linarith [hg₁_nn t ⟨ht.1, ht.2.le⟩]) (pow_pos ht.1 3).le
  have hquot_lb : ∀ s ∈ Ioc 0 r, 11 / 3 ≤ glShootingProfile a s / s := fun s hs ↦ by
    have hle := hg₂_mono (left_mem_Icc.mpr hr.1.le) ⟨hs.1.le, hs.2⟩ hs.1.le
    simp only [g₂, glShootingQuot, hs.1.ne', ↓reduceIte] at hle
    have hs_le1 : s ≤ 1 := hs.2.trans hr.2; linarith [ha.1]
  refine ⟨hquot_lb, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [(hasDerivAt_glShootingProfile_zero ha5).deriv]; linarith [ha.1]
  · have hdiv : -(s / 3) ≤ deriv (glShootingProfile a) s - glShootingProfile a s / s := by
      rw [show -(s / 3) = -(s ^ 3 / 3) / s ^ 2 from by field_simp [hs_pos.ne'],
        show deriv (glShootingProfile a) s - glShootingProfile a s / s =
          (s ^ 2 * deriv (glShootingProfile a) s - s * glShootingProfile a s) / s ^ 2 from by
          field_simp [hs_pos.ne']]
      exact div_le_div_of_nonneg_right (hg₁_nn s ⟨hs_pos, hs.2⟩) (sq_nonneg s)
    linarith [hquot_lb s ⟨hs_pos, hs.2⟩, hs.2.trans hr.2]

/-- Supercritical endpoint inclusion `[4, 5] ⊆ A_+`. -/
theorem Icc_subset_glSupercriticalSet : Icc (4 : ℝ) 5 ⊆ glSupercriticalSet := by
  intro a ha; have ha_pos : 0 < a := by linarith [ha.1]
  have ha5 : |a| ≤ 5 := abs_le.mpr ⟨by linarith [ha.1], ha.2⟩
  have ha_not_sub : a ∉ glSubcriticalSet := by
    rintro ⟨_, r₁, hr₁, h01, hdneg⟩
    let r : ℝ := min r₁ 1
    have h01_r : ∀ s ∈ Icc 0 r, 0 ≤ glShootingProfile a s ∧ glShootingProfile a s ≤ 1 := fun s hs ↦
      (eq_or_lt_of_le hs.1).elim (fun h0 ↦ by simp [← h0, glShootingProfile_zero])
        fun hs_pos ↦ have h := h01 s ⟨hs_pos, hs.2.trans (min_le_left _ _)⟩; ⟨h.1.le, h.2.le⟩
    obtain ⟨hq, hd⟩ :=
      supercritical_quot_lower_on ha ⟨lt_min hr₁ zero_lt_one, min_le_right _ _⟩ h01_r
    rcases le_or_gt r₁ 1 with hle1 | hgt1
    · linarith [hd r₁ ⟨hr₁.le, le_min le_rfl hle1⟩]
    · have := hq 1 ⟨zero_lt_one, le_min hgt1.le le_rfl⟩
      have hlt := (h01 1 ⟨zero_lt_one, hgt1.le⟩).2; norm_num at this; linarith
  let S_plus : Set ℝ := { s ∈ Ioc 0 1 | glShootingProfile a s ≤ 0 ∨ 1 ≤ glShootingProfile a s }
  have hS_ne : S_plus.Nonempty := by
    by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
    have h01 : ∀ s ∈ Icc 0 (1 : ℝ), 0 ≤ glShootingProfile a s ∧ glShootingProfile a s ≤ 1 :=
      fun s hs ↦ (eq_or_lt_of_le hs.1).elim (fun h0 ↦ by simp [← h0, glShootingProfile_zero])
        fun hs_pos ↦ by
          have hs_not : s ∉ S_plus := by rw [hne]; exact id
          simp only [S_plus, mem_ofPred_eq, not_and, not_or, not_le] at hs_not
          have hlt := hs_not ⟨hs_pos, hs.2⟩; exact ⟨hlt.1.le, hlt.2.le⟩
    have h1 := (supercritical_quot_lower_on ha ⟨zero_lt_one, le_rfl⟩ h01).1 1 ⟨zero_lt_one, le_rfl⟩
    norm_num at h1; linarith [(h01 1 ⟨zero_le_one, le_rfl⟩).2]
  obtain ⟨R, hR_mem, hR_eq1, h01_lt⟩ :=
    first_exit_zero_one ⟨ha_pos, ha.2⟩ zero_lt_one ha_not_sub hS_ne
  have h01_R : ∀ s ∈ Icc 0 R, 0 ≤ glShootingProfile a s ∧ glShootingProfile a s ≤ 1 := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp [glShootingProfile_zero]
    · rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
      · rw [hR_eq1]; exact ⟨zero_le_one, le_rfl⟩
      · have := h01_lt s ⟨hs_pos, hs_lt⟩; exact ⟨this.1.le, this.2.le⟩
  obtain ⟨_, hd_lb⟩ := supercritical_quot_lower_on ha hR_mem h01_R
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (((continuous_deriv_glShootingProfile ha5).continuousAt (x := R)).preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 10 / 3)
        (hd_lb R ⟨hR_mem.1.le, le_rfl⟩))))
  let r₁ : ℝ := R + ε / 2
  have hd_pos_on : ∀ s ∈ Icc 0 r₁, 0 < deriv (glShootingProfile a) s := fun s hs ↦ by
    rcases le_or_gt s R with hle | hgt
    · exact lt_of_lt_of_le (by norm_num) (hd_lb s ⟨hs.1, hle⟩)
    · exact hε_sub (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]; dsimp [r₁] at hs; linarith [hs.2]))
  have hmono : StrictMonoOn (glShootingProfile a) (Icc R r₁) := strictMonoOn_of_deriv_pos
    (convex_Icc R r₁) (contDiff_one_glShootingProfile ha5).continuous.continuousOn
    fun x hx ↦ by rw [interior_Icc] at hx; exact hd_pos_on x ⟨hR_mem.1.le.trans hx.1.le, hx.2.le⟩
  have hgt1 : 1 < glShootingProfile a r₁ := by
    rw [← hR_eq1]
    exact hmono (left_mem_Icc.mpr (by dsimp [r₁]; linarith))
      (right_mem_Icc.mpr (by dsimp [r₁]; linarith)) (by dsimp [r₁]; linarith)
  exact ⟨⟨ha_pos, ha.2⟩, r₁, by dsimp [r₁]; linarith [hR_mem.1], hd_pos_on, hgt1⟩

/-- Connectedness of `(0, 5]` yields a shooting slope `a_* ∈ (1/8, 4) \ (A_- ∪ A_+)`. -/
theorem exists_glShootingSlope :
    ∃ a : ℝ, a ∈ Ioo (1 / 8 : ℝ) 4 ∧ a ∉ glSubcriticalSet ∧ a ∉ glSupercriticalSet := by
  by_contra hnone; push Not at hnone
  have hcov : (Set.univ : Set (Ioc (0 : ℝ) 5)) ⊆
      (((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSubcriticalSet) ∪
      (((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSupercriticalSet) := by
    rintro ⟨a, ha⟩ _
    by_cases hsub : a ∈ glSubcriticalSet
    · exact Or.inl hsub
    · right
      by_cases h18 : a ≤ 1 / 8
      · exact absurd (Ioc_subset_glSubcriticalSet ⟨ha.1, h18⟩) hsub
      · by_cases h4 : 4 ≤ a
        · exact Icc_subset_glSupercriticalSet ⟨h4, ha.2⟩
        · exact hnone a ⟨not_le.mp h18, not_le.mp h4⟩ hsub
  obtain ⟨hopen_sub, hopen_sup, hdisj⟩ := glShooting_sets_open_disjoint
  have hdisj' := hdisj.preimage ((↑) : Ioc (0 : ℝ) 5 → ℝ)
  have hsub_univ : (((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSubcriticalSet) = Set.univ := by
    have huniv : IsPreconnected (Set.univ : Set (Ioc (0 : ℝ) 5)) :=
      @PreconnectedSpace.isPreconnected_univ (Ioc (0 : ℝ) 5) _
        (Subtype.preconnectedSpace isPreconnected_Ioc)
    exact Set.eq_univ_iff_forall.mpr fun x ↦
      huniv.subset_left_of_subset_union hopen_sub hopen_sup hdisj' hcov
        ⟨⟨1 / 8, ⟨by norm_num, by norm_num⟩⟩, trivial,
          Ioc_subset_glSubcriticalSet ⟨by norm_num, le_rfl⟩⟩ trivial
  have h4_sub : (⟨4, ⟨by norm_num, by norm_num⟩⟩ : Ioc (0 : ℝ) 5) ∈
      ((↑) : Ioc (0 : ℝ) 5 → ℝ) ⁻¹' glSubcriticalSet := by rw [hsub_univ]; trivial
  exact Set.disjoint_left.mp hdisj' h4_sub (Icc_subset_glSupercriticalSet ⟨le_rfl, by norm_num⟩)

/-- Canonical critical shooting slope `a_* ∈ (1/8, 4) \ (A_- ∪ A_+)`. -/
noncomputable def glShootingSlope : ℝ := Classical.choose exists_glShootingSlope

/-- Canonical shooting slope satisfies `1/8 < a_* < 4`. -/
theorem glShootingSlope_mem : glShootingSlope ∈ Ioo (1 / 8 : ℝ) 4 :=
  (Classical.choose_spec exists_glShootingSlope).1

/-- Canonical shooting slope is not subcritical (`a_* ∉ A_-`). -/
theorem glShootingSlope_not_sub : glShootingSlope ∉ glSubcriticalSet :=
  (Classical.choose_spec exists_glShootingSlope).2.1

/-- Canonical shooting slope is not supercritical (`a_* ∉ A_+`). -/
theorem glShootingSlope_not_sup : glShootingSlope ∉ glSupercriticalSet :=
  (Classical.choose_spec exists_glShootingSlope).2.2

/-- Canonical shooting slope satisfies `|a_*| ≤ 5`. -/
theorem glShootingSlope_abs_le_five : |glShootingSlope| ≤ 5 :=
  abs_le.mpr ⟨by linarith [glShootingSlope_mem.1], by linarith [glShootingSlope_mem.2]⟩

/-- Canonical radial degree-one Ginzburg--Landau vortex profile `ρ = ρ̃_{a_*} : ℝ → ℝ`. -/
noncomputable def glVortexProfile (r : ℝ) : ℝ := glShootingProfile glShootingSlope r

/-- Definition unfolding lemma `glVortexProfile r = glShootingProfile glShootingSlope r`. -/
theorem glVortexProfile_eq (r : ℝ) :
    glVortexProfile r = glShootingProfile glShootingSlope r := by rfl

private lemma glVortexProfile_fun_eq : glVortexProfile = glShootingProfile glShootingSlope := rfl

/-- Boundary value `ρ(0) = 0`. -/
@[simp] theorem glVortexProfile_zero : glVortexProfile 0 = 0 := by
  rw [glVortexProfile_eq, glShootingProfile_zero]

/-- Odd symmetry `ρ(-r) = -ρ(r)`. -/
@[simp] theorem glVortexProfile_neg (r : ℝ) : glVortexProfile (-r) = -glVortexProfile r := by
  rw [glVortexProfile_eq, glVortexProfile_eq, glShootingProfile_neg]

/-- Derivative at the origin: `ρ'(0) = a_*`. -/
theorem hasDerivAt_glVortexProfile_zero : HasDerivAt glVortexProfile glShootingSlope 0 :=
  hasDerivAt_glShootingProfile_zero glShootingSlope_abs_le_five

/-- Local power-series agreement `ρ(r) = r g_{a_*}(r^2)` on `[-r₀, r₀]`. -/
theorem glVortexProfile_eq_loc {r : ℝ} (hr : |r| ≤ glMatchRadius) :
    glVortexProfile r = r * glSeries glShootingSlope (r ^ 2) := by
  rw [glVortexProfile_eq, glShootingProfile_eqOn_loc glShootingSlope (abs_le.mp hr),
    glLocalProfile_eq]

private lemma shooting_no_zero_deriv_of_pos_bound {R : ℝ} (_hR : 0 < R)
    (h01 : ∀ s ∈ Ioo 0 R, 0 < glVortexProfile s ∧ glVortexProfile s < 1)
    (hdnn : ∀ s ∈ Ioo 0 R, 0 ≤ deriv glVortexProfile s) :
    ∀ s ∈ Ico 0 R, 0 < deriv glVortexProfile s := by
  intro s hs; by_contra hnot
  have hs_pos : 0 < s := (eq_or_lt_of_le hs.1).elim (fun h0 ↦ by
    rw [← h0, hasDerivAt_glVortexProfile_zero.deriv] at hnot
    exact absurd (by linarith [glShootingSlope_mem.1] : 0 < glShootingSlope) hnot) id
  have hd_eq0 : deriv glVortexProfile s = 0 := le_antisymm (not_lt.mp hnot) (hdnn s ⟨hs_pos, hs.2⟩)
  let S' : Set ℝ := { t ∈ Ioc 0 s | deriv glVortexProfile t = 0 }
  have hS'_ne : S'.Nonempty := ⟨s, ⟨hs_pos, le_rfl⟩, hd_eq0⟩
  have hd_cont := continuous_deriv_glShootingProfile glShootingSlope_abs_le_five
  have hd0_pos : (0 : ℝ) < deriv (glShootingProfile glShootingSlope) 0 := by
    rw [← glVortexProfile_fun_eq, hasDerivAt_glVortexProfile_zero.deriv]
    linarith [glShootingSlope_mem.1]
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp
    ((hd_cont.continuousAt (x := 0)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hd0_pos))
  let s₀ : ℝ := sInf S'
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (half_pos hδ₀_pos) (le_csInf hS'_ne fun t ht ↦ by
    by_contra hlt
    have hpos : 0 < deriv (glShootingProfile glShootingSlope) t :=
      hδ₀_sub (Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1.1]; linarith))
    rw [← glVortexProfile_fun_eq] at hpos; linarith [ht.2])
  have hs₀_le : s₀ ≤ s := csInf_le ⟨0, fun t (ht : t ∈ S') ↦ ht.1.1.le⟩ ⟨⟨hs_pos, le_rfl⟩, hd_eq0⟩
  have hs₀_lt : s₀ < R := hs₀_le.trans_lt hs.2
  have hs₀_eq0 : deriv glVortexProfile s₀ = 0 := by
    by_contra hne
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
      ((hd_cont.continuousAt (x := s₀)).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by rwa [← glVortexProfile_fun_eq])))
    obtain ⟨t, ht_S, ht_lt⟩ := exists_lt_of_csInf_lt hS'_ne (by linarith : s₀ < s₀ + ε)
    have hle := csInf_le ⟨0, fun u (hu : u ∈ S') ↦ hu.1.1.le⟩ ht_S
    have hball : t ∈ Metric.ball s₀ ε :=
      Metric.mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith)
    exact hε_sub hball (by rw [← glVortexProfile_fun_eq]; exact ht_S.2)
  have hpos_left : ∀ t ∈ Ioo 0 s₀, 0 < deriv glVortexProfile t := fun t ht ↦ by
    have ht_not : t ∉ S' :=
      fun h ↦ absurd (csInf_le ⟨0, fun u (hu : u ∈ S') ↦ hu.1.1.le⟩ h) (not_le.mpr ht.2)
    exact lt_of_le_of_ne (hdnn t ⟨ht.1, ht.2.trans hs₀_lt⟩)
      (Ne.symm fun h ↦ ht_not ⟨⟨ht.1, ht.2.le.trans hs₀_le⟩, h⟩)
  have hdd_s₀ := hasDerivAt_deriv_glShootingProfile_pos glShootingSlope_abs_le_five hs₀_pos
  rw [← glVortexProfile_fun_eq] at hdd_s₀
  have hdd_le0 : deriv (deriv glVortexProfile) s₀ ≤ 0 := by
    rw [hdd_s₀.deriv]
    refine le_of_tendsto hdd_s₀.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -s₀ < 0)] with x hx
    rw [smul_eq_mul, hs₀_eq0, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hx.2.le)
      (hpos_left (s₀ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).le
  rcases lt_or_eq_of_le hdd_le0 with hdd_neg | hdd_eq0
  · have hdd_neg' : -(1 / s₀) * deriv glVortexProfile s₀ + 1 / s₀ ^ 2 * glVortexProfile s₀ -
        glVortexProfile s₀ + glClampCubic (glVortexProfile s₀) < 0 := by
      rwa [← hdd_s₀.deriv]
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hdd_s₀.tendsto_slope_zero_right (isOpen_Iio.mem_nhds hdd_neg'))
    let x : ℝ := min (η / 2) ((R - s₀) / 2); have hx_pos : 0 < x := by positivity
    have hslope : x⁻¹ * (deriv glVortexProfile (s₀ + x) - deriv glVortexProfile s₀) < 0 := by
      simpa only [Set.mem_preimage, Set.mem_Iio, smul_eq_mul] using hη_sub ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
        linarith [min_le_left (η / 2) ((R - s₀) / 2)]), hx_pos⟩
    rw [hs₀_eq0, sub_zero] at hslope
    have hd_neg : deriv glVortexProfile (s₀ + x) < 0 := by
      have : 0 < x⁻¹ := inv_pos.mpr hx_pos; nlinarith
    exact absurd (hdnn (s₀ + x) ⟨by linarith, by linarith [min_le_right (η / 2) ((R - s₀) / 2)]⟩)
      (not_le.mpr hd_neg)
  · let φ : ℝ → ℝ := fun r ↦ -(1 / r) * deriv glVortexProfile r +
      (1 / r ^ 2) * glVortexProfile r - (1 - glVortexProfile r ^ 2) * glVortexProfile r
    have hev : deriv (deriv glVortexProfile) =ᶠ[𝓝 s₀] φ := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hs₀_pos, hs₀_lt⟩] with r hr
      have h01r := h01 r hr
      have hdd := hasDerivAt_deriv_glShootingProfile_pos glShootingSlope_abs_le_five hr.1
      rw [← glVortexProfile_fun_eq] at hdd
      rw [hdd.deriv, glClampCubic_eq_pow (by rw [abs_of_pos h01r.1]; linarith [h01r.2])]
      dsimp [φ]; ring
    have hd1 := hasDerivAt_glShootingProfile' glShootingSlope_abs_le_five s₀
    rw [← glVortexProfile_fun_eq] at hd1
    have hd2 : HasDerivAt (deriv glVortexProfile) (deriv (deriv glVortexProfile) s₀) s₀ := by
      rw [hdd_s₀.deriv]; exact hdd_s₀
    have hinv1 : HasDerivAt (fun r : ℝ ↦ -(1 / r)) (1 / s₀ ^ 2) s₀ := by
      simpa only [one_div] using (hasDerivAt_inv hs₀_pos.ne').fun_neg.congr_deriv (by ring)
    have hp2 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s₀) s₀ := by simpa using hasDerivAt_pow 2 s₀
    have hinv2 : HasDerivAt (fun r : ℝ ↦ 1 / r ^ 2) (-2 / s₀ ^ 3) s₀ := by
      simpa only [one_div] using
        (hp2.fun_inv (pow_ne_zero 2 hs₀_pos.ne')).congr_deriv (by field_simp [hs₀_pos.ne'])
    have hsq : HasDerivAt (fun r : ℝ ↦ glVortexProfile r ^ 2)
        (2 * glVortexProfile s₀ * deriv glVortexProfile s₀) s₀ := by
      simpa only [sq] using (hd1.fun_mul hd1).congr_deriv (by ring)
    have hcub : HasDerivAt (fun r : ℝ ↦ (1 - glVortexProfile r ^ 2) * glVortexProfile r)
        ((1 - 3 * glVortexProfile s₀ ^ 2) * deriv glVortexProfile s₀) s₀ :=
      (((hasDerivAt_const s₀ (1 : ℝ)).fun_sub hsq).fun_mul hd1).congr_deriv (by ring)
    have hddd : HasDerivAt (deriv (deriv glVortexProfile))
        (-(2 / s₀ ^ 3) * glVortexProfile s₀) s₀ :=
      ((((hinv1.fun_mul hd2).fun_add (hinv2.fun_mul hd1)).fun_sub hcub).congr_deriv
        (by rw [hs₀_eq0, hdd_eq0]; ring)).congr_of_eventuallyEq hev
    have hlim_neg : -(2 / s₀ ^ 3) * glVortexProfile s₀ < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos two_pos (pow_pos hs₀_pos 3)))
        (h01 s₀ ⟨hs₀_pos, hs₀_lt⟩).1
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hddd.tendsto_slope_zero_left (isOpen_Iio.mem_nhds hlim_neg))
    let δ : ℝ := min (s₀ / 2) (η / 2); have hδ_pos : 0 < δ := by positivity
    have hmono_d : StrictMonoOn (deriv glVortexProfile) (Icc (s₀ - δ) s₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (s₀ - δ) s₀)
        (by rw [← glVortexProfile_fun_eq] at hd_cont; exact hd_cont.continuousOn) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hsl : (t - s₀)⁻¹ *
          (deriv (deriv glVortexProfile) t - deriv (deriv glVortexProfile) s₀) < 0 := by
        simpa only [Set.mem_preimage, Set.mem_Iio, add_sub_cancel, smul_eq_mul] using
          hη_sub ⟨Metric.mem_ball.mpr (by
            rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr ht.2)]
            linarith [ht.1, min_le_right (s₀ / 2) (η / 2)]), sub_neg.mpr ht.2⟩
      rw [hdd_eq0, sub_zero] at hsl
      have : (t - s₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ht.2); nlinarith
    have hlt0 := hmono_d (a := s₀ - δ / 2) ⟨by linarith, by linarith⟩
      (right_mem_Icc.mpr (by linarith)) (by linarith)
    rw [hs₀_eq0] at hlt0
    exact absurd (hpos_left (s₀ - δ / 2)
      ⟨by linarith [min_le_left (s₀ / 2) (η / 2)], by linarith⟩) (not_lt.mpr hlt0.le)

/-- Global positivity and boundedness: `0 < ρ(r) < 1` for all `r > 0`. -/
theorem glVortexProfile_between_zero_one {r : ℝ} (hr : 0 < r) :
    0 < glVortexProfile r ∧ glVortexProfile r < 1 := by
  by_contra hnot; simp only [not_and, not_lt] at hnot
  have hne : ({ t ∈ Ioc 0 r | glShootingProfile glShootingSlope t ≤ 0 ∨
      1 ≤ glShootingProfile glShootingSlope t }).Nonempty :=
    ⟨r, ⟨hr, le_rfl⟩, if h0 : 0 < glVortexProfile r then Or.inr (hnot h0)
      else Or.inl (not_lt.mp h0)⟩
  obtain ⟨R₁, hR₁_mem, hR₁_eq1, h01_lt⟩ := first_exit_zero_one
    ⟨by linarith [glShootingSlope_mem.1], by linarith [glShootingSlope_mem.2]⟩
    hr glShootingSlope_not_sub hne
  have hd_nn : ∀ t ∈ Ioo 0 R₁, 0 ≤ deriv glVortexProfile t := fun t ht ↦ by
    by_contra hneg
    exact glShootingSlope_not_sub ⟨⟨by linarith [glShootingSlope_mem.1],
      by linarith [glShootingSlope_mem.2]⟩, t, ht.1,
      fun u hu ↦ h01_lt u ⟨hu.1, hu.2.trans_lt ht.2⟩, not_le.mp hneg⟩
  have hd_pos_lt := shooting_no_zero_deriv_of_pos_bound hR₁_mem.1 h01_lt hd_nn
  have hd_R₁_nn : 0 ≤ deriv glVortexProfile R₁ := by
    refine ge_of_tendsto (hasDerivAt_glShootingProfile'
      glShootingSlope_abs_le_five R₁).tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (by linarith [hR₁_mem.1] : -R₁ < 0)] with x hx
    rw [smul_eq_mul, hR₁_eq1]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hx.2.le)
      (by linarith [(h01_lt (R₁ + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).2])
  have hd_R₁_pos : 0 < deriv glVortexProfile R₁ := by
    refine lt_of_le_of_ne hd_R₁_nn fun h0 ↦ ?_
    have hdd := hasDerivAt_deriv_glShootingProfile_pos glShootingSlope_abs_le_five hR₁_mem.1
    rw [← glVortexProfile_fun_eq] at hdd
    have hR₁_v : glVortexProfile R₁ = 1 := by rw [glVortexProfile_eq, hR₁_eq1]
    have hdd_val : -(1 / R₁) * deriv glVortexProfile R₁ + (1 / R₁ ^ 2) * glVortexProfile R₁ -
        glVortexProfile R₁ + glClampCubic (glVortexProfile R₁) = 1 / R₁ ^ 2 := by
      rw [← h0, hR₁_v, glClampCubic_eq_pow (by norm_num : |(1 : ℝ)| ≤ 2)]; ring
    rw [hdd_val] at hdd
    have hR₁_pos := hR₁_mem.1
    obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hdd.tendsto_slope_zero_left (isOpen_Ioi.mem_nhds (by positivity : (0 : ℝ) < 1 / R₁ ^ 2)))
    let x : ℝ := -min (R₁ / 2) (η / 2)
    have hx_neg : x < 0 := by dsimp [x]; linarith [lt_min (half_pos hR₁_mem.1) (half_pos hη_pos)]
    have hsl : 0 < x⁻¹ * (deriv glVortexProfile (R₁ + x) - deriv glVortexProfile R₁) := by
      simpa only [Set.mem_preimage, Set.mem_Ioi, smul_eq_mul] using hη_sub ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_neg hx_neg]
        dsimp [x]; linarith [min_le_right (R₁ / 2) (η / 2)]), hx_neg⟩
    rw [← h0, sub_zero] at hsl; have : x⁻¹ < 0 := inv_lt_zero.mpr hx_neg
    exact absurd (hd_pos_lt (R₁ + x) ⟨by dsimp [x]; linarith [min_le_left (R₁ / 2) (η / 2)],
      by linarith⟩) (not_lt.mpr (by nlinarith))
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp
    (((continuous_deriv_glShootingProfile glShootingSlope_abs_le_five).continuousAt
      (x := R₁)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hd_R₁_pos))
  let r₁ : ℝ := R₁ + ε / 2
  have hd_pos_on : ∀ t ∈ Icc 0 r₁, 0 < deriv glVortexProfile t := fun t ht ↦ by
    rcases lt_or_ge t R₁ with hlt | hge
    · exact hd_pos_lt t ⟨ht.1, hlt⟩
    · exact hε_sub (Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; dsimp [r₁] at ht; linarith [ht.2]))
  have hmono : StrictMonoOn glVortexProfile (Icc R₁ r₁) := strictMonoOn_of_deriv_pos
    (convex_Icc R₁ r₁)
    (contDiff_one_glShootingProfile glShootingSlope_abs_le_five).continuous.continuousOn
    fun t ht ↦ by rw [interior_Icc] at ht; exact hd_pos_on t ⟨hR₁_mem.1.le.trans ht.1.le, ht.2.le⟩
  have hr₁_gt1 : 1 < glVortexProfile r₁ := by
    rw [← hR₁_eq1]
    exact hmono (left_mem_Icc.mpr (by dsimp [r₁]; linarith))
      (right_mem_Icc.mpr (by dsimp [r₁]; linarith)) (by dsimp [r₁]; linarith)
  exact glShootingSlope_not_sup ⟨⟨by linarith [glShootingSlope_mem.1],
    by linarith [glShootingSlope_mem.2]⟩, r₁, by dsimp [r₁]; linarith [hR₁_mem.1], hd_pos_on,
    hr₁_gt1⟩

/-- `0 < ρ(r)` for all `r > 0`. -/
theorem glVortexProfile_pos {r : ℝ} (hr : 0 < r) : 0 < glVortexProfile r :=
  (glVortexProfile_between_zero_one hr).1

/-- `ρ(r) < 1` for all `r > 0`. -/
theorem glVortexProfile_lt_one {r : ℝ} (hr : 0 < r) : glVortexProfile r < 1 :=
  (glVortexProfile_between_zero_one hr).2

/-- Global strict monotonicity: `ρ'(r) > 0` for all `r : ℝ`. -/
theorem deriv_glVortexProfile_pos (r : ℝ) : 0 < deriv glVortexProfile r := by
  have hd_pos_nonneg : ∀ s ≥ 0, 0 < deriv glVortexProfile s := fun s hs ↦
    shooting_no_zero_deriv_of_pos_bound (by linarith : 0 < s + 1)
      (fun t ht ↦ glVortexProfile_between_zero_one ht.1)
      (fun t ht ↦ by
        by_contra hneg
        exact glShootingSlope_not_sub ⟨⟨by linarith [glShootingSlope_mem.1],
          by linarith [glShootingSlope_mem.2]⟩, t, ht.1,
          fun u hu ↦ glVortexProfile_between_zero_one hu.1, not_le.mp hneg⟩) s ⟨hs, by linarith⟩
  rcases le_or_gt 0 r with hr | hr
  · exact hd_pos_nonneg r hr
  · have hpos := hd_pos_nonneg (-r) (by linarith)
    have hcomp : HasDerivAt (fun x ↦ -glVortexProfile (-x)) (deriv glVortexProfile (-r)) r := by
      have h0 := (hasDerivAt_glShootingProfile' glShootingSlope_abs_le_five (-r)).comp r
        (hasDerivAt_neg r)
      rw [← glVortexProfile_fun_eq] at h0
      simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using h0.fun_neg
    rw [show (fun x ↦ -glVortexProfile (-x)) = glVortexProfile from
      funext fun x ↦ by rw [glVortexProfile_neg, neg_neg]] at hcomp
    rwa [hcomp.deriv]

/-- `glVortexProfile` solves the unclamped radial degree-one Ginzburg--Landau ODE on `(0, +∞)`. -/
theorem isGinzburgLandauVortexODE_glVortexProfile :
    IsGinzburgLandauVortexODE glVortexProfile (Ioi 0) := by
  refine isGinzburgLandauVortexODE_glShootingProfile_of_abs_le_two glShootingSlope_abs_le_five
    Subset.rfl fun r hr ↦ ?_
  have h01 := glVortexProfile_between_zero_one hr
  rw [← glVortexProfile_eq, abs_of_pos h01.1]; linarith [h01.2]

/-- Limit at infinity: `lim_{r → +∞} ρ(r) = 1`. -/
theorem tendsto_glVortexProfile_atTop : Tendsto glVortexProfile atTop (𝓝 1) := by
  have hmono : Monotone glVortexProfile := monotone_of_deriv_nonneg
    ((contDiff_one_glShootingProfile glShootingSlope_abs_le_five).differentiable (by norm_num))
    fun x ↦ (deriv_glVortexProfile_pos x).le
  have hle1 : ∀ r : ℝ, glVortexProfile r ≤ 1 := fun r ↦ by
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · rw [← neg_neg r, glVortexProfile_neg]; linarith [glVortexProfile_pos (neg_pos.mpr hr)]
    · rw [glVortexProfile_zero]; norm_num
    · exact (glVortexProfile_lt_one hr).le
  have hbdd : BddAbove (Set.range glVortexProfile) := ⟨1, by rintro _ ⟨r, rfl⟩; exact hle1 r⟩
  let L : ℝ := ⨆ r : ℝ, glVortexProfile r
  have hten : Tendsto glVortexProfile atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_eq1 : L = 1 := by
    by_contra hne
    have hL_lt1 : L < 1 := lt_of_le_of_ne (ciSup_le hle1) hne
    have h1_pos := glVortexProfile_pos zero_lt_one
    have hc_pos : 0 < (1 - L ^ 2) * glVortexProfile 1 :=
      mul_pos (by nlinarith [le_trans h1_pos.le (le_ciSup hbdd 1)]) h1_pos
    let R₂ : ℝ := max 1 (2 / ((1 - L ^ 2) * glVortexProfile 1) + 1)
    let F : ℝ → ℝ := fun r ↦ r * deriv glVortexProfile r
    have hF_deriv : ∀ r ≥ R₂, HasDerivAt F
        (glVortexProfile r / r - r * (1 - glVortexProfile r ^ 2) * glVortexProfile r) r := by
      intro r hr; have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [R₂]; positivity) hr
      have h01r := glVortexProfile_between_zero_one hr_pos
      refine ((hasDerivAt_id r).mul
        (hasDerivAt_deriv_glShootingProfile_pos glShootingSlope_abs_le_five hr_pos)).congr_deriv ?_
      dsimp only [id_eq]
      rw [glClampCubic_eq_pow (by rw [← glVortexProfile_eq, abs_of_pos h01r.1]; linarith [h01r.2]),
        ← glVortexProfile_eq]; field_simp [hr_pos.ne']; ring
    have hG_anti : AntitoneOn (fun r ↦ F r + r) (Ici R₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici R₂)
        ((continuousOn_id.mul (continuous_deriv_glShootingProfile
          glShootingSlope_abs_le_five).continuousOn).add continuousOn_id)
        (fun r hr ↦ by rw [interior_Ici] at hr; exact ((hF_deriv r hr.le).fun_add
          (hasDerivAt_id' r)).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
      rw [interior_Ici] at hr; rw [((hF_deriv r hr.le).fun_add (hasDerivAt_id' r)).deriv]
      have hr_pos : 0 < r := lt_of_lt_of_le (by dsimp [R₂]; positivity) hr.le
      have h01r := glVortexProfile_between_zero_one hr_pos
      have hr_ge1 : 1 ≤ r := (le_max_left _ _).trans hr.le
      have hdiv_le : glVortexProfile r / r ≤ 1 := (div_le_one hr_pos).mpr (h01r.2.le.trans hr_ge1)
      have hρ_le_L : glVortexProfile r ≤ L := le_ciSup hbdd r
      have hterm1 : (1 - L ^ 2) * glVortexProfile 1 ≤
          (1 - glVortexProfile r ^ 2) * glVortexProfile r :=
        mul_le_mul (by nlinarith [h01r.1]) (hmono hr_ge1) h1_pos.le (by nlinarith [h01r.1, h01r.2])
      have hge2 : 2 / ((1 - L ^ 2) * glVortexProfile 1) ≤ r := by
        linarith [(le_max_right (1 : ℝ) (2 / ((1 - L ^ 2) * glVortexProfile 1) + 1)).trans hr.le]
      have hterm2 : 2 ≤ r * ((1 - L ^ 2) * glVortexProfile 1) :=
        (div_mul_cancel₀ (2 : ℝ) hc_pos.ne').symm.le.trans
          (mul_le_mul_of_nonneg_right hge2 hc_pos.le)
      linarith [mul_le_mul_of_nonneg_left hterm1 hr_pos.le]
    let R₃ : ℝ := R₂ + max 0 (F R₂) + 1
    have hR₃_ge : R₂ ≤ R₃ := by dsimp [R₃]; linarith [le_max_left (0 : ℝ) (F R₂)]
    have hanti_step := hG_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hR₃_ge) hR₃_ge
    dsimp [R₃] at hanti_step
    linarith [le_max_right (0 : ℝ) (F R₂), mul_pos (lt_of_lt_of_le (by dsimp [R₂]; positivity)
      hR₃_ge) (deriv_glVortexProfile_pos R₃)]
  rwa [hL_eq1] at hten

/-- `glVortexProfile` is a radial degree-one Ginzburg--Landau vortex profile. -/
theorem isGinzburgLandauVortexProfile_glVortexProfile :
    IsGinzburgLandauVortexProfile glVortexProfile :=
  (isGinzburgLandauVortexProfile_iff glVortexProfile).mpr
    ⟨(contDiff_one_glShootingProfile glShootingSlope_abs_le_five).continuous.continuousOn,
      glVortexProfile_zero, isGinzburgLandauVortexODE_glVortexProfile,
      tendsto_glVortexProfile_atTop⟩

/-- Global smoothness: `glVortexProfile ∈ C^∞(ℝ)`. -/
theorem contDiff_glVortexProfile : ContDiff ℝ ∞ glVortexProfile := by
  have hIoi : ContDiffOn ℝ ∞ glVortexProfile (Ioi 0) := by
    refine contDiffOn_infty.mpr fun k ↦ ?_
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 3 with hk | hk
      · exact (contDiffOn_two_glShootingProfile glShootingSlope_abs_le_five).of_le (by
          norm_cast; omega)
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 2 := ⟨k - 2, by omega⟩
        rw [show ((n + 2 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 from rfl,
          contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun r _ ↦ (hasDerivAt_glShootingProfile
            glShootingSlope_abs_le_five r).differentiableAt.differentiableWithinAt, by simp, ?_⟩
        rw [show (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = (n : ℕ∞) + 1 from rfl,
          contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun r hr ↦ by
            have hdd := hasDerivAt_deriv_glShootingProfile_pos glShootingSlope_abs_le_five hr
            rw [← glVortexProfile_fun_eq] at hdd; exact hdd.differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have hc_n := ih n (by omega)
        have hd_n : ContDiffOn ℝ n (deriv glVortexProfile) (Ioi 0) :=
          (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi |>.mp (ih (n + 1) (by omega))).2.2
        have heq : EqOn (deriv (deriv glVortexProfile)) (fun r : ℝ ↦
            -(1 / r) * deriv glVortexProfile r + (1 / r ^ 2) * glVortexProfile r -
              (1 - glVortexProfile r ^ 2) * glVortexProfile r) (Ioi 0) := fun r hr ↦ by
          linarith [((isGinzburgLandauVortexODE_iff _ _).mp
            isGinzburgLandauVortexODE_glVortexProfile r hr).2.2.2]
        exact ((((contDiffOn_const.div contDiffOn_id fun _ hr ↦ ne_of_gt hr).neg.mul hd_n).add
          ((contDiffOn_const.div (contDiffOn_id.pow 2)
            fun _ hr ↦ pow_ne_zero 2 (ne_of_gt hr)).mul hc_n)).sub
          ((contDiffOn_const.sub (hc_n.pow 2)).mul hc_n)).congr heq
  have hIio : ContDiffOn ℝ ∞ glVortexProfile (Iio 0) :=
    ((hIoi.comp contDiff_neg.contDiffOn fun _ hr ↦ neg_pos.mpr hr).neg).congr fun r _ ↦ by
      dsimp only [Pi.neg_apply, Function.comp_apply]; rw [glVortexProfile_neg, neg_neg]
  have hr0_pos : (0 : ℝ) < glMatchRadius := by rw [glMatchRadius_eq]; norm_num
  have hIoo : ContDiffOn ℝ ∞ glVortexProfile (Ioo (-glMatchRadius) glMatchRadius) :=
    ((contDiffOn_glLocalProfile glShootingSlope_abs_le_five).mono fun r hr ↦ by
      rw [glMatchRadius_eq] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩).congr
      fun r hr ↦ by rw [glVortexProfile_eq, glShootingProfile_eqOn_loc glShootingSlope
        ⟨hr.1.le, hr.2.le⟩]
  rw [contDiff_iff_contDiffAt]; intro r; rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact hIio.contDiffAt (isOpen_Iio.mem_nhds hr)
  · exact hIoo.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hr0_pos⟩)
  · exact hIoi.contDiffAt (isOpen_Ioi.mem_nhds hr)

/-- Fifth-order near-zero remainder bound for `|r| ≤ 1/10`. -/
theorem glVortexProfile_near_zero_fifth {r : ℝ} (hr : |r| ≤ glMatchRadius) :
    |glVortexProfile r - glShootingSlope * r + (glShootingSlope / 8) * r ^ 3| ≤
      (2500 * glShootingSlope / 27) * |r| ^ 5 := by
  rw [glVortexProfile_eq_loc hr]
  have ha_pos : 0 < glShootingSlope := by linarith [glShootingSlope_mem.1]
  have h5r2 : 25 * r ^ 2 ≤ 1 / 4 := by
    rw [glMatchRadius_eq] at hr; have := abs_le.mp hr; nlinarith [sq_nonneg r]
  have hsumm : Summable (fun n : ℕ ↦ glSeriesCoeff glShootingSlope n * (r ^ 2) ^ n) := by
    refine ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_left glShootingSlope).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg r) n)]
    have hcb := (abs_glSeriesCoeff_le glShootingSlope_abs_le_five n).trans
      (div_le_self (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    rw [abs_of_pos ha_pos] at hcb
    calc |glSeriesCoeff glShootingSlope n| * (r ^ 2) ^ n
        ≤ glShootingSlope * (25 * r ^ 2) ^ n := by rw [mul_pow, ← mul_assoc]; gcongr
      _ ≤ glShootingSlope * (1 / 4 : ℝ) ^ n := by gcongr
  have hsum : HasSum (fun n : ℕ ↦ glSeriesCoeff glShootingSlope n * (r ^ 2) ^ n)
      (glSeries glShootingSlope (r ^ 2)) := by rw [glSeries_eq]; exact hsumm.hasSum
  have htail := ((hasSum_nat_add_iff' 2).mpr hsum).tsum_eq
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    mul_one, pow_one, glSeriesCoeff_zero, glSeriesCoeff_one] at htail
  have hsub : glSeries glShootingSlope (r ^ 2) - glShootingSlope + (glShootingSlope / 8) * r ^ 2 =
      ∑' m : ℕ, glSeriesCoeff glShootingSlope (m + 2) * (r ^ 2) ^ (m + 2) := by linarith
  rw [show r * glSeries glShootingSlope (r ^ 2) - glShootingSlope * r +
      (glShootingSlope / 8) * r ^ 3 = r * (glSeries glShootingSlope (r ^ 2) - glShootingSlope +
        (glShootingSlope / 8) * r ^ 2) by ring, abs_mul, hsub]
  have hterm_bd : ∀ m : ℕ, ‖glSeriesCoeff glShootingSlope (m + 2) * (r ^ 2) ^ (m + 2)‖ ≤
      (625 * glShootingSlope / 9) * |r| ^ 4 * (1 / 4 : ℝ) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sq_nonneg r) _)]
    have hcb := (abs_glSeriesCoeff_le glShootingSlope_abs_le_five (m + 2)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 9) (by
        have : (3 : ℝ) ≤ (m + 2 : ℕ) + 1 := by norm_cast; omega
        nlinarith))
    rw [abs_of_pos ha_pos] at hcb
    have hpow2 : (25 : ℝ) ^ (m + 2) * (r ^ 2) ^ (m + 2) = 625 * |r| ^ 4 * (25 * r ^ 2) ^ m := by
      rw [show |r| ^ 4 = (|r| ^ 2) ^ 2 by ring, sq_abs, mul_pow]; ring
    calc |glSeriesCoeff glShootingSlope (m + 2)| * (r ^ 2) ^ (m + 2)
        ≤ (glShootingSlope / 9) * (625 * |r| ^ 4 * (25 * r ^ 2) ^ m) := by
          rw [← hpow2, ← mul_assoc]; gcongr; exact hcb.trans_eq (by ring)
      _ ≤ (glShootingSlope / 9) * (625 * |r| ^ 4 * (1 / 4 : ℝ) ^ m) := by gcongr
      _ = (625 * glShootingSlope / 9) * |r| ^ 4 * (1 / 4 : ℝ) ^ m := by ring
  have hgeom : Summable (fun m : ℕ ↦ (625 * glShootingSlope / 9) * |r| ^ 4 * (1 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hnorm_sum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
  have htsum_bd : |∑' m : ℕ, glSeriesCoeff glShootingSlope (m + 2) * (r ^ 2) ^ (m + 2)| ≤
      (2500 * glShootingSlope / 27) * |r| ^ 4 :=
    ((norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_bd hgeom)).trans_eq (by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring)
  calc |r| * |∑' m : ℕ, glSeriesCoeff glShootingSlope (m + 2) * (r ^ 2) ^ (m + 2)|
      ≤ |r| * ((2500 * glShootingSlope / 27) * |r| ^ 4) := by gcongr
    _ = (2500 * glShootingSlope / 27) * |r| ^ 5 := by ring

/-- Cubic near-zero remainder bound `|ρ(r) - a_* r| ≤ C |r|^3`. -/
theorem glVortexProfile_near_zero_cubed :
    ∃ C > 0, ∃ δ > 0, ∀ r ∈ Icc (-δ) δ,
      |glVortexProfile r - glShootingSlope * r| ≤ C * |r| ^ 3 := by
  have ha_pos : 0 < glShootingSlope := by linarith [glShootingSlope_mem.1]
  have hr0_pos : (0 : ℝ) < glMatchRadius := by rw [glMatchRadius_eq]; norm_num
  refine ⟨glShootingSlope / 8 + 2500 * glShootingSlope / 27 * glMatchRadius ^ 2,
    by positivity, glMatchRadius, hr0_pos, fun r hr ↦ ?_⟩
  have h5 := glVortexProfile_near_zero_fifth (abs_le.mpr hr)
  have h1 := abs_sub (glVortexProfile r - glShootingSlope * r + (glShootingSlope / 8) * r ^ 3)
    ((glShootingSlope / 8) * r ^ 3)
  rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < glShootingSlope / 8),
    add_sub_cancel_right] at h1
  have hr2 : |r| ^ 5 ≤ glMatchRadius ^ 2 * |r| ^ 3 := by
    have := pow_le_pow_left₀ (abs_nonneg r) (abs_le.mpr hr) 2
    nlinarith [pow_nonneg (abs_nonneg r) 3]
  nlinarith [mul_le_mul_of_nonneg_left hr2 (by positivity : 0 ≤ 2500 * glShootingSlope / 27)]

end Shooting

section Uniqueness

private lemma hasDerivAt_glMoment {u : ℝ → ℝ} (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 * deriv u s - s * u s) (-(t ^ 2 * (1 - u t ^ 2) * u t)) t := by
  have hode := (isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode t ht
  have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  refine ((hp2.fun_mul hode.2.2.1.hasDerivAt).fun_sub
    ((hasDerivAt_id t).fun_mul hode.2.1.hasDerivAt)).congr_deriv ?_
  have hdd_eq : deriv (deriv u) t =
      -(1 / t * deriv u t) + 1 / t ^ 2 * u t - (1 - u t ^ 2) * u t := by linarith [hode.2.2.2]
  rw [hdd_eq]; dsimp only [id_eq]; field_simp [ht.ne']; ring

private lemma glMoment_integrand_continuousOn {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    {r : ℝ} : ContinuousOn (fun t : ℝ ↦ t ^ 2 * (1 - u t ^ 2) * u t) (Icc 0 r) :=
  ((continuousOn_id.pow 2).mul (continuousOn_const.sub ((hu_cont.mono fun _ (ht : _ ∈ Icc 0 r) ↦
    ht.1).pow 2))).mul (hu_cont.mono fun _ (ht : _ ∈ Icc 0 r) ↦ ht.1)

private lemma glMoment_diff_eq {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    (r ^ 2 * deriv u r - r * u r) - (ε ^ 2 * deriv u ε - ε * u ε) =
      (∫ t in (0 : ℝ)..ε, t ^ 2 * (1 - u t ^ 2) * u t) -
        ∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t := by
  have hg_cont := glMoment_integrand_continuousOn hu_cont (r := r)
  have hftc : (r ^ 2 * deriv u r - r * u r) - (ε ^ 2 * deriv u ε - ε * u ε) =
      ∫ t in ε..r, -(t ^ 2 * (1 - u t ^ 2) * u t) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := ε) (b := r)
      (f := fun s : ℝ ↦ s ^ 2 * deriv u s - s * u s)
      (fun t ht ↦ hasDerivAt_glMoment hu_ode (lt_of_lt_of_le hε (uIcc_of_le hεr ▸ ht).1))
      (ContinuousOn.intervalIntegrable
        (uIcc_of_le hεr ▸ hg_cont.neg.mono (Icc_subset_Icc hε.le le_rfl)))).symm
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    ((hg_cont.mono (Icc_subset_Icc le_rfl hεr)).intervalIntegrable_of_Icc hε.le)
    ((hg_cont.mono (Icc_subset_Icc hε.le le_rfl)).intervalIntegrable_of_Icc hεr)
  rw [hftc, intervalIntegral.integral_neg]; linarith

private lemma tendsto_glMoment_tail_zero {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, t ^ 2 * (1 - u t ^ 2) * u t) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * (1 - u t ^ 2) * u t
  have hg_cont : ContinuousOn g (Icc 0 r) := glMoment_integrand_continuousOn hu_cont
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  rw [Metric.tendsto_nhdsWithin_nhds]; intro η hη
  refine ⟨min r (η / (2 * max C 1)), by positivity, fun ε hε_pos hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos] at hε_dist
  have hε_r : ε ≤ r := hε_dist.le.trans (min_le_left _ _)
  have hbound : |∫ t in (0 : ℝ)..ε, g t| ≤ max C 1 * ε := calc
    _ ≤ ∫ t in (0 : ℝ)..ε, |g t| := intervalIntegral.abs_integral_le_integral_abs hε_pos.le
    _ ≤ ∫ t in (0 : ℝ)..ε, max C 1 := intervalIntegral.integral_mono_on hε_pos.le
          ((hg_cont.mono (Icc_subset_Icc le_rfl hε_r)).intervalIntegrable_of_Icc hε_pos.le).abs
          intervalIntegrable_const fun t ht ↦
            (Real.norm_eq_abs (g t) ▸ hC t ⟨ht.1, ht.2.trans hε_r⟩).trans (le_max_left C 1)
    _ = max C 1 * ε := by simp [smul_eq_mul, mul_comm]
  have hmax_pos : (0 : ℝ) < max C 1 := by positivity
  have hmul : max C 1 * ε < η / 2 := (mul_lt_mul_of_pos_left
    (hε_dist.trans_le (min_le_right _ _)) hmax_pos).trans_eq (by field_simp [hmax_pos.ne'])
  rw [Real.dist_eq, sub_zero]; linarith

private lemma glMoment_tendsto_exists {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    ∃ L : ℝ, Tendsto (fun ε : ℝ ↦ ε ^ 2 * deriv u ε - ε * u ε) (𝓝[>] 0) (𝓝 L) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 * (1 - u t ^ 2) * u t
  let L : ℝ := (1 ^ 2 * deriv u 1 - 1 * u 1) + ∫ t in (0 : ℝ)..1, g t
  have hL_lim : Tendsto (fun ε : ℝ ↦ L - ∫ t in (0 : ℝ)..ε, g t) (𝓝[>] 0) (𝓝 L) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_glMoment_tail_zero hu_cont zero_lt_one)
  refine ⟨L, hL_lim.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  dsimp only [L, g]; linarith [glMoment_diff_eq hu_cont hu_ode hε.1 hε.2.le]

private lemma glOriginReg_unit_bound {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) : ∃ M_u ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ M_u := by
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu_cont.mono (fun _ ht ↦ ht.1 : Icc (0 : ℝ) 1 ⊆ Ici 0))
  exact ⟨M_u, by simpa [hu0] using hM_u 0 ⟨le_rfl, zero_le_one⟩,
    fun t ht ↦ by simpa only [Real.norm_eq_abs] using hM_u t ht⟩

private lemma glMoment_limit_pos_absurd {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) {L : ℝ} (hL_pos : 0 < L)
    (hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * deriv u ε) (𝓝[>] 0) (𝓝 L)) : False := by
  obtain ⟨M_u, _, hM_u⟩ := glOriginReg_unit_bound hu_cont hu0
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim (isOpen_Ioi.mem_nhds (show L / 2 < L by linarith)))
  let δ : ℝ := min 1 (η / 2); have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hη_pos)
  let F : ℝ → ℝ := fun t ↦ u t + L / (2 * t)
  have hinv_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun s : ℝ ↦ L / (2 * s)) (-L / (2 * t ^ 2)) t := fun t ht ↦
    (((hasDerivAt_inv ht).const_mul (L / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)).congr_deriv (by field_simp [ht])
  have hF_mono : MonotoneOn F (Ioc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 δ)
      ((hu_cont.mono fun t (ht : t ∈ Ioc 0 δ) ↦ ht.1.le).add (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id) fun t ht ↦ mul_ne_zero two_ne_zero ht.1.ne'))
      (fun t ht ↦ by
        rw [interior_Ioc] at ht
        exact (((isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode t ht.1).2.1.hasDerivAt.fun_add
          (hinv_deriv t ht.1.ne')).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    have hode := (isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode t ht.1
    rw [(hode.2.1.hasDerivAt.fun_add (hinv_deriv t ht.1.ne')).deriv,
      show deriv u t + -L / (2 * t ^ 2) = (2 * t ^ 2 * deriv u t - L) / (2 * t ^ 2) by
        field_simp [ht.1.ne']; ring]
    have hbd_t : L / 2 < t ^ 2 * deriv u t := hη_sub ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact lt_trans ht.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))), ht.1⟩
    exact div_nonneg (by linarith) (by positivity)
  let B : ℝ := M_u + |F δ| + 1; have hB_pos : 0 < B := by dsimp [B]; positivity
  let ε : ℝ := min (δ / 2) (L / (4 * B)); have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_mem : ε ∈ Ioc 0 δ := ⟨hε_pos, (min_le_left _ _).trans (by linarith)⟩
  have hmono_ineq := hF_mono hε_mem ⟨hδ_pos, le_rfl⟩ hε_mem.2
  have hL_div : 2 * B ≤ L / (2 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (min_le_right (δ / 2) (L / (4 * B)))
      (by positivity : 0 ≤ 4 * B)
    rw [mul_div_cancel₀ L (by positivity)] at hmul; linarith
  have h1 : -M_u ≤ u ε := (abs_le.mp (hM_u ε ⟨hε_pos.le, hε_mem.2.trans (min_le_left _ _)⟩)).1
  have hFδ : F δ ≤ |F δ| := le_abs_self _; dsimp [F, B] at hmono_ineq hFδ; linarith

/-- Origin moment limit: `lim_{r → 0⁺} (r^2 u'(r) - r u(r)) = 0` for any continuous solution `u`
on `[0, +∞)` vanishing at `0`. -/
theorem glOriginReg_tendsto_zero {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ r ^ 2 * deriv u r - r * u r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L, hL⟩ := glMoment_tendsto_exists hu_cont hu_ode
  have hru : Tendsto (fun ε : ℝ ↦ ε * u ε) (𝓝[>] 0) (𝓝 0) := by
    have hu_nhds : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      (hu_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    simpa [hu0] using hid.mul hu_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ ε ^ 2 * deriv u ε) (𝓝[>] 0) (𝓝 L) := by
    simpa only [sub_add_cancel, add_zero] using hL.add hru
  have hL_eq0 : L = 0 := by
    rcases lt_trichotomy L 0 with hL_neg | rfl | hL_pos
    · have hneg_ode : IsGinzburgLandauVortexODE (-u) (Ioi 0) :=
        (isGinzburgLandauVortexODE_iff (-u) (Ioi 0)).mpr fun r hr ↦ by
          have h := (isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode r hr
          have hd1 : deriv (-u) = -deriv u := by ext t; simp
          refine ⟨h.1, h.2.1.neg, by rw [hd1]; exact h.2.2.1.neg, ?_⟩
          rw [hd1]; simp only [Pi.neg_apply, deriv.neg]; linear_combination -h.2.2.2
      exact False.elim (glMoment_limit_pos_absurd hu_cont.neg (by simp [hu0]) hneg_ode
        (neg_pos.mpr hL_neg) (by simpa [deriv.neg] using hlim.neg))
    · rfl
    · exact False.elim (glMoment_limit_pos_absurd hu_cont hu0 hu_ode hL_pos hlim)
  rwa [hL_eq0] at hL

/-- Exact moment integral identity `r^2 u'(r) - r u(r) = -∫ t in 0..r, t^2 (1 - u(t)^2) u(t)`. -/
theorem glOriginReg_integral_eq {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * deriv u r - r * u r = -∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t := by
  let L_rhs : ℝ := -∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t
  have hten_r : Tendsto (fun ε : ℝ ↦ (r ^ 2 * deriv u r - r * u r) -
      (ε ^ 2 * deriv u ε - ε * u ε)) (𝓝[>] 0) (𝓝 (r ^ 2 * deriv u r - r * u r)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (glOriginReg_tendsto_zero hu_cont hu0 hu_ode)
  have hten_i := (tendsto_glMoment_tail_zero hu_cont hr).add (tendsto_const_nhds (x := L_rhs))
  rw [zero_add] at hten_i
  have hev : (fun ε : ℝ ↦ (r ^ 2 * deriv u r - r * u r) - (ε ^ 2 * deriv u ε - ε * u ε)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..ε, t ^ 2 * (1 - u t ^ 2) * u t) + L_rhs) := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    dsimp only [L_rhs]; linarith [glMoment_diff_eq hu_cont hu_ode hε.1 hε.2.le]
  exact tendsto_nhds_unique hten_r (hten_i.congr' hev.symm)

private lemma hasDerivAt_glQuot {u : ℝ → ℝ} (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0))
    {r : ℝ} (hr : 0 < r) : HasDerivAt (fun t : ℝ ↦ u t / t) ((r * deriv u r - u r) / r ^ 2) r :=
  (((isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode r hr).2.1.hasDerivAt.fun_div
    (hasDerivAt_id r) hr.ne').congr_deriv (by dsimp only [id_eq]; ring)

private lemma glQuot_deriv_abs_le {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0)) (hu0 : u 0 = 0)
    (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) {r A : ℝ} (hr : 0 < r)
    (hA : |∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t| ≤ A * r ^ 3) :
    |deriv (fun t : ℝ ↦ u t / t) r| ≤ A := by
  rw [(hasDerivAt_glQuot hu_ode hr).deriv,
    show (r * deriv u r - u r) / r ^ 2 = (r ^ 2 * deriv u r - r * u r) / r ^ 3 by
      field_simp [hr.ne'], glOriginReg_integral_eq hu_cont hu0 hu_ode hr,
    abs_div, abs_neg, abs_of_pos (pow_pos hr 3), div_le_iff₀ (pow_pos hr 3)]
  exact hA

private lemma glQuot_lipschitz_on_unit {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    ∃ K ≥ 0, ∀ r₁ ∈ Ioc (0 : ℝ) 1, ∀ r₂ ∈ Ioc (0 : ℝ) 1, r₁ ≤ r₂ →
      |u r₂ / r₂ - u r₁ / r₁| ≤ K * (r₂ - r₁) := by
  obtain ⟨M_u, hM_nn, hM_u⟩ := glOriginReg_unit_bound hu_cont hu0
  let C₀ : ℝ := (1 + M_u ^ 2) * M_u
  have hderiv_bd : ∀ r ∈ Ioc (0 : ℝ) 1, |deriv (fun t : ℝ ↦ u t / t) r| ≤ C₀ / 3 := fun r hr ↦ by
    have hr_pos : 0 < r := hr.1
    refine glQuot_deriv_abs_le hu_cont hu0 hu_ode hr_pos ?_
    calc |∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t|
        ≤ ∫ t in (0 : ℝ)..r, |t ^ 2 * (1 - u t ^ 2) * u t| :=
          intervalIntegral.abs_integral_le_integral_abs hr_pos.le
      _ ≤ ∫ t in (0 : ℝ)..r, C₀ * t ^ 2 := intervalIntegral.integral_mono_on hr_pos.le
            ((glMoment_integrand_continuousOn hu_cont).intervalIntegrable_of_Icc hr_pos.le).abs
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r) fun t ht ↦ by
          have hut := hM_u t ⟨ht.1, ht.2.trans hr.2⟩
          have h1u : |1 - u t ^ 2| ≤ 1 + M_u ^ 2 :=
            abs_le.mpr ⟨by nlinarith [abs_le.mp hut], by linarith [sq_nonneg (u t), sq_nonneg M_u]⟩
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left h1u (sq_nonneg t)) hut
            (abs_nonneg _) (by positivity)).trans_eq (by dsimp [C₀]; ring)
      _ = (C₀ / 3) * r ^ 3 := by
          rw [intervalIntegral.integral_const_mul, _root_.integral_pow]; norm_num; ring
  refine ⟨C₀ / 3, by positivity, fun r₁ hr₁ r₂ hr₂ hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt; · simp
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ u t / t) hlt
      ((hu_cont.mono fun t (ht : t ∈ Icc r₁ r₂) ↦ (hr₁.1.trans_le ht.1).le).div
        continuousOn_id fun t ht ↦ (hr₁.1.trans_le ht.1).ne') fun t ht ↦
        (hasDerivAt_glQuot hu_ode (hr₁.1.trans ht.1)).differentiableAt.differentiableWithinAt
  rw [show u r₂ / r₂ - u r₁ / r₁ = deriv (fun t : ℝ ↦ u t / t) c * (r₂ - r₁) by
    rw [hc_eq]; field_simp [(sub_pos.mpr hlt).ne'], abs_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact mul_le_mul_of_nonneg_right (hderiv_bd c ⟨hr₁.1.trans hc_mem.1, hc_mem.2.le.trans hr₂.2⟩)
    (sub_nonneg.mpr hle)

/-- Existence of the limiting slope `a = lim_{r → 0⁺} u(r) / r` in `ℝ`. -/
theorem glOriginReg_exists_tendsto_quot {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    ∃ a : ℝ, Tendsto (fun r : ℝ ↦ u r / r) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨K, hK_nn, hK⟩ := glQuot_lipschitz_on_unit hu_cont hu0 hu_ode
  have hcauchy : CauchySeq (fun n : ℕ ↦ u (1 / (n + 1 : ℝ)) / (1 / (n + 1 : ℝ))) := by
    rw [Metric.cauchySeq_iff]; intro ε hε; let N : ℕ := Nat.ceil (K / ε) + 1
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hle1 (k : ℕ) : 1 / (k + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hleN {k : ℕ} (hk : N ≤ k) : 1 / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
    have hquot : |u (1 / (m + 1 : ℝ)) / (1 / (m + 1 : ℝ)) -
        u (1 / (n + 1 : ℝ)) / (1 / (n + 1 : ℝ))| ≤ K * |1 / (m + 1 : ℝ) - 1 / (n + 1 : ℝ)| := by
      rcases le_total (1 / (m + 1 : ℝ)) (1 / (n + 1 : ℝ)) with hmn | hnm
      · rw [abs_sub_comm, abs_sub_comm (1 / (m + 1 : ℝ)), abs_of_nonneg (sub_nonneg.mpr hmn)]
        exact hK _ ⟨by positivity, hle1 m⟩ _ ⟨by positivity, hle1 n⟩ hmn
      · rw [abs_of_nonneg (sub_nonneg.mpr hnm)]
        exact hK _ ⟨by positivity, hle1 n⟩ _ ⟨by positivity, hle1 m⟩ hnm
    have hKN : K / (N + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN_gt : K / ε < (N + 1 : ℝ) := by dsimp [N]; push_cast; linarith [Nat.le_ceil (K / ε)]
      rw [div_lt_iff₀ hε] at hN_gt; linarith
    have h0inv (k : ℕ) : (0 : ℝ) ≤ 1 / (k + 1 : ℝ) := by positivity
    rw [Real.dist_eq]
    calc _ ≤ K * (1 / (N + 1 : ℝ)) := hquot.trans (mul_le_mul_of_nonneg_left (abs_le.mpr
          ⟨by linarith [h0inv m, hleN hn], by linarith [h0inv n, hleN hm]⟩) hK_nn)
      _ = K / (N + 1 : ℝ) := by ring
      _ < ε := hKN
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨a, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
  refine ⟨min 1 (ε / (2 * (K + 1))), by positivity, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hr_le1 : r ≤ 1 := hr_dist.le.trans (min_le_left _ _)
  let n : ℕ := max N (Nat.ceil (1 / r)); have hn_pos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hn_le_r : 1 / (n + 1 : ℝ) ≤ r := by
    have hn1 : 1 / r ≤ (n + 1 : ℝ) := by
      have : (Nat.ceil (1 / r) : ℝ) ≤ n := by exact_mod_cast le_max_right N _
      linarith [Nat.le_ceil (1 / r)]
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hr_pos] at hn1; nlinarith
  have h1 := (hK (1 / (n + 1 : ℝ)) ⟨hn_pos, hn_le_r.trans hr_le1⟩ r ⟨hr_pos, hr_le1⟩
    hn_le_r).trans (mul_le_mul_of_nonneg_left (show r - 1 / (n + 1 : ℝ) ≤ r by linarith [hn_pos])
      hK_nn)
  have h2 : |u (1 / (n + 1 : ℝ)) / (1 / (n + 1 : ℝ)) - a| < ε / 2 := by
    simpa only [Real.dist_eq] using hN n (le_max_left _ _)
  have hKr : K * r < ε / 2 := by
    calc K * r ≤ (K + 1) * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
      _ < (K + 1) * (ε / (2 * (K + 1))) :=
          mul_lt_mul_of_pos_left (hr_dist.trans_le (min_le_right _ _)) (by positivity)
      _ = ε / 2 := by field_simp [(by positivity : (K + 1 : ℝ) ≠ 0)]
  rw [Real.dist_eq]
  exact (abs_sub_le (u r / r) (u (1 / (n + 1 : ℝ)) / (1 / (n + 1 : ℝ))) a).trans_lt (by linarith)

/-- Sharp origin bound `(u(r) / r)' = O(r)` on `(0, 1]`. -/
theorem glOriginReg_quot_deriv_bound {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1, |deriv (fun t : ℝ ↦ u t / t) r| ≤ C * r := by
  obtain ⟨M_u, _, hM_u⟩ := glOriginReg_unit_bound hu_cont hu0
  obtain ⟨K, hK_nn, hK⟩ := glQuot_lipschitz_on_unit hu_cont hu0 hu_ode
  let M_q : ℝ := |u 1| + K + 1; have hMq_pos : 0 < M_q := by positivity
  have hlin_bd : ∀ t ∈ Ioc (0 : ℝ) 1, |u t| ≤ M_q * t := fun t ht ↦ by
    have hdiff := hK t ht 1 ⟨zero_lt_one, le_rfl⟩ ht.2; rw [div_one] at hdiff
    have h1 : |u t / t| - |u 1| ≤ |u 1 - u t / t| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have hquot : |u t / t| ≤ M_q := by
      dsimp [M_q]; linarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : 1 - t ≤ 1) hK_nn]
    calc |u t| = |u t / t| * t := by rw [abs_div, abs_of_pos ht.1, div_mul_cancel₀ _ ht.1.ne']
      _ ≤ M_q * t := mul_le_mul_of_nonneg_right hquot ht.1.le
  let B₀ : ℝ := (1 + M_u ^ 2) * M_q; refine ⟨B₀ / 4 + 1, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := hr.1
  refine glQuot_deriv_abs_le hu_cont hu0 hu_ode hr_pos ?_
  have hint_le : |∫ t in (0 : ℝ)..r, t ^ 2 * (1 - u t ^ 2) * u t| ≤ (B₀ / 4) * r ^ 4 := calc
    _ ≤ ∫ t in (0 : ℝ)..r, |t ^ 2 * (1 - u t ^ 2) * u t| :=
        intervalIntegral.abs_integral_le_integral_abs hr_pos.le
    _ ≤ ∫ t in (0 : ℝ)..r, B₀ * t ^ 3 := intervalIntegral.integral_mono_on hr_pos.le
          ((glMoment_integrand_continuousOn hu_cont).intervalIntegrable_of_Icc hr_pos.le).abs
          ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 r) fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · simp [hu0]
        · have hut := hM_u t ⟨ht_pos.le, ht.2.trans hr.2⟩
          have h1u : |1 - u t ^ 2| ≤ 1 + M_u ^ 2 :=
            abs_le.mpr ⟨by nlinarith [abs_le.mp hut], by linarith [sq_nonneg (u t), sq_nonneg M_u]⟩
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left h1u (sq_nonneg t))
            (hlin_bd t ⟨ht_pos, ht.2.trans hr.2⟩) (abs_nonneg _) (by positivity)).trans_eq
            (by dsimp [B₀]; ring)
    _ = (B₀ / 4) * r ^ 4 := by
        rw [intervalIntegral.integral_const_mul, _root_.integral_pow]; norm_num; ring
  exact (hint_le.trans (mul_le_mul_of_nonneg_right (by linarith : B₀ / 4 ≤ B₀ / 4 + 1)
    (pow_nonneg hr_pos.le 4))).trans_eq (by ring)

private lemma tendsto_of_abs_le_const_mul {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hf : ∀ r ∈ Ioc (0 : ℝ) 1, |f r| ≤ C * r) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  refine ⟨min 1 (ε / (2 * C)), by positivity, fun r hr_pos hr_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
  have hmul : C * r < ε / 2 := (mul_lt_mul_of_pos_left (hr_dist.trans_le (min_le_right _ _))
    hC).trans_eq (by field_simp [hC.ne'])
  rw [Real.dist_eq, sub_zero]; linarith [hf r ⟨hr_pos, hr_dist.le.trans (min_le_left _ _)⟩]

private lemma glProfile_deriv_quot_tendsto_zero {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Ici 0))
    (hu0 : u 0 = 0) (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ deriv (fun t : ℝ ↦ u t / glVortexProfile t) r) (𝓝[>] 0) (𝓝 0) := by
  let ρ : ℝ → ℝ := glVortexProfile
  have hρ_cont : ContinuousOn ρ (Ici 0) := contDiff_glVortexProfile.continuous.continuousOn
  obtain ⟨a, ha⟩ := glOriginReg_exists_tendsto_quot hu_cont hu0 hu_ode
  obtain ⟨Cu, hCu_pos, hCu⟩ := glOriginReg_quot_deriv_bound hu_cont hu0 hu_ode
  obtain ⟨Cρ, hCρ_pos, hCρ⟩ := glOriginReg_quot_deriv_bound hρ_cont glVortexProfile_zero
    isGinzburgLandauVortexODE_glVortexProfile
  have ha_star_pos : 0 < glShootingSlope := by linarith [glShootingSlope_mem.1]
  have hqρ_lim : Tendsto (fun r : ℝ ↦ ρ r / r) (𝓝[>] 0) (𝓝 glShootingSlope) := by
    simpa only [zero_add, glVortexProfile_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      hasDerivAt_glVortexProfile_zero.tendsto_slope_zero_right
  have h_quot_deriv : ∀ᶠ r in 𝓝[>] (0 : ℝ), deriv (fun t : ℝ ↦ u t / ρ t) r =
      (deriv (fun t : ℝ ↦ u t / t) r * (ρ r / r) - (u r / r) * deriv (fun t : ℝ ↦ ρ t / t) r) /
        (ρ r / r) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hqu := hasDerivAt_glQuot hu_ode hr.1
    have hqρ := hasDerivAt_glQuot isGinzburgLandauVortexODE_glVortexProfile hr.1
    have hquot := (hqu.deriv ▸ hqu).fun_div (hqρ.deriv ▸ hqρ)
      (div_ne_zero (glVortexProfile_pos hr.1).ne' hr.1.ne')
    have hev : (fun t : ℝ ↦ (u t / t) / (ρ t / t)) =ᶠ[𝓝 r] (fun t : ℝ ↦ u t / ρ t) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr.1] with t ht; field_simp [ht.ne']
    exact (hquot.congr_of_eventuallyEq hev.symm).deriv
  have hnum : Tendsto (fun r : ℝ ↦ deriv (fun t : ℝ ↦ u t / t) r * (ρ r / r) -
      (u r / r) * deriv (fun t : ℝ ↦ ρ t / t) r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, mul_zero, sub_zero] using ((tendsto_of_abs_le_const_mul hCu_pos hCu).mul
      hqρ_lim).sub (ha.mul (tendsto_of_abs_le_const_mul hCρ_pos hCρ))
  have hlim_rhs := hnum.div (hqρ_lim.pow 2) (pow_ne_zero 2 ha_star_pos.ne')
  rw [zero_div] at hlim_rhs; exact hlim_rhs.congr' (h_quot_deriv.mono fun _ h ↦ h.symm)

private lemma glLyapunov_hasDerivAt {u : ℝ → ℝ} (hu_ode : IsGinzburgLandauVortexODE u (Ioi 0))
    {r : ℝ} (hr : 0 < r) : let v : ℝ → ℝ := fun t ↦ u t / glVortexProfile t
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * deriv v t ^ 2 - (1 / 4) * glVortexProfile t ^ 2 * (1 - v t ^ 2) ^ 2)
      (-(1 / r + 2 * deriv glVortexProfile r / glVortexProfile r) * deriv v r ^ 2 -
        (1 / 2) * glVortexProfile r * deriv glVortexProfile r * (1 - v r ^ 2) ^ 2) r := by
  let ρ : ℝ → ℝ := glVortexProfile; let v : ℝ → ℝ := fun t ↦ u t / ρ t
  have hode_u := (isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode r hr
  have hode_ρ :=
    (isGinzburgLandauVortexODE_iff ρ (Ioi 0)).mp isGinzburgLandauVortexODE_glVortexProfile r hr
  have hρr_pos := glVortexProfile_pos hr
  have hv1 : HasDerivAt v ((deriv u r * ρ r - u r * deriv ρ r) / ρ r ^ 2) r :=
    hode_u.2.1.hasDerivAt.fun_div hode_ρ.2.1.hasDerivAt hρr_pos.ne'
  have hnum := (hode_u.2.2.1.hasDerivAt.fun_mul hode_ρ.2.1.hasDerivAt).fun_sub
    (hode_u.2.1.hasDerivAt.fun_mul hode_ρ.2.2.1.hasDerivAt)
  have hden : HasDerivAt (fun t : ℝ ↦ ρ t ^ 2) (2 * ρ r * deriv ρ r) r := by
    simpa only [sq] using
      (hode_ρ.2.1.hasDerivAt.fun_mul hode_ρ.2.1.hasDerivAt).congr_deriv (by ring)
  have hquot : HasDerivAt (fun t : ℝ ↦ (deriv u t * ρ t - u t * deriv ρ t) / ρ t ^ 2)
      (((deriv (deriv u) r * ρ r - u r * deriv (deriv ρ) r) * ρ r ^ 2 -
        (deriv u r * ρ r - u r * deriv ρ r) * (2 * ρ r * deriv ρ r)) / (ρ r ^ 2) ^ 2) r :=
    (hnum.fun_div hden (pow_ne_zero 2 hρr_pos.ne')).congr_deriv (by ring)
  have hev_dv : deriv v =ᶠ[𝓝 r] (fun t : ℝ ↦ (deriv u t * ρ t - u t * deriv ρ t) / ρ t ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact (((isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode t ht).2.1.hasDerivAt.fun_div
      ((isGinzburgLandauVortexODE_iff ρ (Ioi 0)).mp
        isGinzburgLandauVortexODE_glVortexProfile t ht).2.1.hasDerivAt
      (glVortexProfile_pos ht).ne').deriv
  have hddu : deriv (deriv u) r = -(1 / r * deriv u r) + 1 / r ^ 2 * u r - (1 - u r ^ 2) * u r := by
    linarith [hode_u.2.2.2]
  have hddρ : deriv (deriv ρ) r = -(1 / r * deriv ρ r) + 1 / r ^ 2 * ρ r - (1 - ρ r ^ 2) * ρ r := by
    linarith [hode_ρ.2.2.2]
  have hv2_val : ((deriv (deriv u) r * ρ r - u r * deriv (deriv ρ) r) * ρ r ^ 2 -
      (deriv u r * ρ r - u r * deriv ρ r) * (2 * ρ r * deriv ρ r)) / (ρ r ^ 2) ^ 2 =
      -(1 / r + 2 * deriv ρ r / ρ r) * deriv v r + ρ r ^ 2 * v r * (v r ^ 2 - 1) := by
    rw [hddu, hddρ, hv1.deriv]; dsimp only [ρ, v]; simp only [div_pow]
    field_simp [hr.ne', hρr_pos.ne']; ring
  have hv2 := (hquot.congr_of_eventuallyEq hev_dv).congr_deriv hv2_val
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * deriv v t ^ 2) (deriv v r *
      (-(1 / r + 2 * deriv ρ r / ρ r) * deriv v r + ρ r ^ 2 * v r * (v r ^ 2 - 1))) r := by
    simpa only [sq] using ((hv2.fun_mul hv2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - v t ^ 2) (-2 * v r * deriv v r) r := by
    simpa only [sq] using ((hasDerivAt_const r (1 : ℝ)).fun_sub
      ((hv1.deriv ▸ hv1).fun_mul (hv1.deriv ▸ hv1))).congr_deriv (by ring)
  have h1mv2_sq : HasDerivAt (fun t : ℝ ↦ (1 - v t ^ 2) ^ 2)
      (2 * (1 - v r ^ 2) * (-2 * v r * deriv v r)) r := by
    simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
  have hden4 : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) * ρ t ^ 2) ((1 / 2 : ℝ) * ρ r * deriv ρ r) r :=
    (hden.const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
  exact (hterm1.fun_sub (hden4.fun_mul h1mv2_sq)).congr_deriv (by dsimp only [ρ, v]; ring)

/-- Global uniqueness: any `IsGinzburgLandauVortexProfile u` agrees with `glVortexProfile` on
`[0, +∞)`. -/
theorem eq_glVortexProfile_of_isGinzburgLandauVortexProfile {u : ℝ → ℝ}
    (hu : IsGinzburgLandauVortexProfile u) : ∀ r ≥ 0, u r = glVortexProfile r := by
  rcases (isGinzburgLandauVortexProfile_iff u).mp hu with ⟨hu_cont, hu0, hu_ode, hu_lim⟩
  let ρ : ℝ → ℝ := glVortexProfile; let v : ℝ → ℝ := fun r ↦ u r / ρ r
  let L : ℝ → ℝ := fun r ↦ (1 / 2) * deriv v r ^ 2 - (1 / 4) * ρ r ^ 2 * (1 - v r ^ 2) ^ 2
  have hv_cont : ContinuousOn v (Ioi 0) :=
    (hu_cont.mono Ioi_subset_Ici_self).div contDiff_glVortexProfile.continuous.continuousOn
      fun r hr ↦ (glVortexProfile_pos hr).ne'
  have hdv_cont : ContinuousOn (deriv v) (Ioi 0) := by
    have heq : EqOn (deriv v) (fun r : ℝ ↦ (deriv u r * ρ r - u r * deriv ρ r) / ρ r ^ 2)
        (Ioi 0) := fun r hr ↦
      (((isGinzburgLandauVortexODE_iff u (Ioi 0)).mp hu_ode r hr).2.1.hasDerivAt.fun_div
        ((isGinzburgLandauVortexODE_iff ρ (Ioi 0)).mp
          isGinzburgLandauVortexODE_glVortexProfile r hr).2.1.hasDerivAt
          (glVortexProfile_pos hr).ne').deriv
    have hdu_cont : ContinuousOn (deriv u) (Ioi 0) :=
      fun r hr ↦ ((isGinzburgLandauVortexODE_iff u (Ioi 0)).mp
        hu_ode r hr).2.2.1.continuousAt.continuousWithinAt
    exact (((hdu_cont.mul contDiff_glVortexProfile.continuous.continuousOn).sub
      ((hu_cont.mono Ioi_subset_Ici_self).mul
        (contDiff_one_iff_deriv.mp (contDiff_glVortexProfile.of_le (by simp))).2.continuousOn)).div
      (contDiff_glVortexProfile.continuous.continuousOn.pow 2)
      fun r hr ↦ pow_ne_zero 2 (glVortexProfile_pos hr).ne').congr heq
  have hL_anti : AntitoneOn L (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ((continuousOn_const.mul (hdv_cont.pow 2)).sub
      ((continuousOn_const.mul (contDiff_glVortexProfile.continuous.continuousOn.pow 2)).mul
        ((continuousOn_const.sub (hv_cont.pow 2)).pow 2))) (fun r hr ↦
          (glLyapunov_hasDerivAt hu_ode (by
            rw [interior_Ioi] at hr; exact hr)).differentiableAt.differentiableWithinAt)
      fun r hr ↦ ?_
    rw [interior_Ioi, mem_Ioi] at hr; rw [(glLyapunov_hasDerivAt hu_ode hr).deriv]
    have hρ_pos : 0 < ρ r := glVortexProfile_pos hr
    have hdρ_pos : 0 < deriv ρ r := deriv_glVortexProfile_pos r
    have h1 : 0 ≤ (1 / r + 2 * deriv ρ r / ρ r) * deriv v r ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ρ r * deriv ρ r * (1 - v r ^ 2) ^ 2 := by positivity
    dsimp only [ρ, v] at h1 h2; linarith
  obtain ⟨a, ha_lim⟩ := glOriginReg_exists_tendsto_quot hu_cont hu0 hu_ode
  have hqρ_lim : Tendsto (fun r : ℝ ↦ ρ r / r) (𝓝[>] 0) (𝓝 glShootingSlope) := by
    simpa only [zero_add, glVortexProfile_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      hasDerivAt_glVortexProfile_zero.tendsto_slope_zero_right
  have hv_lim0 : Tendsto v (𝓝[>] 0) (𝓝 (a / glShootingSlope)) := by
    have ha_star_pos : 0 < glShootingSlope := by linarith [glShootingSlope_mem.1]
    refine (ha_lim.div hqρ_lim ha_star_pos.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    change (u r / r) / (ρ r / r) = u r / ρ r; field_simp [hr.ne', (glVortexProfile_pos hr).ne']
  have hρ_lim0 : Tendsto ρ (𝓝[>] 0) (𝓝 0) := by
    simpa only [ρ, glVortexProfile_zero] using (contDiff_glVortexProfile.continuous.continuousAt
      (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hL_lim0 : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have ht1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((glProfile_deriv_quot_tendsto_zero hu_cont hu0 hu_ode).pow 2)
    have ht2 := ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (hρ_lim0.pow 2)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hv_lim0.pow 2)).pow 2)
    simpa only [L, ρ, v, zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero] using ht1.sub ht2
  have hv_lim_inf : Tendsto v atTop (𝓝 1) := by
    simpa only [Pi.div_def, v, div_one] using hu_lim.div tendsto_glVortexProfile_atTop one_ne_zero
  have hL_lb_lim :
      Tendsto (fun R : ℝ ↦ -(1 / 4 : ℝ) * ρ R ^ 2 * (1 - v R ^ 2) ^ 2) atTop (𝓝 0) := by
    convert ((tendsto_const_nhds (x := -(1 / 4 : ℝ))).mul (tendsto_glVortexProfile_atTop.pow 2)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub (hv_lim_inf.pow 2)).pow 2) using 2; norm_num
  have hL_zero : ∀ r > 0, L r = 0 := fun r hr ↦ le_antisymm
    (le_of_tendsto_of_tendsto tendsto_const_nhds hL_lim0
      (Eventually.mono (Ioo_mem_nhdsGT hr) fun ε hε ↦ hL_anti hε.1 hr hε.2.le))
    (le_of_tendsto_of_tendsto hL_lb_lim tendsto_const_nhds
      (Eventually.mono (eventually_ge_atTop r) fun R hR ↦ by
        have hanti := hL_anti hr (lt_of_lt_of_le hr hR) hR
        have hsq : 0 ≤ (1 / 2 : ℝ) * deriv v R ^ 2 := by positivity
        dsimp only [L] at hanti ⊢; linarith))
  have hv_sq_one : ∀ r > 0, v r ^ 2 = 1 := fun r hr ↦ by
    have hderiv0 : deriv L r = 0 := (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hr)] with t ht
      exact hL_zero t ht)).trans (deriv_const r (0 : ℝ))
    rw [(glLyapunov_hasDerivAt hu_ode hr).deriv] at hderiv0
    have hρ_pos : 0 < ρ r := glVortexProfile_pos hr
    have hdρ_pos : 0 < deriv ρ r := deriv_glVortexProfile_pos r
    have ht1 : 0 ≤ (1 / r + 2 * deriv ρ r / ρ r) * deriv v r ^ 2 := by positivity
    dsimp only [ρ, v] at hderiv0 ht1 hρ_pos hdρ_pos
    have ht2_nn : 0 ≤ (1 / 2 : ℝ) * glVortexProfile r * deriv glVortexProfile r *
        (1 - (u r / glVortexProfile r) ^ 2) ^ 2 := by positivity
    have ht2_zero : (1 / 2 : ℝ) * glVortexProfile r * deriv glVortexProfile r *
        (1 - (u r / glVortexProfile r) ^ 2) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp ht2_zero).resolve_left (by positivity))]
  have hv_one : ∀ r > 0, v r = 1 := fun r hr ↦ (sq_eq_one_iff.mp (hv_sq_one r hr)).resolve_right
    fun hm1 ↦ by
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hv_lim_inf (isOpen_Ioi.mem_nhds zero_lt_one))
      let R : ℝ := max (r + 1) R₀
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc
        (by dsimp [R]; linarith [le_max_left (r + 1) R₀])
        (hv_cont.mono fun t ht ↦ lt_of_lt_of_le hr ht.1)
        ⟨by linarith, (hR₀ R (le_max_right _ _)).le⟩
      have hcsq := hv_sq_one c (lt_of_lt_of_le hr hc_mem.1); rw [hc_eq] at hcsq; norm_num at hcsq
  intro r hr; rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact hu0.trans glVortexProfile_zero.symm
  · exact (div_eq_one_iff_eq (glVortexProfile_pos hr_pos).ne').mp (hv_one r hr_pos)

end Uniqueness

end PaperLib.ODE

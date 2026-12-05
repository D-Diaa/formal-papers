/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BlockResolvent
public import PaperLib.Probability.RandomMatrixUniversality.LogCutoffKL
public import PaperLib.Probability.RandomMatrixUniversality.BlockDiagMap
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockIBP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Local Energy Shift Map and Pushforward Density

Constructs the `C¹` log-cutoff local shift diffeomorphism
`localShiftMap E₀ d₁ d₂ δ₁ t = t + δ₁ * logCutoff E₀ d₁ d₂ t` and develops its analytical
properties for conditional GOE block Gibbs measures `goeCondBlockMeasure`:

1. Continuity of `logCutoffDeriv` and the clamped `log`-Lipschitz bound
   `abs_logCutoff_sub_le_clamped`.
2. Derivative bounds, strict monotonicity, surjectivity, and the continuous global inverse
   `localShiftInv`.
3. Deterministic shift comparison bounds `abs_imResBlk_localShiftMap_sub_le` and
   `abs_blockResProd_localShiftMap_sub_le` on `rigidBlockBox`.
4. The pushforward Radon--Nikodym density `localShiftDensity` with respect to
   `goeCondBlockMeasure`, uniform `log`-density bounds (`abs_log_localShiftDensity_le`),
   change-of-variables (`integral_mul_localShiftDensity_eq`), normalization
   (`integral_localShiftDensity_eq_one`), and the KL-divergence pull-back identity
   `kl_localShiftDensity_eq`.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Topology BigOperators

namespace ProbabilityTheory

/-! ### 1. Continuity of `logCutoffDeriv` and clamped `log`-Lipschitz property -/

private lemma hermiteStepDeriv_eq_clamp (x : ℝ) :
    hermiteStepDeriv x = -6 * min (max x 0) 1 * (1 - min (max x 0) 1) := by
  rw [hermiteStepDeriv_def]
  split_ifs with h0 h1
  · simp [max_eq_right h0]
  · have h0' : 0 ≤ x := by linarith
    simp [max_eq_left h0', min_eq_right h1]
  · have h0' : 0 ≤ x := by linarith
    have h1' : x ≤ 1 := by linarith
    simp [max_eq_left h0', min_eq_left h1']

theorem continuous_hermiteStepDeriv : Continuous hermiteStepDeriv := by
  have heq : hermiteStepDeriv =
      fun x : ℝ ↦ -6 * min (max x 0) 1 * (1 - min (max x 0) 1) :=
    funext hermiteStepDeriv_eq_clamp
  rw [heq]
  have hc : Continuous (fun x : ℝ ↦ min (max x 0) 1) :=
    (continuous_id.max continuous_const).min continuous_const
  exact (continuous_const.mul hc).mul (continuous_const.sub hc)

theorem continuous_logCutoffDeriv {E₀ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    Continuous (logCutoffDeriv E₀ d₁ d₂) := by
  have hL : Real.log (d₂ / d₁) ≠ 0 :=
    (Real.log_pos ((one_lt_div hd₁).mpr hd)).ne'
  let s₁ : Set ℝ := {t : ℝ | |t - E₀| ≤ d₁}
  let s₂ : Set ℝ := {t : ℝ | d₁ ≤ |t - E₀|}
  have hs₁ : IsClosed s₁ :=
    isClosed_le (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  have hs₂ : IsClosed s₂ :=
    isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have huniv : s₁ ∪ s₂ = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_univ, iff_true, s₁, s₂]
    exact le_total |t - E₀| d₁
  have hcont₁ : ContinuousOn (logCutoffDeriv E₀ d₁ d₂) s₁ := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
    rw [logCutoffDeriv_def]
    split_ifs with h
    · rfl
    · exact absurd (show |t - E₀| ≤ d₁ from ht) h
  have hcont₂ : ContinuousOn (logCutoffDeriv E₀ d₁ d₂) s₂ := by
    let g : ℝ → ℝ := fun t ↦
      hermiteStepDeriv (Real.log (|t - E₀| / d₁) / Real.log (d₂ / d₁)) /
        (Real.log (d₂ / d₁) * (t - E₀))
    have hg : ContinuousOn g s₂ := by
      refine ContinuousOn.div ?_ ?_ fun t ht ↦ ?_
      · refine continuous_hermiteStepDeriv.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
        refine ContinuousOn.div_const ?_ _
        refine Real.continuousOn_log.comp ?_ fun t ht ↦ ?_
        · exact (((continuous_abs.comp (continuous_id.sub continuous_const)).div_const
            d₁)).continuousOn
        · have : d₁ ≤ |t - E₀| := ht
          exact (div_pos (hd₁.trans_le this) hd₁).ne'
      · exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      · have hne : t - E₀ ≠ 0 := fun h ↦ by
          have h0 : |t - E₀| = 0 := by rw [h, abs_zero]
          have : d₁ ≤ 0 := h0 ▸ ht
          linarith
        exact mul_ne_zero hL hne
    refine hg.congr fun t ht ↦ ?_
    rw [logCutoffDeriv_def]
    split_ifs with hle
    · have heq : |t - E₀| = d₁ := le_antisymm hle ht
      simp [g, heq, div_self hd₁.ne']
    · rfl
  exact continuousOn_univ.mp (huniv ▸ hcont₁.union_of_isClosed hcont₂ hs₁ hs₂)

/-- Clamped distance `min (max |t - E₀| d₁) d₂` to `E₀` inside `[d₁, d₂]`. -/
@[expose] def clampedDist (E₀ d₁ d₂ t : ℝ) : ℝ :=
  min (max |t - E₀| d₁) d₂

theorem clampedDist_def (E₀ d₁ d₂ t : ℝ) :
    clampedDist E₀ d₁ d₂ t = min (max |t - E₀| d₁) d₂ := rfl

@[simp] theorem clampedDist_center {E₀ d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd : d₁ ≤ d₂) :
    clampedDist E₀ d₁ d₂ E₀ = d₁ := by
  simp [clampedDist_def, hd₁, hd]

theorem clampedDist_ge {E₀ d₁ d₂ t : ℝ} (hd : d₁ ≤ d₂) : d₁ ≤ clampedDist E₀ d₁ d₂ t :=
  le_min (le_max_right _ _) hd

theorem clampedDist_le {E₀ d₁ d₂ t : ℝ} : clampedDist E₀ d₁ d₂ t ≤ d₂ :=
  min_le_right _ _

theorem abs_clampedDist_sub_le (E₀ d₁ d₂ a b : ℝ) :
    |clampedDist E₀ d₁ d₂ b - clampedDist E₀ d₁ d₂ a| ≤ |b - a| := by
  have h1 : ∀ x y : ℝ, |min x d₂ - min y d₂| ≤ |x - y| := fun x y ↦ by
    rcases le_total x d₂ with hx | hx <;> rcases le_total y d₂ with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [min_eq_right hx, min_eq_left hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · simp [min_eq_right hx, min_eq_right hy]
  have h2 : ∀ x y : ℝ, |max x d₁ - max y d₁| ≤ |x - y| := fun x y ↦ by
    rcases le_total x d₁ with hx | hx <;> rcases le_total y d₁ with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · rw [max_eq_left hx, max_eq_right hy, abs_le]
      constructor <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    · simp [max_eq_left hx, max_eq_left hy]
  calc |clampedDist E₀ d₁ d₂ b - clampedDist E₀ d₁ d₂ a|
      ≤ |max |b - E₀| d₁ - max |a - E₀| d₁| := h1 _ _
    _ ≤ abs (|b - E₀| - |a - E₀|) := h2 _ _
    _ ≤ |(b - E₀) - (a - E₀)| := abs_abs_sub_abs_le _ _
    _ = |b - a| := by ring_nf

theorem logCutoff_eq_hermiteStep_clamped {E₀ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (t : ℝ) :
    logCutoff E₀ d₁ d₂ t =
      hermiteStep (Real.log (clampedDist E₀ d₁ d₂ t / d₁) / Real.log (d₂ / d₁)) := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rw [logCutoff_def, clampedDist_def]
  split_ifs with ht
  · rw [max_eq_right ht, min_eq_left hd.le, div_self hd₁.ne', Real.log_one, zero_div,
      hermiteStep_zero]
  · have hlt : d₁ < |t - E₀| := lt_of_not_ge ht
    rw [max_eq_left hlt.le]
    rcases le_total |t - E₀| d₂ with hle | hge
    · rw [min_eq_left hle]
    · rw [min_eq_right hge, div_self hL.ne', hermiteStep_one]
      refine hermiteStep_of_one_le ?_
      rw [le_div_iff₀ hL, one_mul]
      exact Real.log_le_log (div_pos (hd₁.trans hd) hd₁) (div_le_div_of_nonneg_right hge hd₁.le)

theorem abs_hermiteStep_sub_le (a b : ℝ) :
    |hermiteStep b - hermiteStep a| ≤ (3 / 2 : ℝ) * |b - a| := by
  have hint : hermiteStep b - hermiteStep a = ∫ x in a..b, hermiteStepDeriv x :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_hermiteStep x)
      (continuous_hermiteStepDeriv.intervalIntegrable a b)).symm
  rw [hint, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (3 / 2 : ℝ))
    fun x _ ↦ ?_).trans_eq (by simp)
  rw [Real.norm_eq_abs]; exact abs_hermiteStepDeriv_le x

theorem abs_logCutoff_sub_le_clamped {E₀ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (a b : ℝ) :
    |logCutoff E₀ d₁ d₂ b - logCutoff E₀ d₁ d₂ a| ≤
      (3 / (2 * Real.log (d₂ / d₁))) *
        |Real.log (clampedDist E₀ d₁ d₂ b) - Real.log (clampedDist E₀ d₁ d₂ a)| := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  rw [logCutoff_eq_hermiteStep_clamped hd₁ hd a, logCutoff_eq_hermiteStep_clamped hd₁ hd b]
  have hsa : 0 < clampedDist E₀ d₁ d₂ a := lt_of_lt_of_le hd₁ (clampedDist_ge hd.le)
  have hsb : 0 < clampedDist E₀ d₁ d₂ b := lt_of_lt_of_le hd₁ (clampedDist_ge hd.le)
  have harg :
      Real.log (clampedDist E₀ d₁ d₂ b / d₁) / Real.log (d₂ / d₁) -
        Real.log (clampedDist E₀ d₁ d₂ a / d₁) / Real.log (d₂ / d₁) =
      (Real.log (clampedDist E₀ d₁ d₂ b) - Real.log (clampedDist E₀ d₁ d₂ a)) /
        Real.log (d₂ / d₁) := by
    rw [Real.log_div hsb.ne' hd₁.ne', Real.log_div hsa.ne' hd₁.ne']
    ring
  calc |hermiteStep (Real.log (clampedDist E₀ d₁ d₂ b / d₁) / Real.log (d₂ / d₁)) -
          hermiteStep (Real.log (clampedDist E₀ d₁ d₂ a / d₁) / Real.log (d₂ / d₁))|
      ≤ (3 / 2 : ℝ) *
          |Real.log (clampedDist E₀ d₁ d₂ b / d₁) / Real.log (d₂ / d₁) -
            Real.log (clampedDist E₀ d₁ d₂ a / d₁) / Real.log (d₂ / d₁)| :=
        abs_hermiteStep_sub_le _ _
    _ = (3 / 2 : ℝ) *
          (|Real.log (clampedDist E₀ d₁ d₂ b) - Real.log (clampedDist E₀ d₁ d₂ a)| /
            Real.log (d₂ / d₁)) := by
        rw [harg, abs_div, abs_of_pos hL]
    _ = (3 / (2 * Real.log (d₂ / d₁))) *
          |Real.log (clampedDist E₀ d₁ d₂ b) - Real.log (clampedDist E₀ d₁ d₂ a)| := by ring

/-! ### 2. Global `C¹` diffeomorphism `localShiftMap` and inverse -/

/-- Local shift diffeomorphism `Φ(t) = t + δ₁ * logCutoff E₀ d₁ d₂ t`. -/
@[expose] def localShiftMap (E₀ d₁ d₂ δ₁ t : ℝ) : ℝ :=
  t + δ₁ * logCutoff E₀ d₁ d₂ t

theorem localShiftMap_def (E₀ d₁ d₂ δ₁ t : ℝ) :
    localShiftMap E₀ d₁ d₂ δ₁ t = t + δ₁ * logCutoff E₀ d₁ d₂ t := rfl

@[simp] theorem localShiftMap_center {E₀ d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (δ₁ : ℝ) :
    localShiftMap E₀ d₁ d₂ δ₁ E₀ = E₀ + δ₁ := by
  simp [localShiftMap_def, hd₁]

/-- Derivative `Φ'(t) = 1 + δ₁ * logCutoffDeriv E₀ d₁ d₂ t`. -/
@[expose] def localShiftDeriv (E₀ d₁ d₂ δ₁ t : ℝ) : ℝ :=
  1 + δ₁ * logCutoffDeriv E₀ d₁ d₂ t

theorem localShiftDeriv_def (E₀ d₁ d₂ δ₁ t : ℝ) :
    localShiftDeriv E₀ d₁ d₂ δ₁ t = 1 + δ₁ * logCutoffDeriv E₀ d₁ d₂ t := rfl

@[simp] theorem localShiftDeriv_center {E₀ d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (δ₁ : ℝ) :
    localShiftDeriv E₀ d₁ d₂ δ₁ E₀ = 1 := by
  simp [localShiftDeriv_def, logCutoffDeriv_def, hd₁]

theorem localShiftMap_eq_self {E₀ d₁ d₂ δ₁ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (ht : d₂ ≤ |t - E₀|) : localShiftMap E₀ d₁ d₂ δ₁ t = t := by
  simp [localShiftMap_def, logCutoff_eq_zero hd₁ hd ht]

theorem abs_localShiftMap_sub_self_le (E₀ d₁ d₂ δ₁ t : ℝ) :
    |localShiftMap E₀ d₁ d₂ δ₁ t - t| ≤ |δ₁| := by
  rw [localShiftMap_def, add_sub_cancel_left, abs_mul]
  have h0 := logCutoff_nonneg E₀ d₁ d₂ t
  have h1 := logCutoff_le_one E₀ d₁ d₂ t
  rw [abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

theorem hasDerivAt_localShiftMap {E₀ d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) (δ₁ t : ℝ) :
    HasDerivAt (localShiftMap E₀ d₁ d₂ δ₁) (localShiftDeriv E₀ d₁ d₂ δ₁ t) t :=
  (hasDerivAt_id' t).fun_add ((hasDerivAt_logCutoff (E₀ := E₀) hd₁ hd t).const_mul δ₁)

theorem abs_mul_logCutoffDeriv_le {E₀ d₁ d₂ δ₁ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) :
    |δ₁ * logCutoffDeriv E₀ d₁ d₂ t| ≤ 1 / 2 := by
  have hL : 0 < Real.log (d₂ / d₁) := Real.log_pos ((one_lt_div hd₁).mpr hd)
  by_cases hle : |t - E₀| ≤ d₁
  · rw [logCutoffDeriv_def]
    split_ifs
    simp
  · have hgt : d₁ < |t - E₀| := lt_of_not_ge hle
    have hbd := abs_logCutoffDeriv_le E₀ d₁ d₂ t hd₁ hd
    rw [abs_mul]
    calc |δ₁| * |logCutoffDeriv E₀ d₁ d₂ t|
        ≤ |δ₁| * (3 / (2 * Real.log (d₂ / d₁) * |t - E₀|)) :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ ≤ |δ₁| * (3 / (2 * Real.log (d₂ / d₁) * d₁)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hgt.le (by positivity))
      _ = (3 * |δ₁|) / (2 * (Real.log (d₂ / d₁) * d₁)) := by ring
      _ ≤ (Real.log (d₂ / d₁) * d₁) / (2 * (Real.log (d₂ / d₁) * d₁)) :=
          div_le_div_of_nonneg_right hsmall (by positivity)
      _ = 1 / 2 := by
          have hden : Real.log (d₂ / d₁) * d₁ ≠ 0 := (mul_pos hL hd₁).ne'
          field_simp [hden]

theorem localShiftDeriv_bounds {E₀ d₁ d₂ δ₁ t : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) :
    (1 / 2 : ℝ) ≤ localShiftDeriv E₀ d₁ d₂ δ₁ t ∧
      localShiftDeriv E₀ d₁ d₂ δ₁ t ≤ 3 / 2 := by
  have h := abs_le.mp (abs_mul_logCutoffDeriv_le (E₀ := E₀) (t := t) hd₁ hd hsmall)
  rw [localShiftDeriv_def]
  exact ⟨by linarith, by linarith⟩

theorem strictMono_localShiftMap {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) :
    StrictMono (localShiftMap E₀ d₁ d₂ δ₁) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_localShiftMap hd₁ hd δ₁ t).deriv]
  linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := t) hd₁ hd hsmall).1]

theorem localShiftMap_sub_ge {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) {a b : ℝ} (hab : a ≤ b) :
    (1 / 2 : ℝ) * (b - a) ≤ localShiftMap E₀ d₁ d₂ δ₁ b - localShiftMap E₀ d₁ d₂ δ₁ a := by
  let g : ℝ → ℝ := fun t ↦ localShiftMap E₀ d₁ d₂ δ₁ t - (1 / 2 : ℝ) * t
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦
      ((hasDerivAt_localShiftMap hd₁ hd δ₁ t).sub
        ((hasDerivAt_id' t).const_mul _)).differentiableAt)
      fun t ↦ ?_
    have hd_g : HasDerivAt g (localShiftDeriv E₀ d₁ d₂ δ₁ t - 1 / 2) t :=
      ((hasDerivAt_localShiftMap hd₁ hd δ₁ t).sub ((hasDerivAt_id' t).const_mul _)).congr_deriv
        (by ring)
    rw [hd_g.deriv]
    linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := t) hd₁ hd hsmall).1]
  have hle := hmono hab
  dsimp only [g] at hle
  linarith

theorem surjective_localShiftMap {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    Function.Surjective (localShiftMap E₀ d₁ d₂ δ₁) := by
  intro v
  have hcont : Continuous (localShiftMap E₀ d₁ d₂ δ₁) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  let a : ℝ := v - |δ₁| - 1
  let b : ℝ := v + |δ₁| + 1
  have ha : localShiftMap E₀ d₁ d₂ δ₁ a ≤ v := by
    have h := abs_le.mp (abs_localShiftMap_sub_self_le E₀ d₁ d₂ δ₁ a)
    dsimp only [a] at h ⊢; linarith
  have hb : v ≤ localShiftMap E₀ d₁ d₂ δ₁ b := by
    have h := abs_le.mp (abs_localShiftMap_sub_self_le E₀ d₁ d₂ δ₁ b)
    dsimp only [b] at h ⊢; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith [abs_nonneg δ₁]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha, hb⟩
  exact ⟨u, hu⟩

/-- Global inverse `Ψ` of `localShiftMap E₀ d₁ d₂ δ₁`. -/
@[expose] def localShiftInv (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂) (v : ℝ) : ℝ :=
  Classical.choose (surjective_localShiftMap (E₀ := E₀) (δ₁ := δ₁) hd₁ hd v)

theorem localShiftInv_def (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂) (v : ℝ) :
    localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v =
      Classical.choose (surjective_localShiftMap (E₀ := E₀) (δ₁ := δ₁) hd₁ hd v) := rfl

@[simp] theorem localShiftMap_localShiftInv (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (v : ℝ) :
    localShiftMap E₀ d₁ d₂ δ₁ (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v) = v :=
  Classical.choose_spec (surjective_localShiftMap (E₀ := E₀) (δ₁ := δ₁) hd₁ hd v)

theorem localShiftInv_localShiftMap {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) (u : ℝ) :
    localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd (localShiftMap E₀ d₁ d₂ δ₁ u) = u :=
  (strictMono_localShiftMap hd₁ hd hsmall).injective
    (localShiftMap_localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd _)

theorem abs_localShiftInv_sub_le {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) (v₁ v₂ : ℝ) :
    |localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v₂ - localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v₁| ≤
      2 * |v₂ - v₁| := by
  let u₁ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v₁
  let u₂ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v₂
  have hv₁ : localShiftMap E₀ d₁ d₂ δ₁ u₁ = v₁ := localShiftMap_localShiftInv _ _ _ _ hd₁ hd v₁
  have hv₂ : localShiftMap E₀ d₁ d₂ δ₁ u₂ = v₂ := localShiftMap_localShiftInv _ _ _ _ hd₁ hd v₂
  rcases le_total u₁ u₂ with h12 | h21
  · have hge := localShiftMap_sub_ge (E₀ := E₀) hd₁ hd hsmall h12
    rw [hv₁, hv₂] at hge
    have huv : 0 ≤ u₂ - u₁ := sub_nonneg.mpr h12
    have hvv : 0 ≤ v₂ - v₁ := by linarith
    rw [abs_of_nonneg huv, abs_of_nonneg hvv]
    linarith
  · have hge := localShiftMap_sub_ge (E₀ := E₀) hd₁ hd hsmall h21
    rw [hv₁, hv₂] at hge
    have huv : u₂ - u₁ ≤ 0 := sub_nonpos.mpr h21
    have hvv : v₂ - v₁ ≤ 0 := by linarith
    rw [abs_of_nonpos huv, abs_of_nonpos hvv]
    linarith

theorem continuous_localShiftInv {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) :
    Continuous (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, by positivity, fun {v'} hv' ↦ ?_⟩
  rw [Real.dist_eq] at hv' ⊢
  calc |localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v' - localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd v|
      ≤ 2 * |v' - v| := abs_localShiftInv_sub_le hd₁ hd hsmall v v'
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hv' zero_lt_two
    _ = ε := by ring

/-! ### 3. Deterministic `blockResProd` shift comparison on `rigidBlockBox` -/

/-- Shifted coordinate relative to `E₀`:
`lorentzTerm ... E_sh (localShiftMap ... t) = lorentzTerm ... E₀ (shiftedCoord ... t)`. -/
@[expose] def shiftedCoord (E₀ d₁ d₂ E_sh t : ℝ) : ℝ :=
  t + (E_sh - E₀) * (logCutoff E₀ d₁ d₂ t - 1)

theorem shiftedCoord_def (E₀ d₁ d₂ E_sh t : ℝ) :
    shiftedCoord E₀ d₁ d₂ E_sh t = t + (E_sh - E₀) * (logCutoff E₀ d₁ d₂ t - 1) := rfl

@[simp] theorem shiftedCoord_center {E₀ d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (E_sh : ℝ) :
    shiftedCoord E₀ d₁ d₂ E_sh E₀ = E₀ := by
  simp [shiftedCoord_def, hd₁]

theorem shiftedCoord_eq_self {E₀ d₁ d₂ E_sh t : ℝ} (ht : |t - E₀| ≤ d₁) :
    shiftedCoord E₀ d₁ d₂ E_sh t = t := by
  simp [shiftedCoord_def, logCutoff_eq_one ht]

theorem abs_shiftedCoord_sub_self_le (E₀ d₁ d₂ E_sh t : ℝ) :
    |shiftedCoord E₀ d₁ d₂ E_sh t - t| ≤ |E_sh - E₀| := by
  rw [shiftedCoord_def, add_sub_cancel_left, abs_mul]
  have h0 := logCutoff_nonneg E₀ d₁ d₂ t
  have h1 := logCutoff_le_one E₀ d₁ d₂ t
  have habs : |logCutoff E₀ d₁ d₂ t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right (abs_nonneg _) habs

theorem lorentzTerm_localShiftMap_eq (ρ₀ : ℝ) (N : ℕ) (x_val η E₀ d₁ d₂ E_sh t : ℝ) :
    lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) t) =
      lorentzTerm ρ₀ N x_val η E₀ (shiftedCoord E₀ d₁ d₂ E_sh t) := by
  rw [lorentzTerm_def, lorentzTerm_def, localShiftMap_def, shiftedCoord_def]
  congr 2
  ring

private lemma abs_lorentzTermDeriv_le_of_sq_ge' {ρ₀ η y : ℝ} (_hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) {c : ℝ} (hc : 0 < c) (hy : c ≤ y ^ 2 + η ^ 2) :
    |2 * (N : ℝ) * ρ₀ ^ 2 * η * y / (y ^ 2 + η ^ 2) ^ 2| ≤ (N : ℝ) * ρ₀ ^ 2 / c := by
  have hden_pos : 0 < y ^ 2 + η ^ 2 := by positivity
  rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos)]
  have h2ab : 2 * η * |y| ≤ y ^ 2 + η ^ 2 := by
    have : 0 ≤ (|y| - η) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs] at this
    linarith
  have hnum : |2 * (N : ℝ) * ρ₀ ^ 2 * η * y| ≤ (N : ℝ) * ρ₀ ^ 2 * (y ^ 2 + η ^ 2) := by
    have hrew : 2 * (N : ℝ) * ρ₀ ^ 2 * η * y = ((N : ℝ) * ρ₀ ^ 2) * (2 * η * y) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h2ab (by positivity)
  calc |2 * (N : ℝ) * ρ₀ ^ 2 * η * y| / (y ^ 2 + η ^ 2) ^ 2
      ≤ ((N : ℝ) * ρ₀ ^ 2 * (y ^ 2 + η ^ 2)) / (y ^ 2 + η ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (N : ℝ) * ρ₀ ^ 2 / (y ^ 2 + η ^ 2) := by field_simp [hden_pos.ne']
    _ ≤ (N : ℝ) * ρ₀ ^ 2 / c := div_le_div_of_nonneg_left (by positivity) hc hy

private lemma abs_lorentzTerm_sub_le_of_sq_ge {ρ₀ η : ℝ} (hρ : 0 ≤ ρ₀) (hη : 0 < η)
    (N : ℕ) (x_val E₀ t₁ t₂ c : ℝ) (hc : 0 < c)
    (hsq : ∀ s ∈ uIcc t₁ t₂, c ≤ (x_val - (N : ℝ) * ρ₀ * (s - E₀)) ^ 2 + η ^ 2) :
    |lorentzTerm ρ₀ N x_val η E₀ t₂ - lorentzTerm ρ₀ N x_val η E₀ t₁| ≤
      ((N : ℝ) * ρ₀ ^ 2 / c) * |t₂ - t₁| := by
  have hcont : Continuous (fun s ↦ lorentzTermDeriv ρ₀ N x_val η E₀ s) :=
    (continuous_lorentzTermDeriv ρ₀ N x_val hη.ne').comp (continuous_const.prodMk continuous_id)
  have hint : lorentzTerm ρ₀ N x_val η E₀ t₂ - lorentzTerm ρ₀ N x_val η E₀ t₁ =
      ∫ s in t₁..t₂, lorentzTermDeriv ρ₀ N x_val η E₀ s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_lorentzTerm_t ρ₀ N x_val hη.ne' E₀ s)
      (hcont.intervalIntegrable t₁ t₂)).symm
  rw [hint, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
  rw [Real.norm_eq_abs, lorentzTermDeriv_def]
  exact abs_lorentzTermDeriv_le_of_sq_ge' hρ hη N hc (hsq s (Set.uIoc_subset_uIcc hs))

private lemma sum_inv_sq_Icc_tail_le (M₁ K : ℕ) (hM₁ : 1 ≤ M₁) :
    ∑ m ∈ Finset.Icc (M₁ + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M₁ : ℝ) := by
  by_cases hlt : K < M₁ + 1
  · have hemp : Finset.Icc (M₁ + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hle : M₁ + 1 ≤ K := not_lt.mp hlt
    have hterm : ∀ m ∈ Finset.Icc (M₁ + 1) K,
        (1 : ℝ) / (m : ℝ) ^ 2 ≤ (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm2 : 2 ≤ m := by omega
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < m - 1)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hcast]
      have hdiff : (1 : ℝ) / ((m : ℝ) - 1) - (1 : ℝ) / (m : ℝ) =
          1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ m from by exact_mod_cast hm2]
        field_simp [hm_pos.ne', hm1_ne]; ring
      rw [hdiff]
      refine one_div_le_one_div_of_le (mul_pos hm_pos (by linarith [hcast])) ?_
      nlinarith
    calc ∑ m ∈ Finset.Icc (M₁ + 1) K, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Icc (M₁ + 1) K,
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ∑ m ∈ Finset.Ico (M₁ + 1) (K + 1),
            ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := by
          have heq : Finset.Icc (M₁ + 1) K = Finset.Ico (M₁ + 1) (K + 1) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [heq]
      _ = ∑ r ∈ Finset.range (K - M₁),
            ((1 : ℝ) / ((M₁ + r : ℕ) : ℝ) - (1 : ℝ) / ((M₁ + (r + 1) : ℕ) : ℝ)) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hsub : K + 1 - (M₁ + 1) = K - M₁ := by omega
          rw [hsub]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have heq1 : M₁ + 1 + r - 1 = M₁ + r := by omega
          have heq2 : M₁ + 1 + r = M₁ + (r + 1) := by omega
          rw [heq1, heq2]
      _ = (1 : ℝ) / ((M₁ + 0 : ℕ) : ℝ) - (1 : ℝ) / ((M₁ + (K - M₁) : ℕ) : ℝ) := by
          rw [Finset.sum_range_sub' (fun r : ℕ ↦ (1 : ℝ) / ((M₁ + r : ℕ) : ℝ)) (K - M₁)]
      _ ≤ 1 / (M₁ : ℝ) := by
          simp only [add_zero]
          have hpos : 0 ≤ (1 : ℝ) / ((M₁ + (K - M₁) : ℕ) : ℝ) := by positivity
          linarith

theorem abs_imResBlk_localShiftMap_sub_le {N a K : ℕ} (hN : 1 ≤ N) (haK : a + K ≤ N)
    {ρ₀ η Δ₀ d₁ d₂ κ C₀ : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (_hΔ : 0 < Δ₀)
    (_hd₁ : 0 < d₁) (_hd : d₁ < d₂) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (_hC₀ : 0 ≤ C₀)
    (ha_lo : κ * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ) * (N : ℝ))
    (x_val E₀ E_sh : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx haK j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hscale : 4 * (|E_sh - E₀| + |x_val| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) ≤ d₁)
    (M₁ : ℕ) (hM₁_pos : 1 ≤ M₁)
    (hM₁_le : (M₁ : ℝ) ≤ (3 * Real.sqrt κ / (8 * Real.pi)) * (N : ℝ) * d₁)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K haK Δ₀) :
    |imResBlk ρ₀ N K x_val η E_sh (blockDiagMap (localShiftMap E₀ d₁ d₂ (E_sh - E₀)) u) -
     imResBlk ρ₀ N K x_val η E₀ u| ≤
      |E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [imResBlk_def, imResBlk_def, ← Finset.sum_sub_distrib]
  have hterm_zero : ∀ j ∈ blkInSet K, |u j - E₀| ≤ d₁ →
      lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
        lorentzTerm ρ₀ N x_val η E₀ (u j) = 0 := fun j _ hj ↦ by
    rw [lorentzTerm_localShiftMap_eq, shiftedCoord_eq_self hj, sub_self]
  let Sact := (blkInSet K).filter fun j : Fin K ↦ d₁ < |u j - E₀|
  have hsum_act :
      (∑ j ∈ blkInSet K,
        (lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
          lorentzTerm ρ₀ N x_val η E₀ (u j))) =
      ∑ j ∈ Sact,
        (lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
          lorentzTerm ρ₀ N x_val η E₀ (u j)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (blkInSet K) (fun j : Fin K ↦ d₁ < |u j - E₀|)]
    have hrest : ∑ j ∈ (blkInSet K).filter (fun j : Fin K ↦ ¬ d₁ < |u j - E₀|),
        (lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
          lorentzTerm ρ₀ N x_val η E₀ (u j)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hterm_zero j (Finset.mem_filter.mp hj).1
        (not_lt.mp (Finset.mem_filter.mp hj).2)
    rw [hrest, add_zero]
  have hj_prop : ∀ j ∈ Sact,
      M₁ < Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ)) ∧
      |lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
        lorentzTerm ρ₀ N x_val η E₀ (u j)| ≤
          |E_sh - E₀| * (N : ℝ) / (4 * ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2) := by
    intro j hj
    have hd1_lt : d₁ < |u j - E₀| := (Finset.mem_filter.mp hj).2
    let m : ℕ := Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
    have hm_int : (m : ℤ) = |(j.val : ℤ) - (j₀.val : ℤ)| := Int.natCast_natAbs _
    have hm_real : (m : ℝ) = |(j.val : ℝ) - (j₀.val : ℝ)| := by exact_mod_cast hm_int
    let γ := fun i : Fin K ↦ classicalIncLoc N (blockIdx haK i)
    have hu_j : |u j - γ j| < Δ₀ := (rigidBlockBox_def N a K haK Δ₀ ▸ hu) j
    have hγ_gap : (3 / 4 : ℝ) * d₁ < |γ j - γ j₀| := by
      have htri : |u j - E₀| ≤ |γ j - γ j₀| + |u j - γ j| + |γ j₀ - E₀| := by
        have heq : u j - E₀ = (γ j - γ j₀) + (u j - γ j) + (γ j₀ - E₀) := by ring
        rw [heq]
        linarith [abs_add_le ((γ j - γ j₀) + (u j - γ j)) (γ j₀ - E₀),
          abs_add_le (γ j - γ j₀) (u j - γ j)]
      have hsum_le : |u j - γ j| + |γ j₀ - E₀| < d₁ / 4 := by
        have : 0 ≤ |E_sh - E₀| := abs_nonneg _
        have : 0 ≤ |x_val| / ((N : ℝ) * ρ₀) := by positivity
        linarith [hu_j, hj₀, hscale]
      linarith
    have hupper : |γ j - γ j₀| ≤ (2 * Real.pi / Real.sqrt κ) * (m : ℝ) / (N : ℝ) := by
      rcases le_total j₀ j with hle | hle
      · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_le_bulk hN hκ hle'
          (by rw [blockIdx_def]; dsimp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j₀.val])
          (by
            rw [blockIdx_def]; dsimp
            have hj_le : ((a + j.val + 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
              exact_mod_cast (by omega : a + j.val + 1 ≤ a + K)
            push_cast at hj_le haK_hi ⊢
            linarith [hj_le, haK_hi])
        have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = m := by
          simp only [blockIdx_def]; omega
        rw [hsub] at hb
        rwa [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle'))]
      · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_le_bulk hN hκ hle'
          (by rw [blockIdx_def]; dsimp; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j.val])
          (by
            rw [blockIdx_def]; dsimp
            have hj₀_le : ((a + j₀.val + 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
              exact_mod_cast (by omega : a + j₀.val + 1 ≤ a + K)
            push_cast at hj₀_le haK_hi ⊢
            linarith [hj₀_le, haK_hi])
        have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = m := by
          simp only [blockIdx_def]; omega
        rw [hsub] at hb
        rw [abs_sub_comm]
        rwa [abs_of_nonneg (sub_nonneg.mpr ((strictMono_classicalIncLoc N).monotone hle'))]
    have hm_gt : (M₁ : ℝ) < (m : ℝ) := by
      have hsqk : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ.1
      have h1 : (3 / 4 : ℝ) * d₁ < (2 * Real.pi / Real.sqrt κ) * (m : ℝ) / (N : ℝ) :=
        lt_of_lt_of_le hγ_gap hupper
      have h2 : (3 * Real.sqrt κ / (8 * Real.pi)) * (N : ℝ) * d₁ < (m : ℝ) := by
        rw [lt_div_iff₀ hN_pos] at h1
        have hmul := mul_lt_mul_of_pos_left h1 hsqk
        have hpi : 0 < Real.pi := Real.pi_pos
        calc (3 * Real.sqrt κ / (8 * Real.pi)) * (N : ℝ) * d₁
            = Real.sqrt κ * ((3 / 4 : ℝ) * d₁ * (N : ℝ)) / (2 * Real.pi) := by ring
          _ < Real.sqrt κ * ((2 * Real.pi / Real.sqrt κ) * (m : ℝ)) / (2 * Real.pi) := by
              exact div_lt_div_of_pos_right hmul (by positivity)
          _ = (m : ℝ) := by field_simp [hsqk.ne', Real.pi_pos.ne']
      exact lt_of_le_of_lt hM₁_le h2
    have hm_nat : M₁ < m := by exact_mod_cast hm_gt
    refine ⟨hm_nat, ?_⟩
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := lt_trans (Nat.cast_pos.mpr hM₁_pos) hm_gt
    have hlower : Real.pi * (m : ℝ) / (N : ℝ) ≤ |γ j - γ j₀| := by
      rcases le_total j₀ j with hle | hle
      · have hle' : blockIdx haK j₀ ≤ blockIdx haK j := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j).val - (blockIdx haK j₀).val = m := by
          simp only [blockIdx_def]; omega
        rw [hsub] at hb
        exact hb.trans (le_abs_self _)
      · have hle' : blockIdx haK j ≤ blockIdx haK j₀ := by
          rw [Fin.le_def, blockIdx_def, blockIdx_def]; exact Nat.add_le_add_left hle a
        have hb := classicalIncLoc_sub_ge hN hle'
        have hsub : (blockIdx haK j₀).val - (blockIdx haK j).val = m := by
          simp only [blockIdx_def]; omega
        rw [hsub] at hb
        rw [abs_sub_comm]
        exact hb.trans (le_abs_self _)
    have hlower2 : 3 * (m : ℝ) / (N : ℝ) ≤ |γ j - γ j₀| := by
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      calc 3 * (m : ℝ) / (N : ℝ) ≤ Real.pi * (m : ℝ) / (N : ℝ) := by gcongr
        _ ≤ |γ j - γ j₀| := hlower
    let t₁ := u j
    let t₂ := shiftedCoord E₀ d₁ d₂ E_sh (u j)
    let T := E₀ + x_val / ((N : ℝ) * ρ₀)
    have hsq_seg : ∀ s ∈ uIcc t₁ t₂,
        4 * ρ₀ ^ 2 * (m : ℝ) ^ 2 ≤ (x_val - (N : ℝ) * ρ₀ * (s - E₀)) ^ 2 + η ^ 2 := by
      intro s hs
      have hs_dist : |s - t₁| ≤ |t₂ - t₁| := by
        rcases le_total t₁ t₂ with h | h
        · rw [uIcc_of_le h] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1), abs_of_nonneg (sub_nonneg.mpr h)]
          linarith [hs.2]
        · rw [uIcc_of_ge h] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2), abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [hs.1]
      have hs_u : |s - u j| ≤ |E_sh - E₀| :=
        hs_dist.trans (abs_shiftedCoord_sub_self_le E₀ d₁ d₂ E_sh (u j))
      have hT_E : |T - E₀| = |x_val| / ((N : ℝ) * ρ₀) := by
        dsimp only [T]; rw [add_sub_cancel_left, abs_div, abs_of_pos (mul_pos hN_pos hρ)]
      have hsT : (2 : ℝ) * (m : ℝ) / (N : ℝ) ≤ |s - T| := by
        have htri : |γ j - γ j₀| ≤
            |s - T| + |s - u j| + |u j - γ j| + |γ j₀ - E₀| + |T - E₀| := by
          have heq : γ j - γ j₀ =
              (s - T) - (s - u j) - (u j - γ j) - (γ j₀ - E₀) + (T - E₀) := by ring
          rw [heq]
          linarith [abs_add_le ((s - T) - (s - u j) - (u j - γ j) - (γ j₀ - E₀)) (T - E₀),
            abs_sub ((s - T) - (s - u j) - (u j - γ j)) (γ j₀ - E₀),
            abs_sub ((s - T) - (s - u j)) (u j - γ j),
            abs_sub (s - T) (s - u j)]
        have hsmall4 : |s - u j| + |u j - γ j| + |γ j₀ - E₀| + |T - E₀| <
            (1 / 3 : ℝ) * |γ j - γ j₀| := by
          have hle4 : |s - u j| + |u j - γ j| + |γ j₀ - E₀| + |T - E₀| ≤ d₁ / 4 := by
            linarith [hs_u, hu_j, hj₀, hT_E, hscale]
          linarith [hγ_gap]
        have hsT1 : (2 / 3 : ℝ) * |γ j - γ j₀| ≤ |s - T| := by linarith
        calc (2 : ℝ) * (m : ℝ) / (N : ℝ)
            = (2 / 3 : ℝ) * (3 * (m : ℝ) / (N : ℝ)) := by ring
          _ ≤ (2 / 3 : ℝ) * |γ j - γ j₀| := mul_le_mul_of_nonneg_left hlower2 (by norm_num)
          _ ≤ |s - T| := hsT1
      have hrew : x_val - (N : ℝ) * ρ₀ * (s - E₀) = -(N : ℝ) * ρ₀ * (s - T) := by
        dsimp only [T]; field_simp [hN_pos.ne', hρ.ne']; ring
      have hsq1 : 4 * ρ₀ ^ 2 * (m : ℝ) ^ 2 ≤ (x_val - (N : ℝ) * ρ₀ * (s - E₀)) ^ 2 := by
        rw [hrew, show (-(N : ℝ) * ρ₀ * (s - T)) ^ 2 = ((N : ℝ) * ρ₀) ^ 2 * |s - T| ^ 2 by
          rw [sq_abs]; ring]
        calc 4 * ρ₀ ^ 2 * (m : ℝ) ^ 2
            = ((N : ℝ) * ρ₀) ^ 2 * ((2 * (m : ℝ) / (N : ℝ)) ^ 2) := by
              field_simp [hN_pos.ne']; ring
          _ ≤ ((N : ℝ) * ρ₀) ^ 2 * |s - T| ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsT 2) (by positivity)
      exact hsq1.trans (le_add_of_nonneg_right (sq_nonneg η))
    have hc_pos : 0 < 4 * ρ₀ ^ 2 * (m : ℝ) ^ 2 := by positivity
    rw [lorentzTerm_localShiftMap_eq]
    have hmvt := abs_lorentzTerm_sub_le_of_sq_ge hρ.le hη N x_val E₀ t₁ t₂ _ hc_pos hsq_seg
    have ht_diff : |t₂ - t₁| ≤ |E_sh - E₀| := abs_shiftedCoord_sub_self_le E₀ d₁ d₂ E_sh (u j)
    calc |lorentzTerm ρ₀ N x_val η E₀ t₂ - lorentzTerm ρ₀ N x_val η E₀ t₁|
        ≤ ((N : ℝ) * ρ₀ ^ 2 / (4 * ρ₀ ^ 2 * (m : ℝ) ^ 2)) * |t₂ - t₁| := hmvt
      _ ≤ ((N : ℝ) * ρ₀ ^ 2 / (4 * ρ₀ ^ 2 * (m : ℝ) ^ 2)) * |E_sh - E₀| :=
          mul_le_mul_of_nonneg_left ht_diff (by positivity)
      _ = |E_sh - E₀| * (N : ℝ) / (4 * ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2) := by
          have hm_sq : (m : ℝ) ^ 2 = ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 := by
            rw [hm_real, sq_abs]
          rw [hm_sq]
          field_simp [hρ.ne', hm_pos_r.ne']
  let Sfar := Finset.univ.filter fun j : Fin K ↦ M₁ < Int.natAbs ((j.val : ℤ) - (j₀.val : ℤ))
  let S₁ := Sfar.filter fun j : Fin K ↦ j₀.val < j.val
  let S₂ := Sfar.filter fun j : Fin K ↦ j.val < j₀.val
  have hSfar_eq : Sfar = S₁ ∪ S₂ := by
    ext j
    simp only [S₁, S₂, Sfar, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      have hne : j.val ≠ j₀.val := by
        intro heq; rw [heq, sub_self, Int.natAbs_zero] at hj; exact Nat.not_lt_zero _ hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hj, hlt⟩
      · exact Or.inl ⟨hj, hgt⟩
    · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hsum1 : ∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 ≤ 1 / (M₁ : ℝ) := by
    have hinj : Set.InjOn (fun j : Fin K ↦ j.val - j₀.val) S₁ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap : ∀ j ∈ S₁, j.val - j₀.val ∈ Finset.Icc (M₁ + 1) K := fun j hj ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm : ∀ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 =
        (1 : ℝ) / ((j.val - j₀.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      rw [Nat.cast_sub (Finset.mem_filter.mp hj).2.le]
    calc ∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2
        = ∑ j ∈ S₁, (1 : ℝ) / ((j.val - j₀.val : ℕ) : ℝ) ^ 2 := Finset.sum_congr rfl hterm
      _ = ∑ m ∈ S₁.image (fun j : Fin K ↦ j.val - j₀.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Icc (M₁ + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 1 / (M₁ : ℝ) := sum_inv_sq_Icc_tail_le M₁ K hM₁_pos
  have hsum2 : ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 ≤ 1 / (M₁ : ℝ) := by
    have hinj : Set.InjOn (fun j : Fin K ↦ j₀.val - j.val) S₂ := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only at hab
      ext; omega
    have hmap : ∀ j ∈ S₂, j₀.val - j.val ∈ Finset.Icc (M₁ + 1) K := fun j hj ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      have h2 := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm : ∀ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 =
        (1 : ℝ) / ((j₀.val - j.val : ℕ) : ℝ) ^ 2 := fun j hj ↦ by
      rw [Nat.cast_sub (Finset.mem_filter.mp hj).2.le, show ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 =
        ((j₀.val : ℝ) - (j.val : ℝ)) ^ 2 by ring]
    calc ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2
        = ∑ j ∈ S₂, (1 : ℝ) / ((j₀.val - j.val : ℕ) : ℝ) ^ 2 := Finset.sum_congr rfl hterm
      _ = ∑ m ∈ S₂.image (fun j : Fin K ↦ j₀.val - j.val), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ Finset.Icc (M₁ + 1) K, (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
            fun _ _ _ ↦ by positivity
      _ ≤ 1 / (M₁ : ℝ) := sum_inv_sq_Icc_tail_le M₁ K hM₁_pos
  have hsum_far : ∑ j ∈ Sfar, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 ≤ 2 / (M₁ : ℝ) := by
    calc ∑ j ∈ Sfar, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2
        = (∑ j ∈ S₁, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2) +
            ∑ j ∈ S₂, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 := by
          rw [hSfar_eq, Finset.sum_union hdisj]
      _ ≤ 1 / (M₁ : ℝ) + 1 / (M₁ : ℝ) := add_le_add hsum1 hsum2
      _ = 2 / (M₁ : ℝ) := by ring
  have hsub_act : Sact ⊆ Sfar := fun j hj ↦ by
    simp only [Sfar, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hj_prop j hj).1
  simp_rw [blockDiagMap_apply]
  rw [hsum_act]
  calc |∑ j ∈ Sact,
          (lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
            lorentzTerm ρ₀ N x_val η E₀ (u j))|
      ≤ ∑ j ∈ Sact,
          |lorentzTerm ρ₀ N x_val η E_sh (localShiftMap E₀ d₁ d₂ (E_sh - E₀) (u j)) -
            lorentzTerm ρ₀ N x_val η E₀ (u j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Sact, |E_sh - E₀| * (N : ℝ) / (4 * ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2) :=
        Finset.sum_le_sum fun j hj ↦ (hj_prop j hj).2
    _ ≤ ∑ j ∈ Sfar, |E_sh - E₀| * (N : ℝ) / (4 * ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_act fun _ _ _ ↦ by positivity
    _ = (|E_sh - E₀| * (N : ℝ) / 4) *
          ∑ j ∈ Sfar, (1 : ℝ) / ((j.val : ℝ) - (j₀.val : ℝ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring
    _ ≤ (|E_sh - E₀| * (N : ℝ) / 4) * (2 / (M₁ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_far (by positivity)
    _ = |E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ)) := by ring

private lemma abs_smoothCap_sub_le {M a b : ℝ} (hM : 0 < M) :
    |smoothCap M b - smoothCap M a| ≤ |b - a| := by
  have hint : smoothCap M b - smoothCap M a = ∫ t in a..b, smoothCapDeriv M t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_smoothCap hM.ne' t)
      (continuous_smoothCapDeriv.intervalIntegrable a b)).symm
  rw [hint, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun t _ ↦ ?_).trans_eq
    (by simp)
  rw [Real.norm_eq_abs]
  have hb := smoothCapDeriv_bounds M t
  exact abs_le.mpr ⟨by linarith, hb.2⟩

private lemma abs_finsetProd_sub_le {ι : Type*} [Fintype ι] {f g : ι → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ B) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ B) :
    |∏ i : ι, f i - ∏ i : ι, g i| ≤ B ^ (Fintype.card ι - 1) * ∑ i : ι, |f i - g i| := by
  classical
  have haux : ∀ s : Finset ι,
      |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ B ^ (s.card - 1) * ∑ i ∈ s, |f i - g i| := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi,
        Finset.card_insert_of_notMem hi]
      have hdecomp : f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
          (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) := by ring
      have hpf : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j _ ↦ (hf j).1
      have hpf_bd : ∏ j ∈ s, f j ≤ B ^ s.card := by
        calc ∏ j ∈ s, f j ≤ ∏ _j ∈ s, B :=
              Finset.prod_le_prod₀ (fun j _ ↦ (hf j).1) fun j _ ↦ (hf j).2
          _ = B ^ s.card := by simp
      have htri : |f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j| ≤
          |f i - g i| * B ^ s.card + B * (B ^ (s.card - 1) * ∑ j ∈ s, |f j - g j|) := by
        rw [hdecomp]
        calc |(f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)|
            ≤ |(f i - g i) * ∏ j ∈ s, f j| + |g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| :=
              abs_add_le _ _
          _ = |f i - g i| * |∏ j ∈ s, f j| + |g i| * |∏ j ∈ s, f j - ∏ j ∈ s, g j| := by
              rw [abs_mul, abs_mul]
          _ ≤ |f i - g i| * B ^ s.card + B * (B ^ (s.card - 1) * ∑ j ∈ s, |f j - g j|) := by
              refine add_le_add ?_ ?_
              · rw [abs_of_nonneg hpf]
                exact mul_le_mul_of_nonneg_left hpf_bd (abs_nonneg _)
              · rw [abs_of_nonneg (hg i).1]
                exact mul_le_mul (hg i).2 ih (abs_nonneg _) hB
      rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
      · have hemp : s = ∅ := Finset.card_eq_zero.mp hs0
        subst hemp
        simp only [Finset.card_empty, tsub_self, pow_zero, one_mul, Finset.sum_empty,
          mul_zero, add_zero, zero_add] at htri ⊢
        simpa only [Finset.prod_empty, mul_one] using htri
      · have hp1 : B * B ^ (s.card - 1) = B ^ s.card := by
          calc B * B ^ (s.card - 1) = B ^ (s.card - 1) * B := mul_comm _ _
            _ = B ^ (s.card - 1 + 1) := (pow_succ _ _).symm
            _ = B ^ s.card := by congr 1; omega
        have hpow : B ^ (s.card + 1 - 1) = B ^ s.card := rfl
        rw [hpow, mul_add]
        calc |f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j|
            ≤ |f i - g i| * B ^ s.card + B * (B ^ (s.card - 1) * ∑ j ∈ s, |f j - g j|) := htri
          _ = B ^ s.card * |f i - g i| + B ^ s.card * ∑ j ∈ s, |f j - g j| := by
              rw [← hp1]; ring
  simpa using haux Finset.univ

theorem abs_blockResProd_localShiftMap_sub_le {N a K k : ℕ} (hN : 1 ≤ N) (haK : a + K ≤ N)
    {ρ₀ η M Δ₀ d₁ d₂ κ C₀ : ℝ} (hρ : 0 < ρ₀) (hη : 0 < η) (hM : 0 < M) (hΔ : 0 < Δ₀)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₀ : 0 ≤ C₀)
    (ha_lo : κ * (N : ℝ) ≤ (a : ℝ) + 1) (haK_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ) * (N : ℝ))
    (x : Fin k → ℝ) (E₀ E_sh : ℝ) (j₀ : Fin K)
    (hj₀ : |classicalIncLoc N (blockIdx haK j₀) - E₀| ≤ C₀ / (N : ℝ))
    (hscale : ∀ r : Fin k,
      4 * (|E_sh - E₀| + |x r| / ((N : ℝ) * ρ₀) + Δ₀ + C₀ / (N : ℝ)) ≤ d₁)
    (M₁ : ℕ) (hM₁_pos : 1 ≤ M₁)
    (hM₁_le : (M₁ : ℝ) ≤ (3 * Real.sqrt κ / (8 * Real.pi)) * (N : ℝ) * d₁)
    {u : Fin K → ℝ} (hu : u ∈ rigidBlockBox N a K haK Δ₀) :
    |blockResProd ρ₀ N K k x η M E_sh (blockDiagMap (localShiftMap E₀ d₁ d₂ (E_sh - E₀)) u) -
     blockResProd ρ₀ N K k x η M E₀ u| ≤
      (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ))) := by
  let Φ := localShiftMap E₀ d₁ d₂ (E_sh - E₀)
  let B := (4 / 3 : ℝ) * M
  have hB : 0 ≤ B := by positivity
  rw [blockResProd_def, blockResProd_def]
  have hf_bd : ∀ r : Fin k, 0 ≤ smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) ∧
      smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) ≤ B := fun r ↦
    ⟨smoothCap_nonneg hM (imResBlk_nonneg hρ.le hη.le N K (x r) E_sh _), smoothCap_le hM _⟩
  have hg_bd : ∀ r : Fin k, 0 ≤ smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u) ∧
      smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u) ≤ B := fun r ↦
    ⟨smoothCap_nonneg hM (imResBlk_nonneg hρ.le hη.le N K (x r) E₀ _), smoothCap_le hM _⟩
  have hprod := abs_finsetProd_sub_le hB hf_bd hg_bd
  rw [Fintype.card_fin] at hprod
  have hsum_r : ∑ r : Fin k,
      |smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) -
       smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u)| ≤
      (k : ℝ) * (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ))) := by
    calc ∑ r : Fin k,
          |smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) -
           smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u)|
        ≤ ∑ r : Fin k,
            |imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u) -
             imResBlk ρ₀ N K (x r) η E₀ u| :=
          Finset.sum_le_sum fun r _ ↦ abs_smoothCap_sub_le hM
      _ ≤ ∑ _r : Fin k, (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ))) :=
          Finset.sum_le_sum fun r _ ↦ abs_imResBlk_localShiftMap_sub_le hN haK hρ hη hΔ hd₁ hd
            hκ hC₀ ha_lo haK_hi (x r) E₀ E_sh j₀ hj₀ (hscale r) M₁ hM₁_pos hM₁_le hu
      _ = (k : ℝ) * (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ))) := by simp
  calc |∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) -
        ∏ r : Fin k, smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u)|
      ≤ B ^ (k - 1) * ∑ r : Fin k,
          |smoothCap M (imResBlk ρ₀ N K (x r) η E_sh (blockDiagMap Φ u)) -
           smoothCap M (imResBlk ρ₀ N K (x r) η E₀ u)| := hprod
    _ ≤ B ^ (k - 1) * ((k : ℝ) * (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_r (by positivity)
    _ = (k : ℝ) * ((4 / 3 : ℝ) * M) ^ (k - 1) * (|E_sh - E₀| * (N : ℝ) / (2 * (M₁ : ℝ))) := by
        dsimp only [B]; ring

/-! ### 4. Pushforward Radon--Nikodym density `localShiftDensity` and change of variables -/

theorem localShiftMap_sub_le {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) {a b : ℝ} (hab : a ≤ b) :
    localShiftMap E₀ d₁ d₂ δ₁ b - localShiftMap E₀ d₁ d₂ δ₁ a ≤ (3 / 2 : ℝ) * (b - a) := by
  let g : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t - localShiftMap E₀ d₁ d₂ δ₁ t
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦
      (((hasDerivAt_id' t).const_mul _).sub
        (hasDerivAt_localShiftMap hd₁ hd δ₁ t)).differentiableAt)
      fun t ↦ ?_
    have hd_g : HasDerivAt g (3 / 2 - localShiftDeriv E₀ d₁ d₂ δ₁ t) t :=
      (((hasDerivAt_id' t).const_mul _).sub
        (hasDerivAt_localShiftMap hd₁ hd δ₁ t)).congr_deriv (by ring)
    rw [hd_g.deriv]
    linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := t) hd₁ hd hsmall).2]
  have hle := hmono hab
  dsimp only [g] at hle
  linarith

theorem condBlockWeightReal_eq_exp_neg_potential {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    condBlockWeightReal ha hN y u = Real.exp (-condBlockPotential (le_of_lt hN) y u) := by
  have h1 := condBlockWeight_eq_ofReal_condBlockWeightReal ha hN y u
  have h2 := condBlockWeight_eq_exp_neg_potential ha hN hy hu
  rw [h1] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff (condBlockWeightReal_nonneg ha hN hy u)
    (Real.exp_pos _).le).mp h2

private lemma localShiftMap_ext_eq_self {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    (r : BlockExt N a K) :
    localShiftMap E₀ d₁ d₂ δ₁ (y r) = y r := by
  rw [extWeylChamber_def] at hy
  refine localShiftMap_eq_self hd₁ hd ?_
  rcases r.2 with hrL | hrR
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with heq | hlt
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq
        rw [this]
      · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
    have h1 : y r - E₀ ≤ -d₂ := by linarith
    exact (le_abs.mpr (Or.inr (by linarith)))
  · have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hrR with heq | hlt
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact heq
        rw [this]
      · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
    have h1 : d₂ ≤ y r - E₀ := by linarith
    exact h1.trans (le_abs_self _)

private lemma blockDiagMap_localShiftMap_image {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN)) :
    blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) ''
        blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) =
      blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
  have hΦ_mono := strictMono_localShiftMap (E₀ := E₀) hd₁ hd hsmall
  have hΦ_cont : Continuous (localShiftMap E₀ d₁ d₂ δ₁) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  exact blockDiagMap_image_blockChamber hΦ_mono hΦ_cont
    (localShiftMap_ext_eq_self ha hN hy hd₁ hd hL hR (blockLeftIdx ha hN))
    (localShiftMap_ext_eq_self ha hN hy hd₁ hd hL hR (blockRightIdx hN))

private lemma blockDiagMap_localShiftInv_mem {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    {v : Fin K → ℝ}
    (hv : v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    blockDiagMap (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd) v ∈
      blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
  have himg := blockDiagMap_localShiftMap_image ha hN hy hd₁ hd hsmall hL hR
  rw [← himg] at hv
  obtain ⟨u, hu, hu_eq⟩ := hv
  have heq : blockDiagMap (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd) v = u := by
    funext j
    rw [blockDiagMap_apply, ← hu_eq, blockDiagMap_apply]
    exact localShiftInv_localShiftMap hd₁ hd hsmall (u j)
  rwa [heq]

/-- Radon--Nikodym density `q = d(Φ_* σ_y) / dσ_y` on `Fin K → ℝ` (set to `1` outside
`blockChamber`). -/
@[expose] def localShiftDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (v : Fin K → ℝ) : ℝ :=
  (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
    (fun w ↦ condBlockWeightReal ha hN y (blockDiagMap (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd) w) /
      (condBlockWeightReal ha hN y w *
        ∏ j : Fin K, localShiftDeriv E₀ d₁ d₂ δ₁ (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd (w j)))) v +
  (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))ᶜ.indicator (fun _ ↦ (1 : ℝ)) v

theorem localShiftDensity_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (v : Fin K → ℝ) :
    localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v =
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
        (fun w ↦ condBlockWeightReal ha hN y
          (blockDiagMap (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd) w) /
          (condBlockWeightReal ha hN y w *
            ∏ j : Fin K,
              localShiftDeriv E₀ d₁ d₂ δ₁ (localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd (w j)))) v +
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))ᶜ.indicator
        (fun _ ↦ (1 : ℝ)) v := rfl

theorem measurable_localShiftDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (E₀ d₁ d₂ δ₁ : ℝ) (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁) :
    Measurable (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd) := by
  let Ψ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd
  have hΨ_cont : Continuous Ψ := continuous_localShiftInv hd₁ hd hsmall
  have hΦ'_cont : Continuous (localShiftDeriv E₀ d₁ d₂ δ₁) :=
    continuous_const.add (continuous_const.mul (continuous_logCutoffDeriv hd₁ hd))
  have hdiag_cont : Continuous (blockDiagMap (K := K) Ψ) :=
    continuous_pi fun j ↦ hΨ_cont.comp (continuous_apply j)
  have hnum_cont : Continuous (fun v : Fin K → ℝ ↦
      condBlockWeightReal ha hN y (blockDiagMap Ψ v)) :=
    (continuous_condBlockWeightReal ha hN y).comp hdiag_cont
  have hden_cont : Continuous (fun v : Fin K → ℝ ↦
      condBlockWeightReal ha hN y v *
        ∏ j : Fin K, localShiftDeriv E₀ d₁ d₂ δ₁ (Ψ (v j))) :=
    (continuous_condBlockWeightReal ha hN y).mul
      (continuous_finsetProd _ fun j _ ↦ hΦ'_cont.comp (hΨ_cont.comp (continuous_apply j)))
  have hS_meas : MeasurableSet
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :=
    (isOpen_blockChamber K _ _).measurableSet
  exact ((hnum_cont.measurable.div hden_cont.measurable).indicator hS_meas).add
    (measurable_const.indicator hS_meas.compl)

theorem localShiftDensity_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    (v : Fin K → ℝ) :
    0 < localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v := by
  rw [localShiftDensity]
  by_cases hv : v ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
  · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv), add_zero]
    refine div_pos (condBlockWeightReal_pos ha hN hy
        (blockDiagMap_localShiftInv_mem ha hN hy hd₁ hd hsmall hL hR hv)) ?_
    refine mul_pos (condBlockWeightReal_pos ha hN hy hv) ?_
    exact Finset.prod_pos fun j _ ↦
      by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd (v j))
        hd₁ hd hsmall).1]
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem hv, zero_add]
    exact zero_lt_one

private lemma abs_log_ratio_bounds {a b : ℝ} (ha : 0 < a) (hlo : (1 / 2 : ℝ) * a ≤ b)
    (hhi : b ≤ (3 / 2 : ℝ) * a) : |Real.log (b / a)| ≤ Real.log 2 := by
  have hb : 0 < b := by linarith
  have hdiv_lo : (1 / 2 : ℝ) ≤ b / a := (le_div_iff₀ ha).mpr hlo
  have hdiv_hi : b / a ≤ (3 / 2 : ℝ) := (div_le_iff₀ ha).mpr hhi
  rw [abs_le]
  constructor
  · rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by linarith)
  · exact Real.log_le_log (div_pos hb ha) (by linarith)

theorem abs_log_localShiftDensity_le {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    (v : Fin K → ℝ) :
    |Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v)| ≤
      (N : ℝ) / 2 * (K : ℝ) * |δ₁| *
          max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
        ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2 := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Φ := localShiftMap E₀ d₁ d₂ δ₁
  set Φ' := localShiftDeriv E₀ d₁ d₂ δ₁
  set Ψ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd
  rw [localShiftDensity]
  by_cases hv : v ∈ blockChamber K yL yR
  · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv), add_zero]
    let u := blockDiagMap Ψ v
    have hu : u ∈ blockChamber K yL yR :=
      blockDiagMap_localShiftInv_mem ha hN hy hd₁ hd hsmall hL hR hv
    have huv : blockDiagMap Φ u = v := by
      funext j; exact localShiftMap_localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd (v j)
    have hwu_pos := condBlockWeightReal_pos ha hN hy hu
    have hwv_pos := condBlockWeightReal_pos ha hN hy hv
    have hprod_pos : 0 < ∏ j : Fin K, Φ' (u j) := Finset.prod_pos fun j _ ↦
      by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := u j) hd₁ hd hsmall).1]
    have heq_log : Real.log (condBlockWeightReal ha hN y u /
          (condBlockWeightReal ha hN y v * ∏ j : Fin K, Φ' (u j))) =
        (condBlockPotential (le_of_lt hN) y v - condBlockPotential (le_of_lt hN) y u) -
          ∑ j : Fin K, Real.log (Φ' (u j)) := by
      rw [Real.log_div hwu_pos.ne' (mul_pos hwv_pos hprod_pos).ne',
        Real.log_mul hwv_pos.ne' hprod_pos.ne',
        condBlockWeightReal_eq_exp_neg_potential ha hN hy hu,
        condBlockWeightReal_eq_exp_neg_potential ha hN hy hv,
        Real.log_exp, Real.log_exp, Real.log_prod fun j _ ↦
          (by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := u j)
            hd₁ hd hsmall).1] : Φ' (u j) ≠ 0)]
      ring
    have hext_gap_pos : ∀ {w : Fin K → ℝ},
        w ∈ blockChamber K yL yR → ∀ (j : Fin K) (r : BlockExt N a K),
        0 < if r.1.val < a then w j - y r else y r - w j := fun {w} hw j r ↦ by
      have hw' := blockChamber_def K yL yR ▸ hw
      have hext := extWeylChamber_def N a K ▸ hy
      split_ifs with hr
      · have hle : y r ≤ yL := by
          rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with h | h
          · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact h
            rw [this]
          · exact (hext r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact h)).le
        linarith [(hw'.2 j).1]
      · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
        have hle : yR ≤ y r := by
          rcases eq_or_lt_of_le hge with h | h
          · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact h
            dsimp only [yR]; rw [this]
          · exact (hext (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact h)).le
        linarith [(hw'.2 j).2]
    change |Real.log (condBlockWeightReal ha hN y u /
        (condBlockWeightReal ha hN y v * ∏ j : Fin K, Φ' (u j)))| ≤ _
    rw [heq_log]
    have hV_diff : condBlockPotential (le_of_lt hN) y v - condBlockPotential (le_of_lt hN) y u =
        (N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j)) := by
      rw [condBlockPotential_def, condBlockPotential_def]
      have h1 : (N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2 - (N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2 =
          (N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      have h2 : (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (v p.1.2 - v p.1.1)) -
          (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) =
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        exact (Real.log_div (sub_pos.mpr ((blockChamber_def K yL yR ▸ hv).1 p.2)).ne'
          (sub_pos.mpr ((blockChamber_def K yL yR ▸ hu).1 p.2)).ne').symm
      have h3 : (∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log (if r.1.val < a then v j - y r else y r - v j)) -
          (∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log (if r.1.val < a then u j - y r else y r - u j)) =
          ∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact (Real.log_div (hext_gap_pos hv j r).ne' (hext_gap_pos hu j r).ne').symm
      linarith
    have hq_bd : |(N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2)| ≤
        (N : ℝ) / 2 * (K : ℝ) * |δ₁| * max |yL| |yR| := by
      have hterm : ∀ j : Fin K, |(v j) ^ 2 - (u j) ^ 2| ≤ 2 * |δ₁| * max |yL| |yR| := fun j ↦ by
        have hdiff : |v j - u j| ≤ |δ₁| := by
          have : v j = Φ (u j) := (congrFun huv j).symm
          rw [this]; exact abs_localShiftMap_sub_self_le E₀ d₁ d₂ δ₁ (u j)
        have hvu : |v j + u j| ≤ 2 * max |yL| |yR| := by
          have hvj : |v j| ≤ max |yL| |yR| := by
            rw [abs_le]
            have h1 := ((blockChamber_def K yL yR ▸ hv).2 j).1.le
            have h2 := ((blockChamber_def K yL yR ▸ hv).2 j).2.le
            constructor <;> linarith [neg_le_abs yL, le_abs_self yR, le_max_left |yL| |yR|,
              le_max_right |yL| |yR|]
          have huj : |u j| ≤ max |yL| |yR| := by
            rw [abs_le]
            have h1 := ((blockChamber_def K yL yR ▸ hu).2 j).1.le
            have h2 := ((blockChamber_def K yL yR ▸ hu).2 j).2.le
            constructor <;> linarith [neg_le_abs yL, le_abs_self yR, le_max_left |yL| |yR|,
              le_max_right |yL| |yR|]
          linarith [abs_add_le (v j) (u j)]
        have hsq : (v j) ^ 2 - (u j) ^ 2 = (v j - u j) * (v j + u j) := by ring
        rw [hsq, abs_mul]
        calc |v j - u j| * |v j + u j| ≤ |δ₁| * (2 * max |yL| |yR|) :=
              mul_le_mul hdiff hvu (abs_nonneg _) (abs_nonneg _)
          _ = 2 * |δ₁| * max |yL| |yR| := by ring
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (N : ℝ) / 4 * |∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2)|
          ≤ (N : ℝ) / 4 * ∑ j : Fin K, |(v j) ^ 2 - (u j) ^ 2| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ) / 4 * ∑ _j : Fin K, (2 * |δ₁| * max |yL| |yR|) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
        _ = (N : ℝ) / 2 * (K : ℝ) * |δ₁| * max |yL| |yR| := by simp; ring
    have hp_bd : |∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1))| ≤
        (K : ℝ) ^ 2 * Real.log 2 := by
      have hpt : ∀ p : {ij : Fin K × Fin K // ij.1 < ij.2},
          |Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1))| ≤ Real.log 2 := fun p ↦ by
        have hlt : u p.1.1 ≤ u p.1.2 := ((blockChamber_def K yL yR ▸ hu).1 p.2).le
        have hv1 : Φ (u p.1.1) = v p.1.1 := congrFun huv p.1.1
        have hv2 : Φ (u p.1.2) = v p.1.2 := congrFun huv p.1.2
        refine abs_log_ratio_bounds (sub_pos.mpr ((blockChamber_def K yL yR ▸ hu).1 p.2)) ?_ ?_
        · rw [← hv1, ← hv2]; exact localShiftMap_sub_ge (E₀ := E₀) hd₁ hd hsmall hlt
        · rw [← hv1, ← hv2]; exact localShiftMap_sub_le hd₁ hd hsmall hlt
      have hcard : (Fintype.card {ij : Fin K × Fin K // ij.1 < ij.2} : ℝ) ≤ (K : ℝ) ^ 2 := by
        have hc : Fintype.card {ij : Fin K × Fin K // ij.1 < ij.2} ≤ K * K := by
          simpa [Fintype.card_prod] using
            Fintype.card_subtype_le (fun ij : Fin K × Fin K ↦ ij.1 < ij.2)
        exact_mod_cast (hc.trans_eq (sq K).symm)
      calc |∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
              Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1))|
          ≤ ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
              |Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log 2 :=
            Finset.sum_le_sum fun p _ ↦ hpt p
        _ = (Fintype.card {ij : Fin K × Fin K // ij.1 < ij.2} : ℝ) * Real.log 2 := by simp
        _ ≤ (K : ℝ) ^ 2 * Real.log 2 :=
            mul_le_mul_of_nonneg_right hcard (Real.log_pos (by norm_num)).le
    have he_bd : |∑ j : Fin K, ∑ r : BlockExt N a K,
          Real.log ((if r.1.val < a then v j - y r else y r - v j) /
            (if r.1.val < a then u j - y r else y r - u j))| ≤
        (K : ℝ) * (N : ℝ) * Real.log 2 := by
      have hpt : ∀ (j : Fin K) (r : BlockExt N a K),
          |Real.log ((if r.1.val < a then v j - y r else y r - v j) /
            (if r.1.val < a then u j - y r else y r - u j))| ≤ Real.log 2 := fun j r ↦ by
        have hΦy := localShiftMap_ext_eq_self (δ₁ := δ₁) ha hN hy hd₁ hd hL hR r
        have hvj : Φ (u j) = v j := congrFun huv j
        have hpos_u := hext_gap_pos hu j r
        by_cases hr : r.1.val < a
        · simp only [hr, ↓reduceIte] at hpos_u ⊢
          have h1 := localShiftMap_sub_ge (E₀ := E₀) hd₁ hd hsmall (show y r ≤ u j by linarith)
          have h2 := localShiftMap_sub_le (E₀ := E₀) hd₁ hd hsmall (show y r ≤ u j by linarith)
          dsimp only [Φ] at hvj; rw [hvj, hΦy] at h1 h2
          exact abs_log_ratio_bounds hpos_u h1 h2
        · simp only [hr, ↓reduceIte] at hpos_u ⊢
          have h1 := localShiftMap_sub_ge (E₀ := E₀) hd₁ hd hsmall (show u j ≤ y r by linarith)
          have h2 := localShiftMap_sub_le (E₀ := E₀) hd₁ hd hsmall (show u j ≤ y r by linarith)
          dsimp only [Φ] at hvj; rw [hvj, hΦy] at h1 h2
          exact abs_log_ratio_bounds hpos_u h1 h2
      have hcard_r : (Fintype.card (BlockExt N a K) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by
          simpa using Fintype.card_subtype_le (fun k : Fin N ↦ k.val < a ∨ a + K ≤ k.val))
      calc |∑ j : Fin K, ∑ r : BlockExt N a K,
              Real.log ((if r.1.val < a then v j - y r else y r - v j) /
                (if r.1.val < a then u j - y r else y r - u j))|
          ≤ ∑ j : Fin K, ∑ r : BlockExt N a K,
              |Real.log ((if r.1.val < a then v j - y r else y r - v j) /
                (if r.1.val < a then u j - y r else y r - u j))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin K, ∑ _r : BlockExt N a K, Real.log 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ hpt j r
        _ = (K : ℝ) * ((Fintype.card (BlockExt N a K) : ℝ) * Real.log 2) := by simp
        _ ≤ (K : ℝ) * ((N : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_r (Real.log_pos (by norm_num)).le) (by positivity)
        _ = (K : ℝ) * (N : ℝ) * Real.log 2 := by ring
    have hj_bd : |∑ j : Fin K, Real.log (Φ' (u j))| ≤ (K : ℝ) * Real.log 2 := by
      have hpt : ∀ j : Fin K, |Real.log (Φ' (u j))| ≤ Real.log 2 := fun j ↦ by
        have hbd := localShiftDeriv_bounds (E₀ := E₀) (t := u j) hd₁ hd hsmall
        simpa only [div_one] using abs_log_ratio_bounds zero_lt_one (by linarith) (by linarith)
      calc |∑ j : Fin K, Real.log (Φ' (u j))|
          ≤ ∑ j : Fin K, |Real.log (Φ' (u j))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin K, Real.log 2 := Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (K : ℝ) * Real.log 2 := by simp
    rw [hV_diff]
    have htri : |((N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j))) -
          ∑ j : Fin K, Real.log (Φ' (u j))| ≤
        |(N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2)| +
          |∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1))| +
          |∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j))| +
          |∑ j : Fin K, Real.log (Φ' (u j))| := by
      linarith [abs_sub ((N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)) -
          ∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j)))
          (∑ j : Fin K, Real.log (Φ' (u j))),
        abs_sub ((N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2) -
          ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)))
          (∑ j : Fin K, ∑ r : BlockExt N a K,
            Real.log ((if r.1.val < a then v j - y r else y r - v j) /
              (if r.1.val < a then u j - y r else y r - u j))),
        abs_sub ((N : ℝ) / 4 * ∑ j : Fin K, ((v j) ^ 2 - (u j) ^ 2))
          (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
            Real.log ((v p.1.2 - v p.1.1) / (u p.1.2 - u p.1.1)))]
    linarith
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_mem hv, zero_add, Real.log_one, abs_zero]
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity

theorem integral_mul_localShiftDensity_eq {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN))
    {F : (Fin K → ℝ) → ℝ} (hF_meas : Measurable F) {M : ℝ} (hM : 0 ≤ M) (hF_bd : ∀ v, |F v| ≤ M) :
    ∫ v, F v * localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v ∂(goeCondBlockMeasure ha hN y) =
      ∫ u, F (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u) ∂(goeCondBlockMeasure ha hN y) := by
  set Φ := localShiftMap E₀ d₁ d₂ δ₁
  set Φ' := localShiftDeriv E₀ d₁ d₂ δ₁
  set Ψ := localShiftInv E₀ d₁ d₂ δ₁ hd₁ hd
  set q := localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  let C_dens : ℝ := (N : ℝ) / 2 * (K : ℝ) * |δ₁| * max |yL| |yR| +
    ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2
  have hq_bd : ∀ v, |q v| ≤ Real.exp C_dens := fun v ↦ by
    have hq_pos := localShiftDensity_pos ha hN hy hd₁ hd hsmall hL hR v
    have hlog := (abs_le.mp (abs_log_localShiftDensity_le ha hN hy hd₁ hd hsmall hL hR v)).2
    rw [abs_of_pos hq_pos, ← Real.exp_log hq_pos]
    exact Real.exp_le_exp.mpr hlog
  have hFq_bd : ∀ v, |F v * q v| ≤ M * Real.exp C_dens := fun v ↦ by
    rw [abs_mul]; exact mul_le_mul (hF_bd v) (hq_bd v) (abs_nonneg _) hM
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_localShiftMap hd₁ hd δ₁ t).continuousAt
  have hFΦ_meas : Measurable (fun u ↦ F (blockDiagMap Φ u)) :=
    hF_meas.comp (continuous_pi fun j ↦ hΦ_cont.comp (continuous_apply j)).measurable
  have hq_meas : Measurable q := measurable_localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd hsmall
  have h1 := integral_goeCondBlockMeasure_eq_div_setIntegral ha hN hy le_rfl le_rfl
    (show Measurable (fun v ↦ F v * q v) from hF_meas.mul hq_meas) hFq_bd
  have h2 := integral_goeCondBlockMeasure_eq_div_setIntegral ha hN hy le_rfl le_rfl
    hFΦ_meas (fun u ↦ hF_bd _)
  rw [h1, h2]
  congr 1
  have hsub : blockChamber K yL yR ⊆ closedBox K yL yR := fun v hv ↦ by
    rw [blockChamber_def] at hv
    rw [closedBox_def]
    exact fun j _ ↦ ⟨(hv.2 j).1.le, (hv.2 j).2.le⟩
  have hbox_1 : ∫ v in closedBox K yL yR, F v * q v * condBlockWeightReal ha hN y v =
      ∫ v in blockChamber K yL yR, F v * q v * condBlockWeightReal ha hN y v := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_closedBox K yL yR).nullMeasurableSet hsub ?_
    filter_upwards with v hv
    rw [condBlockWeightReal_of_not_mem ha hN hv.2, mul_zero]
  have hbox_2 : ∫ u in closedBox K yL yR, F (blockDiagMap Φ u) * condBlockWeightReal ha hN y u =
      ∫ u in blockChamber K yL yR, F (blockDiagMap Φ u) * condBlockWeightReal ha hN y u := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_closedBox K yL yR).nullMeasurableSet hsub ?_
    filter_upwards with u hu
    rw [condBlockWeightReal_of_not_mem ha hN hu.2, mul_zero]
  rw [hbox_1, hbox_2]
  have hcongr_lhs : ∫ v in blockChamber K yL yR, F v * q v * condBlockWeightReal ha hN y v =
      ∫ v in blockChamber K yL yR,
        F v * condBlockWeightReal ha hN y (blockDiagMap Ψ v) /
          ∏ j : Fin K, Φ' (Ψ (v j)) := by
    refine setIntegral_congr_fun (isOpen_blockChamber K yL yR).measurableSet fun v hv ↦ ?_
    have hw_ne : condBlockWeightReal ha hN y v ≠ 0 := (condBlockWeightReal_pos ha hN hy hv).ne'
    have hp_ne : ∏ j : Fin K, Φ' (Ψ (v j)) ≠ 0 :=
      (Finset.prod_pos fun j _ ↦ by
        linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := Ψ (v j)) hd₁ hd hsmall).1]).ne'
    dsimp only [q, Φ', Ψ]
    rw [localShiftDensity, Set.indicator_of_mem hv,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hv), add_zero]
    field_simp [hw_ne, hp_ne]
  rw [hcongr_lhs, integral_blockChamber_comp_blockDiagMap (Φ := Φ) (Φ' := Φ')
    (hasDerivAt_localShiftMap hd₁ hd δ₁)
    (fun t ↦ by linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := t) hd₁ hd hsmall).1])
    (localShiftMap_ext_eq_self ha hN hy hd₁ hd hL hR (blockLeftIdx ha hN))
    (localShiftMap_ext_eq_self ha hN hy hd₁ hd hL hR (blockRightIdx hN))]
  refine setIntegral_congr_fun (isOpen_blockChamber K yL yR).measurableSet fun u _ ↦ ?_
  have hΨ_eq : blockDiagMap Ψ (blockDiagMap Φ u) = u := by
    funext j; exact localShiftInv_localShiftMap hd₁ hd hsmall (u j)
  have hΨ_j : ∀ j : Fin K, Ψ (blockDiagMap Φ u j) = u j := fun j ↦
    localShiftInv_localShiftMap hd₁ hd hsmall (u j)
  have hp_ne : ∏ j : Fin K, Φ' (u j) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ by
      linarith [(localShiftDeriv_bounds (E₀ := E₀) (t := u j) hd₁ hd hsmall).1]).ne'
  simp_rw [hΨ_eq, hΨ_j]
  field_simp [hp_ne]

theorem integral_localShiftDensity_eq_one {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN)) :
    ∫ v, localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v ∂(goeCondBlockMeasure ha hN y) = 1 := by
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  have h := integral_mul_localShiftDensity_eq ha hN hy hd₁ hd hsmall hL hR
    (F := fun _ ↦ (1 : ℝ)) measurable_const zero_le_one (fun _ ↦ by simp)
  simpa using h

theorem kl_localShiftDensity_eq {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {E₀ d₁ d₂ δ₁ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂)
    (hsmall : 3 * |δ₁| ≤ Real.log (d₂ / d₁) * d₁)
    (hL : y (blockLeftIdx ha hN) ≤ E₀ - d₂) (hR : E₀ + d₂ ≤ y (blockRightIdx hN)) :
    ∫ v, localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v *
        Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v)
        ∂(goeCondBlockMeasure ha hN y) =
      ∫ u, Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd
          (blockDiagMap (localShiftMap E₀ d₁ d₂ δ₁) u))
        ∂(goeCondBlockMeasure ha hN y) := by
  let C_dens : ℝ := (N : ℝ) / 2 * (K : ℝ) * |δ₁| *
    max |y (blockLeftIdx ha hN)| |y (blockRightIdx hN)| +
    ((K : ℝ) ^ 2 + (K : ℝ) * (N : ℝ) + (K : ℝ)) * Real.log 2
  have hC : 0 ≤ C_dens := by
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  have h := integral_mul_localShiftDensity_eq ha hN hy hd₁ hd hsmall hL hR
    (F := fun v ↦ Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v))
    ((measurable_localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd hsmall).log) hC
    (abs_log_localShiftDensity_le ha hN hy hd₁ hd hsmall hL hR)
  have hcomm : (fun v ↦ localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v *
      Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v)) =
      fun v ↦ Real.log (localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v) *
        localShiftDensity ha hN y E₀ d₁ d₂ δ₁ hd₁ hd v := by
    funext v; ring
  rw [hcomm, h]

end ProbabilityTheory

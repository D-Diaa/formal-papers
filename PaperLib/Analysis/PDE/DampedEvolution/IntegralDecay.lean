/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomial-Decay Time-Convolution Integral Estimates

This module proves sharp global-in-time decay bounds for the polynomial-decay Duhamel
time-convolution integral
`∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)`
over `[0, t]` (`t ≥ 0`) for **all** real exponents `a, b : ℝ` satisfying `1 < max a b`, covering
all subcritical, critical-boundary (`a = 1` with `b > 1` or `b = 1` with `a > 1`), negative, and
both-supercritical regimes (`a > 1, b > 1`). It also provides normed-space Bochner integral
corollaries under both `IntervalIntegrable` and `ContinuousOn` regularity, together with a
sharpness counterexample at `a = 1, b = 1` showing the logarithmic divergence of `(1 + t) * ∫` and
a positive witness at `a = 2, b = 2`.

## Main declarations

* `PaperLib.MeasureTheory.exists_integral_half_one_add_rpow_le`: uniform decay bound on the first
  half-interval `[0, t / 2]` for all `a, b : ℝ` with `1 < max a b`.
* `PaperLib.MeasureTheory.exists_integral_one_add_rpow_le`: full-interval convolution decay bound
  `∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤ C * (1 + t) ^ (-min a b)` for all
  `a, b : ℝ` with `1 < max a b` and all `t ≥ 0`.
* `PaperLib.MeasureTheory.exists_norm_integral_one_add_rpow_le_of_intervalIntegrable`: normed-space
  Bochner interval-integral decay bound under `IntervalIntegrable` and pointwise majorization on
  `Set.Icc 0 t`.
* `PaperLib.MeasureTheory.exists_norm_integral_one_add_rpow_le`: normed-space Bochner
  interval-integral decay bound under `ContinuousOn` on `Set.Icc 0 t`.
* `PaperLib.MeasureTheory.not_bdd_integral_one_add_rpow_one_one`: sharpness witness at
  `a = 1, b = 1` refuting any uniform `(1 + t) ^ (-1 : ℝ)` upper bound.
-/

public section

noncomputable section

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory Set

/-! ### Elementary kernel, half-interval, and full-interval convolution decay -/

private lemma continuousOn_one_add_rpow_pair (a b t : ℝ) :
    ContinuousOn (fun τ : ℝ ↦ (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) (Set.Icc 0 t) :=
  ((continuous_const.sub continuous_id).continuousOn.rpow_const fun τ hτ ↦
      Or.inl (show 1 + t - τ ≠ 0 by linarith [hτ.2])).mul
    ((continuous_const.add continuous_id).continuousOn.rpow_const fun τ hτ ↦
      Or.inl (show 1 + τ ≠ 0 by linarith [hτ.1]))

private lemma one_add_sub_rpow_neg_le_on_half {a t τ : ℝ} (ht : 0 ≤ t) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ t / 2) :
    (1 + t - τ) ^ (-a) ≤ max 1 ((2 : ℝ) ^ a) * (1 + t) ^ (-a) := by
  have h1t : 0 < 1 + t := by linarith
  rcases le_total 0 a with ha | ha
  · have hhalf : (1 + t) / 2 ≤ 1 + t - τ := by linarith
    have hpow : (1 + t - τ) ^ (-a) ≤ ((1 + t) / 2) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (neg_nonpos.mpr ha)
    have hdiv : ((1 + t) / 2) ^ (-a) = (2 : ℝ) ^ a * (1 + t) ^ (-a) := by
      rw [Real.div_rpow h1t.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
    rw [hdiv] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1t.le _))
  · have hle : (1 + t - τ) ^ (-a) ≤ (1 + t) ^ (-a) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (neg_nonneg.mpr ha)
    exact hle.trans (le_mul_of_one_le_left (Real.rpow_nonneg h1t.le _) (le_max_left 1 _))

private lemma integral_one_add_rpow_neg_le_of_one_lt {b s : ℝ} (hb : 1 < b) (hs : 0 ≤ s) :
    ∫ τ in (0 : ℝ)..s, (1 + τ) ^ (-b) ≤ (b - 1)⁻¹ := by
  have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-b)) (1 : ℝ)
    (a := 0) (b := s)
  rw [add_zero] at hcomp
  rw [hcomp]
  have h0 : (0 : ℝ) ∉ uIcc (1 : ℝ) (1 + s) := by
    rw [uIcc_of_le (by linarith)]
    intro hmem
    linarith [hmem.1]
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow]
  have hpos : 0 < (1 + s) ^ (-b + 1) := Real.rpow_pos_of_pos (by linarith) _
  have hbm : 0 < b - 1 := sub_pos.mpr hb
  have hrew : ((1 + s) ^ (-b + 1) - 1) / (-b + 1) = (1 - (1 + s) ^ (-b + 1)) * (b - 1)⁻¹ := by
    rw [← div_eq_mul_inv]
    field_simp [hbm.ne', (by linarith : (-b + 1 : ℝ) ≠ 0)]
    ring
  rw [hrew]
  nlinarith [inv_pos.mpr hbm]

private lemma integral_one_add_rpow_neg_le_of_lt_one {b s : ℝ} (hb : b < 1) :
    ∫ τ in (0 : ℝ)..s, (1 + τ) ^ (-b) ≤ (1 - b)⁻¹ * (1 + s) ^ (1 - b) := by
  have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-b)) (1 : ℝ)
    (a := 0) (b := s)
  rw [add_zero] at hcomp
  rw [hcomp, integral_rpow (Or.inl (by linarith : -1 < -b)), Real.one_rpow]
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  rw [show (-b + 1 : ℝ) = 1 - b by ring, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr h1b.le)

private lemma integral_one_add_inv_eq_log {s : ℝ} (hs : 0 ≤ s) :
    ∫ τ in (0 : ℝ)..s, (1 + τ) ^ (-1 : ℝ) = Real.log (1 + s) := by
  have hcomp := intervalIntegral.integral_comp_add_left (fun u : ℝ ↦ u ^ (-1 : ℝ)) (1 : ℝ)
    (a := 0) (b := s)
  rw [add_zero] at hcomp
  rw [hcomp]
  simp_rw [Real.rpow_neg_one]
  rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]

private lemma log_le_inv_mul_rpow {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ δ⁻¹ * x ^ δ := by
  have hlog : δ * Real.log x ≤ x ^ δ :=
    (Real.log_rpow hx δ).symm.trans_le (Real.log_le_self (Real.rpow_nonneg hx.le δ))
  calc Real.log x = δ⁻¹ * (δ * Real.log x) := by field_simp [hδ.ne']
    _ ≤ δ⁻¹ * x ^ δ := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hδ.le)

/-- Uniform half-interval decay bound for all real exponents `a, b : ℝ` with `1 < max a b`:
there exists `C > 0` such that for every `t ≥ 0`,
`∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤ C * (1 + t) ^ (-min a b)`. -/
theorem exists_integral_half_one_add_rpow_le {a b : ℝ} (hab : 1 < max a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤
        C * (1 + t) ^ (-min a b) := by
  set M : ℝ := max 1 ((2 : ℝ) ^ a)
  have hM : 0 < M := lt_max_of_lt_left zero_lt_one
  have hhalf_factor : ∀ {t : ℝ}, 0 ≤ t →
      ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤
        (M * (1 + t) ^ (-a)) * ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-b) := by
    intro t ht
    have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
    have hcont_l : ContinuousOn (fun τ : ℝ ↦ (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b))
        (Set.Icc 0 (t / 2)) :=
      (continuousOn_one_add_rpow_pair a b t).mono (Set.Icc_subset_Icc_right (by linarith))
    have hcont_r : ContinuousOn (fun τ : ℝ ↦ (M * (1 + t) ^ (-a)) * (1 + τ) ^ (-b))
        (Set.Icc 0 (t / 2)) :=
      continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
        fun τ hτ ↦ Or.inl (show 1 + τ ≠ 0 by linarith [hτ.1]))
    have hmono := intervalIntegral.integral_mono_on ht2
      (hcont_l.intervalIntegrable_of_Icc (μ := volume) ht2)
      (hcont_r.intervalIntegrable_of_Icc (μ := volume) ht2)
      fun τ hτ ↦ mul_le_mul_of_nonneg_right
        (one_add_sub_rpow_neg_le_on_half ht hτ.1 hτ.2) (Real.rpow_nonneg (by linarith [hτ.1]) _)
    rwa [intervalIntegral.integral_const_mul] at hmono
  rcases lt_trichotomy b 1 with hb | rfl | hb
  · have ha : 1 < a := by
      rcases lt_max_iff.mp hab with ha | hb'
      · exact ha
      · linarith
    have hmin : min a b = b := min_eq_right (hb.le.trans ha.le)
    refine ⟨M * (1 - b)⁻¹, mul_pos hM (inv_pos.mpr (sub_pos.mpr hb)), fun t ht ↦ ?_⟩
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hbound : ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-b) ≤ (1 - b)⁻¹ * (1 + t) ^ (1 - b) := by
      refine (integral_one_add_rpow_neg_le_of_lt_one hb).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) (by linarith) (sub_pos.mpr hb).le)
        (inv_nonneg.mpr (sub_pos.mpr hb).le)
    have hexp : (1 + t) ^ (-a) * (1 + t) ^ (1 - b) ≤ (1 + t) ^ (-b) := by
      rw [← Real.rpow_add h1t_pos]
      exact Real.rpow_le_rpow_of_exponent_le h1t (by linarith)
    rw [hmin]
    calc ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)
        ≤ (M * (1 + t) ^ (-a)) * ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-b) := hhalf_factor ht
      _ ≤ (M * (1 + t) ^ (-a)) * ((1 - b)⁻¹ * (1 + t) ^ (1 - b)) :=
          mul_le_mul_of_nonneg_left hbound (mul_nonneg hM.le (Real.rpow_nonneg h1t_pos.le _))
      _ = M * (1 - b)⁻¹ * ((1 + t) ^ (-a) * (1 + t) ^ (1 - b)) := by ring
      _ ≤ M * (1 - b)⁻¹ * (1 + t) ^ (-b) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hM.le (inv_nonneg.mpr (sub_pos.mpr hb).le))
  · have ha : 1 < a := by
      rcases lt_max_iff.mp hab with ha | hb'
      · exact ha
      · linarith
    have hmin : min a 1 = 1 := min_eq_right ha.le
    refine ⟨M * (a - 1)⁻¹, mul_pos hM (inv_pos.mpr (sub_pos.mpr ha)), fun t ht ↦ ?_⟩
    have h1t_pos : 0 < 1 + t := by linarith
    have hbound : ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-1 : ℝ) ≤
        (a - 1)⁻¹ * (1 + t) ^ (a - 1) := by
      rw [integral_one_add_inv_eq_log (by linarith)]
      exact (Real.log_le_log (by linarith) (by linarith)).trans
        (log_le_inv_mul_rpow h1t_pos (sub_pos.mpr ha))
    have hexp : (1 + t) ^ (-a) * (1 + t) ^ (a - 1) = (1 + t) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add h1t_pos]
      congr 1
      ring
    rw [hmin]
    calc ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-1 : ℝ)
        ≤ (M * (1 + t) ^ (-a)) * ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-1 : ℝ) := hhalf_factor ht
      _ ≤ (M * (1 + t) ^ (-a)) * ((a - 1)⁻¹ * (1 + t) ^ (a - 1)) :=
          mul_le_mul_of_nonneg_left hbound (mul_nonneg hM.le (Real.rpow_nonneg h1t_pos.le _))
      _ = M * (a - 1)⁻¹ * ((1 + t) ^ (-a) * (1 + t) ^ (a - 1)) := by ring
      _ = M * (a - 1)⁻¹ * (1 + t) ^ (-1 : ℝ) := by rw [hexp]
  · refine ⟨M * (b - 1)⁻¹, mul_pos hM (inv_pos.mpr (sub_pos.mpr hb)), fun t ht ↦ ?_⟩
    have h1t : 1 ≤ 1 + t := by linarith
    have h1t_pos : 0 < 1 + t := by linarith
    have hpow : (1 + t) ^ (-a) ≤ (1 + t) ^ (-min a b) :=
      Real.rpow_le_rpow_of_exponent_le h1t (neg_le_neg (min_le_left a b))
    calc ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)
        ≤ (M * (1 + t) ^ (-a)) * ∫ τ in (0 : ℝ)..(t / 2), (1 + τ) ^ (-b) := hhalf_factor ht
      _ ≤ (M * (1 + t) ^ (-a)) * (b - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_one_add_rpow_neg_le_of_one_lt hb (by linarith))
            (mul_nonneg hM.le (Real.rpow_nonneg h1t_pos.le _))
      _ = M * (b - 1)⁻¹ * (1 + t) ^ (-a) := by ring
      _ ≤ M * (b - 1)⁻¹ * (1 + t) ^ (-min a b) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hM.le (inv_nonneg.mpr (sub_pos.mpr hb).le))

/-- **Global polynomial-decay convolution estimate.** For all `a, b : ℝ` with `1 < max a b`,
there exists `C > 0` such that for every `t ≥ 0`,
`∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤ C * (1 + t) ^ (-min a b)`. -/
theorem exists_integral_one_add_rpow_le {a b : ℝ} (hab : 1 < max a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) ≤
        C * (1 + t) ^ (-min a b) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_half_one_add_rpow_le hab
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_integral_half_one_add_rpow_le (a := b) (b := a) (by rwa [max_comm])
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun t ht ↦ ?_⟩
  have hmem : t / 2 ∈ uIcc (0 : ℝ) t := by
    rw [uIcc_of_le ht]
    exact ⟨by linarith, by linarith⟩
  have hfull : IntervalIntegrable
      (fun τ : ℝ ↦ (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) volume 0 t :=
    (continuousOn_one_add_rpow_pair a b t).intervalIntegrable_of_Icc ht
  have hleft_int := hfull.mono_set (uIcc_subset_uIcc_left hmem)
  have hright_int := hfull.mono_set (uIcc_subset_uIcc_right hmem)
  have hsub : ∫ τ in (t / 2)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) =
      ∫ u in (0 : ℝ)..(t / 2), (1 + t - u) ^ (-b) * (1 + u) ^ (-a) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ (1 + t - u) ^ (-b) * (1 + u) ^ (-a)) t (a := t / 2) (b := t)
    simp only [sub_self, show t - t / 2 = t / 2 by ring] at hcomp
    refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans hcomp
    rw [mul_comm]
    congr 1 <;> congr 1 <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int, hsub]
  have hright_le : ∫ u in (0 : ℝ)..(t / 2), (1 + t - u) ^ (-b) * (1 + u) ^ (-a) ≤
      C₂ * (1 + t) ^ (-min a b) := by
    simpa [min_comm] using h₂ t ht
  calc (∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) +
        ∫ u in (0 : ℝ)..(t / 2), (1 + t - u) ^ (-b) * (1 + u) ^ (-a)
      ≤ C₁ * (1 + t) ^ (-min a b) + C₂ * (1 + t) ^ (-min a b) := add_le_add (h₁ t ht) hright_le
    _ = (C₁ + C₂) * (1 + t) ^ (-min a b) := by ring

/-! ### Normed-space Bochner integral corollaries -/

/-- **Normed-space Bochner integral decay bound (`IntervalIntegrable` version).** Given
`a, b : ℝ` with `1 < max a b`, there exists `C > 0` (independent of `X`, `t`, `M`, and `g`) such
that whenever `t ≥ 0`, `M ≥ 0`, `g : ℝ → X` is interval integrable on `0..t`, and
`‖g τ‖ ≤ M * (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)` for all `τ ∈ Set.Icc 0 t`, we have
`‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ C * M * (1 + t) ^ (-min a b)`. -/
theorem exists_norm_integral_one_add_rpow_le_of_intervalIntegrable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (hab : 1 < max a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {M : ℝ} {g : ℝ → X},
      0 ≤ t → 0 ≤ M → IntervalIntegrable g volume 0 t →
      (∀ τ ∈ Set.Icc 0 t, ‖g τ‖ ≤ M * (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) →
      ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ C * M * (1 + t) ^ (-min a b) := by
  obtain ⟨C, hC, hint⟩ := exists_integral_one_add_rpow_le hab
  refine ⟨C, hC, fun {t M g} ht hM hg hbound ↦ ?_⟩
  have hker : IntervalIntegrable
      (fun τ : ℝ ↦ M * ((1 + t - τ) ^ (-a) * (1 + τ) ^ (-b))) volume 0 t :=
    (continuousOn_const.mul (continuousOn_one_add_rpow_pair a b t)).intervalIntegrable_of_Icc ht
  calc ‖∫ τ in (0 : ℝ)..t, g τ‖
      ≤ ∫ τ in (0 : ℝ)..t, ‖g τ‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ τ in (0 : ℝ)..t, M * ((1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) :=
        intervalIntegral.integral_mono_on ht hg.norm hker fun τ hτ ↦ by
          simpa only [mul_assoc] using hbound τ hτ
    _ = M * ∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b) :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ M * (C * (1 + t) ^ (-min a b)) := mul_le_mul_of_nonneg_left (hint t ht) hM
    _ = C * M * (1 + t) ^ (-min a b) := by ring

/-- **Normed-space Bochner integral decay bound (`ContinuousOn` version).** Given `a, b : ℝ` with
`1 < max a b`, there exists `C > 0` such that whenever `t ≥ 0`, `M ≥ 0`,
`ContinuousOn g (Set.Icc 0 t)`, and
`‖g τ‖ ≤ M * (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)` for all `τ ∈ Set.Icc 0 t`, we have
`‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ C * M * (1 + t) ^ (-min a b)`. -/
theorem exists_norm_integral_one_add_rpow_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a b : ℝ} (hab : 1 < max a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {t : ℝ} {M : ℝ} {g : ℝ → X},
      0 ≤ t → 0 ≤ M → ContinuousOn g (Set.Icc 0 t) →
      (∀ τ ∈ Set.Icc 0 t, ‖g τ‖ ≤ M * (1 + t - τ) ^ (-a) * (1 + τ) ^ (-b)) →
      ‖∫ τ in (0 : ℝ)..t, g τ‖ ≤ C * M * (1 + t) ^ (-min a b) := by
  obtain ⟨C, hC, h⟩ := exists_norm_integral_one_add_rpow_le_of_intervalIntegrable (X := X) hab
  exact ⟨C, hC, fun ht hM hg hbound ↦ h ht hM (hg.intervalIntegrable_of_Icc ht) hbound⟩

/-! ### Sharpness and positive witnesses -/

/-- **Sharpness at `a = 1, b = 1`.** The condition `1 < max a b` is sharp: at `a = 1, b = 1`,
the convolution integral grows like `(1 + t)⁻¹ * Real.log (1 + t / 2)` and therefore admits no
uniform bound `C * (1 + t) ^ (-1 : ℝ)` for `t ≥ 0`. -/
theorem not_bdd_integral_one_add_rpow_one_one :
    ¬ ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ) ≤
        C * (1 + t) ^ (-1 : ℝ) := by
  rintro ⟨C, hC⟩
  set t : ℝ := 2 * Real.exp (max C 0 + 1)
  have ht : 0 ≤ t := by positivity
  have hmem : t / 2 ∈ uIcc (0 : ℝ) t := by
    rw [uIcc_of_le ht]
    exact ⟨by linarith, by linarith⟩
  have hfull : IntervalIntegrable
      (fun τ : ℝ ↦ (1 + t - τ) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ)) volume 0 t :=
    (continuousOn_one_add_rpow_pair 1 1 t).intervalIntegrable_of_Icc ht
  have hleft_int := hfull.mono_set (uIcc_subset_uIcc_left hmem)
  have hright_int := hfull.mono_set (uIcc_subset_uIcc_right hmem)
  have hright_nn :
      0 ≤ ∫ τ in (t / 2)..t, (1 + t - τ) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ) :=
    intervalIntegral.integral_nonneg (by linarith) fun τ hτ ↦
      mul_nonneg (Real.rpow_nonneg (by linarith [hτ.2]) _)
        (Real.rpow_nonneg (by linarith [hτ.1]) _)
  have hcont_rhs : ContinuousOn (fun τ : ℝ ↦ (1 + t) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ))
      (Set.Icc 0 (t / 2)) :=
    continuousOn_const.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun τ hτ ↦ Or.inl (show 1 + τ ≠ 0 by linarith [hτ.1]))
  have hleft_ge : (1 + t) ^ (-1 : ℝ) * Real.log (1 + t / 2) ≤
      ∫ τ in (0 : ℝ)..(t / 2), (1 + t - τ) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ) := by
    rw [← integral_one_add_inv_eq_log (by linarith : 0 ≤ t / 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_rhs.intervalIntegrable_of_Icc (by linarith)) hleft_int fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hτ.1]) _)
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hτ.2]) (by linarith [hτ.1]) (by norm_num)
  have hfull_ge : (1 + t) ^ (-1 : ℝ) * Real.log (1 + t / 2) ≤
      ∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-1 : ℝ) * (1 + τ) ^ (-1 : ℝ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft_int hright_int]
    linarith
  have hmul : (1 + t) ^ (-1 : ℝ) * Real.log (1 + t / 2) ≤ (1 + t) ^ (-1 : ℝ) * C := by
    linarith [hC t ht]
  have hlog_le : Real.log (1 + t / 2) ≤ C :=
    (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos (by linarith : 0 < 1 + t) (-1 : ℝ))).mp hmul
  have hlog_gt : max C 0 + 1 < Real.log (1 + t / 2) := by
    have hgt : Real.exp (max C 0 + 1) < 1 + t / 2 := by
      dsimp only [t]
      linarith
    calc max C 0 + 1 = Real.log (Real.exp (max C 0 + 1)) := (Real.log_exp _).symm
      _ < Real.log (1 + t / 2) := Real.log_lt_log (Real.exp_pos _) hgt
  linarith [le_max_left C 0]

/-- **Positive witness at `a = 2, b = 2`.** In the supercritical symmetric regime `a = 2, b = 2`,
the convolution integral satisfies a uniform `C * (1 + t) ^ (-2 : ℝ)` bound for all `t ≥ 0`. -/
private theorem witness_integral_one_add_rpow_two_two :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ∫ τ in (0 : ℝ)..t, (1 + t - τ) ^ (-2 : ℝ) * (1 + τ) ^ (-2 : ℝ) ≤
        C * (1 + t) ^ (-2 : ℝ) := by
  simpa [show max (2 : ℝ) 2 = 2 by norm_num, show min (2 : ℝ) 2 = 2 by norm_num] using
    exists_integral_one_add_rpow_le (a := 2) (b := 2) (by norm_num)

end PaperLib.MeasureTheory

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Decaying Macdonald Mode Profile for the Generalized Tricomi Equation

For `m ≥ 0` and `lam > 0`, the generalized Tricomi ODE `y''(t) - lam ^ 2 * t ^ m * y(t) = 0` on
`[0, ∞)` has a canonical positive decaying solution `tricomiModeProfile m lam` with `y(0) = 1` and
`lim_{t → ∞} y(t) = 0`, given on `(0, ∞)` via `Real.besselK` of order `ν = 1 / (m + 2)` and phase
`z = (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)`, extended affinely on `(-∞, 0]` so that it is
`C¹(ℝ)`, `C²([0, ∞))` (`C²(ℝ)` for `m > 0`), and `C^∞((0, ∞))`.

## Main declarations

* `TauCeti.tricomiModeOrder`, `TauCeti.tricomiPhaseExp`, `TauCeti.tricomiModeNormConst`,
  `TauCeti.tricomiModeInitSlope`, `TauCeti.tricomiModeProfile`: parameters, profile, scaling, and
  the `m = 0` closed form `Real.exp (-lam * t)`.
* `TauCeti.hasDerivAt_tricomiModeProfile_pos`, `TauCeti.deriv_tricomiModeProfile_pos`,
  `TauCeti.continuous_tricomiModeProfile`, `TauCeti.hasDerivAt_tricomiModeProfile_zero`,
  `TauCeti.deriv_tricomiModeProfile_zero`, `TauCeti.deriv_tricomiModeProfile_of_nonpos`,
  `TauCeti.deriv_tricomiModeProfile_scaling`, `TauCeti.contDiff_one_tricomiModeProfile`,
  `TauCeti.contDiffOn_tricomiModeProfile_Ioi`: first-order calculus and `C¹(ℝ)` / `C^∞(0, ∞)`.
* `TauCeti.hasDerivAt_deriv_tricomiModeProfile_pos`, `TauCeti.deriv_deriv_tricomiModeProfile_pos`,
  `TauCeti.hasDerivWithinAt_deriv_tricomiModeProfile_Ici`,
  `TauCeti.iteratedDerivWithin_two_tricomiModeProfile_Ici`,
  `TauCeti.continuousOn_iteratedDerivWithin_two_tricomiModeProfile_Ici`,
  `TauCeti.contDiffOn_two_tricomiModeProfile_Ici`,
  `TauCeti.hasDerivAt_deriv_tricomiModeProfile_zero`,
  `TauCeti.continuousOn_deriv_deriv_tricomiModeProfile_Ici`,
  `TauCeti.contDiff_two_tricomiModeProfile`: second-order ODE and `C²` regularity.
* `TauCeti.deriv_tricomiModeProfile_neg`, `TauCeti.tricomiModeProfile_strictAnti`,
  `TauCeti.tricomiModeProfile_strictAntiOn`, `TauCeti.tricomiModeProfile_le_one`,
  `TauCeti.deriv_tricomiModeProfile_strictMonoOn`, `TauCeti.abs_deriv_tricomiModeProfile_le`,
  `TauCeti.tendsto_tricomiModeProfile_atTop`, `TauCeti.tendsto_deriv_tricomiModeProfile_atTop`:
  monotonicity, convexity, uniform derivative bound, and decay at infinity.
* `TauCeti.exists_tricomiModeProfile_bounds`, `TauCeti.exists_deriv_tricomiModeProfile_bounds`,
  `TauCeti.exists_tricomiModeProfile_highPhase_bounds`,
  `TauCeti.exists_abs_deriv_tricomiModeProfile_ratio_bounds`,
  `TauCeti.exists_abs_deriv_tricomiModeProfile_highPhase_bounds`: global and high-phase bounds.
-/

public section

noncomputable section

namespace TauCeti

open Filter Real Set
open scoped ContDiff Topology

/-! ### Parameters, definitions, scaling, and `m = 0` closed form -/

/-- Bessel order `ν = 1 / (m + 2)` associated with the generalized Tricomi exponent `m`. -/
def tricomiModeOrder (m : ℝ) : ℝ := 1 / (m + 2)

/-- Unfolds `tricomiModeOrder m` to `1 / (m + 2)`. -/
theorem tricomiModeOrder_def (m : ℝ) : tricomiModeOrder m = 1 / (m + 2) := by rfl

@[simp, grind =]
theorem tricomiModeOrder_zero : tricomiModeOrder 0 = 1 / 2 := by simp [tricomiModeOrder_def]

/-- Positivity of `tricomiModeOrder m` for `0 ≤ m`. -/
theorem tricomiModeOrder_pos {m : ℝ} (hm : 0 ≤ m) : 0 < tricomiModeOrder m := by
  rw [tricomiModeOrder_def]; positivity

/-- Upper bound `tricomiModeOrder m ≤ 1 / 2` for `0 ≤ m`. -/
theorem tricomiModeOrder_le_half {m : ℝ} (hm : 0 ≤ m) : tricomiModeOrder m ≤ 1 / 2 := by
  rw [tricomiModeOrder_def, div_le_div_iff₀ (by linarith) two_pos]; linarith

/-- Strict upper bound `tricomiModeOrder m < 1` for `0 ≤ m`. -/
theorem tricomiModeOrder_lt_one {m : ℝ} (hm : 0 ≤ m) : tricomiModeOrder m < 1 :=
  (tricomiModeOrder_le_half hm).trans_lt (by norm_num)

/-- Scaling and phase exponent `κ = 2 / (m + 2)` for the generalized Tricomi mode profile. -/
def tricomiPhaseExp (m : ℝ) : ℝ := 2 / (m + 2)

/-- Unfolds `tricomiPhaseExp m` to `2 / (m + 2)`. -/
theorem tricomiPhaseExp_def (m : ℝ) : tricomiPhaseExp m = 2 / (m + 2) := by rfl

@[simp, grind =]
theorem tricomiPhaseExp_zero : tricomiPhaseExp 0 = 1 := by simp [tricomiPhaseExp_def]

/-- Relation `tricomiPhaseExp m = 2 * tricomiModeOrder m`. -/
theorem tricomiPhaseExp_eq_two_mul_order (m : ℝ) : tricomiPhaseExp m = 2 * tricomiModeOrder m := by
  rw [tricomiPhaseExp_def, tricomiModeOrder_def]; ring

/-- Positivity of `tricomiPhaseExp m` for `0 ≤ m`. -/
theorem tricomiPhaseExp_pos {m : ℝ} (hm : 0 ≤ m) : 0 < tricomiPhaseExp m := by
  rw [tricomiPhaseExp_def]; positivity

private lemma tricomiPhase_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 < t) :
    0 < tricomiPhaseExp m * lam * t ^ ((m + 2) / 2) :=
  mul_pos (mul_pos (tricomiPhaseExp_pos hm) hlam) (rpow_pos_of_pos ht _)

/-- Normalization constant `2 ^ (1 - ν) / Γ(ν)` ensuring `tricomiModeProfile m lam 0 = 1`. -/
def tricomiModeNormConst (m : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - tricomiModeOrder m) / Real.Gamma (tricomiModeOrder m)

/-- Unfolds `tricomiModeNormConst m` to `2 ^ (1 - 1 / (m + 2)) / Real.Gamma (1 / (m + 2))`. -/
theorem tricomiModeNormConst_def (m : ℝ) :
    tricomiModeNormConst m = (2 : ℝ) ^ (1 - 1 / (m + 2)) / Real.Gamma (1 / (m + 2)) := by rfl

/-- Positivity of `tricomiModeNormConst m` for `0 ≤ m`. -/
theorem tricomiModeNormConst_pos {m : ℝ} (hm : 0 ≤ m) : 0 < tricomiModeNormConst m :=
  div_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos (tricomiModeOrder_pos hm))

/-- Closed form `tricomiModeNormConst 0 = √2 / √π` at `m = 0`. -/
theorem tricomiModeNormConst_zero : tricomiModeNormConst 0 = √2 / √Real.pi := by
  rw [tricomiModeNormConst, tricomiModeOrder_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ← sqrt_eq_rpow, Gamma_one_half_eq]

/-- Exact negative initial slope `y'_{lam, m}(0)` of the decaying Tricomi mode profile. -/
def tricomiModeInitSlope (m lam : ℝ) : ℝ :=
  -(lam ^ tricomiPhaseExp m * (m + 2) ^ (m / (m + 2)) *
    (Real.Gamma (1 - tricomiModeOrder m) / Real.Gamma (tricomiModeOrder m)))

/-- Unfolds `tricomiModeInitSlope m lam` to its explicit Gamma-ratio formula. -/
theorem tricomiModeInitSlope_def (m lam : ℝ) :
    tricomiModeInitSlope m lam = -(lam ^ tricomiPhaseExp m * (m + 2) ^ (m / (m + 2)) *
      (Real.Gamma (1 - tricomiModeOrder m) / Real.Gamma (tricomiModeOrder m))) := by rfl

/-- Strict negativity of `tricomiModeInitSlope m lam` for `0 ≤ m` and `0 < lam`. -/
theorem tricomiModeInitSlope_neg {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    tricomiModeInitSlope m lam < 0 := by
  rw [tricomiModeInitSlope_def, neg_lt_zero]
  have h1 := Gamma_pos_of_pos (sub_pos.mpr (tricomiModeOrder_lt_one hm))
  have h2 := Gamma_pos_of_pos (tricomiModeOrder_pos hm)
  positivity

/-- Frequency scaling law
`tricomiModeInitSlope m lam = lam ^ (2 / (m + 2)) * tricomiModeInitSlope m 1`. -/
theorem tricomiModeInitSlope_scaling (m lam : ℝ) :
    tricomiModeInitSlope m lam = lam ^ (2 / (m + 2)) * tricomiModeInitSlope m 1 := by
  simp only [tricomiModeInitSlope_def, tricomiPhaseExp_def, one_rpow, one_mul]; ring

/-- Closed form `tricomiModeInitSlope 0 lam = -lam` at `m = 0`. -/
@[simp, grind =]
theorem tricomiModeInitSlope_zero_m (lam : ℝ) : tricomiModeInitSlope 0 lam = -lam := by
  rw [tricomiModeInitSlope_def, tricomiPhaseExp_zero, tricomiModeOrder_zero,
    show (0 : ℝ) / (0 + 2) = 0 by norm_num, rpow_one, rpow_zero, mul_one,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, div_self (Gamma_pos_of_pos (by norm_num)).ne', mul_one]

/-- The decaying Macdonald mode profile `y_{lam, m}(t)` solving `y'' - lam ^ 2 * t ^ m * y = 0`
on `[0, ∞)` with `y(0) = 1` and `lim_{t → ∞} y(t) = 0`, extended affinely on `(-∞, 0]`. -/
def tricomiModeProfile (m lam t : ℝ) : ℝ :=
  if 0 < t then
    tricomiModeNormConst m * (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ tricomiModeOrder m *
      Real.besselK (tricomiModeOrder m) (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2))
  else 1 + tricomiModeInitSlope m lam * t

/-- Unfolds `tricomiModeProfile m lam t` to its piecewise Macdonald / affine definition. -/
theorem tricomiModeProfile_def (m lam t : ℝ) :
    tricomiModeProfile m lam t = if 0 < t then
      tricomiModeNormConst m * (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ tricomiModeOrder m *
        Real.besselK (tricomiModeOrder m) (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2))
    else 1 + tricomiModeInitSlope m lam * t := by rfl

/-- Evaluation of `tricomiModeProfile m lam t` for `0 < t`. -/
theorem tricomiModeProfile_of_pos {m lam t : ℝ} (ht : 0 < t) :
    tricomiModeProfile m lam t =
      tricomiModeNormConst m * (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ tricomiModeOrder m *
        Real.besselK (tricomiModeOrder m) (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) :=
  (tricomiModeProfile_def m lam t).trans (ite_eq_left_iff.mpr fun h ↦ absurd ht h)

/-- Evaluation of `tricomiModeProfile m lam t` for `t ≤ 0`. -/
theorem tricomiModeProfile_of_nonpos {m lam t : ℝ} (ht : t ≤ 0) :
    tricomiModeProfile m lam t = 1 + tricomiModeInitSlope m lam * t :=
  (tricomiModeProfile_def m lam t).trans (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht))

/-- Initial value `tricomiModeProfile m lam 0 = 1`. -/
@[simp, grind =]
theorem tricomiModeProfile_zero (m lam : ℝ) : tricomiModeProfile m lam 0 = 1 := by
  simp [tricomiModeProfile_of_nonpos le_rfl]

private lemma phase_scaling {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 ≤ t) :
    tricomiPhaseExp m * 1 * (lam ^ (2 / (m + 2)) * t) ^ ((m + 2) / 2) =
      tricomiPhaseExp m * lam * t ^ ((m + 2) / 2) := by
  rw [mul_one, mul_rpow (rpow_nonneg hlam.le _) ht, ← rpow_mul hlam.le,
    show (2 / (m + 2)) * ((m + 2) / 2) = 1 by field_simp [(by linarith : m + 2 ≠ 0)],
    rpow_one, mul_assoc]

/-- Frequency scaling law
`tricomiModeProfile m lam t = tricomiModeProfile m 1 (lam ^ (2 / (m + 2)) * t)`. -/
theorem tricomiModeProfile_scaling {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (t : ℝ) :
    tricomiModeProfile m lam t = tricomiModeProfile m 1 (lam ^ (2 / (m + 2)) * t) := by
  have hpow : 0 < lam ^ (2 / (m + 2)) := rpow_pos_of_pos hlam _
  rcases lt_or_ge 0 t with ht | ht
  · rw [tricomiModeProfile_of_pos ht, tricomiModeProfile_of_pos (mul_pos hpow ht),
      phase_scaling hm hlam ht.le]
  · rw [tricomiModeProfile_of_nonpos ht,
      tricomiModeProfile_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hpow.le ht),
      tricomiModeInitSlope_scaling m lam]; ring

/-- Strict positivity `0 < tricomiModeProfile m lam t` for `0 ≤ m`, `0 < lam`, and `0 ≤ t`. -/
theorem tricomiModeProfile_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 ≤ t) :
    0 < tricomiModeProfile m lam t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [tricomiModeProfile_of_pos ht_pos]
    have h1 := tricomiModeNormConst_pos hm
    have h2 := tricomiPhase_pos hm hlam ht_pos
    have h3 := besselK_pos (tricomiModeOrder m) h2
    positivity

/-- Explicit `m = 0` closed form: for `0 < lam` and `0 ≤ t`,
`tricomiModeProfile 0 lam t = Real.exp (-lam * t)`. -/
theorem tricomiModeProfile_zero_m {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    tricomiModeProfile 0 lam t = Real.exp (-lam * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [tricomiModeProfile_of_pos ht_pos, tricomiModeNormConst_zero, tricomiModeOrder_zero,
      tricomiPhaseExp_zero, show ((0 : ℝ) + 2) / 2 = 1 by norm_num, rpow_one, one_mul,
      ← sqrt_eq_rpow, besselK_one_half (mul_pos hlam ht_pos), ← mul_assoc, ← mul_assoc,
      div_mul_eq_mul_div, ← sqrt_mul zero_le_two, div_mul_eq_mul_div,
      ← sqrt_mul (by positivity : 0 ≤ 2 * (lam * t)),
      show 2 * (lam * t) * (Real.pi / (2 * lam * t)) = Real.pi by
        field_simp [(mul_pos hlam ht_pos).ne'],
      div_self (sqrt_pos.mpr pi_pos).ne', one_mul, neg_mul]

/-! ### Calculus, smoothness, and the generalized Tricomi ODE -/

private lemma hasDerivAt_rpow_mul_besselK (ν : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun u : ℝ ↦ u ^ ν * Real.besselK ν u) (-(z ^ ν * Real.besselK (1 - ν) z)) z := by
  refine ((by simpa using (hasDerivAt_id z).rpow_const (p := ν) (Or.inl hz.ne') :
      HasDerivAt (fun u : ℝ ↦ u ^ ν) (ν * z ^ (ν - 1)) z).mul
    (hasDerivAt_besselK ν hz)).congr_deriv ?_
  have hrec := besselK_add_one_sub_besselK_sub_one ν hz
  have hpow : z * z ^ (ν - 1) = z ^ ν := by
    conv_rhs => rw [show ν = 1 + (ν - 1) by ring, rpow_add hz, rpow_one]
  rw [show (1 : ℝ) - ν = -(ν - 1) by ring, besselK_neg_left, ← hpow]
  field_simp [hz.ne'] at hrec; linear_combination -(z ^ (ν - 1) / 2) * hrec

private lemma hasDerivAt_tricomiPhase {m lam t : ℝ} (hm : 0 ≤ m) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ tricomiPhaseExp m * lam * u ^ ((m + 2) / 2)) (lam * t ^ (m / 2)) t := by
  refine ((by simpa [show (m + 2) / 2 - 1 = m / 2 by ring] using
      (hasDerivAt_id t).rpow_const (p := (m + 2) / 2) (Or.inl ht.ne') :
      HasDerivAt (fun u : ℝ ↦ u ^ ((m + 2) / 2)) (((m + 2) / 2) * t ^ (m / 2)) t).const_mul
    (tricomiPhaseExp m * lam)).congr_deriv ?_
  rw [tricomiPhaseExp_def]; field_simp [(by linarith : m + 2 ≠ 0)]

private lemma phase_rpow_factor {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 < t) :
    let z := tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)
    lam * t ^ (m / 2) * z ^ tricomiModeOrder m =
      tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) * lam ^ tricomiPhaseExp m *
        z ^ (1 - tricomiModeOrder m) := by
  intro z
  have hz : z ^ (1 - 2 * tricomiModeOrder m) = tricomiPhaseExp m ^ (1 - 2 * tricomiModeOrder m) *
      lam ^ (1 - 2 * tricomiModeOrder m) * t ^ (m / 2) := by
    rw [mul_rpow (mul_pos (tricomiPhaseExp_pos hm) hlam).le (rpow_nonneg ht.le _),
      mul_rpow (tricomiPhaseExp_pos hm).le hlam.le, ← rpow_mul ht.le, tricomiModeOrder_def,
      show (m + 2) / 2 * (1 - 2 * (1 / (m + 2))) = m / 2 by
        field_simp [(by linarith : m + 2 ≠ 0)]; ring]
  have h1 : tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
      tricomiPhaseExp m ^ (1 - 2 * tricomiModeOrder m) = 1 := by
    rw [← rpow_add (tricomiPhaseExp_pos hm)]; norm_num
  have h2 : lam ^ tricomiPhaseExp m * lam ^ (1 - 2 * tricomiModeOrder m) = lam := by
    rw [tricomiPhaseExp_eq_two_mul_order, ← rpow_add hlam]; norm_num
  rw [show z ^ (1 - tricomiModeOrder m) = z ^ (1 - 2 * tricomiModeOrder m) * z ^ tricomiModeOrder m
      by rw [← rpow_add (tricomiPhase_pos hm hlam ht)]; congr 1; ring, hz]
  linear_combination -(lam * t ^ (m / 2) * z ^ tricomiModeOrder m) * h1 -
    (tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
      tricomiPhaseExp m ^ (1 - 2 * tricomiModeOrder m) * t ^ (m / 2) * z ^ tricomiModeOrder m) * h2

private lemma normConst_mul_slopeFactor {m lam : ℝ} (hm : 0 ≤ m) :
    tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
        lam ^ tricomiPhaseExp m *
        ((2 : ℝ) ^ (1 - tricomiModeOrder m - 1) * Real.Gamma (1 - tricomiModeOrder m)) =
      -tricomiModeInitSlope m lam := by
  have hm2 : 0 < m + 2 := by linarith
  have h2 : (2 : ℝ) ^ (1 - tricomiModeOrder m) *
      (2 : ℝ) ^ (2 * tricomiModeOrder m - 1) * (2 : ℝ) ^ (1 - tricomiModeOrder m - 1) = 1 := by
    rw [← rpow_add two_pos, ← rpow_add two_pos, show 1 - tricomiModeOrder m +
      (2 * tricomiModeOrder m - 1) + (1 - tricomiModeOrder m - 1) = 0 by ring, rpow_zero]
  rw [tricomiModeNormConst, tricomiModeInitSlope_def, neg_neg, tricomiPhaseExp_def,
    div_rpow zero_le_two hm2.le,
    show (m + 2) ^ (m / (m + 2)) = ((m + 2) ^ (2 * tricomiModeOrder m - 1))⁻¹ by
      rw [← rpow_neg hm2.le, tricomiModeOrder_def]; congr 1; field_simp [hm2.ne']; ring]
  linear_combination (lam ^ (2 / (m + 2)) * ((m + 2) ^ (2 * tricomiModeOrder m - 1))⁻¹ *
    (Real.Gamma (1 - tricomiModeOrder m) / Real.Gamma (tricomiModeOrder m))) * h2

/-- Explicit derivative of `tricomiModeProfile m lam` at `t > 0`. -/
theorem hasDerivAt_tricomiModeProfile_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 < t) :
    HasDerivAt (tricomiModeProfile m lam)
      (-(tricomiModeNormConst m * lam * t ^ (m / 2) *
        (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ tricomiModeOrder m *
        Real.besselK (1 - tricomiModeOrder m)
          (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)))) t :=
  ((((hasDerivAt_rpow_mul_besselK (tricomiModeOrder m) (tricomiPhase_pos hm hlam ht)).comp t
    (hasDerivAt_tricomiPhase (lam := lam) hm ht)).const_mul
    (tricomiModeNormConst m)).congr_of_eventuallyEq
    ((eventually_gt_nhds ht).mono fun _ hu ↦ by
      dsimp only [Function.comp_apply]; rw [tricomiModeProfile_of_pos hu, mul_assoc])).congr_deriv
    (by ring)

/-- Formula for `deriv (tricomiModeProfile m lam) t` at `t > 0`. -/
theorem deriv_tricomiModeProfile_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 < t) :
    deriv (tricomiModeProfile m lam) t =
      -(tricomiModeNormConst m * lam * t ^ (m / 2) *
        (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ tricomiModeOrder m *
        Real.besselK (1 - tricomiModeOrder m)
          (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2))) :=
  (hasDerivAt_tricomiModeProfile_pos hm hlam ht).deriv

private lemma deriv_tricomiModeProfile_pos_phase {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 < t) :
    let z := tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)
    deriv (tricomiModeProfile m lam) t =
      -(tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
        lam ^ tricomiPhaseExp m * (z ^ (1 - tricomiModeOrder m) *
          Real.besselK (1 - tricomiModeOrder m) z)) := by
  intro z; rw [deriv_tricomiModeProfile_pos hm hlam ht]
  have hfac := phase_rpow_factor hm hlam ht; dsimp only at hfac
  linear_combination -(tricomiModeNormConst m * Real.besselK (1 - tricomiModeOrder m) z) * hfac

private lemma tendsto_tricomiPhase_nhdsGT_zero {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦ tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hc : Continuous (fun t : ℝ ↦ tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) :=
    continuous_const.mul (continuous_rpow_const (by linarith))
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [zero_rpow (by linarith : (m + 2) / 2 ≠ 0)] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    (eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦ tricomiPhase_pos hm hlam ht)

private lemma continuous_piecewise_zero {f g : ℝ → ℝ} (hg : Continuous g)
    (hpos : ∀ t > 0, ContinuousAt f t) (hnonpos : ∀ t ≤ 0, f t = g t)
    (hright : Tendsto f (𝓝[>] 0) (𝓝 (g 0))) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact hg.continuousAt.congr ((eventually_lt_nhds ht).mono fun u hu ↦ (hnonpos u hu.le).symm)
  · refine continuousAt_iff_continuous_left'_right'.mpr
      ⟨?_, by rwa [ContinuousWithinAt, hnonpos 0 le_rfl]⟩
    rw [ContinuousWithinAt, hnonpos 0 le_rfl]
    exact ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem self_mem_nhdsWithin fun u (hu : u < 0) ↦ (hnonpos u hu.le).symm)
  · exact hpos t ht

/-- Global continuity of `tricomiModeProfile m lam` on `ℝ` for `0 ≤ m` and `0 < lam`. -/
theorem continuous_tricomiModeProfile {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    Continuous (tricomiModeProfile m lam) := by
  refine continuous_piecewise_zero (continuous_const.add (continuous_const.mul continuous_id))
    (fun _ ht ↦ (hasDerivAt_tricomiModeProfile_pos hm hlam ht).continuousAt)
    (fun _ ht ↦ tricomiModeProfile_of_nonpos ht) ?_
  have hK := (tendsto_rpow_mul_besselK_nhdsGT_zero (tricomiModeOrder_pos hm)).comp
    (tendsto_tricomiPhase_nhdsGT_zero hm hlam)
  have hlim : tricomiModeNormConst m * ((2 : ℝ) ^ (tricomiModeOrder m - 1) *
      Real.Gamma (tricomiModeOrder m)) = 1 + tricomiModeInitSlope m lam * 0 := by
    rw [mul_zero, add_zero, tricomiModeNormConst]
    field_simp [(Gamma_pos_of_pos (tricomiModeOrder_pos hm)).ne']; rw [← rpow_add two_pos]; norm_num
  exact (hlim ▸ (hK.const_mul (tricomiModeNormConst m)).congr (fun _ ↦ rfl)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ (ht : 0 < _) ↦ by
      dsimp only [Function.comp_apply]; rw [tricomiModeProfile_of_pos ht]; ring)

private def tricomiModeDerivFun (m lam t : ℝ) : ℝ :=
  if 0 < t then
    -(tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
      lam ^ tricomiPhaseExp m *
      ((tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) ^ (1 - tricomiModeOrder m) *
        Real.besselK (1 - tricomiModeOrder m) (tricomiPhaseExp m * lam * t ^ ((m + 2) / 2))))
  else tricomiModeInitSlope m lam

private lemma continuous_tricomiModeDerivFun {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    Continuous (tricomiModeDerivFun m lam) := by
  set c : ℝ := tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
    lam ^ tricomiPhaseExp m
  refine continuous_piecewise_zero (g := fun _ ↦ tricomiModeInitSlope m lam) continuous_const
    (fun t ht ↦ ((((hasDerivAt_rpow_mul_besselK (1 - tricomiModeOrder m)
        (tricomiPhase_pos hm hlam ht)).comp t
        (hasDerivAt_tricomiPhase (lam := lam) hm ht)).continuousAt.const_mul c).neg).congr
      ((eventually_gt_nhds ht).mono fun _ hu ↦ by simp [tricomiModeDerivFun, hu, c]))
    (fun _ ht ↦ by simp [tricomiModeDerivFun, ht]) ?_
  have hK := (tendsto_rpow_mul_besselK_nhdsGT_zero
    (sub_pos.mpr (tricomiModeOrder_lt_one hm))).comp (tendsto_tricomiPhase_nhdsGT_zero hm hlam)
  have hlim : -(c * ((2 : ℝ) ^ (1 - tricomiModeOrder m - 1) *
      Real.Gamma (1 - tricomiModeOrder m))) = tricomiModeInitSlope m lam := by
    rw [normConst_mul_slopeFactor hm, neg_neg]
  exact (hlim ▸ ((hK.const_mul c).neg).congr (fun _ ↦ rfl)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun _ (ht : 0 < _) ↦ by
      simp [tricomiModeDerivFun, ht, c])

private lemma hasDerivAt_tricomiModeProfile_all {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (t : ℝ) : HasDerivAt (tricomiModeProfile m lam) (tricomiModeDerivFun m lam t) t := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy ↦ ?_)
    (continuous_tricomiModeProfile hm hlam).continuousAt
    (continuous_tricomiModeDerivFun hm hlam).continuousAt t
  rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
  · rw [tricomiModeDerivFun, ite_eq_right_iff.mpr fun h ↦ absurd hy_neg (not_lt.mpr h.le)]
    exact (((hasDerivAt_const y (1 : ℝ)).add
      (by simpa using (hasDerivAt_id y).const_mul (tricomiModeInitSlope m lam))).congr_deriv
      (zero_add _)).congr_of_eventuallyEq
        ((eventually_lt_nhds hy_neg).mono fun _ hu ↦ tricomiModeProfile_of_nonpos hu.le)
  · have hd := hasDerivAt_tricomiModeProfile_pos hm hlam hy_pos
    rw [tricomiModeDerivFun, ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h]
    exact hd.congr_deriv (hd.deriv.symm.trans (deriv_tricomiModeProfile_pos_phase hm hlam hy_pos))

/-- Derivative of `tricomiModeProfile m lam` at `t = 0` equals `tricomiModeInitSlope m lam`. -/
theorem hasDerivAt_tricomiModeProfile_zero {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    HasDerivAt (tricomiModeProfile m lam) (tricomiModeInitSlope m lam) 0 := by
  simpa [tricomiModeDerivFun] using hasDerivAt_tricomiModeProfile_all hm hlam 0

/-- Formula `deriv (tricomiModeProfile m lam) 0 = tricomiModeInitSlope m lam`. -/
theorem deriv_tricomiModeProfile_zero {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    deriv (tricomiModeProfile m lam) 0 = tricomiModeInitSlope m lam :=
  (hasDerivAt_tricomiModeProfile_zero hm hlam).deriv

/-- For `t ≤ 0`, `deriv (tricomiModeProfile m lam) t = tricomiModeInitSlope m lam`. -/
theorem deriv_tricomiModeProfile_of_nonpos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : t ≤ 0) : deriv (tricomiModeProfile m lam) t = tricomiModeInitSlope m lam := by
  rw [(hasDerivAt_tricomiModeProfile_all hm hlam t).deriv]; simp [tricomiModeDerivFun, ht]

/-- Scaling law for the first derivative:
`deriv (tricomiModeProfile m lam) t =`
`lam ^ (2 / (m + 2)) * deriv (tricomiModeProfile m 1) (lam ^ (2 / (m + 2)) * t)`. -/
theorem deriv_tricomiModeProfile_scaling {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (t : ℝ) :
    deriv (tricomiModeProfile m lam) t =
      lam ^ (2 / (m + 2)) * deriv (tricomiModeProfile m 1) (lam ^ (2 / (m + 2)) * t) := by
  have hd1 := hasDerivAt_tricomiModeProfile_all hm zero_lt_one (lam ^ (2 / (m + 2)) * t)
  rw [← hd1.deriv] at hd1
  have hcomp := hd1.comp t (by simpa using (hasDerivAt_id t).const_mul (lam ^ (2 / (m + 2))))
  dsimp only [Function.comp_def] at hcomp
  rw [show tricomiModeProfile m lam = fun u ↦ tricomiModeProfile m 1 (lam ^ (2 / (m + 2)) * u) from
    funext (tricomiModeProfile_scaling hm hlam), hcomp.deriv, mul_comm]

/-- Global `C¹` regularity of `tricomiModeProfile m lam` on `ℝ` for `0 ≤ m` and `0 < lam`. -/
theorem contDiff_one_tricomiModeProfile {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    ContDiff ℝ 1 (tricomiModeProfile m lam) := by
  rw [contDiff_one_iff_deriv, show deriv (tricomiModeProfile m lam) = tricomiModeDerivFun m lam from
    funext fun t ↦ (hasDerivAt_tricomiModeProfile_all hm hlam t).deriv]
  exact ⟨fun t ↦ (hasDerivAt_tricomiModeProfile_all hm hlam t).differentiableAt,
    continuous_tricomiModeDerivFun hm hlam⟩

/-- `C^∞` smoothness of `tricomiModeProfile m lam` on `(0, ∞)` for `0 ≤ m` and `0 < lam`. -/
theorem contDiffOn_tricomiModeProfile_Ioi {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    ContDiffOn ℝ ∞ (tricomiModeProfile m lam) (Ioi 0) := by
  have hphase : ContDiffOn ℝ ∞ (fun t : ℝ ↦ tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)) (Ioi 0) :=
    contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun _ ht ↦ ne_of_gt ht)
  exact ((contDiffOn_const.mul
      (hphase.rpow_const_of_ne fun _ ht ↦ (tricomiPhase_pos hm hlam ht).ne')).mul
    ((contDiffOn_besselK_Ioi (tricomiModeOrder m)).comp hphase
      fun _ ht ↦ tricomiPhase_pos hm hlam ht)).congr fun _ ht ↦ tricomiModeProfile_of_pos ht

/-- Second derivative of `tricomiModeProfile m lam` at `t > 0`:
`y''(t) = lam ^ 2 * t ^ m * y(t)`. -/
theorem hasDerivAt_deriv_tricomiModeProfile_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 < t) :
    HasDerivAt (deriv (tricomiModeProfile m lam))
      (lam ^ 2 * t ^ m * tricomiModeProfile m lam t) t := by
  set z : ℝ := tricomiPhaseExp m * lam * t ^ ((m + 2) / 2)
  set c : ℝ := tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
    lam ^ tricomiPhaseExp m
  refine (((((hasDerivAt_rpow_mul_besselK (1 - tricomiModeOrder m)
    (tricomiPhase_pos hm hlam ht)).comp t
    (hasDerivAt_tricomiPhase (lam := lam) hm ht)).const_mul c).neg).congr_of_eventuallyEq
      ((eventually_gt_nhds ht).mono fun _ hu ↦
        deriv_tricomiModeProfile_pos_phase hm hlam hu)).congr_deriv ?_
  have hfac := phase_rpow_factor hm hlam ht; dsimp only at hfac
  have htm : t ^ (m / 2) * t ^ (m / 2) = t ^ m := by rw [← rpow_add ht]; congr 1; ring
  rw [show 1 - (1 - tricomiModeOrder m) = tricomiModeOrder m by ring, tricomiModeProfile_of_pos ht]
  dsimp only [c]
  linear_combination -(tricomiModeNormConst m * lam * t ^ (m / 2) *
      Real.besselK (tricomiModeOrder m) z) * hfac +
    (lam ^ 2 * tricomiModeNormConst m * z ^ tricomiModeOrder m *
      Real.besselK (tricomiModeOrder m) z) * htm

/-- Generalized Tricomi ODE `y''(t) = lam ^ 2 * t ^ m * y(t)` for `0 ≤ m`, `0 < lam`, `0 < t`. -/
theorem deriv_deriv_tricomiModeProfile_pos {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 < t) :
    deriv (deriv (tricomiModeProfile m lam)) t = lam ^ 2 * t ^ m * tricomiModeProfile m lam t :=
  (hasDerivAt_deriv_tricomiModeProfile_pos hm hlam ht).deriv

/-- One-sided second derivative of `tricomiModeProfile m lam` within `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt_deriv_tricomiModeProfile_Ici {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    HasDerivWithinAt (deriv (tricomiModeProfile m lam))
      (lam ^ 2 * t ^ m * tricomiModeProfile m lam t) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hcont : ContinuousOn (fun u : ℝ ↦ lam ^ 2 * u ^ m * tricomiModeProfile m lam u) (Ici 0) :=
      (continuousOn_const.mul (continuous_rpow_const hm).continuousOn).mul
        (continuous_tricomiModeProfile hm hlam).continuousOn
    exact hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun y hy ↦ (hasDerivAt_deriv_tricomiModeProfile_pos hm hlam hy).differentiableAt
        |>.differentiableWithinAt)
      ((contDiff_one_tricomiModeProfile hm hlam).continuous_deriv
        le_rfl).continuousAt.continuousWithinAt self_mem_nhdsWithin
      (((hcont 0 self_mem_Ici).mono Ioi_subset_Ici_self).congr'
        (eventually_of_mem self_mem_nhdsWithin fun _ (hy : 0 < _) ↦
          (deriv_deriv_tricomiModeProfile_pos hm hlam hy).symm))
  · exact (hasDerivAt_deriv_tricomiModeProfile_pos hm hlam ht_pos).hasDerivWithinAt

private lemma derivWithin_tricomiModeProfile_Ici {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    EqOn (derivWithin (tricomiModeProfile m lam) (Ici 0)) (deriv (tricomiModeProfile m lam))
      (Ici 0) := fun s hs ↦
  (hasDerivAt_tricomiModeProfile_all hm hlam s).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ici 0 s hs) ▸ (hasDerivAt_tricomiModeProfile_all hm hlam s).deriv.symm

/-- Generalized Tricomi ODE on `[0, ∞)` in `iteratedDerivWithin 2` form for `m ≥ 0`, `lam > 0`. -/
theorem iteratedDerivWithin_two_tricomiModeProfile_Ici {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 ≤ t) :
    iteratedDerivWithin 2 (tricomiModeProfile m lam) (Ici 0) t =
      lam ^ 2 * t ^ m * tricomiModeProfile m lam t := by
  have hd := derivWithin_tricomiModeProfile_Ici hm hlam
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd (hd ht)]
  exact (hasDerivWithinAt_deriv_tricomiModeProfile_Ici hm hlam ht).derivWithin
    (uniqueDiffOn_Ici 0 t ht)

/-- Continuity of `iteratedDerivWithin 2 (tricomiModeProfile m lam) (Ici 0)` on `[0, ∞)`. -/
theorem continuousOn_iteratedDerivWithin_two_tricomiModeProfile_Ici {m lam : ℝ} (hm : 0 ≤ m)
    (hlam : 0 < lam) :
    ContinuousOn (iteratedDerivWithin 2 (tricomiModeProfile m lam) (Ici 0)) (Ici 0) :=
  ((continuousOn_const.mul (continuous_rpow_const hm).continuousOn).mul
    (continuous_tricomiModeProfile hm hlam).continuousOn).congr
    fun _ ht ↦ iteratedDerivWithin_two_tricomiModeProfile_Ici hm hlam ht

/-- `C²` regularity of `tricomiModeProfile m lam` on `[0, ∞)` for all `m ≥ 0` and `lam > 0`. -/
theorem contDiffOn_two_tricomiModeProfile_Ici {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    ContDiffOn ℝ 2 (tricomiModeProfile m lam) (Ici 0) := by
  change ContDiffOn ℝ ((2 : ℕ) : ℕ∞) (tricomiModeProfile m lam) (Ici 0)
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Ici 0)]
  have h1 : EqOn (iteratedDerivWithin 1 (tricomiModeProfile m lam) (Ici 0))
      (deriv (tricomiModeProfile m lam)) (Ici 0) := fun s hs ↦ by
    rw [iteratedDerivWithin_one]; exact derivWithin_tricomiModeProfile_Ici hm hlam hs
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · match k, (Nat.cast_le.mp hk : k ≤ 2) with
    | 0, _ =>
      simpa [iteratedDerivWithin_zero] using (continuous_tricomiModeProfile hm hlam).continuousOn
    | 1, _ =>
      exact ((contDiff_one_tricomiModeProfile hm hlam).continuous_deriv
        le_rfl).continuousOn.congr h1
    | 2, _ => exact continuousOn_iteratedDerivWithin_two_tricomiModeProfile_Ici hm hlam
  · match k, (by exact_mod_cast hk : k < 2) with
    | 0, _ =>
      simpa [iteratedDerivWithin_zero] using
        ((contDiff_one_tricomiModeProfile hm hlam).differentiable one_ne_zero).differentiableOn
    | 1, _ =>
      exact (show DifferentiableOn ℝ (deriv (tricomiModeProfile m lam)) (Ici 0) from fun s hs ↦
        (hasDerivWithinAt_deriv_tricomiModeProfile_Ici hm hlam hs).differentiableWithinAt).congr h1

/-- When `0 < m`, `deriv (tricomiModeProfile m lam)` has two-sided derivative `0` at `0`. -/
theorem hasDerivAt_deriv_tricomiModeProfile_zero {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    HasDerivAt (deriv (tricomiModeProfile m lam)) 0 0 := by
  have hright : HasDerivWithinAt (deriv (tricomiModeProfile m lam)) 0 (Ici 0) 0 := by
    simpa [zero_rpow hm.ne'] using hasDerivWithinAt_deriv_tricomiModeProfile_Ici hm.le hlam le_rfl
  have hleft : HasDerivWithinAt (deriv (tricomiModeProfile m lam)) 0 (Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (tricomiModeInitSlope m lam)).congr
      (fun _ hs ↦ deriv_tricomiModeProfile_of_nonpos hm.le hlam hs)
      (deriv_tricomiModeProfile_zero hm.le hlam)
  simpa using hleft.union hright

/-- When `0 < m`, `deriv (deriv (tricomiModeProfile m lam))` is continuous on `[0, ∞)`. -/
theorem continuousOn_deriv_deriv_tricomiModeProfile_Ici {m lam : ℝ} (hm : 0 < m)
    (hlam : 0 < lam) : ContinuousOn (deriv (deriv (tricomiModeProfile m lam))) (Ici 0) := by
  have hc : Continuous (fun t : ℝ ↦ lam ^ 2 * t ^ m * tricomiModeProfile m lam t) :=
    (continuous_const.mul (continuous_rpow_const hm.le)).mul
      (continuous_tricomiModeProfile hm.le hlam)
  refine hc.continuousOn.congr fun t ht ↦ ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [(hasDerivAt_deriv_tricomiModeProfile_zero hm hlam).deriv, zero_rpow hm.ne']
  · exact deriv_deriv_tricomiModeProfile_pos hm.le hlam ht_pos

/-- When `0 < m`, `tricomiModeProfile m lam` is globally `C²` on `ℝ`. -/
theorem contDiff_two_tricomiModeProfile {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam) :
    ContDiff ℝ 2 (tricomiModeProfile m lam) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  have hneg : ∀ u < 0, HasDerivAt (deriv (tricomiModeProfile m lam)) 0 u := fun u hu ↦
    (hasDerivAt_const u _).congr_of_eventuallyEq
      ((eventually_lt_nhds hu).mono fun _ hv ↦ deriv_tricomiModeProfile_of_nonpos hm.le hlam hv.le)
  have hci := continuousOn_deriv_deriv_tricomiModeProfile_Ici hm hlam
  have h0 := (hasDerivAt_deriv_tricomiModeProfile_zero hm hlam).deriv
  refine ⟨fun t ↦ (hasDerivAt_tricomiModeProfile_all hm.le hlam t).differentiableAt,
    fun h1 ↦ absurd h1 (by simp), contDiff_one_iff_deriv.mpr ⟨fun t ↦ ?_,
      continuous_piecewise_zero (g := fun _ ↦ (0 : ℝ)) continuous_const
        (fun t ht ↦ (hci t ht.le).continuousAt (Ici_mem_nhds ht))
        (fun t ht ↦ by rcases eq_or_lt_of_le ht with rfl | hn; exacts [h0, (hneg t hn).deriv])
        (by have hr := (hci 0 self_mem_Ici).mono Ioi_subset_Ici_self
            rwa [ContinuousWithinAt, h0] at hr)⟩⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hneg t ht).differentiableAt
  · exact (hasDerivAt_deriv_tricomiModeProfile_zero hm hlam).differentiableAt
  · exact (hasDerivAt_deriv_tricomiModeProfile_pos hm.le hlam ht).differentiableAt

/-! ### Monotonicity, sign, and decay at infinity -/

/-- Strict negativity of `deriv (tricomiModeProfile m lam) t` for all `t ∈ ℝ`. -/
theorem deriv_tricomiModeProfile_neg {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (t : ℝ) :
    deriv (tricomiModeProfile m lam) t < 0 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [deriv_tricomiModeProfile_of_nonpos hm hlam ht]; exact tricomiModeInitSlope_neg hm hlam
  · rw [deriv_tricomiModeProfile_pos hm hlam ht, neg_lt_zero]
    have h1 := tricomiModeNormConst_pos hm; have h2 := tricomiPhase_pos hm hlam ht
    have h3 := besselK_pos (1 - tricomiModeOrder m) h2; positivity

/-- Global strict antitonicity of `tricomiModeProfile m lam` on `ℝ`. -/
theorem tricomiModeProfile_strictAnti {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    StrictAnti (tricomiModeProfile m lam) :=
  strictAnti_of_deriv_neg (deriv_tricomiModeProfile_neg hm hlam)

/-- Strict antitonicity of `tricomiModeProfile m lam` on `[0, ∞)`. -/
theorem tricomiModeProfile_strictAntiOn {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    StrictAntiOn (tricomiModeProfile m lam) (Ici 0) :=
  (tricomiModeProfile_strictAnti hm hlam).strictAntiOn (Ici 0)

/-- Upper bound `tricomiModeProfile m lam t ≤ 1` for `0 ≤ t`. -/
theorem tricomiModeProfile_le_one {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (ht : 0 ≤ t) :
    tricomiModeProfile m lam t ≤ 1 := by
  simpa [tricomiModeProfile_zero] using (tricomiModeProfile_strictAnti hm hlam).antitone ht

/-- Strict monotonicity of `deriv (tricomiModeProfile m lam)` on `[0, ∞)` (strict convexity). -/
theorem deriv_tricomiModeProfile_strictMonoOn {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    StrictMonoOn (deriv (tricomiModeProfile m lam)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    ((contDiff_one_tricomiModeProfile hm hlam).continuous_deriv le_rfl).continuousOn fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [deriv_deriv_tricomiModeProfile_pos hm hlam ht]
  exact mul_pos (mul_pos (sq_pos_of_pos hlam) (rpow_pos_of_pos ht _))
    (tricomiModeProfile_pos hm hlam ht.le)

/-- Uniform global derivative bound `|y'_{lam, m}(t)| ≤ -tricomiModeInitSlope m lam`. -/
theorem abs_deriv_tricomiModeProfile_le {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) (t : ℝ) :
    |deriv (tricomiModeProfile m lam) t| ≤ -tricomiModeInitSlope m lam := by
  rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t), neg_le_neg_iff]
  rcases le_or_gt t 0 with ht | ht
  · rw [deriv_tricomiModeProfile_of_nonpos hm hlam ht]
  · rw [← deriv_tricomiModeProfile_zero hm hlam]
    exact ((deriv_tricomiModeProfile_strictMonoOn hm hlam) self_mem_Ici ht.le ht).le

private lemma rpow_mul_besselK_high_bounds (μ : ℝ) {z : ℝ} (hz : 1 ≤ z) :
    Real.exp (-1) * z ^ (μ - 1 / 2) * Real.exp (-z) ≤ z ^ μ * Real.besselK μ z ∧
      z ^ μ * Real.besselK μ z ≤
        √(2 * Real.pi) * Real.exp (μ ^ 2 / 2) * z ^ (μ - 1 / 2) * Real.exp (-z) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hpow : z ^ μ / √z = z ^ (μ - 1 / 2) := by rw [sqrt_eq_rpow, ← rpow_sub hz0]
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (exp_neg_add_one_div_sqrt_le_besselK μ hz)
      (rpow_nonneg hz0.le μ)
    rw [show -(z + 1) = -1 + -z by ring, exp_add] at h; exact h.trans_eq' (by rw [← hpow]; ring)
  · have hexp : Real.exp (-z + μ ^ 2 / (2 * z)) ≤ Real.exp (μ ^ 2 / 2) * Real.exp (-z) := by
      rw [← exp_add]; refine exp_le_exp.mpr ?_
      linarith [div_le_div_of_nonneg_left (sq_nonneg μ) two_pos (by linarith : (2 : ℝ) ≤ 2 * z)]
    have h := (mul_le_mul_of_nonneg_left (besselK_le_sqrt_two_mul_pi_div_mul_exp μ hz0)
      (rpow_nonneg hz0.le μ)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp
        (sqrt_nonneg _)) (rpow_nonneg hz0.le μ))
    rw [sqrt_div (by positivity)] at h; exact h.trans_eq (by rw [← hpow]; ring)

private lemma tendsto_rpow_mul_besselK_atTop (μ : ℝ) :
    Tendsto (fun z : ℝ ↦ z ^ μ * Real.besselK μ z) atTop (𝓝 0) := by
  set C : ℝ := √(2 * Real.pi) * Real.exp (μ ^ 2 / 2)
  have htop : Tendsto (fun z : ℝ ↦ C * (z ^ (μ - 1 / 2) * Real.exp (-z))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ - 1 / 2) 1 zero_lt_one).const_mul C
    rw [mul_zero] at h; simpa only [neg_one_mul] using h
  exact squeeze_zero'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦
      mul_nonneg (rpow_nonneg hz.le _) (besselK_pos μ hz).le)
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hz ↦
      (rpow_mul_besselK_high_bounds μ hz).2.trans_eq (by dsimp only [C]; ring)) htop

/-- Decay at infinity: `tricomiModeProfile m lam t → 0` as `t → ∞`. -/
theorem tendsto_tricomiModeProfile_atTop {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    Tendsto (tricomiModeProfile m lam) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_besselK_atTop (tricomiModeOrder m)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < (m + 2) / 2 by linarith)).const_mul_atTop
      (mul_pos (tricomiPhaseExp_pos hm) hlam))).const_mul (tricomiModeNormConst m)
  rw [mul_zero] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by
    dsimp only [Function.comp_apply]; rw [tricomiModeProfile_of_pos ht]; ring)

/-- Derivative decay at infinity: `deriv (tricomiModeProfile m lam) t → 0` as `t → ∞`. -/
theorem tendsto_deriv_tricomiModeProfile_atTop {m lam : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam) :
    Tendsto (deriv (tricomiModeProfile m lam)) atTop (𝓝 0) := by
  set c : ℝ := tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1) *
    lam ^ tricomiPhaseExp m
  have h := (((tendsto_rpow_mul_besselK_atTop (1 - tricomiModeOrder m)).comp
    ((tendsto_rpow_atTop (show (0 : ℝ) < (m + 2) / 2 by linarith)).const_mul_atTop
      (mul_pos (tricomiPhaseExp_pos hm) hlam))).const_mul c).neg
  rw [mul_zero, neg_zero] at h
  exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
    (deriv_tricomiModeProfile_pos_phase hm hlam ht).symm)

/-! ### Global two-sided and high-phase asymptotic bounds -/

private lemma rpow_doubling_bounds (σ : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hba : b ≤ 2 * a) :
    (2 : ℝ) ^ (-|σ|) * b ^ σ ≤ a ^ σ ∧ a ^ σ ≤ (2 : ℝ) ^ |σ| * b ^ σ := by
  have hb : 0 < b := ha.trans_le hab
  have h2c : (2 : ℝ) ^ (-σ) * (2 : ℝ) ^ σ = 1 := by
    rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
  have h2g : (2 : ℝ) ^ (-|σ|) ≤ 1 := by
    simpa [one_rpow] using rpow_le_rpow_of_exponent_le one_le_two (neg_nonpos.mpr (abs_nonneg σ))
  have h2l : 1 ≤ (2 : ℝ) ^ |σ| := by
    simpa [one_rpow] using rpow_le_rpow_of_exponent_le one_le_two (abs_nonneg σ)
  rcases le_total 0 σ with h | h
  · have hr := rpow_le_rpow hb.le hba h; rw [mul_rpow zero_le_two ha.le] at hr
    refine ⟨?_, (rpow_le_rpow ha.le hab h).trans (le_mul_of_one_le_left (rpow_nonneg hb.le _) h2l)⟩
    rw [abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-σ))).trans_eq
      (by linear_combination a ^ σ * h2c)
  · have hr := rpow_le_rpow_of_nonpos hb hba h; rw [mul_rpow zero_le_two ha.le] at hr
    refine ⟨(mul_le_of_le_one_left (rpow_nonneg hb.le _) h2g).trans
      (rpow_le_rpow_of_nonpos ha hab h), ?_⟩
    rw [abs_of_nonpos h]
    exact (mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-σ))).trans_eq'
      (by linear_combination a ^ σ * h2c)

private lemma scale_le_threshold_of_phase_lt_one {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (ht : 0 ≤ t) (hz : (2 / (m + 2)) * lam * t ^ ((m + 2) / 2) < 1) :
    lam ^ (2 / (m + 2)) * t ≤ ((m + 2) / 2) ^ (2 / (m + 2)) := by
  have hm2 : 0 < m + 2 := by linarith
  have hps := phase_scaling hm hlam ht; rw [tricomiPhaseExp_def, mul_one] at hps
  have hle : (lam ^ (2 / (m + 2)) * t) ^ ((m + 2) / 2) ≤ (m + 2) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by rw [hps]; linarith :
        (2 / (m + 2)) * (lam ^ (2 / (m + 2)) * t) ^ ((m + 2) / 2) ≤ 1)
      (by linarith : (0 : ℝ) ≤ (m + 2) / 2)
    rwa [← mul_assoc, show (m + 2) / 2 * (2 / (m + 2)) = 1 by field_simp [hm2.ne'],
      one_mul, mul_one] at h1
  have hr := rpow_le_rpow (rpow_nonneg (mul_nonneg (rpow_nonneg hlam.le _) ht) _) hle
    (show (0 : ℝ) ≤ 2 / (m + 2) by positivity)
  rwa [← rpow_mul (mul_nonneg (rpow_nonneg hlam.le _) ht),
    show (m + 2) / 2 * (2 / (m + 2)) = 1 by field_simp [hm2.ne'], rpow_one] at hr

private lemma pos_of_phase_ge_one {m lam t z : ℝ} (ht : 0 ≤ t)
    (hzdef : z = (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) (hz1 : 1 ≤ z) (hm : 0 ≤ m) : 0 < t := by
  rcases eq_or_lt_of_le ht with rfl | h
  · exfalso; rw [zero_rpow (by linarith : (m + 2) / 2 ≠ 0), mul_zero] at hzdef; linarith
  · exact h

private lemma tricomi_global_sandwich {μ σ A B d s z val : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hd : 0 < d) (hz0 : 0 ≤ z) (hσ : μ - 1 / 2 = σ)
    (hhi : 1 ≤ z → val = A * B * (z ^ μ * Real.besselK μ z))
    (hlo : z < 1 → B * d ≤ val ∧ val ≤ B * s) :
    min (A * Real.exp (-1) * (2 : ℝ) ^ (-|σ|)) (d * (2 : ℝ) ^ (-|σ|)) *
        B * (1 + z) ^ σ * Real.exp (-z) ≤ val ∧
      val ≤ max (A * √(2 * Real.pi) * Real.exp (μ ^ 2 / 2) * (2 : ℝ) ^ |σ|)
          (s * Real.exp 1 * (2 : ℝ) ^ |σ|) * B * (1 + z) ^ σ * Real.exp (-z) := by
  have h1z : 0 < 1 + z := by linarith
  have hw : 0 ≤ B * (1 + z) ^ σ * Real.exp (-z) := by positivity
  rcases le_or_gt 1 z with hz1 | hz1
  · have hKb := rpow_mul_besselK_high_bounds μ hz1; rw [hσ] at hKb
    obtain ⟨hlo_z, hhi_z⟩ := rpow_doubling_bounds σ (zero_lt_one.trans_le hz1) (by linarith)
      (by linarith : 1 + z ≤ 2 * z)
    rw [hhi hz1]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo_z
      (show 0 ≤ A * B * Real.exp (-1) by positivity)) (exp_pos (-z)).le
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_z
      (show 0 ≤ A * B * √(2 * Real.pi) * Real.exp (μ ^ 2 / 2) by positivity)) (exp_pos (-z)).le
    have h3 := mul_le_mul_of_nonneg_right
      (min_le_left (A * Real.exp (-1) * (2 : ℝ) ^ (-|σ|)) (d * (2 : ℝ) ^ (-|σ|))) hw
    have h4 := mul_le_mul_of_nonneg_right
      (le_max_left (A * √(2 * Real.pi) * Real.exp (μ ^ 2 / 2) * (2 : ℝ) ^ |σ|)
        (s * Real.exp 1 * (2 : ℝ) ^ |σ|)) hw
    exact ⟨by linarith [mul_le_mul_of_nonneg_left hKb.1 (show 0 ≤ A * B by positivity)],
      by linarith [mul_le_mul_of_nonneg_left hKb.2 (show 0 ≤ A * B by positivity)]⟩
  · obtain ⟨hvlo, hvhi⟩ := hlo hz1
    obtain ⟨h1z_le, h1z_ge⟩ := rpow_doubling_bounds σ zero_lt_one (by linarith : (1 : ℝ) ≤ 1 + z)
      (by linarith : 1 + z ≤ 2 * 1)
    rw [one_rpow] at h1z_le h1z_ge
    have hexp_le : Real.exp (-z) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-z) := by rw [← exp_add, one_le_exp_iff]; linarith
    have hs : 0 ≤ s := nonneg_of_mul_nonneg_right ((mul_pos hB hd).le.trans (hvlo.trans hvhi)) hB
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h1z_le (by positivity : 0 ≤ B * d)) hexp_le
      (exp_pos (-z)).le (by positivity)
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1z_ge (by positivity : 0 ≤ B * s)) hexp_ge
      zero_le_one (by positivity)
    have h3 := mul_le_mul_of_nonneg_right
      (min_le_right (A * Real.exp (-1) * (2 : ℝ) ^ (-|σ|)) (d * (2 : ℝ) ^ (-|σ|))) hw
    have h4 := mul_le_mul_of_nonneg_right
      (le_max_right (A * √(2 * Real.pi) * Real.exp (μ ^ 2 / 2) * (2 : ℝ) ^ |σ|)
        (s * Real.exp 1 * (2 : ℝ) ^ |σ|)) hw
    exact ⟨by linarith, by linarith⟩

/-- Global two-sided asymptotic comparability for `tricomiModeProfile m lam` across all
`lam > 0` and `t ≥ 0`. -/
theorem exists_tricomiModeProfile_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃lam t : ℝ⦄, 0 < lam → 0 ≤ t →
      c₁ * (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (-m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) ≤
        tricomiModeProfile m lam t ∧
      tricomiModeProfile m lam t ≤
        c₂ * (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (-m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) := by
  have hexp : tricomiModeOrder m - 1 / 2 = -m / (2 * (m + 2)) := by
    rw [tricomiModeOrder_def]; field_simp [(by linarith : m + 2 ≠ 0)]; ring
  set σ : ℝ := -m / (2 * (m + 2)); set t₁ : ℝ := ((m + 2) / 2) ^ (2 / (m + 2))
  have hd : 0 < tricomiModeProfile m 1 t₁ :=
    tricomiModeProfile_pos hm zero_lt_one (rpow_pos_of_pos (by positivity) _).le
  have hA : 0 < tricomiModeNormConst m := tricomiModeNormConst_pos hm
  refine ⟨min (tricomiModeNormConst m * Real.exp (-1) * (2 : ℝ) ^ (-|σ|))
      (tricomiModeProfile m 1 t₁ * (2 : ℝ) ^ (-|σ|)), by positivity,
    max (tricomiModeNormConst m * √(2 * Real.pi) *
        Real.exp (tricomiModeOrder m ^ 2 / 2) * (2 : ℝ) ^ |σ|)
      (1 * Real.exp 1 * (2 : ℝ) ^ |σ|), by positivity, fun lam t hlam ht ↦ ?_⟩
  simpa [mul_one] using tricomi_global_sandwich (B := 1) (s := 1) hA zero_lt_one hd
    (mul_nonneg (mul_nonneg (by positivity) hlam.le) (rpow_nonneg ht _)) hexp
    (fun hz1 ↦ by rw [tricomiModeProfile_of_pos (pos_of_phase_ge_one ht rfl hz1 hm),
      tricomiPhaseExp_def, mul_one, mul_assoc])
    (fun hz1 ↦ ⟨by
        rw [one_mul, tricomiModeProfile_scaling hm hlam t]
        exact (tricomiModeProfile_strictAnti hm zero_lt_one).antitone
          (scale_le_threshold_of_phase_lt_one hm hlam ht hz1),
      by rw [one_mul]; exact tricomiModeProfile_le_one hm hlam ht⟩)

/-- Global two-sided derivative comparability for `tricomiModeProfile m lam` across all
`lam > 0` and `t ≥ 0`. -/
theorem exists_deriv_tricomiModeProfile_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ⦃lam t : ℝ⦄, 0 < lam → 0 ≤ t →
      c₁ * lam ^ (2 / (m + 2)) *
          (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) ≤
        |deriv (tricomiModeProfile m lam) t| ∧
      |deriv (tricomiModeProfile m lam) t| ≤
        c₂ * lam ^ (2 / (m + 2)) *
          (1 + (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)) ^ (m / (2 * (m + 2))) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) := by
  have hexp : 1 - tricomiModeOrder m - 1 / 2 = m / (2 * (m + 2)) := by
    rw [tricomiModeOrder_def]; field_simp [(by linarith : m + 2 ≠ 0)]; ring
  set σ : ℝ := m / (2 * (m + 2)); set t₁ : ℝ := ((m + 2) / 2) ^ (2 / (m + 2))
  set d₁ : ℝ := -deriv (tricomiModeProfile m 1) t₁; set s₁ : ℝ := -tricomiModeInitSlope m 1
  set A : ℝ := tricomiModeNormConst m * tricomiPhaseExp m ^ (2 * tricomiModeOrder m - 1)
  have hd₁ : 0 < d₁ := neg_pos.mpr (deriv_tricomiModeProfile_neg hm zero_lt_one t₁)
  have hs₁ : 0 < s₁ := neg_pos.mpr (tricomiModeInitSlope_neg hm zero_lt_one)
  have hA : 0 < A :=
    mul_pos (tricomiModeNormConst_pos hm) (rpow_pos_of_pos (tricomiPhaseExp_pos hm) _)
  refine ⟨min (A * Real.exp (-1) * (2 : ℝ) ^ (-|σ|)) (d₁ * (2 : ℝ) ^ (-|σ|)), by positivity,
    max (A * √(2 * Real.pi) * Real.exp ((1 - tricomiModeOrder m) ^ 2 / 2) * (2 : ℝ) ^ |σ|)
      (s₁ * Real.exp 1 * (2 : ℝ) ^ |σ|), by positivity, fun lam t hlam ht ↦ ?_⟩
  have hlpow : 0 < lam ^ (2 / (m + 2)) := rpow_pos_of_pos hlam _
  exact tricomi_global_sandwich (s := s₁) hA hlpow hd₁
    (mul_nonneg (mul_nonneg (by positivity) hlam.le) (rpow_nonneg ht _)) hexp
    (fun hz1 ↦ by rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t),
      deriv_tricomiModeProfile_pos_phase hm hlam (pos_of_phase_ge_one ht rfl hz1 hm),
      neg_neg, tricomiPhaseExp_def]; rfl)
    (fun hz1 ↦ by
      rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t),
        deriv_tricomiModeProfile_scaling hm hlam t, ← mul_neg]
      refine ⟨mul_le_mul_of_nonneg_left (neg_le_neg_iff.mpr
          ((deriv_tricomiModeProfile_strictMonoOn hm zero_lt_one).monotoneOn
            (mul_nonneg hlpow.le ht) (rpow_pos_of_pos (by positivity) _).le
            (scale_le_threshold_of_phase_lt_one hm hlam ht hz1))) hlpow.le,
        mul_le_mul_of_nonneg_left (by
          have h := abs_deriv_tricomiModeProfile_le hm zero_lt_one (lam ^ (2 / (m + 2)) * t)
          rwa [abs_of_neg (deriv_tricomiModeProfile_neg hm zero_lt_one _)] at h) hlpow.le⟩)

private lemma highPhase_z_ge {m lam t : ℝ} (hm : 0 ≤ m) (hlam : 0 < lam)
    (hscale : 1 ≤ lam ^ (2 / (m + 2)) * t) :
    let κ : ℝ := 2 / (m + 2)
    0 < t ∧ κ ≤ κ * lam * t ^ ((m + 2) / 2) ∧
      κ * lam * t ^ ((m + 2) / 2) = κ * (lam ^ (2 / (m + 2)) * t) ^ ((m + 2) / 2) := by
  have ht := pos_of_mul_pos_right (zero_lt_one.trans_le hscale) (rpow_pos_of_pos hlam _).le
  have hps := phase_scaling hm hlam ht.le; rw [tricomiPhaseExp_def, mul_one] at hps
  exact ⟨ht, hps ▸ le_mul_of_one_le_right (by positivity) (one_le_rpow hscale (by positivity)),
    hps.symm⟩

/-- High-phase two-sided bounds for `tricomiModeProfile m lam` when `1 ≤ lam ^ (2 / (m + 2)) * t`.
-/
theorem exists_tricomiModeProfile_highPhase_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 1, ∀ ⦃lam t : ℝ⦄, 0 < lam → 1 ≤ lam ^ (2 / (m + 2)) * t →
      C⁻¹ * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) ≤
        tricomiModeProfile m lam t ∧
      tricomiModeProfile m lam t ≤
        C * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hglob⟩ := exists_tricomiModeProfile_bounds hm
  set α : ℝ := m / (2 * (m + 2)); set κ : ℝ := 2 / (m + 2)
  have hα : 0 ≤ α := by positivity
  have hκ : 0 < κ := by positivity
  set C : ℝ := max 2 (max (c₁⁻¹ * ((1 + κ⁻¹) * κ) ^ α) (c₂ * κ ^ (-α)))
  refine ⟨C, lt_of_lt_of_le one_lt_two (le_max_left _ _), fun lam t hlam hscale ↦ ?_⟩
  obtain ⟨ht_pos, hκ_le_z, hz_eq⟩ := highPhase_z_ge hm hlam hscale
  set z : ℝ := κ * lam * t ^ ((m + 2) / 2); have hz_pos : 0 < z := hκ.trans_le hκ_le_z
  have hz_rpow : z ^ (-α) = κ ^ (-α) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) := by
    rw [hz_eq, mul_rpow hκ.le (rpow_nonneg (zero_lt_one.trans_le hscale).le _),
      ← rpow_mul (zero_lt_one.trans_le hscale).le]
    congr 2; dsimp only [α]; field_simp [(by linarith : m + 2 ≠ 0)]; ring
  have h1z_ge : ((1 + κ⁻¹) * κ) ^ (-α) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) ≤ (1 + z) ^ (-α) := by
    have h1 := rpow_le_rpow_of_nonpos (by linarith)
      (by linarith [(one_le_div hκ).mpr hκ_le_z, inv_mul_eq_div κ z] : 1 + z ≤ (1 + κ⁻¹) * z)
      (neg_nonpos.mpr hα)
    rwa [mul_rpow (by positivity) hz_pos.le, hz_rpow, ← mul_assoc,
      ← mul_rpow (by positivity) hκ.le] at h1
  have h1z_le : (1 + z) ^ (-α) ≤ κ ^ (-α) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) :=
    hz_rpow ▸ rpow_le_rpow_of_nonpos hz_pos (by linarith) (neg_nonpos.mpr hα)
  have hb := hglob hlam ht_pos.le; rw [show -m / (2 * (m + 2)) = -α by dsimp only [α]; ring] at hb
  have hCinv : C⁻¹ ≤ c₁ * ((1 + κ⁻¹) * κ) ^ (-α) :=
    (inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right _ _))).trans_eq
      (by rw [mul_inv, inv_inv, ← rpow_neg (by positivity)])
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCinv
    (rpow_nonneg (zero_lt_one.trans_le hscale).le (-m / 4))) (exp_pos (-z)).le
  have h2 : c₁ * (((1 + κ⁻¹) * κ) ^ (-α) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4)) * Real.exp (-z) ≤
      c₁ * (1 + z) ^ (-α) * Real.exp (-z) := by gcongr
  have h3 : c₂ * (1 + z) ^ (-α) * Real.exp (-z) ≤
      c₂ * (κ ^ (-α) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4)) * Real.exp (-z) := by gcongr
  have h4 : c₂ * κ ^ (-α) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h5 : (c₂ * κ ^ (-α)) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) * Real.exp (-z) ≤
      C * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) * Real.exp (-z) := by gcongr
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- High-phase derivative-to-value ratio bounds when `1 ≤ lam ^ (2 / (m + 2)) * t`. -/
theorem exists_abs_deriv_tricomiModeProfile_ratio_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 1, ∀ ⦃lam t : ℝ⦄, 0 < lam → 1 ≤ lam ^ (2 / (m + 2)) * t →
      C⁻¹ * lam * t ^ (m / 2) * tricomiModeProfile m lam t ≤
        |deriv (tricomiModeProfile m lam) t| ∧
      |deriv (tricomiModeProfile m lam) t| ≤
        C * lam * t ^ (m / 2) * tricomiModeProfile m lam t := by
  set ν : ℝ := tricomiModeOrder m; set κ : ℝ := 2 / (m + 2)
  have hν_pos : 0 < ν := tricomiModeOrder_pos hm; have hκ : 0 < κ := by positivity
  set C_hi : ℝ := Real.exp 1 * √(2 * Real.pi) * Real.exp ((1 - ν) ^ 2 / 2)
  set C : ℝ := max 2 (max C_hi (Real.besselK (1 - ν) κ / Real.besselK ν 1))
  have hC1 : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨C, hC1, fun lam t hlam hscale ↦ ?_⟩
  obtain ⟨ht_pos, hκ_le_z, _⟩ := highPhase_z_ge hm hlam hscale
  set z : ℝ := κ * lam * t ^ ((m + 2) / 2); have hz_pos : 0 < z := hκ.trans_le hκ_le_z
  have hK_pos : 0 < Real.besselK ν z := besselK_pos ν hz_pos
  have hratio : |deriv (tricomiModeProfile m lam) t| =
      lam * t ^ (m / 2) * tricomiModeProfile m lam t *
        (Real.besselK (1 - ν) z / Real.besselK ν z) := by
    rw [abs_of_neg (deriv_tricomiModeProfile_neg hm hlam t),
      deriv_tricomiModeProfile_pos hm hlam ht_pos, neg_neg, tricomiModeProfile_of_pos ht_pos,
      tricomiPhaseExp_def]
    change tricomiModeNormConst m * lam * t ^ (m / 2) * z ^ ν * Real.besselK (1 - ν) z =
      lam * t ^ (m / 2) * (tricomiModeNormConst m * z ^ ν * Real.besselK ν z) *
        (Real.besselK (1 - ν) z / Real.besselK ν z)
    field_simp [hK_pos.ne']
  have hK_ge : 1 ≤ Real.besselK (1 - ν) z / Real.besselK ν z :=
    (one_le_div hK_pos).mpr (besselK_mono_left hz_pos hν_pos.le
      (by linarith [tricomiModeOrder_le_half hm]))
  have hK_le : Real.besselK (1 - ν) z / Real.besselK ν z ≤ C := by
    rcases le_or_gt 1 z with hz1 | hz1
    · refine ((div_le_iff₀ hK_pos).mpr ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
      have h1 : Real.besselK (1 - ν) z ≤ C_hi * (Real.exp (-(z + 1)) / √z) := by
        refine (besselK_le_sqrt_two_mul_pi_div_mul_exp (1 - ν) hz_pos).trans ?_
        rw [sqrt_div (by positivity) z, show C_hi * (Real.exp (-(z + 1)) / √z) =
            √(2 * Real.pi) / √z * Real.exp (-z + (1 - ν) ^ 2 / 2) by
          dsimp only [C_hi]
          have he : Real.exp 1 * Real.exp ((1 - ν) ^ 2 / 2) * Real.exp (-(z + 1)) =
              Real.exp (-z + (1 - ν) ^ 2 / 2) := by rw [← exp_add, ← exp_add]; congr 1; ring
          linear_combination (√(2 * Real.pi) / √z) * he]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
        linarith [div_le_div_of_nonneg_left (sq_nonneg (1 - ν)) two_pos
          (by linarith : (2 : ℝ) ≤ 2 * z)]
      exact h1.trans (mul_le_mul_of_nonneg_left (exp_neg_add_one_div_sqrt_le_besselK ν hz1)
        (by positivity))
    · exact (div_le_div₀ (besselK_pos _ hκ).le (besselK_anti_right (1 - ν) hκ hκ_le_z)
        (besselK_pos ν zero_lt_one) (besselK_anti_right ν hz_pos hz1.le)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  have hbase : 0 ≤ lam * t ^ (m / 2) * tricomiModeProfile m lam t :=
    mul_nonneg (mul_nonneg hlam.le (rpow_nonneg ht_pos.le _))
      (tricomiModeProfile_pos hm hlam ht_pos.le).le
  rw [hratio]
  exact ⟨by nlinarith [inv_le_one_of_one_le₀ hC1.le],
    (mul_le_mul_of_nonneg_left hK_le hbase).trans_eq (by ring)⟩

/-- High-phase two-sided exponential bounds for `|deriv (tricomiModeProfile m lam) t|` when
`1 ≤ lam ^ (2 / (m + 2)) * t`. -/
theorem exists_abs_deriv_tricomiModeProfile_highPhase_bounds {m : ℝ} (hm : 0 ≤ m) :
    ∃ C > 1, ∀ ⦃lam t : ℝ⦄, 0 < lam → 1 ≤ lam ^ (2 / (m + 2)) * t →
      C⁻¹ * lam ^ (1 / 2 + 1 / (m + 2)) * t ^ (m / 4) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) ≤
        |deriv (tricomiModeProfile m lam) t| ∧
      |deriv (tricomiModeProfile m lam) t| ≤
        C * lam ^ (1 / 2 + 1 / (m + 2)) * t ^ (m / 4) *
          Real.exp (-((2 / (m + 2)) * lam * t ^ ((m + 2) / 2))) := by
  obtain ⟨C₁, hC₁, hy⟩ := exists_tricomiModeProfile_highPhase_bounds hm
  obtain ⟨C₂, hC₂, hrat⟩ := exists_abs_deriv_tricomiModeProfile_ratio_bounds hm
  refine ⟨C₁ * C₂, one_lt_mul hC₁.le hC₂, fun lam t hlam hscale ↦ ?_⟩
  have hlpow : 0 < lam ^ (2 / (m + 2)) := rpow_pos_of_pos hlam _
  have ht_pos := pos_of_mul_pos_right (zero_lt_one.trans_le hscale) hlpow.le
  have hhy := hy hlam hscale; have hhr := hrat hlam hscale
  have hpow_id : lam * t ^ (m / 2) * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) =
      lam ^ (1 / 2 + 1 / (m + 2)) * t ^ (m / 4) := by
    rw [mul_rpow hlpow.le ht_pos.le, ← rpow_mul hlam.le,
      show lam * t ^ (m / 2) * (lam ^ (2 / (m + 2) * (-m / 4)) * t ^ (-m / 4)) =
        (lam * lam ^ (2 / (m + 2) * (-m / 4))) * (t ^ (m / 2) * t ^ (-m / 4)) by ring,
      show lam * lam ^ (2 / (m + 2) * (-m / 4)) = lam ^ (1 / 2 + 1 / (m + 2)) by
        nth_rw 1 [← rpow_one lam]; rw [← rpow_add hlam]; congr 1
        field_simp [(by linarith : m + 2 ≠ 0)]; ring,
      show t ^ (m / 2) * t ^ (-m / 4) = t ^ (m / 4) by rw [← rpow_add ht_pos]; congr 1; ring]
  set z : ℝ := (2 / (m + 2)) * lam * t ^ ((m + 2) / 2)
  have hC₁0 : 0 < C₁ := zero_lt_one.trans hC₁; have hC₂0 : 0 < C₂ := zero_lt_one.trans hC₂
  have h1 : C₂⁻¹ * lam * t ^ (m / 2) *
      (C₁⁻¹ * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) * Real.exp (-z)) ≤
      C₂⁻¹ * lam * t ^ (m / 2) * tricomiModeProfile m lam t := by gcongr; exact hhy.1
  have h2 : C₂ * lam * t ^ (m / 2) * tricomiModeProfile m lam t ≤
      C₂ * lam * t ^ (m / 2) * (C₁ * (lam ^ (2 / (m + 2)) * t) ^ (-m / 4) * Real.exp (-z)) := by
    gcongr; exact hhy.2
  exact ⟨(by rw [mul_inv]; linear_combination (C₁⁻¹ * C₂⁻¹ * Real.exp (-z)) * hpow_id.symm :
      (C₁ * C₂)⁻¹ * lam ^ (1 / 2 + 1 / (m + 2)) * t ^ (m / 4) * Real.exp (-z) = _).le.trans
      (h1.trans hhr.1),
    (hhr.2.trans h2).trans (by linear_combination (C₁ * C₂ * Real.exp (-z)) * hpow_id :
      _ = C₁ * C₂ * lam ^ (1 / 2 + 1 / (m + 2)) * t ^ (m / 4) * Real.exp (-z)).le⟩

end TauCeti

end

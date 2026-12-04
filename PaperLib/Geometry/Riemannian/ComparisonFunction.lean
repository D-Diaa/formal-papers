/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Curvature.Cotangent

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Constant-Curvature Comparison Potentials and Domains

This module develops the scalar comparison domain, cotangent monotonicity, radial comparison
potential `φ_b`, analytic quadratic potential bridge `Ψ_b`, and constant-curvature geodesic sphere
sectional curvature built on `TauCeti.curvatureCotangent`.

## Main declarations
* `TauCeti.InRadialComparisonDomain`, `TauCeti.inRadialComparisonDomain_def`,
  `TauCeti.inRadialComparisonDomain_iff`, `TauCeti.InRadialComparisonDomain.of_nonpos`,
  `TauCeti.InRadialComparisonDomain.mono_right`,
  `TauCeti.InRadialComparisonDomain.lt_pi_div_sqrt_of_pos`,
  `TauCeti.InRadialComparisonDomain.curvatureSine_ne_zero`,
  `TauCeti.InRadialComparisonDomain.curvatureCotangent_pos`:
  strict radial comparison domain `(0, π / (2√b))` (for `b > 0`) or `(0, ∞)` (for `b ≤ 0`).
* `TauCeti.strictAntiOn_curvatureCotangent`, `TauCeti.antitoneOn_curvatureCotangent`,
  `TauCeti.curvatureCotangent_le_of_le`, `TauCeti.tendsto_curvatureCotangent_nhdsGT_zero`:
  strict antitonicity, monotonicity comparison, and boundary blowup of `TauCeti.curvatureCotangent`.
* `TauCeti.radialDistancePotential`, `TauCeti.radialDistancePotentialDeriv`,
  `TauCeti.radialDistancePotentialSecondDeriv`, `TauCeti.hasDerivAt_radialDistancePotential`,
  `TauCeti.hasDerivAt_radialDistancePotentialDeriv`, `TauCeti.contDiff_radialDistancePotential`,
  `TauCeti.radialDistancePotentialDeriv_pos`,
  `TauCeti.radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent`,
  `TauCeti.strictMonoOn_radialDistancePotential`, `TauCeti.radialDistancePotential_le_of_le`,
  `TauCeti.tendsto_radius_of_tendsto_radialDistancePotential`:
  the smooth radial potential `φ_b`, its derivative ODE `φ_b'' = φ_b' C_b`, monotonicity, and
  compactness-based radius convergence.
* `TauCeti.radialCosSeries`, `TauCeti.radialDistancePotentialQuadratic`,
  `TauCeti.radialDistancePotential_eq_quadratic_sq`,
  `TauCeti.hasFPowerSeriesOnBall_radialCosSeries`, `TauCeti.analyticOnNhd_radialCosSeries`,
  `TauCeti.contDiff_radialCosSeries`, `TauCeti.contDiff_radialDistancePotentialQuadratic`:
  entire analytic power-series bridge expressing `φ_b(t)` as a `C^∞` function of `t ^ 2`.
* `TauCeti.geodesicSphereSectionalCurvature`,
  `TauCeti.geodesicSphereSectionalCurvature_of_pos`,
  `TauCeti.geodesicSphereSectionalCurvature_zero_left`,
  `TauCeti.geodesicSphereSectionalCurvature_of_neg`,
  `TauCeti.geodesicSphereSectionalCurvature_le_of_le`:
  sectional curvature `C_b(r')^2 + b` of a constant-curvature geodesic sphere of radius `r'`.
* `TauCeti.inRadialComparisonDomain_one_pi_div_four`, `TauCeti.inRadialComparisonDomain_zero_one`,
  `TauCeti.inRadialComparisonDomain_neg_one_one`,
  `TauCeti.not_inRadialComparisonDomain_one_pi_div_two`,
  `TauCeti.curvatureCotangent_one_pi_div_four`,
  `TauCeti.geodesicSphereSectionalCurvature_one_pi_div_four`:
  concrete positive and negative witnesses for `b = 1, 0, -1`.
-/

public noncomputable section

open Filter Real Set Topology
open scoped ContDiff Nat Topology

namespace TauCeti

/-! ### 1. Radial comparison domain -/

section ComparisonDomain

/-- Predicate stating that radius `t` lies in the strict radial comparison domain: `(0, ∞)` when
`b ≤ 0` and `(0, π / (2√b))` when `0 < b`. -/
def InRadialComparisonDomain (b t : ℝ) : Prop :=
  0 < t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b))

/-- Defining characterization of `InRadialComparisonDomain`. -/
theorem inRadialComparisonDomain_def (b t : ℝ) :
    InRadialComparisonDomain b t ↔ 0 < t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b)) :=
  Iff.rfl

/-- Characterization of membership in the radial comparison domain. -/
theorem inRadialComparisonDomain_iff (b t : ℝ) :
    InRadialComparisonDomain b t ↔ 0 < t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b)) :=
  Iff.rfl

namespace InRadialComparisonDomain

/-- Every positive radius lies in the radial comparison domain for nonpositive curvature `b ≤ 0`. -/
theorem of_nonpos {b t : ℝ} (hb : b ≤ 0) (ht : 0 < t) : InRadialComparisonDomain b t :=
  ⟨ht, fun h ↦ absurd h hb.not_gt⟩

/-- Any radius in the radial comparison domain is strictly positive. -/
theorem pos {b t : ℝ} (ht : InRadialComparisonDomain b t) : 0 < t :=
  ht.1

/-- For positive curvature `0 < b`, any radius in the radial comparison domain satisfies
`t < π / (2√b)`. -/
theorem lt_pi_div_two_sqrt {b t : ℝ} (ht : InRadialComparisonDomain b t) (hb : 0 < b) :
    t < Real.pi / (2 * Real.sqrt b) :=
  ht.2 hb

/-- Downward closure of the radial comparison domain on `(0, t]`. -/
theorem mono_right {b s t : ℝ} (ht : InRadialComparisonDomain b t) (hs : 0 < s) (hst : s ≤ t) :
    InRadialComparisonDomain b s :=
  ⟨hs, fun hb ↦ hst.trans_lt (ht.2 hb)⟩

/-- Any radius in the radial comparison domain satisfies `t < π / √b` when `0 < b`. -/
theorem lt_pi_div_sqrt_of_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) (hb : 0 < b) :
    t < Real.pi / Real.sqrt b := by
  refine (ht.2 hb).trans ?_
  rw [mul_comm, ← div_div]
  exact half_lt_self (div_pos Real.pi_pos (Real.sqrt_pos.mpr hb))

/-- The constant-curvature model sine is strictly positive on the radial comparison domain. -/
theorem curvatureSine_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    0 < curvatureSine b t :=
  TauCeti.curvatureSine_pos ht.1 ht.lt_pi_div_sqrt_of_pos

/-- The constant-curvature model sine is nonzero on the radial comparison domain. -/
theorem curvatureSine_ne_zero {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    curvatureSine b t ≠ 0 :=
  ht.curvatureSine_pos.ne'

/-- The constant-curvature model cosine is strictly positive on the radial comparison domain. -/
theorem curvatureCosine_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    0 < curvatureCosine b t :=
  TauCeti.curvatureCosine_pos ht.1.le ht.2

/-- The constant-curvature cotangent `curvatureCotangent b t` is strictly positive on the radial
comparison domain. -/
theorem curvatureCotangent_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    0 < curvatureCotangent b t :=
  TauCeti.curvatureCotangent_pos ht.1 ht.2

end InRadialComparisonDomain

end ComparisonDomain

/-! ### 2. Monotonicity and origin blowup of `curvatureCotangent` -/

section CotangentMonotonicity

/-- Wherever `curvatureSine b t ≠ 0`, the derivative of `curvatureCotangent b` equals
`-(curvatureSine b t)⁻¹ ^ 2`. -/
theorem hasDerivAt_curvatureCotangent_eq_neg_inv_sq {b t : ℝ} (ht : curvatureSine b t ≠ 0) :
    HasDerivAt (curvatureCotangent b) (-(curvatureSine b t)⁻¹ ^ 2) t := by
  refine (hasDerivAt_curvatureCotangent ht).congr_deriv ?_
  have hid := curvatureCosine_sq_add_mul_curvatureSine_sq b t
  rw [curvatureCotangent_def]
  field_simp [ht]
  linarith

/-- On `{t : ℝ | 0 < t ∧ (0 < b → t < π / √b)}`, `curvatureCotangent b` is strictly
antitone. -/
theorem strictAntiOn_curvatureCotangent (b : ℝ) :
    StrictAntiOn (curvatureCotangent b) {t : ℝ | 0 < t ∧ (0 < b → t < Real.pi / Real.sqrt b)} := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ (0 < b → t < Real.pi / Real.sqrt b)}
  have hS_eq : S = if 0 < b then Ioo 0 (Real.pi / Real.sqrt b) else Ioi 0 := by
    ext t
    by_cases hb : 0 < b <;> simp [S, hb]
  have hS_conv : Convex ℝ S := by
    rw [hS_eq]
    split_ifs
    · exact convex_Ioo 0 (Real.pi / Real.sqrt b)
    · exact convex_Ioi 0
  have hcont : ContinuousOn (curvatureCotangent b) S := fun t ht ↦
    (hasDerivAt_curvatureCotangent_of_pos ht.1 ht.2).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg hS_conv hcont fun t ht ↦ ?_
  have ht_mem : t ∈ S := interior_subset ht
  have hs_pos : 0 < curvatureSine b t := curvatureSine_pos ht_mem.1 ht_mem.2
  rw [(hasDerivAt_curvatureCotangent_eq_neg_inv_sq hs_pos.ne').deriv]
  exact neg_lt_zero.mpr (pow_pos (inv_pos.mpr hs_pos) 2)

/-- On `{t : ℝ | 0 < t ∧ (0 < b → t < π / √b)}`, `curvatureCotangent b` is antitone. -/
theorem antitoneOn_curvatureCotangent (b : ℝ) :
    AntitoneOn (curvatureCotangent b) {t : ℝ | 0 < t ∧ (0 < b → t < Real.pi / Real.sqrt b)} :=
  (strictAntiOn_curvatureCotangent b).antitoneOn

/-- Comparison inequality for `curvatureCotangent b` on `0 < s ≤ r` in the radial comparison
domain. -/
theorem curvatureCotangent_le_of_le {b s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hr : InRadialComparisonDomain b r) :
    curvatureCotangent b r ≤ curvatureCotangent b s :=
  antitoneOn_curvatureCotangent b
    ⟨hs, fun hb ↦ hsr.trans_lt (hr.lt_pi_div_sqrt_of_pos hb)⟩
    ⟨hr.1, hr.lt_pi_div_sqrt_of_pos⟩ hsr

/-- Strict comparison inequality for `curvatureCotangent b` on `0 < s < r` in the radial
comparison domain. -/
theorem curvatureCotangent_lt_of_lt {b s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (hr : InRadialComparisonDomain b r) :
    curvatureCotangent b r < curvatureCotangent b s :=
  strictAntiOn_curvatureCotangent b
    ⟨hs, fun hb ↦ hsr.trans (hr.lt_pi_div_sqrt_of_pos hb)⟩
    ⟨hr.1, hr.lt_pi_div_sqrt_of_pos⟩ hsr

/-- As `t → 0⁺`, `curvatureCotangent b t → +∞` for every curvature parameter `b : ℝ`. -/
theorem tendsto_curvatureCotangent_nhdsGT_zero (b : ℝ) :
    Tendsto (curvatureCotangent b) (𝓝[>] 0) atTop := by
  have hmul : Tendsto (fun t ↦ t * curvatureCotangent b t) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_mul_curvatureCotangent_zero b).mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have hprod : Tendsto (fun t ↦ t⁻¹ * (t * curvatureCotangent b t)) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_pos zero_lt_one hmul
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  rw [← mul_assoc, inv_mul_cancel₀ ht0, one_mul]

end CotangentMonotonicity

/-! ### 3. Radial comparison potential `φ_b` and its derivatives -/

section RadialPotential

/-- The smooth radial comparison potential `φ_b(t)`: `1 - cos(√b t)` for `b > 0`, `t ^ 2` for
`b = 0`, and `cosh(√(-b) t)` for `b < 0`. -/
def radialDistancePotential (b t : ℝ) : ℝ :=
  if 0 < b then 1 - Real.cos (Real.sqrt b * t)
  else if b = 0 then t ^ 2
  else Real.cosh (Real.sqrt (-b) * t)

/-- First derivative `φ_b'(t)` of the radial comparison potential: `√b sin(√b t)` for `b > 0`,
`2t` for `b = 0`, and `√(-b) sinh(√(-b) t)` for `b < 0`. -/
def radialDistancePotentialDeriv (b t : ℝ) : ℝ :=
  if 0 < b then Real.sqrt b * Real.sin (Real.sqrt b * t)
  else if b = 0 then 2 * t
  else Real.sqrt (-b) * Real.sinh (Real.sqrt (-b) * t)

/-- Second derivative `φ_b''(t)` of the radial comparison potential: `b cos(√b t)` for `b > 0`,
`2` for `b = 0`, and `-b cosh(√(-b) t)` for `b < 0`. -/
def radialDistancePotentialSecondDeriv (b t : ℝ) : ℝ :=
  if 0 < b then b * Real.cos (Real.sqrt b * t)
  else if b = 0 then 2
  else -b * Real.cosh (Real.sqrt (-b) * t)

/-- Unfolding identity for `radialDistancePotential`. -/
theorem radialDistancePotential_def (b t : ℝ) :
    radialDistancePotential b t =
      if 0 < b then 1 - Real.cos (Real.sqrt b * t)
      else if b = 0 then t ^ 2
      else Real.cosh (Real.sqrt (-b) * t) := by
  rfl

/-- Unfolding identity for `radialDistancePotentialDeriv`. -/
theorem radialDistancePotentialDeriv_def (b t : ℝ) :
    radialDistancePotentialDeriv b t =
      if 0 < b then Real.sqrt b * Real.sin (Real.sqrt b * t)
      else if b = 0 then 2 * t
      else Real.sqrt (-b) * Real.sinh (Real.sqrt (-b) * t) := by
  rfl

/-- Unfolding identity for `radialDistancePotentialSecondDeriv`. -/
theorem radialDistancePotentialSecondDeriv_def (b t : ℝ) :
    radialDistancePotentialSecondDeriv b t =
      if 0 < b then b * Real.cos (Real.sqrt b * t)
      else if b = 0 then 2
      else -b * Real.cosh (Real.sqrt (-b) * t) := by
  rfl

/-- Closed form of `radialDistancePotential b t` for positive curvature `0 < b`. -/
theorem radialDistancePotential_of_pos {b : ℝ} (hb : 0 < b) (t : ℝ) :
    radialDistancePotential b t = 1 - Real.cos (Real.sqrt b * t) := by
  simp [radialDistancePotential, hb]

/-- Closed form of `radialDistancePotential 0 t` in flat space. -/
@[simp]
theorem radialDistancePotential_zero_left (t : ℝ) : radialDistancePotential 0 t = t ^ 2 := by
  simp [radialDistancePotential]

/-- Closed form of `radialDistancePotential b t` for negative curvature `b < 0`. -/
theorem radialDistancePotential_of_neg {b : ℝ} (hb : b < 0) (t : ℝ) :
    radialDistancePotential b t = Real.cosh (Real.sqrt (-b) * t) := by
  simp [radialDistancePotential, hb.not_gt, hb.ne]

/-- Value of `radialDistancePotential b` at `t = 0`: `0` for `0 ≤ b` and `1` for `b < 0`. -/
@[simp]
theorem radialDistancePotential_zero_right (b : ℝ) :
    radialDistancePotential b 0 = if 0 ≤ b then 0 else 1 := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · simp [radialDistancePotential, hb, hb.le]
  · simp
  · simp [radialDistancePotential, hb.not_gt, hb.ne, hb.not_ge]

/-- Value of `radialDistancePotential b 0` when `0 ≤ b`. -/
theorem radialDistancePotential_zero_right_of_nonneg {b : ℝ} (hb : 0 ≤ b) :
    radialDistancePotential b 0 = 0 := by
  simp [hb]

/-- Value of `radialDistancePotential b 0` when `b < 0`. -/
theorem radialDistancePotential_zero_right_of_neg {b : ℝ} (hb : b < 0) :
    radialDistancePotential b 0 = 1 := by
  simp [hb.not_ge]

/-- Closed form of `radialDistancePotentialDeriv b t` for positive curvature `0 < b`. -/
theorem radialDistancePotentialDeriv_of_pos {b : ℝ} (hb : 0 < b) (t : ℝ) :
    radialDistancePotentialDeriv b t = Real.sqrt b * Real.sin (Real.sqrt b * t) := by
  simp [radialDistancePotentialDeriv, hb]

/-- Closed form of `radialDistancePotentialDeriv 0 t` in flat space. -/
@[simp]
theorem radialDistancePotentialDeriv_zero_left (t : ℝ) :
    radialDistancePotentialDeriv 0 t = 2 * t := by
  simp [radialDistancePotentialDeriv]

/-- Closed form of `radialDistancePotentialDeriv b t` for negative curvature `b < 0`. -/
theorem radialDistancePotentialDeriv_of_neg {b : ℝ} (hb : b < 0) (t : ℝ) :
    radialDistancePotentialDeriv b t = Real.sqrt (-b) * Real.sinh (Real.sqrt (-b) * t) := by
  simp [radialDistancePotentialDeriv, hb.not_gt, hb.ne]

/-- The first derivative of `radialDistancePotential b` vanishes at `0`. -/
@[simp]
theorem radialDistancePotentialDeriv_zero_right (b : ℝ) :
    radialDistancePotentialDeriv b 0 = 0 := by
  simp [radialDistancePotentialDeriv]

/-- Closed form of `radialDistancePotentialSecondDeriv b t` for positive curvature `0 < b`. -/
theorem radialDistancePotentialSecondDeriv_of_pos {b : ℝ} (hb : 0 < b) (t : ℝ) :
    radialDistancePotentialSecondDeriv b t = b * Real.cos (Real.sqrt b * t) := by
  simp [radialDistancePotentialSecondDeriv, hb]

/-- Closed form of `radialDistancePotentialSecondDeriv 0 t` in flat space. -/
@[simp]
theorem radialDistancePotentialSecondDeriv_zero_left (t : ℝ) :
    radialDistancePotentialSecondDeriv 0 t = 2 := by
  simp [radialDistancePotentialSecondDeriv]

/-- Closed form of `radialDistancePotentialSecondDeriv b t` for negative curvature `b < 0`. -/
theorem radialDistancePotentialSecondDeriv_of_neg {b : ℝ} (hb : b < 0) (t : ℝ) :
    radialDistancePotentialSecondDeriv b t = -b * Real.cosh (Real.sqrt (-b) * t) := by
  simp [radialDistancePotentialSecondDeriv, hb.not_gt, hb.ne]

/-- Value of `radialDistancePotentialSecondDeriv b 0`. -/
@[simp]
theorem radialDistancePotentialSecondDeriv_zero_right (b : ℝ) :
    radialDistancePotentialSecondDeriv b 0 = if b = 0 then 2 else |b| := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · simp [radialDistancePotentialSecondDeriv, hb, hb.ne', abs_of_pos hb]
  · simp
  · simp [radialDistancePotentialSecondDeriv, hb.not_gt, hb.ne, abs_of_neg hb]

/-- Evenness of `radialDistancePotential b`. -/
@[simp]
theorem radialDistancePotential_neg (b t : ℝ) :
    radialDistancePotential b (-t) = radialDistancePotential b t := by
  simp [radialDistancePotential, mul_neg]

/-- `radialDistancePotential b` is an even function on `ℝ`. -/
theorem even_radialDistancePotential (b : ℝ) : Function.Even (radialDistancePotential b) :=
  fun t ↦ radialDistancePotential_neg b t

/-- Oddness of `radialDistancePotentialDeriv b`. -/
@[simp]
theorem radialDistancePotentialDeriv_neg (b t : ℝ) :
    radialDistancePotentialDeriv b (-t) = -radialDistancePotentialDeriv b t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · simp [radialDistancePotentialDeriv_of_pos hb, mul_neg, Real.sin_neg]
  · simp [mul_neg]
  · simp [radialDistancePotentialDeriv_of_neg hb, mul_neg, Real.sinh_neg]

/-- `radialDistancePotentialDeriv b` is an odd function on `ℝ`. -/
theorem odd_radialDistancePotentialDeriv (b : ℝ) :
    Function.Odd (radialDistancePotentialDeriv b) :=
  fun t ↦ radialDistancePotentialDeriv_neg b t

/-- Evenness of `radialDistancePotentialSecondDeriv b`. -/
@[simp]
theorem radialDistancePotentialSecondDeriv_neg (b t : ℝ) :
    radialDistancePotentialSecondDeriv b (-t) = radialDistancePotentialSecondDeriv b t := by
  simp [radialDistancePotentialSecondDeriv, mul_neg]

/-- `radialDistancePotentialSecondDeriv b` is an even function on `ℝ`. -/
theorem even_radialDistancePotentialSecondDeriv (b : ℝ) :
    Function.Even (radialDistancePotentialSecondDeriv b) :=
  fun t ↦ radialDistancePotentialSecondDeriv_neg b t

/-- Everywhere on `ℝ`, `radialDistancePotential b` has derivative
`radialDistancePotentialDeriv b`. -/
theorem hasDerivAt_radialDistancePotential (b t : ℝ) :
    HasDerivAt (radialDistancePotential b) (radialDistancePotentialDeriv b t) t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · have hfun : radialDistancePotential b = fun r ↦ 1 - Real.cos (Real.sqrt b * r) :=
      funext (radialDistancePotential_of_pos hb)
    rw [hfun, radialDistancePotentialDeriv_of_pos hb]
    have hd := (hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id' t).const_mul (Real.sqrt b)).cos)
    refine hd.congr_deriv ?_
    ring
  · have hfun : radialDistancePotential 0 = fun r : ℝ ↦ r ^ 2 :=
      funext radialDistancePotential_zero_left
    rw [hfun, radialDistancePotentialDeriv_zero_left]
    simpa using (hasDerivAt_pow 2 t)
  · have hfun : radialDistancePotential b = fun r ↦ Real.cosh (Real.sqrt (-b) * r) :=
      funext (radialDistancePotential_of_neg hb)
    rw [hfun, radialDistancePotentialDeriv_of_neg hb]
    refine (((hasDerivAt_id' t).const_mul (Real.sqrt (-b))).cosh).congr_deriv ?_
    ring

/-- Derivative of `radialDistancePotential b` everywhere on `ℝ`. -/
@[simp]
theorem deriv_radialDistancePotential (b t : ℝ) :
    deriv (radialDistancePotential b) t = radialDistancePotentialDeriv b t :=
  (hasDerivAt_radialDistancePotential b t).deriv

/-- Everywhere on `ℝ`, `radialDistancePotentialDeriv b` has derivative
`radialDistancePotentialSecondDeriv b`. -/
theorem hasDerivAt_radialDistancePotentialDeriv (b t : ℝ) :
    HasDerivAt (radialDistancePotentialDeriv b) (radialDistancePotentialSecondDeriv b t) t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · have hfun : radialDistancePotentialDeriv b =
        fun r ↦ Real.sqrt b * Real.sin (Real.sqrt b * r) :=
      funext (radialDistancePotentialDeriv_of_pos hb)
    rw [hfun, radialDistancePotentialSecondDeriv_of_pos hb]
    refine ((((hasDerivAt_id' t).const_mul (Real.sqrt b)).sin).const_mul
      (Real.sqrt b)).congr_deriv ?_
    have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    calc Real.sqrt b * (Real.cos (Real.sqrt b * t) * (Real.sqrt b * 1))
        = (Real.sqrt b * Real.sqrt b) * Real.cos (Real.sqrt b * t) := by ring
      _ = b * Real.cos (Real.sqrt b * t) := by rw [hsq]
  · have hfun : radialDistancePotentialDeriv 0 = fun r : ℝ ↦ 2 * r :=
      funext radialDistancePotentialDeriv_zero_left
    rw [hfun, radialDistancePotentialSecondDeriv_zero_left]
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ))
  · have hfun : radialDistancePotentialDeriv b =
        fun r ↦ Real.sqrt (-b) * Real.sinh (Real.sqrt (-b) * r) :=
      funext (radialDistancePotentialDeriv_of_neg hb)
    rw [hfun, radialDistancePotentialSecondDeriv_of_neg hb]
    refine ((((hasDerivAt_id' t).const_mul (Real.sqrt (-b))).sinh).const_mul
      (Real.sqrt (-b))).congr_deriv ?_
    have hsq : Real.sqrt (-b) * Real.sqrt (-b) = -b := Real.mul_self_sqrt (neg_nonneg.mpr hb.le)
    calc Real.sqrt (-b) * (Real.cosh (Real.sqrt (-b) * t) * (Real.sqrt (-b) * 1))
        = (Real.sqrt (-b) * Real.sqrt (-b)) * Real.cosh (Real.sqrt (-b) * t) := by ring
      _ = -b * Real.cosh (Real.sqrt (-b) * t) := by rw [hsq]

/-- Derivative of `radialDistancePotentialDeriv b` everywhere on `ℝ`. -/
@[simp]
theorem deriv_radialDistancePotentialDeriv (b t : ℝ) :
    deriv (radialDistancePotentialDeriv b) t = radialDistancePotentialSecondDeriv b t :=
  (hasDerivAt_radialDistancePotentialDeriv b t).deriv

/-- `radialDistancePotential b` is `C^∞` on `ℝ` for every `b : ℝ`. -/
theorem contDiff_radialDistancePotential (b : ℝ) :
    ContDiff ℝ ∞ (radialDistancePotential b) := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · have hfun : radialDistancePotential b = fun r ↦ 1 - Real.cos (Real.sqrt b * r) :=
      funext (radialDistancePotential_of_pos hb)
    rw [hfun]
    exact contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · have hfun : radialDistancePotential 0 = fun r : ℝ ↦ r ^ 2 :=
      funext radialDistancePotential_zero_left
    rw [hfun]
    exact contDiff_id.pow 2
  · have hfun : radialDistancePotential b = fun r ↦ Real.cosh (Real.sqrt (-b) * r) :=
      funext (radialDistancePotential_of_neg hb)
    rw [hfun]
    exact Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)

/-- Relation between `radialDistancePotentialDeriv` and `curvatureSine`. -/
theorem radialDistancePotentialDeriv_eq_mul_curvatureSine (b t : ℝ) :
    radialDistancePotentialDeriv b t = (if b = 0 then 2 else |b|) * curvatureSine b t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · rw [radialDistancePotentialDeriv_of_pos hb, curvatureSine_of_pos hb,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.ne'), abs_of_pos hb]
    have hsq : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hm : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
    field_simp [hsq]
    rw [hm, mul_comm]
  · simp
  · rw [radialDistancePotentialDeriv_of_neg hb, curvatureSine_of_neg hb,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.ne), abs_of_neg hb]
    have hsq : Real.sqrt (-b) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hb)).ne'
    have hm : Real.sqrt (-b) ^ 2 = -b := Real.sq_sqrt (neg_nonneg.mpr hb.le)
    field_simp [hsq]
    rw [hm]
    ring

/-- Relation between `radialDistancePotentialSecondDeriv` and `curvatureCosine`. -/
theorem radialDistancePotentialSecondDeriv_eq_mul_curvatureCosine (b t : ℝ) :
    radialDistancePotentialSecondDeriv b t =
      (if b = 0 then 2 else |b|) * curvatureCosine b t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · rw [radialDistancePotentialSecondDeriv_of_pos hb, curvatureCosine_of_pos hb,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.ne'), abs_of_pos hb]
  · simp
  · rw [radialDistancePotentialSecondDeriv_of_neg hb, curvatureCosine_of_neg hb,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hb.ne), abs_of_neg hb]

/-- On the radial comparison domain, `radialDistancePotential b t` is strictly positive. -/
theorem radialDistancePotential_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    0 < radialDistancePotential b t := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · rw [radialDistancePotential_of_pos hb, sub_pos]
    have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hlt : Real.sqrt b * t < Real.pi :=
      (lt_div_iff₀' hs).mp (ht.lt_pi_div_sqrt_of_pos hb)
    have hpos : 0 < Real.sqrt b * t := mul_pos hs ht.1
    have hcos : Real.cos (Real.sqrt b * t) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hlt.le⟩ hpos
    simpa using hcos
  · simp [pow_pos ht.1 2]
  · rw [radialDistancePotential_of_neg hb]
    exact Real.cosh_pos _

/-- On the radial comparison domain, `radialDistancePotentialDeriv b t` is strictly positive. -/
theorem radialDistancePotentialDeriv_pos {b t : ℝ} (ht : InRadialComparisonDomain b t) :
    0 < radialDistancePotentialDeriv b t := by
  rw [radialDistancePotentialDeriv_eq_mul_curvatureSine]
  refine mul_pos ?_ ht.curvatureSine_pos
  split_ifs with h
  · positivity
  · exact abs_pos.mpr h

/-- On the radial comparison domain, `φ_b''(t) = φ_b'(t) * C_b(t)`. -/
theorem radialDistancePotentialSecondDeriv_eq_deriv_mul_curvatureCotangent {b t : ℝ}
    (ht : InRadialComparisonDomain b t) :
    radialDistancePotentialSecondDeriv b t =
      radialDistancePotentialDeriv b t * curvatureCotangent b t := by
  rw [radialDistancePotentialSecondDeriv_eq_mul_curvatureCosine,
    radialDistancePotentialDeriv_eq_mul_curvatureSine, curvatureCotangent_def, mul_assoc]
  congr 1
  exact (mul_div_cancel₀ _ ht.curvatureSine_ne_zero).symm

/-- On `{t : ℝ | 0 ≤ t ∧ (0 < b → t < π / (2√b))}`, `radialDistancePotential b` is strictly
monotone. -/
theorem strictMonoOn_radialDistancePotential (b : ℝ) :
    StrictMonoOn (radialDistancePotential b)
      {t : ℝ | 0 ≤ t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b))} := by
  let D : Set ℝ := {t : ℝ | 0 ≤ t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b))}
  have hD_eq : D = if 0 < b then Ico 0 (Real.pi / (2 * Real.sqrt b)) else Ici 0 := by
    ext t
    by_cases hb : 0 < b <;> simp [D, hb]
  have hD_conv : Convex ℝ D := by
    rw [hD_eq]
    split_ifs
    · exact convex_Ico 0 (Real.pi / (2 * Real.sqrt b))
    · exact convex_Ici 0
  have hcont : ContinuousOn (radialDistancePotential b) D :=
    (contDiff_radialDistancePotential b).continuous.continuousOn
  refine strictMonoOn_of_deriv_pos hD_conv hcont fun t ht ↦ ?_
  have ht_mem : t ∈ D := interior_subset ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  have hsub : t - ε / 2 ∈ D := by
    refine interior_subset (hball ?_)
    simp [abs_of_pos hε, hε]
  have ht_pos : 0 < t := by linarith [hsub.1]
  rw [deriv_radialDistancePotential]
  exact radialDistancePotentialDeriv_pos ⟨ht_pos, ht_mem.2⟩

/-- Monotonicity comparison for `radialDistancePotential b` on `0 ≤ s ≤ r` in the radial
comparison domain. -/
theorem radialDistancePotential_le_of_le {b s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hr : InRadialComparisonDomain b r) :
    radialDistancePotential b s ≤ radialDistancePotential b r :=
  (strictMonoOn_radialDistancePotential b).monotoneOn
    ⟨hs, fun hb ↦ hsr.trans_lt (hr.2 hb)⟩ ⟨hr.1.le, hr.2⟩ hsr

/-- Strict monotonicity comparison for `radialDistancePotential b` on `0 ≤ s < r` in the radial
comparison domain. -/
theorem radialDistancePotential_lt_of_lt {b s r : ℝ} (hs : 0 ≤ s) (hsr : s < r)
    (hr : InRadialComparisonDomain b r) :
    radialDistancePotential b s < radialDistancePotential b r :=
  strictMonoOn_radialDistancePotential b
    ⟨hs, fun hb ↦ hsr.trans (hr.2 hb)⟩ ⟨hr.1.le, hr.2⟩ hsr

/-- Compactness-based radius convergence: if `0 ≤ s_k ≤ s* ≤ r` with `InRadialComparisonDomain b r`
and `φ_b(s_k) → φ_b(s*)`, then `s_k → s*`. -/
theorem tendsto_radius_of_tendsto_radialDistancePotential {b r sstar : ℝ} {s : ℕ → ℝ}
    (hs_nonneg : ∀ k, 0 ≤ s k) (hs_le : ∀ k, s k ≤ sstar) (hs_r : sstar ≤ r)
    (hr : InRadialComparisonDomain b r)
    (htend : Tendsto (fun k ↦ radialDistancePotential b (s k)) atTop
      (𝓝 (radialDistancePotential b sstar))) :
    Tendsto s atTop (𝓝 sstar) := by
  let K : Set ℝ := Icc 0 sstar
  have hK_sub : K ⊆ {t : ℝ | 0 ≤ t ∧ (0 < b → t < Real.pi / (2 * Real.sqrt b))} :=
    fun t ht ↦ ⟨ht.1, fun hb ↦ (ht.2.trans hs_r).trans_lt (hr.2 hb)⟩
  have hinj : InjOn (radialDistancePotential b) K :=
    (strictMonoOn_radialDistancePotential b).injOn.mono hK_sub
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun k ↦ ⟨hs_nonneg k, hs_le k⟩) fun c hcK hc ↦ ?_
  have hsstar_mem : sstar ∈ K := ⟨(hs_nonneg 0).trans (hs_le 0), le_rfl⟩
  have hcont : ContinuousAt (radialDistancePotential b) c :=
    (contDiff_radialDistancePotential b).continuous.continuousAt
  have hclus : MapClusterPt (radialDistancePotential b c) atTop
      (fun k ↦ radialDistancePotential b (s k)) :=
    hc.continuousAt_comp hcont
  have heq : radialDistancePotential b c = radialDistancePotential b sstar :=
    eq_of_nhds_neBot (hclus.clusterPt.mono htend).neBot
  exact hinj hcK hsstar_mem heq

/-- Convergence of `φ_b'(s_k) → φ_b'(s*)` from `φ_b(s_k) → φ_b(s*)`. -/
theorem tendsto_radialDistancePotentialDeriv_of_tendsto_radialDistancePotential
    {b r sstar : ℝ} {s : ℕ → ℝ} (hs_nonneg : ∀ k, 0 ≤ s k) (hs_le : ∀ k, s k ≤ sstar)
    (hs_r : sstar ≤ r) (hr : InRadialComparisonDomain b r)
    (htend : Tendsto (fun k ↦ radialDistancePotential b (s k)) atTop
      (𝓝 (radialDistancePotential b sstar))) :
    Tendsto (fun k ↦ radialDistancePotentialDeriv b (s k)) atTop
      (𝓝 (radialDistancePotentialDeriv b sstar)) := by
  have hs_tend := tendsto_radius_of_tendsto_radialDistancePotential hs_nonneg hs_le hs_r hr htend
  have hcont : ContinuousAt (radialDistancePotentialDeriv b) sstar :=
    (hasDerivAt_radialDistancePotentialDeriv b sstar).continuousAt
  exact hcont.tendsto.comp hs_tend

/-- Convergence of `curvatureCotangent b (s_k) → curvatureCotangent b s*` from
`φ_b(s_k) → φ_b(s*)` when `0 < s* ≤ r` in the radial comparison domain. -/
theorem tendsto_curvatureCotangent_of_tendsto_radialDistancePotential
    {b r sstar : ℝ} {s : ℕ → ℝ} (hs_pos : 0 < sstar) (hs_r : sstar ≤ r)
    (hr : InRadialComparisonDomain b r) (hs_nonneg : ∀ k, 0 ≤ s k) (hs_le : ∀ k, s k ≤ sstar)
    (htend : Tendsto (fun k ↦ radialDistancePotential b (s k)) atTop
      (𝓝 (radialDistancePotential b sstar))) :
    Tendsto (fun k ↦ curvatureCotangent b (s k)) atTop (𝓝 (curvatureCotangent b sstar)) := by
  have hs_tend := tendsto_radius_of_tendsto_radialDistancePotential hs_nonneg hs_le hs_r hr htend
  have hsstar_dom : InRadialComparisonDomain b sstar := hr.mono_right hs_pos hs_r
  have hcont : ContinuousAt (curvatureCotangent b) sstar :=
    (hasDerivAt_curvatureCotangent hsstar_dom.curvatureSine_ne_zero).continuousAt
  exact hcont.tendsto.comp hs_tend

end RadialPotential

/-! ### 4. Smooth-at-origin analytic quadratic bridge `Ψ_b` -/

section AnalyticQuadraticBridge

/-- Entire power series `∑' n, ((-b) ^ n / (2n)!) * u ^ n`, representing `cos(√b √u)` for
`b ≥ 0` and `cosh(√(-b) √u)` for `b ≤ 0`. -/
def radialCosSeries (b u : ℝ) : ℝ :=
  ∑' n : ℕ, ((-b) ^ n / (Nat.factorial (2 * n) : ℝ)) * u ^ n

/-- Quadratic-argument potential `Ψ_b(u)` satisfying `φ_b(t) = Ψ_b(t ^ 2)` everywhere on `ℝ` and
smooth across the origin `u = 0`. -/
def radialDistancePotentialQuadratic (b u : ℝ) : ℝ :=
  if b = 0 then u
  else if 0 < b then 1 - radialCosSeries b u
  else radialCosSeries b u

/-- Unfolding identity for `radialCosSeries`. -/
theorem radialCosSeries_def (b u : ℝ) :
    radialCosSeries b u = ∑' n : ℕ, ((-b) ^ n / (Nat.factorial (2 * n) : ℝ)) * u ^ n := by
  rfl

/-- Unfolding identity for `radialDistancePotentialQuadratic`. -/
theorem radialDistancePotentialQuadratic_def (b u : ℝ) :
    radialDistancePotentialQuadratic b u =
      if b = 0 then u
      else if 0 < b then 1 - radialCosSeries b u
      else radialCosSeries b u := by
  rfl

/-- At `b = 0`, `radialCosSeries 0 u` is identically `1`. -/
@[simp]
theorem radialCosSeries_zero_left (u : ℝ) : radialCosSeries 0 u = 1 := by
  rw [radialCosSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- At `u = 0`, `radialCosSeries b 0 = 1`. -/
@[simp]
theorem radialCosSeries_zero_right (b : ℝ) : radialCosSeries b 0 = 1 := by
  rw [radialCosSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Closed form of `radialDistancePotentialQuadratic 0 u` in flat space. -/
@[simp]
theorem radialDistancePotentialQuadratic_zero_left (u : ℝ) :
    radialDistancePotentialQuadratic 0 u = u := by
  simp [radialDistancePotentialQuadratic]

/-- Closed form of `radialDistancePotentialQuadratic b u` for `0 < b`. -/
theorem radialDistancePotentialQuadratic_of_pos {b : ℝ} (hb : 0 < b) (u : ℝ) :
    radialDistancePotentialQuadratic b u = 1 - radialCosSeries b u := by
  simp [radialDistancePotentialQuadratic, hb.ne', hb]

/-- Closed form of `radialDistancePotentialQuadratic b u` for `b < 0`. -/
theorem radialDistancePotentialQuadratic_of_neg {b : ℝ} (hb : b < 0) (u : ℝ) :
    radialDistancePotentialQuadratic b u = radialCosSeries b u := by
  simp [radialDistancePotentialQuadratic, hb.ne, hb.not_gt]

/-- Value of `radialDistancePotentialQuadratic b 0`: `0` for `0 ≤ b` and `1` for `b < 0`. -/
@[simp]
theorem radialDistancePotentialQuadratic_zero_right (b : ℝ) :
    radialDistancePotentialQuadratic b 0 = if 0 ≤ b then 0 else 1 := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · simp [radialDistancePotentialQuadratic_of_pos hb, hb.le]
  · simp
  · simp [radialDistancePotentialQuadratic_of_neg hb, hb.not_ge]

/-- For `0 ≤ b`, `radialCosSeries b (t ^ 2) = cos(√b * t)`. -/
theorem radialCosSeries_sq_of_nonneg {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    radialCosSeries b (t ^ 2) = Real.cos (Real.sqrt b * t) := by
  rw [radialCosSeries_def, Real.cos_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hsq : Real.sqrt b ^ (2 * n) = b ^ n := by
    rw [pow_mul, Real.sq_sqrt hb]
  rw [mul_pow, hsq, pow_mul, ← mul_assoc, ← mul_pow, neg_one_mul]
  ring

/-- For `b ≤ 0`, `radialCosSeries b (t ^ 2) = cosh(√(-b) * t)`. -/
theorem radialCosSeries_sq_of_nonpos {b : ℝ} (hb : b ≤ 0) (t : ℝ) :
    radialCosSeries b (t ^ 2) = Real.cosh (Real.sqrt (-b) * t) := by
  rw [radialCosSeries_def, Real.cosh_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  have hsq : Real.sqrt (-b) ^ (2 * n) = (-b) ^ n := by
    rw [pow_mul, Real.sq_sqrt (neg_nonneg.mpr hb)]
  rw [mul_pow, hsq, pow_mul]
  ring

/-- Identity `φ_b(t) = Ψ_b(t ^ 2)` valid for all `b, t : ℝ`. -/
theorem radialDistancePotential_eq_quadratic_sq (b t : ℝ) :
    radialDistancePotential b t = radialDistancePotentialQuadratic b (t ^ 2) := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · rw [radialDistancePotential_of_pos hb, radialDistancePotentialQuadratic_of_pos hb,
      radialCosSeries_sq_of_nonneg hb.le]
  · simp
  · rw [radialDistancePotential_of_neg hb, radialDistancePotentialQuadratic_of_neg hb,
      radialCosSeries_sq_of_nonpos hb.le]

private theorem radius_ofScalars_radialCosSeries (b : ℝ) :
    (FormalMultilinearSeries.ofScalars ℝ
      (fun n : ℕ ↦ (-b) ^ n / (Nat.factorial (2 * n) : ℝ))).radius = ⊤ := by
  let c : ℕ → ℝ := fun n ↦ (-b) ^ n / (Nat.factorial (2 * n) : ℝ)
  let p := FormalMultilinearSeries.ofScalars ℝ c
  by_cases hb : b = 0
  · subst hb
    refine p.radius_eq_top_of_eventually_eq_zero (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have h0 : c n = 0 := by
      dsimp [c]
      simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
    exact FormalMultilinearSeries.ofScalars_eq_zero_of_scalar_zero ℝ h0
  · have hne : ∀ n : ℕ, c n ≠ 0 := fun n ↦ by
      dsimp [c]
      exact div_ne_zero (pow_ne_zero n (neg_ne_zero.mpr hb))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have hratio : Tendsto (fun n : ℕ ↦ ‖c n.succ‖ / ‖c n‖) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n : ℕ ↦ |b| / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat |b|).comp (tendsto_add_atTop_nat 1)
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hupper
      have hfac : (Nat.factorial (2 * n.succ) : ℝ) =
          (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) * (Nat.factorial (2 * n) : ℝ) := by
        have hnat :
            Nat.factorial (2 * n.succ) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
          rw [show 2 * n.succ = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ, mul_assoc]
        exact_mod_cast hnat
      have heq : ‖c n.succ‖ / ‖c n‖ =
          |b| / (((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ)) := by
        dsimp [c]
        simp only [abs_div, abs_pow, abs_neg, Nat.abs_cast]
        rw [hfac, pow_succ]
        have hbn : |b| ^ n ≠ 0 := pow_ne_zero n (abs_pos.mpr hb).ne'
        have hfn : (Nat.factorial (2 * n) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h22 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have h21 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hbn, hfn, h22, h21]
      rw [heq]
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact div_le_div_of_nonneg_left (abs_nonneg b) (by positivity) hle
    exact FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℝ c
      (Eventually.of_forall hne) hratio

/-- The series `radialCosSeries b` is summable for every `b, u : ℝ`. -/
theorem summable_radialCosSeries (b u : ℝ) :
    Summable fun n : ℕ ↦ ((-b) ^ n / (Nat.factorial (2 * n) : ℝ)) * u ^ n := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ ↦ (-b) ^ n / (Nat.factorial (2 * n) : ℝ))
  have hmem : u ∈ Metric.eball (0 : ℝ) p.radius := by
    rw [radius_ofScalars_radialCosSeries b]
    simp
  have hs := p.summable hmem
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs

/-- `radialCosSeries b` has a global power series expansion on `ℝ` with infinite radius of
convergence. -/
theorem hasFPowerSeriesOnBall_radialCosSeries (b : ℝ) :
    HasFPowerSeriesOnBall (radialCosSeries b)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n : ℕ ↦ (-b) ^ n / (Nat.factorial (2 * n) : ℝ))) 0 ⊤ := by
  let p := FormalMultilinearSeries.ofScalars ℝ
    (fun n : ℕ ↦ (-b) ^ n / (Nat.factorial (2 * n) : ℝ))
  have hfun : radialCosSeries b = p.sum := by
    ext u
    simp [p, radialCosSeries_def, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rw [hfun, ← radius_ofScalars_radialCosSeries b]
  exact p.hasFPowerSeriesOnBall (by rw [radius_ofScalars_radialCosSeries b]; simp)

/-- `radialCosSeries b` is analytic everywhere on `ℝ` for every `b : ℝ`. -/
theorem analyticOnNhd_radialCosSeries (b : ℝ) : AnalyticOnNhd ℝ (radialCosSeries b) univ := by
  have heq : Metric.eball (0 : ℝ) (⊤ : ENNReal) = univ := by
    ext x
    simp
  rw [← heq]
  exact (hasFPowerSeriesOnBall_radialCosSeries b).analyticOnNhd

/-- `radialCosSeries b` is `C^∞` on `ℝ` for every `b : ℝ`. -/
theorem contDiff_radialCosSeries (b : ℝ) : ContDiff ℝ ∞ (radialCosSeries b) :=
  (analyticOnNhd_radialCosSeries b).contDiff

/-- `radialDistancePotentialQuadratic b` is `C^∞` on `ℝ` for every `b : ℝ`. -/
theorem contDiff_radialDistancePotentialQuadratic (b : ℝ) :
    ContDiff ℝ ∞ (radialDistancePotentialQuadratic b) := by
  rcases lt_trichotomy 0 b with hb | rfl | hb
  · have hfun : radialDistancePotentialQuadratic b = fun u ↦ 1 - radialCosSeries b u :=
      funext (radialDistancePotentialQuadratic_of_pos hb)
    rw [hfun]
    exact contDiff_const.sub (contDiff_radialCosSeries b)
  · have hfun : radialDistancePotentialQuadratic 0 = id :=
      funext radialDistancePotentialQuadratic_zero_left
    rw [hfun]
    exact contDiff_id
  · have hfun : radialDistancePotentialQuadratic b = radialCosSeries b :=
      funext (radialDistancePotentialQuadratic_of_neg hb)
    rw [hfun]
    exact contDiff_radialCosSeries b

end AnalyticQuadraticBridge

/-! ### 5. Constant-curvature geodesic sphere sectional curvature -/

section GeodesicSphereCurvature

/-- Sectional curvature `C_b(r')^2 + b` of a geodesic sphere of radius `r'` in the constant
sectional curvature `b` space form. -/
def geodesicSphereSectionalCurvature (b r' : ℝ) : ℝ :=
  curvatureCotangent b r' ^ 2 + b

/-- Unfolding identity for `geodesicSphereSectionalCurvature`. -/
theorem geodesicSphereSectionalCurvature_def (b r' : ℝ) :
    geodesicSphereSectionalCurvature b r' = curvatureCotangent b r' ^ 2 + b := by
  rfl

/-- Closed form of `geodesicSphereSectionalCurvature b r'` in positive curvature `0 < b` whenever
`sin(√b r') ≠ 0`. -/
theorem geodesicSphereSectionalCurvature_of_pos {b r' : ℝ} (hb : 0 < b)
    (hsin : Real.sin (Real.sqrt b * r') ≠ 0) :
    geodesicSphereSectionalCurvature b r' = b / Real.sin (Real.sqrt b * r') ^ 2 := by
  rw [geodesicSphereSectionalCurvature_def, curvatureCotangent_of_pos hb, Real.cot_eq_cos_div_sin,
    mul_pow, div_pow, Real.sq_sqrt hb.le]
  have hsin2 : Real.sin (Real.sqrt b * r') ^ 2 ≠ 0 := pow_ne_zero 2 hsin
  field_simp [hsin2]
  linarith [Real.cos_sq_add_sin_sq (Real.sqrt b * r')]

/-- Closed form of `geodesicSphereSectionalCurvature 0 r'` in Euclidean space. -/
theorem geodesicSphereSectionalCurvature_zero_left (r' : ℝ) :
    geodesicSphereSectionalCurvature 0 r' = 1 / r' ^ 2 := by
  rw [geodesicSphereSectionalCurvature_def, curvatureCotangent_zero_left, add_zero,
    one_div, inv_pow]

/-- Closed form of `geodesicSphereSectionalCurvature b r'` in negative curvature `b < 0` for
`r' ≠ 0`. -/
theorem geodesicSphereSectionalCurvature_of_neg {b r' : ℝ} (hb : b < 0) (hr' : r' ≠ 0) :
    geodesicSphereSectionalCurvature b r' = (-b) / Real.sinh (Real.sqrt (-b) * r') ^ 2 := by
  rw [geodesicSphereSectionalCurvature_def, curvatureCotangent_of_neg hb, mul_pow, div_pow,
    Real.sq_sqrt (neg_nonneg.mpr hb.le)]
  have hsinh : Real.sinh (Real.sqrt (-b) * r') ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr (neg_pos.mpr hb)).ne' hr')
  have hsinh2 : Real.sinh (Real.sqrt (-b) * r') ^ 2 ≠ 0 := pow_ne_zero 2 hsinh
  field_simp [hsinh2]
  have hid := Real.cosh_sq_sub_sinh_sq (Real.sqrt (-b) * r')
  calc b * (-Real.cosh (Real.sqrt (-b) * r') ^ 2 + Real.sinh (Real.sqrt (-b) * r') ^ 2)
      = -b * (Real.cosh (Real.sqrt (-b) * r') ^ 2 - Real.sinh (Real.sqrt (-b) * r') ^ 2) := by
          ring
    _ = -b := by rw [hid, mul_one]

/-- Identity `geodesicSphereSectionalCurvature b r' = (curvatureSine b r' ^ 2)⁻¹` wherever
`curvatureSine b r' ≠ 0`. -/
theorem geodesicSphereSectionalCurvature_eq_inv_curvatureSine_sq {b r' : ℝ}
    (hs : curvatureSine b r' ≠ 0) :
    geodesicSphereSectionalCurvature b r' = (curvatureSine b r' ^ 2)⁻¹ := by
  rw [geodesicSphereSectionalCurvature_def, curvatureCotangent_def, div_pow]
  have hs2 : curvatureSine b r' ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hid := curvatureCosine_sq_add_mul_curvatureSine_sq b r'
  field_simp [hs2]
  linarith

/-- On the radial comparison domain, `geodesicSphereSectionalCurvature b r'` is strictly
positive. -/
theorem geodesicSphereSectionalCurvature_pos {b r' : ℝ} (hr' : InRadialComparisonDomain b r') :
    0 < geodesicSphereSectionalCurvature b r' := by
  rw [geodesicSphereSectionalCurvature_eq_inv_curvatureSine_sq hr'.curvatureSine_ne_zero]
  exact inv_pos.mpr (pow_pos hr'.curvatureSine_pos 2)

/-- On `{t : ℝ | InRadialComparisonDomain b t}`, `geodesicSphereSectionalCurvature b` is
strictly antitone. -/
theorem strictAntiOn_geodesicSphereSectionalCurvature (b : ℝ) :
    StrictAntiOn (geodesicSphereSectionalCurvature b) {t : ℝ | InRadialComparisonDomain b t} := by
  intro r' hr' r hr hlt
  have hclt : curvatureCotangent b r < curvatureCotangent b r' :=
    curvatureCotangent_lt_of_lt hr'.1 hlt hr
  have hcpos : 0 ≤ curvatureCotangent b r := hr.curvatureCotangent_pos.le
  rw [geodesicSphereSectionalCurvature_def, geodesicSphereSectionalCurvature_def]
  nlinarith [hclt, hcpos]

/-- On `{t : ℝ | InRadialComparisonDomain b t}`, `geodesicSphereSectionalCurvature b` is
antitone. -/
theorem antitoneOn_geodesicSphereSectionalCurvature (b : ℝ) :
    AntitoneOn (geodesicSphereSectionalCurvature b) {t : ℝ | InRadialComparisonDomain b t} :=
  (strictAntiOn_geodesicSphereSectionalCurvature b).antitoneOn

/-- Comparison inequality for geodesic sphere sectional curvature: `0 < r' ≤ r` with
`InRadialComparisonDomain b r` implies
`geodesicSphereSectionalCurvature b r ≤ geodesicSphereSectionalCurvature b r'`. -/
theorem geodesicSphereSectionalCurvature_le_of_le {b r' r : ℝ} (hr' : 0 < r') (hrr' : r' ≤ r)
    (hr : InRadialComparisonDomain b r) :
    geodesicSphereSectionalCurvature b r ≤ geodesicSphereSectionalCurvature b r' :=
  antitoneOn_geodesicSphereSectionalCurvature b (hr.mono_right hr' hrr') hr hrr'

end GeodesicSphereCurvature

/-! ### 6. Concrete witnesses for `b = 1, 0, -1` -/

section Witnesses

/-- Positive domain witness for spherical curvature `b = 1` at `t = π / 4`. -/
theorem inRadialComparisonDomain_one_pi_div_four :
    InRadialComparisonDomain 1 (Real.pi / 4) := by
  refine ⟨by positivity, fun _ ↦ ?_⟩
  rw [Real.sqrt_one, mul_one]
  linarith [Real.pi_pos]

/-- Positive domain witness for flat curvature `b = 0` at `t = 1`. -/
theorem inRadialComparisonDomain_zero_one : InRadialComparisonDomain 0 1 :=
  InRadialComparisonDomain.of_nonpos le_rfl one_pos

/-- Positive domain witness for hyperbolic curvature `b = -1` at `t = 1`. -/
theorem inRadialComparisonDomain_neg_one_one : InRadialComparisonDomain (-1) 1 :=
  InRadialComparisonDomain.of_nonpos (by norm_num) one_pos

/-- Negative domain witness: `π / 2` lies outside the strict radial comparison domain for
`b = 1`. -/
theorem not_inRadialComparisonDomain_one_pi_div_two :
    ¬ InRadialComparisonDomain 1 (Real.pi / 2) := by
  intro h
  have hlt := h.2 one_pos
  rw [Real.sqrt_one, mul_one] at hlt
  exact lt_irrefl _ hlt

/-- Negative domain witness: `0` lies outside the strict radial comparison domain for `b = 0`. -/
theorem not_inRadialComparisonDomain_zero_zero : ¬ InRadialComparisonDomain 0 0 := by
  simp [inRadialComparisonDomain_iff]

/-- Negative domain witness: `-1` lies outside the strict radial comparison domain for `b = 0`. -/
theorem not_inRadialComparisonDomain_zero_neg_one : ¬ InRadialComparisonDomain 0 (-1) := by
  simp [inRadialComparisonDomain_iff]

/-- Concrete cotangent evaluation for `b = 1` at `t = π / 4`. -/
theorem curvatureCotangent_one_pi_div_four : curvatureCotangent 1 (Real.pi / 4) = 1 := by
  rw [curvatureCotangent_of_pos one_pos, Real.sqrt_one, one_mul, one_mul,
    Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity)]

/-- Concrete radial potential evaluation for `b = 1` at `t = π / 4`. -/
theorem radialDistancePotential_one_pi_div_four :
    radialDistancePotential 1 (Real.pi / 4) = 1 - Real.sqrt 2 / 2 := by
  rw [radialDistancePotential_of_pos one_pos, Real.sqrt_one, one_mul, Real.cos_pi_div_four]

/-- Concrete geodesic sphere sectional curvature evaluation for `b = 1` at `t = π / 4`. -/
theorem geodesicSphereSectionalCurvature_one_pi_div_four :
    geodesicSphereSectionalCurvature 1 (Real.pi / 4) = 2 := by
  rw [geodesicSphereSectionalCurvature_def, curvatureCotangent_one_pi_div_four]
  norm_num

/-- Concrete radial potential evaluation for `b = -1` at `t = 1`. -/
theorem radialDistancePotential_neg_one_one :
    radialDistancePotential (-1) 1 = Real.cosh 1 := by
  rw [radialDistancePotential_of_neg (by norm_num)]
  simp

/-- Concrete geodesic sphere sectional curvature evaluation for `b = -1` at `t = 1`. -/
theorem geodesicSphereSectionalCurvature_neg_one_one :
    geodesicSphereSectionalCurvature (-1) 1 = 1 / Real.sinh 1 ^ 2 := by
  rw [geodesicSphereSectionalCurvature_of_neg (by norm_num) one_ne_zero]
  simp

end Witnesses

end TauCeti

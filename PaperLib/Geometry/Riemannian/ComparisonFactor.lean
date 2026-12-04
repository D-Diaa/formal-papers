/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.ComparisonFunction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trigonometric Comparison Factors for Sectional Curvature Bounds

This module defines the scalar trigonometric comparison factors `RiemannianComparison.xiLower`
and `RiemannianComparison.xiUpper` used in Riemannian trigonometric comparison inequalities and
first-order geodesic optimization, establishes their monotonicity, positivity, and extremal bounds
on `[0, ∞)` (and `[0, π / √κ)` for `κ > 0`), and proves the scalar hyperbolic law-of-cosines
quadratic upper bound `RiemannianComparison.sq_arcosh_le_xiUpper_mul_sq`.

## Main declarations

* `RiemannianComparison.xiLower`, `RiemannianComparison.xiLower_def`,
  `RiemannianComparison.xiLower_of_nonpos`, `RiemannianComparison.xiLower_zero_right`,
  `RiemannianComparison.xiLower_of_pos`, `RiemannianComparison.xiLower_antitoneOn`,
  `RiemannianComparison.xiLower_le_of_le`, `RiemannianComparison.xiLower_le_one`,
  `RiemannianComparison.xiLower_nonneg_of_le_pi_div_two_sqrt`,
  `RiemannianComparison.xiLower_pos_of_lt_pi_div_two_sqrt`:
  lower comparison factor `c * C_κ(c)` for `κ > 0` (`1` for `κ ≤ 0` or `c = 0`), antitone on
  `{c | 0 ≤ c ∧ (0 < κ → c < π / √κ)}`, bounded above by `1`, and positive on `[0, π / (2√κ))`.
* `RiemannianComparison.xiUpper`, `RiemannianComparison.xiUpper_def`,
  `RiemannianComparison.xiUpper_of_nonneg`, `RiemannianComparison.xiUpper_zero_right`,
  `RiemannianComparison.xiUpper_of_neg`, `RiemannianComparison.xiUpper_monotoneOn`,
  `RiemannianComparison.xiUpper_le_of_le`, `RiemannianComparison.one_le_xiUpper`:
  upper comparison factor `c * C_κ(c)` for `κ < 0` (`1` for `κ ≥ 0` or `c = 0`), monotone
  increasing on `[0, ∞)` and bounded below by `1`.
* `RiemannianComparison.sq_arcosh_le_xiUpper_mul_sq`:
  for `x ≥ 0`, `y ≥ 0`, `z > 0`, and `θ ≤ 1`,
  `cosh x ≤ cosh y * cosh z - sinh y * sinh z * θ` implies
  `x ^ 2 ≤ (z * (cosh z / sinh z)) * y ^ 2 + z ^ 2 - 2 * y * z * θ`.
-/

public noncomputable section

open Filter Real Set Topology

namespace RiemannianComparison

/-! ### 1. Definitions and elementary identities -/

/-- Lower trigonometric comparison factor `underline{ξ}(κ, c)`: equals `1` if `κ ≤ 0` or `c = 0`,
and `c * TauCeti.curvatureCotangent κ c` (= `√κ * c * cot(√κ * c)`) if `0 < κ` and `c ≠ 0`. -/
def xiLower (κ c : ℝ) : ℝ :=
  if κ ≤ 0 then 1 else if c = 0 then 1 else c * TauCeti.curvatureCotangent κ c

/-- Upper trigonometric comparison factor `overline{ξ}(κ, c)`: equals `1` if `0 ≤ κ` or `c = 0`,
and `c * TauCeti.curvatureCotangent κ c` (= `√(-κ) * c * coth(√(-κ) * c)`) if `κ < 0` and
`c ≠ 0`. -/
def xiUpper (κ c : ℝ) : ℝ :=
  if 0 ≤ κ then 1 else if c = 0 then 1 else c * TauCeti.curvatureCotangent κ c

/-- Definitional unfolding for `xiLower`. -/
theorem xiLower_def (κ c : ℝ) :
    xiLower κ c =
      if κ ≤ 0 then 1 else if c = 0 then 1 else c * TauCeti.curvatureCotangent κ c := by
  rfl

/-- Definitional unfolding for `xiUpper`. -/
theorem xiUpper_def (κ c : ℝ) :
    xiUpper κ c =
      if 0 ≤ κ then 1 else if c = 0 then 1 else c * TauCeti.curvatureCotangent κ c := by
  rfl

/-- For nonpositive curvature `κ ≤ 0`, `xiLower κ c = 1`. -/
@[simp]
theorem xiLower_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) (c : ℝ) : xiLower κ c = 1 := by
  simp [xiLower_def, hκ]

/-- At zero distance `c = 0`, `xiLower κ 0 = 1`. -/
@[simp]
theorem xiLower_zero_right (κ : ℝ) : xiLower κ 0 = 1 := by
  simp [xiLower_def]

/-- For positive curvature `0 < κ` and nonzero `c`,
`xiLower κ c = c * TauCeti.curvatureCotangent κ c`. -/
theorem xiLower_of_pos {κ c : ℝ} (hκ : 0 < κ) (hc : c ≠ 0) :
    xiLower κ c = c * TauCeti.curvatureCotangent κ c := by
  simp [xiLower_def, hκ.not_ge, hc]

/-- For nonnegative curvature `0 ≤ κ`, `xiUpper κ c = 1`. -/
@[simp]
theorem xiUpper_of_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (c : ℝ) : xiUpper κ c = 1 := by
  simp [xiUpper_def, hκ]

/-- At zero distance `c = 0`, `xiUpper κ 0 = 1`. -/
@[simp]
theorem xiUpper_zero_right (κ : ℝ) : xiUpper κ 0 = 1 := by
  simp [xiUpper_def]

/-- For negative curvature `κ < 0` and nonzero `c`,
`xiUpper κ c = c * TauCeti.curvatureCotangent κ c`. -/
theorem xiUpper_of_neg {κ c : ℝ} (hκ : κ < 0) (hc : c ≠ 0) :
    xiUpper κ c = c * TauCeti.curvatureCotangent κ c := by
  simp [xiUpper_def, hκ.not_ge, hc]

/-! ### 2. Analytic helpers for monotonicity -/

private theorem id_lt_sinh {x : ℝ} (hx : 0 < x) : x < Real.sinh x := by
  have hf_cont : Continuous (fun t : ℝ ↦ Real.sinh t - t) := by fun_prop
  have hf_mono : StrictMonoOn (fun t : ℝ ↦ Real.sinh t - t) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont.continuousOn fun t ht ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
      rw [hd.deriv]
      rw [interior_Ici] at ht
      exact sub_pos.mpr (Real.one_lt_cosh.mpr ht.ne')
  have hlt := hf_mono self_mem_Ici hx.le hx
  simp only [Real.sinh_zero, sub_zero] at hlt
  linarith

private theorem continuousAt_if_mul_curvatureCotangent (κ : ℝ) :
    ContinuousAt
      (fun s : ℝ ↦ if s = 0 then (1 : ℝ) else s * TauCeti.curvatureCotangent κ s) 0 := by
  simp only [ContinuousAt, ↓reduceIte, Metric.tendsto_nhds]
  intro ε hε
  have hlim := Metric.tendsto_nhds.mp (TauCeti.tendsto_mul_curvatureCotangent_zero κ) ε hε
  rw [eventually_nhdsWithin_iff] at hlim
  filter_upwards [hlim] with s hs
  by_cases hs0 : s = 0
  · subst hs0; simpa [Real.dist_eq] using hε
  · simpa [hs0] using hs hs0

private theorem hasDerivAt_mul_curvatureCotangent {κ c : ℝ}
    (hc : 0 < c) (hbound : 0 < κ → c < Real.pi / Real.sqrt κ) :
    HasDerivAt (fun t : ℝ ↦ t * TauCeti.curvatureCotangent κ t)
      (TauCeti.curvatureCotangent κ c - c * (TauCeti.curvatureCotangent κ c ^ 2 + κ)) c := by
  have hd := (hasDerivAt_id' c).mul (TauCeti.hasDerivAt_curvatureCotangent_of_pos hc hbound)
  refine hd.congr_deriv ?_
  ring

private theorem mul_curvatureCotangent_deriv_neg_of_pos {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hbound : c < Real.pi / Real.sqrt κ) :
    TauCeti.curvatureCotangent κ c - c * (TauCeti.curvatureCotangent κ c ^ 2 + κ) < 0 := by
  set α := Real.sqrt κ
  have hα : 0 < α := Real.sqrt_pos.mpr hκ
  set u := α * c
  have hu_pos : 0 < u := mul_pos hα hc
  have hu_lt : u < Real.pi := by
    dsimp only [u, α]; exact (lt_div_iff₀' hα).mp hbound
  have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt
  have hcot : TauCeti.curvatureCotangent κ c = α * (Real.cos u / Real.sin u) := by
    rw [TauCeti.curvatureCotangent_of_pos hκ c, Real.cot_eq_cos_div_sin]
  rw [hcot, show κ = α ^ 2 from (Real.sq_sqrt hκ.le).symm]
  have hid : α * (Real.cos u / Real.sin u) -
      c * ((α * (Real.cos u / Real.sin u)) ^ 2 + α ^ 2) =
      α * (Real.sin u * Real.cos u - u) / Real.sin u ^ 2 := by
    have htrig : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
    have huc : α * c = u := rfl
    rw [mul_pow, div_pow]
    field_simp [hsin_pos.ne']
    nlinarith [htrig, huc]
  rw [hid]
  have hsin2 : 2 * Real.sin u * Real.cos u = Real.sin (2 * u) := (Real.sin_two_mul u).symm
  have hsin_lt := Real.sin_lt (mul_pos zero_lt_two hu_pos)
  have hnum : Real.sin u * Real.cos u - u < 0 := by linarith
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hα hnum) (pow_pos hsin_pos 2)

private theorem mul_curvatureCotangent_deriv_pos_of_neg {κ c : ℝ}
    (hκ : κ < 0) (hc : 0 < c) :
    0 < TauCeti.curvatureCotangent κ c - c * (TauCeti.curvatureCotangent κ c ^ 2 + κ) := by
  set α := Real.sqrt (-κ)
  have hα : 0 < α := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
  set u := α * c
  have hu_pos : 0 < u := mul_pos hα hc
  have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
  have hcoth : TauCeti.curvatureCotangent κ c = α * (Real.cosh u / Real.sinh u) :=
    TauCeti.curvatureCotangent_of_neg hκ c
  rw [hcoth, show κ = -(α ^ 2) from by rw [Real.sq_sqrt (neg_pos.mpr hκ).le, neg_neg]]
  have hid : α * (Real.cosh u / Real.sinh u) -
      c * ((α * (Real.cosh u / Real.sinh u)) ^ 2 + -(α ^ 2)) =
      α * (Real.sinh u * Real.cosh u - u) / Real.sinh u ^ 2 := by
    have htrig := Real.cosh_sq_sub_sinh_sq u
    have huc : α * c = u := rfl
    rw [mul_pow, div_pow]
    field_simp [hsinh_pos.ne']
    nlinarith [htrig, huc]
  rw [hid]
  have hsinh2 : 2 * Real.sinh u * Real.cosh u = Real.sinh (2 * u) := (Real.sinh_two_mul u).symm
  have hlt := id_lt_sinh (mul_pos zero_lt_two hu_pos)
  have hnum : 0 < Real.sinh u * Real.cosh u - u := by linarith
  exact div_pos (mul_pos hα hnum) (pow_pos hsinh_pos 2)

/-! ### 3. Monotonicity, bounds, and positivity of `xiLower` and `xiUpper` -/

/-- On `{c : ℝ | 0 ≤ c ∧ (0 < κ → c < π / √κ)}`, the lower comparison factor `xiLower κ`
is antitone. -/
theorem xiLower_antitoneOn (κ : ℝ) :
    AntitoneOn (xiLower κ) {c : ℝ | 0 ≤ c ∧ (0 < κ → c < Real.pi / Real.sqrt κ)} := by
  by_cases hκ : 0 < κ
  · set S : Set ℝ := {c : ℝ | 0 ≤ c ∧ (0 < κ → c < Real.pi / Real.sqrt κ)}
    have hS_eq : S = Ico 0 (Real.pi / Real.sqrt κ) := by ext c; simp [S, hκ]
    have heq_if : xiLower κ =
        fun s : ℝ ↦ if s = 0 then (1 : ℝ) else s * TauCeti.curvatureCotangent κ s := by
      ext s; by_cases hs : s = 0 <;> simp [xiLower_def, hκ.not_ge, hs]
    have hcont : ContinuousOn (xiLower κ) S := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [heq_if]; exact (continuousAt_if_mul_curvatureCotangent κ).continuousWithinAt
      · have hd := hasDerivAt_mul_curvatureCotangent ht_pos fun _ ↦ ht.2 hκ
        have hev : xiLower κ =ᶠ[𝓝 t] fun s : ℝ ↦ s * TauCeti.curvatureCotangent κ s := by
          filter_upwards [Ioi_mem_nhds ht_pos] with s hs
          exact xiLower_of_pos hκ hs.ne'
        exact (hd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    refine antitoneOn_of_deriv_nonpos (hS_eq ▸ convex_Ico 0 _) hcont (fun c hc ↦ ?_)
      (fun c hc ↦ ?_)
    · rw [hS_eq, interior_Ico] at hc
      have hev : xiLower κ =ᶠ[𝓝 c] fun s ↦ s * TauCeti.curvatureCotangent κ s := by
        filter_upwards [Ioi_mem_nhds hc.1] with s hs; exact xiLower_of_pos hκ hs.ne'
      exact ((hasDerivAt_mul_curvatureCotangent hc.1 fun _ ↦ hc.2).congr_of_eventuallyEq
        hev).differentiableAt.differentiableWithinAt
    · rw [hS_eq, interior_Ico] at hc
      have hev : xiLower κ =ᶠ[𝓝 c] fun s ↦ s * TauCeti.curvatureCotangent κ s := by
        filter_upwards [Ioi_mem_nhds hc.1] with s hs; exact xiLower_of_pos hκ hs.ne'
      have hd := (hasDerivAt_mul_curvatureCotangent hc.1 fun _ ↦ hc.2).congr_of_eventuallyEq hev
      rw [hd.deriv]
      exact (mul_curvatureCotangent_deriv_neg_of_pos hκ hc.1 hc.2).le
  · intro a _ b _ _
    rw [xiLower_of_nonpos (not_lt.mp hκ), xiLower_of_nonpos (not_lt.mp hκ)]

/-- Comparison inequality for `xiLower κ` on `0 ≤ s ≤ r` inside the comparison domain. -/
theorem xiLower_le_of_le {κ s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r)
    (hbound : 0 < κ → r < Real.pi / Real.sqrt κ) :
    xiLower κ r ≤ xiLower κ s :=
  xiLower_antitoneOn κ ⟨hs, fun hκ ↦ hsr.trans_lt (hbound hκ)⟩ ⟨hs.trans hsr, hbound⟩ hsr

/-- For `0 ≤ c` (and `c < π / √κ` when `0 < κ`), `xiLower κ c ≤ 1`. -/
theorem xiLower_le_one {κ c : ℝ} (hc : 0 ≤ c) (hbound : 0 < κ → c < Real.pi / Real.sqrt κ) :
    xiLower κ c ≤ 1 := by
  simpa only [xiLower_zero_right] using xiLower_le_of_le le_rfl hc hbound

/-- Nonnegativity of `xiLower κ c` on `[0, π / (2√κ)]`. -/
theorem xiLower_nonneg_of_le_pi_div_two_sqrt {κ c : ℝ} (hc : 0 ≤ c)
    (hbound : 0 < κ → c ≤ Real.pi / (2 * Real.sqrt κ)) :
    0 ≤ xiLower κ c := by
  by_cases hκ : 0 < κ
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [xiLower_zero_right]; exact zero_le_one
    · rw [xiLower_of_pos hκ hc_pos.ne', TauCeti.curvatureCotangent_of_pos hκ,
        Real.cot_eq_cos_div_sin]
      have hα : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
      have hu_pos : 0 < Real.sqrt κ * c := mul_pos hα hc_pos
      have hu_le : Real.sqrt κ * c ≤ Real.pi / 2 := by
        have h := (le_div_iff₀ (mul_pos zero_lt_two hα)).mp (hbound hκ)
        linarith
      have hcos : 0 ≤ Real.cos (Real.sqrt κ * c) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hu_le⟩
      have hsin : 0 < Real.sin (Real.sqrt κ * c) :=
        Real.sin_pos_of_pos_of_lt_pi hu_pos (hu_le.trans_lt (half_lt_self Real.pi_pos))
      exact mul_nonneg hc_pos.le (mul_nonneg hα.le (div_nonneg hcos hsin.le))
  · rw [xiLower_of_nonpos (not_lt.mp hκ)]; exact zero_le_one

/-- Strict positivity of `xiLower κ c` on `[0, π / (2√κ))`. -/
theorem xiLower_pos_of_lt_pi_div_two_sqrt {κ c : ℝ} (hc : 0 ≤ c)
    (hbound : 0 < κ → c < Real.pi / (2 * Real.sqrt κ)) :
    0 < xiLower κ c := by
  by_cases hκ : 0 < κ
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [xiLower_zero_right]; exact zero_lt_one
    · rw [xiLower_of_pos hκ hc_pos.ne']
      exact mul_pos hc_pos (TauCeti.curvatureCotangent_pos hc_pos fun _ ↦ hbound hκ)
  · rw [xiLower_of_nonpos (not_lt.mp hκ)]; exact zero_lt_one

/-- On `Ici (0 : ℝ)`, the upper comparison factor `xiUpper κ` is monotone increasing. -/
theorem xiUpper_monotoneOn (κ : ℝ) : MonotoneOn (xiUpper κ) (Ici (0 : ℝ)) := by
  by_cases hκ : κ < 0
  · have heq_if : xiUpper κ =
        fun s : ℝ ↦ if s = 0 then (1 : ℝ) else s * TauCeti.curvatureCotangent κ s := by
      ext s; by_cases hs : s = 0 <;> simp [xiUpper_def, not_le.mpr hκ, hs]
    have hcont : ContinuousOn (xiUpper κ) (Ici (0 : ℝ)) := fun t ht ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
      · rw [heq_if]; exact (continuousAt_if_mul_curvatureCotangent κ).continuousWithinAt
      · have hd := hasDerivAt_mul_curvatureCotangent ht_pos fun h ↦ absurd h hκ.not_gt
        have hev : xiUpper κ =ᶠ[𝓝 t] fun s : ℝ ↦ s * TauCeti.curvatureCotangent κ s := by
          filter_upwards [Ioi_mem_nhds ht_pos] with s hs
          exact xiUpper_of_neg hκ hs.ne'
        exact (hd.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    · rw [interior_Ici] at hc
      have hev : xiUpper κ =ᶠ[𝓝 c] fun s ↦ s * TauCeti.curvatureCotangent κ s := by
        filter_upwards [Ioi_mem_nhds hc] with s hs; exact xiUpper_of_neg hκ hs.ne'
      exact ((hasDerivAt_mul_curvatureCotangent hc fun h ↦ absurd h hκ.not_gt).congr_of_eventuallyEq
        hev).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hc
      have hev : xiUpper κ =ᶠ[𝓝 c] fun s ↦ s * TauCeti.curvatureCotangent κ s := by
        filter_upwards [Ioi_mem_nhds hc] with s hs; exact xiUpper_of_neg hκ hs.ne'
      have hd :=
        (hasDerivAt_mul_curvatureCotangent hc fun h ↦ absurd h hκ.not_gt).congr_of_eventuallyEq hev
      rw [hd.deriv]
      exact (mul_curvatureCotangent_deriv_pos_of_neg hκ hc).le
  · intro a _ b _ _
    rw [xiUpper_of_nonneg (not_lt.mp hκ), xiUpper_of_nonneg (not_lt.mp hκ)]

/-- Comparison inequality for `xiUpper κ` on `0 ≤ s ≤ r`. -/
theorem xiUpper_le_of_le {κ s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    xiUpper κ s ≤ xiUpper κ r :=
  xiUpper_monotoneOn κ hs (hs.trans hsr) hsr

/-- For all `κ : ℝ` and `0 ≤ c`, `1 ≤ xiUpper κ c`. -/
theorem one_le_xiUpper {κ c : ℝ} (hc : 0 ≤ c) : 1 ≤ xiUpper κ c := by
  simpa only [xiUpper_zero_right] using xiUpper_le_of_le (κ := κ) le_rfl hc

/-! ### 4. Quadratic hyperbolic law-of-cosines comparison bound -/

private theorem one_le_mul_coth {u : ℝ} (hu : 0 < u) :
    1 ≤ u * (Real.cosh u / Real.sinh u) := by
  have h1 := one_le_xiUpper (κ := -1) hu.le
  rw [xiUpper_of_neg (by norm_num : (-1 : ℝ) < 0) hu.ne',
    TauCeti.curvatureCotangent_of_neg (by norm_num : (-1 : ℝ) < 0)] at h1
  simpa using h1

private theorem mul_cosh_sub_sinh_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u * Real.cosh u - Real.sinh u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have h := one_le_mul_coth hpos
    have hsinh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hpos
    rw [mul_div_assoc', le_div_iff₀ hsinh, one_mul] at h
    linarith

private theorem three_deriv_aux_nonneg {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * (Real.cosh v + 2) - 3 * Real.sinh v := by
  let f1 : ℝ → ℝ := fun t ↦ 2 + t * Real.sinh t - 2 * Real.cosh t
  let f0 : ℝ → ℝ := fun t ↦ t * (Real.cosh t + 2) - 3 * Real.sinh t
  have hf1_cont : Continuous f1 := by fun_prop
  have hf1_deriv : ∀ t : ℝ, HasDerivAt f1 (t * Real.cosh t - Real.sinh t) t := fun t ↦ by
    have h := ((hasDerivAt_const t (2 : ℝ)).add
      ((hasDerivAt_id' t).mul (Real.hasDerivAt_sinh t))).sub
      ((Real.hasDerivAt_cosh t).const_mul 2)
    refine h.congr_deriv ?_; ring
  have hf1_mono : MonotoneOn f1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf1_cont.continuousOn
      (fun t _ ↦ (hf1_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hf1_deriv t).deriv]
        exact mul_cosh_sub_sinh_nonneg ht.le
  have hf1_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f1 t := fun t ht ↦ by
    simpa [f1] using hf1_mono self_mem_Ici ht ht
  have hf0_cont : Continuous f0 := by fun_prop
  have hf0_deriv : ∀ t : ℝ, HasDerivAt f0 (f1 t) t := fun t ↦ by
    have h := ((hasDerivAt_id' t).mul ((Real.hasDerivAt_cosh t).add_const 2)).sub
      ((Real.hasDerivAt_sinh t).const_mul 3)
    refine h.congr_deriv ?_; simp only [f1]; ring
  have hf0_mono : MonotoneOn f0 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hf0_cont.continuousOn
      (fun t _ ↦ (hf0_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hf0_deriv t).deriv]
        exact hf1_nn t (interior_subset ht)
  simpa [f0] using hf0_mono self_mem_Ici hv hv

private theorem ratio_antitoneOn :
    AntitoneOn (fun u : ℝ ↦ (u * Real.cosh u - Real.sinh u) / Real.sinh u ^ 3) (Ioi 0) := by
  let K : ℝ → ℝ := fun u ↦ (u * Real.cosh u - Real.sinh u) / Real.sinh u ^ 3
  have hK_cont : ContinuousOn K (Ioi 0) :=
    ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ pow_ne_zero 3 (Real.sinh_pos_iff.mpr ht).ne')
  have hK_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt K (-(Real.sinh u ^ 2 / 2 *
        ((2 * u) * (Real.cosh (2 * u) + 2) - 3 * Real.sinh (2 * u))) /
        (Real.sinh u ^ 3) ^ 2) u := fun u hu ↦ by
    have hnum : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (u * Real.sinh u) u := by
      refine (((hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)).sub
        (Real.hasDerivAt_sinh u)).congr_deriv ?_; ring
    have hden : HasDerivAt (fun t : ℝ ↦ Real.sinh t ^ 3)
        (3 * Real.sinh u ^ 2 * Real.cosh u) u := by
      convert (Real.hasDerivAt_sinh u).pow 3 using 1
    have hS_ne : Real.sinh u ≠ 0 := (Real.sinh_pos_iff.mpr hu).ne'
    refine (hnum.div hden (pow_ne_zero 3 hS_ne)).congr_deriv ?_
    have htrig1 : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have htrig2 : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := Real.sinh_two_mul u
    have htrig3 : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
      have h := Real.cosh_two_mul u; linarith [htrig1]
    rw [htrig2, htrig3]
    field_simp [hS_ne]
    rw [show Real.sinh u ^ 2 = Real.cosh u ^ 2 - 1 by linarith [htrig1]]
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) hK_cont
    (fun u hu ↦ by
      rw [interior_Ioi] at hu
      exact (hK_deriv u hu).differentiableAt.differentiableWithinAt)
    fun u hu ↦ ?_
  rw [interior_Ioi] at hu
  rw [(hK_deriv u hu).deriv]
  have hpsi := three_deriv_aux_nonneg (v := 2 * u) (mul_nonneg zero_le_two hu.le)
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (div_nonneg (sq_nonneg _) zero_le_two) hpsi)) (sq_nonneg _)

private theorem sq_arcosh_le_xiUpper_mul_sq_aux {y z θ : ℝ}
    (hy : 0 < y) (hz : 0 < z) (hθ₂ : θ < 1) :
    let u := fun t : ℝ ↦ Real.cosh t * Real.cosh z - Real.sinh t * Real.sinh z * θ
    Real.arcosh (u y) ^ 2 ≤
      (z * (Real.cosh z / Real.sinh z)) * y ^ 2 + z ^ 2 - 2 * y * z * θ := by
  let u : ℝ → ℝ := fun t ↦ Real.cosh t * Real.cosh z - Real.sinh t * Real.sinh z * θ
  let v : ℝ → ℝ := fun t ↦ Real.sinh t * Real.cosh z - Real.cosh t * Real.sinh z * θ
  let h : ℝ → ℝ := fun t ↦ Real.arcosh (u t)
  let q : ℝ → ℝ := fun t ↦ h t * v t / Real.sinh (h t)
  let cz : ℝ := z * (Real.cosh z / Real.sinh z)
  have hu_gt : ∀ t : ℝ, 0 ≤ t → 1 < u t := fun t ht ↦ by
    by_cases htz : t = z
    · have hsub : 1 ≤ Real.cosh (t - z) := Real.one_le_cosh (t - z)
      rw [Real.cosh_sub] at hsub
      have hterm : 0 < Real.sinh t * Real.sinh z * (1 - θ) := by
        rw [htz]
        exact mul_pos (mul_pos (Real.sinh_pos_iff.mpr hz) (Real.sinh_pos_iff.mpr hz))
          (sub_pos.mpr hθ₂)
      dsimp only [u]; linarith
    · have hsub : 1 < Real.cosh (t - z) := Real.one_lt_cosh.mpr (sub_ne_zero.mpr htz)
      rw [Real.cosh_sub] at hsub
      have hterm : 0 ≤ Real.sinh t * Real.sinh z * (1 - θ) :=
        mul_nonneg (mul_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.sinh_pos_iff.mpr hz).le)
          (sub_nonneg.mpr hθ₂.le)
      dsimp only [u]; linarith
  have hh_pos : ∀ t : ℝ, 0 ≤ t → 0 < h t := fun t ht ↦ Real.arcosh_pos (hu_gt t ht)
  have hS_pos : ∀ t : ℝ, 0 ≤ t → 0 < Real.sinh (h t) := fun t ht ↦
    Real.sinh_pos_iff.mpr (hh_pos t ht)
  have hS_sq : ∀ t : ℝ, 0 ≤ t → Real.sinh (h t) ^ 2 = u t ^ 2 - 1 := fun t ht ↦ by
    have htrig := Real.cosh_sq_sub_sinh_sq (h t)
    rw [Real.cosh_arcosh (hu_gt t ht).le] at htrig
    linarith
  have huv_id : ∀ t : ℝ, u t ^ 2 - v t ^ 2 = 1 + (1 - θ ^ 2) * Real.sinh z ^ 2 := fun t ↦ by
    have ht1 : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hz1 : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
    dsimp only [u, v]
    nlinarith [ht1, hz1, mul_self_nonneg (Real.cosh t * Real.sinh z - Real.sinh t * Real.cosh z)]
  have hSV_sq : ∀ t : ℝ, 0 ≤ t → Real.sinh (h t) ^ 2 - v t ^ 2 =
      (1 - θ ^ 2) * Real.sinh z ^ 2 := fun t ht ↦ by
    rw [hS_sq t ht]; linarith [huv_id t]
  have hh_cont : ContinuousOn h (Ici 0) :=
    Real.continuousOn_arcosh.comp (by fun_prop) fun t ht ↦ (hu_gt t ht).le
  have hq_cont : ContinuousOn q (Ici 0) :=
    (hh_cont.mul (Continuous.continuousOn (by fun_prop))).div
      (Real.continuous_sinh.comp_continuousOn hh_cont)
      fun t ht ↦ (hS_pos t ht).ne'
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (v t) t := fun t ↦ by
    have hd := ((Real.hasDerivAt_cosh t).mul_const (Real.cosh z)).sub
      (((Real.hasDerivAt_sinh t).mul_const (Real.sinh z)).mul_const θ)
    exact hd.congr_deriv rfl
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (u t) t := fun t ↦ by
    have hd := ((Real.hasDerivAt_sinh t).mul_const (Real.cosh z)).sub
      (((Real.hasDerivAt_cosh t).mul_const (Real.sinh z)).mul_const θ)
    exact hd.congr_deriv rfl
  have hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (v t / Real.sinh (h t)) t := fun t ht ↦ by
    have har := Real.hasDerivAt_arcosh (hu_gt t ht.le)
    rw [← Real.sinh_arcosh (hu_gt t ht.le).le] at har
    exact (har.comp t (hu_deriv t)).congr_deriv (inv_mul_eq_div _ _)
  have hq_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt q
        (1 + (1 - θ ^ 2) * Real.sinh z ^ 2 *
          ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3)) t := fun t ht ↦ by
    have hs_d : HasDerivAt (fun s : ℝ ↦ Real.sinh (h s))
        (u t * (v t / Real.sinh (h t))) t := by
      have hd := (Real.hasDerivAt_sinh (h t)).comp t (hh_deriv t ht)
      rwa [Real.cosh_arcosh (hu_gt t ht.le).le] at hd
    have hq_d := ((hh_deriv t ht).mul (hv_deriv t)).div hs_d (hS_pos t ht.le).ne'
    refine hq_d.congr_deriv ?_
    have hSne : Real.sinh (h t) ≠ 0 := (hS_pos t ht.le).ne'
    have hC : Real.cosh (h t) = u t := Real.cosh_arcosh (hu_gt t ht.le).le
    have hSV := hSV_sq t ht.le
    dsimp only [Pi.mul_apply]
    rw [hC]
    field_simp [hSne]
    rw [← hSV]
    ring
  have hq'_le : ∀ t ∈ Ioi (0 : ℝ),
      1 + (1 - θ ^ 2) * Real.sinh z ^ 2 *
        ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3) ≤ cz := fun t ht ↦ by
    have h1θ_le : 1 - θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ]
    have hSpos : 0 < Real.sinh (h t) := hS_pos t ht.le
    have hSzpos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
    rcases le_or_gt (h t) z with hle | hlt
    · have hratio_le : h t * (Real.cosh (h t) / Real.sinh (h t)) ≤ cz := by
        have hxi := xiUpper_le_of_le (κ := -1) (hh_pos t ht.le).le hle
        rw [xiUpper_of_neg (by norm_num : (-1 : ℝ) < 0) (hh_pos t ht.le).ne',
          xiUpper_of_neg (by norm_num : (-1 : ℝ) < 0) hz.ne',
          TauCeti.curvatureCotangent_of_neg (by norm_num : (-1 : ℝ) < 0),
          TauCeti.curvatureCotangent_of_neg (by norm_num : (-1 : ℝ) < 0)] at hxi
        simpa using hxi
      have hfrac_le : (1 - θ ^ 2) * Real.sinh z ^ 2 / Real.sinh (h t) ^ 2 ≤ 1 := by
        rw [← hSV_sq t ht.le]
        exact (div_le_one (pow_pos hSpos 2)).mpr (by linarith [sq_nonneg (v t)])
      have hcoef : (1 - θ ^ 2) * Real.sinh z ^ 2 *
          ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3) ≤
          h t * (Real.cosh (h t) / Real.sinh (h t)) - 1 := by
        have hid1 : (1 - θ ^ 2) * Real.sinh z ^ 2 *
            ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3) =
            ((1 - θ ^ 2) * Real.sinh z ^ 2 / Real.sinh (h t) ^ 2) *
              (h t * (Real.cosh (h t) / Real.sinh (h t)) - 1) := by
          field_simp [hSpos.ne']
        have hid2 : 0 ≤ h t * (Real.cosh (h t) / Real.sinh (h t)) - 1 := by
          rw [sub_nonneg]; exact one_le_mul_coth (hh_pos t ht.le)
        rw [hid1]
        nlinarith [mul_le_mul_of_nonneg_right hfrac_le hid2]
      linarith
    · have hK_le := ratio_antitoneOn (mem_Ioi.mpr hz) (mem_Ioi.mpr (hz.trans hlt)) hlt.le
      have hK_nn : 0 ≤ (h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3 :=
        div_nonneg (mul_cosh_sub_sinh_nonneg (hh_pos t ht.le).le) (pow_pos hSpos 3).le
      have hprod : (1 - θ ^ 2) * Real.sinh z ^ 2 *
          ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3) ≤
          Real.sinh z ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3) := by
        calc (1 - θ ^ 2) * Real.sinh z ^ 2 *
              ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3)
            ≤ 1 * Real.sinh z ^ 2 *
              ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3) := by
                gcongr
          _ ≤ Real.sinh z ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3) := by
                rw [one_mul]; gcongr
      have hcz_id : 1 + Real.sinh z ^ 2 * ((z * Real.cosh z - Real.sinh z) / Real.sinh z ^ 3) =
          cz := by
        dsimp only [cz]; field_simp [hSzpos.ne']; ring
      linarith
  let F1 : ℝ → ℝ := fun t ↦ 2 * cz * t - 2 * z * θ - 2 * q t
  let F : ℝ → ℝ := fun t ↦ cz * t ^ 2 + z ^ 2 - 2 * t * z * θ - h t ^ 2
  have hF1_cont : ContinuousOn F1 (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).sub (hq_cont.const_mul 2)
  have hF1_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F1
      (2 * (cz - (1 + (1 - θ ^ 2) * Real.sinh z ^ 2 *
        ((h t * Real.cosh (h t) - Real.sinh (h t)) / Real.sinh (h t) ^ 3)))) t := fun t ht ↦ by
    have hd := (((hasDerivAt_id' t).const_mul (2 * cz)).sub_const (2 * z * θ)).sub
      ((hq_deriv t ht).const_mul 2)
    refine hd.congr_deriv ?_; ring
  have hF1_mono : MonotoneOn F1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hF1_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hF1_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hF1_deriv t ht).deriv]
        linarith [hq'_le t ht]
  have hF1_zero : F1 0 = 0 := by
    have hu0 : u 0 = Real.cosh z := by simp [u]
    have hh0 : h 0 = z := by dsimp only [h]; rw [hu0, Real.arcosh_cosh hz.le]
    have hv0 : v 0 = -Real.sinh z * θ := by simp [v]
    have hq0 : q 0 = -z * θ := by
      dsimp only [q]; rw [hh0, hv0]; field_simp [(Real.sinh_pos_iff.mpr hz).ne']
    dsimp only [F1]; rw [hq0]; ring
  have hF1_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ F1 t := fun t ht ↦
    hF1_zero ▸ hF1_mono self_mem_Ici ht ht
  have hF_cont : ContinuousOn F (Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).sub (hh_cont.pow 2)
  have hF_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F (F1 t) t := fun t ht ↦ by
    have hd := ((((hasDerivAt_pow 2 t).const_mul cz).add_const (z ^ 2)).sub
      ((((hasDerivAt_id' t).const_mul 2).mul_const z).mul_const θ)).sub
      ((hh_deriv t ht).pow 2)
    convert hd using 1
    dsimp only [F1, q]
    have hSne : Real.sinh (h t) ≠ 0 := (hS_pos t ht.le).ne'
    field_simp [hSne]
    ring
  have hF_mono : MonotoneOn F (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hF_cont
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hF_deriv t ht).deriv]
        exact hF1_nn t (Ioi_subset_Ici_self ht)
  have hF_zero : F 0 = 0 := by
    have hh0 : h 0 = z := by
      dsimp only [h]; rw [show u 0 = Real.cosh z by simp [u], Real.arcosh_cosh hz.le]
    dsimp only [F]; rw [hh0]; ring
  have hFy := hF_mono self_mem_Ici hy.le hy.le
  rw [hF_zero] at hFy
  dsimp only [F, h, cz] at hFy
  linarith

/-- **Scalar hyperbolic law-of-cosines quadratic bound.** If `x ≥ 0`, `y ≥ 0`, `z > 0`,
`θ ≤ 1`, and `cosh x ≤ cosh y * cosh z - sinh y * sinh z * θ`, then
`x ^ 2 ≤ (z * (cosh z / sinh z)) * y ^ 2 + z ^ 2 - 2 * y * z * θ`. -/
theorem sq_arcosh_le_xiUpper_mul_sq {x y z θ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 < z) (hθ₂ : θ ≤ 1)
    (hcosh : Real.cosh x ≤ Real.cosh y * Real.cosh z - Real.sinh y * Real.sinh z * θ) :
    x ^ 2 ≤ (z * (Real.cosh z / Real.sinh z)) * y ^ 2 + z ^ 2 - 2 * y * z * θ := by
  have hcz : 1 ≤ z * (Real.cosh z / Real.sinh z) := one_le_mul_coth hz
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hcosh ⊢
    have hle : x ≤ z := by
      have := Real.cosh_le_cosh.mp hcosh
      rwa [abs_of_nonneg hx, abs_of_pos hz] at this
    exact sq_le_sq' (by linarith) hle
  · rcases eq_or_lt_of_le hθ₂ with rfl | hθ₂_lt
    · have hsub : Real.cosh x ≤ Real.cosh (y - z) := by
        rw [Real.cosh_sub]; linarith
      have hle : x ≤ |y - z| := by
        have := Real.cosh_le_cosh.mp hsub
        rwa [abs_of_nonneg hx] at this
      have hsq : x ^ 2 ≤ (y - z) ^ 2 := by
        rw [← sq_abs (y - z)]
        exact sq_le_sq' (by linarith [abs_nonneg (y - z)]) hle
      nlinarith [sq_nonneg y]
    · have hu_gt : 1 < Real.cosh y * Real.cosh z - Real.sinh y * Real.sinh z * θ := by
        have hsub : 1 ≤ Real.cosh (y - z) := Real.one_le_cosh _
        rw [Real.cosh_sub] at hsub
        have hterm : 0 < Real.sinh y * Real.sinh z * (1 - θ) :=
          mul_pos (mul_pos (Real.sinh_pos_iff.mpr hy_pos) (Real.sinh_pos_iff.mpr hz))
            (sub_pos.mpr hθ₂_lt)
        linarith
      have hle_ar : x ≤ Real.arcosh
          (Real.cosh y * Real.cosh z - Real.sinh y * Real.sinh z * θ) := by
        rw [← Real.arcosh_cosh hx]
        exact (Real.arcosh_le_arcosh (Real.cosh_pos x) (zero_lt_one.trans hu_gt)).mpr hcosh
      have hsq : x ^ 2 ≤ Real.arcosh
          (Real.cosh y * Real.cosh z - Real.sinh y * Real.sinh z * θ) ^ 2 :=
        sq_le_sq' (by linarith [Real.arcosh_nonneg hu_gt.le]) hle_ar
      exact hsq.trans (sq_arcosh_le_xiUpper_mul_sq_aux hy_pos hz hθ₂_lt)

end RiemannianComparison

end

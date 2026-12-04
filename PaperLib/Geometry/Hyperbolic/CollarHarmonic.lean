/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic Collar Parameters, Convex Radial Barriers, and Compact-Fiber Translation Bounds

Exact hyperbolic collar parameters (Keen–Buser transverse collar length, collar period, angular
cutoff, general and universal boundary cuff perimeters), one-dimensional convex radial collar
barrier and two-sided maximum-principle ball estimates, and compact-fiber orbit translation bounds
for continuous class functions under isometric group actions on proper metric spaces.

## Main declarations

- `UpperHalfPlane.collarTransverseLength`, `UpperHalfPlane.collarPeriod`,
  `UpperHalfPlane.collarAngle`, `UpperHalfPlane.collarPerimeter`,
  `UpperHalfPlane.universalCollarPerimeter`: exact analytic collar parameters for a simple closed
  geodesic of length `ℓ`.
- `UpperHalfPlane.collarTransverseLength_pos`, `UpperHalfPlane.strictAntiOn_collarTransverseLength`,
  `UpperHalfPlane.tendsto_collarTransverseLength_nhdsGT_zero`,
  `UpperHalfPlane.tendsto_collarTransverseLength_atTop`,
  `UpperHalfPlane.collarAngle_pos_and_lt_pi_div_two`,
  `UpperHalfPlane.collarPerimeter_collarAngle_eq_universalCollarPerimeter`,
  `UpperHalfPlane.tendsto_universalCollarPerimeter_nhdsGT_zero`: positivity, strict antitone decay,
  asymptotic boundary limits, acute angular range, universal perimeter identity, and cusp shrinkage.
- `UpperHalfPlane.convex_half_collar_upper_bound`,
  `UpperHalfPlane.convex_half_collar_lt_bound`,
  `UpperHalfPlane.convex_right_half_collar_upper_bound`,
  `UpperHalfPlane.convex_right_half_collar_lt_bound`,
  `UpperHalfPlane.two_sided_collar_ball_bound`,
  `UpperHalfPlane.two_sided_collar_ball_bound_of_convex`: one-dimensional convex radial barrier
  estimates on `[θ₀, π / 2]` and `[π / 2, π - θ₀]` and two-sided collar maximum-principle ball
  bounds `< (C + π) / 2`.
- `Metric.isCompact_orbit_closedBall_preimage`,
  `Metric.exists_norm_classFunction_le_of_dist_smul_le`,
  `Metric.PoincareHalfSpace.exists_norm_classFunction_sl2r_le_of_dist_smul_le`,
  `Metric.PoincareHalfSpace.exists_abs_trace_sl2r_le_of_dist_smul_le`: compact-fiber orbit
  translation bounds for continuous class functions on proper metric spaces and concrete
  `SL(2, ℝ)` trace bounds on `Metric.PoincareHalfSpace ℝ`.
- `UpperHalfPlane.collar_parameters_one_witness`,
  `UpperHalfPlane.quadratic_convex_barrier_tightness_witness`,
  `Metric.PoincareHalfSpace.sl2r_translation_trace_witness`: domain-authentic `[Nontrivial]`
  witnesses establishing concrete collar bounds at `ℓ = 1`, tightness of `(C + π) / 2` along
  quadratic convex barriers, and explicit `SL(2, ℝ)` translation-trace bounds via
  `Metric.PoincareHalfSpace ℝ`.
-/

public section

open Filter Metric Set
open scoped Topology MatrixGroups

namespace UpperHalfPlane

/-! ### Part 1: Exact hyperbolic collar parameters and asymptotic limits -/

/-- Transverse hyperbolic length `F(ℓ) = log ((exp (ℓ / 2) + 1) / (exp (ℓ / 2) - 1))` of the
universal Keen–Buser collar around a simple closed geodesic of length `ℓ`. -/
noncomputable def collarTransverseLength (ℓ : ℝ) : ℝ :=
  Real.log ((Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1))

/-- Explicit logarithmic formula for `UpperHalfPlane.collarTransverseLength`. -/
theorem collarTransverseLength_def (ℓ : ℝ) :
    collarTransverseLength ℓ = Real.log ((Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1)) :=
  (rfl)

/-- Multiplicative dilation period `r₀ = exp ℓ` of a hyperbolic collar around a closed geodesic of
length `ℓ` in upper half-plane polar coordinates. -/
noncomputable def collarPeriod (ℓ : ℝ) : ℝ :=
  Real.exp ℓ

/-- Explicit exponential formula for `UpperHalfPlane.collarPeriod`. -/
theorem collarPeriod_def (ℓ : ℝ) : collarPeriod ℓ = Real.exp ℓ :=
  (rfl)

/-- At `ℓ = 0`, `collarPeriod 0 = 1`. -/
@[simp, grind =] theorem collarPeriod_zero : collarPeriod 0 = 1 := by
  rw [collarPeriod_def, Real.exp_zero]

/-- For every `ℓ > 0`, the collar dilation period satisfies `1 < collarPeriod ℓ`. -/
theorem one_lt_collarPeriod {ℓ : ℝ} (hℓ : 0 < ℓ) : 1 < collarPeriod ℓ := by
  rw [collarPeriod_def]
  exact Real.one_lt_exp_iff.mpr hℓ

/-- Polar angular boundary cutoff `θ₀(ℓ) = arccos (exp (-ℓ / 2))` of the universal hyperbolic
collar around a simple closed geodesic of length `ℓ`. -/
noncomputable def collarAngle (ℓ : ℝ) : ℝ :=
  Real.arccos (Real.exp (-(ℓ / 2)))

/-- Explicit inverse-cosine formula for `UpperHalfPlane.collarAngle`. -/
theorem collarAngle_def (ℓ : ℝ) : collarAngle ℓ = Real.arccos (Real.exp (-(ℓ / 2))) :=
  (rfl)

/-- At `ℓ = 0`, `collarAngle 0 = 0`. -/
@[simp, grind =] theorem collarAngle_zero : collarAngle 0 = 0 := by
  rw [collarAngle_def, zero_div, neg_zero, Real.exp_zero, Real.arccos_one]

/-- Hyperbolic perimeter `ℓ / sin θ₀` of a boundary component of a collar with core geodesic length
`ℓ` and polar angular cutoff `θ₀`. -/
noncomputable def collarPerimeter (ℓ θ₀ : ℝ) : ℝ :=
  ℓ / Real.sin θ₀

/-- Explicit quotient formula for `UpperHalfPlane.collarPerimeter`. -/
theorem collarPerimeter_def (ℓ θ₀ : ℝ) : collarPerimeter ℓ θ₀ = ℓ / Real.sin θ₀ :=
  (rfl)

/-- At `θ₀ = π / 2`, the collar boundary perimeter reduces to the core geodesic length `ℓ`. -/
@[simp, grind =] theorem collarPerimeter_pi_div_two (ℓ : ℝ) :
    collarPerimeter ℓ (Real.pi / 2) = ℓ := by
  rw [collarPerimeter_def, Real.sin_pi_div_two, div_one]

/-- Boundary component perimeter `ℓ / √(1 - exp (-ℓ))` of the universal hyperbolic collar around a
simple closed geodesic of length `ℓ`. -/
noncomputable def universalCollarPerimeter (ℓ : ℝ) : ℝ :=
  ℓ / Real.sqrt (1 - Real.exp (-ℓ))

/-- Explicit formula for `UpperHalfPlane.universalCollarPerimeter`. -/
theorem universalCollarPerimeter_def (ℓ : ℝ) :
    universalCollarPerimeter ℓ = ℓ / Real.sqrt (1 - Real.exp (-ℓ)) :=
  (rfl)

/-- At `ℓ = 0`, `universalCollarPerimeter 0 = 0`. -/
@[simp, grind =] theorem universalCollarPerimeter_zero : universalCollarPerimeter 0 = 0 := by
  rw [universalCollarPerimeter_def, zero_div]

private lemma one_lt_collarRatio {ℓ : ℝ} (hℓ : 0 < ℓ) :
    1 < (Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1) := by
  have hexp : 1 < Real.exp (ℓ / 2) := Real.one_lt_exp_iff.mpr (half_pos hℓ)
  have hden : 0 < Real.exp (ℓ / 2) - 1 := sub_pos.mpr hexp
  rw [one_lt_div hden]
  linarith

private lemma collarRatio_eq_one_add {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1) = 1 + 2 / (Real.exp (ℓ / 2) - 1) := by
  have hden : Real.exp (ℓ / 2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hℓ))).ne'
  field_simp [hden]
  ring

/-- For every `ℓ > 0`, the universal collar transverse length `collarTransverseLength ℓ` is
strictly positive. -/
theorem collarTransverseLength_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < collarTransverseLength ℓ := by
  rw [collarTransverseLength_def]
  exact Real.log_pos (one_lt_collarRatio hℓ)

/-- `collarTransverseLength` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_collarTransverseLength : StrictAntiOn collarTransverseLength (Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hy0 : 0 < y := mem_Ioi.mp hy
  have hx_den : 0 < Real.exp (x / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hx0))
  have hexp_lt : Real.exp (x / 2) - 1 < Real.exp (y / 2) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hxy zero_lt_two)) 1
  have hdiv_lt : 2 / (Real.exp (y / 2) - 1) < 2 / (Real.exp (x / 2) - 1) :=
    div_lt_div_of_pos_left zero_lt_two hx_den hexp_lt
  have hrat_lt :
      (Real.exp (y / 2) + 1) / (Real.exp (y / 2) - 1) <
        (Real.exp (x / 2) + 1) / (Real.exp (x / 2) - 1) := by
    rw [collarRatio_eq_one_add hx0, collarRatio_eq_one_add hy0]
    linarith
  rw [collarTransverseLength_def, collarTransverseLength_def]
  exact Real.log_lt_log (lt_trans zero_lt_one (one_lt_collarRatio hy0)) hrat_lt

/-- As `ℓ → 0⁺`, the universal collar transverse length diverges to `+∞`. -/
theorem tendsto_collarTransverseLength_nhdsGT_zero :
    Tendsto collarTransverseLength (𝓝[>] 0) atTop := by
  have hsub_zero : Tendsto (fun ℓ : ℝ ↦ Real.exp (ℓ / 2) - 1) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun ℓ : ℝ ↦ Real.exp (ℓ / 2) - 1) := by fun_prop
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using ht
  have hsub_pos : ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), 0 < Real.exp (ℓ / 2) - 1 := by
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos (mem_Ioi.mp hℓ)))
  have hsub_nhdsGT : Tendsto (fun ℓ : ℝ ↦ Real.exp (ℓ / 2) - 1) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_zero, hsub_pos⟩
  have hinv : Tendsto (fun ℓ : ℝ ↦ (Real.exp (ℓ / 2) - 1)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_nhdsGT
  have htwo_div : Tendsto (fun ℓ : ℝ ↦ 2 / (Real.exp (ℓ / 2) - 1)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop zero_lt_two hinv
  have hrat_atTop :
      Tendsto (fun ℓ : ℝ ↦ (Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1)) (𝓝[>] 0) atTop := by
    refine (tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (1 : ℝ) htwo_div).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    exact (collarRatio_eq_one_add (mem_Ioi.mp hℓ)).symm
  have hlog := Real.tendsto_log_atTop.comp hrat_atTop
  exact hlog.congr fun ℓ ↦ (collarTransverseLength_def ℓ).symm

/-- As `ℓ → +∞`, the universal collar transverse length converges to `0`. -/
theorem tendsto_collarTransverseLength_atTop :
    Tendsto collarTransverseLength atTop (𝓝 0) := by
  have hexp_atTop : Tendsto (fun ℓ : ℝ ↦ Real.exp (ℓ / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)
  have hsub_atTop : Tendsto (fun ℓ : ℝ ↦ Real.exp (ℓ / 2) - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) hexp_atTop
  have htwo_div : Tendsto (fun ℓ : ℝ ↦ 2 / (Real.exp (ℓ / 2) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub_atTop
  have hrat_one :
      Tendsto (fun ℓ : ℝ ↦ (Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun ℓ : ℝ ↦ 1 + 2 / (Real.exp (ℓ / 2) - 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add htwo_div
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    exact (collarRatio_eq_one_add hℓ).symm
  have hlog : Tendsto (Real.log ∘ fun ℓ : ℝ ↦ (Real.exp (ℓ / 2) + 1) / (Real.exp (ℓ / 2) - 1))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hrat_one
  rw [Real.log_one] at hlog
  exact hlog.congr fun ℓ ↦ (collarTransverseLength_def ℓ).symm

/-- For every `ℓ > 0`, the universal collar angle lies strictly in the acute interval
`(0, π / 2)`. -/
theorem collarAngle_pos_and_lt_pi_div_two {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 < collarAngle ℓ ∧ collarAngle ℓ < Real.pi / 2 := by
  have hexp_lt_one : Real.exp (-(ℓ / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (half_pos hℓ))
  have hexp_pos : 0 < Real.exp (-(ℓ / 2)) := Real.exp_pos _
  rw [collarAngle_def]
  refine ⟨?_, ?_⟩
  · rw [Real.arccos_pos]
    exact hexp_lt_one
  · rw [Real.arccos_lt_pi_div_two]
    exact hexp_pos

/-- Exact sine of `collarAngle ℓ`: `sin (collarAngle ℓ) = √(1 - exp (-ℓ))`. -/
theorem sin_collarAngle (ℓ : ℝ) :
    Real.sin (collarAngle ℓ) = Real.sqrt (1 - Real.exp (-ℓ)) := by
  rw [collarAngle_def, Real.sin_arccos]
  congr 2
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Evaluating `collarPerimeter ℓ` at `collarAngle ℓ` recovers `universalCollarPerimeter ℓ` for all
`ℓ > 0` (with positive denominator `sin (collarAngle ℓ) > 0`). -/
theorem collarPerimeter_collarAngle_eq_universalCollarPerimeter {ℓ : ℝ} (hℓ : 0 < ℓ) :
    collarPerimeter ℓ (collarAngle ℓ) = universalCollarPerimeter ℓ := by
  have hpos : 0 < Real.sin (collarAngle ℓ) :=
    Real.sin_pos_of_pos_of_lt_pi (collarAngle_pos_and_lt_pi_div_two hℓ).1
      (lt_trans (collarAngle_pos_and_lt_pi_div_two hℓ).2 (half_lt_self Real.pi_pos))
  apply mul_right_cancel₀ hpos.ne'
  rw [collarPerimeter_def, div_mul_cancel₀ ℓ hpos.ne', universalCollarPerimeter_def,
    sin_collarAngle ℓ]
  rw [sin_collarAngle ℓ] at hpos
  exact (div_mul_cancel₀ ℓ hpos.ne').symm

/-- For every `ℓ > 0`, `universalCollarPerimeter ℓ` is strictly positive. -/
theorem universalCollarPerimeter_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < universalCollarPerimeter ℓ := by
  have hexp : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hℓ)
  rw [universalCollarPerimeter_def]
  exact div_pos hℓ (Real.sqrt_pos.mpr (sub_pos.mpr hexp))

/-- As `ℓ → 0⁺`, the boundary perimeter `universalCollarPerimeter ℓ = ℓ / √(1 - exp (-ℓ))` of the
universal collar converges to `0`. -/
theorem tendsto_universalCollarPerimeter_nhdsGT_zero :
    Tendsto universalCollarPerimeter (𝓝[>] 0) (𝓝 0) := by
  have hexp_deriv : HasDerivAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have hslope_pos : Tendsto (fun t : ℝ ↦ (Real.exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
    have hs := hexp_deriv.tendsto_slope_zero_right
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at hs
    exact hs.congr fun t ↦ by rw [inv_mul_eq_div]
  have hslope_gt : Tendsto (fun ℓ : ℝ ↦ (1 - Real.exp (-ℓ)) / ℓ) (𝓝[>] 0) (𝓝 1) := by
    have hexp_pos : Tendsto Real.exp (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    have hq := hslope_pos.div hexp_pos one_ne_zero
    rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
    have hℓ_ne : ℓ ≠ 0 := (mem_Ioi.mp hℓ).ne'
    have hexp_ne : Real.exp ℓ ≠ 0 := (Real.exp_pos ℓ).ne'
    change ((Real.exp ℓ - 1) / ℓ) / Real.exp ℓ = (1 - Real.exp (-ℓ)) / ℓ
    rw [Real.exp_neg]
    field_simp [hℓ_ne, hexp_ne]
  have hid : Tendsto (fun ℓ : ℝ ↦ ℓ) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun ℓ : ℝ ↦ ℓ / ((1 - Real.exp (-ℓ)) / ℓ)) (𝓝[>] 0) (𝓝 0) := by
    have hp := hid.div hslope_gt one_ne_zero
    rw [zero_div] at hp
    exact hp.congr fun ℓ ↦ rfl
  have hsqrt : Tendsto (fun ℓ : ℝ ↦ Real.sqrt (ℓ / ((1 - Real.exp (-ℓ)) / ℓ))) (𝓝[>] 0) (𝓝 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hprod
    rw [Real.sqrt_zero] at hsq
    exact hsq.congr fun ℓ ↦ rfl
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ
  have hℓ_pos : 0 < ℓ := mem_Ioi.mp hℓ
  rw [universalCollarPerimeter_def, div_div_eq_mul_div, ← sq,
    Real.sqrt_div (sq_nonneg ℓ), Real.sqrt_sq hℓ_pos.le]

/-! ### Part 2: 1D convex radial collar maximum principle & two-sided collar ball bound -/

/-- One-dimensional convex radial half-collar barrier inequality on `[θ₀, π / 2]`: if `dMax` is
convex on `Icc θ₀ (π / 2)`, satisfies `dMax θ₀ ≤ C / 2` on the boundary circle, and satisfies the
midpoint contraction slope bound `(dMax (π / 2) - dMax θ) / (π / 2 - θ) ≤ 1` for all
`θ ∈ Ico θ₀ (π / 2)`, then `dMax θ ≤ C / 2 + (θ - θ₀)` for every `θ ∈ Icc θ₀ (π / 2)`. -/
theorem convex_half_collar_upper_bound {θ₀ C : ℝ} {dMax : ℝ → ℝ}
    (hθ₀_lt : θ₀ < Real.pi / 2)
    (hconv : ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) dMax)
    (hbdry : dMax θ₀ ≤ C / 2)
    (hmid : ∀ θ ∈ Ico θ₀ (Real.pi / 2),
      (dMax (Real.pi / 2) - dMax θ) / (Real.pi / 2 - θ) ≤ 1) :
    ∀ θ ∈ Icc θ₀ (Real.pi / 2), dMax θ ≤ C / 2 + (θ - θ₀) := by
  intro θ hθ
  rcases hθ with ⟨hθ_lo, hθ_hi⟩
  rcases eq_or_lt_of_le hθ_lo with rfl | hθ_gt
  · linarith
  · rcases eq_or_lt_of_le hθ_hi with rfl | hθ_lt_pi
    · have hslope := hmid θ₀ ⟨le_rfl, hθ₀_lt⟩
      have hpos : 0 < Real.pi / 2 - θ₀ := sub_pos.mpr hθ₀_lt
      have hdiff : dMax (Real.pi / 2) - dMax θ₀ ≤ Real.pi / 2 - θ₀ := by
        simpa using (div_le_one hpos).mp hslope
      linarith
    · have hadj := hconv.slope_mono_adjacent (left_mem_Icc.mpr hθ₀_lt.le)
        (right_mem_Icc.mpr hθ₀_lt.le) hθ_gt hθ_lt_pi
      have hright := hmid θ ⟨hθ_lo, hθ_lt_pi⟩
      have hleft_le : (dMax θ - dMax θ₀) / (θ - θ₀) ≤ 1 := hadj.trans hright
      have hpos : 0 < θ - θ₀ := sub_pos.mpr hθ_gt
      have hdiff : dMax θ - dMax θ₀ ≤ θ - θ₀ := by
        simpa using (div_le_one hpos).mp hleft_le
      linarith

/-- Strict half-collar ball bound `< (C + π) / 2` on `[θ₀, π / 2]` for `0 < θ₀ < π / 2` and
`C ≥ 0`. -/
theorem convex_half_collar_lt_bound {θ₀ C : ℝ} {dMax : ℝ → ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) (hC : 0 ≤ C)
    (hconv : ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) dMax)
    (hbdry : dMax θ₀ ≤ C / 2)
    (hmid : ∀ θ ∈ Ico θ₀ (Real.pi / 2),
      (dMax (Real.pi / 2) - dMax θ) / (Real.pi / 2 - θ) ≤ 1) :
    ∀ θ ∈ Icc θ₀ (Real.pi / 2), dMax θ < (C + Real.pi) / 2 ∧ 0 < (C + Real.pi) / 2 := by
  intro θ hθ
  have hle := convex_half_collar_upper_bound hθ₀_lt hconv hbdry hmid θ hθ
  have hstrict : C / 2 + (θ - θ₀) < (C + Real.pi) / 2 := by linarith [hθ₀_pos, hθ.2]
  have hpos : 0 < (C + Real.pi) / 2 := div_pos (add_pos_of_nonneg_of_pos hC Real.pi_pos) zero_lt_two
  exact ⟨hle.trans_lt hstrict, hpos⟩

/-- Symmetric one-dimensional convex radial barrier inequality on the complementary half-collar
`[π / 2, π - θ₀]`: if `dMax` is convex on `Icc (π / 2) (π - θ₀)`, satisfies
`dMax (π - θ₀) ≤ C / 2`, and satisfies the reflected midpoint contraction bound
`(dMax (π / 2) - dMax θ) / (θ - π / 2) ≤ 1` for all `θ ∈ Ioc (π / 2) (π - θ₀)`, then
`dMax θ ≤ C / 2 + ((π - θ₀) - θ)` (and `< (C + π) / 2` when `0 < θ₀`). -/
theorem convex_right_half_collar_upper_bound {θ₀ C : ℝ} {dMax : ℝ → ℝ}
    (hθ₀_lt : θ₀ < Real.pi / 2)
    (hconv : ConvexOn ℝ (Icc (Real.pi / 2) (Real.pi - θ₀)) dMax)
    (hbdry : dMax (Real.pi - θ₀) ≤ C / 2)
    (hmid : ∀ θ ∈ Ioc (Real.pi / 2) (Real.pi - θ₀),
      (dMax (Real.pi / 2) - dMax θ) / (θ - Real.pi / 2) ≤ 1) :
    ∀ θ ∈ Icc (Real.pi / 2) (Real.pi - θ₀), dMax θ ≤ C / 2 + ((Real.pi - θ₀) - θ) := by
  have hconv_refl : ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) (fun φ ↦ dMax (Real.pi - φ)) := by
    have hmap : MapsTo (fun φ : ℝ ↦ Real.pi - φ) (Icc θ₀ (Real.pi / 2))
        (Icc (Real.pi / 2) (Real.pi - θ₀)) := by
      rintro φ ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ Real.pi - AffineMap.id ℝ ℝ
    have hL : ∀ φ : ℝ, L φ = Real.pi - φ := fun φ ↦ rfl
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h := (hconv.comp_affineMap L).2 (show x ∈ L ⁻¹' _ from hmap hx)
      (show y ∈ L ⁻¹' _ from hmap hy) ha hb hab
    simpa [hL] using h
  have hmid_refl : ∀ φ ∈ Ico θ₀ (Real.pi / 2),
      (dMax (Real.pi - Real.pi / 2) - dMax (Real.pi - φ)) / (Real.pi / 2 - φ) ≤ 1 := by
    rintro φ ⟨hφ1, hφ2⟩
    have hmem : Real.pi - φ ∈ Ioc (Real.pi / 2) (Real.pi - θ₀) := ⟨by linarith, by linarith⟩
    have hm := hmid (Real.pi - φ) hmem
    have heq1 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    have heq2 : Real.pi - φ - Real.pi / 2 = Real.pi / 2 - φ := by ring
    rwa [heq1, ← heq2]
  intro θ ⟨hθ1, hθ2⟩
  have hφ_mem : Real.pi - θ ∈ Icc θ₀ (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hub := convex_half_collar_upper_bound hθ₀_lt hconv_refl hbdry hmid_refl (Real.pi - θ) hφ_mem
  have hsub : Real.pi - (Real.pi - θ) = θ := by ring
  rw [hsub] at hub
  linarith

/-- Strict right-half-collar ball bound `< (C + π) / 2` on `[π / 2, π - θ₀]` for
`0 < θ₀ < π / 2`. -/
theorem convex_right_half_collar_lt_bound {θ₀ C : ℝ} {dMax : ℝ → ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2)
    (hconv : ConvexOn ℝ (Icc (Real.pi / 2) (Real.pi - θ₀)) dMax)
    (hbdry : dMax (Real.pi - θ₀) ≤ C / 2)
    (hmid : ∀ θ ∈ Ioc (Real.pi / 2) (Real.pi - θ₀),
      (dMax (Real.pi / 2) - dMax θ) / (θ - Real.pi / 2) ≤ 1) :
    ∀ θ ∈ Icc (Real.pi / 2) (Real.pi - θ₀), dMax θ < (C + Real.pi) / 2 := by
  intro θ hθ
  have hle := convex_right_half_collar_upper_bound hθ₀_lt hconv hbdry hmid θ hθ
  linarith [hθ₀_pos, hθ.1]

/-- Two-sided collar maximum-principle ball bound: if `d : α → ℝ` on a collar `A` with boundary
subset `bdryA ⊆ A` and transverse coordinate `θ : α → ℝ` satisfies `d b ≤ dMax (θ b)` along `bdryA`
with `θ b ∈ Icc θ₀ (π / 2) ∪ Icc (π / 2) (π - θ₀)`, `dMax` is bounded by `< (C + π) / 2` on both
half-intervals `[θ₀, π / 2]` and `[π / 2, π - θ₀]`, and `d` attains its supremum on `bdryA`
(`∀ q ∈ A, ∃ b ∈ bdryA, d q ≤ d b`), then `d q < (C + π) / 2` for every `q ∈ A`. -/
theorem two_sided_collar_ball_bound {α : Type*} {A bdryA : Set α} {d θ : α → ℝ}
    {dMax : ℝ → ℝ} {θ₀ C : ℝ}
    (hbdry_theta : ∀ b ∈ bdryA,
      θ b ∈ Icc θ₀ (Real.pi / 2) ∨ θ b ∈ Icc (Real.pi / 2) (Real.pi - θ₀))
    (hd_le_dMax : ∀ b ∈ bdryA, d b ≤ dMax (θ b))
    (hleft : ∀ t ∈ Icc θ₀ (Real.pi / 2), dMax t < (C + Real.pi) / 2)
    (hright : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - θ₀), dMax t < (C + Real.pi) / 2)
    (hmax : ∀ q ∈ A, ∃ b ∈ bdryA, d q ≤ d b) :
    ∀ q ∈ A, d q < (C + Real.pi) / 2 := by
  intro q hq
  obtain ⟨b, hb_mem, hqb⟩ := hmax q hq
  have hdb : d b ≤ dMax (θ b) := hd_le_dMax b hb_mem
  rcases hbdry_theta b hb_mem with h1 | h2
  · exact (hqb.trans hdb).trans_lt (hleft (θ b) h1)
  · exact (hqb.trans hdb).trans_lt (hright (θ b) h2)

/-- Combined two-sided collar ball bound directly from 1D convexity and midpoint contraction on
both halves `[θ₀, π / 2]` and `[π / 2, π - θ₀]`: if `0 < θ₀ < π / 2`, `C ≥ 0`, `dMax₁` and `dMax₂`
are convex radial upper barriers on the left and right half-collars satisfying the boundary cuff
diameter bounds `≤ C / 2` and midpoint contraction bounds `≤ 1`, and `d : α → ℝ` attains its
maximum over `A` on `bdryA` where `θ b ∈ Icc θ₀ (π - θ₀)` and `d b` is controlled by `dMax₁` on
`[θ₀, π / 2]` and `dMax₂` on `[π / 2, π - θ₀]`, then `∀ q ∈ A, d q < (C + π) / 2`. -/
theorem two_sided_collar_ball_bound_of_convex {α : Type*} {A bdryA : Set α} {d θ : α → ℝ}
    {dMax₁ dMax₂ : ℝ → ℝ} {θ₀ C : ℝ}
    (hθ₀_pos : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi / 2) (hC : 0 ≤ C)
    (hconv₁ : ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) dMax₁)
    (hbdry₁ : dMax₁ θ₀ ≤ C / 2)
    (hmid₁ : ∀ t ∈ Ico θ₀ (Real.pi / 2),
      (dMax₁ (Real.pi / 2) - dMax₁ t) / (Real.pi / 2 - t) ≤ 1)
    (hconv₂ : ConvexOn ℝ (Icc (Real.pi / 2) (Real.pi - θ₀)) dMax₂)
    (hbdry₂ : dMax₂ (Real.pi - θ₀) ≤ C / 2)
    (hmid₂ : ∀ t ∈ Ioc (Real.pi / 2) (Real.pi - θ₀),
      (dMax₂ (Real.pi / 2) - dMax₂ t) / (t - Real.pi / 2) ≤ 1)
    (hbdry_theta : ∀ b ∈ bdryA, θ b ∈ Icc θ₀ (Real.pi - θ₀))
    (hd_le : ∀ b ∈ bdryA,
      (θ b ≤ Real.pi / 2 → d b ≤ dMax₁ (θ b)) ∧ (Real.pi / 2 < θ b → d b ≤ dMax₂ (θ b)))
    (hmax : ∀ q ∈ A, ∃ b ∈ bdryA, d q ≤ d b) :
    ∀ q ∈ A, d q < (C + Real.pi) / 2 ∧ 0 < (C + Real.pi) / 2 := by
  have hpos : 0 < (C + Real.pi) / 2 := div_pos (add_pos_of_nonneg_of_pos hC Real.pi_pos) zero_lt_two
  intro q hq
  obtain ⟨b, hb_mem, hqb⟩ := hmax q hq
  rcases hbdry_theta b hb_mem with ⟨hb_lo, hb_hi⟩
  by_cases hhalf : θ b ≤ Real.pi / 2
  · have hlt := convex_half_collar_lt_bound hθ₀_pos hθ₀_lt hC hconv₁ hbdry₁ hmid₁
      (θ b) ⟨hb_lo, hhalf⟩
    exact ⟨(hqb.trans ((hd_le b hb_mem).1 hhalf)).trans_lt hlt.1, hpos⟩
  · push Not at hhalf
    have hlt := convex_right_half_collar_lt_bound hθ₀_pos hθ₀_lt hconv₂ hbdry₂ hmid₂
      (θ b) ⟨hhalf.le, hb_hi⟩
    exact ⟨(hqb.trans ((hd_le b hb_mem).2 hhalf)).trans_lt hlt, hpos⟩

end UpperHalfPlane

/-! ### Part 3: Compact-fiber orbit translation bound -/

namespace Metric

/-- In a proper metric space `D` equipped with a group action whose orbit map `k ↦ k • x₀` has
compact preimages of compact sets, the bounded-displacement subset
`{k : G | dist x₀ (k • x₀) ≤ M}` is compact for every `M : ℝ`. -/
theorem isCompact_orbit_closedBall_preimage {G D : Type*} [TopologicalSpace G]
    [PseudoMetricSpace D] [ProperSpace D] [SMul G D] (x₀ : D)
    (hproper : ∀ K : Set D, IsCompact K → IsCompact {k : G | k • x₀ ∈ K}) (M : ℝ) :
    IsCompact {k : G | dist x₀ (k • x₀) ≤ M} := by
  have hcb : IsCompact (closedBall x₀ M) := isCompact_closedBall x₀ M
  have hcomp := hproper (closedBall x₀ M) hcb
  have heq : {k : G | k • x₀ ∈ closedBall x₀ M} = {k : G | dist x₀ (k • x₀) ≤ M} := by
    ext k
    simp [mem_closedBall, dist_comm]
  rwa [heq] at hcomp

/-- Compact-fiber orbit translation bound: let `G` be a topological group acting isometrically on a
proper metric space `D` such that for a basepoint `x₀ : D`, the orbit map `g ↦ g • x₀` is
surjective and has compact preimages of compact sets. Then for every continuous
conjugation-invariant function `τ : G → E` into a seminormed group `E` (in particular, `E = ℂ`) and
every `M ≥ 0`, there exists `N ≥ 0` depending only on `(G, D, x₀, τ, M)` such that `‖τ g‖ ≤ N`
whenever `dist x (g • x) ≤ M` for some `x : D`. -/
theorem exists_norm_classFunction_le_of_dist_smul_le {G D E : Type*}
    [Group G] [TopologicalSpace G] [MetricSpace D] [ProperSpace D]
    [MulAction G D] [IsIsometricSMul G D] [SeminormedAddCommGroup E]
    (x₀ : D) (hsurj : Function.Surjective (fun g : G ↦ g • x₀))
    (hproper : ∀ K : Set D, IsCompact K → IsCompact {k : G | k • x₀ ∈ K})
    {τ : G → E} (hcont : Continuous τ) (hconj : ∀ h g : G, τ (h⁻¹ * g * h) = τ g)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ g : G, (∃ x : D, dist x (g • x) ≤ M) → ‖τ g‖ ≤ N := by
  let S : Set G := {k : G | dist x₀ (k • x₀) ≤ M}
  have hS_comp : IsCompact S := isCompact_orbit_closedBall_preimage x₀ hproper M
  have hS_ne : S.Nonempty := ⟨1, by simpa [S, one_smul, dist_self] using hM⟩
  have hnorm_cont : ContinuousOn (fun k : G ↦ ‖τ k‖) S := hcont.norm.continuousOn
  obtain ⟨k₀, -, hk₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hnorm_cont
  refine ⟨‖τ k₀‖, norm_nonneg (τ k₀), fun g ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨h, rfl⟩ := hsurj x
  have hsmul_conj : h • ((h⁻¹ * g * h) • x₀) = g • (h • x₀) := by
    rw [← mul_smul, ← mul_smul]
    congr 1
    group
  have hdist_conj : dist x₀ ((h⁻¹ * g * h) • x₀) ≤ M := by
    calc dist x₀ ((h⁻¹ * g * h) • x₀)
        = dist (h • x₀) (h • ((h⁻¹ * g * h) • x₀)) := (dist_smul h x₀ _).symm
      _ = dist (h • x₀) (g • (h • x₀)) := by rw [hsmul_conj]
      _ ≤ M := hx
  have hmem : h⁻¹ * g * h ∈ S := hdist_conj
  rw [← hconj h g]
  exact hk₀_max hmem

namespace PoincareHalfSpace

/-- Properness of the hyperbolic metric space `Metric.PoincareHalfSpace ℝ` via the global isometric
equivalence `Metric.upperHalfPlaneIsoPoincareHalfSpace : UpperHalfPlane ≃ᵢ PoincareHalfSpace ℝ`. -/
instance instProperSpaceReal : ProperSpace (PoincareHalfSpace ℝ) where
  isCompact_closedBall p r := by
    let e := Metric.upperHalfPlaneIsoPoincareHalfSpace
    have hcb : IsCompact (closedBall (e.symm p) r) := isCompact_closedBall (e.symm p) r
    have himg : e '' closedBall (e.symm p) r = closedBall p r :=
      e.image_closedBall (e.symm p) r |>.trans (by rw [e.apply_symm_apply])
    rw [← himg]
    exact hcb.image e.continuous

/-- Isometric fractional-linear action of `SL(2, ℝ)` on `Metric.PoincareHalfSpace ℝ` transported
across `Metric.upperHalfPlaneIsoPoincareHalfSpace`. -/
noncomputable def smulSL2R (g : SL(2, ℝ)) (p : PoincareHalfSpace ℝ) : PoincareHalfSpace ℝ :=
  Metric.upperHalfPlaneIsoPoincareHalfSpace
    (g • Metric.upperHalfPlaneIsoPoincareHalfSpace.symm p)

/-- Explicit definition of `Metric.PoincareHalfSpace.smulSL2R`. -/
theorem smulSL2R_def (g : SL(2, ℝ)) (p : PoincareHalfSpace ℝ) :
    smulSL2R g p = Metric.upperHalfPlaneIsoPoincareHalfSpace
      (g • Metric.upperHalfPlaneIsoPoincareHalfSpace.symm p) :=
  (rfl)

/-- Scalar multiplication instance of `SL(2, ℝ)` on `Metric.PoincareHalfSpace ℝ`. -/
noncomputable instance instSMulSL2RReal : SMul SL(2, ℝ) (PoincareHalfSpace ℝ) where
  smul := smulSL2R

/-- `@[simp]` bridge identifying `g • p` on `Metric.PoincareHalfSpace ℝ` with `smulSL2R g p`. -/
@[simp, grind =] theorem sl2r_smul_eq (g : SL(2, ℝ)) (p : PoincareHalfSpace ℝ) :
    g • p = Metric.upperHalfPlaneIsoPoincareHalfSpace
      (g • Metric.upperHalfPlaneIsoPoincareHalfSpace.symm p) :=
  (rfl)

/-- Left `MulAction` of `SL(2, ℝ)` on `Metric.PoincareHalfSpace ℝ`. -/
noncomputable instance instMulActionSL2RReal : MulAction SL(2, ℝ) (PoincareHalfSpace ℝ) where
  one_smul p := by
    rw [sl2r_smul_eq, one_smul, IsometryEquiv.apply_symm_apply]
  mul_smul g₁ g₂ p := by
    rw [sl2r_smul_eq, sl2r_smul_eq, sl2r_smul_eq, IsometryEquiv.symm_apply_apply, mul_smul]

/-- Joint continuity of the `SL(2, ℝ)` action on `Metric.PoincareHalfSpace ℝ`. -/
instance instContinuousSMulSL2RReal : ContinuousSMul SL(2, ℝ) (PoincareHalfSpace ℝ) where
  continuous_smul := by
    have hc : Continuous (fun gp : SL(2, ℝ) × PoincareHalfSpace ℝ ↦
        Metric.upperHalfPlaneIsoPoincareHalfSpace
          (gp.1 • Metric.upperHalfPlaneIsoPoincareHalfSpace.symm gp.2)) :=
      Metric.upperHalfPlaneIsoPoincareHalfSpace.continuous.comp
        (continuous_fst.smul
          (Metric.upperHalfPlaneIsoPoincareHalfSpace.symm.continuous.comp continuous_snd))
    exact hc.congr fun gp ↦ (sl2r_smul_eq gp.1 gp.2).symm

/-- Isometricity of the `SL(2, ℝ)` action on `Metric.PoincareHalfSpace ℝ`. -/
instance instIsIsometricSMulSL2RReal : IsIsometricSMul SL(2, ℝ) (PoincareHalfSpace ℝ) where
  isometry_smul g := Isometry.of_dist_eq fun p q ↦ by
    rw [sl2r_smul_eq, sl2r_smul_eq, Metric.upperHalfPlaneIsoPoincareHalfSpace.dist_eq,
      dist_smul, Metric.upperHalfPlaneIsoPoincareHalfSpace.symm.dist_eq]

/-- Distinguished basepoint `(0, 1) = upperHalfPlaneIsoPoincareHalfSpace I` in
`Metric.PoincareHalfSpace ℝ`. -/
noncomputable def realOrigin : PoincareHalfSpace ℝ :=
  Metric.upperHalfPlaneIsoPoincareHalfSpace UpperHalfPlane.I

/-- Explicit definition of `Metric.PoincareHalfSpace.realOrigin`. -/
theorem realOrigin_def :
    realOrigin = Metric.upperHalfPlaneIsoPoincareHalfSpace UpperHalfPlane.I :=
  (rfl)

/-- Surjectivity of the orbit map `g ↦ g • realOrigin` from `SL(2, ℝ)` onto
`Metric.PoincareHalfSpace ℝ`. -/
theorem surjective_smul_realOrigin :
    Function.Surjective (fun g : SL(2, ℝ) ↦ g • realOrigin) := by
  intro p
  refine ⟨(Metric.upperHalfPlaneIsoPoincareHalfSpace.symm p).toSL2R, ?_⟩
  change (Metric.upperHalfPlaneIsoPoincareHalfSpace.symm p).toSL2R • realOrigin = p
  rw [realOrigin_def, sl2r_smul_eq, IsometryEquiv.symm_apply_apply, UpperHalfPlane.toSL2R_smul_I,
    IsometryEquiv.apply_symm_apply]

/-- Compactness of preimages of compact subsets under `g ↦ g • realOrigin` on
`Metric.PoincareHalfSpace ℝ`. -/
theorem isCompact_preimage_smul_realOrigin (K : Set (PoincareHalfSpace ℝ)) (hK : IsCompact K) :
    IsCompact {k : SL(2, ℝ) | k • realOrigin ∈ K} := by
  have hK' : IsCompact (Metric.upperHalfPlaneIsoPoincareHalfSpace ⁻¹' K) :=
    Metric.upperHalfPlaneIsoPoincareHalfSpace.toHomeomorph.isCompact_preimage.mpr hK
  have hprop := UpperHalfPlane.isProperMap_smul_I.isCompact_preimage hK'
  have heq : (fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I) ⁻¹'
      (Metric.upperHalfPlaneIsoPoincareHalfSpace ⁻¹' K) =
      {k : SL(2, ℝ) | k • realOrigin ∈ K} := by
    ext k
    simp [realOrigin_def]
  rwa [heq] at hprop

/-- Concrete compact-fiber orbit bound on `Metric.PoincareHalfSpace ℝ`: for any continuous class
function `τ : SL(2, ℝ) → ℂ` and any `M ≥ 0`, there exists `N ≥ 0` bounding `‖τ g‖` uniformly over
all `g ∈ SL(2, ℝ)` with minimum hyperbolic displacement `≤ M`. -/
theorem exists_norm_classFunction_sl2r_le_of_dist_smul_le
    {τ : SL(2, ℝ) → ℂ} (hcont : Continuous τ) (hconj : ∀ h g : SL(2, ℝ), τ (h⁻¹ * g * h) = τ g)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ g : SL(2, ℝ),
      (∃ x : PoincareHalfSpace ℝ, dist x (g • x) ≤ M) → ‖τ g‖ ≤ N :=
  Metric.exists_norm_classFunction_le_of_dist_smul_le realOrigin surjective_smul_realOrigin
    isCompact_preimage_smul_realOrigin hcont hconj hM

/-- Concrete `SL(2, ℝ)` trace bound via `Metric.PoincareHalfSpace ℝ`: for every `M ≥ 0`, there
exists `N ≥ 0` such that `|Matrix.trace g.1| ≤ N` whenever `dist x (g • x) ≤ M` for some
`x ∈ Metric.PoincareHalfSpace ℝ`. -/
theorem exists_abs_trace_sl2r_le_of_dist_smul_le {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ g : SL(2, ℝ),
      (∃ x : PoincareHalfSpace ℝ, dist x (g • x) ≤ M) → |Matrix.trace g.1| ≤ N := by
  let τ : SL(2, ℝ) → ℂ := fun g ↦ ((Matrix.trace g.1 : ℝ) : ℂ)
  have hcont : Continuous τ := by
    have htr : Continuous (fun g : SL(2, ℝ) ↦ g 0 0 + g 1 1) := by fun_prop
    refine Complex.continuous_ofReal.comp (htr.congr fun g ↦ ?_)
    exact (Matrix.trace_fin_two g.1).symm
  have hconj : ∀ h g : SL(2, ℝ), τ (h⁻¹ * g * h) = τ g := fun h g ↦ by
    dsimp only [τ]
    congr 1
    calc Matrix.trace (h⁻¹ * g * h).1
        = Matrix.trace ((h⁻¹.1 * g.1) * h.1) := rfl
      _ = Matrix.trace (h.1 * (h⁻¹.1 * g.1)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((h * h⁻¹).1 * g.1) := by rw [← Matrix.mul_assoc]; rfl
      _ = Matrix.trace g.1 := by simp
  obtain ⟨N, hN, hbound⟩ := exists_norm_classFunction_sl2r_le_of_dist_smul_le hcont hconj hM
  refine ⟨N, hN, fun g hg ↦ ?_⟩
  simpa [τ, Complex.norm_real, Real.norm_eq_abs] using hbound g hg

end PoincareHalfSpace

end Metric

/-! ### Part 4: `[Nontrivial]` concrete witnesses and tightness -/

namespace UpperHalfPlane

/-- Explicit numeric collar witness at core geodesic length `ℓ = 1`: strictly positive transverse
length `collarTransverseLength 1 > 0`, dilation period `collarPeriod 1 = exp 1 > 1`, acute collar
angle `0 < collarAngle 1 < π / 2`, strict antitone comparison
`collarTransverseLength 2 < collarTransverseLength 1`, and positive universal cuff perimeter
`collarPerimeter 1 (collarAngle 1) = universalCollarPerimeter 1 > 1`. -/
theorem collar_parameters_one_witness :
    0 < collarTransverseLength 1 ∧
      collarTransverseLength 2 < collarTransverseLength 1 ∧
      1 < collarPeriod 1 ∧
      0 < collarAngle 1 ∧ collarAngle 1 < Real.pi / 2 ∧
      collarPerimeter 1 (collarAngle 1) = universalCollarPerimeter 1 ∧
      1 < universalCollarPerimeter 1 := by
  refine ⟨collarTransverseLength_pos zero_lt_one,
    strictAntiOn_collarTransverseLength (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr zero_lt_two)
      one_lt_two,
    one_lt_collarPeriod zero_lt_one,
    (collarAngle_pos_and_lt_pi_div_two zero_lt_one).1,
    (collarAngle_pos_and_lt_pi_div_two zero_lt_one).2,
    collarPerimeter_collarAngle_eq_universalCollarPerimeter zero_lt_one, ?_⟩
  rw [universalCollarPerimeter_def]
  have hexp_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsub_lt : 1 - Real.exp (-1 : ℝ) < 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - Real.exp (-1 : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt : Real.sqrt (1 - Real.exp (-1 : ℝ)) < 1 := by
    simpa using Real.sqrt_lt_sqrt (by linarith) hsub_lt
  exact (one_lt_div hsqrt_pos).mpr hsqrt_lt

/-- Explicit quadratic convex barrier family
`q_{θ₀}(θ) = C / 2 + (θ - θ₀) + θ₀ * ((π / 2 - θ) ^ 2 - (π / 2 - θ₀) ^ 2) / π` on
`[θ₀, π / 2]` for any `C ≥ 0` and `0 < θ₀ < π / 2`: each `q_{θ₀}` is convex on `Icc θ₀ (π / 2)`,
satisfies `q_{θ₀}(θ₀) = C / 2`, satisfies midpoint contraction
`(q_{θ₀}(π / 2) - q_{θ₀}(θ)) / (π / 2 - θ) ≤ 1` on `Ico θ₀ (π / 2)`, and its midpoint values
`q_{θ₀}(π / 2)` converge to `(C + π) / 2` as `θ₀ → 0⁺`, proving sharpness of `(C + π) / 2`. -/
theorem quadratic_convex_barrier_tightness_witness {C : ℝ} (hC : 0 ≤ C) :
    let q : ℝ → ℝ → ℝ := fun θ₀ θ ↦
      C / 2 + (θ - θ₀) + θ₀ * ((Real.pi / 2 - θ) ^ 2 - (Real.pi / 2 - θ₀) ^ 2) / Real.pi
    (∀ θ₀ ∈ Ioo 0 (Real.pi / 2),
      ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) (q θ₀) ∧
        q θ₀ θ₀ = C / 2 ∧
        (∀ θ ∈ Ico θ₀ (Real.pi / 2),
          (q θ₀ (Real.pi / 2) - q θ₀ θ) / (Real.pi / 2 - θ) ≤ 1) ∧
        q θ₀ (Real.pi / 2) < (C + Real.pi) / 2) ∧
      Tendsto (fun θ₀ ↦ q θ₀ (Real.pi / 2)) (𝓝[>] 0) (𝓝 ((C + Real.pi) / 2)) := by
  intro q
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨fun θ₀ hθ₀ ↦ ?_, ?_⟩
  · rcases hθ₀ with ⟨hθ₀_pos, hθ₀_lt⟩
    have hconv : ConvexOn ℝ (Icc θ₀ (Real.pi / 2)) (q θ₀) := by
      refine convexOn_of_slope_mono_adjacent (convex_Icc _ _) fun {x y z} _ _ hxy hyz ↦ ?_
      have hxy_pos : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
      have hyz_pos : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
      have hdiff_xy : q θ₀ y - q θ₀ x =
          (y - x) * (1 + θ₀ * (x + y - Real.pi) / Real.pi) := by
        dsimp only [q]
        field_simp [hpi.ne']
        ring
      have hdiff_yz : q θ₀ z - q θ₀ y =
          (z - y) * (1 + θ₀ * (y + z - Real.pi) / Real.pi) := by
        dsimp only [q]
        field_simp [hpi.ne']
        ring
      rw [hdiff_xy, mul_div_cancel_left₀ _ hxy_pos, hdiff_yz, mul_div_cancel_left₀ _ hyz_pos]
      have hmul : θ₀ * (x + y - Real.pi) ≤ θ₀ * (y + z - Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) hθ₀_pos.le
      linarith [div_le_div_of_nonneg_right hmul hpi.le]
    have hbdry : q θ₀ θ₀ = C / 2 := by dsimp only [q]; ring
    have hmid : ∀ θ ∈ Ico θ₀ (Real.pi / 2),
        (q θ₀ (Real.pi / 2) - q θ₀ θ) / (Real.pi / 2 - θ) ≤ 1 := by
      rintro θ ⟨_, hθ_lt⟩
      have hsub_ne : Real.pi / 2 - θ ≠ 0 := (sub_pos.mpr hθ_lt).ne'
      have hdiff : q θ₀ (Real.pi / 2) - q θ₀ θ =
          (Real.pi / 2 - θ) * (1 - θ₀ * (Real.pi / 2 - θ) / Real.pi) := by
        dsimp only [q]
        field_simp [hpi.ne']
        ring
      rw [hdiff, mul_div_cancel_left₀ _ hsub_ne]
      have hnonneg : 0 ≤ θ₀ * (Real.pi / 2 - θ) / Real.pi :=
        div_nonneg (mul_nonneg hθ₀_pos.le (sub_pos.mpr hθ_lt).le) hpi.le
      linarith
    have hlt := (convex_half_collar_lt_bound hθ₀_pos hθ₀_lt hC hconv hbdry.le hmid (Real.pi / 2)
      (right_mem_Icc.mpr hθ₀_lt.le)).1
    exact ⟨hconv, hbdry, hmid, hlt⟩
  · have hcont : Continuous (fun θ₀ : ℝ ↦ q θ₀ (Real.pi / 2)) := by
      dsimp only [q]
      fun_prop
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 : q 0 (Real.pi / 2) = (C + Real.pi) / 2 := by dsimp only [q]; ring
    rwa [h0] at ht

end UpperHalfPlane

namespace Metric.PoincareHalfSpace

/-- Concrete `SL(2, ℝ)` translation-trace witness on `Metric.PoincareHalfSpace ℝ`:
(1) the hyperbolic boost `g₂ = !![2, 0; 0, 1/2]` satisfies `dist realOrigin (g₂ • realOrigin) =
2 * log 2` while every `g ∈ SL(2, ℝ)` with displacement `≤ 2 * log 2` has bounded trace; and
(2) the sequence of boosts `g_k = !![k + 2, 0; 0, (k + 2)⁻¹]` shows that no global trace bound
exists without a displacement cap `M`. -/
theorem sl2r_translation_trace_witness :
    let g₂ : SL(2, ℝ) := ⟨Matrix.of ![![(2 : ℝ), 0], ![0, (2 : ℝ)⁻¹]], by
      rw [Matrix.det_fin_two_of]; norm_num⟩
    (∃ N : ℝ, 0 ≤ N ∧
      (∀ g : SL(2, ℝ),
        (∃ x : PoincareHalfSpace ℝ, dist x (g • x) ≤ 2 * Real.log 2) → |Matrix.trace g.1| ≤ N) ∧
      dist realOrigin (g₂ • realOrigin) = 2 * Real.log 2 ∧
      |Matrix.trace g₂.1| = 5 / 2) ∧
    ∀ B : ℝ, ∃ g : SL(2, ℝ), B < |Matrix.trace g.1| := by
  intro g₂
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_nonneg : 0 ≤ 2 * Real.log 2 := by positivity
  obtain ⟨N, hN, hbound⟩ := exists_abs_trace_sl2r_le_of_dist_smul_le hM_nonneg
  have hg₂_dist : dist realOrigin (g₂ • realOrigin) = 2 * Real.log 2 := by
    rw [realOrigin_def, sl2r_smul_eq, IsometryEquiv.symm_apply_apply,
      Metric.upperHalfPlaneIsoPoincareHalfSpace.dist_eq]
    have hg₂I : g₂ • UpperHalfPlane.I = UpperHalfPlane.mk (4 * Complex.I) (by norm_num) := by
      ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [g₂]
      ring
    rw [hg₂I, UpperHalfPlane.dist_of_re_eq (by simp), UpperHalfPlane.I_im, Real.log_one,
      Real.dist_eq, zero_sub, abs_neg]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    simp [h4, abs_of_pos hlog_pos]
  have hg₂_tr : |Matrix.trace g₂.1| = 5 / 2 := by
    rw [Matrix.trace_fin_two]
    simp [g₂]
    norm_num
  refine ⟨⟨N, hN, hbound, hg₂_dist, hg₂_tr⟩, fun B ↦ ?_⟩
  let m : ℝ := max (|B| + 2) 2
  have hm_pos : 0 < m := by positivity
  let gm : SL(2, ℝ) := ⟨Matrix.of ![![m, 0], ![0, m⁻¹]], by
    rw [Matrix.det_fin_two_of]; simp [hm_pos.ne']⟩
  refine ⟨gm, ?_⟩
  have htr : Matrix.trace gm.1 = m + m⁻¹ := by
    rw [Matrix.trace_fin_two]
    simp [gm]
  rw [htr, abs_of_pos (by positivity)]
  have hB : B ≤ |B| := le_abs_self B
  have hm_ge : |B| + 2 ≤ m := le_max_left _ _
  have hinv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
  linarith

end Metric.PoincareHalfSpace

end

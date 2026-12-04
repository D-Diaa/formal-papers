/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CornerDiffraction.Defs

import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Planar Free-Space Wave Fundamental Solution, Slice Integrals, and Smooth Smearing

Construction (under standard Lean axioms) and analysis of the two-dimensional retarded wave
fundamental solution `euclWave2PointSourceFun` on `Spacetime2`: its radial spatial integral and
horizontal line slice integral, local integrability on `Spacetime2`, pointwise consistency off
Lebesgue-null sets, and smooth compactly supported positive-time smearing together with its
nonsingular hyperbolic-cosine representation away from the source.

## Main declarations

* `PDE.CornerDiffraction.euclWave2PointSourceFun`: planar free-space retarded wave fundamental
  solution `G₀(x, t; O) = (2π √(t² - ‖x - O‖²))⁻¹` inside `‖x - O‖ < t`.
* `PDE.CornerDiffraction.integrable_spatial_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.integral_spatial_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.integrable_euclWave2PointSourceFun_slice_fst`,
  `PDE.CornerDiffraction.integral_euclWave2PointSourceFun_slice_fst`,
  `PDE.CornerDiffraction.locallyIntegrable_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.isPointwiseConsistentOn_euclWave2PointSourceFun`: spatial radial and
  horizontal line slice integrability with exact integrals `t` and `2⁻¹`, local integrability on
  `Spacetime2`, and pointwise consistency.
* `PDE.CornerDiffraction.integrable_temporalSmear_euclWave2PointSourceFun_slice`,
  `PDE.CornerDiffraction.contDiff_temporalSmear_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.hasCompactSupport_temporalSmear_euclWave2PointSourceFun`,
  `PDE.CornerDiffraction.temporalSmear_euclWave2PointSourceFun_eq_integral_cosh`: `C_c^∞(ℝ²)`
  regularity and hyperbolic-cosine representation of positive-time smearings.
-/

@[expose] public section

noncomputable section

open Distribution Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal

namespace PDE.CornerDiffraction

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Planar free-space retarded wave fundamental solution -/

section FreeSpaceKernel

/-- Planar free-space retarded point-source Green's function
`G₀(x, t; O) = (2π √(t² - ‖x - O‖²))⁻¹` inside the open forward light cone `‖x - O‖ < t`, and `0`
otherwise. -/
def euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) : ℝ :=
  if ‖z.fst - O‖ < z.snd then
    (2 * Real.pi * Real.sqrt (z.snd ^ 2 - ‖z.fst - O‖ ^ 2))⁻¹
  else 0

theorem euclWave2PointSourceFun_def (O : EuclideanSpace ℝ (Fin 2)) :
    euclWave2PointSourceFun O = fun z ↦
      if ‖z.fst - O‖ < z.snd then
        (2 * Real.pi * Real.sqrt (z.snd ^ 2 - ‖z.fst - O‖ ^ 2))⁻¹
      else 0 := rfl

@[simp, grind =]
theorem euclWave2PointSourceFun_apply (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) :
    euclWave2PointSourceFun O z =
      if ‖z.fst - O‖ < z.snd then
        (2 * Real.pi * Real.sqrt (z.snd ^ 2 - ‖z.fst - O‖ ^ 2))⁻¹
      else 0 := rfl

/-- Evaluation of `euclWave2PointSourceFun` strictly inside the forward light cone `‖z.fst - O‖ <
z.snd`. -/
theorem euclWave2PointSourceFun_of_lt {O : EuclideanSpace ℝ (Fin 2)} {z : Spacetime2}
    (h : ‖z.fst - O‖ < z.snd) :
    euclWave2PointSourceFun O z =
      (2 * Real.pi * Real.sqrt (z.snd ^ 2 - ‖z.fst - O‖ ^ 2))⁻¹ :=
  ite_eq_left h

/-- Vanishing of `euclWave2PointSourceFun` outside the open forward light cone (`z.snd ≤
‖z.fst - O‖`). -/
theorem euclWave2PointSourceFun_of_le {O : EuclideanSpace ℝ (Fin 2)} {z : Spacetime2}
    (h : z.snd ≤ ‖z.fst - O‖) :
    euclWave2PointSourceFun O z = 0 :=
  ite_eq_right (not_lt.mpr h)

/-- Nonnegativity of `euclWave2PointSourceFun O`. -/
theorem euclWave2PointSourceFun_nonneg (O : EuclideanSpace ℝ (Fin 2)) (z : Spacetime2) :
    0 ≤ euclWave2PointSourceFun O z := by
  rw [euclWave2PointSourceFun_apply]
  split_ifs <;> positivity

private lemma measurable_euclWave2PointSourceFun (O : E2) :
    Measurable (euclWave2PointSourceFun O) := by
  rw [euclWave2PointSourceFun_def]
  have hfst : Continuous (fun z : Spacetime2 ↦ ‖z.fst - O‖) :=
    continuous_norm.comp ((WithLp.fstL 2 ℝ E2 ℝ).continuous.sub continuous_const)
  have hsnd : Continuous (fun z : Spacetime2 ↦ z.snd) :=
    (WithLp.sndL 2 ℝ E2 ℝ).continuous
  exact Measurable.ite (isOpen_lt hfst hsnd).measurableSet
    ((continuous_const.mul ((hsnd.pow 2).sub (hfst.pow 2)).sqrt).measurable.inv)
    measurable_const

end FreeSpaceKernel

/-! ### 2. Spatial integrability, local integrability, pointwise consistency, and smearing -/

section FreeSpaceSmearing

private lemma toSphere_real_univ_e2 :
    (volume : Measure E2).toSphere.real univ = 2 * Real.pi := by
  rw [Measure.real, toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  norm_num [Real.Gamma_one]
  exact Real.pi_pos.le

private lemma hasDerivAt_neg_sqrt_sub_sq {t r : ℝ} (hr : r ∈ Ioo 0 t) :
    HasDerivAt (fun s ↦ -Real.sqrt (t ^ 2 - s ^ 2))
      (r * (Real.sqrt (t ^ 2 - r ^ 2))⁻¹) r := by
  have hpos : 0 < t ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsq : HasDerivAt (fun s : ℝ ↦ t ^ 2 - s ^ 2) (-(2 * r)) r :=
    ((hasDerivAt_pow 2 r).const_sub (t ^ 2)).congr_deriv (by ring)
  refine (hsq.sqrt hpos.ne').neg.congr_deriv ?_
  have hne : Real.sqrt (t ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hne]

private lemma integrableOn_and_integral_radial_wave2 {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r : ℝ ↦ r * (Real.sqrt (t ^ 2 - r ^ 2))⁻¹) (Ioo 0 t) volume ∧
      (∫ r in Ioo 0 t, r * (Real.sqrt (t ^ 2 - r ^ 2))⁻¹) = t := by
  let g : ℝ → ℝ := fun s ↦ -Real.sqrt (t ^ 2 - s ^ 2)
  let g' : ℝ → ℝ := fun s ↦ s * (Real.sqrt (t ^ 2 - s ^ 2))⁻¹
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    ((continuous_const.sub (continuous_id.pow 2)).sqrt.neg).continuousOn
  have hg_deriv : ∀ r ∈ Ioo 0 t, HasDerivAt g (g' r) r := fun _ hr ↦ hasDerivAt_neg_sqrt_sub_sq hr
  have hg_nonneg : ∀ r ∈ Ioo 0 t, 0 ≤ g' r := fun r hr ↦
    mul_nonneg hr.1.le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hint_Ioc : IntegrableOn g' (Ioc 0 t) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv hg_nonneg
  refine ⟨hint_Ioc.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hg_cont hg_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hint_Ioc)]
  simp [g, Real.sqrt_sq ht.le]

/-- For every `t > 0`, the spatial slice `x ↦ euclWave2PointSourceFun O (x, t)` is integrable on
`ℝ²`. -/
theorem integrable_spatial_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun x ↦ euclWave2PointSourceFun O (WithLp.toLp 2 (x, t))) MeasureTheory.volume := by
  have heq : (fun x : E2 ↦ euclWave2PointSourceFun O (toLp 2 (x, t))) =
      (ball O t).indicator (fun x ↦ (2 * Real.pi * Real.sqrt (t ^ 2 - ‖x - O‖ ^ 2))⁻¹) := by
    ext x
    by_cases hx : ‖x - O‖ < t
    · rw [euclWave2PointSourceFun_of_lt (z := toLp 2 (x, t)) hx, WithLp.toLp_fst, WithLp.toLp_snd,
        indicator_of_mem (by simpa [dist_eq_norm] using hx)]
    · rw [euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (not_lt.mp hx),
        indicator_of_notMem (by simpa [dist_eq_norm] using hx)]
  rw [heq, integrable_indicator_iff measurableSet_ball]
  refine (integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure E2))
    (f := fun r ↦ (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹)).mpr ?_
  rw [finrank_euclideanSpace_fin]
  have hcongr : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹)
      (fun r ↦ (2 * Real.pi)⁻¹ * (r * (Real.sqrt (t ^ 2 - r ^ 2))⁻¹)) (Ioo 0 t) := fun r _ ↦ by
    simp only [Nat.reduceSub, pow_one, smul_eq_mul, mul_inv]; ring
  exact IntegrableOn.congr_fun ((integrableOn_and_integral_radial_wave2 ht).1.const_mul
    (2 * Real.pi)⁻¹) (fun r hr ↦ (hcongr hr).symm) measurableSet_Ioo

/-- For every `t > 0`, the spatial integral of `euclWave2PointSourceFun O (·, t)` over `ℝ²` equals
`t`. -/
theorem integral_spatial_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) {t : ℝ}
    (ht : 0 < t) :
    (∫ x, euclWave2PointSourceFun O (WithLp.toLp 2 (x, t))) = t := by
  have hshift := integral_add_right_eq_self (μ := (volume : Measure E2))
    (fun y : E2 ↦ euclWave2PointSourceFun 0 (toLp 2 (y, t))) (-O)
  have hlhs : (fun x : E2 ↦ euclWave2PointSourceFun O (toLp 2 (x, t))) =
      fun x ↦ euclWave2PointSourceFun 0 (toLp 2 (x + -O, t)) := by
    ext x; simp [euclWave2PointSourceFun_apply, sub_eq_add_neg]
  rw [hlhs, hshift]
  have hind : (fun y : E2 ↦ euclWave2PointSourceFun 0 (toLp 2 (y, t))) =
      (ball (0 : E2) t).indicator (fun y ↦ (2 * Real.pi * Real.sqrt (t ^ 2 - ‖y‖ ^ 2))⁻¹) := by
    ext y
    by_cases hy : ‖y‖ < t
    · rw [euclWave2PointSourceFun_of_lt (z := toLp 2 (y, t)) (by simpa using hy),
        WithLp.toLp_fst, WithLp.toLp_snd, sub_zero, indicator_of_mem (by simpa using hy)]
    · rw [euclWave2PointSourceFun_of_le (z := toLp 2 (y, t)) (by simpa using not_lt.mp hy),
        indicator_of_notMem (by simpa using hy)]
  have hint0 : IntegrableOn (fun y : E2 ↦ (2 * Real.pi * Real.sqrt (t ^ 2 - ‖y‖ ^ 2))⁻¹)
      (ball 0 t) volume := by
    rw [← integrable_indicator_iff measurableSet_ball, ← hind]
    exact integrable_spatial_euclWave2PointSourceFun 0 ht
  rw [hind, integral_indicator measurableSet_ball, setIntegral_ball_zero_eq_integral_Ioo hint0,
    finrank_euclideanSpace_fin]
  have hrad : EqOn (fun r : ℝ ↦ r ^ (2 - 1) • ∫ θ : sphere (0 : E2) 1,
        (2 * Real.pi * Real.sqrt (t ^ 2 - ‖r • (θ : E2)‖ ^ 2))⁻¹ ∂(volume : Measure E2).toSphere)
      (fun r ↦ r * (Real.sqrt (t ^ 2 - r ^ 2))⁻¹) (Ioo 0 t) := fun r hr ↦ by
    have hnorm : ∀ θ : sphere (0 : E2) 1, ‖r • (θ : E2)‖ = r := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.1.le]
    simp_rw [hnorm]
    rw [integral_const, toSphere_real_univ_e2, smul_eq_mul, smul_eq_mul, pow_one, mul_inv]
    field_simp [Real.pi_ne_zero]
  rw [setIntegral_congr_fun measurableSet_Ioo hrad, (integrableOn_and_integral_radial_wave2 ht).2]

private lemma norm_sq_toLp_pair_sub (O : E2) (x₀ x₁ : ℝ) :
    ‖(toLp 2 ![x₀, x₁] : E2) - O‖ ^ 2 = (x₀ - O 0) ^ 2 + (x₁ - O 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma integrableOn_and_integral_Ioo_inv_sqrt_sub_sq_centered (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x₀ : ℝ ↦ (Real.sqrt (a ^ 2 - (x₀ - c) ^ 2))⁻¹) (Ioo (c - a) (c + a))
        volume ∧
      (∫ x₀ in Ioo (c - a) (c + a), (Real.sqrt (a ^ 2 - (x₀ - c) ^ 2))⁻¹) = Real.pi := by
  let h : ℝ → ℝ := fun x₀ ↦ Real.arcsin ((x₀ - c) / a)
  let h' : ℝ → ℝ := fun x₀ ↦ (Real.sqrt (a ^ 2 - (x₀ - c) ^ 2))⁻¹
  have hh_cont : ContinuousOn h (Icc (c - a) (c + a)) :=
    (Real.continuous_arcsin.comp ((continuous_id.sub continuous_const).div_const a)).continuousOn
  have hh_deriv : ∀ x₀ ∈ Ioo (c - a) (c + a), HasDerivAt h (h' x₀) x₀ := fun x₀ hx₀ ↦ by
    have hlt1 : -1 < (x₀ - c) / a := (lt_div_iff₀ ha).mpr (by linarith [hx₀.1])
    have hlt2 : (x₀ - c) / a < 1 := (div_lt_one ha).mpr (by linarith [hx₀.2])
    have hd := (Real.hasDerivAt_arcsin hlt1.ne' hlt2.ne).comp x₀
      (((hasDerivAt_id x₀).sub_const c).div_const a)
    refine hd.congr_deriv ?_
    have hpos : 0 < a ^ 2 - (x₀ - c) ^ 2 := by nlinarith [hx₀.1, hx₀.2]
    rw [show 1 - ((x₀ - c) / a) ^ 2 = (a ^ 2 - (x₀ - c) ^ 2) / a ^ 2 by field_simp [ha.ne'],
      Real.sqrt_div hpos.le, Real.sqrt_sq ha.le]
    have hne : Real.sqrt (a ^ 2 - (x₀ - c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp [h']; field_simp [ha.ne', hne]
  have hle : c - a ≤ c + a := by linarith
  have hint_Ioc : IntegrableOn h' (Ioc (c - a) (c + a)) volume :=
    intervalIntegral.integrableOn_deriv_of_nonneg hh_cont hh_deriv fun _ _ ↦ by
      dsimp [h']; positivity
  refine ⟨hint_Ioc.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hh_cont hh_deriv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr hint_Ioc)]
  dsimp [h]
  rw [show (c + a - c) / a = 1 by field_simp [ha.ne']; ring,
    show (c - a - c) / a = -1 by field_simp [ha.ne']; ring,
    Real.arcsin_one, Real.arcsin_neg_one]
  ring

private lemma euclWave2PointSourceFun_slice_fst_eq_zero {O : E2} {x₁ t : ℝ}
    (h : ¬ (0 < t ∧ |x₁ - O 1| < t)) (x₀ : ℝ) :
    euclWave2PointSourceFun O (toLp 2 (toLp 2 ![x₀, x₁], t)) = 0 := by
  refine euclWave2PointSourceFun_of_le (z := toLp 2 (toLp 2 ![x₀, x₁], t)) ?_
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rcases le_or_gt t 0 with ht0 | ht0
  · exact ht0.trans (norm_nonneg _)
  · have habs : t ≤ |x₁ - O 1| := not_lt.mp (fun hlt ↦ h ⟨ht0, hlt⟩)
    have hsq := norm_sq_toLp_pair_sub O x₀ x₁
    nlinarith [sq_abs (x₁ - O 1), sq_nonneg (x₀ - O 0),
      norm_nonneg ((toLp 2 ![x₀, x₁] : E2) - O), hsq]

private lemma euclWave2PointSourceFun_slice_fst_eq_indicator {O : E2} {x₁ t : ℝ}
    (ht : 0 < t) (hx₁ : |x₁ - O 1| < t) :
    let a := Real.sqrt (t ^ 2 - (x₁ - O 1) ^ 2)
    (fun x₀ : ℝ ↦ euclWave2PointSourceFun O (toLp 2 (toLp 2 ![x₀, x₁], t))) =
      (Ioo (O 0 - a) (O 0 + a)).indicator
        (fun x₀ ↦ (2 * Real.pi)⁻¹ * (Real.sqrt (a ^ 2 - (x₀ - O 0) ^ 2))⁻¹) := by
  intro a
  have hsub_pos : 0 < t ^ 2 - (x₁ - O 1) ^ 2 := by
    nlinarith [abs_nonneg (x₁ - O 1), sq_abs (x₁ - O 1)]
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hsub_pos
  have ha_sq : a ^ 2 = t ^ 2 - (x₁ - O 1) ^ 2 := Real.sq_sqrt hsub_pos.le
  ext x₀
  have hnorm_sq := norm_sq_toLp_pair_sub O x₀ x₁
  have hrad_eq : t ^ 2 - ‖(toLp 2 ![x₀, x₁] : E2) - O‖ ^ 2 = a ^ 2 - (x₀ - O 0) ^ 2 := by
    linarith
  have hiff : ‖(toLp 2 ![x₀, x₁] : E2) - O‖ < t ↔ x₀ ∈ Ioo (O 0 - a) (O 0 + a) := by
    rw [mem_Ioo]
    refine ⟨fun hlt ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · nlinarith [norm_nonneg ((toLp 2 ![x₀, x₁] : E2) - O)]
    · nlinarith [norm_nonneg ((toLp 2 ![x₀, x₁] : E2) - O)]
    · nlinarith [norm_nonneg ((toLp 2 ![x₀, x₁] : E2) - O)]
  by_cases hx₀ : x₀ ∈ Ioo (O 0 - a) (O 0 + a)
  · rw [indicator_of_mem hx₀,
      euclWave2PointSourceFun_of_lt (z := toLp 2 (toLp 2 ![x₀, x₁], t)) (hiff.mpr hx₀)]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hrad_eq, mul_inv]
  · rw [indicator_of_notMem hx₀, euclWave2PointSourceFun_of_le (z := toLp 2 (toLp 2 ![x₀, x₁], t))
      (not_lt.mp fun hlt ↦ hx₀ (hiff.mp hlt))]

/-- For every `x₁, t ∈ ℝ`, the horizontal slice `x₀ ↦ euclWave2PointSourceFun O ((x₀, x₁), t)` is
integrable on `ℝ`. -/
theorem integrable_euclWave2PointSourceFun_slice_fst (O : EuclideanSpace ℝ (Fin 2)) (x₁ t : ℝ) :
    Integrable (fun x₀ : ℝ ↦
      euclWave2PointSourceFun O (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₁], t)))
      MeasureTheory.volume := by
  by_cases h : 0 < t ∧ |x₁ - O 1| < t
  · have hsub_pos : 0 < t ^ 2 - (x₁ - O 1) ^ 2 := by
      nlinarith [abs_nonneg (x₁ - O 1), sq_abs (x₁ - O 1), h.1, h.2]
    have ha_pos : 0 < Real.sqrt (t ^ 2 - (x₁ - O 1) ^ 2) := Real.sqrt_pos.mpr hsub_pos
    rw [euclWave2PointSourceFun_slice_fst_eq_indicator h.1 h.2,
      integrable_indicator_iff measurableSet_Ioo]
    exact (integrableOn_and_integral_Ioo_inv_sqrt_sub_sq_centered (O 0) ha_pos).1.const_mul _
  · simp_rw [euclWave2PointSourceFun_slice_fst_eq_zero h]
    exact integrable_zero _ _ _

/-- Horizontal line integral of `euclWave2PointSourceFun O ((·, x₁), t)` over `ℝ`: equal to `2⁻¹`
inside the strip `0 < t` and `|x₁ - O 1| < t`, and `0` otherwise. -/
theorem integral_euclWave2PointSourceFun_slice_fst (O : EuclideanSpace ℝ (Fin 2)) (x₁ t : ℝ) :
    (∫ x₀ : ℝ, euclWave2PointSourceFun O (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₁], t))) =
      if 0 < t ∧ |x₁ - O 1| < t then (2 : ℝ)⁻¹ else 0 := by
  by_cases h : 0 < t ∧ |x₁ - O 1| < t
  · have hsub_pos : 0 < t ^ 2 - (x₁ - O 1) ^ 2 := by
      nlinarith [abs_nonneg (x₁ - O 1), sq_abs (x₁ - O 1), h.1, h.2]
    have ha_pos : 0 < Real.sqrt (t ^ 2 - (x₁ - O 1) ^ 2) := Real.sqrt_pos.mpr hsub_pos
    rw [ite_eq_left h, euclWave2PointSourceFun_slice_fst_eq_indicator h.1 h.2,
      integral_indicator measurableSet_Ioo, integral_const_mul,
      (integrableOn_and_integral_Ioo_inv_sqrt_sub_sq_centered (O 0) ha_pos).2]
    field_simp [Real.pi_ne_zero]
  · rw [ite_eq_right h]
    simp_rw [euclWave2PointSourceFun_slice_fst_eq_zero h]
    exact integral_zero ℝ ℝ

/-- The planar free-space retarded Green's function `euclWave2PointSourceFun O` is locally
integrable on `Spacetime2`. -/
theorem locallyIntegrable_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) :
    LocallyIntegrable (euclWave2PointSourceFun O) MeasureTheory.volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : Spacetime2)
  set T := max 1 B
  have hT_pos : 0 < T := lt_of_lt_of_le one_pos (le_max_left 1 B)
  have hK_sub : K ⊆ WithLp.ofLp ⁻¹' (univ ×ˢ Icc (-T) T) := fun z hz ↦ by
    refine ⟨trivial, ?_⟩
    have hdist : ‖z‖ ≤ B := by simpa using hB hz
    have hsq := WithLp.prod_norm_sq_eq_of_L2 z
    have hsnd : |z.snd| ≤ ‖z‖ := by
      have h1 : ‖z.snd‖ = |z.snd| := Real.norm_eq_abs z.snd
      nlinarith [abs_nonneg z.snd, norm_nonneg z, sq_nonneg ‖z.fst‖, h1 ▸ hsq]
    rw [mem_Icc, ← abs_le]
    exact hsnd.trans (hdist.trans (le_max_right 1 B))
  let H : E2 × ℝ → ℝ := fun q ↦
    if q.2 ∈ Icc (-T) T then euclWave2PointSourceFun O (toLp 2 q) else 0
  have hH_meas : AEStronglyMeasurable H (volume.prod volume) :=
    (Measurable.ite (isClosed_Icc.measurableSet.preimage measurable_snd)
      ((measurable_euclWave2PointSourceFun O).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ E2 ℝ).symm.continuous.measurable)
      measurable_const).aestronglyMeasurable
  have hH_int : Integrable H (volume.prod volume) := by
    rw [integrable_prod_iff' hH_meas]
    refine ⟨Eventually.of_forall fun t ↦ ?_, ?_⟩
    · dsimp only [H]
      by_cases htI : t ∈ Icc (-T) T
      · simp only [ite_eq_left htI]
        rcases le_or_gt t 0 with ht0 | ht0
        · have h0 : (fun x : E2 ↦ euclWave2PointSourceFun O (toLp 2 (x, t))) = 0 := by
            ext x
            exact euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (ht0.trans (norm_nonneg _))
          rw [h0]; exact integrable_zero _ _ _
        · exact integrable_spatial_euclWave2PointSourceFun O ht0
      · simp only [ite_eq_right htI]; exact integrable_zero _ _ _
    · have hslice : (fun t : ℝ ↦ ∫ x : E2, ‖H (x, t)‖) = (Ioc 0 T).indicator id := by
        ext t
        dsimp only [H]
        by_cases htI : t ∈ Icc (-T) T
        · simp only [ite_eq_left htI]
          rcases le_or_gt t 0 with ht0 | ht0
          · have hnot : t ∉ Ioc 0 T := fun h ↦ not_lt.mpr ht0 h.1
            rw [indicator_of_notMem hnot]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only
            rw [euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (ht0.trans (norm_nonneg _)),
              norm_zero]
            rfl
          · have hmem : t ∈ Ioc 0 T := ⟨ht0, htI.2⟩
            rw [indicator_of_mem hmem, id_eq]
            have hnn : ∀ x : E2,
                ‖euclWave2PointSourceFun O (toLp 2 (x, t))‖ =
                  euclWave2PointSourceFun O (toLp 2 (x, t)) :=
              fun x ↦ Real.norm_of_nonneg (euclWave2PointSourceFun_nonneg O _)
            simp_rw [hnn]
            exact integral_spatial_euclWave2PointSourceFun O ht0
        · have hnot : t ∉ Ioc 0 T := fun h ↦ htI ⟨by linarith [h.1], h.2⟩
          simp only [ite_eq_right htI, norm_zero, integral_zero, indicator_of_notMem hnot]
      rw [hslice, integrable_indicator_iff measurableSet_Ioc]
      exact continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let e : Spacetime2 ≃ᵐ E2 × ℝ := (MeasurableEquiv.toLp 2 (E2 × ℝ)).symm
  have htrans : Integrable (fun z : Spacetime2 ↦ H (e z)) volume :=
    ((WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E2 ℝ).integrable_comp_emb
      e.measurableEmbedding).mpr hH_int
  refine htrans.integrableOn.mono'
    (measurable_euclWave2PointSourceFun O).aestronglyMeasurable.restrict
    ((ae_restrict_mem hK.measurableSet).mono fun z hz ↦ ?_)
  have hz_box : e z ∈ univ ×ˢ Icc (-T) T := hK_sub hz
  have heq : H (e z) = euclWave2PointSourceFun O z := by
    change (if (e z).2 ∈ Icc (-T) T then euclWave2PointSourceFun O (toLp 2 (e z)) else 0) = _
    rw [ite_eq_left hz_box.2]; rfl
  rw [heq, Real.norm_of_nonneg (euclWave2PointSourceFun_nonneg O z)]

/-- Continuity of `euclWave2PointSourceFun O` away from the forward light-cone boundary
`z.snd = ‖z.fst - O‖`. -/
theorem continuousOn_euclWave2PointSourceFun_off_cone (O : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (euclWave2PointSourceFun O) {z : Spacetime2 | z.snd ≠ ‖z.fst - O‖} := by
  have hfst : Continuous (fun z : Spacetime2 ↦ ‖z.fst - O‖) :=
    continuous_norm.comp ((WithLp.fstL 2 ℝ E2 ℝ).continuous.sub continuous_const)
  have hsnd : Continuous (fun z : Spacetime2 ↦ z.snd) := (WithLp.sndL 2 ℝ E2 ℝ).continuous
  let R₁ : Set Spacetime2 := {z | ‖z.fst - O‖ < z.snd}
  let R₂ : Set Spacetime2 := {z | z.snd < ‖z.fst - O‖}
  have hR₁_open : IsOpen R₁ := isOpen_lt hfst hsnd
  have hR₂_open : IsOpen R₂ := isOpen_lt hsnd hfst
  have hc₁ : ContinuousOn (euclWave2PointSourceFun O) R₁ := by
    refine ContinuousOn.congr (f := fun z : Spacetime2 ↦
        (2 * Real.pi * Real.sqrt (z.snd ^ 2 - ‖z.fst - O‖ ^ 2))⁻¹) ?_ fun z hz ↦
      euclWave2PointSourceFun_of_lt hz
    refine (continuousOn_const.mul ((hsnd.continuousOn.pow 2).sub
      (hfst.continuousOn.pow 2)).sqrt).inv₀ fun z (hz : ‖z.fst - O‖ < z.snd) ↦ ?_
    have hpos : 0 < z.snd ^ 2 - ‖z.fst - O‖ ^ 2 := by nlinarith [norm_nonneg (z.fst - O)]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Real.sqrt_pos.mpr hpos).ne'
  have hc₂ : ContinuousOn (euclWave2PointSourceFun O) R₂ :=
    continuousOn_const.congr fun _ (hz : _ < ‖_ - O‖) ↦ euclWave2PointSourceFun_of_le hz.le
  intro z (hz : z.snd ≠ ‖z.fst - O‖)
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (hc₂.continuousAt (hR₂_open.mem_nhds hlt)).continuousWithinAt
  · exact (hc₁.continuousAt (hR₁_open.mem_nhds hgt)).continuousWithinAt

/-- Unboundedness of `euclWave2PointSourceFun O` approaching any point `z₀` on the forward
light-cone boundary `z₀.snd = ‖z₀.fst - O‖` from inside the cone. -/
theorem exists_euclWave2PointSourceFun_cone_gt (O : EuclideanSpace ℝ (Fin 2)) {z₀ : Spacetime2}
    (hz₀ : z₀.snd = ‖z₀.fst - O‖) {ε : ℝ} (hε : 0 < ε) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      WithLp.toLp 2 (z₀.fst, z₀.snd + δ) ∈ Metric.ball z₀ ε ∧
      B < euclWave2PointSourceFun O (WithLp.toLp 2 (z₀.fst, z₀.snd + δ)) := by
  have ht₀ : 0 ≤ z₀.snd := hz₀ ▸ norm_nonneg _
  set K := max B 0 + 1
  have hK : 0 < K := by positivity
  have h2piK : 0 < 2 * Real.pi * K := mul_pos (mul_pos two_pos Real.pi_pos) hK
  set c := ((2 * Real.pi * K)⁻¹) ^ 2 / (2 * z₀.snd + 1)
  have hc : 0 < c := div_pos (sq_pos_of_pos (inv_pos.mpr h2piK)) (by linarith)
  set δ := min (min (ε / 2) (1 / 2)) (c / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε) (by norm_num)) (half_pos hc)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  have hδ_le_one : δ ≤ 1 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
  have hδ_lt_c : δ < c := (min_le_right _ _).trans_lt (half_lt_self hc)
  refine ⟨δ, hδ_pos, hδ_lt_ε, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : toLp 2 (z₀.fst, z₀.snd + δ) - z₀ = toLp 2 ((0 : E2), δ) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
    rw [hdiff]
    have hsq := WithLp.prod_norm_sq_eq_of_L2 (toLp 2 ((0 : E2), δ))
    simp only [WithLp.toLp_fst, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, zero_add] at hsq
    have hnorm : ‖toLp 2 ((0 : E2), δ)‖ = δ := by
      nlinarith [norm_nonneg (toLp 2 ((0 : E2), δ)), hsq]
    linarith
  · have hlt : ‖(toLp 2 (z₀.fst, z₀.snd + δ)).fst - O‖ < (toLp 2 (z₀.fst, z₀.snd + δ)).snd := by
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, ← hz₀]; linarith
    rw [euclWave2PointSourceFun_of_lt hlt]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, ← hz₀]
    have hquad : (z₀.snd + δ) ^ 2 - z₀.snd ^ 2 < ((2 * Real.pi * K)⁻¹) ^ 2 := by
      have h1 : (z₀.snd + δ) ^ 2 - z₀.snd ^ 2 = δ * (2 * z₀.snd + δ) := by ring
      have h2 : δ * (2 * z₀.snd + δ) ≤ δ * (2 * z₀.snd + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      have h3 : δ * (2 * z₀.snd + 1) < c * (2 * z₀.snd + 1) :=
        mul_lt_mul_of_pos_right hδ_lt_c (by linarith)
      have h4 : c * (2 * z₀.snd + 1) = ((2 * Real.pi * K)⁻¹) ^ 2 :=
        div_mul_cancel₀ _ (by linarith)
      linarith
    have hsqrt_pos : 0 < Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hsqrt_lt : Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2) < (2 * Real.pi * K)⁻¹ := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr h2piK.le)]
      exact Real.sqrt_lt_sqrt (by nlinarith) hquad
    have hprod_pos : 0 < 2 * Real.pi * Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2) :=
      mul_pos (mul_pos two_pos Real.pi_pos) hsqrt_pos
    have hprod_lt : 2 * Real.pi * Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2) < K⁻¹ := by
      calc 2 * Real.pi * Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2)
          < 2 * Real.pi * (2 * Real.pi * K)⁻¹ :=
            mul_lt_mul_of_pos_left hsqrt_lt (mul_pos two_pos Real.pi_pos)
        _ = K⁻¹ := by field_simp [Real.pi_ne_zero, hK.ne']
    have hgt : K < (2 * Real.pi * Real.sqrt ((z₀.snd + δ) ^ 2 - z₀.snd ^ 2))⁻¹ := by
      simpa using inv_strictAnti₀ hprod_pos hprod_lt
    exact (lt_of_le_of_lt (le_max_left B 0) (by linarith)).trans hgt

/-- `euclWave2PointSourceFun O` is pointwise consistent on the whole spacetime `Spacetime2`. -/
theorem isPointwiseConsistentOn_euclWave2PointSourceFun (O : EuclideanSpace ℝ (Fin 2)) :
    IsPointwiseConsistentOn ⊤ (euclWave2PointSourceFun O) := by
  let R : Set Spacetime2 := {z | z.snd ≠ ‖z.fst - O‖}
  have hR_open : IsOpen R := isOpen_ne_fun (WithLp.sndL 2 ℝ E2 ℝ).continuous
    (continuous_norm.comp ((WithLp.fstL 2 ℝ E2 ℝ).continuous.sub continuous_const))
  refine isPointwiseConsistentOn_of_continuousOn_of_unbounded hR_open
    ((continuousOn_euclWave2PointSourceFun_off_cone O).mono inter_subset_left) ?_
  intro z₀ hz₀ ε hε M
  have hz₀_eq : z₀.snd = ‖z₀.fst - O‖ := not_ne_iff.mp hz₀.2
  obtain ⟨δ, hδ_pos, _, hz₁_ball, hz₁_gt⟩ := exists_euclWave2PointSourceFun_cone_gt O hz₀_eq hε M
  set z₁ : Spacetime2 := toLp 2 (z₀.fst, z₀.snd + δ)
  have hz₁_R : z₁ ∈ R := by
    change z₁.snd ≠ ‖z₁.fst - O‖
    simp only [z₁, WithLp.toLp_fst, WithLp.toLp_snd, ← hz₀_eq]; linarith
  let W : Set Spacetime2 :=
    (R ∩ Metric.ball z₀ ε) ∩ {z | M < |euclWave2PointSourceFun O z|}
  have hW_open : IsOpen W := by
    have hc : ContinuousOn (fun z ↦ |euclWave2PointSourceFun O z|) (R ∩ Metric.ball z₀ ε) :=
      continuous_abs.comp_continuousOn
        ((continuousOn_euclWave2PointSourceFun_off_cone O).mono inter_subset_left)
    exact hc.isOpen_inter_preimage (hR_open.inter Metric.isOpen_ball) isOpen_Ioi
  refine ⟨W, hW_open, ⟨z₁, ⟨hz₁_R, hz₁_ball⟩, hz₁_gt.trans_le (le_abs_self _)⟩,
    fun _ hz ↦ ⟨hz.1.2, trivial⟩, fun _ hz ↦ hz.2⟩

/-- Positive-time support bounds `[t_min, t_max] ⊂ (0, ∞)` for a temporal test function
`η ∈ 𝓓(posTimeOpens, ℝ)`. -/
theorem exists_pos_Icc_of_testFunction_posTimeOpens (η : 𝓓(posTimeOpens, ℝ)) :
    ∃ t_min t_max : ℝ, 0 < t_min ∧ t_min ≤ t_max ∧
      ∀ t : ℝ, η t ≠ 0 → t ∈ Set.Icc t_min t_max := by
  rcases (tsupport (η : ℝ → ℝ)).eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, 1, one_pos, le_rfl, fun t ht ↦ ?_⟩
    exact False.elim (ht (image_eq_zero_of_notMem_tsupport (by simp [hemp])))
  · have hK : IsCompact (tsupport (η : ℝ → ℝ)) := η.hasCompactSupport.isCompact
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨t_max, ht_max_mem, ht_max⟩ := hK.exists_isMaxOn hne continuous_id.continuousOn
    have ht_min_pos : 0 < t_min := η.tsupport_subset ht_min_mem
    refine ⟨t_min, t_max, ht_min_pos, ht_min ht_max_mem, fun t ht ↦ ?_⟩
    have hmem : t ∈ tsupport (η : ℝ → ℝ) := subset_tsupport _ ht
    exact ⟨ht_min hmem, ht_max hmem⟩

/-- Positive-time smearing of `euclWave2PointSourceFun O` has compact support in `ℝ²`. -/
theorem hasCompactSupport_temporalSmear_euclWave2PointSourceFun
    (O : EuclideanSpace ℝ (Fin 2)) (η : 𝓓(posTimeOpens, ℝ)) :
    HasCompactSupport (temporalSmear η (euclWave2PointSourceFun O)) := by
  obtain ⟨_, t_max, _, _, hsupp⟩ := exists_pos_Icc_of_testFunction_posTimeOpens η
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall O t_max) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hout
  apply hx
  rw [temporalSmear_apply]
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hout
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hη : η t = 0
  · simp [hη]
  · have ht_le : t ≤ t_max := (hsupp t hη).2
    rw [euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (ht_le.trans hout.le), mul_zero]

private def smearKernel (O : E2) (η : 𝓓(posTimeOpens, ℝ)) (p : E2 × ℝ) : ℝ :=
  if 0 < ‖p.1 - O‖ ^ 2 + p.2 ^ 2 then
    η (Real.sqrt (‖p.1 - O‖ ^ 2 + p.2 ^ 2)) / Real.sqrt (‖p.1 - O‖ ^ 2 + p.2 ^ 2)
  else 0

private lemma contDiff_smearKernel (O : E2) (η : 𝓓(posTimeOpens, ℝ)) :
    ContDiff ℝ ∞ (smearKernel O η) := by
  obtain ⟨t_min, _, ht_min_pos, _, hsupp⟩ := exists_pos_Icc_of_testFunction_posTimeOpens η
  let Q : E2 × ℝ → ℝ := fun p ↦ ‖p.1 - O‖ ^ 2 + p.2 ^ 2
  have hQ_smooth : ContDiff ℝ ∞ Q := by
    have hnorm_sq : Q = fun p : E2 × ℝ ↦
        ((EuclideanSpace.proj 0 p.1 - O 0) ^ 2 + (EuclideanSpace.proj 1 p.1 - O 1) ^ 2) +
          p.2 ^ 2 := by
      ext p; simp [Q, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
    rw [hnorm_sq]; fun_prop
  rw [contDiff_iff_contDiffAt]
  intro p
  let W₁ : Set (E2 × ℝ) := {q | (t_min / 2) ^ 2 < Q q}
  let W₂ : Set (E2 × ℝ) := {q | Q q < t_min ^ 2}
  have htm_sq : 0 < (t_min / 2) ^ 2 := sq_pos_of_pos (half_pos ht_min_pos)
  by_cases hp : (t_min / 2) ^ 2 < Q p
  · have hsqrt : ContDiffOn ℝ ∞ (fun q : E2 × ℝ ↦ Real.sqrt (Q q)) W₁ :=
      hQ_smooth.contDiffOn.sqrt fun _ (hq : (t_min / 2) ^ 2 < Q _) ↦ (htm_sq.trans hq).ne'
    have hk₁ : ContDiffOn ℝ ∞ (smearKernel O η) W₁ :=
      (η.contDiff.comp_contDiffOn hsqrt |>.div hsqrt fun _ (hq : (t_min / 2) ^ 2 < Q _) ↦
        (Real.sqrt_pos.mpr (htm_sq.trans hq)).ne').congr
        fun _ (hq : (t_min / 2) ^ 2 < Q _) ↦ ite_eq_left (htm_sq.trans hq)
    exact hk₁.contDiffAt ((isOpen_lt continuous_const hQ_smooth.continuous).mem_nhds hp)
  · have hp₂ : p ∈ W₂ := show Q p < t_min ^ 2 by nlinarith [not_lt.mp hp]
    have hk₂ : ContDiffOn ℝ ∞ (smearKernel O η) W₂ := by
      refine contDiffOn_const (c := 0) |>.congr fun q (hq : Q q < t_min ^ 2) ↦ ?_
      change (if 0 < Q q then η (Real.sqrt (Q q)) / Real.sqrt (Q q) else 0) = 0
      split_ifs with hq0
      · have hlt : Real.sqrt (Q q) < t_min := by
          rw [← Real.sqrt_sq ht_min_pos.le]; exact Real.sqrt_lt_sqrt hq0.le hq
        have hη0 : η (Real.sqrt (Q q)) = 0 := by by_contra hne; linarith [(hsupp _ hne).1]
        rw [hη0, zero_div]
      · rfl
    exact hk₂.contDiffAt ((isOpen_lt hQ_smooth.continuous continuous_const).mem_nhds hp₂)

private lemma integrable_and_temporalSmear_eq_smearKernel (O : E2) (η : 𝓓(posTimeOpens, ℝ))
    (x : E2) :
    Integrable (fun t : ℝ ↦ η t * euclWave2PointSourceFun O (toLp 2 (x, t))) volume ∧
      temporalSmear η (euclWave2PointSourceFun O) x =
        (2 * Real.pi)⁻¹ * ∫ u in Ioi (0 : ℝ), smearKernel O η (x, u) := by
  obtain ⟨_, t_max, _, _, hsupp⟩ := exists_pos_Icc_of_testFunction_posTimeOpens η
  set r := ‖x - O‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  let g_rad : ℝ → ℝ := fun t ↦ η t * (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹
  have hind : (fun t : ℝ ↦ η t * euclWave2PointSourceFun O (toLp 2 (x, t))) =
      (Ioi r).indicator g_rad := by
    ext t
    by_cases ht : r < t
    · rw [indicator_of_mem ht, euclWave2PointSourceFun_of_lt (z := toLp 2 (x, t)) ht,
        WithLp.toLp_fst, WithLp.toLp_snd]
    · rw [indicator_of_notMem ht,
        euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (not_lt.mp ht), mul_zero]
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (r ^ 2 + u ^ 2)
  let f' : ℝ → ℝ := fun u ↦ u / Real.sqrt (r ^ 2 + u ^ 2)
  have hf_img : f '' Ioi 0 = Ioi r := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← Real.sqrt_sq hr_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
    · intro ht
      have ht_pos : 0 < t := hr_nn.trans_lt ht
      have hsub : 0 < t ^ 2 - r ^ 2 := by nlinarith
      exact ⟨Real.sqrt (t ^ 2 - r ^ 2), Real.sqrt_pos.mpr hsub, by
        dsimp [f]; rw [Real.sq_sqrt hsub.le, add_sub_cancel, Real.sqrt_sq ht_pos.le]⟩
  have hf_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' u) (Ioi 0) u := fun u (hu : 0 < u) ↦ by
    have hpos : 0 < r ^ 2 + u ^ 2 := by positivity
    have hd : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2) (2 * u) u :=
      ((hasDerivAt_pow 2 u).const_add (r ^ 2)).congr_deriv (by ring)
    refine (hd.sqrt hpos.ne').congr_deriv ?_ |>.hasDerivWithinAt
    have hne : Real.sqrt (r ^ 2 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp [f']; field_simp [hne]
  have hf_inj : InjOn f (Ioi 0) := fun u₁ (hu₁ : 0 < u₁) u₂ (hu₂ : 0 < u₂) heq ↦ by
    have hsq := congrArg (· ^ 2) heq
    dsimp [f] at hsq
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    nlinarith
  have hcongr : EqOn (fun u : ℝ ↦ |f' u| • g_rad (f u))
      (fun u ↦ (2 * Real.pi)⁻¹ * smearKernel O η (x, u)) (Ioi 0) := fun u (hu : 0 < u) ↦ by
    have hpos : 0 < r ^ 2 + u ^ 2 := by positivity
    have hfu_pos : 0 < f u := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt ((f u) ^ 2 - r ^ 2) = u := by
      dsimp [f]; rw [Real.sq_sqrt hpos.le, add_sub_cancel_left, Real.sqrt_sq hu.le]
    dsimp only [g_rad]
    rw [abs_of_nonneg (div_nonneg hu.le hfu_pos.le), smul_eq_mul, hsq]
    change (u / Real.sqrt (r ^ 2 + u ^ 2)) * (η (f u) * (2 * Real.pi * u)⁻¹) =
      (2 * Real.pi)⁻¹ * (if 0 < r ^ 2 + u ^ 2 then η (f u) / f u else 0)
    rw [ite_eq_left hpos]
    dsimp only [f]
    field_simp [Real.pi_ne_zero, hu.ne', hfu_pos.ne']
  have hk_cs : HasCompactSupport (fun u : ℝ ↦ smearKernel O η (x, u)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(t_max + 1)) (b := t_max + 1)) fun u hu ↦ ?_
    rw [Function.mem_support] at hu; by_contra hout; apply hu
    have habs : t_max + 1 < |u| := by rwa [mem_Icc, ← abs_le, not_le] at hout
    have hgt : t_max < Real.sqrt (r ^ 2 + u ^ 2) :=
      (by linarith : t_max < |u|).trans_le (by
        rw [← Real.sqrt_sq (abs_nonneg u), sq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r]))
    have hη0 : η (Real.sqrt (r ^ 2 + u ^ 2)) = 0 := by by_contra hne; linarith [(hsupp _ hne).2]
    change (if 0 < r ^ 2 + u ^ 2 then
      η (Real.sqrt (r ^ 2 + u ^ 2)) / Real.sqrt (r ^ 2 + u ^ 2) else 0) = 0
    split_ifs <;> simp [hη0]
  refine ⟨?_, ?_⟩
  · rw [hind, integrable_indicator_iff measurableSet_Ioi, ← hf_img]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul (f' := f') (g := g_rad)
      measurableSet_Ioi hf_deriv hf_inj).mpr ?_
    have hk_cont : Continuous (fun u : ℝ ↦ (2 * Real.pi)⁻¹ * smearKernel O η (x, u)) :=
      continuous_const.mul ((contDiff_smearKernel O η).continuous.comp
        (continuous_const.prodMk continuous_id))
    exact ((hk_cont.integrable_of_hasCompactSupport hk_cs.mul_left).integrableOn).congr_fun
      (fun u hu ↦ (hcongr hu).symm) measurableSet_Ioi
  · rw [temporalSmear_apply, hind, integral_indicator measurableSet_Ioi, ← hf_img,
      integral_image_eq_integral_abs_deriv_smul (f' := f') measurableSet_Ioi hf_deriv hf_inj g_rad,
      setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- Integrability of the temporal slice `t ↦ η t * euclWave2PointSourceFun O (x, t)` for every
positive-time test function `η` and every spatial point `x ∈ ℝ²`. -/
theorem integrable_temporalSmear_euclWave2PointSourceFun_slice
    (O : EuclideanSpace ℝ (Fin 2)) (η : 𝓓(posTimeOpens, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun t : ℝ ↦ η t * euclWave2PointSourceFun O (WithLp.toLp 2 (x, t)))
      MeasureTheory.volume :=
  (integrable_and_temporalSmear_eq_smearKernel O η x).1

/-- Positive-time smearing of `euclWave2PointSourceFun O` is globally `C^∞` on `ℝ²`. -/
theorem contDiff_temporalSmear_euclWave2PointSourceFun
    (O : EuclideanSpace ℝ (Fin 2)) (η : 𝓓(posTimeOpens, ℝ)) :
    ContDiff ℝ ∞ (temporalSmear η (euclWave2PointSourceFun O)) := by
  obtain ⟨_, t_max, _, _, hsupp⟩ := exists_pos_Icc_of_testFunction_posTimeOpens η
  let α := Set.Icc (0 : ℝ) (t_max + 1)
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let ν : Measure α := Measure.comap Subtype.val volume
  have h1_int : Integrable (fun _ : α ↦ (1 : ℝ)) ν :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp continuousOn_const.integrableOn_Icc
  have hint_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : E2 ↦ ∫ y : α, (1 : ℝ) • smearKernel O η (x, y.1) ∂ν) univ :=
    contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) h1_int continuous_subtype_val
      isOpen_univ ((contDiff_smearKernel O η).of_le (by simp)).contDiffOn fun _ _ _ ↦ mem_univ _
  have hsm_top : ContDiff ℝ (⊤ : ℕ∞) (temporalSmear η (euclWave2PointSourceFun O)) := by
    have heq : temporalSmear η (euclWave2PointSourceFun O) =
        fun x : E2 ↦ (2 * Real.pi)⁻¹ * ∫ y : α, (1 : ℝ) • smearKernel O η (x, y.1) ∂ν := by
      ext x
      rw [(integrable_and_temporalSmear_eq_smearKernel O η x).2]
      congr 1
      simp only [one_smul]
      rw [integral_subtype_comap measurableSet_Icc (fun u ↦ smearKernel O η (x, u)),
        integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext u
      by_cases hu_pos : 0 < u
      · by_cases hu_le : u ≤ t_max + 1
        · rw [indicator_of_mem hu_pos, indicator_of_mem (mem_Ioc.mpr ⟨hu_pos, hu_le⟩)]
        · rw [indicator_of_mem hu_pos, indicator_of_notMem (fun h ↦ hu_le (mem_Ioc.mp h).2)]
          have hgt : t_max < Real.sqrt (‖x - O‖ ^ 2 + u ^ 2) :=
            calc t_max < u := by linarith [not_le.mp hu_le]
              _ = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_pos.le).symm
              _ ≤ Real.sqrt (‖x - O‖ ^ 2 + u ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖x - O‖])
          have hη0 : η (Real.sqrt (‖x - O‖ ^ 2 + u ^ 2)) = 0 := by
            by_contra hne; linarith [(hsupp _ hne).2]
          change (if 0 < ‖x - O‖ ^ 2 + u ^ 2 then
            η (Real.sqrt (‖x - O‖ ^ 2 + u ^ 2)) / Real.sqrt (‖x - O‖ ^ 2 + u ^ 2) else 0) = 0
          split_ifs <;> simp [hη0]
      · rw [indicator_of_notMem hu_pos, indicator_of_notMem (fun h ↦ hu_pos (mem_Ioc.mp h).1)]
    rw [heq]
    exact contDiff_const.mul (contDiffOn_univ.mp hint_sm)
  exact contDiff_infty.mpr fun n ↦ hsm_top.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Nonsingular hyperbolic-cosine representation of `temporalSmear η (euclWave2PointSourceFun O) x`
for `x ≠ O`. -/
theorem temporalSmear_euclWave2PointSourceFun_eq_integral_cosh
    (O : EuclideanSpace ℝ (Fin 2)) (η : 𝓓(posTimeOpens, ℝ)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ O) :
    temporalSmear η (euclWave2PointSourceFun O) x =
      (2 * Real.pi)⁻¹ * ∫ τ in Set.Ioi (0 : ℝ), η (‖x - O‖ * Real.cosh τ) := by
  set r := ‖x - O‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let g_rad : ℝ → ℝ := fun t ↦ η t * (2 * Real.pi * Real.sqrt (t ^ 2 - r ^ 2))⁻¹
  rw [temporalSmear_apply]
  have hind : (fun t : ℝ ↦ η t * euclWave2PointSourceFun O (toLp 2 (x, t))) =
      (Ioi r).indicator g_rad := by
    ext t
    by_cases ht : r < t
    · rw [indicator_of_mem ht, euclWave2PointSourceFun_of_lt (z := toLp 2 (x, t)) ht,
        WithLp.toLp_fst, WithLp.toLp_snd]
    · rw [indicator_of_notMem ht,
        euclWave2PointSourceFun_of_le (z := toLp 2 (x, t)) (not_lt.mp ht), mul_zero]
  rw [hind, integral_indicator measurableSet_Ioi]
  let f : ℝ → ℝ := fun τ ↦ r * Real.cosh τ
  let f' : ℝ → ℝ := fun τ ↦ r * Real.sinh τ
  have hf_img : f '' Ioi 0 = Ioi r := by
    ext t; simp only [mem_image, mem_Ioi]; constructor
    · rintro ⟨τ, hτ, rfl⟩
      have hgt : 1 < Real.cosh τ := Real.one_lt_cosh.mpr hτ.ne'
      nlinarith
    · intro ht
      have hdiv : 1 < t / r := (one_lt_div hr_pos).mpr ht
      exact ⟨Real.arcosh (t / r), Real.arcosh_pos hdiv, by
        dsimp [f]; rw [Real.cosh_arcosh hdiv.le, mul_div_cancel₀ t hr_pos.ne']⟩
  have hf_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' τ) (Ioi 0) τ :=
    fun τ _ ↦ ((Real.hasDerivAt_cosh τ).const_mul r).hasDerivWithinAt
  have hf_inj : InjOn f (Ioi 0) := fun _ hτ₁ _ hτ₂ heq ↦
    Real.cosh_injOn (le_of_lt hτ₁) (le_of_lt hτ₂) (mul_left_cancel₀ hr_pos.ne' heq)
  rw [← hf_img, integral_image_eq_integral_abs_deriv_smul (f' := f') measurableSet_Ioi
    hf_deriv hf_inj g_rad]
  have hcongr : EqOn (fun τ : ℝ ↦ |f' τ| • g_rad (f τ))
      (fun τ ↦ (2 * Real.pi)⁻¹ * η (r * Real.cosh τ)) (Ioi 0) := fun τ (hτ : 0 < τ) ↦ by
    have hsinh_pos : 0 < Real.sinh τ := Real.sinh_pos_iff.mpr hτ
    have hf'_pos : 0 < f' τ := mul_pos hr_pos hsinh_pos
    have hsq : Real.sqrt ((f τ) ^ 2 - r ^ 2) = r * Real.sinh τ := by
      dsimp [f]
      have hid : (r * Real.cosh τ) ^ 2 - r ^ 2 = (r * Real.sinh τ) ^ 2 := by
        linear_combination r ^ 2 * Real.cosh_sq_sub_sinh_sq τ
      rw [hid, Real.sqrt_sq hf'_pos.le]
    dsimp only [g_rad]
    rw [abs_of_pos hf'_pos, smul_eq_mul, hsq]
    dsimp only [f', f]
    field_simp [Real.pi_ne_zero, hr_pos.ne', hsinh_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

end FreeSpaceSmearing

end PDE.CornerDiffraction

end

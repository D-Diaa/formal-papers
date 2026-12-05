/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.HalfPlane
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Cayley Transform and the Hilbert Hardy Space $H^2(\mathbb{C}_+)$

This module constructs the Cayley unitary isomorphism between the unit-disc Hardy Hilbert space
`TauCeti.HardySpace` ($H^2(\mathbb{T}) \subseteq L^2(\mathbb{T}, m)$) and the open right
half-plane Hardy Hilbert space `Hardy.HalfPlaneHardy`
($H^2(\mathbb{C}_+) \subseteq L^2(\mathbb{R}, \mathrm{d}y)$), together with the analytic
extension `Hardy.HalfPlaneHardy.halfPlaneFunction` on `Complex.openRightHalfPlane`.

## Main declarations

- Cayley maps and boundary change of variables:
  `Hardy.cayleyDiskToHalfPlane`, `Hardy.cayleyHalfPlaneToDisk`,
  `Hardy.cayleyRealToCircle`, `Hardy.cayleyBoundaryToReal`,
  `Hardy.ae_ne_half_haarAddCircle`,
  `Hardy.measurableEmbedding_cayleyRealToCircle`,
  `Hardy.lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle`,
  `Hardy.ae_comp_cayleyRealToCircle_iff`, `Hardy.ae_comp_cayleyBoundaryToReal_iff`.
- Unitary $L^2$ isomorphism:
  `Hardy.cayleyL2Equiv`, `Hardy.cayleyL2Equiv_ae`, `Hardy.cayleyL2Equiv_symm_ae`.
- Half-plane Hardy space and analytic extension:
  `Hardy.halfPlaneHardySubmodule`, `Hardy.HalfPlaneHardy`,
  `Hardy.isClosed_halfPlaneHardySubmodule`, `Hardy.cayleyHardyEquiv`,
  `Hardy.HalfPlaneHardy.halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.analyticOnNhd_halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.differentiableOn_halfPlaneFunction`,
  `Hardy.HalfPlaneHardy.eqOn_halfPlaneFunction_zero_iff`,
  `Hardy.HalfPlaneHardy.norm_halfPlaneFunction_le`,
  `Hardy.HalfPlaneHardy.ae_eq_of_tendsto_halfPlaneFunction`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace Real

open TauCeti

namespace Hardy

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma haar_vol : (volume : Measure UnitAddCircle) = μT := by
  simp [μT, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

/-! ### Cayley Transform Maps and Domain Geometry -/

section CayleyMaps

/-- The involutive Cayley map $z \mapsto (1 - z) / (1 + z)$ from the open unit disc
$\mathbb{D}$ onto the open right half-plane $\mathbb{C}_+$. -/
def cayleyDiskToHalfPlane (z : ℂ) : ℂ := (1 - z) / (1 + z)

/-- The involutive Cayley map $s \mapsto (1 - s) / (1 + s)$ from the open right half-plane
$\mathbb{C}_+$ onto the open unit disc $\mathbb{D}$. -/
def cayleyHalfPlaneToDisk (s : ℂ) : ℂ := (1 - s) / (1 + s)

/-- Explicit formula for `Hardy.cayleyDiskToHalfPlane`. -/
theorem cayleyDiskToHalfPlane_def (z : ℂ) : cayleyDiskToHalfPlane z = (1 - z) / (1 + z) := by rfl

/-- Explicit formula for `Hardy.cayleyHalfPlaneToDisk`. -/
theorem cayleyHalfPlaneToDisk_def (s : ℂ) : cayleyHalfPlaneToDisk s = (1 - s) / (1 + s) := by rfl

/-- Every point of the open unit disc satisfies $1 + z \ne 0$. -/
theorem one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := fun h ↦ by
  have hz' : z = -1 := eq_neg_of_add_eq_zero_right h
  rw [hz', norm_neg, norm_one] at hz; exact lt_irrefl 1 hz

/-- Every point of the closed right half-plane satisfies $1 + s \ne 0$. -/
theorem one_add_ne_zero_of_re_nonneg {s : ℂ} (hs : 0 ≤ s.re) : 1 + s ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre; linarith

/-- On the open right half-plane, $1 + s \ne 0$. -/
theorem one_add_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : 1 + s ≠ 0 :=
  one_add_ne_zero_of_re_nonneg hs.le

/-- On the imaginary axis, $1 + i y \ne 0$ for every $y \in \mathbb{R}$. -/
theorem one_add_I_mul_ne_zero (y : ℝ) : (1 : ℂ) + Complex.I * (y : ℂ) ≠ 0 :=
  one_add_ne_zero_of_re_nonneg (by simp)

/-- Adding $1$ to `cayleyDiskToHalfPlane z` simplifies to $2 / (1 + z)$. -/
theorem one_add_cayleyDiskToHalfPlane {z : ℂ} (hz : 1 + z ≠ 0) :
    1 + cayleyDiskToHalfPlane z = 2 / (1 + z) := by
  rw [cayleyDiskToHalfPlane_def]; field_simp [hz]; ring

/-- Adding $1$ to `cayleyHalfPlaneToDisk s` simplifies to $2 / (1 + s)$. -/
theorem one_add_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    1 + cayleyHalfPlaneToDisk s = 2 / (1 + s) := by
  rw [cayleyHalfPlaneToDisk_def]; field_simp [hs]; ring

/-- The Cayley transform is left-involutive wherever $1 + z \ne 0$. -/
@[simp] theorem cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane {z : ℂ} (hz : 1 + z ≠ 0) :
    cayleyHalfPlaneToDisk (cayleyDiskToHalfPlane z) = z := by
  rw [cayleyHalfPlaneToDisk_def, cayleyDiskToHalfPlane_def]; field_simp [hz]; ring

/-- The Cayley transform is right-involutive wherever $1 + s \ne 0$. -/
@[simp] theorem cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    cayleyDiskToHalfPlane (cayleyHalfPlaneToDisk s) = s :=
  cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hs

/-- Complex conjugation commutes with `cayleyDiskToHalfPlane`. -/
@[simp] theorem cayleyDiskToHalfPlane_conj (z : ℂ) :
    cayleyDiskToHalfPlane (starRingEnd ℂ z) = starRingEnd ℂ (cayleyDiskToHalfPlane z) := by
  simp [cayleyDiskToHalfPlane_def]

/-- Complex conjugation commutes with `cayleyHalfPlaneToDisk`. -/
@[simp] theorem cayleyHalfPlaneToDisk_conj (s : ℂ) :
    cayleyHalfPlaneToDisk (starRingEnd ℂ s) = starRingEnd ℂ (cayleyHalfPlaneToDisk s) := by
  simp [cayleyHalfPlaneToDisk_def]

/-- Real part formula for `cayleyDiskToHalfPlane z`. -/
theorem re_cayleyDiskToHalfPlane (z : ℂ) :
    (cayleyDiskToHalfPlane z).re = (1 - ‖z‖ ^ 2) / Complex.normSq (1 + z) := by
  rw [cayleyDiskToHalfPlane_def, div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.mul_re,
    div_eq_mul_inv,
    show ((1 - z) * starRingEnd ℂ (1 + z)).re = 1 - ‖z‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring]
  simp

/-- `cayleyDiskToHalfPlane` maps the open unit disc into the open right half-plane. -/
theorem cayleyDiskToHalfPlane_mem_openRightHalfPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    cayleyDiskToHalfPlane z ∈ Complex.openRightHalfPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hz1
  rw [Complex.mem_openRightHalfPlane_iff, re_cayleyDiskToHalfPlane]
  exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr hne)

/-- Disc defect identity $1 - \|(1 - s)/(1 + s)\|^2 = 4 \mathrm{Re}\,s / \|1 + s\|^2$. -/
theorem one_sub_norm_sq_cayleyHalfPlaneToDisk {s : ℂ} (hs : 1 + s ≠ 0) :
    1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2 = 4 * s.re / ‖1 + s‖ ^ 2 := by
  rw [cayleyHalfPlaneToDisk_def, norm_div, div_pow]
  have hpos : ‖1 + s‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)
  have hdiff : ‖1 + s‖ ^ 2 - ‖1 - s‖ ^ 2 = 4 * s.re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  field_simp [hpos]; linarith

/-- `cayleyHalfPlaneToDisk` maps the open right half-plane into the open unit disc. -/
theorem cayleyHalfPlaneToDisk_mem_ball {s : ℂ} (hs : s ∈ Complex.openRightHalfPlane) :
    cayleyHalfPlaneToDisk s ∈ Metric.ball (0 : ℂ) 1 := by
  have hs' : 0 < s.re := Complex.mem_openRightHalfPlane_iff.mp hs
  have hne : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs'
  have hdef : 0 < 1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2 := by
    rw [one_sub_norm_sq_cayleyHalfPlaneToDisk hne]
    exact div_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (cayleyHalfPlaneToDisk s)]

/-- On the open right half-plane, `cayleyHalfPlaneToDisk` has norm strictly less than $1$. -/
theorem norm_cayleyHalfPlaneToDisk_lt_one {s : ℂ} (hs : 0 < s.re) :
    ‖cayleyHalfPlaneToDisk s‖ < 1 :=
  mem_ball_zero_iff.mp (cayleyHalfPlaneToDisk_mem_ball (Complex.mem_openRightHalfPlane_iff.mpr hs))

/-- On the imaginary axis, `cayleyHalfPlaneToDisk (i * y)` has modulus $1$. -/
theorem norm_cayleyHalfPlaneToDisk_I_mul (y : ℝ) :
    ‖cayleyHalfPlaneToDisk (Complex.I * (y : ℂ))‖ = 1 := by
  have hsq : 1 - ‖cayleyHalfPlaneToDisk (Complex.I * (y : ℂ))‖ ^ 2 = 0 := by
    rw [one_sub_norm_sq_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]; simp
  nlinarith [norm_nonneg (cayleyHalfPlaneToDisk (Complex.I * (y : ℂ)))]

/-- `cayleyDiskToHalfPlane` is a bijection from `Metric.ball 0 1` onto
`Complex.openRightHalfPlane`. -/
theorem bijOn_cayleyDiskToHalfPlane :
    Set.BijOn cayleyDiskToHalfPlane (Metric.ball (0 : ℂ) 1) Complex.openRightHalfPlane := by
  refine ⟨fun _ hz ↦ cayleyDiskToHalfPlane_mem_openRightHalfPlane hz,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
      (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz₁)),
      ← cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
      (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz₂)), heq]
  · exact ⟨cayleyHalfPlaneToDisk s, cayleyHalfPlaneToDisk_mem_ball hs,
      cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
        (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs))⟩

/-- `cayleyHalfPlaneToDisk` is a bijection from `Complex.openRightHalfPlane` onto
`Metric.ball 0 1`. -/
theorem bijOn_cayleyHalfPlaneToDisk :
    Set.BijOn cayleyHalfPlaneToDisk Complex.openRightHalfPlane (Metric.ball (0 : ℂ) 1) := by
  refine ⟨fun _ hs ↦ cayleyHalfPlaneToDisk_mem_ball hs,
    fun s₁ hs₁ s₂ hs₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
      (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs₁)),
      ← cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk
      (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs₂)), heq]
  · exact ⟨cayleyDiskToHalfPlane z, cayleyDiskToHalfPlane_mem_openRightHalfPlane hz,
      cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane
        (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz))⟩

/-- `cayleyDiskToHalfPlane` is holomorphic on the open unit disc. -/
theorem differentiableOn_cayleyDiskToHalfPlane :
    DifferentiableOn ℂ cayleyDiskToHalfPlane (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_const 1).sub differentiableOn_id).div
    ((differentiableOn_const 1).add differentiableOn_id) fun _ hz ↦
      one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-- `cayleyHalfPlaneToDisk` is holomorphic on the open right half-plane. -/
theorem differentiableOn_cayleyHalfPlaneToDisk :
    DifferentiableOn ℂ cayleyHalfPlaneToDisk Complex.openRightHalfPlane :=
  ((differentiableOn_const 1).sub differentiableOn_id).div
    ((differentiableOn_const 1).add differentiableOn_id) fun _ hs ↦
      one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs)

/-- `cayleyHalfPlaneToDisk` is analytic on the open right half-plane. -/
theorem analyticOnNhd_cayleyHalfPlaneToDisk :
    AnalyticOnNhd ℂ cayleyHalfPlaneToDisk Complex.openRightHalfPlane :=
  differentiableOn_cayleyHalfPlaneToDisk.analyticOnNhd Complex.isOpen_openRightHalfPlane

end CayleyMaps

/-! ### Boundary Cayley Maps and Measure Change of Variables -/

section BoundaryMaps

/-- The Cayley boundary map $\mathbb{R} \to \mathbb{T}$ sending $y \in \mathbb{R}$ to
$-\arctan(y)/\pi \pmod 1$, so that $e^{2\pi i \psi(y)} = (1 - i y)/(1 + i y)$. -/
def cayleyRealToCircle (y : ℝ) : UnitAddCircle :=
  ((-(Real.arctan y / Real.pi) : ℝ) : UnitAddCircle)

/-- The inverse Cayley boundary map $\mathbb{T} \to \mathbb{R}$ sending $t \in (-1/2, 1/2]$ to
$-\tan(\pi t)$, so that $(1 - e^{2\pi i t})/(1 + e^{2\pi i t}) = i y$ for $t \ne 1/2$. -/
def cayleyBoundaryToReal (t : UnitAddCircle) : ℝ :=
  -Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ))

/-- Explicit formula for `Hardy.cayleyRealToCircle`. -/
theorem cayleyRealToCircle_def (y : ℝ) :
    cayleyRealToCircle y = ((-(Real.arctan y / Real.pi) : ℝ) : UnitAddCircle) := by rfl

/-- Explicit formula for `Hardy.cayleyBoundaryToReal`. -/
theorem cayleyBoundaryToReal_def (t : UnitAddCircle) :
    cayleyBoundaryToReal t = -Real.tan (Real.pi * (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ)) :=
  by rfl

private lemma neg_arctan_div_pi_mem_Ioo (y : ℝ) :
    -(Real.arctan y / Real.pi) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := Real.neg_pi_div_two_lt_arctan y
  have h2 := Real.arctan_lt_pi_div_two y
  exact ⟨by have : Real.arctan y / Real.pi < 1 / 2 := (div_lt_iff₀ hpi).mpr (by linarith)
            linarith,
         by have : -(1 / 2 : ℝ) < Real.arctan y / Real.pi := (lt_div_iff₀ hpi).mpr (by linarith)
            linarith⟩

private lemma neg_arctan_div_pi_mem_Ioc (y : ℝ) :
    -(Real.arctan y / Real.pi) ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
  let h := neg_arctan_div_pi_mem_Ioo y; ⟨h.1, by linarith [h.2]⟩

/-- `cayleyRealToCircle` is continuous. -/
theorem continuous_cayleyRealToCircle : Continuous cayleyRealToCircle :=
  Continuous.comp continuous_quotient_mk'
    (continuous_neg.comp (Real.continuous_arctan.div_const Real.pi))

/-- `cayleyRealToCircle` is measurable. -/
theorem measurable_cayleyRealToCircle : Measurable cayleyRealToCircle :=
  continuous_cayleyRealToCircle.measurable

/-- `cayleyBoundaryToReal` is measurable. -/
theorem measurable_cayleyBoundaryToReal : Measurable cayleyBoundaryToReal := by
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  exact (htan.comp (measurable_const.mul (measurable_subtype_coe.comp
    (AddCircle.measurableEquivIoc (T := 1) (-1 / 2)).measurable))).neg

/-- `cayleyBoundaryToReal` is a left inverse to `cayleyRealToCircle` on all of $\mathbb{R}$. -/
@[simp]
theorem cayleyBoundaryToReal_cayleyRealToCircle (y : ℝ) :
    cayleyBoundaryToReal (cayleyRealToCircle y) = y := by
  rw [cayleyBoundaryToReal_def, cayleyRealToCircle_def,
    AddCircle.equivIoc_coe_eq (neg_arctan_div_pi_mem_Ioc y)]
  simp only [mul_neg, mul_div_cancel₀ _ Real.pi_ne_zero, Real.tan_neg, neg_neg, Real.tan_arctan]

/-- `cayleyRealToCircle` is injective. -/
theorem injective_cayleyRealToCircle : Function.Injective cayleyRealToCircle :=
  Function.LeftInverse.injective cayleyBoundaryToReal_cayleyRealToCircle

/-- `cayleyRealToCircle` is a left inverse to `cayleyBoundaryToReal` away from $t = 1/2$. -/
theorem cayleyRealToCircle_cayleyBoundaryToReal {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyRealToCircle (cayleyBoundaryToReal t) = t := by
  set x := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t : ℝ)
  have hx : x ∈ Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) t).2
  have hx_coe : (x : UnitAddCircle) = t := AddCircle.coe_equivIoc
  have hx_lt : x < 1 / 2 := by
    by_contra hge
    exact ht (hx_coe.symm.trans (congrArg ((↑) : ℝ → UnitAddCircle) (by linarith [hx.2])))
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [cayleyRealToCircle_def, cayleyBoundaryToReal_def]
  change ((-(Real.arctan (-Real.tan (Real.pi * x)) / Real.pi) : ℝ) : UnitAddCircle) = t
  rw [Real.arctan_neg, neg_div, neg_neg,
    Real.arctan_tan (by nlinarith [hx.1]) (by nlinarith),
    mul_div_cancel_left₀ _ Real.pi_ne_zero, hx_coe]

/-- On the circle, `toCircle (cayleyRealToCircle y) = (1 - i y) / (1 + i y)`. -/
theorem toCircle_cayleyRealToCircle (y : ℝ) :
    (AddCircle.toCircle (cayleyRealToCircle y) : ℂ) =
      cayleyHalfPlaneToDisk (Complex.I * (y : ℂ)) := by
  set θ : ℝ := -Real.arctan y
  have hcos_pos : 0 < Real.cos θ := by
    rw [Real.cos_neg]
    exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hsin : (Real.sin θ : ℂ) = -(y : ℂ) * (Real.cos θ : ℂ) := by
    have htan : Real.sin θ / Real.cos θ = -y := by
      rw [← Real.tan_eq_sin_div_cos, Real.tan_neg, Real.tan_arctan]
    exact_mod_cast (div_eq_iff hcos_pos.ne').mp htan
  have hexp : Complex.exp ((2 * Real.pi * (-(Real.arctan y / Real.pi)) : ℝ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    rw [show (2 * Real.pi * (-(Real.arctan y / Real.pi)) : ℝ) = θ + θ by
      dsimp only [θ]; field_simp [Real.pi_ne_zero]; ring, Complex.ofReal_add, add_mul]
  have hdenom : Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I ≠ 0 := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin,
      show (Real.cos θ : ℂ) - (-(y : ℂ) * (Real.cos θ : ℂ)) * Complex.I =
        (Real.cos θ : ℂ) * (1 + Complex.I * (y : ℂ)) by ring]
    exact mul_ne_zero hcos_ne (one_add_I_mul_ne_zero y)
  rw [cayleyRealToCircle_def, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    div_one, hexp, Complex.exp_mul_I, cayleyHalfPlaneToDisk_def]
  have hsq : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
      (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) = 1 := by
    calc _ = Complex.cos (θ : ℂ) ^ 2 + Complex.sin (θ : ℂ) ^ 2 := by
            ring_nf; rw [Complex.I_sq]; ring
      _ = 1 := Complex.cos_sq_add_sin_sq (θ : ℂ)
  rw [show (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
      (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) =
      (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) /
      (Complex.cos (θ : ℂ) - Complex.sin (θ : ℂ) * Complex.I) from by
        rw [eq_div_iff hdenom, mul_assoc, hsq, mul_one]]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin] at hdenom ⊢
  rw [div_eq_div_iff hdenom (one_add_I_mul_ne_zero y)]
  ring

/-- Applying `cayleyDiskToHalfPlane` to `toCircle (cayleyRealToCircle y)` recovers `I * y`. -/
@[simp]
theorem cayleyDiskToHalfPlane_toCircle_cayleyRealToCircle (y : ℝ) :
    cayleyDiskToHalfPlane (AddCircle.toCircle (cayleyRealToCircle y) : ℂ) =
      Complex.I * (y : ℂ) := by
  rw [toCircle_cayleyRealToCircle,
    cayleyDiskToHalfPlane_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]

/-- `toCircle t = -1` holds if and only if $t = 1/2$ in `UnitAddCircle`. -/
theorem toCircle_eq_neg_one_iff (t : UnitAddCircle) :
    (AddCircle.toCircle t : ℂ) = -1 ↔ t = ((1 / 2 : ℝ) : UnitAddCircle) := by
  have hhalf : (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp,
      show (2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]
  exact ⟨fun ht ↦ (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    (Circle.ext (by simpa [AddCircle.homeomorphCircle_apply] using ht.trans hhalf.symm)),
    fun h ↦ h ▸ hhalf⟩

/-- `cayleyRealToCircle y` never hits the point $1/2 \in \mathbb{T}$. -/
theorem cayleyRealToCircle_ne_half (y : ℝ) :
    cayleyRealToCircle y ≠ ((1 / 2 : ℝ) : UnitAddCircle) := fun h ↦ by
  have h1 := congrArg (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) h
  rw [toCircle_cayleyRealToCircle, (toCircle_eq_neg_one_iff _).mpr rfl] at h1
  have hadd := one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)
  rw [h1, add_neg_cancel] at hadd
  exact div_ne_zero two_ne_zero (one_add_I_mul_ne_zero y) hadd.symm

/-- On the circle away from $t = 1/2$, `1 + toCircle t ≠ 0`. -/
theorem one_add_toCircle_ne_zero {t : UnitAddCircle} (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    1 + (AddCircle.toCircle t : ℂ) ≠ 0 := fun h ↦
  ht ((toCircle_eq_neg_one_iff t).mp (eq_neg_of_add_eq_zero_right h))

/-- Away from $t = 1/2$, `cayleyDiskToHalfPlane (toCircle t) = I * cayleyBoundaryToReal t`. -/
theorem cayleyDiskToHalfPlane_toCircle {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyDiskToHalfPlane (AddCircle.toCircle t : ℂ) =
      Complex.I * (cayleyBoundaryToReal t : ℂ) := by
  conv_lhs => rw [← cayleyRealToCircle_cayleyBoundaryToReal ht]
  exact cayleyDiskToHalfPlane_toCircle_cayleyRealToCircle (cayleyBoundaryToReal t)

/-- `cayleyRealToCircle` is a measurable embedding of $\mathbb{R}$ into `UnitAddCircle`. -/
theorem measurableEmbedding_cayleyRealToCircle : MeasurableEmbedding cayleyRealToCircle := by
  refine ⟨injective_cayleyRealToCircle, measurable_cayleyRealToCircle, fun s hs ↦ ?_⟩
  have himg : cayleyRealToCircle '' s =
      ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle)ᶜ ∩ cayleyBoundaryToReal ⁻¹' s := by
    ext t
    simp only [mem_image, mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ ⟨cayleyRealToCircle_ne_half y,
        by rwa [cayleyBoundaryToReal_cayleyRealToCircle]⟩,
      fun ⟨ht, hmem⟩ ↦ ⟨cayleyBoundaryToReal t, hmem, cayleyRealToCircle_cayleyBoundaryToReal ht⟩⟩
  rw [himg]
  exact (measurableSet_singleton _).compl.inter (measurable_cayleyBoundaryToReal hs)

/-- The singleton $\{1/2\} \subseteq \mathbb{T}$ has Haar measure zero. -/
theorem haarAddCircle_singleton_half :
    AddCircle.haarAddCircle ({((1 / 2 : ℝ) : UnitAddCircle)} : Set UnitAddCircle) = 0 := by
  change μT _ = 0
  rw [← haar_vol, ← AddCircle.volume_preimage_coe_eq_zero_iff]
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' {((1 / 2 : ℝ) : UnitAddCircle)}) =
      Set.range (fun n : ℤ ↦ (1 / 2 : ℝ) + (n : ℝ)) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_range, QuotientAddGroup.eq,
      AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n, by push_cast; linarith⟩,
      fun ⟨n, h⟩ ↦ ⟨-n, by push_cast; linarith⟩⟩
  rw [hpre]
  exact (Set.countable_range _).measure_zero volume

/-- Almost every point $t \in \mathbb{T}$ satisfies $t \ne 1/2$. -/
theorem ae_ne_half_haarAddCircle :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, t ≠ ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [ae_iff]; simp

/-- **Cayley change-of-variables formula for Lebesgue integrals.** Integrating any nonnegative
extended-real function over `UnitAddCircle` against normalized Haar measure equals integrating its
pullback along `cayleyRealToCircle` against $(\pi(1 + y^2))^{-1}\,\mathrm{d}y$. -/
theorem lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle (H : UnitAddCircle → ℝ≥0∞) :
    ∫⁻ t : UnitAddCircle, H t ∂AddCircle.haarAddCircle =
      ∫⁻ y : ℝ, ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹) * H (cayleyRealToCircle y) := by
  let φ : ℝ → ℝ := fun y ↦ -(Real.arctan y / Real.pi)
  have hφ_image : φ '' Set.univ = Ioo (-1 / 2 : ℝ) (1 / 2) := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_Ioo]
    refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ neg_arctan_div_pi_mem_Ioo y, fun ⟨h1, h2⟩ ↦
      ⟨-Real.tan (Real.pi * x), ?_⟩⟩
    dsimp only [φ]; have hpi := Real.pi_pos
    rw [Real.arctan_neg, neg_div, neg_neg,
      Real.arctan_tan (by nlinarith) (by nlinarith), mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have hφ_inj : InjOn φ Set.univ := fun y₁ _ y₂ _ h ↦
    Real.arctan_strictMono.injective ((div_left_inj₀ Real.pi_ne_zero).mp (neg_inj.mp h))
  have hφ_deriv : ∀ y ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt φ (-(Real.pi * (1 + y ^ 2))⁻¹) Set.univ y := fun y _ ↦ by
    have h1 := ((Real.hasDerivAt_arctan y).div_const Real.pi).neg
    rw [show -((1 / (1 + y ^ 2)) / Real.pi) = -(Real.pi * (1 + y ^ 2))⁻¹ by
      field_simp [Real.pi_ne_zero]] at h1
    exact h1.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    MeasurableSet.univ hφ_deriv hφ_inj (fun x : ℝ ↦ H (x : UnitAddCircle))
  rw [hφ_image, Measure.restrict_univ] at hcov
  have hIoc : Ioo (-1 / 2 : ℝ) (1 / 2) =ᵐ[volume] Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]; exact Ioo_ae_eq_Ioc
  change ∫⁻ t : UnitAddCircle, H t ∂μT = _
  rw [← haar_vol, ← UnitAddCircle.lintegral_preimage (-1 / 2) H,
    ← MeasureTheory.setLIntegral_congr hIoc, hcov]
  refine lintegral_congr fun y ↦ ?_
  rw [abs_neg, abs_of_pos (inv_pos.mpr (by positivity))]; rfl

private theorem map_withDensity_cayleyRealToCircle :
    (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹))).map
      cayleyRealToCircle = μT := by
  ext A hA
  rw [Measure.map_apply measurable_cayleyRealToCircle hA,
    withDensity_apply _ (measurable_cayleyRealToCircle hA),
    ← lintegral_indicator (measurable_cayleyRealToCircle hA),
    ← lintegral_indicator_one hA,
    lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle (A.indicator 1)]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : cayleyRealToCircle y ∈ A <;> simp [hy]

/-- A property holds almost everywhere on $\mathbb{R}$ after pulling back along
`cayleyRealToCircle` if and only if it holds almost everywhere on `UnitAddCircle`. -/
theorem ae_comp_cayleyRealToCircle_iff {P : UnitAddCircle → Prop} :
    (∀ᵐ y : ℝ ∂volume, P (cayleyRealToCircle y)) ↔
      ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, P t := by
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((Real.pi * (1 + y ^ 2))⁻¹)
  have hw_meas : Measurable w :=
    ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.mul (measurable_const.add (measurable_id.pow_const 2))).inv)
  have hw_ne : ∀ y : ℝ, w y ≠ 0 := fun y ↦
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne'
  constructor
  · intro h
    set M := toMeasurable (volume : Measure ℝ) {y : ℝ | ¬ P (cayleyRealToCircle y)}
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
    have hM_null : volume M = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
    have hsub : {t : UnitAddCircle | ¬ P t} ⊆
        cayleyRealToCircle '' M ∪ {((1 / 2 : ℝ) : UnitAddCircle)} := fun t ht ↦ by
      by_cases hhalf : t = ((1 / 2 : ℝ) : UnitAddCircle)
      · exact Or.inr hhalf
      · exact Or.inl ⟨cayleyBoundaryToReal t, subset_toMeasurable _ _
          (by simpa [cayleyRealToCircle_cayleyBoundaryToReal hhalf] using ht),
          cayleyRealToCircle_cayleyBoundaryToReal hhalf⟩
    rw [ae_iff]
    refine measure_mono_null hsub (measure_union_null ?_ haarAddCircle_singleton_half)
    change μT (cayleyRealToCircle '' M) = 0
    rw [← map_withDensity_cayleyRealToCircle,
      Measure.map_apply measurable_cayleyRealToCircle
        (measurableEmbedding_cayleyRealToCircle.measurableSet_image.mpr hM_meas),
      preimage_image_eq M injective_cayleyRealToCircle,
      withDensity_apply _ hM_meas, setLIntegral_measure_zero M w hM_null]
  · intro h
    set N := toMeasurable μT {t : UnitAddCircle | ¬ P t}
    have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
    have hN_null : μT N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
    have hw_null : (volume.withDensity w) (cayleyRealToCircle ⁻¹' N) = 0 := by
      rw [← Measure.map_apply measurable_cayleyRealToCircle hN_meas,
        map_withDensity_cayleyRealToCircle, hN_null]
    have hw_ae : ∀ᵐ y ∂(volume.withDensity w), y ∉ cayleyRealToCircle ⁻¹' N := by
      rw [ae_iff]; simp only [not_not]; exact hw_null
    rw [ae_withDensity_iff hw_meas] at hw_ae
    filter_upwards [hw_ae] with y hy
    by_contra hnp
    exact hy (hw_ne y) (subset_toMeasurable μT {t | ¬ P t} hnp)

/-- A property holds almost everywhere on `UnitAddCircle` after pulling back along
`cayleyBoundaryToReal` if and only if it holds almost everywhere on $\mathbb{R}$. -/
theorem ae_comp_cayleyBoundaryToReal_iff {Q : ℝ → Prop} :
    (∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle, Q (cayleyBoundaryToReal t)) ↔
      ∀ᵐ y : ℝ ∂volume, Q y := by
  rw [← ae_comp_cayleyRealToCircle_iff]
  simp only [cayleyBoundaryToReal_cayleyRealToCircle]

end BoundaryMaps

/-! ### Unitary $L^2$ Cayley Isomorphism -/

section CayleyL2

private def cayleyL2FwdFn (h : UnitAddCircle → ℂ) (y : ℝ) : ℂ :=
  (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) * h (cayleyRealToCircle y)

private def cayleyL2InvFn (g : ℝ → ℂ) (t : UnitAddCircle) : ℂ :=
  ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + toC t)) * g (cayleyBoundaryToReal t)

private lemma norm_sq_cayleyWeight (y : ℝ) :
    ‖(1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))‖ ^ 2 =
      (Real.pi * (1 + y ^ 2))⁻¹ := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, one_div]
  have hnorm : ‖(1 : ℂ) + Complex.I * (y : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [hnorm]

private lemma aestronglyMeasurable_comp_cayleyRealToCircle {h : UnitAddCircle → ℂ}
    (hh : AEStronglyMeasurable h μT) :
    AEStronglyMeasurable (fun y : ℝ ↦ h (cayleyRealToCircle y)) (volume : Measure ℝ) :=
  let ⟨h₀, hh₀, hheq⟩ := hh
  ⟨fun y ↦ h₀ (cayleyRealToCircle y),
    hh₀.comp_measurable measurable_cayleyRealToCircle,
    ae_comp_cayleyRealToCircle_iff.mpr hheq⟩

private lemma aestronglyMeasurable_comp_cayleyBoundaryToReal {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun t : UnitAddCircle ↦ g (cayleyBoundaryToReal t)) μT :=
  let ⟨g₀, hg₀, hgeq⟩ := hg
  ⟨fun t ↦ g₀ (cayleyBoundaryToReal t),
    hg₀.comp_measurable measurable_cayleyBoundaryToReal,
    ae_comp_cayleyBoundaryToReal_iff.mpr hgeq⟩

private lemma aestronglyMeasurable_cayleyL2FwdFn {h : UnitAddCircle → ℂ}
    (hh : AEStronglyMeasurable h μT) :
    AEStronglyMeasurable (cayleyL2FwdFn h) (volume : Measure ℝ) := by
  have hwt : Continuous fun y : ℝ ↦
      (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ))) :=
    continuous_const.div
      (continuous_const.mul (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)))
      fun y ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
        (one_add_I_mul_ne_zero y)
  exact hwt.aestronglyMeasurable.mul (aestronglyMeasurable_comp_cayleyRealToCircle hh)

private lemma eLpNorm_cayleyL2FwdFn {h : UnitAddCircle → ℂ} (hh : AEStronglyMeasurable h μT) :
    eLpNorm (cayleyL2FwdFn h) 2 (volume : Measure ℝ) = eLpNorm h 2 μT := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (aestronglyMeasurable_cayleyL2FwdFn hh),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh]
  congr 1
  rw [lintegral_haarAddCircle_eq_lintegral_cayleyRealToCircle]
  refine lintegral_congr fun y ↦ ?_
  simp only [cayleyL2FwdFn, ENNReal.toReal_ofNat, eNorm_mul,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  congr 1
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_cayleyWeight]

private lemma memLp_cayleyL2FwdFn (h : L2T) :
    MemLp (cayleyL2FwdFn h) 2 (volume : Measure ℝ) := by
  rw [memLp_iff, eLpNorm_cayleyL2FwdFn (Lp.aestronglyMeasurable h)]
  exact Lp.eLpNorm_lt_top h

private lemma cayleyL2FwdFn_cayleyL2InvFn (g : ℝ → ℂ) (y : ℝ) :
    cayleyL2FwdFn (cayleyL2InvFn g) y = g y := by
  dsimp only [cayleyL2FwdFn, cayleyL2InvFn, toC]
  rw [cayleyBoundaryToReal_cayleyRealToCircle, toCircle_cayleyRealToCircle,
    one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hiy := one_add_I_mul_ne_zero y
  field_simp [hpi, hiy]

private lemma cayleyL2InvFn_cayleyL2FwdFn (h : UnitAddCircle → ℂ) {t : UnitAddCircle}
    (ht : t ≠ ((1 / 2 : ℝ) : UnitAddCircle)) :
    cayleyL2InvFn (cayleyL2FwdFn h) t = h t := by
  dsimp only [cayleyL2InvFn, cayleyL2FwdFn, toC]
  rw [cayleyRealToCircle_cayleyBoundaryToReal ht]
  have hto : (AddCircle.toCircle t : ℂ) =
      cayleyHalfPlaneToDisk (Complex.I * (cayleyBoundaryToReal t : ℂ)) := by
    conv_lhs => rw [← cayleyRealToCircle_cayleyBoundaryToReal ht]
    exact toCircle_cayleyRealToCircle (cayleyBoundaryToReal t)
  rw [hto, one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero _)]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hiy := one_add_I_mul_ne_zero (cayleyBoundaryToReal t)
  field_simp [hpi, hiy]

private lemma memLp_cayleyL2InvFn (g : L2R) : MemLp (cayleyL2InvFn g) 2 μT := by
  have hwt : Measurable fun t : UnitAddCircle ↦ (2 * (Real.sqrt Real.pi : ℂ)) / (1 + toC t) :=
    measurable_const.div (measurable_const.add cont_toC.measurable)
  have hmeas : AEStronglyMeasurable (cayleyL2InvFn g) μT :=
    hwt.aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_cayleyBoundaryToReal (Lp.aestronglyMeasurable g))
  rw [memLp_iff, ← eLpNorm_cayleyL2FwdFn hmeas,
    show cayleyL2FwdFn (cayleyL2InvFn g) = (g : ℝ → ℂ) from funext (cayleyL2FwdFn_cayleyL2InvFn g)]
  exact Lp.eLpNorm_lt_top g

private def cayleyL2Fwd (h : L2T) : L2R := (memLp_cayleyL2FwdFn h).toLp (cayleyL2FwdFn h)

private def cayleyL2Inv (g : L2R) : L2T := (memLp_cayleyL2InvFn g).toLp (cayleyL2InvFn g)

private lemma cayleyL2Fwd_ae (h : L2T) : (cayleyL2Fwd h : ℝ → ℂ) =ᵐ[volume] cayleyL2FwdFn h :=
  (memLp_cayleyL2FwdFn h).coeFn_toLp

private lemma cayleyL2Inv_ae (g : L2R) :
    (cayleyL2Inv g : UnitAddCircle → ℂ) =ᵐ[μT] cayleyL2InvFn g :=
  (memLp_cayleyL2InvFn g).coeFn_toLp

/-- The explicit unitary Cayley isomorphism
$V : L^2(\mathbb{T}, m) \simeq_{\ell_i} L^2(\mathbb{R}, \mathrm{d}y)$ given almost everywhere by
$(V h)(y) = \frac{1}{\sqrt{\pi}(1 + i y)} h\left(\frac{1 - i y}{1 + i y}\right)$ and inverse
$(V^{-1} g)(e^{2\pi i t}) = \frac{2\sqrt{\pi}}{1 + e^{2\pi i t}} g(-\tan(\pi t))$. -/
def cayleyL2Equiv :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := cayleyL2Fwd
  invFun := cayleyL2Inv
  map_add' h₁ h₂ := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (h₁ + h₂), Lp.coeFn_add (cayleyL2Fwd h₁) (cayleyL2Fwd h₂),
      cayleyL2Fwd_ae h₁, cayleyL2Fwd_ae h₂,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_add h₁ h₂)] with y h12 hadd h1 h2 hc
    simp only [h12, hadd, Pi.add_apply, h1, h2, cayleyL2FwdFn, hc, mul_add]
  map_smul' c h := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (c • h), Lp.coeFn_smul c (cayleyL2Fwd h), cayleyL2Fwd_ae h,
      ae_comp_cayleyRealToCircle_iff.mpr (Lp.coeFn_smul c h)] with y hch hsm hh hc
    simp only [hch, hsm, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, hh, cayleyL2FwdFn, hc]; ring
  left_inv h := by
    apply Lp.ext
    filter_upwards [cayleyL2Inv_ae (cayleyL2Fwd h),
      ae_comp_cayleyBoundaryToReal_iff.mpr (cayleyL2Fwd_ae h),
      ae_ne_half_haarAddCircle] with t ht hfwd hne
    rw [ht, cayleyL2InvFn, hfwd]; exact cayleyL2InvFn_cayleyL2FwdFn h hne
  right_inv g := by
    apply Lp.ext
    filter_upwards [cayleyL2Fwd_ae (cayleyL2Inv g),
      ae_comp_cayleyRealToCircle_iff.mpr (cayleyL2Inv_ae g)] with y hy hinv
    rw [hy, cayleyL2FwdFn, hinv]; exact cayleyL2FwdFn_cayleyL2InvFn g y
  norm_map' h := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (cayleyL2Fwd_ae h)).trans
      (eLpNorm_cayleyL2FwdFn (Lp.aestronglyMeasurable h))

/-- Almost-everywhere boundary formula for the forward Cayley unitary `Hardy.cayleyL2Equiv`. -/
theorem cayleyL2Equiv_ae (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (cayleyL2Equiv h : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) * h (cayleyRealToCircle y) :=
  cayleyL2Fwd_ae h

/-- Almost-everywhere boundary formula for the inverse Cayley unitary
`Hardy.cayleyL2Equiv.symm`. -/
theorem cayleyL2Equiv_symm_ae (g : Lp ℂ 2 (volume : Measure ℝ)) :
    (cayleyL2Equiv.symm g : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle] fun t : UnitAddCircle ↦
      ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ))) *
        g (cayleyBoundaryToReal t) :=
  cayleyL2Inv_ae g

end CayleyL2

/-! ### Half-Plane Hardy Space and Analytic Extension -/

section HalfPlaneHardySpace

/-- The open right half-plane Hilbert Hardy space $H^2(\mathbb{C}_+)$, realized as the image of
`TauCeti.hardySubmodule` inside `Lp ℂ 2 (volume : Measure ℝ)` under `Hardy.cayleyL2Equiv`. -/
def halfPlaneHardySubmodule : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.map cayleyL2Equiv.toLinearMap hardySubmodule

/-- The Hilbert Hardy space $H^2(\mathbb{C}_+)$ of the open right half-plane, inheriting its
norm and inner product from `Lp ℂ 2 (volume : Measure ℝ)`. -/
abbrev HalfPlaneHardy := ↥halfPlaneHardySubmodule

/-- Explicit definitional formula for `Hardy.halfPlaneHardySubmodule`. -/
theorem halfPlaneHardySubmodule_def :
    halfPlaneHardySubmodule = Submodule.map cayleyL2Equiv.toLinearMap hardySubmodule := by rfl

/-- Membership in `Hardy.halfPlaneHardySubmodule` is equivalent to membership of the Cayley
pullback in `TauCeti.hardySubmodule`. -/
@[simp, grind =]
theorem mem_halfPlaneHardySubmodule_iff (g : Lp ℂ 2 (volume : Measure ℝ)) :
    g ∈ halfPlaneHardySubmodule ↔ cayleyL2Equiv.symm g ∈ hardySubmodule := by
  rw [halfPlaneHardySubmodule_def, Submodule.mem_map]
  exact ⟨fun ⟨h, hh, heq⟩ ↦ by rw [← heq]; simpa using hh,
    fun hg ↦ ⟨cayleyL2Equiv.symm g, hg, cayleyL2Equiv.apply_symm_apply g⟩⟩

/-- The image of a circle $L^2$ function lies in `Hardy.halfPlaneHardySubmodule` if and only if
the function lies in `TauCeti.hardySubmodule`. -/
theorem cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    cayleyL2Equiv h ∈ halfPlaneHardySubmodule ↔ h ∈ hardySubmodule := by
  rw [mem_halfPlaneHardySubmodule_iff, LinearIsometryEquiv.symm_apply_apply]

/-- `Hardy.halfPlaneHardySubmodule` is a closed subspace of `Lp ℂ 2 (volume : Measure ℝ)`. -/
theorem isClosed_halfPlaneHardySubmodule :
    IsClosed (halfPlaneHardySubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  have hpre : (halfPlaneHardySubmodule : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      cayleyL2Equiv.symm ⁻¹' (hardySubmodule : Set L2T) := by
    ext g; exact mem_halfPlaneHardySubmodule_iff g
  rw [hpre]
  exact isClosed_hardySubmodule.preimage cayleyL2Equiv.symm.continuous

/-- The half-plane Hardy space `Hardy.HalfPlaneHardy` is a complete Hilbert space. -/
instance instCompleteSpaceHalfPlaneHardy : CompleteSpace HalfPlaneHardy :=
  isClosed_halfPlaneHardySubmodule.completeSpace_coe

/-- The unitary Cayley isomorphism $H^2(\mathbb{D}) \simeq_{\ell_i} H^2(\mathbb{C}_+)$ restricting
`Hardy.cayleyL2Equiv` to `TauCeti.HardySpace` and `Hardy.HalfPlaneHardy`. -/
def cayleyHardyEquiv : HardySpace ≃ₗᵢ[ℂ] HalfPlaneHardy where
  toFun h := ⟨cayleyL2Equiv (h : L2T), (cayleyL2Equiv_mem_halfPlaneHardySubmodule_iff h).mpr h.2⟩
  invFun g := ⟨cayleyL2Equiv.symm (g : L2R), (mem_halfPlaneHardySubmodule_iff g).mp g.2⟩
  map_add' h₁ h₂ := Subtype.ext (map_add cayleyL2Equiv (h₁ : L2T) (h₂ : L2T))
  map_smul' c h := Subtype.ext (map_smul cayleyL2Equiv c (h : L2T))
  left_inv h := Subtype.ext (cayleyL2Equiv.symm_apply_apply (h : L2T))
  right_inv g := Subtype.ext (cayleyL2Equiv.apply_symm_apply (g : L2R))
  norm_map' h := cayleyL2Equiv.norm_map (h : L2T)

/-- Coercing `cayleyHardyEquiv h` to `Lp ℂ 2 volume` equals applying `cayleyL2Equiv`. -/
@[simp, grind =] theorem coe_cayleyHardyEquiv (h : HardySpace) :
    ((cayleyHardyEquiv h : HalfPlaneHardy) : Lp ℂ 2 (volume : Measure ℝ)) =
      cayleyL2Equiv (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by rfl

/-- Coercing `cayleyHardyEquiv.symm g` to circle `L²` equals applying `cayleyL2Equiv.symm`. -/
@[simp, grind =] theorem coe_cayleyHardyEquiv_symm (g : HalfPlaneHardy) :
    ((cayleyHardyEquiv.symm g : HardySpace) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      cayleyL2Equiv.symm (g : Lp ℂ 2 (volume : Measure ℝ)) := by rfl

/-- Almost-everywhere boundary formula for `cayleyHardyEquiv`. -/
theorem cayleyHardyEquiv_ae (h : HardySpace) :
    (((cayleyHardyEquiv h : HalfPlaneHardy) : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦
        (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
          (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (cayleyRealToCircle y) :=
  cayleyL2Equiv_ae h

/-- Almost-everywhere boundary formula for `cayleyHardyEquiv.symm`. -/
theorem cayleyHardyEquiv_symm_ae (g : HalfPlaneHardy) :
    (((cayleyHardyEquiv.symm g : HardySpace) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦
        ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + (AddCircle.toCircle t : ℂ))) *
          (g : Lp ℂ 2 (volume : Measure ℝ)) (cayleyBoundaryToReal t) :=
  cayleyL2Equiv_symm_ae g

/-- `cayleyL2Equiv` intertwines the orthogonal projections onto `hardySubmodule` and
`halfPlaneHardySubmodule`. -/
theorem orthogonalProjectionOnto_halfPlaneHardySubmodule_cayleyL2Equiv
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    halfPlaneHardySubmodule.orthogonalProjectionOnto (cayleyL2Equiv f) =
      cayleyHardyEquiv (hardySubmodule.orthogonalProjectionOnto f) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    ← cayleyHardyEquiv.apply_symm_apply g, cayleyHardyEquiv.inner_map_map,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, coe_cayleyHardyEquiv,
    cayleyL2Equiv.inner_map_map]

namespace HalfPlaneHardy

variable (g g₁ g₂ : HalfPlaneHardy)

/-- The holomorphic extension of $g \in H^2(\mathbb{C}_+)$ to the open right half-plane
$\mathbb{C}_+$, defined via the Cayley transform by
$g(s) = \frac{1}{\sqrt{\pi}(1 + s)} (V^{-1} g)_{\mathbb{D}}\left(\frac{1 - s}{1 + s}\right)$. -/
def halfPlaneFunction (s : ℂ) : ℂ :=
  (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) *
    (cayleyHardyEquiv.symm g).diskFunction (cayleyHalfPlaneToDisk s)

/-- Explicit definitional formula for `Hardy.HalfPlaneHardy.halfPlaneFunction`. -/
theorem halfPlaneFunction_def (s : ℂ) :
    g.halfPlaneFunction s =
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) *
        (cayleyHardyEquiv.symm g).diskFunction (cayleyHalfPlaneToDisk s) := by rfl

/-- Evaluating `halfPlaneFunction` on `cayleyHardyEquiv h` directly in terms of `h.diskFunction`. -/
@[simp] theorem halfPlaneFunction_cayleyHardyEquiv (h : HardySpace) (s : ℂ) :
    (cayleyHardyEquiv h).halfPlaneFunction s =
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + s))) * h.diskFunction (cayleyHalfPlaneToDisk s) := by
  rw [halfPlaneFunction_def, LinearIsometryEquiv.symm_apply_apply]

/-- Expressing the disc function of `cayleyHardyEquiv.symm g` in terms of `g.halfPlaneFunction`. -/
theorem diskFunction_cayleyHardyEquiv_symm {z : ℂ} (hz : 1 + z ≠ 0) :
    (cayleyHardyEquiv.symm g).diskFunction z =
      ((2 * (Real.sqrt Real.pi : ℂ)) / (1 + z)) *
        g.halfPlaneFunction (cayleyDiskToHalfPlane z) := by
  rw [halfPlaneFunction_def, cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hz,
    one_add_cayleyDiskToHalfPlane hz]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi, hz]

/-- The half-plane function of `g` is analytic on `Complex.openRightHalfPlane`. -/
theorem analyticOnNhd_halfPlaneFunction :
    AnalyticOnNhd ℂ g.halfPlaneFunction Complex.openRightHalfPlane := by
  have hwt : AnalyticOnNhd ℂ (fun s : ℂ ↦ (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 + s)))
      Complex.openRightHalfPlane :=
    analyticOnNhd_const.div (analyticOnNhd_const.mul (analyticOnNhd_const.add analyticOnNhd_id))
      fun _ hs ↦ mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
        (one_add_ne_zero_of_re_pos (Complex.mem_openRightHalfPlane_iff.mp hs))
  exact hwt.mul ((cayleyHardyEquiv.symm g).analyticOnNhd_diskFunction.comp
    analyticOnNhd_cayleyHalfPlaneToDisk fun _ hs ↦ cayleyHalfPlaneToDisk_mem_ball hs)

/-- The half-plane function of `g` is holomorphic on `Complex.openRightHalfPlane`. -/
theorem differentiableOn_halfPlaneFunction :
    DifferentiableOn ℂ g.halfPlaneFunction Complex.openRightHalfPlane :=
  g.analyticOnNhd_halfPlaneFunction.differentiableOn

/-- The half-plane function of $0 \in H^2(\mathbb{C}_+)$ vanishes identically. -/
@[simp] theorem halfPlaneFunction_zero (s : ℂ) : (0 : HalfPlaneHardy).halfPlaneFunction s = 0 := by
  simp [halfPlaneFunction_def]

/-- Scalar multiplication pulls out of `halfPlaneFunction` at every $s \in \mathbb{C}$. -/
@[simp] theorem halfPlaneFunction_smul (c : ℂ) (s : ℂ) :
    (c • g).halfPlaneFunction s = c * g.halfPlaneFunction s := by
  rw [halfPlaneFunction_def, map_smul, HardySpace.diskFunction_smul, halfPlaneFunction_def]; ring

/-- `halfPlaneFunction` is additive on the open right half-plane. -/
theorem halfPlaneFunction_add {s : ℂ} (hs : 0 < s.re) :
    (g₁ + g₂).halfPlaneFunction s = g₁.halfPlaneFunction s + g₂.halfPlaneFunction s := by
  rw [halfPlaneFunction_def, map_add,
    HardySpace.diskFunction_add _ _ (norm_cayleyHalfPlaneToDisk_lt_one hs),
    halfPlaneFunction_def, halfPlaneFunction_def, mul_add]

/-- `halfPlaneFunction` preserves subtraction on the open right half-plane. -/
theorem halfPlaneFunction_sub {s : ℂ} (hs : 0 < s.re) :
    (g₁ - g₂).halfPlaneFunction s = g₁.halfPlaneFunction s - g₂.halfPlaneFunction s := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g₂, halfPlaneFunction_add _ _ hs,
    halfPlaneFunction_smul, neg_one_mul, ← sub_eq_add_neg]

/-- A half-plane Hardy function is uniquely determined by its holomorphic extension on
$\mathbb{C}_+$: it vanishes on `Complex.openRightHalfPlane` if and only if $g = 0$. -/
theorem eqOn_halfPlaneFunction_zero_iff :
    Set.EqOn g.halfPlaneFunction 0 Complex.openRightHalfPlane ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h _ _ ↦ h ▸ halfPlaneFunction_zero _⟩
  have hdisk : Set.EqOn (cayleyHardyEquiv.symm g).diskFunction 0 (Metric.ball 0 1) :=
    fun z hz ↦ by
      rw [diskFunction_cayleyHardyEquiv_symm g
        (one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)),
        h (cayleyDiskToHalfPlane_mem_openRightHalfPlane hz)]; simp
  exact cayleyHardyEquiv.symm.injective
    (((HardySpace.eqOn_diskFunction_zero_iff _).mp hdisk).trans (map_zero _).symm)

/-- Two elements of $H^2(\mathbb{C}_+)$ with equal half-plane functions on $\mathbb{C}_+$ are
equal. -/
theorem eq_of_eqOn_halfPlaneFunction {g₁ g₂ : HalfPlaneHardy}
    (h : Set.EqOn g₁.halfPlaneFunction g₂.halfPlaneFunction Complex.openRightHalfPlane) :
    g₁ = g₂ := by
  rw [← sub_eq_zero, ← eqOn_halfPlaneFunction_zero_iff]
  intro s hs
  rw [halfPlaneFunction_sub _ _ (Complex.mem_openRightHalfPlane_iff.mp hs), h hs, sub_self,
    Pi.zero_apply]

/-- Sharp pointwise bound $\|g(s)\| \le \|g\| / (2 \sqrt{\pi\,\mathrm{Re}\,s})$ for every
$s \in \mathbb{C}_+$. -/
theorem norm_halfPlaneFunction_le {s : ℂ} (hs : 0 < s.re) :
    ‖g.halfPlaneFunction s‖ ≤ ‖g‖ / (2 * Real.sqrt (Real.pi * s.re)) := by
  have hne : 1 + s ≠ 0 := one_add_ne_zero_of_re_pos hs
  have h1s : 0 < ‖1 + s‖ := norm_pos_iff.mpr hne
  have hdisk := (cayleyHardyEquiv.symm g).norm_diskFunction_le
    (norm_cayleyHalfPlaneToDisk_lt_one hs)
  rw [LinearIsometryEquiv.norm_map] at hdisk
  have hsqrt : Real.sqrt (1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2) = 2 * Real.sqrt s.re / ‖1 + s‖ := by
    rw [one_sub_norm_sq_cayleyHalfPlaneToDisk hne, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_sq h1s.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [halfPlaneFunction_def, norm_mul, norm_div, norm_one, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc 1 / (Real.sqrt Real.pi * ‖1 + s‖) *
        ‖(cayleyHardyEquiv.symm g).diskFunction (cayleyHalfPlaneToDisk s)‖
      ≤ 1 / (Real.sqrt Real.pi * ‖1 + s‖) *
          (‖g‖ / Real.sqrt (1 - ‖cayleyHalfPlaneToDisk s‖ ^ 2)) := by gcongr
    _ = ‖g‖ / (2 * Real.sqrt (Real.pi * s.re)) := by
        rw [hsqrt, Real.sqrt_mul Real.pi_pos.le]
        have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hre_ne : Real.sqrt s.re ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
        field_simp [hpi_ne, hre_ne, h1s.ne']

/-- **Boundary-limit identification.** If `g.halfPlaneFunction s` converges along $\mathbb{C}_+$
to $b(y)$ as $s \to i y$ for almost every $y \in \mathbb{R}$, then $b$ is an almost-everywhere
boundary representative of `g` in `Lp ℂ 2 volume`. -/
theorem ae_eq_of_tendsto_halfPlaneFunction {b : ℝ → ℂ}
    (hb : ∀ᵐ y : ℝ ∂volume,
      Tendsto g.halfPlaneFunction (𝓝[Complex.openRightHalfPlane] (Complex.I * (y : ℂ)))
        (𝓝 (b y))) :
    ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] b := by
  set h : HardySpace := cayleyHardyEquiv.symm g
  let ρ0 : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hρ0_pos (n : ℕ) : 0 < ρ0 n := by
    have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [ρ0]; linarith
  have hρ0_lt (n : ℕ) : ρ0 n < 1 := sub_lt_self 1 (by positivity)
  have hρ0_lim : Tendsto ρ0 atTop (𝓝[<] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1)
      (Eventually.of_forall hρ0_lt)
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (h.tendsto_eLpNorm_diskFunction_sub.comp hρ0_lim)).exists_seq_tendsto_ae
  have hns_lim : Tendsto (ρ0 ∘ ns) atTop (𝓝 1) :=
    (tendsto_nhdsWithin_iff.mp hρ0_lim).1.comp hns_mono.tendsto_atTop
  have hpull := ae_comp_cayleyRealToCircle_iff.mpr hns_ae
  have hg_ae : ((g : L2R) : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦
      (1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ)))) *
        (h : L2T) (cayleyRealToCircle y) := by
    have htmp := cayleyHardyEquiv_ae h; rwa [LinearIsometryEquiv.apply_symm_apply] at htmp
  filter_upwards [hb, hpull, hg_ae] with y hyb hyp hyval
  let z : ℕ → ℂ := fun n ↦ (ρ0 (ns n) : ℂ) * toC (cayleyRealToCircle y)
  let s : ℕ → ℂ := fun n ↦ cayleyDiskToHalfPlane (z n)
  have hz_ball (n : ℕ) : z n ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp only [z]
    rw [norm_mul, Complex.norm_of_nonneg (hρ0_pos _).le, Circle.norm_coe, mul_one]; exact hρ0_lt _
  have hz_lim : Tendsto z atTop (𝓝 (toC (cayleyRealToCircle y))) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp hns_lim).mul_const _
  have hs_lim : Tendsto s atTop (𝓝 (Complex.I * (y : ℂ))) := by
    have hcont : ContinuousAt cayleyDiskToHalfPlane (toC (cayleyRealToCircle y)) :=
      (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
        (one_add_toCircle_ne_zero (cayleyRealToCircle_ne_half y))
    change Tendsto (cayleyDiskToHalfPlane ∘ z) atTop (𝓝 (Complex.I * (y : ℂ)))
    simpa only [cayleyDiskToHalfPlane_toCircle_cayleyRealToCircle] using hcont.tendsto.comp hz_lim
  have hlim1 : Tendsto (fun n ↦ g.halfPlaneFunction (s n)) atTop (𝓝 (b y)) :=
    hyb.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
      (Eventually.of_forall fun n ↦ cayleyDiskToHalfPlane_mem_openRightHalfPlane (hz_ball n)))
  have hlim2 : Tendsto (fun n ↦ g.halfPlaneFunction (s n)) atTop (𝓝 ((g : L2R) y)) := by
    have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hrew (n : ℕ) : g.halfPlaneFunction (s n) =
        ((1 + z n) / (2 * (Real.sqrt Real.pi : ℂ))) * h.diskFunction (z n) := by
      have hz1 : 1 + z n ≠ 0 := one_add_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hz_ball n))
      rw [halfPlaneFunction_def, show cayleyHalfPlaneToDisk (s n) = z n from
        cayleyHalfPlaneToDisk_cayleyDiskToHalfPlane hz1, one_add_cayleyDiskToHalfPlane hz1]
      change (1 / ((Real.sqrt Real.pi : ℂ) * (2 / (1 + z n)))) * h.diskFunction (z n) = _
      field_simp [hpi, hz1]
    simp_rw [hrew]
    have hval : (1 + toC (cayleyRealToCircle y)) / (2 * (Real.sqrt Real.pi : ℂ)) =
        1 / ((Real.sqrt Real.pi : ℂ) * (1 + Complex.I * (y : ℂ))) := by
      dsimp only [toC]
      rw [toCircle_cayleyRealToCircle, one_add_cayleyHalfPlaneToDisk (one_add_I_mul_ne_zero y)]
      have hiy := one_add_I_mul_ne_zero y; field_simp [hpi, hiy]
    rw [hyval, ← hval]
    exact ((tendsto_const_nhds.add hz_lim).div_const _).mul hyp
  exact tendsto_nhds_unique hlim2 hlim1

/-- **Boundary evaluation for continuous extensions.** If $F : \mathbb{C} \to \mathbb{C}$ agrees
with `g.halfPlaneFunction` on $\mathbb{C}_+$ and is continuous at $i y$ for almost every
$y \in \mathbb{R}$, then `g` is represented almost everywhere by $y \mapsto F(i y)$. -/
theorem ae_eq_of_continuousAt_halfPlaneFunction {F : ℂ → ℂ}
    (hF : Set.EqOn g.halfPlaneFunction F Complex.openRightHalfPlane)
    (hcont : ∀ᵐ y : ℝ ∂volume, ContinuousAt F (Complex.I * (y : ℂ))) :
    ((g : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] fun y : ℝ ↦ F (Complex.I * (y : ℂ)) :=
  g.ae_eq_of_tendsto_halfPlaneFunction <| hcont.mono fun _ hy ↦
    (hy.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun _ hs ↦ (hF hs).symm)

end HalfPlaneHardy

end HalfPlaneHardySpace

end Hardy

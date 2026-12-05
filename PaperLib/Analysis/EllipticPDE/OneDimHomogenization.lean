/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Divergence-Form Elliptic BVPs, Harmonic Averaging, and Homogenization

Classical and weak-flux theory for 1D divergence-form elliptic BVPs `(a u')' = f` on `[xL, xR]`
(`xL < xR`), local pure-Dirichlet harmonic homogenization, discrete/continuous Cauchy–Schwarz
HM–AM inequalities, and non-vacuity/sharpness witnesses.

## Main declarations

* `TauCeti.PDE.integratedForce`, `TauCeti.PDE.ellipticFlux`,
  `TauCeti.PDE.ellipticMixedSolutionOfCompliance`, `TauCeti.PDE.ellipticMixedSolution`,
  `TauCeti.PDE.IsClassicalMixedEllipticSolution`, `TauCeti.PDE.isClassicalMixedEllipticSolution_iff`
* `TauCeti.PDE.hasDerivAt_integratedForce`, `TauCeti.PDE.integratedForce_eq_integral_left_iff`,
  `TauCeti.PDE.IsClassicalMixedEllipticSolution.eqOn_ellipticMixedSolution`,
  `TauCeti.PDE.isClassicalMixedEllipticSolution_ellipticMixedSolution`,
  `TauCeti.PDE.ellipticMixedSolution_weakFlux`, `TauCeti.PDE.ellipticMixedSolutionOfCompliance_mono`
* `TauCeti.PDE.ellipticMixedSolution_reuss_voigt_bounds`, `TauCeti.PDE.complianceAverageInterval`,
  `TauCeti.PDE.harmonicAverageInterval`, `TauCeti.PDE.ellipticDirichletSolution`,
  `TauCeti.PDE.inv_harmonicAverageInterval`, `TauCeti.PDE.ellipticDirichletSolution_right`
* `TauCeti.PDE.ellipticFlux_dirichletSolution_eq_harmonicAverageInterval`,
  `TauCeti.PDE.hasDerivAt_ellipticFlux_dirichletSolution`,
  `TauCeti.PDE.ellipticDirichletSolution_homogenization_bridge`,
  `TauCeti.PDE.harmonicAverageInterval_le_complianceAverageInterval`
* `TauCeti.PDE.discreteArithmeticMean`, `TauCeti.PDE.discreteHarmonicMean`,
  `TauCeti.PDE.inv_discreteHarmonicMean`, `TauCeti.PDE.discreteHarmonicMean_bounds`,
  `TauCeti.PDE.discreteHarmonicMean_le_discreteArithmeticMean`
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Set Filter Topology

/-! ### Private calculus and integration helpers -/

private lemma intervalIntegrable_Icc {f : ℝ → ℝ} {xL xR a b : ℝ}
    (hf : IntervalIntegrable f volume xL xR) (ha : a ∈ Icc xL xR) (hb : b ∈ Icc xL xR) :
    IntervalIntegrable f volume a b :=
  hf.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

private lemma integrableOn_uIcc {f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (hf : IntervalIntegrable f volume xL xR) : IntegrableOn f (uIcc xL xR) volume := by
  rw [uIcc_of_le hLR, integrableOn_Icc_iff_integrableOn_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hLR).mp hf

private lemma continuousOn_intervalIntegral_right_Icc {g : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (hg : IntervalIntegrable g volume xL xR) :
    ContinuousOn (fun y ↦ ∫ ξ in xL..y, g ξ) (Icc xL xR) := by
  simpa only [uIcc_of_le hLR] using
    intervalIntegral.continuousOn_primitive_interval (integrableOn_uIcc hLR hg)

private lemma continuousOn_intervalIntegral_left_Icc {f : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (hf : IntervalIntegrable f volume xL xR) :
    ContinuousOn (fun y ↦ ∫ s in y..xR, f s) (Icc xL xR) := by
  simpa only [uIcc_of_le hLR] using
    intervalIntegral.continuousOn_primitive_interval_left (integrableOn_uIcc hLR hf)

private lemma intervalIntegral_hasDerivWithinAt_right_Icc {g : ℝ → ℝ} {xL xR x : ℝ}
    (hLR : xL < xR) (hg : ContinuousOn g (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun y ↦ ∫ ξ in xL..y, g ξ) (g x) (Icc xL xR) x := by
  have hint : IntervalIntegrable g volume xL x :=
    (hg.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  rcases hx.1.eq_or_lt with hxL | hLx
  · subst hxL
    have hmem : Ioo xL xR ∈ 𝓝[>] xL := inter_mem_nhdsWithin (Ioi xL) (Iio_mem_nhds hLR)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint
      ⟨Ioo xL xR, hmem, (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      ((hg xL ⟨le_rfl, hLR.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem Ioo_subset_Icc_self))).mono Icc_subset_Ici_self
  · rcases hx.2.eq_or_lt with hxR | hxR
    · subst hxR
      have hmem : Ioc xL x ∈ 𝓝[≤] x := by
        rw [← Ioi_inter_Iic, Set.inter_comm]; exact inter_mem_nhdsWithin (Iic x) (Ioi_mem_nhds hLx)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint
        ⟨Ioc xL x, hmem, (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc⟩
        ((hg x ⟨hLx.le, le_rfl⟩).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset hmem Ioc_subset_Icc_self))).mono Icc_subset_Iic_self
    · exact (intervalIntegral.integral_hasDerivAt_right hint
        ⟨Ioo xL xR, Ioo_mem_nhds hLx hxR,
          (hg.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hg.continuousAt (Icc_mem_nhds hLx hxR))).hasDerivWithinAt

private lemma intervalIntegral_hasDerivWithinAt_left_Icc {f : ℝ → ℝ} {xL xR x : ℝ}
    (hLR : xL < xR) (hf : ContinuousOn f (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (fun y ↦ ∫ s in y..xR, f s) (-f x) (Icc xL xR) x := by
  have hint : IntervalIntegrable f volume xL xR :=
    (hf.mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hsplit : ∀ y ∈ Icc xL xR, ∫ s in y..xR, f s = (∫ s in xL..xR, f s) - ∫ s in xL..y, f s :=
    fun y hy ↦ by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_Icc hint ⟨le_rfl, hLR.le⟩ hy)
        (intervalIntegrable_Icc hint hy ⟨hLR.le, le_rfl⟩)]
  exact ((intervalIntegral_hasDerivWithinAt_right_Icc hLR hf hx).const_sub _).congr
    hsplit (hsplit x hx)

private lemma intervalIntegral_pos_of_continuousOn_pos {g : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (hg : ContinuousOn g (Icc xL xR)) (hpos : ∀ ξ ∈ Icc xL xR, 0 < g ξ) :
    0 < ∫ ξ in xL..xR, g ξ := by
  obtain ⟨ξ₀, hξ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hLR.le) hg
  have hle : ∫ _ in xL..xR, g ξ₀ ≤ ∫ ξ in xL..xR, g ξ :=
    intervalIntegral.integral_mono_on hLR.le intervalIntegrable_const
      (hg.mono (uIcc_of_le hLR.le).subset).intervalIntegrable fun ξ hξ ↦ hmin hξ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith [mul_pos (sub_pos.mpr hLR) (hpos ξ₀ hξ₀)]

/-! ### Part 1: 1D divergence-form elliptic mixed Dirichlet–Neumann BVP -/

/-- Integrated forcing `F(ξ) = gR - ∫ s in ξ..xR, f s` for `(a u')' = f` with right flux `gR`. -/
def integratedForce (f : ℝ → ℝ) (xR gR : ℝ) (ξ : ℝ) : ℝ := gR - ∫ s in ξ..xR, f s

theorem integratedForce_def (f : ℝ → ℝ) (xR gR ξ : ℝ) :
    integratedForce f xR gR ξ = gR - ∫ s in ξ..xR, f s := by rfl

@[simp, grind =] theorem integratedForce_right (f : ℝ → ℝ) (xR gR : ℝ) :
    integratedForce f xR gR xR = gR := by simp [integratedForce_def]

@[simp, grind =] theorem integratedForce_zero (xR gR ξ : ℝ) :
    integratedForce (0 : ℝ → ℝ) xR gR ξ = gR := by simp [integratedForce_def]

/-- Continuity of `integratedForce f xR gR` on `[xL, xR]` when `f` is interval-integrable. -/
theorem continuousOn_integratedForce {f : ℝ → ℝ} {xL xR gR : ℝ} (hLR : xL ≤ xR)
    (hf : IntervalIntegrable f volume xL xR) : ContinuousOn (integratedForce f xR gR) (Icc xL xR) :=
  continuousOn_const.sub (continuousOn_intervalIntegral_left_Icc hLR hf)

/-- FTC flux recovery: `HasDerivAt (integratedForce f xR gR) (f x) x` at continuity points. -/
theorem hasDerivAt_integratedForce {f : ℝ → ℝ} {x xR gR : ℝ}
    (hf : IntervalIntegrable f volume x xR)
    (hmeas : StronglyMeasurableAtFilter f (𝓝 x) volume) (hcont : ContinuousAt f x) :
    HasDerivAt (integratedForce f xR gR) (f x) x := by
  rw [show integratedForce f xR gR = fun ξ ↦ gR - ∫ s in ξ..xR, f s from
    funext fun ξ ↦ integratedForce_def f xR gR ξ]
  simpa only [neg_neg] using (intervalIntegral.integral_hasDerivAt_left hf hmeas hcont).const_sub gR

/-- One-sided and interior derivative of `integratedForce` on `[xL, xR]` for continuous `f`. -/
theorem hasDerivWithinAt_integratedForce_Icc {f : ℝ → ℝ} {xL xR gR x : ℝ} (hLR : xL < xR)
    (hf : ContinuousOn f (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (integratedForce f xR gR) (f x) (Icc xL xR) x := by
  rw [show integratedForce f xR gR = fun ξ ↦ gR - ∫ s in ξ..xR, f s from
    funext fun ξ ↦ integratedForce_def f xR gR ξ]
  simpa only [neg_neg] using (intervalIntegral_hasDerivWithinAt_left_Icc hLR hf hx).const_sub gR

/-- Compatibility: `integratedForce f xR gR ξ = ∫ s in xL..ξ, f s ↔ gR = ∫ s in xL..xR, f s`. -/
theorem integratedForce_eq_integral_left_iff {f : ℝ → ℝ} {xL xR gR ξ : ℝ}
    (h1 : IntervalIntegrable f volume xL ξ) (h2 : IntervalIntegrable f volume ξ xR) :
    integratedForce f xR gR ξ = ∫ s in xL..ξ, f s ↔ gR = ∫ s in xL..xR, f s := by
  rw [integratedForce_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  constructor <;> intro h <;> linarith

/-- Left-integral form when the Neumann flux balances the total load `gR = ∫ s in xL..xR, f s`. -/
theorem integratedForce_eq_integral_left {f : ℝ → ℝ} {xL xR gR ξ : ℝ}
    (h1 : IntervalIntegrable f volume xL ξ) (h2 : IntervalIntegrable f volume ξ xR)
    (hg : gR = ∫ s in xL..xR, f s) : integratedForce f xR gR ξ = ∫ s in xL..ξ, f s :=
  (integratedForce_eq_integral_left_iff h1 h2).mpr hg

/-- Nonnegativity of `integratedForce` on `[xL, xR]` when `f ≥ 0` and `∫ f ≤ gR`. -/
theorem integratedForce_nonneg {f : ℝ → ℝ} {xL xR gR ξ : ℝ} (hξ : ξ ∈ Icc xL xR)
    (hf : IntervalIntegrable f volume xL xR) (hf_nn : ∀ s ∈ Icc xL xR, 0 ≤ f s)
    (hg : ∫ s in xL..xR, f s ≤ gR) : 0 ≤ integratedForce f xR gR ξ := by
  have hLR := hξ.1.trans hξ.2
  have hleft : 0 ≤ ∫ s in xL..ξ, f s :=
    intervalIntegral.integral_nonneg hξ.1 fun s hs ↦ hf_nn s ⟨hs.1, hs.2.trans hξ.2⟩
  rw [integratedForce_def]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_Icc hf ⟨le_rfl, hLR⟩ hξ) (intervalIntegrable_Icc hf hξ ⟨hLR, le_rfl⟩)]

/-- Pointwise divergence-form elliptic flux `(a u')(x) = a(x) * u'(x)`. -/
def ellipticFlux (a u' : ℝ → ℝ) (x : ℝ) : ℝ := a x * u' x

theorem ellipticFlux_def (a u' : ℝ → ℝ) (x : ℝ) : ellipticFlux a u' x = a x * u' x := by rfl

@[simp, grind =] theorem ellipticFlux_zero_left (u' : ℝ → ℝ) (x : ℝ) :
    ellipticFlux (0 : ℝ → ℝ) u' x = 0 := by simp [ellipticFlux_def]

@[simp, grind =] theorem ellipticFlux_zero_right (a : ℝ → ℝ) (x : ℝ) :
    ellipticFlux a (0 : ℝ → ℝ) x = 0 := by simp [ellipticFlux_def]

@[simp, grind =] theorem ellipticFlux_one_left (u' : ℝ → ℝ) (x : ℝ) :
    ellipticFlux (fun _ ↦ 1) u' x = u' x := by simp [ellipticFlux_def]

@[simp, grind =] theorem ellipticFlux_neg_right (a u' : ℝ → ℝ) (x : ℝ) :
    ellipticFlux a (-u') x = -ellipticFlux a u' x := by simp [ellipticFlux_def]

@[simp, grind =] theorem ellipticFlux_add_right (a u' v' : ℝ → ℝ) (x : ℝ) :
    ellipticFlux a (u' + v') x = ellipticFlux a u' x + ellipticFlux a v' x := by
  simp [ellipticFlux_def, mul_add]

@[simp, grind =] theorem ellipticFlux_sub_right (a u' v' : ℝ → ℝ) (x : ℝ) :
    ellipticFlux a (u' - v') x = ellipticFlux a u' x - ellipticFlux a v' x := by
  simp [ellipticFlux_def, mul_sub]

/-- Solution `u(x) = uL + ∫ ξ in xL..x, b(ξ) * F(ξ)` for compliance `b` and flux `F`. -/
def ellipticMixedSolutionOfCompliance (b F : ℝ → ℝ) (xL uL : ℝ) (x : ℝ) : ℝ :=
  uL + ∫ ξ in xL..x, b ξ * F ξ

theorem ellipticMixedSolutionOfCompliance_def (b F : ℝ → ℝ) (xL uL x : ℝ) :
    ellipticMixedSolutionOfCompliance b F xL uL x = uL + ∫ ξ in xL..x, b ξ * F ξ := by rfl

@[simp, grind =] theorem ellipticMixedSolutionOfCompliance_left (b F : ℝ → ℝ) (xL uL : ℝ) :
    ellipticMixedSolutionOfCompliance b F xL uL xL = uL := by
  simp [ellipticMixedSolutionOfCompliance_def]

@[simp, grind =] theorem ellipticMixedSolutionOfCompliance_zero_left (F : ℝ → ℝ) (xL uL x : ℝ) :
    ellipticMixedSolutionOfCompliance (0 : ℝ → ℝ) F xL uL x = uL := by
  simp [ellipticMixedSolutionOfCompliance_def]

@[simp, grind =] theorem ellipticMixedSolutionOfCompliance_zero_right (b : ℝ → ℝ) (xL uL x : ℝ) :
    ellipticMixedSolutionOfCompliance b (0 : ℝ → ℝ) xL uL x = uL := by
  simp [ellipticMixedSolutionOfCompliance_def]

/-- Constant-compliance formula for `ellipticMixedSolutionOfCompliance`. -/
theorem ellipticMixedSolutionOfCompliance_const (c : ℝ) (F : ℝ → ℝ) (xL uL x : ℝ) :
    ellipticMixedSolutionOfCompliance (fun _ ↦ c) F xL uL x = uL + c * ∫ ξ in xL..x, F ξ := by
  rw [ellipticMixedSolutionOfCompliance_def, intervalIntegral.integral_const_mul]

/-- Continuity of `ellipticMixedSolutionOfCompliance b F xL uL` on `[xL, xR]`. -/
theorem continuousOn_ellipticMixedSolutionOfCompliance {b F : ℝ → ℝ} {xL xR uL : ℝ}
    (hLR : xL ≤ xR) (hbf : IntervalIntegrable (fun ξ ↦ b ξ * F ξ) volume xL xR) :
    ContinuousOn (ellipticMixedSolutionOfCompliance b F xL uL) (Icc xL xR) :=
  continuousOn_const.add (continuousOn_intervalIntegral_right_Icc hLR hbf)

/-- Derivative of `ellipticMixedSolutionOfCompliance` at any continuity point of `b * F`. -/
theorem hasDerivAt_ellipticMixedSolutionOfCompliance {b F : ℝ → ℝ} {xL uL x : ℝ}
    (hbf : IntervalIntegrable (fun ξ ↦ b ξ * F ξ) volume xL x)
    (hmeas : StronglyMeasurableAtFilter (fun ξ ↦ b ξ * F ξ) (𝓝 x) volume)
    (hcont : ContinuousAt (fun ξ ↦ b ξ * F ξ) x) :
    HasDerivAt (ellipticMixedSolutionOfCompliance b F xL uL) (b x * F x) x := by
  rw [show ellipticMixedSolutionOfCompliance b F xL uL = fun y ↦ uL + ∫ ξ in xL..y, b ξ * F ξ from
    funext fun y ↦ ellipticMixedSolutionOfCompliance_def b F xL uL y]
  exact (intervalIntegral.integral_hasDerivAt_right hbf hmeas hcont).const_add uL

/-- One-sided and interior derivative of `ellipticMixedSolutionOfCompliance` on `[xL, xR]`. -/
theorem hasDerivWithinAt_ellipticMixedSolutionOfCompliance_Icc {b F : ℝ → ℝ} {xL xR uL x : ℝ}
    (hLR : xL < xR) (hcont : ContinuousOn (fun ξ ↦ b ξ * F ξ) (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (ellipticMixedSolutionOfCompliance b F xL uL) (b x * F x) (Icc xL xR) x := by
  rw [show ellipticMixedSolutionOfCompliance b F xL uL = fun y ↦ uL + ∫ ξ in xL..y, b ξ * F ξ from
    funext fun y ↦ ellipticMixedSolutionOfCompliance_def b F xL uL y]
  exact (intervalIntegral_hasDerivWithinAt_right_Icc hLR hcont hx).const_add uL

/-- Monotonicity of `ellipticMixedSolutionOfCompliance` in `b` when `F ≥ 0` on `[xL, x]`. -/
theorem ellipticMixedSolutionOfCompliance_mono {b₁ b₂ F : ℝ → ℝ} {xL uL x : ℝ} (hLx : xL ≤ x)
    (h1 : IntervalIntegrable (fun ξ ↦ b₁ ξ * F ξ) volume xL x)
    (h2 : IntervalIntegrable (fun ξ ↦ b₂ ξ * F ξ) volume xL x)
    (hF : ∀ ξ ∈ Icc xL x, 0 ≤ F ξ) (hb : ∀ ξ ∈ Icc xL x, b₁ ξ ≤ b₂ ξ) :
    ellipticMixedSolutionOfCompliance b₁ F xL uL x ≤
      ellipticMixedSolutionOfCompliance b₂ F xL uL x := by
  rw [ellipticMixedSolutionOfCompliance_def, ellipticMixedSolutionOfCompliance_def]
  gcongr; exact intervalIntegral.integral_mono_on hLx h1 h2 fun ξ hξ ↦
    mul_le_mul_of_nonneg_right (hb ξ hξ) (hF ξ hξ)

/-- Explicit solution for `(a u')' = f` on `[xL, xR]` with `u(xL) = uL`, `a(xR) u'(xR) = gR`. -/
def ellipticMixedSolution (a f : ℝ → ℝ) (xL xR uL gR : ℝ) (x : ℝ) : ℝ :=
  ellipticMixedSolutionOfCompliance (fun ξ ↦ (a ξ)⁻¹) (integratedForce f xR gR) xL uL x

theorem ellipticMixedSolution_def (a f : ℝ → ℝ) (xL xR uL gR x : ℝ) :
    ellipticMixedSolution a f xL xR uL gR x =
      uL + ∫ ξ in xL..x, (a ξ)⁻¹ * integratedForce f xR gR ξ := by rfl

@[simp, grind =] theorem ellipticMixedSolution_left (a f : ℝ → ℝ) (xL xR uL gR : ℝ) :
    ellipticMixedSolution a f xL xR uL gR xL = uL := by simp [ellipticMixedSolution_def]

/-- Constant-conductivity formula for `ellipticMixedSolution`. -/
theorem ellipticMixedSolution_const (c : ℝ) (f : ℝ → ℝ) (xL xR uL gR x : ℝ) :
    ellipticMixedSolution (fun _ ↦ c) f xL xR uL gR x =
      uL + c⁻¹ * ∫ ξ in xL..x, integratedForce f xR gR ξ :=
  ellipticMixedSolutionOfCompliance_const c⁻¹ (integratedForce f xR gR) xL uL x

/-- Antitonicity of `ellipticMixedSolution` in `a` when `0 < a₁ ≤ a₂` and `F ≥ 0` on `[xL, x]`. -/
theorem ellipticMixedSolution_antitone_coeff {a₁ a₂ f : ℝ → ℝ} {xL xR uL gR x : ℝ} (hLx : xL ≤ x)
    (h1 : IntervalIntegrable (fun ξ ↦ (a₁ ξ)⁻¹ * integratedForce f xR gR ξ) volume xL x)
    (h2 : IntervalIntegrable (fun ξ ↦ (a₂ ξ)⁻¹ * integratedForce f xR gR ξ) volume xL x)
    (hF : ∀ ξ ∈ Icc xL x, 0 ≤ integratedForce f xR gR ξ)
    (hpos : ∀ ξ ∈ Icc xL x, 0 < a₁ ξ) (hle : ∀ ξ ∈ Icc xL x, a₁ ξ ≤ a₂ ξ) :
    ellipticMixedSolution a₂ f xL xR uL gR x ≤ ellipticMixedSolution a₁ f xL xR uL gR x :=
  ellipticMixedSolutionOfCompliance_mono hLx h2 h1 hF fun ξ hξ ↦ inv_anti₀ (hpos ξ hξ) (hle ξ hξ)

/-- Reuss–Voigt enclosure bounds for `ellipticMixedSolution` when `0 < aMin ≤ a ≤ aMax` and
`integratedForce f xR gR ≥ 0` on `[xL, x]`. -/
theorem ellipticMixedSolution_reuss_voigt_bounds {a f : ℝ → ℝ} {aMin aMax xL xR uL gR x : ℝ}
    (hLx : xL ≤ x) (haMin : 0 < aMin) (hba : ∀ ξ ∈ Icc xL x, aMin ≤ a ξ ∧ a ξ ≤ aMax)
    (hF_nn : ∀ ξ ∈ Icc xL x, 0 ≤ integratedForce f xR gR ξ)
    (hintF : IntervalIntegrable (integratedForce f xR gR) volume xL x)
    (hintA : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹ * integratedForce f xR gR ξ) volume xL x) :
    uL + aMax⁻¹ * ∫ ξ in xL..x, integratedForce f xR gR ξ ≤
        ellipticMixedSolution a f xL xR uL gR x ∧
      ellipticMixedSolution a f xL xR uL gR x ≤
        uL + aMin⁻¹ * ∫ ξ in xL..x, integratedForce f xR gR ξ := by
  rw [← ellipticMixedSolution_const aMax, ← ellipticMixedSolution_const aMin]
  exact ⟨ellipticMixedSolution_antitone_coeff hLx hintA (hintF.const_mul aMax⁻¹) hF_nn
      (fun ξ hξ ↦ lt_of_lt_of_le haMin (hba ξ hξ).1) (fun ξ hξ ↦ (hba ξ hξ).2),
    ellipticMixedSolution_antitone_coeff hLx (hintF.const_mul aMin⁻¹) hintA hF_nn
      (fun _ _ ↦ haMin) (fun ξ hξ ↦ (hba ξ hξ).1)⟩

/-- Classical solution predicate for the 1D mixed Dirichlet–Neumann elliptic BVP `(a u')' = f` on
`[xL, xR]` with `u(xL) = uL` and `a(xR) u'(xR) = gR`. Using `HasDerivWithinAt` on `Icc xL xR`
avoids requiring regularity outside `[xL, xR]` while giving `HasDerivAt` on `(xL, xR)`. -/
class IsClassicalMixedEllipticSolution (a f : ℝ → ℝ) (xL xR uL gR : ℝ) (u : ℝ → ℝ) : Prop where
  /-- Left Dirichlet boundary condition `u(xL) = uL`. -/
  left_eq : u xL = uL
  /-- Derivative `u'` on `[xL, xR]` with continuous flux solving `(a * u')' = f` and `gR` BC. -/
  exists_deriv : ∃ u' : ℝ → ℝ,
    (∀ x ∈ Icc xL xR, HasDerivWithinAt u (u' x) (Icc xL xR) x) ∧
    ContinuousOn (ellipticFlux a u') (Icc xL xR) ∧
    (∀ x ∈ Ioo xL xR, HasDerivAt (ellipticFlux a u') (f x) x) ∧
    ellipticFlux a u' xR = gR

theorem isClassicalMixedEllipticSolution_iff {a f : ℝ → ℝ} {xL xR uL gR : ℝ} {u : ℝ → ℝ} :
    IsClassicalMixedEllipticSolution a f xL xR uL gR u ↔
      u xL = uL ∧ ∃ u' : ℝ → ℝ,
        (∀ x ∈ Icc xL xR, HasDerivWithinAt u (u' x) (Icc xL xR) x) ∧
        ContinuousOn (ellipticFlux a u') (Icc xL xR) ∧
        (∀ x ∈ Ioo xL xR, HasDerivAt (ellipticFlux a u') (f x) x) ∧
        ellipticFlux a u' xR = gR := ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Continuity of a classical mixed elliptic solution on `[xL, xR]`. -/
theorem IsClassicalMixedEllipticSolution.continuousOn {a f : ℝ → ℝ} {xL xR uL gR : ℝ} {u : ℝ → ℝ}
    (hu : IsClassicalMixedEllipticSolution a f xL xR uL gR u) : ContinuousOn u (Icc xL xR) := by
  obtain ⟨_, hu', _, _, _⟩ := hu.exists_deriv; exact fun x hx ↦ (hu' x hx).continuousWithinAt

/-- Weak-flux uniqueness: matching left value and integrated-force flux with nonzero `a` determines
`u` uniquely on `[xL, xR]` as `ellipticMixedSolution a f xL xR uL gR`. -/
theorem eqOn_ellipticMixedSolution_of_weakFlux {a f u u' : ℝ → ℝ} {xL xR uL gR : ℝ}
    (huL : u xL = uL) (hu' : ∀ x ∈ Icc xL xR, HasDerivWithinAt u (u' x) (Icc xL xR) x)
    (hflux : ∀ x ∈ Icc xL xR, ellipticFlux a u' x = integratedForce f xR gR x)
    (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0)
    (hint : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹ * integratedForce f xR gR ξ) volume xL xR) :
    EqOn u (ellipticMixedSolution a f xL xR uL gR) (Icc xL xR) := by
  intro x hx
  have hLR : xL ≤ xR := hx.1.trans hx.2
  have hu_cont : ContinuousOn u (Icc xL xR) := fun y hy ↦ (hu' y hy).continuousWithinAt
  have hu'_eq : EqOn u' (fun ξ ↦ (a ξ)⁻¹ * integratedForce f xR gR ξ) (Icc xL xR) := fun ξ hξ ↦ by
    have hfl := hflux ξ hξ; rw [ellipticFlux_def] at hfl
    dsimp only; rw [← hfl, inv_mul_cancel_left₀ (ha_ne ξ hξ)]
  have hint_u' : IntervalIntegrable u' volume xL x :=
    (intervalIntegrable_Icc hint ⟨le_rfl, hLR⟩ hx).congr_ae <|
      MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun ξ hξ ↦ by
        rw [uIoc_of_le hx.1] at hξ; exact (hu'_eq ⟨hξ.1.le, hξ.2.trans hx.2⟩).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
    (hu_cont.mono (Icc_subset_Icc_right hx.2))
    (fun ξ hξ ↦ (hu' ξ ⟨hξ.1.le, hξ.2.le.trans hx.2⟩).hasDerivAt
      (Icc_mem_nhds hξ.1 (lt_of_lt_of_le hξ.2 hx.2))) hint_u'
  have hcongr : ∫ ξ in xL..x, u' ξ = ∫ ξ in xL..x, (a ξ)⁻¹ * integratedForce f xR gR ξ :=
    intervalIntegral.integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hx.1] at hξ; exact hu'_eq ⟨hξ.1, hξ.2.trans hx.2⟩
  rw [ellipticMixedSolution_def, ← hcongr, hftc, huL]; ring

/-- Representation theorem for classical mixed elliptic solutions on `[xL, xR]`. -/
theorem IsClassicalMixedEllipticSolution.eqOn_ellipticMixedSolution
    {a f u : ℝ → ℝ} {xL xR uL gR : ℝ} (hu : IsClassicalMixedEllipticSolution a f xL xR uL gR u)
    (hf : IntervalIntegrable f volume xL xR) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0)
    (hint : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹ * integratedForce f xR gR ξ) volume xL xR) :
    EqOn u (ellipticMixedSolution a f xL xR uL gR) (Icc xL xR) := by
  obtain ⟨u', hu', hcont_fl, hderiv_fl, hright⟩ := hu.exists_deriv
  refine eqOn_ellipticMixedSolution_of_weakFlux hu.left_eq hu' (fun ξ hξ ↦ ?_) ha_ne hint
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.2
    (hcont_fl.mono (Icc_subset_Icc_left hξ.1))
    (fun s hs ↦ hderiv_fl s ⟨lt_of_le_of_lt hξ.1 hs.1, hs.2⟩)
    (intervalIntegrable_Icc hf hξ ⟨hξ.1.trans hξ.2, le_rfl⟩)
  rw [integratedForce_def, hftc, hright]; ring

/-- Representation theorem for continuous nonzero conductivity `a` on `[xL, xR]`. -/
theorem IsClassicalMixedEllipticSolution.eqOn_ellipticMixedSolution_of_continuousOn
    {a f u : ℝ → ℝ} {xL xR uL gR : ℝ} (hLR : xL ≤ xR)
    (hu : IsClassicalMixedEllipticSolution a f xL xR uL gR u)
    (hf : IntervalIntegrable f volume xL xR)
    (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0) :
    EqOn u (ellipticMixedSolution a f xL xR uL gR) (Icc xL xR) :=
  hu.eqOn_ellipticMixedSolution hf ha_ne <|
    (((ha_cont.inv₀ ha_ne).mul (continuousOn_integratedForce hLR hf)).mono
      (uIcc_of_le hLR).subset).intervalIntegrable

/-- Uniqueness of classical mixed elliptic solutions on `[xL, xR]`. -/
theorem IsClassicalMixedEllipticSolution.unique_eqOn {a f u₁ u₂ : ℝ → ℝ} {xL xR uL gR : ℝ}
    (hLR : xL ≤ xR) (hu₁ : IsClassicalMixedEllipticSolution a f xL xR uL gR u₁)
    (hu₂ : IsClassicalMixedEllipticSolution a f xL xR uL gR u₂)
    (hf : IntervalIntegrable f volume xL xR)
    (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0) :
    EqOn u₁ u₂ (Icc xL xR) :=
  (hu₁.eqOn_ellipticMixedSolution_of_continuousOn hLR hf ha_cont ha_ne).trans
    (hu₂.eqOn_ellipticMixedSolution_of_continuousOn hLR hf ha_cont ha_ne).symm

/-- Weak-flux regularity for jump-discontinuous (or general interval-integrable) forcing `f`. -/
theorem ellipticMixedSolution_weakFlux {a f : ℝ → ℝ} {xL xR uL gR : ℝ} (hLR : xL < xR)
    (hf : IntervalIntegrable f volume xL xR)
    (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0) :
    let u := ellipticMixedSolution a f xL xR uL gR
    let u' := fun x ↦ (a x)⁻¹ * integratedForce f xR gR x
    u xL = uL ∧ (∀ x ∈ Icc xL xR, HasDerivWithinAt u (u' x) (Icc xL xR) x) ∧
    (∀ x ∈ Icc xL xR, ellipticFlux a u' x = integratedForce f xR gR x) ∧
    (∀ x ∈ Ioo xL xR, StronglyMeasurableAtFilter f (𝓝 x) volume → ContinuousAt f x →
      HasDerivAt (ellipticFlux a u') (f x) x) := by
  intro u u'
  have hu'_cont : ContinuousOn u' (Icc xL xR) :=
    (ha_cont.inv₀ ha_ne).mul (continuousOn_integratedForce hLR.le hf)
  have hflux : ∀ x ∈ Icc xL xR, ellipticFlux a u' x = integratedForce f xR gR x := fun x hx ↦ by
    simp only [ellipticFlux_def, u', mul_inv_cancel_left₀ (ha_ne x hx)]
  refine ⟨ellipticMixedSolution_left a f xL xR uL gR,
    fun x hx ↦ hasDerivWithinAt_ellipticMixedSolutionOfCompliance_Icc hLR hu'_cont hx, hflux,
    fun x hx hmeas hca ↦ (hasDerivAt_integratedForce (gR := gR)
      (intervalIntegrable_Icc hf (Ioo_subset_Icc_self hx) ⟨hLR.le, le_rfl⟩)
      hmeas hca).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds hx.1 hx.2) hflux)⟩

/-- On any open `U ⊆ (xL, xR)` where `f` is continuous, `(a u')'(x) = f(x)` classically on `U`. -/
theorem ellipticMixedSolution_weakFlux_hasDerivAt_on_open {a f : ℝ → ℝ} {xL xR gR : ℝ}
    {U : Set ℝ} (hLR : xL < xR) (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo xL xR)
    (hf : IntervalIntegrable f volume xL xR) (hf_cont : ContinuousOn f U)
    (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0) :
    ∀ x ∈ U, HasDerivAt
      (ellipticFlux a (fun y ↦ (a y)⁻¹ * integratedForce f xR gR y)) (f x) x := by
  have hweak := ellipticMixedSolution_weakFlux (uL := 0) (gR := gR) hLR hf ha_cont ha_ne
  exact fun x hx ↦ hweak.2.2.2 x (hU_sub hx)
    (hf_cont.stronglyMeasurableAtFilter hU_open x hx) (hf_cont.continuousAt (hU_open.mem_nhds hx))

/-- Classical existence on `[xL, xR]` for continuous nonzero `a` and continuous `f`. -/
theorem isClassicalMixedEllipticSolution_ellipticMixedSolution {a f : ℝ → ℝ} {xL xR uL gR : ℝ}
    (hLR : xL < xR) (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0)
    (hf_cont : ContinuousOn f (Icc xL xR)) :
    IsClassicalMixedEllipticSolution a f xL xR uL gR (ellipticMixedSolution a f xL xR uL gR) := by
  have hf_int : IntervalIntegrable f volume xL xR :=
    (hf_cont.mono (uIcc_of_le hLR.le).subset).intervalIntegrable
  have hweak := ellipticMixedSolution_weakFlux (uL := uL) (gR := gR) hLR hf_int ha_cont ha_ne
  refine ⟨hweak.1, fun x ↦ (a x)⁻¹ * integratedForce f xR gR x, hweak.2.1,
    (continuousOn_integratedForce hLR.le hf_int).congr hweak.2.2.1,
    ellipticMixedSolution_weakFlux_hasDerivAt_on_open (gR := gR) hLR isOpen_Ioo
      Subset.rfl hf_int (hf_cont.mono Ioo_subset_Icc_self) ha_cont ha_ne, ?_⟩
  rw [hweak.2.2.1 xR ⟨hLR.le, le_rfl⟩, integratedForce_right]

/-! ### Part 2: Local pure-Dirichlet BVP and continuous harmonic averaging -/

/-- Interval average of `b` (typically compliance `a⁻¹`) on `[xL, xR]`. -/
def complianceAverageInterval (b : ℝ → ℝ) (xL xR : ℝ) : ℝ := (xR - xL)⁻¹ * ∫ ξ in xL..xR, b ξ

theorem complianceAverageInterval_def (b : ℝ → ℝ) (xL xR : ℝ) :
    complianceAverageInterval b xL xR = (xR - xL)⁻¹ * ∫ ξ in xL..xR, b ξ := by rfl

/-- Division form of `complianceAverageInterval`. -/
theorem complianceAverageInterval_eq_div (b : ℝ → ℝ) (xL xR : ℝ) :
    complianceAverageInterval b xL xR = (∫ ξ in xL..xR, b ξ) / (xR - xL) := by
  rw [complianceAverageInterval_def, div_eq_inv_mul]

/-- Constant preservation for `complianceAverageInterval` (guarded by `xL ≠ xR`). -/
theorem complianceAverageInterval_const {xL xR : ℝ} (hne : xL ≠ xR) (c : ℝ) :
    complianceAverageInterval (fun _ ↦ c) xL xR = c := by
  rw [complianceAverageInterval_def, intervalIntegral.integral_const, smul_eq_mul,
    inv_mul_cancel_left₀ (sub_ne_zero.mpr hne.symm)]

/-- Monotonicity of `complianceAverageInterval` when `xL < xR`. -/
theorem complianceAverageInterval_mono {b₁ b₂ : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (h1 : IntervalIntegrable b₁ volume xL xR) (h2 : IntervalIntegrable b₂ volume xL xR)
    (hle : ∀ ξ ∈ Icc xL xR, b₁ ξ ≤ b₂ ξ) :
    complianceAverageInterval b₁ xL xR ≤ complianceAverageInterval b₂ xL xR :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hLR.le h1 h2 hle)
    (inv_nonneg.mpr (sub_pos.mpr hLR).le)

/-- Positivity of `complianceAverageInterval` for continuous strictly positive `b` on `[xL, xR]`. -/
theorem complianceAverageInterval_pos_of_continuousOn {b : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (hb : ContinuousOn b (Icc xL xR)) (hpos : ∀ ξ ∈ Icc xL xR, 0 < b ξ) :
    0 < complianceAverageInterval b xL xR :=
  mul_pos (inv_pos.mpr (sub_pos.mpr hLR)) (intervalIntegral_pos_of_continuousOn_pos hLR hb hpos)

/-- Continuous harmonic average (effective 1D homogenized conductivity) of `a` on `[xL, xR]`. -/
def harmonicAverageInterval (a : ℝ → ℝ) (xL xR : ℝ) : ℝ :=
  (complianceAverageInterval (fun ξ ↦ (a ξ)⁻¹) xL xR)⁻¹

theorem harmonicAverageInterval_def (a : ℝ → ℝ) (xL xR : ℝ) :
    harmonicAverageInterval a xL xR = (complianceAverageInterval (fun ξ ↦ (a ξ)⁻¹) xL xR)⁻¹ := by
  rfl

@[simp, grind =] theorem inv_harmonicAverageInterval (a : ℝ → ℝ) (xL xR : ℝ) :
    (harmonicAverageInterval a xL xR)⁻¹ = complianceAverageInterval (fun ξ ↦ (a ξ)⁻¹) xL xR := by
  rw [harmonicAverageInterval_def, inv_inv]

/-- Ratio formula for `harmonicAverageInterval`: `(xR - xL) / ∫ ξ in xL..xR, (a ξ)⁻¹`. -/
theorem harmonicAverageInterval_eq_div (a : ℝ → ℝ) (xL xR : ℝ) :
    harmonicAverageInterval a xL xR = (xR - xL) / ∫ ξ in xL..xR, (a ξ)⁻¹ := by
  rw [harmonicAverageInterval_def, complianceAverageInterval_def, mul_inv, inv_inv, div_eq_mul_inv]

/-- Constant preservation for `harmonicAverageInterval` (guarded by `xL ≠ xR` and `c ≠ 0`). -/
theorem harmonicAverageInterval_const {xL xR c : ℝ} (hne : xL ≠ xR) (hc : c ≠ 0) :
    harmonicAverageInterval (fun _ ↦ c) xL xR = c := by
  rw [harmonicAverageInterval_eq_div, intervalIntegral.integral_const, smul_eq_mul]
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp [hsub, hc]

/-- Positivity of `harmonicAverageInterval` for continuous strictly positive `a` on `[xL, xR]`. -/
theorem harmonicAverageInterval_pos_of_continuousOn {a : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (ha : ContinuousOn a (Icc xL xR)) (hpos : ∀ ξ ∈ Icc xL xR, 0 < a ξ) :
    0 < harmonicAverageInterval a xL xR := by
  rw [harmonicAverageInterval_def, inv_pos]
  exact complianceAverageInterval_pos_of_continuousOn hLR
    (ha.inv₀ fun ξ hξ ↦ (hpos ξ hξ).ne') (fun ξ hξ ↦ inv_pos.mpr (hpos ξ hξ))

/-- Monotonicity of `harmonicAverageInterval` when `0 < a₁ ≤ a₂` on `[xL, xR]`. -/
theorem harmonicAverageInterval_mono {a₁ a₂ : ℝ → ℝ} {xL xR : ℝ} (hLR : xL < xR)
    (h1 : IntervalIntegrable (fun ξ ↦ (a₁ ξ)⁻¹) volume xL xR)
    (h2 : IntervalIntegrable (fun ξ ↦ (a₂ ξ)⁻¹) volume xL xR)
    (hpos2 : 0 < ∫ ξ in xL..xR, (a₂ ξ)⁻¹)
    (hpos1 : ∀ ξ ∈ Icc xL xR, 0 < a₁ ξ) (hle : ∀ ξ ∈ Icc xL xR, a₁ ξ ≤ a₂ ξ) :
    harmonicAverageInterval a₁ xL xR ≤ harmonicAverageInterval a₂ xL xR := by
  rw [harmonicAverageInterval_def, harmonicAverageInterval_def]
  exact inv_anti₀ (mul_pos (inv_pos.mpr (sub_pos.mpr hLR)) hpos2)
    (complianceAverageInterval_mono hLR h2 h1 fun ξ hξ ↦ inv_anti₀ (hpos1 ξ hξ) (hle ξ hξ))

/-- Reuss–Voigt enclosure bounds for `harmonicAverageInterval` when `0 < m ≤ a ≤ M`. -/
theorem harmonicAverageInterval_bounds {a : ℝ → ℝ} {m M xL xR : ℝ} (hLR : xL < xR) (hm : 0 < m)
    (ha : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹) volume xL xR)
    (hba : ∀ ξ ∈ Icc xL xR, m ≤ a ξ ∧ a ξ ≤ M) :
    m ≤ harmonicAverageInterval a xL xR ∧ harmonicAverageInterval a xL xR ≤ M := by
  have hmM : 0 < M :=
    lt_of_lt_of_le hm ((hba xL ⟨le_rfl, hLR.le⟩).1.trans (hba xL ⟨le_rfl, hLR.le⟩).2)
  have hM_int : 0 < ∫ _ in xL..xR, M⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hLR) (inv_pos.mpr hmM)
  have ha_int : 0 < ∫ ξ in xL..xR, (a ξ)⁻¹ := lt_of_lt_of_le hM_int <|
    intervalIntegral.integral_mono_on hLR.le intervalIntegrable_const ha fun ξ hξ ↦
      inv_anti₀ (lt_of_lt_of_le hm (hba ξ hξ).1) (hba ξ hξ).2
  constructor
  · simpa only [harmonicAverageInterval_const hLR.ne hm.ne'] using
      harmonicAverageInterval_mono hLR intervalIntegrable_const ha ha_int
        (fun _ _ ↦ hm) (fun ξ hξ ↦ (hba ξ hξ).1)
  · simpa only [harmonicAverageInterval_const hLR.ne hmM.ne'] using
      harmonicAverageInterval_mono hLR ha intervalIntegrable_const hM_int
        (fun ξ hξ ↦ lt_of_lt_of_le hm (hba ξ hξ).1) (fun ξ hξ ↦ (hba ξ hξ).2)

/-- Continuous Cauchy–Schwarz inequality for reciprocal positive functions on `[xL, xR]`. -/
theorem sq_sub_le_mul_intervalIntegral_inv {a : ℝ → ℝ} {xL xR : ℝ} (hLR : xL ≤ xR)
    (ha : IntervalIntegrable a volume xL xR)
    (hainv : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹) volume xL xR)
    (hpos : ∀ ξ ∈ Icc xL xR, 0 < a ξ) (hJ : 0 < ∫ ξ in xL..xR, (a ξ)⁻¹) :
    (xR - xL) ^ 2 ≤ (∫ ξ in xL..xR, a ξ) * ∫ ξ in xL..xR, (a ξ)⁻¹ := by
  set I := ∫ ξ in xL..xR, a ξ; set J := ∫ ξ in xL..xR, (a ξ)⁻¹; set t := (xR - xL) / J
  have hnonneg : 0 ≤ ∫ ξ in xL..xR, (a ξ - 2 * t + t ^ 2 * (a ξ)⁻¹) :=
    intervalIntegral.integral_nonneg hLR fun ξ hξ ↦ by
      have haξ : 0 < a ξ := hpos ξ hξ
      rw [show a ξ - 2 * t + t ^ 2 * (a ξ)⁻¹ = (a ξ - t) ^ 2 / a ξ by field_simp; ring]
      exact div_nonneg (sq_nonneg _) haξ.le
  have hlin : ∫ ξ in xL..xR, (a ξ - 2 * t + t ^ 2 * (a ξ)⁻¹) =
      I - 2 * t * (xR - xL) + t ^ 2 * J := by
    rw [intervalIntegral.integral_add (ha.sub intervalIntegrable_const) (hainv.const_mul (t ^ 2)),
      intervalIntegral.integral_sub ha intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_const_mul (t ^ 2) (fun ξ ↦ (a ξ)⁻¹)]; ring
  rw [hlin, show I - 2 * t * (xR - xL) + t ^ 2 * J = (I * J - (xR - xL) ^ 2) / J by
    dsimp only [t]; field_simp [hJ.ne']; ring, div_nonneg_iff] at hnonneg
  rcases hnonneg with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith

/-- Continuous HM–AM inequality on `[xL, xR]`. -/
theorem harmonicAverageInterval_le_complianceAverageInterval {a : ℝ → ℝ} {xL xR : ℝ}
    (hLR : xL < xR) (ha : IntervalIntegrable a volume xL xR)
    (hainv : IntervalIntegrable (fun ξ ↦ (a ξ)⁻¹) volume xL xR)
    (hpos : ∀ ξ ∈ Icc xL xR, 0 < a ξ) (hJ : 0 < ∫ ξ in xL..xR, (a ξ)⁻¹) :
    harmonicAverageInterval a xL xR ≤ complianceAverageInterval a xL xR := by
  have hcs := sq_sub_le_mul_intervalIntegral_inv hLR.le ha hainv hpos hJ
  rw [harmonicAverageInterval_eq_div, complianceAverageInterval_eq_div,
    div_le_div_iff₀ hJ (sub_pos.mpr hLR)]; nlinarith

/-- Continuous Cauchy–Schwarz HM–AM inequality for continuous positive `a` on `[xL, xR]`. -/
theorem harmonicAverageInterval_le_complianceAverageInterval_of_continuousOn {a : ℝ → ℝ}
    {xL xR : ℝ} (hLR : xL < xR) (ha : ContinuousOn a (Icc xL xR))
    (hpos : ∀ ξ ∈ Icc xL xR, 0 < a ξ) :
    harmonicAverageInterval a xL xR ≤ complianceAverageInterval a xL xR := by
  have hainv := ha.inv₀ fun ξ hξ ↦ (hpos ξ hξ).ne'
  exact harmonicAverageInterval_le_complianceAverageInterval hLR
    (ha.mono (uIcc_of_le hLR.le).subset).intervalIntegrable
    (hainv.mono (uIcc_of_le hLR.le).subset).intervalIntegrable hpos
    (intervalIntegral_pos_of_continuousOn_pos hLR hainv fun ξ hξ ↦ inv_pos.mpr (hpos ξ hξ))

/-- Explicit pure-Dirichlet solution of `(a u')' = 0` on `[xL, xR]` with compliance `b = a⁻¹`. -/
def ellipticDirichletSolution (b : ℝ → ℝ) (xL xR uL uR : ℝ) (x : ℝ) : ℝ :=
  uL + (uR - uL) * (∫ ξ in xL..x, b ξ) / (∫ ξ in xL..xR, b ξ)

theorem ellipticDirichletSolution_def (b : ℝ → ℝ) (xL xR uL uR x : ℝ) :
    ellipticDirichletSolution b xL xR uL uR x =
      uL + (uR - uL) * (∫ ξ in xL..x, b ξ) / (∫ ξ in xL..xR, b ξ) := by rfl

@[simp, grind =] theorem ellipticDirichletSolution_left (b : ℝ → ℝ) (xL xR uL uR : ℝ) :
    ellipticDirichletSolution b xL xR uL uR xL = uL := by simp [ellipticDirichletSolution_def]

/-- Right Dirichlet boundary value of `ellipticDirichletSolution` (guarded by `∫ b ≠ 0`). -/
theorem ellipticDirichletSolution_right {b : ℝ → ℝ} {xL xR uL uR : ℝ}
    (hb : ∫ ξ in xL..xR, b ξ ≠ 0) : ellipticDirichletSolution b xL xR uL uR xR = uR := by
  rw [ellipticDirichletSolution_def, mul_div_cancel_right₀ _ hb]; ring

/-- Constant-compliance affine solution formula for `ellipticDirichletSolution`. -/
theorem ellipticDirichletSolution_const {c xL xR uL uR x : ℝ} (hc : c ≠ 0) (hne : xL ≠ xR) :
    ellipticDirichletSolution (fun _ ↦ c) xL xR uL uR x =
      uL + (uR - uL) * (x - xL) / (xR - xL) := by
  rw [ellipticDirichletSolution_def, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp [hc, hsub]

/-- Continuity of `ellipticDirichletSolution` on `[xL, xR]`. -/
theorem continuousOn_ellipticDirichletSolution {b : ℝ → ℝ} {xL xR uL uR : ℝ} (hLR : xL ≤ xR)
    (hb : IntervalIntegrable b volume xL xR) :
    ContinuousOn (ellipticDirichletSolution b xL xR uL uR) (Icc xL xR) :=
  continuousOn_const.add
    ((continuousOn_const.mul (continuousOn_intervalIntegral_right_Icc hLR hb)).div_const _)

/-- Derivative of `ellipticDirichletSolution` at any continuity point of `b`. -/
theorem hasDerivAt_ellipticDirichletSolution {b : ℝ → ℝ} {xL xR uL uR x : ℝ}
    (hb : IntervalIntegrable b volume xL x)
    (hmeas : StronglyMeasurableAtFilter b (𝓝 x) volume) (hcont : ContinuousAt b x) :
    HasDerivAt (ellipticDirichletSolution b xL xR uL uR)
      ((uR - uL) / (∫ ξ in xL..xR, b ξ) * b x) x := by
  rw [show ellipticDirichletSolution b xL xR uL uR =
      fun y ↦ uL + (uR - uL) * (∫ ξ in xL..y, b ξ) / (∫ ξ in xL..xR, b ξ) from
    funext fun y ↦ ellipticDirichletSolution_def b xL xR uL uR y]
  convert (((intervalIntegral.integral_hasDerivAt_right hb hmeas hcont).const_mul
    (uR - uL)).div_const (∫ ξ in xL..xR, b ξ)).const_add uL using 1; ring

/-- One-sided and interior derivative of `ellipticDirichletSolution` on `[xL, xR]`. -/
theorem hasDerivWithinAt_ellipticDirichletSolution_Icc {b : ℝ → ℝ} {xL xR uL uR x : ℝ}
    (hLR : xL < xR) (hb : ContinuousOn b (Icc xL xR)) (hx : x ∈ Icc xL xR) :
    HasDerivWithinAt (ellipticDirichletSolution b xL xR uL uR)
      ((uR - uL) / (∫ ξ in xL..xR, b ξ) * b x) (Icc xL xR) x := by
  rw [show ellipticDirichletSolution b xL xR uL uR =
      fun y ↦ uL + (uR - uL) * (∫ ξ in xL..y, b ξ) / (∫ ξ in xL..xR, b ξ) from
    funext fun y ↦ ellipticDirichletSolution_def b xL xR uL uR y]
  convert (((intervalIntegral_hasDerivWithinAt_right_Icc hLR hb hx).const_mul
    (uR - uL)).div_const (∫ ξ in xL..xR, b ξ)).const_add uL using 1; ring

/-- Constant flux/stress theorem for the pure-Dirichlet BVP when `a x ≠ 0`. -/
theorem ellipticFlux_dirichletSolution_eq_div {a : ℝ → ℝ} {xL xR uL uR x : ℝ} (hax : a x ≠ 0) :
    ellipticFlux a (fun y ↦ (uR - uL) / (∫ ξ in xL..xR, (a ξ)⁻¹) * (a y)⁻¹) x =
      (uR - uL) / ∫ ξ in xL..xR, (a ξ)⁻¹ := by rw [ellipticFlux_def]; field_simp

/-- Harmonic-average form of the constant flux/stress (guarded by `xL ≠ xR`). -/
theorem ellipticFlux_dirichletSolution_eq_harmonicAverageInterval {a : ℝ → ℝ} {xL xR uL uR x : ℝ}
    (hne : xL ≠ xR) (hax : a x ≠ 0) :
    ellipticFlux a (fun y ↦ (uR - uL) / (∫ ξ in xL..xR, (a ξ)⁻¹) * (a y)⁻¹) x =
      harmonicAverageInterval a xL xR * (uR - uL) / (xR - xL) := by
  rw [ellipticFlux_dirichletSolution_eq_div hax, harmonicAverageInterval_eq_div]
  have hsub : xR - xL ≠ 0 := sub_ne_zero.mpr hne.symm; field_simp [hsub]

/-- Homogeneous PDE `(a u')'(x) = 0` at every continuity point `x` of `a` with `a x ≠ 0`. -/
theorem hasDerivAt_ellipticFlux_dirichletSolution {a : ℝ → ℝ} {xL xR uL uR x : ℝ}
    (hcont : ContinuousAt a x) (hax : a x ≠ 0) :
    HasDerivAt
      (ellipticFlux a (fun y ↦ (uR - uL) / (∫ ξ in xL..xR, (a ξ)⁻¹) * (a y)⁻¹)) 0 x :=
  (hasDerivAt_const x ((uR - uL) / ∫ ξ in xL..xR, (a ξ)⁻¹)).congr_of_eventuallyEq <|
    (hcont.eventually_ne hax).mono fun _ hy ↦ ellipticFlux_dirichletSolution_eq_div hy

/-- Pure-Dirichlet solution viewed as a classical mixed solution with `f = 0`. -/
theorem isClassicalMixedEllipticSolution_ellipticDirichletSolution {a : ℝ → ℝ} {xL xR uL uR : ℝ}
    (hLR : xL < xR) (ha_cont : ContinuousOn a (Icc xL xR)) (ha_ne : ∀ x ∈ Icc xL xR, a x ≠ 0) :
    IsClassicalMixedEllipticSolution a 0 xL xR uL
      (harmonicAverageInterval a xL xR * (uR - uL) / (xR - xL))
      (ellipticDirichletSolution (fun ξ ↦ (a ξ)⁻¹) xL xR uL uR) :=
  ⟨ellipticDirichletSolution_left _ xL xR uL uR,
    fun y ↦ (uR - uL) / (∫ ξ in xL..xR, (a ξ)⁻¹) * (a y)⁻¹,
    fun _ hx ↦ hasDerivWithinAt_ellipticDirichletSolution_Icc hLR (ha_cont.inv₀ ha_ne) hx,
    (continuousOn_const (c := (uR - uL) / ∫ ξ in xL..xR, (a ξ)⁻¹)).congr fun x hx ↦
      ellipticFlux_dirichletSolution_eq_div (ha_ne x hx),
    fun x hx ↦ hasDerivAt_ellipticFlux_dirichletSolution
      (ha_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)) (ha_ne x (Ioo_subset_Icc_self hx)),
    ellipticFlux_dirichletSolution_eq_harmonicAverageInterval hLR.ne
      (ha_ne xR ⟨hLR.le, le_rfl⟩)⟩

/-- Global–local homogenization bridge: matching nonzero compliance integrals yields identical
constant flux, boundary values, and nodal displacement jump on `[xL, xR]`. -/
theorem ellipticDirichletSolution_homogenization_bridge {b bH : ℝ → ℝ} {xL xR uL uR : ℝ}
    (heq : ∫ ξ in xL..xR, b ξ = ∫ ξ in xL..xR, bH ξ) (hne : ∫ ξ in xL..xR, b ξ ≠ 0) :
    (uR - uL) / (∫ ξ in xL..xR, b ξ) = (uR - uL) / (∫ ξ in xL..xR, bH ξ) ∧
    ellipticDirichletSolution b xL xR uL uR xL = ellipticDirichletSolution bH xL xR uL uR xL ∧
    ellipticDirichletSolution b xL xR uL uR xR = ellipticDirichletSolution bH xL xR uL uR xR ∧
    ellipticDirichletSolution b xL xR uL uR xR - ellipticDirichletSolution b xL xR uL uR xL =
      ellipticDirichletSolution bH xL xR uL uR xR -
        ellipticDirichletSolution bH xL xR uL uR xL := by
  have hneH : ∫ ξ in xL..xR, bH ξ ≠ 0 := heq ▸ hne
  refine ⟨by rw [heq], by simp,
    by rw [ellipticDirichletSolution_right hne, ellipticDirichletSolution_right hneH],
    by rw [ellipticDirichletSolution_left, ellipticDirichletSolution_left,
      ellipticDirichletSolution_right hne, ellipticDirichletSolution_right hneH]⟩

/-- Constant conductivity `harmonicAverageInterval a xL xR` preserves total compliance integral. -/
theorem integral_inv_harmonicAverageInterval {a : ℝ → ℝ} {xL xR : ℝ} (hne : xL ≠ xR) :
    ∫ _ in xL..xR, (harmonicAverageInterval a xL xR)⁻¹ = ∫ ξ in xL..xR, (a ξ)⁻¹ := by
  rw [intervalIntegral.integral_const, smul_eq_mul, inv_harmonicAverageInterval,
    complianceAverageInterval_def, mul_inv_cancel_left₀ (sub_ne_zero.mpr hne.symm)]

/-- Mixed-BVP endpoint match for `f = 0` under replacement by `harmonicAverageInterval`. -/
theorem ellipticMixedSolution_right_eq_homogenized_zero {a : ℝ → ℝ} {xL xR uL gR : ℝ}
    (hne : xL ≠ xR) :
    ellipticMixedSolution a 0 xL xR uL gR xR =
      ellipticMixedSolution (fun _ ↦ harmonicAverageInterval a xL xR) 0 xL xR uL gR xR := by
  rw [ellipticMixedSolution_def, ellipticMixedSolution_def]
  simp only [integratedForce_zero, intervalIntegral.integral_mul_const,
    integral_inv_harmonicAverageInterval hne]

/-! ### Part 3: Discrete harmonic and arithmetic means on `Finset ι` -/

section DiscreteMeans
variable {ι : Type*}

/-- Discrete arithmetic mean of `a : ι → ℝ` over a finite set `s : Finset ι`. -/
def discreteArithmeticMean (s : Finset ι) (a : ι → ℝ) : ℝ := (∑ i ∈ s, a i) / (s.card : ℝ)

theorem discreteArithmeticMean_def (s : Finset ι) (a : ι → ℝ) :
    discreteArithmeticMean s a = (∑ i ∈ s, a i) / (s.card : ℝ) := by rfl

@[simp, grind =] theorem discreteArithmeticMean_empty (a : ι → ℝ) :
    discreteArithmeticMean (∅ : Finset ι) a = 0 := by simp [discreteArithmeticMean_def]

@[simp, grind =] theorem discreteArithmeticMean_singleton (i : ι) (a : ι → ℝ) :
    discreteArithmeticMean ({i} : Finset ι) a = a i := by simp [discreteArithmeticMean_def]

/-- Value of `discreteArithmeticMean` when `a` is constant on nonempty `s`. -/
theorem discreteArithmeticMean_eq_const {s : Finset ι} {a : ι → ℝ} {c : ℝ} (hs : s.Nonempty)
    (h : ∀ i ∈ s, a i = c) : discreteArithmeticMean s a = c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [discreteArithmeticMean_def, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hcard]

/-- Constant preservation for `discreteArithmeticMean` on a nonempty `Finset`. -/
theorem discreteArithmeticMean_const {s : Finset ι} (hs : s.Nonempty) (c : ℝ) :
    discreteArithmeticMean s (fun _ ↦ c) = c := discreteArithmeticMean_eq_const hs fun _ _ ↦ rfl

/-- Positivity of `discreteArithmeticMean` when `s` is nonempty and `a > 0` on `s`. -/
theorem discreteArithmeticMean_pos {s : Finset ι} {a : ι → ℝ} (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 < a i) : 0 < discreteArithmeticMean s a :=
  div_pos (Finset.sum_pos ha hs) (Nat.cast_pos.mpr hs.card_pos)

/-- Monotonicity of `discreteArithmeticMean`. -/
theorem discreteArithmeticMean_mono {s : Finset ι} {a₁ a₂ : ι → ℝ} (hle : ∀ i ∈ s, a₁ i ≤ a₂ i) :
    discreteArithmeticMean s a₁ ≤ discreteArithmeticMean s a₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum hle) (Nat.cast_nonneg _)

/-- Enclosure bounds for `discreteArithmeticMean` when `m ≤ a i ≤ M` on nonempty `s`. -/
theorem discreteArithmeticMean_bounds {s : Finset ι} {a : ι → ℝ} {m M : ℝ} (hs : s.Nonempty)
    (hba : ∀ i ∈ s, m ≤ a i ∧ a i ≤ M) :
    m ≤ discreteArithmeticMean s a ∧ discreteArithmeticMean s a ≤ M :=
  ⟨by simpa only [discreteArithmeticMean_const hs m] using
      discreteArithmeticMean_mono fun i hi ↦ (hba i hi).1,
   by simpa only [discreteArithmeticMean_const hs M] using
      discreteArithmeticMean_mono fun i hi ↦ (hba i hi).2⟩

/-- Discrete harmonic mean of `a : ι → ℝ` over a finite set `s : Finset ι`. -/
def discreteHarmonicMean (s : Finset ι) (a : ι → ℝ) : ℝ := (s.card : ℝ) / ∑ i ∈ s, (a i)⁻¹

theorem discreteHarmonicMean_def (s : Finset ι) (a : ι → ℝ) :
    discreteHarmonicMean s a = (s.card : ℝ) / ∑ i ∈ s, (a i)⁻¹ := by rfl

@[simp, grind =] theorem discreteHarmonicMean_empty (a : ι → ℝ) :
    discreteHarmonicMean (∅ : Finset ι) a = 0 := by simp [discreteHarmonicMean_def]

@[simp, grind =] theorem discreteHarmonicMean_singleton (i : ι) (a : ι → ℝ) :
    discreteHarmonicMean ({i} : Finset ι) a = a i := by simp [discreteHarmonicMean_def]

@[simp, grind =] theorem inv_discreteHarmonicMean (s : Finset ι) (a : ι → ℝ) :
    (discreteHarmonicMean s a)⁻¹ = discreteArithmeticMean s (fun i ↦ (a i)⁻¹) := by
  rw [discreteHarmonicMean_def, discreteArithmeticMean_def, inv_div]

/-- Value of `discreteHarmonicMean` when `a` is a nonzero constant on nonempty `s`. -/
theorem discreteHarmonicMean_eq_const {s : Finset ι} {a : ι → ℝ} {c : ℝ} (hs : s.Nonempty)
    (hc : c ≠ 0) (h : ∀ i ∈ s, a i = c) : discreteHarmonicMean s a = c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  rw [discreteHarmonicMean_def, Finset.sum_congr rfl (fun i hi ↦ congrArg Inv.inv (h i hi)),
    Finset.sum_const, nsmul_eq_mul]; field_simp [hcard, hc]

/-- Constant preservation for `discreteHarmonicMean` on nonempty `s` (guarded by `c ≠ 0`). -/
theorem discreteHarmonicMean_const {s : Finset ι} {c : ℝ} (hs : s.Nonempty) (hc : c ≠ 0) :
    discreteHarmonicMean s (fun _ ↦ c) = c := discreteHarmonicMean_eq_const hs hc fun _ _ ↦ rfl

/-- Positivity of `discreteHarmonicMean` when `s` is nonempty and `a > 0` on `s`. -/
theorem discreteHarmonicMean_pos {s : Finset ι} {a : ι → ℝ} (hs : s.Nonempty)
    (ha : ∀ i ∈ s, 0 < a i) : 0 < discreteHarmonicMean s a :=
  div_pos (Nat.cast_pos.mpr hs.card_pos) (Finset.sum_pos (fun i hi ↦ inv_pos.mpr (ha i hi)) hs)

/-- Monotonicity of `discreteHarmonicMean` when `0 < a₁ ≤ a₂` on nonempty `s`. -/
theorem discreteHarmonicMean_mono {s : Finset ι} {a₁ a₂ : ι → ℝ} (hs : s.Nonempty)
    (hpos : ∀ i ∈ s, 0 < a₁ i) (hle : ∀ i ∈ s, a₁ i ≤ a₂ i) :
    discreteHarmonicMean s a₁ ≤ discreteHarmonicMean s a₂ :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (Finset.sum_pos (fun i hi ↦ inv_pos.mpr (lt_of_lt_of_le (hpos i hi) (hle i hi))) hs)
    (Finset.sum_le_sum fun i hi ↦ inv_anti₀ (hpos i hi) (hle i hi))

/-- Discrete Reuss–Voigt enclosure bounds on nonempty `s` (`0 < m ≤ a i ≤ M`). -/
theorem discreteHarmonicMean_bounds {s : Finset ι} {a : ι → ℝ} {m M : ℝ} (hs : s.Nonempty)
    (hm : 0 < m) (hba : ∀ i ∈ s, m ≤ a i ∧ a i ≤ M) :
    m ≤ discreteHarmonicMean s a ∧ discreteHarmonicMean s a ≤ M := by
  have ⟨i₀, hi₀⟩ := hs
  have hM : 0 < M := lt_of_lt_of_le hm ((hba i₀ hi₀).1.trans (hba i₀ hi₀).2)
  exact ⟨by simpa only [discreteHarmonicMean_const hs hm.ne'] using
      discreteHarmonicMean_mono hs (fun _ _ ↦ hm) (fun i hi ↦ (hba i hi).1),
    by simpa only [discreteHarmonicMean_const hs hM.ne'] using
      discreteHarmonicMean_mono hs (fun i hi ↦ lt_of_lt_of_le hm (hba i hi).1)
        (fun i hi ↦ (hba i hi).2)⟩

/-- Discrete Cauchy–Schwarz inequality: `|s|^2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, (a i)⁻¹)`. -/
theorem card_sq_le_sum_mul_sum_inv {s : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, (a i)⁻¹ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (a i))
    (fun i ↦ (Real.sqrt (a i))⁻¹)
  have hL : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = (s.card : ℝ) := by
    calc ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i))⁻¹ = ∑ _ ∈ s, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (ha i hi)).ne'
      _ = (s.card : ℝ) := by simp
  have hR1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi).le
  have hR2 : ∑ i ∈ s, ((Real.sqrt (a i))⁻¹) ^ 2 = ∑ i ∈ s, (a i)⁻¹ :=
    Finset.sum_congr rfl fun i hi ↦ by rw [inv_pow, Real.sq_sqrt (ha i hi).le]
  rwa [hL, hR1, hR2] at hcs

/-- Discrete Cauchy–Schwarz HM–AM inequality on nonempty `s` with `a > 0`. -/
theorem discreteHarmonicMean_le_discreteArithmeticMean {s : Finset ι} {a : ι → ℝ}
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i) :
    discreteHarmonicMean s a ≤ discreteArithmeticMean s a := by
  have hinv : 0 < ∑ i ∈ s, (a i)⁻¹ := Finset.sum_pos (fun i hi ↦ inv_pos.mpr (ha i hi)) hs
  rw [discreteHarmonicMean_def, discreteArithmeticMean_def,
    div_le_div_iff₀ hinv (Nat.cast_pos.mpr hs.card_pos)]
  nlinarith [card_sq_le_sum_mul_sum_inv ha]
end DiscreteMeans

/-! ### Part 4: Non-vacuity, equality, and strict-inequality witnesses -/

/-- Positive witness: `u = id` solves `(1 · u')' = 0` on `[0, 1]`, `u(0) = 0`, `u'(1) = 1`. -/
theorem isClassicalMixedEllipticSolution_id_witness :
    IsClassicalMixedEllipticSolution (fun _ ↦ 1) (fun _ ↦ 0) 0 1 0 1 id := by
  have hfl : ellipticFlux (fun _ ↦ 1) (fun _ ↦ 1) = fun _ ↦ (1 : ℝ) :=
    funext fun x ↦ by simp [ellipticFlux_def]
  refine ⟨rfl, fun _ ↦ 1, fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt,
    by rw [hfl]; exact continuousOn_const,
    fun x _ ↦ by rw [hfl]; exact hasDerivAt_const x (1 : ℝ), by simp [ellipticFlux_def]⟩

/-- Negative witness: `u ≡ 0` fails `IsClassicalMixedEllipticSolution` for `gR = 1`. -/
theorem not_isClassicalMixedEllipticSolution_zero_witness :
    ¬ IsClassicalMixedEllipticSolution (fun _ ↦ 1) (fun _ ↦ 0) 0 1 0 1 (fun _ ↦ 0) := by
  intro h
  have h1 := h.eqOn_ellipticMixedSolution_of_continuousOn (by norm_num) intervalIntegrable_const
    continuousOn_const (fun _ _ ↦ one_ne_zero) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
  have hrhs : ellipticMixedSolution (fun _ ↦ 1) (fun _ ↦ 0) 0 1 0 1 1 = 1 := by
    rw [ellipticMixedSolution_def, show integratedForce (fun _ ↦ 0) 1 1 = fun _ ↦ 1 from
      funext fun ξ ↦ integratedForce_zero 1 1 ξ]; norm_num
  rw [hrhs] at h1; norm_num at h1

/-- Discrete HM–AM equality witness on `Fin 2` for a constant positive vector. -/
theorem discreteHarmonicMean_eq_discreteArithmeticMean_witness :
    discreteHarmonicMean (Finset.univ : Finset (Fin 2)) (fun _ ↦ (3 : ℝ)) =
      discreteArithmeticMean (Finset.univ : Finset (Fin 2)) (fun _ ↦ (3 : ℝ)) := by
  rw [discreteHarmonicMean_const Finset.univ_nonempty (by norm_num),
    discreteArithmeticMean_const Finset.univ_nonempty]

/-- Discrete HM–AM strict-inequality witness on `Fin 2`: for `![1, 2]`, `HM = 4/3 < 3/2 = AM`. -/
theorem discreteHarmonicMean_lt_discreteArithmeticMean_witness :
    discreteHarmonicMean (Finset.univ : Finset (Fin 2)) ![1, 2] <
      discreteArithmeticMean (Finset.univ : Finset (Fin 2)) ![1, 2] := by
  rw [discreteHarmonicMean_def, discreteArithmeticMean_def]; simp [Fin.sum_univ_two]; norm_num

/-- Continuous HM–AM strict-inequality witness on `[0, 1]`: for `a(x) = (x + 1)^2`,
`harmonicAverageInterval a 0 1 = 2 < 7/3 = complianceAverageInterval a 0 1`. -/
theorem harmonicAverageInterval_lt_complianceAverageInterval_witness :
    harmonicAverageInterval (fun x ↦ (x + 1) ^ 2) 0 1 <
      complianceAverageInterval (fun x ↦ (x + 1) ^ 2) 0 1 := by
  have hAM : ∫ x in (0 : ℝ)..1, (x + 1) ^ 2 = 7 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := by
          simpa only [id_eq] using (hasDerivAt_id x).add_const 1
        convert ((h1.pow 3).div_const 3) using 1; ring)
      ((by fun_prop : Continuous fun x : ℝ ↦ (x + 1) ^ 2).intervalIntegrable 0 1)]; norm_num
  have hHM : ∫ x in (0 : ℝ)..1, ((x + 1) ^ 2)⁻¹ = 1 / 2 := by
    have hcont : ContinuousOn (fun x : ℝ ↦ ((x + 1) ^ 2)⁻¹) (Icc 0 1) :=
      (by fun_prop : Continuous fun x : ℝ ↦ (x + 1) ^ 2).continuousOn.inv₀ fun x hx ↦
        pow_ne_zero 2 (by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        have h1 : HasDerivAt (fun y : ℝ ↦ y + 1) 1 x := by
          simpa only [id_eq] using (hasDerivAt_id x).add_const 1
        convert ((h1.inv (by linarith [hx.1])).neg) using 1; field_simp)
      (hcont.mono (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)).subset).intervalIntegrable]; norm_num
  rw [harmonicAverageInterval_eq_div, complianceAverageInterval_eq_div, hAM, hHM]; norm_num

end TauCeti.PDE

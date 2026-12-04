/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarEuler.DiskBiotSavart
public import PaperLib.Analysis.PlanarEuler.OsgoodDiskFlow
public import PaperLib.Analysis.PlanarEuler.RegularizedFlow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Yudovich Flow Definitions, Uniqueness, and Classical PDE Bridge on the Tangent Unit Disk

Canonical solution predicates, Lagrangian transport, $L^1$–Osgood–Jensen uniqueness estimates, and
global uniqueness for 2D incompressible Euler vorticity solutions on the tangent unit disk
`diskUnit = Metric.ball Complex.I 1`.

Global existence via Marchioro–Pulvirenti Picard iteration and odd-vorticity half-disk invariance
build on this module in `PaperLib.Analysis.PlanarEuler.YudovichFlow`.

## Main declarations

* `PlanarEuler.IsClassicalDiskEulerVorticity`: classical vorticity PDE solution predicate on
  `diskUnit × (0, ∞)` with Biot–Savart velocity `diskBiotSavart (ω t)`.
* `PlanarEuler.IsYudovichDiskFlow`: coupled measure-preserving Lagrangian Yudovich flow predicate
  on `[0, ∞) × [0, ∞) × diskUnitClosed`.
* `PlanarEuler.IsYudovichDiskFlow.comp`, `PlanarEuler.IsYudovichDiskFlow.bijOn_diskUnitClosed`,
  `PlanarEuler.IsYudovichDiskFlow.diskBiotSavart_eq_lagrangian`: semigroup law, closed-disk
  bijectivity, and Lagrangian Biot–Savart representation.
* `PlanarEuler.exists_flow_of_isClassicalDiskEulerVorticity`: constructs the Lagrangian flow of
  any classical Euler vorticity solution and proves vorticity transport along characteristics.
* `PlanarEuler.yudovich_flow_unique`, `PlanarEuler.eq_of_isClassicalDiskEulerVorticity`: global
  Yudovich uniqueness via the $L^1$–Osgood–Jensen estimate for bounded measurable initial data.
* `PlanarEuler.yudovich_L1_step_bound`, `PlanarEuler.exists_delta_lagrangian_sub_lt`,
  `PlanarEuler.continuousOn_lagrangian_velocity`, `PlanarEuler.abs_avg_flow_diff_sub_le`,
  `PlanarEuler.integral_norm_flow_diff_le`: shared $L^1$–Osgood–Jensen and uniform Lagrangian
  velocity continuity estimates reused by the Picard existence construction.
-/

@[expose] public section

noncomputable section

namespace PlanarEuler

open Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Pointwise Real Topology

/-! ### 1. Canonical solution predicates -/

/-- A classical solution `ω` to the 2D incompressible Euler vorticity equation
`∂_t ω + u · ∇ω = 0` on `diskUnit × (0, ∞)` with initial data `ω₀` and Biot–Savart velocity
`u(t, x) = diskBiotSavart (ω t) x`. -/
def IsClassicalDiskEulerVorticity (ω₀ : ℂ → ℝ) (ω : ℝ → ℂ → ℝ) : Prop :=
  (∃ M ≥ 0, ∀ t ≥ 0, Measurable (ω t) ∧ ∀ x ∈ diskUnit, |ω t x| ≤ M) ∧
  ContinuousOn (Function.uncurry ω) (Set.Ici 0 ×ˢ diskUnit) ∧
  (∀ t > 0, ∀ x ∈ diskUnit, DifferentiableAt ℝ (Function.uncurry ω) (t, x)) ∧
  (∀ t > 0, ∀ x ∈ diskUnit,
    deriv (fun s ↦ ω s x) t + fderiv ℝ (ω t) x (diskBiotSavart (ω t) x) = 0) ∧
  (∀ x ∈ diskUnit, ω 0 x = ω₀ x)

/-- Defining equation for `PlanarEuler.IsClassicalDiskEulerVorticity`. -/
theorem isClassicalDiskEulerVorticity_def (ω₀ : ℂ → ℝ) (ω : ℝ → ℂ → ℝ) :
    IsClassicalDiskEulerVorticity ω₀ ω =
      ((∃ M ≥ 0, ∀ t ≥ 0, Measurable (ω t) ∧ ∀ x ∈ diskUnit, |ω t x| ≤ M) ∧
      ContinuousOn (Function.uncurry ω) (Set.Ici 0 ×ˢ diskUnit) ∧
      (∀ t > 0, ∀ x ∈ diskUnit, DifferentiableAt ℝ (Function.uncurry ω) (t, x)) ∧
      (∀ t > 0, ∀ x ∈ diskUnit,
        deriv (fun s ↦ ω s x) t + fderiv ℝ (ω t) x (diskBiotSavart (ω t) x) = 0) ∧
      (∀ x ∈ diskUnit, ω 0 x = ω₀ x)) := rfl

/-- Equivalence characterization for `PlanarEuler.IsClassicalDiskEulerVorticity`. -/
@[grind =] theorem isClassicalDiskEulerVorticity_iff {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ} :
    IsClassicalDiskEulerVorticity ω₀ ω ↔
      (∃ M ≥ 0, ∀ t ≥ 0, Measurable (ω t) ∧ ∀ x ∈ diskUnit, |ω t x| ≤ M) ∧
      ContinuousOn (Function.uncurry ω) (Set.Ici 0 ×ˢ diskUnit) ∧
      (∀ t > 0, ∀ x ∈ diskUnit, DifferentiableAt ℝ (Function.uncurry ω) (t, x)) ∧
      (∀ t > 0, ∀ x ∈ diskUnit,
        deriv (fun s ↦ ω s x) t + fderiv ℝ (ω t) x (diskBiotSavart (ω t) x) = 0) ∧
      (∀ x ∈ diskUnit, ω 0 x = ω₀ x) := Iff.rfl

/-- A global measure-preserving Lagrangian Yudovich flow `Φ` on `[0, ∞)` for the 2D Euler
vorticity equation on `diskUnit` with initial vorticity `ω₀`. -/
def IsYudovichDiskFlow (ω₀ : ℂ → ℝ) (Φ : ℝ → ℝ → ℂ → ℂ) : Prop :=
  (∀ s ≥ 0, ∀ t ≥ 0, Set.MapsTo (Φ s t) diskUnitClosed diskUnitClosed) ∧
  (∀ s ≥ 0, ∀ x ∈ diskUnitClosed, Φ s s x = x) ∧
  (∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnitClosed,
    HasDerivAt (fun τ ↦ Φ s τ x) (diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) (Φ s t x)) t) ∧
  ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2)
    ((Set.Ici 0 ×ˢ Set.Ici 0) ×ˢ diskUnitClosed) ∧
  (∀ s ≥ 0, ∀ t ≥ 0,
    MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit))

/-- Defining equation for `PlanarEuler.IsYudovichDiskFlow`. -/
theorem isYudovichDiskFlow_def (ω₀ : ℂ → ℝ) (Φ : ℝ → ℝ → ℂ → ℂ) :
    IsYudovichDiskFlow ω₀ Φ =
      ((∀ s ≥ 0, ∀ t ≥ 0, Set.MapsTo (Φ s t) diskUnitClosed diskUnitClosed) ∧
      (∀ s ≥ 0, ∀ x ∈ diskUnitClosed, Φ s s x = x) ∧
      (∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnitClosed,
        HasDerivAt (fun τ ↦ Φ s τ x) (diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) (Φ s t x)) t) ∧
      ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2)
        ((Set.Ici 0 ×ˢ Set.Ici 0) ×ˢ diskUnitClosed) ∧
      (∀ s ≥ 0, ∀ t ≥ 0,
        MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit))) := rfl

/-- Equivalence characterization for `PlanarEuler.IsYudovichDiskFlow`. -/
@[grind =] theorem isYudovichDiskFlow_iff {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} :
    IsYudovichDiskFlow ω₀ Φ ↔
      (∀ s ≥ 0, ∀ t ≥ 0, Set.MapsTo (Φ s t) diskUnitClosed diskUnitClosed) ∧
      (∀ s ≥ 0, ∀ x ∈ diskUnitClosed, Φ s s x = x) ∧
      (∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnitClosed,
        HasDerivAt (fun τ ↦ Φ s τ x) (diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) (Φ s t x)) t) ∧
      ContinuousOn (fun p : (ℝ × ℝ) × ℂ ↦ Φ p.1.1 p.1.2 p.2)
        ((Set.Ici 0 ×ˢ Set.Ici 0) ×ˢ diskUnitClosed) ∧
      (∀ s ≥ 0, ∀ t ≥ 0,
        MeasurePreserving (Φ s t) (volume.restrict diskUnit) (volume.restrict diskUnit)) := Iff.rfl

/-! ### 2. Shared measure, Biot–Savart, and Osgood helper lemmas -/

private lemma volume_ball_complex (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.ball x ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
  rw [InnerProductSpace.volume_ball]
  simp only [Complex.finrank_real_complex, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num, Real.sq_sqrt Real.pi_pos.le,
    mul_one, div_one, ENNReal.ofReal_mul Real.pi_pos.le, ← ENNReal.ofReal_pow hρ, mul_comm]

/-- The Lebesgue measure of the tangent unit disk `diskUnit` equals `Real.pi`. -/
theorem volume_diskUnit_eq_pi : volume diskUnit = ENNReal.ofReal Real.pi := by
  simpa [diskUnit_def] using volume_ball_complex Complex.I zero_le_one

private lemma volume_diskUnit_ne_top : volume diskUnit ≠ ⊤ := by
  rw [volume_diskUnit_eq_pi]; exact ENNReal.ofReal_lt_top.ne

private lemma integrableOn_diskUnit_of_bound {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {C : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict diskUnit)) (hbd : ∀ x ∈ diskUnit, ‖f x‖ ≤ C) :
    IntegrableOn f diskUnit volume :=
  (integrableOn_const volume_diskUnit_ne_top (C := C)).mono' hf
    (ae_restrict_of_forall_mem measurableSet_diskUnit hbd)

/-- Area average bound on `diskUnit` for an integrable function bounded pointwise by `C`. -/
theorem avg_diskUnit_le_of_le {f : ℂ → ℝ} {C : ℝ} (hf : IntegrableOn f diskUnit volume)
    (hbd : ∀ x ∈ diskUnit, f x ≤ C) : Real.pi⁻¹ * ∫ x in diskUnit, f x ≤ C := by
  have hle : ∫ x in diskUnit, f x ≤ Real.pi * C := by
    simpa only [setIntegral_const, smul_eq_mul, Measure.real, volume_diskUnit_eq_pi,
      ENNReal.toReal_ofReal Real.pi_pos.le] using
      setIntegral_mono_on hf (integrableOn_const volume_diskUnit_ne_top) measurableSet_diskUnit hbd
  exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- A measure-preserving map on `diskUnit` maps almost every point of `diskUnit` into `diskUnit`. -/
theorem ae_mem_diskUnit_of_measurePreserving {f : ℂ → ℂ}
    (hf : MeasurePreserving f (volume.restrict diskUnit) (volume.restrict diskUnit)) :
    ∀ᵐ z ∂volume.restrict diskUnit, f z ∈ diskUnit := by
  rw [ae_iff, show {a : ℂ | ¬f a ∈ diskUnit} = f ⁻¹' diskUnitᶜ from rfl,
    hf.measure_preimage measurableSet_diskUnit.compl.nullMeasurableSet,
    Measure.restrict_apply' measurableSet_diskUnit, Set.compl_inter_self, measure_empty]

/-- Almost-everywhere agreement of vorticities on `diskUnit` implies equal Biot–Savart velocities.
-/
theorem diskBiotSavart_congr_ae {ω₁ ω₂ : ℂ → ℝ}
    (h : ∀ᵐ y ∂volume.restrict diskUnit, ω₁ y = ω₂ y) (x : ℂ) :
    diskBiotSavart ω₁ x = diskBiotSavart ω₂ x := by
  rw [diskBiotSavart_def, diskBiotSavart_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Extending a vorticity bounded by `M ≥ 0` on `diskUnit` by zero outside `diskUnit` preserves
the global bound `|y| ≤ M`. -/
theorem abs_indicator_diskUnit_le {ω₀ : ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) (y : ℂ) : |diskUnit.indicator ω₀ y| ≤ M := by
  by_cases hy : y ∈ diskUnit <;> [simp [hy, hωb]; simp [hy, hM]]

/-- Replacing `ω₀` by `diskUnit.indicator ω₀` does not change `diskBiotSavart (ω₀ ∘ g)` for a
measure-preserving map `g` on `diskUnit`. -/
theorem diskBiotSavart_comp_eq_indicator {ω₀ : ℂ → ℝ} {g : ℂ → ℂ}
    (hg : MeasurePreserving g (volume.restrict diskUnit) (volume.restrict diskUnit)) :
    diskBiotSavart (fun y ↦ ω₀ (g y)) = diskBiotSavart (fun y ↦ diskUnit.indicator ω₀ (g y)) :=
  funext fun x ↦ diskBiotSavart_congr_ae
    ((ae_mem_diskUnit_of_measurePreserving hg).mono fun _ hy ↦ (Set.indicator_of_mem hy _).symm) x

/-- `IsYudovichDiskFlow` depends only on the values of `ω₀` inside `diskUnit`. -/
theorem isYudovichDiskFlow_indicator_iff {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} :
    IsYudovichDiskFlow (diskUnit.indicator ω₀) Φ ↔ IsYudovichDiskFlow ω₀ Φ :=
  ⟨fun hΦ ↦ ⟨hΦ.1, hΦ.2.1, fun s hs t ht x hx ↦ by
      have hd := hΦ.2.2.1 s hs t ht x hx
      rwa [← congr_fun (diskBiotSavart_comp_eq_indicator (hΦ.2.2.2.2 t ht 0 le_rfl)) _] at hd,
    hΦ.2.2.2.1, hΦ.2.2.2.2⟩,
   fun hΦ ↦ ⟨hΦ.1, hΦ.2.1, fun s hs t ht x hx ↦ by
      have hd := hΦ.2.2.1 s hs t ht x hx
      rwa [congr_fun (diskBiotSavart_comp_eq_indicator (hΦ.2.2.2.2 t ht 0 le_rfl)) _] at hd,
    hΦ.2.2.2.1, hΦ.2.2.2.2⟩⟩

/-- Uniform `logLipModulus` estimate for `diskBiotSavart ω` on `closedBall Complex.I 1`. -/
theorem diskBiotSavart_logLip_bound {ω : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M)
    {x₁ x₂ : ℂ} (hx₁ : x₁ ∈ closedBall Complex.I 1) (hx₂ : x₂ ∈ closedBall Complex.I 1) :
    ‖diskBiotSavart ω x₁ - diskBiotSavart ω x₂‖ ≤ 64 * M * logLipModulus ‖x₁ - x₂‖ := by
  by_cases h : x₁ = x₂
  · simp [h]
  · have h1 := norm_diskBiotSavart_sub_le hM hωm hωb
      (diskUnitClosed_def.symm ▸ hx₁) (diskUnitClosed_def.symm ▸ hx₂) h
    have h2 := mul_two_sub_log_min_le_logLipModulus (norm_pos_iff.mpr (sub_ne_zero.mpr h))
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 32 * M by positivity)]

private lemma measurable_diskBiotSavartKernel_uncurry :
    Measurable (fun p : ℂ × ℂ ↦ diskBiotSavartKernel p.1 p.2) := by
  rw [show (fun p : ℂ × ℂ ↦ diskBiotSavartKernel p.1 p.2) = fun p ↦
      -((Complex.I / (2 * Real.pi : ℂ)) * ((starRingEnd ℂ (p.1 - p.2))⁻¹ -
        (p.2 - Complex.I) / ((p.2 - Complex.I) * starRingEnd ℂ (p.1 - Complex.I) - 1))) from
    funext fun p ↦ diskBiotSavartKernel_def p.1 p.2]
  exact (measurable_const.mul
    (((Complex.continuous_conj.measurable.comp (measurable_fst.sub measurable_snd)).inv).sub
      ((measurable_snd.sub measurable_const).div
        (((measurable_snd.sub measurable_const).mul
          (Complex.continuous_conj.measurable.comp (measurable_fst.sub measurable_const))).sub
          measurable_const)))).neg

/-- Diameter bound on `diskUnitClosed`: any two points in `diskUnitClosed` are at distance `≤ 2`. -/
theorem norm_sub_le_two_of_mem_diskUnitClosed {x y : ℂ}
    (hx : x ∈ diskUnitClosed) (hy : y ∈ diskUnitClosed) : ‖x - y‖ ≤ 2 := by
  have h : ‖x - y‖ ≤ ‖x - Complex.I‖ + ‖y - Complex.I‖ := by
    simpa only [sub_sub_sub_cancel_right] using norm_sub_le (x - Complex.I) (y - Complex.I)
  linarith [mem_diskUnitClosed_iff.mp hx, mem_diskUnitClosed_iff.mp hy]

/-- Integrability of `y ↦ (ω y : ℂ) * diskBiotSavartKernel x y` on `diskUnit`. -/
theorem integrableOn_vorticity_mul_kernel {ω : ℂ → ℝ} {M : ℝ}
    (hωm : Measurable ω) (hωb : ∀ y ∈ diskUnit, |ω y| ≤ M) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    IntegrableOn (fun y ↦ (ω y : ℂ) * diskBiotSavartKernel x y) diskUnit volume :=
  ((integrableOn_diskBiotSavartKernel x hx).norm.const_mul M).mono'
    ((Complex.continuous_ofReal.measurable.comp hωm).aestronglyMeasurable.mul
      (integrableOn_diskBiotSavartKernel x hx).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_diskUnit fun y hy ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hωb y hy) (norm_nonneg _))

private lemma integrableOn_lagrangianKernel_comp {g : ℂ → ℂ}
    (hg_mp : MeasurePreserving g (volume.restrict diskUnit) (volume.restrict diskUnit))
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    IntegrableOn (fun z ↦ diskBiotSavartKernel x (g z)) diskUnit volume :=
  (show Integrable (fun y ↦ diskBiotSavartKernel x y) ((volume.restrict diskUnit).map g) by
    rw [hg_mp.map_eq]; exact integrableOn_diskBiotSavartKernel x hx).comp_aemeasurable
    hg_mp.measurable.aemeasurable

private lemma integrableOn_vorticity_mul_lagrangianKernel {ω₀ : ℂ → ℝ} {g : ℂ → ℂ} {M : ℝ}
    (hωm : Measurable ω₀) (hωb : ∀ z, |ω₀ z| ≤ M)
    (hg_mp : MeasurePreserving g (volume.restrict diskUnit) (volume.restrict diskUnit))
    {x : ℂ} (hx : x ∈ diskUnitClosed) :
    IntegrableOn (fun z ↦ (ω₀ z : ℂ) * diskBiotSavartKernel x (g z)) diskUnit volume :=
  ((integrableOn_lagrangianKernel_comp hg_mp hx).norm.const_mul M).mono'
    ((Complex.continuous_ofReal.measurable.comp hωm).aestronglyMeasurable.mul
      (integrableOn_lagrangianKernel_comp hg_mp hx).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_diskUnit fun z _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hωb z) (norm_nonneg _))

private lemma integrableOn_norm_diskBiotSavart_sub {ω₁ ω₂ : ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hω₁m : Measurable ω₁) (hω₁b : ∀ y, |ω₁ y| ≤ M)
    (hω₂m : Measurable ω₂) (hω₂b : ∀ y, |ω₂ y| ≤ M) :
    IntegrableOn (fun w ↦ ‖diskBiotSavart ω₁ w - diskBiotSavart ω₂ w‖) diskUnit volume :=
  integrableOn_diskUnit_of_bound (C := 8 * M)
    ((((continuousOn_diskBiotSavart hM hω₁m (fun _ _ ↦ hω₁b _)).sub
      (continuousOn_diskBiotSavart hM hω₂m (fun _ _ ↦ hω₂b _))).norm.mono
      diskUnit_subset_diskUnitClosed).aestronglyMeasurable measurableSet_diskUnit) fun w hw ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le (diskBiotSavart ω₁ w) (diskBiotSavart ω₂ w),
      norm_diskBiotSavart_le hM hω₁m (fun _ _ ↦ hω₁b _) (diskUnit_subset_diskUnitClosed hw),
      norm_diskBiotSavart_le hM hω₂m (fun _ _ ↦ hω₂b _) (diskUnit_subset_diskUnitClosed hw)]

private lemma exists_mul_logLipModulus_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Icc (0 : ℝ) δ, C * logLipModulus r < ε := by
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp
    ((continuous_const.mul continuous_logLipModulus :
      Continuous fun r : ℝ ↦ C * logLipModulus r).continuousAt (x := 0)) ε hε
  refine ⟨δ / 2, half_pos hδ, fun r hr ↦ ?_⟩
  have h := hδs (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; exact hr.2.trans_lt (half_lt_self hδ))
  rwa [Pi.mul_apply, Pi.mul_apply, logLipModulus_zero, mul_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hC (logLipModulus_nonneg _))] at h

private lemma continuousOn_uncurry_diskBiotSavart_of_continuous {ω : ℝ → ℂ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : ∀ t, Measurable (ω t)) (hωb : ∀ t, ∀ y ∈ diskUnit, |ω t y| ≤ M)
    (hωc : ∀ y ∈ diskUnit, Continuous (fun t ↦ ω t y)) :
    ContinuousOn (uncurry fun t x ↦ diskBiotSavart (ω t) x) (univ ×ˢ closedBall Complex.I 1) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨-, hx₀⟩ ε hε
  have ht_cont : Continuous (fun t ↦ diskBiotSavart (ω t) x₀) := by
    rw [show (fun t ↦ diskBiotSavart (ω t) x₀) =
        fun t ↦ ∫ y in diskUnit, (ω t y : ℂ) * diskBiotSavartKernel x₀ y from
      funext fun t ↦ diskBiotSavart_def (ω t) x₀]
    refine continuous_of_dominated (bound := fun y ↦ M * ‖diskBiotSavartKernel x₀ y‖)
      (fun t ↦ (integrableOn_vorticity_mul_kernel (hωm t) (hωb t)
        (diskUnitClosed_def.symm ▸ hx₀)).aestronglyMeasurable)
      (fun t ↦ ae_restrict_of_forall_mem measurableSet_diskUnit fun y hy ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hωb t y hy) (norm_nonneg _))
      ((integrableOn_diskBiotSavartKernel x₀ (diskUnitClosed_def.symm ▸ hx₀)).norm.const_mul M)
      (ae_restrict_of_forall_mem measurableSet_diskUnit fun y hy ↦
        (Complex.continuous_ofReal.comp (hωc y hy)).mul continuous_const)
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ :=
    Metric.continuousAt_iff.mp (ht_cont.continuousAt (x := t₀)) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := exists_mul_logLipModulus_lt (C := 64 * M) (by positivity) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩; rintro ⟨t, x⟩ ⟨-, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist; rw [dist_eq_norm]; dsimp only [uncurry]
  have h1 := (diskBiotSavart_logLip_bound hM (hωm t) (hωb t) hx hx₀).trans_lt
    (hδ₂s _ ⟨norm_nonneg _, (dist_eq_norm x x₀ ▸ hdist.2).le.trans (min_le_right _ _)⟩)
  have h2 : ‖diskBiotSavart (ω t) x₀ - diskBiotSavart (ω t₀) x₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ₁s (hdist.1.trans_le (min_le_left _ _))
  linarith [norm_sub_le_norm_sub_add_norm_sub
    (diskBiotSavart (ω t) x) (diskBiotSavart (ω t) x₀) (diskBiotSavart (ω t₀) x₀)]

/-- Integrability of `x ↦ ‖a x - b x‖` on `diskUnit` for measurable self-maps of
`diskUnitClosed`. -/
theorem integrableOn_norm_sub_diskUnit {a b : ℂ → ℂ}
    (ha_m : MapsTo a diskUnitClosed diskUnitClosed) (hb_m : MapsTo b diskUnitClosed diskUnitClosed)
    (ha : Measurable a) (hb : Measurable b) :
    IntegrableOn (fun x ↦ ‖a x - b x‖) diskUnit volume :=
  integrableOn_diskUnit_of_bound (C := 2) (ha.sub hb).norm.aestronglyMeasurable fun _ hx ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_sub_le_two_of_mem_diskUnitClosed (ha_m (diskUnit_subset_diskUnitClosed hx))
      (hb_m (diskUnit_subset_diskUnitClosed hx))

/-- Any globally Lipschitz real function is continuous. -/
theorem continuous_of_lip {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ C * |t₁ - t₂|) : Continuous f :=
  Metric.continuous_iff.mpr fun t₀ ε hε ↦ ⟨ε / (C + 1), by positivity, fun t ht ↦ by
    rw [Real.dist_eq] at ht ⊢
    have h2 : C * |t - t₀| < (C + 1) * (ε / (C + 1)) :=
      (mul_le_mul_of_nonneg_left ht.le hC).trans_lt
        (mul_lt_mul_of_pos_right (by linarith) (by positivity))
    rw [mul_div_cancel₀ _ (by positivity)] at h2; linarith [hf t t₀]⟩

/-- Direction sign `d = if 0 ≤ t then 1 else -1` parametrizing `uIcc 0 t` from `[0, |t|]`. -/
theorem dirSign_spec (t : ℝ) :
    let d : ℝ := if 0 ≤ t then 1 else -1
    |d| = 1 ∧ d * |t| = t ∧ ∀ r ∈ Icc (0 : ℝ) |t|, d * r ∈ uIcc 0 t := by
  intro d; refine ⟨by dsimp only [d]; split_ifs <;> norm_num, ?_, fun r hr ↦ ?_⟩
  · dsimp only [d]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
      (rw [abs_of_neg (not_le.mp h)]; ring)]
  · dsimp only [d]; split_ifs with h
    · rw [uIcc_of_le h, one_mul]; rwa [abs_of_nonneg h] at hr
    · rw [uIcc_of_ge (not_le.mp h).le]; rw [abs_of_neg (not_le.mp h)] at hr
      exact ⟨by linarith [hr.2], by linarith [hr.1]⟩

/-! ### 3. Structural properties of `IsYudovichDiskFlow` and classical PDE bridge -/

private lemma eq_of_hasDerivAt_diskUnitClosed_Ici {v : ℝ → ℂ → ℂ} {x y : ℝ → ℂ} {L t₁ t₂ : ℝ}
    (hL : 0 ≤ L) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hv : ∀ t ≥ 0, ∀ p ∈ diskUnitClosed, ∀ q ∈ diskUnitClosed,
      ‖v t p - v t q‖ ≤ L * logLipModulus ‖p - q‖)
    (hx : ∀ t ≥ 0, HasDerivAt x (v t (x t)) t) (hxs : ∀ t ≥ 0, x t ∈ diskUnitClosed)
    (hy : ∀ t ≥ 0, HasDerivAt y (v t (y t)) t) (hys : ∀ t ≥ 0, y t ∈ diskUnitClosed)
    (hinit : x t₁ = y t₁) : x t₂ = y t₂ := by
  rcases le_total t₁ t₂ with hle | hle
  · exact ODE.solution_unique_of_osgood (s := fun _ ↦ diskUnitClosed) (β := fun _ ↦ L)
      isOsgoodModulus_logLipModulus continuousOn_const (fun _ _ ↦ hL)
      (fun t ht p hp q hq ↦ hv t (ht₁.trans ht.1) p hp q hq)
      (fun t ht ↦ (hx t (ht₁.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hx t (ht₁.trans ht.1)).hasDerivWithinAt) (fun t ht ↦ hxs t (ht₁.trans ht.1))
      (fun t ht ↦ (hy t (ht₁.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hy t (ht₁.trans ht.1)).hasDerivWithinAt) (fun t ht ↦ hys t (ht₁.trans ht.1))
      hinit ⟨hle, le_rfl⟩
  · have hnn (τ : ℝ) (hτ : τ ∈ Icc (-t₁) (-t₂)) : 0 ≤ -τ := by linarith [hτ.2]
    have hrx (τ : ℝ) (hτ : τ ∈ Icc (-t₁) (-t₂)) :
        HasDerivAt (fun r ↦ x (-r)) (-v (-τ) (x (-τ))) τ := by
      simpa [Function.comp_def] using (hx (-τ) (hnn τ hτ)).scomp τ (hasDerivAt_neg τ)
    have hry (τ : ℝ) (hτ : τ ∈ Icc (-t₁) (-t₂)) :
        HasDerivAt (fun r ↦ y (-r)) (-v (-τ) (y (-τ))) τ := by
      simpa [Function.comp_def] using (hy (-τ) (hnn τ hτ)).scomp τ (hasDerivAt_neg τ)
    have heq := ODE.solution_unique_of_osgood (v := fun r p ↦ -v (-r) p)
      (s := fun _ ↦ diskUnitClosed) (x := fun r ↦ x (-r)) (y := fun r ↦ y (-r)) (β := fun _ ↦ L)
      (a := -t₁) (b := -t₂) isOsgoodModulus_logLipModulus continuousOn_const (fun _ _ ↦ hL)
      (fun τ hτ p hp q hq ↦ by
        simpa only [neg_sub_neg, norm_sub_rev] using
          hv (-τ) (hnn τ (Ico_subset_Icc_self hτ)) q hq p hp)
      (fun τ hτ ↦ (hrx τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hrx τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hxs (-τ) (hnn τ (Ico_subset_Icc_self hτ)))
      (fun τ hτ ↦ (hry τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hry τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt)
      (fun τ hτ ↦ hys (-τ) (hnn τ (Ico_subset_Icc_self hτ)))
      (by simp [hinit]) ⟨neg_le_neg hle, le_rfl⟩
    simpa only [neg_neg] using heq

/-- Semigroup law for any `IsYudovichDiskFlow` with bounded measurable initial vorticity. -/
theorem IsYudovichDiskFlow.comp {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {s t₁ t₂ : ℝ} (hs : 0 ≤ s) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    {x : ℂ} (hx : x ∈ diskUnitClosed) : Φ t₁ t₂ (Φ s t₁ x) = Φ s t₂ x := by
  have hΦi := isYudovichDiskFlow_indicator_iff.mpr hΦ
  exact eq_of_hasDerivAt_diskUnitClosed_Ici (L := 64 * M) (by positivity) ht₁ ht₂
    (fun t ht _ hp _ hq ↦ diskBiotSavart_logLip_bound hM
      ((hωm.indicator measurableSet_diskUnit).comp (hΦi.2.2.2.2 t ht 0 le_rfl).measurable)
      (fun _ _ ↦ abs_indicator_diskUnit_le hM hωb _)
      (diskUnitClosed_def ▸ hp) (diskUnitClosed_def ▸ hq))
    (fun t ht ↦ hΦi.2.2.1 t₁ ht₁ t ht _ (hΦi.1 s hs t₁ ht₁ hx))
    (fun t ht ↦ hΦi.1 t₁ ht₁ t ht (hΦi.1 s hs t₁ ht₁ hx))
    (fun t ht ↦ hΦi.2.2.1 s hs t ht x hx) (fun t ht ↦ hΦi.1 s hs t ht hx)
    (hΦi.2.1 t₁ ht₁ _ (hΦi.1 s hs t₁ ht₁ hx))

private lemma IsYudovichDiskFlow.inv_zero {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z ∈ diskUnit) :
    Φ t 0 (Φ 0 t z) = z := by
  rw [hΦ.comp hM hωm hωb le_rfl ht le_rfl (diskUnit_subset_diskUnitClosed hz),
    hΦ.2.1 0 le_rfl z (diskUnit_subset_diskUnitClosed hz)]

/-- Bijectivity of `Φ s t` on `diskUnitClosed` for any `IsYudovichDiskFlow`. -/
theorem IsYudovichDiskFlow.bijOn_diskUnitClosed {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Set.BijOn (Φ s t) diskUnitClosed diskUnitClosed :=
  ⟨hΦ.1 s hs t ht, fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h := congr_arg (Φ t s) heq
    rwa [hΦ.comp hM hωm hωb hs ht hs hx₁, hΦ.comp hM hωm hωb hs ht hs hx₂,
      hΦ.2.1 s hs x₁ hx₁, hΦ.2.1 s hs x₂ hx₂] at h,
    fun y hy ↦ ⟨Φ t s y, hΦ.1 t ht s hs hy,
      by rw [hΦ.comp hM hωm hωb ht hs ht hy, hΦ.2.1 t ht y hy]⟩⟩

private lemma diskBiotSavart_eq_lagrangian_aux {ω₀ : ℂ → ℝ} {g gInv : ℂ → ℂ} {M : ℝ}
    (hωm : Measurable ω₀) (hωb : ∀ y, |ω₀ y| ≤ M)
    (hg_mp : MeasurePreserving g (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hgInv_mp : MeasurePreserving gInv (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hinv : ∀ z ∈ diskUnit, gInv (g z) = z) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    diskBiotSavart (fun y ↦ ω₀ (gInv y)) x =
      ∫ z in diskUnit, (ω₀ z : ℂ) * diskBiotSavartKernel x (g z) := by
  rw [diskBiotSavart_def]
  let f : ℂ → ℂ := fun y ↦ (ω₀ (gInv y) : ℂ) * diskBiotSavartKernel x y
  have hchg : ∫ y in diskUnit, f y = ∫ z in diskUnit, f (g z) := by
    conv_lhs => rw [← hg_mp.map_eq]
    rw [integral_map hg_mp.measurable.aemeasurable (hg_mp.map_eq.symm ▸
      (integrableOn_vorticity_mul_kernel (hωm.comp hgInv_mp.measurable)
        (fun _ _ ↦ hωb _) hx).aestronglyMeasurable)]
  change ∫ y in diskUnit, f y = _; rw [hchg]
  exact setIntegral_congr_fun measurableSet_diskUnit fun z hz ↦ by dsimp only [f]; rw [hinv z hz]

/-- Lagrangian change-of-variables formula for the Biot–Savart velocity of a Yudovich flow. -/
theorem IsYudovichDiskFlow.diskBiotSavart_eq_lagrangian {ω₀ : ℂ → ℝ} {Φ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hΦ : IsYudovichDiskFlow ω₀ Φ) (hM : 0 ≤ M) (hωm : Measurable ω₀)
    (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M) {t : ℝ} (ht : 0 ≤ t) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) x =
      ∫ z in diskUnit, (ω₀ z : ℂ) * diskBiotSavartKernel x (Φ 0 t z) := by
  rw [diskBiotSavart_comp_eq_indicator (hΦ.2.2.2.2 t ht 0 le_rfl),
    diskBiotSavart_eq_lagrangian_aux (hωm.indicator measurableSet_diskUnit)
      (abs_indicator_diskUnit_le hM hωb) (hΦ.2.2.2.2 0 le_rfl t ht) (hΦ.2.2.2.2 t ht 0 le_rfl)
      (fun _ hz ↦ hΦ.inv_zero hM hωm hωb ht hz) hx]
  exact setIntegral_congr_fun measurableSet_diskUnit fun _ hz ↦ by rw [Set.indicator_of_mem hz]

private lemma measurePreserving_osgoodBallFlow_diskBiotSavart {ω : ℝ → ℂ → ℝ}
    (hωm : ∀ t, Measurable (ω t))
    (hωb : ∀ a b : ℝ, ∃ M ≥ 0, ∀ t ∈ Icc a b, ∀ y ∈ diskUnit, |ω t y| ≤ M)
    (hv_cont : ContinuousOn (uncurry fun t x ↦ diskBiotSavart (ω t) x)
      (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖diskBiotSavart (ω t) x - diskBiotSavart (ω t) y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 →
      inner ℝ (diskBiotSavart (ω t) y) (y - Complex.I) = 0) (s t : ℝ) :
    MeasurePreserving (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s t)
      (volume.restrict diskUnit) (volume.restrict diskUnit) := by
  have heq : diskBiotSavart = PaperLib.Analysis.PlanarEuler.ballBiotSavart Complex.I 1 := by
    ext ω' x
    simp [diskBiotSavart_def, diskUnit_def, PaperLib.Analysis.PlanarEuler.ballBiotSavart_def,
      diskBiotSavartKernel_def, PaperLib.Analysis.PlanarEuler.ballBiotSavartKernel_def]
  suffices ∀ (v : ℝ → ℂ → ℂ) (hvc : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
      (hvl : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ x ∈ closedBall Complex.I 1,
        ∀ y ∈ closedBall Complex.I 1, ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
      (hvt : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0),
      v = (fun t x ↦ PaperLib.Analysis.PlanarEuler.ballBiotSavart Complex.I 1 (ω t) x) →
      MeasurePreserving (osgoodBallFlow zero_lt_one hvc hvl hvt s t)
        (volume.restrict diskUnit) (volume.restrict diskUnit) from
    this _ hv_cont hv_lip hv_tan (by ext t x; exact congr_fun (congr_fun heq (ω t)) x)
  rintro v hvc hvl hvt rfl
  simpa only [diskUnit_def] using
    PaperLib.Analysis.PlanarEuler.measurePreserving_osgoodBallFlow_ballBiotSavart zero_lt_one
      (fun t ↦ (hωm t).aestronglyMeasurable)
      (fun a b ↦ let ⟨M, hM, hb⟩ := hωb a b; ⟨M, hM, fun t ht ↦
        ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ hb t ht y (diskUnit_def ▸ hy)⟩)
      hvc hvl hvt s t

/-- Every classical 2D Euler vorticity solution on `diskUnit × [0, ∞)` induces a global
measure-preserving Yudovich flow along which vorticity is transported identically. -/
theorem exists_flow_of_isClassicalDiskEulerVorticity {ω₀ : ℂ → ℝ} {ω : ℝ → ℂ → ℝ}
    (hω : IsClassicalDiskEulerVorticity ω₀ ω) :
    ∃ Φ : ℝ → ℝ → ℂ → ℂ, IsYudovichDiskFlow ω₀ Φ ∧
      (∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnit, Φ s t x ∈ diskUnit) ∧
      (∀ t ≥ 0, ∀ x ∈ diskUnit, ω t (Φ 0 t x) = ω₀ x) ∧
      (∀ t ≥ 0, ∀ x ∈ diskUnit, ω t x = ω₀ (Φ t 0 x)) := by
  obtain ⟨⟨M, hM, hMb⟩, hcont, hdiff, hpde, hinit⟩ := hω
  let ωExt : ℝ → ℂ → ℝ := fun t x ↦ ω (max t 0) x
  let u : ℝ → ℂ → ℂ := fun t x ↦ diskBiotSavart (ωExt t) x
  have hωExt_m : ∀ t, Measurable (ωExt t) := fun t ↦ (hMb (max t 0) (le_max_right t 0)).1
  have hωExt_b : ∀ t, ∀ y ∈ diskUnit, |ωExt t y| ≤ M :=
    fun t y hy ↦ (hMb (max t 0) (le_max_right t 0)).2 y hy
  have hu_cont : ContinuousOn (uncurry u) (univ ×ˢ closedBall Complex.I 1) :=
    continuousOn_uncurry_diskBiotSavart_of_continuous hM hωExt_m hωExt_b fun y hy ↦
      hcont.comp_continuous ((continuous_id.max continuous_const).prodMk continuous_const)
        fun t ↦ ⟨le_max_right t 0, hy⟩
  have hu_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖u t x - u t y‖ ≤ L * logLipModulus ‖x - y‖ := fun _ _ ↦
    ⟨64 * M, by positivity, fun t _ _ hx _ hy ↦
      diskBiotSavart_logLip_bound hM (hωExt_m t) (hωExt_b t) hx hy⟩
  have hu_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (u t y) (y - Complex.I) = 0 :=
    fun t _ hy ↦ inner_diskBiotSavart_boundary (hωExt_m t) (hωExt_b t) hy
  let Φ : ℝ → ℝ → ℂ → ℂ := osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan
  have hΦ_ball : ∀ s t, ∀ x ∈ diskUnit, Φ s t x ∈ diskUnit := fun s t _ hx ↦
    diskUnit_def.symm ▸
      osgoodBallFlow_mem_ball zero_lt_one hu_cont hu_lip hu_tan s t (diskUnit_def ▸ hx)
  have htrans : ∀ t ≥ 0, ∀ x ∈ diskUnit, ω t (Φ 0 t x) = ω₀ x := fun t ht x hx ↦ by
    have hx_cb : x ∈ closedBall Complex.I 1 :=
      diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hx
    let g : ℝ → ℝ := fun τ ↦ ω τ (Φ 0 τ x)
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      hcont.comp (continuousOn_id.prodMk
        ((continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan).comp
          (((continuous_const (y := (0 : ℝ))).prodMk continuous_id).prodMk
            continuous_const).continuousOn fun _ _ ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx_cb⟩))
        fun τ hτ ↦ ⟨hτ.1, hΦ_ball 0 τ x hx⟩
    have hg_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt g 0 τ := fun τ hτ ↦ by
      have hΦτ := hΦ_ball 0 τ x hx; have hfd := (hdiff τ hτ.1 (Φ 0 τ x) hΦτ).hasFDerivAt
      have hcomp : HasDerivAt g (fderiv ℝ (uncurry ω) (τ, Φ 0 τ x) (1, u τ (Φ 0 τ x))) τ := by
        simpa only [g, Function.comp_def, uncurry, id_eq, Φ] using hfd.comp_hasDerivAt τ
          (HasDerivAt.prodMk (hasDerivAt_id τ)
            (osgoodBallFlow_hasDerivAt zero_lt_one hu_cont hu_lip hu_tan 0 τ hx_cb))
      have ht_part : fderiv ℝ (uncurry ω) (τ, Φ 0 τ x) (1, 0) =
          deriv (fun s ↦ ω s (Φ 0 τ x)) τ := by
        simpa only [Function.comp_def, uncurry, id_eq] using
          (hfd.comp_hasDerivAt τ
            (HasDerivAt.prodMk (hasDerivAt_id τ) (hasDerivAt_const τ (Φ 0 τ x)))).deriv.symm
      have hx_part : fderiv ℝ (uncurry ω) (τ, Φ 0 τ x) (0, u τ (Φ 0 τ x)) =
          fderiv ℝ (ω τ) (Φ 0 τ x) (u τ (Φ 0 τ x)) := by
        have h3 := hfd.comp (Φ 0 τ x)
          ((hasFDerivAt_const (τ : ℝ) (Φ 0 τ x)).prodMk (hasFDerivAt_id (Φ 0 τ x)))
        simpa [Function.comp_def, uncurry] using (DFunLike.congr_fun h3.fderiv (u τ (Φ 0 τ x))).symm
      have hzero : fderiv ℝ (uncurry ω) (τ, Φ 0 τ x) (1, u τ (Φ 0 τ x)) = 0 := by
        rw [show (1, u τ (Φ 0 τ x)) = ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), u τ (Φ 0 τ x)) by
            ext <;> simp, map_add, ht_part, hx_part,
          show u τ (Φ 0 τ x) = diskBiotSavart (ω τ) (Φ 0 τ x) by
            dsimp only [u, ωExt]; rw [max_eq_left hτ.1.le]]
        exact hpde τ hτ.1 (Φ 0 τ x) hΦτ
      rwa [hzero] at hcomp
    rcases ht.eq_or_lt with rfl | ht_pos
    · dsimp only [Φ]; rw [osgoodBallFlow_self]; exact hinit x hx
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) ht_pos hg_cont hg_deriv
      have hgt : g t = g 0 := sub_eq_zero.mp
        ((div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr ht_pos).ne')
      simpa only [g, Φ, osgoodBallFlow_self, hinit x hx] using hgt
  have hpull : ∀ t ≥ 0, ∀ x ∈ diskUnit, ω t x = ω₀ (Φ t 0 x) := fun t ht x hx ↦ by
    have h1 := htrans t ht (Φ t 0 x) (hΦ_ball t 0 x hx); dsimp only [Φ] at h1
    rwa [osgoodBallFlow_comp zero_lt_one hu_cont hu_lip hu_tan t 0 t
      (diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hx), osgoodBallFlow_self] at h1
  refine ⟨Φ, ⟨fun s _ t _ _ hx ↦ diskUnitClosed_def.symm ▸
      osgoodBallFlow_mem_closedBall zero_lt_one hu_cont hu_lip hu_tan s t (diskUnitClosed_def ▸ hx),
    fun s _ x _ ↦ osgoodBallFlow_self zero_lt_one hu_cont hu_lip hu_tan s x,
    fun s _ t ht x hx ↦ ?_, (continuousOn_osgoodBallFlow zero_lt_one hu_cont hu_lip hu_tan).mono
      (diskUnitClosed_def.symm ▸ Set.prod_mono (Set.prod_mono (subset_univ _) (subset_univ _))
        Subset.rfl), fun s _ t _ ↦ measurePreserving_osgoodBallFlow_diskBiotSavart hωExt_m
      (fun _ _ ↦ ⟨M, hM, fun τ _ ↦ hωExt_b τ⟩) hu_cont hu_lip hu_tan s t⟩,
    fun s _ t _ ↦ hΦ_ball s t, htrans, hpull⟩
  rw [← show u t (Φ s t x) = diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) (Φ s t x) by
    dsimp only [u, ωExt]; rw [max_eq_left ht]
    exact diskBiotSavart_congr_ae
      (ae_restrict_of_forall_mem measurableSet_diskUnit (hpull t ht)) (Φ s t x)]
  exact osgoodBallFlow_hasDerivAt zero_lt_one hu_cont hu_lip hu_tan s t (diskUnitClosed_def ▸ hx)

/-! ### 4. Shared $L^1$–Osgood–Jensen and uniform Lagrangian estimates -/

private lemma setAverage_logLipModulus_le {f : ℂ → ℝ}
    (hf_nn : ∀ x ∈ diskUnit, 0 ≤ f x) (hf_int : IntegrableOn f diskUnit volume)
    (hf_log_int : IntegrableOn (fun x ↦ logLipModulus (f x)) diskUnit volume) :
    Real.pi⁻¹ * ∫ x in diskUnit, logLipModulus (f x) ≤
      logLipModulus (Real.pi⁻¹ * ∫ x in diskUnit, f x) := by
  have hne : volume diskUnit ≠ 0 := by
    rw [volume_diskUnit_eq_pi]; exact (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  simpa only [MeasureTheory.setAverage_eq, Measure.real, volume_diskUnit_eq_pi,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul] using
    concaveOn_logLipModulus.le_map_set_average continuousOn_logLipModulus isClosed_Ici
      hne volume_diskUnit_ne_top (ae_restrict_of_forall_mem measurableSet_diskUnit hf_nn)
      hf_int hf_log_int

private lemma integrableOn_logLipModulus_norm_sub {a b : ℂ → ℂ}
    (ha_m : MapsTo a diskUnitClosed diskUnitClosed) (hb_m : MapsTo b diskUnitClosed diskUnitClosed)
    (ha : Measurable a) (hb : Measurable b) :
    IntegrableOn (fun x ↦ logLipModulus ‖a x - b x‖) diskUnit volume :=
  integrableOn_diskUnit_of_bound (C := logLipModulus 2)
    (continuous_logLipModulus.measurable.comp (ha.sub hb).norm).aestronglyMeasurable fun _ hx ↦ by
      rw [Real.norm_of_nonneg (logLipModulus_nonneg _)]
      exact monotoneOn_logLipModulus (norm_nonneg _) zero_le_two
        (norm_sub_le_two_of_mem_diskUnitClosed (ha_m (diskUnit_subset_diskUnitClosed hx))
          (hb_m (diskUnit_subset_diskUnitClosed hx)))

private lemma avg_norm_diskBiotSavart_sub_le {ω₀ : ℂ → ℝ} {g₁ g₂ g₁Inv g₂Inv : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ z, |ω₀ z| ≤ M)
    (hg₁_m : MapsTo g₁ diskUnitClosed diskUnitClosed)
    (hg₂_m : MapsTo g₂ diskUnitClosed diskUnitClosed)
    (hg₁_mp : MeasurePreserving g₁ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₂_mp : MeasurePreserving g₂ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₁I_mp : MeasurePreserving g₁Inv (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₂I_mp : MeasurePreserving g₂Inv (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hinv₁ : ∀ z ∈ diskUnit, g₁Inv (g₁ z) = z) (hinv₂ : ∀ z ∈ diskUnit, g₂Inv (g₂ z) = z) :
    Real.pi⁻¹ * ∫ w in diskUnit,
        ‖diskBiotSavart (fun y ↦ ω₀ (g₁Inv y)) w - diskBiotSavart (fun y ↦ ω₀ (g₂Inv y)) w‖ ≤
      64 * M * logLipModulus (Real.pi⁻¹ * ∫ z in diskUnit, ‖g₁ z - g₂ z‖) := by
  let u₁ := diskBiotSavart (fun y ↦ ω₀ (g₁Inv y)); let u₂ := diskBiotSavart (fun y ↦ ω₀ (g₂Inv y))
  have hi_glog :=
    integrableOn_logLipModulus_norm_sub hg₁_m hg₂_m hg₁_mp.measurable hg₂_mp.measurable
  let F : ℂ → ℂ → ℝ≥0∞ := fun w z ↦
    ENNReal.ofReal (M * ‖diskBiotSavartKernel w (g₁ z) - diskBiotSavartKernel w (g₂ z)‖)
  have hF_m : Measurable (Function.uncurry F) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((measurable_diskBiotSavartKernel_uncurry.comp
        (measurable_fst.prodMk (hg₁_mp.measurable.comp measurable_snd))).sub
        (measurable_diskBiotSavartKernel_uncurry.comp
          (measurable_fst.prodMk (hg₂_mp.measurable.comp measurable_snd)))).norm)
  have hlin : ∫⁻ w in diskUnit, ENNReal.ofReal ‖u₁ w - u₂ w‖ ≤
      ENNReal.ofReal (64 * M * ∫ z in diskUnit, logLipModulus ‖g₁ z - g₂ z‖) := by
    calc ∫⁻ w in diskUnit, ENNReal.ofReal ‖u₁ w - u₂ w‖
        ≤ ∫⁻ w in diskUnit, ∫⁻ z in diskUnit, F w z :=
          setLIntegral_mono' measurableSet_diskUnit fun w hw ↦ by
            have hw_cb := diskUnit_subset_diskUnitClosed hw
            have hi1 := integrableOn_vorticity_mul_lagrangianKernel hωm hωb hg₁_mp hw_cb
            have hi2 := integrableOn_vorticity_mul_lagrangianKernel hωm hωb hg₂_mp hw_cb
            have hk_int : IntegrableOn
                (fun z ↦ M * ‖diskBiotSavartKernel w (g₁ z) - diskBiotSavartKernel w (g₂ z)‖)
                diskUnit volume :=
              (((integrableOn_lagrangianKernel_comp hg₁_mp hw_cb).sub
                (integrableOn_lagrangianKernel_comp hg₂_mp hw_cb)).norm).const_mul M
            have hbd : ‖u₁ w - u₂ w‖ ≤ ∫ z in diskUnit,
                M * ‖diskBiotSavartKernel w (g₁ z) - diskBiotSavartKernel w (g₂ z)‖ := by
              rw [show u₁ w - u₂ w = ∫ z in diskUnit,
                  ((ω₀ z : ℂ) * diskBiotSavartKernel w (g₁ z) -
                    (ω₀ z : ℂ) * diskBiotSavartKernel w (g₂ z)) by
                rw [integral_sub hi1 hi2,
                  ← diskBiotSavart_eq_lagrangian_aux hωm hωb hg₁_mp hg₁I_mp hinv₁ hw_cb,
                  ← diskBiotSavart_eq_lagrangian_aux hωm hωb hg₂_mp hg₂I_mp hinv₂ hw_cb]]
              exact (norm_integral_le_integral_norm _).trans (integral_mono_ae (hi1.sub hi2).norm
                hk_int (ae_restrict_of_forall_mem measurableSet_diskUnit fun z _ ↦ by
                  dsimp only; rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hωb z) (norm_nonneg _)))
            exact (ENNReal.ofReal_le_ofReal hbd).trans_eq (ofReal_integral_eq_lintegral_ofReal
              hk_int (ae_of_all _ fun _ ↦ mul_nonneg hM (norm_nonneg _)))
      _ = ∫⁻ z in diskUnit, ∫⁻ w in diskUnit, F w z := lintegral_lintegral_swap hF_m.aemeasurable
      _ ≤ ∫⁻ z in diskUnit, ENNReal.ofReal (64 * M * logLipModulus ‖g₁ z - g₂ z‖) :=
          setLIntegral_mono' measurableSet_diskUnit fun z hz ↦ by
            have hz1 := hg₁_m (diskUnit_subset_diskUnitClosed hz)
            have hz2 := hg₂_m (diskUnit_subset_diskUnitClosed hz)
            by_cases hgz : g₁ z = g₂ z
            · simp [F, hgz]
            · have hk_int : IntegrableOn
                  (fun w ↦ M * ‖diskBiotSavartKernel w (g₁ z) - diskBiotSavartKernel w (g₂ z)‖)
                  diskUnit volume :=
                (((integrableOn_diskBiotSavartKernel_snd (g₁ z) hz1).sub
                  (integrableOn_diskBiotSavartKernel_snd (g₂ z) hz2)).norm).const_mul M
              rw [← ofReal_integral_eq_lintegral_ofReal hk_int
                (ae_of_all _ fun _ ↦ mul_nonneg hM (norm_nonneg _)), integral_const_mul]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 := integral_norm_diskBiotSavartKernel_sub_snd_le hz1 hz2 hgz
              have h2 := mul_two_sub_log_min_le_logLipModulus
                (norm_pos_iff.mpr (sub_ne_zero.mpr hgz))
              nlinarith [mul_le_mul_of_nonneg_left (show ∫ w in diskUnit,
                ‖diskBiotSavartKernel w (g₁ z) - diskBiotSavartKernel w (g₂ z)‖ ≤
                64 * logLipModulus ‖g₁ z - g₂ z‖ by linarith) hM]
      _ = ENNReal.ofReal (64 * M * ∫ z in diskUnit, logLipModulus ‖g₁ z - g₂ z‖) := by
          rw [← integral_const_mul]
          exact (ofReal_integral_eq_lintegral_ofReal (hi_glog.const_mul _)
            (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (logLipModulus_nonneg _))).symm
  have hi_w : IntegrableOn (fun w ↦ ‖u₁ w - u₂ w‖) diskUnit volume :=
    integrableOn_norm_diskBiotSavart_sub hM (hωm.comp hg₁I_mp.measurable) (fun _ ↦ hωb _)
      (hωm.comp hg₂I_mp.measurable) (fun _ ↦ hωb _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi_w (ae_of_all _ fun _ ↦ norm_nonneg _)] at hlin
  have hw_le := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun _ ↦ logLipModulus_nonneg _))).mp hlin
  have h1 := mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr Real.pi_pos.le)
  have h2 := mul_le_mul_of_nonneg_left (setAverage_logLipModulus_le (fun _ _ ↦ norm_nonneg _)
    (integrableOn_norm_sub_diskUnit hg₁_m hg₂_m hg₁_mp.measurable hg₂_mp.measurable) hi_glog)
    (show 0 ≤ 64 * M by positivity)
  linarith

private lemma norm_diskBiotSavart_sub_le_ball_avg {ω₁ ω₂ : ℂ → ℝ} {M r : ℝ}
    (hM : 0 ≤ M) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hω₁m : Measurable ω₁) (hω₁b : ∀ y, |ω₁ y| ≤ M)
    (hω₂m : Measurable ω₂) (hω₂b : ∀ y, |ω₂ y| ≤ M) {x : ℂ} (hx : x ∈ diskUnitClosed) :
    ‖diskBiotSavart ω₁ x - diskBiotSavart ω₂ x‖ ≤
      (4 / r ^ 2) * (Real.pi⁻¹ * ∫ w in diskUnit, ‖diskBiotSavart ω₁ w - diskBiotSavart ω₂ w‖) +
        128 * M * logLipModulus r := by
  let u₁ := diskBiotSavart ω₁; let u₂ := diskBiotSavart ω₂
  let c : ℂ := x + ((r / 2 : ℝ) : ℂ) * (Complex.I - x); let B : Set ℂ := Metric.ball c (r / 2)
  have hxI : ‖x - Complex.I‖ ≤ 1 := mem_diskUnitClosed_iff.mp hx
  have hB_sub : B ⊆ diskUnit := fun w hw ↦ by
    have hwc : ‖w - c‖ < r / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    have hcI : ‖c - Complex.I‖ ≤ 1 - r / 2 := by
      have heq : c - Complex.I = ((1 - r / 2 : ℝ) : ℂ) * (x - Complex.I) := by
        dsimp only [c]; push_cast; ring
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; nlinarith
    exact mem_diskUnit_iff.mpr
      ((norm_sub_le_norm_sub_add_norm_sub w c Complex.I).trans_lt (by linarith))
  have hB_dist : ∀ w ∈ B, ‖x - w‖ ≤ r := fun w hw ↦ by
    have hwc : ‖w - c‖ < r / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    have hcx : ‖c - x‖ ≤ r / 2 := by
      rw [show c - x = ((r / 2 : ℝ) : ℂ) * (Complex.I - x) by dsimp only [c]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      nlinarith
    have htri := norm_sub_le_norm_sub_add_norm_sub x c w
    rw [norm_sub_rev x c, norm_sub_rev c w] at htri; linarith
  have hu_int := integrableOn_norm_diskBiotSavart_sub hM hω₁m hω₁b hω₂m hω₂b
  have hvol : volume B = ENNReal.ofReal (Real.pi * (r / 2) ^ 2) :=
    volume_ball_complex c (by positivity)
  have hvol_ne : volume B ≠ ⊤ := by rw [hvol]; exact ENNReal.ofReal_lt_top.ne
  have hle := setIntegral_mono_on (integrableOn_const hvol_ne (C := ‖u₁ x - u₂ x‖))
    ((hu_int.mono_set hB_sub).add (integrableOn_const hvol_ne (C := 128 * M * logLipModulus r)))
    Metric.isOpen_ball.measurableSet fun w hw ↦ by
      have hwc := diskUnit_subset_diskUnitClosed (hB_sub hw)
      have h1 := diskBiotSavart_logLip_bound hM hω₁m (fun _ _ ↦ hω₁b _)
        (diskUnitClosed_def ▸ hx) (diskUnitClosed_def ▸ hwc)
      have h2 := diskBiotSavart_logLip_bound hM hω₂m (fun _ _ ↦ hω₂b _)
        (diskUnitClosed_def ▸ hwc) (diskUnitClosed_def ▸ hx)
      rw [norm_sub_rev w x] at h2
      have hm := monotoneOn_logLipModulus (norm_nonneg (x - w)) hr0.le (hB_dist w hw)
      have htri1 := norm_sub_le_norm_sub_add_norm_sub (u₁ x) (u₁ w) (u₂ x)
      have htri2 := norm_sub_le_norm_sub_add_norm_sub (u₁ w) (u₂ w) (u₂ x)
      dsimp only [Pi.add_apply]; nlinarith
  change ∫ _ in B, ‖u₁ x - u₂ x‖ ≤
    ∫ w in B, (‖u₁ w - u₂ w‖ + 128 * M * logLipModulus r) at hle
  rw [integral_add (hu_int.mono_set hB_sub) (integrableOn_const hvol_ne), setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real, hvol,
    ENNReal.toReal_ofReal (by positivity)] at hle
  have hsub :=
    setIntegral_mono_set hu_int (ae_of_all _ fun _ ↦ norm_nonneg _) hB_sub.eventuallySubset
  have hpos : 0 < Real.pi * (r / 2) ^ 2 := by positivity
  calc ‖u₁ x - u₂ x‖
      = (Real.pi * (r / 2) ^ 2)⁻¹ * (Real.pi * (r / 2) ^ 2 * ‖u₁ x - u₂ x‖) := by
        field_simp [hpos.ne']
    _ ≤ (Real.pi * (r / 2) ^ 2)⁻¹ * ((∫ w in diskUnit, ‖u₁ w - u₂ w‖) +
          Real.pi * (r / 2) ^ 2 * (128 * M * logLipModulus r)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
    _ = (4 / r ^ 2) * (Real.pi⁻¹ * ∫ w in diskUnit, ‖u₁ w - u₂ w‖) + 128 * M * logLipModulus r := by
        field_simp [Real.pi_ne_zero, hr0.ne']; ring

/-- Uniform continuity modulus for Lagrangian Biot–Savart velocities in terms of the $L^1(D)$
displacement of the particle maps. -/
theorem exists_delta_lagrangian_sub_lt {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ η > 0, ∀ {ω₀ : ℂ → ℝ} {g₁ g₂ g₁Inv g₂Inv : ℂ → ℂ},
      Measurable ω₀ → (∀ z, |ω₀ z| ≤ M) →
      MapsTo g₁ diskUnitClosed diskUnitClosed → MapsTo g₂ diskUnitClosed diskUnitClosed →
      MeasurePreserving g₁ (volume.restrict diskUnit) (volume.restrict diskUnit) →
      MeasurePreserving g₂ (volume.restrict diskUnit) (volume.restrict diskUnit) →
      MeasurePreserving g₁Inv (volume.restrict diskUnit) (volume.restrict diskUnit) →
      MeasurePreserving g₂Inv (volume.restrict diskUnit) (volume.restrict diskUnit) →
      (∀ z ∈ diskUnit, g₁Inv (g₁ z) = z) → (∀ z ∈ diskUnit, g₂Inv (g₂ z) = z) →
      Real.pi⁻¹ * ∫ z in diskUnit, ‖g₁ z - g₂ z‖ ≤ η → ∀ x ∈ diskUnitClosed,
        ‖diskBiotSavart (fun y ↦ ω₀ (g₁Inv y)) x -
          diskBiotSavart (fun y ↦ ω₀ (g₂Inv y)) x‖ < ε := by
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := exists_mul_logLipModulus_lt (C := 128 * M) (by positivity) (half_pos hε)
  let r : ℝ := min 1 δ₁; have hr0 : 0 < r := lt_min zero_lt_one hδ₁
  have hr_bd : 128 * M * logLipModulus r < ε / 2 := hδ₁s r ⟨hr0.le, min_le_right 1 δ₁⟩
  obtain ⟨η, hη, hηs⟩ :=
    exists_mul_logLipModulus_lt (C := 4 / r ^ 2 * (64 * M)) (by positivity) (half_pos hε)
  refine ⟨η, hη, fun {ω₀ g₁ g₂ g₁Inv g₂Inv} hωm hωb hg₁m hg₂m hg₁mp hg₂mp hg₁Imp hg₂Imp hi₁ hi₂
      hle x hx ↦ ?_⟩
  have h1 := norm_diskBiotSavart_sub_le_ball_avg (ω₁ := fun y ↦ ω₀ (g₁Inv y))
    (ω₂ := fun y ↦ ω₀ (g₂Inv y)) hM hr0 (min_le_left _ _) (hωm.comp hg₁Imp.measurable)
    (fun _ ↦ hωb _) (hωm.comp hg₂Imp.measurable) (fun _ ↦ hωb _) hx
  have h2 := mul_le_mul_of_nonneg_left
    (avg_norm_diskBiotSavart_sub_le hM hωm hωb hg₁m hg₂m hg₁mp hg₂mp hg₁Imp hg₂Imp hi₁ hi₂)
    (show 0 ≤ 4 / r ^ 2 by positivity)
  have h3 := hηs (Real.pi⁻¹ * ∫ z in diskUnit, ‖g₁ z - g₂ z‖)
    ⟨mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _), hle⟩
  linarith

/-- Key Yudovich $L^1$–Osgood–Jensen estimate bounding the averaged velocity difference between
two measure-preserving Lagrangian flows. -/
theorem yudovich_L1_step_bound {ω₀ : ℂ → ℝ} {f₁ f₂ g₁ g₂ g₁Inv g₂Inv : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ z, |ω₀ z| ≤ M)
    (hf₁_m : MapsTo f₁ diskUnitClosed diskUnitClosed)
    (hf₂_m : MapsTo f₂ diskUnitClosed diskUnitClosed)
    (hg₁_m : MapsTo g₁ diskUnitClosed diskUnitClosed)
    (hg₂_m : MapsTo g₂ diskUnitClosed diskUnitClosed)
    (hf₁_mp : MeasurePreserving f₁ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hf₂_mp : MeasurePreserving f₂ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₁_mp : MeasurePreserving g₁ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₂_mp : MeasurePreserving g₂ (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₁I_mp : MeasurePreserving g₁Inv (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hg₂I_mp : MeasurePreserving g₂Inv (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hinv₁ : ∀ z ∈ diskUnit, g₁Inv (g₁ z) = z) (hinv₂ : ∀ z ∈ diskUnit, g₂Inv (g₂ z) = z) :
    let u₁ := diskBiotSavart (fun y ↦ ω₀ (g₁Inv y))
    let u₂ := diskBiotSavart (fun y ↦ ω₀ (g₂Inv y))
    Real.pi⁻¹ * ∫ x in diskUnit, ‖u₁ (f₁ x) - u₂ (f₂ x)‖ ≤
      64 * M * (logLipModulus (Real.pi⁻¹ * ∫ x in diskUnit, ‖f₁ x - f₂ x‖) +
        logLipModulus (Real.pi⁻¹ * ∫ z in diskUnit, ‖g₁ z - g₂ z‖)) := by
  classical
  intro u₁ u₂
  have hu₁c := continuousOn_diskBiotSavart hM (hωm.comp hg₁I_mp.measurable) (fun _ _ ↦ hωb _)
  have hu₂c := continuousOn_diskBiotSavart hM (hωm.comp hg₂I_mp.measurable) (fun _ _ ↦ hωb _)
  have hvel (ua ub : ℂ → ℂ) (hua : ContinuousOn ua diskUnitClosed)
      (hub : ContinuousOn ub diskUnitClosed) (hba : ∀ w ∈ diskUnitClosed, ‖ua w‖ ≤ 4 * M)
      (hbb : ∀ w ∈ diskUnitClosed, ‖ub w‖ ≤ 4 * M) (fa fb : ℂ → ℂ)
      (hfa_m : MapsTo fa diskUnitClosed diskUnitClosed)
      (hfb_m : MapsTo fb diskUnitClosed diskUnitClosed)
      (hfa_mp : MeasurePreserving fa (volume.restrict diskUnit) (volume.restrict diskUnit))
      (hfb_mp : MeasurePreserving fb (volume.restrict diskUnit) (volume.restrict diskUnit)) :
      IntegrableOn (fun x ↦ ‖ua (fa x) - ub (fb x)‖) diskUnit volume :=
    integrableOn_diskUnit_of_bound (C := 8 * M)
      ((((hua.measurable_piecewise (continuousOn_const (c := (0 : ℂ)))
          measurableSet_diskUnitClosed).comp hfa_mp.measurable).aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_diskUnit fun _ hx ↦
            Set.piecewise_eq_of_mem _ _ _ (hfa_m (diskUnit_subset_diskUnitClosed hx)))).sub
        (((hub.measurable_piecewise (continuousOn_const (c := (0 : ℂ)))
          measurableSet_diskUnitClosed).comp hfb_mp.measurable).aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_diskUnit fun _ hx ↦
            Set.piecewise_eq_of_mem _ _ _ (hfb_m (diskUnit_subset_diskUnitClosed hx))))).norm
      fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (ua (fa x)) (ub (fb x)),
          hba _ (hfa_m (diskUnit_subset_diskUnitClosed hx)),
          hbb _ (hfb_m (diskUnit_subset_diskUnitClosed hx))]
  have hb1 : ∀ w ∈ diskUnitClosed, ‖u₁ w‖ ≤ 4 * M :=
    fun _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp hg₁I_mp.measurable) (fun _ _ ↦ hωb _) hw
  have hb2 : ∀ w ∈ diskUnitClosed, ‖u₂ w‖ ≤ 4 * M :=
    fun _ hw ↦ norm_diskBiotSavart_le hM (hωm.comp hg₂I_mp.measurable) (fun _ _ ↦ hωb _) hw
  have hi_main := hvel u₁ u₂ hu₁c hu₂c hb1 hb2 f₁ f₂ hf₁_m hf₂_m hf₁_mp hf₂_mp
  have hi_t1 := hvel u₁ u₁ hu₁c hu₁c hb1 hb1 f₁ f₂ hf₁_m hf₂_m hf₁_mp hf₂_mp
  have hi_t2 := hvel u₁ u₂ hu₁c hu₂c hb1 hb2 f₂ f₂ hf₂_m hf₂_m hf₂_mp hf₂_mp
  have hi_flog :=
    integrableOn_logLipModulus_norm_sub hf₁_m hf₂_m hf₁_mp.measurable hf₂_mp.measurable
  have ht1 : Real.pi⁻¹ * ∫ x in diskUnit, ‖u₁ (f₁ x) - u₁ (f₂ x)‖ ≤
      64 * M * logLipModulus (Real.pi⁻¹ * ∫ x in diskUnit, ‖f₁ x - f₂ x‖) := by
    have hle : ∫ x in diskUnit, ‖u₁ (f₁ x) - u₁ (f₂ x)‖ ≤
        64 * M * ∫ x in diskUnit, logLipModulus ‖f₁ x - f₂ x‖ := by
      rw [← integral_const_mul]
      exact integral_mono_ae hi_t1 (hi_flog.const_mul _)
        (ae_restrict_of_forall_mem measurableSet_diskUnit fun _ hx ↦
          diskBiotSavart_logLip_bound hM (hωm.comp hg₁I_mp.measurable) (fun _ _ ↦ hωb _)
            (diskUnitClosed_def ▸ hf₁_m (diskUnit_subset_diskUnitClosed hx))
            (diskUnitClosed_def ▸ hf₂_m (diskUnit_subset_diskUnitClosed hx)))
    have h1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)
    have h2 := mul_le_mul_of_nonneg_left (setAverage_logLipModulus_le (fun _ _ ↦ norm_nonneg _)
      (integrableOn_norm_sub_diskUnit hf₁_m hf₂_m hf₁_mp.measurable hf₂_mp.measurable) hi_flog)
      (show 0 ≤ 64 * M by positivity)
    linarith
  have ht2 : Real.pi⁻¹ * ∫ x in diskUnit, ‖u₁ (f₂ x) - u₂ (f₂ x)‖ ≤
      64 * M * logLipModulus (Real.pi⁻¹ * ∫ z in diskUnit, ‖g₁ z - g₂ z‖) := by
    have hchg : ∫ x in diskUnit, ‖u₁ (f₂ x) - u₂ (f₂ x)‖ = ∫ w in diskUnit, ‖u₁ w - u₂ w‖ := by
      conv_rhs => rw [← hf₂_mp.map_eq]
      rw [integral_map hf₂_mp.measurable.aemeasurable (hf₂_mp.map_eq.symm ▸
        (((hu₁c.sub hu₂c).norm.mono diskUnit_subset_diskUnitClosed).aestronglyMeasurable
          measurableSet_diskUnit))]
    rw [hchg]
    exact avg_norm_diskBiotSavart_sub_le hM hωm hωb hg₁_m hg₂_m hg₁_mp hg₂_mp hg₁I_mp hg₂I_mp
      hinv₁ hinv₂
  have hsplit : ∫ x in diskUnit, ‖u₁ (f₁ x) - u₂ (f₂ x)‖ ≤
      (∫ x in diskUnit, ‖u₁ (f₁ x) - u₁ (f₂ x)‖) + (∫ x in diskUnit, ‖u₁ (f₂ x) - u₂ (f₂ x)‖) := by
    rw [← integral_add hi_t1 hi_t2]
    exact integral_mono_ae hi_main (hi_t1.add hi_t2)
      (ae_of_all _ fun _ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _)
  linarith [mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr Real.pi_pos.le)]

/-- Joint continuity of the Lagrangian Biot–Savart velocity field associated with a continuous
family of measure-preserving diffeomorphisms on `diskUnitClosed`. -/
theorem continuousOn_lagrangian_velocity {ω₀ : ℂ → ℝ} {G GInv : ℝ → ℂ → ℂ} {M : ℝ} {I : Set ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ z, |ω₀ z| ≤ M) (hI_closed : IsClosed I)
    (hG_m : ∀ t ∈ I, MapsTo (G t) diskUnitClosed diskUnitClosed)
    (hG_mp : ∀ t ∈ I, MeasurePreserving (G t) (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hGI_mp : ∀ t ∈ I,
      MeasurePreserving (GInv t) (volume.restrict diskUnit) (volume.restrict diskUnit))
    (hinv : ∀ t ∈ I, ∀ z ∈ diskUnit, GInv t (G t z) = z)
    (hG_cont : ContinuousOn (uncurry G) (I ×ˢ diskUnitClosed)) :
    ContinuousOn (uncurry fun t x ↦ diskBiotSavart (fun y ↦ ω₀ (GInv t y)) x)
      (I ×ˢ diskUnitClosed) := by
  rw [Metric.continuousOn_iff]; rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩ ε hε
  obtain ⟨η, hη, hηs⟩ := exists_delta_lagrangian_sub_lt hM (half_pos hε)
  have hK : IsCompact ((I ∩ Icc (t₀ - 1) (t₀ + 1)) ×ˢ diskUnitClosed) :=
    (isCompact_Icc.inter_left hI_closed).prod (diskUnitClosed_def.symm ▸ isCompact_closedBall _ _)
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous
    (hG_cont.mono (Set.prod_mono inter_subset_left Subset.rfl))) η hη
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := exists_mul_logLipModulus_lt (C := 64 * M) (by positivity) (half_pos hε)
  refine ⟨min (min 1 δ₁) δ₂, lt_min (lt_min zero_lt_one hδ₁) hδ₂, ?_⟩; rintro ⟨t, x⟩ ⟨ht, hx⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist; rw [dist_eq_norm]; dsimp only [uncurry]
  have h1 : ‖diskBiotSavart (fun y ↦ ω₀ (GInv t y)) x -
      diskBiotSavart (fun y ↦ ω₀ (GInv t y)) x₀‖ < ε / 2 :=
    (diskBiotSavart_logLip_bound hM (hωm.comp (hGI_mp t ht).measurable) (fun _ _ ↦ hωb _)
      (diskUnitClosed_def ▸ hx) (diskUnitClosed_def ▸ hx₀)).trans_lt
      (hδ₂s _ ⟨norm_nonneg _, (dist_eq_norm x x₀ ▸ hdist.2).le.trans (min_le_right _ _)⟩)
  have ht_Icc : t ∈ Icc (t₀ - 1) (t₀ + 1) := by
    have h := hdist.1.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
  have havg : Real.pi⁻¹ * ∫ z in diskUnit, ‖G t z - G t₀ z‖ ≤ η :=
    avg_diskUnit_le_of_le (integrableOn_norm_sub_diskUnit (hG_m t ht) (hG_m t₀ ht₀)
      (hG_mp t ht).measurable (hG_mp t₀ ht₀).measurable) fun z hz ↦ by
      have hd := hδ₁s (t, z) ⟨⟨ht, ht_Icc⟩, diskUnit_subset_diskUnitClosed hz⟩
        (t₀, z) ⟨⟨ht₀, by linarith, by linarith⟩, diskUnit_subset_diskUnitClosed hz⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hdist.1.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      exact (dist_eq_norm (G t z) (G t₀ z) ▸ hd).le
  have h2 := hηs hωm hωb (hG_m t ht) (hG_m t₀ ht₀) (hG_mp t ht) (hG_mp t₀ ht₀)
    (hGI_mp t ht) (hGI_mp t₀ ht₀) (hinv t ht) (hinv t₀ ht₀) havg x₀ hx₀
  linarith [norm_sub_le_norm_sub_add_norm_sub (diskBiotSavart (fun y ↦ ω₀ (GInv t y)) x)
    (diskBiotSavart (fun y ↦ ω₀ (GInv t y)) x₀) (diskBiotSavart (fun y ↦ ω₀ (GInv t₀ y)) x₀)]

/-- Time-Lipschitz bound for the $L^1(D)$ separation of two uniformly bounded trajectories. -/
theorem abs_avg_flow_diff_sub_le {u₁ u₂ : ℝ → ℂ → ℂ} {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {M t₁ t₂ : ℝ}
    (hu₁_bd : ∀ τ ∈ uIcc t₁ t₂, ∀ w ∈ diskUnitClosed, ‖u₁ τ w‖ ≤ 4 * M)
    (hu₂_bd : ∀ τ ∈ uIcc t₁ t₂, ∀ w ∈ diskUnitClosed, ‖u₂ τ w‖ ≤ 4 * M)
    (hΦ₁_m : ∀ τ ∈ uIcc t₁ t₂, MapsTo (Φ₁ τ) diskUnitClosed diskUnitClosed)
    (hΦ₂_m : ∀ τ ∈ uIcc t₁ t₂, MapsTo (Φ₂ τ) diskUnitClosed diskUnitClosed)
    (hΦ₁_d : ∀ x ∈ diskUnitClosed, ∀ τ ∈ uIcc t₁ t₂, HasDerivAt (fun r ↦ Φ₁ r x) (u₁ τ (Φ₁ τ x)) τ)
    (hΦ₂_d : ∀ x ∈ diskUnitClosed, ∀ τ ∈ uIcc t₁ t₂, HasDerivAt (fun r ↦ Φ₂ r x) (u₂ τ (Φ₂ τ x)) τ)
    (hi₁ : IntegrableOn (fun x ↦ ‖Φ₁ t₁ x - Φ₂ t₁ x‖) diskUnit volume)
    (hi₂ : IntegrableOn (fun x ↦ ‖Φ₁ t₂ x - Φ₂ t₂ x‖) diskUnit volume) :
    |Real.pi⁻¹ * (∫ x in diskUnit, ‖Φ₁ t₁ x - Φ₂ t₁ x‖) -
      Real.pi⁻¹ * (∫ x in diskUnit, ‖Φ₁ t₂ x - Φ₂ t₂ x‖)| ≤ 8 * M * |t₁ - t₂| := by
  have hlip : ∀ x ∈ diskUnit, |‖Φ₁ t₁ x - Φ₂ t₁ x‖ - ‖Φ₁ t₂ x - Φ₂ t₂ x‖| ≤ 8 * M * |t₁ - t₂| :=
    fun x hx ↦ (abs_norm_sub_norm_le _ _).trans (by
      simpa [Real.norm_eq_abs] using (convex_uIcc t₁ t₂).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r ↦ Φ₁ r x - Φ₂ r x) (C := 8 * M)
        (fun τ hτ ↦ ((hΦ₁_d x (diskUnit_subset_diskUnitClosed hx) τ hτ).sub
          (hΦ₂_d x (diskUnit_subset_diskUnitClosed hx) τ hτ)).hasDerivWithinAt)
        (fun τ hτ ↦ (norm_sub_le _ _).trans (by
          linarith [hu₁_bd τ hτ _ (hΦ₁_m τ hτ (diskUnit_subset_diskUnitClosed hx)),
            hu₂_bd τ hτ _ (hΦ₂_m τ hτ (diskUnit_subset_diskUnitClosed hx))]))
        right_mem_uIcc left_mem_uIcc)
  rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le), ← integral_sub hi₁ hi₂]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
    (inv_nonneg.mpr Real.pi_pos.le)).trans (avg_diskUnit_le_of_le (hi₁.sub hi₂).abs hlip)

/-- Integral Grönwall–Fubini inequality bounding the $L^1(D)$ separation of two trajectories by
the time integral of their averaged velocity difference. -/
theorem integral_norm_flow_diff_le {u₁ u₂ : ℝ → ℂ → ℂ} {Φ₁ Φ₂ : ℝ → ℂ → ℂ} {M t : ℝ}
    (hu₁_bd : ∀ τ ∈ uIcc 0 t, ∀ w ∈ diskUnitClosed, ‖u₁ τ w‖ ≤ 4 * M)
    (hu₂_bd : ∀ τ ∈ uIcc 0 t, ∀ w ∈ diskUnitClosed, ‖u₂ τ w‖ ≤ 4 * M)
    (hΦ₁_0 : ∀ x ∈ diskUnitClosed, Φ₁ 0 x = x) (hΦ₂_0 : ∀ x ∈ diskUnitClosed, Φ₂ 0 x = x)
    (hΦ₁_m : ∀ τ ∈ uIcc 0 t, MapsTo (Φ₁ τ) diskUnitClosed diskUnitClosed)
    (hΦ₂_m : ∀ τ ∈ uIcc 0 t, MapsTo (Φ₂ τ) diskUnitClosed diskUnitClosed)
    (hΦ₁_d : ∀ x ∈ diskUnitClosed, ∀ τ ∈ uIcc 0 t, HasDerivAt (fun r ↦ Φ₁ r x) (u₁ τ (Φ₁ τ x)) τ)
    (hΦ₂_d : ∀ x ∈ diskUnitClosed, ∀ τ ∈ uIcc 0 t, HasDerivAt (fun r ↦ Φ₂ r x) (u₂ τ (Φ₂ τ x)) τ)
    (hΦ_cont : ContinuousOn (fun x ↦ ‖Φ₁ t x - Φ₂ t x‖) diskUnitClosed)
    (hcont_diff : ContinuousOn (fun p : ℝ × ℂ ↦ u₁ p.1 (Φ₁ p.1 p.2) - u₂ p.1 (Φ₂ p.1 p.2))
      (uIcc 0 t ×ˢ diskUnitClosed)) :
    let d : ℝ := if 0 ≤ t then 1 else -1
    IntervalIntegrable (fun τ ↦ Real.pi⁻¹ * ∫ x in diskUnit,
        ‖u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x)‖) volume 0 |t| ∧
      Real.pi⁻¹ * ∫ x in diskUnit, ‖Φ₁ t x - Φ₂ t x‖ ≤
        ∫ τ in (0 : ℝ)..|t|, Real.pi⁻¹ * ∫ x in diskUnit,
          ‖u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x)‖ := by
  intro d; obtain ⟨hd_abs, hd_end, hd_mem⟩ := dirSign_spec t
  have hpw : ∀ x ∈ diskUnit, ‖Φ₁ t x - Φ₂ t x‖ ≤
      ∫ τ in (0 : ℝ)..|t|, ‖u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x)‖ := by
    intro x hx; have hx_cb := diskUnit_subset_diskUnitClosed hx
    have hftc : (∫ τ in (0 : ℝ)..|t|,
        d • (u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x))) = Φ₁ t x - Φ₂ t x := by
      have hint : ContinuousOn
          (fun τ ↦ d • (u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x))) (uIcc 0 |t|) :=
        (continuousOn_const (c := d)).smul (hcont_diff.comp (s := uIcc 0 |t|)
          ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
          fun τ hτ ↦ ⟨hd_mem τ (uIcc_of_le (abs_nonneg t) ▸ hτ), hx_cb⟩)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ Φ₁ (d * r) x - Φ₂ (d * r) x)
        (f' := fun τ ↦ d • (u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x)))
        (fun τ hτ ↦ ((hΦ₁_d x hx_cb (d * τ) (hd_mem τ (uIcc_of_le (abs_nonneg t) ▸ hτ))).sub
          (hΦ₂_d x hx_cb (d * τ) (hd_mem τ (uIcc_of_le (abs_nonneg t) ▸ hτ)))).scomp τ
          (by simpa using (hasDerivAt_id τ).const_mul d)) hint.intervalIntegrable
      simp only [mul_zero, hΦ₁_0 x hx_cb, hΦ₂_0 x hx_cb, sub_self, sub_zero] at h
      rwa [hd_end] at h
    calc ‖Φ₁ t x - Φ₂ t x‖
        ≤ ∫ τ in (0 : ℝ)..|t|, ‖d • (u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x))‖ := by
          rw [← hftc]; exact intervalIntegral.norm_integral_le_integral_norm (abs_nonneg t)
      _ = ∫ τ in (0 : ℝ)..|t|, ‖u₁ (d * τ) (Φ₁ (d * τ) x) - u₂ (d * τ) (Φ₂ (d * τ) x)‖ := by
          congr 1; ext τ; rw [norm_smul, Real.norm_eq_abs, hd_abs, one_mul]
  let F : ℝ × ℂ → ℝ := fun p ↦ ‖u₁ (d * p.1) (Φ₁ (d * p.1) p.2) - u₂ (d * p.1) (Φ₂ (d * p.1) p.2)‖
  have hF_int : Integrable F ((volume.restrict (Ioc 0 |t|)).prod (volume.restrict diskUnit)) := by
    have hFc : ContinuousOn F (Ioc 0 |t| ×ˢ diskUnit) :=
      (hcont_diff.norm.comp (s := Icc 0 |t| ×ˢ diskUnitClosed)
        ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨hd_mem p.1 hp.1, hp.2⟩).mono
        (Set.prod_mono Ioc_subset_Icc_self diskUnit_subset_diskUnitClosed)
    rw [Measure.prod_restrict]
    have : IsFiniteMeasure ((volume.prod volume).restrict (Ioc (0 : ℝ) |t| ×ˢ diskUnit)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod, Real.volume_Ioc]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_diskUnit_ne_top.lt_top⟩
    refine (integrable_const (8 * M)).mono'
      (hFc.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_diskUnit)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_diskUnit)] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]; have hm := hd_mem p.1 (Ioc_subset_Icc_self hp.1)
    linarith [norm_sub_le (u₁ (d * p.1) (Φ₁ (d * p.1) p.2)) (u₂ (d * p.1) (Φ₂ (d * p.1) p.2)),
      hu₁_bd (d * p.1) hm _ (hΦ₁_m (d * p.1) hm (diskUnit_subset_diskUnitClosed hp.2)),
      hu₂_bd (d * p.1) hm _ (hΦ₂_m (d * p.1) hm (diskUnit_subset_diskUnitClosed hp.2))]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (abs_nonneg t)).mpr
    (hF_int.integral_prod_left.const_mul Real.pi⁻¹), ?_⟩
  have hlhs_int := integrableOn_diskUnit_of_bound (C := 2)
    ((hΦ_cont.mono diskUnit_subset_diskUnitClosed).aestronglyMeasurable measurableSet_diskUnit)
    fun _ hx ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_sub_le_two_of_mem_diskUnitClosed
        (hΦ₁_m t right_mem_uIcc (diskUnit_subset_diskUnitClosed hx))
        (hΦ₂_m t right_mem_uIcc (diskUnit_subset_diskUnitClosed hx))
  have hle : ∫ x in diskUnit, ‖Φ₁ t x - Φ₂ t x‖ ≤ ∫ τ in Ioc 0 |t|, ∫ x in diskUnit, F (τ, x) := by
    rw [← (integral_integral_swap hF_int).symm]
    exact setIntegral_mono_on hlhs_int hF_int.integral_prod_right measurableSet_diskUnit
      fun x hx ↦ by simpa only [intervalIntegral.integral_of_le (abs_nonneg t)] using hpw x hx
  rw [intervalIntegral.integral_of_le (abs_nonneg t), integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr Real.pi_pos.le)

/-! ### 5. Global Yudovich uniqueness -/

private lemma yudovich_flow_unique_aux {ω₀ : ℂ → ℝ} {Φ₁ Φ₂ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ y, |ω₀ y| ≤ M)
    (hΦ₁ : IsYudovichDiskFlow ω₀ Φ₁) (hΦ₂ : IsYudovichDiskFlow ω₀ Φ₂) :
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnitClosed, Φ₁ s t x = Φ₂ s t x := by
  let u₁ : ℝ → ℂ → ℂ := fun t x ↦ diskBiotSavart (fun y ↦ ω₀ (Φ₁ t 0 y)) x
  let u₂ : ℝ → ℂ → ℂ := fun t x ↦ diskBiotSavart (fun y ↦ ω₀ (Φ₂ t 0 y)) x
  have hΦc (Φ : ℝ → ℝ → ℂ → ℂ) (hΦ : IsYudovichDiskFlow ω₀ Φ) :
      ContinuousOn (fun p : ℝ × ℂ ↦ Φ 0 p.1 p.2) (Ici 0 ×ˢ diskUnitClosed) :=
    hΦ.2.2.2.1.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨⟨le_rfl, hp.1⟩, hp.2⟩
  have hu_c (Φ : ℝ → ℝ → ℂ → ℂ) (hΦ : IsYudovichDiskFlow ω₀ Φ) :
      ContinuousOn (uncurry fun t x ↦ diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) x)
        (Ici 0 ×ˢ diskUnitClosed) :=
    continuousOn_lagrangian_velocity hM hωm hωb isClosed_Ici
      (fun t ht ↦ hΦ.1 0 le_rfl t ht) (fun t ht ↦ hΦ.2.2.2.2 0 le_rfl t ht)
      (fun t ht ↦ hΦ.2.2.2.2 t ht 0 le_rfl)
      (fun t ht z hz ↦ hΦ.inv_zero hM hωm (fun y _ ↦ hωb y) ht hz) (hΦc Φ hΦ)
  let η : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * ∫ x in diskUnit, ‖Φ₁ 0 t x - Φ₂ 0 t x‖
  have hη_lip : ∀ t₁ ≥ 0, ∀ t₂ ≥ 0, |η t₁ - η t₂| ≤ 8 * M * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ ↦
    abs_avg_flow_diff_sub_le (u₁ := u₁) (u₂ := u₂) (Φ₁ := Φ₁ 0) (Φ₂ := Φ₂ 0)
      (fun τ hτ _ hw ↦ norm_diskBiotSavart_le hM
        (hωm.comp (hΦ₁.2.2.2.2 τ ((le_min ht₁ ht₂).trans hτ.1) 0 le_rfl).measurable)
        (fun _ _ ↦ hωb _) hw)
      (fun τ hτ _ hw ↦ norm_diskBiotSavart_le hM
        (hωm.comp (hΦ₂.2.2.2.2 τ ((le_min ht₁ ht₂).trans hτ.1) 0 le_rfl).measurable)
        (fun _ _ ↦ hωb _) hw)
      (fun τ hτ ↦ hΦ₁.1 0 le_rfl τ ((le_min ht₁ ht₂).trans hτ.1))
      (fun τ hτ ↦ hΦ₂.1 0 le_rfl τ ((le_min ht₁ ht₂).trans hτ.1))
      (fun x hx τ hτ ↦ hΦ₁.2.2.1 0 le_rfl τ ((le_min ht₁ ht₂).trans hτ.1) x hx)
      (fun x hx τ hτ ↦ hΦ₂.2.2.1 0 le_rfl τ ((le_min ht₁ ht₂).trans hτ.1) x hx)
      (integrableOn_norm_sub_diskUnit (hΦ₁.1 0 le_rfl t₁ ht₁) (hΦ₂.1 0 le_rfl t₁ ht₁)
        (hΦ₁.2.2.2.2 0 le_rfl t₁ ht₁).measurable (hΦ₂.2.2.2.2 0 le_rfl t₁ ht₁).measurable)
      (integrableOn_norm_sub_diskUnit (hΦ₁.1 0 le_rfl t₂ ht₂) (hΦ₂.1 0 le_rfl t₂ ht₂)
        (hΦ₁.2.2.2.2 0 le_rfl t₂ ht₂).measurable (hΦ₂.2.2.2.2 0 le_rfl t₂ ht₂).measurable)
  have hη_eq0 : ∀ t ≥ 0, η t = 0 := fun T hT ↦ by
    have hη_cont : ContinuousOn η (Icc 0 T) :=
      (continuous_of_lip (by positivity) fun t₁ t₂ ↦
        (hη_lip _ (le_max_right _ _) _ (le_max_right _ _)).trans
          (mul_le_mul_of_nonneg_left (abs_max_sub_max_le_abs t₁ t₂ 0)
            (by positivity))).continuousOn.congr fun t ht ↦ by simp [max_eq_left ht.1]
    have hη_le : ∀ t ∈ Icc 0 T, η t ≤ ∫ τ in (0 : ℝ)..t, (128 * M) * logLipModulus (η τ) := by
      intro t ht
      have ⟨hii, h1⟩ := integral_norm_flow_diff_le (u₁ := u₁) (u₂ := u₂) (Φ₁ := Φ₁ 0) (Φ₂ := Φ₂ 0)
        (fun τ hτ _ hw ↦ norm_diskBiotSavart_le hM
          (hωm.comp (hΦ₁.2.2.2.2 τ (uIcc_of_le ht.1 ▸ hτ).1 0 le_rfl).measurable)
          (fun _ _ ↦ hωb _) hw)
        (fun τ hτ _ hw ↦ norm_diskBiotSavart_le hM
          (hωm.comp (hΦ₂.2.2.2.2 τ (uIcc_of_le ht.1 ▸ hτ).1 0 le_rfl).measurable)
          (fun _ _ ↦ hωb _) hw)
        (hΦ₁.2.1 0 le_rfl) (hΦ₂.2.1 0 le_rfl)
        (fun τ hτ ↦ hΦ₁.1 0 le_rfl τ (uIcc_of_le ht.1 ▸ hτ).1)
        (fun τ hτ ↦ hΦ₂.1 0 le_rfl τ (uIcc_of_le ht.1 ▸ hτ).1)
        (fun x hx τ hτ ↦ hΦ₁.2.2.1 0 le_rfl τ (uIcc_of_le ht.1 ▸ hτ).1 x hx)
        (fun x hx τ hτ ↦ hΦ₂.2.2.1 0 le_rfl τ (uIcc_of_le ht.1 ▸ hτ).1 x hx)
        ((((hΦc Φ₁ hΦ₁).comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht.1, hx⟩).sub
          ((hΦc Φ₂ hΦ₂).comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hx ↦ ⟨ht.1, hx⟩)).norm)
        (((hu_c Φ₁ hΦ₁).comp (continuousOn_fst.prodMk ((hΦc Φ₁ hΦ₁).mono
            (Set.prod_mono (fun _ h ↦ (uIcc_of_le ht.1 ▸ h).1) Subset.rfl)))
            fun p hp ↦ ⟨(uIcc_of_le ht.1 ▸ hp.1).1,
              hΦ₁.1 0 le_rfl p.1 (uIcc_of_le ht.1 ▸ hp.1).1 hp.2⟩).sub
          ((hu_c Φ₂ hΦ₂).comp (continuousOn_fst.prodMk ((hΦc Φ₂ hΦ₂).mono
            (Set.prod_mono (fun _ h ↦ (uIcc_of_le ht.1 ▸ h).1) Subset.rfl)))
            fun p hp ↦ ⟨(uIcc_of_le ht.1 ▸ hp.1).1,
              hΦ₂.1 0 le_rfl p.1 (uIcc_of_le ht.1 ▸ hp.1).1 hp.2⟩))
      simp only [ht.1, ↓reduceIte, one_mul, abs_of_nonneg ht.1] at hii h1
      refine h1.trans (intervalIntegral.integral_mono_on ht.1 hii
        (continuousOn_const.mul (continuousOn_logLipModulus.comp
          (hη_cont.mono (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2))
          fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
            (integral_nonneg fun _ ↦ norm_nonneg _))).intervalIntegrable fun τ hτ ↦ ?_)
      have hs := yudovich_L1_step_bound hM hωm hωb (hΦ₁.1 0 le_rfl τ hτ.1) (hΦ₂.1 0 le_rfl τ hτ.1)
        (hΦ₁.1 0 le_rfl τ hτ.1) (hΦ₂.1 0 le_rfl τ hτ.1) (hΦ₁.2.2.2.2 0 le_rfl τ hτ.1)
        (hΦ₂.2.2.2.2 0 le_rfl τ hτ.1) (hΦ₁.2.2.2.2 0 le_rfl τ hτ.1) (hΦ₂.2.2.2.2 0 le_rfl τ hτ.1)
        (hΦ₁.2.2.2.2 τ hτ.1 0 le_rfl) (hΦ₂.2.2.2.2 τ hτ.1 0 le_rfl)
        (fun _ hz ↦ hΦ₁.inv_zero hM hωm (fun y _ ↦ hωb y) hτ.1 hz)
        (fun _ hz ↦ hΦ₂.inv_zero hM hωm (fun y _ ↦ hωb y) hτ.1 hz)
      linarith
    exact ODE.eq_zero_of_le_integral_mul_osgood isOsgoodModulus_logLipModulus hη_cont
      (fun _ _ ↦ mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _))
      continuousOn_const (fun _ _ ↦ by positivity) hη_le T ⟨hT, le_rfl⟩
  have h0_eq : ∀ t ≥ 0, ∀ x ∈ diskUnitClosed, Φ₁ 0 t x = Φ₂ 0 t x := fun t ht ↦ by
    have hc1 := (hΦc Φ₁ hΦ₁).comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩
    have hc2 := (hΦc Φ₂ hΦ₂).comp (continuousOn_const.prodMk continuousOn_id) fun _ hy ↦ ⟨ht, hy⟩
    have hD : Set.EqOn (Φ₁ 0 t) (Φ₂ 0 t) diskUnit := fun x hx ↦ by
      by_contra hne
      have hopen : IsOpen (diskUnit ∩ {y | 0 < ‖Φ₁ 0 t y - Φ₂ 0 t y‖}) :=
        ((hc1.sub hc2).norm.mono diskUnit_subset_diskUnitClosed).isOpen_inter_preimage
          (diskUnit_def.symm ▸ isOpen_ball) isOpen_Ioi
      have hi_pos : 0 < ∫ y in diskUnit, ‖Φ₁ 0 t y - Φ₂ 0 t y‖ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrableOn_norm_sub_diskUnit (hΦ₁.1 0 le_rfl t ht) (hΦ₂.1 0 le_rfl t ht)
            (hΦ₁.2.2.2.2 0 le_rfl t ht).measurable (hΦ₂.2.2.2.2 0 le_rfl t ht).measurable)]
        exact (hopen.measure_pos volume ⟨x, hx, norm_pos_iff.mpr (sub_ne_zero.mpr hne)⟩).trans_le
          (measure_mono fun y ⟨hyD, hypos⟩ ↦ ⟨hypos.ne', hyD⟩)
      exact (mul_pos (inv_pos.mpr Real.pi_pos) hi_pos).ne' (hη_eq0 t ht)
    exact fun x hx ↦ hD.of_subset_closure hc1 hc2 diskUnit_subset_diskUnitClosed
      (by rw [diskUnitClosed_def, diskUnit_def, closure_ball Complex.I one_ne_zero]) hx
  intro s hs t ht x hx
  have hinv := h0_eq s hs (Φ₁ s 0 x) (hΦ₁.1 s hs 0 le_rfl hx)
  rw [hΦ₁.comp hM hωm (fun y _ ↦ hωb y) hs le_rfl hs hx, hΦ₁.2.1 s hs x hx] at hinv
  have h1 := h0_eq t ht (Φ₁ s 0 x) (hΦ₁.1 s hs 0 le_rfl hx)
  rwa [hΦ₁.comp hM hωm (fun y _ ↦ hωb y) hs le_rfl ht hx,
    ← hΦ₂.comp hM hωm (fun y _ ↦ hωb y) le_rfl hs ht (hΦ₁.1 s hs 0 le_rfl hx), ← hinv] at h1

/-- **Global Yudovich uniqueness**: for any bounded measurable initial vorticity `ω₀` on
`diskUnit`, any two `IsYudovichDiskFlow` solutions coincide on `[0, ∞)² × diskUnitClosed`. -/
theorem yudovich_flow_unique {ω₀ : ℂ → ℝ} {Φ₁ Φ₂ : ℝ → ℝ → ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hωm : Measurable ω₀) (hωb : ∀ y ∈ diskUnit, |ω₀ y| ≤ M)
    (hΦ₁ : IsYudovichDiskFlow ω₀ Φ₁) (hΦ₂ : IsYudovichDiskFlow ω₀ Φ₂) :
    ∀ s ≥ 0, ∀ t ≥ 0, ∀ x ∈ diskUnitClosed, Φ₁ s t x = Φ₂ s t x :=
  yudovich_flow_unique_aux hM (hωm.indicator measurableSet_diskUnit)
    (abs_indicator_diskUnit_le hM hωb) (isYudovichDiskFlow_indicator_iff.mpr hΦ₁)
    (isYudovichDiskFlow_indicator_iff.mpr hΦ₂)

/-- **Global uniqueness of classical 2D Euler vorticity solutions** on `diskUnit × [0, ∞)`. -/
theorem eq_of_isClassicalDiskEulerVorticity {ω₀ : ℂ → ℝ} {ω₁ ω₂ : ℝ → ℂ → ℝ}
    (h₁ : IsClassicalDiskEulerVorticity ω₀ ω₁) (h₂ : IsClassicalDiskEulerVorticity ω₀ ω₂) :
    ∀ t ≥ 0, ∀ x ∈ diskUnit, ω₁ t x = ω₂ t x := by
  obtain ⟨M, hM, hMb⟩ := h₁.1; have hinit := h₁.2.2.2.2
  obtain ⟨Φ₁, hΦ₁, -, -, hpull₁⟩ := exists_flow_of_isClassicalDiskEulerVorticity h₁
  obtain ⟨Φ₂, hΦ₂, -, -, hpull₂⟩ := exists_flow_of_isClassicalDiskEulerVorticity h₂
  have hω₀m : Measurable (diskUnit.indicator ω₀) :=
    (show diskUnit.indicator (ω₁ 0) = diskUnit.indicator ω₀ from
      Set.indicator_congr fun x hx ↦ hinit x hx) ▸ (hMb 0 le_rfl).1.indicator measurableSet_diskUnit
  have hω₀b : ∀ y ∈ diskUnit, |diskUnit.indicator ω₀ y| ≤ M := fun y hy ↦ by
    rw [Set.indicator_of_mem hy, ← hinit y hy]; exact (hMb 0 le_rfl).2 y hy
  have heq := yudovich_flow_unique hM hω₀m hω₀b (isYudovichDiskFlow_indicator_iff.mpr hΦ₁)
    (isYudovichDiskFlow_indicator_iff.mpr hΦ₂)
  intro t ht x hx
  rw [hpull₁ t ht x hx, hpull₂ t ht x hx, heq t ht 0 le_rfl x (diskUnit_subset_diskUnitClosed hx)]

end PlanarEuler

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PeriodicBox
public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Vlasov Velocity Moments, Pressure Tensor, Monokinetic Closure, and Balance Equations

In Lean with standard axioms, the velocity-moment hierarchy, monokinetic Dirac closure, and exact
unclosed macroscopic balance equations for kinetic transport on $\mathbb{R}^d$:

1. **Macroscopic velocity moments**: `KineticTransport.vlasovMomentumDensity`,
   `KineticTransport.vlasovBulkVelocity`, `KineticTransport.vlasovKineticEnergyDensity`,
   `KineticTransport.vlasovMomentumFlux`, `KineticTransport.vlasovEnergyFlux`,
   `KineticTransport.vlasovPressureTensor`, and `KineticTransport.vlasovKineticTemperature`.
2. **Algebraic and spectral properties**: positive semidefiniteness of the centered pressure tensor
   (`KineticTransport.vlasovPressureTensor_posSemidef`), trace–temperature identities, and the flux
   decomposition $M = \rho \, u \otimes u + P$.
3. **Monokinetic Dirac measure closure**: `KineticTransport.monokineticMeasure` and exact evaluation
   of the mass, momentum, momentum-flux, kinetic-energy, energy-flux, pressure, and temperature
   moments against $\rho \, \delta_u$.
4. **Exact unclosed balance equations**: parametric differentiation and velocity integration by
   parts yielding the local continuity, momentum, and kinetic energy balance equations for smooth
   compactly-velocity-supported Vlasov transport solutions.

## Main declarations

* `KineticTransport.vlasovMomentumDensity`, `KineticTransport.vlasovBulkVelocity`,
  `KineticTransport.vlasovKineticEnergyDensity`, `KineticTransport.vlasovMomentumFlux`,
  `KineticTransport.vlasovEnergyFlux`, `KineticTransport.vlasovPressureTensor`,
  `KineticTransport.vlasovKineticTemperature`, `KineticTransport.vlasovPressureTensor_posSemidef`.
* `KineticTransport.monokineticMeasure`,
  `KineticTransport.hasDerivWithinAt_vlasovMacroscopicDensity`,
  `KineticTransport.hasDerivWithinAt_vlasovMomentumDensity`,
  `KineticTransport.hasDerivWithinAt_vlasovKineticEnergyDensity`.
-/

@[expose] public section

noncomputable section

namespace KineticTransport

open Filter Function MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.KineticTransport
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

section VelocityMoments

/-- Macroscopic momentum density $J(t, x) = \int v \, f(t, x, v) \, dv$. -/
def vlasovMomentumDensity (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  ∫ v : Ed(d), f t x v • v

/-- Definitional unfolding of `vlasovMomentumDensity`. -/
theorem vlasovMomentumDensity_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovMomentumDensity d f = fun t x ↦ ∫ v : Ed(d), f t x v • v := rfl

/-- Pointwise evaluation lemma for `vlasovMomentumDensity`. -/
@[simp, grind =]
theorem vlasovMomentumDensity_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    vlasovMomentumDensity d f t x = ∫ v : Ed(d), f t x v • v := rfl

/-- Coordinate projection of `vlasovMomentumDensity`. -/
theorem vlasovMomentumDensity_coord (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d))
    (hf : Integrable (fun v : Ed(d) ↦ f t x v • v)) (i : Fin d) :
    vlasovMomentumDensity d f t x i = ∫ v : Ed(d), v i * f t x v := by
  rw [vlasovMomentumDensity_apply]
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf
  simpa [mul_comm] using h.symm

/-- Macroscopic bulk velocity $u(t, x) = J(t, x) / \rho(t, x)$ (zero where $\rho(t, x) = 0$). -/
def vlasovBulkVelocity (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  if vlasovMacroscopicDensity d f t x = 0 then 0
  else (vlasovMacroscopicDensity d f t x)⁻¹ • vlasovMomentumDensity d f t x

/-- Definitional unfolding of `vlasovBulkVelocity`. -/
theorem vlasovBulkVelocity_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovBulkVelocity d f = fun t x ↦
      if vlasovMacroscopicDensity d f t x = 0 then 0
      else (vlasovMacroscopicDensity d f t x)⁻¹ • vlasovMomentumDensity d f t x := rfl

/-- Pointwise evaluation lemma for `vlasovBulkVelocity`. -/
@[simp, grind =]
theorem vlasovBulkVelocity_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    vlasovBulkVelocity d f t x =
      if vlasovMacroscopicDensity d f t x = 0 then 0
      else (vlasovMacroscopicDensity d f t x)⁻¹ • vlasovMomentumDensity d f t x := rfl

/-- Relation $\rho u = J$ wherever the macroscopic density $\rho \ne 0$. -/
theorem vlasovMacroscopicDensity_smul_vlasovBulkVelocity {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hρ : vlasovMacroscopicDensity d f t x ≠ 0) :
    vlasovMacroscopicDensity d f t x • vlasovBulkVelocity d f t x =
      vlasovMomentumDensity d f t x := by
  rw [vlasovBulkVelocity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hρ),
    smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Macroscopic kinetic energy density $E_{\mathrm{kin}}(t, x) = \frac{1}{2} \int \|v\|^2
f(t, x, v)\, dv$. -/
def vlasovKineticEnergyDensity (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : ℝ :=
  (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f t x v

/-- Definitional unfolding of `vlasovKineticEnergyDensity`. -/
theorem vlasovKineticEnergyDensity_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovKineticEnergyDensity d f = fun t x ↦ (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f t x v := rfl

/-- Pointwise evaluation lemma for `vlasovKineticEnergyDensity`. -/
@[simp, grind =]
theorem vlasovKineticEnergyDensity_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) :
    vlasovKineticEnergyDensity d f t x = (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f t x v := rfl

/-- Second-order momentum flux matrix $M_{ij}(t, x) = \int v_i v_j f(t, x, v)\, dv$. -/
def vlasovMomentumFlux (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ v : Ed(d), v i * v j * f t x v

/-- Definitional unfolding of `vlasovMomentumFlux`. -/
theorem vlasovMomentumFlux_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovMomentumFlux d f = fun t x ↦ Matrix.of fun i j ↦ ∫ v : Ed(d), v i * v j * f t x v :=
  rfl

/-- Entrywise evaluation lemma for `vlasovMomentumFlux`. -/
@[simp, grind =]
theorem vlasovMomentumFlux_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) (i j : Fin d) :
    vlasovMomentumFlux d f t x i j = ∫ v : Ed(d), v i * v j * f t x v := rfl

/-- Energy flux vector $Q(t, x) = \frac{1}{2} \int \|v\|^2 v \, f(t, x, v)\, dv$. -/
def vlasovEnergyFlux (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : Ed(d) :=
  (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f t x v) • v

/-- Definitional unfolding of `vlasovEnergyFlux`. -/
theorem vlasovEnergyFlux_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovEnergyFlux d f = fun t x ↦ (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f t x v) • v := rfl

/-- Pointwise evaluation lemma for `vlasovEnergyFlux`. -/
@[simp, grind =]
theorem vlasovEnergyFlux_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    vlasovEnergyFlux d f t x = (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f t x v) • v := rfl

/-- Coordinate projection of `vlasovEnergyFlux`. -/
theorem vlasovEnergyFlux_coord (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d))
    (hf : Integrable (fun v : Ed(d) ↦ (‖v‖ ^ 2 * f t x v) • v)) (i : Fin d) :
    vlasovEnergyFlux d f t x i = (1 / 2 : ℝ) * ∫ v : Ed(d), v i * ‖v‖ ^ 2 * f t x v := by
  rw [vlasovEnergyFlux_apply, PiLp.smul_apply, smul_eq_mul]
  have h := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf
  change (∫ v : Ed(d), (‖v‖ ^ 2 * f t x v) * v i) = (∫ v : Ed(d), (‖v‖ ^ 2 * f t x v) • v) i at h
  rw [← h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  ring

/-- Centered pressure tensor $P_{ij}(t, x) = \int (v_i - u_i)(v_j - u_j) f(t, x, v)\, dv$. -/
def vlasovPressureTensor (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ v : Ed(d), (v i - vlasovBulkVelocity d f t x i) *
      (v j - vlasovBulkVelocity d f t x j) * f t x v

/-- Definitional unfolding of `vlasovPressureTensor`. -/
theorem vlasovPressureTensor_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovPressureTensor d f = fun t x ↦ Matrix.of fun i j ↦
      ∫ v : Ed(d), (v i - vlasovBulkVelocity d f t x i) *
        (v j - vlasovBulkVelocity d f t x j) * f t x v := rfl

/-- Entrywise evaluation lemma for `vlasovPressureTensor`. -/
@[simp, grind =]
theorem vlasovPressureTensor_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) (i j : Fin d) :
    vlasovPressureTensor d f t x i j =
      ∫ v : Ed(d), (v i - vlasovBulkVelocity d f t x i) *
        (v j - vlasovBulkVelocity d f t x j) * f t x v := rfl

/-- Kinetic temperature $T(t, x) = d^{-1} (2 E_{\mathrm{kin}}/\rho - \|u\|^2)$
(totalized to `0` when $d = 0$ or $\rho = 0$). -/
def vlasovKineticTemperature (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) (t : ℝ) (x : Ed(d)) : ℝ :=
  if d = 0 ∨ vlasovMacroscopicDensity d f t x = 0 then 0
  else (d : ℝ)⁻¹ * (2 * vlasovKineticEnergyDensity d f t x /
    vlasovMacroscopicDensity d f t x - ‖vlasovBulkVelocity d f t x‖ ^ 2)

/-- Definitional unfolding of `vlasovKineticTemperature`. -/
theorem vlasovKineticTemperature_def (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ) :
    vlasovKineticTemperature d f = fun t x ↦
      if d = 0 ∨ vlasovMacroscopicDensity d f t x = 0 then 0
      else (d : ℝ)⁻¹ * (2 * vlasovKineticEnergyDensity d f t x /
        vlasovMacroscopicDensity d f t x - ‖vlasovBulkVelocity d f t x‖ ^ 2) := rfl

/-- Pointwise evaluation lemma for `vlasovKineticTemperature`. -/
@[simp, grind =]
theorem vlasovKineticTemperature_apply (d : ℕ) (f : ℝ → Ed(d) → Ed(d) → ℝ)
    (t : ℝ) (x : Ed(d)) :
    vlasovKineticTemperature d f t x =
      if d = 0 ∨ vlasovMacroscopicDensity d f t x = 0 then 0
      else (d : ℝ)⁻¹ * (2 * vlasovKineticEnergyDensity d f t x /
        vlasovMacroscopicDensity d f t x - ‖vlasovBulkVelocity d f t x‖ ^ 2) := rfl

/-- Integrability of any continuous velocity-space function vanishing outside `ball 0 R`. -/
theorem integrable_of_compact_vel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {g : Ed(d) → E} (hg : Continuous g) (R : ℝ) (hsupp : ∀ v, R ≤ ‖v‖ → g v = 0) :
    Integrable g := by
  have hcomp : IsCompact (closedBall (0 : Ed(d)) (max R 1)) :=
    isCompact_closedBall 0 (max R 1)
  have heq : g = (closedBall (0 : Ed(d)) (max R 1)).indicator g := funext fun v ↦ by
    by_cases hv : v ∈ closedBall (0 : Ed(d)) (max R 1)
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      simp only [mem_closedBall, dist_zero_right, not_le] at hv
      exact hsupp v ((le_max_left R 1).trans hv.le)
  rw [heq]
  exact (hg.continuousOn.integrableOn_compact hcomp).integrable_indicator
    isClosed_closedBall.measurableSet

private lemma integrable_vel_moments_of_norm_sq {d : ℕ} {g : Ed(d) → ℝ}
    (hg0 : Integrable g) (hg2 : Integrable (fun v ↦ ‖v‖ ^ 2 * |g v|)) :
    Integrable (fun v ↦ g v • v) ∧
      (∀ i j : Fin d, Integrable (fun v ↦ v i * v j * g v)) ∧
      ∀ (u : Ed(d)) (i j : Fin d), Integrable (fun v ↦ (v i - u i) * (v j - u j) * g v) := by
  have hg1 : Integrable (fun v ↦ ‖v‖ * |g v|) := by
    refine (hg0.abs.add hg2).mono' ((continuous_norm.aestronglyMeasurable).mul
      hg0.abs.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_abs]
    have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
    calc ‖v‖ * |g v| ≤ (1 + ‖v‖ ^ 2) * |g v| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = ((fun a ↦ |g a|) + fun v ↦ ‖v‖ ^ 2 * |g v|) v := by
          dsimp only [Pi.add_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine hg1.mono' (hg0.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (Eventually.of_forall fun v ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
  · intro i j
    refine hg2.mono' (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable)).mul
        hg0.aestronglyMeasurable) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hi : |v i| ≤ ‖v‖ := PiLp.norm_apply_le v i
    have hj : |v j| ≤ ‖v‖ := PiLp.norm_apply_le v j
    calc |v i| * |v j| * |g v| ≤ ‖v‖ * ‖v‖ * |g v| := by gcongr
      _ = ‖v‖ ^ 2 * |g v| := by ring
  · intro u i j
    refine ((hg2.add (hg1.const_mul (|u i| + |u j|))).add
        (hg0.abs.const_mul (|u i| * |u j|))).mono' ?_ (Eventually.of_forall fun v ↦ ?_)
    · exact (((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub
          continuous_const)).aestronglyMeasurable).mul hg0.aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
      have hi : |v i - u i| ≤ ‖v‖ + |u i| := by linarith [abs_sub (v i) (u i), hvi]
      have hj : |v j - u j| ≤ ‖v‖ + |u j| := by linarith [abs_sub (v j) (u j), hvj]
      have hprod : |v i - u i| * |v j - u j| ≤
          ‖v‖ ^ 2 + (|u i| + |u j|) * ‖v‖ + |u i| * |u j| := by
        calc |v i - u i| * |v j - u j| ≤ (‖v‖ + |u i|) * (‖v‖ + |u j|) := by gcongr
          _ = ‖v‖ ^ 2 + (|u i| + |u j|) * ‖v‖ + |u i| * |u j| := by ring
      calc |v i - u i| * |v j - u j| * |g v|
          ≤ (‖v‖ ^ 2 + (|u i| + |u j|) * ‖v‖ + |u i| * |u j|) * |g v| :=
            mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
        _ = _ := by dsimp only [Pi.add_apply]; ring

/-- The centered pressure tensor is positive semidefinite wherever $f \ge 0$. -/
theorem vlasovPressureTensor_posSemidef {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    (vlasovPressureTensor d f t x).PosSemidef := by
  have hf2' : Integrable (fun v ↦ ‖v‖ ^ 2 * |f t x v|) :=
    hf2.congr (Eventually.of_forall fun v ↦ by simp [abs_of_nonneg (hf_nn v)])
  have hint := (integrable_vel_moments_of_norm_sq hf0 hf2').2.2 (vlasovBulkVelocity d f t x)
  rw [vlasovPressureTensor_def]
  refine TauCeti.posSemidef_integral (μ := volume)
    (M := fun v ↦ Matrix.of fun i j ↦
      (v i - vlasovBulkVelocity d f t x i) * (v j - vlasovBulkVelocity d f t x j) * f t x v)
    (Eventually.of_forall fun v ↦ ?_) hint
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c ↦ ?_
  · ext i j; simp [mul_comm (v i - _) (v j - _)]
  · have hq : star c ⬝ᵥ (Matrix.mulVec (Matrix.of fun i j ↦
        (v i - vlasovBulkVelocity d f t x i) *
          (v j - vlasovBulkVelocity d f t x j) * f t x v) c) =
        (∑ i, c i * (v i - vlasovBulkVelocity d f t x i)) ^ 2 * f t x v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum, sq,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hq]
    exact mul_nonneg (sq_nonneg _) (hf_nn v)

/-- Trace of the centered pressure tensor equals $\int \|v - u\|^2 f(t, x, v)\, dv$. -/
theorem trace_vlasovPressureTensor_eq_integral_norm_sq {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    (vlasovPressureTensor d f t x).trace =
      ∫ v : Ed(d), ‖v - vlasovBulkVelocity d f t x‖ ^ 2 * f t x v := by
  have hf2' : Integrable (fun v ↦ ‖v‖ ^ 2 * |f t x v|) :=
    hf2.congr (Eventually.of_forall fun v ↦ by simp [abs_of_nonneg (hf_nn v)])
  have hint := (integrable_vel_moments_of_norm_sq hf0 hf2').2.2 (vlasovBulkVelocity d f t x)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, vlasovPressureTensor_apply]
  rw [← integral_finsetSum _ fun i _ ↦ hint i i]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- Identity $\mathrm{tr}(P) = 2 E_{\mathrm{kin}} - \rho \|u\|^2$. -/
theorem trace_vlasovPressureTensor_eq {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    (vlasovPressureTensor d f t x).trace =
      2 * vlasovKineticEnergyDensity d f t x -
        vlasovMacroscopicDensity d f t x * ‖vlasovBulkVelocity d f t x‖ ^ 2 := by
  have hf2' : Integrable (fun v ↦ ‖v‖ ^ 2 * |f t x v|) :=
    hf2.congr (Eventually.of_forall fun v ↦ by simp [abs_of_nonneg (hf_nn v)])
  have hmom := integrable_vel_moments_of_norm_sq hf0 hf2'
  let u := vlasovBulkVelocity d f t x
  let ρ := vlasovMacroscopicDensity d f t x
  rw [trace_vlasovPressureTensor_eq_integral_norm_sq hf_nn hf0 hf2]
  change (∫ v : Ed(d), ‖v - u‖ ^ 2 * f t x v) = _
  have hexp : (fun v : Ed(d) ↦ ‖v - u‖ ^ 2 * f t x v) =
      fun v ↦ ‖v‖ ^ 2 * f t x v - 2 * ⟪u, f t x v • v⟫ + ‖u‖ ^ 2 * f t x v := funext fun v ↦ by
    simp [norm_sub_sq_real, inner_smul_right, real_inner_comm v u]; ring
  rw [hexp]
  have hint_in : Integrable (fun v : Ed(d) ↦ 2 * ⟪u, f t x v • v⟫) := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ u).integrable_comp hmom.1).const_mul 2
  have hint_u : Integrable (fun v : Ed(d) ↦ ‖u‖ ^ 2 * f t x v) := hf0.const_mul _
  have hsub := integral_sub hf2 hint_in
  have hadd := integral_add (hf2.sub hint_in) hint_u
  simp only [Pi.sub_apply] at hsub hadd
  rw [hadd, hsub, integral_const_mul, integral_const_mul]
  have hin' : ∫ v : Ed(d), ⟪u, f t x v • v⟫ = ρ * ‖u‖ ^ 2 := by
    rcases eq_or_ne ρ 0 with hρ0 | hρne
    · have hu0 : u = 0 := by
        change vlasovBulkVelocity d f t x = 0
        rw [vlasovBulkVelocity_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hρ0 h
      simp [hu0, hρ0]
    · have hJu : vlasovMomentumDensity d f t x = ρ • u :=
        (vlasovMacroscopicDensity_smul_vlasovBulkVelocity hρne).symm
      have hc := (innerSL ℝ u).integral_comp_comm hmom.1
      simp only [innerSL_apply_apply] at hc
      rw [vlasovMomentumDensity_apply] at hJu
      calc ∫ v : Ed(d), ⟪u, f t x v • v⟫
          = ⟪u, ∫ v : Ed(d), f t x v • v⟫ := hc
        _ = ⟪u, ρ • u⟫ := by rw [hJu]
        _ = ρ * ‖u‖ ^ 2 := by rw [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [vlasovKineticEnergyDensity_apply, ← vlasovMacroscopicDensity_apply, hin']
  ring

/-- Relation $d \cdot \rho \cdot T = \mathrm{tr}(P)$ when $d \ne 0$ and $\rho \ne 0$. -/
theorem mul_vlasovKineticTemperature_eq_trace {d : ℕ} (hd : d ≠ 0)
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v))
    (hρ : vlasovMacroscopicDensity d f t x ≠ 0) :
    (d : ℝ) * vlasovMacroscopicDensity d f t x * vlasovKineticTemperature d f t x =
      (vlasovPressureTensor d f t x).trace := by
  rw [vlasovKineticTemperature_apply]
  split_ifs with h
  · exact absurd h (not_or.mpr ⟨hd, hρ⟩)
  · rw [trace_vlasovPressureTensor_eq hf_nn hf0 hf2]
    have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp

/-- Kinetic temperature is everywhere nonnegative when $f \ge 0$. -/
theorem vlasovKineticTemperature_nonneg {d : ℕ} {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    0 ≤ vlasovKineticTemperature d f t x := by
  by_cases hcase : d = 0 ∨ vlasovMacroscopicDensity d f t x = 0
  · rw [vlasovKineticTemperature_apply]
    split_ifs
    exact le_rfl
  · obtain ⟨hd, hρne⟩ := not_or.mp hcase
    have hρ_nn : 0 ≤ vlasovMacroscopicDensity d f t x := integral_nonneg hf_nn
    have hρ_pos : 0 < vlasovMacroscopicDensity d f t x := lt_of_le_of_ne hρ_nn (Ne.symm hρne)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have htr_nn : 0 ≤ (vlasovPressureTensor d f t x).trace := by
      rw [trace_vlasovPressureTensor_eq_integral_norm_sq hf_nn hf0 hf2]
      exact integral_nonneg fun v ↦ mul_nonneg (sq_nonneg _) (hf_nn v)
    rw [← mul_vlasovKineticTemperature_eq_trace hd hf_nn hf0 hf2 hρne] at htr_nn
    exact nonneg_of_mul_nonneg_right htr_nn (mul_pos hd_pos hρ_pos)

/-- Algebraic decomposition $M = \rho \, u \otimes u + P$ when $f \ge 0$. -/
theorem vlasovMomentumFlux_eq_add_vlasovPressureTensor {d : ℕ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ} {t : ℝ} {x : Ed(d)}
    (hf_nn : ∀ v, 0 ≤ f t x v) (hf0 : Integrable (f t x))
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v)) :
    vlasovMomentumFlux d f t x =
      vlasovMacroscopicDensity d f t x •
          Matrix.of (fun i j ↦ vlasovBulkVelocity d f t x i * vlasovBulkVelocity d f t x j) +
        vlasovPressureTensor d f t x := by
  have hf2' : Integrable (fun v ↦ ‖v‖ ^ 2 * |f t x v|) :=
    hf2.congr (Eventually.of_forall fun v ↦ by simp [abs_of_nonneg (hf_nn v)])
  have hmom := integrable_vel_moments_of_norm_sq hf0 hf2'
  let u := vlasovBulkVelocity d f t x
  let ρ := vlasovMacroscopicDensity d f t x
  have hcoord : ∀ k : Fin d, Integrable (fun v : Ed(d) ↦ v k * f t x v) := fun k ↦ by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hmom.1
    simpa [mul_comm] using hc
  have hzero : ∀ k : Fin d, ∫ v : Ed(d), (v k * f t x v - u k * f t x v) = 0 := fun k ↦ by
    rw [integral_sub (hcoord k) (hf0.const_mul _), integral_const_mul,
      ← vlasovMomentumDensity_coord d f t x hmom.1 k, ← vlasovMacroscopicDensity_apply]
    rcases eq_or_ne ρ 0 with hρ0 | hρne
    · have hae : f t x =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun v ↦ hf_nn v) hf0).mp hρ0
      have hJ0 : vlasovMomentumDensity d f t x = 0 := by
        rw [vlasovMomentumDensity_apply]
        exact integral_eq_zero_of_ae (hae.mono fun v hv ↦ by simp [hv])
      have hu0 : u = 0 := by
        change vlasovBulkVelocity d f t x = 0
        rw [vlasovBulkVelocity_apply]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hρ0 h
      rw [hu0, hJ0, show vlasovMacroscopicDensity d f t x = 0 from hρ0]
      simp
    · have hJu : vlasovMomentumDensity d f t x = ρ • u :=
        (vlasovMacroscopicDensity_smul_vlasovBulkVelocity hρne).symm
      rw [hJu, PiLp.smul_apply, smul_eq_mul]
      ring
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    vlasovMomentumFlux_apply, vlasovPressureTensor_apply]
  have hdec : (fun v : Ed(d) ↦ v i * v j * f t x v) =
      fun v ↦ ((u i * u j * f t x v + u i * (v j * f t x v - u j * f t x v)) +
        u j * (v i * f t x v - u i * f t x v)) +
        (v i - u i) * (v j - u j) * f t x v := funext fun v ↦ by ring
  have h1 : Integrable (fun v : Ed(d) ↦ u i * u j * f t x v) := hf0.const_mul _
  have h2 : Integrable (fun v : Ed(d) ↦ u i * (v j * f t x v - u j * f t x v)) :=
    ((hcoord j).sub (hf0.const_mul _)).const_mul _
  have h3 : Integrable (fun v : Ed(d) ↦ u j * (v i * f t x v - u i * f t x v)) :=
    ((hcoord i).sub (hf0.const_mul _)).const_mul _
  have h4 := hmom.2.2 u i j
  have h12 : Integrable (fun v : Ed(d) ↦
      u i * u j * f t x v + u i * (v j * f t x v - u j * f t x v)) :=
    (h1.add h2).congr (Eventually.of_forall fun _ ↦ rfl)
  have h123 : Integrable (fun v : Ed(d) ↦
      (u i * u j * f t x v + u i * (v j * f t x v - u j * f t x v)) +
        u j * (v i * f t x v - u i * f t x v)) :=
    (h12.add h3).congr (Eventually.of_forall fun _ ↦ rfl)
  rw [hdec, integral_add h123 h4, integral_add h12 h3,
    integral_add h1 h2, integral_const_mul, integral_const_mul, integral_const_mul,
    hzero j, hzero i, mul_zero, mul_zero, add_zero, add_zero, ← vlasovMacroscopicDensity_apply]
  ring

/-! #### Monokinetic Dirac Measure Closure -/

/-- Monokinetic velocity measure $\mu = \rho \, \delta_u$ (`ρ ≥ 0`). -/
def monokineticMeasure (d : ℕ) (ρ : ℝ) (u : Ed(d)) : Measure (Ed(d)) :=
  ENNReal.ofReal ρ • Measure.dirac u

/-- Definitional unfolding of `monokineticMeasure`. -/
theorem monokineticMeasure_def (d : ℕ) (ρ : ℝ) (u : Ed(d)) :
    monokineticMeasure d ρ u = ENNReal.ofReal ρ • Measure.dirac u := rfl

/-- Evaluation of any continuous velocity observable against `monokineticMeasure d ρ u`. -/
@[simp, grind =]
theorem integral_monokineticMeasure {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Ed(d) → E} (hg : Continuous g) :
    ∫ v : Ed(d), g v ∂(monokineticMeasure d ρ u) = ρ • g u := by
  rw [monokineticMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hρ,
    integral_dirac' g u hg.stronglyMeasurable]

/-- Monokinetic mass moment: $\int 1 \, d(\rho \delta_u) = \rho$. -/
theorem monokineticMeasure_mass {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) :
    ∫ _ : Ed(d), (1 : ℝ) ∂(monokineticMeasure d ρ u) = ρ := by
  simpa using integral_monokineticMeasure hρ u
    (continuous_const : Continuous fun _ : Ed(d) ↦ (1 : ℝ))

/-- Monokinetic momentum moment: $\int v \, d(\rho \delta_u) = \rho u$. -/
theorem monokineticMeasure_momentum {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) :
    ∫ v : Ed(d), v ∂(monokineticMeasure d ρ u) = ρ • u :=
  integral_monokineticMeasure hρ u continuous_id

/-- Monokinetic momentum flux: $\int v_i v_j \, d(\rho \delta_u) = \rho u_i u_j$. -/
theorem monokineticMeasure_momentumFlux {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) (i j : Fin d) :
    ∫ v : Ed(d), v i * v j ∂(monokineticMeasure d ρ u) = ρ * (u i * u j) := by
  have hc : Continuous fun v : Ed(d) ↦ v i * v j :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  simpa [smul_eq_mul] using integral_monokineticMeasure hρ u hc

/-- Monokinetic kinetic energy: $\int \frac{1}{2} \|v\|^2 \, d(\rho \delta_u) =
\frac{1}{2} \rho \|u\|^2$. -/
theorem monokineticMeasure_kineticEnergy {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) :
    ∫ v : Ed(d), (1 / 2 : ℝ) * ‖v‖ ^ 2 ∂(monokineticMeasure d ρ u) =
      (1 / 2 : ℝ) * ρ * ‖u‖ ^ 2 := by
  have hc : Continuous fun v : Ed(d) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
    continuous_const.mul (continuous_norm.pow 2)
  rw [integral_monokineticMeasure hρ u hc, smul_eq_mul]
  ring

/-- Monokinetic energy flux: $\int \frac{1}{2} \|v\|^2 v \, d(\rho \delta_u) =
\frac{1}{2} \rho \|u\|^2 u$. -/
theorem monokineticMeasure_energyFlux {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) :
    ∫ v : Ed(d), ((1 / 2 : ℝ) * ‖v‖ ^ 2) • v ∂(monokineticMeasure d ρ u) =
      ((1 / 2 : ℝ) * ρ * ‖u‖ ^ 2) • u := by
  have hc : Continuous fun v : Ed(d) ↦ ((1 / 2 : ℝ) * ‖v‖ ^ 2) • v :=
    (continuous_const.mul (continuous_norm.pow 2)).smul continuous_id
  rw [integral_monokineticMeasure hρ u hc, smul_smul]
  ring_nf

/-- Monokinetic centered pressure tensor vanishes identically. -/
theorem monokineticMeasure_pressureTensor_eq_zero {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d))
    (i j : Fin d) :
    ∫ v : Ed(d), (v i - u i) * (v j - u j) ∂(monokineticMeasure d ρ u) = 0 := by
  have hc : Continuous fun v : Ed(d) ↦ (v i - u i) * (v j - u j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const)
  simp [integral_monokineticMeasure hρ u hc]

/-- Monokinetic kinetic temperature vanishes identically. -/
theorem monokineticMeasure_temperature_eq_zero (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : Ed(d)) :
    (if d = 0 ∨ ρ = 0 then (0 : ℝ)
    else (d : ℝ)⁻¹ *
      (2 * (∫ v : Ed(d), (1 / 2 : ℝ) * ‖v‖ ^ 2 ∂(monokineticMeasure d ρ u)) / ρ - ‖u‖ ^ 2)) =
      0 := by
  split_ifs with h
  · rfl
  · obtain ⟨_, hρne⟩ := not_or.mp h
    rw [monokineticMeasure_kineticEnergy hρ u]
    have h0 : 2 * ((1 / 2 : ℝ) * ρ * ‖u‖ ^ 2) / ρ - ‖u‖ ^ 2 = 0 := by field_simp; ring
    rw [h0, mul_zero]

/-! #### Exact Unclosed Moment Balance Equations -/

/-- Any nontrivial convex `I : Set ℝ` contains a nondegenerate compact interval `Icc a b ∈ 𝓝[I] t`
around each `t ∈ I`. -/
theorem exists_Icc_subset_nhdsWithin_of_convex {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) {t : ℝ} (ht : t ∈ I) :
    ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t := by
  by_cases ha : ∃ a ∈ I, a < t
  · obtain ⟨a, haI, hat⟩ := ha
    by_cases hb : ∃ b ∈ I, t < b
    · obtain ⟨b, hbI, htb⟩ := hb
      exact ⟨a, b, hat.trans htb, ⟨hat.le, htb.le⟩, hI_conv.ordConnected.out haI hbI,
        nhdsWithin_le_nhds (Icc_mem_nhds hat htb)⟩
    · refine ⟨a, t, hat, ⟨hat.le, le_rfl⟩, hI_conv.ordConnected.out haI ht, ?_⟩
      exact mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, hat, fun y hy ↦
        ⟨hy.1.le, not_lt.mp fun hlt ↦ hb ⟨y, hy.2, hlt⟩⟩⟩
  · obtain ⟨b, hbI, hne⟩ := hI_nt.exists_ne t
    have htb : t < b := lt_of_le_of_ne (not_lt.mp fun hlt ↦ ha ⟨b, hbI, hlt⟩) hne.symm
    refine ⟨t, b, htb, ⟨le_rfl, htb.le⟩, hI_conv.ordConnected.out ht hbI, ?_⟩
    exact mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun y hy ↦
      ⟨not_lt.mp fun hlt ↦ ha ⟨y, hy.2, hlt⟩, hy.1.le⟩⟩

private lemma fderiv_slice_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E₁ × E₂ → F} {x : E₁} {v : E₂} (hg : DifferentiableAt ℝ g (x, v)) :
    fderiv ℝ (fun y ↦ g (y, v)) x = (fderiv ℝ g (x, v)).comp (ContinuousLinearMap.inl ℝ E₁ E₂) :=
  (hg.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))).fderiv

private theorem uniqueDiffOn_prod_univ_of_convex {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI_nt : I.Nontrivial) : UniqueDiffOn ℝ (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) := by
  refine UniqueDiffOn.prod (fun t ht ↦ ?_) uniqueDiffOn_univ
  obtain ⟨a, b, hab, htab, hsub, _⟩ := exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
  exact (uniqueDiffOn_Icc hab t htab).mono hsub

private theorem integral_vel_ibp {d : ℕ} {w : Ed(d) → ℝ} (hw : ContDiff ℝ 1 w)
    {h : Ed(d) → ℝ} (hh : ContDiff ℝ 1 h) (R : ℝ) (hsupp : ∀ v, R ≤ ‖v‖ → h v = 0)
    (e : Ed(d)) :
    ∫ v : Ed(d), w v * fderiv ℝ h v e = -∫ v : Ed(d), fderiv ℝ w v e * h v := by
  have hint_wh : Integrable (fun v ↦ w v * h v) :=
    integrable_of_compact_vel (hw.continuous.mul hh.continuous) R fun v hv ↦ by simp [hsupp v hv]
  have hint1 : Integrable (fun v ↦ w v * fderiv ℝ h v e) := by
    refine integrable_of_compact_vel
      (hw.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (R + 1) fun v hv ↦ ?_
    have hev : h =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
      Eventually.mono (ball_mem_nhds v zero_lt_one) fun u hu ↦ by
        have hu' := Metric.mem_ball.mp hu
        rw [dist_eq_norm, norm_sub_rev] at hu'
        exact hsupp u (by linarith [norm_sub_norm_le v u])
    simp [hev.fderiv_eq]
  have hint2 : Integrable (fun v ↦ fderiv ℝ w v e * h v) :=
    integrable_of_compact_vel
      (((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hh.continuous)
      R fun v hv ↦ by simp [hsupp v hv]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hint2 hint1 hint_wh
    (fun v _ ↦ hw.differentiable one_ne_zero v) (fun v _ ↦ hh.differentiable one_ne_zero v)

/-- Time differentiation under a compactly-supported velocity-moment integral. -/
theorem hasDerivWithinAt_integral_vel_mul {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hf_diff : ∀ t ∈ I, ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (w : Ed(d) → ℝ) (hw : Continuous w) {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ ∫ v : Ed(d), w v * f s x v)
      (∫ v : Ed(d), w v * deriv (fun s ↦ f s x v) t) I t := by
  by_cases hI_nt : I.Nontrivial
  · obtain ⟨a, b, hab, htab, hKI, hK_nhds⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht
    let K := Icc a b
    have hK_comp : IsCompact K := isCompact_Icc
    obtain ⟨R, _, hR_supp⟩ := hsupp K hKI hK_comp
    let F : ℝ × Ed(d) × Ed(d) → ℝ := fun p ↦ f p.1 p.2.1 p.2.2
    have hUD := uniqueDiffOn_prod_univ_of_convex (d := d) hI_conv hI_nt
    have hfd_cont : ContinuousOn (fderiv ℝ F) (I ×ˢ (univ : Set (Ed(d) × Ed(d)))) := by
      refine (hf_cd.continuousOn_fderivWithin hUD le_rfl).congr fun p hp ↦ ?_
      exact ((hf_diff p.1 hp.1 p.2.1 p.2.2).fderivWithin (hUD p hp)).symm
    have hfd_slice : ContinuousOn (fun p : ℝ × Ed(d) ↦ fderiv ℝ F (p.1, x, p.2))
        (K ×ˢ closedBall (0 : Ed(d)) (max R 1)) :=
      hfd_cont.comp (f := fun p : ℝ × Ed(d) ↦ (p.1, x, p.2))
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun p hp ↦ ⟨hKI hp.1, mem_univ _⟩
    have hcont_dt : ContinuousOn
        (fun p : ℝ × Ed(d) ↦ w p.2 * fderiv ℝ F (p.1, x, p.2) (1, 0, 0))
        (K ×ˢ closedBall (0 : Ed(d)) (max R 1)) :=
      (hw.comp continuous_snd).continuousOn.mul (hfd_slice.clm_apply continuousOn_const)
    obtain ⟨C, hC⟩ := (hK_comp.prod (isCompact_closedBall (0 : Ed(d))
      (max R 1))).exists_bound_of_continuousOn hcont_dt
    let bound : Ed(d) → ℝ := (closedBall (0 : Ed(d)) (max R 1 + 1)).indicator fun _ ↦ C
    have hbound_int : Integrable bound :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (C := C) measure_closedBall_lt_top.ne)
    have hcomp_t : ∀ s ∈ K, ∀ v : Ed(d), HasDerivAt (fun r ↦ f r x v)
        (fderiv ℝ F (s, x, v) (1, 0, 0)) s := fun s hs v ↦ by
      have harg : HasDerivAt (fun r : ℝ ↦ (r, x, v)) (1, (0 : Ed(d)), (0 : Ed(d))) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (x, v))
      exact (hf_diff s (hKI hs) x v).hasFDerivAt.comp_hasDerivAt s harg
    have hderiv_eq : ∀ s ∈ K, ∀ v, deriv (fun r ↦ f r x v) s = fderiv ℝ F (s, x, v) (1, 0, 0) :=
      fun s hs v ↦ (hcomp_t s hs v).deriv
    refine hasDerivWithinAt_integral_of_dominated_nhdsWithin (μ := volume) (I := I) (K := K)
      (F := fun s v ↦ w v * f s x v)
      (F' := fun s v ↦ w v * deriv (fun r ↦ f r x v) s)
      (bound := bound) htab (convex_Icc a b) hK_nhds ?_ ?_ ?_ hbound_int ?_
    · exact fun s hs ↦ (hw.mul (hf_cd.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun v ↦ ⟨hKI hs, mem_univ _⟩)).aestronglyMeasurable
    · exact integrable_of_compact_vel (hw.mul (hf_cd.continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        fun v ↦ ⟨ht, mem_univ _⟩)) R fun v hv ↦ by simp [hR_supp t htab x v hv]
    · refine fun s hs v ↦ ?_
      rw [hderiv_eq s hs v]
      by_cases hv : v ∈ closedBall (0 : Ed(d)) (max R 1)
      · have hv' : v ∈ closedBall (0 : Ed(d)) (max R 1 + 1) :=
          closedBall_subset_closedBall (by linarith) hv
        simpa [bound, hv'] using hC (s, v) ⟨hs, hv⟩
      · have hv_gt : max R 1 < ‖v‖ := by simpa [mem_closedBall, dist_zero_right] using hv
        have hf0 : ∀ r ∈ K, f r x v = 0 := fun r hr ↦
          hR_supp r hr x v ((le_max_left R 1).trans hv_gt.le)
        have hdw : HasDerivWithinAt (fun r ↦ f r x v) 0 K s :=
          (hasDerivWithinAt_const s K (0 : ℝ)).congr (fun r hr ↦ hf0 r hr) (hf0 s hs)
        have hdw' : HasDerivWithinAt (fun r ↦ f r x v) (deriv (fun r ↦ f r x v) s) K s := by
          rw [hderiv_eq s hs v]
          exact (hcomp_t s hs v).hasDerivWithinAt
        have hd_zero : deriv (fun r ↦ f r x v) s = 0 :=
          (uniqueDiffOn_Icc hab s hs).eq_deriv _ hdw' hdw
        rw [← hderiv_eq s hs v, hd_zero, mul_zero, norm_zero]
        by_cases hv' : v ∈ closedBall (0 : Ed(d)) (max R 1 + 1)
        · simp only [bound, indicator_of_mem hv']
          exact (norm_nonneg _).trans (hC (s, 0) ⟨hs, by simp⟩)
        · simp [bound, hv']
    · exact fun s hs v ↦ by
        rw [hderiv_eq s hs v]
        exact ((hcomp_t s hs v).const_mul (w v)).hasDerivWithinAt
  · have hI_eq : I = {t} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t, ht, hne⟩⟩
    rw [hI_eq, hasDerivWithinAt_iff_tendsto_slope]
    simp

/-- Spatial `ContDiff ℝ 1` regularity and differentiation under a velocity-moment integral. -/
theorem hasFDerivAt_integral_vel_mul {d : ℕ} {I : Set ℝ}
    {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (w : Ed(d) → ℝ) (hw : ContDiff ℝ 1 w) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ 1 (fun x ↦ ∫ v : Ed(d), w v * f t x v) ∧
      ∀ x z : Ed(d), fderiv ℝ (fun y ↦ ∫ v : Ed(d), w v * f t y v) x z =
        ∫ v : Ed(d), w v * fderiv ℝ (fun y ↦ f t y v) x z := by
  obtain ⟨R, _, hR_supp⟩ := hsupp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  let k : Set (Ed(d)) := closedBall 0 (max R 1)
  have hk_comp : IsCompact k := isCompact_closedBall 0 (max R 1)
  have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
    rw [← contDiffOn_univ]
    exact hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun p _ ↦ ⟨ht, mem_univ _⟩
  have hF_cd : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ w p.2 * f t p.1 p.2) :=
    (hw.comp contDiff_snd).mul hft
  have hzero : ∀ x, ∀ v ∈ kᶜ, w v * f t x v = 0 := fun x v hv ↦ by
    simp only [k, mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hv
    simp [hR_supp t rfl x v ((le_max_left R 1).trans hv.le)]
  have hfd_zero : ∀ x, ∀ v ∈ kᶜ, fderiv ℝ (fun y ↦ w v * f t y v) x = 0 := fun x v hv ↦ by
    have hev : (fun y ↦ w v * f t y v) = 0 := funext fun y ↦ hzero y v hv
    simp [hev]
  have hint_eq : ∀ x, ∫ v : Ed(d), w v * f t x v = ∫ v in k, w v * f t x v := fun x ↦
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hzero x)).symm
  have hhas : ∀ x, HasFDerivAt (fun y ↦ ∫ v : Ed(d), w v * f t y v)
      (∫ v in k, fderiv ℝ (fun y ↦ w v * f t y v) x) x := fun x ↦ by
    simp_rw [hint_eq]
    exact hasFDerivAt_integral_of_contDiffOn (μ := volume) univ_mem hk_comp
      hk_comp.measure_lt_top.ne subset_rfl hF_cd.contDiffOn
  have hfd_eq : ∀ x v : Ed(d), fderiv ℝ (fun y ↦ w v * f t y v) x =
      (fderiv ℝ (fun q : Ed(d) × Ed(d) ↦ w q.2 * f t q.1 q.2) (x, v)).comp
        (ContinuousLinearMap.inl ℝ (Ed(d)) (Ed(d))) := fun x v ↦
    fderiv_slice_fst (g := fun q : Ed(d) × Ed(d) ↦ w q.2 * f t q.1 q.2)
      (hF_cd.differentiable one_ne_zero (x, v))
  have hcont_fd : Continuous fun p : Ed(d) × Ed(d) ↦ fderiv ℝ (fun y ↦ w p.2 * f t y p.2) p.1 := by
    simp_rw [fun p : Ed(d) × Ed(d) ↦ hfd_eq p.1 p.2]
    exact (hF_cd.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hfd_cont : Continuous fun x ↦ ∫ v in k, fderiv ℝ (fun y ↦ w v * f t y v) x := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ 1).prod hk_comp).exists_bound_of_continuousOn
      hcont_fd.continuousOn
    refine continuousAt_of_dominated (μ := volume.restrict k)
      (F := fun x v ↦ fderiv ℝ (fun y ↦ w v * f t y v) x) (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x ↦
        (hcont_fd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with v hv
      exact hC (x, v) ⟨ball_subset_closedBall hx, hv⟩
    · have : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk_comp.measure_lt_top⟩
      exact integrable_const C
    · exact Eventually.of_forall fun v ↦
        (hcont_fd.comp (continuous_id.prodMk continuous_const)).continuousAt
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hhas x).differentiableAt, ?_⟩, fun x z ↦ ?_⟩
  · simpa only [show fderiv ℝ (fun y ↦ ∫ v : Ed(d), w v * f t y v) =
        fun x ↦ ∫ v in k, fderiv ℝ (fun y ↦ w v * f t y v) x from
        funext fun x ↦ (hhas x).fderiv] using hfd_cont
  · have hint_fd : Integrable (fun v ↦ fderiv ℝ (fun y ↦ w v * f t y v) x)
        (volume.restrict k) :=
      (hcont_fd.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        hk_comp
    rw [(hhas x).fderiv, ContinuousLinearMap.integral_apply hint_fd z]
    have hpt : ∀ v, fderiv ℝ (fun y ↦ w v * f t y v) x z =
        w v * fderiv ℝ (fun y ↦ f t y v) x z := fun v ↦ by
      have hdv : DifferentiableAt ℝ (fun y ↦ f t y v) x :=
        show DifferentiableAt ℝ ((fun q : Ed(d) × Ed(d) ↦ f t q.1 q.2) ∘ fun y ↦ (y, v)) x from
          (hft.differentiable one_ne_zero (x, v)).comp x
            ((differentiableAt_id).prodMk (differentiableAt_const v))
      rw [(hdv.hasFDerivAt.const_mul (w v)).fderiv]; rfl
    simp_rw [hpt]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
    have h0 := hfd_zero x v hv
    rw [← hpt v, h0, zero_apply]

/-- Joint `(t, x)` continuity of a compactly-velocity-supported integral on `I ×ˢ univ`. -/
theorem continuousOn_integral_vel_of_compactSupport {d : ℕ} {I : Set ℝ}
    (hI_conv : Convex ℝ I) {g : ℝ → Ed(d) → Ed(d) → ℝ}
    (hg_cont : ContinuousOn (fun p : ℝ × Ed(d) × Ed(d) ↦ g p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → g t x v = 0) :
    ContinuousOn (fun p : ℝ × Ed(d) ↦ ∫ v : Ed(d), g p.1 p.2 v) (I ×ˢ univ) := by
  by_cases hI_nt : I.Nontrivial
  · intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    obtain ⟨a, b, _, htab, hKI, hK_nhds⟩ :=
      exists_Icc_subset_nhdsWithin_of_convex hI_conv hI_nt ht₀
    let K := Icc a b
    obtain ⟨R, _, hR_supp⟩ := hsupp K hKI isCompact_Icc
    let k := closedBall (0 : Ed(d)) (max R 1)
    have hk_comp : IsCompact k := isCompact_closedBall 0 (max R 1)
    have heq : ∀ p ∈ K ×ˢ (univ : Set (Ed(d))),
        ∫ v : Ed(d), g p.1 p.2 v = ∫ v in k, g p.1 p.2 v := fun p hp ↦
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
        rw [mem_closedBall, dist_zero_right, not_le] at hv
        exact hR_supp p.1 hp.1 p.2 v ((le_max_left R 1).trans hv.le)).symm
    have hnhds : K ×ˢ closedBall x₀ 1 ∈ 𝓝[I ×ˢ univ] (t₀, x₀) := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod hK_nhds (closedBall_mem_nhds x₀ zero_lt_one)
    have hg_comp : ContinuousOn (fun p : (ℝ × Ed(d)) × Ed(d) ↦ g p.1.1 p.1.2 p.2)
        ((K ×ˢ closedBall x₀ 1) ×ˢ k) :=
      hg_cont.comp (f := fun p : (ℝ × Ed(d)) × Ed(d) ↦ (p.1.1, p.1.2, p.2))
        (by fun_prop) fun p hp ↦ ⟨hKI hp.1.1, mem_univ _⟩
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod (isCompact_closedBall x₀ 1)).prod
      hk_comp).exists_bound_of_continuousOn hg_comp
    have hcont_k : ContinuousWithinAt (fun p : ℝ × Ed(d) ↦ ∫ v in k, g p.1 p.2 v)
        (I ×ˢ univ) (t₀, x₀) := by
      refine continuousWithinAt_of_dominated (μ := volume.restrict k)
        (F := fun (p : ℝ × Ed(d)) (v : Ed(d)) ↦ g p.1 p.2 v) (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
      · refine Eventually.mono hnhds fun p hp ↦ ?_
        exact (hg_cont.comp_continuous (continuous_const.prodMk
          (continuous_const.prodMk continuous_id))
          fun v ↦ ⟨hKI hp.1, mem_univ _⟩).aestronglyMeasurable
      · refine Eventually.mono hnhds fun p hp ↦ ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with v hv
        exact hC ((p, v)) ⟨hp, hv⟩
      · have : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk_comp.measure_lt_top⟩
        exact integrable_const C
      · refine ae_of_all _ fun v ↦ ?_
        have hg_v : ContinuousOn (fun p : ℝ × Ed(d) ↦ g p.1 p.2 v) (I ×ˢ univ) :=
          hg_cont.comp (s := I ×ˢ univ) (t := I ×ˢ univ)
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
            (fun p hp ↦ ⟨hp.1, mem_univ _⟩)
        exact hg_v (t₀, x₀) ⟨ht₀, mem_univ _⟩
    exact hcont_k.congr_of_eventuallyEq
      (Eventually.mono hnhds fun p hp ↦ heq p ⟨hp.1, mem_univ _⟩)
      (heq (t₀, x₀) ⟨htab, mem_univ _⟩)
  · intro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
    have hI_eq : I = {t₀} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨ht₀, fun y hy ↦ by_contra fun hne ↦ hI_nt ⟨y, hy, t₀, ht₀, hne⟩⟩
    subst hI_eq
    have hcont_x : Continuous fun x ↦ ∫ v : Ed(d), g t₀ x v := by
      obtain ⟨R, _, hR_supp⟩ := hsupp {t₀} subset_rfl isCompact_singleton
      let k := closedBall (0 : Ed(d)) (max R 1)
      have hk_comp : IsCompact k := isCompact_closedBall 0 (max R 1)
      have heq : ∀ x, ∫ v : Ed(d), g t₀ x v = ∫ v in k, g t₀ x v := fun x ↦
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
          rw [mem_closedBall, dist_zero_right, not_le] at hv
          exact hR_supp t₀ rfl x v ((le_max_left R 1).trans hv.le)).symm
      simp_rw [heq]
      refine continuous_iff_continuousAt.mpr fun x₁ ↦ ?_
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x₁ 1).prod hk_comp).exists_bound_of_continuousOn
        (hg_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
          fun p _ ↦ ⟨rfl, mem_univ _⟩)
      refine continuousAt_of_dominated (μ := volume.restrict k)
        (F := fun x v ↦ g t₀ x v) (bound := fun _ ↦ C) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun x ↦ (hg_cont.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          fun v ↦ ⟨rfl, mem_univ _⟩).aestronglyMeasurable
      · filter_upwards [ball_mem_nhds x₁ zero_lt_one] with x hx
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with v hv
        exact hC (x, v) ⟨ball_subset_closedBall hx, hv⟩
      · have : IsFiniteMeasure (volume.restrict k) := ⟨by simpa using hk_comp.measure_lt_top⟩
        exact integrable_const C
      · exact ae_of_all _ fun v ↦ (hg_cont.comp_continuous
          (continuous_const.prodMk (continuous_id.prodMk continuous_const))
          fun x ↦ ⟨rfl, mem_univ _⟩).continuousAt
    refine (hcont_x.comp continuous_snd).continuousAt.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem self_mem_nhdsWithin fun p hp ↦ ?_) rfl
    change (∫ v : Ed(d), g p.1 p.2 v) = ∫ v : Ed(d), g t₀ p.2 v
    rw [show p.1 = t₀ from hp.1]

/-- Master velocity-moment balance identity for any smooth weight `w : Ed(d) → ℝ` along a smooth
compactly-velocity-supported Vlasov transport solution. -/
private theorem hasDerivWithinAt_vlasov_moment_balance {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {E : ℝ → Ed(d) → Ed(d)} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hf_diff : ∀ t ∈ I, ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (hvlasov : ∀ t ∈ I, ∀ x v, vlasovTransportEval d E f t x v = 0)
    (w : Ed(d) → ℝ) (hw : ContDiff ℝ 1 w) {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ ∫ v : Ed(d), w v * f s x v)
      (-∑ j : Fin d, fderiv ℝ (fun y ↦ ∫ v : Ed(d), (v j * w v) * f t y v) x
        (EuclideanSpace.single j 1) + ∫ v : Ed(d), fderiv ℝ w v (E t x) * f t x v) I t := by
  obtain ⟨R, _, hR_supp⟩ := hsupp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
    rw [← contDiffOn_univ]
    exact hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun p _ ↦ ⟨ht, mem_univ _⟩
  have hfd_x_cont : Continuous fun v : Ed(d) ↦ fderiv ℝ (fun y ↦ f t y v) x := by
    have hfd_eq : ∀ v : Ed(d), fderiv ℝ (fun y ↦ f t y v) x =
        (fderiv ℝ (fun q : Ed(d) × Ed(d) ↦ f t q.1 q.2) (x, v)).comp
          (ContinuousLinearMap.inl ℝ (Ed(d)) (Ed(d))) := fun v ↦
      fderiv_slice_fst (g := fun q : Ed(d) × Ed(d) ↦ f t q.1 q.2)
        (hft.differentiable one_ne_zero (x, v))
    simp_rw [hfd_eq]
    exact ((hft.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hdt := hasDerivWithinAt_integral_vel_mul hI_conv hf_cd hf_diff hsupp w hw.continuous ht x
  have hflux : ∀ j : Fin d, fderiv ℝ (fun y ↦ ∫ v : Ed(d), (v j * w v) * f t y v) x
      (EuclideanSpace.single j 1) =
      ∫ v : Ed(d), (v j * w v) * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single j 1) :=
    fun j ↦ (hasFDerivAt_integral_vel_mul hf_cd hsupp _
      ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul hw) ht).2 x (EuclideanSpace.single j 1)
  have hsum_flux : ∑ j : Fin d, fderiv ℝ (fun y ↦ ∫ v : Ed(d), (v j * w v) * f t y v) x
      (EuclideanSpace.single j 1) = ∫ v : Ed(d), w v * fderiv ℝ (fun y ↦ f t y v) x v := by
    simp_rw [hflux]
    have hint_j : ∀ j ∈ Finset.univ, Integrable (fun v : Ed(d) ↦
        (v j * w v) * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single j 1)) := fun j _ ↦
      integrable_of_compact_vel (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul hw.continuous).mul
        (hfd_x_cont.clm_apply continuous_const)) (R + 1) fun v hv ↦ by
        have hev : (fun y ↦ f t y v) = 0 := funext fun y ↦ hR_supp t rfl y v (by linarith)
        simp [hev]
    rw [← integral_finsetSum _ hint_j]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ j : Fin d, v j * w v * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single j 1)
        = w v * ∑ j : Fin d, v j * fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single j 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = w v * fderiv ℝ (fun y ↦ f t y v) x (∑ j : Fin d, v j • EuclideanSpace.single j 1) := by
          simp [map_sum, map_smul, smul_eq_mul]
      _ = w v * fderiv ℝ (fun y ↦ f t y v) x v := by rw [← hv_sum]
  have hfx : ContDiff ℝ 1 (fun u ↦ f t x u) := hft.comp (contDiff_const.prodMk contDiff_id)
  have hibp_v : -∫ v : Ed(d), w v * fderiv ℝ (fun u ↦ f t x u) v (E t x) =
      ∫ v : Ed(d), fderiv ℝ w v (E t x) * f t x v := by
    rw [integral_vel_ibp hw hfx R (hR_supp t rfl x) (E t x), neg_neg]
  have hint1 : Integrable (fun v : Ed(d) ↦ -(w v * fderiv ℝ (fun y ↦ f t y v) x v)) :=
    integrable_of_compact_vel (hw.continuous.mul (hfd_x_cont.clm_apply continuous_id)).neg
      (R + 1) fun v hv ↦ by
        have hev : (fun y ↦ f t y v) = 0 := funext fun y ↦ hR_supp t rfl y v (by linarith)
        simp [hev]
  have hint2 : Integrable (fun v : Ed(d) ↦ w v * fderiv ℝ (fun u ↦ f t x u) v (E t x)) :=
    integrable_of_compact_vel
      (hw.continuous.mul ((hfx.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      (R + 1) fun v hv ↦ by
        have hev : (fun u ↦ f t x u) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
          Eventually.mono (ball_mem_nhds v zero_lt_one) fun u hu ↦ by
            have hu' := Metric.mem_ball.mp hu
            rw [dist_eq_norm, norm_sub_rev] at hu'
            exact hR_supp t rfl x u (by linarith [norm_sub_norm_le v u])
        simp [hev.fderiv_eq]
  have hdt_pt : (fun v ↦ w v * deriv (fun s ↦ f s x v) t) =
      (fun v ↦ -(w v * fderiv ℝ (fun y ↦ f t y v) x v) -
        w v * fderiv ℝ (fun u ↦ f t x u) v (E t x)) := funext fun v ↦ by
    have h0 := hvlasov t ht x v
    rw [vlasovTransportEval_apply] at h0
    have h0' : deriv (fun s ↦ f s x v) t =
        -(fderiv ℝ (fun y ↦ f t y v) x v) - fderiv ℝ (fun u ↦ f t x u) v (E t x) := by
      linarith
    rw [h0']; ring
  rw [hdt_pt, integral_sub hint1 hint2, integral_neg, ← hsum_flux, sub_eq_add_neg, hibp_v] at hdt
  exact hdt

/-- Exact local continuity equation $\partial_t \rho + \nabla_x \cdot J = 0$ for any smooth
compactly-velocity-supported solution of the Vlasov transport equation. -/
theorem hasDerivWithinAt_vlasovMacroscopicDensity {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {E : ℝ → Ed(d) → Ed(d)} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hf_diff : ∀ t ∈ I, ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (hvlasov : ∀ t ∈ I, ∀ x v, vlasovTransportEval d E f t x v = 0)
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ vlasovMacroscopicDensity d f s x)
      (-spatialDiv d (vlasovMomentumDensity d f t) x) I t := by
  have hm := hasDerivWithinAt_vlasov_moment_balance hI_conv hf_cd hf_diff hsupp hvlasov
    (fun _ ↦ 1) contDiff_const ht x
  obtain ⟨R, _, hR_supp⟩ := hsupp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
    rw [← contDiffOn_univ]
    exact hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun p _ ↦ ⟨ht, mem_univ _⟩
  have hJ : ∀ y j, (∫ v : Ed(d), v j * f t y v) = vlasovMomentumDensity d f t y j :=
    fun y j ↦ by
      have hint_J : Integrable (fun v : Ed(d) ↦ f t y v • v) :=
        integrable_of_compact_vel ((hft.continuous.comp
          (continuous_const.prodMk continuous_id)).smul continuous_id) R
          fun v hv ↦ by simp [hR_supp t rfl y v hv]
      exact (vlasovMomentumDensity_coord d f t y hint_J j).symm
  have h0 : ∫ v : Ed(d), fderiv ℝ (fun _ : Ed(d) ↦ (1 : ℝ)) v (E t x) * f t x v = 0 := by
    simp [fderiv_const_apply]
  rw [h0, add_zero] at hm
  simp only [one_mul, mul_one, hJ] at hm
  simpa only [vlasovMacroscopicDensity_def, spatialDiv_apply] using hm

/-- Exact local momentum balance $\partial_t J_i + \sum_j \partial_{x_j} M_{ij} = \rho E_i$. -/
theorem hasDerivWithinAt_vlasovMomentumDensity {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {E : ℝ → Ed(d) → Ed(d)} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hf_diff : ∀ t ∈ I, ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (hvlasov : ∀ t ∈ I, ∀ x v, vlasovTransportEval d E f t x v = 0)
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ vlasovMomentumDensity d f s x i)
      (-∑ j : Fin d, fderiv ℝ (fun y ↦ vlasovMomentumFlux d f t y i j) x
        (EuclideanSpace.single j 1) + vlasovMacroscopicDensity d f t x * E t x i) I t := by
  have hm := hasDerivWithinAt_vlasov_moment_balance hI_conv hf_cd hf_diff hsupp hvlasov
    (fun v ↦ v i) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff ht x
  have hcoord : ∀ s ∈ I, ∀ y, vlasovMomentumDensity d f s y i =
      ∫ v : Ed(d), v i * f s y v := fun s hs y ↦ by
    obtain ⟨Rs, _, hRs⟩ := hsupp {s} (singleton_subset_iff.mpr hs) isCompact_singleton
    refine vlasovMomentumDensity_coord d f s y ?_ i
    exact integrable_of_compact_vel ((hf_cd.continuousOn.comp_continuous (continuous_const.prodMk
      (continuous_const.prodMk continuous_id)) fun v ↦ ⟨hs, mem_univ _⟩).smul continuous_id)
      Rs fun v hv ↦ by simp [hRs s rfl y v hv]
  have hfd_w : ∀ v : Ed(d), fderiv ℝ (fun u : Ed(d) ↦ u i) v (E t x) = E t x i := fun v ↦ by
    change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) v (E t x) = E t x i
    rw [(EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.fderiv]
    rfl
  simp_rw [hfd_w, integral_const_mul, mul_comm (E t x i)] at hm
  have hflux : ∀ y j, (∫ v : Ed(d), (v j * v i) * f t y v) = vlasovMomentumFlux d f t y i j :=
    fun y j ↦ by simp [vlasovMomentumFlux_apply, mul_comm]
  simp_rw [hflux] at hm
  rw [← vlasovMacroscopicDensity_apply d f t x] at hm
  exact hm.congr (fun s hs ↦ hcoord s hs x) (hcoord t ht x)

/-- Exact local kinetic energy balance $\partial_t E_{\mathrm{kin}} + \nabla_x \cdot Q =
\langle J, E\rangle$. -/
theorem hasDerivWithinAt_vlasovKineticEnergyDensity {d : ℕ} {I : Set ℝ} (hI_conv : Convex ℝ I)
    {E : ℝ → Ed(d) → Ed(d)} {f : ℝ → Ed(d) → Ed(d) → ℝ}
    (hf_cd : ContDiffOn ℝ 1 (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (I ×ˢ univ))
    (hf_diff : ∀ t ∈ I, ∀ x v,
      DifferentiableAt ℝ (fun p : ℝ × Ed(d) × Ed(d) ↦ f p.1 p.2.1 p.2.2) (t, x, v))
    (hsupp : ∀ K ⊆ I, IsCompact K → ∃ R > 0, ∀ t ∈ K, ∀ x v, R ≤ ‖v‖ → f t x v = 0)
    (hvlasov : ∀ t ∈ I, ∀ x v, vlasovTransportEval d E f t x v = 0)
    {t : ℝ} (ht : t ∈ I) (x : Ed(d)) :
    HasDerivWithinAt (fun s ↦ vlasovKineticEnergyDensity d f s x)
      (-spatialDiv d (vlasovEnergyFlux d f t) x +
        ⟪vlasovMomentumDensity d f t x, E t x⟫) I t := by
  have hw_cd : ContDiff ℝ 1 (fun v : Ed(d) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hm := hasDerivWithinAt_vlasov_moment_balance hI_conv hf_cd hf_diff hsupp hvlasov
    _ hw_cd ht x
  obtain ⟨R, _, hR_supp⟩ := hsupp {t} (singleton_subset_iff.mpr ht) isCompact_singleton
  have hft : ContDiff ℝ 1 (fun p : Ed(d) × Ed(d) ↦ f t p.1 p.2) := by
    rw [← contDiffOn_univ]
    exact hf_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun p _ ↦ ⟨ht, mem_univ _⟩
  have hQ : ∀ y j, (∫ v : Ed(d), (v j * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) * f t y v) =
      vlasovEnergyFlux d f t y j := fun y j ↦ by
    have hint_Q : Integrable (fun v : Ed(d) ↦ (‖v‖ ^ 2 * f t y v) • v) :=
      integrable_of_compact_vel (((continuous_norm.pow 2).mul
        (hft.continuous.comp (continuous_const.prodMk continuous_id))).smul continuous_id) R
        fun v hv ↦ by simp [hR_supp t rfl y v hv]
    rw [vlasovEnergyFlux_coord d f t y hint_Q j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
  have hfd_w : ∀ v : Ed(d), fderiv ℝ (fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) v (E t x) =
      ⟪v, E t x⟫ := fun v ↦ by
    have hnorm : (fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) =
        fun u ↦ (1 / 2 : ℝ) * ⟪id u, id u⟫ := funext fun u ↦ by rw [real_inner_self_eq_norm_sq]; rfl
    have hd := ((hasFDerivAt_id v).inner ℝ (hasFDerivAt_id v)).const_mul (1 / 2 : ℝ)
    rw [hnorm, hd.fderiv]
    simp [fderivInnerCLM_apply, real_inner_comm]
    ring
  have hint_J : Integrable (fun v : Ed(d) ↦ f t x v • v) :=
    integrable_of_compact_vel ((hft.continuous.comp
      (continuous_const.prodMk continuous_id)).smul continuous_id) R
      fun v hv ↦ by simp [hR_supp t rfl x v hv]
  have hin : ∫ v : Ed(d), fderiv ℝ (fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) v (E t x) * f t x v =
      ⟪vlasovMomentumDensity d f t x, E t x⟫ := by
    simp_rw [hfd_w]
    have hc := (innerSL ℝ (E t x)).integral_comp_comm hint_J
    simp only [innerSL_apply_apply] at hc
    calc ∫ v : Ed(d), ⟪v, E t x⟫ * f t x v
        = ∫ v : Ed(d), ⟪E t x, f t x v • v⟫ :=
          integral_congr_ae (Eventually.of_forall fun v ↦ by
            dsimp only; rw [real_inner_smul_right, real_inner_comm v, mul_comm])
      _ = ⟪E t x, ∫ v : Ed(d), f t x v • v⟫ := hc
      _ = ⟪vlasovMomentumDensity d f t x, E t x⟫ := by
          rw [real_inner_comm, vlasovMomentumDensity_apply]
  have hdiv_eq : ∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∫ v : Ed(d), (v j * ((1 / 2 : ℝ) * ‖v‖ ^ 2)) * f t y v) x
        (EuclideanSpace.single j 1) =
      spatialDiv d (vlasovEnergyFlux d f t) x := by
    simp_rw [hQ]; rfl
  have hekin : ∀ s, vlasovKineticEnergyDensity d f s x =
      ∫ v : Ed(d), ((1 / 2 : ℝ) * ‖v‖ ^ 2) * f s x v := fun s ↦ by
    rw [vlasovKineticEnergyDensity_apply, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
  rw [hdiv_eq, hin] at hm
  exact hm.congr (fun s _ ↦ hekin s) (hekin t)

end VelocityMoments

end KineticTransport

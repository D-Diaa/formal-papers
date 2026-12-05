module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Desynchronized Logarithmic-Oscillation Profiles and Block Wronskian Matrices

This module develops the real-analytic forcing profiles and $2n \times 2n$ block-identity Wronskian
matrices underlying critical endpoint-connecting and open-ended trajectories for second-order
kinetic transport operators.

## Main declarations

* `KineticGeometry.logOscCos`, `KineticGeometry.logOscSin`,
  `KineticGeometry.derivLogOscCos`, `KineticGeometry.derivLogOscSin`,
  `KineticGeometry.secondDerivLogOscCos`, `KineticGeometry.secondDerivLogOscSin`,
  `KineticGeometry.logOsc_wronskian`: the desynchronized logarithmic-oscillation basis
  $g_1(r) = r^{3/2} \cos(\log r)$ and $g_2(r) = r^{3/2} \sin(\log r)$, their $C^1$ regularity
  across $r = 0$, second derivatives on $(0, \infty)$, quantitative $r^{3/2}$, $r^{1/2}$, and
  $r^{-1/2}$ bounds, and the exact scalar Wronskian identity
  $g_1(r) \dot{g}_2(r) - \dot{g}_1(r) g_2(r) = r^2$.
* `KineticGeometry.mat2`, `KineticGeometry.act2x2`, `KineticGeometry.act2x2LinearMap`,
  `KineticGeometry.blockLift2x2`, `KineticGeometry.det_blockLift2x2`: scalar $2 \times 2$ matrix
  actions on $E \times E$ and their $2n \times 2n$ block-identity lifts with exact determinant
  $(\det M)^n$.
* `KineticGeometry.wronskian2x2`, `KineticGeometry.wronskianInv2x2`,
  `KineticGeometry.scale2x2`, `KineticGeometry.drift2x2`,
  `KineticGeometry.expMatrix2x2`, `KineticGeometry.expMatrixInv2x2`,
  `KineticGeometry.connectMatrixA2x2`, `KineticGeometry.connectMatrixAInv2x2`,
  `KineticGeometry.connectMatrixB2x2`: the Wronskian, almost-exponential Jacobian, and endpoint
  connecting matrices $\mathcal{W}(r)$, $\mathcal{D}_\delta$, $\mathcal{E}_\delta(r)$,
  $\mathcal{A}_\delta(r)$, and $\mathcal{B}_\delta(r)$, with exact determinants $r^{2n}$, explicit
  two-sided inverses, critical $O(r^{-1/2})$ second-column bounds, and positivity of
  $\det \mathcal{B}_\delta(r)$ near $r = 0$.

## References

* E. Lanconelli and D. Morbidelli, *On the Poincaré inequality for vector fields*, Ark. Mat. 38
  (2000), 327--342.
* J. Guerand and C. Mouhot, *Quantitative De Giorgi methods in kinetic theory*, J. Éc. polytech.
  Math. 9 (2022), 1159--1181.
* L. Niebel and R. Zacher, *On a kinetic Poincaré inequality and beyond*, J. Funct. Anal. 289
  (2025), 110899.
-/

public section

noncomputable section

open Filter Function Metric Set TopologicalSpace
open scoped Matrix Topology

namespace KineticGeometry

universe u

/-! ### 1. Desynchronized Logarithmic-Oscillation Forcings and Scalar Wronskian -/

section LogOscForcing

/-- Cosine logarithmic-oscillation forcing profile $g_1(r) = r^{3/2} \cos(\log r)$ for $r > 0$,
extended by $0$ for $r \le 0$. -/
def logOscCos (r : ℝ) : ℝ :=
  if 0 < r then r ^ ((3 : ℝ) / 2) * Real.cos (Real.log r) else 0

/-- Definitional unfolding of `logOscCos`. -/
theorem logOscCos_def (r : ℝ) :
    logOscCos r = if 0 < r then r ^ ((3 : ℝ) / 2) * Real.cos (Real.log r) else 0 := (rfl)

/-- Sine logarithmic-oscillation forcing profile $g_2(r) = r^{3/2} \sin(\log r)$ for $r > 0$,
extended by $0$ for $r \le 0$. -/
def logOscSin (r : ℝ) : ℝ :=
  if 0 < r then r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r) else 0

/-- Definitional unfolding of `logOscSin`. -/
theorem logOscSin_def (r : ℝ) :
    logOscSin r = if 0 < r then r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r) else 0 := (rfl)

/-- First derivative $\dot{g}_1(r) = r^{1/2}(\frac{3}{2} \cos(\log r) - \sin(\log r))$ for $r > 0$,
extended by $0$ for $r \le 0$. -/
def derivLogOscCos (r : ℝ) : ℝ :=
  if 0 < r then r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r))
  else 0

/-- Definitional unfolding of `derivLogOscCos`. -/
theorem derivLogOscCos_def (r : ℝ) :
    derivLogOscCos r =
      if 0 < r then
        r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r))
      else 0 := (rfl)

/-- First derivative $\dot{g}_2(r) = r^{1/2}(\frac{3}{2} \sin(\log r) + \cos(\log r))$ for $r > 0$,
extended by $0$ for $r \le 0$. -/
def derivLogOscSin (r : ℝ) : ℝ :=
  if 0 < r then r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r))
  else 0

/-- Definitional unfolding of `derivLogOscSin`. -/
theorem derivLogOscSin_def (r : ℝ) :
    derivLogOscSin r =
      if 0 < r then
        r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r))
      else 0 := (rfl)

/-- Second derivative $\ddot{g}_1(r) = r^{-1/2}(-\frac{1}{4}\cos(\log r) - 2\sin(\log r))$ for
$r > 0$, extended by $0$ for $r \le 0$. -/
def secondDerivLogOscCos (r : ℝ) : ℝ :=
  if 0 < r then
    r ^ (-(1 : ℝ) / 2) * (-(1 / 4 : ℝ) * Real.cos (Real.log r) - 2 * Real.sin (Real.log r))
  else 0

/-- Definitional unfolding of `secondDerivLogOscCos`. -/
theorem secondDerivLogOscCos_def (r : ℝ) :
    secondDerivLogOscCos r =
      if 0 < r then
        r ^ (-(1 : ℝ) / 2) * (-(1 / 4 : ℝ) * Real.cos (Real.log r) - 2 * Real.sin (Real.log r))
      else 0 := (rfl)

/-- Second derivative $\ddot{g}_2(r) = r^{-1/2}(-\frac{1}{4}\sin(\log r) + 2\cos(\log r))$ for
$r > 0$, extended by $0$ for $r \le 0$. -/
def secondDerivLogOscSin (r : ℝ) : ℝ :=
  if 0 < r then
    r ^ (-(1 : ℝ) / 2) * (-(1 / 4 : ℝ) * Real.sin (Real.log r) + 2 * Real.cos (Real.log r))
  else 0

/-- Definitional unfolding of `secondDerivLogOscSin`. -/
theorem secondDerivLogOscSin_def (r : ℝ) :
    secondDerivLogOscSin r =
      if 0 < r then
        r ^ (-(1 : ℝ) / 2) * (-(1 / 4 : ℝ) * Real.sin (Real.log r) + 2 * Real.cos (Real.log r))
      else 0 := (rfl)

@[simp] theorem logOscCos_zero : logOscCos 0 = 0 := by simp [logOscCos]

@[simp] theorem logOscSin_zero : logOscSin 0 = 0 := by simp [logOscSin]

@[simp] theorem derivLogOscCos_zero : derivLogOscCos 0 = 0 := by simp [derivLogOscCos]

@[simp] theorem derivLogOscSin_zero : derivLogOscSin 0 = 0 := by simp [derivLogOscSin]

@[simp] theorem logOscCos_one : logOscCos 1 = 1 := by simp [logOscCos]

@[simp] theorem logOscSin_one : logOscSin 1 = 0 := by simp [logOscSin]

@[simp] theorem derivLogOscCos_one : derivLogOscCos 1 = 3 / 2 := by simp [derivLogOscCos]

@[simp] theorem derivLogOscSin_one : derivLogOscSin 1 = 1 := by simp [derivLogOscSin]

/-- Pointwise growth bound $|g_1(r)| \le r^{3/2}$ for $r \ge 0$. -/
theorem abs_logOscCos_le {r : ℝ} (hr : 0 ≤ r) : |logOscCos r| ≤ r ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [logOscCos]
  · simp only [logOscCos, hpos, ↓reduceIte, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (Real.abs_cos_le_one _)

/-- Pointwise growth bound $|g_2(r)| \le r^{3/2}$ for $r \ge 0$. -/
theorem abs_logOscSin_le {r : ℝ} (hr : 0 ≤ r) : |logOscSin r| ≤ r ^ ((3 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [logOscSin]
  · simp only [logOscSin, hpos, ↓reduceIte, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hpos.le _) (Real.abs_sin_le_one _)

/-- Pointwise growth bound $|\dot{g}_1(r)| \le \frac{5}{2} r^{1/2}$ for $r \ge 0$. -/
theorem abs_derivLogOscCos_le {r : ℝ} (hr : 0 ≤ r) :
    |derivLogOscCos r| ≤ (5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [derivLogOscCos]
  · simp only [derivLogOscCos, hpos, ↓reduceIte, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have htrig : |(3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)| ≤ 5 / 2 := by
      have hc := Real.abs_cos_le_one (Real.log r)
      have hs := Real.abs_sin_le_one (Real.log r)
      linarith [abs_sub ((3 / 2 : ℝ) * Real.cos (Real.log r)) (Real.sin (Real.log r)),
        abs_mul (3 / 2 : ℝ) (Real.cos (Real.log r)), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [Real.rpow_nonneg hpos.le ((1 : ℝ) / 2)]

/-- Pointwise growth bound $|\dot{g}_2(r)| \le \frac{5}{2} r^{1/2}$ for $r \ge 0$. -/
theorem abs_derivLogOscSin_le {r : ℝ} (hr : 0 ≤ r) :
    |derivLogOscSin r| ≤ (5 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp [derivLogOscSin]
  · simp only [derivLogOscSin, hpos, ↓reduceIte, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    have htrig : |(3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)| ≤ 5 / 2 := by
      have hc := Real.abs_cos_le_one (Real.log r)
      have hs := Real.abs_sin_le_one (Real.log r)
      linarith [abs_add_le ((3 / 2 : ℝ) * Real.sin (Real.log r)) (Real.cos (Real.log r)),
        abs_mul (3 / 2 : ℝ) (Real.sin (Real.log r)), abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [Real.rpow_nonneg hpos.le ((1 : ℝ) / 2)]

/-- Pointwise singularity bound $|\ddot{g}_1(r)| \le \frac{9}{4} r^{-1/2}$ for $r > 0$. -/
theorem abs_secondDerivLogOscCos_le {r : ℝ} (hr : 0 < r) :
    |secondDerivLogOscCos r| ≤ (9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2) := by
  simp only [secondDerivLogOscCos, hr, ↓reduceIte, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have htrig : |-(1 / 4 : ℝ) * Real.cos (Real.log r) - 2 * Real.sin (Real.log r)| ≤ 9 / 4 := by
    have hc := Real.abs_cos_le_one (Real.log r)
    have hs := Real.abs_sin_le_one (Real.log r)
    have h1 : |-(1 / 4 : ℝ) * Real.cos (Real.log r)| ≤ 1 / 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    have h2 : |2 * Real.sin (Real.log r)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith [abs_sub (-(1 / 4 : ℝ) * Real.cos (Real.log r)) (2 * Real.sin (Real.log r))]
  nlinarith [Real.rpow_nonneg hr.le (-(1 : ℝ) / 2)]

/-- Pointwise singularity bound $|\ddot{g}_2(r)| \le \frac{9}{4} r^{-1/2}$ for $r > 0$. -/
theorem abs_secondDerivLogOscSin_le {r : ℝ} (hr : 0 < r) :
    |secondDerivLogOscSin r| ≤ (9 / 4 : ℝ) * r ^ (-(1 : ℝ) / 2) := by
  simp only [secondDerivLogOscSin, hr, ↓reduceIte, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr _)]
  have htrig : |-(1 / 4 : ℝ) * Real.sin (Real.log r) + 2 * Real.cos (Real.log r)| ≤ 9 / 4 := by
    have hc := Real.abs_cos_le_one (Real.log r)
    have hs := Real.abs_sin_le_one (Real.log r)
    have h1 : |-(1 / 4 : ℝ) * Real.sin (Real.log r)| ≤ 1 / 4 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith
    have h2 : |2 * Real.cos (Real.log r)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith [abs_add_le (-(1 / 4 : ℝ) * Real.sin (Real.log r)) (2 * Real.cos (Real.log r))]
  nlinarith [Real.rpow_nonneg hr.le (-(1 : ℝ) / 2)]

/-- First derivative of `logOscCos` at every $r > 0$. -/
theorem hasDerivAt_logOscCos {r : ℝ} (hr : 0 < r) :
    HasDerivAt logOscCos (derivLogOscCos r) r := by
  have heq : logOscCos =ᶠ[𝓝 r] fun s ↦ s ^ ((3 : ℝ) / 2) * Real.cos (Real.log s) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    simp only [logOscCos, hs, ↓reduceIte]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * r ^ (((3 : ℝ) / 2) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log s))
      (-Real.sin (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_cos (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  refine (hd1.mul hd2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [derivLogOscCos, hr, ↓reduceIte]
  have hp1 : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
  have hp2 : r ^ ((3 : ℝ) / 2) * r⁻¹ = r ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    norm_num
  rw [hp1]
  calc (3 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * Real.cos (Real.log r) +
        r ^ ((3 : ℝ) / 2) * (-Real.sin (Real.log r) * r⁻¹)
      = (3 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * Real.cos (Real.log r) -
          (r ^ ((3 : ℝ) / 2) * r⁻¹) * Real.sin (Real.log r) := by ring
    _ = r ^ ((1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)) := by
        rw [hp2]
        ring

/-- First derivative of `logOscSin` at every $r > 0$. -/
theorem hasDerivAt_logOscSin {r : ℝ} (hr : 0 < r) :
    HasDerivAt logOscSin (derivLogOscSin r) r := by
  have heq : logOscSin =ᶠ[𝓝 r] fun s ↦ s ^ ((3 : ℝ) / 2) * Real.sin (Real.log s) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    simp only [logOscSin, hs, ↓reduceIte]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((3 : ℝ) / 2))
      (((3 : ℝ) / 2) * r ^ (((3 : ℝ) / 2) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log s))
      (Real.cos (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_sin (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  refine (hd1.mul hd2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [derivLogOscSin, hr, ↓reduceIte]
  have hp1 : ((3 : ℝ) / 2) - 1 = (1 : ℝ) / 2 := by norm_num
  have hp2 : r ^ ((3 : ℝ) / 2) * r⁻¹ = r ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    norm_num
  rw [hp1]
  calc (3 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * Real.sin (Real.log r) +
        r ^ ((3 : ℝ) / 2) * (Real.cos (Real.log r) * r⁻¹)
      = (3 / 2 : ℝ) * r ^ ((1 : ℝ) / 2) * Real.sin (Real.log r) +
          (r ^ ((3 : ℝ) / 2) * r⁻¹) * Real.cos (Real.log r) := by ring
    _ = r ^ ((1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)) := by
        rw [hp2]
        ring

/-- Second derivative of `logOscCos` at every $r > 0$. -/
theorem hasDerivAt_derivLogOscCos {r : ℝ} (hr : 0 < r) :
    HasDerivAt derivLogOscCos (secondDerivLogOscCos r) r := by
  have heq : derivLogOscCos =ᶠ[𝓝 r] fun s ↦
      s ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.cos (Real.log s) - Real.sin (Real.log s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    simp only [derivLogOscCos, hs, ↓reduceIte]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * r ^ (((1 : ℝ) / 2) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hdc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log s))
      (-Real.sin (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_cos (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  have hds : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log s))
      (Real.cos (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_sin (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  have hd2 := (hdc.const_mul (3 / 2 : ℝ)).sub hds
  refine (hd1.mul hd2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [secondDerivLogOscCos, hr, ↓reduceIte]
  have hp1 : ((1 : ℝ) / 2) - 1 = -(1 : ℝ) / 2 := by norm_num
  have hp2 : r ^ ((1 : ℝ) / 2) * r⁻¹ = r ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    norm_num
  rw [hp1]
  calc (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)) +
        r ^ ((1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * (-Real.sin (Real.log r) * r⁻¹) - Real.cos (Real.log r) * r⁻¹)
      = (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)) +
        (r ^ ((1 : ℝ) / 2) * r⁻¹) *
          (-(3 / 2 : ℝ) * Real.sin (Real.log r) - Real.cos (Real.log r)) := by ring
    _ = r ^ (-(1 : ℝ) / 2) *
          (-(1 / 4 : ℝ) * Real.cos (Real.log r) - 2 * Real.sin (Real.log r)) := by
        rw [hp2]
        ring

/-- Second derivative of `logOscSin` at every $r > 0$. -/
theorem hasDerivAt_derivLogOscSin {r : ℝ} (hr : 0 < r) :
    HasDerivAt derivLogOscSin (secondDerivLogOscSin r) r := by
  have heq : derivLogOscSin =ᶠ[𝓝 r] fun s ↦
      s ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.sin (Real.log s) + Real.cos (Real.log s)) := by
    filter_upwards [Ioi_mem_nhds hr] with s (hs : 0 < s)
    simp only [derivLogOscSin, hs, ↓reduceIte]
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2))
      (((1 : ℝ) / 2) * r ^ (((1 : ℝ) / 2) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hdc : HasDerivAt (fun s : ℝ ↦ Real.cos (Real.log s))
      (-Real.sin (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_cos (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  have hds : HasDerivAt (fun s : ℝ ↦ Real.sin (Real.log s))
      (Real.cos (Real.log r) * r⁻¹) r :=
    (Real.hasDerivAt_sin (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  have hd2 := (hds.const_mul (3 / 2 : ℝ)).add hdc
  refine (hd1.mul hd2).congr_of_eventuallyEq heq |>.congr_deriv ?_
  simp only [secondDerivLogOscSin, hr, ↓reduceIte]
  have hp1 : ((1 : ℝ) / 2) - 1 = -(1 : ℝ) / 2 := by norm_num
  have hp2 : r ^ ((1 : ℝ) / 2) * r⁻¹ = r ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]
    norm_num
  rw [hp1]
  calc (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)) +
        r ^ ((1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * (Real.cos (Real.log r) * r⁻¹) + -Real.sin (Real.log r) * r⁻¹)
      = (1 / 2 : ℝ) * r ^ (-(1 : ℝ) / 2) *
          ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)) +
        (r ^ ((1 : ℝ) / 2) * r⁻¹) *
          ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)) := by ring
    _ = r ^ (-(1 : ℝ) / 2) *
          (-(1 / 4 : ℝ) * Real.sin (Real.log r) + 2 * Real.cos (Real.log r)) := by
        rw [hp2]
        ring

/-- Continuity of `logOscCos` on $[0, \infty)$. -/
theorem continuousOn_logOscCos : ContinuousOn logOscCos (Set.Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
  · rw [ContinuousWithinAt, logOscCos_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ s ^ ((3 : ℝ) / 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using abs_logOscCos_le hs
    · simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_logOscCos hpos).continuousAt.continuousWithinAt

/-- Continuity of `logOscSin` on $[0, \infty)$. -/
theorem continuousOn_logOscSin : ContinuousOn logOscSin (Set.Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
  · rw [ContinuousWithinAt, logOscSin_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ s ^ ((3 : ℝ) / 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using abs_logOscSin_le hs
    · simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3 / 2)).tendsto 0
        |>.mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_logOscSin hpos).continuousAt.continuousWithinAt

/-- Continuity of `derivLogOscCos` on $[0, \infty)$. -/
theorem continuousOn_derivLogOscCos : ContinuousOn derivLogOscCos (Set.Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
  · rw [ContinuousWithinAt, derivLogOscCos_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ (5 / 2 : ℝ) * s ^ ((1 : ℝ) / 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using abs_derivLogOscCos_le hs
    · have hc : Continuous fun s : ℝ ↦ (5 / 2 : ℝ) * s ^ ((1 : ℝ) / 2) :=
        continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_derivLogOscCos hpos).continuousAt.continuousWithinAt

/-- Continuity of `derivLogOscSin` on $[0, \infty)$. -/
theorem continuousOn_derivLogOscSin : ContinuousOn derivLogOscSin (Set.Ici 0) := by
  intro r hr
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hr) with rfl | hpos
  · rw [ContinuousWithinAt, derivLogOscSin_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ (5 / 2 : ℝ) * s ^ ((1 : ℝ) / 2)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using abs_derivLogOscSin_le hs
    · have hc : Continuous fun s : ℝ ↦ (5 / 2 : ℝ) * s ^ ((1 : ℝ) / 2) :=
        continuous_const.mul (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact (hasDerivAt_derivLogOscSin hpos).continuousAt.continuousWithinAt

/-- **Exact scalar Wronskian identity**: for all $r \ge 0$,
$g_1(r) \dot{g}_2(r) - \dot{g}_1(r) g_2(r) = r^2$. -/
theorem logOsc_wronskian {r : ℝ} (hr : 0 ≤ r) :
    logOscCos r * derivLogOscSin r - derivLogOscCos r * logOscSin r = r ^ 2 := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · simp only [logOscCos, logOscSin, derivLogOscCos, derivLogOscSin, hpos, ↓reduceIte]
    have hp : r ^ ((3 : ℝ) / 2) * r ^ ((1 : ℝ) / 2) = r ^ 2 := by
      rw [← Real.rpow_add hpos]
      norm_num
    calc r ^ ((3 : ℝ) / 2) * Real.cos (Real.log r) *
            (r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r))) -
          r ^ ((1 : ℝ) / 2) * ((3 / 2 : ℝ) * Real.cos (Real.log r) - Real.sin (Real.log r)) *
            (r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r))
        = (r ^ ((3 : ℝ) / 2) * r ^ ((1 : ℝ) / 2)) *
            (Real.cos (Real.log r) ^ 2 + Real.sin (Real.log r) ^ 2) := by ring
      _ = r ^ 2 := by rw [hp, Real.cos_sq_add_sin_sq, mul_one]

end LogOscForcing

/-! ### 2. Block-Identity $2n \times 2n$ Wronskian and Connecting Matrices -/

section BlockMatrices

/-- Explicit $2 \times 2$ real matrix constructor avoiding nested matrix literals. -/
def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Definitional unfolding of `mat2`. -/
theorem mat2_def (a b c d : ℝ) :
    mat2 a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := (rfl)

@[simp] theorem mat2_00 (a b c d : ℝ) : mat2 a b c d 0 0 = a := (rfl)

@[simp] theorem mat2_01 (a b c d : ℝ) : mat2 a b c d 0 1 = b := (rfl)

@[simp] theorem mat2_10 (a b c d : ℝ) : mat2 a b c d 1 0 = c := (rfl)

@[simp] theorem mat2_11 (a b c d : ℝ) : mat2 a b c d 1 1 = d := (rfl)

@[simp] theorem mat2_one : mat2 1 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_zero : mat2 0 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem mat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem det_mat2 (a b c d : ℝ) : Matrix.det (mat2 a b c d) = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

/-- Scalar $2 \times 2$ matrix action on $E \times E$. -/
def act2x2 {E : Type u} [AddCommGroup E] [Module ℝ E] (M : Matrix (Fin 2) (Fin 2) ℝ)
    (xv : E × E) : E × E :=
  (M 0 0 • xv.1 + M 0 1 • xv.2, M 1 0 • xv.1 + M 1 1 • xv.2)

/-- Definitional unfolding of `act2x2`. -/
theorem act2x2_def {E : Type u} [AddCommGroup E] [Module ℝ E] (M : Matrix (Fin 2) (Fin 2) ℝ)
    (xv : E × E) :
    act2x2 M xv = (M 0 0 • xv.1 + M 0 1 • xv.2, M 1 0 • xv.1 + M 1 1 • xv.2) := (rfl)

@[simp] theorem act2x2_one {E : Type u} [AddCommGroup E] [Module ℝ E] (xv : E × E) :
    act2x2 1 xv = xv := by
  ext <;> simp [act2x2]

@[simp] theorem act2x2_zero {E : Type u} [AddCommGroup E] [Module ℝ E] (xv : E × E) :
    act2x2 0 xv = 0 := by
  ext <;> simp [act2x2]

theorem act2x2_add {E : Type u} [AddCommGroup E] [Module ℝ E] (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (xv : E × E) :
    act2x2 (M + N) xv = act2x2 M xv + act2x2 N xv := by
  ext <;> simp [act2x2, add_smul] <;> abel

theorem act2x2_sub {E : Type u} [AddCommGroup E] [Module ℝ E] (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (xv : E × E) :
    act2x2 (M - N) xv = act2x2 M xv - act2x2 N xv := by
  ext <;> simp [act2x2, sub_smul] <;> abel

theorem act2x2_mul {E : Type u} [AddCommGroup E] [Module ℝ E] (M N : Matrix (Fin 2) (Fin 2) ℝ)
    (xv : E × E) :
    act2x2 (M * N) xv = act2x2 M (act2x2 N xv) := by
  ext <;> simp [act2x2, Matrix.mul_apply, Fin.sum_univ_two, add_smul, smul_add, mul_smul] <;> abel

/-- Bundled $\mathbb{R}$-linear map induced by `act2x2 M` on $E \times E$. -/
def act2x2LinearMap (E : Type u) [AddCommGroup E] [Module ℝ E] (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (E × E) →ₗ[ℝ] (E × E) where
  toFun := act2x2 M
  map_add' x y := by
    ext <;> simp [act2x2, smul_add] <;> abel
  map_smul' c x := by
    ext <;> simp [act2x2, smul_add, smul_smul, mul_comm]

@[simp] theorem act2x2LinearMap_apply {E : Type u} [AddCommGroup E] [Module ℝ E]
    (M : Matrix (Fin 2) (Fin 2) ℝ) (xv : E × E) :
    act2x2LinearMap E M xv = act2x2 M xv := (rfl)

/-- Canonical $2n \times 2n$ block matrix $\begin{pmatrix} M_{00} I_n & M_{01} I_n \\
M_{10} I_n & M_{11} I_n \end{pmatrix}$ over `Fin n ⊕ Fin n`. -/
def blockLift2x2 (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (M 0 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) (M 0 1 • 1)
    (M 1 0 • 1) (M 1 1 • 1)

/-- Definitional unfolding of `blockLift2x2`. -/
theorem blockLift2x2_def (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    blockLift2x2 n M =
      Matrix.fromBlocks (M 0 0 • (1 : Matrix (Fin n) (Fin n) ℝ)) (M 0 1 • 1)
        (M 1 0 • 1) (M 1 1 • 1) := (rfl)

@[simp] theorem blockLift2x2_one (n : ℕ) : blockLift2x2 n 1 = 1 := by
  simp [blockLift2x2]

@[simp] theorem blockLift2x2_zero (n : ℕ) : blockLift2x2 n 0 = 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [blockLift2x2]

theorem blockLift2x2_mul (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    blockLift2x2 n (M * N) = blockLift2x2 n M * blockLift2x2 n N := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    by_cases hij : i = j <;>
    simp [blockLift2x2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hij]

private def sumEquivFin2Prod (n : ℕ) : Fin n ⊕ Fin n ≃ Fin 2 × Fin n where
  toFun s := match s with
    | Sum.inl i => (0, i)
    | Sum.inr i => (1, i)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv s := by rcases s with i | i <;> rfl
  right_inv p := by
    rcases p with ⟨k, i⟩
    fin_cases k <;> rfl

/-- Exact determinant identity $\det(\mathrm{blockLift2x2}\,n\,M) = (\det M)^n$. -/
theorem det_blockLift2x2 (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det (blockLift2x2 n M) = Matrix.det M ^ n := by
  have hre : Matrix.reindex (sumEquivFin2Prod n) (sumEquivFin2Prod n) (blockLift2x2 n M) =
      Matrix.blockDiagonal (fun _ : Fin n ↦ M) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    fin_cases a <;> fin_cases b <;>
      simp [sumEquivFin2Prod, blockLift2x2, Matrix.blockDiagonal_apply, Matrix.one_apply, eq_comm]
  rw [← Matrix.det_reindex_self (sumEquivFin2Prod n) (blockLift2x2 n M), hre,
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Scalar $2 \times 2$ Wronskian matrix $\mathcal{W}(r) = \begin{pmatrix} g_1(r) & g_2(r) \\
\dot{g}_1(r) & \dot{g}_2(r) \end{pmatrix}$. -/
def wronskian2x2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (logOscCos r) (logOscSin r) (derivLogOscCos r) (derivLogOscSin r)

/-- Definitional unfolding of `wronskian2x2`. -/
theorem wronskian2x2_def (r : ℝ) :
    wronskian2x2 r =
      mat2 (logOscCos r) (logOscSin r) (derivLogOscCos r) (derivLogOscSin r) := (rfl)

/-- Explicit inverse $\mathcal{W}(r)^{-1} = r^{-2} \begin{pmatrix} \dot{g}_2(r) & -g_2(r) \\
-\dot{g}_1(r) & g_1(r) \end{pmatrix}$ for $r > 0$. -/
def wronskianInv2x2 (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (r ^ (-2 : ℤ) * derivLogOscSin r) (-(r ^ (-2 : ℤ) * logOscSin r))
    (-(r ^ (-2 : ℤ) * derivLogOscCos r)) (r ^ (-2 : ℤ) * logOscCos r)

/-- Definitional unfolding of `wronskianInv2x2`. -/
theorem wronskianInv2x2_def (r : ℝ) :
    wronskianInv2x2 r =
      mat2 (r ^ (-2 : ℤ) * derivLogOscSin r) (-(r ^ (-2 : ℤ) * logOscSin r))
        (-(r ^ (-2 : ℤ) * derivLogOscCos r)) (r ^ (-2 : ℤ) * logOscCos r) := (rfl)

/-- Exact determinant $\det \mathcal{W}_{2n}(r) = r^{2n}$ for $r \ge 0$. -/
theorem det_wronskianBlock (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Matrix.det (blockLift2x2 n (wronskian2x2 r)) = r ^ (2 * n) := by
  rw [det_blockLift2x2, wronskian2x2, det_mat2, mul_comm (logOscSin r), logOsc_wronskian hr,
    pow_mul]

/-- Right inverse law $\mathcal{W}(r) \mathcal{W}(r)^{-1} = I_2$ for $r > 0$. -/
theorem wronskian2x2_mul_inv {r : ℝ} (hr : 0 < r) :
    wronskian2x2 r * wronskianInv2x2 r = 1 := by
  rw [wronskian2x2, wronskianInv2x2, mat2_mul, ← mat2_one]
  have hw := logOsc_wronskian hr.le
  have hr2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have h1 : logOscCos r * (r ^ (-2 : ℤ) * derivLogOscSin r) +
      logOscSin r * -(r ^ (-2 : ℤ) * derivLogOscCos r) = 1 := by
    rw [hr2]
    calc logOscCos r * ((r ^ 2)⁻¹ * derivLogOscSin r) +
          logOscSin r * -((r ^ 2)⁻¹ * derivLogOscCos r)
        = (r ^ 2)⁻¹ * (logOscCos r * derivLogOscSin r - derivLogOscCos r * logOscSin r) := by ring
      _ = 1 := by rw [hw, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have h2 : logOscCos r * -(r ^ (-2 : ℤ) * logOscSin r) +
      logOscSin r * (r ^ (-2 : ℤ) * logOscCos r) = 0 := by ring
  have h3 : derivLogOscCos r * (r ^ (-2 : ℤ) * derivLogOscSin r) +
      derivLogOscSin r * -(r ^ (-2 : ℤ) * derivLogOscCos r) = 0 := by ring
  have h4 : derivLogOscCos r * -(r ^ (-2 : ℤ) * logOscSin r) +
      derivLogOscSin r * (r ^ (-2 : ℤ) * logOscCos r) = 1 := by
    rw [hr2]
    calc derivLogOscCos r * -((r ^ 2)⁻¹ * logOscSin r) +
          derivLogOscSin r * ((r ^ 2)⁻¹ * logOscCos r)
        = (r ^ 2)⁻¹ * (logOscCos r * derivLogOscSin r - derivLogOscCos r * logOscSin r) := by ring
      _ = 1 := by rw [hw, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  rw [h1, h2, h3, h4]

/-- Left inverse law $\mathcal{W}(r)^{-1} \mathcal{W}(r) = I_2$ for $r > 0$. -/
theorem wronskianInv2x2_mul {r : ℝ} (hr : 0 < r) :
    wronskianInv2x2 r * wronskian2x2 r = 1 := by
  rw [wronskian2x2, wronskianInv2x2, mat2_mul, ← mat2_one]
  have hw := logOsc_wronskian hr.le
  have hr2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  have h1 : r ^ (-2 : ℤ) * derivLogOscSin r * logOscCos r +
      -(r ^ (-2 : ℤ) * logOscSin r) * derivLogOscCos r = 1 := by
    rw [hr2]
    calc (r ^ 2)⁻¹ * derivLogOscSin r * logOscCos r +
          -((r ^ 2)⁻¹ * logOscSin r) * derivLogOscCos r
        = (r ^ 2)⁻¹ * (logOscCos r * derivLogOscSin r - derivLogOscCos r * logOscSin r) := by ring
      _ = 1 := by rw [hw, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have h2 : r ^ (-2 : ℤ) * derivLogOscSin r * logOscSin r +
      -(r ^ (-2 : ℤ) * logOscSin r) * derivLogOscSin r = 0 := by ring
  have h3 : -(r ^ (-2 : ℤ) * derivLogOscCos r) * logOscCos r +
      r ^ (-2 : ℤ) * logOscCos r * derivLogOscCos r = 0 := by ring
  have h4 : -(r ^ (-2 : ℤ) * derivLogOscCos r) * logOscSin r +
      r ^ (-2 : ℤ) * logOscCos r * derivLogOscSin r = 1 := by
    rw [hr2]
    calc -((r ^ 2)⁻¹ * derivLogOscCos r) * logOscSin r +
          (r ^ 2)⁻¹ * logOscCos r * derivLogOscSin r
        = (r ^ 2)⁻¹ * (logOscCos r * derivLogOscSin r - derivLogOscCos r * logOscSin r) := by ring
      _ = 1 := by rw [hw, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  rw [h1, h2, h3, h4]

/-- Diagonal scaling matrix $\mathcal{D}_\delta = \begin{pmatrix} \delta & 0 \\ 0 & 1
\end{pmatrix}$. -/
def scale2x2 (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := mat2 δ 0 0 1

/-- Definitional unfolding of `scale2x2`. -/
theorem scale2x2_def (δ : ℝ) : scale2x2 δ = mat2 δ 0 0 1 := (rfl)

/-- Free-transport matrix $\mathcal{E}_\delta(r) = \begin{pmatrix} 1 & \delta r \\ 0 & 1
\end{pmatrix}$. -/
def drift2x2 (δ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := mat2 1 (δ * r) 0 1

/-- Definitional unfolding of `drift2x2`. -/
theorem drift2x2_def (δ r : ℝ) : drift2x2 δ r = mat2 1 (δ * r) 0 1 := (rfl)

/-- Almost-exponential Jacobian matrix $\mathcal{D}_{m_0} \mathcal{W}(r) \mathcal{D}_{m_0}^{-1}$. -/
def expMatrix2x2 (m₀ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scale2x2 m₀ * wronskian2x2 r * scale2x2 m₀⁻¹

/-- Definitional unfolding of `expMatrix2x2`. -/
theorem expMatrix2x2_def (m₀ r : ℝ) :
    expMatrix2x2 m₀ r = scale2x2 m₀ * wronskian2x2 r * scale2x2 m₀⁻¹ := (rfl)

/-- Explicit inverse $(\mathcal{D}_{m_0} \mathcal{W}(r) \mathcal{D}_{m_0}^{-1})^{-1} =
\mathcal{D}_{m_0} \mathcal{W}(r)^{-1} \mathcal{D}_{m_0}^{-1}$ for $m_0 \neq 0$, $r > 0$. -/
def expMatrixInv2x2 (m₀ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scale2x2 m₀ * wronskianInv2x2 r * scale2x2 m₀⁻¹

/-- Definitional unfolding of `expMatrixInv2x2`. -/
theorem expMatrixInv2x2_def (m₀ r : ℝ) :
    expMatrixInv2x2 m₀ r = scale2x2 m₀ * wronskianInv2x2 r * scale2x2 m₀⁻¹ := (rfl)

/-- Exact determinant $\det(\mathcal{D}_{m_0} \mathcal{W}(r) \mathcal{D}_{m_0}^{-1}) = r^{2n}$ for
$m_0 \neq 0$ and $r \ge 0$ (property **(M2)**). -/
theorem det_expMatrixBlock (n : ℕ) {m₀ r : ℝ} (hm₀ : m₀ ≠ 0) (hr : 0 ≤ r) :
    Matrix.det (blockLift2x2 n (expMatrix2x2 m₀ r)) = r ^ (2 * n) := by
  simp only [det_blockLift2x2, expMatrix2x2, Matrix.det_mul, scale2x2, wronskian2x2, det_mat2,
    mul_comm (logOscSin r), logOsc_wronskian hr]
  have hbase : (m₀ * 1 - 0 * 0) * r ^ 2 * (m₀⁻¹ * 1 - 0 * 0) = r ^ 2 := by
    field_simp [hm₀]
    ring
  rw [hbase, pow_mul]

/-- Right inverse law for `expMatrix2x2` when $m_0 \neq 0$ and $r > 0$. -/
theorem expMatrix2x2_mul_inv {m₀ r : ℝ} (hm₀ : m₀ ≠ 0) (hr : 0 < r) :
    expMatrix2x2 m₀ r * expMatrixInv2x2 m₀ r = 1 := by
  have hs : scale2x2 m₀⁻¹ * scale2x2 m₀ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, inv_mul_cancel₀ hm₀]
    simp
  have hs' : scale2x2 m₀ * scale2x2 m₀⁻¹ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, mul_inv_cancel₀ hm₀]
    simp
  calc expMatrix2x2 m₀ r * expMatrixInv2x2 m₀ r
      = scale2x2 m₀ * (wronskian2x2 r * ((scale2x2 m₀⁻¹ * scale2x2 m₀) *
          (wronskianInv2x2 r * scale2x2 m₀⁻¹))) := by
        simp [expMatrix2x2, expMatrixInv2x2, mul_assoc]
    _ = scale2x2 m₀ * ((wronskian2x2 r * wronskianInv2x2 r) * scale2x2 m₀⁻¹) := by
        rw [hs, one_mul, mul_assoc]
    _ = 1 := by rw [wronskian2x2_mul_inv hr, one_mul, hs']

/-- Left inverse law for `expMatrix2x2` when $m_0 \neq 0$ and $r > 0$. -/
theorem expMatrixInv2x2_mul {m₀ r : ℝ} (hm₀ : m₀ ≠ 0) (hr : 0 < r) :
    expMatrixInv2x2 m₀ r * expMatrix2x2 m₀ r = 1 := by
  have hs : scale2x2 m₀⁻¹ * scale2x2 m₀ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, inv_mul_cancel₀ hm₀]
    simp
  have hs' : scale2x2 m₀ * scale2x2 m₀⁻¹ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, mul_inv_cancel₀ hm₀]
    simp
  calc expMatrixInv2x2 m₀ r * expMatrix2x2 m₀ r
      = scale2x2 m₀ * (wronskianInv2x2 r * ((scale2x2 m₀⁻¹ * scale2x2 m₀) *
          (wronskian2x2 r * scale2x2 m₀⁻¹))) := by
        simp [expMatrix2x2, expMatrixInv2x2, mul_assoc]
    _ = scale2x2 m₀ * ((wronskianInv2x2 r * wronskian2x2 r) * scale2x2 m₀⁻¹) := by
        rw [hs, one_mul, mul_assoc]
    _ = 1 := by rw [wronskianInv2x2_mul hr, one_mul, hs']

/-- **Property (M3)**: critical $O(r^{-1/2})$ bound on both second-column entries of
$(\mathcal{D}_{m_0} \mathcal{W}(r) \mathcal{D}_{m_0}^{-1})^{-1}$ for $r > 0$. -/
theorem abs_expMatrixInv2x2_col2_le {m₀ r : ℝ} (hr : 0 < r) (i : Fin 2) :
    |expMatrixInv2x2 m₀ r i 1| ≤ (1 + |m₀|) * r ^ (-(1 : ℝ) / 2) := by
  have hpow : r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2) = r ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_intCast r (-2), ← Real.rpow_add hr]
    norm_num
  have hrpos : 0 ≤ r ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hr.le _
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hentry : expMatrixInv2x2 m₀ r 0 1 =
        -m₀ * (r ^ (-2 : ℤ) * logOscSin r) := by
      simp [expMatrixInv2x2, scale2x2, wronskianInv2x2, mat2_mul]
    rw [hentry]
    simp only [logOscSin, hr, ↓reduceIte]
    have hrew : -m₀ * (r ^ (-2 : ℤ) * (r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r))) =
        -m₀ * Real.sin (Real.log r) * (r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2)) := by ring
    rw [hrew, hpow, abs_mul, abs_mul, abs_neg, abs_of_nonneg hrpos]
    have hs := Real.abs_sin_le_one (Real.log r)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg m₀]) hrpos
  · have hentry : expMatrixInv2x2 m₀ r 1 1 = r ^ (-2 : ℤ) * logOscCos r := by
      simp [expMatrixInv2x2, scale2x2, wronskianInv2x2, mat2_mul]
    rw [hentry]
    simp only [logOscCos, hr, ↓reduceIte]
    have hrew : r ^ (-2 : ℤ) * (r ^ ((3 : ℝ) / 2) * Real.cos (Real.log r)) =
        Real.cos (Real.log r) * (r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2)) := by ring
    rw [hrew, hpow, abs_mul, abs_of_nonneg hrpos]
    have hc := Real.abs_cos_le_one (Real.log r)
    nlinarith [abs_nonneg m₀]

/-- Endpoint matrix $\mathcal{A}_\delta(r) = \mathcal{D}_\delta \mathcal{W}(r) \mathcal{W}(1)^{-1}
\mathcal{D}_\delta^{-1}$. -/
def connectMatrixA2x2 (δ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scale2x2 δ * wronskian2x2 r * wronskianInv2x2 1 * scale2x2 δ⁻¹

/-- Definitional unfolding of `connectMatrixA2x2`. -/
theorem connectMatrixA2x2_def (δ r : ℝ) :
    connectMatrixA2x2 δ r =
      scale2x2 δ * wronskian2x2 r * wronskianInv2x2 1 * scale2x2 δ⁻¹ := (rfl)

/-- Explicit inverse $\mathcal{A}_\delta(r)^{-1} = \mathcal{D}_\delta \mathcal{W}(1)
\mathcal{W}(r)^{-1} \mathcal{D}_\delta^{-1}$. -/
def connectMatrixAInv2x2 (δ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  scale2x2 δ * wronskian2x2 1 * wronskianInv2x2 r * scale2x2 δ⁻¹

/-- Definitional unfolding of `connectMatrixAInv2x2`. -/
theorem connectMatrixAInv2x2_def (δ r : ℝ) :
    connectMatrixAInv2x2 δ r =
      scale2x2 δ * wronskian2x2 1 * wronskianInv2x2 r * scale2x2 δ⁻¹ := (rfl)

/-- Startpoint matrix $\mathcal{B}_\delta(r) = \mathcal{E}_\delta(r) - \mathcal{A}_\delta(r)
\mathcal{E}_\delta(1)$. -/
def connectMatrixB2x2 (δ r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  drift2x2 δ r - connectMatrixA2x2 δ r * drift2x2 δ 1

/-- Definitional unfolding of `connectMatrixB2x2`. -/
theorem connectMatrixB2x2_def (δ r : ℝ) :
    connectMatrixB2x2 δ r = drift2x2 δ r - connectMatrixA2x2 δ r * drift2x2 δ 1 := (rfl)

/-- **Property (2a), left**: $\mathcal{A}_\delta(0) = 0$. -/
@[simp] theorem connectMatrixA2x2_zero (δ : ℝ) : connectMatrixA2x2 δ 0 = 0 := by
  have hw0 : wronskian2x2 0 = 0 := by simp [wronskian2x2]
  simp [connectMatrixA2x2, hw0]

/-- **Property (2a), right**: $\mathcal{A}_\delta(1) = I_2$ for $\delta \neq 0$. -/
theorem connectMatrixA2x2_one {δ : ℝ} (hδ : δ ≠ 0) : connectMatrixA2x2 δ 1 = 1 := by
  have hw1 : wronskian2x2 1 * wronskianInv2x2 1 = 1 := wronskian2x2_mul_inv zero_lt_one
  have hs : scale2x2 δ * scale2x2 δ⁻¹ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, mul_inv_cancel₀ hδ]
    simp
  calc connectMatrixA2x2 δ 1
      = scale2x2 δ * ((wronskian2x2 1 * wronskianInv2x2 1) * scale2x2 δ⁻¹) := by
        simp [connectMatrixA2x2, mul_assoc]
    _ = 1 := by rw [hw1, one_mul, hs]

/-- **Property (2b)**: $\det \mathcal{A}_\delta(r) = r^{2n}$ for $\delta \neq 0$ and $r \ge 0$. -/
theorem det_connectMatrixABlock (n : ℕ) {δ r : ℝ} (hδ : δ ≠ 0) (hr : 0 ≤ r) :
    Matrix.det (blockLift2x2 n (connectMatrixA2x2 δ r)) = r ^ (2 * n) := by
  have hdetw1 : Matrix.det (wronskianInv2x2 1) = 1 := by
    simp [wronskianInv2x2]
  rw [det_blockLift2x2, connectMatrixA2x2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    hdetw1, mul_one]
  simp only [scale2x2, wronskian2x2, det_mat2, mul_comm (logOscSin r), logOsc_wronskian hr]
  have h1 : (δ * 1 - 0 * 0) * r ^ 2 * (δ⁻¹ * 1 - 0 * 0) = r ^ 2 := by
    field_simp [hδ]
    ring
  rw [h1, pow_mul]

/-- Inverse law $\mathcal{A}_\delta(r) \mathcal{A}_\delta(r)^{-1} = I_2$ for $\delta \neq 0$ and
$r > 0$. -/
theorem connectMatrixA2x2_mul_inv {δ r : ℝ} (hδ : δ ≠ 0) (hr : 0 < r) :
    connectMatrixA2x2 δ r * connectMatrixAInv2x2 δ r = 1 := by
  have hs : scale2x2 δ⁻¹ * scale2x2 δ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, inv_mul_cancel₀ hδ]
    simp
  have hs' : scale2x2 δ * scale2x2 δ⁻¹ = 1 := by
    rw [scale2x2, scale2x2, mat2_mul, mul_inv_cancel₀ hδ]
    simp
  have hw1 : wronskianInv2x2 1 * wronskian2x2 1 = 1 := wronskianInv2x2_mul zero_lt_one
  calc connectMatrixA2x2 δ r * connectMatrixAInv2x2 δ r
      = scale2x2 δ * (wronskian2x2 r * (wronskianInv2x2 1 * ((scale2x2 δ⁻¹ * scale2x2 δ) *
          (wronskian2x2 1 * (wronskianInv2x2 r * scale2x2 δ⁻¹))))) := by
        simp [connectMatrixA2x2, connectMatrixAInv2x2, mul_assoc]
    _ = scale2x2 δ * (wronskian2x2 r * ((wronskianInv2x2 1 * wronskian2x2 1) *
          (wronskianInv2x2 r * scale2x2 δ⁻¹))) := by rw [hs, one_mul, mul_assoc]
    _ = scale2x2 δ * ((wronskian2x2 r * wronskianInv2x2 r) * scale2x2 δ⁻¹) := by
        rw [hw1, one_mul, mul_assoc]
    _ = 1 := by rw [wronskian2x2_mul_inv hr, one_mul, hs']

/-- **Property (2c)**: critical $O(r^{-1/2})$ bound on the second column of
$\mathcal{A}_\delta(r)^{-1}$ for $r > 0$. -/
theorem abs_connectMatrixAInv2x2_col2_le {δ r : ℝ} (hr : 0 < r) (i : Fin 2) :
    |connectMatrixAInv2x2 δ r i 1| ≤ (5 / 2 : ℝ) * (1 + |δ|) * r ^ (-(1 : ℝ) / 2) := by
  have hpow : r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2) = r ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_intCast r (-2), ← Real.rpow_add hr]
    norm_num
  have hrpos : 0 ≤ r ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hr.le _
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hentry : connectMatrixAInv2x2 δ r 0 1 = -δ * (r ^ (-2 : ℤ) * logOscSin r) := by
      simp [connectMatrixAInv2x2, scale2x2, wronskian2x2, wronskianInv2x2, mat2_mul]
    rw [hentry]
    simp only [logOscSin, hr, ↓reduceIte]
    have hrew : -δ * (r ^ (-2 : ℤ) * (r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r))) =
        -δ * Real.sin (Real.log r) * (r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2)) := by ring
    rw [hrew, hpow, abs_mul, abs_mul, abs_neg, abs_of_nonneg hrpos]
    have hs := Real.abs_sin_le_one (Real.log r)
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg δ]) hrpos
  · have hentry : connectMatrixAInv2x2 δ r 1 1 =
        -(3 / 2 : ℝ) * (r ^ (-2 : ℤ) * logOscSin r) + r ^ (-2 : ℤ) * logOscCos r := by
      simp [connectMatrixAInv2x2, scale2x2, wronskian2x2, wronskianInv2x2, mat2_mul]
    rw [hentry]
    simp only [logOscSin, logOscCos, hr, ↓reduceIte]
    have hrew : -(3 / 2 : ℝ) * (r ^ (-2 : ℤ) * (r ^ ((3 : ℝ) / 2) * Real.sin (Real.log r))) +
        r ^ (-2 : ℤ) * (r ^ ((3 : ℝ) / 2) * Real.cos (Real.log r)) =
        (-(3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)) *
          (r ^ (-2 : ℤ) * r ^ ((3 : ℝ) / 2)) := by ring
    rw [hrew, hpow, abs_mul, abs_of_nonneg hrpos]
    have hc := Real.abs_cos_le_one (Real.log r)
    have hs := Real.abs_sin_le_one (Real.log r)
    have htrig : |-(3 / 2 : ℝ) * Real.sin (Real.log r) + Real.cos (Real.log r)| ≤ 5 / 2 := by
      have h1 : |-(3 / 2 : ℝ) * Real.sin (Real.log r)| ≤ 3 / 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
        linarith
      linarith [abs_add_le (-(3 / 2 : ℝ) * Real.sin (Real.log r)) (Real.cos (Real.log r))]
    nlinarith [abs_nonneg δ]

/-- **Property (3a), left**: $\mathcal{B}_\delta(0) = I_2$. -/
@[simp] theorem connectMatrixB2x2_zero (δ : ℝ) : connectMatrixB2x2 δ 0 = 1 := by
  simp [connectMatrixB2x2, drift2x2]

/-- **Property (3a), right**: $\mathcal{B}_\delta(1) = 0$ for $\delta \neq 0$. -/
theorem connectMatrixB2x2_one {δ : ℝ} (hδ : δ ≠ 0) : connectMatrixB2x2 δ 1 = 0 := by
  simp [connectMatrixB2x2, connectMatrixA2x2_one hδ]

private lemma continuousOn_mat2_mul {M N : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ i j, ContinuousOn (fun r ↦ M r i j) (Set.Ici 0))
    (hN : ∀ i j, ContinuousOn (fun r ↦ N r i j) (Set.Ici 0)) :
    ∀ i j, ContinuousOn (fun r ↦ (M r * N r) i j) (Set.Ici 0) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hM i 0).mul (hN 0 j)).add ((hM i 1).mul (hN 1 j))

/-- **Property (3b)**: near $r = 0$, $\det \mathcal{B}_\delta(r) \ge \frac{1}{2}$ on an interval
$[0, r_0]$ with $r_0 \in (0, 1)$. -/
theorem exists_det_connectMatrixBBlock_ge_half (n : ℕ) (δ : ℝ) :
    ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ r ∈ Set.Icc (0 : ℝ) r₀,
      (1 / 2 : ℝ) ≤ Matrix.det (blockLift2x2 n (connectMatrixB2x2 δ r)) := by
  let d : ℝ → ℝ := fun r ↦ Matrix.det (blockLift2x2 n (connectMatrixB2x2 δ r))
  have hd0 : d 0 = 1 := by simp [d]
  have hcont : ContinuousOn d (Set.Ici 0) := by
    have hw : ∀ i j, ContinuousOn (fun r ↦ wronskian2x2 r i j) (Set.Ici 0) := by
      intro i j
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp only [wronskian2x2, mat2_00, mat2_01, mat2_10, mat2_11]
      · exact continuousOn_logOscCos
      · exact continuousOn_logOscSin
      · exact continuousOn_derivLogOscCos
      · exact continuousOn_derivLogOscSin
    have hc_const : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
        ∀ i j, ContinuousOn (fun _ : ℝ ↦ A i j) (Set.Ici 0) :=
      fun _ _ _ ↦ continuousOn_const
    have hA : ∀ i j, ContinuousOn (fun r ↦ connectMatrixA2x2 δ r i j) (Set.Ici 0) :=
      continuousOn_mat2_mul
        (continuousOn_mat2_mul (continuousOn_mat2_mul (hc_const _) hw) (hc_const _)) (hc_const _)
    have hdr : ∀ i j, ContinuousOn (fun r ↦ drift2x2 δ r i j) (Set.Ici 0) := by
      intro i j
      have hi : i = 0 ∨ i = 1 := by omega
      have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp only [drift2x2, mat2_00, mat2_01, mat2_10, mat2_11]
      · exact continuousOn_const
      · exact continuousOn_const.mul continuousOn_id
      · exact continuousOn_const
      · exact continuousOn_const
    have hB : ∀ i j, ContinuousOn (fun r ↦ connectMatrixB2x2 δ r i j) (Set.Ici 0) := by
      intro i j
      simp only [connectMatrixB2x2, Matrix.sub_apply]
      exact (hdr i j).sub ((continuousOn_mat2_mul hA (hc_const _)) i j)
    have hmat : ContinuousOn (fun r ↦ Matrix.det (connectMatrixB2x2 δ r)) (Set.Ici 0) := by
      have hexp : ∀ r : ℝ, Matrix.det (connectMatrixB2x2 δ r) =
          (connectMatrixB2x2 δ r 0 0) * (connectMatrixB2x2 δ r 1 1) -
            (connectMatrixB2x2 δ r 0 1) * (connectMatrixB2x2 δ r 1 0) := fun r ↦
        Matrix.det_fin_two (connectMatrixB2x2 δ r)
      simp_rw [hexp]
      exact ((hB 0 0).mul (hB 1 1)).sub ((hB 0 1).mul (hB 1 0))
    have hpow : d = fun r ↦ Matrix.det (connectMatrixB2x2 δ r) ^ n := by
      funext r
      exact det_blockLift2x2 n (connectMatrixB2x2 δ r)
    rw [hpow]
    exact hmat.pow n
  have hnhds : {r : ℝ | (1 / 2 : ℝ) < d r} ∈ 𝓝[Set.Ici 0] (0 : ℝ) := by
    refine (hcont 0 (Set.mem_Ici.mpr le_rfl)).eventually ?_
    rw [hd0]
    exact Ioi_mem_nhds (by norm_num)
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨ε, hε, hball⟩
  refine ⟨min (ε / 2) (1 / 2),
    ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩, ?_⟩
  intro r ⟨hr0, hrm⟩
  have hrε : r < ε := lt_of_le_of_lt (hrm.trans (min_le_left _ _)) (half_lt_self hε)
  have hmem : r ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ici 0 := by
    refine ⟨?_, hr0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]
    exact hrε
  exact (hball hmem).le

end BlockMatrices

end KineticGeometry

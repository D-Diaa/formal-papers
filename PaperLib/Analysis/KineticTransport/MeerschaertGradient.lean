/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Spatial Directional Fractional Derivatives and the Isotropic Meerschaert Gradient

Genuine spatial Marchaud directional fractional derivatives `directionalFracDeriv` and
`directionalFracDeriv1D` of index $\alpha \in (1, 2)$ and the isotropic spherical Meerschaert
fractional gradient `meerschaertGrad` on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- Definitions & scaling calculus: `directionalFracIntegrand`, `directionalFracDeriv`,
  `directionalFracIntegrand1D`, `directionalFracDeriv1D`, `directionalFracDerivComplex`,
  `meerschaertGrad`, `directionalFracDeriv1D_mul_dir`, `directionalFracDeriv_smul_dir`,
  `directionalFracDeriv_comp_inner`, `meerschaertGrad_const_add`, `meerschaertGrad_const_mul`.
- Dominating envelope & regularity: `marchaudDomEnvelope`, `integrableOn_marchaudDomEnvelope`,
  `integrableOn_directionalFracIntegrand1D`, `integrableOn_directionalFracIntegrand`,
  `continuous_directionalFracDeriv1D`, `continuous_directionalFracDeriv_sphere_prod`,
  `continuous_directionalFracDeriv_sphere`, `continuous_meerschaertGrad`.
- `O(n)`-equivariance, radial Gaussian witness, endpoint sharpness & half-line nonlocality:
  `directionalFracDeriv_comp_linearIsometryEquiv`, `meerschaertGrad_comp_linearIsometryEquiv`,
  `meerschaertGrad_zero_of_radial`, `meerschaertGrad_eq_radial_of_radial`,
  `inner_meerschaertGrad_gaussian_neg`, `meerschaertGrad_gaussian_ne_zero`,
  `not_integrableOn_directionalFracIntegrand_at_two`,
  `not_integrableOn_directionalFracIntegrand_at_one`, `marchaudExteriorBump`,
  `directionalFracDeriv1D_marchaudExteriorBump_neg_one`,
  `directionalFracDeriv1D_marchaudExteriorBump_one_pos`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace KineticTransport

/-! ### 1. Definitions and Basic Scaling Calculus -/

/-- Pointwise spatial Marchaud difference quotient `(u x - u (x - s • v)) / s ^ α`. -/
def directionalFracIntegrand {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) : ℝ :=
  (u x - u (x - s • v)) / s ^ α

/-- Spatial Marchaud directional fractional derivative of order `α - 1` along `v ∈ ℝⁿ`. -/
def directionalFracDeriv {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((α - 1) / Real.Gamma (2 - α)) * ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u x s

/-- One-dimensional Marchaud difference quotient `(ψ r - ψ (r - s * a)) / s ^ α`. -/
def directionalFracIntegrand1D (α a : ℝ) (ψ : ℝ → ℝ) (r s : ℝ) : ℝ := (ψ r - ψ (r - s * a)) / s ^ α

/-- One-dimensional Marchaud directional fractional derivative along scalar speed `a ∈ ℝ`. -/
def directionalFracDeriv1D (α a : ℝ) (ψ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ((α - 1) / Real.Gamma (2 - α)) * ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α a ψ r s

/-- Complex-valued spatial Marchaud directional fractional derivative on `ℝⁿ`. -/
def directionalFracDerivComplex {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (((α - 1) / Real.Gamma (2 - α) : ℝ) : ℂ) *
    ∫ s in Set.Ioi (0 : ℝ), (u x - u (x - s • v)) / ((s ^ α : ℝ) : ℂ)

/-- Genuine spatial isotropic Meerschaert fractional gradient
`∇^{α - 1} u(x) = ∫_{S^{n-1}} (D_v^{α - 1} u(x)) • v dσ(v)`. -/
def meerschaertGrad {n : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  sphereFirstMoment (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 u x)

theorem directionalFracIntegrand_def {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    directionalFracIntegrand α v u x s = (u x - u (x - s • v)) / s ^ α := rfl

theorem directionalFracDeriv_def {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v u x = ((α - 1) / Real.Gamma (2 - α)) *
      ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v u x s := rfl

theorem directionalFracIntegrand1D_def (α a : ℝ) (ψ : ℝ → ℝ) (r s : ℝ) :
    directionalFracIntegrand1D α a ψ r s = (ψ r - ψ (r - s * a)) / s ^ α := rfl

theorem directionalFracDeriv1D_def (α a : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    directionalFracDeriv1D α a ψ r = ((α - 1) / Real.Gamma (2 - α)) *
      ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α a ψ r s := rfl

theorem directionalFracDerivComplex_def {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDerivComplex α v u x = (((α - 1) / Real.Gamma (2 - α) : ℝ) : ℂ) *
      ∫ s in Set.Ioi (0 : ℝ), (u x - u (x - s • v)) / ((s ^ α : ℝ) : ℂ) := rfl

theorem meerschaertGrad_def {n : ℕ} (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : meerschaertGrad α u x =
      sphereFirstMoment (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 u x) := rfl

@[simp] theorem directionalFracIntegrand_const {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    directionalFracIntegrand α v (fun _ ↦ c) x s = 0 := by simp [directionalFracIntegrand_def]

@[simp] theorem directionalFracDeriv_const {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v (fun _ ↦ c) x = 0 := by simp [directionalFracDeriv_def]

@[simp] theorem directionalFracIntegrand1D_const (α a c r s : ℝ) :
    directionalFracIntegrand1D α a (fun _ ↦ c) r s = 0 := by simp [directionalFracIntegrand1D_def]

@[simp] theorem directionalFracDeriv1D_const (α a c r : ℝ) :
    directionalFracDeriv1D α a (fun _ ↦ c) r = 0 := by simp [directionalFracDeriv1D_def]

@[simp] theorem meerschaertGrad_const {n : ℕ} (α c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meerschaertGrad α (fun _ ↦ c) x = 0 := by simp [meerschaertGrad_def, sphereFirstMoment_def]

@[simp, grind =] theorem directionalFracIntegrand_zero_dir {n : ℕ} (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    directionalFracIntegrand α 0 u x s = 0 := by simp [directionalFracIntegrand_def]

@[simp, grind =] theorem directionalFracDeriv_zero_dir {n : ℕ} (α : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α 0 u x = 0 := by simp [directionalFracDeriv_def]

@[simp, grind =] theorem directionalFracIntegrand1D_zero_dir (α : ℝ) (ψ : ℝ → ℝ) (r s : ℝ) :
    directionalFracIntegrand1D α 0 ψ r s = 0 := by simp [directionalFracIntegrand1D_def]

@[simp, grind =] theorem directionalFracDeriv1D_zero_dir (α : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    directionalFracDeriv1D α 0 ψ r = 0 := by simp [directionalFracDeriv1D_def]

@[simp] theorem directionalFracDeriv1D_const_add (α a c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    directionalFracDeriv1D α a (fun y ↦ c + ψ y) r = directionalFracDeriv1D α a ψ r := by
  simp [directionalFracDeriv1D_def, directionalFracIntegrand1D_def]

theorem directionalFracDeriv1D_const_mul (α a c : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    directionalFracDeriv1D α a (fun y ↦ c * ψ y) r = c * directionalFracDeriv1D α a ψ r := by
  rw [directionalFracDeriv1D_def, directionalFracDeriv1D_def]
  have h : (fun s ↦ directionalFracIntegrand1D α a (fun y ↦ c * ψ y) r s) =
      fun s ↦ c * directionalFracIntegrand1D α a ψ r s :=
    funext fun s ↦ by rw [directionalFracIntegrand1D_def, directionalFracIntegrand1D_def]; ring
  rw [h, integral_const_mul]; ring

@[simp] theorem directionalFracDeriv_const_add {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v (fun y ↦ c + u y) x = directionalFracDeriv α v u x := by
  simp [directionalFracDeriv_def, directionalFracIntegrand_def]

theorem directionalFracDeriv_const_mul {n : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v (fun y ↦ c * u y) x = c * directionalFracDeriv α v u x := by
  rw [directionalFracDeriv_def, directionalFracDeriv_def]
  have h : (fun s ↦ directionalFracIntegrand α v (fun y ↦ c * u y) x s) =
      fun s ↦ c * directionalFracIntegrand α v u x s :=
    funext fun s ↦ by rw [directionalFracIntegrand_def, directionalFracIntegrand_def]; ring
  rw [h, integral_const_mul]; ring

@[simp] theorem meerschaertGrad_const_add {n : ℕ} (α c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meerschaertGrad α (fun y ↦ c + u y) x = meerschaertGrad α u x := by
  simp [meerschaertGrad_def]

theorem meerschaertGrad_const_mul {n : ℕ} (α c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meerschaertGrad α (fun y ↦ c * u y) x = c • meerschaertGrad α u x := by
  rw [meerschaertGrad_def, meerschaertGrad_def, sphereFirstMoment_def, sphereFirstMoment_def]
  simp_rw [directionalFracDeriv_const_mul, mul_smul]
  exact integral_smul c _

/-- Positive homogeneous speed scaling
`D_{c * a}^{α - 1, 1D} ψ(r) = c ^ (α - 1) D_a^{α - 1, 1D} ψ(r)` for `0 < c`. -/
theorem directionalFracDeriv1D_mul_dir (α : ℝ) {c : ℝ} (hc : 0 < c) (a : ℝ) (ψ : ℝ → ℝ)
    (r : ℝ) :
    directionalFracDeriv1D α (c * a) ψ r = c ^ (α - 1) * directionalFracDeriv1D α a ψ r := by
  rw [directionalFracDeriv1D_def, directionalFracDeriv1D_def]
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α (c * a) ψ r s =
      c ^ α * ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α a ψ r (c * s) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [directionalFracIntegrand1D_def, directionalFracIntegrand1D_def,
      show s * (c * a) = c * s * a by ring, Real.mul_rpow hc.le hs.le]
    field_simp [(Real.rpow_pos_of_pos hc α).ne']
  rw [hcongr, integral_comp_mul_left_Ioi (fun t ↦ directionalFracIntegrand1D α a ψ r t) 0 hc,
    mul_zero, smul_eq_mul]
  have hpow : c ^ α * c⁻¹ = c ^ (α - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hc, sub_eq_add_neg]
  linear_combination ((α - 1) / Real.Gamma (2 - α)) *
    (∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α a ψ r s) * hpow

/-- Positive homogeneous direction scaling `D_{c • v}^{α - 1} u(x) = c ^ (α - 1) D_v^{α - 1} u(x)`
for `0 < c`. -/
theorem directionalFracDeriv_smul_dir {n : ℕ} (α : ℝ) {c : ℝ} (hc : 0 < c)
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α (c • v) u x = c ^ (α - 1) * directionalFracDeriv α v u x := by
  have h1d := directionalFracDeriv1D_mul_dir α hc 1 (fun t ↦ u (x + t • v)) 0
  have heq : ∀ b : ℝ, directionalFracDeriv1D α b (fun t ↦ u (x + t • v)) 0 =
      directionalFracDeriv α (b • v) u x := fun b ↦ by
    rw [directionalFracDeriv1D_def, directionalFracDeriv_def]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [directionalFracIntegrand1D_def, directionalFracIntegrand_def,
      show x + (0 : ℝ) • v = x by simp, show x + (0 - s * b) • v = x - s • (b • v) by module]
  rw [mul_one] at h1d; simpa only [heq, one_smul] using h1d

@[simp] theorem directionalFracIntegrand_comp_inner {n : ℕ} (α : ℝ)
    (v ν : EuclideanSpace ℝ (Fin n)) (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    directionalFracIntegrand α v (fun y ↦ ψ ⟪y, ν⟫_ℝ) x s =
      directionalFracIntegrand1D α ⟪v, ν⟫_ℝ ψ ⟪x, ν⟫_ℝ s := by
  simp [directionalFracIntegrand_def, directionalFracIntegrand1D_def, inner_sub_left,
    inner_smul_left]

@[simp] theorem directionalFracDeriv_comp_inner {n : ℕ} (α : ℝ) (v ν : EuclideanSpace ℝ (Fin n))
    (ψ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v (fun y ↦ ψ ⟪y, ν⟫_ℝ) x =
      directionalFracDeriv1D α ⟪v, ν⟫_ℝ ψ ⟪x, ν⟫_ℝ := by
  simp [directionalFracDeriv_def, directionalFracDeriv1D_def]

/-! ### 2. Regularity, `O(n)`-Equivariance, Radial Gaussian Witness, and Sharpness -/

/-- Integrable piecewise power-law dominating envelope on `(0, ∞)` for `α ∈ (1, 2)`:
`A * s ^ (1 - α)` on `(0, 1]` and `B * s ^ (-α)` on `(1, ∞)`. -/
def marchaudDomEnvelope (α A B s : ℝ) : ℝ :=
  if s ≤ 1 then A * s ^ (1 - α) else B * s ^ (-α)

theorem marchaudDomEnvelope_def (α A B s : ℝ) :
    marchaudDomEnvelope α A B s = if s ≤ 1 then A * s ^ (1 - α) else B * s ^ (-α) := rfl

/-- Integrability of `marchaudDomEnvelope α A B` on `(0, ∞)` for `α ∈ (1, 2)`. -/
theorem integrableOn_marchaudDomEnvelope {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (A B : ℝ) :
    IntegrableOn (marchaudDomEnvelope α A B) (Set.Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - α)).1).const_mul A)
      (fun s hs ↦ ?_) measurableSet_Ioc
    simp [marchaudDomEnvelope_def, hs.2]
  · refine IntegrableOn.congr_fun
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul B)
      (fun s hs ↦ ?_) measurableSet_Ioi
    have hnot : ¬ s ≤ 1 := not_le.mpr hs
    simp [marchaudDomEnvelope_def, hnot]

/-- Pointwise domination of `num / s ^ α` by `marchaudDomEnvelope α A B s` on `s > 0`. -/
theorem norm_div_rpow_le_marchaudDomEnvelope {α A B s : ℝ} (h1 : 1 < α) {num : ℝ}
    (hs : 0 < s) (hnear : |num| ≤ A * s) (hfar : |num| ≤ B) :
    ‖num / s ^ α‖ ≤ marchaudDomEnvelope α A B s := by
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs α), marchaudDomEnvelope_def]
  split_ifs with hs1
  · calc |num| / s ^ α ≤ (A * s) / s ^ α :=
          div_le_div_of_nonneg_right hnear (Real.rpow_pos_of_pos hs α).le
      _ = A * (s * s ^ (-α)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, mul_assoc]
      _ = A * s ^ (1 - α) := by
          rw [← Real.rpow_one_add' hs.le (by linarith : (1 : ℝ) + -α ≠ 0), sub_eq_add_neg]
  · calc |num| / s ^ α ≤ B / s ^ α :=
          div_le_div_of_nonneg_right hfar (Real.rpow_pos_of_pos hs α).le
      _ = B * s ^ (-α) := by rw [div_eq_mul_inv, ← Real.rpow_neg hs.le]

/-- Absolute integrability on `(0, ∞)` of `directionalFracIntegrand1D α a ψ r` for bounded
`L`-Lipschitz `ψ` and `α ∈ (1, 2)`. -/
theorem integrableOn_directionalFracIntegrand1D {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (a : ℝ)
    {ψ : ℝ → ℝ} {L : ℝ≥0} {M : ℝ} (hlip : LipschitzWith L ψ) (hbdd : ∀ y, |ψ y| ≤ M) (r : ℝ) :
    IntegrableOn (directionalFracIntegrand1D α a ψ r) (Set.Ioi 0) :=
  (integrableOn_marchaudDomEnvelope h1 h2 ((L : ℝ) * |a|) (2 * M)).mono'
    (((continuous_const.sub (hlip.continuous.comp
      (continuous_const.sub (continuous_id.mul continuous_const)))).measurable.div
        (measurable_id.pow_const α)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      norm_div_rpow_le_marchaudDomEnvelope h1 hs
        (by rw [← Real.dist_eq]; exact (hlip.dist_le_mul _ _).trans_eq
              (by rw [Real.dist_eq, sub_sub_cancel, abs_mul, abs_of_pos hs]; ring))
        (by linarith [abs_sub (ψ r) (ψ (r - s * a)), hbdd r, hbdd (r - s * a)]))

/-- Continuity of `r ↦ directionalFracDeriv1D α a ψ r` on `ℝ` for bounded `L`-Lipschitz `ψ` and
`α ∈ (1, 2)`. -/
theorem continuous_directionalFracDeriv1D {α : ℝ} (h1 : 1 < α) (h2 : α < 2) (a : ℝ)
    {ψ : ℝ → ℝ} {L : ℝ≥0} {M : ℝ} (hlip : LipschitzWith L ψ) (hbdd : ∀ y, |ψ y| ≤ M) :
    Continuous (directionalFracDeriv1D α a ψ) := by
  have hfun : directionalFracDeriv1D α a ψ = fun r ↦ ((α - 1) / Real.Gamma (2 - α)) *
      ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand1D α a ψ r s :=
    funext fun _ ↦ directionalFracDeriv1D_def _ _ _ _
  rw [hfun]
  exact continuous_const.mul (MeasureTheory.continuous_of_dominated
    (bound := marchaudDomEnvelope α ((L : ℝ) * |a|) (2 * M))
    (fun r ↦ (integrableOn_directionalFracIntegrand1D h1 h2 a hlip hbdd r).aestronglyMeasurable)
    (fun r ↦ (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      norm_div_rpow_le_marchaudDomEnvelope h1 hs
        (by rw [← Real.dist_eq]; exact (hlip.dist_le_mul _ _).trans_eq
              (by rw [Real.dist_eq, sub_sub_cancel, abs_mul, abs_of_pos hs]; ring))
        (by linarith [abs_sub (ψ r) (ψ (r - s * a)), hbdd r, hbdd (r - s * a)]))
    (integrableOn_marchaudDomEnvelope h1 h2 ((L : ℝ) * |a|) (2 * M))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦
      (hlip.continuous.sub (hlip.continuous.comp (continuous_id.sub continuous_const))).div_const
        _))

/-- Absolute integrability on `(0, ∞)` of `directionalFracIntegrand α v u x` for bounded
`L`-Lipschitz `u` and `α ∈ (1, 2)`. -/
theorem integrableOn_directionalFracIntegrand {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    (v : EuclideanSpace ℝ (Fin n)) {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hlip : LipschitzWith L u) (hbdd : ∀ y, |u y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn (directionalFracIntegrand α v u x) (Set.Ioi 0) :=
  (integrableOn_marchaudDomEnvelope h1 h2 ((L : ℝ) * ‖v‖) (2 * M)).mono'
    (((continuous_const.sub (hlip.continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const)))).measurable.div
        (measurable_id.pow_const α)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      norm_div_rpow_le_marchaudDomEnvelope h1 hs
        (by rw [← Real.dist_eq]; exact (hlip.dist_le_mul _ _).trans_eq
              (by rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs.le]; ring))
        (by linarith [abs_sub (u x) (u (x - s • v)), hbdd x, hbdd (x - s • v)]))

/-- Joint continuity of `(v, x) ↦ directionalFracDeriv α v.1 u x` on `UnitSphere n × ℝⁿ` for
bounded `L`-Lipschitz `u` and `α ∈ (1, 2)`. -/
theorem continuous_directionalFracDeriv_sphere_prod {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hlip : LipschitzWith L u) (hbdd : ∀ y, |u y| ≤ M) :
    Continuous (fun p : UnitSphere n × EuclideanSpace ℝ (Fin n) ↦
      directionalFracDeriv α p.1.1 u p.2) := by
  simp_rw [directionalFracDeriv_def]
  exact continuous_const.mul (MeasureTheory.continuous_of_dominated
    (bound := marchaudDomEnvelope α L (2 * M))
    (fun ⟨v, x⟩ ↦
      (integrableOn_directionalFracIntegrand h1 h2 v.1 hlip hbdd x).aestronglyMeasurable)
    (fun ⟨v, x⟩ ↦ (ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
      norm_div_rpow_le_marchaudDomEnvelope h1 hs
        (by rw [← Real.dist_eq]; exact (hlip.dist_le_mul _ _).trans_eq (by
              rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs.le,
                mem_sphere_zero_iff_norm.mp v.2, mul_one]))
        (by linarith [abs_sub (u x) (u (x - s • v.1)), hbdd x, hbdd (x - s • v.1)]))
    (integrableOn_marchaudDomEnvelope h1 h2 L (2 * M))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦
      ((hlip.continuous.comp continuous_snd).sub
        (hlip.continuous.comp (continuous_snd.sub
          ((continuous_const (y := s)).smul
            (continuous_subtype_val.comp continuous_fst))))).div_const _))

/-- Continuity of `v ↦ directionalFracDeriv α v.1 u x` on `UnitSphere n` for bounded Lipschitz `u`
and `α ∈ (1, 2)`. -/
theorem continuous_directionalFracDeriv_sphere {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hlip : LipschitzWith L u) (hbdd : ∀ y, |u y| ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun v : UnitSphere n ↦ directionalFracDeriv α v.1 u x) :=
  (continuous_directionalFracDeriv_sphere_prod h1 h2 hlip hbdd).comp
    (continuous_id.prodMk continuous_const)

private theorem integrable_sphere_of_continuous {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : UnitSphere n → E} (hf : Continuous f) : Integrable f (sphereMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_sphere_unitSphereEquiv {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : UnitSphere n → E) :
    ∫ v, f (e.unitSphereEquiv v) ∂sphereMeasure n = ∫ v, f v ∂sphereMeasure n := by
  let me : UnitSphere n ≃ᵐ UnitSphere n := e.unitSphereIsometryEquiv.toHomeomorph.toMeasurableEquiv
  have hcoe : (me : UnitSphere n → UnitSphere n) = e.unitSphereEquiv :=
    funext fun v ↦ Subtype.ext (by simp [me])
  simpa only [hcoe] using (hcoe ▸ measurePreserving_unitSphereEquiv e :
    MeasurePreserving me (sphereMeasure n) (sphereMeasure n)).integral_comp' f

/-- Spatial continuity of `meerschaertGrad α u` for bounded Lipschitz `u` and `α ∈ (1, 2)`. -/
theorem continuous_meerschaertGrad {n : ℕ} {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hlip : LipschitzWith L u) (hbdd : ∀ y, |u y| ≤ M) :
    Continuous (meerschaertGrad α u) := by
  set C : ℝ := |(α - 1) / Real.Gamma (2 - α)| *
    ∫ s in Set.Ioi (0 : ℝ), marchaudDomEnvelope α L (2 * M) s
  have hfun : meerschaertGrad α u = fun x ↦
      ∫ v : UnitSphere n, directionalFracDeriv α v.1 u x • v.1 ∂sphereMeasure n :=
    funext fun x ↦ by rw [meerschaertGrad_def, sphereFirstMoment_def]
  rw [hfun]
  exact MeasureTheory.continuous_of_dominated (bound := fun _ : UnitSphere n ↦ C)
    (fun x ↦ ((continuous_directionalFracDeriv_sphere h1 h2 hlip hbdd x).smul
      continuous_subtype_val).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun v ↦ by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp v.2, mul_one, directionalFracDeriv_def,
        Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (∫ _ in _, _)]
      exact mul_le_mul_of_nonneg_left
        (norm_integral_le_of_norm_le (integrableOn_marchaudDomEnvelope h1 h2 L (2 * M))
          ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
            norm_div_rpow_le_marchaudDomEnvelope h1 hs
              (by rw [← Real.dist_eq]; exact (hlip.dist_le_mul _ _).trans_eq (by
                    rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hs.le,
                      mem_sphere_zero_iff_norm.mp v.2, mul_one]))
              (by linarith [abs_sub (u x) (u (x - s • v.1)), hbdd x, hbdd (x - s • v.1)])))
        (abs_nonneg _))
    (integrable_const C)
    (ae_of_all _ fun v ↦ ((continuous_directionalFracDeriv_sphere_prod h1 h2 hlip hbdd).comp
      ((continuous_const (y := v)).prodMk continuous_id)).smul continuous_const)

/-- Pullback of `directionalFracDeriv` along an orthogonal transformation `Q ∈ O(n)`. -/
theorem directionalFracDeriv_comp_linearIsometryEquiv {n : ℕ} (α : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    directionalFracDeriv α v (fun y ↦ u (Q y)) x = directionalFracDeriv α (Q v) u (Q x) := by
  simp only [directionalFracDeriv_def, directionalFracIntegrand_def, map_sub, map_smul]

/-- **Full `O(n)`-equivariance of the spatial Meerschaert fractional gradient**:
`∇^{α - 1}(u ∘ Q)(x) = Q⁻¹ (∇^{α - 1} u (Q x))` for every `Q ∈ O(n)`. -/
theorem meerschaertGrad_comp_linearIsometryEquiv {n : ℕ} (α : ℝ)
    (Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    meerschaertGrad α (fun y ↦ u (Q y)) x = Q.symm (meerschaertGrad α u (Q x)) := by
  rw [meerschaertGrad_def, meerschaertGrad_def, sphereFirstMoment_def, sphereFirstMoment_def]
  simp_rw [directionalFracDeriv_comp_linearIsometryEquiv]
  have hQ : ∀ v : UnitSphere n,
      directionalFracDeriv α (Q v.1) u (Q x) • v.1 =
        Q.symm.toContinuousLinearEquiv
          (directionalFracDeriv α (Q.unitSphereEquiv v).1 u (Q x) • (Q.unitSphereEquiv v).1) :=
    fun v ↦ by simp [map_smul]
  simp_rw [hQ]
  rw [ContinuousLinearEquiv.integral_comp_comm Q.symm.toContinuousLinearEquiv]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [integral_sphere_unitSphereEquiv Q
    (fun w : UnitSphere n ↦ directionalFracDeriv α w.1 u (Q x) • w.1)]

/-- At the origin, `meerschaertGrad α u 0 = 0` for any even function `u(-y) = u(y)`. -/
theorem meerschaertGrad_zero_of_even {n : ℕ} (α : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (heven : ∀ y, u (-y) = u y) :
    meerschaertGrad α u 0 = 0 := by
  have h := meerschaertGrad_comp_linearIsometryEquiv α (LinearIsometryEquiv.neg ℝ) u 0
  have hfun : (fun y ↦ u ((LinearIsometryEquiv.neg ℝ) y)) = u := funext fun y ↦ heven y
  rw [hfun] at h
  have hneg : meerschaertGrad α u 0 = -meerschaertGrad α u 0 := by simpa using h
  have h2 : (2 : ℝ) • meerschaertGrad α u 0 = 0 := by
    rw [two_smul]; nth_rw 1 [hneg]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For a radial function `u(y) = g(‖y‖)`, `meerschaertGrad α u 0 = 0`. -/
theorem meerschaertGrad_zero_of_radial {n : ℕ} (α : ℝ) (g : ℝ → ℝ) :
    meerschaertGrad α (fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖) 0 = 0 :=
  meerschaertGrad_zero_of_even α fun y ↦ by rw [norm_neg]

/-- For a radial function `u(y) = g(‖y‖)`, `meerschaertGrad α u x` is radial (parallel to `x`):
if `1 ≤ n` and `x ≠ 0`, `∇^{α - 1} u(x) = c • (‖x‖⁻¹ • x)` with
`c = ⟪∇^{α - 1} u(‖x‖ • e₀), e₀⟫`. -/
theorem meerschaertGrad_eq_radial_of_radial {n : ℕ} [NeZero n] (α : ℝ) (g : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    meerschaertGrad α (fun y ↦ g ‖y‖) x =
      ⟪meerschaertGrad α (fun y ↦ g ‖y‖) (‖x‖ • EuclideanSpace.single (0 : Fin n) 1),
        EuclideanSpace.single (0 : Fin n) 1⟫_ℝ • (‖x‖⁻¹ • x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [meerschaertGrad_zero_of_radial]
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u₀ : UnitSphere n := ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnorm.ne']⟩
  let e₀ : UnitSphere n := ⟨EuclideanSpace.single (0 : Fin n) 1, by simp⟩
  have he₀_inner : ⟪e₀.1, e₀.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp e₀.2, one_pow]
  obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq
    (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) e₀ u₀
  have hQe₀ : Q e₀.1 = u₀.1 := by simpa using congrArg Subtype.val hQ
  have hQsymm_x : Q.symm x = ‖x‖ • e₀.1 := by
    simpa only [Q.symm_apply_apply] using (congrArg Q.symm (show Q (‖x‖ • e₀.1) = x by
      rw [map_smul, hQe₀]; simp [u₀, smul_smul, mul_inv_cancel₀ hnorm.ne'])).symm
  have hrad_inv : ∀ M : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (fun y ↦ g ‖M y‖) = fun y ↦ g ‖y‖ := fun M ↦ funext fun y ↦ by rw [M.norm_map]
  set w := meerschaertGrad α (fun y ↦ g ‖y‖) (‖x‖ • e₀.1)
  have hw_eq : w = ⟪w, e₀.1⟫_ℝ • e₀.1 := ext_inner_right ℝ fun z ↦ by
    let z_perp := z - ⟪z, e₀.1⟫_ℝ • e₀.1
    have hzp_orth : ⟪z_perp, e₀.1⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_smul_left, he₀_inner]; simp
    have hlhs : ⟪w, z⟫_ℝ = ⟪z, e₀.1⟫_ℝ * ⟪w, e₀.1⟫_ℝ + ⟪w, z_perp⟫_ℝ := by
      nth_rw 1 [show z = ⟪z, e₀.1⟫_ℝ • e₀.1 + z_perp by simp [z_perp]]
      rw [inner_add_right, inner_smul_right]
    rw [hlhs, inner_smul_left, real_inner_comm e₀.1 z, RCLike.conj_to_real, mul_comm ⟪w, e₀.1⟫_ℝ]
    suffices hperp : ⟪w, z_perp⟫_ℝ = 0 by linarith
    by_cases h0 : z_perp = 0
    · simp [h0]
    let R := (ℝ ∙ z_perp)ᗮ.reflection
    have hR_pt : R (‖x‖ • e₀.1) = ‖x‖ • e₀.1 := by
      rw [map_smul, Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rwa [real_inner_comm]))]
    have hR_grad := meerschaertGrad_comp_linearIsometryEquiv α R (fun y ↦ g ‖y‖) (‖x‖ • e₀.1)
    rw [hrad_inv R, hR_pt, Submodule.reflection_symm] at hR_grad
    have hinner : ⟪w, z_perp⟫_ℝ = -⟪w, z_perp⟫_ℝ := by
      calc ⟪w, z_perp⟫_ℝ = ⟪R w, z_perp⟫_ℝ := by rw [← hR_grad]
        _ = ⟪w, R z_perp⟫_ℝ := by rw [R.inner_map_eq_flip, Submodule.reflection_symm]
        _ = -⟪w, z_perp⟫_ℝ := by
            rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, inner_neg_right]
    linarith
  have hQ_grad := meerschaertGrad_comp_linearIsometryEquiv α Q.symm (fun y ↦ g ‖y‖) x
  rw [hrad_inv Q.symm, hQsymm_x, LinearIsometryEquiv.symm_symm] at hQ_grad
  change meerschaertGrad α (fun y ↦ g ‖y‖) x = ⟪w, e₀.1⟫_ℝ • u₀.1
  rw [hQ_grad]
  change Q w = ⟪w, e₀.1⟫_ℝ • u₀.1
  nth_rw 1 [hw_eq]
  rw [map_smul, hQe₀]

private theorem gaussian_lipschitz_and_bounded (n : ℕ) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-‖y‖ ^ 2)) ∧
      ∀ y : EuclideanSpace ℝ (Fin n), |Real.exp (-‖y‖ ^ 2)| ≤ 1 := by
  have hg_lip : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-t ^ 2)) :=
    lipschitzWith_of_nnNorm_deriv_le (by fun_prop) fun t ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
        (show HasDerivAt (fun r : ℝ ↦ Real.exp (-r ^ 2)) (Real.exp (-t ^ 2) * (-2 * t)) t by
          simpa [sq] using ((hasDerivAt_pow 2 t).neg).exp).deriv,
        abs_mul, abs_of_pos (Real.exp_pos _), show |-2 * t| = 2 * |t| by rw [abs_mul]; norm_num]
      have hexp_t : 2 * |t| ≤ Real.exp (t ^ 2) := by
        linarith [sq_abs t, sq_nonneg (|t| - 1), Real.add_one_le_exp (t ^ 2)]
      exact (mul_le_mul_of_nonneg_left hexp_t (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa using (hg_lip.dist_le_mul ‖x‖ ‖y‖).trans (by simp [dist_eq_norm, abs_norm_sub_norm_le]),
    fun y ↦ by rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖y‖]⟩

/-- **Nontrivial radial Gaussian witness**: for `1 ≤ n`, `α ∈ (1, 2)`, and every `x ≠ 0`,
`⟪meerschaertGrad α (fun y ↦ exp (-‖y‖²)) x, x⟫ < 0`, so `meerschaertGrad α u x ≠ 0`. -/
theorem inner_meerschaertGrad_gaussian_neg {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ⟪meerschaertGrad α (fun y ↦ Real.exp (-‖y‖ ^ 2)) x, x⟫_ℝ < 0 := by
  have : NeZero n := ⟨by omega⟩
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.exp (-‖y‖ ^ 2)
  obtain ⟨hlip, hbdd⟩ := gaussian_lipschitz_and_bounded n
  have hf_cont := continuous_directionalFracDeriv_sphere h1 h2 hlip hbdd x
  rw [meerschaertGrad_def, inner_sphereFirstMoment (integrable_sphere_of_continuous hf_cont) x]
  let G : UnitSphere n → ℝ := fun v ↦ directionalFracDeriv α v.1 u x * ⟪v.1, x⟫_ℝ
  have hG_cont : Continuous G := hf_cont.mul (continuous_subtype_val.inner continuous_const)
  have hsum_int : 2 * ∫ v : UnitSphere n, G v ∂sphereMeasure n =
      ∫ v : UnitSphere n, (G v + G (-v)) ∂sphereMeasure n := by
    have hneg : ∫ v : UnitSphere n, G (-v) ∂sphereMeasure n =
        ∫ v : UnitSphere n, G v ∂sphereMeasure n := by
      have hfun : (fun v : UnitSphere n ↦ G ((LinearIsometryEquiv.neg ℝ).unitSphereEquiv v)) =
          fun v ↦ G (-v) := funext fun v ↦ congrArg G (Subtype.ext (by simp))
      simpa only [hfun] using integral_sphere_unitSphereEquiv (LinearIsometryEquiv.neg ℝ) G
    have hGn_int : Integrable (fun v : UnitSphere n ↦ G (-v)) (sphereMeasure n) :=
      integrable_sphere_of_continuous (hG_cont.comp continuous_neg)
    rw [integral_add (integrable_sphere_of_continuous hG_cont) hGn_int, hneg]; ring
  suffices hneg_sum : ∫ v : UnitSphere n, (G v + G (-v)) ∂sphereMeasure n < 0 by
    change ∫ v : UnitSphere n, G v ∂sphereMeasure n < 0; linarith
  set cα : ℝ := (α - 1) / Real.Gamma (2 - α)
  have hcα_pos : 0 < cα := div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))
  have hpt : ∀ v : UnitSphere n, G v + G (-v) =
      cα * ⟪v.1, x⟫_ℝ * ∫ s in Set.Ioi (0 : ℝ), (u (x + s • v.1) - u (x - s • v.1)) / s ^ α :=
    fun v ↦ by
      dsimp only [G]
      rw [show (-v : UnitSphere n).1 = -v.1 from rfl, inner_neg_left,
        directionalFracDeriv_def, directionalFracDeriv_def,
        show cα * (∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v.1 u x s) * ⟪v.1, x⟫_ℝ +
            cα * (∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α (-v.1) u x s) *
              (-⟪v.1, x⟫_ℝ) =
          cα * ⟪v.1, x⟫_ℝ * ((∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α v.1 u x s) -
            ∫ s in Set.Ioi (0 : ℝ), directionalFracIntegrand α (-v.1) u x s) by ring,
        ← integral_sub (integrableOn_directionalFracIntegrand h1 h2 v.1 hlip hbdd x)
          (integrableOn_directionalFracIntegrand h1 h2 (-v.1) hlip hbdd x)]
      exact congrArg (cα * ⟪v.1, x⟫_ℝ * ·) (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [directionalFracIntegrand_def, smul_neg, sub_neg_eq_add]; ring)
  have hnonpos : ∀ v : UnitSphere n, G v + G (-v) ≤ 0 := fun v ↦ by
    rw [hpt v]
    have hcomm : ⟪v.1, x⟫_ℝ = ⟪x, v.1⟫_ℝ := real_inner_comm x v.1
    rcases lt_trichotomy ⟪v.1, x⟫_ℝ 0 with hlt | heq | hgt
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_neg_of_pos_of_neg hcα_pos hlt).le
        (setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
          div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by rw [norm_sub_sq_real, norm_add_sq_real, inner_smul_right]; nlinarith)))
            (Real.rpow_pos_of_pos hs α).le)
    · rw [heq, mul_zero, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hcα_pos hgt).le
        (setIntegral_nonpos measurableSet_Ioi fun s (hs : 0 < s) ↦
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_exp.mpr
            (by rw [norm_sub_sq_real, norm_add_sq_real, inner_smul_right]; nlinarith)))
            (Real.rpow_pos_of_pos hs α).le)
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let v₀ : UnitSphere n := ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hv₀_neg : G v₀ + G (-v₀) < 0 := by
    rw [hpt v₀]
    have hinner : ⟪v₀.1, x⟫_ℝ = ‖x‖ := by
      rw [show v₀.1 = ‖x‖⁻¹ • x from rfl, inner_smul_left, real_inner_self_eq_norm_sq, sq,
        RCLike.conj_to_real, inv_mul_cancel_left₀ hnorm_pos.ne']
    have hinner' : ⟪x, v₀.1⟫_ℝ = ‖x‖ := by rwa [real_inner_comm]
    rw [hinner]
    refine mul_neg_of_pos_of_neg (mul_pos hcα_pos hnorm_pos) ?_
    have hint_diff : IntegrableOn (fun s : ℝ ↦ (u (x - s • v₀.1) - u (x + s • v₀.1)) / s ^ α)
        (Set.Ioi 0) :=
      IntegrableOn.congr_fun ((integrableOn_directionalFracIntegrand h1 h2 (-v₀.1) hlip hbdd x).sub
        (integrableOn_directionalFracIntegrand h1 h2 v₀.1 hlip hbdd x))
        (fun s _ ↦ by dsimp only [Pi.sub_apply]; rw [directionalFracIntegrand_def,
          directionalFracIntegrand_def, smul_neg, sub_neg_eq_add]; ring) measurableSet_Ioi
    have hpos_int : 0 < ∫ s in Set.Ioi (0 : ℝ),
        (u (x - s • v₀.1) - u (x + s • v₀.1)) / s ^ α := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
          div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
            (by rw [norm_sub_sq_real, norm_add_sq_real, inner_smul_right]; nlinarith)))
            (Real.rpow_pos_of_pos hs α).le) hint_diff]
      have hsup : Function.support (fun s : ℝ ↦ (u (x - s • v₀.1) - u (x + s • v₀.1)) / s ^ α) ∩
          Set.Ioi 0 = Set.Ioi 0 := by
        ext s
        simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_Ioi, and_iff_right_iff_imp]
        exact fun hs ↦ div_ne_zero (sub_ne_zero.mpr (Real.exp_injective.ne
          (by rw [norm_sub_sq_real, norm_add_sq_real, inner_smul_right]; nlinarith)))
          (Real.rpow_pos_of_pos hs α).ne'
      rw [hsup]; exact isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩
    have hneg_eq : (∫ s in Set.Ioi (0 : ℝ), (u (x + s • v₀.1) - u (x - s • v₀.1)) / s ^ α) =
        -∫ s in Set.Ioi (0 : ℝ), (u (x - s • v₀.1) - u (x + s • v₀.1)) / s ^ α := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    linarith
  have hcont_neg : Continuous (fun v : UnitSphere n ↦ -(G v + G (-v))) :=
    (hG_cont.add (hG_cont.comp continuous_neg)).neg
  have hpos_sphere : 0 < ∫ v : UnitSphere n, -(G v + G (-v)) ∂sphereMeasure n := by
    rw [integral_pos_iff_support_of_nonneg (fun v ↦ neg_nonneg.mpr (hnonpos v))
      (integrable_sphere_of_continuous hcont_neg)]
    exact (isOpen_ne_fun hcont_neg continuous_const).measure_pos (sphereMeasure n)
      ⟨v₀, by simp; linarith⟩
  rw [integral_neg] at hpos_sphere; linarith

/-- Corollary: `meerschaertGrad α (fun y ↦ exp (-‖y‖²)) x ≠ 0` for `1 ≤ n`, `α ∈ (1, 2)`,
`x ≠ 0`. -/
theorem meerschaertGrad_gaussian_ne_zero {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (h1 : 1 < α) (h2 : α < 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    meerschaertGrad α (fun y ↦ Real.exp (-‖y‖ ^ 2)) x ≠ 0 := fun h0 ↦ by
  have h := inner_meerschaertGrad_gaussian_neg hn h1 h2 hx
  rw [h0, inner_zero_left] at h; exact lt_irrefl 0 h

/-- **Upper endpoint sharpness (`α = 2`)**: for `1 ≤ n`, the smooth radial Gaussian
`u(y) = exp (-‖y‖²)` at `x = e₀`, `v = e₀` fails
`IntegrableOn (directionalFracIntegrand 2 e₀ u e₀) (Ioi 0)`. -/
theorem not_integrableOn_directionalFracIntegrand_at_two {n : ℕ} [NeZero n] :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
    ¬ IntegrableOn (directionalFracIntegrand 2 e₀ (fun y ↦ Real.exp (-‖y‖ ^ 2)) e₀)
      (Set.Ioi 0) := by
  intro e₀ hint
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-1) * s ^ (-1 : ℝ)) (Set.Ioo 0 (1 / 2)) :=
    ((hint.mono_set Set.Ioo_subset_Ioi_self).neg).mono' (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.1.le _)),
          Pi.neg_apply, directionalFracIntegrand_def, neg_div', neg_sub, Real.rpow_two, he₀_norm,
          one_pow, show ‖e₀ - s • e₀‖ ^ 2 = (1 - s) ^ 2 by
            rw [show e₀ - s • e₀ = (1 - s) • e₀ by module, norm_smul, he₀_norm, mul_one,
              Real.norm_eq_abs, sq_abs],
          show Real.exp (-1) * s ^ (-1 : ℝ) = (Real.exp (-1) * s) / s ^ 2 by
            rw [Real.rpow_neg_one]; field_simp [hs.1.ne']]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
        rw [show Real.exp (-(1 - s) ^ 2) = Real.exp (-1) * Real.exp (2 * s - s ^ 2) by
          rw [← Real.exp_add]; congr 1; ring]
        have h2s : 1 + s ≤ Real.exp (2 * s - s ^ 2) := by
          nlinarith [Real.add_one_le_exp (2 * s - s ^ 2), hs.1, hs.2]
        nlinarith [Real.exp_pos (-1), h2s])
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Set.Ioo 0 (1 / 2)) :=
    IntegrableOn.congr_fun (hrpow_int.const_mul (Real.exp (-1))⁻¹)
      (fun _ _ ↦ inv_mul_cancel_left₀ (Real.exp_pos (-1)).ne' _) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)] at h1; linarith

/-- **Lower endpoint sharpness (`α = 1`)**: for `1 ≤ n`, the smooth radial Gaussian
`u(y) = exp (-‖y‖²)` at `x = 0`, `v = e₀` fails
`IntegrableOn (directionalFracIntegrand 1 e₀ u 0) (Ioi 0)`. -/
theorem not_integrableOn_directionalFracIntegrand_at_one {n : ℕ} [NeZero n] :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) 1
    ¬ IntegrableOn (directionalFracIntegrand 1 e₀ (fun y ↦ Real.exp (-‖y‖ ^ 2)) 0)
      (Set.Ioi 0) := by
  intro e₀ hint
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hc_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ (1 - Real.exp (-1)) * s ^ (-1 : ℝ)) (Set.Ioi 1) :=
    (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono' (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 1 < s) ↦ by
        have hs0 : 0 < s := zero_lt_one.trans hs
        rw [Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hs0.le _)),
          directionalFracIntegrand_def, Real.rpow_one, norm_zero, zero_pow two_ne_zero, neg_zero,
          Real.exp_zero, zero_sub, norm_neg, norm_smul, he₀_norm, mul_one,
          Real.norm_of_nonneg hs0.le, Real.rpow_neg_one, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right
          (by linarith [Real.exp_le_exp.mpr (by nlinarith : -s ^ 2 ≤ -1)]) hs0.le)
  have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Set.Ioi 1) :=
    IntegrableOn.congr_fun (hrpow_int.const_mul (1 - Real.exp (-1))⁻¹)
      (fun _ _ ↦ inv_mul_cancel_left₀ hc_pos.ne' _) measurableSet_Ioi
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at h1; linarith

/-- Smooth bounded exterior transition profile `-Real.smoothTransition (-1 - r)`:
identically `0` on `[-1, ∞)` (hence on `[0, ∞)` with all derivatives zero) and `-1` on
`(-∞, -2]`. -/
def marchaudExteriorBump (r : ℝ) : ℝ := -Real.smoothTransition (-1 - r)

theorem marchaudExteriorBump_def (r : ℝ) :
    marchaudExteriorBump r = -Real.smoothTransition (-1 - r) := rfl

/-- `marchaudExteriorBump` is infinitely smooth (`C^k` for every `k : ℕ∞`) on `ℝ`. -/
theorem contDiff_marchaudExteriorBump {k : ℕ∞} : ContDiff ℝ k marchaudExteriorBump := by
  rw [funext marchaudExteriorBump_def]; fun_prop

/-- `marchaudExteriorBump` vanishes identically on `[-1, ∞)`. -/
theorem marchaudExteriorBump_eq_zero_of_ge {r : ℝ} (hr : -1 ≤ r) : marchaudExteriorBump r = 0 := by
  rw [marchaudExteriorBump_def, Real.smoothTransition.zero_of_nonpos (by linarith), neg_zero]

/-- `|marchaudExteriorBump r| ≤ 1` for every `r ∈ ℝ`. -/
theorem abs_marchaudExteriorBump_le_one (r : ℝ) : |marchaudExteriorBump r| ≤ 1 := by
  rw [marchaudExteriorBump_def, abs_neg, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- For every `α ∈ (1, 2)`, `|a| ≤ 1`, and `r > 0`, the 1D Marchaud difference quotient of
`marchaudExteriorBump` at `r` is integrable on `(0, ∞)`. -/
theorem integrableOn_directionalFracIntegrand1D_marchaudExteriorBump {α a r : ℝ}
    (h1 : 1 < α) (h2 : α < 2) (ha : |a| ≤ 1) (hr : 0 < r) :
    IntegrableOn (directionalFracIntegrand1D α a marchaudExteriorBump r) (Set.Ioi 0) := by
  refine (integrableOn_marchaudDomEnvelope h1 h2 2 2).mono' ?_ ?_
  · exact (((continuous_const.sub ((contDiff_marchaudExteriorBump (k := 0)).continuous.comp
      (continuous_const.sub (continuous_id.mul continuous_const)))).measurable.div
        (measurable_id.pow_const α)).aestronglyMeasurable)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s (hs : 0 < s)
    rw [directionalFracIntegrand1D_def]
    have hfar : |marchaudExteriorBump r - marchaudExteriorBump (r - s * a)| ≤ 2 := by
      linarith [abs_sub (marchaudExteriorBump r) (marchaudExteriorBump (r - s * a)),
        abs_marchaudExteriorBump_le_one r, abs_marchaudExteriorBump_le_one (r - s * a)]
    refine norm_div_rpow_le_marchaudDomEnvelope h1 hs ?_ hfar
    rcases le_or_gt s 1 with hs1 | hs1
    · have hsa : s * a ≤ 1 := by nlinarith [(le_abs_self a).trans ha]
      rw [marchaudExteriorBump_eq_zero_of_ge (by linarith),
        marchaudExteriorBump_eq_zero_of_ge (by linarith), sub_self, abs_zero]
      positivity
    · linarith

/-- Along the outgoing direction `a = -1`, `directionalFracDeriv1D α (-1) marchaudExteriorBump 1`
vanishes identically because `1 + s > -1` for all `s > 0`. -/
theorem directionalFracDeriv1D_marchaudExteriorBump_neg_one (α : ℝ) :
    directionalFracDeriv1D α (-1) marchaudExteriorBump 1 = 0 := by
  rw [directionalFracDeriv1D_def, setIntegral_eq_zero_of_forall_eq_zero fun s (hs : 0 < s) ↦ by
    rw [directionalFracIntegrand1D_def, marchaudExteriorBump_eq_zero_of_ge (by norm_num),
      marchaudExteriorBump_eq_zero_of_ge (by linarith), sub_self, zero_div], mul_zero]

/-- Along the incoming direction `a = 1`, `directionalFracDeriv1D α 1 marchaudExteriorBump 1 > 0`
for every `α ∈ (1, 2)`, proving that `directionalFracDeriv1D` at `r = 1 > 0` is not determined by
the restriction of the profile to `[0, ∞)` alone. -/
theorem directionalFracDeriv1D_marchaudExteriorBump_one_pos {α : ℝ} (h1 : 1 < α) (h2 : α < 2) :
    0 < directionalFracDeriv1D α 1 marchaudExteriorBump 1 := by
  rw [directionalFracDeriv1D_def]
  refine mul_pos (div_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith))) ?_
  have hint := integrableOn_directionalFracIntegrand1D_marchaudExteriorBump h1 h2
    (a := 1) (r := 1) (by norm_num) zero_lt_one
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ),
      0 ≤ directionalFracIntegrand1D α 1 marchaudExteriorBump 1 s := fun s (hs : 0 < s) ↦ by
    rw [directionalFracIntegrand1D_def, marchaudExteriorBump_eq_zero_of_ge (by norm_num), zero_sub,
      marchaudExteriorBump_def, neg_neg]
    exact div_nonneg (Real.smoothTransition.nonneg _) (Real.rpow_pos_of_pos hs α).le
  have hsub : Set.Ioc (3 : ℝ) 4 ⊆ Set.Ioi 0 := fun _ hs ↦ Set.mem_Ioi.mpr (by linarith [hs.1])
  have hlo : ∫ _ in Set.Ioc (3 : ℝ) 4, ((4 : ℝ) ^ α)⁻¹ ≤
      ∫ s in Set.Ioc (3 : ℝ) 4, directionalFracIntegrand1D α 1 marchaudExteriorBump 1 s := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun s hs ↦ ?_
    rw [directionalFracIntegrand1D_def, marchaudExteriorBump_eq_zero_of_ge (by norm_num), zero_sub,
      marchaudExteriorBump_def, Real.smoothTransition.one_of_one_le (by linarith [hs.1]), neg_neg,
      one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hs.1]) α)
      (Real.rpow_le_rpow (by linarith [hs.1]) hs.2 (by linarith))
  have hconst : ∫ _ in Set.Ioc (3 : ℝ) 4, ((4 : ℝ) ^ α)⁻¹ = ((4 : ℝ) ^ α)⁻¹ := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; ring
  exact (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) α)).trans_le
    ((hconst ▸ hlo).trans (setIntegral_mono_set hint
      ((ae_restrict_mem measurableSet_Ioi).mono hnn) (Eventually.of_forall hsub)))

end KineticTransport

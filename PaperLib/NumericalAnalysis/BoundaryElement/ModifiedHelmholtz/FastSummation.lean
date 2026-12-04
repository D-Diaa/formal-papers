/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.BoundaryElement.ModifiedHelmholtz.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Fast Summation and Exponential-Linear Product Quadrature

This module develops one-pass `O(N)` directional sweep recurrences and exponential-linear product
quadrature for one-dimensional modified Helmholtz Green's operators on monotone grids
`a = x 0 ≤ x 1 ≤ ⋯ ≤ x (Fin.last N) = b`. Using the multiplicative semigroup property of the
exponential kernel, both directional sweeps decompose into two-level recurrences driven by local
panel integrals `modifiedHelmholtzLocalRight` and `modifiedHelmholtzLocalLeft`. Coupling those panel
integrals with exact affine product-integration weights `expLinearWeight0` and `expLinearWeight1`
yields strictly positive quadrature rules with `O(Δx^3)` local truncation error on twice
differentiable sources.

## Main definitions

- `PaperLib.BoundaryElement.modifiedHelmholtzLocalRight`: local right-going modified Helmholtz
  panel integral `α * ∫ y in x₀..x₁, Real.exp (-α * (x₁ - y)) * f y`.
- `PaperLib.BoundaryElement.modifiedHelmholtzLocalLeft`: local left-going modified Helmholtz
  panel integral `α * ∫ y in x₀..x₁, Real.exp (-α * (y - x₀)) * f y`.
- `PaperLib.BoundaryElement.expLinearWeight0`: far-node exponential-linear product quadrature
  weight `(1 - Real.exp (-β) - β * Real.exp (-β)) / β`.
- `PaperLib.BoundaryElement.expLinearWeight1`: near-node exponential-linear product quadrature
  weight `((β - 1) + Real.exp (-β)) / β`.

## Main results

- `PaperLib.BoundaryElement.modifiedHelmholtzLocalRight_eq_modifiedHelmholtzRight`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLocalLeft_eq_modifiedHelmholtzLeft`,
  `PaperLib.BoundaryElement.modifiedHelmholtzRight_grid_zero`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLeft_grid_last`,
  `PaperLib.BoundaryElement.modifiedHelmholtzRight_grid_succ`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLeft_grid_castSucc`: local panel identifications and
  exact one-step forward and backward sweep recurrences across monotone partitions.
- `PaperLib.BoundaryElement.expLinearWeight0_pos`,
  `PaperLib.BoundaryElement.expLinearWeight1_pos`,
  `PaperLib.BoundaryElement.expLinearWeight0_add_expLinearWeight1`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLocalRight_affine`,
  `PaperLib.BoundaryElement.modifiedHelmholtzLocalLeft_affine`,
  `PaperLib.BoundaryElement.abs_modifiedHelmholtzLocalRight_sub_quad_le`,
  `PaperLib.BoundaryElement.abs_modifiedHelmholtzLocalLeft_sub_quad_le`: strict weight positivity,
  weight sum identity, exactness on affine functions, and `O(Δx^3)` local truncation error bounds.
- `PaperLib.BoundaryElement.modifiedHelmholtz_fastSweep_witness_two_panel`,
  `PaperLib.BoundaryElement.expLinearWeight_sharpness_zero`,
  `PaperLib.BoundaryElement.expLinearWeight_sharpness_neg`: explicit two-panel mesh sweep witness
  and sharpness evaluations at `β = 0` and `β = -1`.

## Implementation notes

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). At `β = 0`, Lean's totalized real division evaluates both
`expLinearWeight0 0` and `expLinearWeight1 0` to `0`, matching the removable-singularity limit
`β → 0⁺`; non-degenerate panel statements explicitly require `0 < β` (or `0 < α` and `x₀ < x₁`).

## References

* H. Cheng, J. Huang, and T. J. Leiterman, *An adaptive fast solver for the modified Helmholtz
  equation in two dimensions*, J. Comput. Phys. (2005), DOI `10.1016/j.jcp.2005.06.006`.
* M. C. A. Kropinski and B. Quaife, *Fast integral equation methods for the modified Helmholtz
  equation*, J. Comput. Phys. (2010), DOI `10.1016/j.jcp.2010.09.030`.

## Tags

boundary element method, modified Helmholtz equation, fast summation, exponential sweep,
product quadrature, linear interpolation error
-/

public section

namespace PaperLib.BoundaryElement

section SweepRecurrences

/-- Local right-going modified Helmholtz panel integral
`α * ∫ y in x₀..x₁, exp (-α * (x₁ - y)) * f y` on `[x₀, x₁]`. -/
@[expose] noncomputable def modifiedHelmholtzLocalRight (α x₀ x₁ : ℝ) (f : ℝ → ℝ) : ℝ :=
  α * ∫ y in x₀..x₁, Real.exp (-α * (x₁ - y)) * f y

lemma modifiedHelmholtzLocalRight_def (α x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalRight α x₀ x₁ f =
      α * ∫ y in x₀..x₁, Real.exp (-α * (x₁ - y)) * f y := rfl

/-- Local left-going modified Helmholtz panel integral
`α * ∫ y in x₀..x₁, exp (-α * (y - x₀)) * f y` on `[x₀, x₁]`. -/
@[expose] noncomputable def modifiedHelmholtzLocalLeft (α x₀ x₁ : ℝ) (f : ℝ → ℝ) : ℝ :=
  α * ∫ y in x₀..x₁, Real.exp (-α * (y - x₀)) * f y

lemma modifiedHelmholtzLocalLeft_def (α x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalLeft α x₀ x₁ f =
      α * ∫ y in x₀..x₁, Real.exp (-α * (y - x₀)) * f y := rfl

@[simp, grind =]
theorem modifiedHelmholtzLocalRight_self (α x₀ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalRight α x₀ x₀ f = 0 := by
  simp [modifiedHelmholtzLocalRight]

@[simp, grind =]
theorem modifiedHelmholtzLocalLeft_self (α x₀ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalLeft α x₀ x₀ f = 0 := by
  simp [modifiedHelmholtzLocalLeft]

@[simp, grind =]
theorem modifiedHelmholtzLocalRight_zero_param (x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalRight 0 x₀ x₁ f = 0 := by
  simp [modifiedHelmholtzLocalRight]

@[simp, grind =]
theorem modifiedHelmholtzLocalLeft_zero_param (x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalLeft 0 x₀ x₁ f = 0 := by
  simp [modifiedHelmholtzLocalLeft]

@[simp, grind =]
theorem modifiedHelmholtzLocalRight_zero (α x₀ x₁ : ℝ) :
    modifiedHelmholtzLocalRight α x₀ x₁ 0 = 0 := by
  simp [modifiedHelmholtzLocalRight]

@[simp, grind =]
theorem modifiedHelmholtzLocalLeft_zero (α x₀ x₁ : ℝ) :
    modifiedHelmholtzLocalLeft α x₀ x₁ 0 = 0 := by
  simp [modifiedHelmholtzLocalLeft]

/-- Bridge identifying `modifiedHelmholtzLocalRight α x₀ x₁ f` with `modifiedHelmholtzRight`
started at `x₀` and evaluated at `x₁`. -/
theorem modifiedHelmholtzLocalRight_eq_modifiedHelmholtzRight (α x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalRight α x₀ x₁ f = modifiedHelmholtzRight α x₀ f x₁ := by
  rw [modifiedHelmholtzLocalRight_def, modifiedHelmholtzRight_def]

/-- Bridge identifying `modifiedHelmholtzLocalLeft α x₀ x₁ f` with `modifiedHelmholtzLeft`
ending at `x₁` and evaluated at `x₀`. -/
theorem modifiedHelmholtzLocalLeft_eq_modifiedHelmholtzLeft (α x₀ x₁ : ℝ) (f : ℝ → ℝ) :
    modifiedHelmholtzLocalLeft α x₀ x₁ f = modifiedHelmholtzLeft α x₁ f x₀ := by
  rw [modifiedHelmholtzLocalLeft_def, modifiedHelmholtzLeft_def]

/-- Forward sweep initial condition `modifiedHelmholtzRight α a f (x 0) = 0` at the left grid
endpoint `x 0 = a`. -/
theorem modifiedHelmholtzRight_grid_zero {N : ℕ} {α a : ℝ} {f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx0 : x 0 = a) :
    modifiedHelmholtzRight α a f (x 0) = 0 := by
  rw [hx0, modifiedHelmholtzRight_self]

/-- Backward sweep terminal condition `modifiedHelmholtzLeft α b f (x (Fin.last N)) = 0` at the
right grid endpoint `x (Fin.last N) = b`. -/
theorem modifiedHelmholtzLeft_grid_last {N : ℕ} {α b : ℝ} {f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hxN : x (Fin.last N) = b) :
    modifiedHelmholtzLeft α b f (x (Fin.last N)) = 0 := by
  rw [hxN, modifiedHelmholtzLeft_self]

/-- Exact one-step forward sweep recurrence across any monotone partition
`a = x 0 ≤ x 1 ≤ ⋯ ≤ x (Fin.last N) = b` for continuous `f` on `Set.Icc a b`. -/
theorem modifiedHelmholtzRight_grid_succ {N : ℕ} {α a b : ℝ} {f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx_mono : Monotone x) (hx0 : x 0 = a) (hxN : x (Fin.last N) = b) (i : Fin N) :
    modifiedHelmholtzRight α a f (x i.succ) =
      Real.exp (-α * (x i.succ - x i.castSucc)) *
          modifiedHelmholtzRight α a f (x i.castSucc) +
        modifiedHelmholtzLocalRight α (x i.castSucc) (x i.succ) f := by
  have ha_le : a ≤ x i.castSucc := hx0 ▸ hx_mono (Fin.zero_le i.castSucc)
  have hstep_le : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
  have hle_b : x i.succ ≤ b := hxN ▸ hx_mono (Fin.le_last i.succ)
  have hcont : ContinuousOn (fun y ↦ Real.exp (-α * (x i.succ - y)) * f y) (Set.Icc a b) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn).mul hf
  have hint1 : IntervalIntegrable (fun y ↦ Real.exp (-α * (x i.succ - y)) * f y)
      MeasureTheory.volume a (x i.castSucc) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (hstep_le.trans hle_b))).intervalIntegrable_of_Icc ha_le
  have hint2 : IntervalIntegrable (fun y ↦ Real.exp (-α * (x i.succ - y)) * f y)
      MeasureTheory.volume (x i.castSucc) (x i.succ) :=
    (hcont.mono (Set.Icc_subset_Icc ha_le hle_b)).intervalIntegrable_of_Icc hstep_le
  rw [modifiedHelmholtzRight_def, modifiedHelmholtzRight_def, modifiedHelmholtzLocalRight_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hfac : (∫ y in a..x i.castSucc, Real.exp (-α * (x i.succ - y)) * f y) =
      Real.exp (-α * (x i.succ - x i.castSucc)) *
        ∫ y in a..x i.castSucc, Real.exp (-α * (x i.castSucc - y)) * f y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hfac]
  ring

/-- Exact one-step backward sweep recurrence across any monotone partition
`a = x 0 ≤ x 1 ≤ ⋯ ≤ x (Fin.last N) = b` for continuous `f` on `Set.Icc a b`. -/
theorem modifiedHelmholtzLeft_grid_castSucc {N : ℕ} {α a b : ℝ} {f : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hx_mono : Monotone x) (hx0 : x 0 = a) (hxN : x (Fin.last N) = b) (i : Fin N) :
    modifiedHelmholtzLeft α b f (x i.castSucc) =
      Real.exp (-α * (x i.succ - x i.castSucc)) *
          modifiedHelmholtzLeft α b f (x i.succ) +
        modifiedHelmholtzLocalLeft α (x i.castSucc) (x i.succ) f := by
  have ha_le : a ≤ x i.castSucc := hx0 ▸ hx_mono (Fin.zero_le i.castSucc)
  have hstep_le : x i.castSucc ≤ x i.succ := hx_mono (Fin.castSucc_le_succ i)
  have hle_b : x i.succ ≤ b := hxN ▸ hx_mono (Fin.le_last i.succ)
  have hcont : ContinuousOn (fun y ↦ Real.exp (-α * (y - x i.castSucc)) * f y) (Set.Icc a b) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul hf
  have hint1 : IntervalIntegrable (fun y ↦ Real.exp (-α * (y - x i.castSucc)) * f y)
      MeasureTheory.volume (x i.castSucc) (x i.succ) :=
    (hcont.mono (Set.Icc_subset_Icc ha_le hle_b)).intervalIntegrable_of_Icc hstep_le
  have hint2 : IntervalIntegrable (fun y ↦ Real.exp (-α * (y - x i.castSucc)) * f y)
      MeasureTheory.volume (x i.succ) b :=
    (hcont.mono (Set.Icc_subset_Icc (ha_le.trans hstep_le) le_rfl)).intervalIntegrable_of_Icc hle_b
  rw [modifiedHelmholtzLeft_def, modifiedHelmholtzLeft_def, modifiedHelmholtzLocalLeft_def,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hfac : (∫ y in x i.succ..b, Real.exp (-α * (y - x i.castSucc)) * f y) =
      Real.exp (-α * (x i.succ - x i.castSucc)) *
        ∫ y in x i.succ..b, Real.exp (-α * (y - x i.succ)) * f y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [hfac]
  ring

end SweepRecurrences

section ExpLinearQuadrature

/-- Far-node exponential-linear product quadrature weight
`(1 - exp (-β) - β * exp (-β)) / β` for dimensionless panel step `β`. -/
@[expose] noncomputable def expLinearWeight0 (β : ℝ) : ℝ :=
  (1 - Real.exp (-β) - β * Real.exp (-β)) / β

lemma expLinearWeight0_def (β : ℝ) :
    expLinearWeight0 β = (1 - Real.exp (-β) - β * Real.exp (-β)) / β := rfl

/-- Near-node exponential-linear product quadrature weight
`((β - 1) + exp (-β)) / β` for dimensionless panel step `β`. -/
@[expose] noncomputable def expLinearWeight1 (β : ℝ) : ℝ :=
  ((β - 1) + Real.exp (-β)) / β

lemma expLinearWeight1_def (β : ℝ) :
    expLinearWeight1 β = ((β - 1) + Real.exp (-β)) / β := rfl

@[simp, grind =]
theorem expLinearWeight0_zero : expLinearWeight0 0 = 0 := by
  simp [expLinearWeight0]

@[simp, grind =]
theorem expLinearWeight1_zero : expLinearWeight1 0 = 0 := by
  simp [expLinearWeight1]

/-- Strict positivity of the far-node quadrature weight `expLinearWeight0 β` for `0 < β`. -/
theorem expLinearWeight0_pos {β : ℝ} (hβ : 0 < β) : 0 < expLinearWeight0 β := by
  rw [expLinearWeight0_def]
  refine div_pos ?_ hβ
  have hlt : β + 1 < Real.exp β := Real.add_one_lt_exp hβ.ne'
  have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-β))
  have hcancel : Real.exp β * Real.exp (-β) = 1 := by rw [← Real.exp_add]; simp
  linarith

/-- Strict positivity of the near-node quadrature weight `expLinearWeight1 β` for `0 < β`. -/
theorem expLinearWeight1_pos {β : ℝ} (hβ : 0 < β) : 0 < expLinearWeight1 β := by
  rw [expLinearWeight1_def]
  refine div_pos ?_ hβ
  have hlt : -β + 1 < Real.exp (-β) := Real.add_one_lt_exp (neg_ne_zero.mpr hβ.ne')
  linarith

/-- Sum identity `expLinearWeight0 β + expLinearWeight1 β = 1 - exp (-β)` for `0 < β`. -/
theorem expLinearWeight0_add_expLinearWeight1 {β : ℝ} (hβ : 0 < β) :
    expLinearWeight0 β + expLinearWeight1 β = 1 - Real.exp (-β) := by
  rw [expLinearWeight0_def, expLinearWeight1_def]
  have hβ0 : β ≠ 0 := hβ.ne'
  field_simp [hβ0]
  ring

/-- Exactness of `modifiedHelmholtzLocalRight` on any affine function
`y ↦ f₀ + (f₁ - f₀) * ((y - x₀) / (x₁ - x₀))` when `0 < α` and `x₀ < x₁`. -/
theorem modifiedHelmholtzLocalRight_affine {α x₀ x₁ : ℝ} (hα : 0 < α) (hx : x₀ < x₁)
    (f₀ f₁ : ℝ) :
    modifiedHelmholtzLocalRight α x₀ x₁
        (fun y ↦ f₀ + (f₁ - f₀) * ((y - x₀) / (x₁ - x₀))) =
      expLinearWeight0 (α * (x₁ - x₀)) * f₀ +
        expLinearWeight1 (α * (x₁ - x₀)) * f₁ := by
  rw [modifiedHelmholtzLocalRight_def, ← intervalIntegral.integral_const_mul]
  set Δx := x₁ - x₀
  have hΔx : Δx ≠ 0 := (sub_pos.mpr hx).ne'
  have hα0 : α ≠ 0 := hα.ne'
  set B := (f₁ - f₀) / Δx
  set C := f₀ - B * x₀ - B / α
  have hderiv : ∀ y ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun y ↦ (C + B * y) * Real.exp (-α * (x₁ - y)))
        (α * (Real.exp (-α * (x₁ - y)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx)))) y :=
    fun y _ ↦ by
      have hlin : HasDerivAt (fun y ↦ C + B * y) B y :=
        ((hasDerivAt_const y C).fun_add ((hasDerivAt_id y).const_mul B)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y ↦ Real.exp (-α * (x₁ - y)))
          (α * Real.exp (-α * (x₁ - y))) y := by
        have harg : HasDerivAt (fun y ↦ -α * (x₁ - y)) α y :=
          (((hasDerivAt_const y x₁).fun_sub (hasDerivAt_id y)).const_mul (-α)).congr_deriv
            (by ring)
        convert harg.exp using 1; ring
      refine (hlin.fun_mul hexp).congr_deriv ?_
      dsimp only [B, C]
      field_simp [hα0, hΔx]
      ring
  have hint : IntervalIntegrable
      (fun y ↦ α * (Real.exp (-α * (x₁ - y)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx))))
      MeasureTheory.volume x₀ x₁ := by
    have hcont : Continuous
        (fun y ↦ α * (Real.exp (-α * (x₁ - y)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx)))) :=
      continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (continuous_const.add (continuous_const.mul
          ((continuous_id.sub continuous_const).div_const Δx))))
    exact hcont.intervalIntegrable x₀ x₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    expLinearWeight0_def, expLinearWeight1_def]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  dsimp only [B, C, Δx]
  have hΔx' : x₁ - x₀ ≠ 0 := hΔx
  field_simp [hα0, hΔx']
  ring

/-- Exactness of `modifiedHelmholtzLocalLeft` on any affine function
`y ↦ f₀ + (f₁ - f₀) * ((y - x₀) / (x₁ - x₀))` when `0 < α` and `x₀ < x₁`. -/
theorem modifiedHelmholtzLocalLeft_affine {α x₀ x₁ : ℝ} (hα : 0 < α) (hx : x₀ < x₁)
    (f₀ f₁ : ℝ) :
    modifiedHelmholtzLocalLeft α x₀ x₁
        (fun y ↦ f₀ + (f₁ - f₀) * ((y - x₀) / (x₁ - x₀))) =
      expLinearWeight1 (α * (x₁ - x₀)) * f₀ +
        expLinearWeight0 (α * (x₁ - x₀)) * f₁ := by
  rw [modifiedHelmholtzLocalLeft_def, ← intervalIntegral.integral_const_mul]
  set Δx := x₁ - x₀
  have hΔx : Δx ≠ 0 := (sub_pos.mpr hx).ne'
  have hα0 : α ≠ 0 := hα.ne'
  set B := (f₁ - f₀) / Δx
  set C := -(f₀ - B * x₀ + B / α)
  have hderiv : ∀ y ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun y ↦ (C - B * y) * Real.exp (-α * (y - x₀)))
        (α * (Real.exp (-α * (y - x₀)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx)))) y :=
    fun y _ ↦ by
      have hlin : HasDerivAt (fun y ↦ C - B * y) (-B) y :=
        ((hasDerivAt_const y C).fun_sub ((hasDerivAt_id y).const_mul B)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun y ↦ Real.exp (-α * (y - x₀)))
          (-α * Real.exp (-α * (y - x₀))) y := by
        have harg : HasDerivAt (fun y ↦ -α * (y - x₀)) (-α) y :=
          (((hasDerivAt_id y).fun_sub (hasDerivAt_const y x₀)).const_mul (-α)).congr_deriv
            (by ring)
        convert harg.exp using 1; ring
      refine (hlin.fun_mul hexp).congr_deriv ?_
      dsimp only [B, C]
      field_simp [hα0, hΔx]
      ring
  have hint : IntervalIntegrable
      (fun y ↦ α * (Real.exp (-α * (y - x₀)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx))))
      MeasureTheory.volume x₀ x₁ := by
    have hcont : Continuous
        (fun y ↦ α * (Real.exp (-α * (y - x₀)) * (f₀ + (f₁ - f₀) * ((y - x₀) / Δx)))) :=
      continuous_const.mul ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add (continuous_const.mul
          ((continuous_id.sub continuous_const).div_const Δx))))
    exact hcont.intervalIntegrable x₀ x₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    expLinearWeight0_def, expLinearWeight1_def]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  dsimp only [B, C, Δx]
  have hΔx' : x₁ - x₀ ≠ 0 := hΔx
  field_simp [hα0, hΔx']
  ring

private lemma abs_sub_affineInterp_le {x₀ x₁ M₂ : ℝ} {f : ℝ → ℝ} (hx : x₀ < x₁)
    (hf : DifferentiableOn ℝ f (Set.Icc x₀ x₁))
    (hdf : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁))
    (hM₂ : ∀ y ∈ Set.Icc x₀ x₁,
      |derivWithin (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁) y| ≤ M₂)
    {y : ℝ} (hy : y ∈ Set.Icc x₀ x₁) :
    |f y - (f x₀ + (f x₁ - f x₀) * ((y - x₀) / (x₁ - x₀)))| ≤
      (M₂ / 2) * ((y - x₀) * (x₁ - y)) := by
  have hΔx : x₁ - x₀ ≠ 0 := (sub_pos.mpr hx).ne'
  rcases hy.1.eq_or_lt with rfl | hy₀
  · simp
  rcases hy.2.eq_or_lt with rfl | hy₁
  · simp [div_self hΔx]
  set L : ℝ → ℝ := fun t ↦ f x₀ + (f x₁ - f x₀) * ((t - x₀) / (x₁ - x₀))
  set df : ℝ → ℝ := derivWithin f (Set.Icc x₀ x₁)
  set ddf : ℝ → ℝ := derivWithin df (Set.Icc x₀ x₁)
  have hquad_pos : 0 < (y - x₀) * (x₁ - y) := mul_pos (sub_pos.mpr hy₀) (sub_pos.mpr hy₁)
  set c : ℝ := (f y - L y) / ((y - x₀) * (x₁ - y))
  set φ : ℝ → ℝ := fun t ↦ f t - L t - c * ((t - x₀) * (x₁ - t))
  set φ' : ℝ → ℝ := fun t ↦ df t - (f x₁ - f x₀) / (x₁ - x₀) - c * (x₀ + x₁ - 2 * t)
  have hφ_cont : ContinuousOn φ (Set.Icc x₀ x₁) := by
    have hL_cont : Continuous L :=
      continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).div_const (x₁ - x₀)))
    have hq_cont : Continuous (fun t ↦ c * ((t - x₀) * (x₁ - t))) :=
      continuous_const.mul
        ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
    exact (hf.continuousOn.sub hL_cont.continuousOn).sub hq_cont.continuousOn
  have hφ_x₀ : φ x₀ = 0 := by simp [φ, L]
  have hφ_x₁ : φ x₁ = 0 := by simp [φ, L, div_self hΔx]
  have hφ_y : φ y = 0 := by
    simp only [φ, c, div_mul_cancel₀ _ hquad_pos.ne', sub_self]
  have hφ_deriv : ∀ t ∈ Set.Ioo x₀ x₁, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hdf_t : HasDerivAt f (df t) t :=
      (hf t (Set.Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hdL_t : HasDerivAt L ((f x₁ - f x₀) / (x₁ - x₀)) t := by
      have h1 : HasDerivAt (fun t ↦ (t - x₀) / (x₁ - x₀)) (1 / (x₁ - x₀)) t :=
        (((hasDerivAt_id t).fun_sub (hasDerivAt_const t x₀)).div_const (x₁ - x₀)).congr_deriv
          (by ring)
      exact ((hasDerivAt_const t (f x₀)).fun_add
        (h1.const_mul (f x₁ - f x₀))).congr_deriv (by ring)
    have hdq_t : HasDerivAt (fun t ↦ c * ((t - x₀) * (x₁ - t)))
        (c * (x₀ + x₁ - 2 * t)) t := by
      have h1 : HasDerivAt (fun t ↦ t - x₀) 1 t :=
        ((hasDerivAt_id t).fun_sub (hasDerivAt_const t x₀)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t ↦ x₁ - t) (-1) t :=
        ((hasDerivAt_const t x₁).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact ((h1.fun_mul h2).const_mul c).congr_deriv (by ring)
    exact (hdf_t.fun_sub hdL_t).fun_sub hdq_t
  obtain ⟨ξ₁, hξ₁, hφ'₁⟩ := exists_hasDerivAt_eq_zero hy₀
    (hφ_cont.mono (Set.Icc_subset_Icc le_rfl hy₁.le)) (hφ_x₀.trans hφ_y.symm)
    fun t ht ↦ hφ_deriv t ⟨ht.1, ht.2.trans hy₁⟩
  obtain ⟨ξ₂, hξ₂, hφ'₂⟩ := exists_hasDerivAt_eq_zero hy₁
    (hφ_cont.mono (Set.Icc_subset_Icc hy₀.le le_rfl)) (hφ_y.trans hφ_x₁.symm)
    fun t ht ↦ hφ_deriv t ⟨hy₀.trans ht.1, ht.2⟩
  have hφ'_cont : ContinuousOn φ' (Set.Icc ξ₁ ξ₂) := by
    have hsub : Set.Icc ξ₁ ξ₂ ⊆ Set.Icc x₀ x₁ :=
      Set.Icc_subset_Icc hξ₁.1.le hξ₂.2.le
    have hlin_cont : Continuous (fun t ↦ c * (x₀ + x₁ - 2 * t)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    exact ((hdf.continuousOn.mono hsub).sub continuousOn_const).sub hlin_cont.continuousOn
  have hφ'_deriv : ∀ t ∈ Set.Ioo ξ₁ ξ₂, HasDerivAt φ' (ddf t + 2 * c) t := fun t ht ↦ by
    have ht_Ioo : t ∈ Set.Ioo x₀ x₁ := ⟨hξ₁.1.trans ht.1, ht.2.trans hξ₂.2⟩
    have hddf_t : HasDerivAt df (ddf t) t :=
      (hdf t (Set.Ioo_subset_Icc_self ht_Ioo)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
    have hdlin_t : HasDerivAt (fun t ↦ c * (x₀ + x₁ - 2 * t)) (-2 * c) t := by
      have h1 : HasDerivAt (fun t ↦ x₀ + x₁ - 2 * t) (-2) t :=
        ((hasDerivAt_const t (x₀ + x₁)).fun_sub
          ((hasDerivAt_id t).const_mul 2)).congr_deriv (by ring)
      exact (h1.const_mul c).congr_deriv (by ring)
    exact ((hddf_t.fun_sub
      (hasDerivAt_const t ((f x₁ - f x₀) / (x₁ - x₀)))).fun_sub hdlin_t).congr_deriv (by ring)
  obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_zero (hξ₁.2.trans hξ₂.1) hφ'_cont
    (hφ'₁.trans hφ'₂.symm) hφ'_deriv
  have hη_mem : η ∈ Set.Icc x₀ x₁ := ⟨(hξ₁.1.trans hη.1).le, (hη.2.trans hξ₂.2).le⟩
  have hc_eq : c = -ddf η / 2 := by linarith
  have hc_abs : |c| ≤ M₂ / 2 := by
    rw [hc_eq, abs_div, abs_neg, abs_two]
    exact div_le_div_of_nonneg_right (hM₂ η hη_mem) zero_le_two
  have hrem_eq : f y - L y = c * ((y - x₀) * (x₁ - y)) := by
    simp only [c, div_mul_cancel₀ _ hquad_pos.ne']
  rw [hrem_eq, abs_mul, abs_of_pos hquad_pos]
  exact mul_le_mul_of_nonneg_right hc_abs hquad_pos.le

private lemma integral_quad_bubble (x₀ x₁ : ℝ) :
    (∫ y in x₀..x₁, (y - x₀) * (x₁ - y)) = (x₁ - x₀) ^ 3 / 6 := by
  have hderiv : ∀ y ∈ Set.uIcc x₀ x₁,
      HasDerivAt (fun y ↦ (x₁ - x₀) * (y - x₀) ^ 2 / 2 - (y - x₀) ^ 3 / 3)
        ((y - x₀) * (x₁ - y)) y := fun y _ ↦ by
    have h1 : HasDerivAt (fun y ↦ y - x₀) 1 y :=
      ((hasDerivAt_id y).fun_sub (hasDerivAt_const y x₀)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y ↦ (x₁ - x₀) * (y - x₀) ^ 2 / 2)
        ((x₁ - x₀) * (y - x₀)) y :=
      (((h1.pow 2).const_mul (x₁ - x₀)).div_const 2).congr_deriv (by ring)
    have h3 : HasDerivAt (fun y ↦ (y - x₀) ^ 3 / 3) ((y - x₀) ^ 2) y :=
      ((h1.pow 3).div_const 3).congr_deriv (by ring)
    exact (h2.fun_sub h3).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun y ↦ (y - x₀) * (x₁ - y)) MeasureTheory.volume x₀ x₁ :=
    ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id)).intervalIntegrable x₀ x₁
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma abs_localKernelIntegral_sub_affineInterp_le {α x₀ x₁ M₂ : ℝ} {f K : ℝ → ℝ}
    (hα : 0 < α) (hx : x₀ < x₁)
    (hK_cont : ContinuousOn K (Set.Icc x₀ x₁))
    (hK_le : ∀ y ∈ Set.Icc x₀ x₁, |K y| ≤ 1)
    (hf : DifferentiableOn ℝ f (Set.Icc x₀ x₁))
    (hdf : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁))
    (hM₂ : ∀ y ∈ Set.Icc x₀ x₁,
      |derivWithin (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁) y| ≤ M₂) :
    |(α * ∫ y in x₀..x₁, K y * f y) -
        (α * ∫ y in x₀..x₁, K y * (f x₀ + (f x₁ - f x₀) * ((y - x₀) / (x₁ - x₀))))| ≤
      (α * M₂ / 12) * (x₁ - x₀) ^ 3 := by
  set L : ℝ → ℝ := fun y ↦ f x₀ + (f x₁ - f x₀) * ((y - x₀) / (x₁ - x₀))
  have hL_cont : Continuous L :=
    continuous_const.add (continuous_const.mul
      ((continuous_id.sub continuous_const).div_const (x₁ - x₀)))
  have hint_f : IntervalIntegrable (fun y ↦ K y * f y) MeasureTheory.volume x₀ x₁ :=
    (hK_cont.mul hf.continuousOn).intervalIntegrable_of_Icc hx.le
  have hint_L : IntervalIntegrable (fun y ↦ K y * L y) MeasureTheory.volume x₀ x₁ :=
    (hK_cont.mul hL_cont.continuousOn).intervalIntegrable_of_Icc hx.le
  have hdiff : (α * ∫ y in x₀..x₁, K y * f y) - (α * ∫ y in x₀..x₁, K y * L y) =
      α * ∫ y in x₀..x₁, K y * (f y - L y) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_f hint_L]
    exact congrArg (α * ·) (intervalIntegral.integral_congr fun y _ ↦ (mul_sub _ _ _).symm)
  rw [hdiff, abs_mul, abs_of_pos hα]
  have hint_bound : IntervalIntegrable (fun y ↦ (M₂ / 2) * ((y - x₀) * (x₁ - y)))
      MeasureTheory.volume x₀ x₁ :=
    (continuous_const.mul ((continuous_id.sub continuous_const).mul
      (continuous_const.sub continuous_id))).intervalIntegrable x₀ x₁
  have hint_le : ‖∫ y in x₀..x₁, K y * (f y - L y)‖ ≤
      ∫ y in x₀..x₁, (M₂ / 2) * ((y - x₀) * (x₁ - y)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hx.le ?_ hint_bound
    exact Filter.Eventually.of_forall fun y hy ↦ by
      have hy_Icc : y ∈ Set.Icc x₀ x₁ := Set.Ioc_subset_Icc_self hy
      rw [Real.norm_eq_abs, abs_mul]
      calc |K y| * |f y - L y|
        _ ≤ 1 * ((M₂ / 2) * ((y - x₀) * (x₁ - y))) :=
            mul_le_mul (hK_le y hy_Icc) (abs_sub_affineInterp_le hx hf hdf hM₂ hy_Icc)
              (abs_nonneg _) zero_le_one
        _ = (M₂ / 2) * ((y - x₀) * (x₁ - y)) := one_mul _
  rw [← Real.norm_eq_abs]
  calc α * ‖∫ y in x₀..x₁, K y * (f y - L y)‖
    _ ≤ α * ∫ y in x₀..x₁, (M₂ / 2) * ((y - x₀) * (x₁ - y)) :=
        mul_le_mul_of_nonneg_left hint_le hα.le
    _ = α * ((M₂ / 2) * ((x₁ - x₀) ^ 3 / 6)) := by
        rw [intervalIntegral.integral_const_mul, integral_quad_bubble]
    _ = (α * M₂ / 12) * (x₁ - x₀) ^ 3 := by ring

/-- Local `O(Δx^3)` truncation error bound for the right exponential-linear product quadrature rule
on `[x₀, x₁]` for any function `f` twice differentiable relative to `Set.Icc x₀ x₁`. -/
theorem abs_modifiedHelmholtzLocalRight_sub_quad_le {α x₀ x₁ M₂ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hx : x₀ < x₁)
    (hf : DifferentiableOn ℝ f (Set.Icc x₀ x₁))
    (hdf : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁))
    (hM₂ : ∀ y ∈ Set.Icc x₀ x₁,
      |derivWithin (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁) y| ≤ M₂) :
    |modifiedHelmholtzLocalRight α x₀ x₁ f -
        (expLinearWeight0 (α * (x₁ - x₀)) * f x₀ +
          expLinearWeight1 (α * (x₁ - x₀)) * f x₁)| ≤
      (α * M₂ / 12) * (x₁ - x₀) ^ 3 := by
  rw [← modifiedHelmholtzLocalRight_affine hα hx (f x₀) (f x₁),
    modifiedHelmholtzLocalRight_def, modifiedHelmholtzLocalRight_def]
  refine abs_localKernelIntegral_sub_affineInterp_le hα hx ?_ ?_ hf hdf hM₂
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  · intro y hy
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hy1 : 0 ≤ x₁ - y := sub_nonneg.mpr hy.2
    nlinarith

/-- Local `O(Δx^3)` truncation error bound for the left exponential-linear product quadrature rule
on `[x₀, x₁]` for any function `f` twice differentiable relative to `Set.Icc x₀ x₁`. -/
theorem abs_modifiedHelmholtzLocalLeft_sub_quad_le {α x₀ x₁ M₂ : ℝ} {f : ℝ → ℝ}
    (hα : 0 < α) (hx : x₀ < x₁)
    (hf : DifferentiableOn ℝ f (Set.Icc x₀ x₁))
    (hdf : DifferentiableOn ℝ (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁))
    (hM₂ : ∀ y ∈ Set.Icc x₀ x₁,
      |derivWithin (derivWithin f (Set.Icc x₀ x₁)) (Set.Icc x₀ x₁) y| ≤ M₂) :
    |modifiedHelmholtzLocalLeft α x₀ x₁ f -
        (expLinearWeight1 (α * (x₁ - x₀)) * f x₀ +
          expLinearWeight0 (α * (x₁ - x₀)) * f x₁)| ≤
      (α * M₂ / 12) * (x₁ - x₀) ^ 3 := by
  rw [← modifiedHelmholtzLocalLeft_affine hα hx (f x₀) (f x₁),
    modifiedHelmholtzLocalLeft_def, modifiedHelmholtzLocalLeft_def]
  refine abs_localKernelIntegral_sub_affineInterp_le hα hx ?_ ?_ hf hdf hM₂
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  · intro y hy
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have hy0 : 0 ≤ y - x₀ := sub_nonneg.mpr hy.1
    nlinarith

end ExpLinearQuadrature

section FastSweepWitnesses

/-- Exact two-panel mesh sweep witness on `[0, 2]` with nodes `![0, 1, 2]`, `α = 1`, and affine
source `y ↦ 2 * y + 1`, evaluating the quadrature weights and nodal values of
`modifiedHelmholtzRight`, `modifiedHelmholtzLeft`, and `modifiedHelmholtzConv` at `0, 1, 2`. -/
theorem modifiedHelmholtz_fastSweep_witness_two_panel :
    expLinearWeight0 1 = 1 - 2 * Real.exp (-1) ∧
      expLinearWeight1 1 = Real.exp (-1) ∧
      modifiedHelmholtzRight 1 0 (fun y ↦ 2 * y + 1) 0 = 0 ∧
      modifiedHelmholtzRight 1 0 (fun y ↦ 2 * y + 1) 1 = 1 + Real.exp (-1) ∧
      modifiedHelmholtzRight 1 0 (fun y ↦ 2 * y + 1) 2 = 3 + Real.exp (-2) ∧
      modifiedHelmholtzLeft 1 2 (fun y ↦ 2 * y + 1) 0 = 3 - 7 * Real.exp (-2) ∧
      modifiedHelmholtzLeft 1 2 (fun y ↦ 2 * y + 1) 1 = 5 - 7 * Real.exp (-1) ∧
      modifiedHelmholtzLeft 1 2 (fun y ↦ 2 * y + 1) 2 = 0 ∧
      modifiedHelmholtzConv 1 0 2 (fun y ↦ 2 * y + 1) 0 = (3 - 7 * Real.exp (-2)) / 2 ∧
      modifiedHelmholtzConv 1 0 2 (fun y ↦ 2 * y + 1) 1 = 3 - 3 * Real.exp (-1) ∧
      modifiedHelmholtzConv 1 0 2 (fun y ↦ 2 * y + 1) 2 = (3 + Real.exp (-2)) / 2 := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let f : ℝ → ℝ := fun y ↦ 2 * y + 1
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [x]
  have hx0 : x 0 = 0 := rfl
  have hx2 : x (Fin.last 2) = 2 := rfl
  have hf_cont : ContinuousOn f (Set.Icc 0 2) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hw0 : expLinearWeight0 1 = 1 - 2 * Real.exp (-1) := by
    rw [expLinearWeight0_def]; ring
  have hw1 : expLinearWeight1 1 = Real.exp (-1) := by
    rw [expLinearWeight1_def]; ring
  have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]; norm_num
  have haff01 : f = fun y ↦ 1 + (3 - 1) * ((y - 0) / (1 - 0)) := by
    ext y; dsimp only [f]; ring
  have haff12 : f = fun y ↦ 3 + (5 - 3) * ((y - 1) / (2 - 1)) := by
    ext y; dsimp only [f]; ring
  have h10 : (1 : ℝ) * (1 - 0) = 1 := by ring
  have h21 : (1 : ℝ) * (2 - 1) = 1 := by ring
  have hm10 : (-1 : ℝ) * (1 - 0) = -1 := by ring
  have hm21 : (-1 : ℝ) * (2 - 1) = -1 := by ring
  have hlocR01 : modifiedHelmholtzLocalRight 1 0 1 f = 1 + Real.exp (-1) := by
    rw [haff01, modifiedHelmholtzLocalRight_affine zero_lt_one zero_lt_one 1 3, h10, hw0, hw1]
    ring
  have hlocR12 : modifiedHelmholtzLocalRight 1 1 2 f = 3 - Real.exp (-1) := by
    rw [haff12, modifiedHelmholtzLocalRight_affine zero_lt_one one_lt_two 3 5, h21, hw0, hw1]
    ring
  have hlocL01 : modifiedHelmholtzLocalLeft 1 0 1 f = 3 - 5 * Real.exp (-1) := by
    rw [haff01, modifiedHelmholtzLocalLeft_affine zero_lt_one zero_lt_one 1 3, h10, hw0, hw1]
    ring
  have hlocL12 : modifiedHelmholtzLocalLeft 1 1 2 f = 5 - 7 * Real.exp (-1) := by
    rw [haff12, modifiedHelmholtzLocalLeft_affine zero_lt_one one_lt_two 3 5, h21, hw0, hw1]
    ring
  have hR0 : modifiedHelmholtzRight 1 0 f 0 = 0 :=
    modifiedHelmholtzRight_grid_zero (α := 1) (f := f) hx0
  have hR1 : modifiedHelmholtzRight 1 0 f 1 = 1 + Real.exp (-1) := by
    have hstep := modifiedHelmholtzRight_grid_succ (α := 1) hf_cont hx_mono hx0 hx2 0
    simp only [x, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, hR0, mul_zero, zero_add] at hstep
    exact hstep.trans hlocR01
  have hR2 : modifiedHelmholtzRight 1 0 f 2 = 3 + Real.exp (-2) := by
    have hstep := modifiedHelmholtzRight_grid_succ (α := 1) hf_cont hx_mono hx0 hx2 1
    have hx_s1 : x (1 : Fin 2).succ = 2 := rfl
    have hx_c1 : x (1 : Fin 2).castSucc = 1 := rfl
    rw [hx_s1, hx_c1, hm21, hR1, hlocR12] at hstep
    linear_combination hstep + hexp2
  have hL2 : modifiedHelmholtzLeft 1 2 f 2 = 0 :=
    modifiedHelmholtzLeft_grid_last (α := 1) (f := f) hx2
  have hL1 : modifiedHelmholtzLeft 1 2 f 1 = 5 - 7 * Real.exp (-1) := by
    have hstep := modifiedHelmholtzLeft_grid_castSucc (α := 1) hf_cont hx_mono hx0 hx2 1
    have hx_s1 : x (1 : Fin 2).succ = 2 := rfl
    have hx_c1 : x (1 : Fin 2).castSucc = 1 := rfl
    rw [hx_s1, hx_c1, hL2, mul_zero, zero_add] at hstep
    exact hstep.trans hlocL12
  have hL0 : modifiedHelmholtzLeft 1 2 f 0 = 3 - 7 * Real.exp (-2) := by
    have hstep := modifiedHelmholtzLeft_grid_castSucc (α := 1) hf_cont hx_mono hx0 hx2 0
    simp only [x, Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hstep
    rw [hm10, hL1, hlocL01] at hstep
    linear_combination hstep - 7 * hexp2
  refine ⟨hw0, hw1, hR0, hR1, hR2, hL0, hL1, hL2, ?_, ?_, ?_⟩
  · rw [modifiedHelmholtzConv_def, hR0, hL0]; ring
  · rw [modifiedHelmholtzConv_def, hR1, hL1]; ring
  · rw [modifiedHelmholtzConv_def, hR2, hL2]; ring

/-- Sharpness at `β = 0`: under totalized division by zero, both quadrature weights evaluate to
zero (`expLinearWeight0 0 = 0` and `expLinearWeight1 0 = 0`). -/
theorem expLinearWeight_sharpness_zero :
    expLinearWeight0 0 = 0 ∧ expLinearWeight1 0 = 0 :=
  ⟨expLinearWeight0_zero, expLinearWeight1_zero⟩

/-- Sharpness at `β = -1 < 0`: `expLinearWeight0 (-1) = -1 < 0` and
`expLinearWeight1 (-1) = 2 - exp 1 < 0`, refuting weight positivity for negative step parameters. -/
theorem expLinearWeight_sharpness_neg :
    expLinearWeight0 (-1) = -1 ∧ expLinearWeight0 (-1) < 0 ∧
      expLinearWeight1 (-1) = 2 - Real.exp 1 ∧ expLinearWeight1 (-1) < 0 := by
  have hw0 : expLinearWeight0 (-1) = -1 := by
    rw [expLinearWeight0_def, neg_neg]
    ring
  have hw1 : expLinearWeight1 (-1) = 2 - Real.exp 1 := by
    rw [expLinearWeight1_def, neg_neg]
    ring
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  exact ⟨hw0, by linarith, hw1, by linarith⟩

end FastSweepWitnesses

end PaperLib.BoundaryElement

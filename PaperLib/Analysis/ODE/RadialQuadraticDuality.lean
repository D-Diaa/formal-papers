/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Quadratic Radial Variable Change and Coulomb–Oscillator Differential Intertwining

This module develops the radial second-order differential operator intertwining induced by the
quadratic coordinate substitution `r = u ^ 2` for functions valued in a general real normed space
`E`, together with the resulting radial Schrödinger duality between isotropic harmonic oscillators
in dimension `D` and Kepler–Coulomb potentials in dual dimension `d = D / 2 + 1`, and explicit
ground-state exponential/Gaussian eigenfunction witnesses.

## Main declarations

* `ODE.radialLaplacianOp`: the radial Bessel–Laplace differential operator
  `R''(u) + ((D - 1) / u) • R'(u) - (L * (L + D - 2) / u ^ 2) • R(u)`.
* `ODE.radialSchrodingerOp`: the radial Schrödinger differential operator
  `radialLaplacianOp D L R u + (κ * (E_val - V u)) • R u`.
* `ODE.coulombDualDimension`, `ODE.coulombDualAngular`: the quadratic-duality dimension and
  angular-momentum parameter maps `d = D / 2 + 1` and `l = L / 2`.
* `ODE.hasDerivAt_comp_sq`, `ODE.deriv_comp_sq`, `ODE.deriv_deriv_comp_sq`: first- and
  second-derivative chain rules for `u ↦ R (u ^ 2)`.
* `ODE.radialLaplacianOp_comp_sq`: exact quadratic intertwining
  `radialLaplacianOp D L (fun t ↦ R (t ^ 2)) u =
    (4 * u ^ 2) • radialLaplacianOp (D / 2 + 1) (L / 2) R (u ^ 2)` for `u ≠ 0`.
* `ODE.radialSchrodingerOp_oscillator_comp_sq`,
  `ODE.radialSchrodingerOp_oscillator_comp_sq_eq_zero_iff`: radial Schrödinger duality between
  the `D`-dimensional isotropic oscillator potential `μ₀ * ω ^ 2 * u ^ 2 / 2` at energy `E_osc`
  and the `(D / 2 + 1)`-dimensional Coulomb potential `-(E_osc / 4) / r` at energy
  `-μ₀ * ω ^ 2 / 8`.
* `ODE.radialSchrodingerOp_exp_coulomb_ground`,
  `ODE.radialSchrodingerOp_gaussian_oscillator_ground`: exact ground-state exponential and
  Gaussian radial eigenfunction witnesses.
-/

public section
noncomputable section

open Filter Topology

namespace ODE

section GeneralNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial Bessel–Laplace differential operator with dimension parameter `D` and angular
parameter `L` acting on a radial profile `R : ℝ → E`:
`R''(u) + ((D - 1) / u) • R'(u) - (L * (L + D - 2) / u ^ 2) • R(u)`. -/
def radialLaplacianOp (D L : ℝ) (R : ℝ → E) (u : ℝ) : E :=
  deriv (deriv R) u + ((D - 1) / u) • deriv R u - (L * (L + D - 2) / u ^ 2) • R u

theorem radialLaplacianOp_def (D L : ℝ) (R : ℝ → E) (u : ℝ) :
    radialLaplacianOp D L R u =
      deriv (deriv R) u + ((D - 1) / u) • deriv R u - (L * (L + D - 2) / u ^ 2) • R u := by
  rw [radialLaplacianOp]

@[simp]
theorem radialLaplacianOp_zero_right (D L u : ℝ) :
    radialLaplacianOp D L (0 : ℝ → E) u = 0 := by
  simp [radialLaplacianOp]

/-- The radial Schrödinger differential operator with dimension parameter `D`, angular parameter
`L`, mass-Planck coupling `κ`, energy parameter `E_val`, and radial potential `V : ℝ → ℝ`:
`radialLaplacianOp D L R u + (κ * (E_val - V u)) • R u`. -/
def radialSchrodingerOp (D L κ E_val : ℝ) (V : ℝ → ℝ) (R : ℝ → E) (u : ℝ) : E :=
  radialLaplacianOp D L R u + (κ * (E_val - V u)) • R u

theorem radialSchrodingerOp_def (D L κ E_val : ℝ) (V : ℝ → ℝ) (R : ℝ → E) (u : ℝ) :
    radialSchrodingerOp D L κ E_val V R u =
      radialLaplacianOp D L R u + (κ * (E_val - V u)) • R u := by
  rw [radialSchrodingerOp]

@[simp]
theorem radialSchrodingerOp_zero_right (D L κ E_val : ℝ) (V : ℝ → ℝ) (u : ℝ) :
    radialSchrodingerOp D L κ E_val V (0 : ℝ → E) u = 0 := by
  simp [radialSchrodingerOp]

/-- Dual spatial dimension parameter `d = D / 2 + 1` associated with an oscillator dimension `D`
under the quadratic radial change of variables `r = u ^ 2`. -/
def coulombDualDimension (D : ℝ) : ℝ := D / 2 + 1

@[simp]
theorem coulombDualDimension_apply (D : ℝ) : coulombDualDimension D = D / 2 + 1 := by
  rw [coulombDualDimension]

theorem coulombDualDimension_sub_one (D : ℝ) : coulombDualDimension D - 1 = D / 2 := by
  rw [coulombDualDimension]; ring

/-- Dual orbital angular parameter `l = L / 2` associated with an oscillator global angular
parameter `L` under the quadratic radial change of variables `r = u ^ 2`. -/
def coulombDualAngular (L : ℝ) : ℝ := L / 2

@[simp]
theorem coulombDualAngular_apply (L : ℝ) : coulombDualAngular L = L / 2 := by
  rw [coulombDualAngular]

theorem coulombDualAngular_centrifugal (D L : ℝ) :
    coulombDualAngular L * (coulombDualAngular L + coulombDualDimension D - 2) =
      L * (L + D - 2) / 4 := by
  rw [coulombDualAngular, coulombDualDimension]; ring

/-- First-derivative chain rule for a radial profile composed with the squaring map `t ↦ t ^ 2`. -/
theorem hasDerivAt_comp_sq {R : ℝ → E} {R' : E} {u : ℝ} (hR : HasDerivAt R R' (u ^ 2)) :
    HasDerivAt (fun t : ℝ ↦ R (t ^ 2)) ((2 * u) • R') u := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u)
  exact HasDerivAt.scomp u hR hsq

/-- Pointwise `deriv` formula for `t ↦ R (t ^ 2)`. -/
theorem deriv_comp_sq {R : ℝ → E} {u : ℝ} (hR : DifferentiableAt ℝ R (u ^ 2)) :
    deriv (fun t : ℝ ↦ R (t ^ 2)) u = (2 * u) • deriv R (u ^ 2) :=
  (hasDerivAt_comp_sq hR.hasDerivAt).deriv

/-- Second-derivative formula for `t ↦ R (t ^ 2)` when `R` is differentiable near `u ^ 2` and
`deriv R` is differentiable at `u ^ 2`. -/
theorem deriv_deriv_comp_sq {R : ℝ → E} {u : ℝ}
    (hR1 : ∀ᶠ r in 𝓝 (u ^ 2), DifferentiableAt ℝ R r)
    (hR2 : DifferentiableAt ℝ (deriv R) (u ^ 2)) :
    deriv (deriv (fun t : ℝ ↦ R (t ^ 2))) u =
      (4 * u ^ 2) • deriv (deriv R) (u ^ 2) + (2 : ℝ) • deriv R (u ^ 2) := by
  have hev : deriv (fun t : ℝ ↦ R (t ^ 2)) =ᶠ[𝓝 u] fun t : ℝ ↦ (2 * t) • deriv R (t ^ 2) := by
    filter_upwards [(continuous_pow 2).continuousAt.eventually hR1] with t ht
    exact deriv_comp_sq ht
  rw [hev.deriv_eq]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hdR : HasDerivAt (fun t : ℝ ↦ deriv R (t ^ 2)) ((2 * u) • deriv (deriv R) (u ^ 2)) u :=
    hasDerivAt_comp_sq hR2.hasDerivAt
  have hprod := hlin.smul hdR
  change deriv ((fun t : ℝ ↦ 2 * t) • fun t : ℝ ↦ deriv R (t ^ 2)) u = _
  rw [hprod.deriv, smul_smul]
  have hcoef : (2 * u) * (2 * u) = 4 * u ^ 2 := by ring
  rw [hcoef]

/-- **Quadratic radial Bessel–Laplace intertwining**: for `u ≠ 0` and twice-differentiable `R` at
`r = u ^ 2`, pulling `R` back along `u ↦ u ^ 2` intertwines `radialLaplacianOp D L` with `4 * u ^ 2`
times `radialLaplacianOp (D / 2 + 1) (L / 2)` evaluated at `u ^ 2`. -/
theorem radialLaplacianOp_comp_sq {R : ℝ → E} {u : ℝ} (hu : u ≠ 0)
    (hR1 : ∀ᶠ r in 𝓝 (u ^ 2), DifferentiableAt ℝ R r)
    (hR2 : DifferentiableAt ℝ (deriv R) (u ^ 2)) (D L : ℝ) :
    radialLaplacianOp D L (fun t : ℝ ↦ R (t ^ 2)) u =
      (4 * u ^ 2) •
        radialLaplacianOp (coulombDualDimension D) (coulombDualAngular L) R (u ^ 2) := by
  have hR_at : DifferentiableAt ℝ R (u ^ 2) := hR1.self_of_nhds
  rw [radialLaplacianOp_def, radialLaplacianOp_def, deriv_deriv_comp_sq hR1 hR2,
    deriv_comp_sq hR_at, coulombDualDimension_sub_one, coulombDualAngular_centrifugal]
  simp only [smul_sub, smul_add, smul_smul]
  have hc1 : (D - 1) / u * (2 * u) = 2 * D - 2 := by field_simp [hu]
  have hc2 : 4 * u ^ 2 * (D / 2 / u ^ 2) = 2 * D := by field_simp [hu]; ring
  have hc3 : 4 * u ^ 2 * (L * (L + D - 2) / 4 / (u ^ 2) ^ 2) = L * (L + D - 2) / u ^ 2 := by
    field_simp [hu]
  rw [hc1, hc2, hc3]
  have hmid : (2 : ℝ) • deriv R (u ^ 2) + (2 * D - 2) • deriv R (u ^ 2) =
      (2 * D) • deriv R (u ^ 2) := by
    rw [← add_smul]
    congr 1
    ring
  rw [add_assoc ((4 * u ^ 2) • deriv (deriv R) (u ^ 2)), hmid]

/-- **Coulomb–oscillator radial Schrödinger operator duality**: under `r = u ^ 2` (`u ≠ 0`), the
`D`-dimensional isotropic harmonic oscillator radial operator with potential
`μ₀ * ω ^ 2 * u ^ 2 / 2` and energy `E_osc` equals `4 * u ^ 2` times the `(D / 2 + 1)`-dimensional
Kepler–Coulomb radial operator with attractive potential `-(E_osc / 4) / r` and energy
`-μ₀ * ω ^ 2 / 8` evaluated at `r = u ^ 2`. -/
theorem radialSchrodingerOp_oscillator_comp_sq {R : ℝ → E} {u : ℝ} (hu : u ≠ 0)
    (hR1 : ∀ᶠ r in 𝓝 (u ^ 2), DifferentiableAt ℝ R r)
    (hR2 : DifferentiableAt ℝ (deriv R) (u ^ 2)) (D L κ E_osc μ₀ ω : ℝ) :
    radialSchrodingerOp D L κ E_osc (fun t : ℝ ↦ μ₀ * ω ^ 2 * t ^ 2 / 2)
        (fun t : ℝ ↦ R (t ^ 2)) u =
      (4 * u ^ 2) • radialSchrodingerOp (coulombDualDimension D) (coulombDualAngular L)
        κ (-μ₀ * ω ^ 2 / 8) (fun r : ℝ ↦ -(E_osc / 4) / r) R (u ^ 2) := by
  rw [radialSchrodingerOp_def, radialSchrodingerOp_def,
    radialLaplacianOp_comp_sq hu hR1 hR2 D L, smul_add, smul_smul]
  congr 1
  congr 1
  field_simp [hu]
  ring

/-- Pointwise equivalence of the `D`-dimensional isotropic oscillator radial eigenfunction equation
and the dual `(D / 2 + 1)`-dimensional Coulomb radial eigenfunction equation for `u ≠ 0`. -/
theorem radialSchrodingerOp_oscillator_comp_sq_eq_zero_iff {R : ℝ → E} {u : ℝ} (hu : u ≠ 0)
    (hR1 : ∀ᶠ r in 𝓝 (u ^ 2), DifferentiableAt ℝ R r)
    (hR2 : DifferentiableAt ℝ (deriv R) (u ^ 2)) (D L κ E_osc μ₀ ω : ℝ) :
    radialSchrodingerOp D L κ E_osc (fun t : ℝ ↦ μ₀ * ω ^ 2 * t ^ 2 / 2)
        (fun t : ℝ ↦ R (t ^ 2)) u = 0 ↔
      radialSchrodingerOp (coulombDualDimension D) (coulombDualAngular L)
        κ (-μ₀ * ω ^ 2 / 8) (fun r : ℝ ↦ -(E_osc / 4) / r) R (u ^ 2) = 0 := by
  rw [radialSchrodingerOp_oscillator_comp_sq hu hR1 hR2, smul_eq_zero]
  have h4 : 4 * u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hu)
  simp [h4]

end GeneralNormedSpace

section GroundStateWitnesses

private lemma hasDerivAt_exp_neg_mul (β r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-β * s)) (-β * Real.exp (-β * r)) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -β * s) (-β) r := by
    simpa using (hasDerivAt_id r).const_mul (-β)
  exact (hlin.exp).congr_deriv (by ring)

private lemma deriv_exp_neg_mul (β : ℝ) :
    deriv (fun r : ℝ ↦ Real.exp (-β * r)) = fun r : ℝ ↦ -β * Real.exp (-β * r) := by
  ext r
  exact (hasDerivAt_exp_neg_mul β r).deriv

private lemma deriv_deriv_exp_neg_mul (β : ℝ) :
    deriv (deriv (fun r : ℝ ↦ Real.exp (-β * r))) =
      fun r : ℝ ↦ β ^ 2 * Real.exp (-β * r) := by
  rw [deriv_exp_neg_mul]
  ext r
  have h := (hasDerivAt_exp_neg_mul β r).const_mul (-β)
  rw [h.deriv]
  ring

/-- **Coulomb ground-state radial eigenfunction witness**: in any dimension `d` at zero angular
momentum (`l = 0`) and nonzero radius `r ≠ 0`, the exponential profile `r ↦ exp (-β * r)` solves
the radial Coulomb equation with `κ * ε = -β ^ 2` and `κ * α = (d - 1) * β`. -/
theorem radialSchrodingerOp_exp_coulomb_ground (d β κ ε α : ℝ) {r : ℝ} (hr : r ≠ 0)
    (hε : κ * ε = -β ^ 2) (hα : κ * α = (d - 1) * β) :
    radialSchrodingerOp d 0 κ ε (fun s : ℝ ↦ -α / s)
      (fun s : ℝ ↦ Real.exp (-β * s)) r = 0 := by
  rw [radialSchrodingerOp_def, radialLaplacianOp_def, deriv_deriv_exp_neg_mul, deriv_exp_neg_mul]
  simp only [smul_eq_mul, zero_mul, zero_div, sub_zero]
  have hpot : κ * (ε - -α / r) = κ * ε + (κ * α) / r := by ring
  rw [hpot, hε, hα]
  field_simp [hr]
  ring

/-- **Isotropic oscillator ground-state radial eigenfunction witness via quadratic duality**: for
`u ≠ 0` and `ħ ≠ 0`, the Gaussian profile `u ↦ exp (-(μ₀ * ω / (2 * ħ)) * u ^ 2)` solves the
`D`-dimensional isotropic harmonic oscillator radial Schrödinger equation (`L = 0`,
`κ = 2 * μ₀ / ħ ^ 2`) at the ground-state energy `E_osc = ħ * ω * (D / 2)`. -/
theorem radialSchrodingerOp_gaussian_oscillator_ground (D μ₀ ω ħ : ℝ) {u : ℝ}
    (hu : u ≠ 0) (hħ : ħ ≠ 0) :
    radialSchrodingerOp D 0 (2 * μ₀ / ħ ^ 2) (ħ * ω * (D / 2))
      (fun t : ℝ ↦ μ₀ * ω ^ 2 * t ^ 2 / 2)
      (fun t : ℝ ↦ Real.exp (-(μ₀ * ω / (2 * ħ)) * t ^ 2)) u = 0 := by
  let β : ℝ := μ₀ * ω / (2 * ħ)
  have hdiff1 : ∀ᶠ r in 𝓝 (u ^ 2), DifferentiableAt ℝ (fun s : ℝ ↦ Real.exp (-β * s)) r :=
    Filter.Eventually.of_forall fun r ↦ (hasDerivAt_exp_neg_mul β r).differentiableAt
  have hdiff2 : DifferentiableAt ℝ (deriv (fun s : ℝ ↦ Real.exp (-β * s))) (u ^ 2) := by
    rw [deriv_exp_neg_mul]
    exact ((hasDerivAt_exp_neg_mul β (u ^ 2)).const_mul (-β)).differentiableAt
  rw [radialSchrodingerOp_oscillator_comp_sq_eq_zero_iff hu hdiff1 hdiff2]
  simp only [coulombDualAngular_apply, zero_div]
  refine radialSchrodingerOp_exp_coulomb_ground (coulombDualDimension D) β
    (2 * μ₀ / ħ ^ 2) (-μ₀ * ω ^ 2 / 8) (ħ * ω * (D / 2) / 4) (pow_ne_zero 2 hu) ?_ ?_
  · dsimp [β]; field_simp [hħ]; ring
  · rw [coulombDualDimension_sub_one]; dsimp [β]; field_simp [hħ]; ring

end GroundStateWitnesses

end ODE

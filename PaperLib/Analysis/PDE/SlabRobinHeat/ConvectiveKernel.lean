/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Convective-Diffusive Heat Operators, Moving Gaussian Kernels, and Convolutions

This module develops reusable analytical infrastructure for three-dimensional and one-dimensional
convective-diffusive heat conduction, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Co-moving 3+1D convective-diffusive heat operator, Galilean invariance, and conformal
   drift removal**: `PaperLib.PDE.comovingHeat3D`, `PaperLib.PDE.comovingHeat3D_comp_galilean`,
   `PaperLib.PDE.conformalTemp`, `PaperLib.PDE.comovingHeat3D_conformalTemp`, and
   `PaperLib.PDE.comovingHeat3D_conformalTemp'`.
2. **1D moving Gaussian heat kernel, Gaussian convolutions, and complex Gaussian-exponential
   definite integrals**: `PaperLib.PDE.movingLineHeatKernel`,
   `PaperLib.PDE.movingLineHeatKernel_eq_heatKernel`,
   `PaperLib.PDE.movingLineHeatKernel_solves_pde`,
   `PaperLib.PDE.movingLineHeatKernel_comovingHeat3D`,
   `PaperLib.PDE.integrable_movingLineHeatKernel_mul_gaussian`,
   `PaperLib.PDE.integral_Ioi_movingLineHeatKernel_mul_gaussian`,
   `PaperLib.PDE.integral_Iic_movingLineHeatKernel_mul_gaussian`,
   `PaperLib.PDE.integral_movingLineHeatKernel_mul_gaussian`, and
   `PaperLib.PDE.integral_complex_gaussian_exp`.

## Main definitions

* `PaperLib.PDE.comovingHeat3D`: 3+1D convective-diffusive operator
  `∂_t T - v ∂_x T - α ΔT`.
* `PaperLib.PDE.conformalTemp`: exponential conformal gauge transformation
  `exp (-v x / (2 α)) * φ`.
* `PaperLib.PDE.movingLineHeatKernel`: 1D moving Gaussian fundamental solution
  `(4 π α t)^(-1/2) * exp (-(x + v t)^2 / (4 α t))`.

## Main results

* `PaperLib.PDE.comovingHeat3D_zero_vel`, `PaperLib.PDE.comovingHeat3D_zero_diff`,
  `PaperLib.PDE.comovingHeat3D_comp_galilean`: zero-velocity/zero-diffusivity specializations and
  exact Galilean frame equivalence.
* `PaperLib.PDE.conformalTemp_zero_vel`, `PaperLib.PDE.comovingHeat3D_conformalTemp`,
  `PaperLib.PDE.comovingHeat3D_conformalTemp'`: exponential gauge elimination of `-v ∂_x`.
* `PaperLib.PDE.movingLineHeatKernel_eq_heatKernel`, `PaperLib.PDE.movingLineHeatKernel_zero_vel`,
  `PaperLib.PDE.movingLineHeatKernel_pos`, `PaperLib.PDE.movingLineHeatKernel_eq_inv_sqrt`,
  `PaperLib.PDE.movingLineHeatKernel_solves_pde`,
  `PaperLib.PDE.movingLineHeatKernel_comovingHeat3D`:
  canonical `TauCeti.heatKernel` bridge, positivity, and 1D/3+1D PDE verification.
* `PaperLib.PDE.integrable_movingLineHeatKernel_mul_gaussian`,
  `PaperLib.PDE.integral_Ioi_movingLineHeatKernel_mul_gaussian`,
  `PaperLib.PDE.integral_Iic_movingLineHeatKernel_mul_gaussian`,
  `PaperLib.PDE.integral_movingLineHeatKernel_mul_gaussian`: whole-line and half-line Gaussian
  convolution identities in terms of `TauCeti.Real.erf`.
* `PaperLib.PDE.integral_complex_gaussian_exp`: complex Gaussian-exponential definite integral on
  `a..b` in terms of `Complex.erf`.

## References

* J. V. Beck, K. D. Cole, A. Haji-Sheikh, and B. Litkouhl, *Heat Conduction Using Green's
  Functions*, Taylor & Francis, 1992, `doi:10.1201/9780429258367`, `ISBN 9780429258367`.
* L. J. Gray, T. Kaplan, J. D. Richardson, and G. H. Paulino, *Green's Functions and Boundary
  Integral Analysis for Exponentially Graded Materials: Heat Conduction*, J. Appl. Mech. **70**
  (2003), no. 4, 543–549, `doi:10.1115/1.1485753`.
* Q. Kong and A. Zettl, *Eigenvalues of Regular Sturm–Liouville Problems*, J. Differential
  Equations **131** (1996), no. 1, 1–19, `doi:10.1006/jdeq.1996.0154`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace PaperLib.PDE

/-! ### Co-Moving 3+1D Heat Operator, Galilean Frame, and Conformal Transformation -/

/-- Three-dimensional convective-diffusive heat operator in a frame moving with velocity `v` along
the first spatial coordinate and thermal diffusivity `α`:
`∂_t T - v ∂_x T - α (∂_x^2 T + ∂_y^2 T + ∂_z^2 T)`. -/
@[expose] def comovingHeat3D (v α : ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) : ℝ :=
  deriv (fun τ ↦ T τ x y z) t - v * deriv (fun ξ ↦ T t ξ y z) x -
    α * (deriv (deriv (fun ξ ↦ T t ξ y z)) x +
         deriv (deriv (fun η ↦ T t x η z)) y +
         deriv (deriv (fun ζ ↦ T t x y ζ)) z)

/-- Defining formula for `PaperLib.PDE.comovingHeat3D`. -/
theorem comovingHeat3D_def (v α : ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    comovingHeat3D v α T t x y z =
      deriv (fun τ ↦ T τ x y z) t - v * deriv (fun ξ ↦ T t ξ y z) x -
        α * (deriv (deriv (fun ξ ↦ T t ξ y z)) x +
             deriv (deriv (fun η ↦ T t x η z)) y +
             deriv (deriv (fun ζ ↦ T t x y ζ)) z) := rfl

/-- At zero drift velocity `v = 0`, `comovingHeat3D` reduces to the static 3+1D heat operator. -/
@[simp, grind =]
theorem comovingHeat3D_zero_vel (α : ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    comovingHeat3D 0 α T t x y z =
      deriv (fun τ ↦ T τ x y z) t -
        α * (deriv (deriv (fun ξ ↦ T t ξ y z)) x +
             deriv (deriv (fun η ↦ T t x η z)) y +
             deriv (deriv (fun ζ ↦ T t x y ζ)) z) := by
  simp [comovingHeat3D_def]

/-- At zero diffusivity `α = 0`, `comovingHeat3D` reduces to the pure transport operator. -/
@[simp, grind =]
theorem comovingHeat3D_zero_diff (v : ℝ) (T : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    comovingHeat3D v 0 T t x y z =
      deriv (fun τ ↦ T τ x y z) t - v * deriv (fun ξ ↦ T t ξ y z) x := by
  simp [comovingHeat3D_def]

/-- **Galilean frame invariance of the 3+1D convective-diffusive operator**: for any `C^2` field
`T(t, x, y, z)`, the Galilean-shifted field `T̃(t, x', y, z) = T(t, x' - v * t, y, z)` satisfies
`comovingHeat3D 0 α T̃ t x' y z = comovingHeat3D v α T t (x' - v * t) y z`. -/
theorem comovingHeat3D_comp_galilean (v α t x' y z : ℝ) {T : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hT : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ T p.1 p.2.1 p.2.2.1 p.2.2.2) (t, x' - v * t, y, z)) :
    comovingHeat3D 0 α (fun τ ξ η ζ ↦ T τ (ξ - v * τ) η ζ) t x' y z =
      comovingHeat3D v α T t (x' - v * t) y z := by
  -- Step 1: Differentiate `(t, x) ↦ T t x y z` along `(1, 0)`, `(0, 1)`, and `(1, -v)`.
  let F : ℝ × ℝ → ℝ := fun p ↦ T p.1 p.2 y z
  have hF : DifferentiableAt ℝ F (t, x' - v * t) := by
    have hφ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2, y, z)) (t, x' - v * t) := by fun_prop
    exact (hT.comp (t, x' - v * t) hφ).differentiableAt (by norm_num)
  have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, x' - v * t)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (x' - v * t))
  have h2 : HasDerivAt (fun ξ : ℝ ↦ (t, ξ)) (0, 1) (x' - v * t) :=
    (hasDerivAt_const (x' - v * t) t).prodMk (hasDerivAt_id (x' - v * t))
  have h12 : HasDerivAt (fun τ : ℝ ↦ (τ, x' - v * τ)) (1, -v) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ x' - v * τ) (-v) t := by
      simpa using (hasDerivAt_const t x').fun_sub ((hasDerivAt_id' t).const_mul v)
    exact (hasDerivAt_id' t).prodMk hsub
  have ht_eq : deriv (fun τ ↦ T τ (x' - v * t) y z) t = fderiv ℝ F (t, x' - v * t) (1, 0) := by
    simpa [F, Function.comp_def] using (hF.hasFDerivAt.comp t h1).hasDerivAt.deriv
  have hx_eq : deriv (fun ξ ↦ T t ξ y z) (x' - v * t) = fderiv ℝ F (t, x' - v * t) (0, 1) := by
    simpa [F, Function.comp_def] using (hF.hasFDerivAt.comp (x' - v * t) h2).hasDerivAt.deriv
  have hcomp_t : deriv (fun τ ↦ T τ (x' - v * τ) y z) t = fderiv ℝ F (t, x' - v * t) (1, -v) := by
    simpa [F, Function.comp_def] using (hF.hasFDerivAt.comp t h12).hasDerivAt.deriv
  -- Step 2: Decompose `(1, -v)` to get `∂_t T̃ = ∂_t T - v ∂_x T`, and shift `∂_x^2`.
  have hvec : (1, -v) = (1, 0) + (-v) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hdt : deriv (fun τ ↦ T τ (x' - v * τ) y z) t =
      deriv (fun τ ↦ T τ (x' - v * t) y z) t - v * deriv (fun ξ ↦ T t ξ y z) (x' - v * t) := by
    rw [hcomp_t, hvec, (fderiv ℝ F (t, x' - v * t)).map_add,
      (fderiv ℝ F (t, x' - v * t)).map_smul, smul_eq_mul, ← ht_eq, ← hx_eq]
    ring
  have hdxx : deriv (deriv (fun ξ ↦ T t (ξ - v * t) y z)) x' =
      deriv (deriv (fun u ↦ T t u y z)) (x' - v * t) := by
    have hfun : (deriv fun u ↦ T t (u - v * t) y z) =
        fun ξ ↦ deriv (fun u ↦ T t u y z) (ξ - v * t) :=
      funext fun ξ ↦ deriv_comp_sub_const (fun u ↦ T t u y z) (v * t) ξ
    rw [hfun, deriv_comp_sub_const]
  rw [comovingHeat3D_zero_vel, comovingHeat3D_def, hdt, hdxx]

/-- Exponential conformal gauge transformation
`T(t, x, y, z) = exp (-v * x / (2 * α)) * φ(t, x, y, z)` used to eliminate the first-order
convective drift `-v ∂_x` in favor of a linear reaction term. -/
@[expose] def conformalTemp (v α : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) : ℝ :=
  Real.exp (-v * x / (2 * α)) * φ t x y z

/-- Defining formula for `PaperLib.PDE.conformalTemp`. -/
theorem conformalTemp_def (v α : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    conformalTemp v α φ t x y z = Real.exp (-v * x / (2 * α)) * φ t x y z := rfl

/-- At zero drift velocity `v = 0`, `conformalTemp` reduces to `φ`. -/
@[simp, grind =]
theorem conformalTemp_zero_vel (α : ℝ) (φ : ℝ → ℝ → ℝ → ℝ → ℝ) (t x y z : ℝ) :
    conformalTemp 0 α φ t x y z = φ t x y z := by
  simp [conformalTemp_def]

private lemma differentiableAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) : DifferentiableAt ℝ (deriv g) x := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'1⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
  have hev : deriv g =ᶠ[𝓝 x] fun y ↦ f' y 1 :=
    eventually_of_mem hu fun y hy ↦ (hf' y hy).hasDerivAt.deriv
  have hdiff : DifferentiableAt ℝ (fun y ↦ f' y 1) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hf'1).differentiableAt
      (by norm_num)
  exact hdiff.congr_of_eventuallyEq hev

private lemma deriv_exp_mul_of_contDiffAt {c x : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    deriv (fun ξ ↦ Real.exp (c * ξ) * g ξ) x =
      c * Real.exp (c * x) * g x + Real.exp (c * x) * deriv g x := by
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (c * ξ)) (c * Real.exp (c * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).exp
  have hg' : HasDerivAt g (deriv g x) x :=
    (hg.differentiableAt (by norm_num)).hasDerivAt
  refine (hexp.fun_mul hg').deriv.trans ?_
  ring

private lemma deriv_deriv_exp_mul_of_contDiffAt {c x : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun ξ ↦ Real.exp (c * ξ) * g ξ)) x =
      c ^ 2 * Real.exp (c * x) * g x + 2 * c * Real.exp (c * x) * deriv g x +
        Real.exp (c * x) * deriv (deriv g) x := by
  have hev_cd : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 2 g ξ :=
    hg.eventually (by norm_num)
  have hev : deriv (fun ξ ↦ Real.exp (c * ξ) * g ξ) =ᶠ[𝓝 x]
      fun ξ ↦ c * Real.exp (c * ξ) * g ξ + Real.exp (c * ξ) * deriv g ξ :=
    hev_cd.mono fun ξ hξ ↦ deriv_exp_mul_of_contDiffAt hξ
  have hg1 : HasDerivAt g (deriv g x) x :=
    (hg.differentiableAt (by norm_num)).hasDerivAt
  have hg2 : HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    (differentiableAt_deriv_of_contDiffAt_two hg).hasDerivAt
  have hexp : HasDerivAt (fun ξ ↦ Real.exp (c * ξ)) (c * Real.exp (c * x)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul c).exp
  have hterm1 : HasDerivAt (fun ξ ↦ c * Real.exp (c * ξ) * g ξ)
      (c * (c * Real.exp (c * x) * g x + Real.exp (c * x) * deriv g x)) x := by
    simpa [mul_assoc] using (hexp.fun_mul hg1).const_mul c
  have hterm2 : HasDerivAt (fun ξ ↦ Real.exp (c * ξ) * deriv g ξ)
      (c * Real.exp (c * x) * deriv g x + Real.exp (c * x) * deriv (deriv g) x) x :=
    hexp.fun_mul hg2
  rw [hev.deriv_eq, (hterm1.fun_add hterm2).deriv]
  ring

/-- **Conformal elimination of convective drift**: for `α ≠ 0` and any `C^2` field `φ`,
substituting `T(t, x, y, z) = exp (-v * x / (2 * α)) * φ(t, x, y, z)` into `comovingHeat3D`
eliminates the `-v ∂_x` term and adds the linear reaction term `-(v ^ 2 / (4 * α ^ 2)) * φ`. -/
theorem comovingHeat3D_conformalTemp (v : ℝ) {α : ℝ} (hα : α ≠ 0)
    {φ : ℝ → ℝ → ℝ → ℝ → ℝ} (t x y z : ℝ)
    (hφ : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2.1 p.2.2.2) (t, x, y, z)) :
    comovingHeat3D v α (conformalTemp v α φ) t x y z =
      Real.exp (-v * x / (2 * α)) *
        (deriv (fun τ ↦ φ τ x y z) t -
          α * (deriv (deriv (fun ξ ↦ φ t ξ y z)) x +
               deriv (deriv (fun η ↦ φ t x η z)) y +
               deriv (deriv (fun ζ ↦ φ t x y ζ)) z -
               (v ^ 2 / (4 * α ^ 2)) * φ t x y z)) := by
  simp_rw [comovingHeat3D_def, conformalTemp_def]
  have hdt : deriv (fun τ ↦ Real.exp (-v * x / (2 * α)) * φ τ x y z) t =
      Real.exp (-v * x / (2 * α)) * deriv (fun τ ↦ φ τ x y z) t :=
    deriv_const_mul_field (Real.exp (-v * x / (2 * α)))
  have hdyy : deriv (deriv (fun η ↦ Real.exp (-v * x / (2 * α)) * φ t x η z)) y =
      Real.exp (-v * x / (2 * α)) * deriv (deriv (fun η ↦ φ t x η z)) y := by
    simp_rw [deriv_const_mul_field']
  have hdzz : deriv (deriv (fun ζ ↦ Real.exp (-v * x / (2 * α)) * φ t x y ζ)) z =
      Real.exp (-v * x / (2 * α)) * deriv (deriv (fun ζ ↦ φ t x y ζ)) z := by
    simp_rw [deriv_const_mul_field']
  have hgx : ContDiffAt ℝ 2 (fun ξ ↦ φ t ξ y z) x := by
    have hline : ContDiffAt ℝ 2 (fun ξ : ℝ ↦ (t, ξ, y, z)) x := by fun_prop
    exact hφ.comp x hline
  have hfunx : (fun ξ ↦ Real.exp (-v * ξ / (2 * α)) * φ t ξ y z) =
      fun ξ ↦ Real.exp ((-v / (2 * α)) * ξ) * φ t ξ y z := by
    ext ξ; ring_nf
  have hdx : deriv (fun ξ ↦ Real.exp (-v * ξ / (2 * α)) * φ t ξ y z) x =
      (-v / (2 * α)) * Real.exp (-v * x / (2 * α)) * φ t x y z +
        Real.exp (-v * x / (2 * α)) * deriv (fun ξ ↦ φ t ξ y z) x := by
    have h := deriv_exp_mul_of_contDiffAt (c := -v / (2 * α)) hgx
    rw [show -v / (2 * α) * x = -v * x / (2 * α) by ring] at h
    rw [hfunx]
    exact h
  have hdxx : deriv (deriv (fun ξ ↦ Real.exp (-v * ξ / (2 * α)) * φ t ξ y z)) x =
      (-v / (2 * α)) ^ 2 * Real.exp (-v * x / (2 * α)) * φ t x y z +
        2 * (-v / (2 * α)) * Real.exp (-v * x / (2 * α)) * deriv (fun ξ ↦ φ t ξ y z) x +
        Real.exp (-v * x / (2 * α)) * deriv (deriv (fun ξ ↦ φ t ξ y z)) x := by
    have h := deriv_deriv_exp_mul_of_contDiffAt (c := -v / (2 * α)) hgx
    rw [show -v / (2 * α) * x = -v * x / (2 * α) by ring] at h
    rw [hfunx]
    exact h
  rw [hdt, hdx, hdxx, hdyy, hdzz]
  field_simp [hα]
  ring

/-- Expanded form of `comovingHeat3D_conformalTemp` with the linear reaction term
`+(v ^ 2 / (4 * α)) * φ` pulled outside `-α * Δφ`. -/
theorem comovingHeat3D_conformalTemp' (v : ℝ) {α : ℝ} (hα : α ≠ 0)
    {φ : ℝ → ℝ → ℝ → ℝ → ℝ} (t x y z : ℝ)
    (hφ : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2.1 p.2.2.2) (t, x, y, z)) :
    comovingHeat3D v α (conformalTemp v α φ) t x y z =
      Real.exp (-v * x / (2 * α)) *
        (deriv (fun τ ↦ φ τ x y z) t -
          α * (deriv (deriv (fun ξ ↦ φ t ξ y z)) x +
               deriv (deriv (fun η ↦ φ t x η z)) y +
               deriv (deriv (fun ζ ↦ φ t x y ζ)) z) +
          (v ^ 2 / (4 * α)) * φ t x y z) := by
  rw [comovingHeat3D_conformalTemp v hα t x y z hφ]
  congr 1
  field_simp [hα]
  ring

/-! ### 1D Moving Gaussian Heat Kernel, Gaussian Convolutions, and Complex Error Integrals -/

/-- One-dimensional moving Gaussian fundamental solution of the convective-diffusive heat equation
with diffusivity `α` and drift velocity `v` along the `+x` direction:
`(4 * π * α * t) ^ (-1 / 2) * exp (-(x + v * t) ^ 2 / (4 * α * t))`. -/
@[expose] def movingLineHeatKernel (α v t x : ℝ) : ℝ :=
  (4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) * Real.exp (-(x + v * t) ^ 2 / (4 * α * t))

/-- Defining formula for `PaperLib.PDE.movingLineHeatKernel`. -/
theorem movingLineHeatKernel_def (α v t x : ℝ) :
    movingLineHeatKernel α v t x =
      (4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) * Real.exp (-(x + v * t) ^ 2 / (4 * α * t)) := rfl

/-- Identification of `PaperLib.PDE.movingLineHeatKernel` with the canonical Euclidean heat kernel
`TauCeti.heatKernel` on `ℝ` evaluated at effective diffusivity-time `α * t` and Galilean-shifted
spatial coordinate `x + v * t`. -/
theorem movingLineHeatKernel_eq_heatKernel (α v t x : ℝ) :
    movingLineHeatKernel α v t x = TauCeti.heatKernel (α * t) (x + v * t) := by
  rw [movingLineHeatKernel_def, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs]
  congr 2 <;> ring

/-- At zero drift velocity `v = 0`, `movingLineHeatKernel` reduces to the static 1D heat kernel. -/
@[simp, grind =]
theorem movingLineHeatKernel_zero_vel (α t x : ℝ) :
    movingLineHeatKernel α 0 t x =
      (4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) * Real.exp (-x ^ 2 / (4 * α * t)) := by
  simp [movingLineHeatKernel_def]

/-- Positivity of `PaperLib.PDE.movingLineHeatKernel` for `0 < α` and `0 < t`. -/
theorem movingLineHeatKernel_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x : ℝ) :
    0 < movingLineHeatKernel α v t x := by
  rw [movingLineHeatKernel_def]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- Rewrites `movingLineHeatKernel` in terms of `(Real.sqrt (4 * Real.pi * α * t))⁻¹` for
`0 < α` and `0 < t`. -/
theorem movingLineHeatKernel_eq_inv_sqrt {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x : ℝ) :
    movingLineHeatKernel α v t x =
      (Real.sqrt (4 * Real.pi * α * t))⁻¹ * Real.exp (-(x + v * t) ^ 2 / (4 * α * t)) := by
  rw [movingLineHeatKernel_def, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]

private lemma hasDerivAt_movingLineHeatKernel_space {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (v x : ℝ) :
    HasDerivAt (fun ξ ↦ movingLineHeatKernel α v t ξ)
      ((-(x + v * t) / (2 * α * t)) * movingLineHeatKernel α v t x) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ -(ξ + v * t) ^ 2 / (4 * α * t))
      (-(x + v * t) / (2 * α * t)) x := by
    have hsq : HasDerivAt (fun ξ : ℝ ↦ (ξ + v * t) ^ 2) (2 * (x + v * t)) x := by
      simpa using ((hasDerivAt_id' x).add_const (v * t)).fun_pow 2
    refine ((hsq.neg).div_const (4 * α * t)).congr_deriv ?_
    field_simp [hα.ne', ht.ne']
    ring
  have h2 : HasDerivAt (fun ξ ↦ movingLineHeatKernel α v t ξ)
      ((4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) *
        ((-(x + v * t) / (2 * α * t)) * Real.exp (-(x + v * t) ^ 2 / (4 * α * t)))) x := by
    simp_rw [movingLineHeatKernel_def]
    exact (h1.exp.const_mul _).congr_deriv (by ring)
  refine h2.congr_deriv ?_
  rw [movingLineHeatKernel_def]
  ring

private lemma deriv_movingLineHeatKernel_space {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x : ℝ) :
    deriv (fun ξ ↦ movingLineHeatKernel α v t ξ) x =
      (-(x + v * t) / (2 * α * t)) * movingLineHeatKernel α v t x :=
  (hasDerivAt_movingLineHeatKernel_space hα ht v x).deriv

private lemma deriv_deriv_movingLineHeatKernel_space {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (v x : ℝ) :
    deriv (deriv (fun ξ ↦ movingLineHeatKernel α v t ξ)) x =
      ((x + v * t) ^ 2 / (4 * α ^ 2 * t ^ 2) - 1 / (2 * α * t)) *
        movingLineHeatKernel α v t x := by
  have hev : deriv (fun ξ ↦ movingLineHeatKernel α v t ξ) =
      fun ξ ↦ (-(ξ + v * t) / (2 * α * t)) * movingLineHeatKernel α v t ξ :=
    funext fun ξ ↦ deriv_movingLineHeatKernel_space hα ht v ξ
  rw [hev]
  have hlin : HasDerivAt (fun ξ : ℝ ↦ -(ξ + v * t) / (2 * α * t)) (-1 / (2 * α * t)) x := by
    have h0 : HasDerivAt (fun ξ : ℝ ↦ -(ξ + v * t)) (-1) x :=
      ((hasDerivAt_id' x).add_const (v * t)).neg
    exact h0.div_const (2 * α * t)
  have hmul := hlin.fun_mul (hasDerivAt_movingLineHeatKernel_space hα ht v x)
  refine hmul.deriv.trans ?_
  field_simp [hα.ne', ht.ne']
  ring

private lemma deriv_movingLineHeatKernel_time {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x : ℝ) :
    deriv (fun τ ↦ movingLineHeatKernel α v τ x) t =
      (-1 / (2 * t) - v * (x + v * t) / (2 * α * t) +
        (x + v * t) ^ 2 / (4 * α * t ^ 2)) * movingLineHeatKernel α v t x := by
  have hbase : HasDerivAt (fun τ : ℝ ↦ 4 * Real.pi * α * τ) (4 * Real.pi * α) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi * α)
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (4 * Real.pi * α * τ) ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * (4 * Real.pi * α * t) ^ (-1 / 2 - 1 : ℝ) * (4 * Real.pi * α)) t :=
    (hbase.rpow_const (Or.inl (by positivity))).congr_deriv (by ring)
  have hrpow_simp : (-1 / 2 : ℝ) * (4 * Real.pi * α * t) ^ (-1 / 2 - 1 : ℝ) * (4 * Real.pi * α) =
      (-1 / (2 * t)) * (4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) := by
    have hsplit : (4 * Real.pi * α * t) ^ (-1 / 2 - 1 : ℝ) =
        (4 * Real.pi * α * t) ^ (-1 / 2 : ℝ) * (4 * Real.pi * α * t) ^ (-1 : ℝ) :=
      Real.rpow_add (by positivity) (-1 / 2) (-1)
    rw [hsplit, Real.rpow_neg_one]
    field_simp [Real.pi_ne_zero, hα.ne', ht.ne']
  have hrpow' := hrpow.congr_deriv hrpow_simp
  have hnum : HasDerivAt (fun τ : ℝ ↦ -(x + v * τ) ^ 2) (-2 * v * (x + v * t)) t := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x + v * τ) v t := by
      simpa using ((hasDerivAt_id' t).const_mul v).const_add x
    refine (h1.fun_pow 2).neg.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun τ : ℝ ↦ 4 * α * τ) (4 * α) t := by
    simpa using (hasDerivAt_id' t).const_mul (4 * α)
  have harg : HasDerivAt (fun τ : ℝ ↦ -(x + v * τ) ^ 2 / (4 * α * τ))
      (-v * (x + v * t) / (2 * α * t) + (x + v * t) ^ 2 / (4 * α * t ^ 2)) t := by
    refine (hnum.fun_div hden (by positivity)).congr_deriv ?_
    field_simp [hα.ne', ht.ne']
    ring
  have hprod := hrpow'.fun_mul harg.exp
  simp_rw [movingLineHeatKernel_def]
  refine hprod.deriv.trans ?_
  field_simp [hα.ne', ht.ne']
  ring

/-- **1D moving heat kernel PDE**: for `0 < α` and `0 < t`, `movingLineHeatKernel α v t x` solves
the 1D convective-diffusive heat equation `∂_t G - v ∂_x G - α ∂_x^2 G = 0`. -/
theorem movingLineHeatKernel_solves_pde {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x : ℝ) :
    deriv (fun τ ↦ movingLineHeatKernel α v τ x) t -
      v * deriv (fun ξ ↦ movingLineHeatKernel α v t ξ) x -
      α * deriv (deriv (fun ξ ↦ movingLineHeatKernel α v t ξ)) x = 0 := by
  rw [deriv_movingLineHeatKernel_time hα ht v x,
    deriv_movingLineHeatKernel_space hα ht v x,
    deriv_deriv_movingLineHeatKernel_space hα ht v x]
  field_simp [hα.ne', ht.ne']
  ring

/-- The 1D moving Gaussian kernel solves the 3+1D co-moving convective-diffusive heat equation
when extended constantly in `(y, z)`. -/
theorem movingLineHeatKernel_comovingHeat3D {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (v x y z : ℝ) :
    comovingHeat3D v α (fun τ ξ _ _ ↦ movingLineHeatKernel α v τ ξ) t x y z = 0 := by
  rw [comovingHeat3D_def]
  simp only [deriv_const', deriv_const, add_zero]
  exact movingLineHeatKernel_solves_pde hα ht v x

private lemma integral_Ioi_exp_neg_mul_sub_sq {c : ℝ} (hc : 0 < c) (m : ℝ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-c ^ 2 * (x - m) ^ 2) =
      (Real.sqrt Real.pi / (2 * c)) * (1 + TauCeti.Real.erf (c * m)) := by
  let F : ℝ → ℝ := fun x ↦ (Real.sqrt Real.pi / (2 * c)) * TauCeti.Real.erf (c * (x - m))
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (Real.exp (-c ^ 2 * (x - m) ^ 2)) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ ↦ c * (u - m)) c x := by
      simpa using ((hasDerivAt_id' x).sub_const m).const_mul c
    have herf : HasDerivAt (fun u : ℝ ↦ TauCeti.Real.erf (c * (u - m)))
        (2 / Real.sqrt Real.pi * Real.exp (-(c * (x - m)) ^ 2) * c) x :=
      (TauCeti.Real.hasDerivAt_erf (c * (x - m))).comp x hlin
    refine (herf.const_mul (Real.sqrt Real.pi / (2 * c))).congr_deriv ?_
    rw [show -(c * (x - m)) ^ 2 = -c ^ 2 * (x - m) ^ 2 by ring]
    field_simp [hpi, hc.ne']
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-c ^ 2 * (x - m) ^ 2)) (Ioi 0) := by
    have h0 := (integrable_exp_neg_mul_sq (b := c ^ 2) (sq_pos_of_pos hc)).comp_sub_right m
    refine (h0.congr (Eventually.of_forall fun x ↦ ?_)).integrableOn
    simp [mul_comm]
  have htop : Tendsto F atTop (𝓝 (Real.sqrt Real.pi / (2 * c))) := by
    have hlim : Tendsto (fun x : ℝ ↦ c * (x - m)) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-m) tendsto_id).const_mul_atTop hc
    simpa [F] using (TauCeti.Real.tendsto_erf_atTop.comp hlim).const_mul
      (Real.sqrt Real.pi / (2 * c))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp only [F]
  rw [show c * (0 - m) = -(c * m) by ring, TauCeti.Real.erf_neg]
  ring

private lemma movingLineHeatKernel_mul_gaussian_eq {α t σ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hσ : 0 < σ) (v x x' : ℝ) :
    movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2)) =
      (Real.sqrt (4 * Real.pi * α * t))⁻¹ *
        Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
        Real.exp (-((2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2)) *
          (x' - σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2)) ^ 2) := by
  rw [movingLineHeatKernel_eq_inv_sqrt hα ht v (x - x'), mul_assoc, ← Real.exp_add,
    mul_assoc (Real.sqrt (4 * Real.pi * α * t))⁻¹, ← Real.exp_add]
  congr 2
  have hden : 2 * α * t + σ ^ 2 ≠ 0 := (by positivity : 0 < 2 * α * t + σ ^ 2).ne'
  field_simp [hα.ne', ht.ne', hσ.ne', hden]
  ring

/-- Integrability on `ℝ` of the Gaussian convolution integrand
`x' ↦ movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2))` for `0 < α`,
`0 < t`, and `0 < σ`. -/
theorem integrable_movingLineHeatKernel_mul_gaussian {α t σ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hσ : 0 < σ) (v x : ℝ) :
    Integrable
      (fun x' : ℝ ↦ movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2))) := by
  have hrew : (fun x' : ℝ ↦
      movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2))) =
      fun x' : ℝ ↦
        (Real.sqrt (4 * Real.pi * α * t))⁻¹ *
          Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
          Real.exp (-((2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2)) *
            (x' - σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2)) ^ 2) :=
    funext fun x' ↦ movingLineHeatKernel_mul_gaussian_eq hα ht hσ v x x'
  rw [hrew]
  have hb : 0 < (2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2) := by positivity
  have h0 := (integrable_exp_neg_mul_sq hb).comp_sub_right
    (σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2))
  refine (h0.const_mul ((Real.sqrt (4 * Real.pi * α * t))⁻¹ *
    Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))))).congr
    (Eventually.of_forall fun x' ↦ ?_)
  dsimp only [Function.comp_def]

/-- **Right half-line Gaussian convolution of `movingLineHeatKernel`**: for `0 < α`, `0 < t`,
and `0 < σ`, integrating `movingLineHeatKernel α v t (x - x') * exp (-x' ^ 2 / (2 * σ ^ 2))`
over `x' ∈ (0, ∞)` produces the error-function factor `1 + erf (...)`. -/
theorem integral_Ioi_movingLineHeatKernel_mul_gaussian {α t σ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hσ : 0 < σ) (v x : ℝ) :
    ∫ x' in Ioi (0 : ℝ),
        movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2)) =
      (σ / (2 * Real.sqrt (2 * α * t + σ ^ 2))) *
        Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
        (1 + TauCeti.Real.erf
          (σ * (x + v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2))))) := by
  -- Step 1: Complete the square in `x'` and apply the half-line shifted Gaussian integral.
  have hrew : (fun x' : ℝ ↦
      movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2))) =
      fun x' : ℝ ↦
        (Real.sqrt (4 * Real.pi * α * t))⁻¹ *
          Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
          Real.exp (-((2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2)) *
            (x' - σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2)) ^ 2) :=
    funext fun x' ↦ movingLineHeatKernel_mul_gaussian_eq hα ht hσ v x x'
  rw [hrew, integral_const_mul]
  set c : ℝ := Real.sqrt ((2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2))
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = (2 * α * t + σ ^ 2) / (4 * α * t * σ ^ 2) :=
    Real.sq_sqrt (by positivity)
  simp_rw [← hc_sq]
  rw [integral_Ioi_exp_neg_mul_sub_sq hc (σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2))]
  -- Step 2: Simplify the square-root prefactor and error-function argument.
  have hc_eq : c = Real.sqrt (2 * α * t + σ ^ 2) / (2 * Real.sqrt (α * t) * σ) := by
    rw [show c = Real.sqrt ((2 * α * t + σ ^ 2) / ((2 * Real.sqrt (α * t) * σ) ^ 2)) by
      dsimp only [c]; congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hat_ne : Real.sqrt (α * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_ne : Real.sqrt (2 * α * t + σ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpref : (Real.sqrt (4 * Real.pi * α * t))⁻¹ * (Real.sqrt Real.pi / (2 * c)) =
      σ / (2 * Real.sqrt (2 * α * t + σ ^ 2)) := by
    have h4 : Real.sqrt (4 * Real.pi * α * t) =
        2 * Real.sqrt Real.pi * Real.sqrt (α * t) := by
      rw [show 4 * Real.pi * α * t = 2 ^ 2 * (Real.pi * (α * t)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul Real.pi_pos.le]
      ring
    rw [h4, hc_eq]
    field_simp [hpi_ne, hat_ne, hs_ne, hσ.ne']
  have harg : c * (σ ^ 2 * (x + v * t) / (2 * α * t + σ ^ 2)) =
      σ * (x + v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2))) := by
    have hprod_sqrt : Real.sqrt (α * t * (2 * α * t + σ ^ 2)) =
        Real.sqrt (α * t) * Real.sqrt (2 * α * t + σ ^ 2) :=
      Real.sqrt_mul (by positivity) _
    rw [hc_eq, hprod_sqrt]
    field_simp [hat_ne, hs_ne, hσ.ne']
    rw [Real.sq_sqrt (by positivity)]
  rw [harg]
  linear_combination Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
    (1 + TauCeti.Real.erf (σ * (x + v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2))))) *
    hpref

/-- **Left half-line Gaussian convolution of `movingLineHeatKernel`**: for `0 < α`, `0 < t`,
and `0 < σ`, integrating `movingLineHeatKernel α v t (x - x') * exp (-x' ^ 2 / (2 * σ ^ 2))`
over `x' ∈ (-∞, 0]` produces the complementary error-function factor `1 - erf (...)`. -/
theorem integral_Iic_movingLineHeatKernel_mul_gaussian {α t σ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hσ : 0 < σ) (v x : ℝ) :
    ∫ x' in Iic (0 : ℝ),
        movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2)) =
      (σ / (2 * Real.sqrt (2 * α * t + σ ^ 2))) *
        Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) *
        (1 - TauCeti.Real.erf
          (σ * (x + v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2))))) := by
  let f : ℝ → ℝ := fun x' ↦
    movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2))
  have hneg_Ioi : (Homeomorph.neg ℝ) ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
    ext y; simp
  have hmap : ∫ x' in Iic (0 : ℝ), f x' = ∫ y in Ioi (0 : ℝ), f (-y) := by
    have h1 : ∫ x' in Iic (0 : ℝ), f x' = ∫ y in Ici (0 : ℝ), f (-y) := by
      conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ), ← Homeomorph.coe_neg]
      rw [(Homeomorph.neg ℝ).measurableEmbedding.setIntegral_map f (Iic 0), hneg_Ioi]
      rfl
    rw [h1, integral_Ici_eq_integral_Ioi]
  have hf_neg : (fun y : ℝ ↦ f (-y)) =
      fun y : ℝ ↦ movingLineHeatKernel α (-v) t (-x - y) * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := by
    ext y
    dsimp only [f]
    rw [movingLineHeatKernel_def, movingLineHeatKernel_def]
    ring_nf
  rw [hmap, hf_neg, integral_Ioi_movingLineHeatKernel_mul_gaussian hα ht hσ (-v) (-x)]
  have harg : σ * (-x + -v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2))) =
      -(σ * (x + v * t) / (2 * Real.sqrt (α * t * (2 * α * t + σ ^ 2)))) := by
    ring
  rw [show (-x + -v * t) ^ 2 = (x + v * t) ^ 2 by ring, harg, TauCeti.Real.erf_neg]
  ring

/-- **Whole-line Gaussian convolution of `movingLineHeatKernel`**: for `0 < α`, `0 < t`, and
`0 < σ`, integrating `movingLineHeatKernel α v t (x - x') * exp (-x' ^ 2 / (2 * σ ^ 2))` over `ℝ`
yields `(σ / √(2 * α * t + σ ^ 2)) * exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2)))`. -/
theorem integral_movingLineHeatKernel_mul_gaussian {α t σ : ℝ}
    (hα : 0 < α) (ht : 0 < t) (hσ : 0 < σ) (v x : ℝ) :
    ∫ x' : ℝ,
        movingLineHeatKernel α v t (x - x') * Real.exp (-x' ^ 2 / (2 * σ ^ 2)) =
      (σ / Real.sqrt (2 * α * t + σ ^ 2)) *
        Real.exp (-(x + v * t) ^ 2 / (2 * (2 * α * t + σ ^ 2))) := by
  have hint := integrable_movingLineHeatKernel_mul_gaussian hα ht hσ v x
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint
  rw [compl_Iic] at hsplit
  rw [← hsplit, integral_Iic_movingLineHeatKernel_mul_gaussian hα ht hσ v x,
    integral_Ioi_movingLineHeatKernel_mul_gaussian hα ht hσ v x]
  ring

/-- **Complex Gaussian-exponential definite integral**: for `0 < σ`, real `a, b, zc`, and `μ : ℂ`,
the interval integral of `exp (-((u - zc) ^ 2 / (2 * σ ^ 2)) + μ * u)` on `a..b` evaluates in
closed form in terms of `Complex.erf`. -/
theorem integral_complex_gaussian_exp {σ : ℝ} (hσ : 0 < σ) (a b zc : ℝ) (μ : ℂ) :
    ∫ u in a..b, Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ)) =
      (Complex.ofReal (Real.sqrt (Real.pi / 2) * σ)) *
        Complex.exp (μ * zc + μ ^ 2 * (σ : ℂ) ^ 2 / 2) *
        (Complex.erf (((b - zc : ℂ) / σ - μ * σ) / Real.sqrt 2) -
          Complex.erf (((a - zc : ℂ) / σ - μ * σ) / Real.sqrt 2)) := by
  -- Step 1: Set up the `Complex.erf` antiderivative `F(u) = C * erf(w(u))`.
  let w : ℝ → ℂ := fun u ↦ (((u : ℂ) - zc) / σ - μ * σ) / Real.sqrt 2
  let C : ℂ := (Complex.ofReal (Real.sqrt (Real.pi / 2) * σ)) *
    Complex.exp (μ * zc + μ ^ 2 * (σ : ℂ) ^ 2 / 2)
  let F : ℝ → ℂ := fun u ↦ C * Complex.erf (w u)
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hs2_c : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hspi_c : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  -- Step 2: Differentiate `F` on `uIcc a b` and match the completed-square integrand.
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt F (Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ))) u := by
    intro u _
    have hw : HasDerivAt w (1 / ((σ : ℂ) * Real.sqrt 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) - zc) / σ - μ * σ) (1 / (σ : ℂ)) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).sub_const (zc : ℂ)).div_const
          (σ : ℂ) |>.sub_const (μ * σ)
      refine (h1.div_const (Real.sqrt 2 : ℂ)).congr_deriv ?_
      ring
    have herf : HasDerivAt (fun t : ℝ ↦ Complex.erf (w t))
        ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-w u ^ 2) *
          (1 / ((σ : ℂ) * Real.sqrt 2))) u := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
        (Complex.hasDerivAt_erf (w u)).scomp u hw
    refine (herf.const_mul C).congr_deriv ?_
    have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsqrt_pi2 : Complex.ofReal (Real.sqrt (Real.pi / 2) * σ) =
        (Real.sqrt Real.pi : ℂ) / Real.sqrt 2 * σ := by
      rw [Real.sqrt_div Real.pi_pos.le]
      push_cast
      rfl
    have hpref : C * ((2 / Real.sqrt Real.pi : ℂ) * (1 / ((σ : ℂ) * Real.sqrt 2))) =
        Complex.exp (μ * zc + μ ^ 2 * (σ : ℂ) ^ 2 / 2) := by
      dsimp only [C]
      rw [hsqrt_pi2]
      field_simp [hσ_c, hs2_c, hspi_c]
      exact hs2_sq.symm
    have hexp_eq : Complex.exp (μ * zc + μ ^ 2 * (σ : ℂ) ^ 2 / 2) * Complex.exp (-w u ^ 2) =
        Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [w]
      field_simp [hσ_c, hs2_c]
      rw [hs2_sq]
      ring
    calc C * ((2 / Real.sqrt Real.pi : ℂ) * Complex.exp (-w u ^ 2) *
            (1 / ((σ : ℂ) * Real.sqrt 2)))
        = (C * ((2 / Real.sqrt Real.pi : ℂ) * (1 / ((σ : ℂ) * Real.sqrt 2)))) *
            Complex.exp (-w u ^ 2) := by ring
      _ = Complex.exp (μ * zc + μ ^ 2 * (σ : ℂ) ^ 2 / 2) * Complex.exp (-w u ^ 2) := by
            rw [hpref]
      _ = Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ)) := hexp_eq
  -- Step 3: Apply the Fundamental Theorem of Calculus for interval integrals.
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ)))
      volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦
      Complex.exp (-((u - zc : ℂ) ^ 2 / (2 * (σ : ℂ) ^ 2)) + μ * (u : ℂ))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F, C, w]
  ring

end PaperLib.PDE

end

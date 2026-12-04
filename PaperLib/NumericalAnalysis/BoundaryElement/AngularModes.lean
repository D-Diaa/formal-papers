/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Multipole
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Angular Fourier Modes of Two-Dimensional Helmholtz Solutions

Reusable infrastructure for polar coordinates, Wirtinger operators, and angular Fourier–Bessel
decompositions of smooth two-dimensional Helmholtz solutions ($\Delta u + k^2 u = 0$) on
`EuclideanSpace ℝ (Fin 2)`, proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.BoundaryElement.polarVec`, `PaperLib.BoundaryElement.contDiff_polarVec`,
  `PaperLib.BoundaryElement.polarPhasor_polarVec`, `PaperLib.BoundaryElement.exists_polarVec`:
  polar parametrization $(r\cos\theta, r\sin\theta)$, smoothness, phasor evaluation, and
  surjectivity.
* `PaperLib.BoundaryElement.circleFourierMode`,
  `PaperLib.BoundaryElement.circleFourierMode_const_mul`,
  `PaperLib.BoundaryElement.circleFourierMode_at_zero`,
  `PaperLib.BoundaryElement.wirtingerPlus`, `PaperLib.BoundaryElement.wirtingerMinus`,
  `PaperLib.BoundaryElement.helmholtzModeCoeff`: angular Fourier modes, Wirtinger operators
  $\partial_0 \pm \mathrm{i}\partial_1$, and modal coefficients.
* `PaperLib.BoundaryElement.deriv_circleFourierMode_sub_mul_div`,
  `PaperLib.BoundaryElement.deriv_circleFourierMode_add_mul_div`: Wirtinger raising and lowering
  recurrences on punctured intervals.
* `PaperLib.BoundaryElement.circleFourierMode_zero_eq_besselJ`,
  `PaperLib.BoundaryElement.circleFourierMode_eq_besselJ`,
  `PaperLib.BoundaryElement.circleFourierMode_besselODE`,
  `PaperLib.BoundaryElement.hasSum_circleFourierMode_of_contDiffOn`: Lyapunov energy uniqueness at
  order zero, full integer-order Bessel characterization, Bessel ODE, and convergent expansion on
  open disks.
* `PaperLib.BoundaryElement.helmholtzModeCoeff_planeWave`,
  `PaperLib.BoundaryElement.hasSum_circleFourierMode_planeWave`: modal coefficients and
  Jacobi–Anger expansion for planar Helmholtz plane waves $x \mapsto e^{\mathrm{i} k x_0}$.

## References

* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*, 3rd ed.,
  Applied Mathematical Sciences 93, Springer, New York, 2012.
  DOI: `10.1007/978-1-4614-4942-3`.
* O. Steinbach, *Numerical Approximation Methods for Elliptic Boundary Value Problems*,
  Springer, New York, 2007. DOI: `10.1007/978-0-387-68805-3`.
* A. Klöckner, A. Barnett, L. Greengard, and M. O'Neil, *Quadrature by expansion: A new method for
  the evaluation of layer potentials*, J. Comput. Phys. **252** (2013), 332–349.
  DOI: `10.1016/j.jcp.2013.06.027`.
-/

public section

open Filter MeasureTheory Set
open Real (besselJ)
open Elasticity (polarPhasor)
open scoped ContDiff Interval Real RealInnerProductSpace Topology

namespace PaperLib.BoundaryElement

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Section 1: Polar Vectors, Wirtinger Operators, and Angular Fourier Modes -/

section PolarAndModes

/-- Polar coordinate point `polarVec r θ = (r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def polarVec (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- Definitional unfolding of `PaperLib.BoundaryElement.polarVec`. -/
lemma polarVec_def (r θ : ℝ) : polarVec r θ = !₂[r * Real.cos θ, r * Real.sin θ] := rfl

/-- Zeroth coordinate `(polarVec r θ) 0 = r * cos θ`. -/
@[simp, grind =] lemma polarVec_zero_apply (r θ : ℝ) : polarVec r θ 0 = r * Real.cos θ := rfl

/-- First coordinate `(polarVec r θ) 1 = r * sin θ`. -/
@[simp, grind =] lemma polarVec_one_apply (r θ : ℝ) : polarVec r θ 1 = r * Real.sin θ := rfl

private lemma euclideanFin2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

/-- At radius `0`, `polarVec 0 θ = 0`. -/
@[simp, grind =] lemma polarVec_zero_radius (θ : ℝ) : polarVec 0 θ = 0 :=
  euclideanFin2_ext (by simp) (by simp)

private lemma polarVec_eq_smul (r θ : ℝ) :
    polarVec r θ = (r * Real.cos θ) • e0 + (r * Real.sin θ) • e1 :=
  euclideanFin2_ext (by simp) (by simp)

/-- Euclidean norm `‖polarVec r θ‖ = |r|` for every `r, θ : ℝ`. -/
@[simp, grind =] lemma norm_polarVec (r θ : ℝ) : ‖polarVec r θ‖ = |r| := by
  have hsq : ‖polarVec r θ‖ ^ 2 = |r| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, polarVec_zero_apply, polarVec_one_apply,
      sq_abs]; nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (polarVec r θ), abs_nonneg r]

/-- Euclidean norm `‖polarVec r θ‖ = r` for `0 ≤ r`. -/
lemma norm_polarVec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarVec r θ‖ = r := by
  rw [norm_polarVec, abs_of_nonneg hr]

/-- `2π`-periodicity of `polarVec r θ` in the angle `θ`. -/
lemma polarVec_add_two_pi (r θ : ℝ) : polarVec r (θ + 2 * π) = polarVec r θ :=
  euclideanFin2_ext (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])

/-- For `0 < r`, `Elasticity.polarPhasor (polarVec r θ) = Complex.exp (Complex.I * θ)`. -/
theorem polarPhasor_polarVec {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    Elasticity.polarPhasor (polarVec r θ) = Complex.exp (Complex.I * (θ : ℂ)) := by
  have hne : polarVec r θ ≠ 0 := fun h0 ↦ by
    have := norm_polarVec_of_nonneg hr.le θ; rw [h0, norm_zero] at this; linarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Elasticity.polarPhasor_of_ne_zero hne, norm_polarVec_of_nonneg hr.le, polarVec_zero_apply,
    polarVec_one_apply, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; push_cast; field_simp [hrC]

/-- Every point `x : EuclideanSpace ℝ (Fin 2)` has a polar representation `polarVec ‖x‖ θ = x`. -/
lemma exists_polarVec (x : EuclideanSpace ℝ (Fin 2)) : ∃ θ : ℝ, polarVec ‖x‖ θ = x := by
  by_cases hx : x = 0
  · exact ⟨0, by subst hx; simp⟩
  · let z : ℂ := ⟨x 0, x 1⟩
    have hnz : ‖z‖ = ‖x‖ := by
      have hsq : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        ring
      nlinarith [norm_nonneg z, norm_nonneg x]
    have hz0 : z ≠ 0 := fun h0 ↦ hx (norm_eq_zero.mp (by rw [← hnz, h0, norm_zero]))
    have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    refine ⟨z.arg, euclideanFin2_ext ?_ ?_⟩
    · simp only [polarVec_zero_apply, Complex.cos_arg hz0, hnz]; field_simp [hxn]; rfl
    · simp only [polarVec_one_apply, Complex.sin_arg, hnz]; field_simp [hxn]; rfl

/-- Smoothness (`ContDiff ℝ n`) of the planar polar map `(r, θ) ↦ polarVec r θ`. -/
theorem contDiff_polarVec {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) = fun p : ℝ × ℝ ↦
      (p.1 * Real.cos p.2) • e0 + (p.1 * Real.sin p.2) • e1 from
    funext fun p ↦ polarVec_eq_smul p.1 p.2]
  exact ((contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).smul contDiff_const).add
    ((contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd)).smul contDiff_const)

/-- `m`-th angular Fourier mode `(1 / (2π)) ∫_0^{2π} f(r cos θ, r sin θ) e^{i m θ} dθ`. -/
@[expose] noncomputable def circleFourierMode (m : ℤ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (r : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * π), f (polarVec r θ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `PaperLib.BoundaryElement.circleFourierMode`. -/
lemma circleFourierMode_def (m : ℤ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ) :
    circleFourierMode m f r = (1 / (2 * π) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * π),
        f (polarVec r θ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := rfl

/-- Every angular Fourier mode of the zero function vanishes. -/
@[simp, grind =] lemma circleFourierMode_zero (m : ℤ) (r : ℝ) :
    circleFourierMode m (0 : EuclideanSpace ℝ (Fin 2) → ℂ) r = 0 := by simp [circleFourierMode_def]

/-- Scalar homogeneity of `circleFourierMode`. -/
lemma circleFourierMode_const_mul (m : ℤ) (c : ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (r : ℝ) :
    circleFourierMode m (fun x ↦ c * f x) r = c * circleFourierMode m f r := by
  simp only [circleFourierMode_def, mul_assoc, intervalIntegral.integral_const_mul]; ring

/-- At `r = 0`, `circleFourierMode m f 0` equals `f 0` if `m = 0` and `0` otherwise. -/
@[simp, grind =] lemma circleFourierMode_at_zero (m : ℤ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    circleFourierMode m f 0 = if m = 0 then f 0 else 0 := by
  rw [circleFourierMode_def]; simp_rw [polarVec_zero_radius, intervalIntegral.integral_const_mul]
  split_ifs with hm
  · subst hm; have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    simp [intervalIntegral.integral_const]; field_simp [hpi]
  · have hmC : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hd : ∀ θ ∈ [[0, 2 * π]], HasDerivAt (fun φ : ℝ ↦ (Complex.I * (m : ℂ))⁻¹ *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ :=
      fun θ _ ↦ (((hasDerivAt_id' θ).ofReal_comp.const_mul (Complex.I * (m : ℂ))).cexp.const_mul
        (Complex.I * (m : ℂ))⁻¹).congr_deriv
          (by simp only [Complex.ofReal_one, mul_one]; field_simp [hmC])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * (2 * (π : ℂ))) = 1 := by
      rw [show Complex.I * (m : ℂ) * (2 * (π : ℂ)) = (m : ℂ) * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
      hexp, sub_self, mul_zero, mul_zero]

/-- Wirtinger operator `W₊ f(x) = ∂₀ f(x) + i ∂₁ f(x)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def wirtingerPlus (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) + Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `PaperLib.BoundaryElement.wirtingerPlus`. -/
lemma wirtingerPlus_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    wirtingerPlus f x = fderiv ℝ f x (EuclideanSpace.single 0 1) +
      Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1) := rfl

/-- Wirtinger operator `W₋ f(x) = ∂₀ f(x) - i ∂₁ f(x)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def wirtingerMinus (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single 0 1) - Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `PaperLib.BoundaryElement.wirtingerMinus`. -/
lemma wirtingerMinus_def (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    wirtingerMinus f x = fderiv ℝ f x (EuclideanSpace.single 0 1) -
      Complex.I * fderiv ℝ f x (EuclideanSpace.single 1 1) := rfl

/-- Modal coefficient `c_m(f)` in `circleFourierMode m f r = c_m(f) J_m(k r)`. -/
@[expose] noncomputable def helmholtzModeCoeff (k : ℝ) (m : ℤ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) : ℂ :=
  if 0 ≤ m then ((k : ℂ) ^ m)⁻¹ * (wirtingerPlus^[m.toNat] f) 0
  else ((-(k : ℂ)) ^ (-m))⁻¹ * (wirtingerMinus^[(-m).toNat] f) 0

/-- Definitional unfolding of `PaperLib.BoundaryElement.helmholtzModeCoeff`. -/
lemma helmholtzModeCoeff_def (k : ℝ) (m : ℤ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    helmholtzModeCoeff k m f = if 0 ≤ m then ((k : ℂ) ^ m)⁻¹ * (wirtingerPlus^[m.toNat] f) 0
      else ((-(k : ℂ)) ^ (-m))⁻¹ * (wirtingerMinus^[(-m).toNat] f) 0 := rfl

/-- At order `m = 0`, `helmholtzModeCoeff k 0 f = f 0`. -/
@[simp, grind =] lemma helmholtzModeCoeff_zero (k : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) :
    helmholtzModeCoeff k 0 f = f 0 := by simp [helmholtzModeCoeff_def]

end PolarAndModes

/-! ### Section 2: Angular Fourier Modes of Smooth Helmholtz Solutions -/

section HelmholtzModes

private noncomputable def coordPartial (j : Fin 2) (f : R2 → ℂ) (x : R2) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

private noncomputable def polarDerivR (f : R2 → ℂ) (r θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) * coordPartial 0 f (polarVec r θ) +
    (Real.sin θ : ℂ) * coordPartial 1 f (polarVec r θ)

private noncomputable def polarDerivRR (f : R2 → ℂ) (r θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) ^ 2 * coordPartial 0 (coordPartial 0 f) (polarVec r θ) +
    2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * coordPartial 0 (coordPartial 1 f) (polarVec r θ) +
    (Real.sin θ : ℂ) ^ 2 * coordPartial 1 (coordPartial 1 f) (polarVec r θ)

private lemma fderiv_apply_eq_coordPartial (f : R2 → ℂ) (x v : R2) :
    fderiv ℝ f x v = (v 0 : ℂ) * coordPartial 0 f x + (v 1 : ℂ) * coordPartial 1 f x := by
  have hv : v = v 0 • e0 + v 1 • e1 := euclideanFin2_ext (by simp) (by simp)
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, coordPartial, coordPartial]

private lemma hasDerivAt_comp_polarVec_radius {f : R2 → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarVec r θ)) :
    HasDerivAt (fun ρ ↦ f (polarVec ρ θ)) (polarDerivR f r θ) r := by
  let L : ℝ →L[ℝ] R2 :=
    (Real.cos θ) • ContinuousLinearMap.toSpanSingleton ℝ e0 +
      (Real.sin θ) • ContinuousLinearMap.toSpanSingleton ℝ e1
  have hfun : (fun ρ ↦ polarVec ρ θ) = ⇑L := funext fun ρ ↦ by
    rw [polarVec_eq_smul]
    exact euclideanFin2_ext (by simp [L, mul_comm]) (by simp [L, mul_comm])
  have hpol : HasDerivAt (fun ρ ↦ polarVec ρ θ) (polarVec 1 θ) r := by
    rw [hfun]
    exact L.hasFDerivAt.hasDerivAt.congr_deriv (euclideanFin2_ext (by simp [L]) (by simp [L]))
  have h := hf.hasFDerivAt.comp_hasDerivAt r hpol
  rw [fderiv_apply_eq_coordPartial] at h; exact h.congr_deriv (by simp [polarDerivR])

private lemma hasDerivAt_comp_polarVec_angle {f : R2 → ℂ} {r θ : ℝ}
    (hf : DifferentiableAt ℝ f (polarVec r θ)) :
    HasDerivAt (fun φ ↦ f (polarVec r φ))
      (-(r : ℂ) * (Real.sin θ : ℂ) * coordPartial 0 f (polarVec r θ) +
        (r : ℂ) * (Real.cos θ : ℂ) * coordPartial 1 f (polarVec r θ)) θ := by
  have hpol : HasDerivAt (fun φ ↦ polarVec r φ) !₂[-r * Real.sin θ, r * Real.cos θ] θ := by
    let T0 := ContinuousLinearMap.toSpanSingleton ℝ e0
    let T1 := ContinuousLinearMap.toSpanSingleton ℝ e1
    have hd0 := T0.hasFDerivAt.comp_hasDerivAt θ ((Real.hasDerivAt_cos θ).const_mul r)
    have hd1 := T1.hasFDerivAt.comp_hasDerivAt θ ((Real.hasDerivAt_sin θ).const_mul r)
    exact ((hd0.add hd1).congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by
      rw [polarVec_eq_smul]; ext i; fin_cases i <;> simp [T0, T1])).congr_deriv
      (euclideanFin2_ext (by simp [T0, T1]) (by simp [T0, T1]))
  have h := hf.hasFDerivAt.comp_hasDerivAt θ hpol
  rw [fderiv_apply_eq_coordPartial] at h; exact h.congr_deriv (by simp)

private lemma contDiffOn_coordPartial {n : WithTop ℕ∞} {f : R2 → ℂ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (n + 1) f U) (j : Fin 2) : ContDiffOn ℝ n (coordPartial j f) U := by
  let eval : (R2 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)
  change ContDiffOn ℝ n (eval ∘ fderiv ℝ f) U
  exact eval.contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU le_rfl)

private lemma coordPartial_comm {f : R2 → ℂ} {x : R2} (hf : ContDiffAt ℝ 2 f x) :
    coordPartial 0 (coordPartial 1 f) x = coordPartial 1 (coordPartial 0 f) x := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval (k : Fin 2) : fderiv ℝ (coordPartial k f) x =
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)).comp
        (fderiv ℝ (fderiv ℝ f) x) := by
    let eval : (R2 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single k 1)
    change fderiv ℝ (eval ∘ fderiv ℝ f) x = eval.comp (fderiv ℝ (fderiv ℝ f) x)
    exact (eval.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
  rw [coordPartial, coordPartial, heval 1, heval 0]
  simpa using (hf.isSymmSndFDerivAt (by simp)).eq e0 e1

private lemma laplacian_eq_coordPartial {f : R2 → ℂ} {x : R2} (hf : ContDiffAt ℝ 2 f x) :
    Laplacian.laplacian f x =
      coordPartial 0 (coordPartial 0 f) x + coordPartial 1 (coordPartial 1 f) x := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval (j : Fin 2) : fderiv ℝ (coordPartial j f) x (EuclideanSpace.single j 1) =
      (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x _ = _
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]; simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, coordPartial, heval]

private lemma mapsTo_polarVec_ball {R : ℝ} :
    MapsTo (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) (Ioo (-R) R ×ˢ Icc 0 (2 * π)) (Metric.ball 0 R) :=
  fun _ hp ↦ by rw [Metric.mem_ball, dist_zero_right, norm_polarVec]; exact abs_lt.mpr hp.1

private lemma hasDerivAt_intervalIntegral_two_pi {g g' : ℝ × ℝ → ℂ} {R r : ℝ}
    (hr : r ∈ Ioo (-R) R) (hg : ContinuousOn g (Ioo (-R) R ×ˢ Icc 0 (2 * π)))
    (hg' : ContinuousOn g' (Ioo (-R) R ×ˢ Icc 0 (2 * π)))
    (hd : ∀ ρ ∈ Ioo (-R) R, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      HasDerivAt (fun t ↦ g (t, θ)) (g' (ρ, θ)) ρ) :
    HasDerivAt (fun ρ ↦ ∫ θ in (0 : ℝ)..(2 * π), g (ρ, θ))
      (∫ θ in (0 : ℝ)..(2 * π), g' (r, θ)) r := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo r hr
  have hcb : Metric.closedBall r (δ / 2) ⊆ Ioo (-R) R :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall r (δ / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
      (hg'.mono (Set.prod_mono hcb Subset.rfl))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun ρ θ ↦ g (ρ, θ)) (F' := fun ρ θ ↦ g' (ρ, θ)) (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds r (half_pos hδ)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hr] with ρ hρ
    exact ((hg.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
      ⟨hρ, hθ⟩).aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self)
  · exact (hg.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
      ⟨hr, (uIcc_of_le Real.two_pi_pos.le) ▸ hθ⟩).intervalIntegrable
  · exact ((hg'.comp (continuous_const.prodMk continuous_id).continuousOn fun θ hθ ↦
      ⟨hr, hθ⟩).aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le Real.two_pi_pos.le]; exact Ioc_subset_Icc_self)
  · exact ae_of_all _ fun θ hθ ρ hρ ↦ by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ; exact hC (ρ, θ) ⟨hρ, Ioc_subset_Icc_self hθ⟩
  · exact ae_of_all _ fun θ hθ ρ hρ ↦ by
      rw [uIoc_of_le Real.two_pi_pos.le] at hθ; exact hd ρ (hcb hρ) θ (Ioc_subset_Icc_self hθ)

private lemma integral_deriv_mul_cexp (m : ℤ) {g g' : ℝ → ℂ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (hc : Continuous g') (hper : g (2 * π) = g 0) :
    ∫ θ in (0 : ℝ)..(2 * π), g' θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      -(Complex.I * (m : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * π), g θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
  have he_d : ∀ θ, HasDerivAt e ((Complex.I * (m : ℂ)) * e θ) θ := fun θ ↦ by
    simpa [e, mul_comm] using (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_id' θ)).const_mul (Complex.I * (m : ℂ))).congr_deriv (by simp)).cexp
  have he_per : e (2 * π) = e 0 := by
    dsimp [e]
    rw [show Complex.I * (m : ℂ) * ((2 * π : ℝ) : ℂ) = (m : ℂ) * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I m]
    simp
  have hg_c : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
  have hI1 : IntervalIntegrable (fun θ ↦ g' θ * e θ) volume 0 (2 * π) :=
    (hc.mul (by fun_prop)).intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun θ ↦ g θ * ((Complex.I * (m : ℂ)) * e θ)) volume 0 (2 * π) :=
    (hg_c.mul (by fun_prop)).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ _ ↦ (hg θ).fun_mul (he_d θ)) (hI1.add hI2)
  rw [hper, he_per, sub_self, intervalIntegral.integral_add hI1 hI2] at hFTC
  have hfac : ∫ θ in (0 : ℝ)..(2 * π), g θ * ((Complex.I * (m : ℂ)) * e θ) =
      (Complex.I * (m : ℂ)) * ∫ θ in (0 : ℝ)..(2 * π), g θ * e θ := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
  linear_combination hFTC - hfac

private lemma continuousOn_polarDerivR {R : ℝ} {f : R2 → ℂ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 R)) :
    ContinuousOn (Function.uncurry (polarDerivR f)) (Ioo (-R) R ×ˢ Icc 0 (2 * π)) := by
  have hc (j : Fin 2) : ContinuousOn (coordPartial j f) (Metric.ball 0 R) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).continuous.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl)
  exact ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn.mul
      ((hc 0).comp (contDiff_polarVec (n := 0)).continuous.continuousOn mapsTo_polarVec_ball)).add
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
      ((hc 1).comp (contDiff_polarVec (n := 0)).continuous.continuousOn mapsTo_polarVec_ball))

private lemma hasDerivAt_circleFourierMode {R r : ℝ} (m : ℤ) {f : R2 → ℂ}
    (hf : ContDiffOn ℝ 1 f (Metric.ball 0 R)) (hr : r ∈ Ioo (-R) R) :
    HasDerivAt (circleFourierMode m f)
      ((1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
        polarDerivR f r θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) r := by
  have he : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ)))
      (Ioo (-R) R ×ˢ Icc 0 (2 * π)) := by fun_prop
  have hg : ContinuousOn (fun p : ℝ × ℝ ↦ f (polarVec p.1 p.2) *
      Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ))) (Ioo (-R) R ×ˢ Icc 0 (2 * π)) :=
    (hf.continuousOn.comp (contDiff_polarVec (n := 0)).continuous.continuousOn
      mapsTo_polarVec_ball).mul he
  have hd : ∀ ρ ∈ Ioo (-R) R, ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      HasDerivAt (fun t ↦ f (polarVec t θ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        (polarDerivR f ρ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) ρ := fun ρ hρ θ hθ ↦
    (hasDerivAt_comp_polarVec_radius ((hf.differentiableOn one_ne_zero _
      (mapsTo_polarVec_ball (Set.mk_mem_prod hρ hθ))).differentiableAt
      (Metric.isOpen_ball.mem_nhds
        (mapsTo_polarVec_ball (Set.mk_mem_prod hρ hθ))))).mul_const _
  exact (hasDerivAt_intervalIntegral_two_pi hr hg ((continuousOn_polarDerivR hf).mul he)
    hd).const_mul (1 / (2 * π) : ℂ)

private lemma deriv_circleFourierMode_signed {R r : ℝ} (m ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    {f : R2 → ℂ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 R)) (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) :
    deriv (circleFourierMode m f) r + (ε : ℂ) * ((m : ℂ) / (r : ℂ)) * circleFourierMode m f r =
      circleFourierMode (m - ε)
        (fun x ↦ coordPartial 0 f x + (ε : ℂ) * Complex.I * coordPartial 1 f x) r := by
  have hr_mem : ∀ θ : ℝ, polarVec r θ ∈ Metric.ball 0 R := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_polarVec]; exact abs_lt.mpr hr
  have hpol : Continuous (fun θ : ℝ ↦ polarVec r θ) :=
    (contDiff_polarVec (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)
  have hfd : Continuous (fun θ ↦ fderiv ℝ f (polarVec r θ)) :=
    (hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp_continuous hpol hr_mem
  have := (ContinuousLinearMap.apply ℝ ℂ e0).continuous.comp hfd
  have := (ContinuousLinearMap.apply ℝ ℂ e1).continuous.comp hfd
  let gθ : ℝ → ℂ := fun θ ↦ -(Real.sin θ : ℂ) * coordPartial 0 f (polarVec r θ) +
    (Real.cos θ : ℂ) * coordPartial 1 f (polarVec r θ)
  have hgθ_c : Continuous gθ := by dsimp [gθ, coordPartial]; fun_prop
  have hIBP := integral_deriv_mul_cexp m (g := fun θ ↦ f (polarVec r θ))
    (g' := fun θ ↦ (r : ℂ) * gθ θ)
    (fun θ ↦ (hasDerivAt_comp_polarVec_angle ((hf.differentiableOn one_ne_zero _
      (hr_mem θ)).differentiableAt (Metric.isOpen_ball.mem_nhds (hr_mem θ)))).congr_deriv
      (by dsimp [gθ]; ring))
    (continuous_const.mul hgθ_c) (by rw [← zero_add (2 * π), polarVec_add_two_pi])
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
  have hIθ : ∫ θ in (0 : ℝ)..(2 * π), gθ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      -((Complex.I * (m : ℂ)) / (r : ℂ)) * ∫ θ in (0 : ℝ)..(2 * π),
        f (polarVec r θ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    have hfac : ∫ θ in (0 : ℝ)..(2 * π), ((r : ℂ) * gθ θ) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
        (r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), gθ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext θ; ring
    rw [hfac] at hIBP
    calc _ = (r : ℂ)⁻¹ * ((r : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            gθ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by field_simp [hrC]
      _ = _ := by rw [hIBP]; ring
  have hIr : IntervalIntegrable (fun θ : ℝ ↦
      polarDerivR f r θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * π) := by
    dsimp [polarDerivR, coordPartial]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hIt : IntervalIntegrable (fun θ : ℝ ↦
      gθ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) volume 0 (2 * π) :=
    (hgθ_c.mul (by fun_prop)).intervalIntegrable _ _
  have h2' : (ε : ℂ) * ((m : ℂ) / (r : ℂ)) * ((1 / (2 * π) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * π), f (polarVec r θ) * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) =
      (1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), ((ε : ℂ) * Complex.I) *
        (gθ θ * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) := by
    rw [intervalIntegral.integral_const_mul, hIθ]; ring_nf; simp only [Complex.I_sq]; ring
  rw [(hasDerivAt_circleFourierMode m hf hr).deriv, circleFourierMode_def, h2', ← mul_add,
    ← intervalIntegral.integral_add hIr (hIt.const_mul _), circleFourierMode_def]
  congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have he : (Real.cos θ : ℂ) - (ε : ℂ) * Complex.I * (Real.sin θ : ℂ) =
      Complex.exp (-(ε : ℂ) * Complex.I * (θ : ℂ)) := by
    rw [show -(ε : ℂ) * Complex.I * (θ : ℂ) = (((-(ε : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hε with rfl | rfl <;> simp <;> ring
  have he_sub : Complex.exp (Complex.I * ((m - ε : ℤ) : ℂ) * (θ : ℂ)) =
      Complex.exp (-(ε : ℂ) * Complex.I * (θ : ℂ)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he_sub, ← he]; dsimp [polarDerivR, gθ]
  rcases hε with rfl | rfl
  · simp; ring_nf; simp [Complex.I_sq]
  · simp; ring_nf; simp [Complex.I_sq]

/-- **Wirtinger raising recurrence**:
`d/dr circleFourierMode m f r - (m / r) circleFourierMode m f r`
`= circleFourierMode (m + 1) (W₋ f) r` on `(-R, R) \ {0}`. -/
theorem deriv_circleFourierMode_sub_mul_div {R r : ℝ} (m : ℤ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 R))
    (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) :
    deriv (circleFourierMode m f) r - ((m : ℂ) / (r : ℂ)) * circleFourierMode m f r =
      circleFourierMode (m + 1) (wirtingerMinus f) r := by
  have heq : (fun x ↦ coordPartial 0 f x + ((-1 : ℤ) : ℂ) * Complex.I * coordPartial 1 f x) =
      wirtingerMinus f := by ext x; simp [wirtingerMinus_def, coordPartial, sub_eq_add_neg]
  have h := deriv_circleFourierMode_signed m (-1) (Or.inr rfl) hf hr hr0
  rw [heq, sub_neg_eq_add] at h; simpa [sub_eq_add_neg] using h

/-- **Wirtinger lowering recurrence**:
`d/dr circleFourierMode m f r + (m / r) circleFourierMode m f r`
`= circleFourierMode (m - 1) (W₊ f) r` on `(-R, R) \ {0}`. -/
theorem deriv_circleFourierMode_add_mul_div {R r : ℝ} (m : ℤ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ 1 f (Metric.ball 0 R))
    (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) :
    deriv (circleFourierMode m f) r + ((m : ℂ) / (r : ℂ)) * circleFourierMode m f r =
      circleFourierMode (m - 1) (wirtingerPlus f) r := by
  have heq : (fun x ↦ coordPartial 0 f x + ((1 : ℤ) : ℂ) * Complex.I * coordPartial 1 f x) =
      wirtingerPlus f := by ext x; simp [wirtingerPlus_def, coordPartial]
  have h := deriv_circleFourierMode_signed m 1 (Or.inl rfl) hf hr hr0
  rw [heq] at h; simpa using h

private lemma hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {r : ℝ} (hz : HasDerivAt z z' r) :
    HasDerivAt (fun t ↦ ‖z t‖ ^ 2) (2 * (star (z r) * z').re) r := by
  have hre : HasDerivAt (fun t ↦ (z t).re) z'.re r :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hz).congr_deriv (by simp)
  have him : HasDerivAt (fun t ↦ (z t).im) z'.im r :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r hz).congr_deriv (by simp)
  rw [show (fun t ↦ ‖z t‖ ^ 2) = fun t ↦ (z t).re ^ 2 + (z t).im ^ 2 from
    funext fun t ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
  convert (hre.fun_pow 2).fun_add (him.fun_pow 2) using 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma scaled_besselJ_deriv_and_ode (m : ℤ) (k : ℝ) :
    let y : ℝ → ℂ := fun ρ ↦ (besselJ m (k * ρ) : ℂ)
    (∀ ρ : ℝ, HasDerivAt y ((k : ℂ) * ((deriv (besselJ m) (k * ρ) : ℝ) : ℂ)) ρ) ∧
    (∀ ρ : ℝ, HasDerivAt (deriv y)
      ((k : ℂ) ^ 2 * ((deriv (deriv (besselJ m)) (k * ρ) : ℝ) : ℂ)) ρ) ∧
    (∀ ρ : ℝ, (ρ ^ 2 : ℂ) * deriv (deriv y) ρ + (ρ : ℂ) * deriv y ρ +
      ((k : ℂ) ^ 2 * (ρ ^ 2 : ℂ) - (m : ℂ) ^ 2) * y ρ = 0) := by
  intro y
  have hd1 : ∀ ρ : ℝ, HasDerivAt y ((k : ℂ) * ((deriv (besselJ m) (k * ρ) : ℝ) : ℂ)) ρ :=
    fun ρ ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ
      (((Real.contDiff_besselJ_int m).contDiffAt (x := k * ρ)).differentiableAt
        (by norm_num) |>.hasDerivAt.comp ρ ((hasDerivAt_id' ρ).const_mul k))).congr_deriv
      (by simp [mul_comm])
  have hd2 : ∀ ρ : ℝ, HasDerivAt (deriv y)
      ((k : ℂ) ^ 2 * ((deriv (deriv (besselJ m)) (k * ρ) : ℝ) : ℂ)) ρ := fun ρ ↦ by
    have hcd1 : ContDiffAt ℝ 1 (deriv (besselJ m)) (k * ρ) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (k * ρ)
        (((Real.contDiff_besselJ_int m).contDiffAt (x := k * ρ)).fderiv_right (m := 1)
          (by norm_num))
    have h1 : HasDerivAt (fun t ↦ deriv (besselJ m) (k * t)) (k * deriv (deriv (besselJ m)) (k * ρ))
        ρ := ((hcd1.differentiableAt one_ne_zero).hasDerivAt.comp ρ
      ((hasDerivAt_id' ρ).const_mul k)).congr_deriv (by simp [mul_comm])
    exact (((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ρ h1).const_mul (k : ℂ)).congr_deriv
      (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul]; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (hd1 t).deriv)
  refine ⟨hd1, hd2, fun ρ ↦ ?_⟩
  rw [(hd2 ρ).deriv, (hd1 ρ).deriv]
  have h0dC := congrArg Complex.ofReal (Real.sq_mul_deriv_deriv_besselJ_int_add m (k * ρ))
  push_cast at h0dC ⊢; dsimp [y]; linear_combination h0dC

private lemma circleFourierMode_zero_deriv_ode {k R : ℝ} {f : R2 → ℂ}
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hhelm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0) :
    let A₀ := circleFourierMode 0 f
    let F₁ : ℝ → ℂ := fun ρ ↦ (1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), polarDerivR f ρ θ
    (∀ ρ ∈ Ioo (-R) R, HasDerivAt A₀ (F₁ ρ) ρ) ∧
    (∀ ρ ∈ Ioo (-R) R, HasDerivAt (deriv A₀)
      ((1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), polarDerivRR f ρ θ) ρ) ∧
    (∀ ρ ∈ Ioo (-R) R, (ρ ^ 2 : ℂ) * deriv (deriv A₀) ρ + (ρ : ℂ) * deriv A₀ ρ +
      (k : ℂ) ^ 2 * (ρ ^ 2 : ℂ) * A₀ ρ = 0) := by
  intro A₀ F₁
  have hcd0 := contDiffOn_coordPartial Metric.isOpen_ball (n := 1) hf 0
  have hcd1 := contDiffOn_coordPartial Metric.isOpen_ball (n := 1) hf 1
  have hd1 (ρ : ℝ) (hρ : ρ ∈ Ioo (-R) R) : HasDerivAt A₀ (F₁ ρ) ρ := by
    simpa [A₀, F₁] using hasDerivAt_circleFourierMode 0 (hf.of_le (by norm_num)) hρ
  have hpp_cont (i j : Fin 2) :
      ContinuousOn (coordPartial i (coordPartial j f)) (Metric.ball 0 R) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).continuous.comp_continuousOn
      ((contDiffOn_coordPartial Metric.isOpen_ball (n := 1) hf j).continuousOn_fderiv_of_isOpen
        Metric.isOpen_ball le_rfl)
  have hd2 (ρ : ℝ) (hρ : ρ ∈ Ioo (-R) R) : HasDerivAt (deriv A₀)
      ((1 / (2 * π) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π), polarDerivRR f ρ θ) ρ := by
    let S := Ioo (-R) R ×ˢ Icc (0 : ℝ) (2 * π)
    have hpol_c : ContinuousOn (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) S :=
      (contDiff_polarVec (n := 0)).continuous.continuousOn
    have hcθ : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.cos p.2 : ℂ)) S := by fun_prop
    have hsθ : ContinuousOn (fun p : ℝ × ℝ ↦ (Real.sin p.2 : ℂ)) S := by fun_prop
    have hG' : ContinuousOn (Function.uncurry (polarDerivRR f)) S :=
      ((hcθ.pow 2).mul ((hpp_cont 0 0).comp hpol_c mapsTo_polarVec_ball)).add
        ((((continuousOn_const.mul hcθ).mul hsθ).mul
          ((hpp_cont 0 1).comp hpol_c mapsTo_polarVec_ball))) |>.add
        ((hsθ.pow 2).mul ((hpp_cont 1 1).comp hpol_c mapsTo_polarVec_ball))
    have hF1 := (hasDerivAt_intervalIntegral_two_pi hρ (continuousOn_polarDerivR (hf.of_le
      (by norm_num))) hG' fun t ht θ hθ ↦ by
      have hm := mapsTo_polarVec_ball (Set.mk_mem_prod ht hθ)
      have hnh := Metric.isOpen_ball.mem_nhds hm
      refine (((hasDerivAt_comp_polarVec_radius ((hcd0.differentiableOn one_ne_zero _
          hm).differentiableAt hnh)).const_mul (Real.cos θ : ℂ)).fun_add
        ((hasDerivAt_comp_polarVec_radius ((hcd1.differentiableOn one_ne_zero _
          hm).differentiableAt hnh)).const_mul (Real.sin θ : ℂ))).congr_deriv ?_
      simp only [Function.uncurry, polarDerivR, polarDerivRR]
      rw [← coordPartial_comm (hf.contDiffAt hnh)]; ring).const_mul (1 / (2 * π) : ℂ)
    exact hF1.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht using (hd1 t ht).deriv)
  refine ⟨hd1, hd2, fun ρ hρ ↦ ?_⟩
  have hm_mem (θ : ℝ) : polarVec ρ θ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_polarVec]; exact abs_lt.mpr hρ
  let gθ : ℝ → ℂ := fun θ ↦ -(ρ : ℂ) * (Real.sin θ : ℂ) * coordPartial 0 f (polarVec ρ θ) +
    (ρ : ℂ) * (Real.cos θ : ℂ) * coordPartial 1 f (polarVec ρ θ)
  let gθ' : ℝ → ℂ := fun θ ↦ -(ρ : ℂ) * polarDerivR f ρ θ + (ρ ^ 2 : ℂ) *
    ((Real.sin θ : ℂ) ^ 2 * coordPartial 0 (coordPartial 0 f) (polarVec ρ θ) -
      2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) * coordPartial 0 (coordPartial 1 f) (polarVec ρ θ) +
      (Real.cos θ : ℂ) ^ 2 * coordPartial 1 (coordPartial 1 f) (polarVec ρ θ))
  have hpol : Continuous (fun θ : ℝ ↦ polarVec ρ θ) :=
    (contDiff_polarVec (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)
  have := hcd0.continuousOn.comp_continuous hpol hm_mem
  have := hcd1.continuousOn.comp_continuous hpol hm_mem
  have hpp_c (i j : Fin 2) := (hpp_cont i j).comp_continuous hpol hm_mem
  have := hpp_c 0 0; have := hpp_c 0 1; have := hpp_c 1 1
  have hgθ'_c : Continuous gθ' := by dsimp [gθ', polarDerivR]; fun_prop
  have hrr_c : Continuous (fun θ ↦ polarDerivRR f ρ θ) := by dsimp [polarDerivRR]; fun_prop
  have hr_c : Continuous (fun θ ↦ polarDerivR f ρ θ) := by dsimp [polarDerivR]; fun_prop
  have hIθ : ∫ θ in (0 : ℝ)..(2 * π), gθ' θ = 0 := by
    simpa using integral_deriv_mul_cexp 0 (g := gθ) (g' := gθ') (fun θ ↦ by
      have hnh := Metric.isOpen_ball.mem_nhds (hm_mem θ)
      have hcosC : HasDerivAt (fun φ : ℝ ↦ (Real.cos φ : ℂ)) (-(Real.sin θ : ℂ)) θ :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)).congr_deriv
          (by simp)
      have hsinC : HasDerivAt (fun φ : ℝ ↦ (Real.sin φ : ℂ)) (Real.cos θ : ℂ) θ :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)).congr_deriv
          (by simp)
      refine ((hsinC.const_mul (-(ρ : ℂ))).fun_mul (hasDerivAt_comp_polarVec_angle
        ((hcd0.differentiableOn one_ne_zero _ (hm_mem θ)).differentiableAt hnh))).fun_add
        ((hcosC.const_mul (ρ : ℂ)).fun_mul (hasDerivAt_comp_polarVec_angle
        ((hcd1.differentiableOn one_ne_zero _ (hm_mem θ)).differentiableAt hnh)))
          |>.congr_deriv ?_
      rw [← coordPartial_comm (hf.contDiffAt hnh)]; dsimp [polarDerivR, gθ']; ring) hgθ'_c (by
        dsimp [gθ]; rw [← zero_add (2 * π), polarVec_add_two_pi, zero_add]
        simp [Real.sin_two_pi, Real.cos_two_pi])
  have hInt : ∫ θ in (0 : ℝ)..(2 * π),
      ((ρ ^ 2 : ℂ) * polarDerivRR f ρ θ + (ρ : ℂ) * polarDerivR f ρ θ + gθ' θ) =
      ∫ θ in (0 : ℝ)..(2 * π), -((k : ℂ) ^ 2 * (ρ ^ 2 : ℂ)) * f (polarVec ρ θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hlap := laplacian_eq_coordPartial (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hm_mem θ)))
    have hh := hhelm (polarVec ρ θ) (hm_mem θ); dsimp only [polarDerivRR, polarDerivR, gθ']
    linear_combination (ρ ^ 2 : ℂ) * (coordPartial 0 (coordPartial 0 f) (polarVec ρ θ) +
      coordPartial 1 (coordPartial 1 f) (polarVec ρ θ)) * hcs - (ρ ^ 2 : ℂ) * hlap +
      (ρ ^ 2 : ℂ) * hh
  rw [intervalIntegral.integral_add (((hrr_c.intervalIntegrable _ _).const_mul _).add
      ((hr_c.intervalIntegrable _ _).const_mul _)) (hgθ'_c.intervalIntegrable _ _),
    intervalIntegral.integral_add ((hrr_c.intervalIntegrable _ _).const_mul _)
      ((hr_c.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hIθ, add_zero] at hInt
  rw [(hd1 ρ hρ).deriv, (hd2 ρ hρ).deriv]; dsimp only [A₀, F₁, circleFourierMode]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  linear_combination (1 / (2 * π) : ℂ) * hInt

/-- **Zero-order modal Helmholtz uniqueness** (Lyapunov energy proof). -/
theorem circleFourierMode_zero_eq_besselJ {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ 2 f (Metric.ball 0 R))
    (hhelm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    {r : ℝ} (hr : r ∈ Ico 0 R) :
    circleFourierMode 0 f r = f 0 * (Real.besselJ (0 : ℤ) (k * r) : ℂ) := by
  let A₀ := circleFourierMode 0 f
  obtain ⟨hA_d1, hA_d2, hA_ode⟩ := circleFourierMode_zero_deriv_ode hf hhelm
  obtain ⟨hy0_d1, hy0_d2, hy0_ode⟩ := scaled_besselJ_deriv_and_ode 0 k
  let y : ℝ → ℂ := fun ρ ↦ f 0 * (besselJ (0 : ℤ) (k * ρ) : ℂ)
  have hy_d1 (ρ : ℝ) := (hy0_d1 ρ).const_mul (f 0)
  have hy_d2 (ρ : ℝ) : HasDerivAt (deriv y)
      (f 0 * ((k : ℂ) ^ 2 * ((deriv (deriv (besselJ (0 : ℤ))) (k * ρ) : ℝ) : ℂ))) ρ :=
    ((hy0_d2 ρ).const_mul (f 0)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      change deriv y t = f 0 * deriv (fun s ↦ (besselJ (0 : ℤ) (k * s) : ℂ)) t
      rw [(hy_d1 t).deriv, (hy0_d1 t).deriv])
  let g := A₀ - y; have hg_zero : g 0 = 0 := by simp [g, A₀, y]
  have hdg_zero : deriv g 0 = 0 := by
    have hr0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR, hR⟩
    have hdA0 : deriv A₀ 0 = 0 := by
      rw [(hA_d1 0 hr0).deriv]; simp only [polarDerivR, polarVec_zero_radius]
      have hIc : ∫ θ in (0 : ℝ)..(2 * π), (Real.cos θ : ℂ) = 0 := by
        rw [intervalIntegral.integral_ofReal, integral_cos]; simp [Real.sin_two_pi]
      have hIs : ∫ θ in (0 : ℝ)..(2 * π), (Real.sin θ : ℂ) = 0 := by
        rw [intervalIntegral.integral_ofReal, integral_sin]; simp [Real.cos_two_pi]
      rw [intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop) _ _).mul_const
          _) ((Continuous.intervalIntegrable (by fun_prop) _ _).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hIc, hIs]; simp
    have hdy0 : deriv y 0 = 0 := by
      rw [(hy_d1 0).deriv, mul_zero, Real.deriv_besselJ_int_eq_sub_div 0 0,
        show ((0 : ℤ) : ℝ) - 1 = (-1 : ℝ) by ring,
        show ((0 : ℤ) : ℝ) + 1 = (1 : ℝ) by ring, Real.besselJ_zero, Real.besselJ_zero]; simp
    rw [show g = A₀ - y from rfl, ((hA_d1 0 hr0).sub (hy_d1 0)).deriv, ← (hA_d1 0 hr0).deriv,
      ← (hy_d1 0).deriv, hdA0, hdy0, sub_zero]
  let E : ℝ → ℝ := fun ρ ↦ ‖g ρ‖ ^ 2 + (1 / k ^ 2) * ‖deriv g ρ‖ ^ 2
  have hsub : Ico 0 R ⊆ Ioo (-R) R := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hev_dg (ρ : ℝ) (hρ : ρ ∈ Ioo (-R) R) :
      deriv g =ᶠ[𝓝 ρ] deriv (circleFourierMode 0 f) - deriv y := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with t ht
    change deriv (A₀ - y) t = deriv (circleFourierMode 0 f) t - deriv y t
    rw [((hA_d1 t ht).sub (hy_d1 t)).deriv, (hA_d1 t ht).deriv, (hy_d1 t).deriv]
  have hg_cont : ContinuousOn g (Ico 0 R) := fun t ht ↦
    ((hA_d1 t (hsub ht)).sub (hy_d1 t)).continuousAt.continuousWithinAt
  have hdg_cont : ContinuousOn (deriv g) (Ico 0 R) := fun t ht ↦
    (((hA_d2 t (hsub ht)).sub (hy_d2 t)).congr_of_eventuallyEq
      (hev_dg t (hsub ht))).continuousAt.continuousWithinAt
  have hE_cont : ContinuousOn E (Ico 0 R) :=
    (hg_cont.norm.pow 2).add (continuousOn_const.mul (hdg_cont.norm.pow 2))
  have hE_deriv : ∀ ρ ∈ interior (Ico 0 R),
      HasDerivWithinAt E (-(2 / (k ^ 2 * ρ)) * ‖deriv g ρ‖ ^ 2) (interior (Ico 0 R)) ρ := by
    intro ρ hρ; rw [interior_Ico] at hρ
    have hρ_mem : ρ ∈ Ioo (-R) R := ⟨by linarith [hρ.1], hρ.2⟩
    have hd1 := ((hA_d1 ρ hρ_mem).sub (hy_d1 ρ)).congr_deriv
      ((hA_d1 ρ hρ_mem).sub (hy_d1 ρ)).deriv.symm
    have hd2_sub := ((hA_d2 ρ hρ_mem).sub (hy_d2 ρ)).congr_of_eventuallyEq (hev_dg ρ hρ_mem)
    have hd2 := hd2_sub.congr_deriv hd2_sub.deriv.symm
    have hode_g : deriv (deriv g) ρ = -((ρ : ℂ)⁻¹) * deriv g ρ - (k : ℂ) ^ 2 * g ρ := by
      have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.1.ne'
      have hy_o : (ρ ^ 2 : ℂ) * deriv (deriv y) ρ + (ρ : ℂ) * deriv y ρ +
          (k : ℂ) ^ 2 * (ρ ^ 2 : ℂ) * y ρ = 0 := by
        rw [(hy_d2 ρ).deriv, (hy_d1 ρ).deriv]; dsimp only [y]
        have h0 := hy0_ode ρ; rw [(hy0_d2 ρ).deriv, (hy0_d1 ρ).deriv] at h0
        simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero] at h0; push_cast at h0 ⊢; linear_combination f 0 * h0
      have hode_mul : (ρ ^ 2 : ℂ) * deriv (deriv g) ρ + (ρ : ℂ) * deriv g ρ +
          (k : ℂ) ^ 2 * (ρ ^ 2 : ℂ) * g ρ = 0 := by
        rw [(hev_dg ρ hρ_mem).deriv_eq, deriv_sub (hA_d2 ρ hρ_mem).differentiableAt
          (hy_d2 ρ).differentiableAt, ((hA_d1 ρ hρ_mem).sub (hy_d1 ρ)).deriv,
          ← (hA_d1 ρ hρ_mem).deriv, ← (hy_d1 ρ).deriv]
        dsimp only [g, A₀, Pi.sub_apply, y]; linear_combination hA_ode ρ hρ_mem - hy_o
      apply mul_left_cancel₀ (pow_ne_zero 2 hρC)
      calc _ = -((ρ : ℂ) * deriv g ρ + (k : ℂ) ^ 2 * (ρ ^ 2 : ℂ) * g ρ) :=
            eq_neg_of_add_eq_zero_left (by linear_combination hode_mul)
        _ = _ := by field_simp [hρC]; ring
    refine ((hasDerivAt_norm_sq_complex hd1).fun_add
      ((hasDerivAt_norm_sq_complex hd2).const_mul (1 / k ^ 2))).hasDerivWithinAt.congr_deriv ?_
    rw [hode_g, mul_sub, Complex.sub_re]
    have hre_sym : (star (deriv g ρ) * g ρ).re = (star (g ρ) * deriv g ρ).re := by
      rw [← Complex.conj_re (star (deriv g ρ) * g ρ)]
      exact congrArg Complex.re (by simp [mul_comm])
    have hre_norm :
        (star (deriv g ρ) * (-((ρ : ℂ)⁻¹) * deriv g ρ)).re = -ρ⁻¹ * ‖deriv g ρ‖ ^ 2 := by
      rw [show star (deriv g ρ) * (-((ρ : ℂ)⁻¹) * deriv g ρ) =
          ((-ρ⁻¹ : ℝ) : ℂ) * (deriv g ρ * star (deriv g ρ)) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hre_k : (star (deriv g ρ) * ((k : ℂ) ^ 2 * g ρ)).re =
        k ^ 2 * (star (g ρ) * deriv g ρ).re := by
      rw [show star (deriv g ρ) * ((k : ℂ) ^ 2 * g ρ) =
          ((k ^ 2 : ℝ) : ℂ) * (star (deriv g ρ) * g ρ) by push_cast; ring,
        Complex.re_ofReal_mul, hre_sym]
    rw [hre_norm, hre_k]; field_simp [hk.ne', hρ.1.ne']; ring
  have hE_anti : AntitoneOn E (Ico 0 R) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 R) hE_cont hE_deriv fun ρ hρ ↦ by
      rw [interior_Ico] at hρ; have : 0 < ρ := hρ.1
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have hEr : E r ≤ 0 := by simpa [E, hg_zero, hdg_zero] using hE_anti ⟨le_rfl, hR⟩ hr hr.1
  have hgr : ‖g r‖ ^ 2 = 0 := le_antisymm
    (le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))) hEr) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hgr))

private lemma contDiffOn_infty_coordPartial {f : R2 → ℂ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin 2) : ContDiffOn ℝ ∞ (coordPartial j f) U :=
  contDiffOn_coordPartial hU (n := ∞) (by simpa [ENat.coe_top_add_one] using hf) j

private lemma contDiffOn_infty_wirtinger {f : R2 → ℂ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (wirtingerPlus f) U ∧ ContDiffOn ℝ ∞ (wirtingerMinus f) U :=
  ⟨(contDiffOn_infty_coordPartial hU hf 0).add
      (contDiffOn_const.mul (contDiffOn_infty_coordPartial hU hf 1)),
   (contDiffOn_infty_coordPartial hU hf 0).sub
      (contDiffOn_const.mul (contDiffOn_infty_coordPartial hU hf 1))⟩

private lemma laplacian_coordPartial_add_sq_eq_zero {k : ℝ} {f : R2 → ℂ} {U : Set R2}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hhelm : ∀ x ∈ U, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    (j : Fin 2) {x : R2} (hx : x ∈ U) :
    Laplacian.laplacian (coordPartial j f) x + (k : ℂ) ^ 2 * coordPartial j f x = 0 := by
  have hlap_cd : ContDiffOn ℝ ∞ (Laplacian.laplacian f) U :=
    ((contDiffOn_infty_coordPartial hU (contDiffOn_infty_coordPartial hU hf 0) 0).add
      (contDiffOn_infty_coordPartial hU (contDiffOn_infty_coordPartial hU hf 1) 1)).congr
      fun y hy ↦ laplacian_eq_coordPartial ((hf.contDiffAt (hU.mem_nhds hy)).of_le (by simp))
  have hswap (i : Fin 2) : coordPartial i (coordPartial i (coordPartial j f)) x =
      coordPartial j (coordPartial i (coordPartial i f)) x := by
    have h1 : coordPartial i (coordPartial j f) =ᶠ[𝓝 x] coordPartial j (coordPartial i f) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl |
          exact coordPartial_comm ((hf.contDiffAt (hU.mem_nhds hy)).of_le (by simp)) |
          exact (coordPartial_comm ((hf.contDiffAt (hU.mem_nhds hy)).of_le (by simp))).symm⟩
    have h2 : coordPartial i (coordPartial i (coordPartial j f)) x =
        coordPartial i (coordPartial j (coordPartial i f)) x := by
      simp only [coordPartial]; rw [h1.fderiv_eq]
    rw [h2]
    have hcd_i : ContDiffAt ℝ 2 (coordPartial i f) x :=
      ((contDiffOn_infty_coordPartial hU hf i).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    fin_cases i <;> fin_cases j <;> first | rfl | exact coordPartial_comm hcd_i |
      exact (coordPartial_comm hcd_i).symm
  have hlap_eq :
      Laplacian.laplacian (coordPartial j f) x = coordPartial j (Laplacian.laplacian f) x := by
    rw [laplacian_eq_coordPartial (((contDiffOn_infty_coordPartial hU hf j).contDiffAt
      (hU.mem_nhds hx)).of_le (by simp)), hswap 0, hswap 1]
    have hev : (fun y ↦ coordPartial 0 (coordPartial 0 f) y +
          coordPartial 1 (coordPartial 1 f) y) =ᶠ[𝓝 x] Laplacian.laplacian f :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, fun y hy ↦
        (laplacian_eq_coordPartial ((hf.contDiffAt (hU.mem_nhds hy)).of_le (by simp))).symm⟩
    have h00 := ((contDiffOn_infty_coordPartial hU
      (contDiffOn_infty_coordPartial hU hf 0) 0).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    have h11 := ((contDiffOn_infty_coordPartial hU
      (contDiffOn_infty_coordPartial hU hf 1) 1).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change (fderiv ℝ (coordPartial 0 (coordPartial 0 f)) x +
      fderiv ℝ (coordPartial 1 (coordPartial 1 f)) x) (EuclideanSpace.single j 1) =
      fderiv ℝ (Laplacian.laplacian f) x (EuclideanSpace.single j 1)
    rw [← fderiv_fun_add h00 h11, hev.fderiv_eq]
  have hsum_zero : (fun y ↦ Laplacian.laplacian f y + (k : ℂ) ^ 2 * f y) =ᶠ[𝓝 x] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hx, hhelm⟩
  have hfd_sum := congrArg (fun L : R2 →L[ℝ] ℂ ↦ L (EuclideanSpace.single j 1))
    hsum_zero.fderiv_eq
  have hL1 := (hlap_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hf_d := (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_fun_add hL1 (hf_d.const_mul _), fderiv_const_mul hf_d] at hfd_sum
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_zero] at hfd_sum
  rw [hlap_eq]; exact hfd_sum

private lemma laplacian_wirtinger_add_sq_eq_zero {k : ℝ} {f : R2 → ℂ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hhelm : ∀ x ∈ U, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0) :
    (∀ x ∈ U, Laplacian.laplacian (wirtingerPlus f) x + (k : ℂ) ^ 2 * wirtingerPlus f x = 0) ∧
    (∀ x ∈ U, Laplacian.laplacian (wirtingerMinus f) x + (k : ℂ) ^ 2 * wirtingerMinus f x = 0) := by
  have hp (ε : ℂ) (x : R2) (hx : x ∈ U) :
      Laplacian.laplacian (coordPartial 0 f + (ε • coordPartial 1 f)) x +
        (k : ℂ) ^ 2 * (coordPartial 0 f x + ε * coordPartial 1 f x) = 0 := by
    have h0 : ContDiffAt ℝ 2 (coordPartial 0 f) x :=
      ((contDiffOn_infty_coordPartial hU hf 0).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have h1 : ContDiffAt ℝ 2 (coordPartial 1 f) x :=
      ((contDiffOn_infty_coordPartial hU hf 1).contDiffAt (hU.mem_nhds hx)).of_le (by simp)
    have hp0 := laplacian_coordPartial_add_sq_eq_zero hU hf hhelm 0 hx
    have hp1 := laplacian_coordPartial_add_sq_eq_zero hU hf hhelm 1 hx
    change Laplacian.laplacian (coordPartial 0 f + fun y ↦ ε • coordPartial 1 f y) x + _ = 0
    rw [h0.laplacian_add (h1.const_smul ε),
      show (fun y ↦ ε • coordPartial 1 f y) = ε • coordPartial 1 f from rfl,
      InnerProductSpace.laplacian_smul]
    · simp only [smul_eq_mul]; linear_combination hp0 + ε * hp1
    · exact h1
  refine ⟨fun x hx ↦ hp Complex.I x hx, fun x hx ↦ ?_⟩
  have heq : wirtingerMinus f = coordPartial 0 f + ((-Complex.I) • coordPartial 1 f) := by
    ext y; simp [wirtingerMinus_def, coordPartial, sub_eq_add_neg]
  rw [heq]; simpa [sub_eq_add_neg] using hp (-Complex.I) x hx

private lemma wirtinger_comm_helmholtz {k : ℝ} {f : R2 → ℂ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hhelm : ∀ x ∈ U, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    {x : R2} (hx : x ∈ U) :
    wirtingerMinus (wirtingerPlus f) x = -(k : ℂ) ^ 2 * f x ∧
    wirtingerPlus (wirtingerMinus f) x = -(k : ℂ) ^ 2 * f x := by
  have hd0 := ((contDiffOn_infty_coordPartial hU hf 0).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)
  have hd1 := ((contDiffOn_infty_coordPartial hU hf 1).contDiffAt (hU.mem_nhds hx)).differentiableAt
    (by simp)
  have hcomm := coordPartial_comm ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
  have hlap := laplacian_eq_coordPartial ((hf.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
  have hh := hhelm x hx
  have hWp : fderiv ℝ (wirtingerPlus f) x =
      fderiv ℝ (coordPartial 0 f) x + Complex.I • fderiv ℝ (coordPartial 1 f) x := by
    rw [show wirtingerPlus f = fun y ↦ coordPartial 0 f y + Complex.I * coordPartial 1 f y from rfl,
      fderiv_fun_add hd0 (hd1.const_mul Complex.I), fderiv_const_mul hd1]
  have hWm : fderiv ℝ (wirtingerMinus f) x =
      fderiv ℝ (coordPartial 0 f) x - Complex.I • fderiv ℝ (coordPartial 1 f) x := by
    rw [show wirtingerMinus f = fun y ↦ coordPartial 0 f y - Complex.I * coordPartial 1 f y from
        rfl, fderiv_fun_sub hd0 (hd1.const_mul Complex.I), fderiv_const_mul hd1]
  constructor
  · rw [wirtingerMinus_def, hWp]; simp only [add_apply, smul_apply, smul_eq_mul]
    change coordPartial 0 (coordPartial 0 f) x + Complex.I * coordPartial 0 (coordPartial 1 f) x -
      Complex.I * (coordPartial 1 (coordPartial 0 f) x +
        Complex.I * coordPartial 1 (coordPartial 1 f) x) = _
    rw [hcomm]; ring_nf; simp only [Complex.I_sq]; linear_combination hh - hlap
  · rw [wirtingerPlus_def, hWm]; simp only [sub_apply, smul_apply, smul_eq_mul]
    change coordPartial 0 (coordPartial 0 f) x - Complex.I * coordPartial 0 (coordPartial 1 f) x +
      Complex.I * (coordPartial 1 (coordPartial 0 f) x -
        Complex.I * coordPartial 1 (coordPartial 1 f) x) = _
    rw [hcomm]; ring_nf; simp only [Complex.I_sq]; linear_combination hh - hlap

private lemma besselJ_ladder_deriv {m : ℤ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    let φ : ℝ → ℂ := fun ρ ↦ (besselJ m (k * ρ) : ℂ)
    deriv φ r - ((m : ℂ) / (r : ℂ)) * φ r = -(k : ℂ) * (besselJ (m + 1) (k * r) : ℂ) ∧
    deriv φ r + ((m : ℂ) / (r : ℂ)) * φ r = (k : ℂ) * (besselJ (m - 1) (k * r) : ℂ) := by
  intro φ; have hd := ((scaled_besselJ_deriv_and_ode m k).1 r).deriv
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have h1 : _root_.deriv (besselJ m) (k * r) =
      (m : ℝ) / (k * r) * besselJ m (k * r) - besselJ (m + 1) (k * r) := by
    simpa [Int.cast_add, Int.cast_one] using Real.deriv_besselJ_int m (mul_pos hk hr).ne'
  have h2 : _root_.deriv (besselJ m) (k * r) =
      (besselJ (m - 1) (k * r) - besselJ (m + 1) (k * r)) / 2 := by
    simpa [Int.cast_sub, Int.cast_add, Int.cast_one] using
      Real.deriv_besselJ_int_eq_sub_div m (k * r)
  have h1C := congrArg Complex.ofReal h1; have h2C := congrArg Complex.ofReal h2
  have hrecC := congrArg Complex.ofReal (Real.two_mul_self_mul_besselJ (m : ℝ) (k * r))
  simp only [show ((m : ℝ) - 1) = ((m - 1 : ℤ) : ℝ) by push_cast; ring,
    show ((m : ℝ) + 1) = ((m + 1 : ℤ) : ℝ) by push_cast; ring] at hrecC
  push_cast at h1C h2C hrecC
  exact ⟨by rw [hd, h1C]; dsimp [φ]; field_simp [hrC, hkC]; ring,
    by rw [hd, h2C]; dsimp [φ]; field_simp [hrC]; linear_combination (1 : ℂ) * hrecC⟩

private lemma circleFourierMode_const_eq_on {k R : ℝ} {h g : R2 → ℂ}
    (heq : EqOn h (fun x ↦ -(k : ℂ) ^ 2 * g x) (Metric.ball 0 R)) (m : ℤ) {ρ : ℝ}
    (hρ : ρ ∈ Ico 0 R) : circleFourierMode m h ρ = -(k : ℂ) ^ 2 * circleFourierMode m g ρ := by
  rw [circleFourierMode_def, circleFourierMode_def]
  have hcongr : ∫ θ in (0 : ℝ)..(2 * π), h (polarVec ρ θ) *
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) =
      ∫ θ in (0 : ℝ)..(2 * π), (-(k : ℂ) ^ 2 * g (polarVec ρ θ)) *
        Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [heq (by rw [Metric.mem_ball, dist_zero_right, norm_polarVec_of_nonneg hρ.1]; exact hρ.2)]
  rw [hcongr]; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

private lemma circleFourierMode_eq_besselJ_nat {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (n : ℕ)
    {g : R2 → ℂ} (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 R))
    (hg_helm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian g x + (k : ℂ) ^ 2 * g x = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ico 0 R) :
    circleFourierMode (n : ℤ) g ρ =
      helmholtzModeCoeff k (n : ℤ) g * (besselJ ((n : ℤ) : ℝ) (k * ρ) : ℂ) := by
  induction n generalizing g ρ with
  | zero => simpa using circleFourierMode_zero_eq_besselJ hk hR (hg.of_le (by simp)) hg_helm hρ
  | succ n ih =>
    rcases hρ.1.eq_or_lt with rfl | hρ_pos
    · rw [circleFourierMode_at_zero, ite_eq_right (by omega), mul_zero, Real.besselJ_zero,
        ite_eq_right (by positivity), Complex.ofReal_zero, mul_zero]
    · have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      have hWp_cd := (contDiffOn_infty_wirtinger Metric.isOpen_ball hg).1
      have hWp_helm := (laplacian_wirtinger_add_sq_eq_zero Metric.isOpen_ball hg hg_helm).1
      have hraise := deriv_circleFourierMode_sub_mul_div (n : ℤ) (hWp_cd.of_le (by simp))
        ⟨by linarith, hρ.2⟩ hρ_pos.ne'
      have hrhs := circleFourierMode_const_eq_on (fun x hx ↦
        (wirtinger_comm_helmholtz Metric.isOpen_ball hg hg_helm hx).1) ((n : ℤ) + 1) hρ
      have hev_ih : circleFourierMode (n : ℤ) (wirtingerPlus g) =ᶠ[𝓝 ρ]
          fun t ↦ helmholtzModeCoeff k (n : ℤ) (wirtingerPlus g) *
            (besselJ ((n : ℤ) : ℝ) (k * t) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hρ_pos, hρ.2⟩] with t ht
        exact ih hWp_cd hWp_helm ⟨ht.1.le, ht.2⟩
      rw [hrhs, hev_ih.deriv_eq, deriv_const_mul _
        ((scaled_besselJ_deriv_and_ode (n : ℤ) k).1 ρ).differentiableAt,
        ih hWp_cd hWp_helm ⟨hρ_pos.le, hρ.2⟩] at hraise
      have hlad := (besselJ_ladder_deriv (m := (n : ℤ)) hk hρ_pos).1
      rw [show ((n : ℤ) + 1 : ℝ) = (((n + 1 : ℕ) : ℤ) : ℝ) by push_cast; ring] at hlad
      have hsub : -(k : ℂ) ^ 2 * circleFourierMode ((n : ℤ) + 1) g ρ =
          helmholtzModeCoeff k (n : ℤ) (wirtingerPlus g) *
            (-(k : ℂ) * (besselJ (((n + 1 : ℕ) : ℤ) : ℝ) (k * ρ) : ℂ)) := by
        rw [← hlad]; linear_combination -hraise
      have hcoeff : helmholtzModeCoeff k ((n : ℤ) + 1) g =
          (k : ℂ)⁻¹ * helmholtzModeCoeff k (n : ℤ) (wirtingerPlus g) := by
        have hn0 : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by positivity
        rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
        simp only [helmholtzModeCoeff_def, hn0, Nat.cast_nonneg, ite_true, Int.toNat_natCast,
          Function.iterate_succ_apply, zpow_natCast, pow_succ']; rw [mul_inv, mul_assoc]
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, hcoeff]
      apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hkC))
      rw [hsub]; field_simp [hkC]; push_cast; ring_nf

private lemma circleFourierMode_eq_besselJ_neg_nat {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (n : ℕ)
    {g : R2 → ℂ} (hg : ContDiffOn ℝ ∞ g (Metric.ball 0 R))
    (hg_helm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian g x + (k : ℂ) ^ 2 * g x = 0)
    {ρ : ℝ} (hρ : ρ ∈ Ico 0 R) :
    circleFourierMode (-(n : ℤ)) g ρ =
      helmholtzModeCoeff k (-(n : ℤ)) g * (besselJ ((-(n : ℤ) : ℤ) : ℝ) (k * ρ) : ℂ) := by
  induction n generalizing g ρ with
  | zero => simpa using circleFourierMode_zero_eq_besselJ hk hR (hg.of_le (by simp)) hg_helm hρ
  | succ n ih =>
    rcases hρ.1.eq_or_lt with rfl | hρ_pos
    · rw [circleFourierMode_at_zero, ite_eq_right (by omega), mul_zero, Real.besselJ_zero,
        ite_eq_right (by exact_mod_cast show (-((n + 1 : ℕ) : ℤ)) ≠ 0 by omega),
        Complex.ofReal_zero, mul_zero]
    · have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
      have hWm_cd := (contDiffOn_infty_wirtinger Metric.isOpen_ball hg).2
      have hWm_helm := (laplacian_wirtinger_add_sq_eq_zero Metric.isOpen_ball hg hg_helm).2
      have hlow := deriv_circleFourierMode_add_mul_div (-(n : ℤ)) (hWm_cd.of_le (by simp))
        ⟨by linarith, hρ.2⟩ hρ_pos.ne'
      have hrhs := circleFourierMode_const_eq_on (fun x hx ↦
        (wirtinger_comm_helmholtz Metric.isOpen_ball hg hg_helm hx).2) (-(n : ℤ) - 1) hρ
      have hev_ih : circleFourierMode (-(n : ℤ)) (wirtingerMinus g) =ᶠ[𝓝 ρ]
          fun t ↦ helmholtzModeCoeff k (-(n : ℤ)) (wirtingerMinus g) *
            (besselJ ((-(n : ℤ) : ℤ) : ℝ) (k * t) : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hρ_pos, hρ.2⟩] with t ht
        exact ih hWm_cd hWm_helm ⟨ht.1.le, ht.2⟩
      rw [hrhs, hev_ih.deriv_eq, deriv_const_mul _
        ((scaled_besselJ_deriv_and_ode (-(n : ℤ)) k).1 ρ).differentiableAt,
        ih hWm_cd hWm_helm ⟨hρ_pos.le, hρ.2⟩] at hlow
      have hlad := (besselJ_ladder_deriv (m := -(n : ℤ)) hk hρ_pos).2
      rw [show ((-(n : ℤ) : ℤ) : ℝ) - 1 = ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) by push_cast; ring]
        at hlad
      have hsub : -(k : ℂ) ^ 2 * circleFourierMode (-(n : ℤ) - 1) g ρ =
          helmholtzModeCoeff k (-(n : ℤ)) (wirtingerMinus g) *
            ((k : ℂ) * (besselJ ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) (k * ρ) : ℂ)) := by
        rw [← hlad]; linear_combination -hlow
      have hcoeff : helmholtzModeCoeff k (-(n : ℤ) - 1) g =
          (-(k : ℂ))⁻¹ * helmholtzModeCoeff k (-(n : ℤ)) (wirtingerMinus g) := by
        rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [helmholtzModeCoeff_def]
        · have hlt1 : ¬(0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
          have hlt2 : ¬(0 : ℤ) ≤ -(n : ℤ) := by omega
          simp only [helmholtzModeCoeff_def, hlt1, hlt2, ite_false, neg_neg, Int.toNat_natCast,
            Function.iterate_succ_apply, zpow_natCast, pow_succ']; rw [mul_inv, mul_assoc]
      rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by omega, hcoeff]
      apply mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 2 hkC))
      rw [hsub]; field_simp [hkC]; push_cast; ring_nf

/-- **Full integer-order Bessel characterization of Helmholtz angular Fourier modes**. -/
theorem circleFourierMode_eq_besselJ {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (hhelm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    (m : ℤ) {r : ℝ} (hr : r ∈ Ico 0 R) :
    circleFourierMode m f r = helmholtzModeCoeff k m f * (Real.besselJ m (k * r) : ℂ) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact circleFourierMode_eq_besselJ_nat hk hR n hf hhelm hr
  · exact circleFourierMode_eq_besselJ_neg_nat hk hR n hf hhelm hr

/-- Every angular Fourier mode of a `C^∞` Helmholtz solution on `Metric.ball 0 R` satisfies the
scaled Bessel ODE `r² y'' + r y' + (k² r² - m²) y = 0` on `(0, R)`. -/
theorem circleFourierMode_besselODE {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (hhelm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    (m : ℤ) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    (r ^ 2 : ℂ) * deriv (deriv (circleFourierMode m f)) r +
      (r : ℂ) * deriv (circleFourierMode m f) r +
      ((k : ℂ) ^ 2 * (r ^ 2 : ℂ) - (m : ℂ) ^ 2) * circleFourierMode m f r = 0 := by
  have hev_fn (t : ℝ) (ht : t ∈ Ioo 0 R) : circleFourierMode m f =ᶠ[𝓝 t]
      fun s ↦ helmholtzModeCoeff k m f * (besselJ m (k * s) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact circleFourierMode_eq_besselJ hk hR hf hhelm m ⟨hs.1.le, hs.2⟩
  obtain ⟨hd1, hd2, hode⟩ := scaled_besselJ_deriv_and_ode m k
  have hev1 : deriv (circleFourierMode m f) =ᶠ[𝓝 r]
      fun t ↦ helmholtzModeCoeff k m f * deriv (fun s ↦ (besselJ m (k * s) : ℂ)) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    rw [(hev_fn t ht).deriv_eq, deriv_const_mul _ (hd1 t).differentiableAt]
  rw [hev1.deriv_eq, deriv_const_mul _ (hd2 r).differentiableAt, (hev_fn r hr).deriv_eq,
    deriv_const_mul _ (hd1 r).differentiableAt, circleFourierMode_eq_besselJ hk hR hf hhelm m
    ⟨hr.1.le, hr.2⟩]
  linear_combination helmholtzModeCoeff k m f * hode r

/-- **Convergent Bessel-multipole expansion** of a `C^∞` Helmholtz solution on `Metric.ball 0 R`:
`f x = ∑' m : ℤ, helmholtzModeCoeff k m f * (J_m(k ‖x‖) * star (polarPhasor x ^ m))`. -/
theorem hasSum_circleFourierMode_of_contDiffOn {k R : ℝ} (hk : 0 < k) (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (hhelm : ∀ x ∈ Metric.ball 0 R, Laplacian.laplacian f x + (k : ℂ) ^ 2 * f x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    HasSum (fun m : ℤ ↦ helmholtzModeCoeff k m f *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m))) (f x) := by
  let r := ‖x‖; have hr : r ∈ Ico 0 R := ⟨norm_nonneg x, by simpa [Metric.mem_ball] using hx⟩
  obtain ⟨θ, hθ⟩ := exists_polarVec x
  let g : ℝ → ℂ := fun φ ↦ f (polarVec r φ)
  have hper : g.Periodic (2 * π) := fun φ ↦ by dsimp [g]; rw [polarVec_add_two_pi]
  have hg_cd : ContDiff ℝ (2 : ℕ∞) g := contDiffOn_univ.mp ((hf.of_le (by simp)).comp
    (contDiff_polarVec.comp (contDiff_const.prodMk contDiff_id)).contDiffOn fun φ _ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_polarVec_of_nonneg hr.1]; exact hr.2)
  have hfact : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  let G : C(AddCircle (2 * π), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hg_cd.continuous⟩
  have hcoeff (j : ℤ) : fourierCoeff G j = circleFourierMode (-j) f r := by
    rw [fourierCoeff_eq_intervalIntegral G j 0, zero_add, circleFourierMode_def, Complex.real_smul]
    push_cast
    refine congrArg ((1 / (2 * (π : ℂ))) * ·) (intervalIntegral.integral_congr fun φ _ ↦ ?_)
    dsimp only [G, ContinuousMap.coe_mk]
    rw [Function.Periodic.lift_coe, fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 2; push_cast; field_simp [Real.two_pi_pos.ne']
  have hsum_norm : Summable (fun m : ℤ ↦ ‖circleFourierMode m f r‖) := by
    have hg1 := hg_cd.deriv' (n := 1); have hg2 := (hg1.deriv' (n := 0)).continuous
    have hper1 : Function.Periodic (deriv g) (2 * π) := fun φ ↦ by
      have hd := ((hg_cd.differentiable (by norm_num) (φ + 2 * π)).hasDerivAt).scomp φ
        ((hasDerivAt_id' φ).add_const (2 * π))
      rw [show g ∘ (fun t ↦ t + 2 * π) = g from funext hper] at hd
      simpa using hd.deriv.symm.trans ((hg_cd.differentiable (by norm_num) φ).hasDerivAt.deriv)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hg2.continuousOn : ContinuousOn _ (Icc 0 (2 * π)))
    have hbd (m : ℤ) : ‖circleFourierMode m f r‖ ≤
        M * ((m : ℝ) ^ 2)⁻¹ + if m = 0 then ‖circleFourierMode 0 f r‖ else 0 := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rw [ite_eq_right hm, add_zero]
        have h1 := integral_deriv_mul_cexp m (g := g) (g' := deriv g)
          (fun φ ↦ (hg_cd.differentiable (by norm_num) φ).hasDerivAt) hg1.continuous
          (by simpa using hper 0)
        have h2 := integral_deriv_mul_cexp m (g := deriv g) (g' := deriv (deriv g))
          (fun φ ↦ (hg1.differentiable (by norm_num) φ).hasDerivAt) hg2 (by simpa using hper1 0)
        have hm2C : (m : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.mpr hm)
        have hmode : circleFourierMode m f r = -((m : ℂ) ^ 2)⁻¹ * ((1 / (2 * π) : ℂ) *
            ∫ φ in (0 : ℝ)..(2 * π), deriv (deriv g) φ *
              Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
          rw [circleFourierMode_def, show ∫ φ in (0 : ℝ)..(2 * π), deriv (deriv g) φ *
              Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) = -(m : ℂ) ^ 2 *
              ∫ φ in (0 : ℝ)..(2 * π), g φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) by
                rw [h2, h1]; ring_nf; simp only [Complex.I_sq]; ring]
          dsimp [g]; field_simp [hm2C]
        have hI_bd : ‖∫ φ in (0 : ℝ)..(2 * π), deriv (deriv g) φ *
            Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ ≤ M * (2 * π) := by
          simpa [abs_of_nonneg Real.two_pi_pos.le] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π) (C := M)
              fun φ hφ ↦ by
                rw [uIoc_of_le Real.two_pi_pos.le] at hφ
                rw [norm_mul, show Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) *
                    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
                exact hM φ ⟨hφ.1.le, hφ.2⟩
        rw [hmode, norm_mul, norm_neg, norm_inv, norm_pow, Complex.norm_intCast, norm_mul,
          norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
        calc _ ≤ ((m : ℝ) ^ 2)⁻¹ * ((1 / (2 * π)) * (M * (2 * π))) := by rw [sq_abs]; gcongr
          _ = M * ((m : ℝ) ^ 2)⁻¹ := by field_simp [Real.two_pi_pos.ne']
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
      (((by simpa only [one_div] using (Real.summable_one_div_int_pow.mpr one_lt_two).mul_left M) :
        Summable _).add (summable_of_ne_finset_zero (s := {(0 : ℤ)}) fun m hm ↦ by
          simp at hm; simp [hm]))
  have hsum_G : Summable (fourierCoeff G) :=
    (show Summable (fun j : ℤ ↦ ‖fourierCoeff G j‖) by
      simp_rw [hcoeff]; exact (Equiv.neg ℤ).summable_iff.mpr hsum_norm).of_norm
  have hpt' := (Equiv.neg ℤ).hasSum_iff.mpr (has_pointwise_sum_fourier_series_of_summable hsum_G θ)
  have hGθ : G θ = f x := by
    change hper.lift (θ : AddCircle (2 * π)) = f x
    rw [Function.Periodic.lift_coe]; dsimp [g]; rw [hθ]
  rw [hGθ] at hpt'; refine hpt'.congr_fun fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [hcoeff, neg_neg, fourier_coe_apply, smul_eq_mul,
    circleFourierMode_eq_besselJ hk hR hf hhelm m hr]
  have hphase :
      Complex.exp (2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (θ : ℂ) / (2 * (π : ℂ))) =
      Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
    congr 1; push_cast; field_simp [Real.two_pi_pos.ne']
  push_cast at hphase ⊢; rw [hphase, mul_assoc]; congr 1
  by_cases hx0 : x = 0
  · subst hx0; dsimp only [r]; rw [norm_zero, mul_zero]
    rcases eq_or_ne m 0 with rfl | hm <;> simp [Real.besselJ_zero, *]
  · have hp : polarPhasor x = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← hθ]; exact polarPhasor_polarVec (norm_pos_iff.mpr hx0) θ
    rw [Complex.star_def, hp, ← Complex.exp_int_mul, ← Complex.exp_conj]
    simp [Complex.conj_ofReal]; congr 2; ring

end HelmholtzModes

/-! ### Section 3: Plane-Wave Expansion (Jacobi--Anger Identity) -/

section PlaneWave

private lemma fderiv_planeWave (k : ℝ) (z : R2) :
    fderiv ℝ (fun y : R2 ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))) z =
      Complex.exp (Complex.I * (k : ℂ) * (z 0 : ℂ)) •
        ((Complex.I * (k : ℂ)) • Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) := by
  let L : R2 →L[ℝ] ℂ := (Complex.I * (k : ℂ)) • Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
  exact ((((Complex.hasDerivAt_exp (L z)).hasFDerivAt.restrictScalars ℝ).comp z
    L.hasFDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
      simp [L, mul_assoc])).congr_fderiv (by ext v; simp [L, mul_comm, mul_assoc]) |>.fderiv

private lemma wirtinger_iter_planeWave (k : ℝ) : ∀ p : ℕ,
    (wirtingerPlus^[p] (fun y : R2 ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)))) =
      (fun y : R2 ↦
        (Complex.I * (k : ℂ)) ^ p * Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))) ∧
    (wirtingerMinus^[p] (fun y : R2 ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)))) =
      (fun y : R2 ↦
        (Complex.I * (k : ℂ)) ^ p * Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))) := by
  let f : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))
  have hcd : ContDiff ℝ ∞ f := Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff))
  have hdiff : Differentiable ℝ f := hcd.differentiable (by simp)
  intro p; induction p with
  | zero => simp
  | succ p ih =>
    constructor
    · rw [Function.iterate_succ_apply', ih.1]
      ext z
      rw [wirtingerPlus_def, fderiv_const_mul (hdiff z), smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, fderiv_planeWave]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        PiLp.proj_apply, PiLp.single_apply, Complex.ofReal_one, ite_true]
      norm_num [pow_succ']; ring
    · rw [Function.iterate_succ_apply', ih.2]
      ext z
      rw [wirtingerMinus_def, fderiv_const_mul (hdiff z), smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, fderiv_planeWave]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        PiLp.proj_apply, PiLp.single_apply, Complex.ofReal_one, ite_true]
      norm_num [pow_succ']; ring

/-- Modal coefficients of the planar Helmholtz plane wave `y ↦ exp (i k y₀)` (`k > 0`) equal
`i ^ m`. -/
theorem helmholtzModeCoeff_planeWave {k : ℝ} (hk : 0 < k) (m : ℤ) :
    helmholtzModeCoeff k m
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))) =
      Complex.I ^ m := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [helmholtzModeCoeff_def]
  split_ifs with hm
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [Int.toNat_natCast, zpow_natCast]
    rw [(wirtinger_iter_planeWave k p).1]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_pow]
    field_simp [hkC]
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hm_eq : m = -(p : ℤ) := by omega
    rw [hm_eq, neg_neg]
    simp only [Int.toNat_natCast, zpow_natCast, zpow_neg]
    rw [(wirtinger_iter_planeWave k p).2]
    simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_pow]
    rw [show -(k : ℂ) = (-1 : ℂ) * (k : ℂ) by ring, mul_pow, mul_inv,
      mul_comm (Complex.I ^ p) ((k : ℂ) ^ p), mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero p hkC),
      ← inv_pow, ← mul_pow, show (-1 : ℂ)⁻¹ * Complex.I = -Complex.I by norm_num, ← Complex.inv_I,
      inv_pow]

/-- **Jacobi--Anger plane-wave expansion** for `y ↦ exp (i k y₀)` (`k > 0`) at any
`x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasSum_circleFourierMode_planeWave {k : ℝ} (hk : 0 < k)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasSum (fun m : ℤ ↦ Complex.I ^ m *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ))) := by
  let f : R2 → ℂ := fun y ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))
  have hcd : ContDiff ℝ ∞ f := Complex.contDiff_exp.comp (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff))
  have hR : 0 < ‖x‖ + 1 := by positivity
  have hx : x ∈ Metric.ball (0 : R2) (‖x‖ + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hhelm : ∀ y ∈ Metric.ball (0 : R2) (‖x‖ + 1),
      Laplacian.laplacian f y + (k : ℂ) ^ 2 * f y = 0 := by
    intro y _
    have h0 : coordPartial 0 f = fun z ↦ Complex.I * (k : ℂ) * f z := by
      ext z; dsimp only [coordPartial, f]; rw [fderiv_planeWave]
      simp [mul_assoc]; ring
    have h1 : coordPartial 1 f = 0 := by
      ext z; dsimp only [coordPartial, f]; rw [fderiv_planeWave]
      simp
    rw [laplacian_eq_coordPartial (hcd.contDiffAt.of_le (by simp)), h0, h1]
    have hc0 : coordPartial 0 (fun z ↦ Complex.I * (k : ℂ) * f z) y = -(k : ℂ) ^ 2 * f y := by
      rw [coordPartial, fderiv_const_mul (hcd.differentiable (by simp) y), smul_apply, smul_eq_mul]
      dsimp only [f]; rw [fderiv_planeWave]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        PiLp.proj_apply, PiLp.single_apply, ite_true, Complex.ofReal_one, mul_one, smul_eq_mul]
      calc Complex.I * (k : ℂ) * (Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)) *
              (Complex.I * (k : ℂ)))
          = (Complex.I ^ 2) * (k : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)) := by
              ring
        _ = -(k : ℂ) ^ 2 * Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)) := by
              rw [Complex.I_sq]; ring
    have hc1 : coordPartial 1 (0 : R2 → ℂ) y = 0 := by simp [coordPartial]
    rw [hc0, hc1]; ring
  simpa [f, helmholtzModeCoeff_planeWave hk] using
    hasSum_circleFourierMode_of_contDiffOn hk hR hcd.contDiffOn hhelm hx

example :
    HasSum (fun m : ℤ ↦ Complex.I ^ m *
      ((besselJ m (1 * ‖(!₂[(1 / 2 : ℝ), 0] : R2)‖) : ℂ) *
        star (polarPhasor !₂[(1 / 2 : ℝ), 0] ^ m)))
      (Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((!₂[(1 / 2 : ℝ), 0] : R2) 0 : ℂ))) :=
  hasSum_circleFourierMode_planeWave one_pos !₂[(1 / 2 : ℝ), 0]

end PlaneWave

end PaperLib.BoundaryElement

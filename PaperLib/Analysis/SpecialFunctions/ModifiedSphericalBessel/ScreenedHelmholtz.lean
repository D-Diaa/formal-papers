/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.SpecialFunctions.ModifiedSphericalBessel.Basic

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Screened Helmholtz Equations and Solid-Harmonic Multipole Modes

Euclidean Laplacian formulas and screened Helmholtz (`(-Δ + κ^2) u = 0`) mode identities on
`EuclideanSpace ℝ (Fin 3)` for radial profiles multiplied by homogeneous harmonic functions,
instantiated for `Real.modSphericalBesselI`, `Real.modSphericalBesselK`, and the Yukawa kernel
`y ↦ Real.exp (-κ * ‖y - x₀‖) / ‖y - x₀‖`. All results are proved unconditionally under
standard Lean axioms.

## Main results

* `InnerProductSpace.laplacian_inv_norm_sub_eq_zero`: Newtonian potential identity
  `Δ (fun y ↦ ‖y - x₀‖⁻¹) x = 0` on `EuclideanSpace ℝ (Fin 3)` for `x ≠ x₀`.
* `InnerProductSpace.laplacian_radial_mul_homog_of_finrank`,
  `InnerProductSpace.laplacian_radial_mul_homog`: separation-of-variables formula for
  `Δ (fun y ↦ f ‖y‖ * ‖y‖ ^ (-p) * P y) x` in arbitrary finite dimension and on
  `EuclideanSpace ℝ (Fin 3)` when `P` satisfies `Δ P x = 0` and Euler's homogeneity identity
  `⟪∇ P x, x⟫_ℝ = ℓ * P x`.
* `InnerProductSpace.screenedPoisson_radial_mul_homog`: reduction of `-Δ u x + κ^2 * u x = 0`
  for `u y = f ‖y - x₀‖ * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)` to the modified spherical Bessel
  radial ODE at `r = ‖x - x₀‖`.
* `InnerProductSpace.screenedPoisson_modSphericalBesselI_mul_homog`,
  `InnerProductSpace.screenedPoisson_modSphericalBesselK_mul_homog`,
  `InnerProductSpace.screenedPoisson_modSphericalBesselK_zero`,
  `InnerProductSpace.screenedPoisson_yukawa`: exact screened Helmholtz solutions formed from
  `Real.modSphericalBesselI`, `Real.modSphericalBesselK`, and the Yukawa fundamental kernel.
* `InnerProductSpace.screenedPoisson_modSphericalBesselI_dipole`,
  `InnerProductSpace.screenedPoisson_modSphericalBesselK_dipole`: non-radial dipole (`ℓ = 1`)
  non-vacuity witnesses for the screened Helmholtz equation.

## References

* T. L. Chow, *Mathematical Methods for Physicists*, Cambridge University Press, 2000,
  `doi:10.1017/cbo9780511755781`.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  American Mathematical Society, 2010, `doi:10.1090/gsm/019`.
* H. Liu and J. Zou, *Zeros of the Bessel and spherical Bessel functions and their applications for
  uniqueness in inverse acoustic obstacle scattering*, IMA J. Appl. Math. **72** (2007), no. 6,
  817–831, `doi:10.1093/imamat/hxm013`.

## Tags

Laplacian, screened Helmholtz, Yukawa potential, modified spherical Bessel, solid harmonics
-/

public section

noncomputable section

open Filter Laplacian RealInnerProductSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace InnerProductSpace

/-! ### Three-dimensional Newtonian potential and radial-homogeneous Laplacian -/

/-- Away from `x₀`, the three-dimensional Newtonian kernel `y ↦ ‖y - x₀‖⁻¹` is harmonic:
`Δ (fun y ↦ ‖y - x₀‖⁻¹) x = 0` for `x ≠ x₀`. -/
theorem laplacian_inv_norm_sub_eq_zero {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖⁻¹) x = 0 := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖⁻¹) =
      fun y ↦ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ)) (y + (-x₀)) := by
    ext y
    simp only [← sub_eq_add_neg, Real.rpow_neg_one]
  rw [heq, TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ))
    (-x₀)]
  dsimp only
  rw [← sub_eq_add_neg, TauCeti.laplacian_norm_rpow_of_ne (-1) (sub_ne_zero.mpr hx),
    finrank_euclideanSpace_fin]
  norm_num

private lemma hasGradientAt_norm_of_ne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
  ext v
  simp

private lemma hasGradientAt_norm_rpow_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (q : ℝ) {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ q) ((q * ‖x‖ ^ (q - 2)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (TauCeti.hasFDerivAt_norm_rpow_of_ne q hx).congr_fderiv ?_
  ext v
  simp

/-- General-dimension Laplacian of a radial profile multiplied by a degree-`(-p)` radial
renormalization and a function `P` harmonic and Euler-homogeneous of degree `p` at `x`:
for `x ≠ 0`, `Δ (fun y ↦ f ‖y‖ * ‖y‖ ^ (-p) * P y) x =
(f''(‖x‖) + (dim E - 1) * f'(‖x‖) / ‖x‖ - p * (p + dim E - 2) / ‖x‖^2 * f(‖x‖)) *
(‖x‖ ^ (-p) * P x)`. -/
theorem laplacian_radial_mul_homog_of_finrank
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x : E} (hx : x ≠ 0) (p : ℝ) {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f ‖x‖)
    {P : E → ℝ} (hP : ContDiffAt ℝ 2 P x) (hΔP : Δ P x = 0)
    (hEul : ⟪∇ P x, x⟫_ℝ = p * P x) :
    Δ (fun y ↦ f ‖y‖ * ‖y‖ ^ (-p) * P y) x =
      (deriv (deriv f) ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1) * deriv f ‖x‖ / ‖x‖ -
        p * (p + (Module.finrank ℝ E : ℝ) - 2) / ‖x‖ ^ 2 * f ‖x‖) *
        (‖x‖ ^ (-p) * P x) := by
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf_comp : ContDiffAt ℝ 2 (fun y : E ↦ f ‖y‖) x := hf.comp x (contDiffAt_norm ℝ hx)
  have hrpow : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖ ^ (-p)) x :=
    (contDiffAt_norm ℝ hx).rpow_const_of_ne hx_norm.ne'
  let h : E → ℝ := fun y ↦ ‖y‖ ^ (-p) * P y
  have hh : ContDiffAt ℝ 2 h x := hrpow.mul hP
  have hfun : (fun y ↦ f ‖y‖ * ‖y‖ ^ (-p) * P y) = fun y ↦ f ‖y‖ * h y := by
    ext y; dsimp only [h]; ring
  rw [hfun, hf_comp.laplacian_fun_mul hh]
  have hΔf : Δ (fun y : E ↦ f ‖y‖) x =
      deriv (deriv f) ‖x‖ + ((Module.finrank ℝ E : ℝ) - 1) * deriv f ‖x‖ / ‖x‖ :=
    hf.laplacian_comp_norm hx
  have hf_deriv : HasDerivAt f (deriv f ‖x‖) ‖x‖ :=
    (hf.differentiableAt (by norm_num)).hasDerivAt
  have hgrad_f : ∇ (fun y : E ↦ f ‖y‖) x = (deriv f ‖x‖ * ‖x‖⁻¹) • x := by
    have hg := hf_deriv.comp_hasGradientAt (hasGradientAt_norm_of_ne hx)
    rw [← Function.comp_def f norm, hg.gradient, smul_smul]
  have hpow_sq : ‖x‖ ^ (-p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ (-p) := by
    rw [← Real.rpow_two ‖x‖, ← Real.rpow_add hx_norm]
    congr 1; ring
  have hpow_div : ‖x‖ ^ (-p - 2) = ‖x‖ ^ (-p) / ‖x‖ ^ 2 := by
    rw [← hpow_sq]; field_simp [hx_norm.ne']
  have hcross : ⟪∇ (fun y : E ↦ f ‖y‖) x, ∇ h x⟫_ℝ = 0 := by
    have hrpow_diff : DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ (-p)) x :=
      hrpow.differentiableAt (by norm_num)
    have hP_diff : DifferentiableAt ℝ P x := hP.differentiableAt (by norm_num)
    have hfh : fderiv ℝ h x x = 0 := by
      have hfm : fderiv ℝ h x =
          ‖x‖ ^ (-p) • fderiv ℝ P x + P x • fderiv ℝ (fun y : E ↦ ‖y‖ ^ (-p)) x :=
        fderiv_mul hrpow_diff hP_diff
      rw [hfm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← inner_gradient_left, hEul, TauCeti.fderiv_norm_rpow_of_ne (-p) hx,
        smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_self_eq_norm_sq, mul_assoc (-p), hpow_sq]
      ring
    rw [hgrad_f, real_inner_smul_left, real_inner_comm, inner_gradient_left, hfh, mul_zero]
  have hΔh : Δ h x =
      -(p * (p + (Module.finrank ℝ E : ℝ) - 2) / ‖x‖ ^ 2) * (‖x‖ ^ (-p) * P x) := by
    dsimp only [h]
    rw [hrpow.laplacian_fun_mul hP, hΔP, mul_zero, zero_add,
      (hasGradientAt_norm_rpow_of_ne (-p) hx).gradient,
      TauCeti.laplacian_norm_rpow_of_ne (-p) hx, real_inner_smul_left,
      real_inner_comm, hEul, hpow_div]
    ring
  rw [hΔf, hcross, hΔh]
  dsimp only [h]
  ring

/-- Three-dimensional separation-of-variables Laplacian identity on `EuclideanSpace ℝ (Fin 3)`:
for `x ≠ 0`, `f` `C^2` at `‖x‖`, and `P` `C^2` at `x` with `Δ P x = 0` and
`⟪∇ P x, x⟫_ℝ = (ℓ : ℝ) * P x`,
`Δ (fun y ↦ f ‖y‖ * ‖y‖ ^ (-(ℓ : ℝ)) * P y) x =
(f''(‖x‖) + 2 * f'(‖x‖) / ‖x‖ - (ℓ * (ℓ + 1)) / ‖x‖^2 * f(‖x‖)) * (‖x‖ ^ (-ℓ) * P x)`. -/
theorem laplacian_radial_mul_homog
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) (ℓ : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f ‖x‖) {P : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hP : ContDiffAt ℝ 2 P x) (hΔP : Δ P x = 0) (hEul : ⟪∇ P x, x⟫_ℝ = (ℓ : ℝ) * P x) :
    Δ (fun y ↦ f ‖y‖ * ‖y‖ ^ (-(ℓ : ℝ)) * P y) x =
      (deriv (deriv f) ‖x‖ + 2 * deriv f ‖x‖ / ‖x‖ -
        ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / ‖x‖ ^ 2 * f ‖x‖) *
        (‖x‖ ^ (-(ℓ : ℝ)) * P x) := by
  have h := laplacian_radial_mul_homog_of_finrank hx (ℓ : ℝ) hf hP hΔP hEul
  rw [finrank_euclideanSpace_fin] at h
  norm_num at h
  simpa [show ((ℓ : ℝ) + 3 - 2) = (ℓ : ℝ) + 1 by ring] using h

/-- Reduction of the three-dimensional screened Helmholtz equation `-Δ u x + κ^2 * u x = 0` for
`u y = f ‖y - x₀‖ * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)` (`x ≠ x₀`) to the modified spherical Bessel
radial ODE at `r = ‖x - x₀‖`. -/
theorem screenedPoisson_radial_mul_homog
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) (ℓ : ℕ) (κ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f ‖x - x₀‖) {P : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hP : ContDiffAt ℝ 2 P (x - x₀)) (hΔP : Δ P (x - x₀) = 0)
    (hEul : ⟪∇ P (x - x₀), x - x₀⟫_ℝ = (ℓ : ℝ) * P (x - x₀))
    (hode : ‖x - x₀‖ ^ 2 * deriv (deriv f) ‖x - x₀‖ + 2 * ‖x - x₀‖ * deriv f ‖x - x₀‖ -
      (κ ^ 2 * ‖x - x₀‖ ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * f ‖x - x₀‖ = 0) :
    -Δ (fun y ↦ f ‖y - x₀‖ * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)) x +
      κ ^ 2 * (f ‖x - x₀‖ * ‖x - x₀‖ ^ (-(ℓ : ℝ)) * P (x - x₀)) = 0 := by
  have hz : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
  have hznorm : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ f ‖z‖ * ‖z‖ ^ (-(ℓ : ℝ)) * P z
  have htrans : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      f ‖y - x₀‖ * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)) = fun y ↦ v (y + (-x₀)) := by
    ext y; simp [v, sub_eq_add_neg]
  rw [htrans, TauCeti.laplacian_comp_add_right v (-x₀)]
  dsimp only [v]
  rw [← sub_eq_add_neg, laplacian_radial_mul_homog hz ℓ hf hP hΔP hEul]
  have hrad : deriv (deriv f) ‖x - x₀‖ + 2 * deriv f ‖x - x₀‖ / ‖x - x₀‖ -
      ((ℓ : ℝ) * ((ℓ : ℝ) + 1)) / ‖x - x₀‖ ^ 2 * f ‖x - x₀‖ = κ ^ 2 * f ‖x - x₀‖ := by
    field_simp [hznorm] at hode ⊢
    linarith
  rw [hrad]
  ring

/-! ### Instantiations for `modSphericalBesselI`, `modSphericalBesselK`, and the Yukawa kernel -/

private lemma contDiffAt_comp_mul_left {R : ℝ → ℝ} {κ r : ℝ} (hR : ContDiffAt ℝ 2 R (κ * r)) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ R (κ * s)) r :=
  hR.comp r (contDiffAt_const.mul contDiffAt_id)

private lemma rescaled_modSphericalBessel_ode {R : ℝ → ℝ} {κ r : ℝ} {ℓ : ℕ}
    (hR : ContDiffAt ℝ 2 R (κ * r))
    (hode : (κ * r) ^ 2 * deriv (deriv R) (κ * r) + 2 * (κ * r) * deriv R (κ * r) -
      ((κ * r) ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * R (κ * r) = 0) :
    r ^ 2 * deriv (deriv (fun s : ℝ ↦ R (κ * s))) r +
      2 * r * deriv (fun s : ℝ ↦ R (κ * s)) r -
      (κ ^ 2 * r ^ 2 + (ℓ : ℝ) * ((ℓ : ℝ) + 1)) * R (κ * r) = 0 := by
  have hd_ev : deriv (fun s : ℝ ↦ R (κ * s)) =ᶠ[𝓝 r] fun s ↦ κ * deriv R (κ * s) := by
    have hdiff : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ R (κ * s) :=
      ((continuousAt_const.mul continuousAt_id).eventually
        (hR.eventually (by simp))).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    filter_upwards [hdiff] with s hs
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ s := by
      simpa using (hasDerivAt_id' s).const_mul κ
    simpa [Function.comp_def, mul_comm] using (hs.hasDerivAt.comp s hmul).deriv
  have hd1 : deriv (fun s : ℝ ↦ R (κ * s)) r = κ * deriv R (κ * r) := hd_ev.eq_of_nhds
  have hdR' : DifferentiableAt ℝ (deriv R) (κ * r) :=
    (hR.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd2 : deriv (deriv (fun s : ℝ ↦ R (κ * s))) r = κ ^ 2 * deriv (deriv R) (κ * r) := by
    have hmul : HasDerivAt (fun t : ℝ ↦ κ * t) κ r := by
      simpa using (hasDerivAt_id' r).const_mul κ
    have h2 : HasDerivAt (fun s : ℝ ↦ κ * deriv R (κ * s))
        (κ * (deriv (deriv R) (κ * r) * κ)) r :=
      (hdR'.hasDerivAt.comp r hmul).const_mul κ
    rw [hd_ev.deriv_eq, h2.deriv]
    ring
  rw [hd1, hd2]
  linear_combination hode

/-- Exact screened Helmholtz equation `-Δ u x + κ^2 * u x = 0` for the interior multipole mode
`u y = Real.modSphericalBesselI ℓ (κ * ‖y - x₀‖) * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)` on
`EuclideanSpace ℝ (Fin 3)` for all `x ≠ x₀` and all `κ : ℝ`. -/
theorem screenedPoisson_modSphericalBesselI_mul_homog
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) (ℓ : ℕ) (κ : ℝ)
    {P : EuclideanSpace ℝ (Fin 3) → ℝ} (hP : ContDiffAt ℝ 2 P (x - x₀))
    (hΔP : Δ P (x - x₀) = 0) (hEul : ⟪∇ P (x - x₀), x - x₀⟫_ℝ = (ℓ : ℝ) * P (x - x₀)) :
    -Δ (fun y ↦ Real.modSphericalBesselI ℓ (κ * ‖y - x₀‖) *
        ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)) x +
      κ ^ 2 * (Real.modSphericalBesselI ℓ (κ * ‖x - x₀‖) *
        ‖x - x₀‖ ^ (-(ℓ : ℝ)) * P (x - x₀)) = 0 := by
  have hR : ContDiffAt ℝ 2 (Real.modSphericalBesselI ℓ) (κ * ‖x - x₀‖) :=
    ((Real.contDiff_modSphericalBesselI ℓ).contDiffAt).of_le (by simp)
  exact screenedPoisson_radial_mul_homog hx ℓ κ (contDiffAt_comp_mul_left hR) hP hΔP hEul
    (rescaled_modSphericalBessel_ode hR
      (Real.sq_mul_deriv_deriv_modSphericalBesselI_sub ℓ (κ * ‖x - x₀‖)))

/-- Exact screened Helmholtz equation `-Δ u x + κ^2 * u x = 0` for the exterior multipole mode
`u y = Real.modSphericalBesselK ℓ (κ * ‖y - x₀‖) * ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)` on
`EuclideanSpace ℝ (Fin 3)` for `x ≠ x₀` and `0 < κ`. -/
theorem screenedPoisson_modSphericalBesselK_mul_homog
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) (ℓ : ℕ) {κ : ℝ} (hκ : 0 < κ)
    {P : EuclideanSpace ℝ (Fin 3) → ℝ} (hP : ContDiffAt ℝ 2 P (x - x₀))
    (hΔP : Δ P (x - x₀) = 0) (hEul : ⟪∇ P (x - x₀), x - x₀⟫_ℝ = (ℓ : ℝ) * P (x - x₀)) :
    -Δ (fun y ↦ Real.modSphericalBesselK ℓ (κ * ‖y - x₀‖) *
        ‖y - x₀‖ ^ (-(ℓ : ℝ)) * P (y - x₀)) x +
      κ ^ 2 * (Real.modSphericalBesselK ℓ (κ * ‖x - x₀‖) *
        ‖x - x₀‖ ^ (-(ℓ : ℝ)) * P (x - x₀)) = 0 := by
  have hr : 0 < κ * ‖x - x₀‖ := mul_pos hκ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hR : ContDiffAt ℝ 2 (Real.modSphericalBesselK ℓ) (κ * ‖x - x₀‖) :=
    (((Real.contDiffOn_modSphericalBesselK_Ioi ℓ).contDiffAt
      (isOpen_Ioi.mem_nhds hr)).of_le (by simp))
  exact screenedPoisson_radial_mul_homog hx ℓ κ (contDiffAt_comp_mul_left hR) hP hΔP hEul
    (rescaled_modSphericalBessel_ode hR
      (Real.sq_mul_deriv_deriv_modSphericalBesselK_sub ℓ hr))

/-- Monopole (`ℓ = 0`, `P = 1`) screened Helmholtz identity for `y ↦ k_0(κ * ‖y - x₀‖)` when
`x ≠ x₀` and `0 < κ`. -/
theorem screenedPoisson_modSphericalBesselK_zero
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) {κ : ℝ} (hκ : 0 < κ) :
    -Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.modSphericalBesselK 0 (κ * ‖y - x₀‖)) x +
      κ ^ 2 * Real.modSphericalBesselK 0 (κ * ‖x - x₀‖) = 0 := by
  have h := screenedPoisson_modSphericalBesselK_mul_homog hx 0 hκ
    (P := fun _ ↦ (1 : ℝ)) contDiffAt_const (by simp) (by simp)
  simpa using h

/-- Exact screened Helmholtz equation `-Δ u x + κ^2 * u x = 0` for the three-dimensional Yukawa
kernel `u y = Real.exp (-κ * ‖y - x₀‖) / ‖y - x₀‖` at every `x ≠ x₀` and every `κ : ℝ`. -/
theorem screenedPoisson_yukawa
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) (κ : ℝ) :
    -Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-κ * ‖y - x₀‖) / ‖y - x₀‖) x +
      κ ^ 2 * (Real.exp (-κ * ‖x - x₀‖) / ‖x - x₀‖) = 0 := by
  let f : ℝ → ℝ := fun r ↦ Real.exp (-κ * r) / r
  have hr_pos : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hf_cd : ContDiffAt ℝ 2 f ‖x - x₀‖ :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt.div
      contDiffAt_id hr_pos.ne'
  have hd1 : ∀ {r : ℝ}, r ≠ 0 →
      HasDerivAt f ((-κ * r - 1) * Real.exp (-κ * r) / r ^ 2) r := fun {r} hr ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (-κ * Real.exp (-κ * r)) r := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -κ * t) (-κ) r := by
        simpa only [id, mul_one] using (hasDerivAt_id' r).const_mul (-κ)
      exact (hlin.exp).congr_deriv (by ring)
    exact (hexp.div (hasDerivAt_id' r) hr).congr_deriv (by field_simp [hr])
  have hd2 : HasDerivAt (deriv f)
      ((κ ^ 2 * ‖x - x₀‖ ^ 2 + 2 * κ * ‖x - x₀‖ + 2) *
        Real.exp (-κ * ‖x - x₀‖) / ‖x - x₀‖ ^ 3) ‖x - x₀‖ := by
    have hev : deriv f =ᶠ[𝓝 ‖x - x₀‖]
        fun r ↦ (-κ * r - 1) * Real.exp (-κ * r) / r ^ 2 := by
      filter_upwards [eventually_ne_nhds hr_pos.ne'] with r hr using (hd1 hr).deriv
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-κ * t)) (-κ * Real.exp (-κ * ‖x - x₀‖))
        ‖x - x₀‖ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -κ * t) (-κ) ‖x - x₀‖ := by
        simpa only [id, mul_one] using (hasDerivAt_id' ‖x - x₀‖).const_mul (-κ)
      exact (hlin.exp).congr_deriv (by ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ -κ * t - 1) (-κ) ‖x - x₀‖ := by
      simpa only [id, mul_one] using ((hasDerivAt_id' ‖x - x₀‖).const_mul (-κ)).sub_const 1
    have hnum : HasDerivAt (fun t : ℝ ↦ (-κ * t - 1) * Real.exp (-κ * t))
        (κ ^ 2 * ‖x - x₀‖ * Real.exp (-κ * ‖x - x₀‖)) ‖x - x₀‖ :=
      (hlin.mul hexp).congr_deriv (by ring)
    refine ((hnum.div (hasDerivAt_pow 2 ‖x - x₀‖)
      (pow_ne_zero 2 hr_pos.ne')).congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hr_pos.ne']
    ring
  have hode : ‖x - x₀‖ ^ 2 * deriv (deriv f) ‖x - x₀‖ + 2 * ‖x - x₀‖ * deriv f ‖x - x₀‖ -
      (κ ^ 2 * ‖x - x₀‖ ^ 2 + ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1)) * f ‖x - x₀‖ = 0 := by
    rw [hd2.deriv, (hd1 hr_pos.ne').deriv]
    dsimp only [f]
    field_simp [hr_pos.ne']
    ring
  have h := screenedPoisson_radial_mul_homog hx 0 κ hf_cd
    (P := fun _ ↦ (1 : ℝ)) contDiffAt_const (by simp) (by simp) hode
  simpa [f] using h

private lemma linear_harm_hyp (a z : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, y⟫_ℝ) z ∧
      Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, y⟫_ℝ) z = 0 ∧
      ⟪∇ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, y⟫_ℝ) z, z⟫_ℝ =
        ((1 : ℕ) : ℝ) * ⟪a, z⟫_ℝ := by
  have hfd : ∀ y : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, w⟫_ℝ) (toDual ℝ _ a) y :=
    fun y ↦ (toDual ℝ (EuclideanSpace ℝ (Fin 3)) a).hasFDerivAt
  refine ⟨(toDual ℝ (EuclideanSpace ℝ (Fin 3)) a).contDiff.contDiffAt, ?_, ?_⟩
  · rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪a, y⟫_ℝ)) z]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, funext fun y ↦ (hfd y).fderiv]
    simp
  · rw [(hasGradientAt_iff_hasFDerivAt.mpr (hfd z)).gradient, Nat.cast_one, one_mul]

/-- Non-radial dipole (`ℓ = 1`) screened Helmholtz witness for `Real.modSphericalBesselI 1`
with direction vector `a : EuclideanSpace ℝ (Fin 3)`. -/
theorem screenedPoisson_modSphericalBesselI_dipole (a : EuclideanSpace ℝ (Fin 3))
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) (κ : ℝ) :
    -Δ (fun y ↦ Real.modSphericalBesselI 1 (κ * ‖y - x₀‖) *
        ‖y - x₀‖ ^ (-1 : ℝ) * ⟪a, y - x₀⟫_ℝ) x +
      κ ^ 2 * (Real.modSphericalBesselI 1 (κ * ‖x - x₀‖) *
        ‖x - x₀‖ ^ (-1 : ℝ) * ⟪a, x - x₀⟫_ℝ) = 0 := by
  obtain ⟨hP, hΔP, hEul⟩ := linear_harm_hyp a (x - x₀)
  simpa using screenedPoisson_modSphericalBesselI_mul_homog hx 1 κ hP hΔP hEul

/-- Non-radial dipole (`ℓ = 1`) screened Helmholtz witness for `Real.modSphericalBesselK 1`
with direction vector `a : EuclideanSpace ℝ (Fin 3)` and `0 < κ`. -/
theorem screenedPoisson_modSphericalBesselK_dipole (a : EuclideanSpace ℝ (Fin 3))
    {x₀ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ x₀) {κ : ℝ} (hκ : 0 < κ) :
    -Δ (fun y ↦ Real.modSphericalBesselK 1 (κ * ‖y - x₀‖) *
        ‖y - x₀‖ ^ (-1 : ℝ) * ⟪a, y - x₀⟫_ℝ) x +
      κ ^ 2 * (Real.modSphericalBesselK 1 (κ * ‖x - x₀‖) *
        ‖x - x₀‖ ^ (-1 : ℝ) * ⟪a, x - x₀⟫_ℝ) = 0 := by
  obtain ⟨hP, hΔP, hEul⟩ := linear_harm_hyp a (x - x₀)
  simpa using screenedPoisson_modSphericalBesselK_mul_homog hx 1 hκ hP hΔP hEul

end InnerProductSpace

end

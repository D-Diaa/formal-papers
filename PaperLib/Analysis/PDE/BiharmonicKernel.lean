module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log

/-!
# Planar Biharmonic Fundamental Solution

Radial calculus, global `C¹` regularity, exact pointwise Laplacian, punctured biharmonicity, radial
flux identity, and distributional fundamental-solution theorem (`Δ² K = δ₀`) for the planar
biharmonic kernel `K(z) = (‖z‖ ^ 2 / (8 * π)) * log ‖z‖` on `ℂ`, bridged isometrically to
`EuclideanSpace ℝ (Fin 2)` (matching `Δ (Δ φ)`, definitionally `TauCeti.PDE.biharmonic φ`) and
`ℝ × ℝ`.

The distributional identity `Δ² K = δ₀` is proved by smooth regularization
`K_t(z) = (16π)⁻¹ (‖z‖² + t) log (‖z‖² + t)`, Green's second identity for `C²` functions,
dominated convergence as `t → 0⁺` via `TauCeti.locallyIntegrable_log_norm`, and reduction to
`TauCeti.integral_laplacian_mul_planarNewtonianKernel` (`-Δ G = δ₀`).

## Main declarations

- `radialLaplacian2D`, `biharmonicRadialKernel`, `hasDerivAt_biharmonicRadialKernel`,
  `hasDerivAt_biharmonicRadialKernel_zero`, `radialLaplacian2D_biharmonicRadialKernel`,
  `mul_deriv_radialLaplacian2D_biharmonicRadialKernel`, `radialLaplacian2D_add_sq_const`,
  `mul_deriv_radialLaplacian2D_add_sq_const`: 1D radial calculus and flux invariance.
- `planarBiharmonicKernel`, `biharmonicKernelEuclid`, `biharmonicKernelProd`: fundamental solution
  on `ℂ`, `EuclideanSpace ℝ (Fin 2)`, and `ℝ × ℝ` with isometric bridge lemmas.
- `continuous_planarBiharmonicKernel`, `contDiffAt_planarBiharmonicKernel`,
  `hasFDerivAt_planarBiharmonicKernel`, `gradient_planarBiharmonicKernel`,
  `laplacian_planarBiharmonicKernel`, `laplacian_planarBiharmonicKernel_eq_neg_newtonian`,
  `laplacian_laplacian_planarBiharmonicKernel`, `mul_fderiv_laplacian_planarBiharmonicKernel`:
  regularity, gradient, Laplacian bridge to `TauCeti.planarNewtonianKernel`, and radial flux.
- `integrable_planarBiharmonicKernel_mul_laplacian_laplacian`,
  `integral_planarBiharmonicKernel_mul_laplacian_laplacian`,
  `integral_planarBiharmonicKernel_sub_mul_laplacian_laplacian`,
  `integral_planarBiharmonicKernel_add_sq_const_mul_laplacian_laplacian`,
  `setIntegral_planarBiharmonicKernel_mul_laplacian_laplacian`,
  `integral_biharmonicKernelEuclid_mul_laplacian_laplacian`,
  `setIntegral_biharmonicKernelEuclid_mul_laplacian_laplacian`,
  `integral_biharmonicKernelProd_mul_laplacian_laplacian`: distributional `Δ² K = δ₀` theorems.
- `planarBiharmonicKernel_two_pos`, `planarBiharmonicKernel_half_neg`,
  `radial_flux_at_zero_ne_one`: sign and boundary-guard witnesses.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1D Radial Differential Operators and Biharmonic Kernel -/

section RadialOperators

/-- Two-dimensional radial Laplacian `g''(r) + g'(r) / r` of a profile `g : ℝ → ℝ`.
Division by `0` defaults to `0` in Lean, so theorems guard `r ≠ 0` explicitly. -/
def radialLaplacian2D (g : ℝ → ℝ) (r : ℝ) : ℝ := deriv (deriv g) r + deriv g r / r

theorem radialLaplacian2D_def (g : ℝ → ℝ) (r : ℝ) :
    radialLaplacian2D g r = deriv (deriv g) r + deriv g r / r := rfl

@[simp] theorem radialLaplacian2D_const (c r : ℝ) :
    radialLaplacian2D (fun _ ↦ c) r = 0 := by simp [radialLaplacian2D]

/-- Additivity of `radialLaplacian2D` for `C²` radial profiles at `r`. -/
theorem radialLaplacian2D_add {g h : ℝ → ℝ} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) (hh : ContDiffAt ℝ 2 h r) :
    radialLaplacian2D (fun t ↦ g t + h t) r = radialLaplacian2D g r + radialLaplacian2D h r := by
  have hsum : deriv (fun t ↦ g t + h t) =ᶠ[𝓝 r] fun t ↦ deriv g t + deriv h t := by
    filter_upwards [hg.eventually (by simp), hh.eventually (by simp)] with _ hgt hht
    exact deriv_fun_add (hgt.differentiableAt (by norm_num)) (hht.differentiableAt (by norm_num))
  rw [radialLaplacian2D_def, radialLaplacian2D_def, radialLaplacian2D_def, hsum.deriv_eq,
    hsum.self_of_nhds, deriv_fun_add
      ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
      ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))]; ring

/-- Homogeneity of `radialLaplacian2D` under constant scalar multiplication. -/
theorem radialLaplacian2D_const_mul {g : ℝ → ℝ} {r : ℝ} (c : ℝ) (hg : ContDiffAt ℝ 2 g r) :
    radialLaplacian2D (fun t ↦ c * g t) r = c * radialLaplacian2D g r := by
  have hmul : deriv (fun t ↦ c * g t) =ᶠ[𝓝 r] fun t ↦ c * deriv g t := by
    filter_upwards [hg.eventually (by simp)] with _ hgt
    exact deriv_const_mul c (hgt.differentiableAt (by norm_num))
  rw [radialLaplacian2D_def, radialLaplacian2D_def, hmul.deriv_eq, hmul.self_of_nhds,
    deriv_const_mul c ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  ring

/-- For `r ≠ 0`, the two-dimensional radial Laplacian of `t ↦ t ^ 2` equals `4`. -/
theorem radialLaplacian2D_sq {r : ℝ} (hr : r ≠ 0) : radialLaplacian2D (fun t ↦ t ^ 2) r = 4 := by
  rw [radialLaplacian2D_def, show deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t from
    funext fun _ ↦ by simp, show deriv (fun t : ℝ ↦ 2 * t) r = 2 by simp]
  field_simp; ring

/-- One-dimensional radial profile `r² / (8π) * log r` of the planar biharmonic fundamental
solution. Under Lean's convention `Real.log 0 = 0`, it equals `0` at `r = 0`. -/
def biharmonicRadialKernel (r : ℝ) : ℝ := r ^ 2 / (8 * Real.pi) * Real.log r

theorem biharmonicRadialKernel_def (r : ℝ) :
    biharmonicRadialKernel r = r ^ 2 / (8 * Real.pi) * Real.log r := rfl

@[simp, grind =] theorem biharmonicRadialKernel_zero : biharmonicRadialKernel 0 = 0 := by
  simp [biharmonicRadialKernel]

@[simp, grind =] theorem biharmonicRadialKernel_one : biharmonicRadialKernel 1 = 0 := by
  simp [biharmonicRadialKernel]

@[simp, grind =] theorem biharmonicRadialKernel_neg (r : ℝ) :
    biharmonicRadialKernel (-r) = biharmonicRadialKernel r := by simp [biharmonicRadialKernel]

/-- The radial biharmonic kernel `r ↦ r² / (8π) * log r` is globally continuous on `ℝ`. -/
theorem continuous_biharmonicRadialKernel : Continuous biharmonicRadialKernel := by
  rw [show biharmonicRadialKernel = fun r ↦ (r / (8 * Real.pi)) * (r * Real.log r) from
    funext fun r ↦ by simp only [biharmonicRadialKernel]; ring]
  exact (continuous_id.div_const _).mul Real.continuous_mul_log

/-- Away from the origin, the radial biharmonic kernel is `C^n` for every regularity order `n`. -/
theorem contDiffAt_biharmonicRadialKernel {n : WithTop ℕ∞} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n biharmonicRadialKernel r :=
  ((contDiffAt_id.pow 2).div_const _).mul (contDiffAt_id.log hr)

/-- Exact first derivative of `biharmonicRadialKernel` away from `0`:
`(d/dr) (r² / (8π) * log r) = (2 r log r + r) / (8π)`. -/
theorem hasDerivAt_biharmonicRadialKernel {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt biharmonicRadialKernel ((2 * r * Real.log r + r) / (8 * Real.pi)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (8 * Real.pi)) (2 * r / (8 * Real.pi)) r := by
    simpa [pow_one] using (hasDerivAt_pow 2 r).div_const (8 * Real.pi)
  refine (h1.mul (Real.hasDerivAt_log hr)).congr_deriv ?_
  have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp

/-- At `r = 0`, `biharmonicRadialKernel` is differentiable with derivative `0`. -/
theorem hasDerivAt_biharmonicRadialKernel_zero : HasDerivAt biharmonicRadialKernel 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hlim : Tendsto (fun t : ℝ ↦ (8 * Real.pi)⁻¹ * (t * Real.log t)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.const_mul
      (8 * Real.pi)⁻¹).mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_mem_nhdsWithin.mono fun t (ht : t ≠ 0) ↦ ?_)
  dsimp only
  rw [zero_add, biharmonicRadialKernel_zero, sub_zero, smul_eq_mul, biharmonicRadialKernel_def]
  field_simp

/-- Global first derivative `deriv biharmonicRadialKernel r = (2 r log r + r) / (8π)` on all of `ℝ`.
-/
theorem deriv_biharmonicRadialKernel (r : ℝ) :
    deriv biharmonicRadialKernel r = (2 * r * Real.log r + r) / (8 * Real.pi) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hasDerivAt_biharmonicRadialKernel_zero.deriv
  · exact (hasDerivAt_biharmonicRadialKernel hr).deriv

/-- Exact second derivative of `biharmonicRadialKernel` away from `0`:
`(d²/dr²) (r² / (8π) * log r) = (2 log r + 3) / (8π)`. -/
theorem hasDerivAt_deriv_biharmonicRadialKernel {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv biharmonicRadialKernel) ((2 * Real.log r + 3) / (8 * Real.pi)) r := by
  rw [show deriv biharmonicRadialKernel = fun t ↦ (2 * t * Real.log t + t) / (8 * Real.pi) from
    funext deriv_biharmonicRadialKernel]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  refine (((h1.mul (Real.hasDerivAt_log hr)).add (hasDerivAt_id r)).div_const
    (8 * Real.pi)).congr_deriv ?_
  have hpi : (8 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Exact 2D radial Laplacian of `biharmonicRadialKernel` for `r ≠ 0`:
`Δ_r (r² / (8π) * log r) = (log r + 1) / (2π)`. -/
theorem radialLaplacian2D_biharmonicRadialKernel {r : ℝ} (hr : r ≠ 0) :
    radialLaplacian2D biharmonicRadialKernel r = (Real.log r + 1) / (2 * Real.pi) := by
  rw [radialLaplacian2D_def, (hasDerivAt_deriv_biharmonicRadialKernel hr).deriv,
    deriv_biharmonicRadialKernel r]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma mul_deriv_of_eq_log_shift {f : ℝ → ℝ} {c r : ℝ} (hr : r ≠ 0)
    (h : ∀ t ≠ 0, f t = (Real.log t + 1) / (2 * Real.pi) + c) :
    2 * Real.pi * r * deriv f r = 1 := by
  have hd : HasDerivAt (fun t : ℝ ↦ (Real.log t + 1) / (2 * Real.pi) + c)
      (1 / (2 * Real.pi * r)) r := by
    refine ((((Real.hasDerivAt_log hr).add_const (1 : ℝ)).div_const (2 * Real.pi)).add_const
      c).congr_deriv ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [(hd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hr) h)).deriv]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Punctured radial flux identity: `2π r (d/dr)(Δ_r K)(r) = 1` for every `r ≠ 0`. -/
theorem mul_deriv_radialLaplacian2D_biharmonicRadialKernel {r : ℝ} (hr : r ≠ 0) :
    2 * Real.pi * r * deriv (radialLaplacian2D biharmonicRadialKernel) r = 1 :=
  mul_deriv_of_eq_log_shift (c := 0) hr fun _ ht ↦ by
    rw [add_zero]; exact radialLaplacian2D_biharmonicRadialKernel ht

/-- Adding `c₁ r² + c₂` to `biharmonicRadialKernel` shifts its radial Laplacian by `4 c₁`
for every `r ≠ 0`. -/
theorem radialLaplacian2D_add_sq_const (c₁ c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    radialLaplacian2D (fun t ↦ biharmonicRadialKernel t + c₁ * t ^ 2 + c₂) r =
      (Real.log r + 1) / (2 * Real.pi) + 4 * c₁ := by
  have hk : ContDiffAt ℝ 2 biharmonicRadialKernel r := contDiffAt_biharmonicRadialKernel hr
  have hp : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) r := contDiffAt_id.pow 2
  have hsq : ContDiffAt ℝ 2 (fun t : ℝ ↦ c₁ * t ^ 2) r := contDiffAt_const.mul hp
  rw [radialLaplacian2D_add (hk.add hsq) contDiffAt_const, radialLaplacian2D_const, add_zero,
    radialLaplacian2D_add hk hsq, radialLaplacian2D_const_mul c₁ hp,
    radialLaplacian2D_biharmonicRadialKernel hr, radialLaplacian2D_sq hr]; ring

/-- Adding `c₁ r² + c₂` preserves the punctured radial flux `2π r (d/dr)(Δ_r g)(r) = 1` for `r ≠ 0`.
-/
theorem mul_deriv_radialLaplacian2D_add_sq_const (c₁ c₂ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    2 * Real.pi * r *
      deriv (radialLaplacian2D (fun t ↦ biharmonicRadialKernel t + c₁ * t ^ 2 + c₂)) r = 1 :=
  mul_deriv_of_eq_log_shift (c := 4 * c₁) hr fun _ ↦ radialLaplacian2D_add_sq_const c₁ c₂

end RadialOperators

/-! ### Planar Biharmonic Fundamental Solution on `ℂ`, `EuclideanSpace ℝ (Fin 2)`, and `ℝ × ℝ` -/

section PlanarKernel

private abbrev euclidToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The planar biharmonic fundamental solution `K(z) = (‖z‖² / (8π)) * log ‖z‖` on `ℂ`. -/
def planarBiharmonicKernel (z : ℂ) : ℝ := (‖z‖ ^ 2 / (8 * Real.pi)) * Real.log ‖z‖

theorem planarBiharmonicKernel_def (z : ℂ) :
    planarBiharmonicKernel z = (‖z‖ ^ 2 / (8 * Real.pi)) * Real.log ‖z‖ := rfl

/-- `planarBiharmonicKernel` is the radial pullback of `biharmonicRadialKernel`. -/
theorem planarBiharmonicKernel_eq_radial (z : ℂ) :
    planarBiharmonicKernel z = biharmonicRadialKernel ‖z‖ := rfl

/-- Equivalent squared-norm form `K(z) = (16π)⁻¹ (‖z‖² log (‖z‖²))`, valid on all of `ℂ`. -/
theorem planarBiharmonicKernel_eq_norm_sq (z : ℂ) :
    planarBiharmonicKernel z = (16 * Real.pi)⁻¹ * (‖z‖ ^ 2 * Real.log (‖z‖ ^ 2)) := by
  rw [planarBiharmonicKernel_def, Real.log_pow]; push_cast; ring

@[simp, grind =] theorem planarBiharmonicKernel_zero : planarBiharmonicKernel 0 = 0 := by
  simp [planarBiharmonicKernel]

@[simp, grind =] theorem planarBiharmonicKernel_one : planarBiharmonicKernel 1 = 0 := by
  simp [planarBiharmonicKernel]

@[simp, grind =] theorem planarBiharmonicKernel_neg (z : ℂ) :
    planarBiharmonicKernel (-z) = planarBiharmonicKernel z := by simp [planarBiharmonicKernel]

/-- `planarBiharmonicKernel` depends only on the norm of its argument. -/
theorem planarBiharmonicKernel_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    planarBiharmonicKernel z = planarBiharmonicKernel w := by
  rw [planarBiharmonicKernel_def, planarBiharmonicKernel_def, h]

/-- `planarBiharmonicKernel` is invariant under multiplication by a unit complex number. -/
theorem planarBiharmonicKernel_unit_mul {u z : ℂ} (hu : ‖u‖ = 1) :
    planarBiharmonicKernel (u * z) = planarBiharmonicKernel z := by
  simp [planarBiharmonicKernel, hu]

/-- Symmetry of the translated kernel: `K(z - a) = K(a - z)`. -/
theorem planarBiharmonicKernel_sub_comm (z a : ℂ) :
    planarBiharmonicKernel (z - a) = planarBiharmonicKernel (a - z) := by
  rw [← neg_sub a z, planarBiharmonicKernel_neg]

/-- The planar biharmonic fundamental solution on `EuclideanSpace ℝ (Fin 2)`. -/
def biharmonicKernelEuclid (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖x‖ ^ 2 / (8 * Real.pi)) * Real.log ‖x‖

theorem biharmonicKernelEuclid_def (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonicKernelEuclid x = (‖x‖ ^ 2 / (8 * Real.pi)) * Real.log ‖x‖ := rfl

@[simp, grind =] theorem biharmonicKernelEuclid_zero : biharmonicKernelEuclid 0 = 0 := by
  simp [biharmonicKernelEuclid]

@[simp, grind =] theorem biharmonicKernelEuclid_neg (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonicKernelEuclid (-x) = biharmonicKernelEuclid x := by simp [biharmonicKernelEuclid]

/-- Isometric bridge between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
theorem biharmonicKernelEuclid_eq_planar (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonicKernelEuclid x =
      planarBiharmonicKernel (Complex.orthonormalBasisOneI.repr.symm x) := by
  rw [biharmonicKernelEuclid_def, planarBiharmonicKernel_def, LinearIsometryEquiv.norm_map]

/-- Inverse isometric bridge between `ℂ` and `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarBiharmonicKernel_eq_euclid (z : ℂ) :
    planarBiharmonicKernel z = biharmonicKernelEuclid (Complex.orthonormalBasisOneI.repr z) := by
  rw [planarBiharmonicKernel_def, biharmonicKernelEuclid_def, LinearIsometryEquiv.norm_map]

/-- The planar biharmonic fundamental solution on `ℝ × ℝ`, using the Euclidean squared norm
`p.1 ^ 2 + p.2 ^ 2` (avoiding the product sup-norm). -/
def biharmonicKernelProd (p : ℝ × ℝ) : ℝ :=
  ((p.1 ^ 2 + p.2 ^ 2) / (16 * Real.pi)) * Real.log (p.1 ^ 2 + p.2 ^ 2)

theorem biharmonicKernelProd_def (p : ℝ × ℝ) :
    biharmonicKernelProd p =
      ((p.1 ^ 2 + p.2 ^ 2) / (16 * Real.pi)) * Real.log (p.1 ^ 2 + p.2 ^ 2) := rfl

@[simp, grind =] theorem biharmonicKernelProd_zero : biharmonicKernelProd 0 = 0 := by
  simp [biharmonicKernelProd]

/-- Coordinate bridge between `biharmonicKernelProd` and `planarBiharmonicKernel`. -/
theorem biharmonicKernelProd_of_complex (z : ℂ) :
    biharmonicKernelProd (z.re, z.im) = planarBiharmonicKernel z := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [biharmonicKernelProd_def, planarBiharmonicKernel_eq_norm_sq, hnorm]; ring

/-- Bridge along `Complex.measurableEquivRealProd : ℂ ≃ᵐ ℝ × ℝ`. -/
theorem biharmonicKernelProd_measurableEquivRealProd (z : ℂ) :
    biharmonicKernelProd (Complex.measurableEquivRealProd z) = planarBiharmonicKernel z :=
  biharmonicKernelProd_of_complex z

/-- Coordinate bridge between `biharmonicKernelProd` and `biharmonicKernelEuclid`. -/
theorem biharmonicKernelProd_of_euclid (x : EuclideanSpace ℝ (Fin 2)) :
    biharmonicKernelProd (x 0, x 1) = biharmonicKernelEuclid x := by
  have hnorm : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [biharmonicKernelProd_def, biharmonicKernelEuclid_def, hnorm, Real.log_pow]; push_cast; ring

/-- `planarBiharmonicKernel` is globally continuous on `ℂ`. -/
theorem continuous_planarBiharmonicKernel : Continuous planarBiharmonicKernel :=
  continuous_biharmonicRadialKernel.comp continuous_norm

/-- `biharmonicKernelEuclid` is globally continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_biharmonicKernelEuclid : Continuous biharmonicKernelEuclid :=
  continuous_biharmonicRadialKernel.comp continuous_norm

/-- `biharmonicKernelProd` is globally continuous on `ℝ × ℝ`. -/
theorem continuous_biharmonicKernelProd : Continuous biharmonicKernelProd := by
  rw [show biharmonicKernelProd =
    fun p : ℝ × ℝ ↦ (16 * Real.pi)⁻¹ * ((p.1 ^ 2 + p.2 ^ 2) * Real.log (p.1 ^ 2 + p.2 ^ 2)) from
    funext fun p ↦ by simp only [biharmonicKernelProd]; ring]
  exact continuous_const.mul
    (Real.continuous_mul_log.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))

/-- Away from the origin, `planarBiharmonicKernel` is `C^n` for every regularity order `n`. -/
theorem contDiffAt_planarBiharmonicKernel {n : WithTop ℕ∞} {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ n planarBiharmonicKernel z :=
  (contDiffAt_biharmonicRadialKernel (norm_ne_zero_iff.mpr hz)).comp z (contDiffAt_id.norm ℝ hz)

/-- Global Fréchet differentiability of `planarBiharmonicKernel` at EVERY point `z : ℂ`, including
the origin where the derivative vanishes: `D K(z) = (8π)⁻¹ (2 log ‖z‖ + 1) • ⟪z, ·⟫`. -/
theorem hasFDerivAt_planarBiharmonicKernel (z : ℂ) :
    HasFDerivAt planarBiharmonicKernel
      (((8 * Real.pi)⁻¹ * (2 * Real.log ‖z‖ + 1)) • innerSL ℝ z) z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [norm_zero, Real.log_zero, mul_zero, zero_add, mul_one, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hcont : ContinuousAt (fun w : ℂ ↦ (8 * Real.pi)⁻¹ * |‖w‖ * Real.log ‖w‖|) 0 :=
      (continuous_const.mul (Real.continuous_mul_log.abs.comp continuous_norm)).continuousAt
    have hval : (8 * Real.pi)⁻¹ * |‖(0 : ℂ)‖ * Real.log ‖(0 : ℂ)‖| = 0 := by simp
    filter_upwards [hcont.tendsto.eventually (Iio_mem_nhds (by rwa [hval]))] with w hw
    simp only [zero_add, planarBiharmonicKernel_zero, sub_zero, zero_apply, Real.norm_eq_abs]
    rw [planarBiharmonicKernel_def, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (norm_nonneg w), abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi)]
    calc ‖w‖ ^ 2 / (8 * Real.pi) * |Real.log ‖w‖|
        = (8 * Real.pi)⁻¹ * |‖w‖ * Real.log ‖w‖| * ‖w‖ := by
          rw [abs_mul, abs_of_nonneg (norm_nonneg w)]; ring
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg w)
  · have hs : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hF : HasDerivAt (fun s : ℝ ↦ (16 * Real.pi)⁻¹ * (s * Real.log s))
        ((16 * Real.pi)⁻¹ * (Real.log (‖z‖ ^ 2) + 1)) (‖z‖ ^ 2) := by
      refine (((hasDerivAt_id (‖z‖ ^ 2)).mul (Real.hasDerivAt_log hs)).const_mul _).congr_deriv ?_
      simp only [id_eq]; field_simp
    have hcomp := hF.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rw [show (fun s : ℝ ↦ (16 * Real.pi)⁻¹ * (s * Real.log s)) ∘ (fun w : ℂ ↦ ‖w‖ ^ 2) =
      planarBiharmonicKernel from funext fun w ↦ (planarBiharmonicKernel_eq_norm_sq w).symm]
      at hcomp
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      Real.log_pow]
    ring

/-- At the origin, `planarBiharmonicKernel` has zero Fréchet derivative. -/
theorem hasFDerivAt_planarBiharmonicKernel_zero :
    HasFDerivAt planarBiharmonicKernel (0 : ℂ →L[ℝ] ℝ) 0 := by
  simpa using hasFDerivAt_planarBiharmonicKernel 0

/-- Explicit gradient formula everywhere on `ℂ`: `∇ K(z) = (8π)⁻¹ (2 log ‖z‖ + 1) • z`. -/
theorem gradient_planarBiharmonicKernel (z : ℂ) :
    ∇ planarBiharmonicKernel z = ((8 * Real.pi)⁻¹ * (2 * Real.log ‖z‖ + 1)) • z := by
  apply ext_inner_right ℝ; intro v
  rw [inner_gradient_left, (hasFDerivAt_planarBiharmonicKernel z).fderiv, smul_apply,
    innerSL_apply_apply, inner_smul_left]
  simp [smul_eq_mul]

private lemma laplacian_mul_log_norm_sq_add {t : ℝ} {z : ℂ} (hpos : ‖z‖ ^ 2 + t ≠ 0) :
    Δ (fun w : ℂ ↦ (16 * Real.pi)⁻¹ * ((‖w‖ ^ 2 + t) * Real.log (‖w‖ ^ 2 + t))) z =
      (4 * Real.pi)⁻¹ * (Real.log (‖z‖ ^ 2 + t) + 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t)) := by
  let F : ℝ → ℝ := fun s ↦ (16 * Real.pi)⁻¹ * ((s + t) * Real.log (s + t))
  let q : ℂ → ℝ := fun w ↦ ‖w‖ ^ 2
  have hF_cd : ContDiffAt ℝ 2 F (q z) :=
    contDiffAt_const.mul ((contDiffAt_id.add contDiffAt_const).mul
      ((contDiffAt_id.add contDiffAt_const).log hpos))
  have hF1 (s : ℝ) (hst : s + t ≠ 0) :
      HasDerivAt F ((16 * Real.pi)⁻¹ * (Real.log (s + t) + 1)) s := by
    have hsh : HasDerivAt (fun u : ℝ ↦ u + t) 1 s := (hasDerivAt_id s).add_const t
    refine ((hsh.mul (hsh.log hst)).const_mul (16 * Real.pi)⁻¹).congr_deriv ?_; field_simp
  have hF1_eq : deriv F =ᶠ[𝓝 (‖z‖ ^ 2)] fun s ↦ (16 * Real.pi)⁻¹ * (Real.log (s + t) + 1) :=
    Filter.eventually_of_mem
      ((isOpen_ne.preimage (continuous_id.add continuous_const)).mem_nhds hpos)
      fun s hs ↦ (hF1 s hs).deriv
  have hF2 : HasDerivAt (deriv F) ((16 * Real.pi)⁻¹ * (‖z‖ ^ 2 + t)⁻¹) (‖z‖ ^ 2) := by
    have hsh : HasDerivAt (fun u : ℝ ↦ u + t) 1 (‖z‖ ^ 2) := (hasDerivAt_id _).add_const t
    simpa using (((hsh.log hpos).add_const (1 : ℝ)).const_mul
      (16 * Real.pi)⁻¹).congr_of_eventuallyEq hF1_eq
  have hgradq : ∇ q z = (2 : ℝ) • z := by
    apply ext_inner_right ℝ; intro v
    rw [inner_gradient_left, (hasStrictFDerivAt_norm_sq z).hasFDerivAt.fderiv]
    simp [Complex.inner]; ring
  have hΔq : Δ q z = 4 := by
    change Δ (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4
    rw [TauCeti.laplacian_norm_sq, Complex.finrank_real_complex]; norm_num
  change Δ (F ∘ q) z = _
  rw [hF_cd.laplacian_comp (contDiff_id.norm_sq ℝ).contDiffAt]
  change deriv (deriv F) (‖z‖ ^ 2) * ‖∇ q z‖ ^ 2 + deriv F (‖z‖ ^ 2) * Δ q z = _
  rw [hF2.deriv, (hF1 (‖z‖ ^ 2) hpos).deriv, hgradq, norm_smul,
    Real.norm_of_nonneg (by positivity), hΔq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- Exact pointwise Laplacian of `planarBiharmonicKernel` away from the origin:
`Δ K(z) = (log ‖z‖ + 1) / (2π)`. -/
theorem laplacian_planarBiharmonicKernel {z : ℂ} (hz : z ≠ 0) :
    Δ planarBiharmonicKernel z = (Real.log ‖z‖ + 1) / (2 * Real.pi) := by
  rw [show planarBiharmonicKernel =
      fun w : ℂ ↦ (16 * Real.pi)⁻¹ * ((‖w‖ ^ 2 + 0) * Real.log (‖w‖ ^ 2 + 0)) from
      funext fun w ↦ by simpa only [add_zero] using planarBiharmonicKernel_eq_norm_sq w,
    laplacian_mul_log_norm_sq_add (by simpa using hz), add_zero, div_self (by simpa using hz),
    Real.log_pow]
  push_cast; ring

/-- Away from the origin, `Δ K(z) = -G(z) + (2π)⁻¹`, where `G` is `TauCeti.planarNewtonianKernel`.
-/
theorem laplacian_planarBiharmonicKernel_eq_neg_newtonian {z : ℂ} (hz : z ≠ 0) :
    Δ planarBiharmonicKernel z = -TauCeti.planarNewtonianKernel z + (2 * Real.pi)⁻¹ := by
  rw [laplacian_planarBiharmonicKernel hz, TauCeti.planarNewtonianKernel_def]; ring

/-- `planarBiharmonicKernel` is biharmonic pointwise away from the origin: `Δ² K(z) = 0`. -/
theorem laplacian_laplacian_planarBiharmonicKernel {z : ℂ} (hz : z ≠ 0) :
    Δ (Δ planarBiharmonicKernel) z = 0 := by
  have hev : Δ planarBiharmonicKernel =ᶠ[𝓝 z]
      fun w ↦ -TauCeti.planarNewtonianKernel w + (2 * Real.pi)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ ↦
      laplacian_planarBiharmonicKernel_eq_neg_newtonian
  rw [(laplacian_congr_nhds hev).self_of_nhds]
  exact ((TauCeti.harmonicAt_planarNewtonianKernel hz).neg.add
    (harmonicAt_const (2 * Real.pi)⁻¹)).2.self_of_nhds

/-- Punctured radial flux identity for `Δ planarBiharmonicKernel`:
`2π * fderiv ℝ (Δ K) z z = 1` for every `z ≠ 0`. -/
theorem mul_fderiv_laplacian_planarBiharmonicKernel {z : ℂ} (hz : z ≠ 0) :
    2 * Real.pi * fderiv ℝ (Δ planarBiharmonicKernel) z z = 1 := by
  have hev : Δ planarBiharmonicKernel =ᶠ[𝓝 z]
      fun w ↦ -TauCeti.planarNewtonianKernel w + (2 * Real.pi)⁻¹ :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun _ ↦
      laplacian_planarBiharmonicKernel_eq_neg_newtonian
  rw [(((TauCeti.hasFDerivAt_planarNewtonianKernel hz).neg.add_const
    (2 * Real.pi)⁻¹).congr_of_eventuallyEq hev).fderiv]
  simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp

/-- Pointwise Laplacian of `biharmonicKernelEuclid` away from the origin. -/
theorem laplacian_biharmonicKernelEuclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ biharmonicKernelEuclid x = (Real.log ‖x‖ + 1) / (2 * Real.pi) := by
  have hex : euclidToComplex x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [euclidToComplex.norm_map]; exact norm_ne_zero_iff.mpr hx)
  rw [show biharmonicKernelEuclid = planarBiharmonicKernel ∘ euclidToComplex from
    funext biharmonicKernelEuclid_eq_planar,
    TauCeti.laplacian_comp_linearIsometryEquiv_right euclidToComplex planarBiharmonicKernel,
    Function.comp_apply, laplacian_planarBiharmonicKernel hex, euclidToComplex.norm_map]

/-- `biharmonicKernelEuclid` is biharmonic pointwise away from the origin. -/
theorem laplacian_laplacian_biharmonicKernelEuclid {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (Δ biharmonicKernelEuclid) x = 0 := by
  have hex : euclidToComplex x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [euclidToComplex.norm_map]; exact norm_ne_zero_iff.mpr hx)
  rw [show biharmonicKernelEuclid = planarBiharmonicKernel ∘ euclidToComplex from
    funext biharmonicKernelEuclid_eq_planar,
    TauCeti.laplacian_comp_linearIsometryEquiv_right euclidToComplex planarBiharmonicKernel,
    TauCeti.laplacian_comp_linearIsometryEquiv_right euclidToComplex (Δ planarBiharmonicKernel),
    Function.comp_apply]
  exact laplacian_laplacian_planarBiharmonicKernel hex

end PlanarKernel

/-! ### Distributional Fundamental-Solution Theorem (`Δ² K = δ₀`) -/

section DistributionalBiharmonic

private def regBiharm (t : ℝ) (z : ℂ) : ℝ :=
  (16 * Real.pi)⁻¹ * ((‖z‖ ^ 2 + t) * Real.log (‖z‖ ^ 2 + t))

private lemma contDiff_regBiharm {t : ℝ} (ht : 0 < t) : ContDiff ℝ 2 (regBiharm t) := by
  have hq : ContDiff ℝ 2 (fun z : ℂ ↦ ‖z‖ ^ 2 + t) :=
    ((contDiff_id.norm_sq ℝ).of_le le_top).add contDiff_const
  exact contDiff_const.mul (hq.mul (hq.log fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne'))

private lemma laplacian_regBiharm {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Δ (regBiharm t) z =
      (4 * Real.pi)⁻¹ * (Real.log (‖z‖ ^ 2 + t) + 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t)) :=
  laplacian_mul_log_norm_sq_add (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne'

/-- Green's second identity on `ℂ` for `C²` functions where one has compact support. -/
private lemma integral_mul_laplacian_eq_integral_laplacian_mul {u ψ : ℂ → ℝ}
    (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ) :
    ∫ z, u z * Δ ψ z = ∫ z, Δ u z * ψ z := by
  have hcs_d (g : ℂ → ℝ) (hcg : HasCompactSupport g) (v : ℂ) :
      HasCompactSupport fun z ↦ fderiv ℝ g z v :=
    (hcg.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ ↦ L v) rfl
  have hibp1 (a b : ℂ → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hcb : HasCompactSupport b)
      (v : ℂ) : ∫ z, a z * fderiv ℝ b z v = -∫ z, fderiv ℝ a z v * b z := by
    have ha' := (ha.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
    have hb' := (hb.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
    simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := a) (f' := fun z ↦ fderiv ℝ a z v)
      (g := b) (g' := fun z ↦ fderiv ℝ b z v)
      ((ha'.mul hb.continuous).integrable_of_hasCompactSupport hcb.mul_left)
      ((ha.continuous.mul hb').integrable_of_hasCompactSupport (hcs_d b hcb v).mul_left)
      ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hcb.mul_left)
      (fun z _ ↦ ((ha.differentiable one_ne_zero) z).hasFDerivAt.hasLineDerivAt v)
      (fun z _ ↦ ((hb.differentiable one_ne_zero) z).hasFDerivAt.hasLineDerivAt v)
  set b := Complex.orthonormalBasisOneI
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hΔu (z : ℂ) : Δ u z = ∑ i, fderiv ℝ (fun w ↦ fderiv ℝ u w (b i)) z (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu1.differentiable one_ne_zero z)
  have hΔψ (z : ℂ) : Δ ψ z = ∑ i, fderiv ℝ (fun w ↦ fderiv ℝ ψ w (b i)) z (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hψ1.differentiable one_ne_zero z)
  have hint_l (i) : Integrable (fun z ↦ u z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w (b i)) z (b i)) := by
    have hcd : ContDiff ℝ 1 (fun w ↦ fderiv ℝ ψ w (b i)) := hψ1.clm_apply contDiff_const
    exact (hu.continuous.mul ((hcd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        (hcs_d _ (hcs_d ψ hcψ (b i)) (b i)).mul_left
  have hint_r (i) : Integrable (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (b i)) z (b i) * ψ z) :=
    ((((hu1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).mul hψ.continuous).integrable_of_hasCompactSupport hcψ.mul_left
  simp_rw [hΔψ, hΔu, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ hint_l i, integral_finsetSum _ fun i _ ↦ hint_r i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hibp1 u (fun w ↦ fderiv ℝ ψ w (b i)) (hu.of_le (by norm_num))
    (hψ1.clm_apply contDiff_const) (hcs_d ψ hcψ (b i)) (b i)
  have h2 := hibp1 (fun w ↦ fderiv ℝ u w (b i)) ψ (hu1.clm_apply contDiff_const)
    (hψ.of_le (by norm_num)) hcψ (b i)
  linarith

private lemma integral_laplacian_eq_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hcψ : HasCompactSupport ψ) : ∫ z, Δ ψ z = 0 := by
  have h := integral_mul_laplacian_eq_integral_laplacian_mul (u := fun _ : ℂ ↦ (1 : ℝ))
    contDiff_const hψ hcψ
  have h0 : Δ (fun _ : ℂ ↦ (1 : ℝ)) = 0 := laplacian_const
  simpa [h0] using h

private lemma abs_laplacian_regBiharm_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {z : ℂ} (hz : z ≠ 0) :
    |Δ (regBiharm t) z| ≤
      (4 * Real.pi)⁻¹ * (2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1) + 2) := by
  rw [laplacian_regBiharm ht0 z, abs_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpos : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) 2
  have hpt : 0 < ‖z‖ ^ 2 + t := by linarith
  have hfrac : 0 ≤ ‖z‖ ^ 2 / (‖z‖ ^ 2 + t) ∧ ‖z‖ ^ 2 / (‖z‖ ^ 2 + t) ≤ 1 :=
    ⟨by positivity, (div_le_one hpt).mpr (by linarith)⟩
  have hlog_le : Real.log (‖z‖ ^ 2 + t) ≤ Real.log (‖z‖ ^ 2 + 1) :=
    Real.log_le_log hpt (by linarith)
  have hlog_ge : 2 * Real.log ‖z‖ ≤ Real.log (‖z‖ ^ 2 + t) := by
    have := Real.log_le_log hpos (by linarith : ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 + t)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hlog1 : 0 ≤ Real.log (‖z‖ ^ 2 + 1) := Real.log_nonneg (by linarith [sq_nonneg ‖z‖])
  have habs_log : |Real.log (‖z‖ ^ 2 + t)| ≤ 2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1) :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖z‖)], by linarith [abs_nonneg (Real.log ‖z‖)]⟩
  have hterm : |1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t)| = 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t) :=
    abs_of_nonneg (by linarith [hfrac.1])
  calc |Real.log (‖z‖ ^ 2 + t) + 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t)|
      ≤ |Real.log (‖z‖ ^ 2 + t)| + |1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t)| := by
        rw [add_assoc]; exact abs_add_le _ _
    _ ≤ (2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1)) + 2 := by rw [hterm]; linarith [hfrac.2]

private lemma tendsto_integral_regBiharm_mul {w : ℂ → ℝ} (hw : Continuous w)
    (hcw : HasCompactSupport w) :
    Tendsto (fun t ↦ ∫ z : ℂ, regBiharm t z * w z) (𝓝[>] 0)
      (𝓝 (∫ z : ℂ, planarBiharmonicKernel z * w z)) := by
  obtain ⟨R, hR⟩ := hcw.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Real.continuous_mul_log.continuousOn (s := Icc (0 : ℝ) (max R 0 ^ 2 + 1)))
  set M := max M₀ 0
  have hM : ∀ s ∈ Icc (0 : ℝ) (max R 0 ^ 2 + 1), |s * Real.log s| ≤ M := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ s hs).trans (le_max_left _ _)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (16 * Real.pi)⁻¹ * M * |w z|) ?_ ?_
    ((continuous_const.mul hw.abs).integrable_of_hasCompactSupport
      (hcw.comp_left abs_zero).mul_left) ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact ((continuous_const.mul (Real.continuous_mul_log.comp
      ((continuous_norm.pow 2).add continuous_const))).mul hw).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : z ∈ tsupport w
    · have hzR : ‖z‖ ≤ max R 0 :=
        (by simpa [mem_closedBall_zero_iff] using hR hz : ‖z‖ ≤ R).trans (le_max_left _ _)
      have hs_mem : ‖z‖ ^ 2 + t ∈ Icc (0 : ℝ) (max R 0 ^ 2 + 1) :=
        ⟨by linarith [sq_nonneg ‖z‖, ht.1],
         by have : ‖z‖ ^ 2 ≤ max R 0 ^ 2 := by nlinarith [norm_nonneg z, le_max_right R 0]
            linarith [ht.2]⟩
      rw [Real.norm_eq_abs, abs_mul, regBiharm, abs_mul, abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < 16 * Real.pi)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM _ hs_mem) (by positivity)) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  · refine ae_of_all _ fun z ↦ ?_
    have hc0 : ContinuousAt
        (fun t : ℝ ↦ (16 * Real.pi)⁻¹ * ((‖z‖ ^ 2 + t) * Real.log (‖z‖ ^ 2 + t))) 0 :=
      (continuous_const.mul
        (Real.continuous_mul_log.comp (continuous_const.add continuous_id))).continuousAt
    have hreg : Tendsto (fun t ↦ regBiharm t z) (𝓝[>] 0) (𝓝 (planarBiharmonicKernel z)) := by
      rw [planarBiharmonicKernel_eq_norm_sq]
      simpa [regBiharm] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    exact hreg.mul_const _

private lemma tendsto_integral_laplacian_regBiharm_mul {w : ℂ → ℝ} (hw : Continuous w)
    (hcw : HasCompactSupport w) :
    Tendsto (fun t ↦ ∫ z : ℂ, Δ (regBiharm t) z * w z) (𝓝[>] 0)
      (𝓝 (∫ z : ℂ, (-TauCeti.planarNewtonianKernel z + (2 * Real.pi)⁻¹) * w z)) := by
  have hlog : LocallyIntegrable (fun z : ℂ ↦ |Real.log ‖z‖|) volume := fun x ↦ by
    simpa only [Real.norm_eq_abs] using
      (TauCeti.locallyIntegrable_log_norm (E := ℂ) (μ := volume) x).norm
  have hcont : Continuous (fun z : ℂ ↦ Real.log (‖z‖ ^ 2 + 1) + 2) :=
    (((continuous_norm.pow 2).add continuous_const).log
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos).ne').add continuous_const
  have hdom_loc : LocallyIntegrable
      (fun z : ℂ ↦ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1) + 2)) volume :=
    LocallyIntegrable.congr
      (((hlog.smul (2 : ℝ)).add hcont.locallyIntegrable).smul ((4 * Real.pi)⁻¹ : ℝ))
      (ae_of_all _ fun z ↦ by simp [Pi.smul_apply, smul_eq_mul, add_assoc])
  have hae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ (4 * Real.pi)⁻¹ * (2 * |Real.log ‖z‖| + Real.log (‖z‖ ^ 2 + 1) + 2) * |w z|) ?_ ?_
    (hdom_loc.integrable_smul_right_of_hasCompactSupport hw.abs (hcw.comp_left abs_zero)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ((contDiff_regBiharm ht).continuous_laplacian.mul hw).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    filter_upwards [hae] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_laplacian_regBiharm_le ht.1 ht.2 hz) (abs_nonneg _)
  · filter_upwards [hae] with z hz
    have hpos : (‖z‖ ^ 2 + 0 : ℝ) ≠ 0 := by simpa using hz
    have hcont_t : ContinuousAt (fun t : ℝ ↦
        (4 * Real.pi)⁻¹ * (Real.log (‖z‖ ^ 2 + t) + 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + t))) 0 :=
      continuousAt_const.mul ((((continuousAt_const.add continuousAt_id).log hpos).add
        continuousAt_const).add (continuousAt_const.div
          (continuousAt_const.add continuousAt_id) hpos))
    have hval : (4 * Real.pi)⁻¹ * (Real.log (‖z‖ ^ 2 + 0) + 1 + ‖z‖ ^ 2 / (‖z‖ ^ 2 + 0)) =
        -TauCeti.planarNewtonianKernel z + (2 * Real.pi)⁻¹ := by
      rw [add_zero, div_self (by simpa using hz), TauCeti.planarNewtonianKernel_def, Real.log_pow]
      push_cast; ring
    exact ((hval ▸ hcont_t.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun t ht ↦ (laplacian_regBiharm ht z).symm)).mul_const _

private lemma setIntegral_mul_laplacian_laplacian_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {μ : Measure E} {K φ : E → ℝ} {s : Set E} (hs : tsupport φ ⊆ s) :
    ∫ x in s, K x * Δ (Δ φ) x ∂μ = ∫ x, K x * Δ (Δ φ) x ∂μ := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hnot : x ∉ tsupport (Δ (Δ φ)) := fun hmem ↦
    hx (hs (TauCeti.tsupport_laplacian_subset φ (TauCeti.tsupport_laplacian_subset (Δ φ) hmem)))
  rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

private lemma integral_euclid_eq_complex (f : ℂ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f (euclidToComplex x) * Δ (Δ φ) x =
      ∫ z : ℂ, f z * Δ (Δ (φ ∘ Complex.orthonormalBasisOneI.repr)) z := by
  have hΔ2 (x : EuclideanSpace ℝ (Fin 2)) :
      Δ (Δ (φ ∘ Complex.orthonormalBasisOneI.repr)) (euclidToComplex x) = Δ (Δ φ) x := by
    rw [TauCeti.laplacian_comp_linearIsometryEquiv_right Complex.orthonormalBasisOneI.repr φ,
      TauCeti.laplacian_comp_linearIsometryEquiv_right Complex.orthonormalBasisOneI.repr (Δ φ),
      Function.comp_apply, Complex.orthonormalBasisOneI.repr.apply_symm_apply]
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (euclidToComplex x) * Δ (Δ φ) x) =
      fun x ↦ f (euclidToComplex x) * Δ (Δ (φ ∘ Complex.orthonormalBasisOneI.repr))
        (euclidToComplex x) from funext fun x ↦ by rw [hΔ2 x]]
  exact euclidToComplex.measurePreserving.integral_comp
    euclidToComplex.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : ℂ ↦ f z * Δ (Δ (φ ∘ Complex.orthonormalBasisOneI.repr)) z)

/-- For a `C⁴` compactly supported function `φ : ℂ → ℝ`, `K * Δ² φ` is integrable on `ℂ`. -/
theorem integrable_planarBiharmonicKernel_mul_laplacian_laplacian {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    Integrable fun z ↦ planarBiharmonicKernel z * Δ (Δ φ) z :=
  (continuous_planarBiharmonicKernel.mul
    ((hφ.laplacian (m := 2) (by norm_num)).continuous_laplacian)).integrable_of_hasCompactSupport
      hc.laplacian.laplacian.mul_left

/-- For a `C⁴` compactly supported function `φ : ℂ → ℝ` and any pole `a : ℂ`,
`K(· - a) * Δ² φ` is integrable on `ℂ`. -/
theorem integrable_planarBiharmonicKernel_sub_mul_laplacian_laplacian {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (a : ℂ) :
    Integrable fun z ↦ planarBiharmonicKernel (z - a) * Δ (Δ φ) z :=
  ((continuous_planarBiharmonicKernel.comp (continuous_id.sub continuous_const)).mul
    ((hφ.laplacian (m := 2) (by norm_num)).continuous_laplacian)).integrable_of_hasCompactSupport
      hc.laplacian.laplacian.mul_left

/-- **Distributional fundamental-solution identity** (`Δ² K = δ₀`): for every `C⁴` function
`φ : ℂ → ℝ` with compact support, `∫ z, planarBiharmonicKernel z * Δ (Δ φ) z = φ 0`. -/
theorem integral_planarBiharmonicKernel_mul_laplacian_laplacian {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ z : ℂ, planarBiharmonicKernel z * Δ (Δ φ) z = φ 0 := by
  have hΔφ_cd : ContDiff ℝ 2 (Δ φ) := hφ.laplacian (by norm_num)
  have hΔφ_cs : HasCompactSupport (Δ φ) := hc.laplacian
  have hgreen : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ z : ℂ, regBiharm t z * Δ (Δ φ) z = ∫ z : ℂ, Δ (regBiharm t) z * Δ φ z :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      integral_mul_laplacian_eq_integral_laplacian_mul (contDiff_regBiharm ht) hΔφ_cd hΔφ_cs
  have heq_int : ∫ z : ℂ, planarBiharmonicKernel z * Δ (Δ φ) z =
      ∫ z : ℂ, (-TauCeti.planarNewtonianKernel z + (2 * Real.pi)⁻¹) * Δ φ z :=
    tendsto_nhds_unique
      ((tendsto_integral_regBiharm_mul hΔφ_cd.continuous_laplacian hΔφ_cs.laplacian).congr' hgreen)
      (tendsto_integral_laplacian_regBiharm_mul hΔφ_cd.continuous hΔφ_cs)
  have hint_G : Integrable (fun z : ℂ ↦ -TauCeti.planarNewtonianKernel z * Δ φ z) :=
    ((TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub
      (hφ.of_le (by norm_num)) hc 0).neg).congr
        (ae_of_all _ fun z ↦ by simp [Pi.neg_apply, mul_comm])
  have hint_c : Integrable (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * Δ φ z) :=
    (continuous_const.mul hΔφ_cd.continuous).integrable_of_hasCompactSupport hΔφ_cs.mul_left
  have hG_eval : ∫ z : ℂ, -TauCeti.planarNewtonianKernel z * Δ φ z = φ 0 := by
    rw [show (fun z : ℂ ↦ -TauCeti.planarNewtonianKernel z * Δ φ z) =
      fun z ↦ -(Δ φ z * TauCeti.planarNewtonianKernel z) from funext fun _ ↦ by ring,
      integral_neg, TauCeti.integral_laplacian_mul_planarNewtonianKernel
        (hφ.of_le (by norm_num)) hc, neg_neg]
  rw [heq_int,
    show (fun z : ℂ ↦ (-TauCeti.planarNewtonianKernel z + (2 * Real.pi)⁻¹) * Δ φ z) =
      fun z ↦ (-TauCeti.planarNewtonianKernel z * Δ φ z) + ((2 * Real.pi)⁻¹ * Δ φ z) from
      funext fun _ ↦ by ring,
    integral_add hint_G hint_c, hG_eval, integral_const_mul,
    integral_laplacian_eq_zero (hφ.of_le (by norm_num)) hc, mul_zero, add_zero]

/-- Shifted-pole distributional fundamental-solution identity (`Δ² K(· - a) = δₐ`):
for every `C⁴` function `φ : ℂ → ℝ` with compact support and any `a : ℂ`,
`∫ z, planarBiharmonicKernel (z - a) * Δ (Δ φ) z = φ a`. -/
theorem integral_planarBiharmonicKernel_sub_mul_laplacian_laplacian {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (a : ℂ) :
    ∫ z : ℂ, planarBiharmonicKernel (z - a) * Δ (Δ φ) z = φ a := by
  have h := integral_planarBiharmonicKernel_mul_laplacian_laplacian (φ := fun y ↦ φ (y + a))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [TauCeti.laplacian_comp_add_right, TauCeti.laplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ a]; simp

/-- Any radial quadratic polynomial `c₁ ‖z‖² + c₂` is orthogonal to `Δ² φ` for compactly supported
`C⁴` functions `φ : ℂ → ℝ`. -/
theorem integral_add_sq_const_mul_laplacian_laplacian (c₁ c₂ : ℝ) {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ z : ℂ, (c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z = 0 := by
  let ρ : ℝ → ℝ := fun s ↦ c₁ * s + c₂
  have hρ : ContDiff ℝ 2 ρ := (contDiff_const.mul contDiff_id).add contDiff_const
  have hu : ContDiff ℝ 2 (fun z : ℂ ↦ c₁ * ‖z‖ ^ 2 + c₂) :=
    (contDiff_const.mul ((contDiff_id.norm_sq ℝ).of_le le_top)).add contDiff_const
  have hΔu (z : ℂ) : Δ (fun w : ℂ ↦ c₁ * ‖w‖ ^ 2 + c₂) z = 4 * c₁ := by
    have hd1 : deriv ρ = fun _ ↦ c₁ := funext fun _ ↦ by simp [ρ]
    have h := hρ.laplacian_comp_norm_sq z
    simp only [ρ, hd1, deriv_const, Complex.finrank_real_complex, Nat.cast_ofNat] at h
    linarith
  rw [integral_mul_laplacian_eq_integral_laplacian_mul hu (hφ.laplacian (by norm_num)) hc.laplacian]
  simp_rw [hΔu]
  rw [integral_const_mul, integral_laplacian_eq_zero (hφ.of_le (by norm_num)) hc, mul_zero]

/-- Adding a biharmonic radial polynomial `c₁ ‖z‖² + c₂` to `planarBiharmonicKernel` yields
another fundamental solution of `Δ²`. -/
theorem integral_planarBiharmonicKernel_add_sq_const_mul_laplacian_laplacian (c₁ c₂ : ℝ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ z : ℂ, (planarBiharmonicKernel z + c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z = φ 0 := by
  have hint2 : Integrable (fun z : ℂ ↦ (c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z) :=
    (((continuous_const.mul (continuous_norm.pow 2)).add continuous_const).mul
      (hφ.laplacian (m := 2) (by norm_num)).continuous_laplacian).integrable_of_hasCompactSupport
        hc.laplacian.laplacian.mul_left
  rw [show (fun z : ℂ ↦ (planarBiharmonicKernel z + c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z) =
      fun z ↦ planarBiharmonicKernel z * Δ (Δ φ) z + (c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z from
      funext fun _ ↦ by ring,
    integral_add (integrable_planarBiharmonicKernel_mul_laplacian_laplacian hφ hc) hint2,
    integral_planarBiharmonicKernel_mul_laplacian_laplacian hφ hc,
    integral_add_sq_const_mul_laplacian_laplacian c₁ c₂ hφ hc, add_zero]

/-- Localized set-integral form of `Δ² K = δ₀` on any subset `s ⊆ ℂ` containing `tsupport φ`
(e.g. the unit disk `{z : ℂ | ‖z‖ < 1}`). -/
theorem setIntegral_planarBiharmonicKernel_mul_laplacian_laplacian {s : Set ℂ} {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s) :
    ∫ z in s, planarBiharmonicKernel z * Δ (Δ φ) z = φ 0 :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_planarBiharmonicKernel_mul_laplacian_laplacian hφ hc)

/-- Shifted-pole set-integral form of `Δ² K(· - a) = δₐ` on any subset `s ⊆ ℂ` containing
`tsupport φ`. -/
theorem setIntegral_planarBiharmonicKernel_sub_mul_laplacian_laplacian {s : Set ℂ} {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s) (a : ℂ) :
    ∫ z in s, planarBiharmonicKernel (z - a) * Δ (Δ φ) z = φ a :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_planarBiharmonicKernel_sub_mul_laplacian_laplacian hφ hc a)

/-- Set-integral form of `Δ² (K + c₁ ‖·‖² + c₂) = δ₀` on any subset `s ⊆ ℂ` containing
`tsupport φ`. -/
theorem setIntegral_planarBiharmonicKernel_add_sq_const_mul_laplacian_laplacian (c₁ c₂ : ℝ)
    {s : Set ℂ} {φ : ℂ → ℝ} (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ s) :
    ∫ z in s, (planarBiharmonicKernel z + c₁ * ‖z‖ ^ 2 + c₂) * Δ (Δ φ) z = φ 0 :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_planarBiharmonicKernel_add_sq_const_mul_laplacian_laplacian c₁ c₂ hφ hc)

/-- Fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)` with quadratic shift
`c₁ ‖x‖² + c₂` (note `Δ (Δ φ)` is definitionally `TauCeti.PDE.biharmonic φ`). -/
theorem integral_biharmonicKernelEuclid_add_sq_const_mul_laplacian_laplacian (c₁ c₂ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), (biharmonicKernelEuclid x + c₁ * ‖x‖ ^ 2 + c₂) * Δ (Δ φ) x =
      φ 0 := by
  have hrew : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (biharmonicKernelEuclid x + c₁ * ‖x‖ ^ 2 + c₂) * Δ (Δ φ) x) =
      fun x ↦ (planarBiharmonicKernel (euclidToComplex x) +
        c₁ * ‖euclidToComplex x‖ ^ 2 + c₂) * Δ (Δ φ) x :=
    funext fun x ↦ by rw [biharmonicKernelEuclid_eq_planar x, euclidToComplex.norm_map]
  have hcd : ContDiff ℝ 4 (φ ∘ Complex.orthonormalBasisOneI.repr) :=
    hφ.comp Complex.orthonormalBasisOneI.repr.toContinuousLinearMap.contDiff
  have hcs : HasCompactSupport (φ ∘ Complex.orthonormalBasisOneI.repr) :=
    hc.comp_homeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph
  rw [hrew, integral_euclid_eq_complex (fun z ↦ planarBiharmonicKernel z + c₁ * ‖z‖ ^ 2 + c₂) φ,
    integral_planarBiharmonicKernel_add_sq_const_mul_laplacian_laplacian c₁ c₂ hcd hcs]
  simp

/-- Coordinate-bridge fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_biharmonicKernelEuclid_mul_laplacian_laplacian
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), biharmonicKernelEuclid x * Δ (Δ φ) x = φ 0 := by
  simpa using integral_biharmonicKernelEuclid_add_sq_const_mul_laplacian_laplacian 0 0 hφ hc

/-- Shifted-pole fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_biharmonicKernelEuclid_sub_mul_laplacian_laplacian
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), biharmonicKernelEuclid (x - a) * Δ (Δ φ) x = φ a := by
  have h := integral_biharmonicKernelEuclid_mul_laplacian_laplacian (φ := fun y ↦ φ (y + a))
    (hφ.comp (contDiff_id.add contDiff_const)) (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [TauCeti.laplacian_comp_add_right, TauCeti.laplacian_comp_add_right, zero_add] at h
  rw [← h, ← integral_add_right_eq_self _ a]; simp

/-- Localized set-integral fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem setIntegral_biharmonicKernelEuclid_mul_laplacian_laplacian
    {s : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s) :
    ∫ x in s, biharmonicKernelEuclid x * Δ (Δ φ) x = φ 0 :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_biharmonicKernelEuclid_mul_laplacian_laplacian hφ hc)

/-- Shifted-pole set-integral fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)`. -/
theorem setIntegral_biharmonicKernelEuclid_sub_mul_laplacian_laplacian
    {s : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s)
    (a : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in s, biharmonicKernelEuclid (x - a) * Δ (Δ φ) x = φ a :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_biharmonicKernelEuclid_sub_mul_laplacian_laplacian hφ hc a)

/-- Set-integral fundamental-solution theorem on `EuclideanSpace ℝ (Fin 2)` with a quadratic shift
`c₁ ‖x‖² + c₂`. -/
theorem setIntegral_biharmonicKernelEuclid_add_sq_const_mul_laplacian_laplacian (c₁ c₂ : ℝ)
    {s : Set (EuclideanSpace ℝ (Fin 2))} {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ s) :
    ∫ x in s, (biharmonicKernelEuclid x + c₁ * ‖x‖ ^ 2 + c₂) * Δ (Δ φ) x = φ 0 :=
  (setIntegral_mul_laplacian_laplacian_eq hs).trans
    (integral_biharmonicKernelEuclid_add_sq_const_mul_laplacian_laplacian c₁ c₂ hφ hc)

/-- Coordinate-bridge fundamental-solution theorem on `ℝ × ℝ` via `Complex.measurableEquivRealProd`.
-/
theorem integral_biharmonicKernelProd_mul_laplacian_laplacian {φ : ℂ → ℝ}
    (hφ : ContDiff ℝ 4 φ) (hc : HasCompactSupport φ) :
    ∫ p : ℝ × ℝ, biharmonicKernelProd p * Δ (Δ φ) (Complex.measurableEquivRealProd.symm p) =
      φ 0 := by
  have hcomp := Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ ↦ biharmonicKernelProd p * Δ (Δ φ) (Complex.measurableEquivRealProd.symm p))
  rw [← hcomp]
  simp only [biharmonicKernelProd_measurableEquivRealProd, MeasurableEquiv.symm_apply_apply]
  exact integral_planarBiharmonicKernel_mul_laplacian_laplacian hφ hc

end DistributionalBiharmonic

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Positive value witness: `planarBiharmonicKernel 2 > 0`. -/
theorem planarBiharmonicKernel_two_pos : 0 < planarBiharmonicKernel 2 := by
  rw [planarBiharmonicKernel_def, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact mul_pos (by positivity) (Real.log_pos (by norm_num))

/-- Negative value witness inside the unit disk: `planarBiharmonicKernel (2⁻¹) < 0`. -/
theorem planarBiharmonicKernel_half_neg : planarBiharmonicKernel (2⁻¹ : ℂ) < 0 := by
  rw [planarBiharmonicKernel_def, show ‖(2⁻¹ : ℂ)‖ = 2⁻¹ by norm_num]
  exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg (by norm_num) (by norm_num))

/-- Sharpness witness guarding the `r ≠ 0` hypothesis in the radial flux identity:
at `r = 0`, `2π r (d/dr)(Δ_r g)(r) = 0 ≠ 1` for every function `g : ℝ → ℝ`. -/
theorem radial_flux_at_zero_ne_one (g : ℝ → ℝ) :
    2 * Real.pi * 0 * deriv (radialLaplacian2D g) 0 ≠ 1 := by norm_num

end Witnesses

end TauCeti.PDE

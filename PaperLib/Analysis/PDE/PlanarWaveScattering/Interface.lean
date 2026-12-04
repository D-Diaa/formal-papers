module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Planar Dielectric Interface Plane-Wave Scattering and Fresnel Theory

This module develops the three-dimensional time-harmonic scalar plane-wave calculus, piecewise
half-space incident, reflected, and transmitted wavefields across a planar interface $z = d_1$,
tangential phase matching via oscillatory exponential linear independence, Snell's laws of
reflection and refraction with non-evanescent longitudinal wavenumber positivity, and the
Fresnel boundary linear system, reflection and transmission coefficients, normal-derivative flux
continuity, energy-flux conservation, magnitude bounds, and physical specializations.

## Main definitions

* `PaperLib.Electromagnetism.scalarPlaneWave`: 3D time-harmonic scalar plane wave
  $A e^{i k \cdot r}$.
* `PaperLib.Electromagnetism.incidentPlaneWave`: incident half-space plane wave propagating
  toward $z = d_1$.
* `PaperLib.Electromagnetism.reflectedPlaneWave`: reflected half-space plane wave propagating
  away from $z = d_1$ into $z < d_1$.
* `PaperLib.Electromagnetism.transmittedPlaneWave`: transmitted half-space plane wave
  propagating across $z = d_1$ into $z \ge d_1$.
* `PaperLib.Electromagnetism.piecewiseInterfaceField`: piecewise two-half-space total scalar
  wavefield across $z = d_1$.
* `PaperLib.Electromagnetism.fresnelReflection`: Fresnel reflection coefficient $R_-$.
* `PaperLib.Electromagnetism.fresnelTransmission`: Fresnel transmission coefficient $T_+$.

## Main results

* 3D scalar plane waves and Helmholtz equation:
  `PaperLib.Electromagnetism.hasDerivAt_scalarPlaneWave_coord`,
  `PaperLib.Electromagnetism.deriv_scalarPlaneWave_coord`,
  `PaperLib.Electromagnetism.second_deriv_scalarPlaneWave_coord`,
  `PaperLib.Electromagnetism.helmholtz_scalarPlaneWave`.
* Half-space wave representations and Helmholtz equations:
  `PaperLib.Electromagnetism.incidentPlaneWave_eq_scalarPlaneWave`,
  `PaperLib.Electromagnetism.reflectedPlaneWave_eq_smul_scalarPlaneWave`,
  `PaperLib.Electromagnetism.reflectedPlaneWave_eq_scalarPlaneWave`,
  `PaperLib.Electromagnetism.transmittedPlaneWave_eq_smul_scalarPlaneWave`,
  `PaperLib.Electromagnetism.transmittedPlaneWave_eq_scalarPlaneWave`,
  `PaperLib.Electromagnetism.helmholtz_incidentPlaneWave`,
  `PaperLib.Electromagnetism.helmholtz_reflectedPlaneWave`,
  `PaperLib.Electromagnetism.helmholtz_transmittedPlaneWave`.
* Tangential phase matching and Snell's laws:
  `PaperLib.Electromagnetism.eq_of_add_cexp_eq_cexp`,
  `PaperLib.Electromagnetism.phase_matching_of_interface_continuity`,
  `PaperLib.Electromagnetism.snell_reflection_sin_eq`,
  `PaperLib.Electromagnetism.snell_reflection_angle_eq`,
  `PaperLib.Electromagnetism.snell_laws_of_interface_continuity`,
  `PaperLib.Electromagnetism.transmitted_longitudinalWavenumber_pos`,
  `PaperLib.Electromagnetism.complex_sqrt_transmitted_longitudinalWavenumber`,
  `PaperLib.Electromagnetism.dispersion_transmitted_longitudinalWavenumber`.
* Boundary linear system and Fresnel theory:
  `PaperLib.Electromagnetism.one_add_fresnelReflection`,
  `PaperLib.Electromagnetism.fresnel_boundary_system_iff`,
  `PaperLib.Electromagnetism.interface_continuity_of_fresnel`,
  `PaperLib.Electromagnetism.interface_continuity_of_fresnel_coord`,
  `PaperLib.Electromagnetism.fresnel_energy_flux_conservation`,
  `PaperLib.Electromagnetism.fresnel_energy_flux_conservation_of_ne_zero`,
  `PaperLib.Electromagnetism.abs_fresnelReflection_le_one`,
  `PaperLib.Electromagnetism.abs_fresnelReflection_lt_one`,
  `PaperLib.Electromagnetism.fresnelTransmission_pos_and_lt_one_of_eq_mu`,
  `PaperLib.Electromagnetism.fresnel_homogeneous`,
  `PaperLib.Electromagnetism.fresnel_perfectConductor`.

## References

* J. D. Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, Section 7.3.
* W. C. Chew, *Waves and Fields in Inhomogeneous Media*, IEEE Press, 1995, Chapter 2.
* D. Colton and R. Kress, *Inverse Acoustic and Electromagnetic Scattering Theory*,
  Springer, 2012, DOI: 10.1007/978-1-4614-4942-3.
-/

public section

namespace PaperLib.Electromagnetism

open scoped InnerProductSpace

/-! ### 3D Time-Harmonic Scalar Plane Waves and the Helmholtz Equation -/

section ScalarPlaneWaves

/-- Three-dimensional time-harmonic scalar plane wave $A e^{i k \cdot r}$ with complex amplitude
$A \in \mathbb{C}$, real wavevector $k \in \mathbb{R}^3$, and position $r \in \mathbb{R}^3$. -/
noncomputable def scalarPlaneWave (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  A * Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ))

/-- Pointwise evaluation of `PaperLib.Electromagnetism.scalarPlaneWave`. -/
lemma scalarPlaneWave_apply (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) :
    scalarPlaneWave A k r = A * Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) := by rfl

/-- Vanishing amplitude yields a vanishing scalar plane wave. -/
@[simp] lemma scalarPlaneWave_zero_amp (k r : EuclideanSpace ℝ (Fin 3)) :
    scalarPlaneWave 0 k r = 0 := by simp [scalarPlaneWave_apply]

/-- At the spatial origin $r = 0$, the scalar plane wave evaluates to its amplitude $A$. -/
@[simp] lemma scalarPlaneWave_zero_pos (A : ℂ) (k : EuclideanSpace ℝ (Fin 3)) :
    scalarPlaneWave A k 0 = A := by simp [scalarPlaneWave_apply]

/-- Complex scalar multiplication factors into the amplitude of `scalarPlaneWave`. -/
lemma scalarPlaneWave_smul (c A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) :
    c * scalarPlaneWave A k r = scalarPlaneWave (c * A) k r := by
  simp [scalarPlaneWave_apply, mul_assoc]

private lemma inner_update_coord (k r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (s : ℝ) :
    ⟪k, WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s)⟫_ℝ =
      (⟪k, r⟫_ℝ - k i * r i) + k i * s := by
  fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_three, Function.update] <;> ring

private lemma toLp_update_self (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    WithLp.toLp 2 (Function.update (WithLp.ofLp r) i (r i)) = r := by
  ext j; by_cases h : j = i <;> simp [h]

/-- Directional derivative of `scalarPlaneWave A k` along coordinate axis `i` at parameter `t`. -/
theorem hasDerivAt_scalarPlaneWave_coord (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ scalarPlaneWave A k (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s)))
      ((Complex.I * (k i : ℂ)) *
        scalarPlaneWave A k (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i t))) t := by
  let c : ℝ := ⟪k, r⟫_ℝ - k i * r i
  have hlin : HasDerivAt (fun s : ℝ ↦ c + k i * s) (k i) t := by
    simpa using ((hasDerivAt_id t).const_mul (k i)).const_add c
  have hcexp :
      HasDerivAt (fun s : ℝ ↦ A * Complex.exp (Complex.I * ((c + k i * s : ℝ) : ℂ)))
        (A * (Complex.exp (Complex.I * ((c + k i * t : ℝ) : ℂ)) * (Complex.I * (k i : ℂ))))
        t := ((hlin.ofReal_comp.const_mul Complex.I).cexp).const_mul A
  have hfun :
      (fun s : ℝ ↦ A * Complex.exp (Complex.I * ((c + k i * s : ℝ) : ℂ))) =
        fun s : ℝ ↦ scalarPlaneWave A k (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s)) := by
    ext s; simp [scalarPlaneWave_apply, c, inner_update_coord]
  rw [hfun] at hcexp
  convert hcexp using 1
  simp only [scalarPlaneWave_apply, inner_update_coord, c]; ring

/-- First coordinate partial derivative $\partial_i (A e^{i k \cdot r}) = i k_i A e^{i k \cdot r}$
along the updated line in direction $e_i$. -/
theorem deriv_scalarPlaneWave_coord (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t : ℝ) :
    deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t =
      (Complex.I * (k i : ℂ)) * scalarPlaneWave A k
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i t)) :=
  (hasDerivAt_scalarPlaneWave_coord A k r i t).deriv

/-- First coordinate partial derivative of `scalarPlaneWave A k` evaluated at `r`. -/
theorem deriv_scalarPlaneWave_coord_self (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) (r i) =
      (Complex.I * (k i : ℂ)) * scalarPlaneWave A k r := by
  rw [deriv_scalarPlaneWave_coord, toLp_update_self]

/-- Second coordinate partial derivative $\partial_i^2 (A e^{i k \cdot r}) = -k_i^2 A e^{i k \cdot
r}$ along the updated line in direction $e_i$. -/
theorem second_deriv_scalarPlaneWave_coord (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) (t : ℝ) :
    deriv (fun u : ℝ ↦ deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) u) t =
      -(((k i ^ 2 : ℝ) : ℂ)) * scalarPlaneWave A k
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i t)) := by
  have hfun : (fun u : ℝ ↦ deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) u) =
      fun u : ℝ ↦ (Complex.I * (k i : ℂ)) * scalarPlaneWave A k
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i u)) :=
    funext fun u ↦ deriv_scalarPlaneWave_coord A k r i u
  rw [hfun, ((hasDerivAt_scalarPlaneWave_coord A k r i t).const_mul (Complex.I * (k i : ℂ))).deriv]
  have hI : Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ)) = -(((k i ^ 2 : ℝ) : ℂ)) := by
    calc Complex.I * (k i : ℂ) * (Complex.I * (k i : ℂ))
        = (Complex.I * Complex.I) * ((k i : ℂ) * (k i : ℂ)) := by ring
      _ = (-1) * ((k i : ℂ) * (k i : ℂ)) := by rw [Complex.I_mul_I]
      _ = -(((k i ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [← mul_assoc, hI]

/-- Second coordinate partial derivative of `scalarPlaneWave A k` evaluated at `r`. -/
theorem second_deriv_scalarPlaneWave_coord_self (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t) (r i) =
      -(((k i ^ 2 : ℝ) : ℂ)) * scalarPlaneWave A k r := by
  rw [second_deriv_scalarPlaneWave_coord, toLp_update_self]

/-- Three-dimensional time-harmonic scalar Helmholtz equation
$\Delta (A e^{i k \cdot r}) + \|k\|^2 A e^{i k \cdot r} = 0$. -/
theorem helmholtz_scalarPlaneWave (A : ℂ) (k r : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ scalarPlaneWave A k
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t) (r i)) +
      ((‖k‖ ^ 2 : ℝ) : ℂ) * scalarPlaneWave A k r = 0 := by
  simp_rw [second_deriv_scalarPlaneWave_coord_self]
  rw [← Finset.sum_mul]
  have hnorm : (∑ i : Fin 3, -(((k i ^ 2 : ℝ) : ℂ))) = -((‖k‖ ^ 2 : ℝ) : ℂ) := by
    have hk : ‖k‖ ^ 2 = ∑ i : Fin 3, k i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hk]; push_cast; simp [Finset.sum_neg_distrib]
  rw [hnorm]; ring

end ScalarPlaneWaves

/-! ### Half-Space Incident, Reflected, and Transmitted Plane Waves across $z = d_1$ -/

section HalfSpaceWaves

/-- Incident time-harmonic scalar plane wave $E_i e^{i (k_x x + k_z z)}$ propagating toward the
planar interface $z = d_1$. -/
noncomputable def incidentPlaneWave (Ei : ℂ) (kx kz : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Ei * Complex.exp (Complex.I * ((kx * r 0 + kz * r 2 : ℝ) : ℂ))

/-- Pointwise evaluation of `PaperLib.Electromagnetism.incidentPlaneWave`. -/
lemma incidentPlaneWave_apply (Ei : ℂ) (kx kz : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    incidentPlaneWave Ei kx kz r = Ei * Complex.exp (Complex.I * ((kx * r 0 + kz * r 2 : ℝ) : ℂ)) :=
  by rfl

/-- Reflected time-harmonic scalar plane wave $E_r e^{i (k_{xr} x - k_{zr} (z - 2 d_1))}$
propagating away from the planar interface $z = d_1$ into the upper half-space $z < d_1$. -/
noncomputable def reflectedPlaneWave (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Er * Complex.exp (Complex.I * ((kxr * r 0 - kzr * (r 2 - 2 * d₁) : ℝ) : ℂ))

/-- Pointwise evaluation of `PaperLib.Electromagnetism.reflectedPlaneWave`. -/
lemma reflectedPlaneWave_apply (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    reflectedPlaneWave Er kxr kzr d₁ r =
      Er * Complex.exp (Complex.I * ((kxr * r 0 - kzr * (r 2 - 2 * d₁) : ℝ) : ℂ)) := by rfl

/-- Transmitted time-harmonic scalar plane wave
$E_t e^{i (k_{xt} x + k_{zt} (z - d_1))} e^{i k_{1z} d_1}$ propagating across the planar interface
$z = d_1$ into the lower half-space $z \ge d_1$. -/
noncomputable def transmittedPlaneWave (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Et * Complex.exp (Complex.I * ((kxt * r 0 + kzt * (r 2 - d₁) : ℝ) : ℂ)) *
    Complex.exp (Complex.I * ((k1z * d₁ : ℝ) : ℂ))

/-- Pointwise evaluation of `PaperLib.Electromagnetism.transmittedPlaneWave`. -/
lemma transmittedPlaneWave_apply (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    transmittedPlaneWave Et kxt kzt k1z d₁ r =
      Et * Complex.exp (Complex.I * ((kxt * r 0 + kzt * (r 2 - d₁) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k1z * d₁ : ℝ) : ℂ)) := by rfl

/-- Piecewise two-half-space total scalar wavefield across $z = d_1$: incident plus reflected
waves in $z < d_1$, and transmitted wave in $z \ge d_1$. -/
noncomputable def piecewiseInterfaceField (Ei Er Et : ℂ) (kx kz kxr kzr kxt kzt d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  if r 2 < d₁ then incidentPlaneWave Ei kx kz r + reflectedPlaneWave Er kxr kzr d₁ r
  else transmittedPlaneWave Et kxt kzt kz d₁ r

/-- Pointwise evaluation of `PaperLib.Electromagnetism.piecewiseInterfaceField`. -/
lemma piecewiseInterfaceField_apply (Ei Er Et : ℂ) (kx kz kxr kzr kxt kzt d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    piecewiseInterfaceField Ei Er Et kx kz kxr kzr kxt kzt d₁ r =
      if r 2 < d₁ then incidentPlaneWave Ei kx kz r + reflectedPlaneWave Er kxr kzr d₁ r
      else transmittedPlaneWave Et kxt kzt kz d₁ r := by rfl

/-- Evaluation of `piecewiseInterfaceField` in the upper half-space $z < d_1$. -/
@[simp] lemma piecewiseInterfaceField_of_lt {Ei Er Et : ℂ} {kx kz kxr kzr kxt kzt d₁ : ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r 2 < d₁) :
    piecewiseInterfaceField Ei Er Et kx kz kxr kzr kxt kzt d₁ r =
      incidentPlaneWave Ei kx kz r + reflectedPlaneWave Er kxr kzr d₁ r := by
  rw [piecewiseInterfaceField_apply]; split_ifs; rfl

/-- Evaluation of `piecewiseInterfaceField` in the lower half-space $z \ge d_1$. -/
@[simp] lemma piecewiseInterfaceField_of_le {Ei Er Et : ℂ} {kx kz kxr kzr kxt kzt d₁ : ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hr : d₁ ≤ r 2) :
    piecewiseInterfaceField Ei Er Et kx kz kxr kzr kxt kzt d₁ r =
      transmittedPlaneWave Et kxt kzt kz d₁ r := by
  rw [piecewiseInterfaceField_apply]; split_ifs with h
  · exact absurd h (not_lt_of_ge hr)
  · rfl

private lemma inner_vec3 (a b c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    ⟪WithLp.toLp 2 ![a, b, c], r⟫_ℝ = a * r 0 + b * r 1 + c * r 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]; ring

private lemma norm_sq_vec3 (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-- Representation of `incidentPlaneWave` as a 3D `scalarPlaneWave` with wavevector
$(k_x, 0, k_z)$. -/
theorem incidentPlaneWave_eq_scalarPlaneWave (Ei : ℂ) (kx kz : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    incidentPlaneWave Ei kx kz r = scalarPlaneWave Ei (WithLp.toLp 2 ![kx, 0, kz]) r := by
  simp only [incidentPlaneWave_apply, scalarPlaneWave_apply, inner_vec3, zero_mul, add_zero]

/-- Representation of `reflectedPlaneWave` as a phase-shifted scalar multiple of a 3D
`scalarPlaneWave` with wavevector $(k_{xr}, 0, -k_{zr})$. -/
theorem reflectedPlaneWave_eq_smul_scalarPlaneWave (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    reflectedPlaneWave Er kxr kzr d₁ r =
      Complex.exp (Complex.I * ((2 * kzr * d₁ : ℝ) : ℂ)) *
        scalarPlaneWave Er (WithLp.toLp 2 ![kxr, 0, -kzr]) r := by
  simp only [reflectedPlaneWave_apply, scalarPlaneWave_apply, inner_vec3]
  have hexp : Complex.I * ((kxr * r 0 - kzr * (r 2 - 2 * d₁) : ℝ) : ℂ) =
      Complex.I * ((2 * kzr * d₁ : ℝ) : ℂ) +
        Complex.I * ((kxr * r 0 + 0 * r 1 + (-kzr) * r 2 : ℝ) : ℂ) := by
    rw [← mul_add, ← Complex.ofReal_add]; congr 2; ring
  rw [hexp, Complex.exp_add]; ring

/-- Representation of `reflectedPlaneWave` as a 3D `scalarPlaneWave` with shifted complex
amplitude $E_r e^{2 i k_{zr} d_1}$ and wavevector $(k_{xr}, 0, -k_{zr})$. -/
theorem reflectedPlaneWave_eq_scalarPlaneWave (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    reflectedPlaneWave Er kxr kzr d₁ r =
      scalarPlaneWave (Er * Complex.exp (Complex.I * ((2 * kzr * d₁ : ℝ) : ℂ)))
        (WithLp.toLp 2 ![kxr, 0, -kzr]) r := by
  rw [reflectedPlaneWave_eq_smul_scalarPlaneWave, scalarPlaneWave_smul, mul_comm Er]

/-- Representation of `transmittedPlaneWave` as a phase-shifted scalar multiple of a 3D
`scalarPlaneWave` with wavevector $(k_{xt}, 0, k_{zt})$. -/
theorem transmittedPlaneWave_eq_smul_scalarPlaneWave (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    transmittedPlaneWave Et kxt kzt k1z d₁ r =
      Complex.exp (Complex.I * (((k1z - kzt) * d₁ : ℝ) : ℂ)) *
        scalarPlaneWave Et (WithLp.toLp 2 ![kxt, 0, kzt]) r := by
  simp only [transmittedPlaneWave_apply, scalarPlaneWave_apply, inner_vec3]
  have hexp : Complex.I * ((kxt * r 0 + kzt * (r 2 - d₁) : ℝ) : ℂ) +
        Complex.I * ((k1z * d₁ : ℝ) : ℂ) =
      Complex.I * (((k1z - kzt) * d₁ : ℝ) : ℂ) +
        Complex.I * ((kxt * r 0 + 0 * r 1 + kzt * r 2 : ℝ) : ℂ) := by
    rw [← mul_add, ← Complex.ofReal_add, ← mul_add, ← Complex.ofReal_add]; congr 2; ring
  rw [mul_assoc, ← Complex.exp_add, hexp, Complex.exp_add]; ring

/-- Representation of `transmittedPlaneWave` as a 3D `scalarPlaneWave` with shifted complex
amplitude $E_t e^{i (k_{1z} - k_{zt}) d_1}$ and wavevector $(k_{xt}, 0, k_{zt})$. -/
theorem transmittedPlaneWave_eq_scalarPlaneWave (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    transmittedPlaneWave Et kxt kzt k1z d₁ r =
      scalarPlaneWave (Et * Complex.exp (Complex.I * (((k1z - kzt) * d₁ : ℝ) : ℂ)))
        (WithLp.toLp 2 ![kxt, 0, kzt]) r := by
  rw [transmittedPlaneWave_eq_smul_scalarPlaneWave, scalarPlaneWave_smul, mul_comm Et]

private lemma helmholtz_of_eq_scalarPlaneWave {u : EuclideanSpace ℝ (Fin 3) → ℂ} {A : ℂ}
    {kx kz : ℝ} (hu : ∀ r, u r = scalarPlaneWave A (WithLp.toLp 2 ![kx, 0, kz]) r)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      u (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t) (r i)) +
      ((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * u r = 0 := by
  simp_rw [hu]
  have h := helmholtz_scalarPlaneWave A (WithLp.toLp 2 ![kx, 0, kz]) r
  have hnorm : ‖(WithLp.toLp 2 ![kx, 0, kz] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = kx ^ 2 + kz ^ 2 := by
    rw [norm_sq_vec3]; ring
  rwa [hnorm] at h

/-- The incident plane wave solves the 3D scalar Helmholtz equation with squared wavenumber
$k_x^2 + k_z^2$. -/
theorem helmholtz_incidentPlaneWave (Ei : ℂ) (kx kz : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      incidentPlaneWave Ei kx kz (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t)
      (r i)) + ((kx ^ 2 + kz ^ 2 : ℝ) : ℂ) * incidentPlaneWave Ei kx kz r = 0 :=
  helmholtz_of_eq_scalarPlaneWave (incidentPlaneWave_eq_scalarPlaneWave Ei kx kz) r

/-- The reflected plane wave solves the 3D scalar Helmholtz equation with squared wavenumber
$k_{xr}^2 + k_{zr}^2$. -/
theorem helmholtz_reflectedPlaneWave (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      reflectedPlaneWave Er kxr kzr d₁
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t) (r i)) +
      ((kxr ^ 2 + kzr ^ 2 : ℝ) : ℂ) * reflectedPlaneWave Er kxr kzr d₁ r = 0 := by
  have h := helmholtz_of_eq_scalarPlaneWave (reflectedPlaneWave_eq_scalarPlaneWave Er kxr kzr d₁) r
  simpa only [neg_sq] using h

/-- The transmitted plane wave solves the 3D scalar Helmholtz equation with squared wavenumber
$k_{xt}^2 + k_{zt}^2$. -/
theorem helmholtz_transmittedPlaneWave (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦
      transmittedPlaneWave Et kxt kzt k1z d₁
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) i s))) t) (r i)) +
      ((kxt ^ 2 + kzt ^ 2 : ℝ) : ℂ) * transmittedPlaneWave Et kxt kzt k1z d₁ r = 0 :=
  helmholtz_of_eq_scalarPlaneWave (transmittedPlaneWave_eq_scalarPlaneWave Et kxt kzt k1z d₁) r

end HalfSpaceWaves

/-! ### Tangential Phase Matching and Snell's Laws -/

section PhaseMatchingAndSnell

private lemma eq_zero_of_const_mul_cexp_eq_const (C D : ℂ) {ω : ℝ} (hC : C ≠ 0)
    (h : ∀ x : ℝ, C * Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) = D) : ω = 0 := by
  by_contra hω
  have h0 : C = D := by simpa using h 0
  have hpi : -C = D := by
    have hx := h (Real.pi / ω)
    have harg : Complex.I * (ω : ℂ) * ((Real.pi / ω : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      push_cast; field_simp
    rw [harg, Complex.exp_pi_mul_I] at hx
    simpa [mul_neg_one] using hx
  have h2C : (2 : ℂ) * C = 0 := by
    calc (2 : ℂ) * C = C - (-C) := by ring
      _ = D - D := by rw [hpi, h0]
      _ = 0 := sub_self D
  rcases mul_eq_zero.mp h2C with h2 | hC0
  · norm_num at h2
  · exact hC hC0

private lemma cexp_mul_neg_cexp (a c x : ℝ) :
    Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) *
      Complex.exp (-Complex.I * (c : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * ((a - c : ℝ) : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma cexp_linear_phase (a b x : ℝ) :
    Complex.exp (Complex.I * ((a * x + b : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Linear independence of three oscillatory complex exponentials on $\mathbb{R}$: if
$u e^{i a x} + v e^{i b x} = w e^{i c x}$ for all $x \in \mathbb{R}$ with $u, v, w \ne 0$, then
$a = c$ and $b = c$. -/
theorem eq_of_add_cexp_eq_cexp {a b c : ℝ} {u v w : ℂ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : ∀ x : ℝ, u * Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) +
      v * Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) =
      w * Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) :
    a = c ∧ b = c := by
  let α : ℝ := a - c; let β : ℝ := b - c
  have hrel : ∀ x : ℝ, u * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) +
      v * Complex.exp (Complex.I * (β : ℂ) * (x : ℂ)) = w := fun x ↦ by
    have hx := congrArg (· * Complex.exp (-Complex.I * (c : ℂ) * (x : ℂ))) (h x)
    have hc : Complex.exp (Complex.I * (c : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (c : ℂ) * (x : ℂ)) = 1 := by
      simpa using cexp_mul_neg_cexp c c x
    rw [add_mul, mul_assoc u, mul_assoc v, cexp_mul_neg_cexp, cexp_mul_neg_cexp] at hx
    rwa [mul_assoc w, hc, mul_one] at hx
  suffices h0 : α = 0 ∧ β = 0 from ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  by_cases hα : α = 0
  · refine ⟨hα, eq_zero_of_const_mul_cexp_eq_const v (w - u) hv fun x ↦ ?_⟩
    have hx := hrel x; rw [hα] at hx; simpa [sub_eq_add_neg] using eq_sub_of_add_eq' hx
  · by_cases hβ : β = 0
    · refine ⟨eq_zero_of_const_mul_cexp_eq_const u (w - v) hu fun x ↦ ?_, hβ⟩
      have hx := hrel x; rw [hβ] at hx; simpa using eq_sub_of_add_eq hx
    · by_cases hαβ : α = β
      · have huv : u + v ≠ 0 := by
          intro hsum; have hx0 := hrel 0
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hx0
          rw [hsum] at hx0; exact hw hx0.symm
        exact absurd (eq_zero_of_const_mul_cexp_eq_const (u + v) w huv fun x ↦ by
          have hx := hrel x; rwa [← hαβ, ← add_mul] at hx) hα
      · let y : ℝ := Real.pi / (α - β)
        have hexpy : Complex.exp (Complex.I * (α : ℂ) * (y : ℂ)) =
            -Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) := by
          have harg : Complex.I * (α : ℂ) * (y : ℂ) =
              Complex.I * (β : ℂ) * (y : ℂ) + (Real.pi : ℂ) * Complex.I := by
            have hne : (α : ℂ) - (β : ℂ) ≠ 0 :=
              sub_ne_zero.mpr (Complex.ofReal_injective.ne hαβ)
            simp only [y]; push_cast; field_simp; ring
          rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
        let C : ℂ := u * (-2 * Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)))
        have hC : C ≠ 0 := mul_ne_zero hu (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
        have hα0 : α = 0 := eq_zero_of_const_mul_cexp_eq_const C
            (w - Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) * w) hC fun x ↦ by
          have hxy := hrel (x + y)
          have hx := congrArg (Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) * ·) (hrel x)
          have hsplit : ∀ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * ((x + y : ℝ) : ℂ)) =
              Complex.exp (Complex.I * (ω : ℂ) * (y : ℂ)) *
                Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) := fun ω ↦ by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hsplit α, hsplit β, hexpy] at hxy
          calc C * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ))
              = (u * (-Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) *
                  Complex.exp (Complex.I * (α : ℂ) * (x : ℂ))) +
                  v * (Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) *
                  Complex.exp (Complex.I * (β : ℂ) * (x : ℂ)))) -
                  Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) *
                    (u * Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) +
                    v * Complex.exp (Complex.I * (β : ℂ) * (x : ℂ))) := by
                simp only [C]; ring
            _ = w - Complex.exp (Complex.I * (β : ℂ) * (y : ℂ)) * w := by rw [hxy, hx]
        exact absurd hα0 hα

/-- Tangential phase matching across the planar interface $z = d_1$: if the sum of non-vanishing
incident and reflected plane waves equals the transmitted plane wave everywhere on $z = d_1$, then
their tangential wavenumbers coincide ($k_{xr} = k_x$ and $k_{xt} = k_x$). -/
theorem phase_matching_of_interface_continuity
    {Ei Er Et : ℂ} {kx k1z kxr kzr kxt kzt d₁ : ℝ}
    (hEi : Ei ≠ 0) (hEr : Er ≠ 0) (hEt : Et ≠ 0)
    (hcont : ∀ r : EuclideanSpace ℝ (Fin 3), r 2 = d₁ →
      incidentPlaneWave Ei kx k1z r + reflectedPlaneWave Er kxr kzr d₁ r =
        transmittedPlaneWave Et kxt kzt k1z d₁ r) :
    kxr = kx ∧ kxt = kx := by
  let u : ℂ := Ei * Complex.exp (Complex.I * ((k1z * d₁ : ℝ) : ℂ))
  let v : ℂ := Er * Complex.exp (Complex.I * ((kzr * d₁ : ℝ) : ℂ))
  let w : ℂ := Et * Complex.exp (Complex.I * ((k1z * d₁ : ℝ) : ℂ))
  have hu : u ≠ 0 := mul_ne_zero hEi (Complex.exp_ne_zero _)
  have hv : v ≠ 0 := mul_ne_zero hEr (Complex.exp_ne_zero _)
  have hw : w ≠ 0 := mul_ne_zero hEt (Complex.exp_ne_zero _)
  have hline : ∀ x : ℝ, u * Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) +
      v * Complex.exp (Complex.I * (kxr : ℂ) * (x : ℂ)) =
      w * Complex.exp (Complex.I * (kxt : ℂ) * (x : ℂ)) := fun x ↦ by
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x, 0, d₁]
    have hcr := hcont r rfl; have hr0 : r 0 = x := rfl; have hr2 : r 2 = d₁ := rfl
    have hinc : incidentPlaneWave Ei kx k1z r =
        u * Complex.exp (Complex.I * (kx : ℂ) * (x : ℂ)) := by
      rw [incidentPlaneWave_apply, hr0, hr2, cexp_linear_phase]; simp only [u]; ring
    have hrefl : reflectedPlaneWave Er kxr kzr d₁ r =
        v * Complex.exp (Complex.I * (kxr : ℂ) * (x : ℂ)) := by
      rw [reflectedPlaneWave_apply, hr0, hr2, show kxr * x - kzr * (d₁ - 2 * d₁) =
        kxr * x + kzr * d₁ by ring, cexp_linear_phase]
      simp only [v]; ring
    have htrans : transmittedPlaneWave Et kxt kzt k1z d₁ r =
        w * Complex.exp (Complex.I * (kxt : ℂ) * (x : ℂ)) := by
      rw [transmittedPlaneWave_apply, hr0, hr2, show kxt * x + kzt * (d₁ - d₁) =
        kxt * x + 0 by ring, cexp_linear_phase]
      simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero]; ring
    rwa [hinc, hrefl, htrans] at hcr
  rcases eq_of_add_cexp_eq_cexp hu hv hw hline with ⟨hkx, hkxr⟩
  exact ⟨hkxr.trans hkx.symm, hkx.symm⟩

/-- Snell's law of reflection in sine form: if $\kappa_1 \sin \theta_r = \kappa_1 \sin \theta_i$
with $\kappa_1 \ne 0$, then $\sin \theta_r = \sin \theta_i$. -/
theorem snell_reflection_sin_eq {κ₁ θ_i θ_r : ℝ} (hκ₁ : κ₁ ≠ 0)
    (h : κ₁ * Real.sin θ_r = κ₁ * Real.sin θ_i) : Real.sin θ_r = Real.sin θ_i :=
  mul_left_cancel₀ hκ₁ h

/-- Snell's law of reflection for incidence and reflection angles in $[-\pi/2, \pi/2]$: if
$\kappa_1 \sin \theta_r = \kappa_1 \sin \theta_i$ with $\kappa_1 \ne 0$, then $\theta_r =
\theta_i$. -/
theorem snell_reflection_angle_eq {κ₁ θ_i θ_r : ℝ} (hκ₁ : κ₁ ≠ 0)
    (hθi : θ_i ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hθr : θ_r ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (h : κ₁ * Real.sin θ_r = κ₁ * Real.sin θ_i) : θ_r = θ_i :=
  Real.injOn_sin hθr hθi (snell_reflection_sin_eq hκ₁ h)

/-- Snell's laws of reflection ($\sin \theta_r = \sin \theta_i$) and refraction
($\kappa_2 \sin \theta_t = \kappa_1 \sin \theta_i$) deduced directly from interface field
continuity across $z = d_1$ for $\kappa_1 \ne 0$ and non-vanishing wave amplitudes. -/
theorem snell_laws_of_interface_continuity
    {Ei Er Et : ℂ} {κ₁ κ₂ θ_i θ_r θ_t k1z kzr kzt d₁ : ℝ}
    (hEi : Ei ≠ 0) (hEr : Er ≠ 0) (hEt : Et ≠ 0) (hκ₁ : κ₁ ≠ 0)
    (hcont : ∀ r : EuclideanSpace ℝ (Fin 3), r 2 = d₁ →
      incidentPlaneWave Ei (κ₁ * Real.sin θ_i) k1z r +
        reflectedPlaneWave Er (κ₁ * Real.sin θ_r) kzr d₁ r =
        transmittedPlaneWave Et (κ₂ * Real.sin θ_t) kzt k1z d₁ r) :
    Real.sin θ_r = Real.sin θ_i ∧ κ₂ * Real.sin θ_t = κ₁ * Real.sin θ_i := by
  rcases phase_matching_of_interface_continuity hEi hEr hEt hcont with ⟨h1, h2⟩
  exact ⟨snell_reflection_sin_eq hκ₁ h1, h2⟩

private lemma sub_sq_pos_of_abs_le_of_lt {κ₁ κ₂ kx : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hkx : |kx| ≤ κ₁) : 0 < κ₂ ^ 2 - kx ^ 2 := by
  have habs : |kx| < κ₂ := lt_of_le_of_lt hkx hκ
  have hsq : kx ^ 2 < κ₂ ^ 2 := by
    rw [← sq_abs kx]; exact sq_lt_sq' (by linarith [abs_nonneg kx]) habs
  linarith

/-- Strict positivity of the transmitted longitudinal wavenumber
$\kappa_{2z} = \sqrt{\kappa_2^2 - k_x^2} > 0$ when $0 \le \kappa_1 < \kappa_2$ and
$|k_x| \le \kappa_1$ (no evanescent transmitted modes). -/
theorem transmitted_longitudinalWavenumber_pos {κ₁ κ₂ kx : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hkx : |kx| ≤ κ₁) : 0 < Real.sqrt (κ₂ ^ 2 - kx ^ 2) :=
  Real.sqrt_pos.mpr (sub_sq_pos_of_abs_le_of_lt hκ₁ hκ hkx)

/-- Real-valuedness of the complex longitudinal wavenumber branch
$\sqrt{\kappa_2^2 - k_x^2} \in \mathbb{R}_{>0} \subset \mathbb{C}$ when
$0 \le \kappa_1 < \kappa_2$ and $|k_x| \le \kappa_1$. -/
theorem complex_sqrt_transmitted_longitudinalWavenumber {κ₁ κ₂ kx : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hkx : |kx| ≤ κ₁) :
    Complex.sqrt (((κ₂ ^ 2 - kx ^ 2 : ℝ) : ℂ)) = ((Real.sqrt (κ₂ ^ 2 - kx ^ 2) : ℝ) : ℂ) := by
  have hx : 0 ≤ κ₂ ^ 2 - kx ^ 2 := (sub_sq_pos_of_abs_le_of_lt hκ₁ hκ hkx).le
  have hnorm : ‖((κ₂ ^ 2 - kx ^ 2 : ℝ) : ℂ)‖ = κ₂ ^ 2 - kx ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  rw [Complex.sqrt_eq_real_add_ite, hnorm, Complex.ofReal_re, Complex.ofReal_im]; simp

/-- Real dispersion relation $k_x^2 + \kappa_{2z}^2 = \kappa_2^2$ for
$\kappa_{2z} = \sqrt{\kappa_2^2 - k_x^2}$ when $0 \le \kappa_1 < \kappa_2$ and
$|k_x| \le \kappa_1$. -/
theorem dispersion_transmitted_longitudinalWavenumber {κ₁ κ₂ kx : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ < κ₂) (hkx : |kx| ≤ κ₁) :
    kx ^ 2 + Real.sqrt (κ₂ ^ 2 - kx ^ 2) ^ 2 = κ₂ ^ 2 := by
  rw [Real.sq_sqrt (sub_sq_pos_of_abs_le_of_lt hκ₁ hκ hkx).le]; ring

end PhaseMatchingAndSnell

/-! ### Boundary Linear System and Fresnel Reflection/Transmission Coefficients -/

section FresnelCoefficients

/-- Fresnel reflection coefficient
$R_- = \frac{\mu_2 \kappa_{1z} - \mu_1 \kappa_{2z}}{\mu_2 \kappa_{1z} + \mu_1 \kappa_{2z}}$
at a planar interface separating media with parameters $(\mu_1, \kappa_{1z})$ and
$(\mu_2, \kappa_{2z})$. -/
noncomputable def fresnelReflection (μ₁ μ₂ κ₁z κ₂z : ℝ) : ℝ :=
  (μ₂ * κ₁z - μ₁ * κ₂z) / (μ₂ * κ₁z + μ₁ * κ₂z)

/-- Evaluation of `PaperLib.Electromagnetism.fresnelReflection`. -/
lemma fresnelReflection_apply (μ₁ μ₂ κ₁z κ₂z : ℝ) :
    fresnelReflection μ₁ μ₂ κ₁z κ₂z = (μ₂ * κ₁z - μ₁ * κ₂z) / (μ₂ * κ₁z + μ₁ * κ₂z) := by rfl

/-- Fresnel transmission coefficient
$T_+ = \frac{2 \mu_2 \kappa_{1z}}{\mu_2 \kappa_{1z} + \mu_1 \kappa_{2z}}$
at a planar interface separating media with parameters $(\mu_1, \kappa_{1z})$ and
$(\mu_2, \kappa_{2z})$. -/
noncomputable def fresnelTransmission (μ₁ μ₂ κ₁z κ₂z : ℝ) : ℝ :=
  (2 * μ₂ * κ₁z) / (μ₂ * κ₁z + μ₁ * κ₂z)

/-- Evaluation of `PaperLib.Electromagnetism.fresnelTransmission`. -/
lemma fresnelTransmission_apply (μ₁ μ₂ κ₁z κ₂z : ℝ) :
    fresnelTransmission μ₁ μ₂ κ₁z κ₂z = (2 * μ₂ * κ₁z) / (μ₂ * κ₁z + μ₁ * κ₂z) := by rfl

/-- Fresnel interface identity $1 + R_- = T_+$ whenever
$\mu_2 \kappa_{1z} + \mu_1 \kappa_{2z} \ne 0$. -/
theorem one_add_fresnelReflection {μ₁ μ₂ κ₁z κ₂z : ℝ} (hden : μ₂ * κ₁z + μ₁ * κ₂z ≠ 0) :
    1 + fresnelReflection μ₁ μ₂ κ₁z κ₂z = fresnelTransmission μ₁ μ₂ κ₁z κ₂z := by
  rw [fresnelReflection_apply, fresnelTransmission_apply]; field_simp; ring

/-- Equivalence between the $2 \times 2$ planar interface boundary linear system and the explicit
Fresnel reflection and transmission amplitude relations. -/
theorem fresnel_boundary_system_iff {μ₁ μ₂ κ₁z κ₂z : ℝ} {Ei Er Et : ℂ}
    (hμ₂ : μ₂ ≠ 0) (hκ₁ : κ₁z ≠ 0) (hden : μ₂ * κ₁z + μ₁ * κ₂z ≠ 0) :
    (Ei + Er = Et ∧ Ei - Er = (((μ₁ * κ₂z) / (μ₂ * κ₁z) : ℝ) : ℂ) * Et) ↔
      (Er = (fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℂ) * Ei ∧
        Et = (fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℂ) * Ei) := by
  have hμ₂c : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₂
  have hκ₁c : (κ₁z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ₁
  have hdenc : (μ₂ : ℂ) * (κ₁z : ℂ) + (μ₁ : ℂ) * (κ₂z : ℂ) ≠ 0 := by
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_add] using Complex.ofReal_ne_zero.mpr hden
  simp only [fresnelReflection_apply, fresnelTransmission_apply]; push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have hEt : Et = (2 * (μ₂ : ℂ) * (κ₁z : ℂ)) /
        ((μ₂ : ℂ) * (κ₁z : ℂ) + (μ₁ : ℂ) * (κ₂z : ℂ)) * Ei := by
      have hlin : (2 : ℂ) * Ei =
          (1 + ((μ₁ : ℂ) * (κ₂z : ℂ)) / ((μ₂ : ℂ) * (κ₁z : ℂ))) * Et := by
        linear_combination h1 + h2
      have hmul : Et * ((μ₂ : ℂ) * (κ₁z : ℂ) + (μ₁ : ℂ) * (κ₂z : ℂ)) =
          (2 * (μ₂ : ℂ) * (κ₁z : ℂ)) * Ei := by
        have h1' := congrArg ((μ₂ : ℂ) * (κ₁z : ℂ) * ·) hlin
        calc Et * ((μ₂ : ℂ) * (κ₁z : ℂ) + (μ₁ : ℂ) * (κ₂z : ℂ))
            = (μ₂ : ℂ) * (κ₁z : ℂ) *
                ((1 + ((μ₁ : ℂ) * (κ₂z : ℂ)) / ((μ₂ : ℂ) * (κ₁z : ℂ))) * Et) := by field_simp
          _ = (μ₂ : ℂ) * (κ₁z : ℂ) * ((2 : ℂ) * Ei) := h1'.symm
          _ = (2 * (μ₂ : ℂ) * (κ₁z : ℂ)) * Ei := by ring
      rw [eq_div_of_mul_eq hdenc hmul, div_mul_eq_mul_div]
    refine ⟨?_, hEt⟩
    have hEr : Er = Et - Ei := eq_sub_of_add_eq' h1
    rw [hEr, hEt]; field_simp; ring
  · rintro ⟨hEr, hEt⟩
    refine ⟨?_, ?_⟩ <;> · rw [hEr, hEt]; field_simp; ring

private lemma deriv_incidentPlaneWave_z (Ei : ℂ) (kx kz : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s : ℝ ↦ incidentPlaneWave Ei kx kz
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) t =
      Complex.I * (kz : ℂ) * incidentPlaneWave Ei kx kz
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 t)) := by
  simp_rw [incidentPlaneWave_eq_scalarPlaneWave]; rw [deriv_scalarPlaneWave_coord]; rfl

private lemma deriv_reflectedPlaneWave_z (Er : ℂ) (kxr kzr d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s : ℝ ↦ reflectedPlaneWave Er kxr kzr d₁
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) t =
      -Complex.I * (kzr : ℂ) * reflectedPlaneWave Er kxr kzr d₁
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 t)) := by
  simp_rw [reflectedPlaneWave_eq_scalarPlaneWave]; rw [deriv_scalarPlaneWave_coord]
  simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_neg]; ring

private lemma deriv_transmittedPlaneWave_z (Et : ℂ) (kxt kzt k1z d₁ : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s : ℝ ↦ transmittedPlaneWave Et kxt kzt k1z d₁
      (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) t =
      Complex.I * (kzt : ℂ) * transmittedPlaneWave Et kxt kzt k1z d₁
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 t)) := by
  simp_rw [transmittedPlaneWave_eq_scalarPlaneWave]; rw [deriv_scalarPlaneWave_coord]; rfl

/-- Verification that the Fresnel reflection and transmission amplitudes $E_r = R_- E_i$ and
$E_t = T_+ E_i$ with phase-matched wavenumbers satisfy both field continuity $e_i + e_r = e_t$ and
normal-derivative flux continuity $\mu_1^{-1} \partial_z (e_i + e_r) = \mu_2^{-1} \partial_z e_t$
at every point on the interface $z = d_1$. -/
theorem interface_continuity_of_fresnel {μ₁ μ₂ kx κ₁z κ₂z d₁ : ℝ} {Ei : ℂ}
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hden : μ₂ * κ₁z + μ₁ * κ₂z ≠ 0)
    (r : EuclideanSpace ℝ (Fin 3)) (hr : r 2 = d₁) :
    incidentPlaneWave Ei kx κ₁z r +
        reflectedPlaneWave (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei) kx κ₁z d₁ r =
      transmittedPlaneWave (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
        kx κ₂z κ₁z d₁ r ∧
    ((μ₁⁻¹ : ℝ) : ℂ) * deriv (fun s : ℝ ↦
        incidentPlaneWave Ei kx κ₁z (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s)) +
        reflectedPlaneWave (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei) kx κ₁z d₁
          (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) d₁ =
      ((μ₂⁻¹ : ℝ) : ℂ) * deriv (fun s : ℝ ↦
        transmittedPlaneWave (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
          kx κ₂z κ₁z d₁ (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) d₁ := by
  let P : ℂ := Complex.exp (Complex.I * ((kx * r 0 + κ₁z * d₁ : ℝ) : ℂ))
  have hr_upd : WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 d₁) = r := by
    rw [← hr]; exact toLp_update_self r 2
  have hinc : incidentPlaneWave Ei kx κ₁z r = Ei * P := by simp [incidentPlaneWave_apply, hr, P]
  have hrefl : reflectedPlaneWave (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
      kx κ₁z d₁ r = ((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei * P := by
    simp only [reflectedPlaneWave_apply, hr]
    rw [show kx * r 0 - κ₁z * (d₁ - 2 * d₁) = kx * r 0 + κ₁z * d₁ by ring]
  have htrans : transmittedPlaneWave (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
      kx κ₂z κ₁z d₁ r = ((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei * P := by
    simp only [transmittedPlaneWave_apply, hr, sub_self, mul_zero, add_zero, P]
    rw [mul_assoc (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei), ← Complex.exp_add,
      ← mul_add, ← Complex.ofReal_add]
  refine ⟨?_, ?_⟩
  · rw [hinc, hrefl, htrans]
    have h1 : (1 : ℂ) + (fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℂ) =
        (fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℂ) := by
      exact_mod_cast one_add_fresnelReflection hden
    calc Ei * P + (fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℂ) * Ei * P
        = (1 + (fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℂ)) * Ei * P := by ring
      _ = (fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℂ) * Ei * P := by rw [h1]
  · have hd_inc : DifferentiableAt ℝ (fun s : ℝ ↦ incidentPlaneWave Ei kx κ₁z
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) d₁ := by
      simp_rw [incidentPlaneWave_eq_scalarPlaneWave]
      exact (hasDerivAt_scalarPlaneWave_coord Ei
        (WithLp.toLp 2 ![kx, 0, κ₁z]) r 2 d₁).differentiableAt
    have hd_refl : DifferentiableAt ℝ (fun s : ℝ ↦ reflectedPlaneWave
        (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei) kx κ₁z d₁
        (WithLp.toLp 2 (Function.update (WithLp.ofLp r) 2 s))) d₁ := by
      simp_rw [reflectedPlaneWave_eq_scalarPlaneWave]
      exact (hasDerivAt_scalarPlaneWave_coord _
        (WithLp.toLp 2 ![kx, 0, -κ₁z]) r 2 d₁).differentiableAt
    rw [deriv_fun_add hd_inc hd_refl, deriv_incidentPlaneWave_z, deriv_reflectedPlaneWave_z,
      deriv_transmittedPlaneWave_z, hr_upd, hinc, hrefl, htrans]
    have hμ₁c : (μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁
    have hμ₂c : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₂
    have hdenc : (κ₁z : ℂ) * (μ₂ : ℂ) + (μ₁ : ℂ) * (κ₂z : ℂ) ≠ 0 := by
      simpa [← Complex.ofReal_mul, ← Complex.ofReal_add, mul_comm] using
        Complex.ofReal_ne_zero.mpr hden
    simp only [fresnelReflection_apply, fresnelTransmission_apply]; push_cast; field_simp; ring

/-- Coordinate-tuple specialization of `interface_continuity_of_fresnel` at $(x, y, d_1)$. -/
theorem interface_continuity_of_fresnel_coord {μ₁ μ₂ kx κ₁z κ₂z x y d₁ : ℝ} {Ei : ℂ}
    (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0) (hden : μ₂ * κ₁z + μ₁ * κ₂z ≠ 0) :
    incidentPlaneWave Ei kx κ₁z (WithLp.toLp 2 ![x, y, d₁]) +
        reflectedPlaneWave (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei) kx κ₁z d₁
          (WithLp.toLp 2 ![x, y, d₁]) =
      transmittedPlaneWave (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
        kx κ₂z κ₁z d₁ (WithLp.toLp 2 ![x, y, d₁]) ∧
    ((μ₁⁻¹ : ℝ) : ℂ) * deriv (fun s : ℝ ↦
        incidentPlaneWave Ei kx κ₁z (WithLp.toLp 2 ![x, y, s]) +
        reflectedPlaneWave (((fresnelReflection μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei) kx κ₁z d₁
          (WithLp.toLp 2 ![x, y, s])) d₁ =
      ((μ₂⁻¹ : ℝ) : ℂ) * deriv (fun s : ℝ ↦
        transmittedPlaneWave (((fresnelTransmission μ₁ μ₂ κ₁z κ₂z : ℝ) : ℂ) * Ei)
          kx κ₂z κ₁z d₁ (WithLp.toLp 2 ![x, y, s])) d₁ := by
  have hupd : ∀ s : ℝ,
      WithLp.toLp 2 (Function.update (WithLp.ofLp (WithLp.toLp 2 ![x, y, d₁])) 2 s) =
        WithLp.toLp 2 ![x, y, s] := fun s ↦ by ext i; fin_cases i <;> rfl
  simpa [hupd] using interface_continuity_of_fresnel hμ₁ hμ₂ hden (WithLp.toLp 2 ![x, y, d₁]) rfl

/-- Energy-flux conservation identity across a lossless planar interface under minimal algebraic
non-vanishing denominator hypothesis: $R_-^2 + \frac{\mu_1 \kappa_{2z}}{\mu_2 \kappa_{1z}} T_+^2 =
1$. -/
theorem fresnel_energy_flux_conservation_of_ne_zero {μ₁ μ₂ κ₁z κ₂z : ℝ}
    (hden : μ₂ * κ₁z + μ₁ * κ₂z ≠ 0) :
    fresnelReflection μ₁ μ₂ κ₁z κ₂z ^ 2 +
      ((μ₁ * κ₂z) / (μ₂ * κ₁z)) * fresnelTransmission μ₁ μ₂ κ₁z κ₂z ^ 2 = 1 := by
  rw [fresnelReflection_apply, fresnelTransmission_apply]; field_simp; ring

/-- Energy-flux conservation across a lossless planar interface for positive permeabilities
$\mu_1, \mu_2 > 0$, positive incident longitudinal wavenumber $\kappa_{1z} > 0$, and non-negative
transmitted longitudinal wavenumber $\kappa_{2z} \ge 0$. -/
theorem fresnel_energy_flux_conservation {μ₁ μ₂ κ₁z κ₂z : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hκ₁ : 0 < κ₁z) (hκ₂ : 0 ≤ κ₂z) :
    fresnelReflection μ₁ μ₂ κ₁z κ₂z ^ 2 +
      ((μ₁ * κ₂z) / (μ₂ * κ₁z)) * fresnelTransmission μ₁ μ₂ κ₁z κ₂z ^ 2 = 1 :=
  fresnel_energy_flux_conservation_of_ne_zero (by positivity)

/-- Passive reflection bound $|R_-| \le 1$ for non-negative media and longitudinal wavenumbers
$\mu_1, \mu_2, \kappa_{1z}, \kappa_{2z} \ge 0$. -/
theorem abs_fresnelReflection_le_one {μ₁ μ₂ κ₁z κ₂z : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hκ₁ : 0 ≤ κ₁z) (hκ₂ : 0 ≤ κ₂z) :
    |fresnelReflection μ₁ μ₂ κ₁z κ₂z| ≤ 1 := by
  rw [fresnelReflection_apply, abs_div]
  have hab : |μ₂ * κ₁z - μ₁ * κ₂z| ≤ μ₂ * κ₁z + μ₁ * κ₂z :=
    abs_sub_le_iff.mpr ⟨by linarith [mul_nonneg hμ₁ hκ₂], by linarith [mul_nonneg hμ₂ hκ₁]⟩
  have hden_nonneg : 0 ≤ μ₂ * κ₁z + μ₁ * κ₂z := by positivity
  rw [abs_of_nonneg hden_nonneg]
  by_cases hden : μ₂ * κ₁z + μ₁ * κ₂z = 0
  · simp [hden]
  · exact (div_le_one (lt_of_le_of_ne hden_nonneg (Ne.symm hden))).mpr hab

/-- Strict sub-unit reflection bound $|R_-| < 1$ for strictly positive media and longitudinal
wavenumbers $\mu_1, \mu_2, \kappa_{1z}, \kappa_{2z} > 0$. -/
theorem abs_fresnelReflection_lt_one {μ₁ μ₂ κ₁z κ₂z : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hκ₁ : 0 < κ₁z) (hκ₂ : 0 < κ₂z) :
    |fresnelReflection μ₁ μ₂ κ₁z κ₂z| < 1 := by
  rw [fresnelReflection_apply, abs_div]
  have hab : |μ₂ * κ₁z - μ₁ * κ₂z| < μ₂ * κ₁z + μ₁ * κ₂z :=
    abs_sub_lt_iff.mpr ⟨by linarith [mul_pos hμ₁ hκ₂], by linarith [mul_pos hμ₂ hκ₁]⟩
  have hden : 0 < μ₂ * κ₁z + μ₁ * κ₂z := by positivity
  rw [abs_of_pos hden]
  exact (div_lt_one hden).mpr hab

/-- For equal magnetic permeabilities $\mu_1 = \mu_2 = \mu > 0$ and strictly increasing
longitudinal wavenumber $0 < \kappa_{1z} < \kappa_{2z}$, the Fresnel transmission coefficient
satisfies $0 < T_+ < 1$. -/
theorem fresnelTransmission_pos_and_lt_one_of_eq_mu {μ κ₁z κ₂z : ℝ}
    (hμ : 0 < μ) (hκ₁ : 0 < κ₁z) (hκ : κ₁z < κ₂z) :
    0 < fresnelTransmission μ μ κ₁z κ₂z ∧ fresnelTransmission μ μ κ₁z κ₂z < 1 := by
  rw [fresnelTransmission_apply]
  have hκ₂ : 0 < κ₂z := lt_trans hκ₁ hκ
  have hden : 0 < μ * κ₁z + μ * κ₂z := by positivity
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Homogeneous interface specialization ($\mu_2 = \mu_1 = \mu \ne 0$ and
$\kappa_{2z} = \kappa_{1z} = \kappa_z \ne 0$): zero reflection $R_- = 0$ and unit transmission
$T_+ = 1$. -/
theorem fresnel_homogeneous {μ κz : ℝ} (hμ : μ ≠ 0) (hκ : κz ≠ 0) :
    fresnelReflection μ μ κz κz = 0 ∧ fresnelTransmission μ μ κz κz = 1 := by
  refine ⟨by simp [fresnelReflection_apply], ?_⟩
  rw [fresnelTransmission_apply]
  have hden : μ * κz + μ * κz ≠ 0 := by
    have h2 : (2 : ℝ) * (μ * κz) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero hμ hκ)
    rwa [two_mul] at h2
  rw [div_eq_one_iff_eq hden]; ring

/-- Perfect magnetic/electric wall specialization ($\mu_2 = 0$, $\mu_1 \ne 0$,
$\kappa_{2z} \ne 0$): total phase-reversing reflection $R_- = -1$ and zero transmission $T_+ = 0$.
-/
theorem fresnel_perfectConductor {μ₁ κ₁z κ₂z : ℝ} (hμ₁ : μ₁ ≠ 0) (hκ₂ : κ₂z ≠ 0) :
    fresnelReflection μ₁ 0 κ₁z κ₂z = -1 ∧ fresnelTransmission μ₁ 0 κ₁z κ₂z = 0 := by
  refine ⟨?_, by simp [fresnelTransmission_apply]⟩
  rw [fresnelReflection_apply]
  have hden : 0 * κ₁z + μ₁ * κ₂z ≠ 0 := by simpa using mul_ne_zero hμ₁ hκ₂
  field_simp; ring

private theorem fresnel_normal_incidence_glass_witness :
    fresnelReflection 1 1 1 (3 / 2) = -(1 / 5) ∧ fresnelTransmission 1 1 1 (3 / 2) = 4 / 5 := by
  constructor <;> norm_num [fresnelReflection_apply, fresnelTransmission_apply]

private theorem fresnel_normal_incidence_scaled_witness {κ₀ : ℝ} (hκ₀ : κ₀ ≠ 0) :
    fresnelReflection 1 1 κ₀ ((3 / 2) * κ₀) = -(1 / 5) ∧
      fresnelTransmission 1 1 κ₀ ((3 / 2) * κ₀) = 4 / 5 := by
  constructor <;> · simp only [fresnelReflection_apply, fresnelTransmission_apply]; field_simp; ring

private theorem fresnel_oblique_incidence_witness :
    let κ₁ : ℝ := 1; let κ₂ : ℝ := 2; let kx : ℝ := 1 / 2
    let κ₁z : ℝ := Real.sqrt (κ₁ ^ 2 - kx ^ 2)
    let κ₂z : ℝ := Real.sqrt (κ₂ ^ 2 - kx ^ 2)
    0 < κ₁z ∧ 0 < κ₂z ∧ |fresnelReflection 1 1 κ₁z κ₂z| < 1 ∧
      fresnelReflection 1 1 κ₁z κ₂z ^ 2 +
        ((1 * κ₂z) / (1 * κ₁z)) * fresnelTransmission 1 1 κ₁z κ₂z ^ 2 = 1 := by
  intro κ₁ κ₂ kx κ₁z κ₂z
  have hκ₁z : 0 < κ₁z :=
    transmitted_longitudinalWavenumber_pos (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num)
  have hκ₂z : 0 < κ₂z :=
    transmitted_longitudinalWavenumber_pos (by norm_num) (by norm_num : (1 : ℝ) < 2) (by norm_num)
  refine ⟨hκ₁z, hκ₂z, abs_fresnelReflection_lt_one zero_lt_one zero_lt_one hκ₁z hκ₂z,
    fresnel_energy_flux_conservation zero_lt_one zero_lt_one hκ₁z hκ₂z.le⟩

end FresnelCoefficients

end PaperLib.Electromagnetism

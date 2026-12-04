module

public import PaperLib.Analysis.PDE.Magnetohydrodynamics.System

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Equilibria and Translating Vortices in Ideal Magnetohydrodynamics

Exact analytical equilibrium solutions for the 2D ideal magnetohydrodynamics (MHD) system with
vertical gravity: the isothermal exponential magnetohydrostatic and hydrodynamic atmospheres
(together with their discrete vertical Neumann shift ratios), the translating Balsara MHD vortex
with sharp global pressure positivity bounds via `Real.add_one_le_exp` and exact classical
solution proof, plasma $\beta$ pressure-dominance characterizations, and planar magnetic velocity
projections.

## Main definitions

* Exponential atmosphere: `PaperLib.Magnetohydrodynamics.exponentialAtmosphere`.
* Translating Balsara MHD vortex: `PaperLib.Magnetohydrodynamics.balsaraVortexPressure`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex`.
* Planar magnetic velocity projections: `PaperLib.Magnetohydrodynamics.velocityParallel`,
  `PaperLib.Magnetohydrodynamics.velocityPerp`.

## Main results

* Exponential atmospheres: `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_density`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_magneticField`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_velocity`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_pressure`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_isPhysical`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_isSolenoidal2D`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_isClassicalMHDSolution2D`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_isClassicalMHDSolution2D_div`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_hydro_isClassicalMHDSolution2D`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_density_sub_dy`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_density_add_dy`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_pressure_sub_dy`,
  `PaperLib.Magnetohydrodynamics.exponentialAtmosphere_pressure_add_dy`.
* Translating Balsara MHD vortex: `PaperLib.Magnetohydrodynamics.balsaraVortex_density`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_velocity`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_magneticField`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_pressure`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_isSolenoidal2D`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_pressure_ge_of_sq_le`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_pressure_ge_of_le_sq`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_unit_pressure_ge_half`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_unit_isPhysical`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_isClassicalMHDSolution2D`,
  `PaperLib.Magnetohydrodynamics.balsaraVortex_unit_isClassicalMHDSolution2D`.
* Plasma $\beta$ and velocity projections:
  `PaperLib.Magnetohydrodynamics.magneticEnergy_lt_pressure_iff_one_lt_plasmaBeta`,
  `PaperLib.Magnetohydrodynamics.pressure_lt_magneticEnergy_iff_plasmaBeta_lt_one`,
  `PaperLib.Magnetohydrodynamics.velocityParallel_sq_add_velocityPerp_sq`,
  `PaperLib.Magnetohydrodynamics.velocityParallel_vertical`.

## References

* D. S. Balsara and D. S. Spicer, *A Staggered Mesh Algorithm Using High Order Godunov Fluxes
  to Ensure Solenoidal Magnetic Fields in Magnetohydrodynamic Simulations*, Journal of
  Computational Physics, 1999, DOI `10.1006/jcph.1998.6153`.
* D. S. Balsara, *Divergence-free reconstruction of magnetic fields and WENO schemes for
  magnetohydrodynamics*, Journal of Computational Physics, 2009,
  DOI `10.1016/j.jcp.2009.03.038`.
* M. Brio and C.-C. Wu, *An upwind differencing scheme for the equations of ideal
  magnetohydrodynamics*, Journal of Computational Physics, 1988,
  DOI `10.1016/0021-9991(88)90120-9`.
* R. J. LeVeque, *Numerical Methods for Conservation Laws*, Birkhäuser, 1992,
  DOI `10.1007/978-3-0348-8629-1`.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer, 2016,
  DOI `10.1007/978-3-662-49451-6`.
-/

public section
noncomputable section
namespace PaperLib.Magnetohydrodynamics

/-! ### 1. Exponential magnetohydrostatic and hydrodynamic atmospheres -/

section ExponentialAtmosphere

/-- Isothermal exponential magnetohydrostatic atmosphere with reference density $\rho_0$, reference
pressure $p_0$, scale height $H$, and vertical magnetic field strength $\mu$ (purely hydrodynamic
when $\mu = 0$). -/
def exponentialAtmosphere (γ ρ₀ p₀ H μ : ℝ) (_x y : ℝ) : Fin 8 → ℝ :=
  primToCons γ ![ρ₀ * Real.exp (-y / H), 0, 0, 0, p₀ * Real.exp (-y / H), 0, μ, 0]

theorem exponentialAtmosphere_def (γ ρ₀ p₀ H μ x y : ℝ) :
    exponentialAtmosphere γ ρ₀ p₀ H μ x y =
      primToCons γ ![ρ₀ * Real.exp (-y / H), 0, 0, 0, p₀ * Real.exp (-y / H), 0, μ, 0] := by rfl

@[simp, grind =] theorem exponentialAtmosphere_density (γ ρ₀ p₀ H μ x y : ℝ) :
    density (exponentialAtmosphere γ ρ₀ p₀ H μ x y) = ρ₀ * Real.exp (-y / H) := by
  simp [exponentialAtmosphere_def]

@[simp, grind =] theorem exponentialAtmosphere_magneticField (γ ρ₀ p₀ H μ x y : ℝ) :
    magneticField (exponentialAtmosphere γ ρ₀ p₀ H μ x y) = ![0, μ, 0] := by
  simp [exponentialAtmosphere_def]

/-- The exponential atmosphere is at rest ($\mathbf{u} = 0$) whenever $\rho_0 > 0$. -/
theorem exponentialAtmosphere_velocity {γ ρ₀ p₀ H μ x y : ℝ} (hρ₀ : 0 < ρ₀) :
    velocity (exponentialAtmosphere γ ρ₀ p₀ H μ x y) = ![0, 0, 0] := by
  rw [exponentialAtmosphere_def]
  exact velocity_primToCons (ne_of_gt (mul_pos hρ₀ (Real.exp_pos _)))

/-- Thermal pressure of the exponential atmosphere when $\gamma \neq 1$ and $\rho_0 > 0$. -/
theorem exponentialAtmosphere_pressure {γ ρ₀ p₀ H μ x y : ℝ} (hγ : γ ≠ 1) (hρ₀ : 0 < ρ₀) :
    pressure γ (exponentialAtmosphere γ ρ₀ p₀ H μ x y) = p₀ * Real.exp (-y / H) := by
  rw [exponentialAtmosphere_def]
  exact pressure_primToCons hγ (ne_of_gt (mul_pos hρ₀ (Real.exp_pos _)))

/-- Global physical admissibility of the exponential atmosphere when $\gamma > 1$, $\rho_0 > 0$,
and $p_0 > 0$. -/
theorem exponentialAtmosphere_isPhysical {γ ρ₀ p₀ H μ x y : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) :
    IsPhysical γ (exponentialAtmosphere γ ρ₀ p₀ H μ x y) := by
  rw [exponentialAtmosphere_def, isPhysical_primToCons_iff]
  exact ⟨hγ, mul_pos hρ₀ (Real.exp_pos _), mul_pos hp₀ (Real.exp_pos _)⟩

/-- Global 2D solenoidality of the exponential atmosphere's uniform vertical magnetic field
$(0, \mu, 0)$. -/
theorem exponentialAtmosphere_isSolenoidal2D (γ ρ₀ p₀ H μ : ℝ) :
    IsSolenoidal2D (fun x y ↦ magneticField (exponentialAtmosphere γ ρ₀ p₀ H μ x y)) Set.univ := by
  simpa using isSolenoidal2D_const ![0, μ, 0] Set.univ

/-- The exponential atmosphere is a global classical stationary 2D ideal MHD solution with vertical
gravity $g$ whenever $\gamma > 1$, $\rho_0 > 0$, $p_0 > 0$, $H \neq 0$, and $p_0 = g \rho_0 H$. -/
theorem exponentialAtmosphere_isClassicalMHDSolution2D {γ g ρ₀ p₀ H : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hH : H ≠ 0) (hp : p₀ = g * ρ₀ * H) (μ : ℝ) :
    IsClassicalMHDSolution2D γ g
      (fun x y _ ↦ exponentialAtmosphere γ ρ₀ p₀ H μ x y) Set.univ := by
  have hγ1 : γ ≠ 1 := ne_of_gt hγ
  apply isClassicalMHDSolution2D_of_hasDerivAt; intro x y t _
  have hphys := exponentialAtmosphere_isPhysical (H := H) (μ := μ) (x := x) (y := y) hγ hρ₀ hp₀
  have hfx_const : (fun s ↦ mhdFlux γ (exponentialAtmosphere γ ρ₀ p₀ H μ s y) 0) =
      fun _ ↦ mhdFlux γ (exponentialAtmosphere γ ρ₀ p₀ H μ x y) 0 := by
    ext s i; simp [exponentialAtmosphere_def]
  have hgy_eq : (fun s ↦ mhdFlux γ (exponentialAtmosphere γ ρ₀ p₀ H μ x s) 1) = fun s ↦
      ![0, 0, p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2, 0, 0, 0, 0, 0] := funext fun s ↦ by
    rw [exponentialAtmosphere_def,
      mhdFlux_primToCons_one hγ1 (ne_of_gt (mul_pos hρ₀ (Real.exp_pos _)))]
    ext i; fin_cases i <;> simp
  have hdp : HasDerivAt (fun s : ℝ ↦ p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2)
      (-(ρ₀ * Real.exp (-y / H) * g)) y := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / H) (-1 / H) y := by
      simpa using ((hasDerivAt_id y).neg).div_const H
    have hexp : HasDerivAt (fun s : ℝ ↦ p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2)
        (p₀ * (Real.exp (-y / H) * (-1 / H))) y := (hlin.exp.const_mul p₀).add_const _
    have hval : p₀ * (Real.exp (-y / H) * (-1 / H)) = -(ρ₀ * Real.exp (-y / H) * g) := by
      rw [hp]; field_simp [hH]
    rwa [hval] at hexp
  have hdy : HasDerivAt (fun s ↦ mhdFlux γ (exponentialAtmosphere γ ρ₀ p₀ H μ x s) 1)
      ![0, 0, -(ρ₀ * Real.exp (-y / H) * g), 0, 0, 0, 0, 0] y := by
    rw [hgy_eq, hasDerivAt_pi]
    intro i; fin_cases i <;> first | exact hdp | exact hasDerivAt_const y 0
  have hdx : HasDerivAt (fun s ↦ mhdFlux γ (exponentialAtmosphere γ ρ₀ p₀ H μ s y) 0) 0 x := by
    rw [hfx_const]; exact hasDerivAt_const x _
  refine ⟨hphys, 0, 0, ![0, 0, -(ρ₀ * Real.exp (-y / H) * g), 0, 0, 0, 0, 0],
    hasDerivAt_const t _, hdx, hdy, ?_⟩
  rw [exponentialAtmosphere_def, verticalGravSource_primToCons]
  ext i; fin_cases i <;> simp [neg_mul]

/-- Scale-height specialization $H = p_0 / (g \rho_0)$ for $g \neq 0$. -/
theorem exponentialAtmosphere_isClassicalMHDSolution2D_div {γ g ρ₀ p₀ : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hg : g ≠ 0) (μ : ℝ) :
    let H := p₀ / (g * ρ₀)
    IsClassicalMHDSolution2D γ g
      (fun x y _ ↦ exponentialAtmosphere γ ρ₀ p₀ H μ x y) Set.univ :=
  exponentialAtmosphere_isClassicalMHDSolution2D hγ hρ₀ hp₀
    (div_ne_zero hp₀.ne' (mul_ne_zero hg hρ₀.ne')) (by field_simp [hg, hρ₀.ne']) μ

/-- Purely hydrodynamic ($\mu = 0$) specialization of `exponentialAtmosphere`. -/
theorem exponentialAtmosphere_hydro_isClassicalMHDSolution2D {γ g ρ₀ p₀ H : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hH : H ≠ 0) (hp : p₀ = g * ρ₀ * H) :
    IsClassicalMHDSolution2D γ g
      (fun x y _ ↦ exponentialAtmosphere γ ρ₀ p₀ H 0 x y) Set.univ :=
  exponentialAtmosphere_isClassicalMHDSolution2D hγ hρ₀ hp₀ hH hp 0

/-- Vertical downward Neumann exponential shift identity for atmospheric density. -/
theorem exponentialAtmosphere_density_sub_dy {γ ρ₀ p₀ H μ x y dy : ℝ} (hH : H ≠ 0) :
    density (exponentialAtmosphere γ ρ₀ p₀ H μ x (y - dy)) =
      density (exponentialAtmosphere γ ρ₀ p₀ H μ x y) * Real.exp (dy / H) := by
  simp only [exponentialAtmosphere_density]
  rw [show -(y - dy) / H = -y / H + dy / H by field_simp [hH]; ring, Real.exp_add, mul_assoc]

/-- Vertical upward Neumann exponential shift identity for atmospheric density. -/
theorem exponentialAtmosphere_density_add_dy {γ ρ₀ p₀ H μ x y dy : ℝ} (hH : H ≠ 0) :
    density (exponentialAtmosphere γ ρ₀ p₀ H μ x (y + dy)) =
      density (exponentialAtmosphere γ ρ₀ p₀ H μ x y) * Real.exp (-dy / H) := by
  simp only [exponentialAtmosphere_density]
  rw [show -(y + dy) / H = -y / H + -dy / H by field_simp [hH]; ring, Real.exp_add, mul_assoc]

/-- Vertical downward Neumann exponential shift identity for atmospheric thermal pressure. -/
theorem exponentialAtmosphere_pressure_sub_dy {γ ρ₀ p₀ H μ x y dy : ℝ}
    (hγ : γ ≠ 1) (hρ₀ : 0 < ρ₀) (hH : H ≠ 0) :
    pressure γ (exponentialAtmosphere γ ρ₀ p₀ H μ x (y - dy)) =
      pressure γ (exponentialAtmosphere γ ρ₀ p₀ H μ x y) * Real.exp (dy / H) := by
  rw [exponentialAtmosphere_pressure hγ hρ₀, exponentialAtmosphere_pressure hγ hρ₀]
  rw [show -(y - dy) / H = -y / H + dy / H by field_simp [hH]; ring, Real.exp_add, mul_assoc]

/-- Vertical upward Neumann exponential shift identity for atmospheric thermal pressure. -/
theorem exponentialAtmosphere_pressure_add_dy {γ ρ₀ p₀ H μ x y dy : ℝ}
    (hγ : γ ≠ 1) (hρ₀ : 0 < ρ₀) (hH : H ≠ 0) :
    pressure γ (exponentialAtmosphere γ ρ₀ p₀ H μ x (y + dy)) =
      pressure γ (exponentialAtmosphere γ ρ₀ p₀ H μ x y) * Real.exp (-dy / H) := by
  rw [exponentialAtmosphere_pressure hγ hρ₀, exponentialAtmosphere_pressure hγ hρ₀]
  rw [show -(y + dy) / H = -y / H + -dy / H by field_simp [hH]; ring, Real.exp_add, mul_assoc]

end ExponentialAtmosphere

/-! ### 2. Translating Balsara MHD vortex -/

section BalsaraVortex

/-- Thermal pressure profile of the translating Balsara MHD vortex with magnetic amplitude $m_p$,
velocity amplitude $\kappa_p$, and advection speed $(u_0, v_0)$. -/
def balsaraVortexPressure (mₚ κₚ u₀ v₀ x y t : ℝ) : ℝ :=
  let ξ := x - u₀ * t
  let η := y - v₀ * t
  let r2 := ξ ^ 2 + η ^ 2
  1 + ((mₚ ^ 2 / 2) * (1 - r2) - κₚ ^ 2 / 2) * Real.exp (1 - r2)

theorem balsaraVortexPressure_def (mₚ κₚ u₀ v₀ x y t : ℝ) :
    balsaraVortexPressure mₚ κₚ u₀ v₀ x y t =
      let ξ := x - u₀ * t
      let η := y - v₀ * t
      let r2 := ξ ^ 2 + η ^ 2
      1 + ((mₚ ^ 2 / 2) * (1 - r2) - κₚ ^ 2 / 2) * Real.exp (1 - r2) := by rfl

/-- Conservative state of the translating Balsara MHD vortex. -/
def balsaraVortex (γ mₚ κₚ u₀ v₀ : ℝ) (x y t : ℝ) : Fin 8 → ℝ :=
  let ξ := x - u₀ * t
  let η := y - v₀ * t
  let E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
  primToCons γ ![1, u₀ - κₚ * E₁ * η, v₀ + κₚ * E₁ * ξ, 0,
    balsaraVortexPressure mₚ κₚ u₀ v₀ x y t, -mₚ * E₁ * η, mₚ * E₁ * ξ, 0]

theorem balsaraVortex_def (γ mₚ κₚ u₀ v₀ x y t : ℝ) :
    balsaraVortex γ mₚ κₚ u₀ v₀ x y t =
      let ξ := x - u₀ * t
      let η := y - v₀ * t
      let E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
      primToCons γ ![1, u₀ - κₚ * E₁ * η, v₀ + κₚ * E₁ * ξ, 0,
        balsaraVortexPressure mₚ κₚ u₀ v₀ x y t, -mₚ * E₁ * η, mₚ * E₁ * ξ, 0] := by rfl

@[simp, grind =] theorem balsaraVortex_density (γ mₚ κₚ u₀ v₀ x y t : ℝ) :
    density (balsaraVortex γ mₚ κₚ u₀ v₀ x y t) = 1 := by
  simp [balsaraVortex_def]

/-- Velocity vector of the translating Balsara MHD vortex. -/
theorem balsaraVortex_velocity (γ mₚ κₚ u₀ v₀ x y t : ℝ) :
    velocity (balsaraVortex γ mₚ κₚ u₀ v₀ x y t) =
      let ξ := x - u₀ * t
      let η := y - v₀ * t
      let E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
      ![u₀ - κₚ * E₁ * η, v₀ + κₚ * E₁ * ξ, 0] := by
  rw [balsaraVortex_def]
  exact velocity_primToCons one_ne_zero

/-- Magnetic field vector of the translating Balsara MHD vortex. -/
@[simp, grind =] theorem balsaraVortex_magneticField (γ mₚ κₚ u₀ v₀ x y t : ℝ) :
    magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ x y t) =
      let ξ := x - u₀ * t
      let η := y - v₀ * t
      let E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
      ![-mₚ * E₁ * η, mₚ * E₁ * ξ, 0] := by
  simp [balsaraVortex_def]

/-- Thermal pressure of the translating Balsara MHD vortex when $\gamma \neq 1$. -/
theorem balsaraVortex_pressure {γ : ℝ} (hγ : γ ≠ 1) (mₚ κₚ u₀ v₀ x y t : ℝ) :
    pressure γ (balsaraVortex γ mₚ κₚ u₀ v₀ x y t) =
      balsaraVortexPressure mₚ κₚ u₀ v₀ x y t := by
  rw [balsaraVortex_def]
  exact pressure_primToCons hγ one_ne_zero

private lemma hasDerivAt_fun_sq {f : ℝ → ℝ} {f' s₀ : ℝ} (hf : HasDerivAt f f' s₀) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f s₀ * f') s₀ := by
  simpa only [sq] using (hf.fun_mul hf).congr_deriv (by ring)

private lemma hasDerivAt_vortexExp_t (u₀ v₀ x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp ((1 - ((x - u₀ * s) ^ 2 + (y - v₀ * s) ^ 2)) / 2))
      ((u₀ * (x - u₀ * t) + v₀ * (y - v₀ * t)) *
        Real.exp ((1 - ((x - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2)) t := by
  have hξ : HasDerivAt (fun s ↦ x - u₀ * s) (-u₀) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul u₀)
  have hη : HasDerivAt (fun s ↦ y - v₀ * s) (-v₀) t := by
    simpa using (hasDerivAt_const t y).fun_sub ((hasDerivAt_id' t).const_mul v₀)
  have harg : HasDerivAt (fun s ↦ (1 - ((x - u₀ * s) ^ 2 + (y - v₀ * s) ^ 2)) / 2)
      (u₀ * (x - u₀ * t) + v₀ * (y - v₀ * t)) t := by
    have hsq := (hasDerivAt_fun_sq hξ).fun_add (hasDerivAt_fun_sq hη)
    have hnum := (hasDerivAt_const t (1 : ℝ)).fun_sub hsq
    exact (hnum.div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using harg.exp

private lemma hasDerivAt_vortexExp_x (u₀ v₀ x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp ((1 - ((s - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2))
      (-(x - u₀ * t) * Real.exp ((1 - ((x - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2)) x := by
  have hξ : HasDerivAt (fun s ↦ s - u₀ * t) 1 x := (hasDerivAt_id' x).sub_const _
  have harg : HasDerivAt (fun s ↦ (1 - ((s - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2)
      (-(x - u₀ * t)) x := by
    have hsq := (hasDerivAt_fun_sq hξ).fun_add (hasDerivAt_const x ((y - v₀ * t) ^ 2))
    have hnum := (hasDerivAt_const x (1 : ℝ)).fun_sub hsq
    exact (hnum.div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using harg.exp

private lemma hasDerivAt_vortexExp_y (u₀ v₀ x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp ((1 - ((x - u₀ * t) ^ 2 + (s - v₀ * t) ^ 2)) / 2))
      (-(y - v₀ * t) * Real.exp ((1 - ((x - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2)) y := by
  have hη : HasDerivAt (fun s ↦ s - v₀ * t) 1 y := (hasDerivAt_id' y).sub_const _
  have harg : HasDerivAt (fun s ↦ (1 - ((x - u₀ * t) ^ 2 + (s - v₀ * t) ^ 2)) / 2)
      (-(y - v₀ * t)) y := by
    have hsq := (hasDerivAt_const y ((x - u₀ * t) ^ 2)).fun_add (hasDerivAt_fun_sq hη)
    have hnum := (hasDerivAt_const y (1 : ℝ)).fun_sub hsq
    exact (hnum.div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using harg.exp

/-- The translating Balsara MHD vortex magnetic field is globally 2D solenoidal on
$\mathbb{R}^2$ for all parameters and all $t \in \mathbb{R}$. -/
theorem balsaraVortex_isSolenoidal2D (γ mₚ κₚ u₀ v₀ t : ℝ) :
    IsSolenoidal2D
      (fun x y ↦ magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ x y t)) Set.univ := by
  rw [isSolenoidal2D_iff]
  intro x y _
  set ξ := x - u₀ * t
  set η := y - v₀ * t
  set E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
  have heq1 : (fun s ↦ magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ s y t) 0) =
      fun s ↦ -mₚ * Real.exp ((1 - ((s - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2)) / 2) * η :=
    funext fun s ↦ by rw [balsaraVortex_magneticField]; rfl
  have heq2 : (fun s ↦ magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ x s t) 1) =
      fun s ↦ mₚ * Real.exp ((1 - ((x - u₀ * t) ^ 2 + (s - v₀ * t) ^ 2)) / 2) * ξ :=
    funext fun s ↦ by rw [balsaraVortex_magneticField]; rfl
  have hB1 : HasDerivAt (fun s ↦ magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ s y t) 0)
      (mₚ * ξ * η * E₁) x := by
    rw [heq1]
    have he := ((hasDerivAt_vortexExp_x u₀ v₀ x y t).const_mul (-mₚ)).mul_const η
    convert he using 1; ring
  have hB2 : HasDerivAt (fun s ↦ magneticField (balsaraVortex γ mₚ κₚ u₀ v₀ x s t) 1)
      (-mₚ * ξ * η * E₁) y := by
    rw [heq2]
    have he := ((hasDerivAt_vortexExp_y u₀ v₀ x y t).const_mul mₚ).mul_const ξ
    convert he using 1; ring
  refine ⟨hB1.differentiableAt, hB2.differentiableAt, ?_⟩
  rw [hB1.deriv, hB2.deriv]; ring

/-- Sharp global thermal pressure lower bound in the velocity-dominated regime
$\kappa_p^2 \ge 2 m_p^2$. -/
theorem balsaraVortex_pressure_ge_of_sq_le {mₚ κₚ u₀ v₀ x y t : ℝ} (h : 2 * mₚ ^ 2 ≤ κₚ ^ 2) :
    1 - (κₚ ^ 2 - mₚ ^ 2) / 2 * Real.exp 1 ≤ balsaraVortexPressure mₚ κₚ u₀ v₀ x y t := by
  rw [balsaraVortexPressure_def]
  set s := (x - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2
  have hs : 0 ≤ s := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hm : mₚ ^ 2 ≤ κₚ ^ 2 - mₚ ^ 2 := by linarith
  have hκm : 0 ≤ κₚ ^ 2 - mₚ ^ 2 := le_trans (sq_nonneg mₚ) hm
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hbound : mₚ ^ 2 * s + (κₚ ^ 2 - mₚ ^ 2) ≤ (κₚ ^ 2 - mₚ ^ 2) * Real.exp s := by
    calc mₚ ^ 2 * s + (κₚ ^ 2 - mₚ ^ 2)
        ≤ (κₚ ^ 2 - mₚ ^ 2) * s + (κₚ ^ 2 - mₚ ^ 2) :=
          add_le_add_left (mul_le_mul_of_nonneg_right hm hs) _
      _ = (κₚ ^ 2 - mₚ ^ 2) * (1 + s) := by ring
      _ ≤ (κₚ ^ 2 - mₚ ^ 2) * Real.exp s := mul_le_mul_of_nonneg_left hexp hκm
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (1 - s)).le
  have hexp_prod : (κₚ ^ 2 - mₚ ^ 2) * Real.exp s * Real.exp (1 - s) =
      (κₚ ^ 2 - mₚ ^ 2) * Real.exp 1 := by
    rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
  rw [hexp_prod] at hmul
  have hrew : 1 + ((mₚ ^ 2 / 2) * (1 - s) - κₚ ^ 2 / 2) * Real.exp (1 - s) =
      1 - (mₚ ^ 2 * s + (κₚ ^ 2 - mₚ ^ 2)) * Real.exp (1 - s) / 2 := by ring
  rw [hrew]; linarith

/-- Sharp global thermal pressure lower bound in the magnetically strong regime
(realized at radius $r^2 = 2 - \kappa_p^2 / m_p^2$ whenever $\kappa_p^2 \le 2 m_p^2$) for
$m_p \neq 0$. -/
theorem balsaraVortex_pressure_ge_of_le_sq {mₚ κₚ u₀ v₀ x y t : ℝ} (hm : mₚ ≠ 0) :
    1 - mₚ ^ 2 / 2 * Real.exp (κₚ ^ 2 / mₚ ^ 2 - 1) ≤
      balsaraVortexPressure mₚ κₚ u₀ v₀ x y t := by
  rw [balsaraVortexPressure_def]
  set s := (x - u₀ * t) ^ 2 + (y - v₀ * t) ^ 2
  have hm2 : 0 < mₚ ^ 2 := sq_pos_of_ne_zero hm
  have hexp := Real.add_one_le_exp (s - (2 - κₚ ^ 2 / mₚ ^ 2))
  have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (1 - s)).le
  have hexp_sum : Real.exp (s - (2 - κₚ ^ 2 / mₚ ^ 2)) * Real.exp (1 - s) =
      Real.exp (κₚ ^ 2 / mₚ ^ 2 - 1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_sum] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left hmul (div_nonneg hm2.le zero_le_two)
  have hlhs : mₚ ^ 2 / 2 * ((s - (2 - κₚ ^ 2 / mₚ ^ 2) + 1) * Real.exp (1 - s)) =
      -((mₚ ^ 2 / 2) * (1 - s) - κₚ ^ 2 / 2) * Real.exp (1 - s) := by
    field_simp [hm2.ne']; ring
  rw [hlhs] at hmul2
  linarith

/-- For canonical parameters $m_p = \kappa_p = 1$, the Balsara vortex pressure satisfies
$p \ge 1/2$ globally on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem balsaraVortex_unit_pressure_ge_half (u₀ v₀ x y t : ℝ) :
    1 / 2 ≤ balsaraVortexPressure 1 1 u₀ v₀ x y t := by
  have h := balsaraVortex_pressure_ge_of_le_sq (mₚ := 1) (κₚ := 1) (u₀ := u₀) (v₀ := v₀)
    (x := x) (y := y) (t := t) one_ne_zero
  norm_num at h
  exact h

/-- Global physical admissibility of the canonical ($m_p = \kappa_p = 1$) Balsara MHD vortex for
any adiabatic index $\gamma > 1$. -/
theorem balsaraVortex_unit_isPhysical {γ : ℝ} (hγ : 1 < γ) (u₀ v₀ x y t : ℝ) :
    IsPhysical γ (balsaraVortex γ 1 1 u₀ v₀ x y t) := by
  rw [balsaraVortex_def, isPhysical_primToCons_iff]
  exact ⟨hγ, zero_lt_one, lt_of_lt_of_le (by norm_num)
    (balsaraVortex_unit_pressure_ge_half u₀ v₀ x y t)⟩

private lemma exp_sq_half (a : ℝ) : Real.exp (a / 2) ^ 2 = Real.exp a := by
  rw [sq, ← Real.exp_add, add_halves]

private lemma hasDerivAt_vortex_curve {γ mₚ κₚ u₀ v₀ s₀ : ℝ} (hγ1 : γ ≠ 1)
    {ξ η E₁ : ℝ → ℝ} {ξ' η' E₁' : ℝ}
    (hξ : HasDerivAt ξ ξ' s₀) (hη : HasDerivAt η η' s₀) (hE : HasDerivAt E₁ E₁' s₀) :
    let u₁ : ℝ → ℝ := fun s ↦ u₀ - κₚ * E₁ s * η s
    let u₂ : ℝ → ℝ := fun s ↦ v₀ + κₚ * E₁ s * ξ s
    let B₁ : ℝ → ℝ := fun s ↦ -mₚ * E₁ s * η s
    let B₂ : ℝ → ℝ := fun s ↦ mₚ * E₁ s * ξ s
    let p : ℝ → ℝ := fun s ↦
      1 + ((mₚ ^ 2 / 2) * (1 - (ξ s ^ 2 + η s ^ 2)) - κₚ ^ 2 / 2) * E₁ s ^ 2
    let U : ℝ → Fin 8 → ℝ := fun s ↦
      primToCons γ ![1, u₁ s, u₂ s, 0, p s, B₁ s, B₂ s, 0]
    let u₁' := -(κₚ * E₁' * η s₀ + κₚ * E₁ s₀ * η')
    let u₂' := κₚ * E₁' * ξ s₀ + κₚ * E₁ s₀ * ξ'
    let B₁' := -mₚ * E₁' * η s₀ + -mₚ * E₁ s₀ * η'
    let B₂' := mₚ * E₁' * ξ s₀ + mₚ * E₁ s₀ * ξ'
    let p' := -mₚ ^ 2 * (ξ s₀ * ξ' + η s₀ * η') * E₁ s₀ ^ 2 +
      ((mₚ ^ 2 / 2) * (1 - (ξ s₀ ^ 2 + η s₀ ^ 2)) - κₚ ^ 2 / 2) * (2 * E₁ s₀ * E₁')
    let Et' := p' / (γ - 1) +
      (2 * u₁ s₀ * u₁' + 2 * u₂ s₀ * u₂') / 2 + (2 * B₁ s₀ * B₁' + 2 * B₂ s₀ * B₂') / 2
    HasDerivAt U ![0, u₁', u₂', 0, Et', B₁', B₂', 0] s₀ ∧
    HasDerivAt (fun s ↦ mhdFlux γ (U s) 0)
      ![u₁',
        2 * u₁ s₀ * u₁' + p' + (2 * B₂ s₀ * B₂' - 2 * B₁ s₀ * B₁') / 2,
        u₁' * u₂ s₀ + u₁ s₀ * u₂' - (B₁' * B₂ s₀ + B₁ s₀ * B₂'),
        0,
        (Et' + p' + (2 * B₁ s₀ * B₁' + 2 * B₂ s₀ * B₂') / 2) * u₁ s₀ +
          (U s₀ 4 + p s₀ + (B₁ s₀ ^ 2 + B₂ s₀ ^ 2) / 2) * u₁' -
          (B₁' * (u₁ s₀ * B₁ s₀ + u₂ s₀ * B₂ s₀) +
            B₁ s₀ * (u₁' * B₁ s₀ + u₁ s₀ * B₁' + (u₂' * B₂ s₀ + u₂ s₀ * B₂'))),
        0, u₁' * B₂ s₀ + u₁ s₀ * B₂' - (u₂' * B₁ s₀ + u₂ s₀ * B₁'), 0] s₀ ∧
    HasDerivAt (fun s ↦ mhdFlux γ (U s) 1)
      ![u₂',
        u₂' * u₁ s₀ + u₂ s₀ * u₁' - (B₂' * B₁ s₀ + B₂ s₀ * B₁'),
        2 * u₂ s₀ * u₂' + p' + (2 * B₁ s₀ * B₁' - 2 * B₂ s₀ * B₂') / 2,
        0,
        (Et' + p' + (2 * B₁ s₀ * B₁' + 2 * B₂ s₀ * B₂') / 2) * u₂ s₀ +
          (U s₀ 4 + p s₀ + (B₁ s₀ ^ 2 + B₂ s₀ ^ 2) / 2) * u₂' -
          (B₂' * (u₁ s₀ * B₁ s₀ + u₂ s₀ * B₂ s₀) +
            B₂ s₀ * (u₁' * B₁ s₀ + u₁ s₀ * B₁' + (u₂' * B₂ s₀ + u₂ s₀ * B₂'))),
        u₂' * B₁ s₀ + u₂ s₀ * B₁' - (u₁' * B₂ s₀ + u₁ s₀ * B₂'), 0, 0] s₀ := by
  intro u₁ u₂ B₁ B₂ p U u₁' u₂' B₁' B₂' p' Et'
  have hu₁ : HasDerivAt u₁ u₁' s₀ := by
    simpa [u₁, u₁', mul_assoc] using
      (hasDerivAt_const s₀ u₀).fun_sub ((hE.const_mul κₚ).fun_mul hη)
  have hu₂ : HasDerivAt u₂ u₂' s₀ := by
    simpa [u₂, u₂', mul_assoc] using
      (hasDerivAt_const s₀ v₀).fun_add ((hE.const_mul κₚ).fun_mul hξ)
  have hB₁ : HasDerivAt B₁ B₁' s₀ := by
    simpa [B₁, B₁', mul_assoc] using (hE.const_mul (-mₚ)).fun_mul hη
  have hB₂ : HasDerivAt B₂ B₂' s₀ := by
    simpa [B₂, B₂', mul_assoc] using (hE.const_mul mₚ).fun_mul hξ
  have hp : HasDerivAt p p' s₀ := by
    have hr2 := (hasDerivAt_fun_sq hξ).fun_add (hasDerivAt_fun_sq hη)
    have hcoeff : HasDerivAt (fun s ↦ (mₚ ^ 2 / 2) * (1 - (ξ s ^ 2 + η s ^ 2)) - κₚ ^ 2 / 2)
        (-mₚ ^ 2 * (ξ s₀ * ξ' + η s₀ * η')) s₀ := by
      have h1 := ((hasDerivAt_const s₀ (1 : ℝ)).fun_sub hr2).const_mul (mₚ ^ 2 / 2)
      exact (h1.sub_const (κₚ ^ 2 / 2)).congr_deriv (by ring)
    exact ((hasDerivAt_const s₀ (1 : ℝ)).fun_add
      (hcoeff.fun_mul (hasDerivAt_fun_sq hE))).congr_deriv (by ring)
  have hEt : HasDerivAt (fun s ↦ U s 4) Et' s₀ := by
    have h1 := hp.div_const (γ - 1)
    have h2 := ((hasDerivAt_fun_sq hu₁).fun_add (hasDerivAt_fun_sq hu₂)).div_const 2
    have h3 := ((hasDerivAt_fun_sq hB₁).fun_add (hasDerivAt_fun_sq hB₂)).div_const 2
    have hsum := (h1.fun_add h2).fun_add h3
    have heq : (fun s ↦ U s 4) = fun s ↦ p s / (γ - 1) +
        (u₁ s ^ 2 + u₂ s ^ 2) / 2 + (B₁ s ^ 2 + B₂ s ^ 2) / 2 := by
      ext s; simp [U]
    rw [heq]; exact hsum
  have hU_deriv : HasDerivAt U ![0, u₁', u₂', 0, Et', B₁', B₂', 0] s₀ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [U] using hasDerivAt_const s₀ (1 : ℝ)
    · simpa [U] using hu₁
    · simpa [U] using hu₂
    · simpa [U] using hasDerivAt_const s₀ (0 : ℝ)
    · exact hEt
    · simpa [U] using hB₁
    · simpa [U] using hB₂
    · simpa [U] using hasDerivAt_const s₀ (0 : ℝ)
  have hF_eq : (fun s ↦ mhdFlux γ (U s) 0) = fun s ↦
      ![u₁ s, u₁ s ^ 2 + p s + (B₂ s ^ 2 - B₁ s ^ 2) / 2, u₁ s * u₂ s - B₁ s * B₂ s, 0,
        (U s 4 + p s + (B₁ s ^ 2 + B₂ s ^ 2) / 2) * u₁ s -
          B₁ s * (u₁ s * B₁ s + u₂ s * B₂ s),
        0, u₁ s * B₂ s - u₂ s * B₁ s, 0] := funext fun s ↦ by
    dsimp only [U]
    rw [mhdFlux_primToCons_zero hγ1 one_ne_zero]
    ext i; fin_cases i <;> simp [-mul_eq_mul_right_iff]; ring
  have hG_eq : (fun s ↦ mhdFlux γ (U s) 1) = fun s ↦
      ![u₂ s, u₂ s * u₁ s - B₂ s * B₁ s, u₂ s ^ 2 + p s + (B₁ s ^ 2 - B₂ s ^ 2) / 2, 0,
        (U s 4 + p s + (B₁ s ^ 2 + B₂ s ^ 2) / 2) * u₂ s -
          B₂ s * (u₁ s * B₁ s + u₂ s * B₂ s),
        u₂ s * B₁ s - u₁ s * B₂ s, 0, 0] := funext fun s ↦ by
    dsimp only [U]
    rw [mhdFlux_primToCons_one hγ1 one_ne_zero]
    ext i; fin_cases i <;> simp [-mul_eq_mul_right_iff]; ring
  have hF_deriv : HasDerivAt (fun s ↦ mhdFlux γ (U s) 0)
      ![u₁',
        2 * u₁ s₀ * u₁' + p' + (2 * B₂ s₀ * B₂' - 2 * B₁ s₀ * B₁') / 2,
        u₁' * u₂ s₀ + u₁ s₀ * u₂' - (B₁' * B₂ s₀ + B₁ s₀ * B₂'),
        0,
        (Et' + p' + (2 * B₁ s₀ * B₁' + 2 * B₂ s₀ * B₂') / 2) * u₁ s₀ +
          (U s₀ 4 + p s₀ + (B₁ s₀ ^ 2 + B₂ s₀ ^ 2) / 2) * u₁' -
          (B₁' * (u₁ s₀ * B₁ s₀ + u₂ s₀ * B₂ s₀) +
            B₁ s₀ * (u₁' * B₁ s₀ + u₁ s₀ * B₁' + (u₂' * B₂ s₀ + u₂ s₀ * B₂'))),
        0, u₁' * B₂ s₀ + u₁ s₀ * B₂' - (u₂' * B₁ s₀ + u₂ s₀ * B₁'), 0] s₀ := by
    rw [hF_eq, hasDerivAt_pi]; intro i; fin_cases i
    · exact hu₁
    · exact ((hasDerivAt_fun_sq hu₁).fun_add hp).fun_add
        (((hasDerivAt_fun_sq hB₂).fun_sub (hasDerivAt_fun_sq hB₁)).div_const 2)
    · exact (hu₁.fun_mul hu₂).fun_sub (hB₁.fun_mul hB₂)
    · exact hasDerivAt_const s₀ 0
    · exact (((hEt.fun_add hp).fun_add
        (((hasDerivAt_fun_sq hB₁).fun_add (hasDerivAt_fun_sq hB₂)).div_const 2)).fun_mul
          hu₁).fun_sub (hB₁.fun_mul ((hu₁.fun_mul hB₁).fun_add (hu₂.fun_mul hB₂)))
    · exact hasDerivAt_const s₀ 0
    · exact (hu₁.fun_mul hB₂).fun_sub (hu₂.fun_mul hB₁)
    · exact hasDerivAt_const s₀ 0
  have hG_deriv : HasDerivAt (fun s ↦ mhdFlux γ (U s) 1)
      ![u₂',
        u₂' * u₁ s₀ + u₂ s₀ * u₁' - (B₂' * B₁ s₀ + B₂ s₀ * B₁'),
        2 * u₂ s₀ * u₂' + p' + (2 * B₁ s₀ * B₁' - 2 * B₂ s₀ * B₂') / 2,
        0,
        (Et' + p' + (2 * B₁ s₀ * B₁' + 2 * B₂ s₀ * B₂') / 2) * u₂ s₀ +
          (U s₀ 4 + p s₀ + (B₁ s₀ ^ 2 + B₂ s₀ ^ 2) / 2) * u₂' -
          (B₂' * (u₁ s₀ * B₁ s₀ + u₂ s₀ * B₂ s₀) +
            B₂ s₀ * (u₁' * B₁ s₀ + u₁ s₀ * B₁' + (u₂' * B₂ s₀ + u₂ s₀ * B₂'))),
        u₂' * B₁ s₀ + u₂ s₀ * B₁' - (u₁' * B₂ s₀ + u₁ s₀ * B₂'), 0, 0] s₀ := by
    rw [hG_eq, hasDerivAt_pi]; intro i; fin_cases i
    · exact hu₂
    · exact (hu₂.fun_mul hu₁).fun_sub (hB₂.fun_mul hB₁)
    · exact ((hasDerivAt_fun_sq hu₂).fun_add hp).fun_add
        (((hasDerivAt_fun_sq hB₁).fun_sub (hasDerivAt_fun_sq hB₂)).div_const 2)
    · exact hasDerivAt_const s₀ 0
    · exact (((hEt.fun_add hp).fun_add
        (((hasDerivAt_fun_sq hB₁).fun_add (hasDerivAt_fun_sq hB₂)).div_const 2)).fun_mul
          hu₂).fun_sub (hB₂.fun_mul ((hu₁.fun_mul hB₁).fun_add (hu₂.fun_mul hB₂)))
    · exact (hu₂.fun_mul hB₁).fun_sub (hu₁.fun_mul hB₂)
    · exact hasDerivAt_const s₀ 0
    · exact hasDerivAt_const s₀ 0
  exact ⟨hU_deriv, hF_deriv, hG_deriv⟩

/-- Exact global classical solution theorem for the translating Balsara MHD vortex whenever
$\gamma > 1$ and the thermal pressure $p_{\mathrm{vort}}$ is globally strictly positive. -/
theorem balsaraVortex_isClassicalMHDSolution2D {γ mₚ κₚ u₀ v₀ : ℝ} (hγ : 1 < γ)
    (hp : ∀ x y t, 0 < balsaraVortexPressure mₚ κₚ u₀ v₀ x y t) :
    IsClassicalMHDSolution2D γ 0 (balsaraVortex γ mₚ κₚ u₀ v₀) Set.univ := by
  have hγ1 : γ ≠ 1 := ne_of_gt hγ
  apply isClassicalMHDSolution2D_of_hasDerivAt; intro x y t _
  have hphys : IsPhysical γ (balsaraVortex γ mₚ κₚ u₀ v₀ x y t) := by
    rw [balsaraVortex_def, isPhysical_primToCons_iff]
    exact ⟨hγ, zero_lt_one, hp x y t⟩
  have hvort_eq : ∀ a b c, balsaraVortex γ mₚ κₚ u₀ v₀ a b c =
      let ξ := a - u₀ * c
      let η := b - v₀ * c
      let E₁ := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
      primToCons γ ![1, u₀ - κₚ * E₁ * η, v₀ + κₚ * E₁ * ξ, 0,
        1 + ((mₚ ^ 2 / 2) * (1 - (ξ ^ 2 + η ^ 2)) - κₚ ^ 2 / 2) * E₁ ^ 2,
        -mₚ * E₁ * η, mₚ * E₁ * ξ, 0] := fun a b c ↦ by
    rw [balsaraVortex_def, balsaraVortexPressure_def]
    ext i; fin_cases i <;> simp [exp_sq_half]
  have hξt : HasDerivAt (fun s ↦ x - u₀ * s) (-u₀) t := by
    simpa using (hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul u₀)
  have hηt : HasDerivAt (fun s ↦ y - v₀ * s) (-v₀) t := by
    simpa using (hasDerivAt_const t y).fun_sub ((hasDerivAt_id' t).const_mul v₀)
  rcases hasDerivAt_vortex_curve (γ := γ) (mₚ := mₚ) (κₚ := κₚ) (u₀ := u₀) (v₀ := v₀)
    hγ1 hξt hηt (hasDerivAt_vortexExp_t u₀ v₀ x y t) with ⟨hUt, -, -⟩
  rcases hasDerivAt_vortex_curve (γ := γ) (mₚ := mₚ) (κₚ := κₚ) (u₀ := u₀) (v₀ := v₀)
    hγ1 ((hasDerivAt_id' x).sub_const (u₀ * t)) (hasDerivAt_const x (y - v₀ * t))
    (hasDerivAt_vortexExp_x u₀ v₀ x y t) with ⟨-, hFx, -⟩
  rcases hasDerivAt_vortex_curve (γ := γ) (mₚ := mₚ) (κₚ := κₚ) (u₀ := u₀) (v₀ := v₀)
    hγ1 (hasDerivAt_const y (x - u₀ * t)) ((hasDerivAt_id' y).sub_const (v₀ * t))
    (hasDerivAt_vortexExp_y u₀ v₀ x y t) with ⟨-, -, hGy⟩
  simp only [← hvort_eq] at hUt hFx hGy
  refine ⟨hphys, _, _, _, hUt, hFx, hGy, ?_⟩
  rw [hvort_eq, verticalGravSource_primToCons]
  ext i; fin_cases i <;> simp <;> ring

/-- Canonical ($m_p = \kappa_p = 1$) global classical solution theorem for the translating Balsara
MHD vortex for every $\gamma > 1$ and arbitrary advection velocity $(u_0, v_0) \in \mathbb{R}^2$. -/
theorem balsaraVortex_unit_isClassicalMHDSolution2D {γ : ℝ} (hγ : 1 < γ) (u₀ v₀ : ℝ) :
    IsClassicalMHDSolution2D γ 0 (balsaraVortex γ 1 1 u₀ v₀) Set.univ :=
  balsaraVortex_isClassicalMHDSolution2D hγ fun x y t ↦
    lt_of_lt_of_le (by norm_num) (balsaraVortex_unit_pressure_ge_half u₀ v₀ x y t)

end BalsaraVortex

/-! ### 3. Plasma $\beta$ and planar magnetic velocity projections -/

section PlasmaBetaAndProjections

private lemma magneticField_dot_pos_of_ne_zero {U : Fin 8 → ℝ} (hB : magneticField U ≠ 0) :
    0 < magneticField U ⬝ᵥ magneticField U := by
  by_contra hle; push Not at hle
  have hsum : (U 5) ^ 2 + (U 6) ^ 2 + (U 7) ^ 2 = 0 := by
    have hge := magneticField_dot_nonneg U
    rw [magneticField_dot_magneticField] at hge hle; linarith
  have h5 : U 5 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
  have h6 : U 6 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
  have h7 : U 7 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
  exact hB (by ext i; fin_cases i <;> simp [h5, h6, h7])

/-- Thermal pressure exceeds magnetic energy density iff plasma $\beta > 1$ (whenever
$\mathbf{B}(U) \neq 0$). -/
theorem magneticEnergy_lt_pressure_iff_one_lt_plasmaBeta {γ : ℝ} {U : Fin 8 → ℝ}
    (hB : magneticField U ≠ 0) :
    magneticEnergy U < pressure γ U ↔ 1 < plasmaBeta γ U := by
  have hB2 : 0 < magneticField U ⬝ᵥ magneticField U := magneticField_dot_pos_of_ne_zero hB
  rw [magneticEnergy_def, ← magneticField_dot_magneticField, plasmaBeta_def, lt_div_iff₀ hB2]
  constructor <;> intro h <;> linarith

/-- Magnetic energy density exceeds thermal pressure iff plasma $\beta < 1$ (whenever
$\mathbf{B}(U) \neq 0$). -/
theorem pressure_lt_magneticEnergy_iff_plasmaBeta_lt_one {γ : ℝ} {U : Fin 8 → ℝ}
    (hB : magneticField U ≠ 0) :
    pressure γ U < magneticEnergy U ↔ plasmaBeta γ U < 1 := by
  have hB2 : 0 < magneticField U ⬝ᵥ magneticField U := magneticField_dot_pos_of_ne_zero hB
  rw [magneticEnergy_def, ← magneticField_dot_magneticField, plasmaBeta_def, div_lt_iff₀ hB2]
  constructor <;> intro h <;> linarith

/-- Velocity projection parallel to a magnetic field vector:
$u_B = (\mathbf{u} \cdot \mathbf{B}) / \|\mathbf{B}\|_2$. -/
def velocityParallel (u B : Fin 3 → ℝ) : ℝ := (u ⬝ᵥ B) / Real.sqrt (B ⬝ᵥ B)

theorem velocityParallel_def (u B : Fin 3 → ℝ) :
    velocityParallel u B = (u ⬝ᵥ B) / Real.sqrt (B ⬝ᵥ B) := by rfl

/-- Planar velocity projection perpendicular to a magnetic field vector:
$u_{\perp B} = (-u_1 B_2 + u_2 B_1) / \|\mathbf{B}\|_2$. -/
def velocityPerp (u B : Fin 3 → ℝ) : ℝ := (-u 0 * B 1 + u 1 * B 0) / Real.sqrt (B ⬝ᵥ B)

theorem velocityPerp_def (u B : Fin 3 → ℝ) :
    velocityPerp u B = (-u 0 * B 1 + u 1 * B 0) / Real.sqrt (B ⬝ᵥ B) := by rfl

/-- Orthogonal decomposition of squared planar velocity speed along and perpendicular to any
nonzero planar magnetic field. -/
theorem velocityParallel_sq_add_velocityPerp_sq {u B : Fin 3 → ℝ}
    (hu2 : u 2 = 0) (hB2 : B 2 = 0) (hB : (B 0) ^ 2 + (B 1) ^ 2 ≠ 0) :
    (velocityParallel u B) ^ 2 + (velocityPerp u B) ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [velocityParallel_def, velocityPerp_def, div_pow, div_pow, ← add_div]
  have hdotB : B ⬝ᵥ B = (B 0) ^ 2 + (B 1) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, hB2]; ring
  have hdotuB : u ⬝ᵥ B = u 0 * B 0 + u 1 * B 1 := by
    simp [dotProduct, Fin.sum_univ_three, hu2, hB2]
  have hBnonneg : 0 ≤ (B 0) ^ 2 + (B 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hdotB, hdotuB, Real.sq_sqrt hBnonneg]
  field_simp [hB]; ring

/-- For a strictly upward vertical magnetic field $\mathbf{B} = (0, \mu, 0)$ ($\mu > 0$), the
parallel velocity projection equals the vertical velocity $u_2$. -/
theorem velocityParallel_vertical (u : Fin 3 → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    velocityParallel u ![0, μ, 0] = u 1 := by
  rw [velocityParallel_def]
  have hdotB : (![0, μ, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, μ, 0] = μ ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  have hdotu : u ⬝ᵥ ![0, μ, 0] = u 1 * μ := by
    simp [dotProduct, Fin.sum_univ_three]
  rw [hdotB, hdotu, Real.sqrt_sq hμ.le, mul_div_cancel_right₀ _ hμ.ne']

end PlasmaBetaAndProjections

end PaperLib.Magnetohydrodynamics

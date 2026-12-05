module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Three-Dimensional and Two-Dimensional Ideal Magnetohydrodynamics with Gravity

Analytical and algebraic infrastructure for the 3D and 2D ideal magnetohydrodynamics (MHD)
equations with adiabatic index $\gamma > 1$ and linear gravitational source term: conservative
and primitive state representations on $\mathbb{R}^8$, thermodynamics and plasma $\beta$,
total pressure tensor $\Pi$ and electric-field induction vector $\Lambda = \mathbf{u} \times
\mathbf{B}$, directional and normal MHD fluxes, 2D classical solutions, the well-balanced
stationary-subtraction error-law equivalence, $C^2$ solenoidality persistence via Schwarz
mixed-partial symmetry, and concrete examples and counterexamples.

## Main definitions

* States & thermodynamics: `PaperLib.Magnetohydrodynamics.density`,
  `PaperLib.Magnetohydrodynamics.momentum`, `PaperLib.Magnetohydrodynamics.totalEnergy`,
  `PaperLib.Magnetohydrodynamics.magneticField`, `PaperLib.Magnetohydrodynamics.velocity`,
  `PaperLib.Magnetohydrodynamics.kineticEnergy`, `PaperLib.Magnetohydrodynamics.magneticEnergy`,
  `PaperLib.Magnetohydrodynamics.pressure`, `PaperLib.Magnetohydrodynamics.soundSpeed`,
  `PaperLib.Magnetohydrodynamics.plasmaBeta`, `PaperLib.Magnetohydrodynamics.IsPhysical`.
* Primitive–conservative conversion: `PaperLib.Magnetohydrodynamics.primToCons`,
  `PaperLib.Magnetohydrodynamics.consToPrim`.
* Stress tensor, induction term & fluxes: `PaperLib.Magnetohydrodynamics.totalPressureTensor`,
  `PaperLib.Magnetohydrodynamics.electricFieldTerm`, `PaperLib.Magnetohydrodynamics.mhdFlux`,
  `PaperLib.Magnetohydrodynamics.normalMhdFlux`.
* Gravity & 2D classical solutions: `PaperLib.Magnetohydrodynamics.gravSourceLinear`,
  `PaperLib.Magnetohydrodynamics.verticalGravSource`,
  `PaperLib.Magnetohydrodynamics.IsSolenoidal2D`,
  `PaperLib.Magnetohydrodynamics.IsClassicalMHDSolution2D`.

## Main results

* Primitive–conservative inversion & admissibility:
  `PaperLib.Magnetohydrodynamics.primToCons_consToPrim`,
  `PaperLib.Magnetohydrodynamics.consToPrim_primToCons`,
  `PaperLib.Magnetohydrodynamics.isPhysical_primToCons_iff`,
  `PaperLib.Magnetohydrodynamics.plasmaBeta_primToCons`.
* Stress tensor & flux identities: `PaperLib.Magnetohydrodynamics.totalPressureTensor_symm`,
  `PaperLib.Magnetohydrodynamics.mhdFlux_four_eq_tensor`,
  `PaperLib.Magnetohydrodynamics.mhdFlux_primToCons_zero`,
  `PaperLib.Magnetohydrodynamics.mhdFlux_primToCons_one`,
  `PaperLib.Magnetohydrodynamics.mhdFlux_primToCons_two`,
  `PaperLib.Magnetohydrodynamics.normalMhdFlux_primToCons`.
* Solenoidality, error law & divergence preservation:
  `PaperLib.Magnetohydrodynamics.isSolenoidal2D_of_curl2D`,
  `PaperLib.Magnetohydrodynamics.isClassicalMHDSolution2D_iff_errorLaw`,
  `PaperLib.Magnetohydrodynamics.deriv_divB_eq_zero_of_induction2D`,
  `PaperLib.Magnetohydrodynamics.isSolenoidal2D_of_isClassicalMHDSolution2D`.
* Examples: `PaperLib.Magnetohydrodynamics.isPhysical_uniformMHD`,
  `PaperLib.Magnetohydrodynamics.isClassicalMHDSolution2D_uniform`,
  `PaperLib.Magnetohydrodynamics.isClassicalMHDSolution2D_hydrostatic`,
  `PaperLib.Magnetohydrodynamics.not_isPhysical_zero`,
  `PaperLib.Magnetohydrodynamics.not_isPhysical_zero_pressure`,
  `PaperLib.Magnetohydrodynamics.not_isClassicalMHDSolution2D_uniform_of_ne_zero`,
  `PaperLib.Magnetohydrodynamics.not_isSolenoidal2D_radial`.

## References

* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, Springer, 2016,
  DOI `10.1007/978-3-662-49451-6`.
* R. J. LeVeque, *Numerical Methods for Conservation Laws*, Birkhäuser, 1992,
  DOI `10.1007/978-3-0348-8629-1`.
* M. Brio and C.-C. Wu, *An upwind differencing scheme for the equations of ideal
  magnetohydrodynamics*, Journal of Computational Physics, 1988,
  DOI `10.1016/0021-9991(88)90120-9`.
* D. S. Balsara and D. S. Spicer, *A Staggered Mesh Algorithm Using High Order Godunov Fluxes
  to Ensure Solenoidal Magnetic Fields in Magnetohydrodynamic Simulations*, Journal of
  Computational Physics, 1999, DOI `10.1006/jcph.1998.6153`.
* K. G. Powell, P. L. Roe, T. J. Linde, T. I. Gombosi, and D. L. De Zeeuw, *A
  Solution-Adaptive Upwind Scheme for Ideal Magnetohydrodynamics*, Journal of Computational
  Physics, 1999, DOI `10.1006/jcph.1999.6299`.
-/

public section
noncomputable section
namespace PaperLib.Magnetohydrodynamics
open Matrix
open scoped Topology

/-! ### 1. Ideal MHD conservative state, thermodynamics, and physical admissibility -/

section StateAndThermodynamics

/-- Mass density $\rho = U_0$ of a conservative MHD state $U \in \mathbb{R}^8$. -/
def density (U : Fin 8 → ℝ) : ℝ := U 0

/-- Three-dimensional momentum vector $(\rho u_1, \rho u_2, \rho u_3) = (U_1, U_2, U_3)$ of $U$. -/
def momentum (U : Fin 8 → ℝ) : Fin 3 → ℝ := ![U 1, U 2, U 3]

/-- Total energy density $E = U_4$ (internal, kinetic, and magnetic) of $U$. -/
def totalEnergy (U : Fin 8 → ℝ) : ℝ := U 4

/-- Three-dimensional magnetic field $\mathbf{B} = (B_1, B_2, B_3) = (U_5, U_6, U_7)$ of $U$. -/
def magneticField (U : Fin 8 → ℝ) : Fin 3 → ℝ := ![U 5, U 6, U 7]

/-- Fluid velocity vector $\mathbf{u} = (U_1 / U_0, U_2 / U_0, U_3 / U_0)$ of $U$. -/
def velocity (U : Fin 8 → ℝ) : Fin 3 → ℝ := ![U 1 / U 0, U 2 / U 0, U 3 / U 0]

/-- Kinetic energy density $\frac{1}{2}\rho\|\mathbf{u}\|^2 = (U_1^2 + U_2^2 + U_3^2) / (2 U_0)$. -/
def kineticEnergy (U : Fin 8 → ℝ) : ℝ := ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0)

/-- Magnetic energy density $\frac{1}{2}\|\mathbf{B}\|^2 = (U_5^2 + U_6^2 + U_7^2) / 2$. -/
def magneticEnergy (U : Fin 8 → ℝ) : ℝ := ((U 5) ^ 2 + (U 6) ^ 2 + (U 7) ^ 2) / 2

/-- Ideal-gas thermal pressure $p = (\gamma - 1)(E - \frac{1}{2}\rho\|\mathbf{u}\|^2 -
\frac{1}{2}\|\mathbf{B}\|^2)$. -/
def pressure (γ : ℝ) (U : Fin 8 → ℝ) : ℝ :=
  (γ - 1) * (U 4 - kineticEnergy U - magneticEnergy U)

/-- Acoustic sound speed $a = \sqrt{\gamma p / \rho}$ of a conservative MHD state $U$. -/
def soundSpeed (γ : ℝ) (U : Fin 8 → ℝ) : ℝ := Real.sqrt (γ * pressure γ U / U 0)

/-- Plasma parameter $\beta = 2p / \|\mathbf{B}\|^2$ measuring thermal-to-magnetic pressure ratio
(totalized to $0$ when $\mathbf{B} = 0$). -/
def plasmaBeta (γ : ℝ) (U : Fin 8 → ℝ) : ℝ :=
  2 * pressure γ U / (magneticField U ⬝ᵥ magneticField U)

/-- Physical admissibility of a conservative MHD state: $\gamma > 1$, $\rho > 0$, and $p > 0$. -/
def IsPhysical (γ : ℝ) (U : Fin 8 → ℝ) : Prop := 1 < γ ∧ 0 < U 0 ∧ 0 < pressure γ U

section
variable (γ : ℝ) (U : Fin 8 → ℝ)
theorem density_def : density U = U 0 := by rfl

theorem momentum_def : momentum U = ![U 1, U 2, U 3] := by rfl

theorem totalEnergy_def : totalEnergy U = U 4 := by rfl

theorem magneticField_def : magneticField U = ![U 5, U 6, U 7] := by rfl

theorem velocity_def : velocity U = ![U 1 / U 0, U 2 / U 0, U 3 / U 0] := by rfl

theorem kineticEnergy_def : kineticEnergy U = ((U 1) ^ 2 + (U 2) ^ 2 + (U 3) ^ 2) / (2 * U 0) := by
  rfl

theorem magneticEnergy_def : magneticEnergy U = ((U 5) ^ 2 + (U 6) ^ 2 + (U 7) ^ 2) / 2 := by rfl

theorem pressure_def : pressure γ U = (γ - 1) * (U 4 - kineticEnergy U - magneticEnergy U) := by rfl

theorem soundSpeed_def : soundSpeed γ U = Real.sqrt (γ * pressure γ U / U 0) := by rfl

theorem plasmaBeta_def :
    plasmaBeta γ U = 2 * pressure γ U / (magneticField U ⬝ᵥ magneticField U) := by rfl

@[simp, grind =] theorem momentum_zero : momentum U 0 = U 1 := by rfl

@[simp, grind =] theorem momentum_one : momentum U 1 = U 2 := by rfl

@[simp, grind =] theorem momentum_two : momentum U 2 = U 3 := by rfl

@[simp, grind =] theorem velocity_zero : velocity U 0 = U 1 / U 0 := by rfl

@[simp, grind =] theorem velocity_one : velocity U 1 = U 2 / U 0 := by rfl

@[simp, grind =] theorem velocity_two : velocity U 2 = U 3 / U 0 := by rfl

@[simp, grind =] theorem magneticField_zero : magneticField U 0 = U 5 := by rfl

@[simp, grind =] theorem magneticField_one : magneticField U 1 = U 6 := by rfl

@[simp, grind =] theorem magneticField_two : magneticField U 2 = U 7 := by rfl

/-- Squared Euclidean norm $\mathbf{B} \cdot \mathbf{B} = B_1^2 + B_2^2 + B_3^2$. -/
theorem magneticField_dot_magneticField :
    magneticField U ⬝ᵥ magneticField U = (U 5) ^ 2 + (U 6) ^ 2 + (U 7) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- The squared magnetic field norm $\mathbf{B} \cdot \mathbf{B}$ is always nonnegative. -/
theorem magneticField_dot_nonneg : 0 ≤ magneticField U ⬝ᵥ magneticField U := by
  rw [magneticField_dot_magneticField]; positivity

/-- The acoustic sound speed is always nonnegative. -/
theorem soundSpeed_nonneg : 0 ≤ soundSpeed γ U := Real.sqrt_nonneg _

/-- Plasma $\beta$ is nonnegative whenever thermal pressure $p \ge 0$. -/
theorem plasmaBeta_nonneg {γ : ℝ} {U : Fin 8 → ℝ} (hp : 0 ≤ pressure γ U) :
    0 ≤ plasmaBeta γ U :=
  div_nonneg (mul_nonneg zero_le_two hp) (magneticField_dot_nonneg U)
end

section
variable {γ : ℝ} {U : Fin 8 → ℝ}
@[grind =] theorem isPhysical_iff :
    IsPhysical γ U ↔ 1 < γ ∧ 0 < U 0 ∧ 0 < pressure γ U := Iff.rfl

theorem IsPhysical.one_lt_gamma (h : IsPhysical γ U) : 1 < γ := h.1

theorem IsPhysical.density_pos (h : IsPhysical γ U) : 0 < U 0 := h.2.1

theorem IsPhysical.pressure_pos (h : IsPhysical γ U) : 0 < pressure γ U := h.2.2

theorem IsPhysical.density_ne_zero (h : IsPhysical γ U) : U 0 ≠ 0 := ne_of_gt h.density_pos

theorem IsPhysical.gamma_pos (h : IsPhysical γ U) : 0 < γ := lt_trans zero_lt_one h.one_lt_gamma

theorem IsPhysical.gamma_sub_one_pos (h : IsPhysical γ U) : 0 < γ - 1 := sub_pos.mpr h.one_lt_gamma

theorem IsPhysical.gamma_ne_one (h : IsPhysical γ U) : γ ≠ 1 := ne_of_gt h.one_lt_gamma

/-- Every physically admissible ideal MHD state has strictly positive acoustic sound speed. -/
theorem soundSpeed_pos (hU : IsPhysical γ U) : 0 < soundSpeed γ U :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hU.gamma_pos hU.pressure_pos) hU.density_pos)

/-- Square of the acoustic sound speed on any physically admissible ideal MHD state. -/
theorem soundSpeed_sq (hU : IsPhysical γ U) : (soundSpeed γ U) ^ 2 = γ * pressure γ U / U 0 :=
  Real.sq_sqrt (le_of_lt (div_pos (mul_pos hU.gamma_pos hU.pressure_pos) hU.density_pos))

/-- Every physically admissible ideal MHD state with non-vanishing magnetic field has strictly
positive plasma $\beta$. -/
theorem plasmaBeta_pos (hU : IsPhysical γ U) (hB : magneticField U ≠ 0) :
    0 < plasmaBeta γ U := by
  have hB2 : 0 < magneticField U ⬝ᵥ magneticField U := by
    by_contra hle; push Not at hle
    have hsum : (U 5) ^ 2 + (U 6) ^ 2 + (U 7) ^ 2 = 0 := by
      have hge := magneticField_dot_nonneg U
      rw [magneticField_dot_magneticField] at hge hle; linarith
    have h5 : U 5 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
    have h6 : U 6 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
    have h7 : U 7 = 0 := by nlinarith [sq_nonneg (U 5), sq_nonneg (U 6), sq_nonneg (U 7)]
    exact hB (by ext i; fin_cases i <;> simp [h5, h6, h7])
  exact div_pos (mul_pos two_pos hU.pressure_pos) hB2
end
end StateAndThermodynamics

/-! ### 2. Primitive–conservative variable conversion -/

section PrimCons

/-- Map from primitive variables $V = (\rho, u_1, u_2, u_3, p, B_1, B_2, B_3)$ to conservative
variables $U = (\rho, \rho u_1, \rho u_2, \rho u_3, E, B_1, B_2, B_3)$. -/
def primToCons (γ : ℝ) (V : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
    V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 +
      ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) / 2,
    V 5, V 6, V 7]

/-- Map from conservative variables $U$ to primitive variables
$V = (\rho, u_1, u_2, u_3, p, B_1, B_2, B_3)$. -/
def consToPrim (γ : ℝ) (U : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![U 0, U 1 / U 0, U 2 / U 0, U 3 / U 0, pressure γ U, U 5, U 6, U 7]

section
variable (γ : ℝ) (U V : Fin 8 → ℝ)
theorem primToCons_def :
    primToCons γ V = ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
      V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 +
        ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) / 2,
      V 5, V 6, V 7] := by rfl

theorem consToPrim_def :
    consToPrim γ U = ![U 0, U 1 / U 0, U 2 / U 0, U 3 / U 0, pressure γ U, U 5, U 6, U 7] := by rfl

@[simp, grind =] theorem primToCons_zero : primToCons γ V 0 = V 0 := by rfl

@[simp, grind =] theorem primToCons_one : primToCons γ V 1 = V 0 * V 1 := by rfl

@[simp, grind =] theorem primToCons_two : primToCons γ V 2 = V 0 * V 2 := by rfl

@[simp, grind =] theorem primToCons_three : primToCons γ V 3 = V 0 * V 3 := by rfl

@[simp, grind =] theorem primToCons_four :
    primToCons γ V 4 =
      V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 +
        ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) / 2 := by rfl

@[simp, grind =] theorem primToCons_five : primToCons γ V 5 = V 5 := by rfl

@[simp, grind =] theorem primToCons_six : primToCons γ V 6 = V 6 := by rfl

@[simp, grind =] theorem primToCons_seven : primToCons γ V 7 = V 7 := by rfl

@[simp, grind =] theorem consToPrim_zero : consToPrim γ U 0 = U 0 := by rfl

@[simp, grind =] theorem consToPrim_one : consToPrim γ U 1 = U 1 / U 0 := by rfl

@[simp, grind =] theorem consToPrim_two : consToPrim γ U 2 = U 2 / U 0 := by rfl

@[simp, grind =] theorem consToPrim_three : consToPrim γ U 3 = U 3 / U 0 := by rfl

@[simp, grind =] theorem consToPrim_four : consToPrim γ U 4 = pressure γ U := by rfl

@[simp, grind =] theorem consToPrim_five : consToPrim γ U 5 = U 5 := by rfl

@[simp, grind =] theorem consToPrim_six : consToPrim γ U 6 = U 6 := by rfl

@[simp, grind =] theorem consToPrim_seven : consToPrim γ U 7 = U 7 := by rfl

@[simp, grind =] theorem density_primToCons : density (primToCons γ V) = V 0 := by rfl

@[simp, grind =] theorem magneticField_primToCons :
    magneticField (primToCons γ V) = ![V 5, V 6, V 7] := by rfl

@[simp, grind =] theorem magneticEnergy_primToCons :
    magneticEnergy (primToCons γ V) = ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) / 2 := by rfl
end

/-- Velocity recovery on a conservative state converted from primitive variables with
$\rho \neq 0$. -/
theorem velocity_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hρ : V 0 ≠ 0) :
    velocity (primToCons γ V) = ![V 1, V 2, V 3] := by
  ext i; fin_cases i <;> simp [hρ]

/-- Kinetic energy density of a conservative state converted from primitive variables with
$\rho \neq 0$. -/
theorem kineticEnergy_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hρ : V 0 ≠ 0) :
    kineticEnergy (primToCons γ V) = V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 := by
  rw [kineticEnergy_def]
  simp only [primToCons_zero, primToCons_one, primToCons_two, primToCons_three]
  field_simp [hρ]

/-- Pressure recovery on a conservative state converted from primitive variables whenever
$\gamma \neq 1$ and $\rho \neq 0$. -/
theorem pressure_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    pressure γ (primToCons γ V) = V 4 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [pressure_def, kineticEnergy_primToCons hρ, magneticEnergy_primToCons, primToCons_four]
  field_simp [hγ1]; ring

/-- Left-inverse identity: `primToCons γ (consToPrim γ U) = U` whenever $\gamma \neq 1$ and
$\rho \neq 0$. -/
theorem primToCons_consToPrim {γ : ℝ} {U : Fin 8 → ℝ} (hγ : γ ≠ 1) (hρ : U 0 ≠ 0) :
    primToCons γ (consToPrim γ U) = U := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; fin_cases i <;>
    simp [consToPrim_def, pressure_def, kineticEnergy_def, magneticEnergy_def] <;>
    field_simp [hρ, hγ1]
  ring

/-- Right-inverse identity: `consToPrim γ (primToCons γ V) = V` whenever $\gamma \neq 1$ and
$\rho \neq 0$. -/
theorem consToPrim_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    consToPrim γ (primToCons γ V) = V := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hρ, pressure_primToCons hγ hρ]

/-- A primitive state $V = (\rho, u_1, u_2, u_3, p, B_1, B_2, B_3)$ yields a physically admissible
conservative state iff $\gamma > 1$, $\rho > 0$, and $p > 0$. -/
theorem isPhysical_primToCons_iff {γ : ℝ} {V : Fin 8 → ℝ} :
    IsPhysical γ (primToCons γ V) ↔ 1 < γ ∧ 0 < V 0 ∧ 0 < V 4 := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩
    rw [primToCons_zero] at hρ
    rw [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)] at hp
    exact ⟨hγ, hρ, hp⟩
  · rintro ⟨hγ, hρ, hp⟩
    exact ⟨hγ, hρ, by rwa [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)]⟩

/-- Primitive-variable formula for plasma $\beta = 2p / (B_1^2 + B_2^2 + B_3^2)$. -/
theorem plasmaBeta_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    plasmaBeta γ (primToCons γ V) = 2 * V 4 / ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) := by
  rw [plasmaBeta_def, pressure_primToCons hγ hρ, magneticField_dot_magneticField]
  simp only [primToCons_five, primToCons_six, primToCons_seven]
end PrimCons

/-! ### 3. Total pressure tensor, electric-field induction term, and 3D ideal MHD fluxes -/

section StressAndFluxes

/-- Total pressure (Maxwell stress) tensor
$\Pi_{ij} = (p + \frac{1}{2}\|\mathbf{B}\|^2)\delta_{ij} - B_i B_j$ of a conservative MHD state
$U$. -/
def totalPressureTensor (γ : ℝ) (U : Fin 8 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then pressure γ U + magneticEnergy U else 0) -
      magneticField U i * magneticField U j

/-- Convective electric-field induction term $\Lambda = \mathbf{u} \times \mathbf{B}$. -/
def electricFieldTerm (U : Fin 8 → ℝ) : Fin 3 → ℝ := velocity U ⨯₃ magneticField U

/-- Directional 3D ideal MHD fluxes $F_0(U), F_1(U), F_2(U) \in \mathbb{R}^8$ in conservative
variables. -/
def mhdFlux (γ : ℝ) (U : Fin 8 → ℝ) (dir : Fin 3) : Fin 8 → ℝ :=
  let u := velocity U; let B := magneticField U; let m := momentum U
  let P := totalPressureTensor γ U
  ![m dir, m dir * u 0 + P dir 0, m dir * u 1 + P dir 1, m dir * u 2 + P dir 2,
    (U 4 + pressure γ U + magneticEnergy U) * u dir - B dir * (u ⬝ᵥ B),
    u dir * B 0 - u 0 * B dir, u dir * B 1 - u 1 * B dir, u dir * B 2 - u 2 * B dir]

/-- Normal 3D ideal MHD flux $\sum_{j=0}^{2} n_j F_j(U)$ in direction $n \in \mathbb{R}^3$. -/
def normalMhdFlux (γ : ℝ) (U : Fin 8 → ℝ) (n : Fin 3 → ℝ) : Fin 8 → ℝ :=
  ∑ j : Fin 3, n j • mhdFlux γ U j

section
variable (γ : ℝ) (U : Fin 8 → ℝ) (n : Fin 3 → ℝ)
theorem totalPressureTensor_def : totalPressureTensor γ U = Matrix.of fun i j ↦
    (if i = j then pressure γ U + magneticEnergy U else 0) -
      magneticField U i * magneticField U j := by rfl

@[simp, grind =] theorem totalPressureTensor_apply (i j : Fin 3) :
    totalPressureTensor γ U i j =
      (if i = j then pressure γ U + magneticEnergy U else 0) -
        magneticField U i * magneticField U j := by rfl

theorem electricFieldTerm_def : electricFieldTerm U = velocity U ⨯₃ magneticField U := by rfl

@[simp, grind =] theorem electricFieldTerm_zero :
    electricFieldTerm U 0 = (U 2 / U 0) * U 7 - (U 3 / U 0) * U 6 := by rfl

@[simp, grind =] theorem electricFieldTerm_one :
    electricFieldTerm U 1 = (U 3 / U 0) * U 5 - (U 1 / U 0) * U 7 := by rfl

@[simp, grind =] theorem electricFieldTerm_two :
    electricFieldTerm U 2 = (U 1 / U 0) * U 6 - (U 2 / U 0) * U 5 := by rfl

theorem mhdFlux_def (dir : Fin 3) : mhdFlux γ U dir =
    let u := velocity U; let B := magneticField U; let m := momentum U
    let P := totalPressureTensor γ U
    ![m dir, m dir * u 0 + P dir 0, m dir * u 1 + P dir 1, m dir * u 2 + P dir 2,
      (U 4 + pressure γ U + magneticEnergy U) * u dir - B dir * (u ⬝ᵥ B),
      u dir * B 0 - u 0 * B dir, u dir * B 1 - u 1 * B dir, u dir * B 2 - u 2 * B dir] := by rfl

theorem normalMhdFlux_def : normalMhdFlux γ U n = ∑ j : Fin 3, n j • mhdFlux γ U j := by rfl

/-- Symmetry of the total pressure tensor $\Pi^{\mathsf{T}} = \Pi$. -/
theorem totalPressureTensor_symm : (totalPressureTensor γ U).IsSymm := by
  ext i j; simp [eq_comm, mul_comm]

/-- Diagonal component $\Pi_{00} = p + \frac{1}{2}(B_2^2 + B_3^2 - B_1^2)$. -/
theorem totalPressureTensor_diag_zero :
    totalPressureTensor γ U 0 0 = pressure γ U + ((U 6) ^ 2 + (U 7) ^ 2 - (U 5) ^ 2) / 2 := by
  simp [magneticEnergy_def]; ring

/-- Diagonal component $\Pi_{11} = p + \frac{1}{2}(B_1^2 + B_3^2 - B_2^2)$. -/
theorem totalPressureTensor_diag_one :
    totalPressureTensor γ U 1 1 = pressure γ U + ((U 5) ^ 2 + (U 7) ^ 2 - (U 6) ^ 2) / 2 := by
  simp [magneticEnergy_def]; ring

/-- Diagonal component $\Pi_{22} = p + \frac{1}{2}(B_1^2 + B_2^2 - B_3^2)$. -/
theorem totalPressureTensor_diag_two :
    totalPressureTensor γ U 2 2 = pressure γ U + ((U 5) ^ 2 + (U 6) ^ 2 - (U 7) ^ 2) / 2 := by
  simp [magneticEnergy_def]; ring

/-- Off-diagonal entry $\Pi_{ij} = -B_i B_j$ for $i \neq j$. -/
theorem totalPressureTensor_offDiag {i j : Fin 3} (hij : i ≠ j) :
    totalPressureTensor γ U i j = -(magneticField U i * magneticField U j) := by
  simp [hij]

/-- Explicit $x$-directional ideal MHD flux $F(U) = \mathrm{mhdFlux}_\gamma(U, 0)$. -/
@[simp, grind =] theorem mhdFlux_zero : mhdFlux γ U 0 =
    ![U 1, U 1 * U 1 / U 0 + totalPressureTensor γ U 0 0,
      U 1 * U 2 / U 0 + totalPressureTensor γ U 0 1,
      U 1 * U 3 / U 0 + totalPressureTensor γ U 0 2,
      (U 4 + pressure γ U + magneticEnergy U) * (U 1 / U 0) -
        U 5 * (velocity U ⬝ᵥ magneticField U),
      0, electricFieldTerm U 2, -electricFieldTerm U 1] := by
  ext i; fin_cases i <;>
    simp [mhdFlux, mul_div_assoc', electricFieldTerm_one, electricFieldTerm_two]

/-- Explicit $y$-directional ideal MHD flux $G(U) = \mathrm{mhdFlux}_\gamma(U, 1)$. -/
@[simp, grind =] theorem mhdFlux_one : mhdFlux γ U 1 =
    ![U 2, U 2 * U 1 / U 0 + totalPressureTensor γ U 1 0,
      U 2 * U 2 / U 0 + totalPressureTensor γ U 1 1,
      U 2 * U 3 / U 0 + totalPressureTensor γ U 1 2,
      (U 4 + pressure γ U + magneticEnergy U) * (U 2 / U 0) -
        U 6 * (velocity U ⬝ᵥ magneticField U),
      -electricFieldTerm U 2, 0, electricFieldTerm U 0] := by
  ext i; fin_cases i <;>
    simp [mhdFlux, mul_div_assoc', electricFieldTerm_zero, electricFieldTerm_two]

/-- Explicit $z$-directional ideal MHD flux $H(U) = \mathrm{mhdFlux}_\gamma(U, 2)$. -/
@[simp, grind =] theorem mhdFlux_two : mhdFlux γ U 2 =
    ![U 3, U 3 * U 1 / U 0 + totalPressureTensor γ U 2 0,
      U 3 * U 2 / U 0 + totalPressureTensor γ U 2 1,
      U 3 * U 3 / U 0 + totalPressureTensor γ U 2 2,
      (U 4 + pressure γ U + magneticEnergy U) * (U 3 / U 0) -
        U 7 * (velocity U ⬝ᵥ magneticField U),
      electricFieldTerm U 1, -electricFieldTerm U 0, 0] := by
  ext i; fin_cases i <;>
    simp [mhdFlux, mul_div_assoc', electricFieldTerm_zero, electricFieldTerm_one]

/-- Equivalence between the compact energy flux and the total-pressure-tensor contraction
$E u_d + \sum_{i=0}^2 u_i \Pi_{di}$. -/
theorem mhdFlux_four_eq_tensor (dir : Fin 3) :
    mhdFlux γ U dir 4 =
      U 4 * velocity U dir + ∑ i : Fin 3, velocity U i * totalPressureTensor γ U dir i := by
  fin_cases dir <;>
    simp [mhdFlux, totalPressureTensor_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- First induction component of the $x$-flux: $F(U)_5 = 0$. -/
theorem mhdFlux_zero_5 : mhdFlux γ U 0 5 = 0 := by simp

/-- Second induction component of the $x$-flux: $F(U)_6 = \Lambda_3$. -/
theorem mhdFlux_zero_6 : mhdFlux γ U 0 6 = electricFieldTerm U 2 := by simp

/-- Third induction component of the $x$-flux: $F(U)_7 = -\Lambda_2$. -/
theorem mhdFlux_zero_7 : mhdFlux γ U 0 7 = -electricFieldTerm U 1 := by simp

/-- First induction component of the $y$-flux: $G(U)_5 = -\Lambda_3$. -/
theorem mhdFlux_one_5 : mhdFlux γ U 1 5 = -electricFieldTerm U 2 := by simp

/-- Second induction component of the $y$-flux: $G(U)_6 = 0$. -/
theorem mhdFlux_one_6 : mhdFlux γ U 1 6 = 0 := by simp

/-- Third induction component of the $y$-flux: $G(U)_7 = \Lambda_1$. -/
theorem mhdFlux_one_7 : mhdFlux γ U 1 7 = electricFieldTerm U 0 := by simp
end

/-- Primitive-variable formula for the total pressure tensor $\Pi$. -/
theorem totalPressureTensor_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    totalPressureTensor γ (primToCons γ V) = Matrix.of fun i j ↦
      (if i = j then V 4 + ((V 5) ^ 2 + (V 6) ^ 2 + (V 7) ^ 2) / 2 else 0) -
        (![V 5, V 6, V 7] : Fin 3 → ℝ) i * (![V 5, V 6, V 7] : Fin 3 → ℝ) j := by
  ext i j; simp [totalPressureTensor_apply, pressure_primToCons hγ hρ]

/-- Primitive-variable formula for the convective electric-field vector
$\Lambda = \mathbf{u} \times \mathbf{B}$. -/
theorem electricFieldTerm_primToCons {γ : ℝ} {V : Fin 8 → ℝ} (hρ : V 0 ≠ 0) :
    electricFieldTerm (primToCons γ V) = ![V 1, V 2, V 3] ⨯₃ ![V 5, V 6, V 7] := by
  rw [electricFieldTerm_def, velocity_primToCons hρ, magneticField_primToCons]

section
variable {γ ρ u₁ u₂ u₃ p B₁ B₂ B₃ : ℝ}
/-- Primitive-variable formula for the $x$-directional ideal MHD flux $F(U)$. -/
theorem mhdFlux_primToCons_zero (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    mhdFlux γ (primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) 0 =
      let E := primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃] 4
      let ptot := p + (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) / 2
      ![ρ * u₁, ρ * u₁ ^ 2 + p + (B₂ ^ 2 + B₃ ^ 2 - B₁ ^ 2) / 2,
        ρ * u₁ * u₂ - B₁ * B₂, ρ * u₁ * u₃ - B₁ * B₃,
        (E + ptot) * u₁ - B₁ * (u₁ * B₁ + u₂ * B₂ + u₃ * B₃),
        0, u₁ * B₂ - u₂ * B₁, u₁ * B₃ - u₃ * B₁] := by
  have hp := pressure_primToCons (V := ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) hγ hρ
  ext i; fin_cases i <;>
    simp [mhdFlux_zero, hp, magneticEnergy_def, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hρ] <;> ring

/-- Primitive-variable formula for the $y$-directional ideal MHD flux $G(U)$. -/
theorem mhdFlux_primToCons_one (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    mhdFlux γ (primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) 1 =
      let E := primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃] 4
      let ptot := p + (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) / 2
      ![ρ * u₂, ρ * u₂ * u₁ - B₂ * B₁,
        ρ * u₂ ^ 2 + p + (B₁ ^ 2 + B₃ ^ 2 - B₂ ^ 2) / 2,
        ρ * u₂ * u₃ - B₂ * B₃,
        (E + ptot) * u₂ - B₂ * (u₁ * B₁ + u₂ * B₂ + u₃ * B₃),
        u₂ * B₁ - u₁ * B₂, 0, u₂ * B₃ - u₃ * B₂] := by
  have hp := pressure_primToCons (V := ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) hγ hρ
  ext i; fin_cases i <;>
    simp [mhdFlux_one, hp, magneticEnergy_def, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hρ] <;> ring

/-- Primitive-variable formula for the $z$-directional ideal MHD flux $H(U)$. -/
theorem mhdFlux_primToCons_two (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    mhdFlux γ (primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) 2 =
      let E := primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃] 4
      let ptot := p + (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) / 2
      ![ρ * u₃, ρ * u₃ * u₁ - B₃ * B₁, ρ * u₃ * u₂ - B₃ * B₂,
        ρ * u₃ ^ 2 + p + (B₁ ^ 2 + B₂ ^ 2 - B₃ ^ 2) / 2,
        (E + ptot) * u₃ - B₃ * (u₁ * B₁ + u₂ * B₂ + u₃ * B₃),
        u₃ * B₁ - u₁ * B₃, u₃ * B₂ - u₂ * B₃, 0] := by
  have hp := pressure_primToCons (V := ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) hγ hρ
  ext i; fin_cases i <;>
    simp [mhdFlux_two, hp, magneticEnergy_def, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hρ] <;> ring

/-- Primitive-variable formula for the normal ideal MHD flux $\sum_{j=0}^2 n_j F_j(U)$. -/
theorem normalMhdFlux_primToCons (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (n : Fin 3 → ℝ) :
    normalMhdFlux γ (primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) n =
      let E := primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃] 4
      let ptot := p + (B₁ ^ 2 + B₂ ^ 2 + B₃ ^ 2) / 2
      let un := u₁ * n 0 + u₂ * n 1 + u₃ * n 2
      let Bn := B₁ * n 0 + B₂ * n 1 + B₃ * n 2
      let uB := u₁ * B₁ + u₂ * B₂ + u₃ * B₃
      ![ρ * un, ρ * un * u₁ + ptot * n 0 - Bn * B₁, ρ * un * u₂ + ptot * n 1 - Bn * B₂,
        ρ * un * u₃ + ptot * n 2 - Bn * B₃, (E + ptot) * un - Bn * uB,
        un * B₁ - Bn * u₁, un * B₂ - Bn * u₂, un * B₃ - Bn * u₃] := by
  rw [normalMhdFlux_def, Fin.sum_univ_three, mhdFlux_primToCons_zero hγ hρ,
    mhdFlux_primToCons_one hγ hρ, mhdFlux_primToCons_two hγ hρ]
  ext i; fin_cases i <;> simp <;> ring
end
end StressAndFluxes

/-! ### 4. Gravitational source, solenoidality, 2D classical solutions, and error-law equivalence -/

section GravityAndSolutions
/-- Linear gravitational source operator
$S_{\mathbf{g}}(U) = (0, -\rho g_1, -\rho g_2, -\rho g_3, -\rho \mathbf{u}\cdot\mathbf{g},
0, 0, 0)^{\mathsf{T}}$ for acceleration vector $\mathbf{g} \in \mathbb{R}^3$. -/
def gravSourceLinear (gVec : Fin 3 → ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun U := ![0, -U 0 * gVec 0, -U 0 * gVec 1, -U 0 * gVec 2,
    -(U 1 * gVec 0 + U 2 * gVec 1 + U 3 * gVec 2), 0, 0, 0]
  map_add' U V := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c U := by ext i; fin_cases i <;> simp <;> ring

/-- Vertical gravitational source $S_g(U) = (0, 0, -\rho g, 0, -\rho u_2 g, 0, 0, 0)^{\mathsf{T}}$
corresponding to gravitational potential $\phi_x = 0$, $\phi_y = g$. -/
def verticalGravSource (g : ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
  gravSourceLinear ![0, g, 0]

@[simp, grind =] theorem gravSourceLinear_apply (gVec : Fin 3 → ℝ) (U : Fin 8 → ℝ) :
    gravSourceLinear gVec U = ![0, -U 0 * gVec 0, -U 0 * gVec 1, -U 0 * gVec 2,
      -(U 1 * gVec 0 + U 2 * gVec 1 + U 3 * gVec 2), 0, 0, 0] := by rfl

@[simp, grind =] theorem verticalGravSource_apply (g : ℝ) (U : Fin 8 → ℝ) :
    verticalGravSource g U = ![0, 0, -U 0 * g, 0, -(U 2 * g), 0, 0, 0] := by
  ext i; fin_cases i <;> simp [verticalGravSource]

/-- Action of `verticalGravSource g` on primitive variables $(\rho, u_1, u_2, u_3, p, B_1, B_2,
B_3)$. -/
theorem verticalGravSource_primToCons (γ g ρ u₁ u₂ u₃ p B₁ B₂ B₃ : ℝ) :
    verticalGravSource g (primToCons γ ![ρ, u₁, u₂, u₃, p, B₁, B₂, B₃]) =
      ![0, 0, -ρ * g, 0, -(ρ * u₂ * g), 0, 0, 0] := by
  simp [mul_assoc]

/-- Two-dimensional solenoidality ($\partial_x B_1 + \partial_y B_2 = 0$) of a magnetic field
$B : \mathbb{R}^2 \to \mathbb{R}^3$ on $\Omega \subseteq \mathbb{R}^2$, with pointwise
partial differentiability along the coordinate axes. -/
def IsSolenoidal2D (B : ℝ → ℝ → Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
  ∀ x y, (x, y) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ B s y 0) x ∧ DifferentiableAt ℝ (fun s ↦ B x s 1) y ∧
      deriv (fun s ↦ B s y 0) x + deriv (fun s ↦ B x s 1) y = 0

theorem isSolenoidal2D_iff (B : ℝ → ℝ → Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSolenoidal2D B Ω ↔ ∀ x y, (x, y) ∈ Ω →
      DifferentiableAt ℝ (fun s ↦ B s y 0) x ∧ DifferentiableAt ℝ (fun s ↦ B x s 1) y ∧
        deriv (fun s ↦ B s y 0) x + deriv (fun s ↦ B x s 1) y = 0 := Iff.rfl

/-- Every spatially constant magnetic field is solenoidal on any domain $\Omega$. -/
theorem isSolenoidal2D_const (b₀ : Fin 3 → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsSolenoidal2D (fun _ _ ↦ b₀) Ω := fun _ _ _ ↦
  ⟨differentiableAt_const _, differentiableAt_const _, by simp⟩

private lemma hasDerivAt_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p v w : E} {t₀ r₀ : ℝ} (hf : ContDiffAt ℝ 2 f p) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ f (p + (s - t₀) • v + (r - r₀) • w)) r₀)
      (fderiv ℝ (fderiv ℝ f) p v w) t₀ := by
  let c : ℝ → E := fun s ↦ p + (s - t₀) • v
  have hc : HasDerivAt c v t₀ := by
    simpa [c] using (((hasDerivAt_id t₀).sub_const t₀).smul_const v).const_add p
  have hct0 : c t₀ = p := by simp [c]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hmain : HasDerivAt (fun s ↦ fderiv ℝ f (c s) w) (fderiv ℝ (fderiv ℝ f) p v w) t₀ := by
    have hev : HasFDerivAt (fun q ↦ fderiv ℝ f q w)
        ((ContinuousLinearMap.apply ℝ ℝ w) ∘L fderiv ℝ (fderiv ℝ f) p) (c t₀) := by
      rw [hct0]; exact (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hf'.hasFDerivAt
    exact hev.comp_hasDerivAt t₀ hc
  have hev_diff : ∀ᶠ s in 𝓝 t₀, DifferentiableAt ℝ f (c s) := by
    have hnb : ∀ᶠ q in 𝓝 (c t₀), DifferentiableAt ℝ f q := by
      rw [hct0]
      exact (hf.eventually (by norm_num)).mono fun q hq ↦ hq.differentiableAt (by norm_num)
    exact hc.continuousAt.eventually hnb
  refine hmain.congr_of_eventuallyEq (hev_diff.mono fun s hs ↦ ?_)
  have hline : HasDerivAt (fun r ↦ c s + (r - r₀) • w) w r₀ := by
    simpa using (((hasDerivAt_id r₀).sub_const r₀).smul_const w).const_add (c s)
  have hcs : c s + (r₀ - r₀) • w = c s := by simp
  have hf_at : HasFDerivAt f (fderiv ℝ f (c s)) (c s + (r₀ - r₀) • w) := by
    rw [hcs]; exact hs.hasFDerivAt
  exact (hf_at.comp_hasDerivAt r₀ hline).deriv

/-- Any 2D magnetic field generated by a $C^2$ scalar flux potential $\psi(x, y)$ via
$B(x, y) = (\partial_y \psi, -\partial_x \psi, B_3)$ is solenoidal on $\Omega$. -/
theorem isSolenoidal2D_of_curl2D {ψ b₃ : ℝ → ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hψ : ∀ x y, (x, y) ∈ Ω → ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2) (x, y)) :
    IsSolenoidal2D (fun x y ↦ ![deriv (fun s ↦ ψ x s) y, -deriv (fun s ↦ ψ s y) x, b₃ x y])
      Ω := by
  intro x y hxy
  have hC2 := hψ x y hxy
  have h1 : HasDerivAt (fun s ↦ deriv (fun r ↦ ψ s r) y)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ ψ p.1 p.2)) (x, y) (1, 0) (0, 1)) x := by
    simpa using hasDerivAt_deriv_line (f := fun p : ℝ × ℝ ↦ ψ p.1 p.2)
      (p := (x, y)) (v := (1, 0)) (w := (0, 1)) (t₀ := x) (r₀ := y) hC2
  have h2 : HasDerivAt (fun s ↦ -deriv (fun r ↦ ψ r s) x)
      (-(fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ ψ p.1 p.2)) (x, y) (0, 1) (1, 0))) y := by
    have hraw := hasDerivAt_deriv_line (f := fun p : ℝ × ℝ ↦ ψ p.1 p.2)
      (p := (x, y)) (v := (0, 1)) (w := (1, 0)) (t₀ := y) (r₀ := x) hC2
    have hraw' : HasDerivAt (fun s ↦ deriv (fun r ↦ ψ r s) x)
        (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ ↦ ψ p.1 p.2)) (x, y) (0, 1) (1, 0)) y := by
      simpa [add_comm] using hraw
    exact hraw'.neg
  refine ⟨h1.differentiableAt, h2.differentiableAt, ?_⟩
  change deriv (fun s ↦ deriv (fun r ↦ ψ s r) y) x +
    deriv (fun s ↦ -deriv (fun r ↦ ψ r s) x) y = 0
  rw [h1.deriv, h2.deriv, (hC2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1), add_neg_cancel]

/-- Classical solution predicate for the 2D ideal MHD balance law
$\partial_t U + \partial_x F(U) + \partial_y G(U) = S_g(U)$ on $\Omega \subseteq
\mathbb{R}^2 \times \mathbb{R}$. -/
def IsClassicalMHDSolution2D (γ g : ℝ) (U : ℝ → ℝ → ℝ → Fin 8 → ℝ)
    (Ω : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t, (x, y, t) ∈ Ω →
    IsPhysical γ (U x y t) ∧
    DifferentiableAt ℝ (fun s ↦ U x y s) t ∧
    DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U s y t) 0) x ∧
    DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U x s t) 1) y ∧
    deriv (fun s ↦ U x y s) t +
      deriv (fun s ↦ mhdFlux γ (U s y t) 0) x +
      deriv (fun s ↦ mhdFlux γ (U x s t) 1) y = verticalGravSource g (U x y t)

section
variable {γ g : ℝ} {U : ℝ → ℝ → ℝ → Fin 8 → ℝ} {Ω Ω' : Set (ℝ × ℝ × ℝ)}

theorem isClassicalMHDSolution2D_iff :
    IsClassicalMHDSolution2D γ g U Ω ↔ ∀ x y t, (x, y, t) ∈ Ω →
      IsPhysical γ (U x y t) ∧ DifferentiableAt ℝ (fun s ↦ U x y s) t ∧
      DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U s y t) 0) x ∧
      DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U x s t) 1) y ∧
      deriv (fun s ↦ U x y s) t + deriv (fun s ↦ mhdFlux γ (U s y t) 0) x +
        deriv (fun s ↦ mhdFlux γ (U x s t) 1) y = verticalGravSource g (U x y t) := Iff.rfl

/-- Constructor for `IsClassicalMHDSolution2D` from explicit `HasDerivAt` witnesses. -/
theorem isClassicalMHDSolution2D_of_hasDerivAt
    (h : ∀ x y t, (x, y, t) ∈ Ω → IsPhysical γ (U x y t) ∧
      ∃ dUt dFx dGy : Fin 8 → ℝ, HasDerivAt (fun s ↦ U x y s) dUt t ∧
        HasDerivAt (fun s ↦ mhdFlux γ (U s y t) 0) dFx x ∧
        HasDerivAt (fun s ↦ mhdFlux γ (U x s t) 1) dGy y ∧
        dUt + dFx + dGy = verticalGravSource g (U x y t)) :
    IsClassicalMHDSolution2D γ g U Ω := by
  intro x y t hmem; rcases h x y t hmem with ⟨hphys, dUt, dFx, dGy, hdt, hdx, hdy, hpde⟩
  refine ⟨hphys, hdt.differentiableAt, hdx.differentiableAt, hdy.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv, hdy.deriv]; exact hpde

/-- Restriction monotonicity of `IsClassicalMHDSolution2D` to subsets. -/
theorem IsClassicalMHDSolution2D.mono (hU : IsClassicalMHDSolution2D γ g U Ω)
    (hsub : Ω' ⊆ Ω) : IsClassicalMHDSolution2D γ g U Ω' :=
  fun x y t hmem ↦ hU x y t (hsub hmem)
end

private lemma errorLaw_flux_sub_deriv (γ : ℝ) (dir : Fin 3) {f g : ℝ → Fin 8 → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (f s) dir) x)
    (hg : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (g s) dir) x) :
    deriv (fun s ↦ mhdFlux γ (f s - g s + g s) dir - mhdFlux γ (g s) dir) x =
      deriv (fun s ↦ mhdFlux γ (f s) dir) x - deriv (fun s ↦ mhdFlux γ (g s) dir) x := by
  have heq : ∀ s, f s - g s + g s = f s := fun s ↦ sub_add_cancel _ _
  simp_rw [heq]; exact deriv_fun_sub hf hg

/-- **Well-balanced error-law equivalence**: given a stationary reference state
$\tilde{U}(x, y)$ solving $\partial_x F(\tilde{U}) + \partial_y G(\tilde{U}) = S_g(\tilde{U})$
on $\Omega$, the state field $U$ is a classical 2D MHD solution on $\Omega$ if and only if the
perturbation $\Delta U = U - \tilde{U}$ satisfies the subtracted balance law
$\partial_t \Delta U + \partial_x (F(\Delta U + \tilde{U}) - F(\tilde{U})) +
\partial_y (G(\Delta U + \tilde{U}) - G(\tilde{U})) = S_g(\Delta U)$ with
$\Delta U + \tilde{U}$ physically admissible. -/
theorem isClassicalMHDSolution2D_iff_errorLaw {γ g : ℝ}
    {U : ℝ → ℝ → ℝ → Fin 8 → ℝ} {Uref : ℝ → ℝ → Fin 8 → ℝ} {Ω : Set (ℝ × ℝ × ℝ)}
    (hUref : ∀ x y t, (x, y, t) ∈ Ω →
      DifferentiableAt ℝ (fun s ↦ mhdFlux γ (Uref s y) 0) x ∧
      DifferentiableAt ℝ (fun s ↦ mhdFlux γ (Uref x s) 1) y ∧
      deriv (fun s ↦ mhdFlux γ (Uref s y) 0) x +
        deriv (fun s ↦ mhdFlux γ (Uref x s) 1) y = verticalGravSource g (Uref x y)) :
    IsClassicalMHDSolution2D γ g U Ω ↔
      let ΔU : ℝ → ℝ → ℝ → Fin 8 → ℝ := fun x y t ↦ U x y t - Uref x y
      ∀ x y t, (x, y, t) ∈ Ω →
        IsPhysical γ (ΔU x y t + Uref x y) ∧
        DifferentiableAt ℝ (fun s ↦ ΔU x y s) t ∧
        DifferentiableAt ℝ (fun s ↦ mhdFlux γ (ΔU s y t + Uref s y) 0 -
          mhdFlux γ (Uref s y) 0) x ∧
        DifferentiableAt ℝ (fun s ↦ mhdFlux γ (ΔU x s t + Uref x s) 1 -
          mhdFlux γ (Uref x s) 1) y ∧
        deriv (fun s ↦ ΔU x y s) t +
          deriv (fun s ↦ mhdFlux γ (ΔU s y t + Uref s y) 0 - mhdFlux γ (Uref s y) 0) x +
          deriv (fun s ↦ mhdFlux γ (ΔU x s t + Uref x s) 1 - mhdFlux γ (Uref x s) 1) y =
          verticalGravSource g (ΔU x y t) := by
  dsimp only
  have heqU : ∀ x y t, U x y t - Uref x y + Uref x y = U x y t := fun _ _ _ ↦ sub_add_cancel _ _
  constructor
  · intro hU x y t hmem
    rcases hU x y t hmem with ⟨hphys, hdt, hdx, hdy, hpde⟩
    rcases hUref x y t hmem with ⟨hrefx, hrefy, hbal⟩
    have hdx' : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U s y t - Uref s y + Uref s y) 0 -
        mhdFlux γ (Uref s y) 0) x := by simp_rw [heqU]; exact hdx.fun_sub hrefx
    have hdy' : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U x s t - Uref x s + Uref x s) 1 -
        mhdFlux γ (Uref x s) 1) y := by simp_rw [heqU]; exact hdy.fun_sub hrefy
    refine ⟨by rwa [heqU], hdt.fun_sub (differentiableAt_const _), hdx', hdy', ?_⟩
    rw [deriv_sub_const (Uref x y), errorLaw_flux_sub_deriv γ 0 hdx hrefx,
      errorLaw_flux_sub_deriv γ 1 hdy hrefy, map_sub, ← hpde, ← hbal]; abel
  · intro hΔ x y t hmem
    rcases hΔ x y t hmem with ⟨hphys, hdt', hdx', hdy', hpde'⟩
    rcases hUref x y t hmem with ⟨hrefx, hrefy, hbal⟩
    have hdt : DifferentiableAt ℝ (fun s ↦ U x y s) t := by
      rw [show (fun s ↦ U x y s) = fun s ↦ (U x y s - Uref x y) + Uref x y from
        funext fun s ↦ (heqU x y s).symm]
      exact hdt'.fun_add (differentiableAt_const (Uref x y))
    have hdx : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U s y t) 0) x := by
      rw [show (fun s ↦ mhdFlux γ (U s y t) 0) = fun s ↦
          (mhdFlux γ (U s y t - Uref s y + Uref s y) 0 - mhdFlux γ (Uref s y) 0) +
            mhdFlux γ (Uref s y) 0 from funext fun s ↦ by rw [heqU, sub_add_cancel]]
      exact hdx'.fun_add hrefx
    have hdy : DifferentiableAt ℝ (fun s ↦ mhdFlux γ (U x s t) 1) y := by
      rw [show (fun s ↦ mhdFlux γ (U x s t) 1) = fun s ↦
          (mhdFlux γ (U x s t - Uref x s + Uref x s) 1 - mhdFlux γ (Uref x s) 1) +
            mhdFlux γ (Uref x s) 1 from funext fun s ↦ by rw [heqU, sub_add_cancel]]
      exact hdy'.fun_add hrefy
    refine ⟨by rwa [heqU] at hphys, hdt, hdx, hdy, ?_⟩
    rw [deriv_sub_const (Uref x y), errorLaw_flux_sub_deriv γ 0 hdx hrefx,
      errorLaw_flux_sub_deriv γ 1 hdy hrefy, map_sub] at hpde'
    have hsub : deriv (fun s ↦ U x y s) t + deriv (fun s ↦ mhdFlux γ (U s y t) 0) x +
        deriv (fun s ↦ mhdFlux γ (U x s t) 1) y - verticalGravSource g (Uref x y) =
        verticalGravSource g (U x y t) - verticalGravSource g (Uref x y) := by
      calc deriv (fun s ↦ U x y s) t + deriv (fun s ↦ mhdFlux γ (U s y t) 0) x +
            deriv (fun s ↦ mhdFlux γ (U x s t) 1) y - verticalGravSource g (Uref x y)
          = deriv (fun s ↦ U x y s) t +
              (deriv (fun s ↦ mhdFlux γ (U s y t) 0) x -
                deriv (fun s ↦ mhdFlux γ (Uref s y) 0) x) +
              (deriv (fun s ↦ mhdFlux γ (U x s t) 1) y -
                deriv (fun s ↦ mhdFlux γ (Uref x s) 1) y) := by rw [← hbal]; abel
        _ = verticalGravSource g (U x y t) - verticalGravSource g (Uref x y) := hpde'
    exact sub_left_inj.mp hsub
end GravityAndSolutions

/-! ### 5. Solenoidality persistence for $C^2$ 2D ideal MHD solutions -/

section DivergencePreservation

private lemma contDiffAt_coord8 {U : ℝ → ℝ → ℝ → Fin 8 → ℝ} {p : ℝ × ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2) p) (k : Fin 8) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2 k) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) k).contDiff.contDiffAt.comp p hU

private lemma hasDerivAt_divB_zero_aux {γ g : ℝ} {U : ℝ → ℝ → ℝ → Fin 8 → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω) (hsol : IsClassicalMHDSolution2D γ g U Ω)
    {x y t : ℝ} (hmem : (x, y, t) ∈ Ω)
    (hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2) (x, y, t)) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ U r y s 5) x + deriv (fun r ↦ U x r s 6) y) 0 t := by
  let B1 : ℝ × ℝ × ℝ → ℝ := fun q ↦ U q.1 q.2.1 q.2.2 5
  let B2 : ℝ × ℝ × ℝ → ℝ := fun q ↦ U q.1 q.2.1 q.2.2 6
  let Λ3 : ℝ × ℝ × ℝ → ℝ := fun q ↦ electricFieldTerm (U q.1 q.2.1 q.2.2) 2
  have hB1 : ContDiffAt ℝ 2 B1 (x, y, t) := contDiffAt_coord8 hU 5
  have hB2 : ContDiffAt ℝ 2 B2 (x, y, t) := contDiffAt_coord8 hU 6
  have hρ_ne : U x y t 0 ≠ 0 := (hsol x y t hmem).1.density_ne_zero
  have hΛ3 : ContDiffAt ℝ 2 Λ3 (x, y, t) := by
    change ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦
      (U q.1 q.2.1 q.2.2 1 / U q.1 q.2.1 q.2.2 0) * U q.1 q.2.1 q.2.2 6 -
        (U q.1 q.2.1 q.2.2 2 / U q.1 q.2.1 q.2.2 0) * U q.1 q.2.1 q.2.2 5) (x, y, t)
    exact (((contDiffAt_coord8 hU 1).div (contDiffAt_coord8 hU 0) hρ_ne).mul hB2).sub
      (((contDiffAt_coord8 hU 2).div (contDiffAt_coord8 hU 0) hρ_ne).mul hB1)
  have h_ind_eq : ∀ a b c, (a, b, c) ∈ Ω →
      deriv (fun s ↦ B1 (a, b, s)) c = deriv (fun s ↦ Λ3 (a, s, c)) b ∧
      deriv (fun s ↦ B2 (a, b, s)) c = -deriv (fun s ↦ Λ3 (s, b, c)) a := by
    intro a b c habc
    rcases hsol a b c habc with ⟨_, hdt, hdx, hdy, hpde⟩
    have hdt5 : deriv (fun s ↦ U a b s) c 5 = deriv (fun s ↦ B1 (a, b, s)) c :=
      ((hasDerivAt_pi.mp hdt.hasDerivAt) 5).deriv.symm
    have hdt6 : deriv (fun s ↦ U a b s) c 6 = deriv (fun s ↦ B2 (a, b, s)) c :=
      ((hasDerivAt_pi.mp hdt.hasDerivAt) 6).deriv.symm
    have hdx5 : deriv (fun s ↦ mhdFlux γ (U s b c) 0) a 5 = 0 := by
      have h := ((hasDerivAt_pi.mp hdx.hasDerivAt) 5).deriv
      rw [← h, show (fun s ↦ mhdFlux γ (U s b c) 0 5) = fun _ ↦ 0 from by ext; simp, deriv_const]
    have hdx6 : deriv (fun s ↦ mhdFlux γ (U s b c) 0) a 6 = deriv (fun s ↦ Λ3 (s, b, c)) a := by
      have h := ((hasDerivAt_pi.mp hdx.hasDerivAt) 6).deriv
      rw [← h, show (fun s ↦ mhdFlux γ (U s b c) 0 6) = fun s ↦ Λ3 (s, b, c) from by ext; simp [Λ3]]
    have hdy5 : deriv (fun s ↦ mhdFlux γ (U a s c) 1) b 5 = -deriv (fun s ↦ Λ3 (a, s, c)) b := by
      have h := ((hasDerivAt_pi.mp hdy.hasDerivAt) 5).deriv
      rw [← h, show (fun s ↦ mhdFlux γ (U a s c) 1 5) = fun s ↦ -Λ3 (a, s, c) from by
        ext; simp [Λ3], deriv.fun_neg]
    have hdy6 : deriv (fun s ↦ mhdFlux γ (U a s c) 1) b 6 = 0 := by
      have h := ((hasDerivAt_pi.mp hdy.hasDerivAt) 6).deriv
      rw [← h, show (fun s ↦ mhdFlux γ (U a s c) 1 6) = fun _ ↦ 0 from by ext; simp, deriv_const]
    have h5 := congr_fun hpde 5; have h6 := congr_fun hpde 6
    simp only [Pi.add_apply, verticalGravSource_apply, Matrix.cons_val] at h5 h6
    rw [hdt5, hdx5, hdy5] at h5; rw [hdt6, hdx6, hdy6] at h6; exact ⟨by linarith, by linarith⟩
  have hB1_tx : HasDerivAt (fun s ↦ deriv (fun r ↦ B1 (r, y, s)) x)
      (fderiv ℝ (fderiv ℝ B1) (x, y, t) (0, 0, 1) (1, 0, 0)) t := by
    simpa using hasDerivAt_deriv_line (p := (x, y, t)) (v := (0, 0, 1)) (w := (1, 0, 0))
      (t₀ := t) (r₀ := x) hB1
  have hB2_ty : HasDerivAt (fun s ↦ deriv (fun r ↦ B2 (x, r, s)) y)
      (fderiv ℝ (fderiv ℝ B2) (x, y, t) (0, 0, 1) (0, 1, 0)) t := by
    simpa [add_comm] using hasDerivAt_deriv_line (p := (x, y, t)) (v := (0, 0, 1))
      (w := (0, 1, 0)) (t₀ := t) (r₀ := y) hB2
  have hB1_xt : HasDerivAt (fun s ↦ deriv (fun r ↦ B1 (s, y, r)) t)
      (fderiv ℝ (fderiv ℝ B1) (x, y, t) (1, 0, 0) (0, 0, 1)) x := by
    simpa using hasDerivAt_deriv_line (p := (x, y, t)) (v := (1, 0, 0)) (w := (0, 0, 1))
      (t₀ := x) (r₀ := t) hB1
  have hΛ3_xy : HasDerivAt (fun s ↦ deriv (fun r ↦ Λ3 (s, r, t)) y)
      (fderiv ℝ (fderiv ℝ Λ3) (x, y, t) (1, 0, 0) (0, 1, 0)) x := by
    simpa using hasDerivAt_deriv_line (p := (x, y, t)) (v := (1, 0, 0)) (w := (0, 1, 0))
      (t₀ := x) (r₀ := y) hΛ3
  have hB2_yt : HasDerivAt (fun s ↦ deriv (fun r ↦ B2 (x, s, r)) t)
      (fderiv ℝ (fderiv ℝ B2) (x, y, t) (0, 1, 0) (0, 0, 1)) y := by
    simpa using hasDerivAt_deriv_line (p := (x, y, t)) (v := (0, 1, 0)) (w := (0, 0, 1))
      (t₀ := y) (r₀ := t) hB2
  have hΛ3_yx : HasDerivAt (fun s ↦ deriv (fun r ↦ Λ3 (r, s, t)) x)
      (fderiv ℝ (fderiv ℝ Λ3) (x, y, t) (0, 1, 0) (1, 0, 0)) y := by
    simpa [add_comm] using hasDerivAt_deriv_line (p := (x, y, t)) (v := (0, 1, 0))
      (w := (1, 0, 0)) (t₀ := y) (r₀ := x) hΛ3
  have hevx : ∀ᶠ s in 𝓝 x, (s, y, t) ∈ Ω :=
    (continuous_id.prodMk (continuous_const.prodMk continuous_const)).continuousAt.eventually
      (hΩ.mem_nhds hmem)
  have hevy : ∀ᶠ s in 𝓝 y, (x, s, t) ∈ Ω :=
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (hΩ.mem_nhds hmem)
  have hB1_eq : fderiv ℝ (fderiv ℝ B1) (x, y, t) (1, 0, 0) (0, 0, 1) =
      fderiv ℝ (fderiv ℝ Λ3) (x, y, t) (1, 0, 0) (0, 1, 0) :=
    (hB1_xt.congr_of_eventuallyEq (hevx.mono fun s hs ↦ (h_ind_eq s y t hs).1.symm)).unique
      hΛ3_xy
  have hB2_eq : fderiv ℝ (fderiv ℝ B2) (x, y, t) (0, 1, 0) (0, 0, 1) =
      -(fderiv ℝ (fderiv ℝ Λ3) (x, y, t) (0, 1, 0) (1, 0, 0)) :=
    (hB2_yt.congr_of_eventuallyEq (hevy.mono fun s hs ↦ (h_ind_eq x s t hs).2.symm)).unique
      hΛ3_yx.neg
  have hsum_zero : fderiv ℝ (fderiv ℝ B1) (x, y, t) (0, 0, 1) (1, 0, 0) +
      fderiv ℝ (fderiv ℝ B2) (x, y, t) (0, 0, 1) (0, 1, 0) = 0 := by
    rw [(hB1.isSymmSndFDerivAt (by simp)).eq (0, 0, 1) (1, 0, 0),
      (hB2.isSymmSndFDerivAt (by simp)).eq (0, 0, 1) (0, 1, 0),
      hB1_eq, hB2_eq, (hΛ3.isSymmSndFDerivAt (by simp)).eq (1, 0, 0) (0, 1, 0), add_neg_cancel]
  simpa [B1, B2, hsum_zero] using hB1_tx.fun_add hB2_ty

/-- **Instantaneous divergence preservation** for $C^2$ classical 2D ideal MHD solutions: at any
interior point $(x, y, t) \in \Omega$, the time derivative of $\partial_x B_1 + \partial_y B_2$
exists and vanishes identically. -/
theorem deriv_divB_eq_zero_of_induction2D {γ g : ℝ} {U : ℝ → ℝ → ℝ → Fin 8 → ℝ}
    {Ω : Set (ℝ × ℝ × ℝ)} (hΩ : IsOpen Ω) (hsol : IsClassicalMHDSolution2D γ g U Ω)
    {x y t : ℝ} (hmem : (x, y, t) ∈ Ω)
    (hU : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2) (x, y, t)) :
    DifferentiableAt ℝ
        (fun s ↦ deriv (fun r ↦ U r y s 5) x + deriv (fun r ↦ U x r s 6) y) t ∧
      deriv (fun s ↦ deriv (fun r ↦ U r y s 5) x + deriv (fun r ↦ U x r s 6) y) t = 0 :=
  have hd := hasDerivAt_divB_zero_aux hΩ hsol hmem hU
  ⟨hd.differentiableAt, hd.deriv⟩

/-- **Global-in-time solenoidality persistence**: if a $C^2$ classical 2D ideal MHD solution $U$
on an open domain $\Omega$ is solenoidal on $\Omega_0 \subseteq \mathbb{R}^2$ at time $t_0$ and
every segment $\{x\} \times \{y\} \times [t_0, t]$ stays in $\Omega$, then $U$ remains solenoidal
on $\Omega_0$ at time $t$. -/
theorem isSolenoidal2D_of_isClassicalMHDSolution2D {γ g : ℝ}
    {U : ℝ → ℝ → ℝ → Fin 8 → ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {Ω₀ : Set (ℝ × ℝ)} {t₀ t : ℝ}
    (hΩ : IsOpen Ω) (hU : ContDiffOn ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2) Ω)
    (hsol : IsClassicalMHDSolution2D γ g U Ω)
    (hseg : ∀ x y, (x, y) ∈ Ω₀ → ∀ s ∈ Set.uIcc t₀ t, (x, y, s) ∈ Ω)
    (hinit : IsSolenoidal2D (fun x y ↦ magneticField (U x y t₀)) Ω₀) :
    IsSolenoidal2D (fun x y ↦ magneticField (U x y t)) Ω₀ := by
  intro x y hxy
  have hmem_t : (x, y, t) ∈ Ω := hseg x y hxy t Set.right_mem_uIcc
  have hUt : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ U q.1 q.2.1 q.2.2) (x, y, t) :=
    hU.contDiffAt (hΩ.mem_nhds hmem_t)
  have hB1_diff : DifferentiableAt ℝ (fun r ↦ U r y t 5) x := by
    have hc : HasDerivAt (fun r : ℝ ↦ (r, y, t)) (1, 0, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x (y, t))
    exact ((contDiffAt_coord8 hUt 5).differentiableAt (by norm_num)).comp x hc.differentiableAt
  have hB2_diff : DifferentiableAt ℝ (fun r ↦ U x r t 6) y := by
    have hc : HasDerivAt (fun r : ℝ ↦ (x, r, t)) (0, 1, 0) y :=
      (hasDerivAt_const y x).prodMk ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
    exact ((contDiffAt_coord8 hUt 6).differentiableAt (by norm_num)).comp y hc.differentiableAt
  refine ⟨hB1_diff, hB2_diff, ?_⟩
  let divB : ℝ → ℝ := fun s ↦ deriv (fun r ↦ U r y s 5) x + deriv (fun r ↦ U x r s 6) y
  have hdiv_t0 : divB t₀ = 0 := (hinit x y hxy).2.2
  have hdiv_eq : divB t = divB t₀ := by
    rcases eq_or_ne t₀ t with rfl | hne
    · rfl
    · let a := min t₀ t; let b := max t₀ t
      have hab : a < b := min_lt_max.mpr hne
      have hderiv_zero : ∀ s ∈ Set.Icc a b, HasDerivAt divB 0 s := fun s hs ↦
        hasDerivAt_divB_zero_aux hΩ hsol (hseg x y hxy s hs)
          (hU.contDiffAt (hΩ.mem_nhds (hseg x y hxy s hs)))
      have hdiff_on : DifferentiableOn ℝ divB (Set.Icc a b) :=
        fun s hs ↦ (hderiv_zero s hs).differentiableAt.differentiableWithinAt
      have hfderiv_zero : ∀ s ∈ Set.Icc a b, fderivWithin ℝ divB (Set.Icc a b) s = 0 :=
        fun s hs ↦ by
          rw [(hderiv_zero s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (uniqueDiffOn_Icc hab s hs)]; simp
      exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero hdiff_on hfderiv_zero
        Set.right_mem_uIcc Set.left_mem_uIcc
  simpa [divB, magneticField_def, hdiv_t0] using hdiv_eq

end DivergencePreservation

/-! ### 6. Examples and counterexamples -/

section Witnesses
/-- A uniform magnetized ideal MHD state with $\gamma = 7/5$, $\rho = 1$,
$p = 1$, and $\mathbf{B} = (0, 1, 0)$ is physically admissible and has $\beta = 2 > 0$. -/
theorem isPhysical_uniformMHD :
    let U := primToCons (7 / 5) ![1, 0, 0, 0, 1, 0, 1, 0]
    IsPhysical (7 / 5) U ∧ plasmaBeta (7 / 5) U = 2 := by
  refine ⟨isPhysical_primToCons_iff.mpr (by norm_num), ?_⟩
  rw [plasmaBeta_primToCons (by norm_num) (by norm_num)]; norm_num

/-- Any constant physically admissible state solves the homogeneous ($g = 0$) 2D
ideal MHD equations classically on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem isClassicalMHDSolution2D_uniform {γ : ℝ} {U₀ : Fin 8 → ℝ} (hU₀ : IsPhysical γ U₀) :
    IsClassicalMHDSolution2D γ 0 (fun _ _ _ ↦ U₀) Set.univ := by
  apply isClassicalMHDSolution2D_of_hasDerivAt; intro _ _ _ _
  refine ⟨hU₀, 0, 0, 0, hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  ext i; fin_cases i <;> simp

/-- With nonzero gravity ($g \neq 0$), the isothermal magnetized hydrostatic
atmosphere $\rho(y) = \rho_0 e^{-y/H}$, $p(y) = p_0 e^{-y/H}$, $\mathbf{u} = 0$,
$\mathbf{B} = (0, \mu, 0)$ with scale height $H = p_0 / (g \rho_0)$ is a classical 2D MHD
solution on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem isClassicalMHDSolution2D_hydrostatic {γ g ρ₀ p₀ μ : ℝ}
    (hγ : 1 < γ) (hρ₀ : 0 < ρ₀) (hp₀ : 0 < p₀) (hg : g ≠ 0) :
    let H := p₀ / (g * ρ₀)
    let U : ℝ → ℝ → ℝ → Fin 8 → ℝ := fun _ y _ ↦
      primToCons γ ![ρ₀ * Real.exp (-y / H), 0, 0, 0, p₀ * Real.exp (-y / H), 0, μ, 0]
    IsClassicalMHDSolution2D γ g U Set.univ := by
  dsimp only; set H := p₀ / (g * ρ₀); have hγ1 : γ ≠ 1 := ne_of_gt hγ
  apply isClassicalMHDSolution2D_of_hasDerivAt; intro x y t _
  have hρy : 0 < ρ₀ * Real.exp (-y / H) := mul_pos hρ₀ (Real.exp_pos _)
  have hpy : 0 < p₀ * Real.exp (-y / H) := mul_pos hp₀ (Real.exp_pos _)
  have hphys : IsPhysical γ
      (primToCons γ ![ρ₀ * Real.exp (-y / H), 0, 0, 0, p₀ * Real.exp (-y / H), 0, μ, 0]) :=
    isPhysical_primToCons_iff.mpr ⟨hγ, hρy, hpy⟩
  have heq : (fun s ↦ mhdFlux γ (primToCons γ ![ρ₀ * Real.exp (-s / H), 0, 0, 0,
        p₀ * Real.exp (-s / H), 0, μ, 0]) 1) = fun s ↦
      ![0, 0, p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2, 0, 0, 0, 0, 0] := funext fun s ↦ by
    rw [mhdFlux_primToCons_one hγ1 (ne_of_gt (mul_pos hρ₀ (Real.exp_pos _)))]
    ext i; fin_cases i <;> simp
  have hdp : HasDerivAt (fun s : ℝ ↦ p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2)
      (-(ρ₀ * Real.exp (-y / H) * g)) y := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -s / H) (-1 / H) y := by
      simpa using ((hasDerivAt_id y).neg).div_const H
    have hexp : HasDerivAt (fun s : ℝ ↦ p₀ * Real.exp (-s / H) + (-μ ^ 2) / 2)
        (p₀ * (Real.exp (-y / H) * (-1 / H))) y := (hlin.exp.const_mul p₀).add_const _
    have hval : p₀ * (Real.exp (-y / H) * (-1 / H)) = -(ρ₀ * Real.exp (-y / H) * g) := by
      dsimp only [H]; field_simp [hp₀.ne', hg, hρ₀.ne']
    rwa [hval] at hexp
  have hdy : HasDerivAt (fun s : ℝ ↦ mhdFlux γ (primToCons γ
        ![ρ₀ * Real.exp (-s / H), 0, 0, 0, p₀ * Real.exp (-s / H), 0, μ, 0]) 1)
      ![0, 0, -(ρ₀ * Real.exp (-y / H) * g), 0, 0, 0, 0, 0] y := by
    rw [heq, hasDerivAt_pi]
    intro i; fin_cases i <;> first | exact hdp | exact hasDerivAt_const y 0
  refine ⟨hphys, 0, 0, ![0, 0, -(ρ₀ * Real.exp (-y / H) * g), 0, 0, 0, 0, 0],
    hasDerivAt_const t _, hasDerivAt_const x _, hdy, ?_⟩
  ext i; fin_cases i <;> simp [neg_mul]

/-- Negative witness: the zero conservative state is not physically admissible. -/
theorem not_isPhysical_zero : ¬ IsPhysical (7 / 5) 0 := by
  rintro ⟨_, hρ, _⟩; exact lt_irrefl 0 hρ

/-- Negative witness: positive density and magnetic field with zero thermal pressure is not
physically admissible. -/
theorem not_isPhysical_zero_pressure : ¬ IsPhysical (7 / 5) ![1, 0, 0, 0, 0, 0, 1, 0] := by
  rintro ⟨_, _, hp⟩
  simp [pressure_def, kineticEnergy_def, magneticEnergy_def] at hp; norm_num at hp

/-- Negative witness: a uniform state with positive density fails `IsClassicalMHDSolution2D`
whenever $g \neq 0$. -/
theorem not_isClassicalMHDSolution2D_uniform_of_ne_zero {γ g : ℝ} {U₀ : Fin 8 → ℝ}
    (hg : g ≠ 0) (hρ : 0 < U₀ 0) :
    ¬ IsClassicalMHDSolution2D γ g (fun _ _ _ ↦ U₀) Set.univ := by
  intro hsol; rcases hsol 0 0 0 (Set.mem_univ _) with ⟨_, _, _, _, hpde⟩
  have h2 := congr_fun hpde 2; simp [deriv_const] at h2
  exact hg (h2.resolve_left (ne_of_gt hρ))

/-- Negative witness: the radial magnetic field $B(x, y) = (x, y, 0)$ has
$\nabla \cdot B = 2 \neq 0$ and is not solenoidal. -/
theorem not_isSolenoidal2D_radial : ¬ IsSolenoidal2D (fun x y ↦ ![x, y, 0]) Set.univ := by
  intro hsol; have hdiv := (hsol 0 0 (Set.mem_univ _)).2.2; simp at hdiv
end Witnesses
end PaperLib.Magnetohydrodynamics

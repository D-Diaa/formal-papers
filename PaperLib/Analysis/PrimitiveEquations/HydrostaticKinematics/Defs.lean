module

public import PaperLib.Analysis.PDE.IncompressibleFluid

/-!
# Horizontal Advection, Diagnostic Vertical Velocity, Hydrostatic Pressure, and Convective Forms

This module defines the fundamental differential and integral operators of the three-dimensional
hydrostatic primitive equations on a cylindrical slab $\Omega_h \times [a, b]$ over a real inner
product space $E_h$:

* horizontal directional advection $(u \cdot \nabla_h)\varphi(x) = D\varphi(x)(u(x))$;
* diagnostic vertical velocity
  $W_a[v](x, z) = -\int_a^z \mathrm{div}_h(v(\cdot, \zeta))(x)\,d\zeta$ grounded at the impermeable
  bottom $z = a$;
* hydrostatic pressure $P_b[p_s, \rho](x, z) = p_s(x) + \int_z^b \rho(x, \zeta)\,d\zeta$
  integrated downward from the top surface $z = b$;
* the horizontal, vertical, and total hydrostatic convective trilinear forms $\mathcal{B}_h$,
  $\mathcal{B}_z$, and $\mathcal{B}_{\mathrm{PE}} = \mathcal{B}_h + \mathcal{B}_z$,
  together with their basic definitional, boundary-value, and vanishing API.

## Main declarations

* `TauCeti.PDE.horizAdvection`, `TauCeti.PDE.horizAdvection_apply`,
  `TauCeti.PDE.horizAdvection_zero_left`, `TauCeti.PDE.horizAdvection_zero_right`,
  `TauCeti.PDE.horizAdvection_eq_directionalConvection`: horizontal directional advection and its
  identification with `directionalConvection`.
* `TauCeti.PDE.diagnosticVertVel`, `TauCeti.PDE.diagnosticVertVel_def`,
  `TauCeti.PDE.diagnosticVertVel_self`, `TauCeti.PDE.diagnosticVertVel_zero`: diagnostic vertical
  velocity $W_a[v](x, z)$ and bottom impermeability $W_a[v](x, a) = 0$.
* `TauCeti.PDE.hydrostaticPressure`, `TauCeti.PDE.hydrostaticPressure_def`,
  `TauCeti.PDE.hydrostaticPressure_self`, `TauCeti.PDE.hydrostaticPressure_zero_buoyancy`:
  hydrostatic pressure $P_b[p_s, \rho](x, z)$ and top surface boundary value
  $P_b[p_s, \rho](x, b) = p_s(x)$.
* `TauCeti.PDE.horizConvectiveForm`, `TauCeti.PDE.vertConvectiveForm`,
  `TauCeti.PDE.hydrostaticConvectiveForm` (with `_def` and `_zero_{left,middle,right}` lemmas):
  horizontal, vertical, and total three-dimensional hydrostatic convective trilinear forms on
  $\Omega_h \times [a, b]$.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Set
open scoped InnerProductSpace Interval

/-! ### Horizontal advection, diagnostic vertical velocity, hydrostatic pressure, and forms -/

section HorizAdvection

variable {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [NormedSpace ℝ Eₕ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Horizontal directional advection $(u \cdot \nabla_h)\varphi(x) = D\varphi(x)(u(x))$ of a
profile $\varphi : E_h \to F$ along a horizontal vector field $u : E_h \to E_h$ at $x \in E_h$. -/
def horizAdvection (u : Eₕ → Eₕ) (φ : Eₕ → F) (x : Eₕ) : F :=
  fderiv ℝ φ x (u x)

/-- Pointwise evaluation formula for `horizAdvection`. -/
@[simp, grind =]
theorem horizAdvection_apply (u : Eₕ → Eₕ) (φ : Eₕ → F) (x : Eₕ) :
    horizAdvection u φ x = fderiv ℝ φ x (u x) := rfl

/-- Horizontal advection along the zero velocity field vanishes identically. -/
theorem horizAdvection_zero_left (φ : Eₕ → F) (x : Eₕ) :
    horizAdvection 0 φ x = 0 := by
  simp

/-- Horizontal advection of the zero profile vanishes identically. -/
theorem horizAdvection_zero_right (u : Eₕ → Eₕ) (x : Eₕ) :
    horizAdvection u (0 : Eₕ → F) x = 0 := by
  simp

end HorizAdvection

section HorizAdvectionSelf

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]

/-- When $F = E_h$, `horizAdvection` coincides with `directionalConvection`. -/
theorem horizAdvection_eq_directionalConvection (u v : Eₕ → Eₕ) (x : Eₕ) :
    horizAdvection u v x = directionalConvection u v x := by
  rw [horizAdvection_apply, directionalConvection_apply]

end HorizAdvectionSelf

section DiagnosticVertVel

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ]

/-- Diagnostic vertical velocity
$W_a[v](x, z) = -\int_a^z \mathrm{div}_h(v(\cdot, \zeta))(x)\,d\zeta$
grounded at the impermeable bottom $z = a$. -/
def diagnosticVertVel (a : ℝ) (v : Eₕ → ℝ → Eₕ) (x : Eₕ) (z : ℝ) : ℝ :=
  -∫ ζ in a..z, pointwiseDiv (fun y ↦ v y ζ) x

/-- Definitional unfolding of `diagnosticVertVel`. -/
theorem diagnosticVertVel_def (a : ℝ) (v : Eₕ → ℝ → Eₕ) (x : Eₕ) (z : ℝ) :
    diagnosticVertVel a v x z = -∫ ζ in a..z, pointwiseDiv (fun y ↦ v y ζ) x := rfl

/-- Bottom impermeability boundary condition $W_a[v](x, a) = 0$. -/
@[simp, grind =]
theorem diagnosticVertVel_self (a : ℝ) (v : Eₕ → ℝ → Eₕ) (x : Eₕ) :
    diagnosticVertVel a v x a = 0 := by
  simp [diagnosticVertVel_def]

/-- The diagnostic vertical velocity of the zero horizontal velocity field vanishes identically. -/
@[simp, grind =]
theorem diagnosticVertVel_zero (a : ℝ) (x : Eₕ) (z : ℝ) :
    diagnosticVertVel a (0 : Eₕ → ℝ → Eₕ) x z = 0 := by
  simp [diagnosticVertVel_def]

end DiagnosticVertVel

section HydrostaticPressure

variable {M : Type*}

/-- Hydrostatic pressure $P_b[p_s, \rho](x, z) = p_s(x) + \int_z^b \rho(x, \zeta)\,d\zeta$
integrated downward from the top surface $z = b$. -/
def hydrostaticPressure (b : ℝ) (pₛ : M → ℝ) (ρ : M → ℝ → ℝ) (x : M) (z : ℝ) : ℝ :=
  pₛ x + ∫ ζ in z..b, ρ x ζ

/-- Definitional unfolding of `hydrostaticPressure`. -/
theorem hydrostaticPressure_def (b : ℝ) (pₛ : M → ℝ) (ρ : M → ℝ → ℝ) (x : M) (z : ℝ) :
    hydrostaticPressure b pₛ ρ x z = pₛ x + ∫ ζ in z..b, ρ x ζ := rfl

/-- Top surface boundary condition $P_b[p_s, \rho](x, b) = p_s(x)$. -/
@[simp, grind =]
theorem hydrostaticPressure_self (b : ℝ) (pₛ : M → ℝ) (ρ : M → ℝ → ℝ) (x : M) :
    hydrostaticPressure b pₛ ρ x b = pₛ x := by
  simp [hydrostaticPressure_def]

/-- With zero buoyancy $\rho = 0$, the hydrostatic pressure is independent of depth and equals the
surface pressure $p_s(x)$. -/
@[simp, grind =]
theorem hydrostaticPressure_zero_buoyancy (b : ℝ) (pₛ : M → ℝ) (x : M) (z : ℝ) :
    hydrostaticPressure b pₛ (0 : M → ℝ → ℝ) x z = pₛ x := by
  simp [hydrostaticPressure_def]

end HydrostaticPressure

section ConvectiveForms

variable {Eₕ F : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [MeasurableSpace Eₕ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Horizontal convective trilinear form
$\mathcal{B}_h(v, f, g) = \int_{\Omega_h} \bigl(\int_{[a, b]} \langle (v(\cdot, z) \cdot \nabla_h)
f(\cdot, z)(x),\, g(x, z) \rangle\,dz\bigr)\,d\mu_h(x)$ on $\Omega_h \times [a, b]$. -/
def horizConvectiveForm
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) : ℝ :=
  ∫ x in Ωₕ, (∫ z in Icc a b, ⟪horizAdvection (fun y ↦ v y z) (fun y ↦ f y z) x, g x z⟫_ℝ) ∂μₕ

/-- Definitional unfolding of `horizConvectiveForm`. -/
theorem horizConvectiveForm_def
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) :
    horizConvectiveForm μₕ Ωₕ a b v f g =
      ∫ x in Ωₕ,
        (∫ z in Icc a b, ⟪horizAdvection (fun y ↦ v y z) (fun y ↦ f y z) x, g x z⟫_ℝ) ∂μₕ := rfl

/-- Vanishing of `horizConvectiveForm` when the advecting velocity field is zero. -/
@[simp]
theorem horizConvectiveForm_zero_left
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (f g : Eₕ → ℝ → F) :
    horizConvectiveForm μₕ Ωₕ a b 0 f g = 0 := by
  simp [horizConvectiveForm_def]

/-- Vanishing of `horizConvectiveForm` when the advected field is zero. -/
@[simp]
theorem horizConvectiveForm_zero_middle
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (g : Eₕ → ℝ → F) :
    horizConvectiveForm μₕ Ωₕ a b v 0 g = 0 := by
  simp [horizConvectiveForm_def]

/-- Vanishing of `horizConvectiveForm` when the test field is zero. -/
@[simp]
theorem horizConvectiveForm_zero_right
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f : Eₕ → ℝ → F) :
    horizConvectiveForm μₕ Ωₕ a b v f 0 = 0 := by
  simp [horizConvectiveForm_def]

/-- Vertical hydrostatic convective trilinear form
$\mathcal{B}_z(v, f, g) = \int_{\Omega_h} \bigl(\int_{[a, b]} W_a[v](x, z)\,
\langle \partial_z(f(x, \cdot))(z),\, g(x, z) \rangle\,dz\bigr)\,d\mu_h(x)$ on
$\Omega_h \times [a, b]$. -/
def vertConvectiveForm
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) : ℝ :=
  ∫ x in Ωₕ, (∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ) ∂μₕ

/-- Definitional unfolding of `vertConvectiveForm`. -/
theorem vertConvectiveForm_def
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) :
    vertConvectiveForm μₕ Ωₕ a b v f g =
      ∫ x in Ωₕ, (∫ z in Icc a b, diagnosticVertVel a v x z * ⟪deriv (f x) z, g x z⟫_ℝ) ∂μₕ := rfl

/-- Vanishing of `vertConvectiveForm` when the advecting velocity field is zero. -/
@[simp]
theorem vertConvectiveForm_zero_left
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (f g : Eₕ → ℝ → F) :
    vertConvectiveForm μₕ Ωₕ a b 0 f g = 0 := by
  simp [vertConvectiveForm_def]

/-- Vanishing of `vertConvectiveForm` when the advected field is zero. -/
@[simp]
theorem vertConvectiveForm_zero_middle
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (g : Eₕ → ℝ → F) :
    vertConvectiveForm μₕ Ωₕ a b v 0 g = 0 := by
  simp [vertConvectiveForm_def]

/-- Vanishing of `vertConvectiveForm` when the test field is zero. -/
@[simp]
theorem vertConvectiveForm_zero_right
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f : Eₕ → ℝ → F) :
    vertConvectiveForm μₕ Ωₕ a b v f 0 = 0 := by
  simp [vertConvectiveForm_def]

/-- Total three-dimensional hydrostatic convective trilinear form
$\mathcal{B}_{\mathrm{PE}}(v, f, g) = \mathcal{B}_h(v, f, g) + \mathcal{B}_z(v, f, g)$ on
$\Omega_h \times [a, b]$. -/
def hydrostaticConvectiveForm
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) : ℝ :=
  horizConvectiveForm μₕ Ωₕ a b v f g + vertConvectiveForm μₕ Ωₕ a b v f g

/-- Definitional unfolding of `hydrostaticConvectiveForm`. -/
theorem hydrostaticConvectiveForm_def
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f g : Eₕ → ℝ → F) :
    hydrostaticConvectiveForm μₕ Ωₕ a b v f g =
      horizConvectiveForm μₕ Ωₕ a b v f g + vertConvectiveForm μₕ Ωₕ a b v f g := rfl

/-- Vanishing of `hydrostaticConvectiveForm` when the advecting velocity field is zero. -/
@[simp]
theorem hydrostaticConvectiveForm_zero_left
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (f g : Eₕ → ℝ → F) :
    hydrostaticConvectiveForm μₕ Ωₕ a b 0 f g = 0 := by
  simp [hydrostaticConvectiveForm_def]

/-- Vanishing of `hydrostaticConvectiveForm` when the advected field is zero. -/
@[simp]
theorem hydrostaticConvectiveForm_zero_middle
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (g : Eₕ → ℝ → F) :
    hydrostaticConvectiveForm μₕ Ωₕ a b v 0 g = 0 := by
  simp [hydrostaticConvectiveForm_def]

/-- Vanishing of `hydrostaticConvectiveForm` when the test field is zero. -/
@[simp]
theorem hydrostaticConvectiveForm_zero_right
    (μₕ : Measure Eₕ) (Ωₕ : Set Eₕ) (a b : ℝ) (v : Eₕ → ℝ → Eₕ) (f : Eₕ → ℝ → F) :
    hydrostaticConvectiveForm μₕ Ωₕ a b v f 0 = 0 := by
  simp [hydrostaticConvectiveForm_def]

end ConvectiveForms

end TauCeti.PDE

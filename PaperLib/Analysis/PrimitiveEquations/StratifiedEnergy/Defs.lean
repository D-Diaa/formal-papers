module

public import PaperLib.Analysis.PrimitiveEquations.HydrostaticKinematics.Defs

/-!
# Rotating Stratified Primitive Equations and Lorenz Total Stratified Energy

This module defines classical solutions of the rotating stratified primitive equations on a
cylindrical slab $\Omega_h \times [a, b]$ over a finite-dimensional real inner product space $E_h$
with rigid-lid and homogeneous Neumann vertical boundary conditions, together with the Lorenz total
kinetic plus available potential energy functional $\mathcal{E}_{N, S}(v, \rho)$ and its basic
nonnegativity and zero-state API, under standard Lean axioms.

## Main declarations

* `PDE.IsClassicalRotatingStratifiedPEOn`: classical solutions $(v, p_s, \rho)$ of the rotating
  stratified primitive equations on $I \times \Omega_h \times [a, b]$.
* `PDE.isClassicalRotatingStratifiedPEOn_def`, `PDE.isClassicalRotatingStratifiedPEOn_iff`,
  `PDE.isClassicalRotatingStratifiedPEOn_zero`: definitional characterization and zero-state
  solution witness.
* `PDE.totalStratifiedEnergy`: coupled kinetic plus available potential energy
  $\mathcal{E}_{N, S}(v, \rho)(t) = \frac{1}{2}\int_S\int_{[a, b]} \|v\|^2 +
  \frac{1}{2 N^2}\int_S\int_{[a, b]} \rho^2$.
* `PDE.totalStratifiedEnergy_def`, `PDE.totalStratifiedEnergy_apply`,
  `PDE.totalStratifiedEnergy_nonneg`, `PDE.totalStratifiedEnergy_zero`: basic API, unconditional
  nonnegativity, and vanishing at $(0, 0)$.
-/

public section

noncomputable section

namespace PDE

open Laplacian _root_.MeasureTheory Set TauCeti.PDE
open scoped Gradient

/-! ### Classical rotating stratified primitive equations and total stratified energy -/

section Definitions

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [InnerProductSpace ℝ Eₕ] [FiniteDimensional ℝ Eₕ]

/-- Classical solutions $(v, p_s, \rho)$ of the rotating stratified primitive equations on
$I \times \Omega_h \times [a, b]$ with horizontal and vertical viscosities $(\nu_h, \nu_z)$,
buoyancy diffusivities $(\kappa_h, \kappa_z)$, buoyancy frequency $N$, Coriolis parameter profile
$f_{\mathrm{cor}} : E_h \to \mathbb{R}$, and linear rotation operator $J : E_h \to E_h$, subject to
the rigid-lid condition $W_a[v(t)](\cdot, b) = 0$ and homogeneous Neumann vertical boundary
conditions on $[a, b]$. -/
def IsClassicalRotatingStratifiedPEOn
    (νₕ νz κₕ κz N : ℝ) (fCor : Eₕ → ℝ) (J : Eₕ →ₗ[ℝ] Eₕ) (I : Set ℝ) (Ωₕ : Set Eₕ) (a b : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (pₛ : ℝ → Eₕ → ℝ) (ρ : ℝ → Eₕ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I,
    (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ v t y z) Ωₕ) ∧
    (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ ρ t y z) Ωₕ) ∧
    (∀ x ∈ Ωₕ, ContDiff ℝ 2 (v t x)) ∧
    (∀ x ∈ Ωₕ, ContDiff ℝ 2 (ρ t x)) ∧
    ContDiffOn ℝ 1 (pₛ t) Ωₕ ∧
    (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
      DifferentiableAt ℝ (fun s ↦ v s x z) t ∧ DifferentiableAt ℝ (fun s ↦ ρ s x z) t) ∧
    (∀ x ∈ Ωₕ, diagnosticVertVel a (v t) x b = 0) ∧
    (∀ x ∈ Ωₕ,
      deriv (v t x) a = 0 ∧ deriv (v t x) b = 0 ∧ deriv (ρ t x) a = 0 ∧ deriv (ρ t x) b = 0) ∧
    (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
      deriv (fun s ↦ v s x z) t +
        horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x +
        diagnosticVertVel a (v t) x z • deriv (v t x) z +
        fCor x • J (v t x z) +
        ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x =
          νₕ • Δ (fun y ↦ v t y z) x + νz • deriv (deriv (v t x)) z) ∧
    (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
      deriv (fun s ↦ ρ s x z) t +
        horizAdvection (fun y ↦ v t y z) (fun y ↦ ρ t y z) x +
        diagnosticVertVel a (v t) x z * deriv (ρ t x) z -
        N ^ 2 * diagnosticVertVel a (v t) x z =
          κₕ * Δ (fun y ↦ ρ t y z) x + κz * deriv (deriv (ρ t x)) z)

/-- Definitional equation for `IsClassicalRotatingStratifiedPEOn`. -/
theorem isClassicalRotatingStratifiedPEOn_def
    (νₕ νz κₕ κz N : ℝ) (fCor : Eₕ → ℝ) (J : Eₕ →ₗ[ℝ] Eₕ) (I : Set ℝ) (Ωₕ : Set Eₕ) (a b : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (pₛ : ℝ → Eₕ → ℝ) (ρ : ℝ → Eₕ → ℝ → ℝ) :
    IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J I Ωₕ a b v pₛ ρ =
      (∀ t ∈ I,
        (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ v t y z) Ωₕ) ∧
        (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ ρ t y z) Ωₕ) ∧
        (∀ x ∈ Ωₕ, ContDiff ℝ 2 (v t x)) ∧ (∀ x ∈ Ωₕ, ContDiff ℝ 2 (ρ t x)) ∧
        ContDiffOn ℝ 1 (pₛ t) Ωₕ ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          DifferentiableAt ℝ (fun s ↦ v s x z) t ∧ DifferentiableAt ℝ (fun s ↦ ρ s x z) t) ∧
        (∀ x ∈ Ωₕ, diagnosticVertVel a (v t) x b = 0) ∧
        (∀ x ∈ Ωₕ,
          deriv (v t x) a = 0 ∧ deriv (v t x) b = 0 ∧
            deriv (ρ t x) a = 0 ∧ deriv (ρ t x) b = 0) ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          deriv (fun s ↦ v s x z) t +
            horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x +
            diagnosticVertVel a (v t) x z • deriv (v t x) z +
            fCor x • J (v t x z) +
            ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x =
              νₕ • Δ (fun y ↦ v t y z) x + νz • deriv (deriv (v t x)) z) ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          deriv (fun s ↦ ρ s x z) t +
            horizAdvection (fun y ↦ v t y z) (fun y ↦ ρ t y z) x +
            diagnosticVertVel a (v t) x z * deriv (ρ t x) z -
            N ^ 2 * diagnosticVertVel a (v t) x z =
              κₕ * Δ (fun y ↦ ρ t y z) x + κz * deriv (deriv (ρ t x)) z)) := by rfl

/-- Logical unfolding of `IsClassicalRotatingStratifiedPEOn`. -/
@[simp, grind =]
theorem isClassicalRotatingStratifiedPEOn_iff
    {νₕ νz κₕ κz N : ℝ} {fCor : Eₕ → ℝ} {J : Eₕ →ₗ[ℝ] Eₕ} {I : Set ℝ} {Ωₕ : Set Eₕ} {a b : ℝ}
    {v : ℝ → Eₕ → ℝ → Eₕ} {pₛ : ℝ → Eₕ → ℝ} {ρ : ℝ → Eₕ → ℝ → ℝ} :
    IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J I Ωₕ a b v pₛ ρ ↔
      ∀ t ∈ I,
        (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ v t y z) Ωₕ) ∧
        (∀ z ∈ Icc a b, ContDiffOn ℝ 2 (fun y ↦ ρ t y z) Ωₕ) ∧
        (∀ x ∈ Ωₕ, ContDiff ℝ 2 (v t x)) ∧ (∀ x ∈ Ωₕ, ContDiff ℝ 2 (ρ t x)) ∧
        ContDiffOn ℝ 1 (pₛ t) Ωₕ ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          DifferentiableAt ℝ (fun s ↦ v s x z) t ∧ DifferentiableAt ℝ (fun s ↦ ρ s x z) t) ∧
        (∀ x ∈ Ωₕ, diagnosticVertVel a (v t) x b = 0) ∧
        (∀ x ∈ Ωₕ,
          deriv (v t x) a = 0 ∧ deriv (v t x) b = 0 ∧
            deriv (ρ t x) a = 0 ∧ deriv (ρ t x) b = 0) ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          deriv (fun s ↦ v s x z) t +
            horizAdvection (fun y ↦ v t y z) (fun y ↦ v t y z) x +
            diagnosticVertVel a (v t) x z • deriv (v t x) z +
            fCor x • J (v t x z) +
            ∇ (fun y ↦ hydrostaticPressure b (pₛ t) (ρ t) y z) x =
              νₕ • Δ (fun y ↦ v t y z) x + νz • deriv (deriv (v t x)) z) ∧
        (∀ x ∈ Ωₕ, ∀ z ∈ Icc a b,
          deriv (fun s ↦ ρ s x z) t +
            horizAdvection (fun y ↦ v t y z) (fun y ↦ ρ t y z) x +
            diagnosticVertVel a (v t) x z * deriv (ρ t x) z -
            N ^ 2 * diagnosticVertVel a (v t) x z =
              κₕ * Δ (fun y ↦ ρ t y z) x + κz * deriv (deriv (ρ t x)) z) := by rfl

/-- The identically zero state $(0, 0, 0)$ is a classical solution of the rotating stratified
primitive equations on any domain $I \times \Omega_h \times [a, b]$. -/
theorem isClassicalRotatingStratifiedPEOn_zero
    (νₕ νz κₕ κz N : ℝ) (fCor : Eₕ → ℝ) (J : Eₕ →ₗ[ℝ] Eₕ) (I : Set ℝ) (Ωₕ : Set Eₕ) (a b : ℝ) :
    IsClassicalRotatingStratifiedPEOn νₕ νz κₕ κz N fCor J I Ωₕ a b 0 0 0 := by
  intro t _
  refine ⟨fun _ _ ↦ contDiffOn_const (c := 0), fun _ _ ↦ contDiffOn_const (c := 0),
    fun _ _ ↦ contDiff_const (c := 0), fun _ _ ↦ contDiff_const (c := 0),
    contDiffOn_const (c := 0),
    fun _ _ _ _ ↦ ⟨differentiableAt_const 0, differentiableAt_const 0⟩,
    fun x _ ↦ diagnosticVertVel_zero a x b,
    fun _ _ ↦ ⟨by simp, by simp, by simp, by simp⟩,
    fun x _ z _ ↦ ?_, fun x _ z _ ↦ ?_⟩
  · have hp0 : (fun y : Eₕ ↦ hydrostaticPressure b (0 : Eₕ → ℝ) 0 y z) = 0 :=
      funext fun y ↦ hydrostaticPressure_zero_buoyancy b 0 y z
    change deriv (fun _ : ℝ ↦ (0 : Eₕ)) t + horizAdvection 0 0 x +
        diagnosticVertVel a (0 : Eₕ → ℝ → Eₕ) x z • deriv (0 : ℝ → Eₕ) z +
        fCor x • J 0 + ∇ (fun y : Eₕ ↦ hydrostaticPressure b (0 : Eₕ → ℝ) 0 y z) x =
      νₕ • Δ (0 : Eₕ → Eₕ) x + νz • deriv (deriv (0 : ℝ → Eₕ)) z
    rw [hp0, diagnosticVertVel_zero]
    simp [gradient, Pi.zero_def]
  · change deriv (fun _ : ℝ ↦ (0 : ℝ)) t + horizAdvection 0 (0 : Eₕ → ℝ) x +
        diagnosticVertVel a (0 : Eₕ → ℝ → Eₕ) x z * deriv (0 : ℝ → ℝ) z -
        N ^ 2 * diagnosticVertVel a (0 : Eₕ → ℝ → Eₕ) x z =
      κₕ * Δ (0 : Eₕ → ℝ) x + κz * deriv (deriv (0 : ℝ → ℝ)) z
    rw [diagnosticVertVel_zero]
    simp [Pi.zero_def]

end Definitions

section TotalEnergy

variable {Eₕ : Type*} [NormedAddCommGroup Eₕ] [MeasurableSpace Eₕ]

/-- Lorenz total kinetic plus available potential energy
$\mathcal{E}_{N, S}(v, \rho)(t) = \frac{1}{2}\int_S \bigl(\int_{[a, b]} \|v(t, x, z)\|^2\,dz\bigr)
\,d\mu_h(x) + \frac{1}{2 N^2}\int_S \bigl(\int_{[a, b]} \rho(t, x, z)^2\,dz\bigr)\,d\mu_h(x)$
on $S \times [a, b]$ at time $t$. -/
def totalStratifiedEnergy (μₕ : Measure Eₕ) (S : Set Eₕ) (a b N : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (ρ : ℝ → Eₕ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in S, (∫ z in Icc a b, ‖v t x z‖ ^ 2) ∂μₕ) +
    (1 / (2 * N ^ 2)) * (∫ x in S, (∫ z in Icc a b, ρ t x z ^ 2) ∂μₕ)

/-- Definitional expansion of `totalStratifiedEnergy`. -/
theorem totalStratifiedEnergy_def (μₕ : Measure Eₕ) (S : Set Eₕ) (a b N : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (ρ : ℝ → Eₕ → ℝ → ℝ) :
    totalStratifiedEnergy μₕ S a b N v ρ =
      fun t ↦ (1 / 2 : ℝ) * (∫ x in S, (∫ z in Icc a b, ‖v t x z‖ ^ 2) ∂μₕ) +
        (1 / (2 * N ^ 2)) * (∫ x in S, (∫ z in Icc a b, ρ t x z ^ 2) ∂μₕ) := by rfl

/-- Pointwise evaluation of `totalStratifiedEnergy` at time `t`. -/
@[simp, grind =]
theorem totalStratifiedEnergy_apply (μₕ : Measure Eₕ) (S : Set Eₕ) (a b N : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (ρ : ℝ → Eₕ → ℝ → ℝ) (t : ℝ) :
    totalStratifiedEnergy μₕ S a b N v ρ t =
      (1 / 2 : ℝ) * (∫ x in S, (∫ z in Icc a b, ‖v t x z‖ ^ 2) ∂μₕ) +
        (1 / (2 * N ^ 2)) * (∫ x in S, (∫ z in Icc a b, ρ t x z ^ 2) ∂μₕ) := by rfl

/-- The total kinetic plus available potential energy is unconditionally nonnegative. -/
theorem totalStratifiedEnergy_nonneg (μₕ : Measure Eₕ) (S : Set Eₕ) (a b N : ℝ)
    (v : ℝ → Eₕ → ℝ → Eₕ) (ρ : ℝ → Eₕ → ℝ → ℝ) (t : ℝ) :
    0 ≤ totalStratifiedEnergy μₕ S a b N v ρ t := by
  rw [totalStratifiedEnergy_apply]
  have hv_nn : 0 ≤ ∫ x in S, (∫ z in Icc a b, ‖v t x z‖ ^ 2) ∂μₕ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hρ_nn : 0 ≤ ∫ x in S, (∫ z in Icc a b, ρ t x z ^ 2) ∂μₕ :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  positivity

/-- At $(v, \rho) = (0, 0)$, the total stratified energy vanishes identically. -/
theorem totalStratifiedEnergy_zero (μₕ : Measure Eₕ) (S : Set Eₕ) (a b N t : ℝ) :
    totalStratifiedEnergy μₕ S a b N 0 0 t = 0 := by
  simp [totalStratifiedEnergy_apply]

end TotalEnergy

end PDE

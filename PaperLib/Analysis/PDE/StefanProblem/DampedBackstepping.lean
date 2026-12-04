module

public import PaperLib.Analysis.IntegralEquation.ShiftVolterra

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Damped-Oscillatory Volterra Backstepping for Moving-Boundary Stefan Systems

Damped-oscillatory shift-invariant Volterra backstepping transformations, exact resolvent kernel
pairs, uniform $L^2([0, s]) \times \mathbb{R}$ equivalence, and moving-boundary target PDE-ODE
reduction for the one-phase Stefan problem with boundary heat-flux actuator dynamics.

## Main declarations

- `PaperLib.StefanProblem.dampedPhi`, `PaperLib.StefanProblem.dampedFwdKernel`,
  `PaperLib.StefanProblem.dampedLambda`, `PaperLib.StefanProblem.dampedOmega`,
  `PaperLib.StefanProblem.dampedP1`, `PaperLib.StefanProblem.dampedPsi`,
  `PaperLib.StefanProblem.dampedInvKernel`, `PaperLib.StefanProblem.dampedBackstepFwd`,
  `PaperLib.StefanProblem.dampedBackstepInv`,
  `PaperLib.StefanProblem.dampedBackstepFwd_eq_shiftVolterraFwd`,
  `PaperLib.StefanProblem.dampedBackstepInv_eq_shiftVolterraInv`.
- `PaperLib.StefanProblem.hasDerivAt_dampedPsi`,
  `PaperLib.StefanProblem.hasDerivAt_deriv_dampedPsi`,
  `PaperLib.StefanProblem.isShiftVolterraInversePair_damped`,
  `PaperLib.StefanProblem.dampedBackstepInv_dampedBackstepFwd`,
  `PaperLib.StefanProblem.dampedBackstepFwd_dampedBackstepInv`.
- `PaperLib.StefanProblem.dampedFwdL2Const`, `PaperLib.StefanProblem.dampedInvL2Const`,
  `PaperLib.StefanProblem.l2_sq_dampedBackstepFwd_le`,
  `PaperLib.StefanProblem.l2_sq_dampedBackstepInv_le`,
  `PaperLib.StefanProblem.l2_sq_le_mul_dampedBackstepFwd`.
- `PaperLib.StefanProblem.dampedBackstepFwdX`, `PaperLib.StefanProblem.dampedBackstepFwdXX`,
  `PaperLib.StefanProblem.hasDerivWithinAt_dampedBackstepFwd`,
  `PaperLib.StefanProblem.hasDerivWithinAt_dampedBackstepFwdX`,
  `PaperLib.StefanProblem.dampedBackstepFwd_self`,
  `PaperLib.StefanProblem.dampedBackstepFwdX_self`,
  `PaperLib.StefanProblem.dampedBackstepFwdX_zero_eq_h3_div`,
  `PaperLib.StefanProblem.hasDerivWithinAt_dampedBackstepFwd_time`,
  `PaperLib.StefanProblem.dampedTarget_pde_ode`.
-/

public section

open MeasureTheory Set Filter Topology intervalIntegral
open PaperLib.MeasureTheory

namespace PaperLib.StefanProblem

/-! ### 1. Damped-Oscillatory Volterra Backstepping Kernels -/

section DampedKernels

variable (α β c₁ ε s : ℝ) (h w : ℝ → ℝ) (Z x z : ℝ)

/-- Affine forward shift kernel `φ(z) = c₁ * β⁻¹ * z - ε` for damped-oscillatory
backstepping. -/
@[expose]
noncomputable def dampedPhi (β c₁ ε z : ℝ) : ℝ := c₁ * β⁻¹ * z - ε

theorem dampedPhi_def : dampedPhi β c₁ ε = fun y ↦ c₁ * β⁻¹ * y - ε := rfl

@[simp, grind =]
theorem dampedPhi_apply : dampedPhi β c₁ ε z = c₁ * β⁻¹ * z - ε := rfl

theorem continuous_dampedPhi : Continuous (dampedPhi β c₁ ε) :=
  (continuous_const.mul continuous_id).sub continuous_const

/-- Normalized forward shift Volterra kernel `(β / α) * φ(z)`. -/
@[expose]
noncomputable def dampedFwdKernel (α β c₁ ε z : ℝ) : ℝ := (β / α) * dampedPhi β c₁ ε z

theorem dampedFwdKernel_def :
    dampedFwdKernel α β c₁ ε = fun y ↦ (β / α) * dampedPhi β c₁ ε y := rfl

@[simp, grind =]
theorem dampedFwdKernel_apply :
    dampedFwdKernel α β c₁ ε z = (β / α) * dampedPhi β c₁ ε z := rfl

theorem continuous_dampedFwdKernel : Continuous (dampedFwdKernel α β c₁ ε) :=
  continuous_const.mul (continuous_dampedPhi β c₁ ε)

/-- Exponential damping rate `λ̄ = (β * ε) / (2 * α)` of the inverse kernel `ψ`. -/
@[expose]
noncomputable def dampedLambda (α β ε : ℝ) : ℝ := (β * ε) / (2 * α)

theorem dampedLambda_def : dampedLambda α β ε = (β * ε) / (2 * α) := rfl

/-- Oscillatory frequency `ω = √((4 * α * c₁ - (ε * β)^2) / (4 * α^2))` of the inverse
kernel `ψ`. -/
@[expose]
noncomputable def dampedOmega (α β c₁ ε : ℝ) : ℝ :=
  Real.sqrt ((4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2))

theorem dampedOmega_def :
    dampedOmega α β c₁ ε = Real.sqrt ((4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2)) := rfl

/-- Sine amplitude coefficient `p₁ = -((2 * α * c₁ - (ε * β)^2) / (2 * α * β * ω))` of the
inverse kernel `ψ`. -/
@[expose]
noncomputable def dampedP1 (α β c₁ ε : ℝ) : ℝ :=
  -(1 / (2 * α * β * dampedOmega α β c₁ ε)) * (2 * α * c₁ - (ε * β) ^ 2)

theorem dampedP1_def : dampedP1 α β c₁ ε =
    -(1 / (2 * α * β * dampedOmega α β c₁ ε)) * (2 * α * c₁ - (ε * β) ^ 2) := rfl

/-- Damped-oscillatory inverse kernel function
`ψ(z) = exp(λ̄ * z) * (p₁ * sin(ω * z) + ε * cos(ω * z))`. -/
@[expose]
noncomputable def dampedPsi (α β c₁ ε z : ℝ) : ℝ :=
  Real.exp (dampedLambda α β ε * z) *
    (dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z) +
      ε * Real.cos (dampedOmega α β c₁ ε * z))

theorem dampedPsi_def : dampedPsi α β c₁ ε = fun y ↦
    Real.exp (dampedLambda α β ε * y) *
      (dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * y) +
        ε * Real.cos (dampedOmega α β c₁ ε * y)) := rfl

@[simp, grind =]
theorem dampedPsi_apply : dampedPsi α β c₁ ε z =
    Real.exp (dampedLambda α β ε * z) *
      (dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z) +
        ε * Real.cos (dampedOmega α β c₁ ε * z)) := rfl

theorem dampedPsi_zero : dampedPsi α β c₁ ε 0 = ε := by simp

theorem continuous_dampedPsi : Continuous (dampedPsi α β c₁ ε) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))

/-- Normalized inverse shift Volterra kernel `-(β / α) * ψ(z)`. -/
@[expose]
noncomputable def dampedInvKernel (α β c₁ ε z : ℝ) : ℝ := -(β / α) * dampedPsi α β c₁ ε z

theorem dampedInvKernel_def :
    dampedInvKernel α β c₁ ε = fun y ↦ -(β / α) * dampedPsi α β c₁ ε y := rfl

@[simp, grind =]
theorem dampedInvKernel_apply :
    dampedInvKernel α β c₁ ε z = -(β / α) * dampedPsi α β c₁ ε z := rfl

theorem continuous_dampedInvKernel : Continuous (dampedInvKernel α β c₁ ε) :=
  continuous_const.mul (continuous_dampedPsi α β c₁ ε)

/-- Forward damped-oscillatory Volterra backstepping state transformation anchored at `s`. -/
@[expose]
noncomputable def dampedBackstepFwd (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (Z x : ℝ) : ℝ :=
  h x - (β / α) * (∫ y in x..s, dampedPhi β c₁ ε (x - y) * h y) -
    dampedPhi β c₁ ε (x - s) * Z

theorem dampedBackstepFwd_def : dampedBackstepFwd α β c₁ ε s h Z = fun y ↦
    h y - (β / α) * (∫ σ in y..s, dampedPhi β c₁ ε (y - σ) * h σ) -
      dampedPhi β c₁ ε (y - s) * Z := rfl

@[simp, grind =]
theorem dampedBackstepFwd_apply : dampedBackstepFwd α β c₁ ε s h Z x =
    h x - (β / α) * (∫ y in x..s, dampedPhi β c₁ ε (x - y) * h y) -
      dampedPhi β c₁ ε (x - s) * Z := rfl

/-- Inverse damped-oscillatory Volterra backstepping state transformation anchored at `s`. -/
@[expose]
noncomputable def dampedBackstepInv (α β c₁ ε s : ℝ) (w : ℝ → ℝ) (Z x : ℝ) : ℝ :=
  w x - (β / α) * (∫ y in x..s, dampedPsi α β c₁ ε (x - y) * w y) -
    dampedPsi α β c₁ ε (x - s) * Z

theorem dampedBackstepInv_def : dampedBackstepInv α β c₁ ε s w Z = fun y ↦
    w y - (β / α) * (∫ σ in y..s, dampedPsi α β c₁ ε (y - σ) * w σ) -
      dampedPsi α β c₁ ε (y - s) * Z := rfl

@[simp, grind =]
theorem dampedBackstepInv_apply : dampedBackstepInv α β c₁ ε s w Z x =
    w x - (β / α) * (∫ y in x..s, dampedPsi α β c₁ ε (x - y) * w y) -
      dampedPsi α β c₁ ε (x - s) * Z := rfl

end DampedKernels

/-- Exact bridge from `dampedBackstepFwd` to `PaperLib.MeasureTheory.shiftVolterraFwd` for
positive `α` and `β`. -/
theorem dampedBackstepFwd_eq_shiftVolterraFwd {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (c₁ ε s : ℝ) (h : ℝ → ℝ) (Z x : ℝ) :
    dampedBackstepFwd α β c₁ ε s h Z x =
      PaperLib.MeasureTheory.shiftVolterraFwd (dampedFwdKernel α β c₁ ε) s h ((α / β) * Z) x := by
  rw [dampedBackstepFwd_apply, shiftVolterraFwd_apply]
  have h1 : (∫ y in x..s, dampedFwdKernel α β c₁ ε (x - y) * h y) =
      (β / α) * ∫ y in x..s, dampedPhi β c₁ ε (x - y) * h y := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun y _ ↦ by rw [dampedFwdKernel_apply]; ring
  have h2 : dampedFwdKernel α β c₁ ε (x - s) * ((α / β) * Z) = dampedPhi β c₁ ε (x - s) * Z := by
    rw [dampedFwdKernel_apply]; field_simp [hα.ne', hβ.ne']
  rw [h1, h2]

/-- Exact bridge from `dampedBackstepInv` to `PaperLib.MeasureTheory.shiftVolterraInv` for
positive `α` and `β`. -/
theorem dampedBackstepInv_eq_shiftVolterraInv {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (c₁ ε s : ℝ) (w : ℝ → ℝ) (Z x : ℝ) :
    dampedBackstepInv α β c₁ ε s w Z x =
      PaperLib.MeasureTheory.shiftVolterraInv (dampedInvKernel α β c₁ ε) s w ((α / β) * Z) x := by
  rw [dampedBackstepInv_apply, shiftVolterraInv_apply]
  have h1 : (∫ y in x..s, dampedInvKernel α β c₁ ε (x - y) * w y) =
      -(β / α) * ∫ y in x..s, dampedPsi α β c₁ ε (x - y) * w y := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr fun y _ ↦ by rw [dampedInvKernel_apply]; ring
  have h2 : dampedInvKernel α β c₁ ε (x - s) * ((α / β) * Z) = -dampedPsi α β c₁ ε (x - s) * Z := by
    rw [dampedInvKernel_apply]; field_simp [hα.ne', hβ.ne']
  rw [h1, h2]; ring

/-! ### 2. Exact Volterra Resolvent Pair and Two-Sided Inversion -/

section ResolventPair

variable {α β c₁ ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁) (hε : 0 < ε)
  (hε_ub : ε < 2 * Real.sqrt (α * c₁) / β)

include hα hβ hc₁ hε hε_ub

/-- Positivity of the discriminant `4 * α * c₁ - (ε * β)^2` under the subcritical guard
`ε < 2 * √(α * c₁) / β`. -/
theorem damped_discriminant_pos : 0 < 4 * α * c₁ - (ε * β) ^ 2 := by
  have hlt : ε * β < 2 * Real.sqrt (α * c₁) := (lt_div_iff₀ hβ).mp hε_ub
  have hsq : (ε * β) ^ 2 < (2 * Real.sqrt (α * c₁)) ^ 2 :=
    sq_lt_sq' (by linarith [mul_pos hε hβ, Real.sqrt_nonneg (α * c₁)]) hlt
  have h2sq : (2 * Real.sqrt (α * c₁)) ^ 2 = 4 * α * c₁ := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

/-- Positivity of the oscillatory frequency `dampedOmega α β c₁ ε`. -/
theorem dampedOmega_pos : 0 < dampedOmega α β c₁ ε := by
  rw [dampedOmega_def]
  exact Real.sqrt_pos.mpr (div_pos (damped_discriminant_pos hα hβ hc₁ hε hε_ub) (by positivity))

/-- Square of the oscillatory frequency `dampedOmega` under the subcritical guard. -/
theorem dampedOmega_sq :
    dampedOmega α β c₁ ε ^ 2 = (4 * α * c₁ - (ε * β) ^ 2) / (4 * α ^ 2) := by
  rw [dampedOmega_def, Real.sq_sqrt
    (div_nonneg (damped_discriminant_pos hα hβ hc₁ hε hε_ub).le (by positivity))]

private lemma dampedLambda_sq_add_omega_sq :
    dampedLambda α β ε ^ 2 + dampedOmega α β c₁ ε ^ 2 = c₁ / α := by
  rw [dampedLambda_def, dampedOmega_sq hα hβ hc₁ hε hε_ub]
  field_simp [hα.ne']; ring

private lemma dampedLambda_mul_eps_add_omega_mul_p1 :
    dampedLambda α β ε * ε + dampedOmega α β c₁ ε * dampedP1 α β c₁ ε =
      (ε ^ 2 * β ^ 2 - α * c₁) / (α * β) := by
  have hω : dampedOmega α β c₁ ε ≠ 0 := (dampedOmega_pos hα hβ hc₁ hε hε_ub).ne'
  rw [dampedLambda_def, dampedP1_def]
  field_simp [hα.ne', hβ.ne', hω]; ring

omit hα hβ hc₁ hε hε_ub in
private lemma hasDerivAt_dampedPsi_aux (A B z : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (dampedLambda α β ε * y) *
        (A * Real.sin (dampedOmega α β c₁ ε * y) + B * Real.cos (dampedOmega α β c₁ ε * y)))
      (Real.exp (dampedLambda α β ε * z) *
        ((dampedLambda α β ε * A - dampedOmega α β c₁ ε * B) *
            Real.sin (dampedOmega α β c₁ ε * z) +
          (dampedLambda α β ε * B + dampedOmega α β c₁ ε * A) *
            Real.cos (dampedOmega α β c₁ ε * z))) z := by
  set lam := dampedLambda α β ε
  set ω := dampedOmega α β c₁ ε
  have hexp : HasDerivAt (fun y ↦ Real.exp (lam * y)) (lam * Real.exp (lam * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id' z).const_mul lam).exp
  have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y)) (ω * Real.cos (ω * z)) z := by
    simpa [mul_comm] using ((hasDerivAt_id' z).const_mul ω).sin
  have hcos : HasDerivAt (fun y ↦ Real.cos (ω * y)) (-(ω * Real.sin (ω * z))) z := by
    simpa [mul_comm] using ((hasDerivAt_id' z).const_mul ω).cos
  exact (hexp.mul ((hsin.const_mul A).add (hcos.const_mul B))).congr_deriv
    (by dsimp only [Pi.add_apply]; ring)

omit hα hβ hc₁ hε hε_ub in
/-- First derivative of `dampedPsi α β c₁ ε`. -/
theorem hasDerivAt_dampedPsi (z : ℝ) :
    HasDerivAt (dampedPsi α β c₁ ε)
      (Real.exp (dampedLambda α β ε * z) *
        ((dampedLambda α β ε * dampedP1 α β c₁ ε - dampedOmega α β c₁ ε * ε) *
            Real.sin (dampedOmega α β c₁ ε * z) +
          (dampedLambda α β ε * ε + dampedOmega α β c₁ ε * dampedP1 α β c₁ ε) *
            Real.cos (dampedOmega α β c₁ ε * z))) z := by
  simpa only [dampedPsi_def] using
    hasDerivAt_dampedPsi_aux (α := α) (β := β) (c₁ := c₁) (ε := ε) (dampedP1 α β c₁ ε) ε z

/-- Value of `deriv (dampedPsi α β c₁ ε)` at `0`. -/
theorem deriv_dampedPsi_zero :
    deriv (dampedPsi α β c₁ ε) 0 = (ε ^ 2 * β ^ 2 - α * c₁) / (α * β) := by
  rw [(hasDerivAt_dampedPsi (α := α) (β := β) (c₁ := c₁) (ε := ε) 0).deriv]
  have h0 := dampedLambda_mul_eps_add_omega_mul_p1 hα hβ hc₁ hε hε_ub
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_add, one_mul]
  exact h0

/-- Second derivative and linear constant-coefficient ODE
`ψ''(z) = 2 * λ̄ * ψ'(z) - (c₁ / α) * ψ(z)` for `dampedPsi α β c₁ ε`. -/
theorem hasDerivAt_deriv_dampedPsi (z : ℝ) :
    HasDerivAt (deriv (dampedPsi α β c₁ ε))
      (2 * dampedLambda α β ε * deriv (dampedPsi α β c₁ ε) z -
        (c₁ / α) * dampedPsi α β c₁ ε z) z := by
  set lam := dampedLambda α β ε
  set ω := dampedOmega α β c₁ ε
  set A₁ := lam * dampedP1 α β c₁ ε - ω * ε
  set B₁ := lam * ε + ω * dampedP1 α β c₁ ε
  have hd_eq : deriv (dampedPsi α β c₁ ε) = fun y ↦
      Real.exp (lam * y) * (A₁ * Real.sin (ω * y) + B₁ * Real.cos (ω * y)) :=
    funext fun y ↦ (hasDerivAt_dampedPsi (α := α) (β := β) (c₁ := c₁) (ε := ε) y).deriv
  rw [hd_eq]
  have h2 := hasDerivAt_dampedPsi_aux (α := α) (β := β) (c₁ := c₁) (ε := ε) A₁ B₁ z
  refine h2.congr_deriv ?_
  have hlo := dampedLambda_sq_add_omega_sq hα hβ hc₁ hε hε_ub
  rw [dampedPsi_apply]
  change Real.exp (lam * z) * ((lam * A₁ - ω * B₁) * Real.sin (ω * z) +
      (lam * B₁ + ω * A₁) * Real.cos (ω * z)) =
    2 * lam * (Real.exp (lam * z) * (A₁ * Real.sin (ω * z) + B₁ * Real.cos (ω * z))) -
      (c₁ / α) * (Real.exp (lam * z) *
        (dampedP1 α β c₁ ε * Real.sin (ω * z) + ε * Real.cos (ω * z)))
  rw [← hlo]
  dsimp only [A₁, B₁]
  ring

/-- Second-order ODE in homogeneous zero-residual form
`ψ''(z) - 2 * λ̄ * ψ'(z) + (c₁ / α) * ψ(z) = 0`. -/
theorem deriv_deriv_dampedPsi_ode (z : ℝ) :
    deriv (deriv (dampedPsi α β c₁ ε)) z -
        2 * dampedLambda α β ε * deriv (dampedPsi α β c₁ ε) z +
        (c₁ / α) * dampedPsi α β c₁ ε z = 0 := by
  rw [(hasDerivAt_deriv_dampedPsi hα hβ hc₁ hε hε_ub z).deriv]; ring

/-- Under the subcritical frequency guard `0 < ε < 2 * √(α * c₁) / β`,
`(dampedFwdKernel α β c₁ ε, dampedInvKernel α β c₁ ε)` is an exact shift-invariant Volterra
resolvent pair. -/
theorem isShiftVolterraInversePair_damped :
    PaperLib.MeasureTheory.IsShiftVolterraInversePair
      (dampedFwdKernel α β c₁ ε) (dampedInvKernel α β c₁ ε) := by
  set K := dampedFwdKernel α β c₁ ε
  set k := dampedInvKernel α β c₁ ε
  have hk_cont : Continuous k := continuous_dampedInvKernel α β c₁ ε
  let I₀ : ℝ → ℝ := fun z ↦ ∫ τ in (0 : ℝ)..z, k τ
  let I₁ : ℝ → ℝ := fun z ↦ ∫ τ in (0 : ℝ)..z, τ * k τ
  have hI₀ : ∀ z : ℝ, HasDerivAt I₀ (k z) z := fun z ↦
    integral_hasDerivAt_right (hk_cont.intervalIntegrable 0 z)
      (hk_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hk_cont.continuousAt
  have hI₁ : ∀ z : ℝ, HasDerivAt I₁ (z * k z) z := fun z ↦
    integral_hasDerivAt_right ((continuous_id.mul hk_cont).intervalIntegrable 0 z)
      ((continuous_id.mul hk_cont).stronglyMeasurableAtFilter volume (𝓝 z))
      (continuous_id.mul hk_cont).continuousAt
  let F : ℝ → ℝ := fun z ↦ K z - k z - ((c₁ / α) * z - β * ε / α) * I₀ z + (c₁ / α) * I₁ z
  let F' : ℝ → ℝ := fun z ↦ c₁ / α - (-(β / α) * deriv (dampedPsi α β c₁ ε) z) -
    (c₁ / α) * I₀ z + (β * ε / α) * k z
  have hK_d : ∀ z : ℝ, HasDerivAt K (c₁ / α) z := fun z ↦ by
    have hK_eq : K = fun y ↦ (c₁ / α) * y - β * ε / α := funext fun y ↦ by
      simp only [K, dampedFwdKernel_apply, dampedPhi_apply]
      field_simp [hα.ne', hβ.ne']
    rw [hK_eq]
    simpa using ((hasDerivAt_id' z).const_mul (c₁ / α)).sub_const (β * ε / α)
  have hk_d : ∀ z : ℝ, HasDerivAt k (-(β / α) * deriv (dampedPsi α β c₁ ε) z) z := fun z ↦ by
    have hpsi := hasDerivAt_dampedPsi (α := α) (β := β) (c₁ := c₁) (ε := ε) z
    exact (hpsi.const_mul (-(β / α))).congr_deriv (by rw [hpsi.deriv])
  have hF_d : ∀ z : ℝ, HasDerivAt F (F' z) z := fun z ↦ by
    have hprod := (((hasDerivAt_id' z).const_mul (c₁ / α)).sub_const (β * ε / α)).mul (hI₀ z)
    have h1 := ((hK_d z).sub (hk_d z)).sub hprod |>.add ((hI₁ z).const_mul (c₁ / α))
    exact h1.congr_deriv (by dsimp only [F']; ring)
  have hF'_d : ∀ z : ℝ, HasDerivAt F' 0 z := fun z ↦ by
    have hkd : HasDerivAt (fun y ↦ -(β / α) * deriv (dampedPsi α β c₁ ε) y)
        (-(β / α) * (2 * dampedLambda α β ε * deriv (dampedPsi α β c₁ ε) z -
          (c₁ / α) * dampedPsi α β c₁ ε z)) z :=
      (hasDerivAt_deriv_dampedPsi hα hβ hc₁ hε hε_ub z).const_mul (-(β / α))
    have hall := (((hasDerivAt_const z (c₁ / α)).sub hkd).sub ((hI₀ z).const_mul (c₁ / α))).add
      ((hk_d z).const_mul (β * ε / α))
    refine hall.congr_deriv ?_
    rw [dampedLambda_def]
    simp only [k, dampedInvKernel_apply]
    field_simp [hα.ne']
    ring
  have hF'_zero : ∀ z : ℝ, F' z = 0 := fun z ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (fun y ↦ (hF'_d y).differentiableAt) (fun y ↦ (hF'_d y).deriv) z 0
    have hF'0 : F' 0 = 0 := by
      dsimp only [F', I₀]
      rw [integral_same, deriv_dampedPsi_zero hα hβ hc₁ hε hε_ub]
      simp only [k, dampedInvKernel_apply, dampedPsi_zero]
      field_simp [hα.ne', hβ.ne']; ring
    exact hconst.trans hF'0
  have hF_zero : ∀ z : ℝ, F z = 0 := fun z ↦ by
    have hconst := is_const_of_deriv_eq_zero
      (fun y ↦ (hF_d y).differentiableAt) (fun y ↦ (hF_d y).deriv.trans (hF'_zero y)) z 0
    have hF0 : F 0 = 0 := by
      dsimp only [F, I₀, I₁]
      rw [integral_same, integral_same]
      simp only [K, k, dampedFwdKernel_apply, dampedInvKernel_apply, dampedPhi_apply,
        dampedPsi_zero]
      field_simp [hα.ne', hβ.ne']; ring
    exact hconst.trans hF0
  rw [isShiftVolterraInversePair_iff]
  intro z
  rw [integral_shift_conv_comm]
  have hconv : (∫ τ in (0 : ℝ)..z, k τ * K (z - τ)) =
      ((c₁ / α) * z - β * ε / α) * I₀ z - (c₁ / α) * I₁ z := by
    have hsub : (fun τ : ℝ ↦ k τ * K (z - τ)) =
        fun τ ↦ ((c₁ / α) * z - β * ε / α) * k τ - (c₁ / α) * (τ * k τ) := funext fun τ ↦ by
      simp only [K, dampedFwdKernel_apply, dampedPhi_apply]
      field_simp [hα.ne', hβ.ne']; ring
    have hi0 : IntervalIntegrable (fun τ ↦ ((c₁ / α) * z - β * ε / α) * k τ) volume 0 z :=
      (hk_cont.intervalIntegrable 0 z).const_mul _
    have hi1 : IntervalIntegrable (fun τ ↦ (c₁ / α) * (τ * k τ)) volume 0 z :=
      ((continuous_id.mul hk_cont).intervalIntegrable 0 z).const_mul _
    rw [hsub, intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  linarith [hF_zero z, hconv]

/-- Left-after-right Volterra inversion for `(dampedFwdKernel, dampedInvKernel)` on `[0, s]`. -/
theorem dampedBackstepInv_dampedBackstepFwd {s : ℝ} (hs : 0 ≤ s) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (Z : ℝ) {x : ℝ} (hx : x ∈ Icc 0 s) :
    dampedBackstepInv α β c₁ ε s (dampedBackstepFwd α β c₁ ε s h Z) Z x = h x := by
  have hpair := isShiftVolterraInversePair_damped hα hβ hc₁ hε hε_ub
  have hK := continuous_dampedFwdKernel α β c₁ ε
  have hk := continuous_dampedInvKernel α β c₁ ε
  have hsub : uIcc x s ⊆ Icc 0 s := uIcc_subset_Icc hx ⟨hs, le_rfl⟩
  have hcongr : EqOn (dampedBackstepFwd α β c₁ ε s h Z)
      (PaperLib.MeasureTheory.shiftVolterraFwd
        (dampedFwdKernel α β c₁ ε) s h ((α / β) * Z)) (uIcc x s) :=
    fun y _ ↦ dampedBackstepFwd_eq_shiftVolterraFwd hα hβ c₁ ε s h Z y
  rw [dampedBackstepInv_eq_shiftVolterraInv hα hβ,
    PaperLib.MeasureTheory.shiftVolterraInv_congr_eqOn hcongr]
  exact PaperLib.MeasureTheory.shiftVolterraInv_shiftVolterraFwd
    hpair hK hk ((α / β) * Z) (hh.mono hsub)

/-- Right-after-left Volterra inversion for `(dampedFwdKernel, dampedInvKernel)` on `[0, s]`. -/
theorem dampedBackstepFwd_dampedBackstepInv {s : ℝ} (hs : 0 ≤ s) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 s)) (Z : ℝ) {x : ℝ} (hx : x ∈ Icc 0 s) :
    dampedBackstepFwd α β c₁ ε s (dampedBackstepInv α β c₁ ε s w Z) Z x = w x := by
  have hpair := isShiftVolterraInversePair_damped hα hβ hc₁ hε hε_ub
  have hK := continuous_dampedFwdKernel α β c₁ ε
  have hk := continuous_dampedInvKernel α β c₁ ε
  have hsub : uIcc x s ⊆ Icc 0 s := uIcc_subset_Icc hx ⟨hs, le_rfl⟩
  have hcongr : EqOn (dampedBackstepInv α β c₁ ε s w Z)
      (PaperLib.MeasureTheory.shiftVolterraInv
        (dampedInvKernel α β c₁ ε) s w ((α / β) * Z)) (uIcc x s) :=
    fun y _ ↦ dampedBackstepInv_eq_shiftVolterraInv hα hβ c₁ ε s w Z y
  rw [dampedBackstepFwd_eq_shiftVolterraFwd hα hβ,
    PaperLib.MeasureTheory.shiftVolterraFwd_congr_eqOn hcongr]
  exact PaperLib.MeasureTheory.shiftVolterraFwd_shiftVolterraInv
    hpair hK hk ((α / β) * Z) (hw.mono hsub)

end ResolventPair

/-! ### 3. Uniform $L^2([0, s]) \times \mathbb{R}$ Norm Equivalence -/

section L2Equivalence

/-- Explicit positive constant for the forward damped Volterra transform $L^2$ bound. -/
@[expose]
noncomputable def dampedFwdL2Const (α β c₁ ε sMax : ℝ) : ℝ :=
  3 + 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) * (2 * (c₁ * β⁻¹ * sMax) ^ 2 + 2 * ε ^ 2)

theorem dampedFwdL2Const_def (α β c₁ ε sMax : ℝ) : dampedFwdL2Const α β c₁ ε sMax =
    3 + 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) *
      (2 * (c₁ * β⁻¹ * sMax) ^ 2 + 2 * ε ^ 2) := rfl

theorem dampedFwdL2Const_pos (α β c₁ ε : ℝ) {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    0 < dampedFwdL2Const α β c₁ ε sMax := by
  rw [dampedFwdL2Const_def]
  have h1 : 0 ≤ 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) *
      (2 * (c₁ * β⁻¹ * sMax) ^ 2 + 2 * ε ^ 2) := by positivity
  linarith

/-- Explicit positive constant for the inverse damped Volterra transform $L^2$ bound. -/
@[expose]
noncomputable def dampedInvL2Const (α β c₁ ε sMax : ℝ) : ℝ :=
  3 + 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) * (dampedP1 α β c₁ ε ^ 2 + ε ^ 2)

theorem dampedInvL2Const_def (α β c₁ ε sMax : ℝ) : dampedInvL2Const α β c₁ ε sMax =
    3 + 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) * (dampedP1 α β c₁ ε ^ 2 + ε ^ 2) := rfl

theorem dampedInvL2Const_pos (α β c₁ ε : ℝ) {sMax : ℝ} (hsMax : 0 ≤ sMax) :
    0 < dampedInvL2Const α β c₁ ε sMax := by
  rw [dampedInvL2Const_def]
  have h1 : 0 ≤ 3 * (1 + (β / α) ^ 2) * (sMax ^ 2 + sMax) *
      (dampedP1 α β c₁ ε ^ 2 + ε ^ 2) := by positivity
  linarith

private lemma integral_sq_nonneg {s : ℝ} (hs : 0 ≤ s) (f : ℝ → ℝ) :
    0 ≤ ∫ x in (0 : ℝ)..s, f x ^ 2 :=
  intervalIntegral.integral_nonneg hs fun _ _ ↦ sq_nonneg _

private lemma dampedPhi_sq_le {β c₁ ε sMax z : ℝ} (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hz1 : -sMax ≤ z) (hz2 : z ≤ 0) :
    dampedPhi β c₁ ε z ^ 2 ≤ 2 * (c₁ * β⁻¹ * sMax) ^ 2 + 2 * ε ^ 2 := by
  rw [dampedPhi_apply]
  have hsq : (c₁ * β⁻¹ * z) ^ 2 ≤ (c₁ * β⁻¹ * sMax) ^ 2 := by
    have h1 : 0 ≤ c₁ * β⁻¹ := by positivity
    have h2 : |c₁ * β⁻¹ * z| ≤ c₁ * β⁻¹ * sMax := by
      rw [abs_mul, abs_of_nonneg h1]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hz1, by linarith⟩) h1
    rw [← sq_abs (c₁ * β⁻¹ * z)]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  nlinarith [sq_nonneg (c₁ * β⁻¹ * z + ε)]

private lemma dampedPsi_sq_le {α β c₁ ε z : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    (hz : z ≤ 0) :
    dampedPsi α β c₁ ε z ^ 2 ≤ dampedP1 α β c₁ ε ^ 2 + ε ^ 2 := by
  rw [dampedPsi_apply, mul_pow]
  have hexp : Real.exp (dampedLambda α β ε * z) ^ 2 ≤ 1 := by
    have hlam : 0 ≤ dampedLambda α β ε := by rw [dampedLambda_def]; positivity
    have hle : Real.exp (dampedLambda α β ε * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam hz)
    nlinarith [Real.exp_pos (dampedLambda α β ε * z)]
  have htrig : (dampedP1 α β c₁ ε * Real.sin (dampedOmega α β c₁ ε * z) +
      ε * Real.cos (dampedOmega α β c₁ ε * z)) ^ 2 ≤ dampedP1 α β c₁ ε ^ 2 + ε ^ 2 := by
    set θ := dampedOmega α β c₁ ε * z
    have hcs : (dampedP1 α β c₁ ε * Real.cos θ - ε * Real.sin θ) ^ 2 ≥ 0 := sq_nonneg _
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  exact (mul_le_mul hexp htrig (sq_nonneg _) zero_le_one).trans (by ring_nf; rfl)

private lemma integral_sq_damped_op_le {α β s M Z : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M)
    {u K : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 s)) (hK : Continuous K)
    (hK_bd : ∀ z ∈ Icc (-s) 0, K z ^ 2 ≤ M) :
    (∫ x in (0 : ℝ)..s,
      (u x - (β / α) * (∫ y in x..s, K (x - y) * u y) - K (x - s) * Z) ^ 2) ≤
      (3 + 3 * (β / α) ^ 2 * s ^ 2 * M) * (∫ x in (0 : ℝ)..s, u x ^ 2) +
        3 * s * M * Z ^ 2 := by
  set U := ∫ x in (0 : ℝ)..s, u x ^ 2
  set F : ℝ → ℝ := fun x ↦ u x - (β / α) * (∫ y in x..s, K (x - y) * u y) - K (x - s) * Z
  have hK_int : ContinuousOn (fun x ↦ ∫ y in x..s, K (x - y) * u y) (Icc 0 s) :=
    continuousOn_integral_of_continuousOn
      ((hK.comp (continuous_snd.sub continuous_fst)).continuousOn.mul
        (hu.comp continuousOn_fst fun _ hp ↦ hp.1))
      continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ ⟨hs, le_rfl⟩
  have hF : ContinuousOn F (Icc 0 s) :=
    (hu.sub (continuousOn_const.mul hK_int)).sub
      ((hK.comp (continuous_id.sub continuous_const)).mul continuous_const).continuousOn
  have hpt : ∀ x ∈ Icc 0 s,
      F x ^ 2 ≤ 3 * (u x ^ 2 + (β / α) ^ 2 * s * M * U + M * Z ^ 2) := fun x hx ↦ by
    have hKx : ContinuousOn (fun y ↦ K (x - y)) (Icc x s) :=
      (hK.comp (continuous_const.sub continuous_id)).continuousOn
    have hux : ContinuousOn u (Icc x s) := hu.mono (Icc_subset_Icc_left hx.1)
    have hmono : (∫ y in x..s, (K (x - y) * u y) ^ 2) ≤ M * ∫ y in x..s, u y ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hx.2 (((hKx.mul hux).pow 2).intervalIntegrable_of_Icc hx.2)
        (((hux.pow 2).intervalIntegrable_of_Icc hx.2).const_mul M) fun y hy ↦ by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (hK_bd (x - y) ⟨by linarith [hx.1, hy.2], by linarith [hy.1]⟩) (sq_nonneg _)
    have hsub : (∫ y in x..s, u y ^ 2) ≤ U := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (((hu.mono (Icc_subset_Icc_right hx.2)).pow 2).intervalIntegrable_of_Icc hx.1)
        ((hux.pow 2).intervalIntegrable_of_Icc hx.2)
      simp only [Pi.pow_apply] at hadj
      linarith [integral_sq_nonneg hx.1 u, hadj]
    have hint_le : (∫ y in x..s, K (x - y) * u y) ^ 2 ≤ s * M * U := by
      have hi1 : IntervalIntegrable (fun y ↦ K (x - y) * u y) volume x s :=
        (hKx.mul hux).intervalIntegrable_of_Icc hx.2
      have hi2 : IntervalIntegrable (fun y ↦ (K (x - y) * u y) ^ 2) volume x s :=
        ((hKx.mul hux).pow 2).intervalIntegrable_of_Icc hx.2
      refine (sq_integral_le_sub_mul_integral_sq hx.2 hi1 hi2).trans
        ((mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hx.2)).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hx.1] : s - x ≤ s) hM)
        hsub (intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _) (mul_nonneg hs hM)
    have hmul_int : ((β / α) * ∫ y in x..s, K (x - y) * u y) ^ 2 ≤
        (β / α) ^ 2 * s * M * U := by
      rw [mul_pow]; nlinarith [sq_nonneg (β / α)]
    have hbd : (K (x - s) * Z) ^ 2 ≤ M * Z ^ 2 :=
      (mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right
        (hK_bd (x - s) ⟨by linarith [hx.1], by linarith [hx.2]⟩) (sq_nonneg _))
    nlinarith [sq_nonneg (u x + (β / α) * ∫ y in x..s, K (x - y) * u y),
      sq_nonneg ((β / α) * (∫ y in x..s, K (x - y) * u y) - K (x - s) * Z),
      sq_nonneg (K (x - s) * Z + u x)]
  have hu_i : IntervalIntegrable (fun x ↦ u x ^ 2) volume 0 s :=
    (hu.pow 2).intervalIntegrable_of_Icc hs
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (β / α) ^ 2 * s * M * U) volume 0 s :=
    intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun _ : ℝ ↦ M * Z ^ 2) volume 0 s := intervalIntegrable_const
  have h := integral_mono_on (μ := volume) hs ((hF.pow 2).intervalIntegrable_of_Icc hs)
    (((hu_i.add hc1).add hc2).const_mul 3) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hu_i.add hc1) hc2,
    intervalIntegral.integral_add hu_i hc1, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at h
  simp only [sub_zero, smul_eq_mul] at h
  exact h.trans_eq (by ring)

private lemma l2_combine {A U Z M C : ℝ} (hU : 0 ≤ U) (hM : 0 ≤ M)
    {r s sMax : ℝ} (hs : 0 ≤ s) (hsMax : s ≤ sMax)
    (h1 : A ≤ (3 + 3 * r ^ 2 * s ^ 2 * M) * U + 3 * s * M * Z ^ 2)
    (hC : C = 3 + 3 * (1 + r ^ 2) * (sMax ^ 2 + sMax) * M) :
    A + Z ^ 2 ≤ C * (U + Z ^ 2) := by
  have hZ : 0 ≤ Z ^ 2 := sq_nonneg Z
  have hsM : 0 ≤ sMax := hs.trans hsMax
  have hs2 : s ^ 2 ≤ sMax ^ 2 + sMax := by nlinarith [sq_nonneg sMax]
  have hs1 : s ≤ sMax ^ 2 + sMax := by nlinarith [sq_nonneg sMax]
  have hr2 : r ^ 2 ≤ 1 + r ^ 2 := by linarith
  have hcoeff1 : 3 + 3 * r ^ 2 * s ^ 2 * M ≤ C := by
    rw [hC]
    have : 3 * r ^ 2 * s ^ 2 * M ≤ 3 * (1 + r ^ 2) * (sMax ^ 2 + sMax) * M := by gcongr
    linarith
  have hcoeff2 : 1 + 3 * s * M ≤ C := by
    rw [hC]
    have h3 : 1 * s * M ≤ (1 + r ^ 2) * (sMax ^ 2 + sMax) * M := by
      gcongr; linarith [sq_nonneg r]
    linarith
  nlinarith

/-- Uniform $L^2([0, s]) \times \mathbb{R}$ energy bound for the forward damped backstepping
transformation (`0 ≤ s ≤ sMax`). -/
theorem l2_sq_dampedBackstepFwd_le {α β c₁ ε s sMax : ℝ} (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hs : 0 ≤ s) (hsMax : s ≤ sMax) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) (Z : ℝ) :
    (∫ x in (0 : ℝ)..s, dampedBackstepFwd α β c₁ ε s h Z x ^ 2) + Z ^ 2 ≤
      dampedFwdL2Const α β c₁ ε sMax * ((∫ x in (0 : ℝ)..s, h x ^ 2) + Z ^ 2) := by
  set M := 2 * (c₁ * β⁻¹ * sMax) ^ 2 + 2 * ε ^ 2
  have h1 := integral_sq_damped_op_le (α := α) (β := β) (Z := Z) hs (by positivity) hh
    (continuous_dampedPhi β c₁ ε) fun z hz ↦
      dampedPhi_sq_le (sMax := sMax) hβ hc₁ (by linarith [hz.1, hsMax]) hz.2
  change (∫ x in (0 : ℝ)..s, dampedBackstepFwd α β c₁ ε s h Z x ^ 2) ≤
      (3 + 3 * (β / α) ^ 2 * s ^ 2 * M) * (∫ x in (0 : ℝ)..s, h x ^ 2) +
        3 * s * M * Z ^ 2 at h1
  exact l2_combine (integral_sq_nonneg hs h) (by positivity) hs hsMax h1
    (dampedFwdL2Const_def α β c₁ ε sMax)

/-- Uniform $L^2([0, s]) \times \mathbb{R}$ energy bound for the inverse damped backstepping
transformation (`0 ≤ s ≤ sMax`). -/
theorem l2_sq_dampedBackstepInv_le {α β c₁ ε s sMax : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (hs : 0 ≤ s) (hsMax : s ≤ sMax) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 s)) (Z : ℝ) :
    (∫ x in (0 : ℝ)..s, dampedBackstepInv α β c₁ ε s w Z x ^ 2) + Z ^ 2 ≤
      dampedInvL2Const α β c₁ ε sMax * ((∫ x in (0 : ℝ)..s, w x ^ 2) + Z ^ 2) := by
  set M := dampedP1 α β c₁ ε ^ 2 + ε ^ 2
  have h1 := integral_sq_damped_op_le (α := α) (β := β) (Z := Z) hs (by positivity) hw
    (continuous_dampedPsi α β c₁ ε) fun z hz ↦ dampedPsi_sq_le hα hβ hε hz.2
  change (∫ x in (0 : ℝ)..s, dampedBackstepInv α β c₁ ε s w Z x ^ 2) ≤
      (3 + 3 * (β / α) ^ 2 * s ^ 2 * M) * (∫ x in (0 : ℝ)..s, w x ^ 2) +
        3 * s * M * Z ^ 2 at h1
  exact l2_combine (integral_sq_nonneg hs w) (by positivity) hs hsMax h1
    (dampedInvL2Const_def α β c₁ ε sMax)

/-- Coercive reverse $L^2([0, s]) \times \mathbb{R}$ energy bound recovering `(h, Z)` from
`dampedBackstepFwd α β c₁ ε s h Z`. -/
theorem l2_sq_le_mul_dampedBackstepFwd {α β c₁ ε s sMax : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hc₁ : 0 < c₁) (hε : 0 < ε) (hε_ub : ε < 2 * Real.sqrt (α * c₁) / β)
    (hs : 0 ≤ s) (hsMax : s ≤ sMax) {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 s)) (Z : ℝ) :
    (∫ x in (0 : ℝ)..s, h x ^ 2) + Z ^ 2 ≤ dampedInvL2Const α β c₁ ε sMax *
      ((∫ x in (0 : ℝ)..s, dampedBackstepFwd α β c₁ ε s h Z x ^ 2) + Z ^ 2) := by
  set w := dampedBackstepFwd α β c₁ ε s h Z
  have hw_cont : ContinuousOn w (Icc 0 s) := by
    have hK_int : ContinuousOn (fun x ↦ ∫ y in x..s, dampedPhi β c₁ ε (x - y) * h y) (Icc 0 s) :=
      continuousOn_integral_of_continuousOn
        (((continuous_dampedPhi β c₁ ε).comp (continuous_snd.sub continuous_fst)).continuousOn.mul
          (hh.comp continuousOn_fst fun _ hp ↦ hp.1))
        continuousOn_id continuousOn_const (mapsTo_id _) fun _ _ ↦ ⟨hs, le_rfl⟩
    exact (hh.sub (continuousOn_const.mul hK_int)).sub
      (((continuous_dampedPhi β c₁ ε).comp (continuous_id.sub continuous_const)).mul
        continuous_const).continuousOn
  have heq : (∫ x in (0 : ℝ)..s, h x ^ 2) =
      ∫ x in (0 : ℝ)..s, dampedBackstepInv α β c₁ ε s w Z x ^ 2 := by
    refine integral_congr fun x hx ↦ ?_
    have hx' : x ∈ Icc 0 s := uIcc_of_le hs ▸ hx
    rw [dampedBackstepInv_dampedBackstepFwd hα hβ hc₁ hε hε_ub hs hh Z hx']
  rw [heq]
  exact l2_sq_dampedBackstepInv_le hα hβ hε hs hsMax hw_cont Z

end L2Equivalence

/-! ### 4. Spatial & Temporal Derivatives and Target PDE-ODE Transformation -/

section TargetPDE

/-- Spatial first-derivative profile of `dampedBackstepFwd`. -/
@[expose]
noncomputable def dampedBackstepFwdX (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (Z x : ℝ) : ℝ :=
  hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * Z

theorem dampedBackstepFwdX_def (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (Z : ℝ) :
    dampedBackstepFwdX α β c₁ ε s h hx Z = fun y ↦
      hx y - (β * ε / α) * h y - (c₁ / α) * (∫ σ in y..s, h σ) - (c₁ / β) * Z := rfl

@[simp, grind =]
theorem dampedBackstepFwdX_apply (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (Z x : ℝ) :
    dampedBackstepFwdX α β c₁ ε s h hx Z x =
      hx x - (β * ε / α) * h x - (c₁ / α) * (∫ y in x..s, h y) - (c₁ / β) * Z := rfl

/-- Spatial second-derivative profile of `dampedBackstepFwd`. -/
@[expose]
noncomputable def dampedBackstepFwdXX (α β c₁ ε : ℝ) (h hx hxx : ℝ → ℝ) (x : ℝ) : ℝ :=
  hxx x - (β * ε / α) * hx x + (c₁ / α) * h x

theorem dampedBackstepFwdXX_def (α β c₁ ε : ℝ) (h hx hxx : ℝ → ℝ) :
    dampedBackstepFwdXX α β c₁ ε h hx hxx = fun y ↦
      hxx y - (β * ε / α) * hx y + (c₁ / α) * h y := rfl

@[simp, grind =]
theorem dampedBackstepFwdXX_apply (α β c₁ ε : ℝ) (h hx hxx : ℝ → ℝ) (x : ℝ) :
    dampedBackstepFwdXX α β c₁ ε h hx hxx x =
      hxx x - (β * ε / α) * hx x + (c₁ / α) * h x := rfl

/-- Right-boundary evaluation `w(s) = h(s) + ε * Z`. -/
theorem dampedBackstepFwd_self (α β c₁ ε s : ℝ) (h : ℝ → ℝ) (Z : ℝ) :
    dampedBackstepFwd α β c₁ ε s h Z s = h s + ε * Z := by
  simp only [dampedBackstepFwd_apply, integral_same, mul_zero, sub_zero, sub_self,
    dampedPhi_apply, zero_sub, neg_mul]
  ring

/-- Right-boundary evaluation when `h s = 0`: `w(s) = ε * Z`. -/
theorem dampedBackstepFwd_self_of_eq_zero (α β c₁ ε s : ℝ) {h : ℝ → ℝ} (hs : h s = 0) (Z : ℝ) :
    dampedBackstepFwd α β c₁ ε s h Z s = ε * Z := by
  rw [dampedBackstepFwd_self, hs, zero_add]

/-- Right-boundary evaluation of the spatial derivative:
`wx(s) = hx(s) - (β * ε / α) * h(s) - (c₁ / β) * Z`. -/
theorem dampedBackstepFwdX_self (α β c₁ ε s : ℝ) (h hx : ℝ → ℝ) (Z : ℝ) :
    dampedBackstepFwdX α β c₁ ε s h hx Z s =
      hx s - (β * ε / α) * h s - (c₁ / β) * Z := by
  simp only [dampedBackstepFwdX_apply, integral_same, mul_zero, sub_zero]

/-- Right-boundary evaluation of the spatial derivative when `h s = 0`:
`wx(s) = hx(s) - (c₁ / β) * Z`. -/
theorem dampedBackstepFwdX_self_of_eq_zero (α β c₁ ε s : ℝ) {h : ℝ → ℝ} (hx : ℝ → ℝ)
    (hs : h s = 0) (Z : ℝ) :
    dampedBackstepFwdX α β c₁ ε s h hx Z s = hx s - (c₁ / β) * Z := by
  rw [dampedBackstepFwdX_self, hs, mul_zero, sub_zero]

/-- Left-boundary identity at `x = 0` in terms of the CBF `h₃ = -q_c + c₁ * σ` when
`hx 0 = -q_c / k` and `σ = -((k / α) * ∫₀ˢ h + (k / β) * Z)`. -/
theorem dampedBackstepFwdX_zero_eq_h3_div {α β c₁ ε s k q_c : ℝ} (hk : k ≠ 0)
    (h hx : ℝ → ℝ) (Z : ℝ) (hhx0 : hx 0 = -q_c / k) :
    let σ := -((k / α) * (∫ y in (0 : ℝ)..s, h y) + (k / β) * Z)
    let h₃ := -q_c + c₁ * σ
    dampedBackstepFwdX α β c₁ ε s h hx Z 0 = h₃ / k - (β * ε / α) * h 0 := by
  intro σ h₃
  rw [dampedBackstepFwdX_apply, hhx0]
  dsimp only [h₃, σ]
  field_simp [hk]
  ring

private lemma hasDerivWithinAt_dampedPhi_integral {β c₁ ε s : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) {x : ℝ} (hx : x ∈ Icc 0 s) :
    HasDerivWithinAt (fun y ↦ ∫ σ in y..s, dampedPhi β c₁ ε (y - σ) * h σ)
      (ε * h x + (c₁ * β⁻¹) * ∫ σ in x..s, h σ) (Icc 0 s) x := by
  have hs_mem : s ∈ Icc 0 s := ⟨hx.1.trans hx.2, le_rfl⟩
  have hd : ∀ y ∈ Icc 0 s, ∀ σ ∈ Icc 0 s,
      HasDerivWithinAt (fun r ↦ dampedPhi β c₁ ε (r - σ)) (c₁ * β⁻¹) (Icc 0 s) y :=
    fun y _ σ _ ↦ by
      have hlin := ((hasDerivAt_id' y).sub_const σ).const_mul (c₁ * β⁻¹) |>.sub_const ε
      exact (hlin.congr_deriv (by ring)).hasDerivWithinAt
  have hleib := hasDerivWithinAt_integral_kernel_mul_lower
    (K := fun y σ ↦ dampedPhi β c₁ ε (y - σ)) (Kx := fun _ _ ↦ c₁ * β⁻¹)
    ((continuous_dampedPhi β c₁ ε).comp (continuous_fst.sub continuous_snd)).continuousOn
    continuousOn_const hd hh hs_mem hx
  refine hleib.congr_deriv ?_
  rw [sub_self, dampedPhi_apply, mul_zero, zero_sub, neg_neg, intervalIntegral.integral_const_mul]

/-- Relative spatial first derivative of `dampedBackstepFwd` on `[0, s]` (`0 ≤ s`). -/
theorem hasDerivWithinAt_dampedBackstepFwd {α β c₁ ε s : ℝ} (hβ : β ≠ 0) {h hx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) {Z x : ℝ} (hx_mem : x ∈ Icc 0 s)
    (hhx : HasDerivWithinAt h (hx x) (Icc 0 s) x) :
    HasDerivWithinAt (dampedBackstepFwd α β c₁ ε s h Z)
      (dampedBackstepFwdX α β c₁ ε s h hx Z x) (Icc 0 s) x := by
  have hint := (hasDerivWithinAt_dampedPhi_integral (β := β) (c₁ := c₁) (ε := ε)
    hh hx_mem).const_mul (β / α)
  have hbd : HasDerivWithinAt (fun y ↦ dampedPhi β c₁ ε (y - s) * Z) ((c₁ * β⁻¹) * Z)
      (Icc 0 s) x := by
    have hlin := (((hasDerivAt_id' x).sub_const s).const_mul (c₁ * β⁻¹) |>.sub_const ε).mul_const Z
    exact (hlin.congr_deriv (by ring)).hasDerivWithinAt
  have hall := (hhx.sub hint).sub hbd
  refine hall.congr_deriv ?_
  rw [dampedBackstepFwdX_apply]
  field_simp [hβ]
  ring

/-- Relative spatial second derivative of `dampedBackstepFwd` on `[0, s]` (`0 ≤ s`). -/
theorem hasDerivWithinAt_dampedBackstepFwdX {α β c₁ ε s : ℝ} {h hx hxx : ℝ → ℝ}
    (hh : ContinuousOn h (Icc 0 s)) {Z x : ℝ} (hx_mem : x ∈ Icc 0 s)
    (hhx : HasDerivWithinAt h (hx x) (Icc 0 s) x)
    (hhxx : HasDerivWithinAt hx (hxx x) (Icc 0 s) x) :
    HasDerivWithinAt (dampedBackstepFwdX α β c₁ ε s h hx Z)
      (dampedBackstepFwdXX α β c₁ ε h hx hxx x) (Icc 0 s) x := by
  have hs_mem : s ∈ Icc 0 s := ⟨hx_mem.1.trans hx_mem.2, le_rfl⟩
  have hint : HasDerivWithinAt (fun y ↦ ∫ σ in y..s, h σ) (-h x) (Icc 0 s) x := by
    have hleib := hasDerivWithinAt_integral_kernel_mul_lower
      (K := fun _ _ ↦ (1 : ℝ)) (Kx := fun _ _ ↦ (0 : ℝ))
      continuousOn_const continuousOn_const
      (fun y _ σ _ ↦ hasDerivWithinAt_const y (Icc 0 s) (1 : ℝ)) hh hs_mem hx_mem
    simpa using hleib
  have hall := ((hhxx.sub (hhx.const_mul (β * ε / α))).sub (hint.const_mul (c₁ / α))).sub_const
    ((c₁ / β) * Z)
  exact hall.congr_deriv (by rw [dampedBackstepFwdXX_apply]; ring)

/-- Integration by parts identity for `∫ y in x..s, dampedPhi β c₁ ε (x - y) * hxx y` when
`h s = 0`. -/
theorem integral_dampedPhi_mul_deriv2 {β c₁ ε x s : ℝ} {h hx hxx : ℝ → ℝ} (hxs : x ≤ s)
    (hx0 : 0 ≤ x) (hh : ContinuousOn h (Icc 0 s)) (hhx : ContinuousOn hx (Icc 0 s))
    (hdh : ∀ y ∈ Ioo 0 s, HasDerivAt h (hx y) y)
    (hdhx : ∀ y ∈ Ioo 0 s, HasDerivAt hx (hxx y) y)
    (hint_hxx : IntervalIntegrable hxx volume 0 s) (hs0 : h s = 0) :
    (∫ y in x..s, dampedPhi β c₁ ε (x - y) * hxx y) =
      dampedPhi β c₁ ε (x - s) * hx s + ε * hx x - (c₁ * β⁻¹) * h x := by
  have hsub : Icc x s ⊆ Icc 0 s := Icc_subset_Icc_left hx0
  have hsub_u : uIcc x s ⊆ uIcc 0 s := uIcc_subset_uIcc (uIcc_of_le (hx0.trans hxs) ▸ ⟨hx0, hxs⟩)
    right_mem_uIcc
  have hf_d : ∀ y ∈ Ioo x s, HasDerivAt (fun r ↦ dampedPhi β c₁ ε (x - r)) (-(c₁ * β⁻¹)) y :=
    fun y _ ↦ by
      have hlin := (((hasDerivAt_id' y).const_sub x).const_mul (c₁ * β⁻¹)).sub_const ε
      exact hlin.congr_deriv (by ring)
  have hf_c : ContinuousOn (fun r ↦ dampedPhi β c₁ ε (x - r)) (uIcc x s) :=
    ((continuous_dampedPhi β c₁ ε).comp (continuous_const.sub continuous_id)).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hf_c
    (uIcc_of_le hxs ▸ hhx.mono hsub)
    (by simpa only [min_eq_left hxs, max_eq_right hxs] using hf_d)
    (by simpa only [min_eq_left hxs, max_eq_right hxs] using
      fun y hy ↦ hdhx y ⟨hx0.trans_lt hy.1, hy.2⟩)
    continuousOn_const.intervalIntegrable (hint_hxx.mono_set hsub_u)
  have hftc : (∫ y in x..s, (-(c₁ * β⁻¹)) * hx y) = (c₁ * β⁻¹) * h x := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxs (hh.mono hsub)
        (fun y hy ↦ hdh y ⟨hx0.trans_lt hy.1, hy.2⟩)
        ((uIcc_of_le hxs ▸ hhx.mono hsub).intervalIntegrable), hs0]
    ring
  rw [hibp, sub_self, dampedPhi_apply β c₁ ε 0, mul_zero, zero_sub]
  linarith [hftc]

/-- Moving-boundary temporal derivative of `t ↦ dampedBackstepFwd α β c₁ ε (s t) (fun y ↦ h y t)
(Z t) x` within `[t₁, t₂]` at `t₀`. -/
theorem hasDerivWithinAt_dampedBackstepFwd_time {α β c₁ ε B t₁ t₂ t₀ x s' Z' : ℝ}
    {h ht : ℝ → ℝ → ℝ} {s Z : ℝ → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hht : ContinuousOn (Function.uncurry ht) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hdt : ∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ h y τ) (ht y t) (Icc t₁ t₂) t)
    (hx : x ∈ Icc 0 B) (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hs_mem : ∀ᶠ t in 𝓝[Icc t₁ t₂] t₀, s t ∈ Icc 0 B)
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀)
    (hZ : HasDerivWithinAt Z Z' (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ dampedBackstepFwd α β c₁ ε (s t) (fun y ↦ h y t) (Z t) x)
      (ht x t₀ - (β / α) * (dampedPhi β c₁ ε (x - s t₀) * h (s t₀) t₀ * s' +
          ∫ y in x..(s t₀), dampedPhi β c₁ ε (x - y) * ht y t₀) +
        (c₁ * β⁻¹) * s' * Z t₀ - dampedPhi β c₁ ε (x - s t₀) * Z') (Icc t₁ t₂) t₀ := by
  have hK_c : ContinuousOn (fun p : ℝ × ℝ ↦ dampedPhi β c₁ ε (x - p.1)) (Icc 0 B ×ˢ Icc t₁ t₂) :=
    ((continuous_dampedPhi β c₁ ε).comp (continuous_const.sub continuous_fst)).continuousOn
  have hleib := hasDerivWithinAt_integral_upper_of_continuousOn
    (F := fun y t ↦ dampedPhi β c₁ ε (x - y) * h y t)
    (Ft := fun y t ↦ dampedPhi β c₁ ε (x - y) * ht y t)
    (hK_c.mul hh) (hK_c.mul hht)
    (fun y hy t ht_mem ↦ (hdt y hy t ht_mem).const_mul (dampedPhi β c₁ ε (x - y)))
    hx ht₀ hs_mem hs
  have hphi_s : HasDerivWithinAt (fun t ↦ dampedPhi β c₁ ε (x - s t)) (-(c₁ * β⁻¹) * s')
      (Icc t₁ t₂) t₀ := by
    have hcomp := (((hasDerivAt_id' (s t₀)).const_sub x).const_mul (c₁ * β⁻¹) |>.sub_const ε
      ).comp_hasDerivWithinAt t₀ hs
    exact hcomp.congr_deriv (by ring)
  have hprod := hphi_s.mul hZ
  have hall := ((hdt x hx t₀ ht₀).sub (hleib.const_mul (β / α))).sub hprod
  exact (hall.congr (fun t _ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, dampedBackstepFwd_apply])
    (by simp only [Pi.sub_apply, Pi.mul_apply, dampedBackstepFwd_apply])).congr_deriv (by ring)

/-- Exact target PDE-ODE transformation on `[t₁, t₂]`: under `h(s(t), t) = 0`, `h_t = α h_{xx}`,
and `Z'(t) = -β h_x(s(t), t) + d(t)`, the forward damped backstepping transform `(w, Z)`
satisfies `w_t = α w_{xx} + s'(t) * (c₁ / β) * Z(t) - φ(x - s(t)) * d(t)` and
`Z'(t) = -c₁ Z(t) - β w_x(s(t), t) + d(t)`. -/
theorem dampedTarget_pde_ode {α β c₁ ε B t₁ t₂ t₀ x s' : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    {h hx hxx ht : ℝ → ℝ → ℝ} {s Z d : ℝ → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hhx : ContinuousOn (Function.uncurry hx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hhxx : ContinuousOn (Function.uncurry hxx) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hht : ContinuousOn (Function.uncurry ht) (Icc 0 B ×ˢ Icc t₁ t₂))
    (hdx : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s t), HasDerivAt (fun r ↦ h r t) (hx y t) y)
    (hdhx : ∀ t ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s t), HasDerivAt (fun r ↦ hx r t) (hxx y t) y)
    (hdt : ∀ y ∈ Icc 0 B, ∀ t ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ h y τ) (ht y t) (Icc t₁ t₂) t)
    (hs_mem : MapsTo s (Icc t₁ t₂) (Icc 0 B)) (ht₀ : t₀ ∈ Icc t₁ t₂)
    (hx_mem : x ∈ Icc 0 (s t₀))
    (hs : HasDerivWithinAt s s' (Icc t₁ t₂) t₀)
    (hhs : h (s t₀) t₀ = 0)
    (hpde : ∀ y ∈ Icc 0 (s t₀), ht y t₀ = α * hxx y t₀)
    (hZ : HasDerivWithinAt Z (-β * hx (s t₀) t₀ + d t₀) (Icc t₁ t₂) t₀) :
    HasDerivWithinAt (fun t ↦ dampedBackstepFwd α β c₁ ε (s t) (fun y ↦ h y t) (Z t) x)
        (α * dampedBackstepFwdXX α β c₁ ε (fun y ↦ h y t₀) (fun y ↦ hx y t₀)
            (fun y ↦ hxx y t₀) x +
          s' * (c₁ / β) * Z t₀ - dampedPhi β c₁ ε (x - s t₀) * d t₀) (Icc t₁ t₂) t₀ ∧
      HasDerivWithinAt Z
        (-c₁ * Z t₀ - β * dampedBackstepFwdX α β c₁ ε (s t₀) (fun y ↦ h y t₀)
          (fun y ↦ hx y t₀) (Z t₀) (s t₀) + d t₀) (Icc t₁ t₂) t₀ := by
  have hst₀ : s t₀ ∈ Icc 0 B := hs_mem ht₀
  have hx_B : x ∈ Icc 0 B := ⟨hx_mem.1, hx_mem.2.trans hst₀.2⟩
  have hsub_s : Icc 0 (s t₀) ⊆ Icc 0 B := Icc_subset_Icc_right hst₀.2
  have hh_s : ContinuousOn (fun y ↦ h y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hh ht₀).mono hsub_s
  have hhx_s : ContinuousOn (fun y ↦ hx y t₀) (Icc 0 (s t₀)) :=
    (continuousOn_slice_left hhx ht₀).mono hsub_s
  have hhxx_int : IntervalIntegrable (fun y ↦ hxx y t₀) volume 0 (s t₀) :=
    intervalIntegrable_slice_left hhxx ⟨le_rfl, hst₀.1.trans hst₀.2⟩ hst₀ ht₀
  have hibp := integral_dampedPhi_mul_deriv2 (β := β) (c₁ := c₁) (ε := ε) hx_mem.2 hx_mem.1
    hh_s hhx_s (hdx t₀ ht₀) (hdhx t₀ ht₀) hhxx_int hhs
  have ht_eq : (∫ y in x..(s t₀), dampedPhi β c₁ ε (x - y) * ht y t₀) =
      α * ∫ y in x..(s t₀), dampedPhi β c₁ ε (x - y) * hxx y t₀ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    have hy' : y ∈ Icc 0 (s t₀) :=
      (uIcc_subset_Icc ⟨hx_mem.1, hx_mem.2⟩ ⟨hst₀.1, le_rfl⟩) hy
    rw [hpde y hy']; ring
  have hw_d := hasDerivWithinAt_dampedBackstepFwd_time (α := α) (β := β) (c₁ := c₁) (ε := ε)
    hh hht hdt hx_B ht₀ (eventually_mem_nhdsWithin.mono fun _ ht ↦ hs_mem ht) hs hZ
  refine ⟨hw_d.congr_deriv ?_, hZ.congr_deriv ?_⟩
  · rw [hhs, mul_zero, zero_mul, zero_add, ht_eq, hibp, hpde x hx_mem, dampedBackstepFwdXX_apply]
    field_simp [hα, hβ]
    ring
  · rw [dampedBackstepFwdX_self_of_eq_zero α β c₁ ε (s t₀) (fun y ↦ hx y t₀) hhs]
    field_simp [hβ]
    ring

end TargetPDE

end PaperLib.StefanProblem

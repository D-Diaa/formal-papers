module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Arnold's Energy–Casimir Convexity Method for Nonlinear Vortex Stability

This module develops Vladimir Arnold's nonlinear Lyapunov stability method for steady
two-dimensional incompressible Euler equilibria via Bregman Casimir remainders and combined
energy–Casimir variational functionals:

1. **Arnold Bregman Casimir remainder and energy–Casimir functionals**: for a Casimir density
   $\Phi : \mathbb{R} \to \mathbb{R}$, we define the pointwise Bregman remainder
   $\mathcal{B}_{\Phi}(\omega_0, \xi) = \Phi(\omega_0 + \xi) - \Phi(\omega_0) - \Phi'(\omega_0)\xi$,
   the energy–Casimir functional $\mathcal{H}_{\Phi}(u, \omega)$ on an arbitrary measure space
   $(\Omega, \mu)$ and normed velocity target $F$, the quadratic–Bregman perturbation functional
   $\mathcal{A}_{\Phi, \omega_0}(\delta u, \delta \omega)$, and the Arnold steady equilibrium
   relation $\psi_0(x) = \Phi'(\omega_0(x))$.
2. **Taylor–Bregman quadratic coercivity bounds**: for twice-differentiable $\Phi$ satisfying
   $c_1 \le \Phi''(s) \le c_2$ across $\mathbb{R}$, we prove the global two-sided quadratic
   enclosure $\frac{c_1}{2} \xi^2 \le \mathcal{B}_{\Phi}(\omega_0, \xi) \le \frac{c_2}{2} \xi^2$,
   exact quadratic identity for the enstrophy Casimir $\Phi_\alpha(s) = \frac{\alpha}{2} s^2$, and
   explicit non-quadratic strictly convex cosine-perturbed Casimir models
   $\Phi(s) = \frac{\alpha}{2} s^2 + \beta \cos s$ ($0 < \beta < \alpha$).
3. **Arnold's first and second nonlinear $L^2$ stability theorems**: we establish exact
   cancellation of the linear variation $\mathcal{H}_{\Phi}(u_0 + \delta u, \omega_0 + \delta\omega)
   - \mathcal{H}_{\Phi}(u_0, \omega_0) = \mathcal{A}_{\Phi, \omega_0}(\delta u, \delta\omega)$ under
   the Green velocity–vorticity pairing identity, Arnold's first stability theorem under uniform
   convexity $0 < c_1 \le \Phi'' \le c_2$, Arnold's second stability theorem under uniform
   concavity $-C_2 \le \Phi'' \le -C_1 < 0$ when a Poincaré spectral constant $\lambda_1 > 0$
   satisfies $C_1 > \lambda_1^{-1}$, and concrete sinusoidal fluid witnesses on $[0, \pi]$.

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `PDE.bregmanCasimirRemainder`, `PDE.energyCasimirFunctional`,
  `PDE.arnoldPerturbationFunctional`, `PDE.IsArnoldEquilibrium`: Bregman Casimir remainder,
  energy–Casimir functional, quadratic–Bregman perturbation functional, and steady
  streamfunction–vorticity equilibrium predicate.
* `PDE.le_bregmanCasimirRemainder_of_le_second_deriv`,
  `PDE.bregmanCasimirRemainder_le_of_second_deriv_le`,
  `PDE.bregmanCasimirRemainder_bounds`: global Taylor–Bregman quadratic lower and upper enclosures.
* `PDE.enstrophyCasimir`, `PDE.bregmanCasimirRemainder_enstrophyCasimir`,
  `PDE.cosineEnstrophyCasimir`, `PDE.second_deriv_cosineEnstrophyCasimir_bounds`,
  `PDE.bregmanCasimirRemainder_cosineEnstrophyCasimir_ne`: quadratic and genuine non-quadratic
  Casimir models.
* `PDE.energyCasimirFunctional_add_sub_eq`, `PDE.energyCasimirFunctional_add_sub_eq_of_memLp`:
  exact energy–Casimir first-variation cancellation at an Arnold equilibrium.
* `PDE.arnold_first_stability_bound`, `PDE.arnold_first_stability_of_energyCasimir_eq`:
  Arnold's first nonlinear $L^2$ kinetic-plus-enstrophy Lyapunov bound.
* `PDE.arnold_second_stability_enstrophy_chain`, `PDE.arnold_second_stability_enstrophy_le`,
  `PDE.arnold_second_stability_velocity_le`, `PDE.arnold_second_stability_of_energyCasimir_eq`:
  Arnold's second nonlinear $L^2$ stability theorem under Poincaré-subcritical concavity.
* `PDE.exists_isArnoldEquilibrium`, `PDE.exists_not_isArnoldEquilibrium`,
  `PDE.exists_sinusoidal_arnold_second_stability_witness`: non-vacuity and non-tautology witnesses
  on $[0, \pi]$.
-/

public section

noncomputable section

namespace PDE

open MeasureTheory Set Real
open scoped InnerProductSpace

/-! ### Arnold Bregman Casimir remainder and energy–Casimir functionals -/

section Definitions

/-- Pointwise Bregman Casimir remainder
$\mathcal{B}_{\Phi}(\omega_0, \xi) = \Phi(\omega_0 + \xi) - \Phi(\omega_0) - \Phi'(\omega_0)\xi$
measuring the nonlinear excess of a Casimir density $\Phi : \mathbb{R} \to \mathbb{R}$ above its
tangent line at base vorticity $\omega_0$. -/
def bregmanCasimirRemainder (Φ : ℝ → ℝ) (ω₀ ξ : ℝ) : ℝ :=
  Φ (ω₀ + ξ) - Φ ω₀ - deriv Φ ω₀ * ξ

/-- Unfolding formula for the pointwise Bregman Casimir remainder `bregmanCasimirRemainder`. -/
@[simp, grind =] theorem bregmanCasimirRemainder_apply (Φ : ℝ → ℝ) (ω₀ ξ : ℝ) :
    bregmanCasimirRemainder Φ ω₀ ξ = Φ (ω₀ + ξ) - Φ ω₀ - deriv Φ ω₀ * ξ := by rfl

/-- The Bregman Casimir remainder vanishes at zero vorticity perturbation $\xi = 0$. -/
theorem bregmanCasimirRemainder_zero_right (Φ : ℝ → ℝ) (ω₀ : ℝ) :
    bregmanCasimirRemainder Φ ω₀ 0 = 0 := by
  simp [bregmanCasimirRemainder_apply]

/-- Negating the Casimir density negates its Bregman remainder at every $(\omega_0, \xi)$. -/
theorem bregmanCasimirRemainder_neg (Φ : ℝ → ℝ) (ω₀ ξ : ℝ) :
    bregmanCasimirRemainder (fun s ↦ -Φ s) ω₀ ξ = -bregmanCasimirRemainder Φ ω₀ ξ := by
  have hd : deriv (fun s ↦ -Φ s) ω₀ = -deriv Φ ω₀ := deriv.neg
  rw [bregmanCasimirRemainder_apply, bregmanCasimirRemainder_apply, hd]; ring

/-- Scaling a Casimir density by a constant $c \in \mathbb{R}$ scales its Bregman remainder by $c$.
-/
theorem bregmanCasimirRemainder_const_mul (c : ℝ) (Φ : ℝ → ℝ) (ω₀ ξ : ℝ) :
    bregmanCasimirRemainder (fun s ↦ c * Φ s) ω₀ ξ = c * bregmanCasimirRemainder Φ ω₀ ξ := by
  simp only [bregmanCasimirRemainder_apply, deriv_const_mul_field']; ring

/-- Any affine Casimir density $s \mapsto a s + b$ has identically zero Bregman remainder,
reflecting conservation of total circulation and domain measure. -/
theorem bregmanCasimirRemainder_affine_eq_zero (a b ω₀ ξ : ℝ) :
    bregmanCasimirRemainder (fun s ↦ a * s + b) ω₀ ξ = 0 := by
  have hd : deriv (fun s : ℝ ↦ a * s + b) ω₀ = a := by
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s + b) (a * 1) ω₀ :=
      ((hasDerivAt_id' ω₀).const_mul a).add_const b
    rw [h1.deriv, mul_one]
  rw [bregmanCasimirRemainder_apply, hd]; ring

section Functional

variable {Ω : Type*} [MeasurableSpace Ω] {F : Type*} [SeminormedAddCommGroup F]

/-- Combined kinetic-energy and Casimir functional
$\mathcal{H}_{\Phi}(u, \omega) = \frac{1}{2} \int_\Omega \|u(x)\|^2 \, d\mu(x) +
\int_\Omega \Phi(\omega(x)) \, d\mu(x)$ on a measure space $(\Omega, \mu)$. -/
def energyCasimirFunctional (μ : Measure Ω) (Φ : ℝ → ℝ) (u : Ω → F) (ω : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ‖u x‖ ^ 2 ∂μ + ∫ x, Φ (ω x) ∂μ

/-- Unfolding formula for the combined kinetic-energy and Casimir functional
`energyCasimirFunctional`. -/
@[simp, grind =]
theorem energyCasimirFunctional_apply (μ : Measure Ω) (Φ : ℝ → ℝ) (u : Ω → F) (ω : Ω → ℝ) :
    energyCasimirFunctional μ Φ u ω =
      (1 / 2 : ℝ) * ∫ x, ‖u x‖ ^ 2 ∂μ + ∫ x, Φ (ω x) ∂μ := by rfl

/-- Arnold's quadratic–Bregman perturbation functional
$\mathcal{A}_{\Phi, \omega_0}(\delta u, \delta \omega) =
\frac{1}{2} \int_\Omega \|\delta u(x)\|^2 \, d\mu(x) +
\int_\Omega \mathcal{B}_{\Phi}(\omega_0(x), \delta \omega(x)) \, d\mu(x)$. -/
def arnoldPerturbationFunctional
    (μ : Measure Ω) (Φ : ℝ → ℝ) (ω₀ : Ω → ℝ) (δu : Ω → F) (δω : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, ‖δu x‖ ^ 2 ∂μ + ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω x) ∂μ

/-- Unfolding formula for Arnold's quadratic–Bregman perturbation functional
`arnoldPerturbationFunctional`. -/
@[simp, grind =] theorem arnoldPerturbationFunctional_apply
    (μ : Measure Ω) (Φ : ℝ → ℝ) (ω₀ : Ω → ℝ) (δu : Ω → F) (δω : Ω → ℝ) :
    arnoldPerturbationFunctional μ Φ ω₀ δu δω =
      (1 / 2 : ℝ) * ∫ x, ‖δu x‖ ^ 2 ∂μ +
        ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω x) ∂μ := by rfl

/-- Arnold's perturbation functional vanishes at $(\delta u, \delta\omega) = (0, 0)$. -/
theorem arnoldPerturbationFunctional_zero (μ : Measure Ω) (Φ : ℝ → ℝ) (ω₀ : Ω → ℝ) :
    arnoldPerturbationFunctional μ Φ ω₀ (0 : Ω → F) 0 = 0 := by
  simp [arnoldPerturbationFunctional_apply]

end Functional

/-- A base streamfunction $\psi_0 : \Omega \to \mathbb{R}$ and vorticity $\omega_0 : \Omega \to
\mathbb{R}$ form an Arnold steady Euler equilibrium for Casimir density $\Phi$ if
$\psi_0(x) = \Phi'(\omega_0(x))$ holds pointwise across $\Omega$. -/
def IsArnoldEquilibrium {Ω : Type*} (Φ : ℝ → ℝ) (ψ₀ ω₀ : Ω → ℝ) : Prop :=
  ∀ x, ψ₀ x = deriv Φ (ω₀ x)

/-- Pointwise characterization of the Arnold steady Euler equilibrium predicate
`IsArnoldEquilibrium`. -/
@[simp, grind =] theorem isArnoldEquilibrium_iff {Ω : Type*} {Φ : ℝ → ℝ} {ψ₀ ω₀ : Ω → ℝ} :
    IsArnoldEquilibrium Φ ψ₀ ω₀ ↔ ∀ x, ψ₀ x = deriv Φ (ω₀ x) := Iff.rfl

end Definitions

/-! ### Taylor–Bregman quadratic bounds and Casimir density models -/

section BregmanBounds

/-- Global Taylor–Bregman quadratic lower bound: if $\Phi$ and $\Phi'$ are differentiable on
$\mathbb{R}$ with $c_1 \le \Phi''(s)$ for all $s \in \mathbb{R}$, then
$\frac{c_1}{2} \xi^2 \le \mathcal{B}_{\Phi}(\omega_0, \xi)$ for all $\omega_0, \xi$. -/
theorem le_bregmanCasimirRemainder_of_le_second_deriv {Φ : ℝ → ℝ} {c₁ : ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (ω₀ ξ : ℝ) :
    c₁ / 2 * ξ ^ 2 ≤ bregmanCasimirRemainder Φ ω₀ ξ := by
  let g₁ : ℝ → ℝ := fun t ↦ bregmanCasimirRemainder Φ ω₀ t - c₁ / 2 * t ^ 2
  let g₁' : ℝ → ℝ := fun t ↦ deriv Φ (ω₀ + t) - deriv Φ ω₀ - c₁ * t
  have hg₁_deriv : ∀ t, HasDerivAt g₁ (g₁' t) t := by
    intro t
    have h1 := (hΦ (ω₀ + t)).hasDerivAt.comp_const_add ω₀ t
    have h2 : HasDerivAt (fun s ↦ deriv Φ ω₀ * s) (deriv Φ ω₀ * 1) t :=
      (hasDerivAt_id t).const_mul (deriv Φ ω₀)
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hsub :=
      ((h1.fun_sub (hasDerivAt_const t (Φ ω₀))).fun_sub h2).fun_sub (hp.const_mul (c₁ / 2))
    rw [show g₁ = fun s ↦ ((Φ (ω₀ + s) - Φ ω₀) - deriv Φ ω₀ * s) - c₁ / 2 * s ^ 2 from rfl]
    convert hsub using 1
    dsimp only [g₁']; ring
  have hg₁'_deriv : ∀ t, HasDerivAt g₁' (deriv (deriv Φ) (ω₀ + t) - c₁) t := by
    intro t
    have h1 := (hdΦ (ω₀ + t)).hasDerivAt.comp_const_add ω₀ t
    have hsub :=
      (h1.fun_sub (hasDerivAt_const t (deriv Φ ω₀))).fun_sub ((hasDerivAt_id' t).const_mul c₁)
    rw [show g₁' = fun s ↦ (deriv Φ (ω₀ + s) - deriv Φ ω₀) - c₁ * s from rfl]
    convert hsub using 1; ring
  have hg₁'_mono : Monotone g₁' := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hg₁'_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hg₁'_deriv t).deriv]; linarith [hc₁ (ω₀ + t)]
  have hg₁_zero : g₁ 0 = 0 := by simp [g₁]
  have hg₁'_zero : g₁' 0 = 0 := by simp [g₁']
  suffices 0 ≤ g₁ ξ by dsimp only [g₁] at this; linarith
  rcases le_total 0 ξ with hξ | hξ
  · have hm : MonotoneOn g₁ (Icc 0 ξ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 ξ)
        (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₁_deriv t).hasDerivWithinAt)
        fun t ht ↦ by linarith [hg₁'_mono (interior_subset ht).1]
    exact hg₁_zero ▸ hm ⟨le_rfl, hξ⟩ ⟨hξ, le_rfl⟩ hξ
  · have ha : AntitoneOn g₁ (Icc ξ 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ξ 0)
        (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg₁_deriv t).hasDerivWithinAt)
        fun t ht ↦ by linarith [hg₁'_mono (interior_subset ht).2]
    exact hg₁_zero ▸ ha ⟨le_rfl, hξ⟩ ⟨hξ, le_rfl⟩ hξ

/-- Strict positivity of the Bregman Casimir remainder for nonzero perturbations $\xi \neq 0$ under
uniform convexity $0 < c_1 \le \Phi''$. -/
theorem bregmanCasimirRemainder_pos_of_pos_second_deriv {Φ : ℝ → ℝ} {c₁ : ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (ω₀ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    0 < bregmanCasimirRemainder Φ ω₀ ξ :=
  lt_of_lt_of_le (mul_pos (half_pos hc₁_pos) (sq_pos_of_ne_zero hξ))
    (le_bregmanCasimirRemainder_of_le_second_deriv hΦ hdΦ hc₁ ω₀ ξ)

/-- Global Taylor–Bregman quadratic upper bound: if $\Phi$ and $\Phi'$ are differentiable on
$\mathbb{R}$ with $\Phi''(s) \le c_2$ for all $s \in \mathbb{R}$, then
$\mathcal{B}_{\Phi}(\omega_0, \xi) \le \frac{c_2}{2} \xi^2$ for all $\omega_0, \xi$. -/
theorem bregmanCasimirRemainder_le_of_second_deriv_le {Φ : ℝ → ℝ} {c₂ : ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂) (ω₀ ξ : ℝ) :
    bregmanCasimirRemainder Φ ω₀ ξ ≤ c₂ / 2 * ξ ^ 2 := by
  have hd_neg : deriv (fun s ↦ -Φ s) = fun s ↦ -deriv Φ s := funext fun _ ↦ deriv.neg
  have hdd_neg : ∀ s, -c₂ ≤ deriv (deriv (fun t ↦ -Φ t)) s := by
    intro s
    have h2 : deriv (fun t ↦ -deriv Φ t) s = -deriv (deriv Φ) s := deriv.neg
    rw [hd_neg, h2]; linarith [hc₂ s]
  have hd_diff : Differentiable ℝ (deriv (fun s ↦ -Φ s)) := by
    rw [hd_neg]; exact hdΦ.neg
  have hlow := le_bregmanCasimirRemainder_of_le_second_deriv (Φ := fun s ↦ -Φ s)
    (fun s ↦ (hΦ s).neg) hd_diff hdd_neg ω₀ ξ
  rw [bregmanCasimirRemainder_neg] at hlow; linarith

/-- Two-sided Taylor–Bregman quadratic bounds: if $c_1 \le \Phi''(s) \le c_2$ for all
$s \in \mathbb{R}$, then $\frac{c_1}{2} \xi^2 \le \mathcal{B}_{\Phi}(\omega_0, \xi) \le
\frac{c_2}{2} \xi^2$ for all $\omega_0, \xi \in \mathbb{R}$. -/
theorem bregmanCasimirRemainder_bounds {Φ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂) (ω₀ ξ : ℝ) :
    c₁ / 2 * ξ ^ 2 ≤ bregmanCasimirRemainder Φ ω₀ ξ ∧
      bregmanCasimirRemainder Φ ω₀ ξ ≤ c₂ / 2 * ξ ^ 2 :=
  ⟨le_bregmanCasimirRemainder_of_le_second_deriv hΦ hdΦ hc₁ ω₀ ξ,
    bregmanCasimirRemainder_le_of_second_deriv_le hΦ hdΦ hc₂ ω₀ ξ⟩

/-- Quadratic enstrophy Casimir density $\Phi_\alpha(s) = \frac{\alpha}{2} s^2$. -/
def enstrophyCasimir (α s : ℝ) : ℝ := α / 2 * s ^ 2

/-- Unfolding formula for the quadratic enstrophy Casimir density `enstrophyCasimir`. -/
@[simp, grind =] theorem enstrophyCasimir_apply (α s : ℝ) :
    enstrophyCasimir α s = α / 2 * s ^ 2 := by rfl

/-- First derivative $\Phi_\alpha'(s) = \alpha s$ of the quadratic enstrophy Casimir. -/
theorem hasDerivAt_enstrophyCasimir (α s : ℝ) :
    HasDerivAt (enstrophyCasimir α) (α * s) s := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  rw [show enstrophyCasimir α = fun t ↦ α / 2 * t ^ 2 from rfl]
  convert hp.const_mul (α / 2) using 1; ring

/-- Derivative formula $\Phi_\alpha'(s) = \alpha s$ for the quadratic enstrophy Casimir. -/
@[simp] theorem deriv_enstrophyCasimir (α s : ℝ) :
    deriv (enstrophyCasimir α) s = α * s :=
  (hasDerivAt_enstrophyCasimir α s).deriv

/-- Exact quadratic Bregman remainder $\mathcal{B}_{\Phi_\alpha}(\omega_0, \xi) =
\frac{\alpha}{2} \xi^2$ for the enstrophy Casimir $\Phi_\alpha(s) = \frac{\alpha}{2} s^2$. -/
theorem bregmanCasimirRemainder_enstrophyCasimir (α ω₀ ξ : ℝ) :
    bregmanCasimirRemainder (enstrophyCasimir α) ω₀ ξ = α / 2 * ξ ^ 2 := by
  simp only [bregmanCasimirRemainder_apply, deriv_enstrophyCasimir, enstrophyCasimir_apply]
  ring

/-- Non-quadratic cosine-perturbed enstrophy Casimir density
$\Phi_{\alpha, \beta}(s) = \frac{\alpha}{2} s^2 + \beta \cos s$. -/
def cosineEnstrophyCasimir (α β s : ℝ) : ℝ := α / 2 * s ^ 2 + β * Real.cos s

/-- Unfolding formula for the cosine-perturbed enstrophy Casimir density `cosineEnstrophyCasimir`.
-/
@[simp, grind =] theorem cosineEnstrophyCasimir_apply (α β s : ℝ) :
    cosineEnstrophyCasimir α β s = α / 2 * s ^ 2 + β * Real.cos s := by rfl

/-- First derivative $\Phi_{\alpha, \beta}'(s) = \alpha s - \beta \sin s$ of
`cosineEnstrophyCasimir`. -/
theorem hasDerivAt_cosineEnstrophyCasimir (α β s : ℝ) :
    HasDerivAt (cosineEnstrophyCasimir α β) (α * s - β * Real.sin s) s := by
  have h := (hasDerivAt_enstrophyCasimir α s).fun_add ((Real.hasDerivAt_cos s).const_mul β)
  rw [show cosineEnstrophyCasimir α β = fun t ↦ enstrophyCasimir α t + β * Real.cos t from rfl]
  convert h using 1; ring

/-- Derivative formula $\Phi_{\alpha, \beta}'(s) = \alpha s - \beta \sin s$ for
`cosineEnstrophyCasimir`. -/
@[simp] theorem deriv_cosineEnstrophyCasimir (α β s : ℝ) :
    deriv (cosineEnstrophyCasimir α β) s = α * s - β * Real.sin s :=
  (hasDerivAt_cosineEnstrophyCasimir α β s).deriv

/-- Differentiability of `cosineEnstrophyCasimir α β` on $\mathbb{R}$. -/
theorem differentiable_cosineEnstrophyCasimir (α β : ℝ) :
    Differentiable ℝ (cosineEnstrophyCasimir α β) :=
  fun s ↦ (hasDerivAt_cosineEnstrophyCasimir α β s).differentiableAt

/-- Differentiability of the first derivative of `cosineEnstrophyCasimir α β` on $\mathbb{R}$. -/
theorem differentiable_deriv_cosineEnstrophyCasimir (α β : ℝ) :
    Differentiable ℝ (deriv (cosineEnstrophyCasimir α β)) := by
  rw [funext (deriv_cosineEnstrophyCasimir α β)]
  exact fun s ↦ (((hasDerivAt_id s).const_mul α).fun_sub
    ((Real.hasDerivAt_sin s).const_mul β)).differentiableAt

/-- Second derivative $\Phi_{\alpha, \beta}''(s) = \alpha - \beta \cos s$ of
`cosineEnstrophyCasimir`. -/
theorem second_deriv_cosineEnstrophyCasimir (α β s : ℝ) :
    deriv (deriv (cosineEnstrophyCasimir α β)) s = α - β * Real.cos s := by
  rw [funext (deriv_cosineEnstrophyCasimir α β)]
  have h : HasDerivAt (fun t ↦ α * t - β * Real.sin t) (α * 1 - β * Real.cos s) s :=
    ((hasDerivAt_id' s).const_mul α).fun_sub ((Real.hasDerivAt_sin s).const_mul β)
  rw [h.deriv]; ring

/-- Uniform positive second-derivative bounds $0 < \alpha - \beta \le \Phi''(s) \le \alpha + \beta$
for `cosineEnstrophyCasimir α β` when $0 < \beta < \alpha$. -/
theorem second_deriv_cosineEnstrophyCasimir_bounds {α β : ℝ} (hβ : 0 < β) (hβα : β < α) (s : ℝ) :
    0 < α - β ∧
      α - β ≤ deriv (deriv (cosineEnstrophyCasimir α β)) s ∧
      deriv (deriv (cosineEnstrophyCasimir α β)) s ≤ α + β := by
  rw [second_deriv_cosineEnstrophyCasimir]
  have hle := mul_le_mul_of_nonneg_left (Real.cos_le_one s) hβ.le
  have hge := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos s) hβ.le
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Two-sided Bregman bounds for `cosineEnstrophyCasimir α β` when $0 < \beta < \alpha$. -/
theorem bregmanCasimirRemainder_cosineEnstrophyCasimir_bounds {α β : ℝ}
    (hβ : 0 < β) (hβα : β < α) (ω₀ ξ : ℝ) :
    (α - β) / 2 * ξ ^ 2 ≤ bregmanCasimirRemainder (cosineEnstrophyCasimir α β) ω₀ ξ ∧
      bregmanCasimirRemainder (cosineEnstrophyCasimir α β) ω₀ ξ ≤ (α + β) / 2 * ξ ^ 2 :=
  bregmanCasimirRemainder_bounds (differentiable_cosineEnstrophyCasimir α β)
    (differentiable_deriv_cosineEnstrophyCasimir α β)
    (fun s ↦ (second_deriv_cosineEnstrophyCasimir_bounds hβ hβα s).2.1)
    (fun s ↦ (second_deriv_cosineEnstrophyCasimir_bounds hβ hβα s).2.2) ω₀ ξ

/-- Genuine non-quadraticity of `cosineEnstrophyCasimir α β` whenever $\beta \neq 0$: at
$\omega_0 = 0, \xi = \pi$, its Bregman remainder equals $\frac{\alpha}{2} \pi^2 - 2 \beta \neq
\frac{\alpha}{2} \pi^2$. -/
theorem bregmanCasimirRemainder_cosineEnstrophyCasimir_ne (α : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    bregmanCasimirRemainder (cosineEnstrophyCasimir α β) 0 Real.pi ≠ α / 2 * Real.pi ^ 2 := by
  rw [bregmanCasimirRemainder_apply, deriv_cosineEnstrophyCasimir]
  simp only [cosineEnstrophyCasimir_apply, zero_add, Real.cos_pi, Real.cos_zero, Real.sin_zero,
    mul_zero, sub_zero]
  intro heq
  apply hβ
  linarith

end BregmanBounds

/-! ### Exact first-variation cancellation and Arnold's nonlinear stability theorems -/

section ArnoldStability

/-- Exact energy–Casimir first-variation cancellation: if $\psi_0 = \Phi' \circ \omega_0$ is an
Arnold equilibrium and the Green velocity–vorticity pairing identity
$\int_\Omega \langle u_0, \delta u \rangle \, d\mu = -\int_\Omega \psi_0 \, \delta\omega \, d\mu$
holds, then $\mathcal{H}_{\Phi}(u_0 + \delta u, \omega_0 + \delta\omega) -
\mathcal{H}_{\Phi}(u_0, \omega_0) = \mathcal{A}_{\Phi, \omega_0}(\delta u, \delta\omega)$. -/
theorem energyCasimirFunctional_add_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : ℝ → ℝ} {u₀ δu : Ω → F} {ψ₀ ω₀ δω : Ω → ℝ}
    (hu₀ : Integrable (fun x ↦ ‖u₀ x‖ ^ 2) μ)
    (hδu : Integrable (fun x ↦ ‖δu x‖ ^ 2) μ)
    (hinner : Integrable (fun x ↦ ⟪u₀ x, δu x⟫_ℝ) μ)
    (hΦ₀ : Integrable (fun x ↦ Φ (ω₀ x)) μ)
    (hΦ₁ : Integrable (fun x ↦ Φ (ω₀ x + δω x)) μ)
    (hdΦ : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω x) μ)
    (heq : IsArnoldEquilibrium Φ ψ₀ ω₀)
    (hgreen : ∫ x, ⟪u₀ x, δu x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω x ∂μ) :
    energyCasimirFunctional μ Φ (u₀ + δu) (ω₀ + δω) - energyCasimirFunctional μ Φ u₀ ω₀ =
      arnoldPerturbationFunctional μ Φ ω₀ δu δω := by
  rw [energyCasimirFunctional_apply, energyCasimirFunctional_apply,
    arnoldPerturbationFunctional_apply]
  have hnorm_pt : (fun x ↦ ‖(u₀ + δu) x‖ ^ 2) =
      fun x ↦ ‖u₀ x‖ ^ 2 + 2 * ⟪u₀ x, δu x⟫_ℝ + ‖δu x‖ ^ 2 :=
    funext fun x ↦ norm_add_sq_real (u₀ x) (δu x)
  have hnorm_int : ∫ x, ‖(u₀ + δu) x‖ ^ 2 ∂μ =
      ∫ x, ‖u₀ x‖ ^ 2 ∂μ + 2 * ∫ x, ⟪u₀ x, δu x⟫_ℝ ∂μ + ∫ x, ‖δu x‖ ^ 2 ∂μ := by
    have h1 : ∫ x, (‖u₀ x‖ ^ 2 + 2 * ⟪u₀ x, δu x⟫_ℝ) + ‖δu x‖ ^ 2 ∂μ =
        (∫ x, ‖u₀ x‖ ^ 2 + 2 * ⟪u₀ x, δu x⟫_ℝ ∂μ) + ∫ x, ‖δu x‖ ^ 2 ∂μ :=
      integral_add (hu₀.add (hinner.const_mul 2)) hδu
    have h2 : ∫ x, ‖u₀ x‖ ^ 2 + 2 * ⟪u₀ x, δu x⟫_ℝ ∂μ =
        ∫ x, ‖u₀ x‖ ^ 2 ∂μ + ∫ x, 2 * ⟪u₀ x, δu x⟫_ℝ ∂μ :=
      integral_add hu₀ (hinner.const_mul 2)
    rw [hnorm_pt, h1, h2, integral_const_mul]
  have hψ_eq : (fun x ↦ ψ₀ x * δω x) = fun x ↦ deriv Φ (ω₀ x) * δω x :=
    funext fun x ↦ by rw [heq x]
  have hbreg_int : ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω x) ∂μ =
      ∫ x, Φ (ω₀ x + δω x) ∂μ - ∫ x, Φ (ω₀ x) ∂μ - ∫ x, deriv Φ (ω₀ x) * δω x ∂μ := by
    have h1 : ∫ x, (Φ (ω₀ x + δω x) - Φ (ω₀ x)) - deriv Φ (ω₀ x) * δω x ∂μ =
        (∫ x, Φ (ω₀ x + δω x) - Φ (ω₀ x) ∂μ) - ∫ x, deriv Φ (ω₀ x) * δω x ∂μ :=
      integral_sub (hΦ₁.sub hΦ₀) hdΦ
    have h2 : ∫ x, Φ (ω₀ x + δω x) - Φ (ω₀ x) ∂μ =
        ∫ x, Φ (ω₀ x + δω x) ∂μ - ∫ x, Φ (ω₀ x) ∂μ :=
      integral_sub hΦ₁ hΦ₀
    change ∫ x, (Φ (ω₀ x + δω x) - Φ (ω₀ x)) - deriv Φ (ω₀ x) * δω x ∂μ = _
    rw [h1, h2]
  have hω_add : (fun x ↦ Φ ((ω₀ + δω) x)) = fun x ↦ Φ (ω₀ x + δω x) := rfl
  rw [hnorm_int, hω_add, hbreg_int, hgreen, hψ_eq]
  ring

/-- $L^2$-membership specialization of `energyCasimirFunctional_add_sub_eq` for `MemLp u₀ 2 μ` and
`MemLp δu 2 μ`. -/
theorem energyCasimirFunctional_add_sub_eq_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : ℝ → ℝ} {u₀ δu : Ω → F} {ψ₀ ω₀ δω : Ω → ℝ}
    (hu₀ : MemLp u₀ 2 μ) (hδu : MemLp δu 2 μ)
    (hΦ₀ : Integrable (fun x ↦ Φ (ω₀ x)) μ)
    (hΦ₁ : Integrable (fun x ↦ Φ (ω₀ x + δω x)) μ)
    (hdΦ : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω x) μ)
    (heq : IsArnoldEquilibrium Φ ψ₀ ω₀)
    (hgreen : ∫ x, ⟪u₀ x, δu x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω x ∂μ) :
    energyCasimirFunctional μ Φ (u₀ + δu) (ω₀ + δω) - energyCasimirFunctional μ Φ u₀ ω₀ =
      arnoldPerturbationFunctional μ Φ ω₀ δu δω :=
  energyCasimirFunctional_add_sub_eq (hu₀.integrable_norm_pow two_ne_zero)
    (hδu.integrable_norm_pow two_ne_zero) (hu₀.integrable_inner hδu)
    hΦ₀ hΦ₁ hdΦ heq hgreen

/-- Arnold's first nonlinear Lyapunov stability theorem: under $c_1 \le \Phi''(s) \le c_2$ on
$\mathbb{R}$ and $\mathcal{A}_{\Phi, \omega_0}(\delta u_t, \delta\omega_t) \le
\mathcal{A}_{\Phi, \omega_0}(\delta u_0, \delta\omega_0)$, the perturbed $L^2$ velocity and
enstrophy satisfy
$\frac{1}{2}\int \|\delta u_t\|^2 + \frac{c_1}{2}\int |\delta\omega_t|^2 \le
\frac{1}{2}\int \|\delta u_0\|^2 + \frac{c_2}{2}\int |\delta\omega_0|^2$. -/
theorem arnold_first_stability_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {c₁ c₂ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0) :
    (1 / 2 : ℝ) * ∫ x, ‖δu_t x‖ ^ 2 ∂μ + c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + c₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hlow_pt : ∀ x, c₁ / 2 * |δω_t x| ^ 2 ≤ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x) := by
    intro x
    rw [sq_abs]
    exact le_bregmanCasimirRemainder_of_le_second_deriv hΦ hdΦ hc₁ (ω₀ x) (δω_t x)
  have hupp_pt : ∀ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x) ≤ c₂ / 2 * |δω_0 x| ^ 2 := by
    intro x
    rw [sq_abs]
    exact bregmanCasimirRemainder_le_of_second_deriv_le hΦ hdΦ hc₂ (ω₀ x) (δω_0 x)
  have hlow_int : c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_t x) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hω_t.const_mul (c₁ / 2)) hB_t hlow_pt
  have hupp_int : ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x) ∂μ ≤
      c₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hB_0 (hω_0.const_mul (c₂ / 2)) hupp_pt
  rw [arnoldPerturbationFunctional_apply, arnoldPerturbationFunctional_apply] at hA
  linarith

/-- Velocity $L^2$ stability corollary of Arnold's first theorem when $0 < c_1$. -/
theorem arnold_first_stability_velocity_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {c₁ c₂ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0) :
    ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + c₂ * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hb := arnold_first_stability_bound hΦ hdΦ hc₁ hc₂ hω_t hB_t hω_0 hB_0 hA
  have hnn : 0 ≤ c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ :=
    mul_nonneg (half_pos hc₁_pos).le (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- Enstrophy $L^2$ stability corollary of Arnold's first theorem when $0 < c_1$. -/
theorem arnold_first_stability_enstrophy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {c₁ c₂ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁_pos : 0 < c₁) (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0) :
    ∫ x, |δω_t x| ^ 2 ∂μ ≤
      (1 / c₁) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + (c₂ / c₁) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hb := arnold_first_stability_bound hΦ hdΦ hc₁ hc₂ hω_t hB_t hω_0 hB_0 hA
  have hu_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x, ‖δu_t x‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle : c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + c₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_two hc₁_pos.le)
  have hlhs : 2 / c₁ * (c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ) = ∫ x, |δω_t x| ^ 2 ∂μ := by
    field_simp [hc₁_pos.ne']
  have hrhs : 2 / c₁ * ((1 / 2 : ℝ) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + c₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ) =
      (1 / c₁) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + (c₂ / c₁) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
    field_simp [hc₁_pos.ne']
  linarith

/-- Arnold's first stability theorem directly under conservation of the nonlinear energy–Casimir
functional $\mathcal{H}_{\Phi}(u_0 + \delta u_t, \omega_0 + \delta\omega_t) =
\mathcal{H}_{\Phi}(u_0 + \delta u_0, \omega_0 + \delta\omega_0)$. -/
theorem arnold_first_stability_of_energyCasimir_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : ℝ → ℝ} {c₁ c₂ : ℝ} {u₀ δu_t δu_0 : Ω → F} {ψ₀ ω₀ δω_t δω_0 : Ω → ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hc₁ : ∀ s, c₁ ≤ deriv (deriv Φ) s) (hc₂ : ∀ s, deriv (deriv Φ) s ≤ c₂)
    (hu₀ : Integrable (fun x ↦ ‖u₀ x‖ ^ 2) μ) (hΦ₀ : Integrable (fun x ↦ Φ (ω₀ x)) μ)
    (hδu_t : Integrable (fun x ↦ ‖δu_t x‖ ^ 2) μ)
    (hin_t : Integrable (fun x ↦ ⟪u₀ x, δu_t x⟫_ℝ) μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hΦ_t : Integrable (fun x ↦ Φ (ω₀ x + δω_t x)) μ)
    (hdΦ_t : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω_t x) μ)
    (hδu_0 : Integrable (fun x ↦ ‖δu_0 x‖ ^ 2) μ)
    (hin_0 : Integrable (fun x ↦ ⟪u₀ x, δu_0 x⟫_ℝ) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hΦ_0 : Integrable (fun x ↦ Φ (ω₀ x + δω_0 x)) μ)
    (hdΦ_0 : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω_0 x) μ)
    (heq : IsArnoldEquilibrium Φ ψ₀ ω₀)
    (hgreen_t : ∫ x, ⟪u₀ x, δu_t x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω_t x ∂μ)
    (hgreen_0 : ∫ x, ⟪u₀ x, δu_0 x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω_0 x ∂μ)
    (hcons : energyCasimirFunctional μ Φ (u₀ + δu_t) (ω₀ + δω_t) =
      energyCasimirFunctional μ Φ (u₀ + δu_0) (ω₀ + δω_0)) :
    (1 / 2 : ℝ) * ∫ x, ‖δu_t x‖ ^ 2 ∂μ + c₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      (1 / 2 : ℝ) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ + c₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hAt := energyCasimirFunctional_add_sub_eq hu₀ hδu_t hin_t hΦ₀ hΦ_t hdΦ_t heq hgreen_t
  have hA0 := energyCasimirFunctional_add_sub_eq hu₀ hδu_0 hin_0 hΦ₀ hΦ_0 hdΦ_0 heq hgreen_0
  exact arnold_first_stability_bound hΦ hdΦ hc₁ hc₂ hω_t ((hΦ_t.sub hΦ₀).sub hdΦ_t)
    hω_0 ((hΦ_0.sub hΦ₀).sub hdΦ_0) (by linarith)

/-- Lower coercivity bound in Arnold's second stability theorem: under $\Phi''(s) \le -C_1$ and
Poincaré bound $\int \|\delta u_t\|^2 \le \lambda_1^{-1} \int |\delta\omega_t|^2$, one has
$\frac{1}{2}(C_1 - \lambda_1^{-1}) \int |\delta\omega_t|^2 \le
-\mathcal{A}_{\Phi, \omega_0}(\delta u_t, \delta\omega_t)$. -/
theorem arnold_second_stability_lower_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {C₁ lam₁ : ℝ} {ω₀ δω_t : Ω → ℝ} {δu_t : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₁ : ∀ s, deriv (deriv Φ) s ≤ -C₁)
    (hpoinc : ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ (1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ) :
    (1 / 2 : ℝ) * (C₁ - 1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      -arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t := by
  have hpt : ∀ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_t x) ≤ -C₁ / 2 * |δω_t x| ^ 2 := by
    intro x
    rw [sq_abs]
    exact bregmanCasimirRemainder_le_of_second_deriv_le hΦ hdΦ hC₁ (ω₀ x) (δω_t x)
  have hint : ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_t x) ∂μ ≤
      -C₁ / 2 * ∫ x, |δω_t x| ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hB_t (hω_t.const_mul (-C₁ / 2)) hpt
  rw [arnoldPerturbationFunctional_apply]
  linarith

/-- Upper initial-data bound in Arnold's second stability theorem: under $-C_2 \le \Phi''(s)$, one
has $-\mathcal{A}_{\Phi, \omega_0}(\delta u_0, \delta\omega_0) \le
\frac{C_2}{2} \int |\delta\omega_0|^2$. -/
theorem arnold_second_stability_upper_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {C₂ : ℝ} {ω₀ δω_0 : Ω → ℝ} {δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₂ : ∀ s, -C₂ ≤ deriv (deriv Φ) s)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ) :
    -arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0 ≤ C₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hpt : ∀ x, -C₂ / 2 * |δω_0 x| ^ 2 ≤ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x) := by
    intro x
    rw [sq_abs]
    exact le_bregmanCasimirRemainder_of_le_second_deriv hΦ hdΦ hC₂ (ω₀ x) (δω_0 x)
  have hint : -C₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ ≤
      ∫ x, bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (hω_0.const_mul (-C₂ / 2)) hB_0 hpt
  have hu_nn : 0 ≤ (1 / 2 : ℝ) * ∫ x, ‖δu_0 x‖ ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [arnoldPerturbationFunctional_apply]
  linarith

/-- Arnold's second stability theorem (two-sided enstrophy chain): under $-C_2 \le \Phi'' \le -C_1$,
Poincaré bound $\int \|\delta u_t\|^2 \le \lambda_1^{-1} \int |\delta\omega_t|^2$, and
$\mathcal{A}_{\Phi, \omega_0}(\delta u_0, \delta\omega_0) \le
\mathcal{A}_{\Phi, \omega_0}(\delta u_t, \delta\omega_t)$, one has
$\frac{1}{2}(C_1 - \lambda_1^{-1}) \int |\delta\omega_t|^2 \le
-\mathcal{A}_{\Phi, \omega_0}(\delta u_t, \delta\omega_t) \le
\frac{C_2}{2} \int |\delta\omega_0|^2$. -/
theorem arnold_second_stability_enstrophy_chain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {C₁ C₂ lam₁ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₂ : ∀ s, -C₂ ≤ deriv (deriv Φ) s) (hC₁ : ∀ s, deriv (deriv Φ) s ≤ -C₁)
    (hpoinc : ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ (1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0 ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t) :
    (1 / 2 : ℝ) * (C₁ - 1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ ≤
        -arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t ∧
      -arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t ≤ C₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hlow := arnold_second_stability_lower_bound hΦ hdΦ hC₁ hpoinc hω_t hB_t
  have hupp := arnold_second_stability_upper_bound (δu_0 := δu_0) hΦ hdΦ hC₂ hω_0 hB_0
  exact ⟨hlow, by linarith⟩

/-- Explicit nonlinear $L^2$ enstrophy bound in Arnold's second stability theorem when
$0 < \lambda_1$ and $\lambda_1^{-1} < C_1$:
$\int |\delta\omega_t|^2 \le \frac{C_2 \lambda_1}{\lambda_1 C_1 - 1} \int |\delta\omega_0|^2$. -/
theorem arnold_second_stability_enstrophy_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {C₁ C₂ lam₁ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₂ : ∀ s, -C₂ ≤ deriv (deriv Φ) s) (hC₁ : ∀ s, deriv (deriv Φ) s ≤ -C₁)
    (hlam₁ : 0 < lam₁) (hgap : 1 / lam₁ < C₁)
    (hpoinc : ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ (1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0 ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t) :
    ∫ x, |δω_t x| ^ 2 ∂μ ≤ C₂ * lam₁ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  obtain ⟨hlow, hupp⟩ :=
    arnold_second_stability_enstrophy_chain hΦ hdΦ hC₂ hC₁ hpoinc hω_t hB_t hω_0 hB_0 hA
  have hden : 0 < lam₁ * C₁ - 1 := by
    have hm := mul_lt_mul_of_pos_left hgap hlam₁
    have h1 : lam₁ * (1 / lam₁) = 1 := by field_simp [hlam₁.ne']
    linarith
  have hcomb : (1 / 2 : ℝ) * (C₁ - 1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ ≤
      C₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ := hlow.trans hupp
  have hmul :=
    mul_le_mul_of_nonneg_left hcomb (div_nonneg (mul_nonneg zero_le_two hlam₁.le) hden.le)
  have hlhs :
      2 * lam₁ / (lam₁ * C₁ - 1) * ((1 / 2 : ℝ) * (C₁ - 1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ) =
      ∫ x, |δω_t x| ^ 2 ∂μ := by
    field_simp [hlam₁.ne', hden.ne']
  have hrhs : 2 * lam₁ / (lam₁ * C₁ - 1) * (C₂ / 2 * ∫ x, |δω_0 x| ^ 2 ∂μ) =
      C₂ * lam₁ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
    field_simp [hden.ne']
  linarith

/-- Explicit nonlinear $L^2$ velocity bound in Arnold's second stability theorem when
$0 < \lambda_1$ and $\lambda_1^{-1} < C_1$:
$\int \|\delta u_t\|^2 \le \frac{C_2}{\lambda_1 C_1 - 1} \int |\delta\omega_0|^2$. -/
theorem arnold_second_stability_velocity_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [SeminormedAddCommGroup F]
    {Φ : ℝ → ℝ} {C₁ C₂ lam₁ : ℝ} {ω₀ δω_t δω_0 : Ω → ℝ} {δu_t δu_0 : Ω → F}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₂ : ∀ s, -C₂ ≤ deriv (deriv Φ) s) (hC₁ : ∀ s, deriv (deriv Φ) s ≤ -C₁)
    (hlam₁ : 0 < lam₁) (hgap : 1 / lam₁ < C₁)
    (hpoinc : ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ (1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hB_t : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_t x)) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hB_0 : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω_0 x)) μ)
    (hA : arnoldPerturbationFunctional μ Φ ω₀ δu_0 δω_0 ≤
      arnoldPerturbationFunctional μ Φ ω₀ δu_t δω_t) :
    ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ C₂ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have henst :=
    arnold_second_stability_enstrophy_le hΦ hdΦ hC₂ hC₁ hlam₁ hgap hpoinc hω_t hB_t hω_0 hB_0 hA
  have hden_ne : lam₁ * C₁ - 1 ≠ 0 := by
    have hm := mul_lt_mul_of_pos_left hgap hlam₁
    have h1 : lam₁ * (1 / lam₁) = 1 := by field_simp [hlam₁.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left henst (one_div_nonneg.2 hlam₁.le)
  have hrhs : 1 / lam₁ * (C₂ * lam₁ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ) =
      C₂ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
    field_simp [hlam₁.ne', hden_ne]
  exact hpoinc.trans (hrhs ▸ hmul)

/-- Arnold's second stability velocity bound directly under conservation of the nonlinear
energy–Casimir functional $\mathcal{H}_{\Phi}(u_0 + \delta u_t, \omega_0 + \delta\omega_t) =
\mathcal{H}_{\Phi}(u_0 + \delta u_0, \omega_0 + \delta\omega_0)$. -/
theorem arnold_second_stability_of_energyCasimir_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : ℝ → ℝ} {C₁ C₂ lam₁ : ℝ} {u₀ δu_t δu_0 : Ω → F} {ψ₀ ω₀ δω_t δω_0 : Ω → ℝ}
    (hΦ : Differentiable ℝ Φ) (hdΦ : Differentiable ℝ (deriv Φ))
    (hC₂ : ∀ s, -C₂ ≤ deriv (deriv Φ) s) (hC₁ : ∀ s, deriv (deriv Φ) s ≤ -C₁)
    (hlam₁ : 0 < lam₁) (hgap : 1 / lam₁ < C₁)
    (hpoinc : ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ (1 / lam₁) * ∫ x, |δω_t x| ^ 2 ∂μ)
    (hu₀ : Integrable (fun x ↦ ‖u₀ x‖ ^ 2) μ) (hΦ₀ : Integrable (fun x ↦ Φ (ω₀ x)) μ)
    (hδu_t : Integrable (fun x ↦ ‖δu_t x‖ ^ 2) μ)
    (hin_t : Integrable (fun x ↦ ⟪u₀ x, δu_t x⟫_ℝ) μ)
    (hω_t : Integrable (fun x ↦ |δω_t x| ^ 2) μ)
    (hΦ_t : Integrable (fun x ↦ Φ (ω₀ x + δω_t x)) μ)
    (hdΦ_t : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω_t x) μ)
    (hδu_0 : Integrable (fun x ↦ ‖δu_0 x‖ ^ 2) μ)
    (hin_0 : Integrable (fun x ↦ ⟪u₀ x, δu_0 x⟫_ℝ) μ)
    (hω_0 : Integrable (fun x ↦ |δω_0 x| ^ 2) μ)
    (hΦ_0 : Integrable (fun x ↦ Φ (ω₀ x + δω_0 x)) μ)
    (hdΦ_0 : Integrable (fun x ↦ deriv Φ (ω₀ x) * δω_0 x) μ)
    (heq : IsArnoldEquilibrium Φ ψ₀ ω₀)
    (hgreen_t : ∫ x, ⟪u₀ x, δu_t x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω_t x ∂μ)
    (hgreen_0 : ∫ x, ⟪u₀ x, δu_0 x⟫_ℝ ∂μ = -∫ x, ψ₀ x * δω_0 x ∂μ)
    (hcons : energyCasimirFunctional μ Φ (u₀ + δu_t) (ω₀ + δω_t) =
      energyCasimirFunctional μ Φ (u₀ + δu_0) (ω₀ + δω_0)) :
    ∫ x, ‖δu_t x‖ ^ 2 ∂μ ≤ C₂ / (lam₁ * C₁ - 1) * ∫ x, |δω_0 x| ^ 2 ∂μ := by
  have hAt := energyCasimirFunctional_add_sub_eq hu₀ hδu_t hin_t hΦ₀ hΦ_t hdΦ_t heq hgreen_t
  have hA0 := energyCasimirFunctional_add_sub_eq hu₀ hδu_0 hin_0 hΦ₀ hΦ_0 hdΦ_0 heq hgreen_0
  exact arnold_second_stability_velocity_le hΦ hdΦ hC₂ hC₁ hlam₁ hgap hpoinc
    hω_t ((hΦ_t.sub hΦ₀).sub hdΦ_t) hω_0 ((hΦ_0.sub hΦ₀).sub hdΦ_0) (by linarith)

end ArnoldStability

/-! ### Non-vacuity and sinusoidal Poincaré-subcritical witnesses on `[0, π]` -/

section Witnesses

/-- Non-degenerate positive witness for `IsArnoldEquilibrium` on $\mathbb{R}$: for the enstrophy
Casimir $\Phi_1(s) = \frac{1}{2} s^2$, the sinusoidal streamfunction–vorticity pair
$\psi_0(x) = \omega_0(x) = \sin(x)$ satisfies $\psi_0 = \Phi_1' \circ \omega_0$ everywhere. -/
theorem exists_isArnoldEquilibrium :
    ∃ (Φ ψ₀ ω₀ : ℝ → ℝ), (∃ x, ω₀ x ≠ 0) ∧ IsArnoldEquilibrium Φ ψ₀ ω₀ := by
  refine ⟨enstrophyCasimir 1, Real.sin, Real.sin, ⟨Real.pi / 2, by simp⟩, fun x ↦ ?_⟩
  simp [deriv_enstrophyCasimir]

/-- Non-tautology witness for `IsArnoldEquilibrium` on $\mathbb{R}$: for $\Phi_1(s) = \frac{1}{2}
s^2$, $\psi_0(x) = 1$ and $\omega_0(x) = 0$ do not form an Arnold equilibrium. -/
theorem exists_not_isArnoldEquilibrium :
    ∃ (Φ ψ₀ ω₀ : ℝ → ℝ), ¬ IsArnoldEquilibrium Φ ψ₀ ω₀ := by
  refine ⟨enstrophyCasimir 1, fun _ ↦ 1, fun _ ↦ 0, ?_⟩
  rw [isArnoldEquilibrium_iff]
  push Not
  exact ⟨0, by simp [deriv_enstrophyCasimir]⟩

/-- Active sinusoidal witness on $[0, \pi]$ for Arnold's second stability theorem: for the concave
Casimir $\Phi(s) = -\frac{1}{2} s^2$ ($C_1 = C_2 = 1$), wavenumber-$2$ streamfunction mode
$\delta u(x) = \cos(2 x)$ and $\delta\omega(x) = 2 \sin(2 x)$ on
$\mu = \mathrm{volume}|_{[0, \pi]}$ with Poincaré constant $\lambda_1 = 4 > 1 = C_1^{-1}$, all
hypotheses of Arnold's second stability theorem hold with strictly positive enstrophy
$2 \pi > 0$ and sharp velocity bound $\int_0^\pi |\delta u|^2 = \frac{\pi}{2} \le
\frac{2 \pi}{3}$. -/
theorem exists_sinusoidal_arnold_second_stability_witness :
    ∃ (Φ ω₀ δu δω : ℝ → ℝ),
      let μ := volume.restrict (Icc (0 : ℝ) Real.pi)
      Differentiable ℝ Φ ∧ Differentiable ℝ (deriv Φ) ∧
      (∀ s, (-1 : ℝ) ≤ deriv (deriv Φ) s ∧ deriv (deriv Φ) s ≤ -1) ∧
      0 < ∫ x, |δω x| ^ 2 ∂μ ∧
      Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω x)) μ ∧
      ∫ x, ‖δu x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) * ∫ x, |δω x| ^ 2 ∂μ ∧
      ∫ x, ‖δu x‖ ^ 2 ∂μ ≤ (1 : ℝ) / (4 * 1 - 1) * ∫ x, |δω x| ^ 2 ∂μ := by
  let μ := volume.restrict (Icc (0 : ℝ) Real.pi)
  let Φ := enstrophyCasimir (-1)
  let ω₀ : ℝ → ℝ := fun x ↦ Real.sin x
  let δu : ℝ → ℝ := fun x ↦ Real.cos (2 * x)
  let δω : ℝ → ℝ := fun x ↦ 2 * Real.sin (2 * x)
  have hΦ : Differentiable ℝ Φ := fun s ↦ (hasDerivAt_enstrophyCasimir (-1) s).differentiableAt
  have hdΦ_eq : deriv Φ = fun s ↦ -1 * s := funext (deriv_enstrophyCasimir (-1))
  have hdΦ : Differentiable ℝ (deriv Φ) := by
    rw [hdΦ_eq]; exact differentiable_id.const_mul (-1)
  have hddΦ : ∀ s, deriv (deriv Φ) s = -1 := by
    intro s; rw [hdΦ_eq, ((hasDerivAt_id' s).const_mul (-1)).deriv, mul_one]
  have hu_int_eq : ∫ x, ‖δu x‖ ^ 2 ∂μ = Real.pi / 2 := by
    simp only [μ, δu, Real.norm_eq_abs, sq_abs]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_mul_left (fun y ↦ Real.cos y ^ 2)
        (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [mul_zero, smul_eq_mul, integral_cos_sq, Real.sin_two_pi, Real.sin_zero]
    ring
  have hω_int_eq : ∫ x, |δω x| ^ 2 ∂μ = 2 * Real.pi := by
    have hpt : (fun x ↦ |δω x| ^ 2) = fun x ↦ 4 * Real.sin (2 * x) ^ 2 := by
      ext x; simp only [δω, sq_abs]; ring
    rw [hpt, integral_const_mul]
    dsimp only [μ]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2)
        (by norm_num : (2 : ℝ) ≠ 0)]
    simp only [mul_zero, smul_eq_mul, integral_sin_sq, Real.sin_two_pi, Real.sin_zero]
    ring
  have hpoinc : ∫ x, ‖δu x‖ ^ 2 ∂μ ≤ (1 / 4 : ℝ) * ∫ x, |δω x| ^ 2 ∂μ := by
    rw [hu_int_eq, hω_int_eq]; linarith [Real.pi_pos]
  have hω_int : Integrable (fun x ↦ |δω x| ^ 2) μ :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul 2).abs.pow 2
      |>.integrableOn_Icc
  have hB_int : Integrable (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω x)) μ := by
    have hpt : (fun x ↦ bregmanCasimirRemainder Φ (ω₀ x) (δω x)) =
        fun x ↦ (-1 : ℝ) / 2 * |δω x| ^ 2 := by
      ext x; rw [sq_abs]; exact bregmanCasimirRemainder_enstrophyCasimir (-1) (ω₀ x) (δω x)
    rw [hpt]; exact hω_int.const_mul _
  refine ⟨Φ, ω₀, δu, δω, hΦ, hdΦ, fun s ↦ by rw [hddΦ s]; exact ⟨le_rfl, le_rfl⟩,
    by rw [hω_int_eq]; positivity, hB_int, hpoinc, ?_⟩
  exact arnold_second_stability_velocity_le hΦ hdΦ
    (fun s ↦ by rw [hddΦ s]) (fun s ↦ by rw [hddΦ s])
    (by norm_num) (by norm_num) hpoinc hω_int hB_int hω_int hB_int le_rfl

end Witnesses

end PDE

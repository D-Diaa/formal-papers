module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Langer Transformation for Second-Order Linear ODEs

This module formalizes the Langer transformation $\varphi(y) = f(y)\,\psi(g(y))$ for second-order
linear ordinary differential equations of the form $-\varepsilon \varphi'' + C(y)\varphi = 0$ and
$-\varepsilon \psi'' + B(w)\psi = 0$.

## Main Results
- `ODE.langerTransform`: definition of the Langer gauge pullback $y \mapsto f(y)\,\psi(g(y))$.
- `ODE.hasDerivAt_langerTransform_real`, `ODE.hasDerivAt_langerTransform_complex`: first
  derivative formulas along real curves and holomorphic maps.
- `ODE.hasDerivAt_deriv_langerTransform_real`, `ODE.hasDerivAt_deriv_langerTransform_complex`:
  second derivative formulas via `HasDerivAt`.
- `ODE.langer_ode_transform_real`, `ODE.langer_ode_transform_deriv_real`,
  `ODE.langer_ode_transform_complex`, `ODE.langer_ode_transform_deriv_complex`: elimination of the
  first-order $\psi'$ term under the transport equation $2 f' g' + f g'' = 0$ and metric match
  $B(g(y)) (g'(y))^2 = C(y)$.
- `ODE.two_mul_deriv_add_mul_secondDeriv_eq_zero_of_sq_mul_eq_const_real`,
  `ODE.two_mul_deriv_add_mul_secondDeriv_eq_zero_of_sq_mul_eq_const_complex`: derivation of the
  transport equation from local constancy of $f^2 g'$.
- `ODE.langer_ode_transform_positive_witness`, `ODE.langer_transport_negative_witness`: explicit
  non-degenerate positive and negative witnesses.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace ODE

section Definition

/-- The Langer transformation $\varphi(y) = f(y)\,\psi(g(y))$ pulling back a function $\psi$
along $g$ with scalar amplitude $f$. -/
def langerTransform {α : Type*} {E : Type*} {R : Type*} [Mul R]
    (f : α → R) (ψ : E → R) (g : α → E) (y : α) : R :=
  f y * ψ (g y)

/-- Defining formula for `ODE.langerTransform`. -/
theorem langerTransform_def {α : Type*} {E : Type*} {R : Type*} [Mul R]
    (f : α → R) (ψ : E → R) (g : α → E) :
    langerTransform f ψ g = fun y ↦ f y * ψ (g y) := by
  rfl

/-- Pointwise evaluation of `ODE.langerTransform`. -/
@[simp]
theorem langerTransform_apply {α : Type*} {E : Type*} {R : Type*} [Mul R]
    (f : α → R) (ψ : E → R) (g : α → E) (y : α) :
    langerTransform f ψ g y = f y * ψ (g y) := by
  rfl

end Definition

section FirstAndSecondDerivative

private theorem hasDerivAt_langerTransform_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {f g : 𝕜 → ℂ} {ψ : ℂ → ℂ} {y : 𝕜} {f' g' ψ' : ℂ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) (hψ : HasDerivAt ψ ψ' (g y)) :
    HasDerivAt (langerTransform f ψ g) (f' * ψ (g y) + f y * (ψ' * g')) y := by
  have hcomp : HasDerivAt (fun t ↦ ψ (g t)) (ψ' * g') y :=
    (hψ.scomp y hg).congr_deriv (mul_comm _ _)
  simpa [langerTransform_def] using hf.fun_mul hcomp

/-- First derivative of the Langer transformation along a real curve `g : ℝ → ℂ`. -/
theorem hasDerivAt_langerTransform_real {f g : ℝ → ℂ} {ψ : ℂ → ℂ} {y : ℝ} {f' g' ψ' : ℂ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) (hψ : HasDerivAt ψ ψ' (g y)) :
    HasDerivAt (langerTransform f ψ g) (f' * ψ (g y) + f y * (ψ' * g')) y :=
  hasDerivAt_langerTransform_aux hf hg hψ

/-- First derivative of the Langer transformation for complex-differentiable functions `ℂ → ℂ`. -/
theorem hasDerivAt_langerTransform_complex {f g ψ : ℂ → ℂ} {y f' g' ψ' : ℂ}
    (hf : HasDerivAt f f' y) (hg : HasDerivAt g g' y) (hψ : HasDerivAt ψ ψ' (g y)) :
    HasDerivAt (langerTransform f ψ g) (f' * ψ (g y) + f y * (ψ' * g')) y :=
  hasDerivAt_langerTransform_aux hf hg hψ

private theorem hasDerivAt_deriv_langerTransform_aux {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {f g : 𝕜 → ℂ} {ψ : ℂ → ℂ} {y : 𝕜} {f' f'' g' g'' ψ' ψ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt 𝕜 f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt 𝕜 g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y)) :
    HasDerivAt (deriv (langerTransform f ψ g))
      (f'' * ψ (g y) + (2 * f' * g' + f y * g'') * ψ' + f y * g' ^ 2 * ψ'') y := by
  have hψg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ ψ (g t) :=
    hg'.continuousAt.eventually hψ_nhds
  have hev : deriv (langerTransform f ψ g) =ᶠ[𝓝 y]
      fun t ↦ deriv f t * ψ (g t) + f t * (deriv ψ (g t) * deriv g t) := by
    filter_upwards [hf_nhds, hg_nhds, hψg_nhds] with t hft hgt hψt
    exact (hasDerivAt_langerTransform_aux hft.hasDerivAt hgt.hasDerivAt hψt.hasDerivAt).deriv
  have h1 : HasDerivAt (fun t ↦ deriv f t * ψ (g t))
      (f'' * ψ (g y) + f' * (ψ' * g')) y := by
    have hcomp : HasDerivAt (fun t ↦ ψ (g t)) (ψ' * g') y :=
      (hψ'.scomp y hg').congr_deriv (mul_comm _ _)
    have hmul := hf''.fun_mul hcomp
    rwa [hf'.deriv] at hmul
  have h2 : HasDerivAt (fun t ↦ f t * (deriv ψ (g t) * deriv g t))
      (f' * (ψ' * g') + f y * ((ψ'' * g') * g' + ψ' * g'')) y := by
    have hcomp2 : HasDerivAt (fun t ↦ deriv ψ (g t)) (ψ'' * g') y :=
      (hψ''.scomp y hg').congr_deriv (mul_comm _ _)
    have hinner := hcomp2.fun_mul hg''
    rw [hg'.deriv, hψ'.deriv] at hinner
    have hmul := hf'.fun_mul hinner
    rwa [hg'.deriv, hψ'.deriv] at hmul
  have hsum : HasDerivAt
      (fun t ↦ deriv f t * ψ (g t) + f t * (deriv ψ (g t) * deriv g t))
      (f'' * ψ (g y) + (2 * f' * g' + f y * g'') * ψ' + f y * g' ^ 2 * ψ'') y := by
    convert h1.fun_add h2 using 1
    ring
  exact hsum.congr_of_eventuallyEq hev

/-- Second derivative of the Langer transformation along a real curve `g : ℝ → ℂ`. -/
theorem hasDerivAt_deriv_langerTransform_real {f g : ℝ → ℂ} {ψ : ℂ → ℂ} {y : ℝ}
    {f' f'' g' g'' ψ' ψ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y)) :
    HasDerivAt (deriv (langerTransform f ψ g))
      (f'' * ψ (g y) + (2 * f' * g' + f y * g'') * ψ' + f y * g' ^ 2 * ψ'') y :=
  hasDerivAt_deriv_langerTransform_aux hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''

/-- Second derivative of the Langer transformation for complex-differentiable functions `ℂ → ℂ`. -/
theorem hasDerivAt_deriv_langerTransform_complex {f g ψ : ℂ → ℂ}
    {y f' f'' g' g'' ψ' ψ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y)) :
    HasDerivAt (deriv (langerTransform f ψ g))
      (f'' * ψ (g y) + (2 * f' * g' + f y * g'') * ψ' + f y * g' ^ 2 * ψ'') y :=
  hasDerivAt_deriv_langerTransform_aux hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''

end FirstAndSecondDerivative

section LangerODE

private theorem langer_ode_transform_core {f0 f' f'' g' g'' ψ0 ψ' ψ'' Bw Cy ε φ'' : ℂ}
    (hφ : φ'' = f'' * ψ0 + (2 * f' * g' + f0 * g'') * ψ' + f0 * g' ^ 2 * ψ'')
    (hBC : Bw * g' ^ 2 = Cy) (htransport : 2 * f' * g' + f0 * g'' = 0)
    (hode : -ε * ψ'' + Bw * ψ0 = 0) :
    -ε * φ'' + Cy * (f0 * ψ0) = -ε * f'' * ψ0 := by
  calc
    -ε * φ'' + Cy * (f0 * ψ0)
        = -ε * (f'' * ψ0 + (2 * f' * g' + f0 * g'') * ψ' + f0 * g' ^ 2 * ψ'')
            + (Bw * g' ^ 2) * (f0 * ψ0) := by rw [hφ, hBC]
    _ = -ε * f'' * ψ0 - ε * (2 * f' * g' + f0 * g'') * ψ'
          + f0 * g' ^ 2 * (-ε * ψ'' + Bw * ψ0) := by ring
    _ = -ε * f'' * ψ0 := by rw [htransport, hode]; ring

private theorem contDiffAt_two_eventually_differentiableAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {h : 𝕜 → E} {x : 𝕜}
    (hh : ContDiffAt 𝕜 2 h x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt 𝕜 h t := by
  have h1 : ContDiffAt 𝕜 1 h x := hh.of_le (by norm_num)
  exact (h1.eventually (by norm_num)).mono fun t ht ↦ ht.differentiableAt (by norm_num)

private theorem contDiffAt_two_hasDerivAt_deriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {h : 𝕜 → E} {x : 𝕜}
    (hh : ContDiffAt 𝕜 2 h x) :
    HasDerivAt (deriv h) (deriv (deriv h) x) x := by
  have h1 : ContDiffAt 𝕜 1 (deriv h) x := hh.derivWithin (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).hasDerivAt

/-- Langer ODE transformation identity along a real curve `g : ℝ → ℂ` via `HasDerivAt`. -/
theorem langer_ode_transform_real {f g : ℝ → ℂ} {ψ B : ℂ → ℂ} {C : ℝ → ℂ} {y : ℝ}
    {ε f' f'' g' g'' ψ' ψ'' φ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y))
    (hφ'' : HasDerivAt (deriv (langerTransform f ψ g)) φ'' y)
    (hBC : B (g y) * g' ^ 2 = C y)
    (htransport : 2 * f' * g' + f y * g'' = 0)
    (hode : -ε * ψ'' + B (g y) * ψ (g y) = 0) :
    -ε * φ'' + C y * langerTransform f ψ g y = -ε * f'' * ψ (g y) := by
  have hderiv :=
    hasDerivAt_deriv_langerTransform_real hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
  have hφeq := hφ''.unique hderiv
  rw [langerTransform_apply]
  exact langer_ode_transform_core hφeq hBC htransport hode

/-- Division form of `langer_ode_transform_real` when `f y ≠ 0`. -/
theorem langer_ode_transform_real_of_ne_zero {f g : ℝ → ℂ} {ψ B : ℂ → ℂ} {C : ℝ → ℂ} {y : ℝ}
    {ε f' f'' g' g'' ψ' ψ'' φ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y))
    (hφ'' : HasDerivAt (deriv (langerTransform f ψ g)) φ'' y)
    (hBC : B (g y) * g' ^ 2 = C y)
    (htransport : 2 * f' * g' + f y * g'' = 0)
    (hode : -ε * ψ'' + B (g y) * ψ (g y) = 0)
    (hfy : f y ≠ 0) :
    -ε * φ'' + C y * langerTransform f ψ g y =
      -(ε * (f'' / f y)) * langerTransform f ψ g y := by
  have h := langer_ode_transform_real hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
    hφ'' hBC htransport hode
  rw [h, langerTransform_apply]
  field_simp [hfy]

/-- Langer ODE transformation identity along a real curve `g : ℝ → ℂ` using `deriv` and
`ContDiffAt 2`. -/
theorem langer_ode_transform_deriv_real {f g : ℝ → ℂ} {ψ B : ℂ → ℂ} {C : ℝ → ℂ} {y : ℝ}
    {ε : ℂ}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (hψ : ContDiffAt ℂ 2 ψ (g y))
    (hBC : B (g y) * (deriv g y) ^ 2 = C y)
    (htransport : 2 * deriv f y * deriv g y + f y * deriv (deriv g) y = 0)
    (hode : -ε * deriv (deriv ψ) (g y) + B (g y) * ψ (g y) = 0) :
    -ε * deriv (deriv (langerTransform f ψ g)) y + C y * langerTransform f ψ g y =
      -ε * deriv (deriv f) y * ψ (g y) := by
  have hf_nhds := contDiffAt_two_eventually_differentiableAt hf
  have hg_nhds := contDiffAt_two_eventually_differentiableAt hg
  have hψ_nhds := contDiffAt_two_eventually_differentiableAt hψ
  have hf' : HasDerivAt f (deriv f y) y := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hg' : HasDerivAt g (deriv g y) y := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hψ' : HasDerivAt ψ (deriv ψ (g y)) (g y) :=
    (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hf'' := contDiffAt_two_hasDerivAt_deriv hf
  have hg'' := contDiffAt_two_hasDerivAt_deriv hg
  have hψ'' := contDiffAt_two_hasDerivAt_deriv hψ
  have hφ'' :=
    hasDerivAt_deriv_langerTransform_real hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
  rw [hφ''.deriv]
  exact langer_ode_transform_real hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
    hφ'' hBC htransport hode

/-- Langer ODE transformation identity for complex-differentiable functions `ℂ → ℂ` via
`HasDerivAt`. -/
theorem langer_ode_transform_complex {f g ψ B C : ℂ → ℂ} {y : ℂ}
    {ε f' f'' g' g'' ψ' ψ'' φ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y))
    (hφ'' : HasDerivAt (deriv (langerTransform f ψ g)) φ'' y)
    (hBC : B (g y) * g' ^ 2 = C y)
    (htransport : 2 * f' * g' + f y * g'' = 0)
    (hode : -ε * ψ'' + B (g y) * ψ (g y) = 0) :
    -ε * φ'' + C y * langerTransform f ψ g y = -ε * f'' * ψ (g y) := by
  have hderiv :=
    hasDerivAt_deriv_langerTransform_complex hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
  have hφeq := hφ''.unique hderiv
  rw [langerTransform_apply]
  exact langer_ode_transform_core hφeq hBC htransport hode

/-- Division form of `langer_ode_transform_complex` when `f y ≠ 0`. -/
theorem langer_ode_transform_complex_of_ne_zero {f g ψ B C : ℂ → ℂ} {y : ℂ}
    {ε f' f'' g' g'' ψ' ψ'' φ'' : ℂ}
    (hf_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ f t)
    (hg_nhds : ∀ᶠ t in 𝓝 y, DifferentiableAt ℂ g t)
    (hψ_nhds : ∀ᶠ w in 𝓝 (g y), DifferentiableAt ℂ ψ w)
    (hf' : HasDerivAt f f' y) (hf'' : HasDerivAt (deriv f) f'' y)
    (hg' : HasDerivAt g g' y) (hg'' : HasDerivAt (deriv g) g'' y)
    (hψ' : HasDerivAt ψ ψ' (g y)) (hψ'' : HasDerivAt (deriv ψ) ψ'' (g y))
    (hφ'' : HasDerivAt (deriv (langerTransform f ψ g)) φ'' y)
    (hBC : B (g y) * g' ^ 2 = C y)
    (htransport : 2 * f' * g' + f y * g'' = 0)
    (hode : -ε * ψ'' + B (g y) * ψ (g y) = 0)
    (hfy : f y ≠ 0) :
    -ε * φ'' + C y * langerTransform f ψ g y =
      -(ε * (f'' / f y)) * langerTransform f ψ g y := by
  have h := langer_ode_transform_complex hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
    hφ'' hBC htransport hode
  rw [h, langerTransform_apply]
  field_simp [hfy]

/-- Langer ODE transformation identity for complex-differentiable functions `ℂ → ℂ` using
`deriv` and `ContDiffAt 2`. -/
theorem langer_ode_transform_deriv_complex {f g ψ B C : ℂ → ℂ} {y ε : ℂ}
    (hf : ContDiffAt ℂ 2 f y) (hg : ContDiffAt ℂ 2 g y) (hψ : ContDiffAt ℂ 2 ψ (g y))
    (hBC : B (g y) * (deriv g y) ^ 2 = C y)
    (htransport : 2 * deriv f y * deriv g y + f y * deriv (deriv g) y = 0)
    (hode : -ε * deriv (deriv ψ) (g y) + B (g y) * ψ (g y) = 0) :
    -ε * deriv (deriv (langerTransform f ψ g)) y + C y * langerTransform f ψ g y =
      -ε * deriv (deriv f) y * ψ (g y) := by
  have hf_nhds := contDiffAt_two_eventually_differentiableAt hf
  have hg_nhds := contDiffAt_two_eventually_differentiableAt hg
  have hψ_nhds := contDiffAt_two_eventually_differentiableAt hψ
  have hf' : HasDerivAt f (deriv f y) y := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hg' : HasDerivAt g (deriv g y) y := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hψ' : HasDerivAt ψ (deriv ψ (g y)) (g y) :=
    (hψ.differentiableAt (by norm_num)).hasDerivAt
  have hf'' := contDiffAt_two_hasDerivAt_deriv hf
  have hg'' := contDiffAt_two_hasDerivAt_deriv hg
  have hψ'' := contDiffAt_two_hasDerivAt_deriv hψ
  have hφ'' :=
    hasDerivAt_deriv_langerTransform_complex hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
  rw [hφ''.deriv]
  exact langer_ode_transform_complex hf_nhds hg_nhds hψ_nhds hf' hf'' hg' hg'' hψ' hψ''
    hφ'' hBC htransport hode

end LangerODE

section TransportEquation

private theorem two_mul_deriv_add_mul_secondDeriv_eq_zero_aux {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] {f g : 𝕜 → ℂ} {y : 𝕜} {c₀ : ℂ}
    (hconst : ∀ᶠ t in 𝓝 y, f t ^ 2 * deriv g t = c₀)
    (hfy : f y ≠ 0)
    (hf : DifferentiableAt 𝕜 f y) (hdg : DifferentiableAt 𝕜 (deriv g) y) :
    2 * deriv f y * deriv g y + f y * deriv (deriv g) y = 0 := by
  have hsq : HasDerivAt (fun t ↦ f t ^ 2) (2 * f y ^ (2 - 1) * deriv f y) y :=
    hf.hasDerivAt.fun_pow 2
  have hprod : HasDerivAt (fun t ↦ f t ^ 2 * deriv g t)
      (2 * f y * deriv f y * deriv g y + f y ^ 2 * deriv (deriv g) y) y := by
    simpa [pow_one] using hsq.fun_mul hdg.hasDerivAt
  have hzero : HasDerivAt (fun _ : 𝕜 ↦ c₀) 0 y := hasDerivAt_const y c₀
  have hprod_eq : HasDerivAt (fun _ : 𝕜 ↦ c₀)
      (2 * f y * deriv f y * deriv g y + f y ^ 2 * deriv (deriv g) y) y :=
    hprod.congr_of_eventuallyEq (hconst.mono fun t ht ↦ ht.symm)
  have heq : 2 * f y * deriv f y * deriv g y + f y ^ 2 * deriv (deriv g) y = 0 :=
    hprod_eq.unique hzero
  have hfactor : f y * (2 * deriv f y * deriv g y + f y * deriv (deriv g) y) = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hfactor).resolve_left hfy

/-- Transport equation $2 f'(y) g'(y) + f(y) g''(y) = 0$ along a real curve `g : ℝ → ℂ`
from local constancy of `f(t)^2 * g'(t)` near `y` with `f(y) ≠ 0`. -/
theorem two_mul_deriv_add_mul_secondDeriv_eq_zero_of_sq_mul_eq_const_real
    {f g : ℝ → ℂ} {y : ℝ} {c₀ : ℂ}
    (hconst : ∀ᶠ t in 𝓝 y, f t ^ 2 * deriv g t = c₀)
    (hfy : f y ≠ 0)
    (hf : DifferentiableAt ℝ f y) (hdg : DifferentiableAt ℝ (deriv g) y) :
    2 * deriv f y * deriv g y + f y * deriv (deriv g) y = 0 :=
  two_mul_deriv_add_mul_secondDeriv_eq_zero_aux hconst hfy hf hdg

/-- Transport equation $2 f'(y) g'(y) + f(y) g''(y) = 0$ for complex-differentiable functions
`f, g : ℂ → ℂ` from local constancy of `f(t)^2 * g'(t)` near `y` with `f(y) ≠ 0`. -/
theorem two_mul_deriv_add_mul_secondDeriv_eq_zero_of_sq_mul_eq_const_complex
    {f g : ℂ → ℂ} {y c₀ : ℂ}
    (hconst : ∀ᶠ t in 𝓝 y, f t ^ 2 * deriv g t = c₀)
    (hfy : f y ≠ 0)
    (hf : DifferentiableAt ℂ f y) (hdg : DifferentiableAt ℂ (deriv g) y) :
    2 * deriv f y * deriv g y + f y * deriv (deriv g) y = 0 :=
  two_mul_deriv_add_mul_secondDeriv_eq_zero_aux hconst hfy hf hdg

end TransportEquation

section Witnesses

/-- Non-degenerate positive witness for the Langer ODE transformation at `y = 0`:
`g(y) = exp(y)`, `f(y) = exp(-y / 2)`, `B(w) = 1`, `C(y) = exp(2 * y)`, `ε = 1`, `ψ(w) = exp(w)`
satisfy the metric match, transport equation, and target ODE at `y = 0`, producing the
transformed identity `-ε φ''(0) + C(0) φ(0) = -ε f''(0) ψ(g(0))`. -/
theorem langer_ode_transform_positive_witness :
    let f : ℝ → ℂ := fun y ↦ Complex.exp (-(y : ℂ) / 2)
    let g : ℝ → ℂ := fun y ↦ Complex.exp (y : ℂ)
    let ψ : ℂ → ℂ := Complex.exp
    let B : ℂ → ℂ := fun _ ↦ 1
    let C : ℝ → ℂ := fun y ↦ Complex.exp (2 * (y : ℂ))
    let ε : ℂ := 1
    B (g 0) * (deriv g 0) ^ 2 = C 0 ∧
      2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 = 0 ∧
      -ε * deriv (deriv ψ) (g 0) + B (g 0) * ψ (g 0) = 0 ∧
      -ε * deriv (deriv (langerTransform f ψ g)) 0 + C 0 * langerTransform f ψ g 0 =
        -ε * deriv (deriv f) 0 * ψ (g 0) := by
  intro f g ψ B C ε
  have hofReal : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (Complex.exp (t : ℂ)) t := fun t ↦
    ((Complex.hasDerivAt_exp (t : ℂ)).scomp t (hofReal t)).congr_deriv (one_smul _ _)
  have hg_deriv : deriv g = g := funext fun t ↦ (hg_hasDeriv t).deriv
  have hlin_hasDeriv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ -(u : ℂ) / 2) (-1 / 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u : ℂ)) (-1) t := (hofReal t).neg
    simpa [neg_div] using h1.div_const 2
  have hf_hasDeriv : ∀ t : ℝ, HasDerivAt f (f t * (-1 / 2)) t := fun t ↦
    ((Complex.hasDerivAt_exp (-(t : ℂ) / 2)).scomp t (hlin_hasDeriv t)).congr_deriv (mul_comm _ _)
  have hf_deriv : deriv f = fun t ↦ f t * (-1 / 2) := funext fun t ↦ (hf_hasDeriv t).deriv
  have hf2_hasDeriv : HasDerivAt (deriv f) (f 0 * (-1 / 2) * (-1 / 2)) 0 := by
    rw [hf_deriv]
    exact (hf_hasDeriv 0).mul_const (-1 / 2)
  have hg_deriv0 : deriv g 0 = 1 := by simp [hg_deriv, g]
  have hg_deriv2_0 : deriv (deriv g) 0 = 1 := by
    rw [hg_deriv]
    exact hg_deriv0
  have hf_0 : f 0 = 1 := by simp [f]
  have hf_deriv0 : deriv f 0 = -1 / 2 := by simp [hf_deriv, hf_0]
  have hψ_deriv : deriv ψ = ψ := funext fun w ↦ (Complex.hasDerivAt_exp w).deriv
  have hψ_deriv2_g0 : deriv (deriv ψ) (g 0) = ψ (g 0) := by
    rw [hψ_deriv, hψ_deriv]
  have hBC : B (g 0) * (deriv g 0) ^ 2 = C 0 := by
    simp [B, C, hg_deriv0]
  have htransport : 2 * deriv f 0 * deriv g 0 + f 0 * deriv (deriv g) 0 = 0 := by
    rw [hf_deriv0, hg_deriv0, hf_0, hg_deriv2_0]
    ring
  have hode : -ε * deriv (deriv ψ) (g 0) + B (g 0) * ψ (g 0) = 0 := by
    rw [hψ_deriv2_g0]
    simp [B, ε]
  have hf_cont : ContDiffAt ℝ 2 f 0 := by
    have hlin : ContDiff ℝ 2 (fun u : ℝ ↦ -(u : ℂ) / 2) :=
      Complex.ofRealCLM.contDiff.neg.div_const 2
    exact (Complex.contDiff_exp.comp hlin).contDiffAt
  have hg_cont : ContDiffAt ℝ 2 g 0 := by
    have hid : ContDiff ℝ 2 (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
    exact (Complex.contDiff_exp.comp hid).contDiffAt
  have hψ_cont : ContDiffAt ℂ 2 ψ (g 0) := Complex.contDiff_exp.contDiffAt
  refine ⟨hBC, htransport, hode, ?_⟩
  exact langer_ode_transform_deriv_real hf_cont hg_cont hψ_cont hBC htransport hode

/-- Negative witness showing the transport condition `2 * f' * g' + f * g'' = 0` is non-vacuous:
for `f(y) = 1` and `g(y) = (y : ℂ) ^ 2` at `y = 1`, `2 * f'(1) * g'(1) + f(1) * g''(1) = 2 ≠ 0`. -/
theorem langer_transport_negative_witness :
    let f : ℝ → ℂ := fun _ ↦ 1
    let g : ℝ → ℂ := fun y ↦ (y : ℂ) ^ 2
    2 * deriv f 1 * deriv g 1 + f 1 * deriv (deriv g) 1 ≠ 0 := by
  intro f g
  have hofReal : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (2 * (t : ℂ)) t := fun t ↦ by
    simpa [g] using (hofReal t).fun_pow 2
  have hg_deriv : deriv g = fun t : ℝ ↦ 2 * (t : ℂ) := funext fun t ↦ (hg_hasDeriv t).deriv
  have hg2_hasDeriv : HasDerivAt (deriv g) 2 1 := by
    rw [hg_deriv]
    simpa using (hofReal 1).const_mul 2
  have hf_deriv : deriv f 1 = 0 := deriv_const 1 (1 : ℂ)
  rw [hf_deriv, (hg_hasDeriv 1).deriv, hg2_hasDeriv.deriv]
  norm_num [f]

end Witnesses

end ODE

end

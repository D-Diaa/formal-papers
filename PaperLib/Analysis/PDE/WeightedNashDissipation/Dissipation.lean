module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Elliptic–Advective Operator and Relative-Entropy Supersolution Dissipation

This module develops the one-dimensional weighted differential operator
$\mathcal{D}_\rho h = \rho^{-2}\partial_x(\rho^2 \partial_x h) - v\partial_x h$,
the general pointwise relative-entropy identity for $h(t, x) = H(q(t, x)/\rho(t, x))$ when $q$
solves $\partial_t q + \partial_x(v q) = \partial_{xx} q$, and the integral dissipation
inequality for $\int (q/\rho)^2 \rho\,dx$ when $\rho > 0$ is a parabolic supersolution.

## Main declarations

* `TauCeti.PDE.rhoWeightedDiffOp`, `TauCeti.PDE.rhoWeightedDiffOp_def`,
  `TauCeti.PDE.rhoWeightedDiffOp_apply`: the weighted operator $\mathcal{D}_\rho$.
* `TauCeti.PDE.deriv_comp_div_sub_rhoWeightedDiffOp`: pointwise identity for $H(q/\rho)$.
* `TauCeti.PDE.deriv_div_sub_rhoWeightedDiffOp`,
  `TauCeti.PDE.deriv_sq_div_sub_rhoWeightedDiffOp`: specializations to $H = \mathrm{id}$ and
  $H(y) = y^2$.
* `TauCeti.PDE.hasDerivAt_integral_sq_div_mul`, `TauCeti.PDE.integral_sq_div_mul_le`: integral
  supersolution dissipation inequality.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Weighted operator and relative-entropy supersolution dissipation -/

section WeightedDissipation

/-- The weighted elliptic-advective differential operator
$$\mathcal{D}_\rho q(t, x) = \rho(t, x)^{-2} \partial_x(\rho(t, x)^2 \partial_x q(t, x))
  - v(t, x) \partial_x q(t, x).$$ -/
def rhoWeightedDiffOp (ρ v q : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (ρ t x)⁻¹ ^ 2 * deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y) x - v t x * deriv (q t) x

/-- Definitional expansion of `TauCeti.PDE.rhoWeightedDiffOp`. -/
theorem rhoWeightedDiffOp_def (ρ v q : ℝ → ℝ → ℝ) :
    rhoWeightedDiffOp ρ v q = fun t x ↦
      (ρ t x)⁻¹ ^ 2 * deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y) x - v t x * deriv (q t) x :=
  rfl

/-- Pointwise evaluation of `TauCeti.PDE.rhoWeightedDiffOp`. -/
@[simp, grind =]
theorem rhoWeightedDiffOp_apply (ρ v q : ℝ → ℝ → ℝ) (t x : ℝ) :
    rhoWeightedDiffOp ρ v q t x =
      (ρ t x)⁻¹ ^ 2 * deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y) x - v t x * deriv (q t) x :=
  rfl

/-- `TauCeti.PDE.rhoWeightedDiffOp ρ v` annihilates spatially constant functions. -/
theorem rhoWeightedDiffOp_const_space (ρ v : ℝ → ℝ → ℝ) (c : ℝ → ℝ) (t x : ℝ) :
    rhoWeightedDiffOp ρ v (fun s _ ↦ c s) t x = 0 := by
  simp [rhoWeightedDiffOp_apply]

/-- Additivity of `TauCeti.PDE.rhoWeightedDiffOp` in the acted-upon function `q`. -/
theorem rhoWeightedDiffOp_add (ρ v q₁ q₂ : ℝ → ℝ → ℝ) (t x : ℝ)
    (hq₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q₁ t) y)
    (hq₂ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q₂ t) y)
    (hdq₁ : DifferentiableAt ℝ (fun y ↦ (ρ t y) ^ 2 * deriv (q₁ t) y) x)
    (hdq₂ : DifferentiableAt ℝ (fun y ↦ (ρ t y) ^ 2 * deriv (q₂ t) y) x) :
    rhoWeightedDiffOp ρ v (fun s y ↦ q₁ s y + q₂ s y) t x =
      rhoWeightedDiffOp ρ v q₁ t x + rhoWeightedDiffOp ρ v q₂ t x := by
  have hderiv_add :
      deriv (fun y ↦ (ρ t y) ^ 2 * deriv (fun z ↦ q₁ t z + q₂ t z) y) x =
        deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q₁ t) y + (ρ t y) ^ 2 * deriv (q₂ t) y) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hq₁, hq₂] with y hy₁ hy₂
    have ha : deriv (fun z ↦ q₁ t z + q₂ t z) y = deriv (q₁ t) y + deriv (q₂ t) y :=
      deriv_add hy₁ hy₂
    rw [ha, mul_add]
  have hq_add : deriv (fun y ↦ q₁ t y + q₂ t y) x = deriv (q₁ t) x + deriv (q₂ t) x :=
    deriv_add hq₁.self_of_nhds hq₂.self_of_nhds
  have hhd_add :
      deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q₁ t) y + (ρ t y) ^ 2 * deriv (q₂ t) y) x =
        deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q₁ t) y) x +
          deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q₂ t) y) x :=
    deriv_add hdq₁ hdq₂
  rw [rhoWeightedDiffOp_apply, rhoWeightedDiffOp_apply, rhoWeightedDiffOp_apply, hderiv_add,
    hhd_add, hq_add]
  ring

/-- Scalar homogeneity of `TauCeti.PDE.rhoWeightedDiffOp` in the acted-upon function `q`. -/
theorem rhoWeightedDiffOp_const_mul (ρ v q : ℝ → ℝ → ℝ) (c t x : ℝ)
    (hq : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hdq : DifferentiableAt ℝ (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y) x) :
    rhoWeightedDiffOp ρ v (fun s y ↦ c * q s y) t x = c * rhoWeightedDiffOp ρ v q t x := by
  have hderiv_mul :
      deriv (fun y ↦ (ρ t y) ^ 2 * deriv (fun z ↦ c * q t z) y) x =
        deriv (fun y ↦ c * ((ρ t y) ^ 2 * deriv (q t) y)) x := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hq] with y hy
    have hm : deriv (fun z ↦ c * q t z) y = c * deriv (q t) y := deriv_const_mul c hy
    rw [hm]
    ring
  have hq_mul : deriv (fun y ↦ c * q t y) x = c * deriv (q t) x :=
    deriv_const_mul c hq.self_of_nhds
  have hhd_mul :
      deriv (fun y ↦ c * ((ρ t y) ^ 2 * deriv (q t) y)) x =
        c * deriv (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y) x :=
    deriv_const_mul c hdq
  rw [rhoWeightedDiffOp_apply, rhoWeightedDiffOp_apply, hderiv_mul, hhd_mul, hq_mul]
  ring

/-- Pointwise spatial product expansion of `TauCeti.PDE.rhoWeightedDiffOp` when $\rho \ne 0$:
$$\mathcal{D}_\rho q(t, x) = \partial_{xx} q(t, x) + 2 \frac{\partial_x \rho(t, x)}{\rho(t, x)}
  \partial_x q(t, x) - v(t, x) \partial_x q(t, x).$$ -/
theorem rhoWeightedDiffOp_eq_deriv_deriv_add (ρ v q : ℝ → ℝ → ℝ) (t x : ℝ)
    (hρ_ne : ρ t x ≠ 0) (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hq_xx : DifferentiableAt ℝ (deriv (q t)) x) :
    rhoWeightedDiffOp ρ v q t x =
      deriv (deriv (q t)) x + 2 * (deriv (ρ t) x / ρ t x) * deriv (q t) x -
        v t x * deriv (q t) x := by
  have hρ2 : HasDerivAt (fun y ↦ (ρ t y) ^ 2) (2 * ρ t x * deriv (ρ t) x) x := by
    have hsq : (fun y ↦ (ρ t y) ^ 2) = fun y ↦ ρ t y * ρ t y := funext fun y ↦ sq (ρ t y)
    rw [hsq]
    exact (hρ_x.hasDerivAt.mul hρ_x.hasDerivAt).congr_deriv (by ring)
  have hprod : HasDerivAt (fun y ↦ (ρ t y) ^ 2 * deriv (q t) y)
      ((2 * ρ t x * deriv (ρ t) x) * deriv (q t) x + (ρ t x) ^ 2 * deriv (deriv (q t)) x) x :=
    hρ2.mul hq_xx.hasDerivAt
  rw [rhoWeightedDiffOp_apply, hprod.deriv]
  field_simp [hρ_ne]
  ring

/-- **Pointwise relative-entropy identity** for $h(t, x) = H(\varphi(t, x))$ with
$\varphi = q / \rho$: if $q$ solves $\partial_t q + \partial_x(v q) = \partial_{xx} q$ at $(t, x)$
and $\rho(t, x) \ne 0$, then
$$\partial_t h(t, x) - \mathcal{D}_\rho h(t, x)
  = -H''(\varphi(t, x)) (\partial_x \varphi(t, x))^2
    - H'(\varphi(t, x)) \frac{q(t, x)}{\rho(t, x)^2}
      \bigl(\partial_t \rho - \partial_{xx} \rho + \partial_x(v \rho)\bigr)(t, x).$$ -/
theorem deriv_comp_div_sub_rhoWeightedDiffOp {H : ℝ → ℝ} {ρ v q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hH₁ : ∀ᶠ z in 𝓝 (q t x / ρ t x), DifferentiableAt ℝ H z)
    (hH₂ : DifferentiableAt ℝ (deriv H) (q t x / ρ t x))
    (hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0)
    (hρ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hρ_xx : DifferentiableAt ℝ (deriv (ρ t)) x)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_xx : DifferentiableAt ℝ (deriv (q t)) x)
    (hq_t : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hv_x : DifferentiableAt ℝ (v t) x)
    (hpde : deriv (fun s ↦ q s x) t + deriv (fun y ↦ v t y * q t y) x =
      deriv (deriv (q t)) x) :
    deriv (fun s ↦ H (q s x / ρ s x)) t -
        rhoWeightedDiffOp ρ v (fun s y ↦ H (q s y / ρ s y)) t x =
      -(deriv (deriv H) (q t x / ρ t x) * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2) -
        deriv H (q t x / ρ t x) * (q t x / (ρ t x) ^ 2) *
          (deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) := by
  set φ : ℝ → ℝ → ℝ := fun s y ↦ q s y / ρ s y
  have hρ_ne₀ : ρ t x ≠ 0 := hρ_ne.self_of_nhds
  have hρ_x₀ : DifferentiableAt ℝ (ρ t) x := hρ_x.self_of_nhds
  have hq_x₀ : DifferentiableAt ℝ (q t) x := hq_x.self_of_nhds
  have hφ_t : HasDerivAt (fun s ↦ φ s x)
      ((deriv (fun s ↦ q s x) t * ρ t x - q t x * deriv (fun s ↦ ρ s x) t) / (ρ t x) ^ 2) t :=
    hq_t.hasDerivAt.div hρ_t.hasDerivAt hρ_ne₀
  have hφ_x_at : ∀ y, ρ t y ≠ 0 → DifferentiableAt ℝ (ρ t) y → DifferentiableAt ℝ (q t) y →
      HasDerivAt (φ t)
        ((deriv (q t) y * ρ t y - q t y * deriv (ρ t) y) / (ρ t y) ^ 2) y :=
    fun y hy_ne hy_ρ hy_q ↦ hy_q.hasDerivAt.div hy_ρ.hasDerivAt hy_ne
  have hφ_x₀ := hφ_x_at x hρ_ne₀ hρ_x₀ hq_x₀
  have hcont_φ : ContinuousAt (φ t) x := hφ_x₀.continuousAt
  have hH₁_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ H (φ t y) := hcont_φ.eventually hH₁
  have hh_t : HasDerivAt (fun s ↦ H (φ s x))
      (deriv H (φ t x) *
        ((deriv (fun s ↦ q s x) t * ρ t x - q t x * deriv (fun s ↦ ρ s x) t) / (ρ t x) ^ 2)) t :=
    hH₁.self_of_nhds.hasDerivAt.comp t hφ_t
  have hh_x_near : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun z ↦ H (φ t z)) (deriv H (φ t y) * deriv (φ t) y) y := by
    filter_upwards [hH₁_near, hρ_ne, hρ_x, hq_x] with y hy_H hy_ne hy_ρ hy_q
    have hy_φ := hφ_x_at y hy_ne hy_ρ hy_q
    have hc : HasDerivAt (fun z ↦ H (φ t z))
        (deriv H (φ t y) * ((deriv (q t) y * ρ t y - q t y * deriv (ρ t) y) / (ρ t y) ^ 2)) y :=
      hy_H.hasDerivAt.comp y hy_φ
    rwa [hy_φ.deriv]
  have hh_x₀ : HasDerivAt (fun z ↦ H (φ t z)) (deriv H (φ t x) * deriv (φ t) x) x :=
    hh_x_near.self_of_nhds
  have hderiv_φ_near : deriv (φ t) =ᶠ[𝓝 x]
      fun y ↦ (deriv (q t) y * ρ t y - q t y * deriv (ρ t) y) / (ρ t y) ^ 2 := by
    filter_upwards [hρ_ne, hρ_x, hq_x] with y hy_ne hy_ρ hy_q
    exact (hφ_x_at y hy_ne hy_ρ hy_q).deriv
  have hnum_diff : HasDerivAt (fun y ↦ deriv (q t) y * ρ t y - q t y * deriv (ρ t) y)
      ((deriv (deriv (q t)) x * ρ t x + deriv (q t) x * deriv (ρ t) x) -
        (deriv (q t) x * deriv (ρ t) x + q t x * deriv (deriv (ρ t)) x)) x :=
    (hq_xx.hasDerivAt.mul hρ_x₀.hasDerivAt).sub (hq_x₀.hasDerivAt.mul hρ_xx.hasDerivAt)
  have hden_diff : HasDerivAt (fun y ↦ (ρ t y) ^ 2) (2 * ρ t x * deriv (ρ t) x) x := by
    have hsq : (fun y ↦ (ρ t y) ^ 2) = fun y ↦ ρ t y * ρ t y := funext fun y ↦ sq (ρ t y)
    rw [hsq]
    exact (hρ_x₀.hasDerivAt.mul hρ_x₀.hasDerivAt).congr_deriv (by ring)
  have hφ_xx : HasDerivAt (deriv (φ t))
      (((deriv (deriv (q t)) x * ρ t x - q t x * deriv (deriv (ρ t)) x) * (ρ t x) ^ 2 -
        (deriv (q t) x * ρ t x - q t x * deriv (ρ t) x) * (2 * ρ t x * deriv (ρ t) x)) /
        ((ρ t x) ^ 2) ^ 2) x := by
    have hdiv := hnum_diff.div hden_diff (pow_ne_zero 2 hρ_ne₀)
    refine (hdiv.congr_of_eventuallyEq hderiv_φ_near).congr_deriv ?_
    ring
  have hh_deriv_near : deriv (fun z ↦ H (φ t z)) =ᶠ[𝓝 x]
      fun y ↦ deriv H (φ t y) * deriv (φ t) y :=
    hh_x_near.mono fun _ hy ↦ hy.deriv
  have hH_deriv_comp : HasDerivAt (fun y ↦ deriv H (φ t y))
      (deriv (deriv H) (φ t x) * deriv (φ t) x) x := by
    have hc := HasDerivAt.comp x hH₂.hasDerivAt hφ_x₀
    rwa [hφ_x₀.deriv]
  have hh_xx : HasDerivAt (deriv (fun z ↦ H (φ t z)))
      (deriv (deriv H) (φ t x) * deriv (φ t) x * deriv (φ t) x +
        deriv H (φ t x) *
          (((deriv (deriv (q t)) x * ρ t x - q t x * deriv (deriv (ρ t)) x) * (ρ t x) ^ 2 -
            (deriv (q t) x * ρ t x - q t x * deriv (ρ t) x) * (2 * ρ t x * deriv (ρ t) x)) /
            ((ρ t x) ^ 2) ^ 2)) x :=
    (hH_deriv_comp.mul hφ_xx).congr_of_eventuallyEq hh_deriv_near
  have hvq : deriv (fun y ↦ v t y * q t y) x =
      deriv (v t) x * q t x + v t x * deriv (q t) x :=
    (hv_x.hasDerivAt.mul hq_x₀.hasDerivAt).deriv
  have hvρ : deriv (fun y ↦ v t y * ρ t y) x =
      deriv (v t) x * ρ t x + v t x * deriv (ρ t) x :=
    (hv_x.hasDerivAt.mul hρ_x₀.hasDerivAt).deriv
  have hD : rhoWeightedDiffOp ρ v (fun s y ↦ H (φ s y)) t x =
      deriv (deriv (fun z ↦ H (φ t z))) x +
        2 * (deriv (ρ t) x / ρ t x) * deriv (fun z ↦ H (φ t z)) x -
        v t x * deriv (fun z ↦ H (φ t z)) x :=
    rhoWeightedDiffOp_eq_deriv_deriv_add ρ v (fun s y ↦ H (φ s y)) t x
      hρ_ne₀ hρ_x₀ hh_xx.differentiableAt
  rw [hh_t.deriv, hD, hh_xx.deriv, hh_x₀.deriv, hφ_x₀.deriv, hvρ]
  have hqt : deriv (fun s ↦ q s x) t =
      deriv (deriv (q t)) x - (deriv (v t) x * q t x + v t x * deriv (q t) x) := by
    linarith [hpde, hvq]
  rw [hqt]
  field_simp [hρ_ne₀]
  ring

/-- Specialization of `TauCeti.PDE.deriv_comp_div_sub_rhoWeightedDiffOp` to $H = \mathrm{id}$:
$$\partial_t \varphi - \mathcal{D}_\rho \varphi
  = -\varphi \frac{\partial_t \rho - \partial_{xx} \rho + \partial_x(v \rho)}{\rho}.$$ -/
theorem deriv_div_sub_rhoWeightedDiffOp {ρ v q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0)
    (hρ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hρ_xx : DifferentiableAt ℝ (deriv (ρ t)) x)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_xx : DifferentiableAt ℝ (deriv (q t)) x)
    (hq_t : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hv_x : DifferentiableAt ℝ (v t) x)
    (hpde : deriv (fun s ↦ q s x) t + deriv (fun y ↦ v t y * q t y) x =
      deriv (deriv (q t)) x) :
    deriv (fun s ↦ q s x / ρ s x) t -
        rhoWeightedDiffOp ρ v (fun s y ↦ q s y / ρ s y) t x =
      -((q t x / ρ t x) *
        ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
          deriv (fun y ↦ v t y * ρ t y) x) / ρ t x)) := by
  have h := deriv_comp_div_sub_rhoWeightedDiffOp (H := id)
    (Eventually.of_forall fun _ ↦ differentiableAt_id)
    (by
      have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
      rw [hd]
      exact differentiableAt_const 1)
    hρ_ne hρ_x hρ_xx hρ_t hq_x hq_xx hq_t hv_x hpde
  have h1 : deriv (id : ℝ → ℝ) (q t x / ρ t x) = 1 := congrFun deriv_id'' _
  have h2 : deriv (deriv (id : ℝ → ℝ)) (q t x / ρ t x) = 0 := by
    have hd : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := deriv_id''
    rw [hd, deriv_const]
  rw [h1, h2] at h
  have hρ_ne₀ : ρ t x ≠ 0 := hρ_ne.self_of_nhds
  calc deriv (fun s ↦ q s x / ρ s x) t - rhoWeightedDiffOp ρ v (fun s y ↦ q s y / ρ s y) t x
      = -(0 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2) -
          1 * (q t x / (ρ t x) ^ 2) *
            (deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
              deriv (fun y ↦ v t y * ρ t y) x) := h
    _ = -((q t x / ρ t x) *
          ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) / ρ t x)) := by
        rw [zero_mul, neg_zero, zero_sub, one_mul]
        field_simp [hρ_ne₀]

/-- Specialization of `TauCeti.PDE.deriv_comp_div_sub_rhoWeightedDiffOp` to $H(y) = y^2$:
setting $h(t, x) = (q(t, x) / \rho(t, x))^2$,
$$\partial_t h - \mathcal{D}_\rho h
  = -2 (\partial_x \varphi)^2 - 2 h \frac{\partial_t \rho - \partial_{xx} \rho +
    \partial_x(v \rho)}{\rho}.$$ -/
theorem deriv_sq_div_sub_rhoWeightedDiffOp {ρ v q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0)
    (hρ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hρ_xx : DifferentiableAt ℝ (deriv (ρ t)) x)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_xx : DifferentiableAt ℝ (deriv (q t)) x)
    (hq_t : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hv_x : DifferentiableAt ℝ (v t) x)
    (hpde : deriv (fun s ↦ q s x) t + deriv (fun y ↦ v t y * q t y) x =
      deriv (deriv (q t)) x) :
    deriv (fun s ↦ (q s x / ρ s x) ^ 2) t -
        rhoWeightedDiffOp ρ v (fun s y ↦ (q s y / ρ s y) ^ 2) t x =
      -(2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2) -
        2 * (q t x / ρ t x) ^ 2 *
          ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) / ρ t x) := by
  have hd_sq : ∀ y : ℝ, deriv (fun z : ℝ ↦ z ^ 2) y = 2 * y := fun y ↦ by
    have hsq : (fun z : ℝ ↦ z ^ 2) = fun z ↦ z * z := funext fun z ↦ sq z
    rw [hsq]
    exact ((hasDerivAt_id y).mul (hasDerivAt_id y)).congr_deriv (by
      simp only [id]
      ring) |>.deriv
  have hd_sq_fn : deriv (fun z : ℝ ↦ z ^ 2) = fun z ↦ 2 * z := funext hd_sq
  have h := deriv_comp_div_sub_rhoWeightedDiffOp (H := fun y ↦ y ^ 2)
    (Eventually.of_forall fun _ ↦ differentiableAt_id.pow 2)
    (by
      rw [hd_sq_fn]
      exact (differentiableAt_const 2).mul differentiableAt_id)
    hρ_ne hρ_x hρ_xx hρ_t hq_x hq_xx hq_t hv_x hpde
  have h1 : deriv (fun y : ℝ ↦ y ^ 2) (q t x / ρ t x) = 2 * (q t x / ρ t x) := hd_sq _
  have h2 : deriv (deriv (fun y : ℝ ↦ y ^ 2)) (q t x / ρ t x) = 2 := by
    rw [hd_sq_fn]
    have hc : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 (q t x / ρ t x) := by
      have hid := (hasDerivAt_id (q t x / ρ t x)).const_mul 2
      simpa only [id, mul_one] using hid
    exact hc.deriv
  rw [h1, h2] at h
  have hρ_ne₀ : ρ t x ≠ 0 := hρ_ne.self_of_nhds
  calc deriv (fun s ↦ (q s x / ρ s x) ^ 2) t -
          rhoWeightedDiffOp ρ v (fun s y ↦ (q s y / ρ s y) ^ 2) t x
      = -(2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2) -
          2 * (q t x / ρ t x) * (q t x / (ρ t x) ^ 2) *
            (deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
              deriv (fun y ↦ v t y * ρ t y) x) := h
    _ = -(2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2) -
          2 * (q t x / ρ t x) ^ 2 *
            ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
              deriv (fun y ↦ v t y * ρ t y) x) / ρ t x) := by
        field_simp [hρ_ne₀]

/-- **Pointwise relative-entropy energy identity**: multiplying the $H(y) = y^2$ identity by
$\rho(t, x)$ yields
$$\partial_t(\rho h) = \partial_x\bigl(\rho h_x + h \rho_x - v \rho h\bigr) - 2 \rho \varphi_x^2
  - h (\partial_t \rho - \partial_{xx} \rho + \partial_x(v \rho)).$$ -/
theorem deriv_sq_div_mul_eq_flux_deriv {ρ v q : ℝ → ℝ → ℝ} {t x : ℝ}
    (hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0)
    (hρ_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hρ_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (ρ t)) y)
    (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hq_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_xx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (q t)) y)
    (hq_t : DifferentiableAt ℝ (fun s ↦ q s x) t)
    (hv_x : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (v t) y)
    (hpde : deriv (fun s ↦ q s x) t + deriv (fun y ↦ v t y * q t y) x =
      deriv (deriv (q t)) x) :
    deriv (fun s ↦ (q s x / ρ s x) ^ 2 * ρ s x) t =
      deriv (fun y ↦ ρ t y * deriv (fun z ↦ (q t z / ρ t z) ^ 2) y +
          (q t y / ρ t y) ^ 2 * deriv (ρ t) y -
          v t y * ρ t y * (q t y / ρ t y) ^ 2) x -
        2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x -
        (q t x / ρ t x) ^ 2 *
          (deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) := by
  set h : ℝ → ℝ → ℝ := fun s y ↦ (q s y / ρ s y) ^ 2
  have hρ_ne₀ : ρ t x ≠ 0 := hρ_ne.self_of_nhds
  have hρ_x₀ : DifferentiableAt ℝ (ρ t) x := hρ_x.self_of_nhds
  have hρ_xx₀ : DifferentiableAt ℝ (deriv (ρ t)) x := hρ_xx.self_of_nhds
  have hq_x₀ : DifferentiableAt ℝ (q t) x := hq_x.self_of_nhds
  have hq_xx₀ : DifferentiableAt ℝ (deriv (q t)) x := hq_xx.self_of_nhds
  have hv_x₀ : DifferentiableAt ℝ (v t) x := hv_x.self_of_nhds
  have hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t :=
    (hq_t.div hρ_t hρ_ne₀).pow 2
  have hh_x_near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (h t) y := by
    filter_upwards [hρ_ne, hρ_x, hq_x] with y hy_ne hy_ρ hy_q
    exact (hy_q.div hy_ρ hy_ne).pow 2
  have hh_x₀ : DifferentiableAt ℝ (h t) x := hh_x_near.self_of_nhds
  have hφ_x_near : ∀ᶠ y in 𝓝 x,
      deriv (fun z ↦ q t z / ρ t z) y =
        (deriv (q t) y * ρ t y - q t y * deriv (ρ t) y) / (ρ t y) ^ 2 := by
    filter_upwards [hρ_ne, hρ_x, hq_x] with y hy_ne hy_ρ hy_q
    exact (hy_q.hasDerivAt.div hy_ρ.hasDerivAt hy_ne).deriv
  have hφ_x_diff : DifferentiableAt ℝ (deriv (fun z ↦ q t z / ρ t z)) x := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hφ_x_near
    exact (((hq_xx₀.mul hρ_x₀).sub (hq_x₀.mul hρ_xx₀)).div (hρ_x₀.pow 2)
      (pow_ne_zero 2 hρ_ne₀))
  have hh_deriv_near : deriv (h t) =ᶠ[𝓝 x]
      fun y ↦ 2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y := by
    filter_upwards [hρ_ne, hρ_x, hq_x] with y hy_ne hy_ρ hy_q
    have hsq : (fun z ↦ (q t z / ρ t z) ^ 2) =
        fun z ↦ (q t z / ρ t z) * (q t z / ρ t z) := funext fun z ↦ sq _
    have hdφ := (hy_q.hasDerivAt.div hy_ρ.hasDerivAt hy_ne).differentiableAt.hasDerivAt
    have hd : HasDerivAt (fun z ↦ (q t z / ρ t z) ^ 2)
        (2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y) y := by
      rw [hsq]
      exact (hdφ.mul hdφ).congr_deriv (by
        change deriv (fun z ↦ q t z / ρ t z) y * (q t y / ρ t y) +
            (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y =
          2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y
        ring)
    exact hd.deriv
  have hh_xx₀ : DifferentiableAt ℝ (deriv (h t)) x := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hh_deriv_near
    exact ((differentiableAt_const 2).mul (hq_x₀.div hρ_x₀ hρ_ne₀)).mul hφ_x_diff
  have hdt_prod : deriv (fun s ↦ h s x * ρ s x) t =
      deriv (fun s ↦ h s x) t * ρ t x + h t x * deriv (fun s ↦ ρ s x) t :=
    (hh_t.hasDerivAt.mul hρ_t.hasDerivAt).deriv
  have hpt := deriv_sq_div_sub_rhoWeightedDiffOp
    hρ_ne hρ_x hρ_xx₀ hρ_t hq_x hq_xx₀ hq_t hv_x₀ hpde
  have hD := rhoWeightedDiffOp_eq_deriv_deriv_add ρ v h t x hρ_ne₀ hρ_x₀ hh_xx₀
  have hflux_deriv :
      deriv (fun y ↦ ρ t y * deriv (h t) y + h t y * deriv (ρ t) y - v t y * ρ t y * h t y) x =
        deriv (ρ t) x * deriv (h t) x + ρ t x * deriv (deriv (h t)) x +
          (deriv (h t) x * deriv (ρ t) x + h t x * deriv (deriv (ρ t)) x) -
          (deriv (fun y ↦ v t y * ρ t y) x * h t x + v t x * ρ t x * deriv (h t) x) := by
    have h1 : HasDerivAt (fun y ↦ ρ t y * deriv (h t) y)
        (deriv (ρ t) x * deriv (h t) x + ρ t x * deriv (deriv (h t)) x) x :=
      hρ_x₀.hasDerivAt.mul hh_xx₀.hasDerivAt
    have h2 : HasDerivAt (fun y ↦ h t y * deriv (ρ t) y)
        (deriv (h t) x * deriv (ρ t) x + h t x * deriv (deriv (ρ t)) x) x :=
      hh_x₀.hasDerivAt.mul hρ_xx₀.hasDerivAt
    have h3 : HasDerivAt (fun y ↦ (v t y * ρ t y) * h t y)
        (deriv (fun y ↦ v t y * ρ t y) x * h t x + v t x * ρ t x * deriv (h t) x) x :=
      (hv_x₀.mul hρ_x₀).hasDerivAt.mul hh_x₀.hasDerivAt
    exact ((h1.add h2).sub h3).deriv
  rw [hdt_prod, hflux_deriv]
  have hht_eq : deriv (fun s ↦ h s x) t =
      rhoWeightedDiffOp ρ v h t x - 2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 -
        2 * h t x *
          ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) / ρ t x) := by
    linarith [hpt]
  rw [hht_eq, hD]
  have hq_sq : h t x = (q t x / ρ t x) ^ 2 := rfl
  rw [hq_sq]
  have h1 : (2 * (deriv (ρ t) x / ρ t x) * deriv (h t) x) * ρ t x =
      2 * deriv (ρ t) x * deriv (h t) x := by
    field_simp [hρ_ne₀]
  have h2 : (2 * (q t x / ρ t x) ^ 2 *
      ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
        deriv (fun y ↦ v t y * ρ t y) x) / ρ t x)) * ρ t x =
      2 * (q t x / ρ t x) ^ 2 *
        (deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
          deriv (fun y ↦ v t y * ρ t y) x) := by
    field_simp [hρ_ne₀]
  have h3 : (deriv (deriv (h t)) x + 2 * (deriv (ρ t) x / ρ t x) * deriv (h t) x -
        v t x * deriv (h t) x - 2 * deriv (fun y ↦ q t y / ρ t y) x ^ 2 -
      2 * (q t x / ρ t x) ^ 2 *
        ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
          deriv (fun y ↦ v t y * ρ t y) x) / ρ t x)) * ρ t x =
      deriv (deriv (h t)) x * ρ t x +
        (2 * (deriv (ρ t) x / ρ t x) * deriv (h t) x) * ρ t x -
        v t x * deriv (h t) x * ρ t x -
        2 * deriv (fun y ↦ q t y / ρ t y) x ^ 2 * ρ t x -
        (2 * (q t x / ρ t x) ^ 2 *
          ((deriv (fun s ↦ ρ s x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) / ρ t x)) * ρ t x := by
    ring
  rw [h3, h1, h2]
  ring

/-- **Integral relative-entropy supersolution dissipation inequality (`21may2544`)**:
if $q$ solves $\partial_t q + \partial_x(v q) = \partial_{xx} q$, $\rho > 0$ is a supersolution
$\partial_t \rho + \partial_x(v \rho) \ge \partial_{xx} \rho$, the weighted energy integrand
$(q / \rho)^2 \rho$ can be differentiated under the integral sign at $t$, and the spatial boundary
flux $F(y) = \rho(t, y) \partial_y((q/\rho)^2)(t, y) + (q/\rho)^2(t, y) \partial_y\rho(t, y)
- v(t, y) \rho(t, y) (q/\rho)^2(t, y)$ vanishes at $\pm\infty$, then
$$\frac{d}{dt} \int_{\mathbb{R}} \Bigl(\frac{q(t, x)}{\rho(t, x)}\Bigr)^2 \rho(t, x)\,dx
  \le -2 \int_{\mathbb{R}} \Bigl(\partial_x\Bigl(\frac{q}{\rho}\Bigr)(t, x)\Bigr)^2
    \rho(t, x)\,dx.$$ -/
theorem hasDerivAt_integral_sq_div_mul {ρ v q : ℝ → ℝ → ℝ} {t : ℝ} {s : Set ℝ}
    {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 t)
    (hρ_pos : ∀ τ ∈ s, ∀ x, 0 < ρ τ x)
    (hρ_x : ∀ x, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (ρ t) y)
    (hρ_xx : ∀ x, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (ρ t)) y)
    (hρ_t : ∀ τ ∈ s, ∀ x, DifferentiableAt ℝ (fun r ↦ ρ r x) τ)
    (hq_x : ∀ x, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (q t) y)
    (hq_xx : ∀ x, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (deriv (q t)) y)
    (hq_t : ∀ τ ∈ s, ∀ x, DifferentiableAt ℝ (fun r ↦ q r x) τ)
    (hv_x : ∀ x, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (v t) y)
    (hpde : ∀ x, deriv (fun r ↦ q r x) t + deriv (fun y ↦ v t y * q t y) x =
      deriv (deriv (q t)) x)
    (hsup : ∀ x, deriv (deriv (ρ t)) x ≤
      deriv (fun r ↦ ρ r x) t + deriv (fun y ↦ v t y * ρ t y) x)
    (hE_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ (q τ x / ρ τ x) ^ 2 * ρ τ x) volume)
    (hE_int : Integrable (fun x ↦ (q t x / ρ t x) ^ 2 * ρ t x))
    (hE'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) t) volume)
    (hbound_int : Integrable bound)
    (hbound_le : ∀ x, ∀ τ ∈ s,
      ‖deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) τ‖ ≤ bound x)
    (hflux_int : Integrable (fun x ↦
      deriv (fun y ↦ ρ t y * deriv (fun z ↦ (q t z / ρ t z) ^ 2) y +
        (q t y / ρ t y) ^ 2 * deriv (ρ t) y -
        v t y * ρ t y * (q t y / ρ t y) ^ 2) x))
    (hflux_bot : Tendsto (fun y ↦ ρ t y * deriv (fun z ↦ (q t z / ρ t z) ^ 2) y +
        (q t y / ρ t y) ^ 2 * deriv (ρ t) y -
        v t y * ρ t y * (q t y / ρ t y) ^ 2) atBot (𝓝 0))
    (hflux_top : Tendsto (fun y ↦ ρ t y * deriv (fun z ↦ (q t z / ρ t z) ^ 2) y +
        (q t y / ρ t y) ^ 2 * deriv (ρ t) y -
        v t y * ρ t y * (q t y / ρ t y) ^ 2) atTop (𝓝 0))
    (hdissip_int : Integrable (fun x ↦
      2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x)) :
    ∃ D' : ℝ,
      HasDerivAt (fun τ ↦ ∫ x, (q τ x / ρ τ x) ^ 2 * ρ τ x) D' t ∧
        D' ≤ -2 * ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x := by
  have hdiff_τ : ∀ x, ∀ τ ∈ s,
      HasDerivAt (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x)
        (deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) τ) τ := fun x τ hτ ↦
    (((hq_t τ hτ x).div (hρ_t τ hτ x) (hρ_pos τ hτ x).ne').pow 2 |>.mul
      (hρ_t τ hτ x)).hasDerivAt
  obtain ⟨hE'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hE_meas hE_int
    hE'_meas (ae_of_all _ hbound_le) hbound_int (ae_of_all _ hdiff_τ)
  refine ⟨∫ x, deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) t, hderiv, ?_⟩
  let flux : ℝ → ℝ := fun y ↦
    ρ t y * deriv (fun z ↦ (q t z / ρ t z) ^ 2) y +
      (q t y / ρ t y) ^ 2 * deriv (ρ t) y -
      v t y * ρ t y * (q t y / ρ t y) ^ 2
  have hflux_hasDeriv : ∀ x, HasDerivAt flux (deriv flux x) x := by
    intro x
    have ht : t ∈ s := mem_of_mem_nhds hs
    have hρ_ne : ∀ᶠ y in 𝓝 x, ρ t y ≠ 0 := Eventually.of_forall fun y ↦ (hρ_pos t ht y).ne'
    have hρ_x₀ : DifferentiableAt ℝ (ρ t) x := (hρ_x x).self_of_nhds
    have hρ_xx₀ : DifferentiableAt ℝ (deriv (ρ t)) x := (hρ_xx x).self_of_nhds
    have hq_x₀ : DifferentiableAt ℝ (q t) x := (hq_x x).self_of_nhds
    have hq_xx₀ : DifferentiableAt ℝ (deriv (q t)) x := (hq_xx x).self_of_nhds
    have hv_x₀ : DifferentiableAt ℝ (v t) x := (hv_x x).self_of_nhds
    have hρ_ne₀ := (hρ_pos t ht x).ne'
    have hφ_x_near : ∀ᶠ y in 𝓝 x,
        deriv (fun z ↦ q t z / ρ t z) y =
          (deriv (q t) y * ρ t y - q t y * deriv (ρ t) y) / (ρ t y) ^ 2 := by
      filter_upwards [hρ_ne, hρ_x x, hq_x x] with y hy_ne hy_ρ hy_q
      exact (hy_q.hasDerivAt.div hy_ρ.hasDerivAt hy_ne).deriv
    have hφ_x_diff : DifferentiableAt ℝ (deriv (fun z ↦ q t z / ρ t z)) x := by
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hφ_x_near
      exact (((hq_xx₀.mul hρ_x₀).sub (hq_x₀.mul hρ_xx₀)).div (hρ_x₀.pow 2)
        (pow_ne_zero 2 hρ_ne₀))
    have hh_deriv_near : deriv (fun z ↦ (q t z / ρ t z) ^ 2) =ᶠ[𝓝 x]
        fun y ↦ 2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y := by
      filter_upwards [hρ_ne, hρ_x x, hq_x x] with y hy_ne hy_ρ hy_q
      have hsq : (fun z ↦ (q t z / ρ t z) ^ 2) =
          fun z ↦ (q t z / ρ t z) * (q t z / ρ t z) := funext fun z ↦ sq _
      have hdφ := (hy_q.hasDerivAt.div hy_ρ.hasDerivAt hy_ne).differentiableAt.hasDerivAt
      have hd : HasDerivAt (fun z ↦ (q t z / ρ t z) ^ 2)
          (2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y) y := by
        rw [hsq]
        exact (hdφ.mul hdφ).congr_deriv (by
          change deriv (fun z ↦ q t z / ρ t z) y * (q t y / ρ t y) +
              (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y =
            2 * (q t y / ρ t y) * deriv (fun z ↦ q t z / ρ t z) y
          ring)
      exact hd.deriv
    have hh_x₀ : DifferentiableAt ℝ (fun z ↦ (q t z / ρ t z) ^ 2) x :=
      (hq_x₀.div hρ_x₀ hρ_ne₀).pow 2
    have hh_xx₀ : DifferentiableAt ℝ (deriv (fun z ↦ (q t z / ρ t z) ^ 2)) x :=
      DifferentiableAt.congr_of_eventuallyEq
        (((differentiableAt_const 2).mul (hq_x₀.div hρ_x₀ hρ_ne₀)).mul hφ_x_diff) hh_deriv_near
    exact (((hρ_x₀.mul hh_xx₀).add (hh_x₀.mul hρ_xx₀)).sub
      ((hv_x₀.mul hρ_x₀).mul hh_x₀)).hasDerivAt
  have hflux_zero : ∫ x, deriv flux x = 0 := by
    rw [integral_of_hasDerivAt_of_tendsto hflux_hasDeriv hflux_int hflux_bot hflux_top, sub_self]
  have ht : t ∈ s := mem_of_mem_nhds hs
  have hpt_le : ∀ x, deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) t ≤
      deriv flux x - 2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x := by
    intro x
    have hid := deriv_sq_div_mul_eq_flux_deriv (Eventually.of_forall fun y ↦ (hρ_pos t ht y).ne')
      (hρ_x x) (hρ_xx x) (hρ_t t ht x) (hq_x x) (hq_xx x) (hq_t t ht x) (hv_x x) (hpde x)
    have hsup_nonneg :
        0 ≤ (q t x / ρ t x) ^ 2 *
          (deriv (fun r ↦ ρ r x) t - deriv (deriv (ρ t)) x +
            deriv (fun y ↦ v t y * ρ t y) x) :=
      mul_nonneg (sq_nonneg _) (by linarith [hsup x])
    change deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) t ≤
      deriv flux x - 2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x
    linarith [hid, hsup_nonneg]
  have hint_le : ∫ x, deriv (fun r ↦ (q r x / ρ r x) ^ 2 * ρ r x) t ≤
      ∫ x, (deriv flux x - 2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x) :=
    integral_mono hE'_int (hflux_int.sub hdissip_int) hpt_le
  rw [integral_sub hflux_int hdissip_int, hflux_zero, zero_sub] at hint_le
  have hpull : ∫ x, 2 * (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x =
      2 * ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x := by
    simpa only [mul_assoc] using
      (integral_const_mul (2 : ℝ) (fun x ↦ (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x))
  linarith [hint_le, hpull]

/-- **Integrated relative-entropy supersolution dissipation inequality**: if $t_1 \le t_2$ and
for every $t \in [t_1, t_2]$ the weighted energy $E(t) = \int_{\mathbb{R}} (q/\rho)^2 \rho\,dx$
has a derivative $D'(t) \le -2 \int_{\mathbb{R}} (\partial_x(q/\rho))^2 \rho\,dx$ and the
dissipation integral is interval integrable on $[t_1, t_2]$, then
$$E(t_2) + 2 \int_{t_1}^{t_2} \int_{\mathbb{R}} \Bigl(\partial_x\Bigl(\frac{q}{\rho}\Bigr)\Bigr)^2
  \rho\,dx\,dt \le E(t_1).$$ -/
theorem integral_sq_div_mul_le {ρ q : ℝ → ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hE_deriv : ∀ t ∈ Icc t₁ t₂, ∃ D' : ℝ,
      HasDerivAt (fun τ ↦ ∫ x, (q τ x / ρ τ x) ^ 2 * ρ τ x) D' t ∧
        D' ≤ -2 * ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x)
    (hD_int : IntervalIntegrable
      (fun t ↦ -2 * ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x) volume t₁ t₂)
    (hE'_int : IntervalIntegrable
      (fun t ↦ deriv (fun τ ↦ ∫ x, (q τ x / ρ τ x) ^ 2 * ρ τ x) t) volume t₁ t₂) :
    (∫ x, (q t₂ x / ρ t₂ x) ^ 2 * ρ t₂ x) +
        2 * ∫ t in t₁..t₂, ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x ≤
      ∫ x, (q t₁ x / ρ t₁ x) ^ 2 * ρ t₁ x := by
  let E : ℝ → ℝ := fun τ ↦ ∫ x, (q τ x / ρ τ x) ^ 2 * ρ τ x
  have hhas : ∀ t ∈ uIcc t₁ t₂, HasDerivAt E (deriv E t) t := by
    intro t ht_mem
    rw [uIcc_of_le ht] at ht_mem
    obtain ⟨D', hD', _⟩ := hE_deriv t ht_mem
    rwa [hD'.deriv]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhas hE'_int
  have hmono : ∫ t in t₁..t₂, deriv E t ≤
      ∫ t in t₁..t₂, (-2 * ∫ x, (deriv (fun y ↦ q t y / ρ t y) x) ^ 2 * ρ t x) := by
    refine intervalIntegral.integral_mono_on ht hE'_int hD_int fun t ht_mem ↦ ?_
    obtain ⟨D', hD', hle⟩ := hE_deriv t ht_mem
    rwa [hD'.deriv]
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  linarith

end WeightedDissipation


end TauCeti.PDE

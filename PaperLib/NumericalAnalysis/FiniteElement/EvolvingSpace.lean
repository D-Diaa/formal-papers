/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TangentialCalculus.EvolvingSurface

/-!
# Evolving Surface Finite Element Spaces, Transported Nodal Bases, and Time-Stepping Identities

This module develops general evolving-mesh finite element spaces, transported nodal basis functions,
time-lift operators across discrete time levels, backward-Euler discrete material derivatives, and
evolving-mass telescoping energy identities:

1. **Transported nodal bases and evolving finite element spans**: `transportedBasis`,
   `nodalScalarComb`, `nodalVecComb`, `evolvingScalarSpan`, and `evolvingVecSpan`, proving
   Kronecker nodal duality preservation along transported vertices, vanishing of the discrete
   material derivative on every basis function (`∂_h^∘ χ_j = 0`), and the nodal-derivative
   expansion `∂_h^∘(∑_j c_j(t) χ_j(t)) = ∑_j c_j'(t) χ_j(t)` in both scalar and vector settings.
2. **Time-lifts and backward-Euler discrete material derivatives**: `uniformTimeGrid`,
   `backwardTimeDiff`, `timeLift`, `discreteTimeMaterialDeriv`, and
   `discreteTimeMaterialDerivVec`, proving exact nodal-expansion preservation under `timeLift`,
   vanishing of the continuous material derivative along time-lifts (`∂_h^∘ z̲ = 0`), vanishing of
   `∂_{h,τ}^∘` on transported basis functions, and the step reconstruction identity
   `z^n = z̲^{n-1}(t_n) + Δt • ∂_{h,τ}^∘ z^n`.
3. **Evolving-mass backward-Euler polarization & telescoping**: `evolvingMassStepIdentity`
   decomposing `m_n(u_n, u_n) - m_{n-1}(u_{n-1}, u̲_n)` into half-step kinetic energy difference
   `2⁻¹(m_n(u_n, u_n) - m_{n-1}(u_{n-1}, u_{n-1}))`, numerical dissipation
   `2⁻¹ m_{n-1}(u̲_n - u_{n-1}, u̲_n - u_{n-1})`, and geometric mass-drift
   `2⁻¹(m_n(u_n, u_n) - m_{n-1}(u̲_n, u̲_n))`, plus finite-horizon telescoping
   `evolvingMassTelescopeSum`.

## Main declarations

* `FiniteElement.EvolvingSpace.transportedBasis`, `FiniteElement.EvolvingSpace.nodalScalarComb`,
  `FiniteElement.EvolvingSpace.nodalVecComb`, `FiniteElement.EvolvingSpace.evolvingScalarSpan`,
  `FiniteElement.EvolvingSpace.evolvingVecSpan`: evolving FE basis and submodule carriers.
* `FiniteElement.EvolvingSpace.transportedBasis_nodal_kronecker`,
  `FiniteElement.EvolvingSpace.scalarMaterialDeriv_transportedBasis_eq_zero`,
  `FiniteElement.EvolvingSpace.scalarMaterialDeriv_nodalScalarComb`,
  `FiniteElement.EvolvingSpace.vecMaterialDeriv_nodalVecComb`: transport property and nodal
  time-derivative formulas.
* `FiniteElement.EvolvingSpace.uniformTimeGrid`, `FiniteElement.EvolvingSpace.backwardTimeDiff`,
  `FiniteElement.EvolvingSpace.timeLift`, `FiniteElement.EvolvingSpace.discreteTimeMaterialDeriv`,
  `FiniteElement.EvolvingSpace.discreteTimeMaterialDerivVec`: time-stepping and time-lift operators.
* `FiniteElement.EvolvingSpace.timeLift_nodalScalarComb`,
  `FiniteElement.EvolvingSpace.scalarMaterialDeriv_timeLift_eq_zero`,
  `FiniteElement.EvolvingSpace.discreteTimeMaterialDeriv_transportedBasis_eq_zero`,
  `FiniteElement.EvolvingSpace.add_smul_discreteTimeMaterialDeriv`: time-lift invariance and step
  reconstruction identities.
* `FiniteElement.EvolvingSpace.evolvingMassStepIdentity`,
  `FiniteElement.EvolvingSpace.evolvingMassTelescopeSum`: evolving-mass backward-Euler polarization
  and telescoping energy identities.
-/

public section

open Set TangentialCalculus

noncomputable section

namespace FiniteElement.EvolvingSpace

/-! ### 1. Transported nodal basis and evolving finite element spans -/

section TransportedBasis

/-- Nodal basis function `χ_j(t, x) = χ_{0,j}(Φ_{-t}^h(x))` pushed forward from `Γ_h(0)` along a
discrete evolving-surface flow `Φh`. -/
def transportedBasis {J : Type*} (Φh : EvolvingSurfaceFlow)
    (χ₀ : J → (Fin 3 → ℝ) → ℝ) (j : J) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  flowPushforward Φh t (χ₀ j) x

theorem transportedBasis_def {J : Type*} (Φh : EvolvingSurfaceFlow)
    (χ₀ : J → (Fin 3 → ℝ) → ℝ) (j : J) (t : ℝ) (x : Fin 3 → ℝ) :
    transportedBasis Φh χ₀ j t x = flowPushforward Φh t (χ₀ j) x := by rfl

@[simp]
theorem transportedBasis_apply {J : Type*} (Φh : EvolvingSurfaceFlow)
    (χ₀ : J → (Fin 3 → ℝ) → ℝ) (j : J) (t : ℝ) (x : Fin 3 → ℝ) :
    transportedBasis Φh χ₀ j t x = χ₀ j (Φh.invFun t x) := by
  rw [transportedBasis_def, flowPushforward_apply]

/-- **Preservation of Kronecker nodal duality**: if reference nodes `α₀ i ∈ Φh.surface 0` satisfy
`χ₀ j (α₀ i) = if i = j then 1 else 0`, then at the transported nodes `α_i(t) = Φh.toFun t (α₀ i)`,
`transportedBasis Φh χ₀ j t (Φh.toFun t (α₀ i)) = if i = j then 1 else 0`. -/
theorem transportedBasis_nodal_kronecker {J : Type*} [DecidableEq J]
    (Φh : EvolvingSurfaceFlow) {χ₀ : J → (Fin 3 → ℝ) → ℝ} {α₀ : J → (Fin 3 → ℝ)}
    (hα₀ : ∀ i, α₀ i ∈ Φh.surface 0)
    (hkron : ∀ i j, χ₀ j (α₀ i) = if i = j then 1 else 0) (i j : J) (t : ℝ) :
    transportedBasis Φh χ₀ j t (Φh.toFun t (α₀ i)) = if i = j then 1 else 0 := by
  rw [transportedBasis_apply, Φh.left_inv t (hα₀ i), hkron i j]

/-- **ESFEM transport property (`∂_h^∘ χ_j = 0`)**: every `transportedBasis` function has
identically zero discrete material derivative along `Φh` at every `x ∈ Φh.surface t`. -/
theorem scalarMaterialDeriv_transportedBasis_eq_zero {J : Type*}
    (Φh : EvolvingSurfaceFlow) (χ₀ : J → (Fin 3 → ℝ) → ℝ) (j : J)
    {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t) :
    scalarMaterialDeriv Φh (transportedBasis Φh χ₀ j) t x = 0 :=
  scalarMaterialDeriv_flowPushforward_eq_zero Φh (χ₀ j) hx

/-- Scalar nodal finite element expansion `z_h(t, x) = ∑_j c_j(t) * χ_j(t, x)`. -/
def nodalScalarComb {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j : J, c j t * χ j t x

theorem nodalScalarComb_def {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    nodalScalarComb χ c t x = ∑ j : J, c j t * χ j t x := by rfl

@[simp]
theorem nodalScalarComb_apply {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    nodalScalarComb χ c t x = ∑ j : J, c j t * χ j t x := by rfl

/-- Ambient-vector nodal finite element expansion `w_h(t, x)_k = ∑_j c_j(t)_k * χ_j(t, x)`. -/
def nodalVecComb {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ ∑ j : J, c j t k * χ j t x

theorem nodalVecComb_def {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ) :
    nodalVecComb χ c t x = fun k ↦ ∑ j : J, c j t k * χ j t x := by rfl

@[simp]
theorem nodalVecComb_apply {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → (Fin 3 → ℝ)) (t : ℝ) (x : Fin 3 → ℝ)
    (k : Fin 3) :
    nodalVecComb χ c t x k = ∑ j : J, c j t k * χ j t x := by rfl

/-- **Scalar nodal material-derivative identity**: for differentiable nodal coefficients `c j`,
`∂_h^∘(∑_j c_j(t) χ_j(t))(x) = ∑_j c_j'(t) χ_j(t, x)` at every `x ∈ Φh.surface t`. -/
theorem scalarMaterialDeriv_nodalScalarComb {J : Type*} [Fintype J]
    (Φh : EvolvingSurfaceFlow) (χ₀ : J → (Fin 3 → ℝ) → ℝ) {c : J → ℝ → ℝ}
    {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t)
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) :
    scalarMaterialDeriv Φh (nodalScalarComb (transportedBasis Φh χ₀) c) t x =
      nodalScalarComb (transportedBasis Φh χ₀) (fun j s ↦ deriv (c j) s) t x := by
  rw [scalarMaterialDeriv_def, nodalScalarComb_apply]
  have htraj : (fun s ↦ nodalScalarComb (transportedBasis Φh χ₀) c s
      (Φh.toFun s (Φh.invFun t x))) =
      fun s ↦ ∑ j : J, c j s * χ₀ j (Φh.invFun t x) := by
    funext s
    simp only [nodalScalarComb_apply, transportedBasis_apply, Φh.left_inv s (Φh.inv_mem t hx)]
  have hd : HasDerivAt (fun s ↦ ∑ j : J, c j s * χ₀ j (Φh.invFun t x))
      (∑ j : J, deriv (c j) t * χ₀ j (Φh.invFun t x)) t := by
    have hsum : HasDerivAt (∑ j ∈ Finset.univ, fun s ↦ c j s * χ₀ j (Φh.invFun t x))
        (∑ j ∈ Finset.univ, deriv (c j) t * χ₀ j (Φh.invFun t x)) t :=
      HasDerivAt.sum fun j _ ↦ (hc j).hasDerivAt.mul_const (χ₀ j (Φh.invFun t x))
    exact hsum.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [Finset.sum_apply])
  rw [htraj, hd.deriv]
  simp only [transportedBasis_apply]

/-- **Vector nodal material-derivative identity**: for differentiable vector nodal coefficients
`c j`, `∂_h^∘(∑_j c_j(t) χ_j(t))(x) = ∑_j c_j'(t) χ_j(t, x)` at every `x ∈ Φh.surface t`. -/
theorem vecMaterialDeriv_nodalVecComb {J : Type*} [Fintype J]
    (Φh : EvolvingSurfaceFlow) (χ₀ : J → (Fin 3 → ℝ) → ℝ) {c : J → ℝ → (Fin 3 → ℝ)}
    {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t)
    (hc : ∀ j k, DifferentiableAt ℝ (fun s ↦ c j s k) t) :
    vecMaterialDeriv Φh (nodalVecComb (transportedBasis Φh χ₀) c) t x =
      nodalVecComb (transportedBasis Φh χ₀)
        (fun j s k ↦ deriv (fun τ ↦ c j τ k) s) t x := by
  ext k
  rw [vecMaterialDeriv_apply, nodalVecComb_apply]
  have hfn : (fun s z ↦ nodalVecComb (transportedBasis Φh χ₀) c s z k) =
      nodalScalarComb (transportedBasis Φh χ₀) (fun j s ↦ c j s k) := rfl
  rw [hfn, scalarMaterialDeriv_nodalScalarComb Φh χ₀ hx (fun j ↦ hc j k), nodalScalarComb_apply]

/-- Evolving scalar finite element subspace `span {χ_j(t, ·) : j ∈ J}` at time `t`. -/
def evolvingScalarSpan {J : Type*} (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ (Set.range fun j : J ↦ χ j t)

theorem evolvingScalarSpan_def {J : Type*} (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    evolvingScalarSpan χ t = Submodule.span ℝ (Set.range fun j : J ↦ χ j t) := by rfl

/-- Evolving vector finite element subspace `(evolvingScalarSpan χ t)³` at time `t`. -/
def evolvingVecSpan {J : Type*} (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) :
    Submodule ℝ ((Fin 3 → ℝ) → (Fin 3 → ℝ)) where
  carrier := {w | ∀ k : Fin 3, (fun x ↦ w x k) ∈ evolvingScalarSpan χ t}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hw hv k := Submodule.add_mem _ (hw k) (hv k)
  smul_mem' r _ hw k := Submodule.smul_mem _ r (hw k)

theorem mem_evolvingVecSpan_iff {J : Type*} (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ)
    (w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) :
    w ∈ evolvingVecSpan χ t ↔ ∀ k : Fin 3, (fun x ↦ w x k) ∈ evolvingScalarSpan χ t := by rfl

/-- Every `nodalScalarComb` belongs to `evolvingScalarSpan χ t`. -/
theorem nodalScalarComb_mem_evolvingScalarSpan {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → ℝ) (t : ℝ) :
    nodalScalarComb χ c t ∈ evolvingScalarSpan χ t := by
  have hfn : nodalScalarComb χ c t = ∑ j : J, c j t • χ j t := by
    funext x; simp [nodalScalarComb_apply, Finset.sum_apply, smul_eq_mul]
  rw [hfn, evolvingScalarSpan_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (c j t) (Submodule.subset_span ⟨j, rfl⟩)

/-- Every `nodalVecComb` belongs to `evolvingVecSpan χ t`. -/
theorem nodalVecComb_mem_evolvingVecSpan {J : Type*} [Fintype J]
    (χ : J → ℝ → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → (Fin 3 → ℝ)) (t : ℝ) :
    nodalVecComb χ c t ∈ evolvingVecSpan χ t := by
  rw [mem_evolvingVecSpan_iff]
  intro k
  exact nodalScalarComb_mem_evolvingScalarSpan χ (fun j s ↦ c j s k) t

end TransportedBasis

/-! ### 2. Time-lifts, backward differences, and time-discrete material derivatives -/

section TimeDiscretization

/-- Uniform time-mesh node `t_n = n * Δt`. -/
def uniformTimeGrid (Δt : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Δt

theorem uniformTimeGrid_def (Δt : ℝ) (n : ℕ) :
    uniformTimeGrid Δt n = (n : ℝ) * Δt := by rfl

@[simp]
theorem uniformTimeGrid_zero (Δt : ℝ) : uniformTimeGrid Δt 0 = 0 := by
  simp [uniformTimeGrid_def]

/-- Backward Euler difference quotient `∂_τ f^n = Δt⁻¹ • (f n - f (n - 1))`. -/
def backwardTimeDiff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (f : ℕ → E) (n : ℕ) : E :=
  Δt⁻¹ • (f n - f (n - 1))

theorem backwardTimeDiff_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (f : ℕ → E) (n : ℕ) :
    backwardTimeDiff Δt f n = Δt⁻¹ • (f n - f (n - 1)) := by rfl

/-- **Flow-induced time-lift** `z̲(t, x) = z(Φ_s^h(Φ_{-t}^h(x)))` transporting a function defined on
`Γ_h(s)` to `Γ_h(t)` along the discrete surface flow `Φh`. -/
def timeLift {E : Type*} (Φh : EvolvingSurfaceFlow) (s t : ℝ)
    (z : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  z (Φh.toFun s (Φh.invFun t x))

theorem timeLift_def {E : Type*} (Φh : EvolvingSurfaceFlow) (s t : ℝ)
    (z : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    timeLift Φh s t z x = z (Φh.toFun s (Φh.invFun t x)) := by rfl

@[simp]
theorem timeLift_apply {E : Type*} (Φh : EvolvingSurfaceFlow) (s t : ℝ)
    (z : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    timeLift Φh s t z x = z (Φh.toFun s (Φh.invFun t x)) := by rfl

/-- At `s = t`, `timeLift Φh t t z x = z x` for every `x ∈ Φh.surface t`. -/
theorem timeLift_self {E : Type*} (Φh : EvolvingSurfaceFlow) (t : ℝ)
    (z : (Fin 3 → ℝ) → E) {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t) :
    timeLift Φh t t z x = z x := by
  rw [timeLift_apply, Φh.right_inv t hx]

/-- **Nodal-expansion invariance under `timeLift`**: time-lifting `∑_j c_j(s) χ_j(s, ·)` from time
`s` to time `t` evaluates on `x ∈ Φh.surface t` to `∑_j c_j(s) χ_j(t, x)` with frozen nodal values
`c_j(s)`. -/
theorem timeLift_nodalScalarComb {J : Type*} [Fintype J]
    (Φh : EvolvingSurfaceFlow) (χ₀ : J → (Fin 3 → ℝ) → ℝ) (c : J → ℝ → ℝ)
    (s t : ℝ) {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t) :
    timeLift Φh s t (nodalScalarComb (transportedBasis Φh χ₀) c s) x =
      nodalScalarComb (transportedBasis Φh χ₀) (fun j _ ↦ c j s) t x := by
  simp only [timeLift_apply, nodalScalarComb_apply, transportedBasis_apply,
    Φh.left_inv s (Φh.inv_mem t hx)]

/-- **Vanishing material derivative of `timeLift`** (`∂_h^∘ z̲ = 0`): for any function `z` at frozen
source time `s`, `t ↦ timeLift Φh s t z` has zero material derivative on `Φh.surface t`. -/
theorem scalarMaterialDeriv_timeLift_eq_zero (Φh : EvolvingSurfaceFlow) (s : ℝ)
    (z : (Fin 3 → ℝ) → ℝ) {t : ℝ} {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface t) :
    scalarMaterialDeriv Φh (fun τ ↦ timeLift Φh s τ z) t x = 0 := by
  have hfn : (fun τ ↦ timeLift Φh s τ z) =
      fun τ ↦ flowPushforward Φh τ (fun x₀ ↦ z (Φh.toFun s x₀)) := by
    ext τ y; simp
  rw [hfn]
  exact scalarMaterialDeriv_flowPushforward_eq_zero Φh _ hx

/-- **Scalar time-discrete material derivative**
`∂_{h,τ}^∘ z^n (x) = Δt⁻¹ * (z^n(x) - (timeLift t_{n-1} t_n z^{n-1})(x))`. -/
def discreteTimeMaterialDeriv (Φh : EvolvingSurfaceFlow) (Δt : ℝ)
    (z : ℕ → (Fin 3 → ℝ) → ℝ) (n : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  Δt⁻¹ * (z n x -
    timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (z (n - 1)) x)

theorem discreteTimeMaterialDeriv_def (Φh : EvolvingSurfaceFlow) (Δt : ℝ)
    (z : ℕ → (Fin 3 → ℝ) → ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    discreteTimeMaterialDeriv Φh Δt z n x =
      Δt⁻¹ * (z n x -
        timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (z (n - 1)) x) := by rfl

/-- **Vector time-discrete material derivative**
`∂_{h,τ}^∘ w^n (x) = Δt⁻¹ • (w^n(x) - (timeLift t_{n-1} t_n w^{n-1})(x))`. -/
def discreteTimeMaterialDerivVec (Φh : EvolvingSurfaceFlow) (Δt : ℝ)
    (w : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (n : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Δt⁻¹ • (w n x -
    timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (w (n - 1)) x)

theorem discreteTimeMaterialDerivVec_def (Φh : EvolvingSurfaceFlow) (Δt : ℝ)
    (w : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (n : ℕ) (x : Fin 3 → ℝ) :
    discreteTimeMaterialDerivVec Φh Δt w n x =
      Δt⁻¹ • (w n x -
        timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (w (n - 1)) x) := by rfl

/-- **Fully discrete basis transport property (`∂_{h,τ}^∘ χ_j^n = 0`)**: every `transportedBasis`
sampled on `uniformTimeGrid Δt` has identically zero `discreteTimeMaterialDeriv` on
`Φh.surface (uniformTimeGrid Δt n)`. -/
theorem discreteTimeMaterialDeriv_transportedBasis_eq_zero {J : Type*}
    (Φh : EvolvingSurfaceFlow) (χ₀ : J → (Fin 3 → ℝ) → ℝ) (Δt : ℝ) (j : J) (n : ℕ)
    {x : Fin 3 → ℝ} (hx : x ∈ Φh.surface (uniformTimeGrid Δt n)) :
    discreteTimeMaterialDeriv Φh Δt
      (fun m ↦ transportedBasis Φh χ₀ j (uniformTimeGrid Δt m)) n x = 0 := by
  rw [discreteTimeMaterialDeriv_def, timeLift_apply, transportedBasis_apply, transportedBasis_apply,
    Φh.left_inv _ (Φh.inv_mem _ hx), sub_self, mul_zero]

/-- **Scalar backward-Euler step reconstruction**: when `Δt ≠ 0`,
`z̲^{n-1}(t_n, x) + Δt * ∂_{h,τ}^∘ z^n(x) = z^n(x)`. -/
theorem add_smul_discreteTimeMaterialDeriv (Φh : EvolvingSurfaceFlow) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (z : ℕ → (Fin 3 → ℝ) → ℝ) (n : ℕ) (x : Fin 3 → ℝ) :
    timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (z (n - 1)) x +
        Δt * discreteTimeMaterialDeriv Φh Δt z n x =
      z n x := by
  rw [discreteTimeMaterialDeriv_def, ← mul_assoc, mul_inv_cancel₀ hΔt, one_mul, add_sub_cancel]

/-- **Vector backward-Euler step reconstruction**: when `Δt ≠ 0`,
`w̲^{n-1}(t_n, x) + Δt • ∂_{h,τ}^∘ w^n(x) = w^n(x)`. -/
theorem add_smul_discreteTimeMaterialDerivVec (Φh : EvolvingSurfaceFlow) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (w : ℕ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (n : ℕ) (x : Fin 3 → ℝ) :
    timeLift Φh (uniformTimeGrid Δt (n - 1)) (uniformTimeGrid Δt n) (w (n - 1)) x +
        Δt • discreteTimeMaterialDerivVec Φh Δt w n x =
      w n x := by
  rw [discreteTimeMaterialDerivVec_def, smul_smul, mul_inv_cancel₀ hΔt, one_smul, add_sub_cancel]

end TimeDiscretization

/-! ### 3. Evolving-mass backward-Euler polarization and telescoping identities -/

section EvolvingMassEnergy

/-- **Evolving-mass backward-Euler three-term polarization identity**: for any pair of symmetric
bilinear forms `mPrev` (at `t_{n-1}`) and `mCurr` (at `t_n`), current state `uCurr`, previous state
`uPrev`, and time-lifted current state `uCurrLift` (at `t_{n-1}`),
`mCurr uCurr uCurr - mPrev uPrev uCurrLift = 2⁻¹ * (mCurr uCurr uCurr - mPrev uPrev uPrev) +
  2⁻¹ * mPrev (uCurrLift - uPrev) (uCurrLift - uPrev) +
  2⁻¹ * (mCurr uCurr uCurr - mPrev uCurrLift uCurrLift)`. -/
theorem evolvingMassStepIdentity {V₁ V₀ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₀] [Module ℝ V₀]
    (mCurr : V₁ →ₗ[ℝ] V₁ →ₗ[ℝ] ℝ) (mPrev : V₀ →ₗ[ℝ] V₀ →ₗ[ℝ] ℝ)
    (hsymm : ∀ a b : V₀, mPrev a b = mPrev b a)
    (uCurr : V₁) (uPrev uCurrLift : V₀) :
    mCurr uCurr uCurr - mPrev uPrev uCurrLift =
      (2 : ℝ)⁻¹ * (mCurr uCurr uCurr - mPrev uPrev uPrev) +
        (2 : ℝ)⁻¹ * mPrev (uCurrLift - uPrev) (uCurrLift - uPrev) +
        (2 : ℝ)⁻¹ * (mCurr uCurr uCurr - mPrev uCurrLift uCurrLift) := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [hsymm uCurrLift uPrev]
  ring

/-- **Finite-horizon telescoping sum for evolving-mass energies**:
`∑ k ∈ Finset.Icc 1 n, (E k - E (k - 1)) = E n - E 0`. -/
theorem evolvingMassTelescopeSum (E : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (E k - E (k - 1))) = E n - E 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = Insert.insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    simp

end EvolvingMassEnergy

end FiniteElement.EvolvingSpace

end

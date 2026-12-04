module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Two-Point Numerical Fluxes and Tadmor Entropy Framework

Reusable Layer 3 mathematical infrastructure for consistent, symmetric, entropy-conservative (EC),
and entropy-stable (ES) two-point numerical fluxes used in flux-differencing summation-by-parts
(SBP) and function-space summation-by-parts (FSBP) semi-discretizations of hyperbolic conservation
laws.

## Main declarations

* **Two-point numerical flux predicates and arithmetic mean**:
  `IsConsistentFlux`, `IsSymmetricFlux`, `arithmeticMeanFlux`, with consistency and symmetry
  lemmas `isConsistentFlux_arithmeticMeanFlux`, `isSymmetricFlux_arithmeticMeanFlux`.
* **Local consistency of consistent symmetric two-point fluxes**:
  `hasFDerivAt_left_eq_right_of_isSymmetricFlux`,
  `hasFDerivAt_diag_of_isConsistentFlux_isSymmetricFlux`,
  `hasFDerivAt_diag_right_of_isConsistentFlux_isSymmetricFlux`,
  `fderiv_left_eq_fderiv_right_of_isSymmetricFlux`,
  `two_smul_fderiv_left_eq_fderiv`, `two_smul_fderiv_right_eq_fderiv`,
  `two_smul_fderiv_eq_of_contDiffAt`, and chain-rule volume-accuracy corollaries
  `hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric`,
  `hasDerivAt_flux_comp_of_isConsistent_isSymmetric`,
  `deriv_two_smul_flux_right_eq_deriv`, `deriv_two_mul_flux_right_apply_eq_deriv`.
* **Tadmor flux potential, EC/ES fluxes, and interface entropy production**:
  `fluxPotential`, `IsEntropyConservativeFlux`, `entropyStableFlux`, `IsEntropyStableFlux`,
  `IsEntropyConservativeFlux.isEntropyStableFlux`, `entropyStableFlux_dotProduct_eq`,
  `entropyStableFlux_dotProduct_le_of_quad_nonneg`, `entropyStableFlux_dotProduct_le`,
  `isEntropyStableFlux_entropyStableFlux_of_quad_nonneg`, `isEntropyStableFlux_entropyStableFlux`,
  `interfaceEntropyProd`, `interfaceEntropyProd_eq`,
  `interfaceEntropyProd_eq_zero_of_isEntropyConservative`,
  `interfaceEntropyProd_entropyStableFlux_eq`,
  `interfaceEntropyProd_entropyStableFlux_nonpos_of_quad_nonneg`,
  `interfaceEntropyProd_entropyStableFlux_nonpos`,
  `interfaceEntropyProd_nonpos_of_isEntropyStable`.
* **Continuous entropy chain-rule helper**: `hasDerivAt_comp_of_gradient`.
* **Concrete inviscid Burgers' equation and non-vacuity/non-tautology witnesses**:
  `burgersFlux`, `burgersEntropy`, `burgersEntropyFlux`, `burgersECFlux`, `fluxPotential_burgers`,
  `isEntropyConservativeFlux_burgersECFlux`,
  `not_isEntropyConservativeFlux_burgers_arithmeticMean`,
  `isEntropyStableFlux_burgers_rusanov`, `not_isEntropyStableFlux_burgers_negDiss`,
  `not_isConsistentFlux_burgers_zero`, `not_isSymmetricFlux_leftState`,
  `hasFDerivAt_burgersEntropy`, `fderiv_burgersEntropy`.
-/

@[expose] public section

open scoped Topology Matrix

namespace NumericalAnalysis.SummationByParts

/-! ### Two-Point Numerical Flux Predicates -/

section TwoPointPredicates

variable {α β : Type*}

/-- A two-point numerical flux `fNum` is consistent with the physical flux `f` on the admissible
state set `Ω` if `fNum u u = f u` for every `u ∈ Ω`. -/
def IsConsistentFlux (Ω : Set α) (f : α → β) (fNum : α → α → β) : Prop :=
  ∀ u ∈ Ω, fNum u u = f u

theorem isConsistentFlux_def (Ω : Set α) (f : α → β) (fNum : α → α → β) :
    IsConsistentFlux Ω f fNum = ∀ u ∈ Ω, fNum u u = f u := rfl

@[simp, grind =]
theorem isConsistentFlux_iff (Ω : Set α) (f : α → β) (fNum : α → α → β) :
    IsConsistentFlux Ω f fNum ↔ ∀ u ∈ Ω, fNum u u = f u := Iff.rfl

theorem IsConsistentFlux.apply {Ω : Set α} {f : α → β} {fNum : α → α → β}
    (h : IsConsistentFlux Ω f fNum) {u : α} (hu : u ∈ Ω) : fNum u u = f u :=
  h u hu

/-- Consistency of a two-point numerical flux is preserved under shrinking the admissible state
set. -/
theorem IsConsistentFlux.mono {Ω Ω' : Set α} {f : α → β} {fNum : α → α → β}
    (h : IsConsistentFlux Ω f fNum) (hsub : Ω' ⊆ Ω) : IsConsistentFlux Ω' f fNum :=
  fun u hu ↦ h u (hsub hu)

/-- A two-point numerical flux `fNum` is symmetric on the admissible state set `Ω` if
`fNum u v = fNum v u` for all `u, v ∈ Ω`. -/
def IsSymmetricFlux (Ω : Set α) (fNum : α → α → β) : Prop :=
  ∀ u ∈ Ω, ∀ v ∈ Ω, fNum u v = fNum v u

theorem isSymmetricFlux_def (Ω : Set α) (fNum : α → α → β) :
    IsSymmetricFlux Ω fNum = ∀ u ∈ Ω, ∀ v ∈ Ω, fNum u v = fNum v u := rfl

@[simp, grind =]
theorem isSymmetricFlux_iff (Ω : Set α) (fNum : α → α → β) :
    IsSymmetricFlux Ω fNum ↔ ∀ u ∈ Ω, ∀ v ∈ Ω, fNum u v = fNum v u := Iff.rfl

theorem IsSymmetricFlux.apply {Ω : Set α} {fNum : α → α → β}
    (h : IsSymmetricFlux Ω fNum) {u v : α} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    fNum u v = fNum v u :=
  h u hu v hv

/-- Symmetry of a two-point numerical flux is preserved under shrinking the admissible state
set. -/
theorem IsSymmetricFlux.mono {Ω Ω' : Set α} {fNum : α → α → β}
    (h : IsSymmetricFlux Ω fNum) (hsub : Ω' ⊆ Ω) : IsSymmetricFlux Ω' fNum :=
  fun u hu v hv ↦ h u (hsub hu) v (hsub hv)

end TwoPointPredicates

section ArithmeticMean

variable {α β : Type*} [AddCommMonoid β] [Module ℝ β]

/-- The arithmetic-mean two-point numerical flux `(2⁻¹ : ℝ) • (f u + f v)` associated with a
physical flux `f`. -/
noncomputable def arithmeticMeanFlux (f : α → β) (u v : α) : β :=
  (2⁻¹ : ℝ) • (f u + f v)

theorem arithmeticMeanFlux_def (f : α → β) :
    arithmeticMeanFlux f = fun u v ↦ (2⁻¹ : ℝ) • (f u + f v) := rfl

@[simp, grind =]
theorem arithmeticMeanFlux_apply (f : α → β) (u v : α) :
    arithmeticMeanFlux f u v = (2⁻¹ : ℝ) • (f u + f v) := rfl

/-- The arithmetic-mean two-point flux is consistent with `f` on any state set `Ω`. -/
theorem isConsistentFlux_arithmeticMeanFlux (Ω : Set α) (f : α → β) :
    IsConsistentFlux Ω f (arithmeticMeanFlux f) := by
  intro u _
  rw [arithmeticMeanFlux_apply, ← two_smul ℝ (f u), smul_smul]
  norm_num

/-- The arithmetic-mean two-point flux is symmetric on any state set `Ω`. -/
theorem isSymmetricFlux_arithmeticMeanFlux (Ω : Set α) (f : α → β) :
    IsSymmetricFlux Ω (arithmeticMeanFlux f) := by
  intro u _ v _
  rw [arithmeticMeanFlux_apply, arithmeticMeanFlux_apply, add_comm]

end ArithmeticMean

/-! ### Local Consistency of Consistent Symmetric Two-Point Fluxes -/

section LocalConsistency

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma hasFDerivAt_left_of_hasFDerivAt_uncurry {fNum : E → E → F} {u : E}
    {L : (E × E) →L[ℝ] F} (hL : HasFDerivAt (Function.uncurry fNum) L (u, u)) :
    HasFDerivAt (fun a ↦ fNum a u) (L.comp (.inl ℝ E E)) u := by
  have hpair : HasFDerivAt (fun a : E ↦ (a, u)) (.inl ℝ E E) u := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) u u)
    have hEq : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E) = .inl ℝ E E := by
      ext v <;> rfl
    rwa [hEq] at h
  exact HasFDerivAt.comp u (g := Function.uncurry fNum) (f := fun a : E ↦ (a, u)) hL hpair

private lemma hasFDerivAt_right_of_hasFDerivAt_uncurry {fNum : E → E → F} {u : E}
    {L : (E × E) →L[ℝ] F} (hL : HasFDerivAt (Function.uncurry fNum) L (u, u)) :
    HasFDerivAt (fun b ↦ fNum u b) (L.comp (.inr ℝ E E)) u := by
  have hpair : HasFDerivAt (fun b : E ↦ (u, b)) (.inr ℝ E E) u := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) u u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)
    have hEq : (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E) = .inr ℝ E E := by
      ext v <;> rfl
    rwa [hEq] at h
  exact HasFDerivAt.comp u (g := Function.uncurry fNum) (f := fun b : E ↦ (u, b)) hL hpair

/-- For a symmetric two-point flux `fNum` differentiable at the diagonal point `(u, u)` inside a
neighborhood `Ω ∈ 𝓝 u`, its two partial Fréchet derivatives at `(u, u)` coincide. -/
theorem hasFDerivAt_left_eq_right_of_isSymmetricFlux {Ω : Set E} {fNum : E → E → F} {u : E}
    {L : (E × E) →L[ℝ] F} (hΩ : Ω ∈ 𝓝 u) (hsym : IsSymmetricFlux Ω fNum)
    (hL : HasFDerivAt (Function.uncurry fNum) L (u, u)) :
    L.comp (.inl ℝ E E) = L.comp (.inr ℝ E E) := by
  have hu : u ∈ Ω := mem_of_mem_nhds hΩ
  have h1 : HasFDerivAt (fun a ↦ fNum a u) (L.comp (.inl ℝ E E)) u :=
    hasFDerivAt_left_of_hasFDerivAt_uncurry hL
  have h2 : HasFDerivAt (fun b ↦ fNum u b) (L.comp (.inr ℝ E E)) u :=
    hasFDerivAt_right_of_hasFDerivAt_uncurry hL
  have heq : (fun a ↦ fNum a u) =ᶠ[𝓝 u] (fun b ↦ fNum u b) :=
    Filter.eventually_of_mem hΩ fun v hv ↦ hsym.apply hv hu
  exact h1.unique (h2.congr_of_eventuallyEq heq)

/-- Local consistency of a consistent symmetric two-point flux: if `fNum` has Fréchet
derivative `L` at `(u, u)` inside `Ω ∈ 𝓝 u`, then `f` has Fréchet derivative
`2 • L ∘ inl` at `u`. -/
theorem hasFDerivAt_diag_of_isConsistentFlux_isSymmetricFlux {Ω : Set E} {f : E → F}
    {fNum : E → E → F} {u : E} {L : (E × E) →L[ℝ] F} (hΩ : Ω ∈ 𝓝 u)
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hL : HasFDerivAt (Function.uncurry fNum) L (u, u)) :
    HasFDerivAt f ((2 : ℝ) • L.comp (.inl ℝ E E)) u := by
  have hdiag : HasFDerivAt (fun v ↦ fNum v v)
      (L.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) u :=
    HasFDerivAt.comp u (g := Function.uncurry fNum) (f := fun v : E ↦ (v, v)) hL
      ((hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u))
  have hsym_eq : L.comp (.inl ℝ E E) = L.comp (.inr ℝ E E) :=
    hasFDerivAt_left_eq_right_of_isSymmetricFlux hΩ hsym hL
  have hmap : L.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) =
      (2 : ℝ) • L.comp (.inl ℝ E E) := by
    ext v
    have hsplit : (v, v) = (v, (0 : E)) + ((0 : E), v) := by simp
    calc
      L.comp ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) v
          = L ((v, (0 : E)) + ((0 : E), v)) := by rw [← hsplit]; rfl
      _ = L.comp (.inl ℝ E E) v + L.comp (.inr ℝ E E) v := by
            rw [map_add]; rfl
      _ = L.comp (.inl ℝ E E) v + L.comp (.inl ℝ E E) v := by rw [← hsym_eq]
      _ = ((2 : ℝ) • L.comp (.inl ℝ E E)) v := by rw [smul_apply, two_smul]
  rw [hmap] at hdiag
  have heq : f =ᶠ[𝓝 u] fun v ↦ fNum v v :=
    Filter.eventually_of_mem hΩ fun v hv ↦ (hcons.apply hv).symm
  exact hdiag.congr_of_eventuallyEq heq

/-- Right-argument form of local consistency: under the hypotheses of
`hasFDerivAt_diag_of_isConsistentFlux_isSymmetricFlux`, `f` has Fréchet derivative
`2 • L ∘ inr` at `u`. -/
theorem hasFDerivAt_diag_right_of_isConsistentFlux_isSymmetricFlux {Ω : Set E} {f : E → F}
    {fNum : E → E → F} {u : E} {L : (E × E) →L[ℝ] F} (hΩ : Ω ∈ 𝓝 u)
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hL : HasFDerivAt (Function.uncurry fNum) L (u, u)) :
    HasFDerivAt f ((2 : ℝ) • L.comp (.inr ℝ E E)) u := by
  rw [← hasFDerivAt_left_eq_right_of_isSymmetricFlux hΩ hsym hL]
  exact hasFDerivAt_diag_of_isConsistentFlux_isSymmetricFlux hΩ hcons hsym hL

/-- For a symmetric two-point flux differentiable at `(u, u)` inside `Ω ∈ 𝓝 u`, the first- and
second-argument Fréchet derivatives coincide at `(u, u)`. -/
theorem fderiv_left_eq_fderiv_right_of_isSymmetricFlux {Ω : Set E} {fNum : E → E → F} {u : E}
    (hΩ : Ω ∈ 𝓝 u) (hsym : IsSymmetricFlux Ω fNum)
    (hd : DifferentiableAt ℝ (Function.uncurry fNum) (u, u)) :
    fderiv ℝ (fun a ↦ fNum a u) u = fderiv ℝ (fun b ↦ fNum u b) u := by
  have hL := hd.hasFDerivAt
  rw [(hasFDerivAt_left_of_hasFDerivAt_uncurry hL).fderiv,
    (hasFDerivAt_right_of_hasFDerivAt_uncurry hL).fderiv]
  exact hasFDerivAt_left_eq_right_of_isSymmetricFlux hΩ hsym hL

/-- For a consistent symmetric two-point flux differentiable at `(u, u)` inside `Ω ∈ 𝓝 u`,
twice its first-argument Fréchet derivative equals the Fréchet derivative of `f`. -/
theorem two_smul_fderiv_left_eq_fderiv {Ω : Set E} {f : E → F} {fNum : E → E → F} {u : E}
    (hΩ : Ω ∈ 𝓝 u) (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hd : DifferentiableAt ℝ (Function.uncurry fNum) (u, u)) :
    (2 : ℝ) • fderiv ℝ (fun a ↦ fNum a u) u = fderiv ℝ f u := by
  have hL := hd.hasFDerivAt
  rw [(hasFDerivAt_left_of_hasFDerivAt_uncurry hL).fderiv,
    (hasFDerivAt_diag_of_isConsistentFlux_isSymmetricFlux hΩ hcons hsym hL).fderiv]

/-- For a consistent symmetric two-point flux differentiable at `(u, u)` inside `Ω ∈ 𝓝 u`,
twice its second-argument Fréchet derivative equals the Fréchet derivative of `f`. -/
theorem two_smul_fderiv_right_eq_fderiv {Ω : Set E} {f : E → F} {fNum : E → E → F} {u : E}
    (hΩ : Ω ∈ 𝓝 u) (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hd : DifferentiableAt ℝ (Function.uncurry fNum) (u, u)) :
    (2 : ℝ) • fderiv ℝ (fun b ↦ fNum u b) u = fderiv ℝ f u := by
  rw [← fderiv_left_eq_fderiv_right_of_isSymmetricFlux hΩ hsym hd]
  exact two_smul_fderiv_left_eq_fderiv hΩ hcons hsym hd

/-- Local consistency of a consistent symmetric two-point flux that is continuously
differentiable (`C¹`) in a neighborhood of `(u, u)`: `2 ∂₁ fNum(u, u) = f'(u)` and
`2 ∂₂ fNum(u, u) = f'(u)`. -/
theorem two_smul_fderiv_eq_of_contDiffAt {Ω : Set E} {f : E → F} {fNum : E → E → F} {u : E}
    (hΩ : Ω ∈ 𝓝 u) (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hc : ContDiffAt ℝ 1 (Function.uncurry fNum) (u, u)) :
    (2 : ℝ) • fderiv ℝ (fun a ↦ fNum a u) u = fderiv ℝ f u ∧
      (2 : ℝ) • fderiv ℝ (fun b ↦ fNum u b) u = fderiv ℝ f u :=
  ⟨two_smul_fderiv_left_eq_fderiv hΩ hcons hsym hc.differentiableAt_one,
    two_smul_fderiv_right_eq_fderiv hΩ hcons hsym hc.differentiableAt_one⟩

/-- Chain-rule identity for flux-differencing volume accuracy: along a differentiable curve
`uPath : ℝ → E`, the function `ξ ↦ 2 • fNum (uPath x) (uPath ξ)` has derivative
`fderiv ℝ f (uPath x) u'` at `x`. -/
theorem hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric {Ω : Set E} {f : E → F}
    {fNum : E → E → F} {uPath : ℝ → E} {u' : E} {x : ℝ} {L : (E × E) →L[ℝ] F}
    (hu : HasDerivAt uPath u' x) (hΩ : Ω ∈ 𝓝 (uPath x))
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hL : HasFDerivAt (Function.uncurry fNum) L (uPath x, uPath x)) :
    HasDerivAt (fun ξ ↦ (2 : ℝ) • fNum (uPath x) (uPath ξ))
      (fderiv ℝ f (uPath x) u') x := by
  have hf : HasFDerivAt f ((2 : ℝ) • L.comp (.inr ℝ E E)) (uPath x) :=
    hasFDerivAt_diag_right_of_isConsistentFlux_isSymmetricFlux hΩ hcons hsym hL
  have hr : HasFDerivAt (fun b ↦ (2 : ℝ) • fNum (uPath x) b)
      ((2 : ℝ) • L.comp (.inr ℝ E E)) (uPath x) :=
    (hasFDerivAt_right_of_hasFDerivAt_uncurry hL).const_smul (2 : ℝ)
  rw [hf.fderiv]
  exact hr.comp_hasDerivAt x hu

/-- Along a differentiable curve `uPath : ℝ → E`, the composed flux `ξ ↦ f (uPath ξ)` has
derivative `fderiv ℝ f (uPath x) u'` at `x` whenever a consistent symmetric two-point flux
`fNum` is differentiable at `(uPath x, uPath x)`. -/
theorem hasDerivAt_flux_comp_of_isConsistent_isSymmetric {Ω : Set E} {f : E → F}
    {fNum : E → E → F} {uPath : ℝ → E} {u' : E} {x : ℝ} {L : (E × E) →L[ℝ] F}
    (hu : HasDerivAt uPath u' x) (hΩ : Ω ∈ 𝓝 (uPath x))
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hL : HasFDerivAt (Function.uncurry fNum) L (uPath x, uPath x)) :
    HasDerivAt (fun ξ ↦ f (uPath ξ)) (fderiv ℝ f (uPath x) u') x := by
  have hf : HasFDerivAt f ((2 : ℝ) • L.comp (.inr ℝ E E)) (uPath x) :=
    hasFDerivAt_diag_right_of_isConsistentFlux_isSymmetricFlux hΩ hcons hsym hL
  rw [hf.fderiv]
  exact hf.comp_hasDerivAt x hu

/-- Equality of `deriv` for `ξ ↦ 2 • fNum (uPath x) (uPath ξ)` and `ξ ↦ f (uPath ξ)`
at `x`. -/
theorem deriv_two_smul_flux_right_eq_deriv {Ω : Set E} {f : E → F}
    {fNum : E → E → F} {uPath : ℝ → E} {x : ℝ}
    (hu : DifferentiableAt ℝ uPath x) (hΩ : Ω ∈ 𝓝 (uPath x))
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hd : DifferentiableAt ℝ (Function.uncurry fNum) (uPath x, uPath x)) :
    deriv (fun ξ ↦ (2 : ℝ) • fNum (uPath x) (uPath ξ)) x =
      deriv (fun ξ ↦ f (uPath ξ)) x := by
  have h1 := hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
    hu.hasDerivAt hΩ hcons hsym hd.hasFDerivAt
  have h2 := hasDerivAt_flux_comp_of_isConsistent_isSymmetric
    hu.hasDerivAt hΩ hcons hsym hd.hasFDerivAt
  rw [h1.deriv, h2.deriv]

/-- Componentwise equality of `deriv` for systems on `Fin m → ℝ`:
`deriv (fun ξ ↦ 2 * fNum (uPath x) (uPath ξ) c) x = deriv (fun ξ ↦ f (uPath ξ) c) x`. -/
theorem deriv_two_mul_flux_right_apply_eq_deriv {m : ℕ} {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    {fNum : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {uPath : ℝ → Fin m → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ uPath x) (hΩ : Ω ∈ 𝓝 (uPath x))
    (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hd : DifferentiableAt ℝ (Function.uncurry fNum) (uPath x, uPath x)) (c : Fin m) :
    deriv (fun ξ ↦ 2 * fNum (uPath x) (uPath ξ) c) x = deriv (fun ξ ↦ f (uPath ξ) c) x := by
  have h1 : HasDerivAt (fun ξ ↦ 2 * fNum (uPath x) (uPath ξ) c)
      (fderiv ℝ f (uPath x) (deriv uPath x) c) x := by
    have hvec := hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric
      hu.hasDerivAt hΩ hcons hsym hd.hasFDerivAt
    simpa only [Pi.smul_apply, smul_eq_mul] using hasDerivAt_pi.mp hvec c
  have h2 : HasDerivAt (fun ξ ↦ f (uPath ξ) c)
      (fderiv ℝ f (uPath x) (deriv uPath x) c) x :=
    hasDerivAt_pi.mp
      (hasDerivAt_flux_comp_of_isConsistent_isSymmetric
        hu.hasDerivAt hΩ hcons hsym hd.hasFDerivAt) c
  rw [h1.deriv, h2.deriv]

end LocalConsistency

/-! ### Tadmor Flux Potential, Entropy-Conservative, and Entropy-Stable Fluxes -/

section TadmorEntropy

variable {m : ℕ}

/-- The Tadmor flux potential `ψ(u) = w(u) ⬝ᵥ f(u) - F(u)` associated with a physical flux `f`,
entropy flux `F`, and entropy-variable map `w`. -/
def fluxPotential (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin m → ℝ) : ℝ :=
  w u ⬝ᵥ f u - F u

theorem fluxPotential_def (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) :
    fluxPotential f F w = fun u ↦ w u ⬝ᵥ f u - F u := rfl

@[simp, grind =]
theorem fluxPotential_apply (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin m → ℝ) :
    fluxPotential f F w u = w u ⬝ᵥ f u - F u := rfl

/-- Boundary reduction identity `ψ(u) - w(u) ⬝ᵥ f(u) = -F(u)`. -/
theorem fluxPotential_sub_dotProduct (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin m → ℝ) :
    fluxPotential f F w u - w u ⬝ᵥ f u = -F u := by
  rw [fluxPotential_apply]
  ring

/-- Rearranged flux-potential identity `w(u) ⬝ᵥ f(u) - ψ(u) = F(u)`. -/
theorem dotProduct_sub_fluxPotential (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ)) (u : Fin m → ℝ) :
    w u ⬝ᵥ f u - fluxPotential f F w u = F u := by
  rw [fluxPotential_apply]
  ring

/-- A two-point numerical flux `fEC` is entropy-conservative (EC) in the sense of Tadmor on `Ω` if
it is consistent with `f`, symmetric on `Ω`, and satisfies
`(w u - w v) ⬝ᵥ fEC u v = ψ(u) - ψ(v)` for all `u, v ∈ Ω`. -/
def IsEntropyConservativeFlux (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  IsConsistentFlux Ω f fEC ∧ IsSymmetricFlux Ω fEC ∧
    ∀ u ∈ Ω, ∀ v ∈ Ω,
      (w u - w v) ⬝ᵥ fEC u v = fluxPotential f F w u - fluxPotential f F w v

theorem isEntropyConservativeFlux_def (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsEntropyConservativeFlux Ω f F w fEC =
      (IsConsistentFlux Ω f fEC ∧ IsSymmetricFlux Ω fEC ∧
        ∀ u ∈ Ω, ∀ v ∈ Ω,
          (w u - w v) ⬝ᵥ fEC u v = fluxPotential f F w u - fluxPotential f F w v) := rfl

@[simp, grind =]
theorem isEntropyConservativeFlux_iff (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsEntropyConservativeFlux Ω f F w fEC ↔
      IsConsistentFlux Ω f fEC ∧ IsSymmetricFlux Ω fEC ∧
        ∀ u ∈ Ω, ∀ v ∈ Ω,
          (w u - w v) ⬝ᵥ fEC u v = fluxPotential f F w u - fluxPotential f F w v := Iff.rfl

theorem IsEntropyConservativeFlux.isConsistent {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) : IsConsistentFlux Ω f fEC :=
  h.1

theorem IsEntropyConservativeFlux.isSymmetric {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) : IsSymmetricFlux Ω fEC :=
  h.2.1

theorem IsEntropyConservativeFlux.tadmor_eq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) {u v : Fin m → ℝ}
    (hu : u ∈ Ω) (hv : v ∈ Ω) :
    (w u - w v) ⬝ᵥ fEC u v = fluxPotential f F w u - fluxPotential f F w v :=
  h.2.2 u hu v hv

/-- Swapped-jump form of Tadmor's entropy-conservation identity:
`(w uR - w uL) ⬝ᵥ fEC uL uR = ψ(uR) - ψ(uL)`. -/
theorem IsEntropyConservativeFlux.tadmor_eq_right_sub_left {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (w uR - w uL) ⬝ᵥ fEC uL uR = fluxPotential f F w uR - fluxPotential f F w uL := by
  have h1 := h.tadmor_eq huL huR
  have hneg : w uR - w uL = -(w uL - w uR) := by abel
  rw [hneg, neg_dotProduct, h1]
  ring

/-- Entropy conservation is preserved under shrinking the admissible state set. -/
theorem IsEntropyConservativeFlux.mono {Ω Ω' : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) (hsub : Ω' ⊆ Ω) :
    IsEntropyConservativeFlux Ω' f F w fEC :=
  ⟨h.isConsistent.mono hsub, h.isSymmetric.mono hsub,
    fun _ hu _ hv ↦ h.tadmor_eq (hsub hu) (hsub hv)⟩

/-- Matrix-dissipation entropy-stable numerical flux built from a base flux `fEC`, entropy
variables `w`, and dissipation matrix `Λ`:
`fES(uL, uR) = fEC(uL, uR) - (2⁻¹ : ℝ) • (Λ(uL, uR) *ᵥ (w uR - w uL))`. -/
noncomputable def entropyStableFlux (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (uL uR : Fin m → ℝ) : Fin m → ℝ :=
  fEC uL uR - (2⁻¹ : ℝ) • (Λ uL uR *ᵥ (w uR - w uL))

theorem entropyStableFlux_def (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) :
    entropyStableFlux w fEC Λ =
      fun uL uR ↦ fEC uL uR - (2⁻¹ : ℝ) • (Λ uL uR *ᵥ (w uR - w uL)) := rfl

@[simp, grind =]
theorem entropyStableFlux_apply (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (uL uR : Fin m → ℝ) :
    entropyStableFlux w fEC Λ uL uR =
      fEC uL uR - (2⁻¹ : ℝ) • (Λ uL uR *ᵥ (w uR - w uL)) := rfl

/-- On equal states, the matrix dissipation vanishes and `entropyStableFlux` reduces to `fEC`. -/
theorem entropyStableFlux_self (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m → ℝ) :
    entropyStableFlux w fEC Λ u u = fEC u u := by
  simp [entropyStableFlux_apply]

/-- Adding matrix entropy dissipation preserves consistency of the underlying two-point flux. -/
theorem isConsistentFlux_entropyStableFlux {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hcons : IsConsistentFlux Ω f fEC) :
    IsConsistentFlux Ω f (entropyStableFlux w fEC Λ) := by
  intro u hu
  rw [entropyStableFlux_self, hcons.apply hu]

/-- A two-point numerical flux `fES` is entropy-stable (ES) on `Ω` if it is consistent with `f`
and satisfies Tadmor's entropy inequality
`(w uR - w uL) ⬝ᵥ fES uL uR ≤ ψ(uR) - ψ(uL)` for all `uL, uR ∈ Ω`. -/
def IsEntropyStableFlux (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) : Prop :=
  IsConsistentFlux Ω f fES ∧
    ∀ uL ∈ Ω, ∀ uR ∈ Ω,
      (w uR - w uL) ⬝ᵥ fES uL uR ≤ fluxPotential f F w uR - fluxPotential f F w uL

theorem isEntropyStableFlux_def (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsEntropyStableFlux Ω f F w fES =
      (IsConsistentFlux Ω f fES ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (w uR - w uL) ⬝ᵥ fES uL uR ≤ fluxPotential f F w uR - fluxPotential f F w uL) := rfl

@[simp, grind =]
theorem isEntropyStableFlux_iff (Ω : Set (Fin m → ℝ))
    (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    IsEntropyStableFlux Ω f F w fES ↔
      IsConsistentFlux Ω f fES ∧
        ∀ uL ∈ Ω, ∀ uR ∈ Ω,
          (w uR - w uL) ⬝ᵥ fES uL uR ≤
            fluxPotential f F w uR - fluxPotential f F w uL := Iff.rfl

theorem IsEntropyStableFlux.isConsistent {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyStableFlux Ω f F w fES) : IsConsistentFlux Ω f fES :=
  h.1

theorem IsEntropyStableFlux.entropy_ineq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyStableFlux Ω f F w fES) {uL uR : Fin m → ℝ}
    (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (w uR - w uL) ⬝ᵥ fES uL uR ≤ fluxPotential f F w uR - fluxPotential f F w uL :=
  h.2 uL huL uR huR

/-- Entropy stability is preserved under shrinking the admissible state set. -/
theorem IsEntropyStableFlux.mono {Ω Ω' : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fES : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyStableFlux Ω f F w fES) (hsub : Ω' ⊆ Ω) :
    IsEntropyStableFlux Ω' f F w fES :=
  ⟨h.isConsistent.mono hsub, fun _ huL _ huR ↦ h.entropy_ineq (hsub huL) (hsub huR)⟩

/-- Every entropy-conservative two-point flux is entropy-stable. -/
theorem IsEntropyConservativeFlux.isEntropyStableFlux {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (h : IsEntropyConservativeFlux Ω f F w fEC) :
    IsEntropyStableFlux Ω f F w fEC :=
  ⟨h.isConsistent, fun _ huL _ huR ↦ (h.tadmor_eq_right_sub_left huL huR).le⟩

/-- Exact entropy contraction identity for a matrix-dissipation flux `entropyStableFlux w fEC Λ`
built from an entropy-conservative flux `fEC`. -/
theorem entropyStableFlux_dotProduct_eq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    (w uR - w uL) ⬝ᵥ entropyStableFlux w fEC Λ uL uR =
      (fluxPotential f F w uR - fluxPotential f F w uL) -
        (2⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))) := by
  rw [entropyStableFlux_apply, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hEC.tadmor_eq_right_sub_left huL huR]

/-- Entropy inequality for `entropyStableFlux w fEC Λ` when the quadratic form of `Λ uL uR` is
nonnegative on the entropy-variable jump `w uR - w uL`. -/
theorem entropyStableFlux_dotProduct_le_of_quad_nonneg {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hΛ : 0 ≤ (w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))) :
    (w uR - w uL) ⬝ᵥ entropyStableFlux w fEC Λ uL uR ≤
      fluxPotential f F w uR - fluxPotential f F w uL := by
  rw [entropyStableFlux_dotProduct_eq Λ hEC huL huR]
  linarith

/-- Entropy inequality for `entropyStableFlux w fEC Λ` when `Λ uL uR` is positive semidefinite. -/
theorem entropyStableFlux_dotProduct_le {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hΛ : (Λ uL uR).PosSemidef) :
    (w uR - w uL) ⬝ᵥ entropyStableFlux w fEC Λ uL uR ≤
      fluxPotential f F w uR - fluxPotential f F w uL := by
  refine entropyStableFlux_dotProduct_le_of_quad_nonneg hEC huL huR ?_
  simpa using hΛ.dotProduct_mulVec_nonneg (w uR - w uL)

/-- An EC flux augmented with any dissipation matrix `Λ` having nonnegative quadratic form on all
state pairs in `Ω` is entropy-stable on `Ω`. -/
theorem isEntropyStableFlux_entropyStableFlux_of_quad_nonneg {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (hΛ : ∀ uL ∈ Ω, ∀ uR ∈ Ω, ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (Λ uL uR *ᵥ v)) :
    IsEntropyStableFlux Ω f F w (entropyStableFlux w fEC Λ) :=
  ⟨isConsistentFlux_entropyStableFlux Λ hEC.isConsistent,
    fun uL huL uR huR ↦
      entropyStableFlux_dotProduct_le_of_quad_nonneg hEC huL huR
        (hΛ uL huL uR huR (w uR - w uL))⟩

/-- An EC flux augmented with a positive semidefinite dissipation matrix `Λ` on `Ω` is
entropy-stable on `Ω`. -/
theorem isEntropyStableFlux_entropyStableFlux {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (hΛ : ∀ uL ∈ Ω, ∀ uR ∈ Ω, (Λ uL uR).PosSemidef) :
    IsEntropyStableFlux Ω f F w (entropyStableFlux w fEC Λ) :=
  ⟨isConsistentFlux_entropyStableFlux Λ hEC.isConsistent,
    fun uL huL uR huR ↦ entropyStableFlux_dotProduct_le hEC huL huR (hΛ uL huL uR huR)⟩

/-! ### Interface Entropy Production -/

/-- Interface entropy production `σ(uL, uR) = (ψ(uL) - w(uL) ⬝ᵥ fSurf(uL, uR)) -
(ψ(uR) - w(uR) ⬝ᵥ fSurf(uL, uR))` contributed by coupling two elements through a common surface
flux `fSurf`. -/
def interfaceEntropyProd (f : (Fin m → ℝ) → (Fin m → ℝ)) (F : (Fin m → ℝ) → ℝ)
    (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (uL uR : Fin m → ℝ) : ℝ :=
  (fluxPotential f F w uL - w uL ⬝ᵥ fSurf uL uR) -
    (fluxPotential f F w uR - w uR ⬝ᵥ fSurf uL uR)

theorem interfaceEntropyProd_def (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) :
    interfaceEntropyProd f F w fSurf =
      fun uL uR ↦ (fluxPotential f F w uL - w uL ⬝ᵥ fSurf uL uR) -
        (fluxPotential f F w uR - w uR ⬝ᵥ fSurf uL uR) := rfl

@[simp, grind =]
theorem interfaceEntropyProd_apply (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (uL uR : Fin m → ℝ) :
    interfaceEntropyProd f F w fSurf uL uR =
      (fluxPotential f F w uL - w uL ⬝ᵥ fSurf uL uR) -
        (fluxPotential f F w uR - w uR ⬝ᵥ fSurf uL uR) := rfl

/-- Jump representation of interface entropy production:
`σ(uL, uR) = (ψ(uL) - ψ(uR)) - (w(uL) - w(uR)) ⬝ᵥ fSurf(uL, uR)`. -/
theorem interfaceEntropyProd_eq (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ))
    (uL uR : Fin m → ℝ) :
    interfaceEntropyProd f F w fSurf uL uR =
      (fluxPotential f F w uL - fluxPotential f F w uR) -
        (w uL - w uR) ⬝ᵥ fSurf uL uR := by
  rw [interfaceEntropyProd_apply, sub_dotProduct]
  ring

/-- An entropy-conservative surface flux produces zero interface entropy production. -/
theorem interfaceEntropyProd_eq_zero_of_isEntropyConservative {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F w fSurf)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    interfaceEntropyProd f F w fSurf uL uR = 0 := by
  rw [interfaceEntropyProd_eq, hEC.tadmor_eq huL huR, sub_self]

/-- Exact interface entropy dissipation formula for a matrix-dissipation flux
`entropyStableFlux w fEC Λ`:
`σ(uL, uR) = -(2⁻¹ * ((w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))))`. -/
theorem interfaceEntropyProd_entropyStableFlux_eq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    interfaceEntropyProd f F w (entropyStableFlux w fEC Λ) uL uR =
      -((2⁻¹ : ℝ) * ((w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL)))) := by
  have h1 := entropyStableFlux_dotProduct_eq Λ hEC huL huR
  rw [interfaceEntropyProd_apply]
  have hsub : (w uR - w uL) ⬝ᵥ entropyStableFlux w fEC Λ uL uR =
      w uR ⬝ᵥ entropyStableFlux w fEC Λ uL uR - w uL ⬝ᵥ entropyStableFlux w fEC Λ uL uR :=
    sub_dotProduct (w uR) (w uL) _
  linarith

/-- Interface entropy production of `entropyStableFlux w fEC Λ` is nonpositive whenever the
quadratic form of `Λ uL uR` is nonnegative on `w uR - w uL`. -/
theorem interfaceEntropyProd_entropyStableFlux_nonpos_of_quad_nonneg {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hΛ : 0 ≤ (w uR - w uL) ⬝ᵥ (Λ uL uR *ᵥ (w uR - w uL))) :
    interfaceEntropyProd f F w (entropyStableFlux w fEC Λ) uL uR ≤ 0 := by
  rw [interfaceEntropyProd_entropyStableFlux_eq Λ hEC huL huR]
  linarith

/-- Interface entropy production of `entropyStableFlux w fEC Λ` is nonpositive for any positive
semidefinite dissipation matrix `Λ uL uR`. -/
theorem interfaceEntropyProd_entropyStableFlux_nonpos {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {Λ : (Fin m → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω)
    (hΛ : (Λ uL uR).PosSemidef) :
    interfaceEntropyProd f F w (entropyStableFlux w fEC Λ) uL uR ≤ 0 := by
  refine interfaceEntropyProd_entropyStableFlux_nonpos_of_quad_nonneg hEC huL huR ?_
  simpa using hΛ.dotProduct_mulVec_nonneg (w uR - w uL)

/-- Any entropy-stable surface flux has nonpositive interface entropy production. -/
theorem interfaceEntropyProd_nonpos_of_isEntropyStable {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fSurf : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hES : IsEntropyStableFlux Ω f F w fSurf)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    interfaceEntropyProd f F w fSurf uL uR ≤ 0 := by
  have hineq := hES.entropy_ineq huL huR
  rw [interfaceEntropyProd_apply]
  rw [sub_dotProduct] at hineq
  linarith

/-! ### Continuous Entropy Chain-Rule Helper -/

/-- Chain rule for a scalar entropy functional `S : (Fin m → ℝ) → ℝ` with gradient `w(u t)`
along a differentiable state trajectory `u : ℝ → Fin m → ℝ`:
`d/dt S(u(t)) = w(u(t)) ⬝ᵥ u'(t)`. -/
theorem hasDerivAt_comp_of_gradient {u : ℝ → Fin m → ℝ} {u' : Fin m → ℝ} {t : ℝ}
    {S : (Fin m → ℝ) → ℝ} {w : (Fin m → ℝ) → (Fin m → ℝ)}
    (hu : HasDerivAt u u' t) (hS : DifferentiableAt ℝ S (u t))
    (hw : ∀ v : Fin m → ℝ, fderiv ℝ S (u t) v = w (u t) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ S (u τ)) (w (u t) ⬝ᵥ u') t := by
  rw [← hw u']
  exact hS.hasFDerivAt.comp_hasDerivAt t hu

end TadmorEntropy

/-! ### Inviscid Burgers' Equation and Non-Vacuity / Non-Tautology Witnesses -/

section BurgersExample

/-- Physical flux `f(u) = u² / 2` of the one-dimensional inviscid Burgers' equation in system
form on `Fin 1 → ℝ`. -/
noncomputable def burgersFlux (u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (u 0) ^ 2 / 2

theorem burgersFlux_def : burgersFlux = fun u _ ↦ (u 0) ^ 2 / 2 := rfl

@[simp, grind =]
theorem burgersFlux_apply (u : Fin 1 → ℝ) (i : Fin 1) :
    burgersFlux u i = (u 0) ^ 2 / 2 := rfl

/-- Square mathematical entropy `S(u) = u² / 2` for the one-dimensional inviscid Burgers'
equation. -/
noncomputable def burgersEntropy (u : Fin 1 → ℝ) : ℝ :=
  (u 0) ^ 2 / 2

theorem burgersEntropy_def : burgersEntropy = fun u ↦ (u 0) ^ 2 / 2 := rfl

@[simp, grind =]
theorem burgersEntropy_apply (u : Fin 1 → ℝ) :
    burgersEntropy u = (u 0) ^ 2 / 2 := rfl

/-- Entropy flux `F(u) = u³ / 3` paired with `burgersEntropy` for the inviscid Burgers'
equation. -/
noncomputable def burgersEntropyFlux (u : Fin 1 → ℝ) : ℝ :=
  (u 0) ^ 3 / 3

theorem burgersEntropyFlux_def : burgersEntropyFlux = fun u ↦ (u 0) ^ 3 / 3 := rfl

@[simp, grind =]
theorem burgersEntropyFlux_apply (u : Fin 1 → ℝ) :
    burgersEntropyFlux u = (u 0) ^ 3 / 3 := rfl

/-- Tadmor's entropy-conservative two-point flux `fEC(uL, uR) = (uL² + uL uR + uR²) / 6` for the
inviscid Burgers' equation with square entropy `S(u) = u² / 2`. -/
noncomputable def burgersECFlux (uL uR : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ ((uL 0) ^ 2 + uL 0 * uR 0 + (uR 0) ^ 2) / 6

theorem burgersECFlux_def :
    burgersECFlux = fun uL uR _ ↦ ((uL 0) ^ 2 + uL 0 * uR 0 + (uR 0) ^ 2) / 6 := rfl

@[simp, grind =]
theorem burgersECFlux_apply (uL uR : Fin 1 → ℝ) (i : Fin 1) :
    burgersECFlux uL uR i = ((uL 0) ^ 2 + uL 0 * uR 0 + (uR 0) ^ 2) / 6 := rfl

/-- Closed-form Tadmor flux potential `ψ(u) = u³ / 6` for Burgers' equation with square entropy
(entropy variable `w(u) = u`). -/
theorem fluxPotential_burgers (u : Fin 1 → ℝ) :
    fluxPotential burgersFlux burgersEntropyFlux id u = (u 0) ^ 3 / 6 := by
  simp [fluxPotential_apply, dotProduct]
  ring

/-- The square entropy `burgersEntropy` has Fréchet derivative `v ↦ u ⬝ᵥ v` at every state
`u`, confirming that the entropy variable map is `w = id`. -/
theorem hasFDerivAt_burgersEntropy (u : Fin 1 → ℝ) :
    HasFDerivAt burgersEntropy ((u 0) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) u := by
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)
  have hproj : HasFDerivAt (fun v : Fin 1 → ℝ ↦ v 0) p u := p.hasFDerivAt
  have hmul :
      HasFDerivAt
        ((2⁻¹ : ℝ) • ((fun v : Fin 1 → ℝ ↦ v 0) * fun v : Fin 1 → ℝ ↦ v 0))
        ((2⁻¹ : ℝ) • (u 0 • p + u 0 • p)) u :=
    (hproj.mul hproj).const_smul (2⁻¹ : ℝ)
  have hfun :
      ((2⁻¹ : ℝ) • ((fun v : Fin 1 → ℝ ↦ v 0) * fun v : Fin 1 → ℝ ↦ v 0)) =
        burgersEntropy := by
    funext v
    rw [burgersEntropy_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have hmap : (2⁻¹ : ℝ) • (u 0 • p + u 0 • p) = u 0 • p := by
    ext v
    simp
    ring
  rw [hfun, hmap] at hmul
  exact hmul

/-- Gradient representation `fderiv ℝ burgersEntropy u v = id u ⬝ᵥ v` for Burgers' square
entropy. -/
theorem fderiv_burgersEntropy (u v : Fin 1 → ℝ) :
    fderiv ℝ burgersEntropy u v = id u ⬝ᵥ v := by
  rw [(hasFDerivAt_burgersEntropy u).fderiv]
  simp [dotProduct]

/-- Positive EC witness on the nontrivial carrier `Fin 1 → ℝ`: `burgersECFlux` is
entropy-conservative on `Set.univ` for Burgers' equation with square entropy. -/
theorem isEntropyConservativeFlux_burgersECFlux :
    IsEntropyConservativeFlux Set.univ burgersFlux burgersEntropyFlux id burgersECFlux := by
  refine ⟨?_, ?_, ?_⟩
  · intro u _
    ext i
    simp [burgersECFlux_apply, burgersFlux_apply]
    ring
  · intro u _ v _
    ext i
    simp [burgersECFlux_apply]
    ring
  · intro u _ v _
    rw [fluxPotential_burgers, fluxPotential_burgers]
    simp [dotProduct, burgersECFlux_apply]
    ring

/-- Negative EC witness on the nontrivial carrier `Fin 1 → ℝ`: the arithmetic-mean flux of
Burgers' flux is consistent and symmetric, yet fails Tadmor's entropy-conservation condition. -/
theorem not_isEntropyConservativeFlux_burgers_arithmeticMean :
    ¬ IsEntropyConservativeFlux Set.univ burgersFlux burgersEntropyFlux id
      (arithmeticMeanFlux burgersFlux) := by
  intro hEC
  have heq := hEC.tadmor_eq (u := fun _ ↦ (1 : ℝ)) (v := fun _ ↦ (0 : ℝ)) trivial trivial
  rw [fluxPotential_burgers, fluxPotential_burgers] at heq
  simp [dotProduct, arithmeticMeanFlux_apply, burgersFlux_apply] at heq
  norm_num at heq

/-- Positive ES witness on the nontrivial carrier `Fin 1 → ℝ`: adding unit Lax–Friedrichs /
Rusanov dissipation `Λ = 1` to `burgersECFlux` yields an entropy-stable two-point flux on
`Set.univ`. -/
theorem isEntropyStableFlux_burgers_rusanov :
    IsEntropyStableFlux Set.univ burgersFlux burgersEntropyFlux id
      (entropyStableFlux id burgersECFlux (fun _ _ ↦ 1)) :=
  isEntropyStableFlux_entropyStableFlux isEntropyConservativeFlux_burgersECFlux
    fun _ _ _ _ ↦ Matrix.PosSemidef.one

/-- Negative ES witness on the nontrivial carrier `Fin 1 → ℝ`: adding negative dissipation
`Λ = -1` to `burgersECFlux` violates Tadmor's entropy-stability inequality on `Set.univ`. -/
theorem not_isEntropyStableFlux_burgers_negDiss :
    ¬ IsEntropyStableFlux Set.univ burgersFlux burgersEntropyFlux id
      (entropyStableFlux id burgersECFlux (fun _ _ ↦ -1)) := by
  intro hES
  have hineq :=
    hES.entropy_ineq (uL := fun _ ↦ (0 : ℝ)) (uR := fun _ ↦ (1 : ℝ)) trivial trivial
  rw [entropyStableFlux_dotProduct_eq (fun _ _ ↦ -1) isEntropyConservativeFlux_burgersECFlux
    trivial trivial] at hineq
  simp [dotProduct, Matrix.mulVec] at hineq
  norm_num at hineq

/-- Negative consistency witness on `Fin 1 → ℝ`: the identically zero two-point flux is not
consistent with `burgersFlux`. -/
theorem not_isConsistentFlux_burgers_zero :
    ¬ IsConsistentFlux Set.univ burgersFlux (fun _ _ _ ↦ 0) := by
  intro hcons
  have h := congr_fun (hcons.apply (u := fun _ ↦ (1 : ℝ)) trivial) 0
  simp [burgersFlux_apply] at h

/-- Negative symmetry witness on `Fin 1 → ℝ`: the left-state projection `(u, v) ↦ u` is not
symmetric on `Set.univ`. -/
theorem not_isSymmetricFlux_leftState :
    ¬ IsSymmetricFlux Set.univ (fun u _ : Fin 1 → ℝ ↦ u) := by
  intro hsym
  have h :=
    congr_fun (hsym.apply (u := fun _ ↦ (0 : ℝ)) trivial (v := fun _ ↦ (1 : ℝ)) trivial) 0
  norm_num at h

end BurgersExample

end NumericalAnalysis.SummationByParts

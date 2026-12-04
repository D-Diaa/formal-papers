/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.TangentialCalculus.RateOfStrain

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Evolving Surface Flows, Material Derivatives, Transport Tensors, and Closest-Point Lift Maps

This module develops the intrinsic kinematic and differential-geometric calculus of evolving
hypersurfaces `t ↦ Γ(t) ⊆ ℝ³` driven by a Lagrangian-Eulerian flow diffeomorphism `Φ_t` and
closest-point normal-lift maps between discrete and smooth surfaces:

1. **Lagrangian-Eulerian evolving surface flows**: `EvolvingSurfaceFlow`, `flowPushforward`,
   `flowPullback`, and exact round-trip inverse identities between `surface 0` and `surface t`.
2. **Intrinsic material derivatives**: `scalarMaterialDeriv`, `vecMaterialDeriv`, and
   `tensorMaterialDeriv` defined along trajectories `s ↦ Φ_s(Φ_{-t}(y))` with **zero** extension off
   `Γ(t)`, pushforward transport-invariance (`∂^∘((Φ_t)_* f) = 0`), ambient Eulerian chain-rule
   expansion `∂^∘ g = ∂_t g + V ⬝ᵥ ∇g`, Leibniz product rules, and normal time-derivative identity
   `(∂^∘ w) ⬝ᵥ n = - w ⬝ᵥ (∂^∘ n)` for tangential vector fields.
3. **Evolving-surface deformation and transport tensors**: `surfaceDeformationTensor` (`D_Γ(V)`),
   `projectorMaterialDerivMatrix`, `divTransportTensor` (`B_Γ^{div}(V)`),
   `bilinearDeformationTensor` (`D(V, A)`), `gradTransportTensor` (`B_Γ(V, A)`), and
   `covProjectorTransportTensor` (`B̃_Γ(V, P)`), together with exact symmetry and Frobenius
   contraction identities.
4. **Closest-point normal-lift gradient transfer matrices**: `liftObliqueProj`
   (`I - (n_h ⬝ᵥ n)⁻¹ (n_h ⊗ n)`), `liftGradMatrix` (`B_h = P_h (I - d H) P`), `liftGradMatrixInv`
   (`B_h⁻¹ = P (I - d H)⁻¹ G P_h`), `liftMetricMatrix` (`Q_h`), `liftGradErrorMatrix` (`W_h`), and
   the exact tangent-plane inverse identities `B_h⁻¹ B_h = P` and `B_h B_h⁻¹ = P_h`.
5. **Canonical evolving closed-surface flow models**: `radiallyBreathingFlow` (homothetic
   expansion/contraction of spheres or general hypersurfaces) and `evolvingTorusFlow` (smooth
   time-varying minor-radius torus family).

## Main declarations

* `TangentialCalculus.EvolvingSurfaceFlow`, `TangentialCalculus.flowPushforward`,
  `TangentialCalculus.flowPullback`: evolving surface diffeomorphism carrier and
  pushforward/pullback operators.
* `TangentialCalculus.scalarMaterialDeriv`, `TangentialCalculus.vecMaterialDeriv`,
  `TangentialCalculus.tensorMaterialDeriv`: intrinsic material derivatives along `Φ_t`.
* `TangentialCalculus.scalarMaterialDeriv_flowPushforward_eq_zero`,
  `TangentialCalculus.scalarMaterialDeriv_eq_timeDeriv_add_advect`,
  `TangentialCalculus.dotProduct_vecMaterialDeriv_normal_of_tangential`: transport-invariance,
  Eulerian chain-rule expansion, and normal-component material derivative of tangential fields.
* `TangentialCalculus.surfaceDeformationTensor`, `TangentialCalculus.projectorMaterialDerivMatrix`,
  `TangentialCalculus.divTransportTensor`, `TangentialCalculus.bilinearDeformationTensor`,
  `TangentialCalculus.gradTransportTensor`, `TangentialCalculus.covProjectorTransportTensor`:
  evolving-surface transport tensors and symmetry identities.
* `TangentialCalculus.liftObliqueProj`, `TangentialCalculus.liftGradMatrix`,
  `TangentialCalculus.liftGradMatrixInv`, `TangentialCalculus.liftMetricMatrix`,
  `TangentialCalculus.liftGradErrorMatrix`,
  `TangentialCalculus.liftGradMatrixInv_mul_liftGradMatrix`,
  `TangentialCalculus.liftGradMatrix_mul_liftGradMatrixInv`: closest-point lift gradient transfer
  algebra.
* `TangentialCalculus.radiallyBreathingFlow`, `TangentialCalculus.evolvingTorusFlow`: concrete
  non-stationary evolving closed-surface flow constructors.
-/

public section

open Function Matrix Set WithLp
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

noncomputable section

namespace TangentialCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Evolving surface flow and pushforward/pullback operators -/

section FlowAndPushforward

/-- A time-indexed Lagrangian-Eulerian flow `Φ_t : surface 0 → surface t` in `ℝ³` with inverse map
`invFun t : surface t → surface 0` and Eulerian velocity field `vel t : (Fin 3 → ℝ) → (Fin 3 → ℝ)`
satisfying `(d/dt) Φ_t(x) = vel t (Φ_t(x))` for every reference point `x ∈ surface 0`. -/
structure EvolvingSurfaceFlow where
  /-- Time-indexed family of evolving subsets `t ↦ Γ(t) ⊆ Fin 3 → ℝ`. -/
  surface : ℝ → Set (Fin 3 → ℝ)
  /-- Forward Lagrangian flow `Φ_t(x)`. -/
  toFun : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  /-- Inverse flow `Φ_{-t}(y)` mapping `surface t` back to `surface 0`. -/
  invFun : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  /-- Eulerian velocity field `V(t, y)` generating the flow. -/
  vel : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)
  /-- Initial identity `Φ_0(x) = x` on `surface 0`. -/
  map_zero : ∀ x ∈ surface 0, toFun 0 x = x
  /-- Forward mapping `Φ_t(surface 0) ⊆ surface t`. -/
  map_mem : ∀ t {x}, x ∈ surface 0 → toFun t x ∈ surface t
  /-- Inverse mapping `Φ_{-t}(surface t) ⊆ surface 0`. -/
  inv_mem : ∀ t {y}, y ∈ surface t → invFun t y ∈ surface 0
  /-- Left inverse law `Φ_{-t}(Φ_t(x)) = x` for `x ∈ surface 0`. -/
  left_inv : ∀ t {x}, x ∈ surface 0 → invFun t (toFun t x) = x
  /-- Right inverse law `Φ_t(Φ_{-t}(y)) = y` for `y ∈ surface t`. -/
  right_inv : ∀ t {y}, y ∈ surface t → toFun t (invFun t y) = y
  /-- Trajectory ODE `(d/ds)|_{s=t} Φ_s(x) = vel t (Φ_t(x))` for `x ∈ surface 0`. -/
  hasDerivAt_flow : ∀ t {x}, x ∈ surface 0 → HasDerivAt (fun s ↦ toFun s x) (vel t (toFun t x)) t

/-- Pushforward `(Φ_t)_* f (y) = f(Φ_{-t}(y))` transporting a function on `Γ(0)` to `Γ(t)`. -/
def flowPushforward {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (f : (Fin 3 → ℝ) → E) (y : Fin 3 → ℝ) : E :=
  f (Φ.invFun t y)

theorem flowPushforward_def {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (f : (Fin 3 → ℝ) → E) (y : Fin 3 → ℝ) :
    flowPushforward Φ t f y = f (Φ.invFun t y) := by rfl

@[simp]
theorem flowPushforward_apply {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (f : (Fin 3 → ℝ) → E) (y : Fin 3 → ℝ) :
    flowPushforward Φ t f y = f (Φ.invFun t y) := by rfl

/-- Pullback `Φ_t^* g (x) = g(Φ_t(x))` pulling a function on `Γ(t)` back to `Γ(0)`. -/
def flowPullback {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (g : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  g (Φ.toFun t x)

theorem flowPullback_def {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (g : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    flowPullback Φ t g x = g (Φ.toFun t x) := by rfl

@[simp]
theorem flowPullback_apply {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (g : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) :
    flowPullback Φ t g x = g (Φ.toFun t x) := by rfl

/-- Pulling back a pushed-forward function recovers `f` at every `x ∈ Φ.surface 0`. -/
theorem flowPullback_flowPushforward {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (f : (Fin 3 → ℝ) → E) {x : Fin 3 → ℝ} (hx : x ∈ Φ.surface 0) :
    flowPullback Φ t (flowPushforward Φ t f) x = f x := by
  rw [flowPullback_apply, flowPushforward_apply, Φ.left_inv t hx]

/-- Pushing forward a pulled-back function recovers `g` at every `y ∈ Φ.surface t`. -/
theorem flowPushforward_flowPullback {E : Type*} (Φ : EvolvingSurfaceFlow) (t : ℝ)
    (g : (Fin 3 → ℝ) → E) {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t) :
    flowPushforward Φ t (flowPullback Φ t g) y = g y := by
  rw [flowPushforward_apply, flowPullback_apply, Φ.right_inv t hy]

end FlowAndPushforward

/-! ### 2. Intrinsic material derivatives and Eulerian chain-rule identities -/

section MaterialDeriv

/-- **Intrinsic scalar material derivative** `∂^∘ g(t, y) = (d/ds)|_{s=t} g(s, Φ_s(Φ_{-t}(y)))`,
requiring no ambient extension off `Φ.surface t`. -/
def scalarMaterialDeriv (Φ : EvolvingSurfaceFlow) (g : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ g s (Φ.toFun s (Φ.invFun t y))) t

theorem scalarMaterialDeriv_def (Φ : EvolvingSurfaceFlow) (g : ℝ → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (y : Fin 3 → ℝ) :
    scalarMaterialDeriv Φ g t y = deriv (fun s ↦ g s (Φ.toFun s (Φ.invFun t y))) t := by rfl

/-- **Intrinsic vector material derivative** `(∂^∘ v)_i = ∂^∘ (v_i)` applied componentwise. -/
def vecMaterialDeriv (Φ : EvolvingSurfaceFlow) (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ scalarMaterialDeriv Φ (fun s z ↦ v s z i) t y

theorem vecMaterialDeriv_def (Φ : EvolvingSurfaceFlow) (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (y : Fin 3 → ℝ) :
    vecMaterialDeriv Φ v t y = fun i ↦ scalarMaterialDeriv Φ (fun s z ↦ v s z i) t y := by rfl

@[simp]
theorem vecMaterialDeriv_apply (Φ : EvolvingSurfaceFlow) (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    vecMaterialDeriv Φ v t y i = scalarMaterialDeriv Φ (fun s z ↦ v s z i) t y := by rfl

/-- **Intrinsic matrix/tensor material derivative** `(∂^∘ A)_{ij} = ∂^∘ (A_{ij})`. -/
def tensorMaterialDeriv (Φ : EvolvingSurfaceFlow)
    (A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ scalarMaterialDeriv Φ (fun s z ↦ A s z i j) t y

theorem tensorMaterialDeriv_def (Φ : EvolvingSurfaceFlow)
    (A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Fin 3 → ℝ) :
    tensorMaterialDeriv Φ A t y = fun i j ↦ scalarMaterialDeriv Φ (fun s z ↦ A s z i j) t y := by
  rfl

@[simp]
theorem tensorMaterialDeriv_apply (Φ : EvolvingSurfaceFlow)
    (A : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Fin 3 → ℝ) (i j : Fin 3) :
    tensorMaterialDeriv Φ A t y i j = scalarMaterialDeriv Φ (fun s z ↦ A s z i j) t y := by rfl

/-- **Scalar transport property**: pushing forward a reference scalar field `f` along `Φ_s` has
identically zero material derivative at every `y ∈ Φ.surface t`. -/
theorem scalarMaterialDeriv_flowPushforward_eq_zero (Φ : EvolvingSurfaceFlow)
    (f : (Fin 3 → ℝ) → ℝ) {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t) :
    scalarMaterialDeriv Φ (fun s ↦ flowPushforward Φ s f) t y = 0 := by
  rw [scalarMaterialDeriv_def]
  have hconst : (fun s ↦ flowPushforward Φ s f (Φ.toFun s (Φ.invFun t y))) =
      fun _ ↦ f (Φ.invFun t y) := by
    funext s
    rw [flowPushforward_apply, Φ.left_inv s (Φ.inv_mem t hy)]
  rw [hconst, deriv_const]

/-- **Vector transport property**: pushing forward a reference vector field `w₀` along `Φ_s` has
identically zero material derivative at every `y ∈ Φ.surface t`. -/
theorem vecMaterialDeriv_flowPushforward_eq_zero (Φ : EvolvingSurfaceFlow)
    (w₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t) :
    vecMaterialDeriv Φ (fun s ↦ flowPushforward Φ s w₀) t y = 0 := by
  ext i
  rw [vecMaterialDeriv_apply, Pi.zero_apply]
  exact scalarMaterialDeriv_flowPushforward_eq_zero Φ (fun x ↦ w₀ x i) hy

/-- **Eulerian chain-rule representation of `scalarMaterialDeriv`**: if `(s, z) ↦ g s z` is jointly
Fréchet differentiable at `(t, y)` with `y ∈ Φ.surface t`, then
`∂^∘ g(t, y) = ∂_t g(t, y) + Φ.vel t y ⬝ᵥ ∇(g t)(y)`. -/
theorem scalarMaterialDeriv_eq_timeDeriv_add_advect (Φ : EvolvingSurfaceFlow)
    {g : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t)
    (hg : DifferentiableAt ℝ (Function.uncurry g) (t, y)) :
    scalarMaterialDeriv Φ g t y =
      deriv (fun s ↦ g s y) t + dotProduct (Φ.vel t y) (ambientGrad (g t) y) := by
  have hx0 : Φ.invFun t y ∈ Φ.surface 0 := Φ.inv_mem t hy
  have hright : Φ.toFun t (Φ.invFun t y) = y := Φ.right_inv t hy
  have htraj : HasDerivAt (fun s ↦ Φ.toFun s (Φ.invFun t y)) (Φ.vel t y) t := by
    simpa [hright] using Φ.hasDerivAt_flow t hx0
  let inlCLM := ContinuousLinearMap.inl ℝ ℝ (Fin 3 → ℝ)
  let inrCLM := ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)
  have hpair : HasDerivAt (fun s ↦ (s, Φ.toFun s (Φ.invFun t y))) (1, Φ.vel t y) t := by
    have hsum := (inlCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add
      (inrCLM.hasFDerivAt.comp_hasDerivAt t htraj)
    refine (show HasDerivAt (fun s ↦ inlCLM s + inrCLM (Φ.toFun s (Φ.invFun t y))) _ t
      from hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · ext <;> simp [inlCLM, inrCLM]
    · ext <;> simp [inlCLM, inrCLM]
  have hg_pt : HasFDerivAt (Function.uncurry g) (fderiv ℝ (Function.uncurry g) (t, y))
      (t, Φ.toFun t (Φ.invFun t y)) := by
    rw [hright]; exact hg.hasFDerivAt
  have hcomp : HasDerivAt (fun s ↦ g s (Φ.toFun s (Φ.invFun t y)))
      (fderiv ℝ (Function.uncurry g) (t, y) (1, Φ.vel t y)) t :=
    (hg_pt.comp_hasDerivAt t hpair).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hpair_t : HasDerivAt (fun s ↦ (s, y)) (1, (0 : Fin 3 → ℝ)) t := by
    have hsum := (inlCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add
      (hasDerivAt_const t ((0 : ℝ), y))
    refine (show HasDerivAt (fun s ↦ inlCLM s + (0, y)) _ t
      from hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · ext <;> simp [inlCLM]
    · ext <;> simp [inlCLM]
  have ht_only : HasDerivAt (fun s ↦ g s y) (fderiv ℝ (Function.uncurry g) (t, y) (1, 0)) t :=
    (hg.hasFDerivAt.comp_hasDerivAt t hpair_t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hx_only : HasFDerivAt (g t)
      ((fderiv ℝ (Function.uncurry g) (t, y)).comp inrCLM) y :=
    hg.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  have hadv : fderiv ℝ (Function.uncurry g) (t, y) (0, Φ.vel t y) =
      dotProduct (Φ.vel t y) (ambientGrad (g t) y) := by
    have hsplit_v : Φ.vel t y = ∑ i : Fin 3, Φ.vel t y i • Pi.single i (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hlhs : fderiv ℝ (Function.uncurry g) (t, y) (0, Φ.vel t y) =
        fderiv ℝ (g t) y (Φ.vel t y) := by
      rw [hx_only.fderiv]; rfl
    rw [hlhs]
    conv_lhs => rw [hsplit_v]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, ambientGrad_apply]
  have hpair_split : (1, Φ.vel t y) = (1, (0 : Fin 3 → ℝ)) + ((0 : ℝ), Φ.vel t y) := by
    ext <;> simp
  rw [scalarMaterialDeriv_def, hcomp.deriv, ht_only.deriv, hpair_split, map_add, hadv]

/-- **Eulerian chain-rule representation of `vecMaterialDeriv`**: if `(s, z) ↦ v s z` is jointly
Fréchet differentiable at `(t, y)` with `y ∈ Φ.surface t`, then
`∂^∘ v(t, y) = ∂_t v(t, y) + ambientJacobian (v t) y *ᵥ Φ.vel t y`. -/
theorem vecMaterialDeriv_eq_timeDeriv_add_advect (Φ : EvolvingSurfaceFlow)
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t)
    (hv : DifferentiableAt ℝ (Function.uncurry v) (t, y)) :
    vecMaterialDeriv Φ v t y =
      deriv (fun s ↦ v s y) t + ambientJacobian (v t) y *ᵥ Φ.vel t y := by
  ext i
  have hvi : DifferentiableAt ℝ (Function.uncurry fun s z ↦ v s z i) (t, y) :=
    differentiableAt_pi.mp hv i
  let inlCLM := ContinuousLinearMap.inl ℝ ℝ (Fin 3 → ℝ)
  have hpair_t : HasDerivAt (fun s ↦ (s, y)) (1, (0 : Fin 3 → ℝ)) t := by
    have hsum := (inlCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).add
      (hasDerivAt_const t ((0 : ℝ), y))
    refine (show HasDerivAt (fun s ↦ inlCLM s + (0, y)) _ t
      from hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · ext <;> simp [inlCLM]
    · ext <;> simp [inlCLM]
  have hvd : HasDerivAt (fun s ↦ v s y) _ t :=
    (hv.hasFDerivAt.comp_hasDerivAt t hpair_t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hdiff_s : DifferentiableAt ℝ (fun s ↦ v s y) t := hvd.differentiableAt
  have hder_i : deriv (fun s ↦ v s y) t i = deriv (fun s ↦ v s y i) t :=
    ((ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt t hdiff_s.hasDerivAt).deriv.symm
  rw [vecMaterialDeriv_apply, scalarMaterialDeriv_eq_timeDeriv_add_advect Φ hy hvi,
    Pi.add_apply, hder_i]
  simp [mulVec, dotProduct, ambientJacobian_apply, ambientGrad_apply, mul_comm]

/-- **Leibniz product rule for `scalarMaterialDeriv`**. -/
theorem scalarMaterialDeriv_mul (Φ : EvolvingSurfaceFlow)
    {f g : ℝ → (Fin 3 → ℝ) → ℝ} {t : ℝ} {y : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ (fun s ↦ f s (Φ.toFun s (Φ.invFun t y))) t)
    (hg : DifferentiableAt ℝ (fun s ↦ g s (Φ.toFun s (Φ.invFun t y))) t) :
    scalarMaterialDeriv Φ (fun s z ↦ f s z * g s z) t y =
      scalarMaterialDeriv Φ f t y * g t (Φ.toFun t (Φ.invFun t y)) +
        f t (Φ.toFun t (Φ.invFun t y)) * scalarMaterialDeriv Φ g t y := by
  rw [scalarMaterialDeriv_def, scalarMaterialDeriv_def, scalarMaterialDeriv_def]
  exact ((hf.hasDerivAt).mul (hg.hasDerivAt)).deriv

/-- **Dot-product Leibniz rule for material derivatives**: on `y ∈ Φ.surface t`,
`∂^∘(w ⬝ᵥ v) = (∂^∘ w) ⬝ᵥ v + w ⬝ᵥ (∂^∘ v)`. -/
theorem scalarMaterialDeriv_dotProduct (Φ : EvolvingSurfaceFlow)
    {w v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t)
    (hw : ∀ i, DifferentiableAt ℝ (fun s ↦ w s (Φ.toFun s (Φ.invFun t y)) i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun s ↦ v s (Φ.toFun s (Φ.invFun t y)) i) t) :
    scalarMaterialDeriv Φ (fun s z ↦ dotProduct (w s z) (v s z)) t y =
      dotProduct (vecMaterialDeriv Φ w t y) (v t y) +
        dotProduct (w t y) (vecMaterialDeriv Φ v t y) := by
  have hright : Φ.toFun t (Φ.invFun t y) = y := Φ.right_inv t hy
  have hd : ∀ i : Fin 3, HasDerivAt
      (fun s ↦ w s (Φ.toFun s (Φ.invFun t y)) i * v s (Φ.toFun s (Φ.invFun t y)) i)
      (vecMaterialDeriv Φ w t y i * v t y i + w t y i * vecMaterialDeriv Φ v t y i) t := by
    intro i
    have hmul : HasDerivAt
        (fun s ↦ w s (Φ.toFun s (Φ.invFun t y)) i * v s (Φ.toFun s (Φ.invFun t y)) i) _ t :=
      (hw i).hasDerivAt.mul (hv i).hasDerivAt
    refine hmul.congr_deriv ?_
    simp [vecMaterialDeriv_apply, scalarMaterialDeriv_def, hright]
  have hsum : HasDerivAt (fun s ↦ dotProduct (w s (Φ.toFun s (Φ.invFun t y)))
      (v s (Φ.toFun s (Φ.invFun t y))))
      (∑ i : Fin 3, (vecMaterialDeriv Φ w t y i * v t y i +
        w t y i * vecMaterialDeriv Φ v t y i)) t := by
    have hfn : (fun s ↦ dotProduct (w s (Φ.toFun s (Φ.invFun t y)))
        (v s (Φ.toFun s (Φ.invFun t y)))) =
        fun s ↦ w s (Φ.toFun s (Φ.invFun t y)) 0 * v s (Φ.toFun s (Φ.invFun t y)) 0 +
          w s (Φ.toFun s (Φ.invFun t y)) 1 * v s (Φ.toFun s (Φ.invFun t y)) 1 +
          w s (Φ.toFun s (Φ.invFun t y)) 2 * v s (Φ.toFun s (Φ.invFun t y)) 2 := by
      funext s; simp [dotProduct, Fin.sum_univ_three]
    rw [hfn, Fin.sum_univ_three]
    exact ((hd 0).add (hd 1)).add (hd 2)
  rw [scalarMaterialDeriv_def, hsum.deriv, Finset.sum_add_distrib]
  rfl

/-- **Normal component of `vecMaterialDeriv` for a tangential field**: if `w(s, z) ⬝ᵥ n(s, z) = 0`
along the trajectory through `y ∈ Φ.surface t`, then `(∂^∘ w) ⬝ᵥ n = - w ⬝ᵥ (∂^∘ n)`. -/
theorem dotProduct_vecMaterialDeriv_normal_of_tangential (Φ : EvolvingSurfaceFlow)
    {w n : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ Φ.surface t)
    (hw : ∀ i, DifferentiableAt ℝ (fun s ↦ w s (Φ.toFun s (Φ.invFun t y)) i) t)
    (hn : ∀ i, DifferentiableAt ℝ (fun s ↦ n s (Φ.toFun s (Φ.invFun t y)) i) t)
    (htan : ∀ s, dotProduct (w s (Φ.toFun s (Φ.invFun t y)))
      (n s (Φ.toFun s (Φ.invFun t y))) = 0) :
    dotProduct (vecMaterialDeriv Φ w t y) (n t y) =
      -dotProduct (w t y) (vecMaterialDeriv Φ n t y) := by
  have hprod := scalarMaterialDeriv_dotProduct Φ hy hw hn
  have hzero : scalarMaterialDeriv Φ (fun s z ↦ dotProduct (w s z) (n s z)) t y = 0 := by
    rw [scalarMaterialDeriv_def]
    have hfn : (fun s ↦ dotProduct (w s (Φ.toFun s (Φ.invFun t y)))
        (n s (Φ.toFun s (Φ.invFun t y)))) = fun _ ↦ 0 := funext htan
    rw [hfn, deriv_const]
  linarith [hprod, hzero]

end MaterialDeriv

/-! ### 3. Evolving-surface deformation and transport tensors -/

section TransportTensors

/-- **Surface deformation tensor** `D_Γ(V)(x) = (∇_Γ^{dir} V(x))ᵀ - Q(n) * ∇_Γ^{dir} V(x)`
appearing in the material-gradient commutation law `∂^∘(∇_Γ g) = ∇_Γ(∂^∘ g) - D_Γ(V) ∇_Γ g`. -/
def surfaceDeformationTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (dirVecSurfaceGrad n V x)ᵀ - normalProj n * dirVecSurfaceGrad n V x

theorem surfaceDeformationTensor_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    surfaceDeformationTensor n V x =
      (dirVecSurfaceGrad n V x)ᵀ - normalProj n * dirVecSurfaceGrad n V x := by rfl

/-- **Projector material-derivative matrix**
`P_∘(n, V)(x) = (∇_Γ^{dir} V(x))ᵀ * Q(n) + Q(n) * ∇_Γ^{dir} V(x)`, representing `∂^∘ P_Γ` when
`∂^∘ n = -(∇_Γ^{dir} V)ᵀ n`. -/
def projectorMaterialDerivMatrix (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (dirVecSurfaceGrad n V x)ᵀ * normalProj n + normalProj n * dirVecSurfaceGrad n V x

theorem projectorMaterialDerivMatrix_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    projectorMaterialDerivMatrix n V x =
      (dirVecSurfaceGrad n V x)ᵀ * normalProj n + normalProj n * dirVecSurfaceGrad n V x := by rfl

/-- `projectorMaterialDerivMatrix` is symmetric everywhere. -/
@[simp]
theorem transpose_projectorMaterialDerivMatrix (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (projectorMaterialDerivMatrix n V x)ᵀ = projectorMaterialDerivMatrix n V x := by
  rw [projectorMaterialDerivMatrix_def, transpose_add, transpose_mul, transpose_mul,
    transpose_normalProj, transpose_transpose, add_comm]

/-- **Divergence transport tensor** `B_Γ^{div}(V)(x) = div_Γ(V)(x) • I - D_Γ(V)(x)` governing
`(d/dt) ∫_{Γ(t)} w ⬝ᵥ ∇_Γ g`. -/
def divTransportTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  vecSurfaceDiv n V x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - surfaceDeformationTensor n V x

theorem divTransportTensor_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    divTransportTensor n V x =
      vecSurfaceDiv n V x • (1 : Matrix (Fin 3) (Fin 3) ℝ) - surfaceDeformationTensor n V x := by
  rfl

/-- **Bilinear deformation tensor**
`D(V, A)(x) = 2⁻¹ • (A * ∇_Γ^{dir} V(x) + (∇_Γ^{dir} V(x))ᵀ * Aᵀ)`. -/
def bilinearDeformationTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 : ℝ)⁻¹ • (A * dirVecSurfaceGrad n V x + (dirVecSurfaceGrad n V x)ᵀ * Aᵀ)

theorem bilinearDeformationTensor_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    bilinearDeformationTensor n V A x =
      (2 : ℝ)⁻¹ • (A * dirVecSurfaceGrad n V x + (dirVecSurfaceGrad n V x)ᵀ * Aᵀ) := by rfl

/-- Specializing `bilinearDeformationTensor` to `A = tangentProj n` recovers
`surfaceRateOfStrain n V x`. -/
@[simp]
theorem bilinearDeformationTensor_tangentProj_eq_surfaceRateOfStrain (n : Fin 3 → ℝ)
    (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    bilinearDeformationTensor n V (tangentProj n) x = surfaceRateOfStrain n V x := by
  rw [bilinearDeformationTensor_def, surfaceRateOfStrain_def, covVecSurfaceGrad_def,
    transpose_mul, transpose_tangentProj]

/-- **Gradient transport tensor** `B_Γ(V, A) = A_∘ + div_Γ(V) • A - 2 • D(V, A)` governing
`(d/dt) ∫_{Γ(t)} (A ∇_Γ f) ⬝ᵥ ∇_Γ g`. -/
def gradTransportTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A A_matDeriv : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A_matDeriv + vecSurfaceDiv n V x • A - (2 : ℝ) • bilinearDeformationTensor n V A x

theorem gradTransportTensor_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (A A_matDeriv : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    gradTransportTensor n V A A_matDeriv x =
      A_matDeriv + vecSurfaceDiv n V x • A - (2 : ℝ) • bilinearDeformationTensor n V A x := by rfl

/-- **Covariant-projector transport tensor**
`B̃_Γ(V, P) = P_∘ + 2⁻¹ • div_Γ(V) • P - E_Γ(V)` in covariant vector-gradient transport. -/
def covProjectorTransportTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  projectorMaterialDerivMatrix n V x + (2 : ℝ)⁻¹ • (vecSurfaceDiv n V x • tangentProj n) -
    surfaceRateOfStrain n V x

theorem covProjectorTransportTensor_def (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    covProjectorTransportTensor n V x =
      projectorMaterialDerivMatrix n V x + (2 : ℝ)⁻¹ • (vecSurfaceDiv n V x • tangentProj n) -
        surfaceRateOfStrain n V x := by rfl

/-- `covProjectorTransportTensor` is symmetric everywhere. -/
@[simp]
theorem transpose_covProjectorTransportTensor (n : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) :
    (covProjectorTransportTensor n V x)ᵀ = covProjectorTransportTensor n V x := by
  rw [covProjectorTransportTensor_def, transpose_sub, transpose_add,
    transpose_projectorMaterialDerivMatrix, transpose_smul, transpose_smul,
    transpose_tangentProj, transpose_surfaceRateOfStrain]

/-- Contraction equivalence between `projectorMaterialDerivMatrix - (∇_Γ V)ᵀ` and
`-surfaceDeformationTensor` against any directional vector surface gradient `∇_Γ^{dir} w` when
`IsUnitNormal n`: `⟪P_∘ - (∇_Γ V)ᵀ, ∇_Γ w⟫_ℝ = -⟪D_Γ(V), ∇_Γ w⟫_ℝ`. -/
theorem frobenius_inner_projectorMaterialDeriv_sub_transpose_dirGrad
    {n : Fin 3 → ℝ} (hn : IsUnitNormal n) (V w : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪projectorMaterialDerivMatrix n V x - (dirVecSurfaceGrad n V x)ᵀ, dirVecSurfaceGrad n w x⟫_ℝ =
      -⟪surfaceDeformationTensor n V x, dirVecSurfaceGrad n w x⟫_ℝ := by
  have hright_null :
      ⟪(dirVecSurfaceGrad n V x)ᵀ * normalProj n, dirVecSurfaceGrad n w x⟫_ℝ = 0 := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    have hwn : dirVecSurfaceGrad n w x *ᵥ n = 0 := by
      rw [dirVecSurfaceGrad_def, ← mulVec_mulVec, tangentProj_mulVec_self hn, mulVec_zero]
    have hrow : ∀ i : Fin 3,
        ∑ j : Fin 3, ((dirVecSurfaceGrad n V x)ᵀ * normalProj n) i j *
          dirVecSurfaceGrad n w x i j =
          ((dirVecSurfaceGrad n V x)ᵀ *ᵥ n) i * (dirVecSurfaceGrad n w x *ᵥ n) i := by
      intro i
      simp only [Matrix.mul_apply, normalProj_apply, mulVec, dotProduct, Finset.sum_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hrow, hwn, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hmat : projectorMaterialDerivMatrix n V x - (dirVecSurfaceGrad n V x)ᵀ =
      (dirVecSurfaceGrad n V x)ᵀ * normalProj n - surfaceDeformationTensor n V x := by
    rw [projectorMaterialDerivMatrix_def, surfaceDeformationTensor_def]
    ext i j; simp; ring
  rw [hmat, inner_sub_left, hright_null, zero_sub]

end TransportTensors

/-! ### 4. Closest-point normal-lift gradient transfer matrices -/

section LiftGradTransfer

/-- Oblique tangent-space projection `G(n_h, n) = I - (n_h ⬝ᵥ n)⁻¹ • (n_h ⊗ n)`. -/
def liftObliqueProj (nh n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (dotProduct nh n)⁻¹ • Matrix.vecMulVec nh n

theorem liftObliqueProj_def (nh n : Fin 3 → ℝ) :
    liftObliqueProj nh n = 1 - (dotProduct nh n)⁻¹ • Matrix.vecMulVec nh n := by rfl

/-- Discrete-to-exact tangential gradient transfer matrix
`B_h(n_h, n, d, H) = P(n_h) * (I - d • H) * P(n)` satisfying `∇_{Γ_h} z_h = B_h ∇_Γ z_h^ℓ`. -/
def liftGradMatrix (nh n : Fin 3 → ℝ) (d : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  tangentProj nh * (1 - d • H) * tangentProj n

theorem liftGradMatrix_def (nh n : Fin 3 → ℝ) (d : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) :
    liftGradMatrix nh n d H = tangentProj nh * (1 - d • H) * tangentProj n := by rfl

/-- Exact-to-discrete tangential gradient inverse transfer matrix
`B_h⁻¹(n_h, n, M_inv) = P(n) * M_inv * G(n_h, n) * P(n_h)`, where `M_inv = (I - d • H)⁻¹`. -/
def liftGradMatrixInv (nh n : Fin 3 → ℝ) (Minv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  tangentProj n * Minv * liftObliqueProj nh n * tangentProj nh

theorem liftGradMatrixInv_def (nh n : Fin 3 → ℝ) (Minv : Matrix (Fin 3) (Fin 3) ℝ) :
    liftGradMatrixInv nh n Minv =
      tangentProj n * Minv * liftObliqueProj nh n * tangentProj nh := by rfl

/-- Metric distortion matrix `Q_h = μ_h⁻¹ • (B_hᵀ * B_h)` of the closest-point surface lift. -/
def liftMetricMatrix (μh : ℝ) (Bh : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  μh⁻¹ • (Bhᵀ * Bh)

theorem liftMetricMatrix_def (μh : ℝ) (Bh : Matrix (Fin 3) (Fin 3) ℝ) :
    liftMetricMatrix μh Bh = μh⁻¹ • (Bhᵀ * Bh) := by rfl

/-- Gradient geometric error matrix `W_h = μ_h⁻¹ • B_h - P(n)` of the closest-point lift. -/
def liftGradErrorMatrix (μh : ℝ) (Bh : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  μh⁻¹ • Bh - tangentProj n

theorem liftGradErrorMatrix_def (μh : ℝ) (Bh : Matrix (Fin 3) (Fin 3) ℝ) (n : Fin 3 → ℝ) :
    liftGradErrorMatrix μh Bh n = μh⁻¹ • Bh - tangentProj n := by rfl

private lemma liftObliqueProj_mul_tangentProj_left {nh n : Fin 3 → ℝ} (hn : IsUnitNormal n) :
    liftObliqueProj nh n * tangentProj n = tangentProj n := by
  rw [liftObliqueProj_def, sub_mul, one_mul, smul_mul_assoc]
  have hzero : Matrix.vecMulVec nh n * tangentProj n = 0 := by
    rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one, normalProj_def,
      vecMulVec_mul_vecMulVec_real, hn.dotProduct_self, one_smul, sub_self]
  rw [hzero, smul_zero, sub_zero]

private lemma liftObliqueProj_mul_tangentProj_nh {nh n : Fin 3 → ℝ} (hdot : dotProduct nh n ≠ 0) :
    liftObliqueProj nh n * tangentProj nh = liftObliqueProj nh n := by
  rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one]
  have hzero : liftObliqueProj nh n * normalProj nh = 0 := by
    rw [liftObliqueProj_def, normalProj_def, sub_mul, one_mul, smul_mul_assoc,
      vecMulVec_mul_vecMulVec_real, smul_smul, dotProduct_comm n nh, inv_mul_cancel₀ hdot,
      one_smul, sub_self]
  rw [hzero, sub_zero]

private lemma tangentProj_mul_liftObliqueProj {nh n : Fin 3 → ℝ} (hdot : dotProduct nh n ≠ 0) :
    tangentProj n * liftObliqueProj nh n = liftObliqueProj nh n := by
  rw [tangentProj_eq_one_sub_normalProj, liftObliqueProj_def, sub_mul, one_mul, normalProj_def,
    mul_sub, mul_one, mul_smul_comm, vecMulVec_mul_vecMulVec_real, smul_smul,
    dotProduct_comm n nh, inv_mul_cancel₀ hdot, one_smul]
  ext i j; simp

private lemma tangentProj_nh_mul_liftObliqueProj {nh n : Fin 3 → ℝ} (hnh : IsUnitNormal nh) :
    tangentProj nh * liftObliqueProj nh n = tangentProj nh := by
  rw [liftObliqueProj_def, mul_sub, mul_one, mul_smul_comm]
  have hzero : tangentProj nh * Matrix.vecMulVec nh n = 0 := by
    rw [tangentProj_eq_one_sub_normalProj, sub_mul, one_mul, normalProj_def,
      vecMulVec_mul_vecMulVec_real, hnh.dotProduct_self, one_smul, sub_self]
  rw [hzero, smul_zero, sub_zero]

/-- **Left tangent-plane inverse identity `B_h⁻¹ * B_h = P(n)`**: when `n_h, n` are unit normals
with `n_h ⬝ᵥ n ≠ 0`, `H` is an in-plane tensor relative to `n`, and `Minv * (1 - d • H) = 1`, we
have `liftGradMatrixInv nh n Minv * liftGradMatrix nh n d H = tangentProj n`. -/
theorem liftGradMatrixInv_mul_liftGradMatrix {nh n : Fin 3 → ℝ} {d : ℝ}
    {H Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hnh : IsUnitNormal nh) (hn : IsUnitNormal n) (hdot : dotProduct nh n ≠ 0)
    (hH : IsInPlaneTensor n H) (hinv : Minv * (1 - d • H) = 1) :
    liftGradMatrixInv nh n Minv * liftGradMatrix nh n d H = tangentProj n := by
  have hP_comm : tangentProj n * ((1 - d • H) * tangentProj n) = (1 - d • H) * tangentProj n := by
    have hQH : normalProj n * H = 0 := by
      ext i j
      simp only [Matrix.mul_apply, normalProj_apply, Matrix.zero_apply]
      have hsum : ∑ k : Fin 3, n i * n k * H k j = n i * (Hᵀ *ᵥ n) j := by
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hH.2, Pi.zero_apply, mul_zero]
    rw [tangentProj_eq_one_sub_normalProj, sub_mul, one_mul, ← tangentProj_eq_one_sub_normalProj,
      ← Matrix.mul_assoc, mul_sub (normalProj n), mul_one, mul_smul_comm, hQH, smul_zero, sub_zero,
      normalProj_mul_tangentProj hn, sub_zero]
  calc liftGradMatrixInv nh n Minv * liftGradMatrix nh n d H
      = tangentProj n * Minv *
          ((liftObliqueProj nh n * (tangentProj nh * tangentProj nh)) *
            ((1 - d • H) * tangentProj n)) := by
          simp only [liftGradMatrixInv_def, liftGradMatrix_def, Matrix.mul_assoc]
    _ = tangentProj n * Minv *
          (liftObliqueProj nh n * (tangentProj n * ((1 - d • H) * tangentProj n))) := by
          rw [tangentProj_mul_tangentProj hnh, liftObliqueProj_mul_tangentProj_nh hdot, hP_comm]
    _ = tangentProj n * (Minv * (1 - d • H)) * tangentProj n := by
          rw [← Matrix.mul_assoc (liftObliqueProj nh n), liftObliqueProj_mul_tangentProj_left hn,
            hP_comm]
          simp only [Matrix.mul_assoc]
    _ = tangentProj n := by
          rw [hinv, mul_one, tangentProj_mul_tangentProj hn]

/-- **Right tangent-plane inverse identity `B_h * B_h⁻¹ = P(n_h)`**: when `n_h, n` are unit normals
with `n_h ⬝ᵥ n ≠ 0`, `H` is an in-plane tensor relative to `n`, and `(1 - d • H) * Minv = 1`, we
have `liftGradMatrix nh n d H * liftGradMatrixInv nh n Minv = tangentProj nh`. -/
theorem liftGradMatrix_mul_liftGradMatrixInv {nh n : Fin 3 → ℝ} {d : ℝ}
    {H Minv : Matrix (Fin 3) (Fin 3) ℝ}
    (hnh : IsUnitNormal nh) (hn : IsUnitNormal n) (hdot : dotProduct nh n ≠ 0)
    (hH : IsInPlaneTensor n H) (hinv : (1 - d • H) * Minv = 1) :
    liftGradMatrix nh n d H * liftGradMatrixInv nh n Minv = tangentProj nh := by
  have hHP : (1 - d • H) * tangentProj n = tangentProj n * (1 - d • H) := by
    have hHQ : H * normalProj n = 0 := by
      ext i j
      simp only [Matrix.mul_apply, normalProj_apply, Matrix.zero_apply]
      have hsum : ∑ k : Fin 3, H i k * (n k * n j) = (H *ᵥ n) i * n j := by
        simp [mulVec, dotProduct, Finset.sum_mul, mul_assoc]
      rw [hsum, hH.1, Pi.zero_apply, zero_mul]
    have hQH : normalProj n * H = 0 := by
      ext i j
      simp only [Matrix.mul_apply, normalProj_apply, Matrix.zero_apply]
      have hsum : ∑ k : Fin 3, n i * n k * H k j = n i * (Hᵀ *ᵥ n) j := by
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hH.2, Pi.zero_apply, mul_zero]
    rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one, sub_mul (1 : Matrix (Fin 3) (Fin 3) ℝ),
      one_mul, sub_mul, one_mul, mul_sub (normalProj n), mul_one, smul_mul_assoc, hHQ,
      mul_smul_comm, hQH, smul_zero, sub_zero]
  calc liftGradMatrix nh n d H * liftGradMatrixInv nh n Minv
      = tangentProj nh * (((1 - d • H) * (tangentProj n * tangentProj n)) * Minv) *
          liftObliqueProj nh n * tangentProj nh := by
          simp only [liftGradMatrix_def, liftGradMatrixInv_def, Matrix.mul_assoc]
    _ = tangentProj nh * (tangentProj n * ((1 - d • H) * Minv)) *
          liftObliqueProj nh n * tangentProj nh := by
          rw [tangentProj_mul_tangentProj hn, hHP, Matrix.mul_assoc (tangentProj n)]
    _ = (tangentProj nh * (tangentProj n * liftObliqueProj nh n)) * tangentProj nh := by
          rw [hinv, mul_one, Matrix.mul_assoc (tangentProj nh)]
    _ = tangentProj nh := by
          rw [tangentProj_mul_liftObliqueProj hdot, tangentProj_nh_mul_liftObliqueProj hnh,
            tangentProj_mul_tangentProj hnh]

end LiftGradTransfer

/-! ### 5. Canonical evolving closed-surface flow constructors -/

section CanonicalEvolvingFlows

/-- **Radially breathing homothetic surface flow**: given a reference subset `Γ₀ ⊆ ℝ³` and a
strictly positive `C¹` dilation factor `r : ℝ → ℝ` with `r 0 = 1`, `Φ_t(x) = r(t) • x` transports
`Γ₀` onto `r(t) • Γ₀` with Eulerian velocity `V(t, y) = (r'(t) / r(t)) • y`. -/
def radiallyBreathingFlow (Γ₀ : Set (Fin 3 → ℝ)) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr0 : r 0 = 1) (hr_diff : ∀ t, DifferentiableAt ℝ r t) :
    EvolvingSurfaceFlow where
  surface t := (fun x ↦ r t • x) '' Γ₀
  toFun t x := r t • x
  invFun t y := (r t)⁻¹ • y
  vel t y := (deriv r t * (r t)⁻¹) • y
  map_zero x _ := by rw [hr0, one_smul]
  map_mem t {x} := by
    rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by dsimp; rw [hr0, one_smul]⟩
  inv_mem t {y} := by
    rintro ⟨x, hx, rfl⟩
    rw [smul_smul, inv_mul_cancel₀ (hr_pos t).ne', one_smul]
    exact ⟨x, hx, by dsimp; rw [hr0, one_smul]⟩
  left_inv t {x} _ := by rw [smul_smul, inv_mul_cancel₀ (hr_pos t).ne', one_smul]
  right_inv t {y} _ := by rw [smul_smul, mul_inv_cancel₀ (hr_pos t).ne', one_smul]
  hasDerivAt_flow t {x} _ := by
    have hd : HasDerivAt (fun s ↦ r s • x) (deriv r t • x) t :=
      (hr_diff t).hasDerivAt.smul_const x
    refine hd.congr_deriv ?_
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (hr_pos t).ne', mul_one]

private lemma torusNormalField_torusChart {R ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < R) (ξ : ℝ²) :
    torusNormalField R (torusChart R ρ ξ).ofLp =
      ![Real.cos (ξ 1) * Real.cos (ξ 0), Real.cos (ξ 1) * Real.sin (ξ 0),
        Real.sin (ξ 1)] := by
  have hMaj : 0 < R + ρ * Real.cos (ξ 1) := by
    have hcos := Real.neg_one_le_cos (ξ 1)
    nlinarith
  have hxy : ((torusChart R ρ ξ).ofLp 0) ^ 2 + ((torusChart R ρ ξ).ofLp 1) ^ 2 =
      (R + ρ * Real.cos (ξ 1)) ^ 2 := by
    simp only [torusChart_apply_zero, torusChart_apply_one]
    nlinarith [Real.cos_sq_add_sin_sq (ξ 0)]
  have h1 : (1 - R * (Real.sqrt (((torusChart R ρ ξ).ofLp 0) ^ 2 +
      ((torusChart R ρ ξ).ofLp 1) ^ 2))⁻¹) * (torusChart R ρ ξ).ofLp 0 =
      ρ * Real.cos (ξ 1) * Real.cos (ξ 0) := by
    rw [hxy, Real.sqrt_sq hMaj.le, torusChart_apply_zero]
    field_simp [hMaj.ne']; ring
  have h2 : (1 - R * (Real.sqrt (((torusChart R ρ ξ).ofLp 0) ^ 2 +
      ((torusChart R ρ ξ).ofLp 1) ^ 2))⁻¹) * (torusChart R ρ ξ).ofLp 1 =
      ρ * Real.cos (ξ 1) * Real.sin (ξ 0) := by
    rw [hxy, Real.sqrt_sq hMaj.le, torusChart_apply_one]
    field_simp [hMaj.ne']; ring
  rw [torusNormalField_def, implicitUnitNormal_def, h1, h2, torusChart_apply_two]
  have hgsq : dotProduct ![ρ * Real.cos (ξ 1) * Real.cos (ξ 0),
      ρ * Real.cos (ξ 1) * Real.sin (ξ 0), ρ * Real.sin (ξ 1)]
      ![ρ * Real.cos (ξ 1) * Real.cos (ξ 0),
      ρ * Real.cos (ξ 1) * Real.sin (ξ 0), ρ * Real.sin (ξ 1)] = ρ ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hc0 := Real.cos_sq_add_sin_sq (ξ 0)
    have hc1 := Real.cos_sq_add_sin_sq (ξ 1)
    calc ρ * Real.cos (ξ 1) * Real.cos (ξ 0) * (ρ * Real.cos (ξ 1) * Real.cos (ξ 0)) +
          ρ * Real.cos (ξ 1) * Real.sin (ξ 0) * (ρ * Real.cos (ξ 1) * Real.sin (ξ 0)) +
          ρ * Real.sin (ξ 1) * (ρ * Real.sin (ξ 1))
        = ρ ^ 2 * (Real.cos (ξ 1) ^ 2 * (Real.cos (ξ 0) ^ 2 + Real.sin (ξ 0) ^ 2) +
            Real.sin (ξ 1) ^ 2) := by ring
      _ = ρ ^ 2 := by rw [hc0, mul_one, hc1, mul_one]
  rw [hgsq, Real.sqrt_sq hρ_pos.le]
  ext k; fin_cases k <;> simp <;> field_simp [hρ_pos.ne']

/-- **Evolving minor-radius torus flow**: for major radius `R > 0` and a `C¹` minor-radius profile
`r : ℝ → ℝ` satisfying `0 < r t < R` for all `t`, transports the initial torus
`torusSurface R (r 0)` onto `torusSurface R (r t)` along normal rays from the core circle with
purely normal velocity `V(t, y) = r'(t) • torusNormalField R y`. -/
def evolvingTorusFlow (R : ℝ) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr_lt : ∀ t, r t < R)
    (hr_diff : ∀ t, DifferentiableAt ℝ r t) : EvolvingSurfaceFlow where
  surface t :=
    WithLp.ofLp '' (torusChart R (r t) '' closedParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi])
  toFun t x := x + (r t - r 0) • torusNormalField R x
  invFun t y := y + (r 0 - r t) • torusNormalField R y
  vel t y := deriv r t • torusNormalField R y
  map_zero x _ := by simp
  map_mem t := by
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    refine ⟨_, ⟨ξ, hξ, rfl⟩, ?_⟩
    rw [torusNormalField_torusChart (hr_pos 0) (hr_lt 0) ξ]
    ext k; fin_cases k <;> simp <;> ring
  inv_mem t := by
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    refine ⟨_, ⟨ξ, hξ, rfl⟩, ?_⟩
    rw [torusNormalField_torusChart (hr_pos t) (hr_lt t) ξ]
    ext k; fin_cases k <;> simp <;> ring
  left_inv t := by
    rintro _ ⟨_, ⟨ξ, -, rfl⟩, rfl⟩
    have hpt : (torusChart R (r 0) ξ).ofLp +
        (r t - r 0) • torusNormalField R (torusChart R (r 0) ξ).ofLp =
        (torusChart R (r t) ξ).ofLp := by
      rw [torusNormalField_torusChart (hr_pos 0) (hr_lt 0) ξ]
      ext k; fin_cases k <;> simp <;> ring
    rw [hpt, torusNormalField_torusChart (hr_pos t) (hr_lt t) ξ]
    ext k; fin_cases k <;> simp <;> ring
  right_inv t := by
    rintro _ ⟨_, ⟨ξ, -, rfl⟩, rfl⟩
    have hpt : (torusChart R (r t) ξ).ofLp +
        (r 0 - r t) • torusNormalField R (torusChart R (r t) ξ).ofLp =
        (torusChart R (r 0) ξ).ofLp := by
      rw [torusNormalField_torusChart (hr_pos t) (hr_lt t) ξ]
      ext k; fin_cases k <;> simp <;> ring
    rw [hpt, torusNormalField_torusChart (hr_pos 0) (hr_lt 0) ξ]
    ext k; fin_cases k <;> simp <;> ring
  hasDerivAt_flow t := by
    rintro _ ⟨_, ⟨ξ, -, rfl⟩, rfl⟩
    have hpt : (torusChart R (r 0) ξ).ofLp +
        (r t - r 0) • torusNormalField R (torusChart R (r 0) ξ).ofLp =
        (torusChart R (r t) ξ).ofLp := by
      rw [torusNormalField_torusChart (hr_pos 0) (hr_lt 0) ξ]
      ext k; fin_cases k <;> simp <;> ring
    have hd : HasDerivAt
        (fun s ↦ (torusChart R (r 0) ξ).ofLp +
          (r s - r 0) • torusNormalField R (torusChart R (r 0) ξ).ofLp)
        (0 + (deriv r t - 0) • torusNormalField R (torusChart R (r 0) ξ).ofLp) t :=
      (hasDerivAt_const t _).add
        (((hr_diff t).hasDerivAt.sub (hasDerivAt_const t (r 0))).smul_const _)
    refine hd.congr_deriv ?_
    rw [zero_add, sub_zero, hpt,
      torusNormalField_torusChart (hr_pos 0) (hr_lt 0) ξ,
      torusNormalField_torusChart (hr_pos t) (hr_lt t) ξ]

@[simp]
theorem evolvingTorusFlow_surface (R : ℝ) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr_lt : ∀ t, r t < R)
    (hr_diff : ∀ t, DifferentiableAt ℝ r t) (t : ℝ) :
    (evolvingTorusFlow R r hr_pos hr_lt hr_diff).surface t =
      WithLp.ofLp '' (torusChart R (r t) '' closedParamBox ![0, 0] ![2 * Real.pi, 2 * Real.pi]) :=
  by rfl

@[simp]
theorem evolvingTorusFlow_toFun (R : ℝ) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr_lt : ∀ t, r t < R)
    (hr_diff : ∀ t, DifferentiableAt ℝ r t) (t : ℝ) (x : Fin 3 → ℝ) :
    (evolvingTorusFlow R r hr_pos hr_lt hr_diff).toFun t x =
      x + (r t - r 0) • torusNormalField R x := by rfl

@[simp]
theorem evolvingTorusFlow_invFun (R : ℝ) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr_lt : ∀ t, r t < R)
    (hr_diff : ∀ t, DifferentiableAt ℝ r t) (t : ℝ) (y : Fin 3 → ℝ) :
    (evolvingTorusFlow R r hr_pos hr_lt hr_diff).invFun t y =
      y + (r 0 - r t) • torusNormalField R y := by rfl

@[simp]
theorem evolvingTorusFlow_vel (R : ℝ) (r : ℝ → ℝ)
    (hr_pos : ∀ t, 0 < r t) (hr_lt : ∀ t, r t < R)
    (hr_diff : ∀ t, DifferentiableAt ℝ r t) (t : ℝ) (y : Fin 3 → ℝ) :
    (evolvingTorusFlow R r hr_pos hr_lt hr_diff).vel t y =
      deriv r t • torusNormalField R y := by rfl

end CanonicalEvolvingFlows

end TangentialCalculus

end

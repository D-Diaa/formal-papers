module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PlanarBiotSavart
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.Analysis.PDE.PlanarVorticity.StreamTransport
import PaperLib.Analysis.StokesOseenExterior.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Jacobian and Euclidean Lie-Derivative Calculus for Free-Surface Fluids

This module develops coordinate-free differential calculus for planar and Euclidean fluid dynamics:
the planar Jacobian determinant `jacobian2D`, perpendicular-gradient identities, the divergence
product rule, and the Euclidean Lie derivative and advection operators for 1-forms and 2-forms
(`lieDeriv1Form`, `advect1Form`, `advect2Form`).

All results are proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* **Planar Jacobian and perpendicular-gradient calculus**: `FreeSurfaceFluid.jacobian2D` (`_def`,
  `@[simp, grind =] _apply`), `jacobian2D_anticomm`, `jacobian2D_self`,
  `jacobian2D_const_left`, `jacobian2D_const_right`, `jacobian2D_eq_inner_perpGrad2D`,
  `jacobian2D_comp_right`, `pointwiseDiv_perpGrad2D_eq_zero`,
  `scalarCurl2D_perpGrad2D_eq_laplacian`, `scalarCurl2D_smul_gradient`.
* **Divergence product rule**: `FreeSurfaceFluid.pointwiseDiv_smul_eq`.
* **Euclidean 1-form and 2-form Lie-derivative calculus**: `FreeSurfaceFluid.lieDeriv1Form`,
  `FreeSurfaceFluid.advect1Form`, `FreeSurfaceFluid.advect2Form` (each with `_def` and
  `@[simp, grind =] _apply`), `inner_lieDeriv1Form_apply`, `lieDeriv1Form_add_right`,
  `lieDeriv1Form_smul_right_const`, `lieDeriv1Form_self`, `lieDeriv1Form_gradient`,
  `lieDeriv1Form_smul_gradient`, `deriv_time_gradient_eq_gradient_deriv_time`,
  `advect1Form_self`, `advect1Form_gradient`, `advect1Form_smul_gradient`,
  `advect2Form_eq_expand`, `scalarCurl2D_lieDeriv1Form`.
* **Concrete rotational fluid witness**:
  `FreeSurfaceFluid.rotational_clebsch_surfaceCalculus_witness`.
-/

public section

noncomputable section

namespace FreeSurfaceFluid

open Filter InnerProductSpace Laplacian TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-! ### Private planar calculus helpers -/

private lemma vec2_ext {u v : Vec2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma vec2_eq_sum_single (v : Vec2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 :=
  vec2_ext (by simp) (by simp)

private lemma grad_vec2_coord (f : Vec2 → ℝ) (x : Vec2) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma fderiv_vec2_coord {u : Vec2 → Vec2} {x : Vec2}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) (v : Vec2) :
    fderiv ℝ (fun y ↦ u y i) x v = fderiv ℝ u x v i := by
  have hcomp : (fun y ↦ u y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u := rfl
  rw [hcomp, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt hu,
    (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]
  rfl

private lemma fderiv_coord_partial_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Vec2 → E} {x : Vec2} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (v w : Vec2) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y v) x w = fderiv ℝ (fderiv ℝ u) x w v := by
  let L : (Vec2 →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  rw [show (fun y ↦ fderiv ℝ u y v) = L ∘ fderiv ℝ u from rfl,
    (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

private lemma snd_fderiv_symm_vec2 {φ : Vec2 → ℝ} {x : Vec2}
    (hφ : ContDiffAt ℝ 2 φ x) (i j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_coord_partial_vec2 hD, fderiv_coord_partial_vec2 hD]
  exact hφ.isSymmSndFDerivAt (by norm_num) _ _

private lemma differentiableAt_vec2_of_coords {u : Vec2 → Vec2} {x : Vec2}
    (h0 : DifferentiableAt ℝ (fun y ↦ u y 0) x)
    (h1 : DifferentiableAt ℝ (fun y ↦ u y 1) x) :
    DifferentiableAt ℝ u x := by
  have heq : u = fun y ↦ u y 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      u y 1 • EuclideanSpace.single (1 : Fin 2) 1 :=
    funext fun y ↦ vec2_eq_sum_single (u y)
  rw [heq]
  exact (h0.smul_const _).fun_add (h1.smul_const _)

/-! ### Section 1: Planar Jacobian and perpendicular-gradient identities -/

section PlanarJacobian

/-- Planar Jacobian determinant `J(f, g)(r) = ∂₀ f(r) ∂₁ g(r) - ∂₁ f(r) ∂₀ g(r)` of two scalar
fields `f, g : ℝ² → ℝ` evaluated at `r ∈ ℝ²`. -/
def jacobian2D (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  gradient f r 0 * gradient g r 1 - gradient f r 1 * gradient g r 0

/-- Definitional formula for `jacobian2D`. -/
theorem jacobian2D_def (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D f g r =
      gradient f r 0 * gradient g r 1 - gradient f r 1 * gradient g r 0 := by rfl

/-- Evaluation formula for `jacobian2D`. -/
@[simp, grind =]
theorem jacobian2D_apply (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D f g r =
      gradient f r 0 * gradient g r 1 - gradient f r 1 * gradient g r 0 := by rfl

/-- Antisymmetry of the planar Jacobian: `J(f, g)(r) = -J(g, f)(r)`. -/
theorem jacobian2D_anticomm (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D f g r = -jacobian2D g f r := by
  rw [jacobian2D_def, jacobian2D_def]
  ring

/-- Self-vanishing of the planar Jacobian: `J(f, f)(r) = 0`. -/
theorem jacobian2D_self (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D f f r = 0 := by
  rw [jacobian2D_def]
  ring

/-- The planar Jacobian vanishes when the left scalar field is constant. -/
theorem jacobian2D_const_left (c : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D (fun _ ↦ c) g r = 0 := by
  simp [gradient]

/-- The planar Jacobian vanishes when the right scalar field is constant. -/
theorem jacobian2D_const_right (f : EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D f (fun _ ↦ c) r = 0 := by
  simp [gradient]

/-- Representation of the planar Jacobian as the inner product with the perpendicular gradient:
`J(ψ, f)(r) = ⟨∇⊥ ψ(r), ∇ f(r)⟩`. -/
theorem jacobian2D_eq_inner_perpGrad2D (ψ f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    jacobian2D ψ f r = ⟪TauCeti.PDE.perpGrad2D ψ r, gradient f r⟫_ℝ := by
  rw [jacobian2D_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, TauCeti.PDE.perpGrad2D_apply_zero,
    TauCeti.PDE.perpGrad2D_apply_one]
  ring

/-- **Casimir null-eigenvalue identity**: if `q : ℝ² → ℝ` is differentiable at `r` and
`Φ : ℝ → ℝ` is differentiable at `q r`, then `J(q, Φ ∘ q)(r) = 0`. -/
theorem jacobian2D_comp_right {Φ : ℝ → ℝ} {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)}
    (hΦ : DifferentiableAt ℝ Φ (q r)) (hq : DifferentiableAt ℝ q r) :
    jacobian2D q (Φ ∘ q) r = 0 := by
  have hgrad : gradient (Φ ∘ q) r = deriv Φ (q r) • gradient q r :=
    (hΦ.hasDerivAt.comp_hasGradientAt hq.hasGradientAt).gradient
  rw [jacobian2D_def, hgrad]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- For any `C²` scalar field `ψ : ℝ² → ℝ` at `r`, its perpendicular gradient is divergence-free:
`div (∇⊥ ψ)(r) = 0`. -/
theorem pointwiseDiv_perpGrad2D_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ r) :
    TauCeti.PDE.pointwiseDiv (TauCeti.PDE.perpGrad2D ψ) r = 0 := by
  have heq : TauCeti.PDE.perpGrad2D ψ = -PaperLib.PlanarVorticity.curlStreamVel ψ := by
    funext y
    rw [Pi.neg_apply, PaperLib.PlanarVorticity.curlStreamVel_eq_neg_perpGrad2D, neg_neg]
  rw [heq, TauCeti.PDE.pointwiseDiv_apply, fderiv_neg]
  have hneg : ((-fderiv ℝ (PaperLib.PlanarVorticity.curlStreamVel ψ) r : Vec2 →L[ℝ] Vec2) :
      Vec2 →ₗ[ℝ] Vec2) =
      -(fderiv ℝ (PaperLib.PlanarVorticity.curlStreamVel ψ) r : Vec2 →ₗ[ℝ] Vec2) := rfl
  rw [hneg, map_neg, ← TauCeti.PDE.pointwiseDiv_apply,
    PaperLib.PlanarVorticity.pointwiseDiv_curlStreamVel_eq_zero hψ, neg_zero]

/-- For any scalar field `ψ : ℝ² → ℝ` with `fderiv ℝ ψ` differentiable at `r`, the 2D scalar curl
of `∇⊥ ψ` equals the Laplacian: `curl₂D (∇⊥ ψ)(r) = Δ ψ(r)`. -/
theorem scalarCurl2D_perpGrad2D_eq_laplacian {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) r) :
    TauCeti.PDE.scalarCurl2D (TauCeti.PDE.perpGrad2D ψ) r = Laplacian.laplacian ψ r := by
  have heq : TauCeti.PDE.perpGrad2D ψ = -PaperLib.PlanarVorticity.curlStreamVel ψ := by
    funext y
    rw [Pi.neg_apply, PaperLib.PlanarVorticity.curlStreamVel_eq_neg_perpGrad2D, neg_neg]
  rw [heq, TauCeti.PDE.scalarCurl2D_neg,
    PaperLib.PlanarVorticity.scalarCurl2D_curlStreamVel_eq_neg_laplacian hψ, neg_neg]

/-- **Clebsch vorticity identity**: for `w` differentiable at `r` and `ζ` of class `C²` at `r`,
the 2D scalar curl of `w • ∇ ζ` equals the planar Jacobian `J(w, ζ)(r)`. -/
theorem scalarCurl2D_smul_gradient {w ζ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)}
    (hw : DifferentiableAt ℝ w r) (hζ : ContDiffAt ℝ 2 ζ r) :
    TauCeti.PDE.scalarCurl2D (fun y ↦ w y • gradient ζ y) r = jacobian2D w ζ r := by
  have hgrad_d : DifferentiableAt ℝ (gradient ζ) r :=
    (hζ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hu_d : DifferentiableAt ℝ (fun y ↦ w y • gradient ζ y) r := hw.smul hgrad_d
  have hζ_c : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ gradient ζ y k) r := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp r hgrad_d
  have hcoord : ∀ k : Fin 2,
      (fun y ↦ (w y • gradient ζ y) k) = fun y ↦ w y * gradient ζ y k :=
    fun _ ↦ funext fun _ ↦ rfl
  have hgrad_eq : ∀ k : Fin 2,
      (fun y ↦ gradient ζ y k) = fun y ↦ fderiv ℝ ζ y (EuclideanSpace.single k 1) :=
    fun k ↦ funext fun y ↦ grad_vec2_coord ζ y k
  rw [TauCeti.PDE.scalarCurl2D_def, ← fderiv_vec2_coord hu_d 1, ← fderiv_vec2_coord hu_d 0,
    hcoord 1, hcoord 0, fderiv_fun_mul hw (hζ_c 1), fderiv_fun_mul hw (hζ_c 0)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hgrad_eq 1, hgrad_eq 0, snd_fderiv_symm_vec2 hζ 0 1, jacobian2D_def,
    grad_vec2_coord w r 0, grad_vec2_coord w r 1, grad_vec2_coord ζ r 0, grad_vec2_coord ζ r 1]
  ring

end PlanarJacobian

/-! ### Section 2: Product rule for pointwise divergence -/

section DivergenceProductRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Product rule for pointwise divergence**: at any point `r` where `D : E → ℝ` and `v : E → E`
are differentiable, `div (D • v)(r) = ⟨∇ D(r), v(r)⟩ + D(r) · div v(r)`. -/
theorem pointwiseDiv_smul_eq {D : E → ℝ} {v : E → E} {r : E}
    (hD : DifferentiableAt ℝ D r) (hv : DifferentiableAt ℝ v r) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ D y • v y) r =
      ⟪gradient D r, v r⟫_ℝ + D r * TauCeti.PDE.pointwiseDiv v r :=
  TauCeti.PDE.pointwiseDiv_smul hD hv

end DivergenceProductRule

/-! ### Section 3: Euclidean Lie derivative and advection of 1-forms and 2-forms -/

section LieDerivativeCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Euclidean Lie derivative of a 1-form represented as a vector field `α : E → E` along a
velocity field `v : E → E`: `(L_v α)(r) = (v · ∇) α(r) + (D v(r))* (α(r))`. -/
def lieDeriv1Form (v α : E → E) (r : E) : E :=
  TauCeti.PDE.directionalConvection v α r + (fderiv ℝ v r).adjoint (α r)

/-- Definitional formula for `lieDeriv1Form`. -/
theorem lieDeriv1Form_def (v α : E → E) (r : E) :
    lieDeriv1Form v α r =
      TauCeti.PDE.directionalConvection v α r + (fderiv ℝ v r).adjoint (α r) := by rfl

/-- Evaluation formula for `lieDeriv1Form`. -/
@[simp, grind =]
theorem lieDeriv1Form_apply (v α : E → E) (r : E) :
    lieDeriv1Form v α r =
      TauCeti.PDE.directionalConvection v α r + (fderiv ℝ v r).adjoint (α r) := by rfl

/-- Time-dependent advection operator `(∂_t + L_v) α` for a 1-form `α : E → ℝ → E` advected by
a velocity field `v : E → ℝ → E`, evaluated at `(r, t)`. -/
def advect1Form (v α : E → ℝ → E) (r : E) (t : ℝ) : E :=
  deriv (fun t' ↦ α r t') t + lieDeriv1Form (fun r' ↦ v r' t) (fun r' ↦ α r' t) r

/-- Definitional formula for `advect1Form`. -/
theorem advect1Form_def (v α : E → ℝ → E) (r : E) (t : ℝ) :
    advect1Form v α r t =
      deriv (fun t' ↦ α r t') t + lieDeriv1Form (fun r' ↦ v r' t) (fun r' ↦ α r' t) r := by rfl

/-- Evaluation formula for `advect1Form`. -/
@[simp, grind =]
theorem advect1Form_apply (v α : E → ℝ → E) (r : E) (t : ℝ) :
    advect1Form v α r t =
      deriv (fun t' ↦ α r t') t + lieDeriv1Form (fun r' ↦ v r' t) (fun r' ↦ α r' t) r := by rfl

/-- Dual pairing identity for the Euclidean Lie derivative of a 1-form:
`⟨(L_v α)(r), h⟩ = ⟨D α(r)(v(r)), h⟩ + ⟨α(r), D v(r)(h)⟩`. -/
theorem inner_lieDeriv1Form_apply (v α : E → E) (r h : E) :
    ⟪lieDeriv1Form v α r, h⟫_ℝ = ⟪fderiv ℝ α r (v r), h⟫_ℝ + ⟪α r, fderiv ℝ v r h⟫_ℝ := by
  rw [lieDeriv1Form_def, TauCeti.PDE.directionalConvection_apply, inner_add_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- Additivity of `lieDeriv1Form` in the 1-form argument at any point where both 1-forms are
differentiable. -/
theorem lieDeriv1Form_add_right {v α β : E → E} {r : E}
    (hα : DifferentiableAt ℝ α r) (hβ : DifferentiableAt ℝ β r) :
    lieDeriv1Form v (fun y ↦ α y + β y) r = lieDeriv1Form v α r + lieDeriv1Form v β r := by
  rw [lieDeriv1Form_def, lieDeriv1Form_def, lieDeriv1Form_def,
    TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
    TauCeti.PDE.directionalConvection_apply, fderiv_fun_add hα hβ, add_apply, map_add]
  abel

/-- Homogeneity of `lieDeriv1Form` with respect to constant scalar multiplication of the
1-form argument. -/
theorem lieDeriv1Form_smul_right_const (c : ℝ) (v α : E → E) (r : E) :
    lieDeriv1Form v (fun y ↦ c • α y) r = c • lieDeriv1Form v α r := by
  rw [lieDeriv1Form_def, lieDeriv1Form_def, TauCeti.PDE.directionalConvection_apply,
    TauCeti.PDE.directionalConvection_apply,
    show (fun y ↦ c • α y) = c • α from rfl, fderiv_const_smul_field,
    Pi.smul_apply, smul_apply, map_smul, smul_add]

/-- **Self Lie derivative identity**: for any vector field `v` differentiable at `r`,
`(L_v v)(r) = (v · ∇) v(r) + (1 / 2) • ∇ (‖v‖²)(r)`. -/
theorem lieDeriv1Form_self {v : E → E} {r : E} (hv : DifferentiableAt ℝ v r) :
    lieDeriv1Form v v r =
      TauCeti.PDE.directionalConvection v v r + (1 / 2 : ℝ) • gradient (fun y ↦ ‖v y‖ ^ 2) r := by
  rw [lieDeriv1Form_def, TauCeti.PDE.adjoint_fderiv_apply_self hv]

/-- **Cartan magic formula for exact 1-forms**: for `v` differentiable at `r` and `φ` of class
`C²` at `r`, `L_v (∇ φ)(r) = ∇ (y ↦ ⟨v(y), ∇ φ(y)⟩)(r)`. -/
theorem lieDeriv1Form_gradient {v : E → E} {φ : E → ℝ} {r : E}
    (hv : DifferentiableAt ℝ v r) (hφ : ContDiffAt ℝ 2 φ r) :
    lieDeriv1Form v (gradient φ) r = gradient (fun y ↦ ⟪v y, gradient φ y⟫_ℝ) r := by
  have hgrad_d : DifferentiableAt ℝ (gradient φ) r :=
    (hφ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [inner_lieDeriv1Form_apply, inner_gradient_left (f := fun y ↦ ⟪v y, gradient φ y⟫_ℝ),
    (hv.hasFDerivAt.inner ℝ hgrad_d.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  rw [TauCeti.PDE.inner_fderiv_gradient_eq, hφ.isSymmSndFDerivAt (by norm_num) (v r) h,
    ← TauCeti.PDE.inner_fderiv_gradient_eq, real_inner_comm (v r), real_inner_comm (gradient φ r)]

/-- **Cartan–Clebsch product rule**: for `v` and `w` differentiable at `r` and `ζ` of class `C²`
at `r`, `L_v (w • ∇ ζ)(r) = ⟨v(r), ∇ w(r)⟩ • ∇ ζ(r) + w(r) • ∇ (y ↦ ⟨v(y), ∇ ζ(y)⟩)(r)`. -/
theorem lieDeriv1Form_smul_gradient {v : E → E} {w ζ : E → ℝ} {r : E}
    (hv : DifferentiableAt ℝ v r) (hw : DifferentiableAt ℝ w r) (hζ : ContDiffAt ℝ 2 ζ r) :
    lieDeriv1Form v (fun y ↦ w y • gradient ζ y) r =
      ⟪v r, gradient w r⟫_ℝ • gradient ζ r +
        w r • gradient (fun y ↦ ⟪v y, gradient ζ y⟫_ℝ) r := by
  have hgrad_d : DifferentiableAt ℝ (gradient ζ) r :=
    (hζ.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [← lieDeriv1Form_gradient hv hζ, lieDeriv1Form_def, lieDeriv1Form_def,
    TauCeti.PDE.directionalConvection_apply, TauCeti.PDE.directionalConvection_apply,
    fderiv_fun_smul hw hgrad_d]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, map_smul, smul_add]
  rw [← inner_gradient_left, real_inner_comm (gradient w r) (v r)]
  abel

private lemma hasDerivAt_time_gradient {φ : E → ℝ → ℝ} {r : E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (r, t)) :
    HasDerivAt (fun t' ↦ gradient (fun y ↦ φ y t') r)
      ((InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (r, t) (0, 1)).comp
          (ContinuousLinearMap.inl ℝ E ℝ))) t := by
  let F : E × ℝ → ℝ := Function.uncurry φ
  have hF_ev : ∀ᶠ p in 𝓝 (r, t), DifferentiableAt ℝ F p :=
    (hφ.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) (r, t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hseg : ContinuousAt (fun s : ℝ ↦ (r, s)) t :=
    continuousAt_const.prodMk continuousAt_id
  have hseg_d : HasDerivAt (fun s : ℝ ↦ (r, s)) (0, (1 : ℝ)) t :=
    (hasDerivAt_const t r).prodMk (hasDerivAt_id t)
  let L : (E × ℝ →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ E ℝ))
  have hcomp : HasDerivAt (fun s ↦ L (fderiv ℝ F (r, s)))
      (L (fderiv ℝ (fderiv ℝ F) (r, t) (0, 1))) t :=
    L.hasFDerivAt.comp_hasDerivAt t (hDF_d.hasFDerivAt.comp_hasDerivAt t hseg_d)
  have heq : (fun t' ↦ gradient (fun y ↦ φ y t') r) =ᶠ[𝓝 t] fun s ↦ L (fderiv ℝ F (r, s)) := by
    filter_upwards [hseg.preimage_mem_nhds hF_ev] with s hs
    have hfs : HasFDerivAt (fun y ↦ φ y s)
        ((fderiv ℝ F (r, s)).comp (ContinuousLinearMap.inl ℝ E ℝ)) r := by
      have hslice : HasFDerivAt (fun y : E ↦ (y, s)) (ContinuousLinearMap.inl ℝ E ℝ) r := by
        simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id r).prodMk (hasFDerivAt_const s r)
      exact hs.hasFDerivAt.comp r hslice
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ φ y s) r) =
      (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ F (r, s)).comp (ContinuousLinearMap.inl ℝ E ℝ))
    rw [hfs.fderiv]
  exact hcomp.congr_of_eventuallyEq heq

omit [CompleteSpace E] in
private lemma hasFDerivAt_spatial_deriv_time {φ : E → ℝ → ℝ} {r : E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (r, t)) :
    HasFDerivAt (fun y ↦ deriv (fun t' ↦ φ y t') t)
      (((ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (r, t))).comp
          (ContinuousLinearMap.inl ℝ E ℝ)) r := by
  let F : E × ℝ → ℝ := Function.uncurry φ
  have hF_ev : ∀ᶠ p in 𝓝 (r, t), DifferentiableAt ℝ F p :=
    (hφ.eventually (by norm_num)).mono fun p hp ↦ hp.differentiableAt (by norm_num)
  have hDF_d : DifferentiableAt ℝ (fderiv ℝ F) (r, t) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hslice_cont : ContinuousAt (fun y : E ↦ (y, t)) r :=
    continuousAt_id.prodMk continuousAt_const
  have hslice_d : HasFDerivAt (fun y : E ↦ (y, t)) (ContinuousLinearMap.inl ℝ E ℝ) r := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id r).prodMk (hasFDerivAt_const t r)
  let M : (E × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))
  have hcomp : HasFDerivAt (fun y ↦ M (fderiv ℝ F (y, t)))
      ((M.comp (fderiv ℝ (fderiv ℝ F) (r, t))).comp (ContinuousLinearMap.inl ℝ E ℝ)) r :=
    M.hasFDerivAt.comp r (hDF_d.hasFDerivAt.comp r hslice_d)
  have heq : (fun y ↦ deriv (fun t' ↦ φ y t') t) =ᶠ[𝓝 r] fun y ↦ M (fderiv ℝ F (y, t)) := by
    filter_upwards [hslice_cont.preimage_mem_nhds hF_ev] with y hy
    have hft : HasDerivAt (fun t' ↦ φ y t') (fderiv ℝ F (y, t) (0, 1)) t :=
      hy.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    exact hft.deriv
  exact hcomp.congr_of_eventuallyEq heq

/-- **Commutation of time differentiation and spatial gradient**: for any `C²` spacetime scalar
field `φ : E → ℝ → ℝ` at `(r, t)`,
`∂_t (∇ φ)(r, t) = ∇ (y ↦ ∂_t φ(y, t))(r)`. -/
theorem deriv_time_gradient_eq_gradient_deriv_time {φ : E → ℝ → ℝ} {r : E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (r, t)) :
    deriv (fun t' ↦ gradient (fun y ↦ φ y t') r) t =
      gradient (fun y ↦ deriv (fun t' ↦ φ y t') t) r := by
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [(hasDerivAt_time_gradient hφ).deriv, inner_gradient_left,
    (hasFDerivAt_spatial_deriv_time hφ).fderiv]
  simp only [toDual_symm_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.apply_apply]
  exact hφ.isSymmSndFDerivAt (by norm_num) (0, 1) (h, 0)

/-- **Self-advection identity**: subtracting the kinetic-energy gradient `(1 / 2) • ∇ (‖v‖²)`
from `(∂_t + L_v) v` yields the Eulerian material acceleration `∂_t v + (v · ∇) v`. -/
theorem advect1Form_self {v : E → ℝ → E} {r : E} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' t) r) :
    advect1Form v v r t - (1 / 2 : ℝ) • gradient (fun y ↦ ‖v y t‖ ^ 2) r =
      deriv (fun t' ↦ v r t') t +
        TauCeti.PDE.directionalConvection (fun r' ↦ v r' t) (fun r' ↦ v r' t) r := by
  rw [advect1Form_def, lieDeriv1Form_self hv]
  abel

/-- **Advection of an exact 1-form**: for `φ` of class `C²` at `(r, t)` and `v(·, t)`
differentiable at `r`,
`(∂_t + L_v)(∇ φ)(r, t) = ∇ (y ↦ ∂_t φ(y, t) + ⟨v(y, t), ∇ φ(y, t)⟩)(r)`. -/
theorem advect1Form_gradient {v : E → ℝ → E} {φ : E → ℝ → ℝ} {r : E} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 (Function.uncurry φ) (r, t))
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' t) r) :
    advect1Form v (fun r' t' ↦ gradient (fun y ↦ φ y t') r') r t =
      gradient (fun y ↦ deriv (fun t' ↦ φ y t') t +
        ⟪v y t, gradient (fun z ↦ φ z t) y⟫_ℝ) r := by
  have hφ_r : ContDiffAt ℝ 2 (fun y ↦ φ y t) r :=
    hφ.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hgrad_d : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ φ z t) y) r :=
    (hφ_r.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_t : DifferentiableAt ℝ (fun y ↦ deriv (fun t' ↦ φ y t') t) r :=
    (hasFDerivAt_spatial_deriv_time hφ).differentiableAt
  have hd_in : DifferentiableAt ℝ (fun y ↦ ⟪v y t, gradient (fun z ↦ φ z t) y⟫_ℝ) r :=
    hv.inner ℝ hgrad_d
  rw [advect1Form_def, deriv_time_gradient_eq_gradient_deriv_time hφ,
    lieDeriv1Form_gradient hv hφ_r]
  exact (TauCeti.gradient_add hd_t hd_in).symm

/-- **Advection product rule for a Clebsch 1-form**: for `w` differentiable in time and space,
`ζ` of class `C²` at `(r, t)`, and `v(·, t)` differentiable at `r`,
`(∂_t + L_v)(w • ∇ ζ)(r, t) = (D_t w) • ∇ ζ + w • ∇ (D_t ζ)`. -/
theorem advect1Form_smul_gradient {v : E → ℝ → E} {w ζ : E → ℝ → ℝ} {r : E} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' t) r)
    (hw_t : DifferentiableAt ℝ (fun t' ↦ w r t') t)
    (hw_r : DifferentiableAt ℝ (fun r' ↦ w r' t) r)
    (hζ : ContDiffAt ℝ 2 (Function.uncurry ζ) (r, t)) :
    advect1Form v (fun r' t' ↦ w r' t' • gradient (fun y ↦ ζ y t') r') r t =
      (deriv (fun t' ↦ w r t') t + ⟪v r t, gradient (fun r' ↦ w r' t) r⟫_ℝ) •
          gradient (fun y ↦ ζ y t) r +
        w r t • gradient (fun y ↦ deriv (fun t' ↦ ζ y t') t +
          ⟪v y t, gradient (fun z ↦ ζ z t) y⟫_ℝ) r := by
  have hζ_r : ContDiffAt ℝ 2 (fun y ↦ ζ y t) r :=
    hζ.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hgrad_t : DifferentiableAt ℝ (fun t' ↦ gradient (fun y ↦ ζ y t') r) t :=
    (hasDerivAt_time_gradient hζ).differentiableAt
  have hgrad_r : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ ζ z t) y) r :=
    (hζ_r.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hd_t : DifferentiableAt ℝ (fun y ↦ deriv (fun t' ↦ ζ y t') t) r :=
    (hasFDerivAt_spatial_deriv_time hζ).differentiableAt
  have hd_in : DifferentiableAt ℝ (fun y ↦ ⟪v y t, gradient (fun z ↦ ζ z t) y⟫_ℝ) r :=
    hv.inner ℝ hgrad_r
  rw [advect1Form_def, deriv_fun_smul hw_t hgrad_t,
    deriv_time_gradient_eq_gradient_deriv_time hζ,
    lieDeriv1Form_smul_gradient hv hw_r hζ_r,
    show (fun y ↦ deriv (fun t' ↦ ζ y t') t + ⟪v y t, gradient (fun z ↦ ζ z t) y⟫_ℝ) =
      (fun y ↦ deriv (fun t' ↦ ζ y t') t) + (fun y ↦ ⟪v y t, gradient (fun z ↦ ζ z t) y⟫_ℝ)
      from rfl,
    TauCeti.gradient_add hd_t hd_in, add_smul, smul_add]
  abel

end LieDerivativeCalculus

section Advect2FormCalculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Time-dependent advection operator `∂_t D + div (D • v)` for a scalar density / top-form
coefficient `D : E → ℝ → ℝ` advected by `v : E → ℝ → E`, evaluated at `(r, t)`. -/
def advect2Form (v : E → ℝ → E) (D : E → ℝ → ℝ) (r : E) (t : ℝ) : ℝ :=
  deriv (fun t' ↦ D r t') t + TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' t • v r' t) r

/-- Definitional formula for `advect2Form`. -/
theorem advect2Form_def (v : E → ℝ → E) (D : E → ℝ → ℝ) (r : E) (t : ℝ) :
    advect2Form v D r t =
      deriv (fun t' ↦ D r t') t + TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' t • v r' t) r := by rfl

/-- Evaluation formula for `advect2Form`. -/
@[simp, grind =]
theorem advect2Form_apply (v : E → ℝ → E) (D : E → ℝ → ℝ) (r : E) (t : ℝ) :
    advect2Form v D r t =
      deriv (fun t' ↦ D r t') t + TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' t • v r' t) r := by rfl

/-- **Expanded continuity / 2-form advection operator**: for `D(·, t)` and `v(·, t)`
differentiable at `r`,
`∂_t D + div (D • v) = ∂_t D + ⟨∇ D, v⟩ + D · div v`. -/
theorem advect2Form_eq_expand [FiniteDimensional ℝ E] {v : E → ℝ → E} {D : E → ℝ → ℝ}
    {r : E} {t : ℝ}
    (hD : DifferentiableAt ℝ (fun r' ↦ D r' t) r)
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' t) r) :
    advect2Form v D r t =
      deriv (fun t' ↦ D r t') t +
        ⟪gradient (fun r' ↦ D r' t) r, v r t⟫_ℝ +
        D r t * TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' t) r := by
  rw [advect2Form_def, pointwiseDiv_smul_eq hD hv, add_assoc]

end Advect2FormCalculus

/-! ### Section 4: Exterior derivative commutes with Lie derivative in 2D -/

section CurlLieCommutation

/-- **2D Cartan commutation (`d ∘ L_v = L_v ∘ d`)**: for `C²` planar vector fields
`v, α : ℝ² → ℝ²` at `r`, the 2D scalar curl of the Lie derivative `L_v α` equals the divergence
of the vorticity flux `(curl₂D α) • v`:
`curl₂D (L_v α)(r) = div ((curl₂D α) • v)(r)`. -/
theorem scalarCurl2D_lieDeriv1Form
    {v α : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r : EuclideanSpace ℝ (Fin 2)}
    (hv : ContDiffAt ℝ 2 v r) (hα : ContDiffAt ℝ 2 α r) :
    TauCeti.PDE.scalarCurl2D (lieDeriv1Form v α) r =
      TauCeti.PDE.pointwiseDiv (fun y ↦ TauCeti.PDE.scalarCurl2D α y • v y) r := by
  have hv_ev : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 v y := hv.eventually (by norm_num)
  have hα_ev : ∀ᶠ y in 𝓝 r, ContDiffAt ℝ 2 α y := hα.eventually (by norm_num)
  have hv_d : DifferentiableAt ℝ v r := hv.differentiableAt (by norm_num)
  have hα_d : DifferentiableAt ℝ α r := hα.differentiableAt (by norm_num)
  have hDv_d : DifferentiableAt ℝ (fderiv ℝ v) r :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDα_d : DifferentiableAt ℝ (fderiv ℝ α) r :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hvc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ v y j) r := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp r hv_d
  have hαc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ α y j) r := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp r hα_d
  have hDv_c : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single i 1) j) r := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp r
      (hDv_d.clm_apply (differentiableAt_const _))
  have hDα_c : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single i 1) j) r := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp r
      (hDα_d.clm_apply (differentiableAt_const _))
  have hsymm_v : ∀ (i j k : Fin 2),
      fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single i 1) k) r (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single j 1) k) r
          (EuclideanSpace.single i 1) := fun i j k ↦ by
    have hck : ContDiffAt ℝ 2 (fun y ↦ v y k) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp r hv
    have hswap : ∀ a : Fin 2, (fun y ↦ fderiv ℝ v y (EuclideanSpace.single a 1) k) =ᶠ[𝓝 r]
        fun y ↦ fderiv ℝ (fun z ↦ v z k) y (EuclideanSpace.single a 1) := fun a ↦
      hv_ev.mono fun y hy ↦ (fderiv_vec2_coord (hy.differentiableAt (by norm_num)) k _).symm
    rw [(hswap i).fderiv_eq, (hswap j).fderiv_eq]
    exact snd_fderiv_symm_vec2 hck j i
  have hsymm_α : ∀ (i j k : Fin 2),
      fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single i 1) k) r (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single j 1) k) r
          (EuclideanSpace.single i 1) := fun i j k ↦ by
    have hck : ContDiffAt ℝ 2 (fun y ↦ α y k) r :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp r hα
    have hswap : ∀ a : Fin 2, (fun y ↦ fderiv ℝ α y (EuclideanSpace.single a 1) k) =ᶠ[𝓝 r]
        fun y ↦ fderiv ℝ (fun z ↦ α z k) y (EuclideanSpace.single a 1) := fun a ↦
      hα_ev.mono fun y hy ↦ (fderiv_vec2_coord (hy.differentiableAt (by norm_num)) k _).symm
    rw [(hswap i).fderiv_eq, (hswap j).fderiv_eq]
    exact snd_fderiv_symm_vec2 hck j i
  have hlie_coord : ∀ k : Fin 2, (fun y ↦ lieDeriv1Form v α y k) = fun y ↦
      (v y 0 * fderiv ℝ α y (EuclideanSpace.single 0 1) k +
        v y 1 * fderiv ℝ α y (EuclideanSpace.single 1 1) k) +
      (α y 0 * fderiv ℝ v y (EuclideanSpace.single k 1) 0 +
        α y 1 * fderiv ℝ v y (EuclideanSpace.single k 1) 1) := fun k ↦ funext fun y ↦ by
    have hinner : ⟪lieDeriv1Form v α y, EuclideanSpace.single k 1⟫_ℝ = lieDeriv1Form v α y k := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases k <;> simp
    rw [← hinner, inner_lieDeriv1Form_apply]
    have h1 : ⟪fderiv ℝ α y (v y), EuclideanSpace.single k 1⟫_ℝ =
        v y 0 * fderiv ℝ α y (EuclideanSpace.single 0 1) k +
          v y 1 * fderiv ℝ α y (EuclideanSpace.single 1 1) k := by
      have hcoord_inner :
          ⟪fderiv ℝ α y (v y), EuclideanSpace.single k 1⟫_ℝ = fderiv ℝ α y (v y) k := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        fin_cases k <;> simp
      rw [hcoord_inner]
      conv_lhs => rw [vec2_eq_sum_single (v y)]
      simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h2 : ⟪α y, fderiv ℝ v y (EuclideanSpace.single k 1)⟫_ℝ =
        α y 0 * fderiv ℝ v y (EuclideanSpace.single k 1) 0 +
          α y 1 * fderiv ℝ v y (EuclideanSpace.single k 1) 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [h1, h2]
  have hlie_cd : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ lieDeriv1Form v α y k) r := fun k ↦ by
    rw [hlie_coord k]
    exact (((hvc 0).fun_mul (hDα_c 0 k)).fun_add ((hvc 1).fun_mul (hDα_c 1 k))).fun_add
      (((hαc 0).fun_mul (hDv_c k 0)).fun_add ((hαc 1).fun_mul (hDv_c k 1)))
  have hlie_d : DifferentiableAt ℝ (lieDeriv1Form v α) r :=
    differentiableAt_vec2_of_coords (hlie_cd 0) (hlie_cd 1)
  have hd_lie : ∀ (i k : Fin 2),
      fderiv ℝ (fun y ↦ lieDeriv1Form v α y k) r (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ v y 0) r (EuclideanSpace.single i 1) *
          fderiv ℝ α r (EuclideanSpace.single 0 1) k +
        v r 0 * fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single 0 1) k) r
          (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ v y 1) r (EuclideanSpace.single i 1) *
          fderiv ℝ α r (EuclideanSpace.single 1 1) k +
        v r 1 * fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single 1 1) k) r
          (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ α y 0) r (EuclideanSpace.single i 1) *
          fderiv ℝ v r (EuclideanSpace.single k 1) 0 +
        α r 0 * fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1) 0) r
          (EuclideanSpace.single i 1) +
        fderiv ℝ (fun y ↦ α y 1) r (EuclideanSpace.single i 1) *
          fderiv ℝ v r (EuclideanSpace.single k 1) 1 +
        α r 1 * fderiv ℝ (fun y ↦ fderiv ℝ v y (EuclideanSpace.single k 1) 1) r
          (EuclideanSpace.single i 1) := fun i k ↦ by
    rw [hlie_coord k,
      fderiv_fun_add (((hvc 0).fun_mul (hDα_c 0 k)).fun_add ((hvc 1).fun_mul (hDα_c 1 k)))
        (((hαc 0).fun_mul (hDv_c k 0)).fun_add ((hαc 1).fun_mul (hDv_c k 1))),
      fderiv_fun_add ((hvc 0).fun_mul (hDα_c 0 k)) ((hvc 1).fun_mul (hDα_c 1 k)),
      fderiv_fun_add ((hαc 0).fun_mul (hDv_c k 0)) ((hαc 1).fun_mul (hDv_c k 1)),
      fderiv_fun_mul (hvc 0) (hDα_c 0 k), fderiv_fun_mul (hvc 1) (hDα_c 1 k),
      fderiv_fun_mul (hαc 0) (hDv_c k 0), fderiv_fun_mul (hαc 1) (hDv_c k 1)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hcurl_d : DifferentiableAt ℝ (TauCeti.PDE.scalarCurl2D α) r := by
    rw [show TauCeti.PDE.scalarCurl2D α = fun y ↦
      fderiv ℝ α y (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ α y (EuclideanSpace.single 1 1) 0 from funext (TauCeti.PDE.scalarCurl2D_def α)]
    exact (hDα_c 0 1).fun_sub (hDα_c 1 0)
  have hgrad_curl : ∀ i : Fin 2, gradient (TauCeti.PDE.scalarCurl2D α) r i =
      fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single 0 1) 1) r (EuclideanSpace.single i 1) -
        fderiv ℝ (fun y ↦ fderiv ℝ α y (EuclideanSpace.single 1 1) 0) r
          (EuclideanSpace.single i 1) := fun i ↦ by
    rw [grad_vec2_coord,
      show TauCeti.PDE.scalarCurl2D α = fun y ↦
        fderiv ℝ α y (EuclideanSpace.single 0 1) 1 -
          fderiv ℝ α y (EuclideanSpace.single 1 1) 0 from funext (TauCeti.PDE.scalarCurl2D_def α),
      fderiv_fun_sub (hDα_c 0 1) (hDα_c 1 0), sub_apply]
  rw [pointwiseDiv_smul_eq hcurl_d hv_d, TauCeti.PDE.scalarCurl2D_def,
    ← fderiv_vec2_coord hlie_d 1, ← fderiv_vec2_coord hlie_d 0,
    hd_lie 0 1, hd_lie 1 0, PiLp.inner_apply, Fin.sum_univ_two,
    TauCeti.PDE.pointwiseDiv_euclideanFinTwo_eq, TauCeti.PDE.scalarCurl2D_def]
  simp only [RCLike.inner_apply, conj_trivial, hgrad_curl 0, hgrad_curl 1,
    fderiv_vec2_coord hv_d 0, fderiv_vec2_coord hv_d 1,
    fderiv_vec2_coord hα_d 0, fderiv_vec2_coord hα_d 1]
  rw [hsymm_α 0 1 0, hsymm_α 1 0 1, hsymm_v 1 0 0, hsymm_v 1 0 1]
  ring

end CurlLieCommutation

/-! ### Section 5: Non-vacuous rotational Clebsch example -/

section ConcreteWitness

/-- **Concrete rotational fluid witness**: for the rigid-body rotation
`v(r) = (-r₁, r₀)` with Clebsch potentials `φ(r) = -r₀ r₁`, `w(r) = 2 r₀`, and `ζ(r) = r₁`,
we verify simultaneously that:
1. `v = ∇ φ + w • ∇ ζ` (genuine Clebsch decomposition),
2. `jacobian2D w ζ r = 2` (non-vanishing planar Jacobian),
3. `scalarCurl2D (w • ∇ ζ) r = 2` (matching `jacobian2D w ζ r` and `scalarCurl2D v r`),
4. `lieDeriv1Form v v r = directionalConvection v v r + (1 / 2) • ∇ (‖v‖²)(r)` and
   `lieDeriv1Form v v r = 0` (the rotational 1-form is invariant under its own flow, while
   `(v · ∇) v(r) = -r` and `(1 / 2) • ∇ (‖v‖²)(r) = r`). -/
theorem rotational_clebsch_surfaceCalculus_witness (r : EuclideanSpace ℝ (Fin 2)) :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -(y 0 * y 1)
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 2 * y 0
    let ζ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 1
    v r = gradient φ r + w r • gradient ζ r ∧
      jacobian2D w ζ r = 2 ∧
      TauCeti.PDE.scalarCurl2D (fun y ↦ w y • gradient ζ y) r = 2 ∧
      lieDeriv1Form v v r =
        TauCeti.PDE.directionalConvection v v r + (1 / 2 : ℝ) • gradient (fun y ↦ ‖v y‖ ^ 2) r ∧
      lieDeriv1Form v v r = 0 := by
  intro v φ w ζ
  have hproj_d : ∀ i : Fin 2, ∀ y : Vec2, DifferentiableAt ℝ (fun z : Vec2 ↦ z i) y :=
    fun i y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hgrad_proj : ∀ (i : Fin 2) (y : Vec2),
      gradient (fun z : Vec2 ↦ z i) y = EuclideanSpace.single i 1 := fun i y ↦ by
    refine vec2_ext ?_ ?_ <;>
    · rw [grad_vec2_coord]
      have hfd : fderiv ℝ (fun z : Vec2 ↦ z i) y = EuclideanSpace.proj (𝕜 := ℝ) i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
      rw [hfd]
      fin_cases i <;> simp
  have hgrad_w : ∀ y : Vec2, gradient w y = (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 :=
    fun y ↦ by
      have hw_eq : w = (2 : ℝ) • fun z : Vec2 ↦ z 0 := funext fun _ ↦ rfl
      rw [hw_eq, TauCeti.gradient_const_smul, conj_trivial, hgrad_proj 0 y]
  have hgrad_ζ : ∀ y : Vec2, gradient ζ y = EuclideanSpace.single (1 : Fin 2) 1 :=
    fun y ↦ hgrad_proj 1 y
  have hgrad_φ : gradient φ r = WithLp.toLp 2 ![-(r 1), -(r 0)] := by
    have hfd : HasFDerivAt φ
        (-((r 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
          (r 0) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))) r := by
      have hmul := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := r)).fun_mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := r))
      simpa [φ, add_comm] using hmul.fun_neg
    refine vec2_ext ?_ ?_
    · rw [grad_vec2_coord, hfd.fderiv]
      simp
    · rw [grad_vec2_coord, hfd.fderiv]
      simp
  have hclebsch : v r = gradient φ r + w r • gradient ζ r := by
    refine vec2_ext ?_ ?_
    · simp [v, w, hgrad_φ, hgrad_ζ]
    · simp [v, w, hgrad_φ, hgrad_ζ]
      ring
  have hjac : jacobian2D w ζ r = 2 := by
    rw [jacobian2D_def, hgrad_w r, hgrad_ζ r]
    simp
  have hw_d : DifferentiableAt ℝ w r := (hproj_d 0 r).const_mul 2
  have hζ_c2 : ContDiffAt ℝ 2 ζ r :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hcurl : TauCeti.PDE.scalarCurl2D (fun y ↦ w y • gradient ζ y) r = 2 := by
    rw [scalarCurl2D_smul_gradient hw_d hζ_c2, hjac]
  have hv_d : DifferentiableAt ℝ v r :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.differentiableAt
  have hlie_self : lieDeriv1Form v v r =
      TauCeti.PDE.directionalConvection v v r + (1 / 2 : ℝ) • gradient (fun y ↦ ‖v y‖ ^ 2) r :=
    lieDeriv1Form_self hv_d
  have hnorm_sq : (fun y : Vec2 ↦ ‖v y‖ ^ 2) = fun y : Vec2 ↦ ‖y‖ ^ 2 :=
    funext fun y ↦ by simp [v]
  have hgrad_norm : gradient (fun y : Vec2 ↦ ‖y‖ ^ 2) r = (2 : ℝ) • r := by
    simpa using TauCeti.gradient_norm_sq_sub (0 : Vec2) r
  have hlie_zero : lieDeriv1Form v v r = 0 := by
    rw [hlie_self, TauCeti.PDE.directionalConvection_rotQuarterFinTwoₗᵢ_self,
      hnorm_sq, hgrad_norm, smul_smul]
    norm_num
  exact ⟨hclebsch, hjac, hcurl, hlie_self, hlie_zero⟩

end ConcreteWitness

end FreeSurfaceFluid

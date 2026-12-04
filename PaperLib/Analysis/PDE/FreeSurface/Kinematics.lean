module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Free-Surface Fluid Kinematics and Advection Commutation

This module develops the coordinate-free kinematic calculus for a fluid layer bounded below by a
moving bed `z = -B(r, t)` and above by a moving free surface `z = ζ(r, t)`, where the horizontal
variable `r` lies in a real normed (or Hilbert) space `E` and `z, t ∈ ℝ`.

## Main Definitions

- `FreeSurfaceFluid.fluidDomain` and `FreeSurfaceFluid.closedFluidDomain`: the open and closed
  instantaneous fluid domains between `z = -B(r, t)` and `z = ζ(r, t)`.
- `FreeSurfaceFluid.surfaceEval` and `FreeSurfaceFluid.bottomEval`: trace evaluation operators
  evaluating a bulk field `f(r, z, t)` along the free surface `z = ζ(r, t)` and the bottom
  `z = -B(r, t)`.
- `FreeSurfaceFluid.timeDeriv3D`, `FreeSurfaceFluid.vertDeriv3D`,
  `FreeSurfaceFluid.horizFDeriv3D`, `FreeSurfaceFluid.horizGrad3D`,
  `FreeSurfaceFluid.timeDeriv2D`, `FreeSurfaceFluid.horizFDeriv2D`,
  `FreeSurfaceFluid.horizGrad2D`: partial derivatives and horizontal gradients for bulk and
  surface fields.
- `FreeSurfaceFluid.materialDeriv3D` and `FreeSurfaceFluid.surfaceMaterialDeriv`: the bulk
  material derivative `D/Dt = ∂_t + v · ∇_r + w ∂_z` and the horizontal surface material
  derivative `∂_t + v_h · ∇_r`.
- `FreeSurfaceFluid.KinematicSurfaceBC` and `FreeSurfaceFluid.KinematicBottomBC`: the kinematic
  boundary conditions at the free surface and moving bed.

## Main Results

- `FreeSurfaceFluid.materialDeriv3D_levelSet_eq_zero_iff_kinematicSurfaceBC`: equivalence between
  the kinematic free-surface condition and vanishing material derivative of
  `L(r, z, t) = ζ(r, t) - z`.
- `FreeSurfaceFluid.timeDeriv2D_surfaceEval`, `FreeSurfaceFluid.horizFDeriv2D_surfaceEval`, and
  `FreeSurfaceFluid.horizGrad2D_surfaceEval`: chain rules for differentiating surface-evaluated
  fields, together with bottom-boundary analogues and explicit non-commutativity witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
- `FreeSurfaceFluid.surfaceEval_materialDeriv3D_eq_surfaceMaterialDeriv` and
  `FreeSurfaceFluid.bottomEval_materialDeriv3D_eq_surfaceMaterialDeriv`: the advection
  commutation identities showing that trace evaluation commutes with material differentiation
  under the kinematic boundary conditions.

All results are proved under standard Lean axioms.
-/

public section

open scoped InnerProductSpace

namespace FreeSurfaceFluid

section Domains

variable {E : Type*}

/-- The open instantaneous fluid domain between the bed `z = -B(r, t)` and the free surface
`z = ζ(r, t)`. -/
def fluidDomain (B ζ : E → ℝ → ℝ) (t : ℝ) : Set (E × ℝ) :=
  {x | -B x.1 t < x.2 ∧ x.2 < ζ x.1 t}

/-- Unfolding lemma for `fluidDomain`. -/
theorem fluidDomain_def (B ζ : E → ℝ → ℝ) (t : ℝ) :
    fluidDomain B ζ t = {x | -B x.1 t < x.2 ∧ x.2 < ζ x.1 t} := by
  rfl

/-- Membership characterization for `fluidDomain`. -/
@[simp]
theorem mem_fluidDomain (B ζ : E → ℝ → ℝ) (t : ℝ) (x : E × ℝ) :
    x ∈ fluidDomain B ζ t ↔ -B x.1 t < x.2 ∧ x.2 < ζ x.1 t := by
  rfl

/-- The closed instantaneous fluid domain between the bed `z = -B(r, t)` and the free surface
`z = ζ(r, t)`. -/
def closedFluidDomain (B ζ : E → ℝ → ℝ) (t : ℝ) : Set (E × ℝ) :=
  {x | -B x.1 t ≤ x.2 ∧ x.2 ≤ ζ x.1 t}

/-- Unfolding lemma for `closedFluidDomain`. -/
theorem closedFluidDomain_def (B ζ : E → ℝ → ℝ) (t : ℝ) :
    closedFluidDomain B ζ t = {x | -B x.1 t ≤ x.2 ∧ x.2 ≤ ζ x.1 t} := by
  rfl

/-- Membership characterization for `closedFluidDomain`. -/
@[simp]
theorem mem_closedFluidDomain (B ζ : E → ℝ → ℝ) (t : ℝ) (x : E × ℝ) :
    x ∈ closedFluidDomain B ζ t ↔ -B x.1 t ≤ x.2 ∧ x.2 ≤ ζ x.1 t := by
  rfl

/-- The open fluid domain is contained in the closed fluid domain. -/
theorem fluidDomain_subset_closedFluidDomain (B ζ : E → ℝ → ℝ) (t : ℝ) :
    fluidDomain B ζ t ⊆ closedFluidDomain B ζ t := by
  intro x hx
  exact ⟨hx.1.le, hx.2.le⟩

/-- If the bed and free-surface profiles are continuous in the horizontal variable at time `t`,
then the instantaneous fluid domain is open. -/
theorem isOpen_fluidDomain [TopologicalSpace E] {B ζ : E → ℝ → ℝ} {t : ℝ}
    (hB : Continuous (fun r ↦ B r t)) (hζ : Continuous (fun r ↦ ζ r t)) :
    IsOpen (fluidDomain B ζ t) := by
  have h1 : IsOpen {x : E × ℝ | -B x.1 t < x.2} :=
    isOpen_lt (hB.comp continuous_fst).neg continuous_snd
  have h2 : IsOpen {x : E × ℝ | x.2 < ζ x.1 t} :=
    isOpen_lt continuous_snd (hζ.comp continuous_fst)
  exact h1.inter h2

/-- If the bed and free-surface profiles are continuous in the horizontal variable at time `t`,
then the closed instantaneous fluid domain is closed. -/
theorem isClosed_closedFluidDomain [TopologicalSpace E] {B ζ : E → ℝ → ℝ} {t : ℝ}
    (hB : Continuous (fun r ↦ B r t)) (hζ : Continuous (fun r ↦ ζ r t)) :
    IsClosed (closedFluidDomain B ζ t) := by
  have h1 : IsClosed {x : E × ℝ | -B x.1 t ≤ x.2} :=
    isClosed_le (hB.comp continuous_fst).neg continuous_snd
  have h2 : IsClosed {x : E × ℝ | x.2 ≤ ζ x.1 t} :=
    isClosed_le continuous_snd (hζ.comp continuous_fst)
  exact h1.inter h2

end Domains

section TraceEvaluations

variable {E F : Type*}

/-- Evaluation of a bulk field `f(r, z, t)` along the free surface `z = ζ(r, t)`. -/
def surfaceEval (ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) : F :=
  f r (ζ r t) t

/-- Unfolding lemma for `surfaceEval`. -/
theorem surfaceEval_def (ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    surfaceEval ζ f = fun r t ↦ f r (ζ r t) t := by
  rfl

/-- Pointwise evaluation formula for `surfaceEval`. -/
@[simp]
theorem surfaceEval_apply (ζ : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) :
    surfaceEval ζ f r t = f r (ζ r t) t := by
  rfl

/-- Evaluation of a bulk field `f(r, z, t)` along the bottom boundary `z = -B(r, t)`. -/
def bottomEval (B : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) : F :=
  f r (-B r t) t

/-- Unfolding lemma for `bottomEval`. -/
theorem bottomEval_def (B : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    bottomEval B f = fun r t ↦ f r (-B r t) t := by
  rfl

/-- Pointwise evaluation formula for `bottomEval`. -/
@[simp]
theorem bottomEval_apply (B : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) (r : E) (t : ℝ) :
    bottomEval B f r t = f r (-B r t) t := by
  rfl

/-- Bottom evaluation along `z = -B(r, t)` coincides with surface evaluation along `-B`. -/
theorem bottomEval_eq_surfaceEval (B : E → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    bottomEval B f = surfaceEval (fun r t ↦ -B r t) f := by
  rfl

end TraceEvaluations

section Derivatives

section PartialDerivs

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Partial time derivative `∂_t f(r, z, t)` of a bulk field. -/
noncomputable def timeDeriv3D (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) : F :=
  deriv (fun t' ↦ f r z t') t

/-- Unfolding lemma for `timeDeriv3D`. -/
theorem timeDeriv3D_def (f : E → ℝ → ℝ → F) :
    timeDeriv3D f = fun r z t ↦ deriv (fun t' ↦ f r z t') t := by
  rfl

/-- Pointwise evaluation formula for `timeDeriv3D`. -/
@[simp]
theorem timeDeriv3D_apply (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) :
    timeDeriv3D f r z t = deriv (fun t' ↦ f r z t') t := by
  rfl

/-- Partial vertical derivative `∂_z f(r, z, t)` of a bulk field. -/
noncomputable def vertDeriv3D (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) : F :=
  deriv (fun z' ↦ f r z' t) z

/-- Unfolding lemma for `vertDeriv3D`. -/
theorem vertDeriv3D_def (f : E → ℝ → ℝ → F) :
    vertDeriv3D f = fun r z t ↦ deriv (fun z' ↦ f r z' t) z := by
  rfl

/-- Pointwise evaluation formula for `vertDeriv3D`. -/
@[simp]
theorem vertDeriv3D_apply (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) :
    vertDeriv3D f r z t = deriv (fun z' ↦ f r z' t) z := by
  rfl

/-- Partial time derivative `∂_t g(r, t)` of a surface field. -/
noncomputable def timeDeriv2D (g : E → ℝ → F) (r : E) (t : ℝ) : F :=
  deriv (fun t' ↦ g r t') t

/-- Unfolding lemma for `timeDeriv2D`. -/
theorem timeDeriv2D_def (g : E → ℝ → F) :
    timeDeriv2D g = fun r t ↦ deriv (fun t' ↦ g r t') t := by
  rfl

/-- Pointwise evaluation formula for `timeDeriv2D`. -/
@[simp]
theorem timeDeriv2D_apply (g : E → ℝ → F) (r : E) (t : ℝ) :
    timeDeriv2D g r t = deriv (fun t' ↦ g r t') t := by
  rfl

end PartialDerivs

section HorizFDerivs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Horizontal Fréchet derivative `D_r f(r, z, t)` of a bulk field. -/
noncomputable def horizFDeriv3D (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) : E →L[ℝ] F :=
  fderiv ℝ (fun r' ↦ f r' z t) r

/-- Unfolding lemma for `horizFDeriv3D`. -/
theorem horizFDeriv3D_def (f : E → ℝ → ℝ → F) :
    horizFDeriv3D f = fun r z t ↦ fderiv ℝ (fun r' ↦ f r' z t) r := by
  rfl

/-- Pointwise evaluation formula for `horizFDeriv3D`. -/
@[simp]
theorem horizFDeriv3D_apply (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) :
    horizFDeriv3D f r z t = fderiv ℝ (fun r' ↦ f r' z t) r := by
  rfl

/-- Horizontal Fréchet derivative `D_r g(r, t)` of a surface field. -/
noncomputable def horizFDeriv2D (g : E → ℝ → F) (r : E) (t : ℝ) : E →L[ℝ] F :=
  fderiv ℝ (fun r' ↦ g r' t) r

/-- Unfolding lemma for `horizFDeriv2D`. -/
theorem horizFDeriv2D_def (g : E → ℝ → F) :
    horizFDeriv2D g = fun r t ↦ fderiv ℝ (fun r' ↦ g r' t) r := by
  rfl

/-- Pointwise evaluation formula for `horizFDeriv2D`. -/
@[simp]
theorem horizFDeriv2D_apply (g : E → ℝ → F) (r : E) (t : ℝ) :
    horizFDeriv2D g r t = fderiv ℝ (fun r' ↦ g r' t) r := by
  rfl

/-- Bulk material derivative `D/Dt f = ∂_t f + D_r f (v) + w ∂_z f` along velocity `(v, w)`. -/
noncomputable def materialDeriv3D (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (f : E → ℝ → ℝ → F) (r : E) (z t : ℝ) : F :=
  timeDeriv3D f r z t + horizFDeriv3D f r z t (v r z t) + w r z t • vertDeriv3D f r z t

/-- Unfolding lemma for `materialDeriv3D`. -/
theorem materialDeriv3D_def (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (f : E → ℝ → ℝ → F) :
    materialDeriv3D v w f =
      fun r z t ↦ timeDeriv3D f r z t + horizFDeriv3D f r z t (v r z t) +
        w r z t • vertDeriv3D f r z t := by
  rfl

/-- Pointwise evaluation formula for `materialDeriv3D`. -/
@[simp]
theorem materialDeriv3D_apply (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (f : E → ℝ → ℝ → F)
    (r : E) (z t : ℝ) :
    materialDeriv3D v w f r z t =
      timeDeriv3D f r z t + horizFDeriv3D f r z t (v r z t) +
        w r z t • vertDeriv3D f r z t := by
  rfl

/-- Surface material derivative `∂_t g + D_r g (v_h)` along a horizontal velocity field `v_h`. -/
noncomputable def surfaceMaterialDeriv (vh : E → ℝ → E) (g : E → ℝ → F) (r : E) (t : ℝ) : F :=
  timeDeriv2D g r t + horizFDeriv2D g r t (vh r t)

/-- Unfolding lemma for `surfaceMaterialDeriv`. -/
theorem surfaceMaterialDeriv_def (vh : E → ℝ → E) (g : E → ℝ → F) :
    surfaceMaterialDeriv vh g = fun r t ↦ timeDeriv2D g r t + horizFDeriv2D g r t (vh r t) := by
  rfl

/-- Pointwise evaluation formula for `surfaceMaterialDeriv`. -/
@[simp]
theorem surfaceMaterialDeriv_apply (vh : E → ℝ → E) (g : E → ℝ → F) (r : E) (t : ℝ) :
    surfaceMaterialDeriv vh g r t = timeDeriv2D g r t + horizFDeriv2D g r t (vh r t) := by
  rfl

end HorizFDerivs

section HorizGrads

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Horizontal gradient `∇_r f(r, z, t)` of a scalar bulk field. -/
noncomputable def horizGrad3D (f : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : E :=
  gradient (fun r' ↦ f r' z t) r

/-- Unfolding lemma for `horizGrad3D`. -/
theorem horizGrad3D_def (f : E → ℝ → ℝ → ℝ) :
    horizGrad3D f = fun r z t ↦ gradient (fun r' ↦ f r' z t) r := by
  rfl

/-- Pointwise evaluation formula for `horizGrad3D`. -/
@[simp]
theorem horizGrad3D_apply (f : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    horizGrad3D f r z t = gradient (fun r' ↦ f r' z t) r := by
  rfl

/-- Horizontal gradient `∇_r g(r, t)` of a scalar surface field. -/
noncomputable def horizGrad2D (g : E → ℝ → ℝ) (r : E) (t : ℝ) : E :=
  gradient (fun r' ↦ g r' t) r

/-- Unfolding lemma for `horizGrad2D`. -/
theorem horizGrad2D_def (g : E → ℝ → ℝ) :
    horizGrad2D g = fun r t ↦ gradient (fun r' ↦ g r' t) r := by
  rfl

/-- Pointwise evaluation formula for `horizGrad2D`. -/
@[simp]
theorem horizGrad2D_apply (g : E → ℝ → ℝ) (r : E) (t : ℝ) :
    horizGrad2D g r t = gradient (fun r' ↦ g r' t) r := by
  rfl

/-- For a scalar bulk field, the horizontal Fréchet derivative acts by inner product with the
horizontal gradient. -/
theorem horizFDeriv3D_scalar_apply (f : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) (h : E) :
    horizFDeriv3D f r z t h = ⟪horizGrad3D f r z t, h⟫_ℝ := by
  rw [horizFDeriv3D_apply, horizGrad3D_apply]
  exact (inner_gradient_left (f := fun r' ↦ f r' z t) (x := r) (y := h)).symm

/-- For a scalar surface field, the horizontal Fréchet derivative acts by inner product with the
horizontal gradient. -/
theorem horizFDeriv2D_scalar_apply (g : E → ℝ → ℝ) (r : E) (t : ℝ) (h : E) :
    horizFDeriv2D g r t h = ⟪horizGrad2D g r t, h⟫_ℝ := by
  rw [horizFDeriv2D_apply, horizGrad2D_apply]
  exact (inner_gradient_left (f := fun r' ↦ g r' t) (x := r) (y := h)).symm

/-- Inner-product expression for the bulk material derivative of a scalar field. -/
theorem materialDeriv3D_scalar_eq (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (f : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    materialDeriv3D v w f r z t =
      timeDeriv3D f r z t + ⟪v r z t, horizGrad3D f r z t⟫_ℝ +
        w r z t * vertDeriv3D f r z t := by
  rw [materialDeriv3D_apply, horizFDeriv3D_scalar_apply, real_inner_comm, smul_eq_mul]

/-- Inner-product expression for the surface material derivative of a scalar field. -/
theorem surfaceMaterialDeriv_scalar_eq (vh : E → ℝ → E) (g : E → ℝ → ℝ) (r : E) (t : ℝ) :
    surfaceMaterialDeriv vh g r t = timeDeriv2D g r t + ⟪vh r t, horizGrad2D g r t⟫_ℝ := by
  rw [surfaceMaterialDeriv_apply, horizFDeriv2D_scalar_apply, real_inner_comm]

end HorizGrads

end Derivatives

section KinematicBC

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The kinematic boundary condition at the free surface `z = ζ(r, t)`:
`w(r, ζ(r, t), t) = ∂_t ζ(r, t) + D_r ζ(r, t)(v(r, ζ(r, t), t))`. -/
def KinematicSurfaceBC (ζ : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) : Prop :=
  surfaceEval ζ w r t = surfaceMaterialDeriv (surfaceEval ζ v) ζ r t

/-- Unfolding lemma for `KinematicSurfaceBC`. -/
theorem kinematicSurfaceBC_def (ζ : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) :
    KinematicSurfaceBC ζ v w =
      fun r t ↦ surfaceEval ζ w r t = surfaceMaterialDeriv (surfaceEval ζ v) ζ r t := by
  rfl

/-- Pointwise characterization of `KinematicSurfaceBC`. -/
@[simp]
theorem kinematicSurfaceBC_iff (ζ : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) :
    KinematicSurfaceBC ζ v w r t ↔
      surfaceEval ζ w r t = surfaceMaterialDeriv (surfaceEval ζ v) ζ r t := by
  rfl

/-- The kinematic boundary condition at the moving bed `z = -B(r, t)`:
`w(r, -B(r, t), t) = -(∂_t B(r, t) + D_r B(r, t)(v(r, -B(r, t), t)))`. -/
def KinematicBottomBC (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) : Prop :=
  bottomEval B w r t = -surfaceMaterialDeriv (bottomEval B v) B r t

/-- Unfolding lemma for `KinematicBottomBC`. -/
theorem kinematicBottomBC_def (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) :
    KinematicBottomBC B v w =
      fun r t ↦ bottomEval B w r t = -surfaceMaterialDeriv (bottomEval B v) B r t := by
  rfl

/-- Pointwise characterization of `KinematicBottomBC`. -/
@[simp]
theorem kinematicBottomBC_iff (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) :
    KinematicBottomBC B v w r t ↔
      bottomEval B w r t = -surfaceMaterialDeriv (bottomEval B v) B r t := by
  rfl

/-- The kinematic bottom condition for bed depth `B` is equivalent to the kinematic surface
condition for the bed elevation `-B`. -/
theorem kinematicBottomBC_iff_kinematicSurfaceBC_neg (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) (r : E) (t : ℝ) :
    KinematicBottomBC B v w r t ↔ KinematicSurfaceBC (fun r' t' ↦ -B r' t') v w r t := by
  have ht : timeDeriv2D (fun r' t' ↦ -B r' t') r t = -timeDeriv2D B r t := by
    simp [timeDeriv2D_apply]
  have hr : horizFDeriv2D (fun r' t' ↦ -B r' t') r t = -horizFDeriv2D B r t := by
    simp [horizFDeriv2D_apply]
  simp only [kinematicBottomBC_iff, kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply,
    bottomEval_apply, surfaceEval_apply, ht, hr, neg_apply, neg_add]

/-- The level-set function `L(r, z, t) = ζ(r, t) - z` has vanishing material derivative on
`z = ζ(r, t)` if and only if the velocity field satisfies the kinematic free-surface condition. -/
theorem materialDeriv3D_levelSet_eq_zero_iff_kinematicSurfaceBC
    (ζ : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (r : E) (t : ℝ) :
    materialDeriv3D v w (fun r' z' t' ↦ ζ r' t' - z') r (ζ r t) t = 0 ↔
      KinematicSurfaceBC ζ v w r t := by
  have ht : timeDeriv3D (fun r' z' t' ↦ ζ r' t' - z') r (ζ r t) t = timeDeriv2D ζ r t := by
    simp [timeDeriv3D_apply, timeDeriv2D_apply]
  have hr : horizFDeriv3D (fun r' z' t' ↦ ζ r' t' - z') r (ζ r t) t = horizFDeriv2D ζ r t := by
    simpa [horizFDeriv3D_apply, horizFDeriv2D_apply] using
      fderiv_sub_const (f := fun r' ↦ ζ r' t) (x := r) (𝕜 := ℝ) (ζ r t)
  have hz : vertDeriv3D (fun r' z' t' ↦ ζ r' t' - z') r (ζ r t) t = -1 := by
    have h : HasDerivAt (fun z' : ℝ ↦ ζ r t - z') (0 - 1) (ζ r t) :=
      (hasDerivAt_const (ζ r t) (ζ r t)).sub (hasDerivAt_id (ζ r t))
    rw [vertDeriv3D_apply, h.deriv]
    ring
  rw [materialDeriv3D_apply, ht, hr, hz, smul_eq_mul, mul_neg_one, ← sub_eq_add_neg,
    sub_eq_zero, kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply, surfaceEval_apply,
    surfaceEval_apply, eq_comm]

/-- The bottom level-set function `L_B(r, z, t) = z + B(r, t)` has vanishing material derivative
on `z = -B(r, t)` if and only if the velocity field satisfies the kinematic bottom condition. -/
theorem materialDeriv3D_bottomLevelSet_eq_zero_iff_kinematicBottomBC
    (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (r : E) (t : ℝ) :
    materialDeriv3D v w (fun r' z' t' ↦ z' + B r' t') r (-B r t) t = 0 ↔
      KinematicBottomBC B v w r t := by
  have ht : timeDeriv3D (fun r' z' t' ↦ z' + B r' t') r (-B r t) t = timeDeriv2D B r t := by
    simp [timeDeriv3D_apply, timeDeriv2D_apply]
  have hr : horizFDeriv3D (fun r' z' t' ↦ z' + B r' t') r (-B r t) t = horizFDeriv2D B r t := by
    simp [horizFDeriv3D_apply, horizFDeriv2D_apply]
  have hz : vertDeriv3D (fun r' z' t' ↦ z' + B r' t') r (-B r t) t = 1 := by
    have h : HasDerivAt (fun z' : ℝ ↦ z' + B r t) (1 + 0) (-B r t) :=
      (hasDerivAt_id (-B r t)).add (hasDerivAt_const (-B r t) (B r t))
    rw [vertDeriv3D_apply, h.deriv]
    ring
  rw [materialDeriv3D_apply, ht, hr, hz, smul_eq_mul, mul_one, kinematicBottomBC_iff,
    surfaceMaterialDeriv_apply, bottomEval_apply, bottomEval_apply, add_eq_zero_iff_eq_neg']

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner-product form of the kinematic free-surface boundary condition. -/
theorem kinematicSurfaceBC_iff_inner (ζ : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) :
    KinematicSurfaceBC ζ v w r t ↔
      surfaceEval ζ w r t =
        timeDeriv2D ζ r t + ⟪surfaceEval ζ v r t, horizGrad2D ζ r t⟫_ℝ := by
  rw [kinematicSurfaceBC_iff, surfaceMaterialDeriv_scalar_eq]

/-- Inner-product form of the kinematic bottom boundary condition. -/
theorem kinematicBottomBC_iff_inner (B : E → ℝ → ℝ) (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ)
    (r : E) (t : ℝ) :
    KinematicBottomBC B v w r t ↔
      bottomEval B w r t =
        -(timeDeriv2D B r t + ⟪bottomEval B v r t, horizGrad2D B r t⟫_ℝ) := by
  rw [kinematicBottomBC_iff, surfaceMaterialDeriv_scalar_eq]

end InnerProduct

end KinematicBC

section ChainRules

section TimeChainRule

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Time-derivative chain rule (`HasDerivAt` form) for a bulk field evaluated on
`z = ζ(r, t)`. -/
theorem hasDerivAt_surfaceEval_time {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (ζ r t, t))
    (hζ : DifferentiableAt ℝ (fun t' ↦ ζ r t') t) :
    HasDerivAt (fun t' ↦ surfaceEval ζ f r t')
      (surfaceEval ζ (timeDeriv3D f) r t +
        timeDeriv2D ζ r t • surfaceEval ζ (vertDeriv3D f) r t) t := by
  set Fq : ℝ × ℝ → F := fun q ↦ f r q.1 q.2
  set L : ℝ × ℝ →L[ℝ] F := fderiv ℝ Fq (ζ r t, t)
  have hFq : HasFDerivAt Fq L (ζ r t, t) := hf.hasFDerivAt
  have hγ : HasDerivAt (fun t' ↦ (ζ r t', t')) (timeDeriv2D ζ r t, (1 : ℝ)) t :=
    hζ.hasDerivAt.prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun t' ↦ f r (ζ r t') t') (L (timeDeriv2D ζ r t, 1)) t :=
    hFq.comp_hasDerivAt (f := fun t' ↦ (ζ r t', t')) t hγ
  have hz : vertDeriv3D f r (ζ r t) t = L (1, 0) := by
    have h1 : HasDerivAt (fun z' : ℝ ↦ (z', t)) ((1 : ℝ), (0 : ℝ)) (ζ r t) :=
      (hasDerivAt_id (ζ r t)).prodMk (hasDerivAt_const (ζ r t) t)
    exact (hFq.comp_hasDerivAt (ζ r t) h1).deriv
  have ht : timeDeriv3D f r (ζ r t) t = L (0, 1) := by
    have h2 : HasDerivAt (fun t' : ℝ ↦ (ζ r t, t')) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (ζ r t)).prodMk (hasDerivAt_id t)
    exact (hFq.comp_hasDerivAt t h2).deriv
  have hdecomp :
      (timeDeriv2D ζ r t, (1 : ℝ)) = (0, 1) + timeDeriv2D ζ r t • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  have hval : L (timeDeriv2D ζ r t, 1) =
      surfaceEval ζ (timeDeriv3D f) r t +
        timeDeriv2D ζ r t • surfaceEval ζ (vertDeriv3D f) r t := by
    rw [hdecomp, map_add, map_smul, ← ht, ← hz, surfaceEval_apply, surfaceEval_apply]
  simp only [surfaceEval_apply]
  rwa [hval] at hcomp

/-- Time-derivative chain rule for a bulk field evaluated on the free surface `z = ζ(r, t)`. -/
theorem timeDeriv2D_surfaceEval {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (ζ r t, t))
    (hζ : DifferentiableAt ℝ (fun t' ↦ ζ r t') t) :
    timeDeriv2D (surfaceEval ζ f) r t =
      surfaceEval ζ (timeDeriv3D f) r t +
        timeDeriv2D ζ r t • surfaceEval ζ (vertDeriv3D f) r t :=
  (hasDerivAt_surfaceEval_time hf hζ).deriv

/-- Time-derivative chain rule (`HasDerivAt` form) for a bulk field evaluated on
`z = -B(r, t)`. -/
theorem hasDerivAt_bottomEval_time {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (-B r t, t))
    (hB : DifferentiableAt ℝ (fun t' ↦ B r t') t) :
    HasDerivAt (fun t' ↦ bottomEval B f r t')
      (bottomEval B (timeDeriv3D f) r t -
        timeDeriv2D B r t • bottomEval B (vertDeriv3D f) r t) t := by
  have h := hasDerivAt_surfaceEval_time (ζ := fun r' t' ↦ -B r' t') hf hB.neg
  have hneg : timeDeriv2D (fun r' t' ↦ -B r' t') r t = -timeDeriv2D B r t := by
    simp [timeDeriv2D_apply]
  rw [hneg, neg_smul, ← sub_eq_add_neg] at h
  simpa [bottomEval_eq_surfaceEval] using h

/-- Time-derivative chain rule for a bulk field evaluated on the bottom `z = -B(r, t)`. -/
theorem timeDeriv2D_bottomEval {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (-B r t, t))
    (hB : DifferentiableAt ℝ (fun t' ↦ B r t') t) :
    timeDeriv2D (bottomEval B f) r t =
      bottomEval B (timeDeriv3D f) r t -
        timeDeriv2D B r t • bottomEval B (vertDeriv3D f) r t :=
  (hasDerivAt_bottomEval_time hf hB).deriv

end TimeChainRule

section HorizChainRule

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Horizontal Fréchet derivative chain rule (`HasFDerivAt` form) for a bulk field evaluated on
the free surface `z = ζ(r, t)`. -/
theorem hasFDerivAt_surfaceEval_horiz {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, ζ r t))
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) :
    HasFDerivAt (fun r' ↦ surfaceEval ζ f r' t)
      (surfaceEval ζ (horizFDeriv3D f) r t +
        (horizFDeriv2D ζ r t).smulRight (surfaceEval ζ (vertDeriv3D f) r t)) r := by
  set Gq : E × ℝ → F := fun q ↦ f q.1 q.2 t
  set L : E × ℝ →L[ℝ] F := fderiv ℝ Gq (r, ζ r t)
  have hGq : HasFDerivAt Gq L (r, ζ r t) := hf.hasFDerivAt
  have hγ : HasFDerivAt (fun r' ↦ (r', ζ r' t))
      ((ContinuousLinearMap.id ℝ E).prod (horizFDeriv2D ζ r t)) r :=
    (hasFDerivAt_id r).prodMk hζ.hasFDerivAt
  have hcomp : HasFDerivAt (fun r' ↦ f r' (ζ r' t) t)
      (L.comp ((ContinuousLinearMap.id ℝ E).prod (horizFDeriv2D ζ r t))) r :=
    hGq.comp (f := fun r' ↦ (r', ζ r' t)) r hγ
  have hr : horizFDeriv3D f r (ζ r t) t = L.comp (ContinuousLinearMap.inl ℝ E ℝ) := by
    have h1 : HasFDerivAt (fun r' : E ↦ (r', ζ r t)) (ContinuousLinearMap.inl ℝ E ℝ) r :=
      (hasFDerivAt_id r).prodMk (hasFDerivAt_const (ζ r t) r)
    exact (hGq.comp r h1).fderiv
  have hz : vertDeriv3D f r (ζ r t) t = L (0, 1) := by
    have h2 : HasDerivAt (fun z' : ℝ ↦ (r, z')) ((0 : E), (1 : ℝ)) (ζ r t) :=
      (hasDerivAt_const (ζ r t) r).prodMk (hasDerivAt_id (ζ r t))
    exact (hGq.comp_hasDerivAt (ζ r t) h2).deriv
  have heq : L.comp ((ContinuousLinearMap.id ℝ E).prod (horizFDeriv2D ζ r t)) =
      surfaceEval ζ (horizFDeriv3D f) r t +
        (horizFDeriv2D ζ r t).smulRight (surfaceEval ζ (vertDeriv3D f) r t) := by
    ext h
    have hdecomp : (h, horizFDeriv2D ζ r t h) =
        ContinuousLinearMap.inl ℝ E ℝ h + horizFDeriv2D ζ r t h • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      surfaceEval_apply, hr, hz]
    rw [hdecomp, map_add, map_smul]
  simp only [surfaceEval_apply]
  rwa [heq] at hcomp

/-- Horizontal Fréchet derivative chain rule for a bulk field evaluated on `z = ζ(r, t)`. -/
theorem horizFDeriv2D_surfaceEval {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, ζ r t))
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) (h : E) :
    horizFDeriv2D (surfaceEval ζ f) r t h =
      surfaceEval ζ (horizFDeriv3D f) r t h +
        horizFDeriv2D ζ r t h • surfaceEval ζ (vertDeriv3D f) r t := by
  have hfd := (hasFDerivAt_surfaceEval_horiz hf hζ).fderiv
  have happ := DFunLike.congr_fun hfd h
  simpa [horizFDeriv2D_apply] using happ

/-- Horizontal Fréchet derivative chain rule (`HasFDerivAt` form) for a bulk field evaluated on
the bottom boundary `z = -B(r, t)`. -/
theorem hasFDerivAt_bottomEval_horiz {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, -B r t))
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r) :
    HasFDerivAt (fun r' ↦ bottomEval B f r' t)
      (bottomEval B (horizFDeriv3D f) r t -
        (horizFDeriv2D B r t).smulRight (bottomEval B (vertDeriv3D f) r t)) r := by
  have h := hasFDerivAt_surfaceEval_horiz (ζ := fun r' t' ↦ -B r' t') hf hB.neg
  have hneg : horizFDeriv2D (fun r' t' ↦ -B r' t') r t = -horizFDeriv2D B r t := by
    simp [horizFDeriv2D_apply]
  rw [hneg] at h
  have hclm :
      surfaceEval (fun r' t' ↦ -B r' t') (horizFDeriv3D f) r t +
        (-horizFDeriv2D B r t).smulRight
          (surfaceEval (fun r' t' ↦ -B r' t') (vertDeriv3D f) r t) =
      bottomEval B (horizFDeriv3D f) r t -
        (horizFDeriv2D B r t).smulRight (bottomEval B (vertDeriv3D f) r t) := by
    ext v
    simp [sub_eq_add_neg]
  rw [hclm] at h
  simpa [bottomEval_eq_surfaceEval] using h

/-- Horizontal Fréchet derivative chain rule for a bulk field evaluated on `z = -B(r, t)`. -/
theorem horizFDeriv2D_bottomEval {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → F} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, -B r t))
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r) (h : E) :
    horizFDeriv2D (bottomEval B f) r t h =
      bottomEval B (horizFDeriv3D f) r t h -
        horizFDeriv2D B r t h • bottomEval B (vertDeriv3D f) r t := by
  have hfd := (hasFDerivAt_bottomEval_horiz hf hB).fderiv
  have happ := DFunLike.congr_fun hfd h
  simpa [horizFDeriv2D_apply] using happ

end HorizChainRule

section GradChainRule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Horizontal gradient chain rule (`HasGradientAt` form) for a scalar bulk field evaluated on
the free surface `z = ζ(r, t)`. -/
theorem hasGradientAt_surfaceEval_horiz {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → ℝ} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, ζ r t))
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) :
    HasGradientAt (fun r' ↦ surfaceEval ζ f r' t)
      (surfaceEval ζ (horizGrad3D f) r t +
        surfaceEval ζ (vertDeriv3D f) r t • horizGrad2D ζ r t) r := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfd := hasFDerivAt_surfaceEval_horiz hf hζ
  have heq :
      InnerProductSpace.toDual ℝ E
          (surfaceEval ζ (horizGrad3D f) r t +
            surfaceEval ζ (vertDeriv3D f) r t • horizGrad2D ζ r t) =
        surfaceEval ζ (horizFDeriv3D f) r t +
          (horizFDeriv2D ζ r t).smulRight (surfaceEval ζ (vertDeriv3D f) r t) := by
    ext h
    rw [InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left, conj_trivial]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, surfaceEval_apply,
      horizFDeriv3D_scalar_apply, horizFDeriv2D_scalar_apply, smul_eq_mul, mul_comm]
  rwa [heq]

/-- Horizontal gradient chain rule for a scalar bulk field evaluated on `z = ζ(r, t)`. -/
theorem horizGrad2D_surfaceEval {ζ : E → ℝ → ℝ} {f : E → ℝ → ℝ → ℝ} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, ζ r t))
    (hζ : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) :
    horizGrad2D (surfaceEval ζ f) r t =
      surfaceEval ζ (horizGrad3D f) r t +
        surfaceEval ζ (vertDeriv3D f) r t • horizGrad2D ζ r t :=
  (hasGradientAt_surfaceEval_horiz hf hζ).gradient

/-- Horizontal gradient chain rule (`HasGradientAt` form) for a scalar bulk field evaluated on
the bottom boundary `z = -B(r, t)`. -/
theorem hasGradientAt_bottomEval_horiz {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → ℝ} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, -B r t))
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r) :
    HasGradientAt (fun r' ↦ bottomEval B f r' t)
      (bottomEval B (horizGrad3D f) r t -
        bottomEval B (vertDeriv3D f) r t • horizGrad2D B r t) r := by
  have h := hasGradientAt_surfaceEval_horiz (ζ := fun r' t' ↦ -B r' t') hf hB.neg
  have hneg : horizGrad2D (fun r' t' ↦ -B r' t') r t = -horizGrad2D B r t := by
    rw [horizGrad2D_apply, horizGrad2D_apply]
    exact TauCeti.gradient_neg (f := fun r' ↦ B r' t) (x := r)
  rw [hneg, smul_neg, ← sub_eq_add_neg] at h
  simpa [bottomEval_eq_surfaceEval] using h

/-- Horizontal gradient chain rule for a scalar bulk field evaluated on `z = -B(r, t)`. -/
theorem horizGrad2D_bottomEval {B : E → ℝ → ℝ} {f : E → ℝ → ℝ → ℝ} {r : E} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, -B r t))
    (hB : DifferentiableAt ℝ (fun r' ↦ B r' t) r) :
    horizGrad2D (bottomEval B f) r t =
      bottomEval B (horizGrad3D f) r t -
        bottomEval B (vertDeriv3D f) r t • horizGrad2D B r t :=
  (hasGradientAt_bottomEval_horiz hf hB).gradient

end GradChainRule

section NonCommutativity

/-- Concrete witness on `ℝ²` showing that partial time differentiation does not in general
commute with free-surface evaluation. -/
theorem exists_timeDeriv2D_surfaceEval_ne :
    ∃ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
      (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      timeDeriv2D (surfaceEval ζ f) r t ≠ surfaceEval ζ (timeDeriv3D f) r t := by
  let ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun r t ↦ r 0 + t
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ z _ ↦ z
  refine ⟨ζ, f, 0, 0, ?_⟩
  have h1 : timeDeriv2D (surfaceEval ζ f) 0 0 = 1 := by
    simp [timeDeriv2D_apply, surfaceEval_apply, ζ, f]
  have h2 : surfaceEval ζ (timeDeriv3D f) 0 0 = 0 := by
    simp [surfaceEval_apply, timeDeriv3D_apply, f, deriv_const]
  rw [h1, h2]
  exact one_ne_zero

/-- Concrete witness on `ℝ²` showing that taking the horizontal gradient does not in general
commute with free-surface evaluation. -/
theorem exists_horizGrad2D_surfaceEval_ne :
    ∃ (ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
      (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
      horizGrad2D (surfaceEval ζ f) r t ≠ surfaceEval ζ (horizGrad3D f) r t := by
  let ζ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun r t ↦ r 0 + t
  let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := fun _ z _ ↦ z
  refine ⟨ζ, f, 0, 0, ?_⟩
  intro heq
  have h0 : surfaceEval ζ (horizGrad3D f) 0 0 = 0 := by
    simp [surfaceEval_apply, horizGrad3D_apply, f]
  have hgrad0 : horizGrad2D (surfaceEval ζ f) 0 0 = 0 := heq.trans h0
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have happ : horizFDeriv2D (surfaceEval ζ f) 0 0 (EuclideanSpace.single 0 1) = 1 := by
    have h1 : horizFDeriv2D (surfaceEval ζ f) 0 0 = p0 := by
      simpa [horizFDeriv2D_apply, surfaceEval_apply, ζ, f, p0] using
        (p0.hasFDerivAt (x := 0)).fderiv
    rw [h1]
    simp [p0]
  rw [horizFDeriv2D_scalar_apply, hgrad0, inner_zero_left] at happ
  exact zero_ne_one happ

end NonCommutativity

end ChainRules

section AdvectionCommutation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Advection commutation identity at the free surface: when `(v, w)` satisfies the kinematic
free-surface boundary condition along `z = ζ(r, t)`, evaluating the bulk material derivative of
a field `f` on the free surface agrees with the surface material derivative of the
surface-evaluated field `surfaceEval ζ f`. -/
theorem surfaceEval_materialDeriv3D_eq_surfaceMaterialDeriv
    {ζ : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w : E → ℝ → ℝ → ℝ} {f : E → ℝ → ℝ → F}
    {r : E} {t : ℝ}
    (hf_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (ζ r t, t))
    (hf_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, ζ r t))
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hζ_horiz : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r)
    (hbc : KinematicSurfaceBC ζ v w r t) :
    surfaceEval ζ (materialDeriv3D v w f) r t =
      surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ f) r t := by
  rw [surfaceMaterialDeriv_apply, timeDeriv2D_surfaceEval hf_time hζ_time,
    horizFDeriv2D_surfaceEval hf_horiz hζ_horiz]
  rw [surfaceEval_apply, materialDeriv3D_apply]
  have hw : w r (ζ r t) t =
      timeDeriv2D ζ r t + horizFDeriv2D ζ r t (v r (ζ r t) t) := by
    simpa [kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply, surfaceEval_apply] using hbc
  rw [hw, add_smul]
  simp only [surfaceEval_apply]
  abel

/-- Advection commutation identity at the moving bottom boundary `z = -B(r, t)`: under the
kinematic bottom boundary condition, evaluating the bulk material derivative of a field `f` on
the bed agrees with the surface material derivative of `bottomEval B f`. -/
theorem bottomEval_materialDeriv3D_eq_surfaceMaterialDeriv
    {B : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w : E → ℝ → ℝ → ℝ} {f : E → ℝ → ℝ → F}
    {r : E} {t : ℝ}
    (hf_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ f r q.1 q.2) (-B r t, t))
    (hf_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ f q.1 q.2 t) (r, -B r t))
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hB_horiz : DifferentiableAt ℝ (fun r' ↦ B r' t) r)
    (hbc : KinematicBottomBC B v w r t) :
    bottomEval B (materialDeriv3D v w f) r t =
      surfaceMaterialDeriv (bottomEval B v) (bottomEval B f) r t := by
  have hbc' : KinematicSurfaceBC (fun r' t' ↦ -B r' t') v w r t :=
    (kinematicBottomBC_iff_kinematicSurfaceBC_neg B v w r t).mp hbc
  simpa [bottomEval_eq_surfaceEval] using
    surfaceEval_materialDeriv3D_eq_surfaceMaterialDeriv
      (ζ := fun r' t' ↦ -B r' t') hf_time hf_horiz hB_time.neg hB_horiz.neg hbc'

end AdvectionCommutation

end FreeSurfaceFluid

end

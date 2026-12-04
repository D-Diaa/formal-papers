module

public import PaperLib.Analysis.PDE.FreeSurface.Kinematics
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.PDE.FreeSurface.SurfaceCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.Gradient

/-!
# Three-Dimensional Free-Surface Euler Dynamics and Choi's Relation

This module formalizes the three-dimensional incompressible Euler equations for a fluid layer
bounded below by a moving bed `z = -B(r, t)` and above by a moving free surface `z = ζ(r, t)`,
where the horizontal coordinate `r` lies in a real inner product (or Hilbert) space `E` and
`z, t ∈ ℝ`. Combining bulk momentum balance with the boundary chain rules and advection
commutation identities from `PaperLib.Analysis.PDE.FreeSurface.Kinematics`, we derive the
projected horizontal momentum equations and Choi's boundary relations at both the free surface
and the moving bed, together with a hydrostatic equilibrium witness confirming the bottom sign.

All results are proved under standard Lean axioms.

## Main Definitions

- `FreeSurfaceFluid.div3D`: the three-dimensional divergence `div_r v + ∂_z w`.
- `FreeSurfaceFluid.buoyancy`: the dimensionless relative density anomaly `(ρ - ρ₀) / ρ₀`.
- `FreeSurfaceFluid.SatisfiesEuler3DAt`: pointwise three-dimensional incompressible Euler system
  (positive density, horizontal and vertical momentum equations, and divergence-free condition).
- `FreeSurfaceFluid.SatisfiesVolumeAdvectionAt` and `FreeSurfaceFluid.SatisfiesDensityAdvectionAt`:
  conservative volume-element advection and Lagrangian density conservation.
- `FreeSurfaceFluid.hydrostaticPressure3D`: the hydrostatic bulk pressure profile
  `p₀ - ρ₀ * g * z`.

## Main Results

- `FreeSurfaceFluid.density_eq_ref_mul_one_add_buoyancy`: algebraic reconstruction
  `ρ = ρ₀ (1 + b)`.
- `FreeSurfaceFluid.div3D_eq_zero_of_const_volumeAdvection` and
  `FreeSurfaceFluid.div3D_eq_zero_of_volumeAdvection_and_densityAdvection`: incompressibility
  from conservative volume advection with constant or materially conserved density.
- `FreeSurfaceFluid.projected_horiz_momentum_surface` and
  `FreeSurfaceFluid.choi_relation_surface`: projected horizontal momentum balance and Choi's
  relation along the free surface `z = ζ(r, t)`.
- `FreeSurfaceFluid.projected_horiz_momentum_bottom` and
  `FreeSurfaceFluid.choi_relation_bottom`: projected horizontal momentum balance and Choi's
  relation along the moving bed `z = -B(r, t)`.
- `FreeSurfaceFluid.satisfiesEuler3DAt_hydrostatic`,
  `FreeSurfaceFluid.kinematicSurfaceBC_zero_of_const_time`,
  `FreeSurfaceFluid.kinematicBottomBC_zero_of_const_time`, and
  `FreeSurfaceFluid.bottom_choi_hydrostatic_sloped`: hydrostatic equilibrium witnesses on a sloped
  rigid bed confirming non-vacuity and sharpness of the sign in Choi's bottom relation.
-/

public section

open scoped InnerProductSpace

namespace FreeSurfaceFluid

/-! ### Section 1: 3D Divergence, Buoyancy, and 3D Incompressible Euler Equations -/

section Buoyancy

variable {E : Type*}

/-- Relative buoyancy (dimensionless density anomaly) `(ρ(r, z, t) - ρ₀) / ρ₀` relative to a
reference density `ρ₀`. -/
noncomputable def buoyancy (ρ₀ : ℝ) (ρ : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : ℝ :=
  (ρ r z t - ρ₀) / ρ₀

/-- Unfolding lemma for `buoyancy`. -/
theorem buoyancy_def (ρ₀ : ℝ) (ρ : E → ℝ → ℝ → ℝ) :
    buoyancy ρ₀ ρ = fun r z t ↦ (ρ r z t - ρ₀) / ρ₀ := by
  rfl

/-- Pointwise evaluation formula for `buoyancy`. -/
@[simp]
theorem buoyancy_apply (ρ₀ : ℝ) (ρ : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    buoyancy ρ₀ ρ r z t = (ρ r z t - ρ₀) / ρ₀ := by
  rfl

/-- Constant density equal to the reference value has vanishing buoyancy. -/
theorem buoyancy_const (ρ₀ : ℝ) (r : E) (z t : ℝ) :
    buoyancy ρ₀ (fun _ _ _ ↦ ρ₀) r z t = 0 := by
  simp [buoyancy_apply]

/-- Reconstruction of the fluid density from reference density `ρ₀ ≠ 0` and relative buoyancy:
`ρ(r, z, t) = ρ₀ * (1 + buoyancy ρ₀ ρ r z t)`. -/
theorem density_eq_ref_mul_one_add_buoyancy {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (ρ : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    ρ r z t = ρ₀ * (1 + buoyancy ρ₀ ρ r z t) := by
  rw [buoyancy_apply]
  field_simp [hρ₀]
  ring

end Buoyancy

section DivergenceAndAdvection

section DensityAdvection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Lagrangian density advection equation `Dρ/Dt = 0` at `(r, z, t)`. -/
def SatisfiesDensityAdvectionAt (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : Prop :=
  materialDeriv3D v w ρ r z t = 0

/-- Unfolding lemma for `SatisfiesDensityAdvectionAt`. -/
theorem satisfiesDensityAdvectionAt_def (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) :
    SatisfiesDensityAdvectionAt ρ v w = fun r z t ↦ materialDeriv3D v w ρ r z t = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesDensityAdvectionAt`. -/
@[simp]
theorem satisfiesDensityAdvectionAt_iff (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    SatisfiesDensityAdvectionAt ρ v w r z t ↔ materialDeriv3D v w ρ r z t = 0 := by
  rfl

end DensityAdvection

section InnerProductOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Three-dimensional pointwise divergence `div_r v + ∂_z w` of a bulk velocity field `(v, w)`. -/
noncomputable def div3D (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : ℝ :=
  TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t

/-- Unfolding lemma for `div3D`. -/
theorem div3D_def (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) :
    div3D v w = fun r z t ↦
      TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t := by
  rfl

/-- Pointwise evaluation formula for `div3D`. -/
@[simp]
theorem div3D_apply (v : E → ℝ → ℝ → E) (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    div3D v w r z t = TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r + vertDeriv3D w r z t := by
  rfl

/-- The zero velocity field has vanishing three-dimensional divergence everywhere. -/
theorem div3D_zero (r : E) (z t : ℝ) :
    div3D (0 : E → ℝ → ℝ → E) (0 : E → ℝ → ℝ → ℝ) r z t = 0 := by
  simp [div3D_apply, vertDeriv3D_apply]

/-- Pointwise conservative volume-element advection equation
`∂_t D + div_r (D • v) + ∂_z (D * w) = 0` at `(r, z, t)`. -/
def SatisfiesVolumeAdvectionAt (D : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : Prop :=
  timeDeriv3D D r z t +
    TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' z t • v r' z t) r +
    vertDeriv3D (fun r' z' t' ↦ D r' z' t' * w r' z' t') r z t = 0

/-- Unfolding lemma for `SatisfiesVolumeAdvectionAt`. -/
theorem satisfiesVolumeAdvectionAt_def (D : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) :
    SatisfiesVolumeAdvectionAt D v w =
      fun r z t ↦
        timeDeriv3D D r z t +
          TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' z t • v r' z t) r +
          vertDeriv3D (fun r' z' t' ↦ D r' z' t' * w r' z' t') r z t = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesVolumeAdvectionAt`. -/
@[simp]
theorem satisfiesVolumeAdvectionAt_iff (D : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    SatisfiesVolumeAdvectionAt D v w r z t ↔
      timeDeriv3D D r z t +
        TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' z t • v r' z t) r +
        vertDeriv3D (fun r' z' t' ↦ D r' z' t' * w r' z' t') r z t = 0 := by
  rfl

end InnerProductOperators

section FiniteDimVolumeAdvection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Product-rule expansion of the conservative volume-advection operator:
`∂_t D + div_r (D • v) + ∂_z (D * w) = D/Dt D + D * div3D v w`. -/
theorem volumeAdvection_eq_materialDeriv3D_add_mul_div3D
    {D : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (hDr : DifferentiableAt ℝ (fun r' ↦ D r' z t) r)
    (hDz : DifferentiableAt ℝ (fun z' ↦ D r z' t) z)
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' z t) r)
    (hw : DifferentiableAt ℝ (fun z' ↦ w r z' t) z) :
    timeDeriv3D D r z t +
        TauCeti.PDE.pointwiseDiv (fun r' ↦ D r' z t • v r' z t) r +
        vertDeriv3D (fun r' z' t' ↦ D r' z' t' * w r' z' t') r z t =
      materialDeriv3D v w D r z t + D r z t * div3D v w r z t := by
  rw [pointwiseDiv_smul_eq hDr hv, vertDeriv3D_apply, deriv_fun_mul hDz hw,
    materialDeriv3D_scalar_eq, div3D_apply, horizGrad3D_apply, vertDeriv3D_apply,
    vertDeriv3D_apply, real_inner_comm (v r z t)]
  ring

/-- A constant nonzero volume element `D ≡ D₀ ≠ 0` satisfying the conservative volume-advection
equation forces the three-dimensional velocity field `(v, w)` to be divergence-free. -/
theorem div3D_eq_zero_of_const_volumeAdvection {D₀ : ℝ} (hD₀ : D₀ ≠ 0)
    {v : E → ℝ → ℝ → E} {w : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' z t) r)
    (hw : DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hvol : SatisfiesVolumeAdvectionAt (fun _ _ _ ↦ D₀) v w r z t) :
    div3D v w r z t = 0 := by
  have h1 : timeDeriv3D (fun _ _ _ ↦ D₀) r z t = 0 := by
    simp [timeDeriv3D_apply]
  have h2 : TauCeti.PDE.pointwiseDiv (fun r' ↦ D₀ • v r' z t) r =
      D₀ * TauCeti.PDE.pointwiseDiv (fun r' ↦ v r' z t) r := by
    rw [pointwiseDiv_smul_eq (differentiableAt_const D₀) hv]
    simp [gradient]
  have h3 : vertDeriv3D (fun r' z' t' ↦ D₀ * w r' z' t') r z t = D₀ * vertDeriv3D w r z t := by
    rw [vertDeriv3D_apply, vertDeriv3D_apply, deriv_const_mul D₀ hw]
  rw [satisfiesVolumeAdvectionAt_iff, h1, h2, h3, zero_add, ← mul_add, ← div3D_apply] at hvol
  exact (mul_eq_zero.mp hvol).resolve_left hD₀

/-- If a nonvanishing scalar field `D` satisfies both conservative volume advection and Lagrangian
density advection at `(r, z, t)`, then `(v, w)` is divergence-free at `(r, z, t)`. -/
theorem div3D_eq_zero_of_volumeAdvection_and_densityAdvection
    {D : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (hD : D r z t ≠ 0)
    (hDr : DifferentiableAt ℝ (fun r' ↦ D r' z t) r)
    (hDz : DifferentiableAt ℝ (fun z' ↦ D r z' t) z)
    (hv : DifferentiableAt ℝ (fun r' ↦ v r' z t) r)
    (hw : DifferentiableAt ℝ (fun z' ↦ w r z' t) z)
    (hvol : SatisfiesVolumeAdvectionAt D v w r z t)
    (hdens : SatisfiesDensityAdvectionAt D v w r z t) :
    div3D v w r z t = 0 := by
  rw [satisfiesVolumeAdvectionAt_iff,
    volumeAdvection_eq_materialDeriv3D_add_mul_div3D hDr hDz hv hw,
    (satisfiesDensityAdvectionAt_iff D v w r z t).mp hdens, zero_add] at hvol
  exact (mul_eq_zero.mp hvol).resolve_left hD

end FiniteDimVolumeAdvection

section EulerSystem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise three-dimensional incompressible Euler equations with gravity `g`, density `ρ`,
horizontal velocity `v`, vertical velocity `w`, and pressure `π` at `(r, z, t)`:
1. positive density `0 < ρ(r, z, t)`,
2. horizontal momentum balance `D v / D t = -ρ⁻¹ ∇_r π`,
3. vertical momentum balance `D w / D t = -ρ⁻¹ ∂_z π - g`,
4. incompressibility `div_r v + ∂_z w = 0`. -/
def SatisfiesEuler3DAt (g : ℝ) (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w π : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) : Prop :=
  0 < ρ r z t ∧
    materialDeriv3D v w v r z t = -(ρ r z t)⁻¹ • horizGrad3D π r z t ∧
    materialDeriv3D v w w r z t = -(ρ r z t)⁻¹ * vertDeriv3D π r z t - g ∧
    div3D v w r z t = 0

/-- Unfolding lemma for `SatisfiesEuler3DAt`. -/
theorem satisfiesEuler3DAt_def (g : ℝ) (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w π : E → ℝ → ℝ → ℝ) :
    SatisfiesEuler3DAt g ρ v w π =
      fun r z t ↦
        0 < ρ r z t ∧
          materialDeriv3D v w v r z t = -(ρ r z t)⁻¹ • horizGrad3D π r z t ∧
          materialDeriv3D v w w r z t = -(ρ r z t)⁻¹ * vertDeriv3D π r z t - g ∧
          div3D v w r z t = 0 := by
  rfl

/-- Pointwise characterization of `SatisfiesEuler3DAt`. -/
@[simp]
theorem satisfiesEuler3DAt_iff (g : ℝ) (ρ : E → ℝ → ℝ → ℝ) (v : E → ℝ → ℝ → E)
    (w π : E → ℝ → ℝ → ℝ) (r : E) (z t : ℝ) :
    SatisfiesEuler3DAt g ρ v w π r z t ↔
      0 < ρ r z t ∧
        materialDeriv3D v w v r z t = -(ρ r z t)⁻¹ • horizGrad3D π r z t ∧
        materialDeriv3D v w w r z t = -(ρ r z t)⁻¹ * vertDeriv3D π r z t - g ∧
        div3D v w r z t = 0 := by
  rfl

/-- Positivity of density from `SatisfiesEuler3DAt`. -/
theorem SatisfiesEuler3DAt.rho_pos {g : ℝ} {ρ : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E}
    {w π : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (h : SatisfiesEuler3DAt g ρ v w π r z t) :
    0 < ρ r z t :=
  h.1

/-- Horizontal momentum balance from `SatisfiesEuler3DAt`. -/
theorem SatisfiesEuler3DAt.horiz_momentum {g : ℝ} {ρ : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E}
    {w π : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (h : SatisfiesEuler3DAt g ρ v w π r z t) :
    materialDeriv3D v w v r z t = -(ρ r z t)⁻¹ • horizGrad3D π r z t :=
  h.2.1

/-- Vertical momentum balance from `SatisfiesEuler3DAt`. -/
theorem SatisfiesEuler3DAt.vert_momentum {g : ℝ} {ρ : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E}
    {w π : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (h : SatisfiesEuler3DAt g ρ v w π r z t) :
    materialDeriv3D v w w r z t = -(ρ r z t)⁻¹ * vertDeriv3D π r z t - g :=
  h.2.2.1

/-- Incompressibility condition from `SatisfiesEuler3DAt`. -/
theorem SatisfiesEuler3DAt.div3D_eq_zero {g : ℝ} {ρ : E → ℝ → ℝ → ℝ} {v : E → ℝ → ℝ → E}
    {w π : E → ℝ → ℝ → ℝ} {r : E} {z t : ℝ}
    (h : SatisfiesEuler3DAt g ρ v w π r z t) :
    div3D v w r z t = 0 :=
  h.2.2.2

end EulerSystem

end DivergenceAndAdvection

/-! ### Section 2: Projected Free-Surface Momentum Equation and Choi's Relation -/

section SurfaceDynamics

section NegHelper

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Negation commutes with the surface material derivative. -/
theorem surfaceMaterialDeriv_neg (vh : E → ℝ → E) (g : E → ℝ → F) (r : E) (t : ℝ) :
    surfaceMaterialDeriv vh (fun r' t' ↦ -g r' t') r t = -surfaceMaterialDeriv vh g r t := by
  have ht : timeDeriv2D (fun r' t' ↦ -g r' t') r t = -timeDeriv2D g r t := by
    simp [timeDeriv2D_apply]
  have hr : horizFDeriv2D (fun r' t' ↦ -g r' t') r t = -horizFDeriv2D g r t := by
    simp [horizFDeriv2D_apply]
  simp only [surfaceMaterialDeriv_apply, ht, hr, neg_apply, neg_add]

end NegHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Projected horizontal momentum equation at the free surface `z = ζ(r, t)`**: for a
constant-density Euler flow satisfying the kinematic free-surface boundary condition at `(r, t)`,
the surface material acceleration of `v_s = surfaceEval ζ v` equals the negative surface pressure
gradient minus the total vertical acceleration `(D_s w_s + g)` times `∇_r ζ`. -/
theorem projected_horiz_momentum_surface
    {g ρ₀ : ℝ} {ζ : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w π : E → ℝ → ℝ → ℝ}
    {r : E} {t : ℝ}
    (heuler : SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) v w π r (ζ r t) t)
    (hbc : KinematicSurfaceBC ζ v w r t)
    (hv_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ v r q.1 q.2) (ζ r t, t))
    (hv_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ v q.1 q.2 t) (r, ζ r t))
    (hw_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w r q.1 q.2) (ζ r t, t))
    (hw_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ w q.1 q.2 t) (r, ζ r t))
    (hπ_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ π q.1 q.2 t) (r, ζ r t))
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hζ_horiz : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) :
    surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ v) r t =
      -ρ₀⁻¹ • horizGrad2D (surfaceEval ζ π) r t -
        (surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ w) r t + g) •
          horizGrad2D ζ r t := by
  have hv_comm : surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ v) r t =
      materialDeriv3D v w v r (ζ r t) t := by
    rw [← surfaceEval_apply ζ (materialDeriv3D v w v),
      surfaceEval_materialDeriv3D_eq_surfaceMaterialDeriv hv_time hv_horiz hζ_time hζ_horiz hbc]
  have hw_comm : surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ w) r t =
      materialDeriv3D v w w r (ζ r t) t := by
    rw [← surfaceEval_apply ζ (materialDeriv3D v w w),
      surfaceEval_materialDeriv3D_eq_surfaceMaterialDeriv hw_time hw_horiz hζ_time hζ_horiz hbc]
  have hgrad := horizGrad2D_surfaceEval hπ_horiz hζ_horiz
  have hhm := heuler.horiz_momentum
  have hvm : surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ w) r t + g =
      -ρ₀⁻¹ * vertDeriv3D π r (ζ r t) t := by
    rw [hw_comm, heuler.vert_momentum]
    ring
  rw [hv_comm, hhm, hgrad, hvm, surfaceEval_apply, surfaceEval_apply, smul_add, smul_smul]
  simp only [neg_smul, neg_mul]
  abel

/-- **Choi's relation at the free surface `z = ζ(r, t)`**: when the kinematic free-surface
boundary condition holds throughout spacetime, substituting `w_s = D_s ζ` into the projected
horizontal momentum equation eliminates the vertical velocity `w` completely. -/
theorem choi_relation_surface
    {g ρ₀ : ℝ} {ζ : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w π : E → ℝ → ℝ → ℝ}
    {r : E} {t : ℝ}
    (heuler : SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) v w π r (ζ r t) t)
    (hbc_all : ∀ r' t', KinematicSurfaceBC ζ v w r' t')
    (hv_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ v r q.1 q.2) (ζ r t, t))
    (hv_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ v q.1 q.2 t) (r, ζ r t))
    (hw_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w r q.1 q.2) (ζ r t, t))
    (hw_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ w q.1 q.2 t) (r, ζ r t))
    (hπ_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ π q.1 q.2 t) (r, ζ r t))
    (hζ_time : DifferentiableAt ℝ (fun t' ↦ ζ r t') t)
    (hζ_horiz : DifferentiableAt ℝ (fun r' ↦ ζ r' t) r) :
    surfaceMaterialDeriv (surfaceEval ζ v) (surfaceEval ζ v) r t +
        (surfaceMaterialDeriv (surfaceEval ζ v)
          (surfaceMaterialDeriv (surfaceEval ζ v) ζ) r t + g) •
          horizGrad2D ζ r t =
      -ρ₀⁻¹ • horizGrad2D (surfaceEval ζ π) r t := by
  have hproj := projected_horiz_momentum_surface heuler (hbc_all r t)
    hv_time hv_horiz hw_time hw_horiz hπ_horiz hζ_time hζ_horiz
  have hw_eq : surfaceEval ζ w = surfaceMaterialDeriv (surfaceEval ζ v) ζ := by
    funext r' t'
    exact (kinematicSurfaceBC_iff ζ v w r' t').mp (hbc_all r' t')
  rw [hw_eq] at hproj
  rw [hproj]
  abel

end SurfaceDynamics

/-! ### Section 3: Projected Bottom Momentum Equation and Choi's Relation -/

section BottomDynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Projected horizontal momentum equation at the moving bed `z = -B(r, t)`**: for a
constant-density Euler flow satisfying the kinematic bottom boundary condition at `(r, t)`, the
bed-elevation gradient `∇_r(-B) = -∇_r B` produces a minus sign in front of the vertical
acceleration term `(D_b w_b + g) • ∇_r B`. -/
theorem projected_horiz_momentum_bottom
    {g ρ₀ : ℝ} {B : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w π : E → ℝ → ℝ → ℝ}
    {r : E} {t : ℝ}
    (heuler : SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) v w π r (-B r t) t)
    (hbc : KinematicBottomBC B v w r t)
    (hv_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ v r q.1 q.2) (-B r t, t))
    (hv_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ v q.1 q.2 t) (r, -B r t))
    (hw_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w r q.1 q.2) (-B r t, t))
    (hw_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ w q.1 q.2 t) (r, -B r t))
    (hπ_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ π q.1 q.2 t) (r, -B r t))
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hB_horiz : DifferentiableAt ℝ (fun r' ↦ B r' t) r) :
    surfaceMaterialDeriv (bottomEval B v) (bottomEval B v) r t -
        (surfaceMaterialDeriv (bottomEval B v) (bottomEval B w) r t + g) •
          horizGrad2D B r t =
      -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t := by
  have hbc' : KinematicSurfaceBC (fun r' t' ↦ -B r' t') v w r t :=
    (kinematicBottomBC_iff_kinematicSurfaceBC_neg B v w r t).mp hbc
  have hproj := projected_horiz_momentum_surface (ζ := fun r' t' ↦ -B r' t')
    heuler hbc' hv_time hv_horiz hw_time hw_horiz hπ_horiz hB_time.neg hB_horiz.neg
  have hneg : horizGrad2D (fun r' t' ↦ -B r' t') r t = -horizGrad2D B r t := by
    rw [horizGrad2D_apply, horizGrad2D_apply]
    exact TauCeti.gradient_neg (f := fun r' ↦ B r' t) (x := r)
  rw [hneg, smul_neg, sub_neg_eq_add] at hproj
  simp only [← bottomEval_eq_surfaceEval] at hproj
  rw [hproj]
  abel

/-- **Choi's relation at the moving bed `z = -B(r, t)`**: when the kinematic bottom boundary
condition holds throughout spacetime, substituting `w_b = -D_b B` eliminates the vertical velocity
`w` from the projected bottom horizontal momentum equation. -/
theorem choi_relation_bottom
    {g ρ₀ : ℝ} {B : E → ℝ → ℝ} {v : E → ℝ → ℝ → E} {w π : E → ℝ → ℝ → ℝ}
    {r : E} {t : ℝ}
    (heuler : SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) v w π r (-B r t) t)
    (hbc_all : ∀ r' t', KinematicBottomBC B v w r' t')
    (hv_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ v r q.1 q.2) (-B r t, t))
    (hv_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ v q.1 q.2 t) (r, -B r t))
    (hw_time : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ w r q.1 q.2) (-B r t, t))
    (hw_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ w q.1 q.2 t) (r, -B r t))
    (hπ_horiz : DifferentiableAt ℝ (fun q : E × ℝ ↦ π q.1 q.2 t) (r, -B r t))
    (hB_time : DifferentiableAt ℝ (fun t' ↦ B r t') t)
    (hB_horiz : DifferentiableAt ℝ (fun r' ↦ B r' t) r) :
    surfaceMaterialDeriv (bottomEval B v) (bottomEval B v) r t -
        (-surfaceMaterialDeriv (bottomEval B v)
          (surfaceMaterialDeriv (bottomEval B v) B) r t + g) •
          horizGrad2D B r t =
      -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t := by
  have hproj := projected_horiz_momentum_bottom heuler (hbc_all r t)
    hv_time hv_horiz hw_time hw_horiz hπ_horiz hB_time hB_horiz
  have hw_eq : bottomEval B w = fun r' t' ↦ -surfaceMaterialDeriv (bottomEval B v) B r' t' := by
    funext r' t'
    exact (kinematicBottomBC_iff B v w r' t').mp (hbc_all r' t')
  rw [hw_eq, surfaceMaterialDeriv_neg] at hproj
  exact hproj

end BottomDynamics

/-! ### Section 4: Hydrostatic Equilibrium Witness (Non-Vacuity and Sign Sharpness) -/

section HydrostaticWitness

section HydrostaticDef

variable {E : Type*}

/-- Hydrostatic bulk pressure field `π(r, z, t) = p₀ - ρ₀ * g * z`. -/
def hydrostaticPressure3D (ρ₀ g p₀ : ℝ) (_ : E) (z _ : ℝ) : ℝ :=
  p₀ - ρ₀ * g * z

/-- Unfolding lemma for `hydrostaticPressure3D`. -/
theorem hydrostaticPressure3D_def (ρ₀ g p₀ : ℝ) :
    hydrostaticPressure3D (E := E) ρ₀ g p₀ = fun _ z _ ↦ p₀ - ρ₀ * g * z := by
  rfl

/-- Pointwise evaluation formula for `hydrostaticPressure3D`. -/
@[simp]
theorem hydrostaticPressure3D_apply (ρ₀ g p₀ : ℝ) (r : E) (z t : ℝ) :
    hydrostaticPressure3D ρ₀ g p₀ r z t = p₀ - ρ₀ * g * z := by
  rfl

/-- Vertical derivative of the hydrostatic pressure field is `-ρ₀ * g`. -/
theorem vertDeriv3D_hydrostaticPressure3D (ρ₀ g p₀ : ℝ) (r : E) (z t : ℝ) :
    vertDeriv3D (hydrostaticPressure3D ρ₀ g p₀) r z t = -(ρ₀ * g) := by
  rw [vertDeriv3D_apply]
  have h : HasDerivAt (fun z' : ℝ ↦ p₀ - ρ₀ * g * z') (0 - ρ₀ * g * 1) z :=
    (hasDerivAt_const z p₀).sub ((hasDerivAt_id z).const_mul (ρ₀ * g))
  have hd : deriv (fun z' : ℝ ↦ hydrostaticPressure3D ρ₀ g p₀ r z' t) z = 0 - ρ₀ * g * 1 :=
    h.deriv
  rw [hd]
  ring

end HydrostaticDef

section HydrostaticStationaryBC

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Zero velocity satisfies the kinematic free-surface boundary condition for any stationary
surface profile `ζ(r, t) = ζ₀(r)`. -/
theorem kinematicSurfaceBC_zero_of_const_time (ζ₀ : E → ℝ) (r : E) (t : ℝ) :
    KinematicSurfaceBC (fun r' _ ↦ ζ₀ r') (0 : E → ℝ → ℝ → E) (0 : E → ℝ → ℝ → ℝ) r t := by
  simp [kinematicSurfaceBC_iff, surfaceMaterialDeriv_apply, surfaceEval_apply, timeDeriv2D_apply]

/-- Zero velocity satisfies the kinematic bottom boundary condition for any stationary bed
profile `B(r, t) = B₀(r)`. -/
theorem kinematicBottomBC_zero_of_const_time (B₀ : E → ℝ) (r : E) (t : ℝ) :
    KinematicBottomBC (fun r' _ ↦ B₀ r') (0 : E → ℝ → ℝ → E) (0 : E → ℝ → ℝ → ℝ) r t := by
  simp [kinematicBottomBC_iff, surfaceMaterialDeriv_apply, bottomEval_apply, timeDeriv2D_apply]

end HydrostaticStationaryBC

section HydrostaticEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Horizontal gradient of the hydrostatic pressure field vanishes identically. -/
theorem horizGrad3D_hydrostaticPressure3D (ρ₀ g p₀ : ℝ) (r : E) (z t : ℝ) :
    horizGrad3D (hydrostaticPressure3D ρ₀ g p₀) r z t = 0 := by
  simp [horizGrad3D_apply, hydrostaticPressure3D_apply, gradient]

/-- A quiescent fluid (`v = 0`, `w = 0`) with constant positive density `ρ₀ > 0` and hydrostatic
pressure `p₀ - ρ₀ * g * z` satisfies the three-dimensional incompressible Euler equations
everywhere. -/
theorem satisfiesEuler3DAt_hydrostatic {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (g p₀ : ℝ) (r : E) (z t : ℝ) :
    SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) 0 0 (hydrostaticPressure3D ρ₀ g p₀) r z t := by
  refine ⟨hρ₀, ?_, ?_, div3D_zero r z t⟩
  · simp [materialDeriv3D_apply, timeDeriv3D_apply, horizFDeriv3D_apply, vertDeriv3D_apply]
  · rw [vertDeriv3D_hydrostaticPressure3D]
    have h0 : materialDeriv3D (0 : E → ℝ → ℝ → E) (0 : E → ℝ → ℝ → ℝ)
        (0 : E → ℝ → ℝ → ℝ) r z t = 0 := by
      simp [materialDeriv3D_apply, timeDeriv3D_apply, horizFDeriv3D_apply, vertDeriv3D_apply]
    rw [h0]
    have hne : ρ₀ ≠ 0 := hρ₀.ne'
    field_simp [hne]
    ring

end HydrostaticEuler

section SlopedBedWitness

private lemma grad_proj_zero_add_one (r : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun r' : EuclideanSpace ℝ (Fin 2) ↦ r' 0 + 1) r =
      EuclideanSpace.single (0 : Fin 2) 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hfd : HasFDerivAt (fun r' : EuclideanSpace ℝ (Fin 2) ↦ r' 0 + 1) p0 r := by
    simpa [p0] using (p0.hasFDerivAt (x := r)).add_const (1 : ℝ)
  have hgrad : HasGradientAt (fun r' : EuclideanSpace ℝ (Fin 2) ↦ r' 0 + 1)
      (EuclideanSpace.single (0 : Fin 2) 1) r := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace.single (0 : Fin 2) 1) = p0 := by
      ext h
      rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p0]
    rwa [hdual]
  exact hgrad.gradient

/-- **Hydrostatic sloped-bed witness**: on `EuclideanSpace ℝ (Fin 2)` with `ρ₀ = 1`, `g = 1`,
`p₀ = 0`, quiescent velocity `(v, w) = (0, 0)`, hydrostatic pressure
`π = hydrostaticPressure3D 1 1 0`, and sloped rigid bottom `B(r, t) = r₀ + 1`, we verify
simultaneously that:
1. the 3D Euler equations hold at `(r, -B(r, t), t)` and the kinematic bottom condition holds
   globally;
2. `horizGrad2D (bottomEval B π) r t = e₀`, so `-ρ₀⁻¹ • ∇_r π_b = -e₀`;
3. `choi_relation_bottom` holds on this sloped-bed hydrostatic state;
4. flipping the sign gives `+g • ∇_r B ≠ -ρ₀⁻¹ • ∇_r π_b`, confirming the minus sign in
   `choi_relation_bottom`. -/
theorem bottom_choi_hydrostatic_sloped (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let ρ₀ : ℝ := 1
    let g : ℝ := 1
    let p₀ : ℝ := 0
    let B : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun r' _ ↦ r' 0 + 1
    let π : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ := hydrostaticPressure3D ρ₀ g p₀
    SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) 0 0 π r (-B r t) t ∧
      (∀ r' t', KinematicBottomBC B 0 0 r' t') ∧
      horizGrad2D (bottomEval B π) r t = EuclideanSpace.single (0 : Fin 2) 1 ∧
      -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t = -EuclideanSpace.single (0 : Fin 2) 1 ∧
      surfaceMaterialDeriv (bottomEval B 0) (bottomEval B 0) r t -
          (-surfaceMaterialDeriv (bottomEval B 0)
            (surfaceMaterialDeriv (bottomEval B 0) B) r t + g) •
            horizGrad2D B r t =
        -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t ∧
      g • horizGrad2D B r t ≠ -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t := by
  intro ρ₀ g p₀ B π
  have heuler : SatisfiesEuler3DAt g (fun _ _ _ ↦ ρ₀) 0 0 π r (-B r t) t :=
    satisfiesEuler3DAt_hydrostatic zero_lt_one g p₀ r (-B r t) t
  have hbc : ∀ r' t', KinematicBottomBC B 0 0 r' t' := fun r' t' ↦
    kinematicBottomBC_zero_of_const_time (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + 1) r' t'
  have hπ_horiz : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ π q.1 q.2 t) (r, -B r t) := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ π q.1 q.2 t) = fun q ↦ -q.2 := by
      funext q
      simp [π, ρ₀, g, p₀, hydrostaticPressure3D_apply]
    rw [hfun]
    exact differentiableAt_snd.neg
  have hB_horiz : DifferentiableAt ℝ (fun r' : EuclideanSpace ℝ (Fin 2) ↦ B r' t) r :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).add_const (1 : ℝ)
  have hchoi := choi_relation_bottom heuler hbc
    (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 2)))
    (differentiableAt_const (0 : EuclideanSpace ℝ (Fin 2)))
    (differentiableAt_const (0 : ℝ))
    (differentiableAt_const (0 : ℝ))
    hπ_horiz (differentiableAt_const (B r t)) hB_horiz
  have hbot_eq : (fun r' : EuclideanSpace ℝ (Fin 2) ↦ bottomEval B π r' t) =
      fun r' ↦ r' 0 + 1 := by
    funext r'
    simp [bottomEval_apply, π, B, ρ₀, g, p₀, hydrostaticPressure3D_apply]
  have hgrad_π : horizGrad2D (bottomEval B π) r t = EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [horizGrad2D_apply, hbot_eq]
    exact grad_proj_zero_add_one r
  have hgrad_B : horizGrad2D B r t = EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [horizGrad2D_apply]
    exact grad_proj_zero_add_one r
  have hneg_grad : -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t =
      -EuclideanSpace.single (0 : Fin 2) 1 := by
    rw [hgrad_π]
    simp [ρ₀]
  have hne : g • horizGrad2D B r t ≠ -ρ₀⁻¹ • horizGrad2D (bottomEval B π) r t := by
    rw [hgrad_B, hneg_grad]
    intro heq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
    simp [g] at h0
    linarith
  exact ⟨heuler, hbc, hgrad_π, hneg_grad, hchoi, hne⟩

end SlopedBedWitness

end HydrostaticWitness

end FreeSurfaceFluid

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Planar Navier–Stokes Operators, Conforming Triangulations, and Taylor–Hood Spaces

Under standard Lean axioms, this module develops reusable finite element and incompressible fluid
mechanics infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)`:

1. **Planar vector calculus and strong Navier–Stokes equations**: Cartesian constructors and
   inner-product/norm identities on `Vec2`, coordinate partial derivatives (`partialX`, `partialY`)
   with explicit first-order, second-order, and temporal differentiability predicates
   (`HasScalarPartialsAt2D`, `HasCoordPartialsAt2D`, `HasSecondScalarPartialsAt2D`,
   `HasSecondCoordPartialsAt2D`, `HasTimeDerivAt2D`), gradient, divergence, scalar and vector
   Laplacians, convective acceleration `(u · ∇) w`, Frobenius gradient pairing `∇u : ∇v`, outward
   normal derivative, natural outflow traction, and strong steady/unsteady incompressible 2D
   Navier–Stokes predicates (`IsIncompressible2D`, `SolvesSteadyNavierStokes2D`,
   `SolvesNavierStokes2D`, `SatisfiesInflowBC`, `SatisfiesNoSlipBC`, `SatisfiesOutflowBC`)
   guarded by both regularity and positive Reynolds number `0 < Re`.
2. **Exact Couette and Poiseuille solutions and counterexamples**: Couette shear flow and parabolic
   Poiseuille channel flow satisfying the strong steady and unsteady 2D Navier–Stokes equations for
   every `0 < Re`, together with compressible, non-differentiable, and non-positive-Reynolds-number
   rejection theorems.
3. **Conforming planar triangulations and Taylor–Hood (`P²`–`P¹`) finite element spaces**:
   face-to-face conforming triangulations (`IsConformingTriangulation2D`), mesh width (`meshWidth`),
   conforming `C⁰` piecewise degree-`≤ r` Lagrange submodules (`lagrangeFESubmodule`) built
   canonically on `Module.polyFunSubmodule`, and Taylor–Hood velocity, homogeneous-Dirichlet test,
   and pressure subspaces (`taylorHoodVelocitySubmodule`, `taylorHoodZeroBoundarySubmodule`,
   `taylorHoodPressureSubmodule`) with polynomial embeddings and non-conforming step rejection.
4. **Canonical Navier–Stokes weak variational forms**: `L²` inner product (`velocityL2Inner2D`),
   symmetric viscous form (`viscousForm2D`), convective trilinear form (`convectiveForm2D`) with
   linearity and first-order Newton-linearization algebraic identity (`convectiveForm2D_newton_eq`),
   and pressure–divergence coupling form (`divPressureForm2D`).

## Main declarations

* `PaperLib.FiniteElement.TaylorHood.Vec2`, `PaperLib.FiniteElement.TaylorHood.vec2`,
  `PaperLib.FiniteElement.TaylorHood.partialX`, `PaperLib.FiniteElement.TaylorHood.partialY`,
  `PaperLib.FiniteElement.TaylorHood.HasScalarPartialsAt2D`,
  `PaperLib.FiniteElement.TaylorHood.HasCoordPartialsAt2D`,
  `PaperLib.FiniteElement.TaylorHood.HasSecondScalarPartialsAt2D`,
  `PaperLib.FiniteElement.TaylorHood.HasSecondCoordPartialsAt2D`,
  `PaperLib.FiniteElement.TaylorHood.HasTimeDerivAt2D`,
  `PaperLib.FiniteElement.TaylorHood.grad2D`, `PaperLib.FiniteElement.TaylorHood.div2D`,
  `PaperLib.FiniteElement.TaylorHood.laplacianScalar2D`,
  `PaperLib.FiniteElement.TaylorHood.laplacianVec2D`,
  `PaperLib.FiniteElement.TaylorHood.convective2D`,
  `PaperLib.FiniteElement.TaylorHood.gradColon2D`,
  `PaperLib.FiniteElement.TaylorHood.normalDerivVec2D`,
  `PaperLib.FiniteElement.TaylorHood.outflowTraction2D`,
  `PaperLib.FiniteElement.TaylorHood.spatialSlice`,
  `PaperLib.FiniteElement.TaylorHood.timeDerivVec2D`,
  `PaperLib.FiniteElement.TaylorHood.steadyMomentumResidual2D`,
  `PaperLib.FiniteElement.TaylorHood.momentumResidual2D`,
  `PaperLib.FiniteElement.TaylorHood.IsIncompressible2D`,
  `PaperLib.FiniteElement.TaylorHood.SolvesSteadyNavierStokes2D`,
  `PaperLib.FiniteElement.TaylorHood.SolvesNavierStokes2D`,
  `PaperLib.FiniteElement.TaylorHood.SatisfiesInflowBC`,
  `PaperLib.FiniteElement.TaylorHood.SatisfiesNoSlipBC`,
  `PaperLib.FiniteElement.TaylorHood.SatisfiesOutflowBC`.
* `PaperLib.FiniteElement.TaylorHood.couetteVelocity2D`,
  `PaperLib.FiniteElement.TaylorHood.poiseuilleVelocity2D`,
  `PaperLib.FiniteElement.TaylorHood.poiseuillePressure2D`,
  `PaperLib.FiniteElement.TaylorHood.couetteVelocity2D_solvesSteadyNavierStokes2D`,
  `PaperLib.FiniteElement.TaylorHood.poiseuilleVelocity2D_solvesSteadyNavierStokes2D`,
  `PaperLib.FiniteElement.TaylorHood.exists_not_isIncompressible2D`,
  `PaperLib.FiniteElement.TaylorHood.exists_div2D_eq_zero_not_isIncompressible2D`.
* `PaperLib.FiniteElement.TaylorHood.IsConformingTriangulation2D`,
  `PaperLib.FiniteElement.TaylorHood.meshWidth`,
  `PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule`,
  `PaperLib.FiniteElement.TaylorHood.lagrangeFESubmodule_mono`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodVelocitySubmodule`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodZeroBoundarySubmodule`,
  `PaperLib.FiniteElement.TaylorHood.taylorHoodPressureSubmodule`.
* `PaperLib.FiniteElement.TaylorHood.velocityL2Inner2D`,
  `PaperLib.FiniteElement.TaylorHood.viscousForm2D`,
  `PaperLib.FiniteElement.TaylorHood.convectiveForm2D`,
  `PaperLib.FiniteElement.TaylorHood.divPressureForm2D`,
  `PaperLib.FiniteElement.TaylorHood.convectiveForm2D_newton_eq`,
  `PaperLib.FiniteElement.TaylorHood.divPressureForm2D_eq_zero_of_isIncompressible2D`.

## References

* C. Taylor and P. Hood, *A numerical solution of the Navier-Stokes equations using the finite
  element technique*, Computers & Fluids **1** (1973), no. 1, 73–100,
  DOI: `10.1016/0045-7930(73)90027-3`.
* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*,
  Springer Series in Computational Mathematics **5**, Springer, Berlin, 1986,
  ISBN: `978-3-642-61623-5`, DOI: `10.1007/978-3-642-61623-5`.
* D. Boffi, *Three-dimensional finite element methods for the Stokes problem*, SIAM Journal on
  Numerical Analysis **34** (1997), no. 2, 664–670, DOI: `10.1137/s0036142994270193`.
* R. Temam, *Navier–Stokes Equations*, AMS Chelsea Publishing **343**, American Mathematical
  Society, 2001, ISBN: `978-0-8218-2737-6`, DOI: `10.1090/chel/343`.
* D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*,
  Springer Series in Computational Mathematics **44**, Springer, Heidelberg, 2013,
  ISBN: `978-3-642-36518-8`, DOI: `10.1007/978-3-642-36519-5`.
* V. John, *Finite Element Methods for Incompressible Flow Problems*, Springer Series in
  Computational Mathematics **51**, Springer, Cham, 2016,
  ISBN: `978-3-319-45749-9`, DOI: `10.1007/978-3-319-45750-5`.

## Tags

finite element, Taylor-Hood, Lagrange space, Navier-Stokes, conforming triangulation
-/

public section

namespace PaperLib.FiniteElement.TaylorHood

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Planar Euclidean Vectors, Differential Operators, and Navier–Stokes Equations -/

section PlanarOperators

/-- Canonical Euclidean plane `ℝ²` endowed with its genuine `L²` inner product and norm. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- Construct a planar Euclidean vector from Cartesian coordinates `(x, y)`. -/
@[expose]
def vec2 (x y : ℝ) : Vec2 := WithLp.toLp 2 ![x, y]

@[simp, grind =] theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp, grind =] theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

@[simp] theorem vec2_zero_zero : vec2 0 0 = 0 := by ext i; fin_cases i <;> rfl

@[simp] theorem vec2_add (a b c d : ℝ) : vec2 a b + vec2 c d = vec2 (a + c) (b + d) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem vec2_neg (a b : ℝ) : -vec2 a b = vec2 (-a) (-b) := by ext i; fin_cases i <;> rfl

@[simp] theorem vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  ext i; fin_cases i <;> rfl

@[simp] theorem vec2_eta (x : Vec2) : vec2 (x 0) (x 1) = x := by ext i; fin_cases i <;> rfl

/-- Coordinate expansion of the Euclidean inner product on `Vec2`. -/
theorem inner_eq_coord_sum (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

@[simp, grind =] theorem inner_vec2 (a b c d : ℝ) : ⟪vec2 a b, vec2 c d⟫_ℝ = a * c + b * d := by
  rw [inner_eq_coord_sum, vec2_zero, vec2_zero, vec2_one, vec2_one]

/-- Squared Euclidean norm on `Vec2` in Cartesian coordinates. -/
theorem norm_sq_eq_coord_sum (u : Vec2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord_sum]; ring

@[simp, grind =] theorem norm_vec2_sq (a b : ℝ) : ‖vec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_sq_eq_coord_sum, vec2_zero, vec2_one]

/-- First-coordinate partial derivative `∂_x φ(x)` along `EuclideanSpace.single 0 (1 : ℝ)`. -/
@[expose]
noncomputable def partialX (φ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0

/-- Second-coordinate partial derivative `∂_y φ(x)` along `EuclideanSpace.single 1 (1 : ℝ)`. -/
@[expose]
noncomputable def partialY (φ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0

@[simp] theorem partialX_const (c : ℝ) (x : Vec2) : partialX (fun _ ↦ c) x = 0 := by
  simp [partialX]

@[simp] theorem partialY_const (c : ℝ) (x : Vec2) : partialY (fun _ ↦ c) x = 0 := by
  simp [partialY]

/-- Regularity guard ensuring both coordinate slices of `φ : Vec2 → ℝ` are differentiable at `x`. -/
@[expose]
def HasScalarPartialsAt2D (φ : Vec2 → ℝ) (x : Vec2) : Prop :=
  DifferentiableAt ℝ (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 ∧
  DifferentiableAt ℝ (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0

/-- Regularity guard ensuring both components of `u : Vec2 → Vec2` have coordinate partials at `x`,
avoiding totalized `deriv = 0` values. -/
@[expose]
def HasCoordPartialsAt2D (u : Vec2 → Vec2) (x : Vec2) : Prop :=
  HasScalarPartialsAt2D (fun y ↦ u y 0) x ∧ HasScalarPartialsAt2D (fun y ↦ u y 1) x

/-- Characterization of `HasCoordPartialsAt2D` in terms of componentwise scalar partials. -/
theorem hasCoordPartialsAt2D_iff (u : Vec2 → Vec2) (x : Vec2) : HasCoordPartialsAt2D u x ↔
    HasScalarPartialsAt2D (fun y ↦ u y 0) x ∧ HasScalarPartialsAt2D (fun y ↦ u y 1) x := Iff.rfl

/-- Second-order coordinate-partial regularity of a scalar field `φ : Vec2 → ℝ` at `x`:
`φ` has first coordinate partials at `x` and `∂_x φ`, `∂_y φ` are differentiable along the
`x`- and `y`-axes respectively, guarding `laplacianScalar2D` against totalized `deriv = 0`. -/
@[expose]
def HasSecondScalarPartialsAt2D (φ : Vec2 → ℝ) (x : Vec2) : Prop :=
  HasScalarPartialsAt2D φ x ∧
  DifferentiableAt ℝ
    (fun s : ℝ ↦ partialX φ (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 ∧
  DifferentiableAt ℝ
    (fun s : ℝ ↦ partialY φ (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0

/-- Second-order coordinate-partial regularity of both components of `u : Vec2 → Vec2` at `x`. -/
@[expose]
def HasSecondCoordPartialsAt2D (u : Vec2 → Vec2) (x : Vec2) : Prop :=
  HasSecondScalarPartialsAt2D (fun y ↦ u y 0) x ∧
  HasSecondScalarPartialsAt2D (fun y ↦ u y 1) x

/-- Second-order coordinate-partial regularity implies first-order coordinate-partial regularity. -/
theorem HasSecondCoordPartialsAt2D.hasCoordPartialsAt2D {u : Vec2 → Vec2} {x : Vec2}
    (h : HasSecondCoordPartialsAt2D u x) : HasCoordPartialsAt2D u x :=
  ⟨h.1.1, h.2.1⟩

/-- Componentwise time-differentiability of `u : ℝ × Vec2 → Vec2` at `(t, x)`. -/
@[expose]
def HasTimeDerivAt2D (u : ℝ × Vec2 → Vec2) (t : ℝ) (x : Vec2) : Prop :=
  DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x) 0) t ∧
  DifferentiableAt ℝ (fun s : ℝ ↦ u (s, x) 1) t

section PartialsLinearity
variable {φ ψ : Vec2 → ℝ} {u v : Vec2 → Vec2} {x : Vec2}

theorem hasScalarPartialsAt2D_const (c : ℝ) (x : Vec2) :
    HasScalarPartialsAt2D (fun _ : Vec2 ↦ c) x :=
  ⟨differentiableAt_const c, differentiableAt_const c⟩

theorem hasSecondScalarPartialsAt2D_const (c : ℝ) (x : Vec2) :
    HasSecondScalarPartialsAt2D (fun _ : Vec2 ↦ c) x := by
  refine ⟨hasScalarPartialsAt2D_const c x, ?_, ?_⟩
  · simp [partialX_const]
  · simp [partialY_const]

theorem partialX_add (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialX (fun y ↦ φ y + ψ y) x = partialX φ x + partialX ψ x := deriv_add hφ.1 hψ.1

theorem partialY_add (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialY (fun y ↦ φ y + ψ y) x = partialY φ x + partialY ψ x := deriv_add hφ.2 hψ.2

theorem partialX_sub (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialX (fun y ↦ φ y - ψ y) x = partialX φ x - partialX ψ x := deriv_sub hφ.1 hψ.1

theorem partialY_sub (hφ : HasScalarPartialsAt2D φ x) (hψ : HasScalarPartialsAt2D ψ x) :
    partialY (fun y ↦ φ y - ψ y) x = partialY φ x - partialY ψ x := deriv_sub hφ.2 hψ.2

theorem partialX_smul (c : ℝ) (hφ : HasScalarPartialsAt2D φ x) :
    partialX (fun y ↦ c * φ y) x = c * partialX φ x := deriv_const_mul c hφ.1

theorem partialY_smul (c : ℝ) (hφ : HasScalarPartialsAt2D φ x) :
    partialY (fun y ↦ c * φ y) x = c * partialY φ x := deriv_const_mul c hφ.2

theorem HasCoordPartialsAt2D.add (hu : HasCoordPartialsAt2D u x) (hv : HasCoordPartialsAt2D v x) :
    HasCoordPartialsAt2D (u + v) x :=
  ⟨⟨hu.1.1.add hv.1.1, hu.1.2.add hv.1.2⟩, ⟨hu.2.1.add hv.2.1, hu.2.2.add hv.2.2⟩⟩

theorem HasCoordPartialsAt2D.sub (hu : HasCoordPartialsAt2D u x) (hv : HasCoordPartialsAt2D v x) :
    HasCoordPartialsAt2D (u - v) x :=
  ⟨⟨hu.1.1.sub hv.1.1, hu.1.2.sub hv.1.2⟩, ⟨hu.2.1.sub hv.2.1, hu.2.2.sub hv.2.2⟩⟩

theorem HasCoordPartialsAt2D.smul (c : ℝ) (hu : HasCoordPartialsAt2D u x) :
    HasCoordPartialsAt2D (c • u) x :=
  ⟨⟨hu.1.1.const_mul c, hu.1.2.const_mul c⟩, ⟨hu.2.1.const_mul c, hu.2.2.const_mul c⟩⟩
end PartialsLinearity

/-- Planar gradient `∇φ(x) = (∂_x φ(x), ∂_y φ(x))`. -/
@[expose]
noncomputable def grad2D (φ : Vec2 → ℝ) (x : Vec2) : Vec2 := vec2 (partialX φ x) (partialY φ x)

@[simp, grind =] theorem grad2D_zero (φ : Vec2 → ℝ) (x : Vec2) : grad2D φ x 0 = partialX φ x := rfl

@[simp, grind =] theorem grad2D_one (φ : Vec2 → ℝ) (x : Vec2) : grad2D φ x 1 = partialY φ x := rfl

/-- Planar divergence `(∇ · u)(x) = ∂_x u_0(x) + ∂_y u_1(x)`. -/
@[expose]
noncomputable def div2D (u : Vec2 → Vec2) (x : Vec2) : ℝ :=
  partialX (fun y ↦ u y 0) x + partialY (fun y ↦ u y 1) x

/-- Planar scalar Laplacian `Δφ(x) = ∂_x² φ(x) + ∂_y² φ(x)`. -/
@[expose]
noncomputable def laplacianScalar2D (φ : Vec2 → ℝ) (x : Vec2) : ℝ :=
  partialX (partialX φ) x + partialY (partialY φ) x

/-- Planar vector Laplacian `Δu(x) = (Δu_0(x), Δu_1(x))`. -/
@[expose]
noncomputable def laplacianVec2D (u : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  vec2 (laplacianScalar2D (fun y ↦ u y 0) x) (laplacianScalar2D (fun y ↦ u y 1) x)

/-- Planar convective acceleration `((u · ∇) w)(x)`. -/
@[expose]
noncomputable def convective2D (u w : Vec2 → Vec2) (x : Vec2) : Vec2 :=
  vec2 (u x 0 * partialX (fun y ↦ w y 0) x + u x 1 * partialY (fun y ↦ w y 0) x)
    (u x 0 * partialX (fun y ↦ w y 1) x + u x 1 * partialY (fun y ↦ w y 1) x)

section ConvectiveLinearity
variable {u w w₁ w₂ : Vec2 → Vec2} {x : Vec2}

theorem convective2D_add_left (u₁ u₂ w : Vec2 → Vec2) (x : Vec2) :
    convective2D (u₁ + u₂) w x = convective2D u₁ w x + convective2D u₂ w x := by
  simp only [convective2D, vec2_add, Pi.add_apply, PiLp.add_apply]; congr 1 <;> ring

theorem convective2D_sub_left (u₁ u₂ w : Vec2 → Vec2) (x : Vec2) :
    convective2D (u₁ - u₂) w x = convective2D u₁ w x - convective2D u₂ w x := by
  simp only [convective2D, vec2_sub, Pi.sub_apply, PiLp.sub_apply]; congr 1 <;> ring

theorem convective2D_smul_left (c : ℝ) (u w : Vec2 → Vec2) (x : Vec2) :
    convective2D (c • u) w x = c • convective2D u w x := by
  simp only [convective2D, vec2_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]; congr 1 <;> ring

theorem convective2D_add_right (h₁ : HasCoordPartialsAt2D w₁ x) (h₂ : HasCoordPartialsAt2D w₂ x) :
    convective2D u (w₁ + w₂) x = convective2D u w₁ x + convective2D u w₂ x := by
  simp only [convective2D, vec2_add, Pi.add_apply, PiLp.add_apply]
  rw [partialX_add h₁.1 h₂.1, partialY_add h₁.1 h₂.1, partialX_add h₁.2 h₂.2,
    partialY_add h₁.2 h₂.2]; congr 1 <;> ring

theorem convective2D_sub_right (h₁ : HasCoordPartialsAt2D w₁ x) (h₂ : HasCoordPartialsAt2D w₂ x) :
    convective2D u (w₁ - w₂) x = convective2D u w₁ x - convective2D u w₂ x := by
  simp only [convective2D, vec2_sub, Pi.sub_apply, PiLp.sub_apply]
  rw [partialX_sub h₁.1 h₂.1, partialY_sub h₁.1 h₂.1, partialX_sub h₁.2 h₂.2,
    partialY_sub h₁.2 h₂.2]; congr 1 <;> ring

theorem convective2D_smul_right {c : ℝ} (hw : HasCoordPartialsAt2D w x) :
    convective2D u (c • w) x = c • convective2D u w x := by
  simp only [convective2D, vec2_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [partialX_smul c hw.1, partialY_smul c hw.1, partialX_smul c hw.2, partialY_smul c hw.2]
  congr 1 <;> ring
end ConvectiveLinearity

/-- Frobenius gradient inner product `∇u(x) : ∇v(x)` of two planar vector fields. -/
@[expose]
noncomputable def gradColon2D (u v : Vec2 → Vec2) (x : Vec2) : ℝ :=
  ⟪grad2D (fun y ↦ u y 0) x, grad2D (fun y ↦ v y 0) x⟫_ℝ +
  ⟪grad2D (fun y ↦ u y 1) x, grad2D (fun y ↦ v y 1) x⟫_ℝ

/-- Symmetry of the Frobenius gradient inner product `∇u(x) : ∇v(x)`. -/
theorem gradColon2D_comm (u v : Vec2 → Vec2) (x : Vec2) :
    gradColon2D u v x = gradColon2D v u x := by
  simp only [gradColon2D, real_inner_comm]

/-- Outward normal derivative `(∂u / ∂n)(x) = ((n · ∇) u)(x)` of a planar vector field. -/
@[expose]
noncomputable def normalDerivVec2D (u n : Vec2 → Vec2) (x : Vec2) : Vec2 := convective2D n u x

/-- Natural do-nothing outflow traction `P(x) n(x) - Re⁻¹ (∂u / ∂n)(x)`. -/
@[expose]
noncomputable def outflowTraction2D (Re : ℝ) (u : Vec2 → Vec2) (P : Vec2 → ℝ)
    (n : Vec2 → Vec2) (x : Vec2) : Vec2 := P x • n x - Re⁻¹ • normalDerivVec2D u n x

/-- Spatial slice `x ↦ u (t, x)` of a space-time field at time `t`. -/
@[expose]
def spatialSlice {α : Type*} (u : ℝ × Vec2 → α) (t : ℝ) (x : Vec2) : α := u (t, x)

@[simp, grind =] theorem spatialSlice_apply {α : Type*} (u : ℝ × Vec2 → α) (t : ℝ) (x : Vec2) :
    spatialSlice u t x = u (t, x) := rfl

/-- Componentwise time derivative `∂_t u(t, x)` of a planar velocity field. -/
@[expose]
noncomputable def timeDerivVec2D (u : ℝ × Vec2 → Vec2) (t : ℝ) (x : Vec2) : Vec2 :=
  vec2 (deriv (fun s : ℝ ↦ u (s, x) 0) t) (deriv (fun s : ℝ ↦ u (s, x) 1) t)

/-- Steady 2D Navier–Stokes momentum residual `-Re⁻¹ Δu + (u · ∇) u + ∇P`. -/
@[expose]
noncomputable def steadyMomentumResidual2D (Re : ℝ) (u : Vec2 → Vec2) (P : Vec2 → ℝ)
    (x : Vec2) : Vec2 := -(Re⁻¹ • laplacianVec2D u x) + convective2D u u x + grad2D P x

/-- Unsteady 2D Navier–Stokes momentum residual `∂_t u - Re⁻¹ Δu + (u · ∇) u + ∇P`. -/
@[expose]
noncomputable def momentumResidual2D (Re : ℝ) (u : ℝ × Vec2 → Vec2) (P : ℝ × Vec2 → ℝ)
    (t : ℝ) (x : Vec2) : Vec2 :=
  timeDerivVec2D u t x + steadyMomentumResidual2D Re (spatialSlice u t) (spatialSlice P t) x

/-- Pointwise divergence-free incompressibility condition `∇ · u = 0` on `D ⊆ ℝ²`, guarded by
first-order coordinate-partial differentiability `HasCoordPartialsAt2D u x` at every `x ∈ D`. -/
@[expose]
def IsIncompressible2D (u : Vec2 → Vec2) (D : Set Vec2) : Prop :=
  ∀ x ∈ D, HasCoordPartialsAt2D u x ∧ div2D u x = 0

/-- Unfolding equivalence for `IsIncompressible2D`. -/
theorem isIncompressible2D_iff (u : Vec2 → Vec2) (D : Set Vec2) :
    IsIncompressible2D u D ↔ ∀ x ∈ D, HasCoordPartialsAt2D u x ∧ div2D u x = 0 := Iff.rfl

/-- Strong steady incompressible 2D Navier–Stokes equations on `D ⊆ ℝ²` at positive Reynolds number
`Re > 0`, with explicit spatial differentiability of `u` (second order) and `P` (first order). -/
@[expose]
def SolvesSteadyNavierStokes2D (Re : ℝ) (D : Set Vec2) (u : Vec2 → Vec2) (P : Vec2 → ℝ) : Prop :=
  0 < Re ∧
  (∀ x ∈ D, HasSecondCoordPartialsAt2D u x ∧ HasScalarPartialsAt2D P x ∧
    steadyMomentumResidual2D Re u P x = 0) ∧
  IsIncompressible2D u D

/-- Unfolding equivalence for `SolvesSteadyNavierStokes2D`. -/
theorem solvesSteadyNavierStokes2D_iff (Re : ℝ) (D : Set Vec2) (u : Vec2 → Vec2) (P : Vec2 → ℝ) :
    SolvesSteadyNavierStokes2D Re D u P ↔
      0 < Re ∧
      (∀ x ∈ D, HasSecondCoordPartialsAt2D u x ∧ HasScalarPartialsAt2D P x ∧
        steadyMomentumResidual2D Re u P x = 0) ∧
      IsIncompressible2D u D := Iff.rfl

/-- Strong unsteady incompressible 2D Navier–Stokes equations on `I × D` at positive Reynolds
number `Re > 0`, with explicit temporal and spatial differentiability of `u` and `P`. -/
@[expose]
def SolvesNavierStokes2D (Re : ℝ) (I : Set ℝ) (D : Set Vec2)
    (u : ℝ × Vec2 → Vec2) (P : ℝ × Vec2 → ℝ) : Prop :=
  0 < Re ∧
  (∀ t ∈ I, ∀ x ∈ D, HasTimeDerivAt2D u t x ∧
    HasSecondCoordPartialsAt2D (spatialSlice u t) x ∧
    HasScalarPartialsAt2D (spatialSlice P t) x ∧
    momentumResidual2D Re u P t x = 0) ∧
  (∀ t ∈ I, IsIncompressible2D (spatialSlice u t) D)

/-- Unfolding equivalence for `SolvesNavierStokes2D`. -/
theorem solvesNavierStokes2D_iff (Re : ℝ) (I : Set ℝ) (D : Set Vec2)
    (u : ℝ × Vec2 → Vec2) (P : ℝ × Vec2 → ℝ) :
    SolvesNavierStokes2D Re I D u P ↔
      0 < Re ∧
      (∀ t ∈ I, ∀ x ∈ D, HasTimeDerivAt2D u t x ∧
        HasSecondCoordPartialsAt2D (spatialSlice u t) x ∧
        HasScalarPartialsAt2D (spatialSlice P t) x ∧
        momentumResidual2D Re u P t x = 0) ∧
      (∀ t ∈ I, IsIncompressible2D (spatialSlice u t) D) := Iff.rfl

/-- Dirichlet inflow boundary condition `u = u_in` on `Γ_in`. -/
@[expose]
def SatisfiesInflowBC (Γ_in : Set Vec2) (u_in u : Vec2 → Vec2) : Prop := ∀ x ∈ Γ_in, u x = u_in x

/-- Unfolding equivalence for `SatisfiesInflowBC`. -/
theorem satisfiesInflowBC_iff (Γ_in : Set Vec2) (u_in u : Vec2 → Vec2) :
    SatisfiesInflowBC Γ_in u_in u ↔ ∀ x ∈ Γ_in, u x = u_in x := Iff.rfl

/-- Homogeneous no-slip wall boundary condition `u = 0` on `Γ_wall`. -/
@[expose]
def SatisfiesNoSlipBC (Γ_wall : Set Vec2) (u : Vec2 → Vec2) : Prop := ∀ x ∈ Γ_wall, u x = 0

/-- Unfolding equivalence for `SatisfiesNoSlipBC`. -/
theorem satisfiesNoSlipBC_iff (Γ_wall : Set Vec2) (u : Vec2 → Vec2) :
    SatisfiesNoSlipBC Γ_wall u ↔ ∀ x ∈ Γ_wall, u x = 0 := Iff.rfl

/-- Do-nothing natural outflow boundary condition `P n - Re⁻¹ ∂u/∂n = 0` on `Γ_out` at positive
Reynolds number `Re > 0`, guarded by coordinate-partial differentiability of `u` on `Γ_out`. -/
@[expose]
def SatisfiesOutflowBC (Re : ℝ) (Γ_out : Set Vec2) (n u : Vec2 → Vec2) (P : Vec2 → ℝ) : Prop :=
  0 < Re ∧ ∀ x ∈ Γ_out, HasCoordPartialsAt2D u x ∧ outflowTraction2D Re u P n x = 0

/-- Unfolding equivalence for `SatisfiesOutflowBC`. -/
theorem satisfiesOutflowBC_iff (Re : ℝ) (Γ_out : Set Vec2) (n u : Vec2 → Vec2) (P : Vec2 → ℝ) :
    SatisfiesOutflowBC Re Γ_out n u P ↔
      0 < Re ∧ ∀ x ∈ Γ_out, HasCoordPartialsAt2D u x ∧ outflowTraction2D Re u P n x = 0 := Iff.rfl

end PlanarOperators

/-! ### 2. Exact Couette/Poiseuille Solutions and Regularity Counterexamples -/

section ExactFlowWitnesses

private lemma partialX_of_coord_one (f : ℝ → ℝ) (x : Vec2) :
    partialX (fun y ↦ f (y 1)) x = 0 := by
  rw [partialX, show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
    fun _ ↦ f (x 1) from funext fun s ↦ by simp, deriv_const']

private lemma partialY_of_coord_zero (f : ℝ → ℝ) (x : Vec2) :
    partialY (fun y ↦ f (y 0)) x = 0 := by
  rw [partialY, show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) =
    fun _ ↦ f (x 0) from funext fun s ↦ by simp, deriv_const']

private lemma differentiableAt_sliceX_of_coord_one (f : ℝ → ℝ) (x : Vec2) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) 0 := by
  rw [show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1)) =
    fun _ ↦ f (x 1) from funext fun s ↦ by simp]
  exact differentiableAt_const (f (x 1))

private lemma differentiableAt_sliceY_of_coord_zero (f : ℝ → ℝ) (x : Vec2) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) 0 := by
  rw [show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0)) =
    fun _ ↦ f (x 0) from funext fun s ↦ by simp]
  exact differentiableAt_const (f (x 0))

private lemma partialX_of_coord_zero {f : ℝ → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x 0 + s)) d 0) : partialX (fun y ↦ f (y 0)) x = d := by
  rw [partialX, show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) =
    fun s ↦ f (x 0 + s) from funext fun s ↦ by simp, hd.deriv]

private lemma differentiableAt_sliceX_of_coord_zero {f : ℝ → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x 0 + s)) d 0) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) 0 := by
  rw [show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0)) =
    fun s ↦ f (x 0 + s) from funext fun s ↦ by simp]
  exact hd.differentiableAt

private lemma partialY_of_coord_one {f : ℝ → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x 1 + s)) d 0) : partialY (fun y ↦ f (y 1)) x = d := by
  rw [partialY, show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
    fun s ↦ f (x 1 + s) from funext fun s ↦ by simp, hd.deriv]

private lemma differentiableAt_sliceY_of_coord_one {f : ℝ → ℝ} {x : Vec2} {d : ℝ}
    (hd : HasDerivAt (fun s : ℝ ↦ f (x 1 + s)) d 0) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) 0 := by
  rw [show (fun s : ℝ ↦ f ((x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1)) =
    fun s ↦ f (x 1 + s) from funext fun s ↦ by simp]
  exact hd.differentiableAt

private lemma partialX_coord_one (x : Vec2) : partialX (fun y : Vec2 ↦ y 1) x = 0 :=
  partialX_of_coord_one (fun t ↦ t) x

private lemma partialY_coord_one (x : Vec2) : partialY (fun y : Vec2 ↦ y 1) x = 1 :=
  partialY_of_coord_one (f := fun t ↦ t) ((hasDerivAt_id (0 : ℝ)).const_add (x 1))

private lemma laplacianScalar2D_zero (x : Vec2) : laplacianScalar2D (fun _ ↦ 0) x = 0 := by
  rw [laplacianScalar2D,
    show partialX (fun _ : Vec2 ↦ (0 : ℝ)) = fun _ ↦ 0 from funext (partialX_const 0),
    show partialY (fun _ : Vec2 ↦ (0 : ℝ)) = fun _ ↦ 0 from funext (partialY_const 0)]
  simp

/-- Planar Couette shear velocity field `(x, y) ↦ (y, 0)`. -/
@[expose]
def couetteVelocity2D (x : Vec2) : Vec2 := vec2 (x 1) 0

@[simp, grind =] theorem couetteVelocity2D_zero (x : Vec2) : couetteVelocity2D x 0 = x 1 := rfl

@[simp, grind =] theorem couetteVelocity2D_one (x : Vec2) : couetteVelocity2D x 1 = 0 := rfl

/-- Couette shear flow has second-order coordinate partials at every point `x : Vec2`. -/
theorem hasSecondCoordPartialsAt2D_couetteVelocity2D (x : Vec2) :
    HasSecondCoordPartialsAt2D couetteVelocity2D x := by
  refine ⟨⟨⟨differentiableAt_sliceX_of_coord_one id x,
    differentiableAt_sliceY_of_coord_one (f := id)
      ((hasDerivAt_id (0 : ℝ)).const_add (x 1))⟩, ?_, ?_⟩,
    hasSecondScalarPartialsAt2D_const 0 x⟩
  · simp [partialX_coord_one]
  · simp [partialY_coord_one]

/-- Couette shear flow has first-order coordinate partials at every point `x : Vec2`. -/
theorem hasCoordPartialsAt2D_couetteVelocity2D (x : Vec2) :
    HasCoordPartialsAt2D couetteVelocity2D x :=
  (hasSecondCoordPartialsAt2D_couetteVelocity2D x).hasCoordPartialsAt2D

theorem div2D_couetteVelocity2D (x : Vec2) : div2D couetteVelocity2D x = 0 := by
  simp [div2D, partialX_coord_one]

/-- Couette shear flow is incompressible on every planar domain `D`. -/
theorem couetteVelocity2D_isIncompressible2D (D : Set Vec2) :
    IsIncompressible2D couetteVelocity2D D := fun x _ ↦
  ⟨hasCoordPartialsAt2D_couetteVelocity2D x, div2D_couetteVelocity2D x⟩

theorem laplacianVec2D_couetteVelocity2D (x : Vec2) : laplacianVec2D couetteVelocity2D x = 0 := by
  rw [laplacianVec2D]; simp_rw [couetteVelocity2D_zero, couetteVelocity2D_one]
  rw [laplacianScalar2D_zero, laplacianScalar2D,
    show partialX (fun y : Vec2 ↦ y 1) = fun _ ↦ 0 from funext partialX_coord_one,
    show partialY (fun y : Vec2 ↦ y 1) = fun _ ↦ 1 from funext partialY_coord_one]
  simp

theorem convective2D_couetteVelocity2D (x : Vec2) :
    convective2D couetteVelocity2D couetteVelocity2D x = 0 := by
  simp [convective2D, partialX_coord_one]

/-- Every steady 2D Navier–Stokes solution defines a stationary unsteady solution on `I × D`. -/
theorem SolvesSteadyNavierStokes2D.solvesNavierStokes2D {Re : ℝ} {D : Set Vec2}
    {u : Vec2 → Vec2} {P : Vec2 → ℝ} (h : SolvesSteadyNavierStokes2D Re D u P) (I : Set ℝ) :
    SolvesNavierStokes2D Re I D (fun p ↦ u p.2) (fun p ↦ P p.2) := by
  refine ⟨h.1, fun t _ x hx ↦ ?_, fun _ _ ↦ h.2.2⟩
  obtain ⟨hu2, hP1, hres⟩ := h.2.1 x hx
  refine ⟨⟨differentiableAt_const (u x 0), differentiableAt_const (u x 1)⟩, hu2, hP1, ?_⟩
  rw [momentumResidual2D, timeDerivVec2D]
  simp only [deriv_const', vec2_zero_zero, zero_add]
  exact hres

/-- Couette shear flow with zero pressure solves the steady 2D Navier–Stokes equations for
every `0 < Re`. -/
theorem couetteVelocity2D_solvesSteadyNavierStokes2D {Re : ℝ} (hRe : 0 < Re) (D : Set Vec2) :
    SolvesSteadyNavierStokes2D Re D couetteVelocity2D (fun _ ↦ 0) :=
  ⟨hRe, fun x _ ↦ ⟨hasSecondCoordPartialsAt2D_couetteVelocity2D x,
    hasScalarPartialsAt2D_const 0 x, by
      simp [steadyMomentumResidual2D, laplacianVec2D_couetteVelocity2D,
        convective2D_couetteVelocity2D, grad2D]⟩,
    couetteVelocity2D_isIncompressible2D D⟩

/-- Stationary Couette shear flow solves the unsteady 2D Navier–Stokes equations on `I × D` for
every `0 < Re`. -/
theorem couetteVelocity2D_solvesNavierStokes2D {Re : ℝ} (hRe : 0 < Re) (I : Set ℝ) (D : Set Vec2) :
    SolvesNavierStokes2D Re I D (fun p ↦ couetteVelocity2D p.2) (fun _ ↦ 0) :=
  (couetteVelocity2D_solvesSteadyNavierStokes2D hRe D).solvesNavierStokes2D I

/-- Couette shear flow with zero pressure satisfies the do-nothing outflow condition on any
boundary `Γ_out` with horizontal outward normal `(1, 0)` for every `0 < Re`. -/
theorem couetteVelocity2D_satisfiesOutflowBC {Re : ℝ} (hRe : 0 < Re) (Γ_out : Set Vec2) :
    SatisfiesOutflowBC Re Γ_out (fun _ ↦ vec2 1 0) couetteVelocity2D (fun _ ↦ 0) :=
  ⟨hRe, fun x _ ↦ ⟨hasCoordPartialsAt2D_couetteVelocity2D x, by
    simp [outflowTraction2D, normalDerivVec2D, convective2D, partialX_coord_one]⟩⟩

/-- Planar Poiseuille parabolic channel velocity `(x, y) ↦ (c (b - y) (y - a), 0)`. -/
@[expose]
def poiseuilleVelocity2D (c a b : ℝ) (x : Vec2) : Vec2 := vec2 (c * (b - x 1) * (x 1 - a)) 0

@[simp, grind =] theorem poiseuilleVelocity2D_zero (c a b : ℝ) (x : Vec2) :
    poiseuilleVelocity2D c a b x 0 = c * (b - x 1) * (x 1 - a) := rfl

@[simp, grind =] theorem poiseuilleVelocity2D_one (c a b : ℝ) (x : Vec2) :
    poiseuilleVelocity2D c a b x 1 = 0 := rfl

/-- Linear driving pressure `P(x, y) = -(2 c / Re) x` balancing Poiseuille viscous diffusion. -/
@[expose]
noncomputable def poiseuillePressure2D (Re c : ℝ) (x : Vec2) : ℝ := -(2 * c / Re) * x 0

section PoiseuilleOps
variable (c a b : ℝ)

private lemma poiseuille_partialY_eq (z : Vec2) :
    partialY (fun y : Vec2 ↦ c * (b - y 1) * (y 1 - a)) z = c * (a + b - 2 * z 1) := by
  have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (z 1)).const_sub b).const_mul c).mul
    (((hasDerivAt_id (0 : ℝ)).const_add (z 1)).sub_const a)
  rw [partialY_of_coord_one (f := fun t ↦ c * (b - t) * (t - a)) hd]; simp only [id_eq]; ring

/-- Planar Poiseuille velocity has second-order coordinate partials at every point `x : Vec2`. -/
theorem hasSecondCoordPartialsAt2D_poiseuilleVelocity2D (x : Vec2) :
    HasSecondCoordPartialsAt2D (poiseuilleVelocity2D c a b) x := by
  have hd1 := ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_sub b).const_mul c).mul
    (((hasDerivAt_id (0 : ℝ)).const_add (x 1)).sub_const a)
  have hd2 :=
    ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul 2).const_sub (a + b)).const_mul c
  refine ⟨⟨⟨differentiableAt_sliceX_of_coord_one (fun t ↦ c * (b - t) * (t - a)) x,
    differentiableAt_sliceY_of_coord_one (f := fun t ↦ c * (b - t) * (t - a)) hd1⟩, ?_, ?_⟩,
    hasSecondScalarPartialsAt2D_const 0 x⟩
  · simp_rw [poiseuilleVelocity2D_zero, partialX_of_coord_one (fun t ↦ c * (b - t) * (t - a))]
    exact differentiableAt_const (0 : ℝ)
  · simp_rw [poiseuilleVelocity2D_zero, poiseuille_partialY_eq c a b]
    exact differentiableAt_sliceY_of_coord_one (f := fun t ↦ c * (a + b - 2 * t)) hd2

/-- Planar Poiseuille velocity has first-order coordinate partials at every point `x : Vec2`. -/
theorem hasCoordPartialsAt2D_poiseuilleVelocity2D (x : Vec2) :
    HasCoordPartialsAt2D (poiseuilleVelocity2D c a b) x :=
  (hasSecondCoordPartialsAt2D_poiseuilleVelocity2D c a b x).hasCoordPartialsAt2D

/-- Planar Poiseuille pressure has first-order coordinate partials at every point `x : Vec2`. -/
theorem hasScalarPartialsAt2D_poiseuillePressure2D (Re : ℝ) (x : Vec2) :
    HasScalarPartialsAt2D (poiseuillePressure2D Re c) x :=
  ⟨differentiableAt_sliceX_of_coord_zero (f := fun t ↦ -(2 * c / Re) * t)
      (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (-(2 * c / Re))),
    differentiableAt_sliceY_of_coord_zero (fun t ↦ -(2 * c / Re) * t) x⟩

theorem div2D_poiseuilleVelocity2D (x : Vec2) : div2D (poiseuilleVelocity2D c a b) x = 0 := by
  simp [div2D, partialX_of_coord_one (fun t ↦ c * (b - t) * (t - a))]

/-- Planar Poiseuille channel flow is incompressible on every domain `D`. -/
theorem poiseuilleVelocity2D_isIncompressible2D (D : Set Vec2) :
    IsIncompressible2D (poiseuilleVelocity2D c a b) D := fun x _ ↦
  ⟨hasCoordPartialsAt2D_poiseuilleVelocity2D c a b x, div2D_poiseuilleVelocity2D c a b x⟩

theorem laplacianVec2D_poiseuilleVelocity2D (x : Vec2) :
    laplacianVec2D (poiseuilleVelocity2D c a b) x = vec2 (-2 * c) 0 := by
  have hyy : partialY (fun y : Vec2 ↦ c * (a + b - 2 * y 1)) x = -2 * c := by
    have hd := ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).const_mul 2).const_sub (a + b)).const_mul
      c
    rw [partialY_of_coord_one (f := fun t ↦ c * (a + b - 2 * t)) hd]; ring
  rw [laplacianVec2D]; simp_rw [poiseuilleVelocity2D_zero, poiseuilleVelocity2D_one]
  rw [laplacianScalar2D_zero, laplacianScalar2D,
    show partialX (fun y : Vec2 ↦ c * (b - y 1) * (y 1 - a)) = fun _ ↦ 0 from
      funext (partialX_of_coord_one (fun t ↦ c * (b - t) * (t - a))),
    show partialY (fun y : Vec2 ↦ c * (b - y 1) * (y 1 - a)) = fun y ↦ c * (a + b - 2 * y 1) from
      funext (poiseuille_partialY_eq c a b), partialX_const, zero_add, hyy]

theorem grad2D_poiseuillePressure2D (Re : ℝ) (x : Vec2) :
    grad2D (poiseuillePressure2D Re c) x = vec2 (-(2 * c / Re)) 0 := by
  have hx : partialX (fun y : Vec2 ↦ -(2 * c / Re) * y 0) x = -(2 * c / Re) := by
    have hd := ((hasDerivAt_id (0 : ℝ)).const_add (x 0)).const_mul (-(2 * c / Re))
    rw [partialX_of_coord_zero (f := fun t ↦ -(2 * c / Re) * t) hd, mul_one]
  exact congrArg₂ vec2 hx (partialY_of_coord_zero (fun t ↦ -(2 * c / Re) * t) x)

/-- Planar Poiseuille flow solves the steady 2D Navier–Stokes equations for every `0 < Re`. -/
theorem poiseuilleVelocity2D_solvesSteadyNavierStokes2D {Re : ℝ} (hRe : 0 < Re) (D : Set Vec2) :
    SolvesSteadyNavierStokes2D Re D (poiseuilleVelocity2D c a b) (poiseuillePressure2D Re c) := by
  refine ⟨hRe, fun x _ ↦ ⟨hasSecondCoordPartialsAt2D_poiseuilleVelocity2D c a b x,
    hasScalarPartialsAt2D_poiseuillePressure2D c Re x, ?_⟩,
    poiseuilleVelocity2D_isIncompressible2D c a b D⟩
  have hconv : convective2D (poiseuilleVelocity2D c a b) (poiseuilleVelocity2D c a b) x = 0 := by
    simp [convective2D, partialX_of_coord_one (fun t ↦ c * (b - t) * (t - a))]
  rw [steadyMomentumResidual2D, laplacianVec2D_poiseuilleVelocity2D, hconv,
    grad2D_poiseuillePressure2D, vec2_smul, vec2_neg, add_zero, vec2_add,
    show -(Re⁻¹ * (-2 * c)) + -(2 * c / Re) = 0 by field_simp [hRe.ne']; ring]; simp

/-- Stationary Poiseuille flow solves the unsteady 2D Navier–Stokes equations for every `0 < Re`. -/
theorem poiseuilleVelocity2D_solvesNavierStokes2D {Re : ℝ} (hRe : 0 < Re) (I : Set ℝ)
    (D : Set Vec2) :
    SolvesNavierStokes2D Re I D (fun p ↦ poiseuilleVelocity2D c a b p.2)
      (fun p ↦ poiseuillePressure2D Re c p.2) :=
  (poiseuilleVelocity2D_solvesSteadyNavierStokes2D c a b hRe D).solvesNavierStokes2D I
end PoiseuilleOps

/-- Negative compressible witness: `(x, y) ↦ (x, 0)` has unit divergence and fails
`IsIncompressible2D` on every nonempty domain `D`. -/
theorem exists_not_isIncompressible2D {D : Set Vec2} (hD : D.Nonempty) :
    ∃ u : Vec2 → Vec2, ¬ IsIncompressible2D u D := by
  refine ⟨fun x ↦ vec2 (x 0) 0, fun hinc ↦ ?_⟩
  obtain ⟨x, hx⟩ := hD
  have hdiv : div2D (fun y : Vec2 ↦ vec2 (y 0) 0) x = 1 := by
    simp only [div2D, vec2_zero, vec2_one, partialY_const, add_zero]
    exact partialX_of_coord_zero (f := fun t ↦ t) ((hasDerivAt_id (0 : ℝ)).const_add (x 0))
  linarith [(hinc x hx).2]

/-- Regularity-guard witness: on any nonempty domain `D`, there exists a discontinuous velocity
field whose totalized `div2D` vanishes at some `x₀ ∈ D`, yet `IsIncompressible2D u D` fails because
coordinate-partial differentiability fails at `x₀`. -/
theorem exists_div2D_eq_zero_not_isIncompressible2D {D : Set Vec2} (hD : D.Nonempty) :
    ∃ u : Vec2 → Vec2, ∃ x₀ ∈ D, div2D u x₀ = 0 ∧ ¬ IsIncompressible2D u D := by
  classical
  obtain ⟨x₀, hx₀⟩ := hD
  let u : Vec2 → Vec2 := fun y ↦ vec2 (if y 0 = x₀ 0 then 1 else 0) 0
  have hslice_eq : (fun s : ℝ ↦
      u (x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
      fun s : ℝ ↦ if s = 0 then (1 : ℝ) else 0 := by
    funext s
    simp [u]
  have hnot_diff : ¬ DifferentiableAt ℝ
      (fun s : ℝ ↦ u (x₀ + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) 0 := by
    rw [hslice_eq]
    intro hdiff
    have hcont : ContinuousAt (fun s : ℝ ↦ if s = 0 then (1 : ℝ) else 0) 0 := hdiff.continuousAt
    have hlim : Filter.Tendsto (fun n : ℕ ↦
        if (1 / (n + 1 : ℝ)) = 0 then (1 : ℝ) else 0) Filter.atTop
        (nhds (if (0 : ℝ) = 0 then (1 : ℝ) else 0)) :=
      hcont.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : (fun n : ℕ ↦ if (1 / (n + 1 : ℝ)) = 0 then (1 : ℝ) else 0) = fun _ ↦ 0 := by
      funext n
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      simp [hne]
    rw [hseq] at hlim
    simp only [↓reduceIte] at hlim
    linarith [tendsto_nhds_unique tendsto_const_nhds hlim]
  have hdiv : div2D u x₀ = 0 := by
    simp only [div2D, partialX, u, vec2_zero, vec2_one, partialY_const, add_zero]
    exact deriv_zero_of_not_differentiableAt (by simpa [u] using hnot_diff)
  exact ⟨u, x₀, hx₀, hdiv, fun hinc ↦ hnot_diff (hinc x₀ hx₀).1.1.1⟩

/-- Non-positive Reynolds numbers fail `SolvesSteadyNavierStokes2D`. -/
theorem not_solvesSteadyNavierStokes2D_of_nonpos {Re : ℝ} (hRe : Re ≤ 0) (D : Set Vec2)
    (u : Vec2 → Vec2) (P : Vec2 → ℝ) : ¬ SolvesSteadyNavierStokes2D Re D u P :=
  fun h ↦ not_lt_of_ge hRe h.1

/-- Non-positive Reynolds numbers fail `SolvesNavierStokes2D`. -/
theorem not_solvesNavierStokes2D_of_nonpos {Re : ℝ} (hRe : Re ≤ 0) (I : Set ℝ) (D : Set Vec2)
    (u : ℝ × Vec2 → Vec2) (P : ℝ × Vec2 → ℝ) : ¬ SolvesNavierStokes2D Re I D u P :=
  fun h ↦ not_lt_of_ge hRe h.1

/-- Non-positive Reynolds numbers fail `SatisfiesOutflowBC`. -/
theorem not_satisfiesOutflowBC_of_nonpos {Re : ℝ} (hRe : Re ≤ 0) (Γ_out : Set Vec2)
    (n u : Vec2 → Vec2) (P : Vec2 → ℝ) : ¬ SatisfiesOutflowBC Re Γ_out n u P :=
  fun h ↦ not_lt_of_ge hRe h.1

end ExactFlowWitnesses

/-! ### 3. Conforming Triangulations and Taylor–Hood (`P²`–`P¹`) Finite Element Spaces -/

section TaylorHoodSpaces

/-- A finite collection of planar affine triangles forms a conforming triangulation of `D ⊆ ℝ²`
when their closed interiors cover `closure D`, have pairwise disjoint topological interiors, and
distinct triangles intersect in `∅`, a shared vertex, or a shared closed edge. -/
@[expose]
def IsConformingTriangulation2D (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)) : Prop :=
  (⋃ T ∈ mesh, T.closedInterior) = closure D ∧
  (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, T₁ ≠ T₂ →
    Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior)) ∧
  (∀ T₁ ∈ mesh, ∀ T₂ ∈ mesh, T₁ ≠ T₂ →
    T₁.closedInterior ∩ T₂.closedInterior = ∅ ∨
    (∃ i j : Fin 3, T₁.points i = T₂.points j ∧
      T₁.closedInterior ∩ T₂.closedInterior = {T₁.points i}) ∨
    (∃ i₁ i₂ j₁ j₂ : Fin 3, i₁ ≠ i₂ ∧ j₁ ≠ j₂ ∧
      T₁.points i₁ = T₂.points j₁ ∧ T₁.points i₂ = T₂.points j₂ ∧
      T₁.closedInterior ∩ T₂.closedInterior = segment ℝ (T₁.points i₁) (T₁.points i₂)))

/-- Mesh width `h = max_{G ∈ cells} diam(G)` of a nonempty finite cell collection. -/
@[expose]
noncomputable def meshWidth (cells : Finset (Set Vec2)) (hne : cells.Nonempty) : ℝ :=
  cells.sup' hne Metric.diam

theorem le_meshWidth {cells : Finset (Set Vec2)} (hne : cells.Nonempty) {G : Set Vec2}
    (hG : G ∈ cells) : Metric.diam G ≤ meshWidth cells hne := Finset.le_sup' Metric.diam hG

theorem meshWidth_nonneg (cells : Finset (Set Vec2)) (hne : cells.Nonempty) :
    0 ≤ meshWidth cells hne := by
  obtain ⟨G, hG⟩ := hne; exact Metric.diam_nonneg.trans (le_meshWidth ⟨G, hG⟩ hG)

/-- Upper-bound characterization of `meshWidth`. -/
theorem meshWidth_le_iff {cells : Finset (Set Vec2)} (hne : cells.Nonempty)
    {h : ℝ} : meshWidth cells hne ≤ h ↔ ∀ G ∈ cells, Metric.diam G ≤ h :=
  Finset.sup'_le_iff hne Metric.diam

private noncomputable def refTriangle2D : Affine.Triangle ℝ Vec2 where
  points := ![vec2 0 0, vec2 1 0, vec2 0 1]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![vec2 0 0, vec2 1 0, vec2 0 1] 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have hj := congrArg (fun u : Vec2 ↦ u j) hg
    fin_cases j <;> simpa [Fin.sum_univ_two, finSuccAboveEquiv_apply] using hj

/-- Positive existence: `{refTriangle2D}` is a conforming triangulation of its closed interior. -/
theorem exists_isConformingTriangulation2D :
    ∃ (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)),
      D.Nonempty ∧ IsConformingTriangulation2D D mesh := by
  have hsing : ∀ T₁ ∈ ({refTriangle2D} : Finset _), ∀ T₂ ∈ ({refTriangle2D} : Finset _),
      T₁ ≠ T₂ → False := fun _ h₁ _ h₂ hne ↦
    hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)
  refine ⟨refTriangle2D.closedInterior, {refTriangle2D},
    ⟨refTriangle2D.points 0, refTriangle2D.point_mem_closedInterior 0⟩, ?_,
    fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim,
    fun T₁ h₁ T₂ h₂ hne ↦ (hsing T₁ h₁ T₂ h₂ hne).elim⟩
  have hclosed : IsClosed refTriangle2D.closedInterior := by
    rw [← refTriangle2D.convexHull_eq_closedInterior]
    exact (Set.finite_range refTriangle2D.points).isCompact_convexHull (𝕜 := ℝ) |>.isClosed
  rw [Finset.set_biUnion_singleton, hclosed.closure_eq]

/-- Negative existence: a single triangle does not form a conforming triangulation of `Set.univ`. -/
theorem exists_not_isConformingTriangulation2D :
    ∃ (D : Set Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2)),
      mesh.Nonempty ∧ ¬ IsConformingTriangulation2D D mesh := by
  refine ⟨Set.univ, {refTriangle2D}, Finset.singleton_nonempty _, fun ⟨hcov, _, _⟩ ↦ ?_⟩
  have hmem : vec2 2 2 ∈ refTriangle2D.closedInterior := by
    have h := Set.mem_univ (vec2 2 2)
    rwa [← closure_univ, ← hcov, Finset.set_biUnion_singleton] at h
  rw [← refTriangle2D.convexHull_eq_closedInterior, convexHull_range_eq_exists_affineCombination]
    at hmem
  obtain ⟨s, w, hw_nonneg, hw_sum, hcomb⟩ := hmem
  have hval := congrArg (fun u : Vec2 ↦ u 0) hcomb
  rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
    Finset.weightedVSubOfPoint_apply] at hval
  have hsum0 : ∀ t : Finset (Fin 3), (∑ i ∈ t, w i • refTriangle2D.points i : Vec2) 0 =
      ∑ i ∈ t, w i * refTriangle2D.points i 0 := fun t ↦ by
    classical induction t using Finset.induction with
    | empty => simp | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  have hle : ∑ i ∈ s, w i * refTriangle2D.points i 0 ≤ ∑ i ∈ s, w i * 1 := Finset.sum_le_sum
    fun i hi ↦ mul_le_mul_of_nonneg_left (by fin_cases i <;> simp [refTriangle2D]) (hw_nonneg i hi)
  simp only [mul_one, hw_sum, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero] at hle hval
  rw [hsum0 s, vec2_zero] at hval; linarith

private lemma continuous_mvPolynomial_eval_vec2 (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, MvPolynomial.eval_X]; exact hp.mul (PiLp.continuous_apply 2 _ i)

/-- Every polynomial function in `Module.polyFunSubmodule Vec2 r` is globally continuous. -/
theorem continuous_of_mem_polyFunSubmodule {r : ℕ} {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 r) : Continuous p := by
  obtain ⟨q, _, hq⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hp
  exact (continuous_mvPolynomial_eval_vec2 q).congr fun x ↦ (hq x).symm

section Spaces
variable (D : Set Vec2) (cells : Set (Set Vec2))

/-- Conforming `C⁰` piecewise degree-`≤ r` scalar Lagrange finite element submodule on `D ⊆ ℝ²`
over cell family `cells`, built canonically on `Module.polyFunSubmodule Vec2 r`. -/
@[expose]
noncomputable def lagrangeFESubmodule (r : ℕ) : Submodule ℝ (Vec2 → ℝ) where
  carrier := {q | ContinuousOn q (closure D) ∧
    ∀ G ∈ cells, ∃ p ∈ Module.polyFunSubmodule Vec2 r, Set.EqOn q p G}
  zero_mem' := ⟨continuousOn_const, fun _ _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun {_ _} ⟨hc₁, hp₁⟩ ⟨hc₂, hp₂⟩ ↦ ⟨hc₁.add hc₂, fun G hG ↦ by
    obtain ⟨p₁, hp₁_mem, hq₁⟩ := hp₁ G hG; obtain ⟨p₂, hp₂_mem, hq₂⟩ := hp₂ G hG
    exact ⟨p₁ + p₂, Submodule.add_mem _ hp₁_mem hp₂_mem,
      fun _ hx ↦ congrArg₂ (· + ·) (hq₁ hx) (hq₂ hx)⟩⟩
  smul_mem' := fun c {_} ⟨hc, hp⟩ ↦ ⟨continuousOn_const.mul hc, fun G hG ↦ by
    obtain ⟨p, hp_mem, hq⟩ := hp G hG
    exact ⟨c • p, Submodule.smul_mem _ c hp_mem, fun _ hx ↦ congrArg (c * ·) (hq hx)⟩⟩

/-- Monotonicity of `lagrangeFESubmodule D cells` in the polynomial degree `r`. -/
theorem lagrangeFESubmodule_mono : Monotone (lagrangeFESubmodule D cells) :=
  fun _ _ h _ ⟨hc, hp⟩ ↦ ⟨hc, fun G hG ↦ by
    obtain ⟨p, hp_mem, hqp⟩ := hp G hG; exact ⟨p, Module.polyFunSubmodule_mono h hp_mem, hqp⟩⟩

/-- Global polynomials of total degree `≤ r` embed into every conforming `lagrangeFESubmodule`. -/
theorem polyFunSubmodule_le_lagrangeFESubmodule (r : ℕ) :
    Module.polyFunSubmodule Vec2 r ≤ lagrangeFESubmodule D cells r := fun p hp ↦
  ⟨(continuous_of_mem_polyFunSubmodule hp).continuousOn, fun _ _ ↦ ⟨p, hp, Set.eqOn_refl p _⟩⟩

/-- Taylor–Hood `P²` conforming velocity finite element submodule `Vʰ`. -/
@[expose]
noncomputable def taylorHoodVelocitySubmodule : Submodule ℝ (Vec2 → Vec2) where
  carrier := {v | (fun x ↦ v x 0) ∈ lagrangeFESubmodule D cells 2 ∧
    (fun x ↦ v x 1) ∈ lagrangeFESubmodule D cells 2}
  zero_mem' := ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  add_mem' := fun {_ _} ⟨h₁₀, h₁₁⟩ ⟨h₂₀, h₂₁⟩ ↦
    ⟨Submodule.add_mem _ h₁₀ h₂₀, Submodule.add_mem _ h₁₁ h₂₁⟩
  smul_mem' := fun c {_} ⟨h₀, h₁⟩ ↦ ⟨Submodule.smul_mem _ c h₀, Submodule.smul_mem _ c h₁⟩

/-- Taylor–Hood `P¹` conforming pressure finite element submodule `Qʰ`. -/
@[expose]
noncomputable def taylorHoodPressureSubmodule : Submodule ℝ (Vec2 → ℝ) :=
  lagrangeFESubmodule D cells 1

/-- Every Taylor–Hood `P¹` pressure function lies in the scalar `P²` velocity-component space. -/
theorem taylorHoodPressureSubmodule_le_velocity_coord :
    taylorHoodPressureSubmodule D cells ≤ lagrangeFESubmodule D cells 2 :=
  lagrangeFESubmodule_mono D cells (by decide)
end Spaces

/-- Homogeneous Dirichlet Taylor–Hood velocity test submodule `Vʰ₀ = {v ∈ Vʰ | v|_{Γ_dir} = 0}`. -/
@[expose]
noncomputable def taylorHoodZeroBoundarySubmodule (D Γ_dir : Set Vec2)
    (cells : Set (Set Vec2)) : Submodule ℝ (Vec2 → Vec2) where
  carrier := {v | v ∈ taylorHoodVelocitySubmodule D cells ∧ ∀ x ∈ Γ_dir, v x = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' := fun {_ _} ⟨hv₁, hz₁⟩ ⟨hv₂, hz₂⟩ ↦
    ⟨Submodule.add_mem _ hv₁ hv₂, fun x hx ↦ by simp [hz₁ x hx, hz₂ x hx]⟩
  smul_mem' := fun c {_} ⟨hv, hz⟩ ↦
    ⟨Submodule.smul_mem _ c hv, fun x hx ↦ by simp [hz x hx]⟩

/-- The homogeneous test space is contained in `taylorHoodVelocitySubmodule`. -/
theorem taylorHoodZeroBoundarySubmodule_le (D Γ_dir : Set Vec2) (cells : Set (Set Vec2)) :
    taylorHoodZeroBoundarySubmodule D Γ_dir cells ≤ taylorHoodVelocitySubmodule D cells :=
  fun _ hv ↦ hv.1

/-- Membership characterization for `lagrangeFESubmodule`. -/
theorem mem_lagrangeFESubmodule_iff {D : Set Vec2} {cells : Set (Set Vec2)}
    {r : ℕ} {q : Vec2 → ℝ} :
    q ∈ lagrangeFESubmodule D cells r ↔ ContinuousOn q (closure D) ∧
      ∀ G ∈ cells, ∃ p ∈ Module.polyFunSubmodule Vec2 r, Set.EqOn q p G := Iff.rfl

/-- Membership characterization for `taylorHoodVelocitySubmodule`. -/
theorem mem_taylorHoodVelocitySubmodule_iff {D : Set Vec2}
    {cells : Set (Set Vec2)} {v : Vec2 → Vec2} :
    v ∈ taylorHoodVelocitySubmodule D cells ↔ (fun x ↦ v x 0) ∈ lagrangeFESubmodule D cells 2 ∧
      (fun x ↦ v x 1) ∈ lagrangeFESubmodule D cells 2 := Iff.rfl

/-- Membership characterization for `taylorHoodZeroBoundarySubmodule`. -/
theorem mem_taylorHoodZeroBoundarySubmodule_iff {D Γ_dir : Set Vec2}
    {cells : Set (Set Vec2)} {v : Vec2 → Vec2} :
    v ∈ taylorHoodZeroBoundarySubmodule D Γ_dir cells ↔
      v ∈ taylorHoodVelocitySubmodule D cells ∧ ∀ x ∈ Γ_dir, v x = 0 := Iff.rfl

@[simp, grind =] theorem mem_taylorHoodPressureSubmodule_iff {D : Set Vec2}
    {cells : Set (Set Vec2)} {q : Vec2 → ℝ} :
    q ∈ taylorHoodPressureSubmodule D cells ↔ q ∈ lagrangeFESubmodule D cells 1 := Iff.rfl

private lemma coord_mem_polyFunSubmodule (i : Fin 2) :
    (fun x : Vec2 ↦ x i) ∈ Module.polyFunSubmodule Vec2 1 :=
  Module.mem_polyFunSubmodule_euclidean_iff.mpr
    ⟨MvPolynomial.X i,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr (MvPolynomial.totalDegree_X i).le,
      fun x ↦ by simp⟩

section SpaceWitnesses
variable (D : Set Vec2) (cells : Set (Set Vec2))

/-- Nontrivial linear pressure: `x ↦ x 0` lies in `taylorHoodPressureSubmodule D cells`. -/
theorem coordZero_mem_taylorHoodPressureSubmodule :
    (fun x : Vec2 ↦ x 0) ∈ taylorHoodPressureSubmodule D cells :=
  polyFunSubmodule_le_lagrangeFESubmodule D cells 1 (coord_mem_polyFunSubmodule 0)

/-- Nontrivial linear velocity: Couette shear flow lies in `taylorHoodVelocitySubmodule`. -/
theorem couetteVelocity2D_mem_taylorHoodVelocitySubmodule :
    couetteVelocity2D ∈ taylorHoodVelocitySubmodule D cells :=
  ⟨polyFunSubmodule_le_lagrangeFESubmodule D cells 2
    (Module.polyFunSubmodule_mono (by decide : 1 ≤ 2) (coord_mem_polyFunSubmodule 1)),
    Submodule.zero_mem _⟩

/-- Nontrivial quadratic velocity: every parabolic Poiseuille profile lies in
`taylorHoodVelocitySubmodule D cells`. -/
theorem poiseuilleVelocity2D_mem_taylorHoodVelocitySubmodule (c a b : ℝ) :
    poiseuilleVelocity2D c a b ∈ taylorHoodVelocitySubmodule D cells := by
  refine ⟨polyFunSubmodule_le_lagrangeFESubmodule D cells 2 ?_, Submodule.zero_mem _⟩
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have h1 : X1.totalDegree ≤ 1 := (MvPolynomial.totalDegree_X 1).le
  refine ⟨MvPolynomial.C (-c * a * b) + MvPolynomial.C (c * (a + b)) * X1 +
      MvPolynomial.C (-c) * (X1 * X1),
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 _).mpr <|
      (MvPolynomial.totalDegree_add _ _).trans <| max_le
        ((MvPolynomial.totalDegree_add _ _).trans <| max_le
          (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 2)
          ((MvPolynomial.totalDegree_mul _ _).trans <| by
            rw [MvPolynomial.totalDegree_C, zero_add]; exact h1.trans (by decide)))
        ((MvPolynomial.totalDegree_mul _ _).trans <| by
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h1)),
    fun x ↦ by simp only [X1, poiseuilleVelocity2D_zero, map_add, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]; ring⟩

/-- Parabolic Poiseuille channel flow vanishes on the channel walls `y = a` and `y = b` and thus
belongs to `taylorHoodZeroBoundarySubmodule`. -/
theorem poiseuilleVelocity2D_mem_taylorHoodZeroBoundarySubmodule (c a b : ℝ) :
    poiseuilleVelocity2D c a b ∈
      taylorHoodZeroBoundarySubmodule D {x : Vec2 | x 1 = a ∨ x 1 = b} cells :=
  ⟨poiseuilleVelocity2D_mem_taylorHoodVelocitySubmodule D cells c a b,
    fun _ hx ↦ by rcases hx with h | h <;> simp [poiseuilleVelocity2D, h]⟩

end SpaceWitnesses

/-- Negative non-conforming witness: a discontinuous step function fails membership in
`taylorHoodPressureSubmodule Set.univ cells`. -/
theorem exists_not_mem_taylorHoodPressureSubmodule (cells : Set (Set Vec2)) :
    ∃ q : Vec2 → ℝ, q ∉ taylorHoodPressureSubmodule Set.univ cells := by
  classical
  let q : Vec2 → ℝ := fun x ↦ if x 0 ≤ 0 then 0 else 1
  refine ⟨q, fun hmem ↦ ?_⟩
  have hcont : Continuous (fun t : ℝ ↦ q (t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) :=
    (by simpa [continuousOn_univ] using hmem.1 : Continuous q).comp
      (continuous_id.smul continuous_const)
  have hq_lim : Filter.Tendsto
      (fun n : ℕ ↦ q ((1 / (n + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      Filter.atTop (nhds (q ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) :=
    (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [show (fun n : ℕ ↦ q ((1 / (n + 1 : ℝ)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun _ ↦ (1 : ℝ) from funext fun n ↦ by
        simp [q, not_le.mpr (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)],
    show q ((0 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 by simp [q]] at hq_lim
  linarith [tendsto_nhds_unique tendsto_const_nhds hq_lim]

end TaylorHoodSpaces

/-! ### 4. Canonical Navier–Stokes Weak Variational Forms -/

section WeakVariationalForms

variable (D : Set Vec2) (μ : Measure Vec2)

/-- `L²(D, μ)` velocity inner product `∫_D ⟨u(x), v(x)⟩ dμ`. -/
@[expose]
noncomputable def velocityL2Inner2D (u v : Vec2 → Vec2) : ℝ := ∫ x in D, ⟪u x, v x⟫_ℝ ∂μ

/-- Viscous diffusion bilinear form `a(u, v) = ∫_D ∇u(x) : ∇v(x) dμ`. -/
@[expose]
noncomputable def viscousForm2D (u v : Vec2 → Vec2) : ℝ := ∫ x in D, gradColon2D u v x ∂μ

/-- Convective trilinear form `c(u, w, v) = ∫_D ⟨(u · ∇) w, v⟩ dμ`. -/
@[expose]
noncomputable def convectiveForm2D (u w v : Vec2 → Vec2) : ℝ :=
  ∫ x in D, ⟪convective2D u w x, v x⟫_ℝ ∂μ

/-- Pressure–divergence coupling form `b(q, v) = ∫_D q(x) (∇ · v)(x) dμ`. -/
@[expose]
noncomputable def divPressureForm2D (q : Vec2 → ℝ) (v : Vec2 → Vec2) : ℝ :=
  ∫ x in D, q x * div2D v x ∂μ

/-- Symmetry of the `L²(D, μ)` velocity inner product. -/
theorem velocityL2Inner2D_comm (u v : Vec2 → Vec2) :
    velocityL2Inner2D D μ u v = velocityL2Inner2D D μ v u := by
  simp only [velocityL2Inner2D, real_inner_comm]

/-- Symmetry of the viscous diffusion bilinear form. -/
theorem viscousForm2D_comm (u v : Vec2 → Vec2) :
    viscousForm2D D μ u v = viscousForm2D D μ v u := by
  simp only [viscousForm2D, gradColon2D_comm]

variable {D μ}

/-- Left additivity of `convectiveForm2D` under integrability. -/
theorem convectiveForm2D_add_left {u₁ u₂ w v : Vec2 → Vec2}
    (h₁ : IntegrableOn (fun x ↦ ⟪convective2D u₁ w x, v x⟫_ℝ) D μ)
    (h₂ : IntegrableOn (fun x ↦ ⟪convective2D u₂ w x, v x⟫_ℝ) D μ) :
    convectiveForm2D D μ (u₁ + u₂) w v =
      convectiveForm2D D μ u₁ w v + convectiveForm2D D μ u₂ w v := by
  rw [convectiveForm2D, convectiveForm2D, convectiveForm2D, ← integral_add h₁ h₂]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [convective2D_add_left, inner_add_left]

/-- Left subtraction linearity of `convectiveForm2D` under integrability. -/
theorem convectiveForm2D_sub_left {u₁ u₂ w v : Vec2 → Vec2}
    (h₁ : IntegrableOn (fun x ↦ ⟪convective2D u₁ w x, v x⟫_ℝ) D μ)
    (h₂ : IntegrableOn (fun x ↦ ⟪convective2D u₂ w x, v x⟫_ℝ) D μ) :
    convectiveForm2D D μ (u₁ - u₂) w v =
      convectiveForm2D D μ u₁ w v - convectiveForm2D D μ u₂ w v := by
  rw [convectiveForm2D, convectiveForm2D, convectiveForm2D, ← integral_sub h₁ h₂]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [convective2D_sub_left, inner_sub_left]

/-- Right additivity of `convectiveForm2D` under partial-derivative and integrability guards. -/
theorem convectiveForm2D_add_right {u w₁ w₂ v : Vec2 → Vec2} (hD : MeasurableSet D)
    (hw₁ : ∀ x ∈ D, HasCoordPartialsAt2D w₁ x) (hw₂ : ∀ x ∈ D, HasCoordPartialsAt2D w₂ x)
    (h₁ : IntegrableOn (fun x ↦ ⟪convective2D u w₁ x, v x⟫_ℝ) D μ)
    (h₂ : IntegrableOn (fun x ↦ ⟪convective2D u w₂ x, v x⟫_ℝ) D μ) :
    convectiveForm2D D μ u (w₁ + w₂) v =
      convectiveForm2D D μ u w₁ v + convectiveForm2D D μ u w₂ v := by
  rw [convectiveForm2D, convectiveForm2D, convectiveForm2D, ← integral_add h₁ h₂]
  exact setIntegral_congr_fun hD fun x hx ↦ by
    rw [convective2D_add_right (hw₁ x hx) (hw₂ x hx), inner_add_left]

/-- Right subtraction linearity of `convectiveForm2D` under partial-derivative and integrability
guards. -/
theorem convectiveForm2D_sub_right {u w₁ w₂ v : Vec2 → Vec2} (hD : MeasurableSet D)
    (hw₁ : ∀ x ∈ D, HasCoordPartialsAt2D w₁ x) (hw₂ : ∀ x ∈ D, HasCoordPartialsAt2D w₂ x)
    (h₁ : IntegrableOn (fun x ↦ ⟪convective2D u w₁ x, v x⟫_ℝ) D μ)
    (h₂ : IntegrableOn (fun x ↦ ⟪convective2D u w₂ x, v x⟫_ℝ) D μ) :
    convectiveForm2D D μ u (w₁ - w₂) v =
      convectiveForm2D D μ u w₁ v - convectiveForm2D D μ u w₂ v := by
  rw [convectiveForm2D, convectiveForm2D, convectiveForm2D, ← integral_sub h₁ h₂]
  exact setIntegral_congr_fun hD fun x hx ↦ by
    rw [convective2D_sub_right (hw₁ x hx) (hw₂ x hx), inner_sub_left]

/-- Exact algebraic identity for first-order Newton linearization of `convectiveForm2D` around `u`
with increment `w - u`. -/
theorem convectiveForm2D_newton_eq {u w v : Vec2 → Vec2} (hD : MeasurableSet D)
    (hu : ∀ x ∈ D, HasCoordPartialsAt2D u x) (hw : ∀ x ∈ D, HasCoordPartialsAt2D w x)
    (h_uu : IntegrableOn (fun x ↦ ⟪convective2D u u x, v x⟫_ℝ) D μ)
    (h_wu : IntegrableOn (fun x ↦ ⟪convective2D w u x, v x⟫_ℝ) D μ)
    (h_uw : IntegrableOn (fun x ↦ ⟪convective2D u w x, v x⟫_ℝ) D μ) :
    convectiveForm2D D μ u u v + convectiveForm2D D μ (w - u) u v +
        convectiveForm2D D μ u (w - u) v =
      convectiveForm2D D μ w u v + convectiveForm2D D μ u w v -
        convectiveForm2D D μ u u v := by
  rw [convectiveForm2D_sub_left h_wu h_uu, convectiveForm2D_sub_right hD hw hu h_uw h_uu]
  ring

/-- Every incompressible velocity field on a measurable domain `D` is weakly divergence-free:
`divPressureForm2D D μ q u = 0` for all pressure test functions `q`. -/
theorem divPressureForm2D_eq_zero_of_isIncompressible2D (hD : MeasurableSet D)
    {u : Vec2 → Vec2} (hinc : IsIncompressible2D u D) (q : Vec2 → ℝ) :
    divPressureForm2D D μ q u = 0 := by
  rw [divPressureForm2D, setIntegral_congr_fun hD fun x hx ↦ by rw [(hinc x hx).2, mul_zero]]
  simp

end WeakVariationalForms

end PaperLib.FiniteElement.TaylorHood

end

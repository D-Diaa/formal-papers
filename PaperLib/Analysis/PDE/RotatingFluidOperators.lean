module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector
public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Rotating-Fluid Operators, Horizontal Differential Calculus, and Helmholtz Projectors

Foundational algebraic, differential, and spectral operators for two- and three-dimensional
rotating incompressible fluids on Euclidean spaces, building on
`PaperLib.Analysis.PrimitiveEquations.SlabGeometry`,
`PaperLib.Analysis.PDE.IncompressibleFluid`, and
`PaperLib.Analysis.PDE.SteadyNavierStokes.LerayProjector`:

1. **Planar quarter-turn rotation and 3D Coriolis operator**: `RotatingFluid.perp2D`,
   `RotatingFluid.perp2DL`, `RotatingFluid.coriolis3D`, and `RotatingFluid.coriolis3DCLM`.
2. **2D differential operators and identities**: `RotatingFluid.perpGrad2D`,
   `RotatingFluid.scalarCurl2D`, solenoidality of $\nabla^\perp \varphi$,
   $\mathrm{curl}_{2\mathrm{D}}(u^\perp) = \mathrm{div}\,u$, curl-freeness of gradients, and
   $\mathrm{curl}_{2\mathrm{D}}(\nabla^\perp \varphi) = \Delta \varphi$.
3. **Horizontal 3D operators and Taylor–Proudman identity**: `RotatingFluid.horizGrad`,
   `RotatingFluid.horizPerpGrad`, `RotatingFluid.horizDiv`, `RotatingFluid.horizCurl`, and
   `RotatingFluid.horizLaplacian`, slice bridges to `slabJoin`, and horizontal solenoidality.
4. **Weak Neumann Helmholtz decomposition**: `RotatingFluid.HasWeakGradientOn`,
   `RotatingFluid.IsWeakNeumannHelmholtzDecomp`, `RotatingFluid.InTestGradientClosureOn`, test
   gradient orthogonality, `IsWeakDivergenceFreeOn` compatibility, $L^2(\Omega)$ Pythagorean
   identity, contraction, and uniqueness.
5. **2D Fourier Helmholtz projector**: `RotatingFluid.helmholtz2DL2` and
   `RotatingFluid.helmholtz2DLp` bridging `TauCeti.PDE.lerayProjL2 2` to the symbol of
   $-\nabla_h^\perp (-\Delta_h)^{-1} \mathrm{curl}_h$.
6. **Non-vacuity witnesses**: Gaussian radial stream function and nonzero 3D Coriolis vector.

## Main declarations

* `RotatingFluid.perp2D`, `RotatingFluid.perp2DL`, `RotatingFluid.coriolis3D`,
  `RotatingFluid.coriolis3DCLM`.
* `RotatingFluid.perpGrad2D`, `RotatingFluid.scalarCurl2D`,
  `RotatingFluid.pointwiseDiv_perpGrad2D_eq_zero`,
  `RotatingFluid.isClassicalDivergenceFreeOn_perpGrad2D`,
  `RotatingFluid.isWeakDivergenceFreeOn_perpGrad2D`, `RotatingFluid.scalarCurl2D_perp2D`,
  `RotatingFluid.scalarCurl2D_gradient_eq_zero`, `RotatingFluid.scalarCurl2D_perpGrad2D`,
  `RotatingFluid.inner_perpGrad2D_gradient`.
* `RotatingFluid.horizGrad`, `RotatingFluid.horizPerpGrad`, `RotatingFluid.horizDiv`,
  `RotatingFluid.horizCurl`, `RotatingFluid.horizLaplacian`,
  `RotatingFluid.horizDiv_horizPerpGrad_eq_zero`,
  `RotatingFluid.horizCurl_horizPerpGrad_eq_horizLaplacian`,
  `RotatingFluid.horizCurl_horizGrad_eq_zero`,
  `RotatingFluid.horizDiv_eq_zero_of_pointwiseDiv_eq_zero`.
* `RotatingFluid.HasWeakGradientOn`, `RotatingFluid.IsWeakNeumannHelmholtzDecomp`,
  `RotatingFluid.InTestGradientClosureOn`,
  `RotatingFluid.IsWeakNeumannHelmholtzDecomp.integral_inner_eq_zero`,
  `RotatingFluid.IsWeakNeumannHelmholtzDecomp.isWeakDivergenceFreeOn`,
  `RotatingFluid.IsWeakNeumannHelmholtzDecomp.setIntegral_norm_sq_eq`,
  `RotatingFluid.IsWeakNeumannHelmholtzDecomp.eLpNorm_le`,
  `RotatingFluid.IsWeakNeumannHelmholtzDecomp.ae_eq_of_inTestGradientClosureOn`.
* `RotatingFluid.helmholtz2DL2`, `RotatingFluid.helmholtz2DLp`,
  `RotatingFluid.lerayMatrixSymbol_two_eq_perp2D`, `RotatingFluid.helmholtz2DSymbol_eq_perp2D_curl`,
  `RotatingFluid.fourier_helmholtz2DL2_apply_ae`, `RotatingFluid.helmholtz2DL2_idem`,
  `RotatingFluid.helmholtz2DL2_norm_le`, `RotatingFluid.helmholtz2DL2_adjoint`.
* `RotatingFluid.exists_perpGrad2D_gaussian_witness`,
  `RotatingFluid.coriolis3D_single_zero_ne_zero`,
  `RotatingFluid.exists_isWeakNeumannHelmholtzDecomp_witness`.
-/

public section

noncomputable section

namespace RotatingFluid

open FourierTransform InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Planar quarter-turn rotation and 3D Coriolis operator -/

section PerpAndCoriolis

private lemma finTwo_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by
  ext i; fin_cases i <;> assumption

private lemma finThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Counterclockwise quarter-turn rotation $v^\perp = (-v_1, v_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def perp2D (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

/-- Definitional unfolding of `perp2D`. -/
theorem perp2D_def (v : EuclideanSpace ℝ (Fin 2)) : perp2D v = WithLp.toLp 2 ![-v 1, v 0] := (rfl)

/-- First coordinate of `perp2D v` is `-v 1`. -/
@[simp, grind =] theorem perp2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D v 0 = -v 1 := (rfl)

/-- Second coordinate of `perp2D v` is `v 0`. -/
@[simp, grind =] theorem perp2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D v 1 = v 0 := (rfl)

/-- Applying `perp2D` twice negates a vector in $\mathbb{R}^2$. -/
@[simp, grind =] theorem perp2D_perp2D (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (perp2D v) = -v := finTwo_ext (by simp) (by simp)

/-- `perp2D` maps $0$ to $0$. -/
@[simp, grind =] theorem perp2D_zero :
    perp2D (0 : EuclideanSpace ℝ (Fin 2)) = 0 := finTwo_ext (by simp) (by simp)

/-- Additivity of `perp2D`. -/
@[simp, grind =] theorem perp2D_add (u v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (u + v) = perp2D u + perp2D v := finTwo_ext (by simp; ring) (by simp)

/-- Negation commutes with `perp2D`. -/
@[simp, grind =] theorem perp2D_neg (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (-v) = -perp2D v := finTwo_ext (by simp) (by simp)

/-- Subtraction commutes with `perp2D`. -/
@[simp, grind =] theorem perp2D_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (u - v) = perp2D u - perp2D v := finTwo_ext (by simp; ring) (by simp)

/-- Scalar multiplication commutes with `perp2D`. -/
@[simp, grind =] theorem perp2D_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    perp2D (c • v) = c • perp2D v := finTwo_ext (by simp) (by simp)

/-- Orthogonal pairing $\langle v^\perp, v \rangle = 0$ in $\mathbb{R}^2$. -/
@[simp, grind =] theorem inner_perp2D_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perp2D v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp; ring

/-- Orthogonal pairing $\langle v, v^\perp \rangle = 0$ in $\mathbb{R}^2$. -/
@[simp, grind =] theorem inner_self_perp2D (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, perp2D v⟫_ℝ = 0 := by rw [real_inner_comm, inner_perp2D_self]

/-- Skew-symmetry $\langle u^\perp, v \rangle = -\langle u, v^\perp \rangle$ in $\mathbb{R}^2$. -/
theorem inner_perp2D_left (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perp2D u, v⟫_ℝ = -⟪u, perp2D v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- Norm preservation $\|v^\perp\| = \|v\|$ in $\mathbb{R}^2$. -/
@[simp, grind =] theorem norm_perp2D (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2D v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]; simp; ring

/-- Counterclockwise quarter-turn rotation `perp2D` as a linear isometry equivalence. -/
def perp2DL : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := perp2D, invFun := fun v ↦ -perp2D v, map_add' := perp2D_add,
    map_smul' := perp2D_smul, left_inv := fun v ↦ by simp,
    right_inv := fun v ↦ by simp, norm_map' := norm_perp2D }

/-- Definitional unfolding of `perp2DL`. -/
theorem perp2DL_def : (perp2DL : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = perp2D :=
  (rfl)

/-- Evaluation of `perp2DL`. -/
@[simp, grind =] theorem perp2DL_apply (v : EuclideanSpace ℝ (Fin 2)) :
    perp2DL v = perp2D v := (rfl)

/-- Evaluation of `perp2DL.symm`. -/
@[simp, grind =] theorem perp2DL_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    perp2DL.symm v = -perp2D v := (rfl)

/-- First coordinate of `perp2DL.symm v` is `v 1`. -/
@[grind =] theorem perp2DL_symm_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    perp2DL.symm v 0 = v 1 := by simp

/-- Second coordinate of `perp2DL.symm v` is `-v 0`. -/
@[grind =] theorem perp2DL_symm_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    perp2DL.symm v 1 = -v 0 := (rfl)

/-- Three-dimensional Coriolis operator $e_3 \times v = (-v_1, v_0, 0)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
def coriolis3D (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-v 1, v 0, 0]

/-- Definitional unfolding of `coriolis3D`. -/
theorem coriolis3D_def (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D v = WithLp.toLp 2 ![-v 1, v 0, 0] := (rfl)

/-- First coordinate of `coriolis3D v` is `-v 1`. -/
@[simp, grind =] theorem coriolis3D_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D v 0 = -v 1 := (rfl)

/-- Second coordinate of `coriolis3D v` is `v 0`. -/
@[simp, grind =] theorem coriolis3D_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D v 1 = v 0 := (rfl)

/-- Third coordinate of `coriolis3D v` is `0`. -/
@[simp, grind =] theorem coriolis3D_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D v 2 = 0 := (rfl)

/-- Horizontal projection of `coriolis3D v` equals `perp2D (slabHoriz v)`. -/
@[simp, grind =] theorem slabHoriz_coriolis3D (v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.slabHoriz (coriolis3D v) = perp2D (TauCeti.PDE.slabHoriz v) :=
  finTwo_ext (by simp) (by simp)

/-- Vertical projection of `coriolis3D v` is $0$. -/
@[simp, grind =] theorem slabVert_coriolis3D (v : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.PDE.slabVert (coriolis3D v) = 0 := by
  rw [TauCeti.PDE.slabVert_def, coriolis3D_apply_two]

/-- Action of `coriolis3D` on `slabJoin vh vz`. -/
@[simp, grind =] theorem coriolis3D_slabJoin (vh : EuclideanSpace ℝ (Fin 2)) (vz : ℝ) :
    coriolis3D (TauCeti.PDE.slabJoin vh vz) = TauCeti.PDE.slabJoin (perp2D vh) 0 :=
  finThree_ext (by simp) (by simp) (by simp)

/-- `coriolis3D` maps $0$ to $0$. -/
@[simp, grind =] theorem coriolis3D_zero :
    coriolis3D (0 : EuclideanSpace ℝ (Fin 3)) = 0 := finThree_ext (by simp) (by simp) (by simp)

/-- Additivity of `coriolis3D`. -/
@[simp, grind =] theorem coriolis3D_add (u v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D (u + v) = coriolis3D u + coriolis3D v :=
  finThree_ext (by simp; ring) (by simp) (by simp)

/-- Negation commutes with `coriolis3D`. -/
@[simp, grind =] theorem coriolis3D_neg (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D (-v) = -coriolis3D v := finThree_ext (by simp) (by simp) (by simp)

/-- Subtraction commutes with `coriolis3D`. -/
@[simp, grind =] theorem coriolis3D_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D (u - v) = coriolis3D u - coriolis3D v :=
  finThree_ext (by simp; ring) (by simp) (by simp)

/-- Scalar multiplication commutes with `coriolis3D`. -/
@[simp, grind =] theorem coriolis3D_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D (c • v) = c • coriolis3D v := finThree_ext (by simp) (by simp) (by simp)

/-- Norm of `coriolis3D v` equals `‖slabHoriz v‖`. -/
theorem norm_coriolis3D (v : EuclideanSpace ℝ (Fin 3)) :
    ‖coriolis3D v‖ = ‖TauCeti.PDE.slabHoriz v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    Fin.sum_univ_two]; simp; ring

/-- `coriolis3D` is non-expansive: `‖coriolis3D v‖ ≤ ‖v‖`. -/
theorem norm_coriolis3D_le (v : EuclideanSpace ℝ (Fin 3)) : ‖coriolis3D v‖ ≤ ‖v‖ := by
  rw [norm_coriolis3D]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_three]; simp; linarith [sq_nonneg (v 2)]

/-- Applying `coriolis3D` twice projects negatively onto the horizontal plane. -/
@[simp, grind =] theorem coriolis3D_coriolis3D (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3D (coriolis3D v) = -TauCeti.PDE.slabJoin (TauCeti.PDE.slabHoriz v) 0 :=
  finThree_ext (by simp) (by simp) (by simp)

/-- Energy neutrality $\langle e_3 \times v, v \rangle = 0$. -/
@[simp, grind =] theorem inner_coriolis3D_self (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪coriolis3D v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

/-- Energy neutrality $\langle v, e_3 \times v \rangle = 0$. -/
@[simp, grind =] theorem inner_self_coriolis3D (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, coriolis3D v⟫_ℝ = 0 := by rw [real_inner_comm, inner_coriolis3D_self]

/-- Skew-symmetry $\langle e_3 \times u, v \rangle = -\langle u, e_3 \times v \rangle$. -/
theorem inner_coriolis3D_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪coriolis3D u, v⟫_ℝ = -⟪u, coriolis3D v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]; simp

/-- Three-dimensional Coriolis operator as a continuous linear map. -/
def coriolis3DCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := coriolis3D, map_add' := coriolis3D_add, map_smul' := coriolis3D_smul }
    1 fun v ↦ by simpa using norm_coriolis3D_le v

/-- Definitional unfolding of `coriolis3DCLM`. -/
theorem coriolis3DCLM_def :
    (coriolis3DCLM : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = coriolis3D := (rfl)

/-- Evaluation formula for `coriolis3DCLM`. -/
@[simp, grind =] theorem coriolis3DCLM_apply (v : EuclideanSpace ℝ (Fin 3)) :
    coriolis3DCLM v = coriolis3D v := (rfl)

end PerpAndCoriolis

/-! ### 2. 2D differential operators and identities -/

section Diff2D

private def perp2DCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  perp2DL.toContinuousLinearEquiv.toContinuousLinearMap

private def toDualSymmCLM :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Perpendicular gradient $\nabla^\perp \varphi(x) = (\nabla \varphi(x))^\perp$ on $\mathbb{R}^2$.
-/
def perpGrad2D (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  perp2D (gradient φ x)

/-- Definitional unfolding of `perpGrad2D`. -/
theorem perpGrad2D_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D φ x = perp2D (gradient φ x) := (rfl)

/-- First coordinate of `perpGrad2D φ x` is `-gradient φ x 1`. -/
@[simp, grind =] theorem perpGrad2D_apply_zero (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : perpGrad2D φ x 0 = -gradient φ x 1 := (rfl)

/-- Second coordinate of `perpGrad2D φ x` is `gradient φ x 0`. -/
@[simp, grind =] theorem perpGrad2D_apply_one (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : perpGrad2D φ x 1 = gradient φ x 0 := (rfl)

/-- `perpGrad2D` of the zero function vanishes everywhere. -/
@[simp, grind =] theorem perpGrad2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by simp [perpGrad2D_def, gradient]

/-- `perpGrad2D` of a constant function vanishes everywhere. -/
theorem perpGrad2D_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D (fun _ ↦ c) x = 0 := by simp [perpGrad2D_def, gradient]

/-- Two-dimensional scalar curl $\mathrm{curl}_{2\mathrm{D}}\,u(x) =
\partial_0 u_1(x) - \partial_1 u_0(x)$ on $\mathbb{R}^2$. -/
def scalarCurl2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 1 - fderiv ℝ u x (EuclideanSpace.single 1 1) 0

/-- Definitional unfolding of `scalarCurl2D`. -/
theorem scalarCurl2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ u x (EuclideanSpace.single 1 1) 0 := (rfl)

/-- Scalar curl of the zero vector field vanishes everywhere. -/
@[simp, grind =] theorem scalarCurl2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [scalarCurl2D_def]

/-- Scalar curl of a constant vector field vanishes everywhere. -/
theorem scalarCurl2D_const (c x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (fun _ ↦ c) x = 0 := by simp [scalarCurl2D_def]

/-- Additivity of `scalarCurl2D` at a point of differentiability. -/
theorem scalarCurl2D_add {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (u + v) x = scalarCurl2D u x + scalarCurl2D v x := by
  simp only [scalarCurl2D_def, fderiv_add hu hv, add_apply, PiLp.add_apply]; ring

/-- Scalar homogeneity of `scalarCurl2D`. -/
theorem scalarCurl2D_const_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (c • u) x = c * scalarCurl2D u x := by
  simp only [scalarCurl2D_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Negation commutes with `scalarCurl2D`. -/
theorem scalarCurl2D_neg (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : scalarCurl2D (-u) x = -scalarCurl2D u x := by
  simpa using scalarCurl2D_const_smul (-1 : ℝ) u x

/-- Subtraction commutes with `scalarCurl2D` at a point of differentiability. -/
theorem scalarCurl2D_sub {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (u - v) x = scalarCurl2D u x - scalarCurl2D v x := by
  rw [sub_eq_add_neg, scalarCurl2D_add hu hv.neg, scalarCurl2D_neg, sub_eq_add_neg]

private lemma pointwiseDiv_finTwo_eq (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ u x (EuclideanSpace.single 1 1) 1 := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

private lemma toDual_symm_apply_coord2 (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (i : Fin 2) :
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm L i = L (EuclideanSpace.single i 1) := by
  have h : ⟪(toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm L, EuclideanSpace.single i 1⟫_ℝ =
      L (EuclideanSpace.single i 1) := toDual_symm_apply
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private lemma gradient_finTwo_apply (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient φ x i = fderiv ℝ φ x (EuclideanSpace.single i 1) :=
  toDual_symm_apply_coord2 (fderiv ℝ φ x) i

private lemma fderiv_gradient_apply {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient φ) x v =
      (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ (fderiv ℝ φ) x v) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y ↦ toDualSymmCLM (fderiv ℝ φ y))
      (toDualSymmCLM.comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    toDualSymmCLM.hasFDerivAt.comp x hD.hasFDerivAt
  change fderiv ℝ (fun y ↦ toDualSymmCLM (fderiv ℝ φ y)) x v = toDualSymmCLM _
  rw [hd.fderiv]; rfl

private lemma fderiv_perpGrad2D_apply {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (perpGrad2D φ) x v =
      perp2D ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (fderiv ℝ (fderiv ℝ φ) x v)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun y ↦ perp2DCLM (toDualSymmCLM (fderiv ℝ φ y)))
      (perp2DCLM.comp (toDualSymmCLM.comp (fderiv ℝ (fderiv ℝ φ) x))) x :=
    perp2DCLM.hasFDerivAt.comp x (toDualSymmCLM.hasFDerivAt.comp x hD.hasFDerivAt)
  change fderiv ℝ (fun y ↦ perp2DCLM (toDualSymmCLM (fderiv ℝ φ y))) x v = perp2DCLM _
  rw [hd.fderiv]; rfl

/-- Pointwise divergence of $\nabla^\perp \varphi$ vanishes at every $C^2$ point $x$. -/
theorem pointwiseDiv_perpGrad2D_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    TauCeti.PDE.pointwiseDiv (perpGrad2D φ) x = 0 := by
  have hsymm := hφ.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ))
  rw [pointwiseDiv_finTwo_eq, fderiv_perpGrad2D_apply hφ, fderiv_perpGrad2D_apply hφ]
  simp only [perp2D_apply_zero, perp2D_apply_one, toDual_symm_apply_coord2]
  linarith

/-- For $\varphi \in C^2(\mathbb{R}^2)$, $\nabla^\perp \varphi$ is classically divergence-free on
every subset $\Omega \subseteq \mathbb{R}^2$. -/
theorem isClassicalDivergenceFreeOn_perpGrad2D {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (perpGrad2D φ) := by
  rw [TauCeti.PDE.isClassicalDivergenceFreeOn_iff]
  have hcont : ContDiff ℝ 1 (perpGrad2D φ) := by
    change ContDiff ℝ 1 (fun y ↦ perp2DCLM (gradient φ y))
    exact perp2DCLM.contDiff.comp (hφ.gradient_right (m := 1) (by norm_num))
  exact ⟨(hcont.differentiable one_ne_zero).differentiableOn,
    fun x _ ↦ pointwiseDiv_perpGrad2D_eq_zero hφ.contDiffAt⟩

/-- For $\varphi \in C^\infty(\mathbb{R}^2)$, $\nabla^\perp \varphi$ is weakly divergence-free on
every open set $\Omega \subseteq \mathbb{R}^2$ against any additive Haar measure. -/
theorem isWeakDivergenceFreeOn_perpGrad2D
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure]
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.PDE.IsWeakDivergenceFreeOn μ Ω (perpGrad2D φ) := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcd1 : ContDiff ℝ 1 (perpGrad2D φ) := by
    change ContDiff ℝ 1 (fun y ↦ perp2DCLM (gradient φ y))
    exact perp2DCLM.contDiff.comp (hφ2.gradient_right (m := 1) (by norm_num))
  exact (isClassicalDivergenceFreeOn_perpGrad2D hφ2 Ω).isWeakDivergenceFreeOn hcd1.contDiffOn

/-- Scalar curl of $u^\perp$ equals pointwise divergence:
$\mathrm{curl}_{2\mathrm{D}}(u^\perp)(x) = \mathrm{div}\,u(x)$. -/
theorem scalarCurl2D_perp2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (fun y ↦ perp2D (u y)) x = TauCeti.PDE.pointwiseDiv u x := by
  by_cases hu : DifferentiableAt ℝ u x
  · have hfd : fderiv ℝ (fun y ↦ perp2DCLM (u y)) x = perp2DCLM.comp (fderiv ℝ u x) :=
      (perp2DCLM.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
    change scalarCurl2D (fun y ↦ perp2DCLM (u y)) x = _
    rw [scalarCurl2D_def, pointwiseDiv_finTwo_eq, hfd, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change perp2D ((fderiv ℝ u x) (EuclideanSpace.single 0 1)) 1 -
        perp2D ((fderiv ℝ u x) (EuclideanSpace.single 1 1)) 0 = _
    simp only [perp2D_apply_zero, perp2D_apply_one]; ring
  · have hpu : ¬ DifferentiableAt ℝ (fun y ↦ perp2D (u y)) x := by
      intro hdiff; apply hu
      have heq : u = fun y ↦ perp2DL.symm (perp2D (u y)) := by ext y i; simp
      rw [heq]; exact perp2DL.symm.differentiableAt.comp x hdiff
    rw [scalarCurl2D_def, pointwiseDiv_finTwo_eq, fderiv_zero_of_not_differentiableAt hu,
      fderiv_zero_of_not_differentiableAt hpu]
    simp

/-- Scalar curl of a gradient vanishes at every $C^2$ point $x$. -/
theorem scalarCurl2D_gradient_eq_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    scalarCurl2D (gradient φ) x = 0 := by
  have hsymm := hφ.isSymmSndFDerivAt (by norm_num)
    (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ))
  rw [scalarCurl2D_def, fderiv_gradient_apply hφ, fderiv_gradient_apply hφ]
  simp only [toDual_symm_apply_coord2]; linarith

/-- Scalar curl of $\nabla^\perp \varphi$ equals the Laplacian $\Delta \varphi$ at every $C^2$
point $x$. -/
theorem scalarCurl2D_perpGrad2D {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hφ : ContDiffAt ℝ 2 φ x) :
    scalarCurl2D (perpGrad2D φ) x = Δ φ x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hlap : Δ φ x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hD,
      Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply]
    congr 1 <;> (rw [fderiv_clm_apply hD (differentiableAt_const _)]; simp)
  rw [scalarCurl2D_def, fderiv_perpGrad2D_apply hφ, fderiv_perpGrad2D_apply hφ, hlap]
  simp only [perp2D_apply_zero, perp2D_apply_one, toDual_symm_apply_coord2]; ring

/-- Orthogonality of $\nabla^\perp \varphi(x)$ and $\nabla \varphi(x)$. -/
@[grind =] theorem inner_perpGrad2D_gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ⟪perpGrad2D φ x, gradient φ x⟫_ℝ = 0 :=
  inner_perp2D_self (gradient φ x)

end Diff2D

/-! ### 3. Horizontal 3D differential operators and Taylor–Proudman identity -/

section Horiz3D

/-- Horizontal gradient $\nabla_h \varphi(x) = (\partial_0 \varphi(x), \partial_1 \varphi(x))$
on $\mathbb{R}^3$. -/
def horizGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![fderiv ℝ φ x (EuclideanSpace.single 0 1), fderiv ℝ φ x (EuclideanSpace.single 1 1)]

/-- Definitional unfolding of `horizGrad`. -/
theorem horizGrad_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizGrad φ x = WithLp.toLp 2
      ![fderiv ℝ φ x (EuclideanSpace.single 0 1),
        fderiv ℝ φ x (EuclideanSpace.single 1 1)] := (rfl)

/-- First coordinate of `horizGrad φ x` is $\partial_0 \varphi(x)$. -/
@[simp, grind =] theorem horizGrad_apply_zero (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : horizGrad φ x 0 = fderiv ℝ φ x (EuclideanSpace.single 0 1) :=
  (rfl)

/-- Second coordinate of `horizGrad φ x` is $\partial_1 \varphi(x)$. -/
@[simp, grind =] theorem horizGrad_apply_one (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : horizGrad φ x 1 = fderiv ℝ φ x (EuclideanSpace.single 1 1) :=
  (rfl)

/-- `horizGrad` of the zero function vanishes. -/
@[simp, grind =] theorem horizGrad_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizGrad (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := finTwo_ext (by simp) (by simp)

/-- `horizGrad` of a constant function vanishes. -/
theorem horizGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizGrad (fun _ ↦ c) x = 0 := finTwo_ext (by simp) (by simp)

/-- Horizontal perpendicular gradient $\nabla_h^\perp \varphi(x) = (\nabla_h \varphi(x))^\perp$
on $\mathbb{R}^3$. -/
def horizPerpGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) :=
  perp2D (horizGrad φ x)

/-- Definitional unfolding of `horizPerpGrad`. -/
theorem horizPerpGrad_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizPerpGrad φ x = perp2D (horizGrad φ x) := (rfl)

/-- First coordinate of `horizPerpGrad φ x` is $-\partial_1 \varphi(x)$. -/
@[simp, grind =] theorem horizPerpGrad_apply_zero (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    horizPerpGrad φ x 0 = -fderiv ℝ φ x (EuclideanSpace.single 1 1) := (rfl)

/-- Second coordinate of `horizPerpGrad φ x` is $\partial_0 \varphi(x)$. -/
@[simp, grind =] theorem horizPerpGrad_apply_one (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    horizPerpGrad φ x 1 = fderiv ℝ φ x (EuclideanSpace.single 0 1) := (rfl)

/-- `horizPerpGrad` of the zero function vanishes. -/
@[simp, grind =] theorem horizPerpGrad_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizPerpGrad (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by simp [horizPerpGrad_def]

/-- `horizPerpGrad` of a constant function vanishes. -/
theorem horizPerpGrad_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizPerpGrad (fun _ ↦ c) x = 0 := by rw [horizPerpGrad_def, horizGrad_const, perp2D_zero]

/-- Orthogonality $\langle \nabla_h^\perp \varphi(x), \nabla_h \varphi(x) \rangle = 0$. -/
@[simp, grind =] theorem inner_horizPerpGrad_horizGrad (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ⟪horizPerpGrad φ x, horizGrad φ x⟫_ℝ = 0 :=
  inner_perp2D_self (horizGrad φ x)

/-- Horizontal divergence $\mathrm{div}_h\,u(x) = \partial_0 u_0(x) + \partial_1 u_1(x)$. -/
def horizDiv (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 0 + fderiv ℝ u x (EuclideanSpace.single 1 1) 1

/-- Definitional unfolding of `horizDiv`. -/
theorem horizDiv_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    horizDiv u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ u x (EuclideanSpace.single 1 1) 1 := (rfl)

/-- `horizDiv` of the zero field vanishes. -/
@[simp, grind =] theorem horizDiv_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizDiv (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [horizDiv_def]

/-- `horizDiv` of a constant field vanishes. -/
theorem horizDiv_const (c : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    horizDiv (fun _ ↦ c) x = 0 := by simp [horizDiv_def]

/-- Horizontal scalar curl $\mathrm{curl}_h\,u(x) = \partial_0 u_1(x) - \partial_1 u_0(x)$. -/
def horizCurl (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 1 - fderiv ℝ u x (EuclideanSpace.single 1 1) 0

/-- Definitional unfolding of `horizCurl`. -/
theorem horizCurl_def (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    horizCurl u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ u x (EuclideanSpace.single 1 1) 0 := (rfl)

/-- `horizCurl` of the zero field vanishes. -/
@[simp, grind =] theorem horizCurl_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizCurl (0 : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [horizCurl_def]

/-- `horizCurl` of a constant field vanishes. -/
theorem horizCurl_const (c : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 3)) :
    horizCurl (fun _ ↦ c) x = 0 := by simp [horizCurl_def]

/-- Horizontal Laplacian $\Delta_h \varphi(x) = \partial_0^2 \varphi(x) + \partial_1^2 \varphi(x)$
on $\mathbb{R}^3$. -/
def horizLaplacian (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
    fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1)

/-- Definitional unfolding of `horizLaplacian`. -/
theorem horizLaplacian_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizLaplacian φ x =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) := (rfl)

/-- `horizLaplacian` of the zero function vanishes. -/
@[simp, grind =] theorem horizLaplacian_zero (x : EuclideanSpace ℝ (Fin 3)) :
    horizLaplacian (0 : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by simp [horizLaplacian_def]

/-- `horizLaplacian` of a constant function vanishes. -/
theorem horizLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizLaplacian (fun _ ↦ c) x = 0 := by simp [horizLaplacian_def]

private def horizEmbedCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun yh ↦ TauCeti.PDE.slabJoin yh 0
      map_add' := fun u v ↦ finThree_ext (by simp) (by simp) (by simp)
      map_smul' := fun c u ↦ finThree_ext (by simp) (by simp) (by simp) }
    1 fun yh ↦ by
      change ‖TauCeti.PDE.slabJoin yh 0‖ ≤ 1 * ‖yh‖
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [TauCeti.PDE.norm_sq_slabJoin, zero_pow two_ne_zero, add_zero]

private lemma horizEmbedCLM_single (i : Fin 2) :
    horizEmbedCLM (EuclideanSpace.single i (1 : ℝ)) =
      EuclideanSpace.single i.castSucc (1 : ℝ) := by
  fin_cases i <;>
    exact finThree_ext (by simp [horizEmbedCLM]) (by simp [horizEmbedCLM]) (by simp [horizEmbedCLM])

private lemma hasFDerivAt_slabJoin_left (xh : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    HasFDerivAt (fun yh ↦ TauCeti.PDE.slabJoin yh z) horizEmbedCLM xh := by
  have heq : (fun yh ↦ TauCeti.PDE.slabJoin yh z) =
      fun yh ↦ horizEmbedCLM yh + TauCeti.PDE.slabJoin 0 z := by
    ext yh i; fin_cases i <;> simp [horizEmbedCLM]
  rw [heq]
  simpa using (horizEmbedCLM.hasFDerivAt (x := xh)).add_const (TauCeti.PDE.slabJoin 0 z)

private lemma contDiffAt_slabJoin_left (xh : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    ContDiffAt ℝ 2 (fun yh ↦ TauCeti.PDE.slabJoin yh z) xh := by
  have heq : (fun yh ↦ TauCeti.PDE.slabJoin yh z) =
      fun yh ↦ horizEmbedCLM yh + TauCeti.PDE.slabJoin 0 z := by
    ext yh i; fin_cases i <;> simp [horizEmbedCLM]
  rw [heq]
  exact (horizEmbedCLM.contDiff.add contDiff_const).contDiffAt

private lemma fderiv_comp_slabJoin_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin 3) → F} {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hf : DifferentiableAt ℝ f (TauCeti.PDE.slabJoin xh z)) (i : Fin 2) :
    fderiv ℝ (fun yh ↦ f (TauCeti.PDE.slabJoin yh z)) xh (EuclideanSpace.single i 1) =
      fderiv ℝ f (TauCeti.PDE.slabJoin xh z) (EuclideanSpace.single i.castSucc 1) := by
  have hc : HasFDerivAt (fun yh ↦ f (TauCeti.PDE.slabJoin yh z))
      ((fderiv ℝ f (TauCeti.PDE.slabJoin xh z)).comp horizEmbedCLM) xh :=
    hf.hasFDerivAt.comp xh (hasFDerivAt_slabJoin_left xh z)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, horizEmbedCLM_single]

/-- `horizGrad` on `slabJoin xh z` equals the 2D `gradient` of the horizontal slice. -/
theorem horizGrad_slabJoin {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hφ : DifferentiableAt ℝ φ (TauCeti.PDE.slabJoin xh z)) :
    horizGrad φ (TauCeti.PDE.slabJoin xh z) =
      gradient (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) xh :=
  finTwo_ext
    (by simp [gradient_finTwo_apply, fderiv_comp_slabJoin_left hφ 0])
    (by simp [gradient_finTwo_apply, fderiv_comp_slabJoin_left hφ 1])

/-- `horizPerpGrad` on `slabJoin xh z` equals `perpGrad2D` of the horizontal slice. -/
theorem horizPerpGrad_slabJoin {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hφ : DifferentiableAt ℝ φ (TauCeti.PDE.slabJoin xh z)) :
    horizPerpGrad φ (TauCeti.PDE.slabJoin xh z) =
      perpGrad2D (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) xh := by
  rw [horizPerpGrad_def, perpGrad2D_def, horizGrad_slabJoin hφ]

/-- `horizDiv` on `slabJoin xh z` equals `TauCeti.PDE.pointwiseDiv` of the horizontal slice. -/
theorem horizDiv_slabJoin {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hu : DifferentiableAt ℝ u (TauCeti.PDE.slabJoin xh z)) :
    horizDiv u (TauCeti.PDE.slabJoin xh z) =
      TauCeti.PDE.pointwiseDiv (fun yh ↦ u (TauCeti.PDE.slabJoin yh z)) xh := by
  rw [horizDiv_def, pointwiseDiv_finTwo_eq, fderiv_comp_slabJoin_left hu 0,
    fderiv_comp_slabJoin_left hu 1]
  simp [Fin.castSucc_zero, Fin.castSucc_one]

/-- `horizCurl` on `slabJoin xh z` equals `scalarCurl2D` of the horizontal slice. -/
theorem horizCurl_slabJoin {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hu : DifferentiableAt ℝ u (TauCeti.PDE.slabJoin xh z)) :
    horizCurl u (TauCeti.PDE.slabJoin xh z) =
      scalarCurl2D (fun yh ↦ u (TauCeti.PDE.slabJoin yh z)) xh := by
  rw [horizCurl_def, scalarCurl2D_def, fderiv_comp_slabJoin_left hu 0,
    fderiv_comp_slabJoin_left hu 1]
  simp [Fin.castSucc_zero, Fin.castSucc_one]

private lemma differentiableAt_fderiv_coord3 {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) x :=
  ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma eventually_differentiableAt_slabJoin {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (TauCeti.PDE.slabJoin xh z)) :
    ∀ᶠ yh in 𝓝 xh, DifferentiableAt ℝ φ (TauCeti.PDE.slabJoin yh z) :=
  (hasFDerivAt_slabJoin_left xh z).continuousAt.eventually
    ((hφ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num))

private lemma differentiableAt_horizGrad {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (horizGrad φ) x := by
  have hfun : horizGrad φ = fun y ↦
      (fderiv ℝ φ y (EuclideanSpace.single 0 1)) • EuclideanSpace.single (0 : Fin 2) 1 +
        (fderiv ℝ φ y (EuclideanSpace.single 1 1)) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext y i; fin_cases i <;> simp
  rw [hfun]
  exact ((differentiableAt_fderiv_coord3 hφ 0).smul_const _).add
    ((differentiableAt_fderiv_coord3 hφ 1).smul_const _)

private lemma differentiableAt_horizPerpGrad {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (horizPerpGrad φ) x := by
  change DifferentiableAt ℝ (fun y ↦ perp2DL (horizGrad φ y)) x
  exact perp2DL.differentiableAt.comp x (differentiableAt_horizGrad hφ)

/-- `horizLaplacian` on `slabJoin xh z` equals the 2D Laplacian of the horizontal slice. -/
theorem horizLaplacian_slabJoin {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {xh : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (TauCeti.PDE.slabJoin xh z)) :
    horizLaplacian φ (TauCeti.PDE.slabJoin xh z) =
      Δ (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) xh := by
  have hslice : ContDiffAt ℝ 2 (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) xh :=
    hφ.comp xh (contDiffAt_slabJoin_left xh z)
  have hD : DifferentiableAt ℝ (fderiv ℝ (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z))) xh :=
    (hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hterm (i : Fin 2) :
      fderiv ℝ (fun yh ↦ fderiv ℝ (fun wh ↦ φ (TauCeti.PDE.slabJoin wh z)) yh
          (EuclideanSpace.single i 1)) xh (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i.castSucc 1))
          (TauCeti.PDE.slabJoin xh z) (EuclideanSpace.single i.castSucc 1) := by
    have hcongr : (fun yh ↦ fderiv ℝ (fun wh ↦ φ (TauCeti.PDE.slabJoin wh z)) yh
        (EuclideanSpace.single i 1)) =ᶠ[𝓝 xh]
        fun yh ↦ fderiv ℝ φ (TauCeti.PDE.slabJoin yh z) (EuclideanSpace.single i.castSucc 1) :=
      (eventually_differentiableAt_slabJoin hφ).mono fun yh hyh ↦ fderiv_comp_slabJoin_left hyh i
    rw [hcongr.fderiv_eq]
    exact fderiv_comp_slabJoin_left (differentiableAt_fderiv_coord3 hφ i.castSucc) i
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hD,
    Fin.sum_univ_two, horizLaplacian_def]
  simp only [EuclideanSpace.basisFun_apply]
  rw [hterm 0, hterm 1]
  simp [Fin.castSucc_zero, Fin.castSucc_one]

/-- Horizontal divergence of $\nabla_h^\perp \varphi$ vanishes at every $C^2$ point $x$. -/
theorem horizDiv_horizPerpGrad_eq_zero {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) :
    horizDiv (horizPerpGrad φ) x = 0 := by
  set xh := TauCeti.PDE.slabHoriz x; set z := TauCeti.PDE.slabVert x
  have hφ' : ContDiffAt ℝ 2 φ (TauCeti.PDE.slabJoin xh z) := by simpa [xh, z] using hφ
  have hcongr : (fun yh ↦ horizPerpGrad φ (TauCeti.PDE.slabJoin yh z)) =ᶠ[𝓝 xh]
      perpGrad2D (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) :=
    (eventually_differentiableAt_slabJoin hφ').mono fun _ hy ↦ horizPerpGrad_slabJoin hy
  rw [← TauCeti.PDE.slabJoin_slabHoriz_slabVert x]
  change horizDiv (horizPerpGrad φ) (TauCeti.PDE.slabJoin xh z) = 0
  rw [horizDiv_slabJoin (differentiableAt_horizPerpGrad hφ'), TauCeti.PDE.pointwiseDiv_apply,
    hcongr.fderiv_eq, ← TauCeti.PDE.pointwiseDiv_apply]
  exact pointwiseDiv_perpGrad2D_eq_zero (hφ'.comp xh (contDiffAt_slabJoin_left xh z))

/-- Horizontal scalar curl of $\nabla_h^\perp \varphi$ equals the horizontal Laplacian
$\Delta_h \varphi$ at every $C^2$ point $x$. -/
theorem horizCurl_horizPerpGrad_eq_horizLaplacian {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) :
    horizCurl (horizPerpGrad φ) x = horizLaplacian φ x := by
  set xh := TauCeti.PDE.slabHoriz x; set z := TauCeti.PDE.slabVert x
  have hφ' : ContDiffAt ℝ 2 φ (TauCeti.PDE.slabJoin xh z) := by simpa [xh, z] using hφ
  have hcongr : (fun yh ↦ horizPerpGrad φ (TauCeti.PDE.slabJoin yh z)) =ᶠ[𝓝 xh]
      perpGrad2D (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) :=
    (eventually_differentiableAt_slabJoin hφ').mono fun _ hy ↦ horizPerpGrad_slabJoin hy
  have hslice_cd : ContDiffAt ℝ 2 (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) xh :=
    hφ'.comp xh (contDiffAt_slabJoin_left xh z)
  rw [← TauCeti.PDE.slabJoin_slabHoriz_slabVert x]
  change horizCurl (horizPerpGrad φ) (TauCeti.PDE.slabJoin xh z) =
    horizLaplacian φ (TauCeti.PDE.slabJoin xh z)
  rw [horizCurl_slabJoin (differentiableAt_horizPerpGrad hφ'), scalarCurl2D_def, hcongr.fderiv_eq,
    ← scalarCurl2D_def, scalarCurl2D_perpGrad2D hslice_cd, horizLaplacian_slabJoin hφ']

/-- Horizontal scalar curl of $\nabla_h \varphi$ vanishes at every $C^2$ point $x$. -/
theorem horizCurl_horizGrad_eq_zero {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : ContDiffAt ℝ 2 φ x) :
    horizCurl (horizGrad φ) x = 0 := by
  set xh := TauCeti.PDE.slabHoriz x; set z := TauCeti.PDE.slabVert x
  have hφ' : ContDiffAt ℝ 2 φ (TauCeti.PDE.slabJoin xh z) := by simpa [xh, z] using hφ
  have hcongr : (fun yh ↦ horizGrad φ (TauCeti.PDE.slabJoin yh z)) =ᶠ[𝓝 xh]
      gradient (fun yh ↦ φ (TauCeti.PDE.slabJoin yh z)) :=
    (eventually_differentiableAt_slabJoin hφ').mono fun _ hy ↦ horizGrad_slabJoin hy
  rw [← TauCeti.PDE.slabJoin_slabHoriz_slabVert x]
  change horizCurl (horizGrad φ) (TauCeti.PDE.slabJoin xh z) = 0
  rw [horizCurl_slabJoin (differentiableAt_horizGrad hφ'), scalarCurl2D_def, hcongr.fderiv_eq,
    ← scalarCurl2D_def]
  exact scalarCurl2D_gradient_eq_zero (hφ'.comp xh (contDiffAt_slabJoin_left xh z))

private def slabHorizCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := TauCeti.PDE.slabHoriz
      map_add' := fun x y ↦ finTwo_ext (by simp) (by simp)
      map_smul' := fun c x ↦ finTwo_ext (by simp) (by simp) }
    1 fun x ↦ by
      change ‖TauCeti.PDE.slabHoriz x‖ ≤ 1 * ‖x‖; rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_three]; simp; linarith [sq_nonneg (x 2)]

private def slabVertCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)

/-- Decomposition of 3D pointwise divergence into horizontal divergence plus vertical derivative:
$\mathrm{div}\,v(x) = \mathrm{div}_h(\mathrm{slabHoriz} \circ v)(x) +
\partial_2(\mathrm{slabVert} \circ v)(x)$. -/
theorem pointwiseDiv_eq_horizDiv_add_fderiv_slabVert
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv v x =
      horizDiv (TauCeti.PDE.slabHoriz ∘ v) x +
        fderiv ℝ (TauCeti.PDE.slabVert ∘ v) x (EuclideanSpace.single 2 1) := by
  have h3 : TauCeti.PDE.pointwiseDiv v x =
      fderiv ℝ v x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ v x (EuclideanSpace.single 1 1) 1 +
        fderiv ℝ v x (EuclideanSpace.single 2 1) 2 := by
    rw [TauCeti.PDE.pointwiseDiv_apply,
      LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]
  have hhd : fderiv ℝ (TauCeti.PDE.slabHoriz ∘ v) x = slabHorizCLM.comp (fderiv ℝ v x) :=
    (slabHorizCLM.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  have hvd : fderiv ℝ (TauCeti.PDE.slabVert ∘ v) x = slabVertCLM.comp (fderiv ℝ v x) :=
    (slabVertCLM.hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  rw [h3, horizDiv_def, hhd, hvd]
  simp [slabHorizCLM, slabVertCLM]

/-- **Taylor–Proudman horizontal solenoidality**: if $v$ is differentiable at $x$,
$\mathrm{div}\,v(x) = 0$, and $\partial_2 v_2(x) = 0$, then
$\mathrm{div}_h(\mathrm{slabHoriz} \circ v)(x) = 0$. -/
theorem horizDiv_eq_zero_of_pointwiseDiv_eq_zero
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv : DifferentiableAt ℝ v x)
    (hdiv : TauCeti.PDE.pointwiseDiv v x = 0)
    (hvert : fderiv ℝ (TauCeti.PDE.slabVert ∘ v) x (EuclideanSpace.single 2 1) = 0) :
    horizDiv (TauCeti.PDE.slabHoriz ∘ v) x = 0 := by
  linarith [pointwiseDiv_eq_horizDiv_add_fderiv_slabVert hv]

end Horiz3D

/-! ### 4. Weak Neumann Helmholtz decomposition -/

section WeakHelmholtz

/-- Weak gradient predicate on an open set $\Omega \subseteq E$: $g : E \to E$ represents the
weak Fréchet derivative of $u : E \to \mathbb{R}$ via $x \mapsto \langle g(x), \cdot \rangle$. -/
def HasWeakGradientOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E)
    (u : E → ℝ) (g : E → E) : Prop :=
  TauCeti.HasWeakFDerivOn μ Ω u fun x ↦ innerSL ℝ (g x)

/-- Definitional unfolding of `HasWeakGradientOn`. -/
theorem hasWeakGradientOn_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (Ω : Opens E)
    (u : E → ℝ) (g : E → E) :
    HasWeakGradientOn μ Ω u g = TauCeti.HasWeakFDerivOn μ Ω u fun x ↦ innerSL ℝ (g x) := (rfl)

/-- Characterization of `HasWeakGradientOn` by `TauCeti.HasWeakFDerivOn`. -/
@[simp, grind =] theorem hasWeakGradientOn_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E} {Ω : Opens E}
    {u : E → ℝ} {g : E → E} :
    HasWeakGradientOn μ Ω u g ↔ TauCeti.HasWeakFDerivOn μ Ω u fun x ↦ innerSL ℝ (g x) := Iff.rfl

/-- Every $C^1$ scalar function on an open set $\Omega$ has its classical gradient as weak
gradient on $\Omega$. -/
theorem hasWeakGradientOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {u : E → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) : HasWeakGradientOn μ Ω u (gradient u) :=
  TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hu

/-- A weak gradient `g` is locally integrable on $\Omega$. -/
theorem HasWeakGradientOn.locallyIntegrableOn_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} {Ω : Opens E} {u : E → ℝ} {g : E → E}
    (h : HasWeakGradientOn μ Ω u g) : LocallyIntegrableOn g Ω μ :=
  TauCeti.HasWeakFDerivOn.locallyIntegrableOn_gradient h

/-- **Weak Neumann Helmholtz decomposition** $v = h + \nabla\Psi$ on an open set
$\Omega \subseteq \mathbb{R}^d$ in $L^p(\Omega)$: $h, \nabla\Psi \in L^p(\Omega)$,
$\nabla\Psi$ is the weak gradient of a scalar potential $\Psi$ on $\Omega$, and $h$ pairs to zero
against $\nabla \varphi$ for every $\varphi \in C^\infty_c(\mathbb{R}^d)$ (encoding
$\mathrm{div}\,h = 0$ in $\Omega$ and $h \cdot n = 0$ on $\partial\Omega$). -/
def IsWeakNeumannHelmholtzDecomp {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  v =ᵐ[volume.restrict Ω] h + gradPsi ∧
    MemLp h p (volume.restrict Ω) ∧
    MemLp gradPsi p (volume.restrict Ω) ∧
    (∃ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, HasWeakGradientOn volume Ω Ψ gradPsi) ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x in Ω, ⟪h x, gradient φ x⟫_ℝ = 0

/-- Definitional unfolding of `IsWeakNeumannHelmholtzDecomp`. -/
theorem isWeakNeumannHelmholtzDecomp_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsWeakNeumannHelmholtzDecomp Ω p v h gradPsi =
      (v =ᵐ[volume.restrict Ω] h + gradPsi ∧
        MemLp h p (volume.restrict Ω) ∧
        MemLp gradPsi p (volume.restrict Ω) ∧
        (∃ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, HasWeakGradientOn volume Ω Ψ gradPsi) ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x in Ω, ⟪h x, gradient φ x⟫_ℝ = 0) := (rfl)

/-- Characterization of `IsWeakNeumannHelmholtzDecomp`. -/
@[simp, grind =] theorem isWeakNeumannHelmholtzDecomp_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsWeakNeumannHelmholtzDecomp Ω p v h gradPsi ↔
      v =ᵐ[volume.restrict Ω] h + gradPsi ∧
        MemLp h p (volume.restrict Ω) ∧
        MemLp gradPsi p (volume.restrict Ω) ∧
        (∃ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, HasWeakGradientOn volume Ω Ψ gradPsi) ∧
        ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x in Ω, ⟪h x, gradient φ x⟫_ℝ = 0 := Iff.rfl

/-- Closure of smooth compactly supported gradients $\{\nabla \varphi : \varphi \in
C^\infty_c(\mathbb{R}^d)\}$ in $L^p(\Omega)$. -/
def InTestGradientClosureOn {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun x ↦ g x - gradient φ x) p (volume.restrict Ω) < ε

/-- Definitional unfolding of `InTestGradientClosureOn`. -/
theorem inTestGradientClosureOn_def {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    InTestGradientClosureOn Ω p g =
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          eLpNorm (fun x ↦ g x - gradient φ x) p (volume.restrict Ω) < ε) := (rfl)

/-- Characterization of `InTestGradientClosureOn`. -/
@[simp, grind =] theorem inTestGradientClosureOn_iff {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    InTestGradientClosureOn Ω p g ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
          eLpNorm (fun x ↦ g x - gradient φ x) p (volume.restrict Ω) < ε := Iff.rfl

/-- Every smooth compactly supported gradient lies in `InTestGradientClosureOn`. -/
theorem inTestGradientClosureOn_gradient {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    InTestGradientClosureOn Ω p (gradient φ) := by
  intro ε hε; refine ⟨φ, hφ, hφc, ?_⟩; simpa using hε

/-- The zero field lies in `InTestGradientClosureOn`. -/
theorem inTestGradientClosureOn_zero {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞) :
    InTestGradientClosureOn Ω p 0 := by
  have h0 : gradient (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by ext x i; simp [gradient]
  rw [← h0]; exact inTestGradientClosureOn_gradient Ω p contDiff_const HasCompactSupport.zero

/-- Subtraction in `InTestGradientClosureOn` for $p \ge 1$. -/
theorem InTestGradientClosureOn.sub {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg₁ : InTestGradientClosureOn Ω p g₁) (hg₂ : InTestGradientClosureOn Ω p g₂) :
    InTestGradientClosureOn Ω p (g₁ - g₂) := by
  intro ε hε
  have hstep (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
        eLpNorm (fun x ↦ (g₁ - g₂) x - gradient φ x) p (volume.restrict Ω) < δ + δ := by
    obtain ⟨φ₁, h1, hc1, hd1⟩ := hg₁ δ hδ
    obtain ⟨φ₂, h2, hc2, hd2⟩ := hg₂ δ hδ
    refine ⟨φ₁ - φ₂, h1.sub h2, hc1.sub hc2, ?_⟩
    have hsub : (fun x ↦ (g₁ - g₂) x - gradient (φ₁ - φ₂) x) =
        (fun x ↦ g₁ x - gradient φ₁ x) - (fun x ↦ g₂ x - gradient φ₂ x) := by
      ext x
      rw [Pi.sub_apply, Pi.sub_apply,
        TauCeti.gradient_sub (h1.differentiable (by simp) x) (h2.differentiable (by simp) x)]
      abel_nf
    rw [hsub]; exact (eLpNorm_sub_le hp).trans_lt (ENNReal.add_lt_add hd1 hd2)
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · obtain ⟨φ, h1, hc, hd⟩ := hstep 1 one_pos
    exact ⟨φ, h1, hc, hd.trans (by norm_num)⟩
  · obtain ⟨φ, h1, hc, hd⟩ := hstep (ε / 2) (ENNReal.div_pos hε.ne' (by norm_num))
    exact ⟨φ, h1, hc, by rwa [ENNReal.add_halves] at hd⟩

/-- Orthogonality of $h$ against every test gradient $\nabla \varphi$
($\varphi \in C^\infty_c(\mathbb{R}^d)$). -/
theorem IsWeakNeumannHelmholtzDecomp.integral_inner_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω p v h gradPsi)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x in Ω, ⟪h x, gradient φ x⟫_ℝ = 0 :=
  hd.2.2.2.2 φ hφ hφc

/-- For $p = 2$, $h$ is weakly divergence-free on $\Omega$ (`TauCeti.PDE.IsWeakDivergenceFreeOn`).
-/
theorem IsWeakNeumannHelmholtzDecomp.isWeakDivergenceFreeOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume Ω h := by
  refine ⟨fun x hx ↦ ?_, fun φ ↦ ?_⟩
  · obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    refine ⟨Metric.closedBall x r,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr), ?_⟩
    have hint := (hd.2.1.locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall x r)
    simpa [IntegrableOn, Measure.restrict_restrict_of_subset hsub] using hint
  · have hcomm : (fun x ↦ ⟪gradient (⇑φ) x, h x⟫_ℝ) = fun x ↦ ⟪h x, gradient (⇑φ) x⟫_ℝ := by
      ext x; exact real_inner_comm _ _
    rw [hcomm, ← TestFunction.setIntegral_inner_gradient_eq_integral_inner_gradient φ h
      φ.tsupport_subset]
    exact hd.integral_inner_eq_zero φ.contDiff φ.hasCompactSupport

/-- For $p = 2$, testing $v$ against $\nabla \varphi$ recovers the pairing with $\nabla \Psi$. -/
theorem IsWeakNeumannHelmholtzDecomp.integral_inner_gradPsi_eq_integral_inner_v {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x in Ω, ⟪gradPsi x, gradient φ x⟫_ℝ = ∫ x in Ω, ⟪v x, gradient φ x⟫_ℝ := by
  have hgrad_lp : MemLp (gradient φ) 2 (volume.restrict Ω) :=
    (hφc.memLp_gradient (hφ.of_le (by simp))).restrict Ω
  have hcongr : (fun x ↦ ⟪v x, gradient φ x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪h x, gradient φ x⟫_ℝ + ⟪gradPsi x, gradient φ x⟫_ℝ := by
    filter_upwards [hd.1] with x hx; rw [hx, Pi.add_apply, inner_add_left]
  rw [integral_congr_ae hcongr,
    integral_add (hd.2.1.integrable_inner hgrad_lp) (hd.2.2.1.integrable_inner hgrad_lp),
    hd.integral_inner_eq_zero hφ hφc, zero_add]

/-- In $L^2(\Omega)$, $h$ is orthogonal to every $g \in L^2(\Omega)$ in
`InTestGradientClosureOn Ω 2`. -/
theorem IsWeakNeumannHelmholtzDecomp.integral_inner_eq_zero_of_inTestGradientClosureOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    (hg_mem : MemLp g 2 (volume.restrict Ω)) (hg : InTestGradientClosureOn Ω 2 g) :
    ∫ x in Ω, ⟪h x, g x⟫_ℝ = 0 := by
  have hzero : |∫ x in Ω, ⟪h x, g x⟫_ℝ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rw [zero_add]
    let M : ℝ := ‖hd.2.1.toLp h‖ + 1
    have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
    obtain ⟨φ, hφ, hφc, hφ_dist⟩ :=
      hg (ENNReal.ofReal (δ / M)) (ENNReal.ofReal_pos.mpr (div_pos hδ hM))
    have hgrad_lp : MemLp (gradient φ) 2 (volume.restrict Ω) :=
      (hφc.memLp_gradient (hφ.of_le (by simp))).restrict Ω
    have hdiff_lp : MemLp (fun x ↦ g x - gradient φ x) 2 (volume.restrict Ω) :=
      hg_mem.sub hgrad_lp
    have hsplit : ∫ x in Ω, ⟪h x, g x⟫_ℝ = ∫ x in Ω, ⟪h x, g x - gradient φ x⟫_ℝ := by
      have heq : (fun x ↦ ⟪h x, g x⟫_ℝ) =
          (fun x ↦ ⟪h x, g x - gradient φ x⟫_ℝ + ⟪h x, gradient φ x⟫_ℝ) := by
        ext x; rw [← inner_add_right, sub_add_cancel]
      rw [heq, integral_add (hd.2.1.integrable_inner hdiff_lp)
        (hd.2.1.integrable_inner hgrad_lp), hd.integral_inner_eq_zero hφ hφc, add_zero]
    have hinner_lp : ∫ x in Ω, ⟪h x, g x - gradient φ x⟫_ℝ =
        ⟪hd.2.1.toLp h, hdiff_lp.toLp (fun x ↦ g x - gradient φ x)⟫_ℝ := by
      rw [L2.inner_toLp]
      refine integral_congr_ae ?_
      filter_upwards [hd.2.1.coeFn_toLp] with x hx; rw [hx]
    have hnorm_diff : ‖hdiff_lp.toLp (fun x ↦ g x - gradient φ x)‖ ≤ δ / M := by
      rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hδ.le hM.le) hφ_dist.le
    rw [hsplit, hinner_lp]
    calc |⟪hd.2.1.toLp h, hdiff_lp.toLp (fun x ↦ g x - gradient φ x)⟫_ℝ|
        ≤ ‖hd.2.1.toLp h‖ * ‖hdiff_lp.toLp (fun x ↦ g x - gradient φ x)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖hd.2.1.toLp h‖ * (δ / M) := mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
      _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le hM.le)
      _ = δ := mul_div_cancel₀ δ hM.ne'
  exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))

/-- **$L^2$ Pythagorean identity** under explicit $L^2(\Omega)$-orthogonality of $h$ and
$\nabla \Psi$. -/
theorem IsWeakNeumannHelmholtzDecomp.integrableOn_norm_sq_and_pythagorean_of_orthogonal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    (horth : ∫ x in Ω, ⟪h x, gradPsi x⟫_ℝ = 0) :
    IntegrableOn (fun x ↦ ‖v x‖ ^ 2) Ω volume ∧
      IntegrableOn (fun x ↦ ‖h x‖ ^ 2) Ω volume ∧
      IntegrableOn (fun x ↦ ‖gradPsi x‖ ^ 2) Ω volume ∧
      ∫ x in Ω, ‖v x‖ ^ 2 = (∫ x in Ω, ‖h x‖ ^ 2) + ∫ x in Ω, ‖gradPsi x‖ ^ 2 := by
  have hv_sq : IntegrableOn (fun x ↦ ‖v x‖ ^ 2) Ω volume :=
    ((hd.2.1.add hd.2.2.1).ae_eq hd.1.symm).integrable_norm_pow (by norm_num)
  have hh_sq : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) Ω volume :=
    hd.2.1.integrable_norm_pow (by norm_num)
  have hg_sq : IntegrableOn (fun x ↦ ‖gradPsi x‖ ^ 2) Ω volume :=
    hd.2.2.1.integrable_norm_pow (by norm_num)
  have hint_hg : IntegrableOn (fun x ↦ ⟪h x, gradPsi x⟫_ℝ) Ω volume :=
    hd.2.1.integrable_inner hd.2.2.1
  have h2 : IntegrableOn (fun x ↦ 2 * ⟪h x, gradPsi x⟫_ℝ) Ω volume := hint_hg.const_mul 2
  have h12 : IntegrableOn (fun x ↦ ‖h x‖ ^ 2 + 2 * ⟪h x, gradPsi x⟫_ℝ) Ω volume := hh_sq.add h2
  refine ⟨hv_sq, hh_sq, hg_sq, ?_⟩
  have hcongr : (fun x ↦ ‖v x‖ ^ 2) =ᵐ[volume.restrict Ω]
      fun x ↦ (‖h x‖ ^ 2 + 2 * ⟪h x, gradPsi x⟫_ℝ) + ‖gradPsi x‖ ^ 2 := by
    filter_upwards [hd.1] with x hx; rw [hx, Pi.add_apply, norm_add_sq_real]
  rw [integral_congr_ae hcongr, integral_add h12 hg_sq, integral_add hh_sq h2,
    integral_const_mul, horth, mul_zero, add_zero]

/-- **$L^2$ Pythagorean identity** when $\nabla\Psi$ lies in `InTestGradientClosureOn Ω 2`. -/
theorem IsWeakNeumannHelmholtzDecomp.setIntegral_norm_sq_eq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    (hclos : InTestGradientClosureOn Ω 2 gradPsi) :
    ∫ x in Ω, ‖v x‖ ^ 2 = (∫ x in Ω, ‖h x‖ ^ 2) + ∫ x in Ω, ‖gradPsi x‖ ^ 2 :=
  (hd.integrableOn_norm_sq_and_pythagorean_of_orthogonal
    (hd.integral_inner_eq_zero_of_inTestGradientClosureOn hd.2.2.1 hclos)).2.2.2

private lemma eLpNorm_two_le_of_integral_norm_sq_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hle : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ) :
    eLpNorm f 2 μ ≤ eLpNorm g 2 μ := by
  have hsq (u : α → E) (hu : MemLp u 2 μ) : ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_toLp]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx; rw [hx, real_inner_self_eq_norm_sq]
  have hnorm_le : ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hsq f hf, hsq g hg]; exact hle)
  rw [show eLpNorm f 2 μ = ENNReal.ofReal ‖hf.toLp f‖ by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top],
    show eLpNorm g 2 μ = ENNReal.ofReal ‖hg.toLp g‖ by
      rw [Lp.norm_toLp, ENNReal.ofReal_toReal hg.eLpNorm_ne_top]]
  exact ENNReal.ofReal_le_ofReal hnorm_le

/-- **$L^2$ Helmholtz contraction** under explicit orthogonality of $h$ and $\nabla\Psi$. -/
theorem IsWeakNeumannHelmholtzDecomp.eLpNorm_le_of_orthogonal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    (horth : ∫ x in Ω, ⟪h x, gradPsi x⟫_ℝ = 0) :
    eLpNorm h 2 (volume.restrict Ω) ≤ eLpNorm v 2 (volume.restrict Ω) := by
  have hv_mem : MemLp v 2 (volume.restrict Ω) := (hd.2.1.add hd.2.2.1).ae_eq hd.1.symm
  have hpyth := (hd.integrableOn_norm_sq_and_pythagorean_of_orthogonal horth).2.2.2
  exact eLpNorm_two_le_of_integral_norm_sq_le hd.2.1 hv_mem
    (hpyth.symm ▸ le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **$L^2$ Helmholtz contraction** $\lVert h \rVert_{L^2(\Omega)} \le
\lVert v \rVert_{L^2(\Omega)}$ when $\nabla\Psi$ lies in `InTestGradientClosureOn Ω 2`. -/
theorem IsWeakNeumannHelmholtzDecomp.eLpNorm_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h gradPsi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd : IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi)
    (hclos : InTestGradientClosureOn Ω 2 gradPsi) :
    eLpNorm h 2 (volume.restrict Ω) ≤ eLpNorm v 2 (volume.restrict Ω) :=
  hd.eLpNorm_le_of_orthogonal
    (hd.integral_inner_eq_zero_of_inTestGradientClosureOn hd.2.2.1 hclos)

/-- **$L^2$ uniqueness** of the weak Neumann Helmholtz decomposition under orthogonality of the
difference `(h₁ - h₂, gradPsi₁ - gradPsi₂)`. -/
theorem IsWeakNeumannHelmholtzDecomp.ae_eq_of_orthogonal {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h₁ gradPsi₁ h₂ gradPsi₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd₁ : IsWeakNeumannHelmholtzDecomp Ω 2 v h₁ gradPsi₁)
    (hd₂ : IsWeakNeumannHelmholtzDecomp Ω 2 v h₂ gradPsi₂)
    (horth : ∫ x in Ω, ⟪h₁ x - h₂ x, gradPsi₁ x - gradPsi₂ x⟫_ℝ = 0) :
    h₁ =ᵐ[volume.restrict Ω] h₂ ∧ gradPsi₁ =ᵐ[volume.restrict Ω] gradPsi₂ := by
  have hdiff_eq : (h₁ - h₂) =ᵐ[volume.restrict Ω] -(gradPsi₁ - gradPsi₂) := by
    filter_upwards [hd₁.1, hd₂.1] with x hx₁ hx₂
    have heq : (h₁ x - h₂ x) + (gradPsi₁ x - gradPsi₂ x) = 0 := by
      have : h₁ x + gradPsi₁ x = h₂ x + gradPsi₂ x := hx₁.symm.trans hx₂
      calc (h₁ x - h₂ x) + (gradPsi₁ x - gradPsi₂ x)
          = (h₁ x + gradPsi₁ x) - (h₂ x + gradPsi₂ x) := by abel
        _ = 0 := sub_eq_zero.mpr this
    exact eq_neg_of_add_eq_zero_left heq
  have hsq_zero : ∫ x in Ω, ‖(h₁ - h₂) x‖ ^ 2 = 0 := by
    have hcongr : (fun x ↦ ‖(h₁ - h₂) x‖ ^ 2) =ᵐ[volume.restrict Ω]
        fun x ↦ -⟪h₁ x - h₂ x, gradPsi₁ x - gradPsi₂ x⟫_ℝ := by
      filter_upwards [hdiff_eq] with x hx
      rw [← real_inner_self_eq_norm_sq]; nth_rw 2 [hx]
      simp only [Pi.neg_apply, Pi.sub_apply, inner_neg_right]
    rw [integral_congr_ae hcongr, integral_neg, horth, neg_zero]
  have hzero_ae : h₁ - h₂ =ᵐ[volume.restrict Ω] 0 := by
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hd₁.2.1.sub hd₂.2.1).integrable_norm_pow (by norm_num))).mp hsq_zero
    exact hae.mono fun x hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  refine ⟨hzero_ae.mono fun x hx ↦ sub_eq_zero.mp hx, ?_⟩
  filter_upwards [hdiff_eq, hzero_ae] with x hx1 hx2
  have hx' : (h₁ - h₂) x = 0 := hx2
  rw [hx'] at hx1; exact sub_eq_zero.mp (neg_eq_zero.mp hx1.symm)

/-- **$L^2$ uniqueness** of the weak Neumann Helmholtz decomposition when `gradPsi₁ - gradPsi₂`
lies in `InTestGradientClosureOn Ω 2`. -/
theorem IsWeakNeumannHelmholtzDecomp.ae_eq_of_inTestGradientClosureOn {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {v h₁ gradPsi₁ h₂ gradPsi₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hd₁ : IsWeakNeumannHelmholtzDecomp Ω 2 v h₁ gradPsi₁)
    (hd₂ : IsWeakNeumannHelmholtzDecomp Ω 2 v h₂ gradPsi₂)
    (hclos : InTestGradientClosureOn Ω 2 (gradPsi₁ - gradPsi₂)) :
    h₁ =ᵐ[volume.restrict Ω] h₂ ∧ gradPsi₁ =ᵐ[volume.restrict Ω] gradPsi₂ := by
  have hg_mem : MemLp (gradPsi₁ - gradPsi₂) 2 (volume.restrict Ω) := hd₁.2.2.1.sub hd₂.2.2.1
  have horth1 := hd₁.integral_inner_eq_zero_of_inTestGradientClosureOn hg_mem hclos
  have horth2 := hd₂.integral_inner_eq_zero_of_inTestGradientClosureOn hg_mem hclos
  have horth : ∫ x in Ω, ⟪h₁ x - h₂ x, gradPsi₁ x - gradPsi₂ x⟫_ℝ = 0 := by
    have heq : (fun x ↦ ⟪h₁ x - h₂ x, gradPsi₁ x - gradPsi₂ x⟫_ℝ) =
        fun x ↦ ⟪h₁ x, (gradPsi₁ - gradPsi₂) x⟫_ℝ - ⟪h₂ x, (gradPsi₁ - gradPsi₂) x⟫_ℝ := by
      ext x; rw [Pi.sub_apply, inner_sub_left]
    rw [heq, integral_sub (hd₁.2.1.integrable_inner hg_mem) (hd₂.2.1.integrable_inner hg_mem),
      horth1, horth2, sub_zero]
  exact hd₁.ae_eq_of_orthogonal hd₂ horth

end WeakHelmholtz

/-! ### 5. 2D Fourier Helmholtz projector and `-∇_h^⊥ (-Δ_h)⁻¹ curl_h` symbol bridge -/

section Helmholtz2D

/-- Whole-space 2D $L^2$ Helmholtz–Leray projector $\mathbb{H}_h$ on
$L^2(\mathbb{R}^2; \mathbb{C}^2)$, defined as `TauCeti.PDE.lerayProjL2 2`. -/
def helmholtz2DL2 :
    Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2)) →L[ℂ]
      Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2)) :=
  TauCeti.PDE.lerayProjL2 2

/-- Definitional unfolding of `helmholtz2DL2`. -/
theorem helmholtz2DL2_def : helmholtz2DL2 = TauCeti.PDE.lerayProjL2 2 := (rfl)

/-- Evaluation formula for `helmholtz2DL2`. -/
@[simp, grind =] theorem helmholtz2DL2_apply
    (u : Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2))) :
    helmholtz2DL2 u = TauCeti.PDE.lerayProjL2 2 u := (rfl)

/-- Whole-space 2D $L^p$ ($1 < p < \infty$) Helmholtz–Leray projector $\mathbb{H}_h$ on
$L^p(\mathbb{R}^2; \mathbb{C}^2)$, defined as `TauCeti.PDE.lerayProjLp 2 p hp1 hp`. -/
def helmholtz2DLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    Lp (TauCeti.PDE.CVec 2) p (volume : Measure (TauCeti.PDE.Euc 2)) →L[ℂ]
      Lp (TauCeti.PDE.CVec 2) p (volume : Measure (TauCeti.PDE.Euc 2)) :=
  TauCeti.PDE.lerayProjLp 2 p hp1 hp

/-- Definitional unfolding of `helmholtz2DLp`. -/
theorem helmholtz2DLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    helmholtz2DLp p hp1 hp = TauCeti.PDE.lerayProjLp 2 p hp1 hp := (rfl)

/-- Evaluation formula for `helmholtz2DLp`. -/
@[simp, grind =] theorem helmholtz2DLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ⊤) (u : Lp (TauCeti.PDE.CVec 2) p (volume : Measure (TauCeti.PDE.Euc 2))) :
    helmholtz2DLp p hp1 hp u = TauCeti.PDE.lerayProjLp 2 p hp1 hp u := (rfl)

/-- Symmetric outer-product formula for the 2D Leray matrix symbol at $\xi \ne 0$:
$M_{jk}(\xi) = (\xi^\perp)_j (\xi^\perp)_k / \|\xi\|^2$, matching
$-\nabla_h^\perp (-\Delta_h)^{-1} \mathrm{curl}_h$ where the minus sign cancels
$i \cdot (-i) = 1$. -/
theorem lerayMatrixSymbol_two_eq_perp2D {ξ : TauCeti.PDE.Euc 2} (hξ : ξ ≠ 0) (j k : Fin 2) :
    TauCeti.PDE.lerayMatrixSymbol 2 j k ξ =
      ((perp2D ξ j : ℂ) * (perp2D ξ k : ℂ)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hnorm_sq : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnorm_ne : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ)
  rw [TauCeti.PDE.lerayMatrixSymbol_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  rw [hnorm_sq] at hnorm_ne ⊢
  fin_cases j <;> fin_cases k <;>
    simp [perp2D_apply_zero, perp2D_apply_one] <;> field_simp <;> ring

/-- Exact Fourier symbol bridge $\mathbb{H}_h = -\nabla_h^\perp (-\Delta_h)^{-1} \mathrm{curl}_h$
at $\xi \in \mathbb{R}^2 \setminus \{0\}$ and $w \in \mathbb{C}^2$. -/
theorem helmholtz2DSymbol_eq_perp2D_curl {ξ : TauCeti.PDE.Euc 2} (hξ : ξ ≠ 0) (j : Fin 2)
    (w : TauCeti.PDE.CVec 2) :
    ∑ k : Fin 2, TauCeti.PDE.lerayMatrixSymbol 2 j k ξ * w k =
      ((perp2D ξ j : ℂ) * (-(ξ 1 : ℂ) * w 0 + (ξ 0 : ℂ) * w 1)) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Fin.sum_univ_two, lerayMatrixSymbol_two_eq_perp2D hξ j 0,
    lerayMatrixSymbol_two_eq_perp2D hξ j 1]
  simp only [perp2D_apply_zero, perp2D_apply_one, Complex.ofReal_neg]; ring

/-- Almost-everywhere Fourier representation of `helmholtz2DL2`:
$$\widehat{\mathbb{H}_h u}(\xi)_j =
  \frac{(\xi^\perp)_j (-\xi_1 \widehat{u}(\xi)_0 + \xi_0 \widehat{u}(\xi)_1)}{\|\xi\|^2}.$$ -/
theorem fourier_helmholtz2DL2_apply_ae
    (u : Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2))) :
    ∀ᵐ ξ ∂(volume : Measure (TauCeti.PDE.Euc 2)), ∀ j : Fin 2,
      (𝓕 (helmholtz2DL2 u) ξ) j =
        ((perp2D ξ j : ℂ) * (-(ξ 1 : ℂ) * (𝓕 u ξ) 0 + (ξ 0 : ℂ) * (𝓕 u ξ) 1)) /
          ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hae_ne : ∀ᵐ ξ ∂(volume : Measure (TauCeti.PDE.Euc 2)), ξ ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hae_ne, TauCeti.PDE.fourier_lerayProjL2_apply_ae 2 u] with ξ hξ hF j
  rw [helmholtz2DL2_apply, hF j, helmholtz2DSymbol_eq_perp2D_curl hξ j (𝓕 u ξ)]

/-- Idempotence $\mathbb{H}_h(\mathbb{H}_h u) = \mathbb{H}_h u$. -/
theorem helmholtz2DL2_idem
    (u : Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2))) :
    helmholtz2DL2 (helmholtz2DL2 u) = helmholtz2DL2 u :=
  TauCeti.PDE.lerayProjL2_idem 2 u

/-- Operator-norm contractivity $\lVert \mathbb{H}_h \rVert \le 1$ on $L^2(\mathbb{R}^2)$. -/
theorem helmholtz2DL2_norm_le : ‖helmholtz2DL2‖ ≤ 1 := TauCeti.PDE.norm_lerayProjL2_le 2

/-- Pointwise $L^2$-contractivity $\lVert \mathbb{H}_h u \rVert_2 \le \lVert u \rVert_2$. -/
theorem helmholtz2DL2_apply_norm_le
    (u : Lp (TauCeti.PDE.CVec 2) 2 (volume : Measure (TauCeti.PDE.Euc 2))) :
    ‖helmholtz2DL2 u‖ ≤ ‖u‖ := TauCeti.PDE.norm_lerayProjL2_apply_le 2 u

/-- Self-adjointness of `helmholtz2DL2`: $\mathbb{H}_h^\dagger = \mathbb{H}_h$. -/
@[simp] theorem helmholtz2DL2_adjoint : ContinuousLinearMap.adjoint helmholtz2DL2 = helmholtz2DL2 :=
  TauCeti.PDE.adjoint_lerayProjL2 2

/-- Identification of `helmholtz2DLp 2` with `helmholtz2DL2`. -/
@[simp] theorem helmholtz2DLp_two_eq_helmholtz2DL2 :
    helmholtz2DLp 2 (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top = helmholtz2DL2 :=
  TauCeti.PDE.lerayProjLp_two_eq_lerayProjL2 2

/-- $L^p$-boundedness of `helmholtz2DLp p` for $1 < p < \infty$. -/
theorem exists_norm_helmholtz2DLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : Lp (TauCeti.PDE.CVec 2) p (volume : Measure (TauCeti.PDE.Euc 2)),
        ‖helmholtz2DLp p hp1 hp u‖ ≤ C * ‖u‖ :=
  TauCeti.PDE.exists_norm_lerayProjLp_le 2 p hp1 hp

/-- Non-vacuity witness for `helmholtz2DLp`: there exists $u \ne 0$ in $L^p(\mathbb{R}^2)$ fixed
by `helmholtz2DLp p`. -/
theorem exists_helmholtz2DLp_pos (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ⊤) :
    ∃ u : Lp (TauCeti.PDE.CVec 2) p (volume : Measure (TauCeti.PDE.Euc 2)),
      u ≠ 0 ∧ helmholtz2DLp p hp1 hp u = u :=
  TauCeti.PDE.exists_lerayProjLp_pos (by decide : 2 ≤ 2) p hp1 hp

end Helmholtz2D

/-! ### 6. Non-vacuity witnesses -/

section Witnesses

/-- Gaussian radial stream function witness $\varphi(x) = \exp(-\|x\|^2)$ on $\mathbb{R}^2$:
$\nabla^\perp \varphi \ne 0$, $\mathrm{div}(\nabla^\perp \varphi) = 0$, and
$\mathrm{curl}_{2\mathrm{D}}(\nabla^\perp \varphi)(0) = \Delta \varphi(0) = -4 \ne 0$. -/
theorem exists_perpGrad2D_gaussian_witness :
    ∃ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ φ ∧ perpGrad2D φ ≠ 0 ∧
      TauCeti.PDE.pointwiseDiv (perpGrad2D φ) = 0 ∧
      scalarCurl2D (perpGrad2D φ) 0 = -4 ∧ scalarCurl2D (perpGrad2D φ) 0 ≠ 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_norm_sq ℝ).neg.exp
  have hφ2 : ContDiff ℝ 2 φ := hφ_cd.of_le (by simp)
  have hdiv : TauCeti.PDE.pointwiseDiv (perpGrad2D φ) = 0 :=
    funext fun x ↦ pointwiseDiv_perpGrad2D_eq_zero hφ2.contDiffAt
  have hcurl0 : scalarCurl2D (perpGrad2D φ) 0 = -4 := by
    rw [scalarCurl2D_perpGrad2D hφ2.contDiffAt]
    let ρ : ℝ → ℝ := fun t ↦ Real.exp (-t)
    have hρ : ContDiff ℝ 2 ρ := (contDiff_id.neg.exp).of_le le_top
    rw [show φ = fun y ↦ ρ (‖y‖ ^ 2) from rfl, hρ.laplacian_comp_norm_sq]
    have hd1 : deriv ρ 0 = -1 := by rw [((hasDerivAt_neg (0 : ℝ)).exp).deriv]; simp
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul, zero_add, finrank_euclideanSpace_fin]
    rw [hd1]; norm_num
  have hne : perpGrad2D φ ≠ 0 := by
    intro h0
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have hd : HasFDerivAt φ ((-Real.exp (-‖e0‖ ^ 2)) • (2 • innerSL ℝ e0)) e0 := by
      simpa [φ] using (hasStrictFDerivAt_norm_sq e0).hasFDerivAt.neg.exp
    have hgrad : gradient φ e0 = (-2 * Real.exp (-1)) • e0 := by
      dsimp only [gradient]; rw [hd.fderiv]
      have hnsq : ‖e0‖ ^ 2 = 1 := by simp [e0]
      rw [hnsq]; ext i; rw [toDual_symm_apply_coord2]
      fin_cases i
      · simp [e0, smul_eq_mul]; ring
      · simp [e0, smul_eq_mul, EuclideanSpace.inner_single_right]
    have hval := congrArg (fun u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
      u e0 1) h0
    simp only [perpGrad2D_apply_one, Pi.zero_apply, PiLp.zero_apply, hgrad,
      PiLp.smul_apply, e0, PiLp.single_apply, smul_eq_mul] at hval
    norm_num at hval
  exact ⟨φ, hφ_cd, hne, hdiv, hcurl0, by rw [hcurl0]; norm_num⟩

/-- Non-vacuity witness for `coriolis3D`: $e_3 \times e_0 = e_1 \ne 0$, while
$\langle e_3 \times v, v \rangle = 0$ for all $v \in \mathbb{R}^3$. -/
theorem coriolis3D_single_zero_ne_zero :
    coriolis3D (EuclideanSpace.single 0 1) = EuclideanSpace.single 1 1 ∧
      coriolis3D (EuclideanSpace.single 0 1) ≠ 0 ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), ⟪coriolis3D v, v⟫_ℝ = 0 := by
  refine ⟨finThree_ext (by simp) (by simp) (by simp), ?_, inner_coriolis3D_self⟩
  intro h0; simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) h0

/-- Non-vacuity witness for `IsWeakNeumannHelmholtzDecomp` and `InTestGradientClosureOn` on the
open ball $B(0, 4) \subset \mathbb{R}^2$, with $h = \nabla^\perp b \ne 0$,
$\nabla\Psi = \nabla b \ne 0$, and $v = h + \nabla\Psi$. -/
theorem exists_isWeakNeumannHelmholtzDecomp_witness :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (v h gradPsi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      h ≠ 0 ∧ gradPsi ≠ 0 ∧
        IsWeakNeumannHelmholtzDecomp Ω 2 v h gradPsi ∧
        InTestGradientClosureOn Ω 2 gradPsi := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨5 / 2, 3, by norm_num, by norm_num⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := b
  have hφ : ContDiff ℝ ∞ φ := b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport
  have hgrad_lp : MemLp (gradient φ) 2 (volume.restrict Ω) :=
    (hφc.memLp_gradient (hφ.of_le (by simp))).restrict Ω
  have hh_cont : Continuous (perpGrad2D φ) := perp2DL.continuous.comp
    ((hφ.of_le (by simp)).gradient_right (m := 0) le_rfl).continuous
  have hh_lp : MemLp (perpGrad2D φ) 2 (volume.restrict Ω) :=
    (hh_cont.memLp_of_hasCompactSupport (hφc.gradient.comp_left perp2D_zero)).restrict Ω
  have hgrad_ne : gradient φ ≠ 0 := by
    intro h0
    have hfd : ∀ x, fderiv ℝ φ x = 0 := fun x ↦
      (toDual ℝ _).symm.injective (by simpa [gradient] using congrFun h0 x)
    have hconst := is_const_of_fderiv_eq_zero ((hφ.of_le (by simp)).differentiable one_ne_zero)
      hfd 0 (EuclideanSpace.single 0 (2 : ℝ))
    linarith [b.one_of_mem_closedBall (show (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall 0 b.rIn by simp [b]),
      b.zero_of_le_dist (show b.rOut ≤ dist (EuclideanSpace.single 0 (2 : ℝ)) 0 by simp [b])]
  have hh_ne : perpGrad2D φ ≠ 0 := fun h0 ↦ hgrad_ne <| funext fun x ↦
    perp2DL.injective (by simpa [perpGrad2D_def] using congrFun h0 x)
  refine ⟨Ω, perpGrad2D φ + gradient φ, perpGrad2D φ, gradient φ, hh_ne, hgrad_ne,
    ⟨Filter.EventuallyEq.rfl, hh_lp, hgrad_lp,
      ⟨φ, hasWeakGradientOn_of_contDiffOn (hφ.of_le (by simp)).contDiffOn⟩,
      fun ψ hψ hψc ↦ ?_⟩, inTestGradientClosureOn_gradient Ω 2 hφ hφc⟩
  let ψ' : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ χ y * ψ y
  have hψ' : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ' := by simpa using χ.contDiff.mul hψ
  have hψ'supp : tsupport ψ' ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    tsupport_mul_subset_left.trans <| by
      rw [χ.tsupport_eq]; exact Metric.closedBall_subset_ball (by norm_num)
  have heq : ∀ x, ⟪perpGrad2D φ x, gradient ψ x⟫_ℝ = ⟪perpGrad2D φ x, gradient ψ' x⟫_ℝ :=
    fun x ↦ by
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
      · have hnhds : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) ∈ 𝓝 x :=
          Metric.isOpen_ball.mem_nhds
            (Metric.mem_ball.mpr (by rw [Metric.mem_closedBall] at hx; linarith))
        have hev : ψ' =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem hnhds fun y hy ↦ by
          simp [ψ', χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
        rw [show gradient ψ' x = gradient ψ x from congrArg (toDual ℝ _).symm hev.fderiv_eq]
      · have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (by rwa [b.tsupport_eq])
        have hh0 : perpGrad2D φ x = 0 := by simp [perpGrad2D_def, gradient, h0.fderiv_eq]
        simp [hh0]
  simp_rw [heq]
  let φt : TestFunction Ω ℝ ⊤ := ⟨ψ', hψ', hψc.mul_left, hψ'supp⟩
  have hzero :=
    (isWeakDivergenceFreeOn_perpGrad2D (μ := volume) hφ Ω).setIntegral_inner_gradient_eq_zero φt
  simpa only [real_inner_comm, show (⇑φt : EuclideanSpace ℝ (Fin 2) → ℝ) = ψ' from rfl]
    using hzero

end Witnesses

end RotatingFluid

end

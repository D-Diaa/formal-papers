module

public import PaperLib.Analysis.Calculus.VectorCalculus
public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.RotatingFluidOperators
public import PaperLib.Analysis.PrimitiveEquations.SlabGeometry
public import PaperLib.Dynamics.Hamiltonian.RestrictedThreeBody.FrameRotation
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Rotating-Frame Kinematics, Continuum Conservation Laws, and Taylor–Proudman Theorem

Foundational rotating-frame kinematics, Eulerian continuum-mechanics conservation laws,
thermodynamic entropy budgets, and the classical Taylor–Proudman theorem on
`EuclideanSpace ℝ (Fin 3)`:
1. **Rotating-frame kinematics (2D & 3D)**: rotating coordinates, absolute velocity/acceleration
   transport in inertial and rotating bases, 3D synodic bridges, latitude-dependent Coriolis, energy
   neutrality, polar reduction, centrifugal acceleration/potential, and sign counterexample.
2. **Continuum conservation laws and thermodynamic budgets**: `materialDerivScalar`,
   `materialDerivVec`, `doubleContraction`, `stokesStress`, `momentumFlux`,
   `kineticEnergyDensity`, `totalEnergyDensity`, `entropyProductionRate` (built on upstream
   `PaperLib.Analysis.PDE.partialDeriv`, `PaperLib.Analysis.PDE.gradMatrix`,
  `PaperLib.Analysis.PDE.divMatrix`, and
   `VectorCalculus3D.outerProd3D`), continuity equivalence, Boussinesq expansion, conservative
   transport, energy balances, and Gibbs entropy balance.
3. **Classical Taylor–Proudman theorem**: `IsTaylorProudmanSystem`, vanishing vertical shear,
   horizontal solenoidality, vertical independence on cylindrical slabs, and non-constant witness.

## Main declarations

* Kinematics: `GeophysicalFluid.rotFrameCoord₁`, `GeophysicalFluid.rotFrameCoord₂`,
  `GeophysicalFluid.rotFrameCoord₁_def`, `GeophysicalFluid.rotFrameCoord₂_def`,
  `GeophysicalFluid.absVelInRotFrame₁`, `GeophysicalFluid.absVelInRotFrame₂`,
  `GeophysicalFluid.absVelInRotFrame₁_def`, `GeophysicalFluid.absVelInRotFrame₂_def`,
  `GeophysicalFluid.absAccelInRotFrame₁`, `GeophysicalFluid.absAccelInRotFrame₂`,
  `GeophysicalFluid.absAccelInRotFrame₁_def`, `GeophysicalFluid.absAccelInRotFrame₂_def`,
  `GeophysicalFluid.rotFrameAccel_U_form`, `GeophysicalFluid.rotFrameAccel_u_form`,
  `GeophysicalFluid.coriolisVelocity3D`, `GeophysicalFluid.coriolisAccel3D`,
  `GeophysicalFluid.latitudeOmegaVec`, `GeophysicalFluid.latitudeCoriolis3D`,
  `GeophysicalFluid.centrifugalAccel3D`, `GeophysicalFluid.centrifugalPotential`.
* Continuum & thermodynamics: `GeophysicalFluid.materialDerivScalar`,
  `GeophysicalFluid.materialDerivVec`, `GeophysicalFluid.doubleContraction`,
  `GeophysicalFluid.stokesStress`, `GeophysicalFluid.momentumFlux`,
  `GeophysicalFluid.kineticEnergyDensity`, `GeophysicalFluid.totalEnergyDensity`,
  `GeophysicalFluid.entropyProductionRate`, `GeophysicalFluid.continuity_iff_materialDeriv`,
  `GeophysicalFluid.div_eq_neg_inv_rho_mul_materialDeriv`,
  `GeophysicalFluid.isentropic_div_eq_neg_inv_rho_c_sq_materialDeriv`,
  `GeophysicalFluid.boussinesq_continuity_expansion`,
  `GeophysicalFluid.conservative_scalar_transport`,
  `GeophysicalFluid.conservative_momentum_transport`, `GeophysicalFluid.kinetic_energy_balance`,
  `GeophysicalFluid.total_energy_balance`, `GeophysicalFluid.gibbs_entropy_balance`,
  `GeophysicalFluid.entropyProductionRate_nonneg_of_fourier`.
* Taylor–Proudman: `GeophysicalFluid.IsTaylorProudmanSystem`,
  `GeophysicalFluid.taylor_proudman_zero_vert_shear`,
  `GeophysicalFluid.taylor_proudman_vert_indep_on_slab`,
  `GeophysicalFluid.exists_taylorProudman_witness`.
-/

public section

noncomputable section

namespace GeophysicalFluid

open Filter InnerProductSpace Matrix MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

private lemma finThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

/-! ### 1. Rotating-frame kinematics (2D & 3D) -/

section RotatingKinematics

/-- First coordinate of inertial position `(X₁, X₂)` in a frame rotating at rate `Ω`. -/
@[expose] def rotFrameCoord₁ (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  X₁ t * Real.cos (Ω * t) + X₂ t * Real.sin (Ω * t)

/-- Second coordinate of inertial position `(X₁, X₂)` in a frame rotating at rate `Ω`. -/
@[expose] def rotFrameCoord₂ (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -X₁ t * Real.sin (Ω * t) + X₂ t * Real.cos (Ω * t)

/-- First component of inertial velocity `(X₁', X₂')` projected onto the rotating basis. -/
@[expose] def absVelInRotFrame₁ (Ω : ℝ) (X₁' X₂' : ℝ → ℝ) (t : ℝ) : ℝ :=
  X₁' t * Real.cos (Ω * t) + X₂' t * Real.sin (Ω * t)

/-- Second component of inertial velocity `(X₁', X₂')` projected onto the rotating basis. -/
@[expose] def absVelInRotFrame₂ (Ω : ℝ) (X₁' X₂' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -X₁' t * Real.sin (Ω * t) + X₂' t * Real.cos (Ω * t)

/-- First component of inertial acceleration `(X₁'', X₂'')` projected onto the rotating basis. -/
@[expose] def absAccelInRotFrame₁ (Ω : ℝ) (X₁'' X₂'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  X₁'' t * Real.cos (Ω * t) + X₂'' t * Real.sin (Ω * t)

/-- Second component of inertial acceleration `(X₁'', X₂'')` projected onto the rotating basis. -/
@[expose] def absAccelInRotFrame₂ (Ω : ℝ) (X₁'' X₂'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -X₁'' t * Real.sin (Ω * t) + X₂'' t * Real.cos (Ω * t)

/-- Definitional unfolding of `rotFrameCoord₁`. -/
theorem rotFrameCoord₁_def (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) :
    rotFrameCoord₁ Ω X₁ X₂ t = X₁ t * Real.cos (Ω * t) + X₂ t * Real.sin (Ω * t) := rfl

/-- Definitional unfolding of `rotFrameCoord₂`. -/
theorem rotFrameCoord₂_def (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) :
    rotFrameCoord₂ Ω X₁ X₂ t = -X₁ t * Real.sin (Ω * t) + X₂ t * Real.cos (Ω * t) := rfl

/-- Definitional unfolding of `absVelInRotFrame₁`. -/
theorem absVelInRotFrame₁_def (Ω : ℝ) (X₁' X₂' : ℝ → ℝ) (t : ℝ) :
    absVelInRotFrame₁ Ω X₁' X₂' t = X₁' t * Real.cos (Ω * t) + X₂' t * Real.sin (Ω * t) := rfl

/-- Definitional unfolding of `absVelInRotFrame₂`. -/
theorem absVelInRotFrame₂_def (Ω : ℝ) (X₁' X₂' : ℝ → ℝ) (t : ℝ) :
    absVelInRotFrame₂ Ω X₁' X₂' t = -X₁' t * Real.sin (Ω * t) + X₂' t * Real.cos (Ω * t) := rfl

/-- Definitional unfolding of `absAccelInRotFrame₁`. -/
theorem absAccelInRotFrame₁_def (Ω : ℝ) (X₁'' X₂'' : ℝ → ℝ) (t : ℝ) :
    absAccelInRotFrame₁ Ω X₁'' X₂'' t = X₁'' t * Real.cos (Ω * t) + X₂'' t * Real.sin (Ω * t) :=
  rfl

/-- Definitional unfolding of `absAccelInRotFrame₂`. -/
theorem absAccelInRotFrame₂_def (Ω : ℝ) (X₁'' X₂'' : ℝ → ℝ) (t : ℝ) :
    absAccelInRotFrame₂ Ω X₁'' X₂'' t = -X₁'' t * Real.sin (Ω * t) + X₂'' t * Real.cos (Ω * t) :=
  rfl

/-- Orthogonal inversion recovering inertial coordinates from rotating-frame coordinates. -/
theorem inertialPos_eq_of_rotFrameCoord (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) :
    X₁ t = rotFrameCoord₁ Ω X₁ X₂ t * Real.cos (Ω * t) -
        rotFrameCoord₂ Ω X₁ X₂ t * Real.sin (Ω * t) ∧
      X₂ t = rotFrameCoord₁ Ω X₁ X₂ t * Real.sin (Ω * t) +
        rotFrameCoord₂ Ω X₁ X₂ t * Real.cos (Ω * t) := by
  have htrig := Real.sin_sq_add_cos_sq (Ω * t)
  rw [rotFrameCoord₁_def, rotFrameCoord₂_def]
  exact ⟨by linear_combination -(X₁ t) * htrig, by linear_combination -(X₂ t) * htrig⟩

/-- Euclidean norm preservation between inertial and rotating planar coordinates. -/
theorem rotFrameCoord_norm_sq (Ω : ℝ) (X₁ X₂ : ℝ → ℝ) (t : ℝ) :
    rotFrameCoord₁ Ω X₁ X₂ t ^ 2 + rotFrameCoord₂ Ω X₁ X₂ t ^ 2 = X₁ t ^ 2 + X₂ t ^ 2 := by
  have htrig := Real.sin_sq_add_cos_sq (Ω * t)
  rw [rotFrameCoord₁_def, rotFrameCoord₂_def]; linear_combination (X₁ t ^ 2 + X₂ t ^ 2) * htrig

private lemma hasDerivAt_cos_mul (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (Ω * s)) (-Ω * Real.sin (Ω * t)) t :=
  (Real.hasDerivAt_cos (Ω * t) |>.comp t (by simpa using (hasDerivAt_id t).const_mul Ω)).congr_deriv
    (by ring)

private lemma hasDerivAt_sin_mul (Ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (Ω * s)) (Ω * Real.cos (Ω * t)) t :=
  (Real.hasDerivAt_sin (Ω * t) |>.comp t (by simpa using (hasDerivAt_id t).const_mul Ω)).congr_deriv
    (by ring)

/-- First-derivative identity for the first rotating coordinate: $\dot{x}_1 = U_1 + \Omega x_2$. -/
theorem hasDerivAt_rotFrameCoord₁ {Ω t : ℝ} {X₁ X₂ X₁' X₂' : ℝ → ℝ}
    (h1 : HasDerivAt X₁ (X₁' t) t) (h2 : HasDerivAt X₂ (X₂' t) t) :
    HasDerivAt (rotFrameCoord₁ Ω X₁ X₂)
      (absVelInRotFrame₁ Ω X₁' X₂' t + Ω * rotFrameCoord₂ Ω X₁ X₂ t) t := by
  refine ((h1.fun_mul (hasDerivAt_cos_mul Ω t)).fun_add
    (h2.fun_mul (hasDerivAt_sin_mul Ω t))).congr_deriv ?_
  rw [absVelInRotFrame₁_def, rotFrameCoord₂_def]; ring

/-- First-derivative identity for the second rotating coordinate: $\dot{x}_2 = U_2 - \Omega x_1$. -/
theorem hasDerivAt_rotFrameCoord₂ {Ω t : ℝ} {X₁ X₂ X₁' X₂' : ℝ → ℝ}
    (h1 : HasDerivAt X₁ (X₁' t) t) (h2 : HasDerivAt X₂ (X₂' t) t) :
    HasDerivAt (rotFrameCoord₂ Ω X₁ X₂)
      (absVelInRotFrame₂ Ω X₁' X₂' t - Ω * rotFrameCoord₁ Ω X₁ X₂ t) t := by
  refine ((h1.fun_neg.fun_mul (hasDerivAt_sin_mul Ω t)).fun_add
    (h2.fun_mul (hasDerivAt_cos_mul Ω t))).congr_deriv ?_
  rw [absVelInRotFrame₂_def, rotFrameCoord₁_def]; ring

/-- Algebraic equivalence between rotating-frame velocity `(u₁, u₂)` and inertial velocity
components `(U₁, U₂)` in the rotating basis. -/
theorem absVelInRotFrame_eq_of_rotFrameVel {Ω t : ℝ} {X₁ X₂ X₁' X₂' : ℝ → ℝ}
    (h1 : HasDerivAt X₁ (X₁' t) t) (h2 : HasDerivAt X₂ (X₂' t) t) :
    absVelInRotFrame₁ Ω X₁' X₂' t =
        deriv (rotFrameCoord₁ Ω X₁ X₂) t - Ω * rotFrameCoord₂ Ω X₁ X₂ t ∧
      absVelInRotFrame₂ Ω X₁' X₂' t =
        deriv (rotFrameCoord₂ Ω X₁ X₂) t + Ω * rotFrameCoord₁ Ω X₁ X₂ t := by
  rw [(hasDerivAt_rotFrameCoord₁ h1 h2).deriv, (hasDerivAt_rotFrameCoord₂ h1 h2).deriv]
  constructor <;> ring

/-- Derivative of the first rotating-frame component of inertial velocity:
$\dot{U}_1 = A_1 + \Omega U_2$. -/
theorem hasDerivAt_absVelInRotFrame₁ {Ω t : ℝ} {X₁' X₂' X₁'' X₂'' : ℝ → ℝ}
    (h1 : HasDerivAt X₁' (X₁'' t) t) (h2 : HasDerivAt X₂' (X₂'' t) t) :
    HasDerivAt (absVelInRotFrame₁ Ω X₁' X₂')
      (absAccelInRotFrame₁ Ω X₁'' X₂'' t + Ω * absVelInRotFrame₂ Ω X₁' X₂' t) t :=
  hasDerivAt_rotFrameCoord₁ h1 h2

/-- Derivative of the second rotating-frame component of inertial velocity:
$\dot{U}_2 = A_2 - \Omega U_1$. -/
theorem hasDerivAt_absVelInRotFrame₂ {Ω t : ℝ} {X₁' X₂' X₁'' X₂'' : ℝ → ℝ}
    (h1 : HasDerivAt X₁' (X₁'' t) t) (h2 : HasDerivAt X₂' (X₂'' t) t) :
    HasDerivAt (absVelInRotFrame₂ Ω X₁' X₂')
      (absAccelInRotFrame₂ Ω X₁'' X₂'' t - Ω * absVelInRotFrame₁ Ω X₁' X₂' t) t :=
  hasDerivAt_rotFrameCoord₂ h1 h2

/-- Second-derivative rotating-frame acceleration identity in inertial-velocity (`U`) form:
$a_1 = A_1 + 2 \Omega U_2 - \Omega^2 x_1$ and $a_2 = A_2 - 2 \Omega U_1 - \Omega^2 x_2$. -/
theorem rotFrameAccel_U_form {Ω t : ℝ} {X₁ X₂ X₁' X₂' X₁'' X₂'' : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt X₁ (X₁' s) s) (h2 : ∀ s, HasDerivAt X₂ (X₂' s) s)
    (h1' : HasDerivAt X₁' (X₁'' t) t) (h2' : HasDerivAt X₂' (X₂'' t) t) :
    HasDerivAt (deriv (rotFrameCoord₁ Ω X₁ X₂))
        (absAccelInRotFrame₁ Ω X₁'' X₂'' t + 2 * Ω * absVelInRotFrame₂ Ω X₁' X₂' t -
          Ω ^ 2 * rotFrameCoord₁ Ω X₁ X₂ t) t ∧
      HasDerivAt (deriv (rotFrameCoord₂ Ω X₁ X₂))
        (absAccelInRotFrame₂ Ω X₁'' X₂'' t - 2 * Ω * absVelInRotFrame₁ Ω X₁' X₂' t -
          Ω ^ 2 * rotFrameCoord₂ Ω X₁ X₂ t) t := by
  have hu1 : deriv (rotFrameCoord₁ Ω X₁ X₂) =
      fun s ↦ absVelInRotFrame₁ Ω X₁' X₂' s + Ω * rotFrameCoord₂ Ω X₁ X₂ s :=
    funext fun s ↦ (hasDerivAt_rotFrameCoord₁ (h1 s) (h2 s)).deriv
  have hu2 : deriv (rotFrameCoord₂ Ω X₁ X₂) =
      fun s ↦ absVelInRotFrame₂ Ω X₁' X₂' s - Ω * rotFrameCoord₁ Ω X₁ X₂ s :=
    funext fun s ↦ (hasDerivAt_rotFrameCoord₂ (h1 s) (h2 s)).deriv
  constructor
  · rw [hu1]; exact ((hasDerivAt_absVelInRotFrame₁ h1' h2').fun_add
      ((hasDerivAt_rotFrameCoord₂ (h1 t) (h2 t)).const_mul Ω)).congr_deriv (by ring)
  · rw [hu2]; exact ((hasDerivAt_absVelInRotFrame₂ h1' h2').fun_sub
      ((hasDerivAt_rotFrameCoord₁ (h1 t) (h2 t)).const_mul Ω)).congr_deriv (by ring)

/-- Second-derivative rotating-frame acceleration identity in rotating-velocity (`u`) form:
$A_1 = a_1 - 2 \Omega u_2 - \Omega^2 x_1$ and $A_2 = a_2 + 2 \Omega u_1 - \Omega^2 x_2$. -/
theorem rotFrameAccel_u_form {Ω t : ℝ} {X₁ X₂ X₁' X₂' X₁'' X₂'' : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt X₁ (X₁' s) s) (h2 : ∀ s, HasDerivAt X₂ (X₂' s) s)
    (h1' : HasDerivAt X₁' (X₁'' t) t) (h2' : HasDerivAt X₂' (X₂'' t) t) :
    absAccelInRotFrame₁ Ω X₁'' X₂'' t =
        deriv (deriv (rotFrameCoord₁ Ω X₁ X₂)) t - 2 * Ω * deriv (rotFrameCoord₂ Ω X₁ X₂) t -
          Ω ^ 2 * rotFrameCoord₁ Ω X₁ X₂ t ∧
      absAccelInRotFrame₂ Ω X₁'' X₂'' t =
        deriv (deriv (rotFrameCoord₂ Ω X₁ X₂)) t + 2 * Ω * deriv (rotFrameCoord₁ Ω X₁ X₂) t -
          Ω ^ 2 * rotFrameCoord₂ Ω X₁ X₂ t := by
  obtain ⟨ha1, ha2⟩ := rotFrameAccel_U_form (Ω := Ω) h1 h2 h1' h2'
  rw [ha1.deriv, ha2.deriv, (hasDerivAt_rotFrameCoord₁ (Ω := Ω) (h1 t) (h2 t)).deriv,
    (hasDerivAt_rotFrameCoord₂ (Ω := Ω) (h1 t) (h2 t)).deriv]
  constructor <;> ring

/-- 3D rotating-frame transport velocity on `EuclideanSpace ℝ (Fin 3)` lifted from
`PaperLib.Dynamics.coriolisVelocity`. -/
@[expose] def coriolisVelocity3D (Ω : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (PaperLib.Dynamics.coriolisVelocity Ω r v)

/-- 3D rotating-frame Coriolis–centrifugal acceleration lifted from
`PaperLib.Dynamics.coriolisAccel`. -/
@[expose] def coriolisAccel3D (Ω : ℝ) (r v a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (PaperLib.Dynamics.coriolisAccel Ω r v a)

/-- Definitional unfolding of `coriolisVelocity3D`. -/
theorem coriolisVelocity3D_def (Ω : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    coriolisVelocity3D Ω r v = WithLp.toLp 2 (PaperLib.Dynamics.coriolisVelocity Ω r v) := rfl

/-- Definitional unfolding of `coriolisAccel3D`. -/
theorem coriolisAccel3D_def (Ω : ℝ) (r v a : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel3D Ω r v a = WithLp.toLp 2 (PaperLib.Dynamics.coriolisAccel Ω r v a) := rfl

/-- Decomposition of `coriolisVelocity3D` using `RotatingFluid.coriolis3D`:
$\mathbf{v} + \Omega (\mathbf{e}_3 \times \mathbf{r})$. -/
theorem coriolisVelocity3D_eq_add_coriolis3D (Ω : ℝ) (r v : EuclideanSpace ℝ (Fin 3)) :
    coriolisVelocity3D Ω r v = v + Ω • RotatingFluid.coriolis3D r := by
  refine finThree_ext ?_ ?_ ?_ <;>
    simp [coriolisVelocity3D_def, PaperLib.Dynamics.coriolisVelocity_apply_zero,
      PaperLib.Dynamics.coriolisVelocity_apply_one, PaperLib.Dynamics.coriolisVelocity_apply_two]
  ring

/-- Bridge between 3D synodic rotation `PaperLib.Dynamics.synodicRot` and 2D rotating
coordinates. -/
theorem synodicRot_mulVec_eq_rotFrameCoord (Ω t : ℝ) (R : ℝ → EuclideanSpace ℝ (Fin 3)) :
    (PaperLib.Dynamics.synodicRot Ω 0 t *ᵥ R t) 0 =
        rotFrameCoord₁ Ω (fun s ↦ R s 0) (fun s ↦ R s 1) t ∧
      (PaperLib.Dynamics.synodicRot Ω 0 t *ᵥ R t) 1 =
        rotFrameCoord₂ Ω (fun s ↦ R s 0) (fun s ↦ R s 1) t ∧
      (PaperLib.Dynamics.synodicRot Ω 0 t *ᵥ R t) 2 = R t 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    PaperLib.Dynamics.synodicRot_apply, rotFrameCoord₁_def, rotFrameCoord₂_def] <;> ring

private lemma hasDerivAt_toLp_of_pi {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl

/-- 3D Euclidean velocity transport theorem lifted from
`PaperLib.Dynamics.hasDerivAt_inertialPos_of_synodic`. -/
theorem hasDerivAt_inertialPos_of_synodic3D (Ω t₀ : ℝ)
    {r_syn : ℝ → EuclideanSpace ℝ (Fin 3)} {v_syn : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r_syn v_syn t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ((PaperLib.Dynamics.synodicRot Ω t₀ s)ᵀ *ᵥ r_syn s))
      (WithLp.toLp 2
        ((PaperLib.Dynamics.synodicRot Ω t₀ t)ᵀ *ᵥ (coriolisVelocity3D Ω (r_syn t) v_syn)))
      t := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact hasDerivAt_toLp_of_pi
    (PaperLib.Dynamics.hasDerivAt_inertialPos_of_synodic Ω t₀ (L.hasFDerivAt.comp_hasDerivAt t hr))

/-- 3D Euclidean acceleration transport theorem lifted from
`PaperLib.Dynamics.hasDerivAt_inertialVel_of_synodic`. -/
theorem hasDerivAt_inertialVel_of_synodic3D (Ω t₀ : ℝ)
    {r_syn v_syn : ℝ → EuclideanSpace ℝ (Fin 3)} {a_syn : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hr : HasDerivAt r_syn (v_syn t) t) (hv : HasDerivAt v_syn a_syn t) :
    HasDerivAt
      (fun s ↦ WithLp.toLp 2
        ((PaperLib.Dynamics.synodicRot Ω t₀ s)ᵀ *ᵥ (coriolisVelocity3D Ω (r_syn s) (v_syn s))))
      (WithLp.toLp 2
        ((PaperLib.Dynamics.synodicRot Ω t₀ t)ᵀ *ᵥ
          (coriolisAccel3D Ω (r_syn t) (v_syn t) a_syn))) t := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  exact hasDerivAt_toLp_of_pi (PaperLib.Dynamics.hasDerivAt_inertialVel_of_synodic Ω t₀
    (L.hasFDerivAt.comp_hasDerivAt t hr) (L.hasFDerivAt.comp_hasDerivAt t hv))

/-- Earth rotation vector at latitude `φ` in local east-north-up coordinates:
`(0, Ω cos φ, Ω sin φ)`. -/
@[expose] def latitudeOmegaVec (Ω φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, Ω * Real.cos φ, Ω * Real.sin φ]

/-- Definitional unfolding of `latitudeOmegaVec`. -/
theorem latitudeOmegaVec_def (Ω φ : ℝ) :
    latitudeOmegaVec Ω φ = WithLp.toLp 2 ![0, Ω * Real.cos φ, Ω * Real.sin φ] := rfl

@[simp, grind =] theorem latitudeOmegaVec_apply_zero (Ω φ : ℝ) : latitudeOmegaVec Ω φ 0 = 0 := rfl

@[simp, grind =] theorem latitudeOmegaVec_apply_one (Ω φ : ℝ) :
    latitudeOmegaVec Ω φ 1 = Ω * Real.cos φ := rfl

@[simp, grind =] theorem latitudeOmegaVec_apply_two (Ω φ : ℝ) :
    latitudeOmegaVec Ω φ 2 = Ω * Real.sin φ := rfl

/-- Traditional vertical Coriolis parameter $f = 2 \Omega \sin \varphi$. -/
@[expose] def coriolisParamVert (Ω φ : ℝ) : ℝ := 2 * Ω * Real.sin φ

/-- Non-traditional horizontal Coriolis parameter $f_* = 2 \Omega \cos \varphi$. -/
@[expose] def coriolisParamHoriz (Ω φ : ℝ) : ℝ := 2 * Ω * Real.cos φ

/-- Definitional unfolding of `coriolisParamVert`. -/
theorem coriolisParamVert_def (Ω φ : ℝ) : coriolisParamVert Ω φ = 2 * Ω * Real.sin φ := rfl

/-- Definitional unfolding of `coriolisParamHoriz`. -/
theorem coriolisParamHoriz_def (Ω φ : ℝ) : coriolisParamHoriz Ω φ = 2 * Ω * Real.cos φ := rfl

/-- Full 3D Coriolis acceleration $2 \boldsymbol{\Omega}(\varphi) \times \mathbf{u}$ in local
east-north-up coordinates. -/
@[expose] def latitudeCoriolis3D (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![coriolisParamHoriz Ω φ * u 2 - coriolisParamVert Ω φ * u 1,
    coriolisParamVert Ω φ * u 0, -(coriolisParamHoriz Ω φ * u 0)]

/-- Definitional unfolding of `latitudeCoriolis3D`. -/
theorem latitudeCoriolis3D_def (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω φ u = WithLp.toLp 2
      ![coriolisParamHoriz Ω φ * u 2 - coriolisParamVert Ω φ * u 1,
        coriolisParamVert Ω φ * u 0, -(coriolisParamHoriz Ω φ * u 0)] := rfl

@[simp, grind =] theorem latitudeCoriolis3D_apply_zero (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω φ u 0 = coriolisParamHoriz Ω φ * u 2 - coriolisParamVert Ω φ * u 1 := rfl

@[simp, grind =] theorem latitudeCoriolis3D_apply_one (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω φ u 1 = coriolisParamVert Ω φ * u 0 := rfl

@[simp, grind =] theorem latitudeCoriolis3D_apply_two (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω φ u 2 = -(coriolisParamHoriz Ω φ * u 0) := rfl

/-- Cross-product representation `latitudeCoriolis3D Ω φ u = 2 * (latitudeOmegaVec Ω φ × u)`. -/
theorem latitudeCoriolis3D_eq_two_smul_cross (Ω φ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω φ u =
      WithLp.toLp 2 ((2 : ℝ) • ((latitudeOmegaVec Ω φ : Fin 3 → ℝ) ⨯₃ (u : Fin 3 → ℝ))) := by
  refine finThree_ext ?_ ?_ ?_ <;>
    simp [cross_apply, coriolisParamHoriz_def, coriolisParamVert_def] <;> ring

/-- Energy neutrality of the full 3D latitude-dependent Coriolis force:
$\langle 2 \boldsymbol{\Omega}(\varphi) \times \mathbf{u}, \mathbf{u} \rangle = 0$. -/
@[simp, grind =] theorem inner_latitudeCoriolis3D_self_eq_zero (Ω φ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : ⟪latitudeCoriolis3D Ω φ u, u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, latitudeCoriolis3D_apply_zero, latitudeCoriolis3D_apply_one,
    latitudeCoriolis3D_apply_two, RCLike.inner_apply, conj_trivial]; ring

/-- Polar reduction at $\varphi = \pi / 2$: `latitudeCoriolis3D` reduces to
`(2 * Ω) • RotatingFluid.coriolis3D u`. -/
theorem latitudeCoriolis3D_pole (Ω : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    latitudeCoriolis3D Ω (Real.pi / 2) u = (2 * Ω) • RotatingFluid.coriolis3D u := by
  refine finThree_ext ?_ ?_ ?_ <;>
    simp [coriolisParamHoriz_def, coriolisParamVert_def, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Centrifugal acceleration $(\Omega \mathbf{e}_3) \times ((\Omega \mathbf{e}_3) \times
\mathbf{r}) = (-\Omega^2 r_0, -\Omega^2 r_1, 0)$. -/
@[expose] def centrifugalAccel3D (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(Ω ^ 2 * r 0), -(Ω ^ 2 * r 1), 0]

/-- Definitional unfolding of `centrifugalAccel3D`. -/
theorem centrifugalAccel3D_def (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r = WithLp.toLp 2 ![-(Ω ^ 2 * r 0), -(Ω ^ 2 * r 1), 0] := rfl

@[simp, grind =] theorem centrifugalAccel3D_apply_zero (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r 0 = -(Ω ^ 2 * r 0) := rfl

@[simp, grind =] theorem centrifugalAccel3D_apply_one (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r 1 = -(Ω ^ 2 * r 1) := rfl

@[simp, grind =] theorem centrifugalAccel3D_apply_two (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r 2 = 0 := rfl

/-- Cross-product representation of `centrifugalAccel3D`. -/
theorem centrifugalAccel3D_eq_cross (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r = WithLp.toLp 2
      ((Ω • Pi.single 2 (1 : ℝ)) ⨯₃ ((Ω • Pi.single 2 (1 : ℝ)) ⨯₃ (r : Fin 3 → ℝ))) := by
  refine finThree_ext ?_ ?_ ?_ <;> simp [cross_apply] <;> ring

/-- Decomposition of `coriolisAccel3D` into relative, Coriolis, and centrifugal terms. -/
theorem coriolisAccel3D_eq (Ω : ℝ) (r v a : EuclideanSpace ℝ (Fin 3)) :
    coriolisAccel3D Ω r v a =
      a + (2 * Ω) • RotatingFluid.coriolis3D v + centrifugalAccel3D Ω r := by
  refine finThree_ext ?_ ?_ ?_ <;>
    simp [coriolisAccel3D_def, PaperLib.Dynamics.coriolisAccel_apply_zero,
      PaperLib.Dynamics.coriolisAccel_apply_one, PaperLib.Dynamics.coriolisAccel_apply_two] <;>
    ring

/-- Centrifugal potential $\Phi_{\mathrm{cent}}(r) = \frac{1}{2} \Omega^2 (r_0^2 + r_1^2)$. -/
@[expose] def centrifugalPotential (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2) * Ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2)

/-- Definitional unfolding of `centrifugalPotential`. -/
theorem centrifugalPotential_def (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalPotential Ω r = (1 / 2) * Ω ^ 2 * (r 0 ^ 2 + r 1 ^ 2) := rfl

/-- Representation of `centrifugalPotential` via the squared norm of `Ω • coriolis3D r`. -/
theorem centrifugalPotential_eq_half_norm_cross_sq (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalPotential Ω r = (1 / 2) * ‖Ω • RotatingFluid.coriolis3D r‖ ^ 2 := by
  rw [centrifugalPotential_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, PiLp.smul_apply, RotatingFluid.coriolis3D_apply_zero,
    RotatingFluid.coriolis3D_apply_one, RotatingFluid.coriolis3D_apply_two, smul_eq_mul, mul_zero]
  ring

private lemma hasGradientAt_centrifugalPotential (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (centrifugalPotential Ω) (WithLp.toLp 2 ![Ω ^ 2 * r 0, Ω ^ 2 * r 1, 0]) r := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / 2) * Ω ^ 2 * (y 0 ^ 2 + y 1 ^ 2))
      (((1 / 2) * Ω ^ 2) • (((2 • r 0 ^ (2 - 1)) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)) +
        ((2 • r 1 ^ (2 - 1)) • PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)))) r :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt.pow 2).fun_add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).hasFDerivAt.pow 2)).const_mul
      ((1 / 2) * Ω ^ 2)
  refine hsq.congr_fderiv ?_
  ext v; change ((1 / 2 * Ω ^ 2) • ((2 • r 0 ^ (2 - 1)) • PiLp.proj (𝕜 :=
    ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
      (2 • r 1 ^ (2 - 1)) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1)) v =
    ⟪WithLp.toLp 2 ![Ω ^ 2 * r 0, Ω ^ 2 * r 1, 0], v⟫_ℝ
  simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Exact potential gradient identity for centrifugal acceleration:
$\mathbf{a}_{\mathrm{cent}}(r) = -\nabla \Phi_{\mathrm{cent}}(r)$. -/
theorem centrifugalAccel3D_eq_neg_grad_potential (Ω : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    centrifugalAccel3D Ω r = -(∇ (centrifugalPotential Ω) r) := by
  rw [(hasGradientAt_centrifugalPotential Ω r).gradient]; refine finThree_ext ?_ ?_ ?_ <;> simp

/-- Counterexample to the opposite-sign centrifugal gradient identity: whenever `Ω ≠ 0` and
`(r 0 ≠ 0 ∨ r 1 ≠ 0)`, `centrifugalAccel3D Ω r ≠ ∇ (centrifugalPotential Ω) r`. -/
theorem not_centrifugalAccel3D_eq_pos_grad_potential {Ω : ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hΩ : Ω ≠ 0) (hr : r 0 ≠ 0 ∨ r 1 ≠ 0) :
    centrifugalAccel3D Ω r ≠ ∇ (centrifugalPotential Ω) r := by
  intro heq
  have hzero : centrifugalAccel3D Ω r = 0 := by
    have h2 : (2 : ℝ) • centrifugalAccel3D Ω r = 0 := by
      rw [two_smul]; nth_rw 2 [centrifugalAccel3D_eq_neg_grad_potential Ω r]; rw [← heq,
        add_neg_cancel]
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
  have h0 : -(Ω ^ 2 * r 0) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
  have h1 : -(Ω ^ 2 * r 1) = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hzero
  rcases hr with hr0 | hr1
  · exact hr0 ((mul_eq_zero.mp (neg_eq_zero.mp h0)).resolve_left (pow_ne_zero 2 hΩ))
  · exact hr1 ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero 2 hΩ))

end RotatingKinematics

/-! ### 2. Continuum conservation laws and thermodynamic budgets -/

section ContinuumBudgets

/-- Scalar material derivative $\frac{D f}{D t} = \partial_t f + \langle u, \nabla f \rangle$. -/
@[expose] def materialDerivScalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E → E) (f : ℝ → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  deriv (fun s ↦ f s x) t + ⟪u t x, ∇ (f t) x⟫_ℝ

/-- Evaluation formula for `materialDerivScalar`. -/
@[simp, grind =] theorem materialDerivScalar_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : ℝ → E → E) (f : ℝ → E → ℝ) (t : ℝ) (x : E) :
    materialDerivScalar u f t x = deriv (fun s ↦ f s x) t + ⟪u t x, ∇ (f t) x⟫_ℝ := rfl

alias materialDerivScalar_def := materialDerivScalar_apply

/-- Vector material derivative $\frac{D v}{D t} = \partial_t v + (u \cdot \nabla) v$. -/
@[expose] def materialDerivVec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : ℝ → E → E) (t : ℝ) (x : E) : E :=
  deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (u t) (v t) x

/-- Evaluation formula for `materialDerivVec`. -/
@[simp, grind =] theorem materialDerivVec_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : ℝ → E → E) (t : ℝ) (x : E) :
    materialDerivVec u v t x =
      deriv (fun s ↦ v s x) t + TauCeti.PDE.directionalConvection (u t) (v t) x := rfl

alias materialDerivVec_def := materialDerivVec_apply

/-- Continuum-mechanics double contraction
$\mathbb{A} : \mathbb{B} = \sum_{j,k} A_{jk} B_{kj} = \mathrm{tr}(\mathbb{A}\mathbb{B})$
(distinct from the Frobenius inner product $\mathrm{tr}(\mathbb{A}^\top \mathbb{B})$). -/
@[expose] def doubleContraction {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : ℝ :=
  ∑ j : ι, ∑ k : ι, A j k * B k j

/-- Evaluation formula for `doubleContraction`. -/
@[simp, grind =] theorem doubleContraction_apply {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    doubleContraction A B = ∑ j : ι, ∑ k : ι, A j k * B k j := rfl

alias doubleContraction_def := doubleContraction_apply

/-- Cauchy–Stokes stress tensor $\mathbb{T} = \mathbb{S} - p I$. -/
@[expose] def stokesStress {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (p : ℝ) :
    Matrix ι ι ℝ := S - p • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `stokesStress`. -/
theorem stokesStress_def {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) (p : ℝ) :
    stokesStress S p = S - p • (1 : Matrix ι ι ℝ) := rfl

/-- Entrywise evaluation of `stokesStress`. -/
@[simp, grind =] theorem stokesStress_apply {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ)
    (p : ℝ) (i j : ι) : stokesStress S p i j = S i j - if i = j then p else 0 := by
  simp [stokesStress_def, Matrix.one_apply]

/-- Convective momentum flux tensor $\rho (u \otimes u)$. -/
@[expose] def momentumFlux (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ρ x • VectorCalculus3D.outerProd3D (u x) (u x)

/-- Definitional unfolding of `momentumFlux`. -/
theorem momentumFlux_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    momentumFlux ρ u x = ρ x • VectorCalculus3D.outerProd3D (u x) (u x) := rfl

/-- Entrywise evaluation of `momentumFlux`. -/
@[simp, grind =] theorem momentumFlux_apply (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : momentumFlux ρ u x i j = ρ x * (u x i * u x j) := by
  simp [momentumFlux_def]

/-- Kinetic energy density $\frac{1}{2} \rho \|u\|^2$. -/
@[expose] def kineticEnergyDensity {E : Type*} [NormedAddCommGroup E]
    (ρ : E → ℝ) (u : E → E) (x : E) : ℝ := (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2

/-- Evaluation formula for `kineticEnergyDensity`. -/
@[simp, grind =] theorem kineticEnergyDensity_apply {E : Type*} [NormedAddCommGroup E]
    (ρ : E → ℝ) (u : E → E) (x : E) :
    kineticEnergyDensity ρ u x = (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2 := rfl

alias kineticEnergyDensity_def := kineticEnergyDensity_apply

/-- Total energy density $\mathcal{E} = \frac{1}{2} \rho \|u\|^2 + \rho e$. -/
@[expose] def totalEnergyDensity {E : Type*} [NormedAddCommGroup E]
    (ρ e : E → ℝ) (u : E → E) (x : E) : ℝ := (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2 + ρ x * e x

/-- Evaluation formula for `totalEnergyDensity`. -/
@[simp, grind =] theorem totalEnergyDensity_apply {E : Type*} [NormedAddCommGroup E]
    (ρ e : E → ℝ) (u : E → E) (x : E) :
    totalEnergyDensity ρ e u x = (1 / 2 : ℝ) * ρ x * ‖u x‖ ^ 2 + ρ x * e x := rfl

alias totalEnergyDensity_def := totalEnergyDensity_apply

/-- Entropy production
$\sigma = \vartheta^{-1}(\mathbb{S}:\nabla u - \vartheta^{-1}\langle q, \nabla\vartheta\rangle)$. -/
@[expose] def entropyProductionRate (ϑ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (u q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (ϑ x)⁻¹ * (doubleContraction (S x) (PaperLib.Analysis.PDE.gradMatrix u x) -
    (ϑ x)⁻¹ * ⟪q x, ∇ ϑ x⟫_ℝ)

/-- Evaluation formula for `entropyProductionRate`. -/
@[simp, grind =] theorem entropyProductionRate_apply (ϑ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (u q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    entropyProductionRate ϑ S u q x =
      (ϑ x)⁻¹ * (doubleContraction (S x) (PaperLib.Analysis.PDE.gradMatrix u x) -
        (ϑ x)⁻¹ * ⟪q x, ∇ ϑ x⟫_ℝ) := rfl

alias entropyProductionRate_def := entropyProductionRate_apply

private lemma vec_eq_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three]

private lemma differentiableAt_coord_of_vec
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hu

private lemma inner_vec_gradient (v : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, ∇ f x⟫_ℝ = ∑ i : Fin 3, v i * PaperLib.Analysis.PDE.partialDeriv i f x := by
  rw [← PaperLib.Analysis.PDE.spatialGrad_eq_gradient, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, PaperLib.Analysis.PDE.spatialGrad_apply, mul_comm]

private lemma pointwiseDiv_eq_sum_partialDeriv
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv u x =
      ∑ i : Fin 3, PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i) x := by
  rw [TauCeti.PDE.pointwiseDiv_apply, ← PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hu,
    PaperLib.Analysis.PDE.spatialDiv_apply]

private lemma pointwiseDiv_add {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ u y + v y) x =
      TauCeti.PDE.pointwiseDiv u x + TauCeti.PDE.pointwiseDiv v x := by
  rw [pointwiseDiv_eq_sum_partialDeriv (hu.fun_add hv), pointwiseDiv_eq_sum_partialDeriv hu,
    pointwiseDiv_eq_sum_partialDeriv hv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ (u y + v y) i) = fun y ↦ u y i + v y i := rfl
  rw [heq, PaperLib.Analysis.PDE.partialDeriv_add i (differentiableAt_coord_of_vec hu i)
    (differentiableAt_coord_of_vec hv i)]

private lemma pointwiseDiv_sub {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ u y - v y) x =
      TauCeti.PDE.pointwiseDiv u x - TauCeti.PDE.pointwiseDiv v x := by
  rw [pointwiseDiv_eq_sum_partialDeriv (hu.fun_sub hv), pointwiseDiv_eq_sum_partialDeriv hu,
    pointwiseDiv_eq_sum_partialDeriv hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ (u y - v y) i) = fun y ↦ u y i - v y i := rfl
  rw [heq, PaperLib.Analysis.PDE.partialDeriv_sub i (differentiableAt_coord_of_vec hu i)
    (differentiableAt_coord_of_vec hv i)]

private lemma pointwiseDiv_smul_eq {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hφ : DifferentiableAt ℝ φ x) (hu : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ φ y • u y) x =
      ⟪u x, ∇ φ x⟫_ℝ + φ x * TauCeti.PDE.pointwiseDiv u x := by
  rw [TauCeti.PDE.pointwiseDiv_apply,
    ← PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv (hφ.fun_smul hu),
    PaperLib.Analysis.PDE.spatialDiv_smul hφ hu, PaperLib.Analysis.PDE.spatialGrad_eq_gradient,
      real_inner_comm,
    TauCeti.PDE.pointwiseDiv_apply, ← PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv hu]

private lemma directionalConvection_apply_coord
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hv : DifferentiableAt ℝ v x) (i : Fin 3) :
    TauCeti.PDE.directionalConvection u v x i =
      ∑ j : Fin 3, u x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ v y i) x := by
  rw [TauCeti.PDE.directionalConvection_apply]; conv_lhs => rw [vec_eq_sum_single (u x)]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PaperLib.Analysis.PDE.partialDeriv_proj _ _ hv, PaperLib.Analysis.PDE.partialDeriv_apply]

/-- Equivalence of the Eulerian continuity equation $\partial_t \rho + \mathrm{div}(\rho u) = 0$
and its material-derivative form $\frac{D\rho}{Dt} + \rho\,\mathrm{div}\,u = 0$. -/
theorem continuity_iff_materialDeriv {ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) :
    deriv (fun s ↦ ρ s x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0 ↔
      materialDerivScalar u ρ t x + ρ t x * TauCeti.PDE.pointwiseDiv (u t) x = 0 := by
  rw [pointwiseDiv_smul_eq hρ_x hu_x, materialDerivScalar_def]
  constructor <;> intro h <;> linarith

/-- Expression $\mathrm{div}\,u = -\rho^{-1} \frac{D\rho}{Dt}$ for nonzero density $\rho$. -/
theorem div_eq_neg_inv_rho_mul_materialDeriv {ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hρ_ne : ρ t x ≠ 0)
    (hcont : deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0) :
    TauCeti.PDE.pointwiseDiv (u t) x = -((ρ t x)⁻¹ * materialDerivScalar u ρ t x) := by
  have hm := (continuity_iff_materialDeriv hρ_x hu_x).mp hcont; field_simp [hρ_ne]; linarith

/-- Isentropic divergence identity $\mathrm{div}\,u = -\frac{1}{\rho c^2}\frac{Dp}{Dt}$. -/
theorem isentropic_div_eq_neg_inv_rho_c_sq_materialDeriv
    {ρ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {t c : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hρ_ne : ρ t x ≠ 0) (hc_ne : c ≠ 0)
    (hdt : deriv (fun s ↦ p s x) t = c ^ 2 * deriv (fun s ↦ ρ s x) t)
    (hgrad : ∇ (p t) x = (c ^ 2) • ∇ (ρ t) x)
    (hcont : deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0) :
    TauCeti.PDE.pointwiseDiv (u t) x = -((ρ t x * c ^ 2)⁻¹ * materialDerivScalar u p t x) := by
  have hdiv := div_eq_neg_inv_rho_mul_materialDeriv hρ_x hu_x hρ_ne hcont
  have hmat : materialDerivScalar u p t x = c ^ 2 * materialDerivScalar u ρ t x := by
    simp only [materialDerivScalar_def, hdt, hgrad, inner_smul_right]; ring
  rw [hdiv, hmat]; field_simp [hρ_ne, hc_ne]

/-- Boussinesq continuity expansion for $\rho = \bar{\rho} + \rho'$. -/
theorem boussinesq_continuity_expansion {ρ ρ' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ρBar t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_eq : ∀ s y, ρ s y = ρBar + ρ' s y)
    (hρ'_x : DifferentiableAt ℝ (ρ' t) x) (hu_x : DifferentiableAt ℝ (u t) x) :
    deriv (fun s ↦ ρ s x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x =
      ρBar * TauCeti.PDE.pointwiseDiv (u t) x +
        ρ' t x * TauCeti.PDE.pointwiseDiv (u t) x + materialDerivScalar u ρ' t x := by
  have hρ_fn : ρ t = fun y ↦ ρBar + ρ' t y := funext (hρ_eq t)
  have hρ_x : DifferentiableAt ℝ (ρ t) x := hρ_fn ▸ (differentiableAt_const ρBar).fun_add hρ'_x
  have hdt : deriv (fun s ↦ ρ s x) t = deriv (fun s ↦ ρ' s x) t := by
    have heq : (fun s ↦ ρ s x) = fun s ↦ ρBar + ρ' s x := funext fun s ↦ hρ_eq s x
    rw [heq, deriv_const_add]
  have hgrad : ∇ (ρ t) x = ∇ (ρ' t) x := by
    rw [hρ_fn]; refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, inner_gradient_left, (hρ'_x.hasFDerivAt.const_add ρBar).fderiv]
  rw [pointwiseDiv_smul_eq hρ_x hu_x, hdt, hgrad, hρ_eq t x, materialDerivScalar_def]; ring

/-- Conservative scalar transport:
$\partial_t(\rho \phi) + \mathrm{div}(\rho \phi u) = \rho \frac{D\phi}{Dt}$. -/
theorem conservative_scalar_transport {ρ φ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hφ_t : DifferentiableAt ℝ (fun s ↦ φ s x) t) (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hφ_x : DifferentiableAt ℝ (φ t) x) (hu_x : DifferentiableAt ℝ (u t) x)
    (hcont : deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0) :
    deriv (fun s ↦ ρ s x * φ s x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (ρ t y * φ t y) • u t y) x =
      ρ t x * materialDerivScalar u φ t x := by
  have hdt := (hρ_t.hasDerivAt.fun_mul hφ_t.hasDerivAt).deriv
  have h1 : (fun y ↦ (ρ t y * φ t y) • u t y) = fun y ↦ φ t y • (ρ t y • u t y) := by
    funext y; rw [mul_comm (ρ t y), mul_smul]
  have hdiv := pointwiseDiv_smul_eq hφ_x (hρ_x.fun_smul hu_x)
  rw [← h1] at hdiv; simp only [real_inner_smul_left] at hdiv
  rw [hdt, hdiv, materialDerivScalar_def]; linear_combination φ t x * hcont

/-- Conservative momentum transport:
$\partial_t(\rho u) + \mathrm{div}(\rho u \otimes u) = \rho \frac{Du}{Dt}$. -/
theorem conservative_momentum_transport {ρ : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x)
    (hcont : deriv (fun s ↦ ρ s x) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0) :
    deriv (fun s ↦ ρ s x • u s x) t + PaperLib.Analysis.PDE.divMatrix (momentumFlux (ρ t) (u t)) x =
      ρ t x • materialDerivVec u u t x := by
  have hdiv_sum := pointwiseDiv_eq_sum_partialDeriv (hρ_x.fun_smul hu_x)
  simp only [PiLp.smul_apply, smul_eq_mul] at hdiv_sum
  have hdt : deriv (fun s ↦ ρ s x • u s x) t =
      ρ t x • deriv (fun s ↦ u s x) t + deriv (fun s ↦ ρ s x) t • u t x :=
    (hρ_t.hasDerivAt.smul hu_t.hasDerivAt).deriv
  have hterm (i j : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ ρ t y * (u t y i * u t y j)) x =
        u t x i * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ ρ t y * u t y j) x +
          ρ t x * u t x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u t y i) x := by
    have heq : (fun y ↦ ρ t y * (u t y i * u t y j)) =
        fun y ↦ u t y i * (ρ t y * u t y j) := funext fun y ↦ by ring
    rw [heq, PaperLib.Analysis.PDE.partialDeriv_fun_mul j (differentiableAt_coord_of_vec hu_x i)
      (hρ_x.fun_mul (differentiableAt_coord_of_vec hu_x j)),
      PaperLib.Analysis.PDE.partialDeriv_fun_mul j hρ_x (differentiableAt_coord_of_vec hu_x j)]
    ring
  have hcoord (i : Fin 3) :
      (deriv (fun s ↦ ρ s x • u s x) t +
        PaperLib.Analysis.PDE.divMatrix (momentumFlux (ρ t) (u t)) x) i =
      (ρ t x • materialDerivVec u u t x) i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PaperLib.Analysis.PDE.divMatrix_apply,
      momentumFlux_apply, hdt, materialDerivVec_apply, directionalConvection_apply_coord hu_x,
      hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← hdiv_sum]
    have hmul := Finset.mul_sum (Finset.univ : Finset (Fin 3))
      (fun j ↦ u t x j * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u t y i) x) (ρ t x)
    rw [mul_add, hmul]; simp only [mul_assoc]; linear_combination (u t x i) * hcont
  exact finThree_ext (hcoord 0) (hcoord 1) (hcoord 2)

private lemma differentiableAt_matMulVec
    {S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S y i j) x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (S y *ᵥ u y)) x := by
  refine ((WithLp.linearEquiv 2 ℝ (Fin 3 →
    ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap).differentiableAt.comp
    x (differentiableAt_pi.mpr fun i ↦ ?_)
  have heq : (fun y ↦ (S y *ᵥ u y) i) = fun y ↦ ∑ j : Fin 3, S y i j * u y j := by
    funext y; simp [Matrix.mulVec, dotProduct]
  rw [heq]; exact DifferentiableAt.fun_sum fun j _ ↦
    (hS i j).fun_mul (differentiableAt_coord_of_vec hu j)

private lemma stokesStress_mulVec_eq (S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    (fun y ↦ WithLp.toLp 2 (stokesStress (S y) (p y) *ᵥ u y)) =
      fun y ↦ WithLp.toLp 2 (S y *ᵥ u y) - p y • u y := by
  funext y; refine finThree_ext ?_ ?_ ?_ <;> (
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring)

private lemma inner_divMatrix_symm_add_doubleContraction
    {S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hS_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S y i j) x)
    (hS_symm : ∀ᶠ y in 𝓝 x, (S y).IsSymm) (hu_x : DifferentiableAt ℝ u x) :
    TauCeti.PDE.pointwiseDiv (fun y ↦ WithLp.toLp 2 (S y *ᵥ u y)) x =
      ⟪PaperLib.Analysis.PDE.divMatrix S x, u x⟫_ℝ +
        doubleContraction (S x) (PaperLib.Analysis.PDE.gradMatrix u x) := by
  have hsymm (i j k : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv k (fun y ↦ S y i j) x =
        PaperLib.Analysis.PDE.partialDeriv k (fun y ↦ S y j i) x := by
    have hev : (fun y ↦ S y i j) =ᶠ[𝓝 x] fun y ↦ S y j i :=
      hS_symm.mono fun y hy ↦ (hy.apply i j).symm
    exact PaperLib.Analysis.PDE.partialDeriv_congr_nhds k hev
  have hcoord (i : Fin 3) : PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ (S y *ᵥ u y) i) x =
      ∑ j : Fin 3, (PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ S y i j) x * u x j +
        S x i j * PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y j) x) := by
    have heq : (fun y ↦ (S y *ᵥ u y) i) = fun y ↦ ∑ j : Fin 3, S y i j * u y j := by
      funext y; simp [Matrix.mulVec, dotProduct]
    rw [heq, PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ i fun j _ ↦
      (hS_x i j).fun_mul (differentiableAt_coord_of_vec hu_x j)]
    exact Finset.sum_congr rfl fun j _ ↦ PaperLib.Analysis.PDE.partialDeriv_fun_mul i (hS_x i j)
      (differentiableAt_coord_of_vec hu_x j)
  rw [pointwiseDiv_eq_sum_partialDeriv (differentiableAt_matMulVec hS_x hu_x), PiLp.inner_apply,
    doubleContraction_def]
  simp only [PaperLib.Analysis.PDE.divMatrix_apply, RCLike.inner_apply, conj_trivial,
    PaperLib.Analysis.PDE.gradMatrix_apply, hcoord, Finset.sum_add_distrib, Fin.sum_univ_three]
  simp only [hsymm 1 0 0, hsymm 1 0 1, hsymm 2 0 0, hsymm 2 0 2, hsymm 2 1 1, hsymm 2 1 2]; ring

private lemma doubleContraction_stokesStress_gradMatrix (S : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ)
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hu_x : DifferentiableAt ℝ u x) :
    doubleContraction (stokesStress S p) (PaperLib.Analysis.PDE.gradMatrix u x) =
      doubleContraction S (PaperLib.Analysis.PDE.gradMatrix u x) -
        p * TauCeti.PDE.pointwiseDiv u x := by
  rw [doubleContraction_def, doubleContraction_def, pointwiseDiv_eq_sum_partialDeriv hu_x]
  simp only [stokesStress_apply, PaperLib.Analysis.PDE.gradMatrix_apply, Fin.sum_univ_three,
    Fin.isValue, ↓reduceIte]
  norm_num; ring

private lemma differentiableAt_half_norm_sq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {v : G → EuclideanSpace ℝ (Fin 3)} {z₀ : G} (hv : DifferentiableAt ℝ v z₀) :
    DifferentiableAt ℝ (fun z ↦ (1 / 2 : ℝ) * ‖v z‖ ^ 2) z₀ := by
  have heq : (fun z ↦ (1 / 2 : ℝ) * ‖v z‖ ^ 2) =
    fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, v z i * v z i := by
    funext z; rw [EuclideanSpace.real_norm_sq_eq]; simp only [pow_two]
  rw [heq]; exact (DifferentiableAt.fun_sum fun i _ ↦
    have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp z₀ hv
    hi.fun_mul hi).const_mul (1 / 2 : ℝ)

private lemma deriv_half_norm_sq {u : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    deriv (fun s ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) t = ⟪deriv (fun s ↦ u s x) t, u t x⟫_ℝ := by
  have hsq : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2)
      ((1 / 2 : ℝ) * ∑ i : Fin 3, 2 * u t x i * deriv (fun s ↦ u s x i) t) t := by
    have heq : (fun s ↦ (1 / 2 : ℝ) * ‖u s x‖ ^ 2) =
        fun s ↦ (1 / 2 : ℝ) * ∑ i : Fin 3, u s x i * u s x i := by
      funext s; rw [EuclideanSpace.real_norm_sq_eq]; simp only [pow_two]
    rw [heq]; refine HasDerivAt.const_mul (1 / 2 : ℝ) (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp t hu_t
    have hi' : HasDerivAt (fun s ↦ u s x i) (deriv (fun s ↦ u s x i) t) t := hi.hasDerivAt
    exact (hi'.fun_mul hi').congr_deriv (by ring)
  have hcoord (i : Fin 3) : deriv (fun s ↦ u s x i) t = deriv (fun s ↦ u s x) t i :=
    ((PiLp.proj (𝕜 :=
      ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hu_t.hasDerivAt).deriv
  rw [hsq.deriv, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, hcoord, Fin.sum_univ_three]; ring

private lemma inner_grad_half_norm_sq
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    (hu_x : DifferentiableAt ℝ u x) :
    ⟪u x, ∇ (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x⟫_ℝ =
      ⟪TauCeti.PDE.directionalConvection u u x, u x⟫_ℝ := by
  have hgrad_coord (j : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) x =
        ∑ i : Fin 3, u x i * PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ u y i) x := by
    have heq : (fun y ↦ (1 / 2 : ℝ) * ‖u y‖ ^ 2) =
        fun y ↦ (1 / 2 : ℝ) • ∑ i : Fin 3, u y i * u y i := by
      funext y; rw [EuclideanSpace.real_norm_sq_eq]; simp only [pow_two, smul_eq_mul]
    have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin 3, u y i * u y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        have hi := differentiableAt_coord_of_vec hu_x i; hi.fun_mul hi
    rw [heq, PaperLib.Analysis.PDE.partialDeriv_const_smul j (1 / 2 : ℝ) hsum_diff,
      PaperLib.Analysis.PDE.partialDeriv_sum Finset.univ j fun i _ ↦
        (differentiableAt_coord_of_vec hu_x i).fun_mul (differentiableAt_coord_of_vec hu_x i),
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PaperLib.Analysis.PDE.partialDeriv_fun_mul j (differentiableAt_coord_of_vec hu_x i)
      (differentiableAt_coord_of_vec hu_x i)]; ring
  rw [inner_vec_gradient, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, directionalConvection_apply_coord hu_x,
    hgrad_coord, Fin.sum_univ_three]; ring

/-- Rotating kinetic energy balance: under continuity, symmetric stress $\mathbb{S}$, and the
rotating momentum equation
$\partial_t(\rho u) + \mathrm{div}(\rho u \otimes u) + 2\Omega(e_3 \times \rho u) + \nabla p =
\mathrm{div}\,\mathbb{S} + \rho f$,
we have $\partial_t(\frac{1}{2}\rho \|u\|^2) + \mathrm{div}(\frac{1}{2}\rho \|u\|^2 u) =
\mathrm{div}(\mathbb{T} u) - \mathbb{T}:\nabla u + \rho \langle f, u \rangle$. -/
theorem kinetic_energy_balance {ρ p : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {Ω t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t) (hρ_x : DifferentiableAt ℝ (ρ t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hp_x : DifferentiableAt ℝ (p t) x)
    (hS_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S t y i j) x)
    (hS_symm : ∀ᶠ y in 𝓝 x, (S t y).IsSymm)
    (hcont : deriv (fun s ↦ ρ s x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0)
    (hmom : deriv (fun s ↦ ρ s x • u s x) t +
        PaperLib.Analysis.PDE.divMatrix (momentumFlux (ρ t) (u t)) x +
        (2 * Ω) • RotatingFluid.coriolis3D (ρ t x • u t x) + ∇ (p t) x =
      PaperLib.Analysis.PDE.divMatrix (S t) x + ρ t x • f t x) :
    deriv (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ kineticEnergyDensity (ρ t) (u t) y • u t y) x =
      TauCeti.PDE.pointwiseDiv
          (fun y ↦ WithLp.toLp 2 (stokesStress (S t y) (p t y) *ᵥ u t y)) x -
        doubleContraction (stokesStress (S t x) (p t x))
          (PaperLib.Analysis.PDE.gradMatrix (u t) x) +
        ρ t x * ⟪f t x, u t x⟫_ℝ := by
  have heq1 : (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) =
      fun s ↦ ρ s x * ((1 / 2 : ℝ) * ‖u s x‖ ^ 2) := by
    funext s; simp only [kineticEnergyDensity_def]; ring
  have heq2 : (fun y ↦ kineticEnergyDensity (ρ t) (u t) y • u t y) =
      fun y ↦ (ρ t y * ((1 / 2 : ℝ) * ‖u t y‖ ^ 2)) • u t y := by
    funext y; simp only [kineticEnergyDensity_def]; ring_nf
  have hlhs : deriv (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ kineticEnergyDensity (ρ t) (u t) y • u t y) x =
      ⟪ρ t x • materialDerivVec u u t x, u t x⟫_ℝ := by
    rw [heq1, heq2, conservative_scalar_transport (φ := fun s y ↦ (1 / 2 : ℝ) * ‖u s y‖ ^ 2)
      hρ_t (differentiableAt_half_norm_sq hu_t) hρ_x (differentiableAt_half_norm_sq hu_x)
      hu_x hcont, materialDerivScalar_def, deriv_half_norm_sq hu_t,
      inner_grad_half_norm_sq hu_x, materialDerivVec_def, real_inner_smul_left, inner_add_left]
  have hmom' : ρ t x • materialDerivVec u u t x = PaperLib.Analysis.PDE.divMatrix (S t) x +
      ρ t x • f t x - ∇ (p t) x - (2 * Ω) • RotatingFluid.coriolis3D (ρ t x • u t x) := by
    rw [← conservative_momentum_transport hρ_t hu_t hρ_x hu_x hcont]
    exact eq_sub_of_add_eq (eq_sub_of_add_eq hmom)
  have hcor : ⟪(2 * Ω) • RotatingFluid.coriolis3D (ρ t x • u t x), u t x⟫_ℝ = 0 := by
    rw [RotatingFluid.coriolis3D_smul, smul_smul, real_inner_smul_left,
      RotatingFluid.inner_coriolis3D_self, mul_zero]
  rw [hlhs, hmom', inner_sub_left, inner_sub_left, inner_add_left, hcor, sub_zero,
    real_inner_smul_left, stokesStress_mulVec_eq (S t) (p t) (u t),
    pointwiseDiv_sub (differentiableAt_matMulVec hS_x hu_x) (hp_x.fun_smul hu_x),
    inner_divMatrix_symm_add_doubleContraction hS_x hS_symm hu_x, pointwiseDiv_smul_eq hp_x hu_x,
    doubleContraction_stokesStress_gradMatrix (S t x) (p t x) hu_x,
    real_inner_comm (u t x) (∇ (p t) x)]
  ring

/-- Total energy balance combining `kinetic_energy_balance` with the First Law internal energy
balance: $\partial_t \mathcal{E} + \mathrm{div}(\mathcal{E} u) + \mathrm{div}(q - S u + p u) =
\rho \langle f, u \rangle + \rho Q$. -/
theorem total_energy_balance {ρ p e Q : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u f q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {Ω t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_t : DifferentiableAt ℝ (fun s ↦ ρ s x) t)
    (he_t : DifferentiableAt ℝ (fun s ↦ e s x) t) (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hρ_x : DifferentiableAt ℝ (ρ t) x) (he_x : DifferentiableAt ℝ (e t) x)
    (hu_x : DifferentiableAt ℝ (u t) x) (hp_x : DifferentiableAt ℝ (p t) x)
    (hq_x : DifferentiableAt ℝ (q t) x)
    (hS_x : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ S t y i j) x)
    (hS_symm : ∀ᶠ y in 𝓝 x, (S t y).IsSymm)
    (hcont : deriv (fun s ↦ ρ s x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0)
    (hmom : deriv (fun s ↦ ρ s x • u s x) t +
        PaperLib.Analysis.PDE.divMatrix (momentumFlux (ρ t) (u t)) x +
        (2 * Ω) • RotatingFluid.coriolis3D (ρ t x • u t x) + ∇ (p t) x =
      PaperLib.Analysis.PDE.divMatrix (S t) x + ρ t x • f t x)
    (hint_en : deriv (fun s ↦ ρ s x * e s x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (ρ t y * e t y) • u t y) x +
        TauCeti.PDE.pointwiseDiv (q t) x =
      doubleContraction (S t x) (PaperLib.Analysis.PDE.gradMatrix (u t) x) -
        p t x * TauCeti.PDE.pointwiseDiv (u t) x + ρ t x * Q t x) :
    deriv (fun s ↦ totalEnergyDensity (ρ s) (e s) (u s) x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ totalEnergyDensity (ρ t) (e t) (u t) y • u t y) x +
        TauCeti.PDE.pointwiseDiv
          (fun y ↦ q t y - WithLp.toLp 2 (S t y *ᵥ u t y) + p t y • u t y) x =
      ρ t x * ⟪f t x, u t x⟫_ℝ + ρ t x * Q t x := by
  have hkin := kinetic_energy_balance hρ_t hu_t hρ_x hu_x hp_x hS_x hS_symm hcont hmom
  rw [doubleContraction_stokesStress_gradMatrix (S t x) (p t x) hu_x] at hkin
  have hk_t : DifferentiableAt ℝ (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) t := by
    have heq : (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) =
        fun s ↦ ρ s x * ((1 / 2 : ℝ) * ‖u s x‖ ^ 2) := by
      funext s; simp only [kineticEnergyDensity_def]; ring
    rw [heq]; exact hρ_t.fun_mul (differentiableAt_half_norm_sq hu_t)
  have hk_x : DifferentiableAt ℝ (fun y ↦ kineticEnergyDensity (ρ t) (u t) y) x := by
    have heq : (fun y ↦ kineticEnergyDensity (ρ t) (u t) y) =
        fun y ↦ ρ t y * ((1 / 2 : ℝ) * ‖u t y‖ ^ 2) := by
      funext y; simp only [kineticEnergyDensity_def]; ring
    rw [heq]; exact hρ_x.fun_mul (differentiableAt_half_norm_sq hu_x)
  have htot_dt : deriv (fun s ↦ totalEnergyDensity (ρ s) (e s) (u s) x) t =
      deriv (fun s ↦ kineticEnergyDensity (ρ s) (u s) x) t + deriv (fun s ↦ ρ s x * e s x) t := by
    change deriv (fun s ↦ kineticEnergyDensity (ρ s) (u s) x + ρ s x * e s x) t = _
    rw [(hρ_t.hasDerivAt.fun_mul he_t.hasDerivAt).deriv]
    exact (hk_t.hasDerivAt.fun_add (hρ_t.hasDerivAt.fun_mul he_t.hasDerivAt)).deriv
  have htot_div :
      TauCeti.PDE.pointwiseDiv (fun y ↦ totalEnergyDensity (ρ t) (e t) (u t) y • u t y) x =
        TauCeti.PDE.pointwiseDiv (fun y ↦ kineticEnergyDensity (ρ t) (u t) y • u t y) x +
          TauCeti.PDE.pointwiseDiv (fun y ↦ (ρ t y * e t y) • u t y) x := by
    have heq : (fun y ↦ totalEnergyDensity (ρ t) (e t) (u t) y • u t y) =
        fun y ↦ kineticEnergyDensity (ρ t) (u t) y • u t y + (ρ t y * e t y) • u t y := by
      funext y; simp only [totalEnergyDensity_def, kineticEnergyDensity_def, add_smul]
    rw [heq]; exact pointwiseDiv_add (hk_x.fun_smul hu_x) ((hρ_x.fun_mul he_x).fun_smul hu_x)
  have hflux_div :
      TauCeti.PDE.pointwiseDiv (fun y ↦ q t y - WithLp.toLp 2 (S t y *ᵥ u t y) + p t y • u t y) x =
        TauCeti.PDE.pointwiseDiv (q t) x -
          TauCeti.PDE.pointwiseDiv
            (fun y ↦ WithLp.toLp 2 (stokesStress (S t y) (p t y) *ᵥ u t y)) x := by
    have heq : (fun y ↦ q t y - WithLp.toLp 2 (S t y *ᵥ u t y) + p t y • u t y) =
        fun y ↦ q t y - WithLp.toLp 2 (stokesStress (S t y) (p t y) *ᵥ u t y) := by
      funext y; have hst := congrFun (stokesStress_mulVec_eq (S t) (p t) (u t)) y
      dsimp only at hst; rw [hst]; refine finThree_ext ?_ ?_ ?_ <;> (simp; ring)
    have hsd : DifferentiableAt ℝ
        (fun y ↦ WithLp.toLp 2 (stokesStress (S t y) (p t y) *ᵥ u t y)) x := by
      rw [stokesStress_mulVec_eq (S t) (p t) (u t)]
      exact (differentiableAt_matMulVec hS_x hu_x).fun_sub (hp_x.fun_smul hu_x)
    rw [heq]; exact pointwiseDiv_sub hq_x hsd
  rw [htot_dt, htot_div, hflux_div]; linarith [hkin, hint_en]

/-- Gibbs entropy balance:
$\partial_t(\rho s) + \mathrm{div}(\rho s u) + \mathrm{div}(\vartheta^{-1} q) =
\sigma + (\rho / \vartheta) Q$. -/
theorem gibbs_entropy_balance {ρ p e s ϑ Q : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    {u q : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {S : ℝ → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hρ_t : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t)
    (he_t : DifferentiableAt ℝ (fun τ ↦ e τ x) t) (hs_t : DifferentiableAt ℝ (fun τ ↦ s τ x) t)
    (hρ_x : DifferentiableAt ℝ (ρ t) x) (he_x : DifferentiableAt ℝ (e t) x)
    (hs_x : DifferentiableAt ℝ (s t) x) (hu_x : DifferentiableAt ℝ (u t) x)
    (hϑ_x : DifferentiableAt ℝ (ϑ t) x) (hq_x : DifferentiableAt ℝ (q t) x)
    (hϑ_pos : 0 < ϑ t x) (hρ_ne : ρ t x ≠ 0)
    (hcont : deriv (fun τ ↦ ρ τ x) t + TauCeti.PDE.pointwiseDiv (fun y ↦ ρ t y • u t y) x = 0)
    (hint_en : deriv (fun τ ↦ ρ τ x * e τ x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (ρ t y * e t y) • u t y) x +
        TauCeti.PDE.pointwiseDiv (q t) x =
      doubleContraction (S t x) (PaperLib.Analysis.PDE.gradMatrix (u t) x) -
        p t x * TauCeti.PDE.pointwiseDiv (u t) x + ρ t x * Q t x)
    (hgibbs : ϑ t x * materialDerivScalar u s t x =
      materialDerivScalar u e t x - p t x / (ρ t x ^ 2) * materialDerivScalar u ρ t x) :
    deriv (fun τ ↦ ρ τ x * s τ x) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (ρ t y * s t y) • u t y) x +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (ϑ t y)⁻¹ • q t y) x =
      entropyProductionRate (ϑ t) (S t) (u t) (q t) x + (ρ t x / ϑ t x) * Q t x := by
  have hϑ_ne : ϑ t x ≠ 0 := ne_of_gt hϑ_pos
  have hinv_fd : HasFDerivAt (fun y ↦ (ϑ t y)⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(ϑ t x ^ 2)⁻¹) ∘SL fderiv ℝ (ϑ t) x) x :=
    (hasFDerivAt_inv hϑ_ne).comp x hϑ_x.hasFDerivAt
  have hgrad_inv : ∇ (fun y ↦ (ϑ t y)⁻¹) x = (-((ϑ t x) ^ 2)⁻¹) • ∇ (ϑ t) x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hinv_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, real_inner_smul_left, inner_gradient_left,
      smul_eq_mul, mul_comm]
  have hdiv_qϑ := pointwiseDiv_smul_eq hinv_fd.differentiableAt hq_x
  rw [hgrad_inv, real_inner_smul_right] at hdiv_qϑ
  have hs_tr := conservative_scalar_transport hρ_t hs_t hρ_x hs_x hu_x hcont
  have he_tr := conservative_scalar_transport hρ_t he_t hρ_x he_x hu_x hcont
  have hdiv_u := div_eq_neg_inv_rho_mul_materialDeriv hρ_x hu_x hρ_ne hcont
  have hs_val : ρ t x * materialDerivScalar u s t x =
      (ϑ t x)⁻¹ * (ρ t x * materialDerivScalar u e t x -
        p t x / ρ t x * materialDerivScalar u ρ t x) := by
    have h := congrArg (fun z ↦ (ρ t x / ϑ t x) * z) hgibbs
    field_simp [hϑ_ne, hρ_ne] at h ⊢; linarith
  have he_val : ρ t x * materialDerivScalar u e t x =
      doubleContraction (S t x) (PaperLib.Analysis.PDE.gradMatrix (u t) x) -
        p t x * TauCeti.PDE.pointwiseDiv (u t) x +
        ρ t x * Q t x - TauCeti.PDE.pointwiseDiv (q t) x := by linarith [he_tr, hint_en]
  rw [hs_tr, hdiv_qϑ, entropyProductionRate_def, hs_val, he_val, hdiv_u]
  field_simp [hϑ_ne, hρ_ne]; ring

/-- Non-negativity of `entropyProductionRate` under $\mathbb{S}:\nabla u \ge 0$ and Fourier's law
$q = -\kappa\nabla\vartheta$. -/
theorem entropyProductionRate_nonneg_of_fourier {ϑ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {S : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {u q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {x : EuclideanSpace ℝ (Fin 3)}
    {κ : ℝ} (hϑ : 0 < ϑ x)
    (hvisc : 0 ≤ doubleContraction (S x) (PaperLib.Analysis.PDE.gradMatrix u x))
    (hκ : 0 ≤ κ) (hfourier : q x = -(κ • ∇ ϑ x)) :
    0 ≤ entropyProductionRate ϑ S u q x := by
  rw [entropyProductionRate_def, hfourier, inner_neg_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  refine mul_nonneg (inv_nonneg.mpr hϑ.le) ?_
  have hq : 0 ≤ -((ϑ x)⁻¹ * -(κ * ‖∇ ϑ x‖ ^ 2)) := by
    rw [mul_neg, neg_neg]; exact mul_nonneg (inv_nonneg.mpr hϑ.le) (mul_nonneg hκ (sq_nonneg _))
  linarith

end ContinuumBudgets

/-! ### 3. Classical Taylor–Proudman theorem -/

section TaylorProudman

/-- Geostrophic–hydrostatic–solenoidal Taylor–Proudman system on $\Omega \subseteq \mathbb{R}^3$. -/
@[expose] def IsTaylorProudmanSystem (f ρBar : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ x ∈ Ω, -f * u x 1 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 0 p x ∧
    f * u x 0 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 1 p x ∧
    0 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 2 p x ∧ TauCeti.PDE.pointwiseDiv u x = 0

/-- Characterization of `IsTaylorProudmanSystem`. -/
@[grind =] theorem isTaylorProudmanSystem_iff {f ρBar : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3) → ℝ} :
    IsTaylorProudmanSystem f ρBar Ω u p ↔
      ∀ x ∈ Ω, -f * u x 1 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 0 p x ∧
        f * u x 0 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 1 p x ∧
        0 = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv 2 p x ∧
          TauCeti.PDE.pointwiseDiv u x = 0 := Iff.rfl

/-- **Taylor–Proudman theorem (differential form)**: on an open set $\Omega$ with
$f, \bar{\rho} \ne 0$, $p \in C^2$, $u \in C^1$, every solution of `IsTaylorProudmanSystem` has
$\partial_2 u_0 = 0$, $\partial_2 u_1 = 0$, $\partial_0 u_0 + \partial_1 u_1 =
  0$, and $\partial_2 u_2 = 0$. -/
theorem taylor_proudman_zero_vert_shear {f ρBar : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΩ : IsOpen Ω) (hf : f ≠ 0) (hρ : ρBar ≠ 0) (hp : ContDiffOn ℝ 2 p Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (htp : IsTaylorProudmanSystem f ρBar Ω u p)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Ω) :
    PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 0) x = 0 ∧
      PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 1) x = 0 ∧
      PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ u y 0) x +
        PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ u y 1) x = 0 ∧
      PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 2) x = 0 := by
  have hmem := hΩ.mem_nhds hx
  have hp_at := hp.contDiffAt hmem
  have hu_at := (hu.contDiffAt hmem).differentiableAt one_ne_zero
  have hp2_zero : PaperLib.Analysis.PDE.partialDeriv 2 p =ᶠ[𝓝 x] 0 :=
    Filter.eventually_of_mem hmem fun y hy ↦
      (mul_eq_zero.mp (htp y hy).2.2.1.symm).resolve_left (neg_ne_zero.mpr (inv_ne_zero hρ))
  have hp2_deriv (k : Fin 3) :
      PaperLib.Analysis.PDE.partialDeriv k (PaperLib.Analysis.PDE.partialDeriv 2 p) x = 0 := by
    rw [PaperLib.Analysis.PDE.partialDeriv_congr_nhds k hp2_zero,
      PaperLib.Analysis.PDE.partialDeriv_zero]
  have hp_diff (i : Fin 3) : DifferentiableAt ℝ (PaperLib.Analysis.PDE.partialDeriv i p) x :=
    ((hp_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hrel {c : ℝ} {i j : Fin 3}
      (hc : ∀ y ∈ Ω, c * u y i = -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv j p y) (k : Fin 3) :
      c * PaperLib.Analysis.PDE.partialDeriv k (fun y ↦ u y i) x =
        -(ρBar⁻¹) *
          PaperLib.Analysis.PDE.partialDeriv k (PaperLib.Analysis.PDE.partialDeriv j p) x := by
    have hev : (fun y ↦ c * u y i) =ᶠ[𝓝 x]
      (fun y ↦ -(ρBar⁻¹) * PaperLib.Analysis.PDE.partialDeriv j p y) :=
      Filter.eventually_of_mem hmem hc
    have hl := PaperLib.Analysis.PDE.partialDeriv_congr_nhds k hev
    simp only [← smul_eq_mul] at hl
    rwa [PaperLib.Analysis.PDE.partialDeriv_const_smul k c (differentiableAt_coord_of_vec hu_at i),
      PaperLib.Analysis.PDE.partialDeriv_const_smul k (-(ρBar⁻¹)) (hp_diff j),
      smul_eq_mul, smul_eq_mul] at hl
  have hrel0 := hrel (c := f) (i := 0) (j := 1) fun y hy ↦ (htp y hy).2.1
  have hrel1 := hrel (c := -f) (i := 1) (j := 0) fun y hy ↦ (htp y hy).1
  have hdz0 : PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 0) x = 0 := by
    have h := hrel0 2; rw [PaperLib.Analysis.PDE.partialDeriv_comm hp_at 2 1, hp2_deriv 1,
      mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hf
  have hdz1 : PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 1) x = 0 := by
    have h := hrel1 2; rw [PaperLib.Analysis.PDE.partialDeriv_comm hp_at 2 0, hp2_deriv 0,
      mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hf)
  have hhoriz : PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ u y 0) x +
      PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ u y 1) x = 0 := by
    have h0 := hrel0 0; have h1 :=
      hrel1 1; rw [PaperLib.Analysis.PDE.partialDeriv_comm hp_at 0 1] at h0
    exact (mul_eq_zero.mp (by linarith :
      f * (PaperLib.Analysis.PDE.partialDeriv 0 (fun y ↦ u y 0) x +
        PaperLib.Analysis.PDE.partialDeriv 1 (fun y ↦ u y 1) x) = 0)).resolve_left hf
  have hdz2 : PaperLib.Analysis.PDE.partialDeriv 2 (fun y ↦ u y 2) x = 0 := by
    have hdiv := (htp x hx).2.2.2
    rw [pointwiseDiv_eq_sum_partialDeriv hu_at, Fin.sum_univ_three] at hdiv; linarith
  exact ⟨hdz0, hdz1, hhoriz, hdz2⟩

/-- **Taylor–Proudman vertical independence on a cylindrical slab**: on `TauCeti.PDE.slabCyl B a b`
with `IsOpen B`, `u` is independent of the vertical coordinate $z$. -/
theorem taylor_proudman_vert_indep_on_slab {f ρBar : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin 2))} {a b : ℝ} (hB : IsOpen B) (hf : f ≠ 0)
    (hρ : ρBar ≠ 0) {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : ContDiffOn ℝ 2 p (TauCeti.PDE.slabCyl B a b))
    (hu : ContDiffOn ℝ 1 u (TauCeti.PDE.slabCyl B a b))
    (htp : IsTaylorProudmanSystem f ρBar (TauCeti.PDE.slabCyl B a b) u p)
    {xh : EuclideanSpace ℝ (Fin 2)} (hxh : xh ∈ B) {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Set.Ioo a b)
    (hz₂ : z₂ ∈ Set.Ioo a b) : u (TauCeti.PDE.slabJoin xh z₁) = u (TauCeti.PDE.slabJoin xh z₂) := by
  have hΩ_open := TauCeti.PDE.isOpen_cylSlab hB a b
  have hslab (z : ℝ) : HasDerivAt (fun ζ : ℝ ↦ TauCeti.PDE.slabJoin xh ζ)
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) z := by
    have heq : (fun ζ : ℝ ↦ TauCeti.PDE.slabJoin xh ζ) =
        fun ζ ↦ TauCeti.PDE.slabJoin xh 0 + ζ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext ζ; refine finThree_ext ?_ ?_ ?_ <;> simp
    rw [heq]; simpa using ((hasDerivAt_id z).smul_const
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (TauCeti.PDE.slabJoin xh 0)
  have hg_deriv (z : ℝ) (hz : z ∈ Set.Ioo a b) :
      HasDerivAt (fun ζ ↦ u (TauCeti.PDE.slabJoin xh ζ)) 0 z := by
    have hmem := TauCeti.PDE.slabJoin_mem_cylSlab.mpr ⟨hxh, hz.1, hz.2⟩
    have hu_at := (hu.contDiffAt (hΩ_open.mem_nhds hmem)).differentiableAt one_ne_zero
    have htp_z := taylor_proudman_zero_vert_shear hΩ_open hf hρ hp hu htp hmem
    have hzero : fderiv ℝ u (TauCeti.PDE.slabJoin xh z) (EuclideanSpace.single (2 : Fin 3) 1) =
      0 := by
      refine finThree_ext ?_ ?_ ?_
      · rw [← PaperLib.Analysis.PDE.partialDeriv_apply,
        ← PaperLib.Analysis.PDE.partialDeriv_proj 2 0 hu_at]
        exact htp_z.1
      · rw [← PaperLib.Analysis.PDE.partialDeriv_apply,
        ← PaperLib.Analysis.PDE.partialDeriv_proj 2 1 hu_at]
        exact htp_z.2.1
      · rw [← PaperLib.Analysis.PDE.partialDeriv_apply,
        ← PaperLib.Analysis.PDE.partialDeriv_proj 2 2 hu_at]
        exact htp_z.2.2.2
    simpa [Function.comp_def, hzero] using hu_at.hasFDerivAt.comp_hasDerivAt z (hslab z)
  exact (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ by
      rw [(hg_deriv z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_Ioo.uniqueDiffWithinAt hz)]; simp) hz₁ hz₂

/-- Explicit non-constant Taylor–Proudman witness on `slabCyl Set.univ 0 1`:
$u(x) = (-x_1, x_0, 0)$ and $p(x) = \frac{f \bar{\rho}}{2}(x_0^2 + x_1^2)$. -/
theorem exists_taylorProudman_witness {f ρBar : ℝ} (hρ : ρBar ≠ 0) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiffOn ℝ 1 u (TauCeti.PDE.slabCyl Set.univ 0 1) ∧
        ContDiffOn ℝ 2 p (TauCeti.PDE.slabCyl Set.univ 0 1) ∧
        IsTaylorProudmanSystem f ρBar (TauCeti.PDE.slabCyl Set.univ 0 1) u p ∧
        u (TauCeti.PDE.slabJoin (WithLp.toLp 2 ![0, 0]) (1 / 2)) ≠
          u (TauCeti.PDE.slabJoin (WithLp.toLp 2 ![1, 0]) (1 / 2)) := by
  let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![-x 1, x 0, 0]
  let p : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (f * ρBar / 2) * (x 0 ^ 2 + x 1 ^ 2)
  let Lu : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.mkContinuous
    { toFun := u
      map_add' := fun a b ↦ finThree_ext (by simp [u]; ring) (by simp [u]) (by simp [u])
      map_smul' := fun c a ↦ finThree_ext (by simp [u]) (by simp [u]) (by simp [u]) } 1 fun a ↦ by
    change ‖u a‖ ≤ 1 * ‖a‖; rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]; simp [u]; linarith [sq_nonneg (a 2)]
  have hp_cd : ContDiff ℝ 2 p := contDiff_const.mul
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff.pow 2).add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).contDiff.pow 2))
  have hp_fd (x : EuclideanSpace ℝ (Fin 3)) :
      HasFDerivAt p ((f * ρBar / 2) • ((2 * x 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
        (2 * x 1) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1)) x := by
    refine ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt.pow 2).fun_add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt.pow 2)).const_mul
      (f * ρBar / 2)).congr_fderiv (by ext v; simp [nsmul_eq_mul])
  refine ⟨u, p, (Lu.contDiff : ContDiff ℝ 1 u).contDiffOn, hp_cd.contDiffOn, ?_, ?_⟩
  · intro x _
    have hdp (i : Fin 3) : PaperLib.Analysis.PDE.partialDeriv i p x = (f * ρBar / 2) *
        ((2 * x 0) * EuclideanSpace.single i (1 : ℝ) 0 +
          (2 * x 1) * EuclideanSpace.single i (1 : ℝ) 1) := by
      rw [PaperLib.Analysis.PDE.partialDeriv_apply, (hp_fd x).fderiv]; fin_cases i <;> simp
    have hdiv : TauCeti.PDE.pointwiseDiv u x = 0 := by
      have hu_diff : DifferentiableAt ℝ u x := Lu.differentiableAt
      have hu_fd : fderiv ℝ u x = Lu := Lu.hasFDerivAt.fderiv
      have hc (i : Fin 3) :
          PaperLib.Analysis.PDE.partialDeriv i (fun y ↦ u y i) x =
            u (EuclideanSpace.single i 1) i := by
        rw [PaperLib.Analysis.PDE.partialDeriv_proj i i hu_diff,
          PaperLib.Analysis.PDE.partialDeriv_apply, hu_fd]; rfl
      rw [pointwiseDiv_eq_sum_partialDeriv hu_diff, Fin.sum_univ_three, hc 0, hc 1, hc 2]; simp [u]
    refine ⟨?_, ?_, ?_, hdiv⟩
    · rw [hdp 0]; simp [u]; field_simp [hρ]
    · rw [hdp 1]; simp [u]; field_simp [hρ]
    · rw [hdp 2]; simp
  · intro heq; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq; simp [u] at h1

end TaylorProudman

end GeophysicalFluid

end

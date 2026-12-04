module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion

This module develops the variational matrix, monodromy operator, and $C^1$ first-integral
non-integrability criterion for autonomous ordinary differential equations on
`EuclideanSpace ℝ (Fin n)` in Lean under standard Lean axioms.

## Main declarations

- `PaperLib.Dynamics.euclideanJacobian`, `PaperLib.Dynamics.variationalFundamentalMatrix`,
  `PaperLib.Dynamics.periodicMonodromyMatrix`: Euclidean Jacobian matrix in the standard
  orthonormal basis, time-ordered variational fundamental matrix via `TauCeti.dysonSeriesLeft`,
  and periodic monodromy matrix over one period.
- `PaperLib.Dynamics.IsNonconstantPeriodicOrbit`, `PaperLib.Dynamics.IsAutonomousPeriodicOrbit`,
  `PaperLib.Dynamics.IsC1FirstIntegralOn`: nonconstant $T$-periodic autonomous orbits ($T > 0$,
  `v (φ 0) ≠ 0`), minimal-period $T > 0$ autonomous periodic orbits, and $C^1$ first integrals on
  open Euclidean domains.
- Non-integrability theorems (in `PaperLib.Dynamics`):
  `linearForm_eq_zero_of_comp_eq_of_rootMultiplicity_one`,
  `fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_of_rootMultiplicity_one`,
  `fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_range_of_rootMultiplicity_one`,
  `fderiv_and_gradient_eq_zero_of_rootMultiplicity_one`,
  `not_exists_gradient_ne_zero_mem_range_isC1FirstIntegralOn_of_rootMultiplicity_one`,
  `not_exists_regular_isC1FirstIntegralOn_of_rootMultiplicity_one`,
  `not_exists_fderiv_ne_zero_isC1FirstIntegralOn_of_rootMultiplicity_one`,
  `not_exists_regular_isC1FirstIntegralOn_range_of_rootMultiplicity_one`,
  `gradient_eq_zero_of_isC1FirstIntegralOn_of_det_jacobian_ne_zero`:
  the Poincaré–Llibre–Valls $C^1$ non-integrability theorem (full orbitwise vanishing and
  non-existence corollaries) and nondegenerate equilibrium vanishing.
-/

public section

noncomputable section

open Set Filter Polynomial Matrix
open scoped Topology ContDiff Matrix RealInnerProductSpace NNReal Matrix.Norms.L2Operator

namespace PaperLib.Dynamics

/-! ### Section 1: Jacobian, Variational, and Monodromy Matrices -/

/-- The Jacobian matrix of `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` at `x`,
expressed in the standard orthonormal bases `EuclideanSpace.basisFun`. -/
def euclideanJacobian {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap

theorem euclideanJacobian_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m)) :
    euclideanJacobian f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap := by rfl

@[simp, grind =]
theorem euclideanJacobian_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) (j : Fin m) :
    euclideanJacobian f x i j =
      (fderiv ℝ f x (EuclideanSpace.basisFun (Fin m) ℝ j)).ofLp i := by
  rw [euclideanJacobian_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl

/-- Matrix-vector multiplication by `euclideanJacobian f x` agrees with applying `fderiv ℝ f x`. -/
theorem mulVec_euclideanJacobian {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x y : EuclideanSpace ℝ (Fin m)) :
    euclideanJacobian f x *ᵥ y.ofLp = (fderiv ℝ f x y).ofLp :=
  LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ f x).toLinearMap y

@[simp]
theorem toEuclideanCLM_euclideanJacobian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanJacobian f x) = fderiv ℝ f x := by
  ext y i
  simpa only [mulVec_euclideanJacobian] using
    congrFun (Matrix.ofLp_toEuclideanCLM (euclideanJacobian f x) y) i

@[simp]
theorem charpoly_euclideanJacobian {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanJacobian f x).charpoly = (fderiv ℝ f x).toLinearMap.charpoly :=
  LinearMap.charpoly_toMatrix (fderiv ℝ f x).toLinearMap
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

/-- For a $C^1$ map `f` on an open set `Ω`, `euclideanJacobian f` is continuous on `Ω`. -/
theorem continuousOn_euclideanJacobian {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 f Ω) :
    ContinuousOn (euclideanJacobian f) Ω := by
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  simp_rw [euclideanJacobian_apply]
  exact (PiLp.continuous_apply 2 _ i).comp_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)

/-- The variational fundamental matrix along `φ : ℝ → EuclideanSpace ℝ (Fin n)` for an autonomous
vector field `v`, defined via the left Dyson series of the Euclidean Jacobian path. -/
def variationalFundamentalMatrix {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft (fun s ↦ euclideanJacobian v (φ s)) t

theorem variationalFundamentalMatrix_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    variationalFundamentalMatrix v φ t =
      TauCeti.dysonSeriesLeft (fun s ↦ euclideanJacobian v (φ s)) t := by rfl

@[simp]
theorem variationalFundamentalMatrix_zero {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    variationalFundamentalMatrix v φ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- When `s ↦ euclideanJacobian v (φ s)` is continuous, `variationalFundamentalMatrix v φ` solves
the linear matrix variational ODE `X' t = euclideanJacobian v (φ t) * X t`. -/
theorem hasDerivAt_variationalFundamentalMatrix {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : Continuous fun s ↦ euclideanJacobian v (φ s)) (t : ℝ) :
    HasDerivAt (variationalFundamentalMatrix v φ)
      (euclideanJacobian v (φ t) * variationalFundamentalMatrix v φ t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft hp t

/-- Bridge between `dysonSeriesLeft` of a continuous matrix path `A` and the corresponding
continuous linear map propagator `dysonSeriesLeft (fun s ↦ Matrix.toEuclideanCLM (A s))`. -/
theorem toEuclideanCLM_dysonSeriesLeft {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.dysonSeriesLeft A t) =
      TauCeti.dysonSeriesLeft (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A s)) t := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.toContinuousLinearMap
  have hL : ∀ M, L M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := fun _ ↦ rfl
  have hM : Continuous fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A s) := by
    simp_rw [← hL]; exact L.continuous.comp hA
  have hf : ∀ s, HasDerivAt
      (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.dysonSeriesLeft A r))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (A s) *
        Matrix.toEuclideanCLM (𝕜 := ℝ) (TauCeti.dysonSeriesLeft A s)) s := fun s ↦ by
    have hd := L.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeriesLeft hA s)
    refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [hL, map_mul]
  simpa [TauCeti.dysonSeriesLeft_zero, map_one, mul_one] using
    TauCeti.eq_dysonSeriesLeft_mul hM hf t

/-- Bridge between `variationalFundamentalMatrix` and
`TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ v (φ s))`. -/
theorem toEuclideanCLM_variationalFundamentalMatrix {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : Continuous fun s ↦ euclideanJacobian v (φ s)) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (variationalFundamentalMatrix v φ t) =
      TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ v (φ s)) t := by
  rw [variationalFundamentalMatrix_def, toEuclideanCLM_dysonSeriesLeft hp]
  simp_rw [toEuclideanCLM_euclideanJacobian]

/-- Matrix-vector multiplication by `variationalFundamentalMatrix v φ t` agrees with applying the
operator left Dyson series of `s ↦ fderiv ℝ v (φ s)`. -/
theorem mulVec_variationalFundamentalMatrix {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hp : Continuous fun s ↦ euclideanJacobian v (φ s))
    (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    variationalFundamentalMatrix v φ t *ᵥ y.ofLp =
      (TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ v (φ s)) t y).ofLp := by
  rw [← Matrix.ofLp_toEuclideanCLM, toEuclideanCLM_variationalFundamentalMatrix hp t]

/-- The periodic monodromy matrix of a vector field `v` along a curve `φ` at period `T`. -/
def periodicMonodromyMatrix {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  variationalFundamentalMatrix v φ T

theorem periodicMonodromyMatrix_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    periodicMonodromyMatrix v φ T = variationalFundamentalMatrix v φ T := by rfl

/-! ### Periodic Orbits and First Integrals -/

/-- `IsNonconstantPeriodicOrbit v Ω φ T` states that `φ` is a nonconstant $T$-periodic trajectory
($T > 0$, `v (φ 0) ≠ 0`, without requiring `T` to be the minimal period) for a $C^1$ autonomous
vector field `v` on an open set `Ω`. -/
def IsNonconstantPeriodicOrbit {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
    (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧ v (φ 0) ≠ 0

theorem isNonconstantPeriodicOrbit_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IsNonconstantPeriodicOrbit v Ω φ T =
      (IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
        (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧ v (φ 0) ≠ 0) := by rfl

theorem isNonconstantPeriodicOrbit_iff {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IsNonconstantPeriodicOrbit v Ω φ T ↔
      IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
        (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧ v (φ 0) ≠ 0 := Iff.rfl

namespace IsNonconstantPeriodicOrbit

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}

/-- The ambient domain `Ω` of a nonconstant periodic orbit is open. -/
theorem isOpen (h : IsNonconstantPeriodicOrbit v Ω φ T) : IsOpen Ω := h.1

/-- The vector field `v` of a nonconstant periodic orbit is $C^1$ on `Ω`. -/
theorem contDiffOn (h : IsNonconstantPeriodicOrbit v Ω φ T) : ContDiffOn ℝ 1 v Ω := h.2.1

/-- The period `T` of a nonconstant periodic orbit is strictly positive. -/
theorem period_pos (h : IsNonconstantPeriodicOrbit v Ω φ T) : 0 < T := h.2.2.1

/-- The trajectory `φ` is periodic with period `T`. -/
theorem periodic (h : IsNonconstantPeriodicOrbit v Ω φ T) : Function.Periodic φ T := h.2.2.2.1

/-- The trajectory `φ` lies inside `Ω` for all `t : ℝ`. -/
theorem mem_domain (h : IsNonconstantPeriodicOrbit v Ω φ T) (t : ℝ) : φ t ∈ Ω := h.2.2.2.2.1 t

/-- The trajectory `φ` solves the autonomous ODE `φ' t = v (φ t)` for all `t : ℝ`. -/
theorem hasDerivAt (h : IsNonconstantPeriodicOrbit v Ω φ T) (t : ℝ) :
    HasDerivAt φ (v (φ t)) t := h.2.2.2.2.2.1 t

/-- The initial velocity `v (φ 0)` of a nonconstant periodic orbit is nonzero. -/
theorem velocity_ne_zero (h : IsNonconstantPeriodicOrbit v Ω φ T) : v (φ 0) ≠ 0 := h.2.2.2.2.2.2

/-- A nonconstant periodic orbit `φ` is continuous on `ℝ`. -/
theorem continuous (h : IsNonconstantPeriodicOrbit v Ω φ T) : Continuous φ :=
  continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt t).continuousAt

/-- The full orbit image `Set.range φ` coincides with the compact-interval image `φ '' Icc 0 T`. -/
theorem range_eq_image_Icc (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    Set.range φ = φ '' Set.Icc 0 T := by
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨t, rfl⟩
  let k : ℤ := ⌊t / T⌋
  have h0 : 0 ≤ t - k * T := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) h.period_pos.le
    rw [div_mul_cancel₀ _ h.period_pos.ne'] at this; linarith
  have h1 : t - k * T ≤ T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) h.period_pos
    rw [div_mul_cancel₀ _ h.period_pos.ne'] at this; linarith
  exact ⟨t - k * T, ⟨h0, h1⟩, h.periodic.sub_int_mul_eq k⟩

/-- The Euclidean Jacobian `s ↦ euclideanJacobian v (φ s)` is continuous along `φ`. -/
theorem continuous_euclideanJacobian (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    Continuous fun s ↦ euclideanJacobian v (φ s) :=
  (continuousOn_euclideanJacobian h.isOpen h.contDiffOn).comp_continuous h.continuous h.mem_domain

/-- Differentiating `φ' t = v (φ t)` shows that `v (φ 0)` is fixed by the monodromy matrix. -/
theorem monodromy_mulVec_velocity (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    periodicMonodromyMatrix v φ T *ᵥ (v (φ 0)).ofLp = (v (φ 0)).ofLp := by
  have hw : ∀ t, HasDerivAt (fun s ↦ v (φ s)) (fderiv ℝ v (φ t) (v (φ t))) t := fun t ↦
    ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.mem_domain t))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t)
  have hM : Continuous fun s ↦ fderiv ℝ v (φ s) :=
    (h.contDiffOn.continuousOn_fderiv_of_isOpen h.isOpen le_rfl).comp_continuous
      h.continuous h.mem_domain
  rw [periodicMonodromyMatrix_def,
    mulVec_variationalFundamentalMatrix h.continuous_euclideanJacobian,
    ← TauCeti.eq_dysonSeriesLeft_apply hM hw T, h.periodic.eq]

/-- The continuous linear operator associated to `periodicMonodromyMatrix v φ T` fixes `v (φ 0)`. -/
theorem toEuclideanCLM_monodromy_velocity (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) (v (φ 0)) = v (φ 0) := by
  ext i
  simp [Matrix.ofLp_toEuclideanCLM, h.monodromy_mulVec_velocity]

/-- `1` is always a root of the characteristic polynomial of the periodic monodromy matrix. -/
theorem isRoot_charpoly_one (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    Polynomial.IsRoot (periodicMonodromyMatrix v φ T).charpoly 1 := by
  let L := (Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T)).toLinearMap
  have hchar : (periodicMonodromyMatrix v φ T).charpoly = L.charpoly :=
    (Matrix.charpoly_toLin (periodicMonodromyMatrix v φ T)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).symm
  rw [hchar]
  have heig : Module.End.HasEigenvalue L 1 := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, h.velocity_ne_zero⟩
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact h.toEuclideanCLM_monodromy_velocity
  exact (Module.End.isRoot_of_hasEigenvalue heig).dvd (LinearMap.minpoly_dvd_charpoly L)

/-- The algebraic multiplicity of `1` in the monodromy characteristic polynomial is at least `1`. -/
theorem one_le_rootMultiplicity_one (h : IsNonconstantPeriodicOrbit v Ω φ T) :
    1 ≤ Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly :=
  (Polynomial.rootMultiplicity_pos (Matrix.charpoly_monic _).ne_zero).2 h.isRoot_charpoly_one

end IsNonconstantPeriodicOrbit

/-- `IsAutonomousPeriodicOrbit v Ω φ T` states that `φ` is a non-constant $T$-periodic trajectory
of minimal period $T > 0$ for a $C^1$ autonomous vector field `v` on an open set `Ω`. -/
def IsAutonomousPeriodicOrbit {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
    (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧ (∀ t ∈ Set.Ioo 0 T, φ t ≠ φ 0)

theorem isAutonomousPeriodicOrbit_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IsAutonomousPeriodicOrbit v Ω φ T =
      (IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
        (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T, φ t ≠ φ 0)) := by rfl

theorem isAutonomousPeriodicOrbit_iff {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ → EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    IsAutonomousPeriodicOrbit v Ω φ T ↔
      IsOpen Ω ∧ ContDiffOn ℝ 1 v Ω ∧ 0 < T ∧ Function.Periodic φ T ∧
        (∀ t, φ t ∈ Ω) ∧ (∀ t, HasDerivAt φ (v (φ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T, φ t ≠ φ 0) := Iff.rfl

namespace IsAutonomousPeriodicOrbit

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}

/-- The ambient domain `Ω` of an autonomous periodic orbit is open. -/
theorem isOpen (h : IsAutonomousPeriodicOrbit v Ω φ T) : IsOpen Ω := h.1

/-- The vector field `v` of an autonomous periodic orbit is $C^1$ on `Ω`. -/
theorem contDiffOn (h : IsAutonomousPeriodicOrbit v Ω φ T) : ContDiffOn ℝ 1 v Ω := h.2.1

/-- The minimal period `T` of an autonomous periodic orbit is strictly positive. -/
theorem period_pos (h : IsAutonomousPeriodicOrbit v Ω φ T) : 0 < T := h.2.2.1

/-- The trajectory `φ` is periodic with period `T`. -/
theorem periodic (h : IsAutonomousPeriodicOrbit v Ω φ T) : Function.Periodic φ T := h.2.2.2.1

/-- The trajectory `φ` lies inside `Ω` for all `t : ℝ`. -/
theorem mem_domain (h : IsAutonomousPeriodicOrbit v Ω φ T) (t : ℝ) : φ t ∈ Ω := h.2.2.2.2.1 t

/-- The trajectory `φ` solves the autonomous ODE `φ' t = v (φ t)` for all `t : ℝ`. -/
theorem hasDerivAt (h : IsAutonomousPeriodicOrbit v Ω φ T) (t : ℝ) :
    HasDerivAt φ (v (φ t)) t := h.2.2.2.2.2.1 t

/-- No interior time `t ∈ Ioo 0 T` returns `φ t` to the initial point `φ 0`. -/
theorem ne_zero_of_mem_Ioo (h : IsAutonomousPeriodicOrbit v Ω φ T) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) : φ t ≠ φ 0 := h.2.2.2.2.2.2 t ht

/-- An autonomous periodic orbit `φ` is continuous on `ℝ`. -/
theorem continuous (h : IsAutonomousPeriodicOrbit v Ω φ T) : Continuous φ :=
  continuous_iff_continuousAt.2 fun t ↦ (h.hasDerivAt t).continuousAt

/-- The initial velocity `v (φ 0)` of a genuine periodic orbit is nonzero. -/
theorem velocity_ne_zero (h : IsAutonomousPeriodicOrbit v Ω φ T) : v (φ 0) ≠ 0 := by
  intro hv0
  obtain ⟨K, U₀, hU₀, hlip⟩ :=
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (h.mem_domain 0))).exists_lipschitzOnWith
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU₀
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 h.continuous.continuousAt r hr
  set τ := min (T / 2) (δ / 2)
  have hτ_pos : 0 < τ := lt_min (half_pos h.period_pos) (half_pos hδ)
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ v x)
    (s := fun _ ↦ Metric.ball (φ 0) r) (K := K) (a := 0) (b := τ) (f := φ) (g := fun _ ↦ φ 0)
    (fun _ _ ↦ hlip.mono hrU) h.continuous.continuousOn
    (fun t _ ↦ (h.hasDerivAt t).hasDerivWithinAt)
    (fun t ht ↦ hδ_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))))
    continuousOn_const
    (fun t _ ↦ by simpa [hv0] using (hasDerivAt_const t (φ 0)).hasDerivWithinAt)
    (fun _ _ ↦ Metric.mem_ball_self hr) rfl
  exact h.ne_zero_of_mem_Ioo ⟨hτ_pos, (min_le_left _ _).trans_lt (half_lt_self h.period_pos)⟩
    (heq ⟨hτ_pos.le, le_rfl⟩)

/-- Every autonomous periodic orbit of minimal period `T > 0` is a nonconstant `T`-periodic
orbit. -/
theorem isNonconstantPeriodicOrbit (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    IsNonconstantPeriodicOrbit v Ω φ T :=
  ⟨h.isOpen, h.contDiffOn, h.period_pos, h.periodic, h.mem_domain, h.hasDerivAt, h.velocity_ne_zero⟩

/-- The full orbit image `Set.range φ` coincides with the compact-interval image `φ '' Icc 0 T`. -/
theorem range_eq_image_Icc (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    Set.range φ = φ '' Set.Icc 0 T :=
  h.isNonconstantPeriodicOrbit.range_eq_image_Icc

/-- The Euclidean Jacobian `s ↦ euclideanJacobian v (φ s)` is continuous along `φ`. -/
theorem continuous_euclideanJacobian (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    Continuous fun s ↦ euclideanJacobian v (φ s) :=
  h.isNonconstantPeriodicOrbit.continuous_euclideanJacobian

/-- Differentiating `φ' t = v (φ t)` shows that `v (φ 0)` is fixed by the monodromy matrix. -/
theorem monodromy_mulVec_velocity (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    periodicMonodromyMatrix v φ T *ᵥ (v (φ 0)).ofLp = (v (φ 0)).ofLp :=
  h.isNonconstantPeriodicOrbit.monodromy_mulVec_velocity

/-- The continuous linear operator associated to `periodicMonodromyMatrix v φ T` fixes `v (φ 0)`. -/
theorem toEuclideanCLM_monodromy_velocity (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) (v (φ 0)) = v (φ 0) :=
  h.isNonconstantPeriodicOrbit.toEuclideanCLM_monodromy_velocity

/-- `1` is always a root of the characteristic polynomial of the periodic monodromy matrix. -/
theorem isRoot_charpoly_one (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    Polynomial.IsRoot (periodicMonodromyMatrix v φ T).charpoly 1 :=
  h.isNonconstantPeriodicOrbit.isRoot_charpoly_one

/-- The algebraic multiplicity of `1` in the monodromy characteristic polynomial is at least `1`. -/
theorem one_le_rootMultiplicity_one (h : IsAutonomousPeriodicOrbit v Ω φ T) :
    1 ≤ Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly :=
  h.isNonconstantPeriodicOrbit.one_le_rootMultiplicity_one

end IsAutonomousPeriodicOrbit

/-- `IsC1FirstIntegralOn v U H` states that `H` is a $C^1$ function on the open set `U` whose
directional derivative along `v` vanishes identically on `U`. -/
def IsC1FirstIntegralOn {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, fderiv ℝ H x (v x) = 0

theorem isC1FirstIntegralOn_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1FirstIntegralOn v U H =
      (IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, fderiv ℝ H x (v x) = 0) := by rfl

theorem isC1FirstIntegralOn_iff {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1FirstIntegralOn v U H ↔
      IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, fderiv ℝ H x (v x) = 0 := Iff.rfl

/-- Characterization of `IsC1FirstIntegralOn` via orthogonality of `gradient H x` and `v x`. -/
theorem isC1FirstIntegralOn_iff_inner_gradient {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsC1FirstIntegralOn v U H ↔
      IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, inner ℝ (gradient H x) (v x) = 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]

/-- The Euclidean gradient of a $C^1$ first integral `H` is orthogonal to `v` at every `x ∈ U`. -/
theorem IsC1FirstIntegralOn.inner_gradient_eq_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsC1FirstIntegralOn v U H) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    inner ℝ (gradient H x) (v x) = 0 :=
  ((isC1FirstIntegralOn_iff_inner_gradient v U H).1 hH).2.2 x hx

/-- A $C^1$ first integral is constant along any integral curve staying inside `U` on `[a, b]`. -/
theorem eq_of_isC1FirstIntegralOn {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hH : IsC1FirstIntegralOn v U H) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : ∀ t ∈ Set.Icc a b, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Set.Icc a b) t) :
    H (γ b) = H (γ a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rfl
  have hcomp : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (H ∘ γ) 0 (Set.Icc a b) t := fun t ht ↦
    (((hH.2.1.contDiffAt (hH.1.mem_nhds (hγ t ht).1)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2).congr_deriv
      (hH.2.2 (γ t) (hγ t ht).1)
  exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hcomp t ht).hasFDerivWithinAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hcomp t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt t ht)]
      ext; simp)
    (right_mem_Icc.2 hab) (left_mem_Icc.2 hab)

/-! ### Section 2: Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion -/

/-- Linear-algebraic core of Poincaré's non-integrability criterion: if `u ≠ 0` is fixed by an
endomorphism `L` on a finite-dimensional real vector space `E`, `1` has algebraic multiplicity `1`
in `L.charpoly`, and a linear form `α : E →ₗ[ℝ] ℝ` is `L`-invariant and vanishes on `u`, then
`α = 0`. -/
theorem linearForm_eq_zero_of_comp_eq_of_rootMultiplicity_one
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {L : E →ₗ[ℝ] E} {u : E} (hu : u ≠ 0) (hLu : L u = u)
    (hmult : Polynomial.rootMultiplicity 1 L.charpoly = 1)
    {α : E →ₗ[ℝ] ℝ} (hαL : α.comp L = α) (hαu : α u = 0) :
    α = 0 := by
  obtain ⟨q, hq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    L.charpoly (LinearMap.charpoly_monic L).ne_zero 1
  rw [hmult, pow_one, map_one] at hq
  have hq1 : q.eval 1 ≠ 0 := fun h0 ↦
    hndvd (by simpa only [map_one] using Polynomial.dvd_iff_isRoot.2 h0)
  obtain ⟨r, hr⟩ : X - 1 ∣ q - C (q.eval 1) := by
    simpa only [map_one] using Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := 1)
  have hqr : q = C (q.eval 1) + (X - 1) * r := by
    calc q = C (q.eval 1) + (q - C (q.eval 1)) := by ring
      _ = C (q.eval 1) + (X - 1) * r := by rw [hr]
  have hspan_le : Submodule.span ℝ ({u} : Set E) ≤ Module.End.eigenspace L 1 :=
    (Submodule.span_singleton_le_iff_mem u _).2
      (Module.End.mem_eigenspace_iff.2 (by simpa using hLu))
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E)) = 1 :=
    finrank_span_singleton hu
  have heig_eq : Submodule.span ℝ ({u} : Set E) = Module.End.eigenspace L 1 :=
    Submodule.eq_of_le_of_finrank_eq hspan_le
      (le_antisymm (Submodule.finrank_mono hspan_le)
        ((LinearMap.finrank_eigenspace_le L 1).trans_eq (hmult.trans hfin_span.symm)))
  ext z
  simp only [LinearMap.zero_apply]
  have hCH : (aeval L L.charpoly) z = 0 := by
    rw [LinearMap.aeval_self_charpoly L, LinearMap.zero_apply]
  have hqz_mem : (aeval L q) z ∈ Module.End.eigenspace L 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul, ← sub_eq_zero]
    have hmul : (aeval L ((X - 1) * q)) z = 0 := hq ▸ hCH
    simpa only [map_mul, map_sub, map_one, aeval_X, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self] using hmul
  rw [← heig_eq, Submodule.mem_span_singleton] at hqz_mem
  obtain ⟨c, hc⟩ := hqz_mem
  have hexp : q.eval 1 • z = (aeval L q) z - (L ((aeval L r) z) - (aeval L r) z) := by
    have := congrArg (fun T : E →ₗ[ℝ] E ↦ T z) (congrArg (aeval L) hqr)
    simp only [map_add, map_mul, map_sub, map_one, aeval_C, aeval_X,
      Module.algebraMap_end_apply, LinearMap.add_apply, mul_apply_eq_comp,
      LinearMap.sub_apply, one_apply_eq_self] at this
    rw [this]; abel
  have hα_smul : q.eval 1 * α z = 0 := by
    have := congrArg α hexp
    rw [map_smul, smul_eq_mul, map_sub, ← hc, map_smul, hαu, smul_zero, map_sub,
      ← LinearMap.comp_apply, hαL, sub_self, sub_zero] at this
    exact this
  exact (mul_eq_zero.1 hα_smul).resolve_left hq1

/-- Smooth compactly supported vector-field cutoff on a finite-dimensional real normed space. -/
theorem exists_lipschitz_contDiff_cutoff_on_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K W : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {f : E → F} (hf : ContDiffOn ℝ 1 f W) :
    ∃ (V : Set E) (g : E → F) (L : ℝ≥0),
      IsOpen V ∧ K ⊆ V ∧ V ⊆ W ∧ ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ ∀ x ∈ V, g x = f x := by
  classical
  have hball : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (x : E) (2 * r) ⊆ W := fun x ↦ by
    obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.1 hW x.1 (hKW x.2)
    exact ⟨R / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hRW⟩
  choose r hr_pos hr_sub using hball
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball (x : E) (r x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩)
  let b : ∀ i : K, ContDiffBump (i : E) := fun i ↦
    ⟨r i, 2 * r i, hr_pos i, by linarith [hr_pos i]⟩
  have hprod_smooth : ∀ u : Finset K, ContDiff ℝ 1 (fun y ↦ ∏ i ∈ u, (1 - b i y)) := fun u ↦ by
    induction u using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (contDiff_const.sub ((b a).contDiff (n := 1))).mul ih
  let χ : E → ℝ := fun y ↦ 1 - ∏ i ∈ s, (1 - b i y)
  have hχ_smooth : ContDiff ℝ 1 χ := contDiff_const.sub (hprod_smooth s)
  let Cset : Set E := ⋃ i ∈ s, Metric.closedBall (i : E) (2 * r i)
  have hC_compact : IsCompact Cset :=
    s.isCompact_biUnion fun i _ ↦ isCompact_closedBall (i : E) (2 * r i)
  have hχ_zero_outside : ∀ y, y ∉ Cset → χ y = 0 := fun y hy ↦ by
    have hprod : ∏ i ∈ s, (1 - b i y) = 1 := Finset.prod_eq_one fun i hi ↦ by
      have hy_not : y ∉ Metric.closedBall (i : E) (2 * r i) := fun hm ↦ hy (mem_biUnion hi hm)
      rw [Metric.mem_closedBall, not_le] at hy_not
      rw [(b i).zero_of_le_dist hy_not.le, sub_zero]
    simp [χ, hprod]
  have htsupp_χ : tsupport χ ⊆ Cset :=
    closure_minimal (fun y hy ↦ Classical.byContradiction fun hnot ↦ hy (hχ_zero_outside y hnot))
      hC_compact.isClosed
  let V : Set E := ⋃ i ∈ s, Metric.ball (i : E) (r i)
  have hχ_one : ∀ y ∈ V, χ y = 1 := fun y hy ↦ by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    have hzero : ∏ j ∈ s, (1 - b j y) = 0 := Finset.prod_eq_zero hi
      (by rw [(b i).one_of_mem_closedBall (Metric.ball_subset_closedBall hyi), sub_self])
    simp [χ, hzero]
  let g : E → F := fun y ↦ χ y • f y
  have hg_smooth : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ W
    · exact hχ_smooth.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds hy))
    · have hy_not : y ∉ tsupport χ :=
        fun hm ↦ hy ((iUnion₂_subset fun i _ ↦ hr_sub i) (htsupp_χ hm))
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy_not] with z hz
      simp [g, image_eq_zero_of_notMem_tsupport hz]
  have hg_supp : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hC_compact fun y hy ↦
      Classical.byContradiction fun hnot ↦ hy (by simp [g, hχ_zero_outside y hnot])
  obtain ⟨L, hL⟩ := hg_smooth.lipschitzWith_of_hasCompactSupport hg_supp one_ne_zero
  exact ⟨V, g, L, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, hs_cov,
    iUnion₂_subset fun i _ ↦ (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [hr_pos i]))).trans (hr_sub i),
    hg_smooth, hL, fun y hy ↦ by simp [g, hχ_one y hy]⟩

/-- Two left Dyson series agree at `T ≥ 0` whenever their continuous generator paths agree on
`Icc 0 T`. -/
theorem dysonSeriesLeft_eq_of_eqOn_Icc {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {M₁ M₂ : ℝ → B} (hM₁ : Continuous M₁) (hM₂ : Continuous M₂)
    {T : ℝ} (hT : 0 ≤ T) (heq : ∀ s ∈ Set.Icc 0 T, M₁ s = M₂ s) :
    TauCeti.dysonSeriesLeft M₁ T = TauCeti.dysonSeriesLeft M₂ T := by
  let Kbound : ℝ≥0 := sSup ((fun r ↦ ‖M₂ r‖₊) '' Set.Icc 0 T)
  have hlip : ∀ s ∈ Set.Ico 0 T, LipschitzOnWith Kbound (fun X ↦ M₂ s * X) Set.univ := by
    intro s hs
    have hle : ‖M₂ s‖₊ ≤ Kbound :=
      le_csSup (isCompact_Icc.image hM₂.nnNorm).bddAbove ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
    refine (LipschitzWith.of_dist_le_mul fun A C ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm, ← mul_sub, dist_eq_norm]
    exact (norm_mul_le (M₂ s) (A - C)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hle) (norm_nonneg _))
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun s X ↦ M₂ s * X) (s := fun _ ↦ Set.univ) (K := Kbound) (a := 0) (b := T)
    (f := TauCeti.dysonSeriesLeft M₁) (g := TauCeti.dysonSeriesLeft M₂)
    hlip (TauCeti.continuous_dysonSeriesLeft hM₁).continuousOn
    (fun s hs ↦ by
      have hd := TauCeti.hasDerivAt_dysonSeriesLeft hM₁ s
      rw [heq s ⟨hs.1, hs.2.le⟩] at hd; exact hd.hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) (TauCeti.continuous_dysonSeriesLeft hM₂).continuousOn
    (fun s _ ↦ (TauCeti.hasDerivAt_dysonSeriesLeft hM₂ s).hasDerivWithinAt)
    (fun _ _ ↦ mem_univ _) (by simp) ⟨hT, le_rfl⟩

/-- If `v_cut` is a globally $C^1$, `L`-Lipschitz cutoff agreeing with `v` on an open neighborhood
`V` of `φ '' Icc 0 T` for a nonconstant periodic orbit `φ`, then its flow agrees with `φ` on
`[0, T]` and its time-`T` derivative at `φ 0` has matrix `periodicMonodromyMatrix v φ T`. -/
theorem fderiv_flowOfLipschitz_cutoff_eq_monodromy_of_isNonconstantPeriodicOrbit {n : ℕ}
    {v v_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {Llip : ℝ≥0} (hφ : IsNonconstantPeriodicOrbit v Ω φ T)
    (hV_open : IsOpen V) (hKV : φ '' Set.Icc 0 T ⊆ V)
    (hv_smooth : ContDiff ℝ 1 v_cut) (hv_lip : LipschitzWith Llip v_cut)
    (hv_eq : ∀ x ∈ V, v_cut x = v x) :
    (∀ t ∈ Set.Icc 0 T, φ t = TauCeti.flowOfLipschitz v_cut hv_lip t (φ 0)) ∧
      fderiv ℝ (TauCeti.flowOfLipschitz v_cut hv_lip T) (φ 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) := by
  let Ψ := TauCeti.flowOfLipschitz v_cut hv_lip
  have hφ_eq_Ψ : ∀ t ∈ Set.Icc 0 T, φ t = Ψ t (φ 0) := fun t ht ↦
    TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv_lip
      (fun s hs ↦ by
        beta_reduce
        rw [hv_eq (φ s) (hKV ⟨s, hs, rfl⟩)]
        exact (hφ.hasDerivAt s).hasDerivWithinAt)
      (by rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)
  refine ⟨hφ_eq_Ψ, ?_⟩
  have hM₁ : Continuous fun s ↦ fderiv ℝ v_cut (Ψ s (φ 0)) :=
    (hv_smooth.continuous_fderiv one_ne_zero).comp (Ψ.continuous continuous_id continuous_const)
  have hM₂ : Continuous fun s ↦ fderiv ℝ v (φ s) :=
    (hφ.contDiffOn.continuousOn_fderiv_of_isOpen hφ.isOpen le_rfl).comp_continuous
      hφ.continuous hφ.mem_domain
  have hprop_Ψ : fderiv ℝ (Ψ T) (φ 0) =
      TauCeti.dysonSeriesLeft (fun s ↦ fderiv ℝ v_cut (Ψ s (φ 0))) T := by
    have h0 : fderiv ℝ (Ψ 0) (φ 0) = 1 := by
      have : Ψ 0 = id := funext (Flow.map_zero_apply Ψ)
      rw [this, fderiv_id]; rfl
    have heq := TauCeti.eq_dysonSeriesLeft_mul hM₁
      (fun s ↦ TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv_lip hv_smooth (φ 0) s) T
    rwa [h0, mul_one] at heq
  have hdyson := dysonSeriesLeft_eq_of_eqOn_Icc hM₁ hM₂ hφ.period_pos.le fun s hs ↦ by
    rw [← hφ_eq_Ψ s hs]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hV_open.mem_nhds (hKV ⟨s, hs, rfl⟩)] with z hz using hv_eq z hz
  rw [hprop_Ψ, hdyson, periodicMonodromyMatrix_def,
    toEuclideanCLM_variationalFundamentalMatrix hφ.continuous_euclideanJacobian]

/-- If `v_cut` is a globally $C^1$, `L`-Lipschitz cutoff agreeing with `v` on an open neighborhood
`V` of `φ '' Icc 0 T`, then its flow agrees with `φ` on `[0, T]` and its time-`T` derivative at
`φ 0` has matrix `periodicMonodromyMatrix v φ T`. -/
theorem fderiv_flowOfLipschitz_cutoff_eq_monodromy {n : ℕ}
    {v v_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {Llip : ℝ≥0} (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hV_open : IsOpen V) (hKV : φ '' Set.Icc 0 T ⊆ V)
    (hv_smooth : ContDiff ℝ 1 v_cut) (hv_lip : LipschitzWith Llip v_cut)
    (hv_eq : ∀ x ∈ V, v_cut x = v x) :
    (∀ t ∈ Set.Icc 0 T, φ t = TauCeti.flowOfLipschitz v_cut hv_lip t (φ 0)) ∧
      fderiv ℝ (TauCeti.flowOfLipschitz v_cut hv_lip T) (φ 0) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) :=
  fderiv_flowOfLipschitz_cutoff_eq_monodromy_of_isNonconstantPeriodicOrbit
    hφ.isNonconstantPeriodicOrbit hV_open hKV hv_smooth hv_lip hv_eq

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Theorem** (full orbitwise vanishing on
`φ '' Icc 0 T` for any nonconstant periodic orbit): if `φ` is a nonconstant $T$-periodic orbit
whose monodromy characteristic polynomial has algebraic multiplicity `1` at `1`, then every $C^1$
first integral `H` on an open neighborhood `U` of `φ '' Icc 0 T` has vanishing Fréchet derivative
and Euclidean gradient at `φ t` for all `t : ℝ`. -/
theorem fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsNonconstantPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1)
    (hKU : φ '' Set.Icc 0 T ⊆ U) (hH : IsC1FirstIntegralOn v U H) :
    ∀ t : ℝ, fderiv ℝ H (φ t) = 0 ∧ gradient H (φ t) = 0 := by
  have hKW : φ '' Set.Icc 0 T ⊆ Ω ∩ U := subset_inter
    (by rintro _ ⟨t, _, rfl⟩; exact hφ.mem_domain t) hKU
  obtain ⟨V, v_cut, Llip, hV_open, hKV, hVW, hv_smooth, hv_lip, hv_eq⟩ :=
    exists_lipschitz_contDiff_cutoff_on_compact (isCompact_Icc.image hφ.continuous)
      (hφ.isOpen.inter hH.1) hKW (hφ.contDiffOn.mono inter_subset_left)
  obtain ⟨hφ_eq_Ψ, hΨT_monodromy⟩ :=
    fderiv_flowOfLipschitz_cutoff_eq_monodromy_of_isNonconstantPeriodicOrbit hφ hV_open hKV
      hv_smooth hv_lip hv_eq
  let Ψ := TauCeti.flowOfLipschitz v_cut hv_lip
  set x₀ := φ 0
  have hx₀_K : x₀ ∈ φ '' Set.Icc 0 T := ⟨0, ⟨le_rfl, hφ.period_pos.le⟩, rfl⟩
  have hev_V : ∀ᶠ y in 𝓝 x₀, ∀ t ∈ Set.Icc 0 T, Ψ t y ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ Ψ z.2 z.1 :=
      Ψ.continuous continuous_snd continuous_fst
    have hmem : Ψ t x₀ ∈ V := by rw [← hφ_eq_Ψ t ht]; exact hKV ⟨t, ht, rfl⟩
    exact hc.continuousAt.eventually (hV_open.mem_nhds hmem)
  have hcomp_eq : ∀ s ∈ Set.Icc 0 T,
      (fderiv ℝ H (φ s)).comp (fderiv ℝ (Ψ s) x₀) = fderiv ℝ H x₀ := fun s hs ↦ by
    have hev_Hs : (fun y ↦ H (Ψ s y)) =ᶠ[𝓝 x₀] H := by
      filter_upwards [hev_V] with y hy
      refine (eq_of_isC1FirstIntegralOn hH hs.1 fun r hr ↦
        ⟨(hVW (hy r ⟨hr.1, hr.2.trans hs.2⟩)).2, ?_⟩).trans (by simp [Flow.map_zero_apply])
      rw [← hv_eq (Ψ r y) (hy r ⟨hr.1, hr.2.trans hs.2⟩)]
      exact (TauCeti.hasDerivAt_flowOfLipschitz hv_lip y r).hasDerivWithinAt
    have hx₀_diff : DifferentiableAt ℝ H x₀ :=
      (hH.2.1.contDiffAt (hH.1.mem_nhds (hKU hx₀_K))).differentiableAt one_ne_zero
    have hφs_diff : DifferentiableAt ℝ H (φ s) :=
      (hH.2.1.contDiffAt (hH.1.mem_nhds (hKU ⟨s, hs, rfl⟩))).differentiableAt one_ne_zero
    have hΨs_diff : DifferentiableAt ℝ (Ψ s) x₀ :=
      TauCeti.differentiable_flowOfLipschitz_apply hv_lip hv_smooth s x₀
    have hcomp_d : HasFDerivAt (H ∘ Ψ s)
        ((fderiv ℝ H (φ s)).comp (fderiv ℝ (Ψ s) x₀)) x₀ := by
      have h1 : HasFDerivAt H (fderiv ℝ H (φ s)) (Ψ s x₀) := by
        rw [← hφ_eq_Ψ s hs]; exact hφs_diff.hasFDerivAt
      exact h1.comp x₀ hΨs_diff.hasFDerivAt
    exact hcomp_d.unique (hx₀_diff.hasFDerivAt.congr_of_eventuallyEq hev_Hs)
  have hα_inv_clm : (fderiv ℝ H x₀).comp (fderiv ℝ (Ψ T) x₀) = fderiv ℝ H x₀ := by
    have hT := hcomp_eq T ⟨hφ.period_pos.le, le_rfl⟩
    rwa [hφ.periodic.eq] at hT
  let L_end : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T)).toLinearMap
  have hchar_L : L_end.charpoly = (periodicMonodromyMatrix v φ T).charpoly :=
    Matrix.charpoly_toLin (periodicMonodromyMatrix v φ T)
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let α : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (fderiv ℝ H x₀).toLinearMap
  have hαL : α.comp L_end = α := by
    ext w
    have h1 := congrArg (fun S : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ S w) hα_inv_clm
    have hΨT_m : fderiv ℝ (Ψ T) x₀ =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (periodicMonodromyMatrix v φ T) := hΨT_monodromy
    simpa [α, L_end, hΨT_m] using h1
  have hα_zero : α = 0 :=
    linearForm_eq_zero_of_comp_eq_of_rootMultiplicity_one hφ.velocity_ne_zero
      hφ.toEuclideanCLM_monodromy_velocity (hchar_L.symm ▸ hmult) hαL (hH.2.2 x₀ (hKU hx₀_K))
  have hfderiv_x₀ : fderiv ℝ H x₀ = 0 :=
    ContinuousLinearMap.ext fun w ↦
      congrArg (fun β : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ ↦ β w) hα_zero
  have hfderiv_Icc : ∀ s ∈ Set.Icc 0 T, fderiv ℝ H (φ s) = 0 := fun s hs ↦ by
    have hcs : (fderiv ℝ H (φ s)).comp (fderiv ℝ (Ψ s) x₀) = 0 :=
      (hcomp_eq s hs).trans hfderiv_x₀
    have hs_neg : DifferentiableAt ℝ (Ψ (-s)) (Ψ s x₀) :=
      TauCeti.differentiable_flowOfLipschitz_apply hv_lip hv_smooth (-s) (Ψ s x₀)
    have hs_pos : DifferentiableAt ℝ (Ψ s) x₀ :=
      TauCeti.differentiable_flowOfLipschitz_apply hv_lip hv_smooth s x₀
    have hinv := Flow.fderiv_comp_neg (ϕ := Ψ) hs_neg hs_pos
    calc fderiv ℝ H (φ s)
        = (fderiv ℝ H (φ s)).comp (ContinuousLinearMap.id ℝ _) := rfl
      _ = (fderiv ℝ H (φ s)).comp ((fderiv ℝ (Ψ s) x₀).comp (fderiv ℝ (Ψ (-s)) (Ψ s x₀))) := by
          rw [hinv]
      _ = ((fderiv ℝ H (φ s)).comp (fderiv ℝ (Ψ s) x₀)).comp (fderiv ℝ (Ψ (-s)) (Ψ s x₀)) := rfl
      _ = 0 := by rw [hcs, ContinuousLinearMap.zero_comp]
  intro t
  let k : ℤ := ⌊t / T⌋
  have h0 : 0 ≤ t - k * T := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hφ.period_pos.le
    rw [div_mul_cancel₀ _ hφ.period_pos.ne'] at this; linarith
  have h1 : t - k * T ≤ T := by
    have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hφ.period_pos
    rw [div_mul_cancel₀ _ hφ.period_pos.ne'] at this; linarith
  have hfd : fderiv ℝ H (φ t) = 0 := by
    rw [← hφ.periodic.sub_int_mul_eq k]
    exact hfderiv_Icc (t - k * T) ⟨h0, h1⟩
  exact ⟨hfd, by rw [gradient, hfd, map_zero]⟩

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Theorem** (`Set.range φ` form for any
nonconstant periodic orbit): every $C^1$ first integral `H` on an open neighborhood `U` of
`Set.range φ` has vanishing Fréchet derivative and Euclidean gradient along `φ`. -/
theorem fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_range_of_rootMultiplicity_one
    {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsNonconstantPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1)
    (hU : Set.range φ ⊆ U) (hH : IsC1FirstIntegralOn v U H) :
    ∀ t : ℝ, fderiv ℝ H (φ t) = 0 ∧ gradient H (φ t) = 0 :=
  fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_of_rootMultiplicity_one hφ hmult
    ((image_subset_range _ _).trans hU) hH

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Theorem** (full orbitwise vanishing for an
autonomous periodic orbit of minimal period `T > 0`). -/
theorem fderiv_and_gradient_eq_zero_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1)
    (hKU : φ '' Set.Icc 0 T ⊆ U) (hH : IsC1FirstIntegralOn v U H) :
    ∀ t : ℝ, fderiv ℝ H (φ t) = 0 ∧ gradient H (φ t) = 0 :=
  fderiv_and_gradient_eq_zero_of_isNonconstantPeriodicOrbit_of_rootMultiplicity_one
    hφ.isNonconstantPeriodicOrbit hmult hKU hH

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion** (pointwise gradient obstruction):
if `φ` is an autonomous periodic orbit whose monodromy characteristic polynomial has algebraic
multiplicity `1` at `1`, no $C^1$ first integral on a neighborhood of `Set.range φ` can have a
nonzero gradient at any point of `Set.range φ`. -/
theorem not_exists_gradient_ne_zero_mem_range_isC1FirstIntegralOn_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1) :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ),
        Set.range φ ⊆ U ∧ IsC1FirstIntegralOn v U H ∧
          ∃ x ∈ Set.range φ, gradient H x ≠ 0 := by
  rintro ⟨U, H, hU, hH, _, ⟨t, rfl⟩, hne⟩
  exact hne (fderiv_and_gradient_eq_zero_of_rootMultiplicity_one hφ hmult
    ((image_subset_range _ _).trans hU) hH t).2

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion** (Fréchet-derivative form):
if `φ` is an autonomous periodic orbit of minimal period `T > 0` whose monodromy characteristic
polynomial has algebraic multiplicity `1` at `1`, then there is no $C^1$ first integral `H` on an
open neighborhood `U` of `φ '' Icc 0 T` with `fderiv ℝ H x ≠ 0` along the orbit. -/
theorem not_exists_fderiv_ne_zero_isC1FirstIntegralOn_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1) :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ),
        φ '' Set.Icc 0 T ⊆ U ∧ IsC1FirstIntegralOn v U H ∧
          ∀ x ∈ φ '' Set.Icc 0 T, fderiv ℝ H x ≠ 0 := by
  rintro ⟨U, H, hKU, hH, hreg⟩
  exact hreg (φ 0) ⟨0, ⟨le_rfl, hφ.period_pos.le⟩, rfl⟩
    (fderiv_and_gradient_eq_zero_of_rootMultiplicity_one hφ hmult hKU hH 0).1

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion**
(gradient form on `φ '' Icc 0 T`). -/
theorem not_exists_regular_isC1FirstIntegralOn_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1) :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ),
        φ '' Set.Icc 0 T ⊆ U ∧ IsC1FirstIntegralOn v U H ∧
          ∀ x ∈ φ '' Set.Icc 0 T, gradient H x ≠ 0 := by
  rintro ⟨U, H, hKU, hH, hgrad⟩
  exact hgrad (φ 0) ⟨0, ⟨le_rfl, hφ.period_pos.le⟩, rfl⟩
    (fderiv_and_gradient_eq_zero_of_rootMultiplicity_one hφ hmult hKU hH 0).2

/-- **Poincaré–Llibre–Valls $C^1$ Non-Integrability Criterion** (`Set.range φ` form). -/
theorem not_exists_regular_isC1FirstIntegralOn_range_of_rootMultiplicity_one {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {φ : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    (hφ : IsAutonomousPeriodicOrbit v Ω φ T)
    (hmult : Polynomial.rootMultiplicity 1 (periodicMonodromyMatrix v φ T).charpoly = 1) :
    ¬ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (H : EuclideanSpace ℝ (Fin n) → ℝ),
        Set.range φ ⊆ U ∧ IsC1FirstIntegralOn v U H ∧
          ∀ x ∈ Set.range φ, gradient H x ≠ 0 := by
  rw [hφ.range_eq_image_Icc]
  exact not_exists_regular_isC1FirstIntegralOn_of_rootMultiplicity_one hφ hmult

/-- At any nondegenerate equilibrium `x₀` (`v x₀ = 0`, `(euclideanJacobian v x₀).det ≠ 0`),
every $C^1$ first integral `H` has vanishing gradient `gradient H x₀ = 0`. -/
theorem gradient_eq_zero_of_isC1FirstIntegralOn_of_det_jacobian_ne_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hv₀ : v x₀ = 0) (hx₀ : x₀ ∈ U) (hH : IsC1FirstIntegralOn v U H)
    (hv : ContDiffAt ℝ 1 v x₀) (hdet : (euclideanJacobian v x₀).det ≠ 0) :
    gradient H x₀ = 0 := by
  have hcomp_zero : ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ H x₀ (fderiv ℝ v x₀ w) = 0 := by
    intro w
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₀ + t • w
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hray : HasDerivAt (v ∘ γ) (fderiv ℝ v x₀ w) 0 :=
      (hv.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0
        (by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀) hγ0.symm
    have hdiff_quot : Tendsto (fun t : ℝ ↦ t⁻¹ • v (γ t)) (𝓝[≠] 0) (𝓝 (fderiv ℝ v x₀ w)) := by
      simpa [Function.comp_def, hγ0, hv₀, sub_zero] using hasDerivAt_iff_tendsto_slope_zero.1 hray
    have hH_ray : Tendsto (fun t : ℝ ↦ fderiv ℝ H (γ t)) (𝓝[≠] 0) (𝓝 (fderiv ℝ H x₀)) :=
      (((hH.2.1.continuousOn_fderiv_of_isOpen hH.1 le_rfl).continuousAt
        (hH.1.mem_nhds hx₀)).tendsto.comp (hγ0 ▸ hγ_cont.tendsto 0)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ fderiv ℝ H (γ t) (t⁻¹ • v (γ t)))
        (𝓝[≠] 0) (𝓝 (fderiv ℝ H x₀ (fderiv ℝ v x₀ w))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto
        (fderiv ℝ H x₀, fderiv ℝ v x₀ w)).comp (hH_ray.prodMk_nhds hdiff_quot)
    have hev_zero : (fun t : ℝ ↦ fderiv ℝ H (γ t) (t⁻¹ • v (γ t))) =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [nhdsWithin_le_nhds
        (hγ_cont.continuousAt.eventually (hγ0.symm ▸ hH.1.mem_nhds hx₀))] with t ht
      rw [map_smul, hH.2.2 _ ht, smul_zero, Pi.zero_apply]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev_zero.symm)
  have hinj : Function.Injective (fderiv ℝ v x₀).toLinearMap := fun a b hab ↦
    WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_det_ne_zero hdet (by
      rw [mulVec_euclideanJacobian, mulVec_euclideanJacobian]; exact congrArg WithLp.ofLp hab))
  have hfd_zero : fderiv ℝ H x₀ = 0 := by
    ext y
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 hinj y
    exact hcomp_zero w
  rw [gradient, hfd_zero, map_zero]


end PaperLib.Dynamics

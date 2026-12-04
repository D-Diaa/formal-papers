module

public import PaperLib.Dynamics.RigidBody.FrameMotion
public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import TauCeti.Analysis.Matrix.Normed

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Discrete Euler–Poincaré Variational Integrators and Lie-Group Retractions

Discrete Lie-group variational mechanics via matrix retractions, right-trivialized tangent maps,
discrete kinematic variations, and the Bou-Rabee–Marsden discrete Lie–Poisson equations in Lean
with standard axioms:

1. **Matrix Lie-group retractions and right-trivialized differentials**:
   `PaperLib.Dynamics.IsMatrixRetractionOn`, `PaperLib.Dynamics.IsSymmetricRetractionOn`,
   `PaperLib.Dynamics.matrixRightTrivDiff`, `PaperLib.Dynamics.matrixRightTrivDiffCLM`,
   `PaperLib.Dynamics.HasMatrixRightTrivDiffAt`, and
   `PaperLib.Dynamics.HasMatrixRightTrivDiffOn`, together with
   identity normalization `dR_0 = id`, right-translation recovery `dR_ξ(η) R(ξ) = D R(ξ)(η)`,
   and local Neumann invertibility near `0`.
2. **Symmetric retraction adjoint identity**: for any locally symmetric retraction satisfying
   `R(z) R(-z) = 1` near `ξ`, `dR_ξ(η) = R(ξ) dR_{-ξ}(η) R(ξ)⁻¹`, hence
   `dRet ξ η = Ad (Ret ξ) (dRet (-ξ) η)` and `(dRet (-ξ))⁻¹ = (dRet ξ)⁻¹ ∘ Ad_{Ret ξ}`.
3. **Discrete kinematic variations and Bou-Rabee–Marsden discrete Lie–Poisson equivalence**:
   the discrete kinematic variation formula
   `h • δω = -(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁`, discrete reduced action
   `PaperLib.Dynamics.discreteReducedAction`, discrete Lie–Poisson momentum-update predicate
   `PaperLib.Dynamics.IsDiscreteLiePoisson`, discrete Hamilton–Pontryagin / Euler–Poincaré
   variational equivalence (`↔`) under fixed-endpoint variations, and existence and uniqueness of
   group reconstruction `PaperLib.Dynamics.discreteReconstruct`.
4. **Non-abelian `SO(3)` exponential and abelian instantiations with sharpness witnesses**:
   instantiation of `PaperLib.Dynamics.IsMatrixRetractionOn`,
   `PaperLib.Dynamics.IsSymmetricRetractionOn`, and the
   right-trivialized differential / adjoint identity on `SO(3)` via
   `x ↦ NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)`, forward-Euler non-symmetric sharpness
   witness, and abelian vector-space momentum conservation with constant-velocity positive and
   spike negative witnesses.

## Main declarations

- Retractions and right-trivialized differentials:
  `PaperLib.Dynamics.IsMatrixRetractionOn`, `PaperLib.Dynamics.IsSymmetricRetractionOn`,
  `PaperLib.Dynamics.matrixRightTrivDiff`, `PaperLib.Dynamics.matrixRightTrivDiffCLM`,
  `PaperLib.Dynamics.matrixRightTrivDiff_zero`, `PaperLib.Dynamics.matrixRightTrivDiff_mul_self`,
  `PaperLib.Dynamics.HasMatrixRightTrivDiffAt`, `PaperLib.Dynamics.HasMatrixRightTrivDiffOn`,
  `PaperLib.Dynamics.dRet_zero_eq_id`,
  `PaperLib.Dynamics.exists_open_symm_nhds_isInvertible_dRet`.
- Symmetric retraction adjoint identity:
  `PaperLib.Dynamics.matrixRightTrivDiff_eq_conj_neg`,
  `PaperLib.Dynamics.IsMatrixRetractionOn.matrixRightTrivDiff_eq_conj_neg`,
  `PaperLib.Dynamics.dRet_eq_ad_dRet_neg`,
  `PaperLib.Dynamics.dRet_neg_symm_eq_dRet_symm_comp_ad`,
  `PaperLib.Dynamics.dRet_neg_inverse_eq_dRet_inverse_comp_ad`.
- Discrete kinematic variations, Bou-Rabee–Marsden theorem, and group reconstruction:
  `PaperLib.Dynamics.hasDerivAt_matrix_iff_entry`,
  `PaperLib.Dynamics.smul_discrete_kinematic_variation`,
  `PaperLib.Dynamics.discrete_kinematic_variation`,
  `PaperLib.Dynamics.smul_discrete_kinematic_variation_of_entry`,
  `PaperLib.Dynamics.discreteReducedAction`,
  `PaperLib.Dynamics.hasDerivAt_discreteReducedAction`,
  `PaperLib.Dynamics.IsDiscreteLiePoisson`,
  `PaperLib.Dynamics.sum_discreteLiePoisson_variation`,
  `PaperLib.Dynamics.forall_fixedEndpointVariation_eq_zero_iff_isDiscreteLiePoisson`,
  `PaperLib.Dynamics.forall_fixedEndpointVariation_fderiv_eq_zero_iff_isDiscreteLiePoisson`,
  `PaperLib.Dynamics.discreteReconstruct`, `PaperLib.Dynamics.eq_discreteReconstruct`,
  `PaperLib.Dynamics.existsUnique_discreteReconstruct`.
- Concrete `SO(3)` and abelian instantiations and witnesses:
  `PaperLib.Dynamics.crossProductMatrixCLM`, `PaperLib.Dynamics.so3ExpRetraction`,
  `PaperLib.Dynamics.so3Adjoint`, `PaperLib.Dynamics.skewAxialVecCLM`,
  `PaperLib.Dynamics.so3DRet`,
  `PaperLib.Dynamics.isMatrixRetractionOn_exp_crossProductMatrix`,
  `PaperLib.Dynamics.isSymmetricRetractionOn_exp_crossProductMatrix`,
  `PaperLib.Dynamics.hasMatrixRightTrivDiffOn_so3ExpRetraction`,
  `PaperLib.Dynamics.exists_open_symm_nhds_isInvertible_so3DRet`,
  `PaperLib.Dynamics.forwardEulerMatrixRetraction`,
  `PaperLib.Dynamics.isMatrixRetractionOn_forwardEulerMatrixRetraction`,
  `PaperLib.Dynamics.not_isSymmetricRetractionOn_forwardEulerMatrixRetraction`,
  `PaperLib.Dynamics.isDiscreteLiePoisson_id_iff`,
  `PaperLib.Dynamics.quadraticReducedLagrangian`,
  `PaperLib.Dynamics.isDiscreteLiePoisson_id_quadratic_const`,
  `PaperLib.Dynamics.not_isDiscreteLiePoisson_id_quadratic_spike`.

## References

- N. Bou-Rabee and J. E. Marsden, *Hamilton–Pontryagin Integrators on Lie Groups Part I:
  Introduction and Structure-Preserving Properties*, Found. Comput. Math. 9 (2009), 197–219,
  doi:10.1007/s10208-008-9030-4.
- D. D. Holm, J. E. Marsden, and T. S. Ratiu, *The Euler–Poincaré Equations and Semidirect
  Products with Applications to Continuum Theories*, Adv. Math. 137 (1998), 1–81,
  doi:10.1006/aima.1998.1721.
-/

public section

namespace PaperLib.Dynamics

open Filter Matrix Set
open scoped Matrix Matrix.Norms.Operator Topology

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### 1. Matrix Retractions and Right-Trivialized Differentials -/

section SymmetricRetractionDef

variable {E : Type*} [Neg E] {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix retraction `Ret : E → Matrix n n ℝ` is **symmetric** on `U ⊆ E` if `U` is closed
under negation and `Ret (-ξ) = (Ret ξ)⁻¹` as two-sided matrix inverse for every `ξ ∈ U`. -/
@[expose] def IsSymmetricRetractionOn (Ret : E → Matrix n n ℝ) (U : Set E) : Prop :=
  ∀ ξ ∈ U, -ξ ∈ U ∧ Ret (-ξ) * Ret ξ = 1 ∧ Ret ξ * Ret (-ξ) = 1

theorem isSymmetricRetractionOn_def (Ret : E → Matrix n n ℝ) (U : Set E) :
    IsSymmetricRetractionOn Ret U =
      (∀ ξ ∈ U, -ξ ∈ U ∧ Ret (-ξ) * Ret ξ = 1 ∧ Ret ξ * Ret (-ξ) = 1) :=
  rfl

@[grind =]
theorem isSymmetricRetractionOn_iff {Ret : E → Matrix n n ℝ} {U : Set E} :
    IsSymmetricRetractionOn Ret U ↔
      ∀ ξ ∈ U, -ξ ∈ U ∧ Ret (-ξ) * Ret ξ = 1 ∧ Ret ξ * Ret (-ξ) = 1 :=
  Iff.rfl

/-- Under `IsSymmetricRetractionOn Ret U`, `U` is closed under negation. -/
theorem IsSymmetricRetractionOn.neg_mem {Ret : E → Matrix n n ℝ} {U : Set E}
    (h : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) : -ξ ∈ U :=
  (h ξ hξ).1

/-- Left-inverse identity `Ret (-ξ) * Ret ξ = 1` on `U`. -/
theorem IsSymmetricRetractionOn.neg_mul_self {Ret : E → Matrix n n ℝ} {U : Set E}
    (h : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) : Ret (-ξ) * Ret ξ = 1 :=
  (h ξ hξ).2.1

/-- Right-inverse identity `Ret ξ * Ret (-ξ) = 1` on `U`. -/
theorem IsSymmetricRetractionOn.mul_neg_self {Ret : E → Matrix n n ℝ} {U : Set E}
    (h : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) : Ret ξ * Ret (-ξ) = 1 :=
  (h ξ hξ).2.2

/-- Every point `ξ ∈ U` of a symmetric matrix retraction has invertible value `IsUnit (Ret ξ)`. -/
theorem IsSymmetricRetractionOn.isUnit {Ret : E → Matrix n n ℝ} {U : Set E}
    (h : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) : IsUnit (Ret ξ) :=
  ⟨⟨Ret ξ, Ret (-ξ), h.mul_neg_self hξ, h.neg_mul_self hξ⟩, rfl⟩

/-- Under `IsSymmetricRetractionOn Ret U`, `Ret (-ξ) = (Ret ξ)⁻¹` for every `ξ ∈ U`. -/
theorem IsSymmetricRetractionOn.map_neg_eq_inv {Ret : E → Matrix n n ℝ} {U : Set E}
    (h : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) : Ret (-ξ) = (Ret ξ)⁻¹ :=
  (Matrix.inv_eq_left_inv (h.neg_mul_self hξ)).symm

end SymmetricRetractionDef

section MatrixRetraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- A map `Ret : E → Matrix n n ℝ` is a **`C¹` matrix Lie-group retraction** on `U ⊆ E` along the
continuous linear Lie-algebra inclusion `ι : E →L[ℝ] Matrix n n ℝ` if `U` is an open neighborhood
of `0`, `Ret 0 = 1`, `HasFDerivAt Ret ι 0`, `Ret ξ` is a unit for every `ξ ∈ U`, and `Ret` is `C¹`
on `U`. -/
@[expose] def IsMatrixRetractionOn (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (U : Set E) : Prop :=
  0 ∈ U ∧ IsOpen U ∧ Ret 0 = 1 ∧ HasFDerivAt Ret ι 0 ∧
    (∀ ξ ∈ U, IsUnit (Ret ξ)) ∧ ContDiffOn ℝ 1 Ret U

theorem isMatrixRetractionOn_def (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (U : Set E) :
    IsMatrixRetractionOn ι Ret U =
      (0 ∈ U ∧ IsOpen U ∧ Ret 0 = 1 ∧ HasFDerivAt Ret ι 0 ∧
        (∀ ξ ∈ U, IsUnit (Ret ξ)) ∧ ContDiffOn ℝ 1 Ret U) :=
  rfl

@[grind =]
theorem isMatrixRetractionOn_iff {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} :
    IsMatrixRetractionOn ι Ret U ↔
      0 ∈ U ∧ IsOpen U ∧ Ret 0 = 1 ∧ HasFDerivAt Ret ι 0 ∧
        (∀ ξ ∈ U, IsUnit (Ret ξ)) ∧ ContDiffOn ℝ 1 Ret U :=
  Iff.rfl

/-- `0 ∈ U` for a matrix retraction on `U`. -/
theorem IsMatrixRetractionOn.zero_mem {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) : 0 ∈ U := h.1

/-- Openness of the retraction domain `U`. -/
theorem IsMatrixRetractionOn.isOpen {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) : IsOpen U := h.2.1

/-- Identity normalization `Ret 0 = 1`. -/
theorem IsMatrixRetractionOn.map_zero {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) : Ret 0 = 1 := h.2.2.1

/-- First-order consistency `HasFDerivAt Ret ι 0`. -/
theorem IsMatrixRetractionOn.hasFDerivAt_zero {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) : HasFDerivAt Ret ι 0 := h.2.2.2.1

/-- Invertibility `IsUnit (Ret ξ)` throughout `U`. -/
theorem IsMatrixRetractionOn.isUnit {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) {ξ : E} (hξ : ξ ∈ U) : IsUnit (Ret ξ) :=
  h.2.2.2.2.1 ξ hξ

/-- `C¹` regularity `ContDiffOn ℝ 1 Ret U`. -/
theorem IsMatrixRetractionOn.contDiffOn {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) : ContDiffOn ℝ 1 Ret U :=
  h.2.2.2.2.2

/-- Differentiability of `Ret` at every point `ξ ∈ U`. -/
theorem IsMatrixRetractionOn.differentiableAt {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {U : Set E} (h : IsMatrixRetractionOn ι Ret U) {ξ : E} (hξ : ξ ∈ U) :
    DifferentiableAt ℝ Ret ξ :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hξ)).differentiableAt one_ne_zero

/-- **Right-trivialized tangent retraction**
$\mathrm{dRet}^{\mathrm{mat}}_\xi(\eta) = (D\mathrm{Ret}(\xi)\,\eta)\,\mathrm{Ret}(\xi)^{-1}$,
characterized by
$D\mathrm{Ret}(\xi)\,\eta = \mathrm{dRet}^{\mathrm{mat}}_\xi(\eta)\,\mathrm{Ret}(\xi)$
whenever $\mathrm{Ret}(\xi)$ is invertible. -/
@[expose] noncomputable def matrixRightTrivDiff (Ret : E → Matrix n n ℝ) (ξ η : E) :
    Matrix n n ℝ :=
  fderiv ℝ Ret ξ η * (Ret ξ)⁻¹

theorem matrixRightTrivDiff_def (Ret : E → Matrix n n ℝ) (ξ η : E) :
    matrixRightTrivDiff Ret ξ η = fderiv ℝ Ret ξ η * (Ret ξ)⁻¹ :=
  rfl

@[simp, grind =]
theorem matrixRightTrivDiff_zero_right (Ret : E → Matrix n n ℝ) (ξ : E) :
    matrixRightTrivDiff Ret ξ 0 = 0 := by
  simp [matrixRightTrivDiff_def]

@[simp, grind =]
theorem matrixRightTrivDiff_add (Ret : E → Matrix n n ℝ) (ξ η₁ η₂ : E) :
    matrixRightTrivDiff Ret ξ (η₁ + η₂) =
      matrixRightTrivDiff Ret ξ η₁ + matrixRightTrivDiff Ret ξ η₂ := by
  simp [matrixRightTrivDiff_def, add_mul]

@[simp, grind =]
theorem matrixRightTrivDiff_neg (Ret : E → Matrix n n ℝ) (ξ η : E) :
    matrixRightTrivDiff Ret ξ (-η) = -matrixRightTrivDiff Ret ξ η := by
  simp [matrixRightTrivDiff_def]

@[simp, grind =]
theorem matrixRightTrivDiff_sub (Ret : E → Matrix n n ℝ) (ξ η₁ η₂ : E) :
    matrixRightTrivDiff Ret ξ (η₁ - η₂) =
      matrixRightTrivDiff Ret ξ η₁ - matrixRightTrivDiff Ret ξ η₂ := by
  simp [matrixRightTrivDiff_def, sub_mul]

@[simp, grind =]
theorem matrixRightTrivDiff_smul (Ret : E → Matrix n n ℝ) (ξ : E) (c : ℝ) (η : E) :
    matrixRightTrivDiff Ret ξ (c • η) = c • matrixRightTrivDiff Ret ξ η := by
  simp [matrixRightTrivDiff_def, Algebra.smul_mul_assoc]

/-- Continuous linear map $E \to_L \mathrm{Mat}_{n \times n}(\mathbb{R})$ bundling
`PaperLib.Dynamics.matrixRightTrivDiff Ret ξ`. -/
@[expose] noncomputable def matrixRightTrivDiffCLM (Ret : E → Matrix n n ℝ) (ξ : E) :
    E →L[ℝ] Matrix n n ℝ where
  toLinearMap := (LinearMap.mulRight ℝ (Ret ξ)⁻¹).comp (fderiv ℝ Ret ξ).toLinearMap
  cont := (fderiv ℝ Ret ξ).continuous.mul continuous_const

theorem matrixRightTrivDiffCLM_def (Ret : E → Matrix n n ℝ) (ξ : E) :
    (matrixRightTrivDiffCLM Ret ξ : E → Matrix n n ℝ) = matrixRightTrivDiff Ret ξ :=
  rfl

@[simp, grind =]
theorem matrixRightTrivDiffCLM_apply (Ret : E → Matrix n n ℝ) (ξ η : E) :
    matrixRightTrivDiffCLM Ret ξ η = matrixRightTrivDiff Ret ξ η :=
  rfl

/-- At the origin `ξ = 0`, if `HasFDerivAt Ret ι 0` and `Ret 0 = 1`, the right-trivialized
differential reduces to `ι`. -/
theorem matrixRightTrivDiff_zero {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    (hderiv : HasFDerivAt Ret ι 0) (h0 : Ret 0 = 1) (η : E) :
    matrixRightTrivDiff Ret 0 η = ι η := by
  rw [matrixRightTrivDiff_def, hderiv.fderiv, h0, inv_one, mul_one]

/-- Right-trivialized differential at `0` for `IsMatrixRetractionOn`. -/
theorem IsMatrixRetractionOn.matrixRightTrivDiff_zero {ι : E →L[ℝ] Matrix n n ℝ}
    {Ret : E → Matrix n n ℝ} {U : Set E} (h : IsMatrixRetractionOn ι Ret U) (η : E) :
    matrixRightTrivDiff Ret 0 η = ι η :=
  PaperLib.Dynamics.matrixRightTrivDiff_zero h.hasFDerivAt_zero h.map_zero η

/-- Defining right-translation identity
`matrixRightTrivDiff Ret ξ η * Ret ξ = fderiv ℝ Ret ξ η` ($T_\xi R(\eta) = dR_\xi(\eta)\,R(\xi)$)
whenever `IsUnit (Ret ξ)`. -/
theorem matrixRightTrivDiff_mul_self {Ret : E → Matrix n n ℝ} {ξ : E}
    (hunit : IsUnit (Ret ξ)) (η : E) :
    matrixRightTrivDiff Ret ξ η * Ret ξ = fderiv ℝ Ret ξ η := by
  have hdet : IsUnit (Ret ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [matrixRightTrivDiff_def, mul_assoc, Matrix.nonsing_inv_mul _ hdet, mul_one]

end MatrixRetraction

section MatrixRightTrivDiffPredicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n]

/-- Pointwise predicate that `L : E →L[ℝ] E` is the Lie-algebra-level right-trivialized
differential of `Ret` at `ξ` along `ι`: `fderiv ℝ Ret ξ η = ι (L η) * Ret ξ` for all `η : E`. -/
@[expose] def HasMatrixRightTrivDiffAt (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (L : E →L[ℝ] E) (ξ : E) : Prop :=
  ∀ η : E, fderiv ℝ Ret ξ η = ι (L η) * Ret ξ

theorem hasMatrixRightTrivDiffAt_def (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (L : E →L[ℝ] E) (ξ : E) :
    HasMatrixRightTrivDiffAt ι Ret L ξ = (∀ η : E, fderiv ℝ Ret ξ η = ι (L η) * Ret ξ) :=
  rfl

@[grind =]
theorem hasMatrixRightTrivDiffAt_iff {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {L : E →L[ℝ] E} {ξ : E} :
    HasMatrixRightTrivDiffAt ι Ret L ξ ↔ ∀ η : E, fderiv ℝ Ret ξ η = ι (L η) * Ret ξ :=
  Iff.rfl

/-- Domain-wide predicate that `dRet : E → E →L[ℝ] E` represents the Lie-algebra-level
right-trivialized differential of `Ret` on `U` along `ι`. -/
@[expose] def HasMatrixRightTrivDiffOn (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (dRet : E → E →L[ℝ] E) (U : Set E) : Prop :=
  ∀ ξ ∈ U, HasMatrixRightTrivDiffAt ι Ret (dRet ξ) ξ

theorem hasMatrixRightTrivDiffOn_def (ι : E →L[ℝ] Matrix n n ℝ) (Ret : E → Matrix n n ℝ)
    (dRet : E → E →L[ℝ] E) (U : Set E) :
    HasMatrixRightTrivDiffOn ι Ret dRet U =
      (∀ ξ ∈ U, HasMatrixRightTrivDiffAt ι Ret (dRet ξ) ξ) :=
  rfl

@[grind =]
theorem hasMatrixRightTrivDiffOn_iff {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {dRet : E → E →L[ℝ] E} {U : Set E} :
    HasMatrixRightTrivDiffOn ι Ret dRet U ↔
      ∀ ξ ∈ U, ∀ η : E, fderiv ℝ Ret ξ η = ι (dRet ξ η) * Ret ξ :=
  Iff.rfl

end MatrixRightTrivDiffPredicates

section MatrixRightTrivDiffLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- When `IsUnit (Ret ξ)`, `fderiv ℝ Ret ξ η = ι (L η) * Ret ξ` implies
`matrixRightTrivDiff Ret ξ η = ι (L η)`. -/
theorem matrixRightTrivDiff_eq_of_fderiv_eq {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {L : E →L[ℝ] E} {ξ η : E} (hunit : IsUnit (Ret ξ))
    (hf : fderiv ℝ Ret ξ η = ι (L η) * Ret ξ) :
    matrixRightTrivDiff Ret ξ η = ι (L η) := by
  have hdet : IsUnit (Ret ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [matrixRightTrivDiff_def, hf, mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- Equivalence between `HasMatrixRightTrivDiffAt` and `matrixRightTrivDiff Ret ξ η = ι (L η)`
whenever `IsUnit (Ret ξ)`. -/
theorem hasMatrixRightTrivDiffAt_iff_matrixRightTrivDiff {ι : E →L[ℝ] Matrix n n ℝ}
    {Ret : E → Matrix n n ℝ} {L : E →L[ℝ] E} {ξ : E} (hunit : IsUnit (Ret ξ)) :
    HasMatrixRightTrivDiffAt ι Ret L ξ ↔ ∀ η : E, matrixRightTrivDiff Ret ξ η = ι (L η) :=
  ⟨fun h η ↦ matrixRightTrivDiff_eq_of_fderiv_eq hunit (h η),
   fun h η ↦ by rw [← matrixRightTrivDiff_mul_self hunit η, h η]⟩

/-- Uniqueness of the Lie-algebra right-trivialized differential `L` when `ι` is injective and
`IsUnit (Ret ξ)`. -/
theorem hasMatrixRightTrivDiffAt_unique {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {L₁ L₂ : E →L[ℝ] E} {ξ : E} (hι : Function.Injective ι) (hunit : IsUnit (Ret ξ))
    (h₁ : HasMatrixRightTrivDiffAt ι Ret L₁ ξ) (h₂ : HasMatrixRightTrivDiffAt ι Ret L₂ ξ) :
    L₁ = L₂ := by
  ext η
  apply hι
  rw [← matrixRightTrivDiff_eq_of_fderiv_eq hunit (h₁ η),
    ← matrixRightTrivDiff_eq_of_fderiv_eq hunit (h₂ η)]

/-- Identity normalization at `0`: if `HasFDerivAt Ret ι 0`, `Ret 0 = 1`, `ι` is injective, and
`HasMatrixRightTrivDiffAt ι Ret L 0`, then `L = ContinuousLinearMap.id ℝ E`. -/
theorem dRet_zero_eq_id {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ} {L : E →L[ℝ] E}
    (hderiv : HasFDerivAt Ret ι 0) (h0 : Ret 0 = 1) (hι : Function.Injective ι)
    (hL : HasMatrixRightTrivDiffAt ι Ret L 0) :
    L = ContinuousLinearMap.id ℝ E := by
  have hunit : IsUnit (Ret 0) := h0 ▸ isUnit_one
  ext η
  apply hι
  rw [← matrixRightTrivDiff_eq_of_fderiv_eq hunit (hL η),
    matrixRightTrivDiff_zero hderiv h0 η, ContinuousLinearMap.id_apply]

/-- Local Neumann-perturbation invertibility: if `[CompleteSpace E]`, `dRet : E → E →L[ℝ] E` is
continuous at `0`, and `dRet 0 = ContinuousLinearMap.id ℝ E`, then there exists an open
negation-symmetric neighborhood `V` of `0` on which `(dRet ξ).IsInvertible` holds everywhere. -/
theorem exists_open_symm_nhds_isInvertible_dRet [CompleteSpace E] {dRet : E → E →L[ℝ] E}
    (hcont : ContinuousAt dRet 0) (h0 : dRet 0 = ContinuousLinearMap.id ℝ E) :
    ∃ V : Set E, 0 ∈ V ∧ IsOpen V ∧ (∀ ξ ∈ V, -ξ ∈ V) ∧ ∀ ξ ∈ V, (dRet ξ).IsInvertible := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · refine ⟨Set.univ, Set.mem_univ 0, isOpen_univ, fun _ _ ↦ Set.mem_univ _, fun ξ _ ↦ ?_⟩
    have heq : dRet ξ = ContinuousLinearEquiv.refl ℝ E := by
      ext x; exact Subsingleton.elim _ _
    exact heq ▸ ContinuousLinearMap.isInvertible_equiv
  · have hnorm_symm : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
      ContinuousLinearMap.nnNorm_id
    have hev : ∀ᶠ ξ in 𝓝 (0 : E), ‖dRet ξ - ContinuousLinearMap.id ℝ E‖ < 1 := by
      have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 ‖dRet 0 - ContinuousLinearMap.id ℝ E‖ := by
        rw [h0, sub_self, norm_zero]
        exact Iio_mem_nhds zero_lt_one
      exact (hcont.sub continuousAt_const).norm.eventually hmem
    obtain ⟨W, hWsub, hWopen, h0W⟩ := mem_nhds_iff.mp hev
    refine ⟨W ∩ ((fun ξ : E ↦ -ξ) ⁻¹' W), ⟨h0W, by simpa using h0W⟩,
      hWopen.inter (hWopen.preimage continuous_neg),
      fun ξ hξ ↦ ⟨by simpa using hξ.2, by simpa using hξ.1⟩, fun ξ hξ ↦ ?_⟩
    refine ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ E) ?_
    rw [hnorm_symm, inv_one, ← NNReal.coe_lt_coe]
    exact hWsub hξ.1

end MatrixRightTrivDiffLemmas

/-! ### 2. Symmetric Retraction Adjoint Identity -/

section SymmetricAdjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symmetric Retraction Adjoint Identity (matrix form)**: if `Ret z * Ret (-z) = 1` on a
neighborhood of `ξ`, `IsUnit (Ret ξ)`, `Ret (-ξ) = (Ret ξ)⁻¹`, and `Ret` is differentiable at both
`ξ` and `-ξ`, then for every tangent vector `η : E`,
`matrixRightTrivDiff Ret ξ η = Ret ξ * matrixRightTrivDiff Ret (-ξ) η * (Ret ξ)⁻¹`. -/
theorem matrixRightTrivDiff_eq_conj_neg {Ret : E → Matrix n n ℝ} {ξ : E}
    (h_symm : ∀ᶠ z in 𝓝 ξ, Ret z * Ret (-z) = 1)
    (h_unit : IsUnit (Ret ξ))
    (h_neg : Ret (-ξ) = (Ret ξ)⁻¹)
    (h_diff : DifferentiableAt ℝ Ret ξ)
    (h_diff_neg : DifferentiableAt ℝ Ret (-ξ))
    (η : E) :
    matrixRightTrivDiff Ret ξ η = Ret ξ * matrixRightTrivDiff Ret (-ξ) η * (Ret ξ)⁻¹ := by
  have hdet : IsUnit (Ret ξ).det := (Matrix.isUnit_iff_isUnit_det _).mp h_unit
  have hline : ContinuousAt (fun ε : ℝ ↦ ξ + ε • η) 0 := by fun_prop
  have hev : (fun ε : ℝ ↦ Ret (ξ + ε • η) * Ret (-(ξ + ε • η))) =ᶠ[𝓝 0]
      fun _ ↦ (1 : Matrix n n ℝ) := by
    have h0 : ξ + (0 : ℝ) • η = ξ := by simp
    exact (hline.eventually (h0.symm ▸ h_symm)).mono fun ε hε ↦ hε
  have hc1 : HasDerivAt (fun ε : ℝ ↦ ξ + ε • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add ξ
  have hc2 : HasDerivAt (fun ε : ℝ ↦ -(ξ + ε • η)) (-η) 0 := hc1.neg
  have hf1 : HasDerivAt (fun ε : ℝ ↦ Ret (ξ + ε • η)) (fderiv ℝ Ret ξ η) 0 := by
    have hg1 : HasFDerivAt Ret (fderiv ℝ Ret ξ) ((fun ε : ℝ ↦ ξ + ε • η) 0) := by
      simpa only [zero_smul, add_zero] using h_diff.hasFDerivAt
    exact hg1.comp_hasDerivAt 0 hc1
  have hf2 : HasDerivAt (fun ε : ℝ ↦ Ret (-(ξ + ε • η))) (-fderiv ℝ Ret (-ξ) η) 0 := by
    have hg2 : HasFDerivAt Ret (fderiv ℝ Ret (-ξ)) ((fun ε : ℝ ↦ -(ξ + ε • η)) 0) := by
      simpa only [zero_smul, add_zero] using h_diff_neg.hasFDerivAt
    exact (hg2.comp_hasDerivAt 0 hc2).congr_deriv (map_neg _ _)
  have hprod := hf1.fun_mul hf2
  have hzero := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const 0 1)
  simp only [zero_smul, add_zero] at hzero
  have heq : fderiv ℝ Ret ξ η * (Ret ξ)⁻¹ = Ret ξ * fderiv ℝ Ret (-ξ) η := by
    rw [h_neg, mul_neg, add_neg_eq_zero] at hzero
    exact hzero
  have hinv_neg : (Ret (-ξ))⁻¹ = Ret ξ :=
    Matrix.inv_eq_right_inv (h_neg ▸ Matrix.nonsing_inv_mul _ hdet)
  rw [matrixRightTrivDiff_def, matrixRightTrivDiff_def, hinv_neg, heq]
  simp only [mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]

/-- Domain version of `PaperLib.Dynamics.matrixRightTrivDiff_eq_conj_neg` consuming
`IsMatrixRetractionOn` and `IsSymmetricRetractionOn`. -/
theorem IsMatrixRetractionOn.matrixRightTrivDiff_eq_conj_neg {ι : E →L[ℝ] Matrix n n ℝ}
    {Ret : E → Matrix n n ℝ} {U : Set E} (hRet : IsMatrixRetractionOn ι Ret U)
    (hSymm : IsSymmetricRetractionOn Ret U) {ξ : E} (hξ : ξ ∈ U) (η : E) :
    matrixRightTrivDiff Ret ξ η = Ret ξ * matrixRightTrivDiff Ret (-ξ) η * (Ret ξ)⁻¹ := by
  have hev : ∀ᶠ z in 𝓝 ξ, Ret z * Ret (-z) = 1 :=
    Filter.eventually_of_mem (hRet.isOpen.mem_nhds hξ) fun _ hz ↦ (hSymm _ hz).2.2
  have hu : IsUnit (Ret ξ) := hRet.2.2.2.2.1 ξ hξ
  have hneg : Ret (-ξ) = (Ret ξ)⁻¹ := hSymm.map_neg_eq_inv hξ
  exact PaperLib.Dynamics.matrixRightTrivDiff_eq_conj_neg hev hu hneg
    (hRet.differentiableAt hξ) (hRet.differentiableAt (hSymm.neg_mem hξ)) η

/-- **Lie-algebra Symmetric Retraction Adjoint Identity**: if `ι` is injective, `Ad (Ret ξ)`
intertwines matrix conjugation by `Ret ξ`, and `dRet` represents `matrixRightTrivDiff Ret` at `ξ`
and `-ξ`, then `dRet ξ η = Ad (Ret ξ) (dRet (-ξ) η)`. -/
theorem dRet_eq_ad_dRet_neg {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E ≃L[ℝ] E} {ξ : E}
    (h_symm : ∀ᶠ z in 𝓝 ξ, Ret z * Ret (-z) = 1)
    (h_unit : IsUnit (Ret ξ))
    (h_neg : Ret (-ξ) = (Ret ξ)⁻¹)
    (h_diff : DifferentiableAt ℝ Ret ξ)
    (h_diff_neg : DifferentiableAt ℝ Ret (-ξ))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret ξ) v) = Ret ξ * ι v * (Ret ξ)⁻¹)
    (hdRet_pos : ∀ v, matrixRightTrivDiff Ret ξ v = ι (dRet ξ v))
    (hdRet_neg : ∀ v, matrixRightTrivDiff Ret (-ξ) v = ι (dRet (-ξ) v))
    (η : E) :
    dRet ξ η = Ad (Ret ξ) (dRet (-ξ) η) := by
  apply hι
  rw [← hdRet_pos η, matrixRightTrivDiff_eq_conj_neg h_symm h_unit h_neg h_diff h_diff_neg η,
    hdRet_neg η, hAd]

/-- **Inverse Right-Trivialized Differential Adjoint Identity**
($dR_{-\xi}^{-1} = dR_\xi^{-1} \circ \mathrm{Ad}_{R(\xi)}$): under the hypotheses of
`PaperLib.Dynamics.dRet_eq_ad_dRet_neg`,
`((dRet (-ξ)).symm : E →L[ℝ] E) = ((dRet ξ).symm : E →L[ℝ] E).comp (Ad (Ret ξ))`. -/
theorem dRet_neg_symm_eq_dRet_symm_comp_ad {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E ≃L[ℝ] E} {ξ : E}
    (h_symm : ∀ᶠ z in 𝓝 ξ, Ret z * Ret (-z) = 1)
    (h_unit : IsUnit (Ret ξ))
    (h_neg : Ret (-ξ) = (Ret ξ)⁻¹)
    (h_diff : DifferentiableAt ℝ Ret ξ)
    (h_diff_neg : DifferentiableAt ℝ Ret (-ξ))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret ξ) v) = Ret ξ * ι v * (Ret ξ)⁻¹)
    (hdRet_pos : ∀ v, matrixRightTrivDiff Ret ξ v = ι (dRet ξ v))
    (hdRet_neg : ∀ v, matrixRightTrivDiff Ret (-ξ) v = ι (dRet (-ξ) v)) :
    ((dRet (-ξ)).symm : E →L[ℝ] E) = ((dRet ξ).symm : E →L[ℝ] E).comp (Ad (Ret ξ)) := by
  ext v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply]
  have h := dRet_eq_ad_dRet_neg h_symm h_unit h_neg h_diff h_diff_neg hι hAd hdRet_pos hdRet_neg
    ((dRet (-ξ)).symm v)
  rw [(dRet (-ξ)).apply_symm_apply] at h
  simpa only [(dRet ξ).symm_apply_apply] using congrArg (dRet ξ).symm h

/-- Local-inverse version of $dR_{-\xi}^{-1} = dR_\xi^{-1} \circ \mathrm{Ad}_{R(\xi)}$ for
families `dRet : E → E →L[ℝ] E` whose values at `ξ` and `-ξ` satisfy `IsInvertible` (for instance
on `SO(3)` for `‖ξ‖ < 2π`, where `d exp` is locally but not globally invertible). -/
theorem dRet_neg_inverse_eq_dRet_inverse_comp_ad {ι : E →L[ℝ] Matrix n n ℝ}
    {Ret : E → Matrix n n ℝ} {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E →L[ℝ] E} {ξ : E}
    (h_symm : ∀ᶠ z in 𝓝 ξ, Ret z * Ret (-z) = 1)
    (h_unit : IsUnit (Ret ξ))
    (h_neg : Ret (-ξ) = (Ret ξ)⁻¹)
    (h_diff : DifferentiableAt ℝ Ret ξ)
    (h_diff_neg : DifferentiableAt ℝ Ret (-ξ))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret ξ) v) = Ret ξ * ι v * (Ret ξ)⁻¹)
    (hdRet_pos : ∀ v, matrixRightTrivDiff Ret ξ v = ι (dRet ξ v))
    (hdRet_neg : ∀ v, matrixRightTrivDiff Ret (-ξ) v = ι (dRet (-ξ) v))
    (hinv_pos : (dRet ξ).IsInvertible)
    (hinv_neg : (dRet (-ξ)).IsInvertible) :
    (dRet (-ξ)).inverse = (dRet ξ).inverse.comp (Ad (Ret ξ)) := by
  obtain ⟨ePos, hePos⟩ := hinv_pos
  obtain ⟨eNeg, heNeg⟩ := hinv_neg
  have hrel : ∀ η, ePos η = Ad (Ret ξ) (eNeg η) := fun η ↦ by
    apply hι
    have hp : matrixRightTrivDiff Ret ξ η = ι (ePos η) := by
      simpa [← hePos] using hdRet_pos η
    have hn : matrixRightTrivDiff Ret (-ξ) (eNeg.symm (eNeg η)) =
        ι (eNeg (eNeg.symm (eNeg η))) := by
      simpa [← heNeg] using hdRet_neg (eNeg.symm (eNeg η))
    rw [eNeg.symm_apply_apply] at hn
    rw [← hp, matrixRightTrivDiff_eq_conj_neg h_symm h_unit h_neg h_diff h_diff_neg η, hn, hAd]
  rw [← hePos, ← heNeg, ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext v
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_apply]
  have hv := hrel (eNeg.symm v)
  rw [eNeg.apply_symm_apply] at hv
  simpa only [ePos.symm_apply_apply] using congrArg ePos.symm hv

end SymmetricAdjoint

/-! ### 3. Discrete Kinematic Variations and Bou-Rabee–Marsden Theorem -/

section DiscreteKinematicVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]

private def matrixEntryProjCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.entryLinearMap ℝ ℝ i j, cont := continuous_id.matrix_elem i j }

private def matrixSingleEntryCLM (i j : n) : ℝ →L[ℝ] Matrix n n ℝ where
  toLinearMap :=
    { toFun := fun c ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then c else 0
      map_add' := fun x y ↦ by
        ext a b
        simp only [Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> simp
      map_smul' := fun r x ↦ by
        ext a b
        simp only [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply]
        split_ifs <;> simp }
  cont := continuous_matrix fun a b ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    split_ifs
    · exact continuous_id
    · exact continuous_const

end DiscreteKinematicVariation

section MatrixEntryDeriv

variable {n : Type*} [Finite n]

/-- Under `Matrix.Norms.Operator`, normed differentiability `HasDerivAt g M t` of a matrix curve
`g : ℝ → Matrix n n ℝ` is equivalent to entrywise differentiability at every `(i, j)`. -/
theorem hasDerivAt_matrix_iff_entry {g : ℝ → Matrix n n ℝ} {M : Matrix n n ℝ} {t : ℝ} :
    HasDerivAt g M t ↔ ∀ i j : n, HasDerivAt (fun s ↦ g s i j) (M i j) t := by
  cases nonempty_fintype n
  classical
  constructor
  · intro hg i j
    exact (matrixEntryProjCLM i j).hasFDerivAt.comp_hasDerivAt t hg
  · intro hent
    have hsum : HasDerivAt
        (fun s ↦ ∑ i : n, ∑ j : n, matrixSingleEntryCLM i j (g s i j))
        (∑ i : n, ∑ j : n, matrixSingleEntryCLM i j (M i j)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (matrixSingleEntryCLM i j).hasFDerivAt.comp_hasDerivAt t (hent i j)
    have hrecon : ∀ A : Matrix n n ℝ,
        (∑ i : n, ∑ j : n, matrixSingleEntryCLM i j (A i j)) = A := fun A ↦ by
      ext a b
      simp only [Matrix.sum_apply, matrixSingleEntryCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ite_and]
      rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro i _ hi; simp [Ne.symm hi]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    exact (hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (hrecon (g s)).symm)).congr_deriv (hrecon M)

end MatrixEntryDeriv

section DiscreteKinematicVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Discrete Kinematic Variation Formula** (scaled by time step `h`): if
`g₀, g₁ : ℝ → Matrix n n ℝ` satisfy `g₀ 0 = A₀`, `g₁ 0 = A₁` (`IsUnit A₀`, `IsUnit A₁`),
`HasDerivAt g₀ (A₀ * ι η₀) 0`, `HasDerivAt g₁ (A₁ * ι η₁) 0`, and
`(g₀ ε)⁻¹ * g₁ ε = Ret (h • ω ε)` with `HasDerivAt ω δω 0`, `DifferentiableAt ℝ Ret (h • ω 0)`,
right-trivialized differential `dRet`, injective `ι`, and symmetric-retraction adjoint relation
`((dRet (-(h • ω 0))).symm : E →L[ℝ] E) =
((dRet (h • ω 0)).symm : E →L[ℝ] E).comp (Ad (Ret (h • ω 0)))`,
then `h • δω = -(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁`. -/
theorem smul_discrete_kinematic_variation
    {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E ≃L[ℝ] E}
    {g₀ g₁ : ℝ → Matrix n n ℝ} {A₀ A₁ : Matrix n n ℝ} {η₀ η₁ : E}
    {ω : ℝ → E} {δω : E} {h : ℝ}
    (hg₀0 : g₀ 0 = A₀) (hg₁0 : g₁ 0 = A₁)
    (hA₀ : IsUnit A₀) (hA₁ : IsUnit A₁)
    (hg₀ : HasDerivAt g₀ (A₀ * ι η₀) 0)
    (hg₁ : HasDerivAt g₁ (A₁ * ι η₁) 0)
    (hrel : ∀ ε, (g₀ ε)⁻¹ * g₁ ε = Ret (h • ω ε))
    (hω : HasDerivAt ω δω 0)
    (hRet : DifferentiableAt ℝ Ret (h • ω 0))
    (hdRet : ∀ v, fderiv ℝ Ret (h • ω 0) v = ι (dRet (h • ω 0) v) * Ret (h • ω 0))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret (h • ω 0)) v) = Ret (h • ω 0) * ι v * (Ret (h • ω 0))⁻¹)
    (hSymm : ((dRet (-(h • ω 0))).symm : E →L[ℝ] E) =
      ((dRet (h • ω 0)).symm : E →L[ℝ] E).comp (Ad (Ret (h • ω 0)))) :
    h • δω = -(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁ := by
  have hdetA₀ : IsUnit A₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₀
  have hdetA₁ : IsUnit A₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hA₁
  have hrel0 : A₀⁻¹ * A₁ = Ret (h • ω 0) := by simpa only [hg₀0, hg₁0] using hrel 0
  have hA₁_eq : A₁ = A₀ * Ret (h • ω 0) := by
    rw [← hrel0, ← mul_assoc, Matrix.mul_nonsing_inv _ hdetA₀, one_mul]
  have hdetR : IsUnit (Ret (h • ω 0)).det := by
    rw [← hrel0, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact hdetA₀.ringInverse.mul hdetA₁
  have hev_unit : ∀ᶠ ε in 𝓝 (0 : ℝ), IsUnit (g₀ ε).det := by
    have hcont_det : ContinuousAt (fun ε ↦ (g₀ ε).det) 0 :=
      (continuous_id.matrix_det.continuousAt).comp hg₀.continuousAt
    have hopen : IsOpen {x : ℝ | IsUnit x} := by
      simp_rw [isUnit_iff_ne_zero]; exact isOpen_ne
    have hmem0 : (fun ε ↦ (g₀ ε).det) 0 ∈ {x : ℝ | IsUnit x} := by
      dsimp only
      rw [hg₀0]
      exact hdetA₀
    exact hcont_det.eventually (hopen.mem_nhds hmem0)
  have hev_prod : g₁ =ᶠ[𝓝 (0 : ℝ)] fun ε ↦ g₀ ε * Ret (h • ω ε) :=
    hev_unit.mono fun ε hε ↦ by
      dsimp only
      rw [← hrel ε, ← mul_assoc, Matrix.mul_nonsing_inv _ hε, one_mul]
  have hRet_deriv : HasDerivAt (fun ε ↦ Ret (h • ω ε))
      (ι (dRet (h • ω 0) (h • δω)) * Ret (h • ω 0)) 0 := by
    have hcomp := hRet.hasFDerivAt.comp_hasDerivAt 0 (hω.const_smul h)
    exact hcomp.congr_deriv (hdRet (h • δω))
  have hrhs_deriv := hg₀.fun_mul hRet_deriv
  have hderiv_eq : A₁ * ι η₁ =
      A₀ * ι η₀ * Ret (h • ω 0) + A₀ * (ι (dRet (h • ω 0) (h • δω)) * Ret (h • ω 0)) := by
    have hu := hg₁.unique (hrhs_deriv.congr_of_eventuallyEq hev_prod)
    rwa [hg₀0] at hu
  have hconj : Ret (h • ω 0) * ι η₁ * (Ret (h • ω 0))⁻¹ =
      ι (η₀ + dRet (h • ω 0) (h • δω)) := by
    have hleft := congrArg (fun M ↦ A₀⁻¹ * M * (Ret (h • ω 0))⁻¹) hderiv_eq
    rw [hA₁_eq] at hleft
    have hsimpL : A₀⁻¹ * (A₀ * Ret (h • ω 0) * ι η₁) * (Ret (h • ω 0))⁻¹ =
        Ret (h • ω 0) * ι η₁ * (Ret (h • ω 0))⁻¹ := by
      simp only [← mul_assoc, Matrix.nonsing_inv_mul _ hdetA₀, one_mul]
    have hsimpR :
        A₀⁻¹ * (A₀ * ι η₀ * Ret (h • ω 0) +
          A₀ * (ι (dRet (h • ω 0) (h • δω)) * Ret (h • ω 0))) * (Ret (h • ω 0))⁻¹ =
          ι η₀ + ι (dRet (h • ω 0) (h • δω)) := by
      rw [mul_add, add_mul]
      have h1 : A₀⁻¹ * (A₀ * ι η₀ * Ret (h • ω 0)) * (Ret (h • ω 0))⁻¹ = ι η₀ := by
        calc A₀⁻¹ * (A₀ * ι η₀ * Ret (h • ω 0)) * (Ret (h • ω 0))⁻¹
            = (A₀⁻¹ * A₀) * ι η₀ * (Ret (h • ω 0) * (Ret (h • ω 0))⁻¹) := by simp [mul_assoc]
          _ = ι η₀ := by
            rw [Matrix.nonsing_inv_mul _ hdetA₀, Matrix.mul_nonsing_inv _ hdetR, one_mul, mul_one]
      have h2 : A₀⁻¹ * (A₀ * (ι (dRet (h • ω 0) (h • δω)) * Ret (h • ω 0))) *
          (Ret (h • ω 0))⁻¹ = ι (dRet (h • ω 0) (h • δω)) := by
        calc A₀⁻¹ * (A₀ * (ι (dRet (h • ω 0) (h • δω)) * Ret (h • ω 0))) * (Ret (h • ω 0))⁻¹
            = (A₀⁻¹ * A₀) * ι (dRet (h • ω 0) (h • δω)) *
                (Ret (h • ω 0) * (Ret (h • ω 0))⁻¹) := by simp [mul_assoc]
          _ = ι (dRet (h • ω 0) (h • δω)) := by
            rw [Matrix.nonsing_inv_mul _ hdetA₀, Matrix.mul_nonsing_inv _ hdetR, one_mul, mul_one]
      rw [h1, h2]
    rw [hsimpL, hsimpR, ← map_add] at hleft
    exact hleft
  have halg : Ad (Ret (h • ω 0)) η₁ = η₀ + dRet (h • ω 0) (h • δω) := by
    apply hι
    rw [hAd η₁, hconj]
  have hd : dRet (h • ω 0) (h • δω) = -η₀ + Ad (Ret (h • ω 0)) η₁ := by
    rw [halg]; abel
  have hsol := congrArg (dRet (h • ω 0)).symm hd
  rw [(dRet (h • ω 0)).symm_apply_apply, map_add, map_neg] at hsol
  have hsymm_apply : (dRet (h • ω 0)).symm (Ad (Ret (h • ω 0)) η₁) =
      (dRet (-(h • ω 0))).symm η₁ := by
    simpa [ContinuousLinearMap.comp_apply] using
      (congrArg (fun L : E →L[ℝ] E ↦ L η₁) hSymm).symm
  rwa [hsymm_apply] at hsol

/-- **Discrete Kinematic Variation Formula** solved for `δω` when `h ≠ 0`:
`δω = h⁻¹ • (-(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁)`. -/
theorem discrete_kinematic_variation
    {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E ≃L[ℝ] E}
    {g₀ g₁ : ℝ → Matrix n n ℝ} {A₀ A₁ : Matrix n n ℝ} {η₀ η₁ : E}
    {ω : ℝ → E} {δω : E} {h : ℝ}
    (hh : h ≠ 0)
    (hg₀0 : g₀ 0 = A₀) (hg₁0 : g₁ 0 = A₁)
    (hA₀ : IsUnit A₀) (hA₁ : IsUnit A₁)
    (hg₀ : HasDerivAt g₀ (A₀ * ι η₀) 0)
    (hg₁ : HasDerivAt g₁ (A₁ * ι η₁) 0)
    (hrel : ∀ ε, (g₀ ε)⁻¹ * g₁ ε = Ret (h • ω ε))
    (hω : HasDerivAt ω δω 0)
    (hRet : DifferentiableAt ℝ Ret (h • ω 0))
    (hdRet : ∀ v, fderiv ℝ Ret (h • ω 0) v = ι (dRet (h • ω 0) v) * Ret (h • ω 0))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret (h • ω 0)) v) = Ret (h • ω 0) * ι v * (Ret (h • ω 0))⁻¹)
    (hSymm : ((dRet (-(h • ω 0))).symm : E →L[ℝ] E) =
      ((dRet (h • ω 0)).symm : E →L[ℝ] E).comp (Ad (Ret (h • ω 0)))) :
    δω = h⁻¹ • (-(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁) := by
  rw [← smul_discrete_kinematic_variation hg₀0 hg₁0 hA₀ hA₁ hg₀ hg₁ hrel hω hRet hdRet hι hAd
    hSymm, inv_smul_smul₀ hh]

/-- Entrywise-derivative specialization of `PaperLib.Dynamics.smul_discrete_kinematic_variation`. -/
theorem smul_discrete_kinematic_variation_of_entry
    {ι : E →L[ℝ] Matrix n n ℝ} {Ret : E → Matrix n n ℝ}
    {Ad : Matrix n n ℝ → E →L[ℝ] E} {dRet : E → E ≃L[ℝ] E}
    {g₀ g₁ : ℝ → Matrix n n ℝ} {A₀ A₁ : Matrix n n ℝ} {η₀ η₁ : E}
    {ω : ℝ → E} {δω : E} {h : ℝ}
    (hg₀0 : g₀ 0 = A₀) (hg₁0 : g₁ 0 = A₁)
    (hA₀ : IsUnit A₀) (hA₁ : IsUnit A₁)
    (hg₀ : ∀ i j, HasDerivAt (fun ε ↦ g₀ ε i j) ((A₀ * ι η₀) i j) 0)
    (hg₁ : ∀ i j, HasDerivAt (fun ε ↦ g₁ ε i j) ((A₁ * ι η₁) i j) 0)
    (hrel : ∀ ε, (g₀ ε)⁻¹ * g₁ ε = Ret (h • ω ε))
    (hω : HasDerivAt ω δω 0)
    (hRet : DifferentiableAt ℝ Ret (h • ω 0))
    (hdRet : ∀ v, fderiv ℝ Ret (h • ω 0) v = ι (dRet (h • ω 0) v) * Ret (h • ω 0))
    (hι : Function.Injective ι)
    (hAd : ∀ v, ι (Ad (Ret (h • ω 0)) v) = Ret (h • ω 0) * ι v * (Ret (h • ω 0))⁻¹)
    (hSymm : ((dRet (-(h • ω 0))).symm : E →L[ℝ] E) =
      ((dRet (h • ω 0)).symm : E →L[ℝ] E).comp (Ad (Ret (h • ω 0)))) :
    h • δω = -(dRet (h • ω 0)).symm η₀ + (dRet (-(h • ω 0))).symm η₁ :=
  smul_discrete_kinematic_variation hg₀0 hg₁0 hA₀ hA₁
    (hasDerivAt_matrix_iff_entry.mpr hg₀) (hasDerivAt_matrix_iff_entry.mpr hg₁)
    hrel hω hRet hdRet hι hAd hSymm

end DiscreteKinematicVariation

section DiscreteReducedActionDef

variable {E : Type*}

/-- Discrete reduced action sum $\sum_{k=0}^{N-1} h\,\ell_d(\omega_k)$ for time step `h`,
discrete reduced Lagrangian `ℓd : E → ℝ`, and discrete velocity sequence `ω : Fin N → E`. -/
@[expose] def discreteReducedAction (h : ℝ) (ℓd : E → ℝ) {N : ℕ} (ω : Fin N → E) : ℝ :=
  ∑ k : Fin N, h * ℓd (ω k)

theorem discreteReducedAction_def (h : ℝ) (ℓd : E → ℝ) {N : ℕ} (ω : Fin N → E) :
    discreteReducedAction h ℓd ω = ∑ k : Fin N, h * ℓd (ω k) :=
  rfl

@[simp, grind =]
theorem discreteReducedAction_zero (h : ℝ) (ℓd : E → ℝ) (ω : Fin 0 → E) :
    discreteReducedAction h ℓd ω = 0 := by
  simp [discreteReducedAction_def]

/-- Splitting the final panel off `PaperLib.Dynamics.discreteReducedAction` on `N + 1` steps. -/
theorem discreteReducedAction_succ (h : ℝ) (ℓd : E → ℝ) {N : ℕ} (ω : Fin (N + 1) → E) :
    discreteReducedAction h ℓd ω =
      discreteReducedAction h ℓd (fun k : Fin N ↦ ω k.castSucc) + h * ℓd (ω (Fin.last N)) := by
  rw [discreteReducedAction_def, discreteReducedAction_def, Fin.sum_univ_castSucc]

end DiscreteReducedActionDef

section BouRabeeMarsden

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First variation of `PaperLib.Dynamics.discreteReducedAction` along any differentiable variation
family `ω : ℝ → Fin N → E`:
$\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} \sum_k h\,\ell_d(\omega_k(\varepsilon))
= \sum_k D\ell_d(\omega_k(0))(h \cdot \delta\omega_k)$. -/
theorem hasDerivAt_discreteReducedAction (h : ℝ) {ℓd : E → ℝ} {N : ℕ}
    (ω : ℝ → Fin N → E) (δω : Fin N → E)
    (hω : ∀ k : Fin N, HasDerivAt (fun ε ↦ ω ε k) (δω k) 0)
    (hℓd : ∀ k : Fin N, DifferentiableAt ℝ ℓd (ω 0 k)) :
    HasDerivAt (fun ε ↦ discreteReducedAction h ℓd (ω ε))
      (∑ k : Fin N, fderiv ℝ ℓd (ω 0 k) (h • δω k)) 0 := by
  have hsum := HasDerivAt.fun_sum fun (k : Fin N) (_ : k ∈ Finset.univ) ↦
    ((hℓd k).hasFDerivAt.comp_hasDerivAt 0 (hω k)).const_mul h
  refine hsum.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- **Discrete Lie–Poisson (Bou-Rabee–Marsden) equations**
$(d\mathrm{Ret}_{h\omega_{k+1}}^{-1})^* \mu_{k+1} = (d\mathrm{Ret}_{-h\omega_k}^{-1})^* \mu_k$
for inverse right-trivialized differential `invDRet : E → E →L[ℝ] E`, time step `h : ℝ`,
discrete Lie-algebra velocity sequence `ω : Fin N → E`, and discrete momentum sequence
`μ : Fin N → StrongDual ℝ E`. -/
@[expose] def IsDiscreteLiePoisson (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ : Fin N → StrongDual ℝ E) : Prop :=
  ∀ (k : Fin N) (hk : k.1 + 1 < N),
    (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) =
      (μ k).comp (invDRet (-(h • ω k)))

theorem isDiscreteLiePoisson_def (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ : Fin N → StrongDual ℝ E) :
    IsDiscreteLiePoisson invDRet h ω μ =
      (∀ (k : Fin N) (hk : k.1 + 1 < N),
        (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) =
          (μ k).comp (invDRet (-(h • ω k)))) :=
  rfl

@[grind =]
theorem isDiscreteLiePoisson_iff {invDRet : E → E →L[ℝ] E} {h : ℝ} {N : ℕ}
    {ω : Fin N → E} {μ : Fin N → StrongDual ℝ E} :
    IsDiscreteLiePoisson invDRet h ω μ ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) =
          (μ k).comp (invDRet (-(h • ω k))) :=
  Iff.rfl

/-- Pointwise evaluation form of `PaperLib.Dynamics.IsDiscreteLiePoisson`. -/
theorem isDiscreteLiePoisson_iff_apply {invDRet : E → E →L[ℝ] E} {h : ℝ} {N : ℕ}
    {ω : Fin N → E} {μ : Fin N → StrongDual ℝ E} :
    IsDiscreteLiePoisson invDRet h ω μ ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N) (v : E),
        μ ⟨k.1 + 1, hk⟩ (invDRet (h • ω ⟨k.1 + 1, hk⟩) v) =
          μ k (invDRet (-(h • ω k)) v) := by
  simp only [isDiscreteLiePoisson_iff, ContinuousLinearMap.ext_iff, ContinuousLinearMap.comp_apply]

/-- Discrete summation-by-parts identity decomposing the reduced kinematic variation sum on
`N + 1` panels into boundary momentum pairings at `0` and `Fin.last (N + 1)` plus interior
discrete Lie–Poisson residuals. -/
theorem sum_discreteLiePoisson_variation (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin (N + 1) → E) (μ : Fin (N + 1) → StrongDual ℝ E) (η : Fin (N + 2) → E) :
    (∑ k : Fin (N + 1),
      μ k (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ))) =
      -μ 0 (invDRet (h • ω 0) (η 0)) +
        μ (Fin.last N) (invDRet (-(h • ω (Fin.last N))) (η (Fin.last (N + 1)))) +
        ∑ j : Fin N,
          ((μ j.castSucc).comp (invDRet (-(h • ω j.castSucc))) -
            (μ j.succ).comp (invDRet (h • ω j.succ))) (η j.castSucc.succ) := by
  simp_rw [map_add, map_neg, sub_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
    Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
  ring

private lemma forall_fixedEndpointVariation_interior_sum_eq_zero_iff {M : ℕ}
    (α : Fin M → StrongDual ℝ E) :
    (∀ η : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation η →
      ∑ j : Fin M, α j (η j.castSucc.succ) = 0) ↔ ∀ j : Fin M, α j = 0 := by
  constructor
  · intro hvar j
    ext v
    have hfix : VariationalIntegrator.IsFixedEndpointVariation
        (Pi.single j.castSucc.succ v : Fin (M + 2) → E) :=
      VariationalIntegrator.isFixedEndpointVariation_single
        (by simp [Fin.val_succ]) (by simp [Fin.val_succ, Fin.val_castSucc]) v
    have h0 := hvar (Pi.single j.castSucc.succ v) hfix
    rw [Finset.sum_eq_single j] at h0
    · simpa using h0
    · intro i _ hi
      have hne : i.castSucc.succ ≠ j.castSucc.succ := fun heq ↦ by
        apply hi; ext
        have hv : i.castSucc.succ.1 = j.castSucc.succ.1 := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        omega
      rw [Pi.single_eq_of_ne hne, map_zero]
    · intro hj0; exact absurd (Finset.mem_univ j) hj0
  · intro h0 η _
    exact Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, zero_apply]

/-- **Bou-Rabee–Marsden Discrete Variational Equivalence (`↔`)**: the reduced discrete variational
sum vanishes for every fixed-endpoint Lie-algebra variation `η : Fin (N + 1) → E` if and only if
`IsDiscreteLiePoisson invDRet h ω μ` holds. -/
theorem forall_fixedEndpointVariation_eq_zero_iff_isDiscreteLiePoisson
    (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ : Fin N → StrongDual ℝ E) :
    (∀ η : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation η →
      ∑ k : Fin N,
        μ k (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ)) = 0) ↔
      IsDiscreteLiePoisson invDRet h ω μ := by
  cases N with
  | zero => exact ⟨fun _ k ↦ Fin.elim0 k, fun _ _ _ ↦ by simp⟩
  | succ M =>
    have hrew : (∀ η : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation η →
        ∑ k : Fin (M + 1),
          μ k (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ)) = 0) ↔
        ∀ η : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation η →
          ∑ j : Fin M,
            ((μ j.castSucc).comp (invDRet (-(h • ω j.castSucc))) -
              (μ j.succ).comp (invDRet (h • ω j.succ))) (η j.castSucc.succ) = 0 := by
      refine forall₂_congr fun η hfix ↦ ?_
      rw [sum_discreteLiePoisson_variation, hfix.1, hfix.2, map_zero, map_zero, map_zero,
        map_zero, neg_zero, add_zero, zero_add]
    rw [hrew, forall_fixedEndpointVariation_interior_sum_eq_zero_iff]
    refine ⟨fun h0 k hk ↦ ?_, fun hLP j ↦ ?_⟩
    · exact (sub_eq_zero.mp (h0 ⟨k.1, by omega⟩)).symm
    · have hjlt : j.castSucc.1 + 1 < M + 1 := by simp [Fin.val_castSucc]
      have hj := hLP j.castSucc hjlt
      have hj_s : (⟨j.castSucc.1 + 1, hjlt⟩ : Fin (M + 1)) = j.succ := Fin.ext rfl
      rw [hj_s] at hj
      exact sub_eq_zero.mpr hj.symm

/-- Specialization of the **Bou-Rabee–Marsden Discrete Variational Equivalence (`↔`)** to the
functional derivative momenta `μ k = fderiv ℝ ℓd (ω k)` of a discrete reduced Lagrangian
`ℓd : E → ℝ`. -/
theorem forall_fixedEndpointVariation_fderiv_eq_zero_iff_isDiscreteLiePoisson
    (invDRet : E → E →L[ℝ] E) (h : ℝ) (ℓd : E → ℝ) {N : ℕ} (ω : Fin N → E) :
    (∀ η : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation η →
      ∑ k : Fin N,
        fderiv ℝ ℓd (ω k) (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ)) =
          0) ↔
      IsDiscreteLiePoisson invDRet h ω (fun k ↦ fderiv ℝ ℓd (ω k)) :=
  forall_fixedEndpointVariation_eq_zero_iff_isDiscreteLiePoisson invDRet h ω
    (fun k ↦ fderiv ℝ ℓd (ω k))

/-- **Forced Discrete Lie–Poisson equations**
$(d\mathrm{Ret}_{h\omega_{k+1}}^{-1})^* \mu_{k+1} =
(d\mathrm{Ret}_{-h\omega_k}^{-1})^* \mu_k + f_k^+ + f_{k+1}^-$
for discrete left/right virtual force covectors `fMinus fPlus : Fin N → StrongDual ℝ E`. -/
@[expose] def IsForcedDiscreteLiePoisson (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ fMinus fPlus : Fin N → StrongDual ℝ E) : Prop :=
  ∀ (k : Fin N) (hk : k.1 + 1 < N),
    (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) =
      (μ k).comp (invDRet (-(h • ω k))) + fPlus k + fMinus ⟨k.1 + 1, hk⟩

/-- **Forced Bou-Rabee–Marsden Discrete Variational Equivalence (`↔`)**: the discrete
Lagrange--d'Alembert pairing vanishes for all fixed-endpoint variations `η : Fin (N + 1) → E`
if and only if `IsForcedDiscreteLiePoisson invDRet h ω μ fMinus fPlus` holds. -/
theorem forall_fixedEndpointVariation_eq_zero_iff_isForcedDiscreteLiePoisson
    (invDRet : E → E →L[ℝ] E) (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ fMinus fPlus : Fin N → StrongDual ℝ E) :
    (∀ η : Fin (N + 1) → E, VariationalIntegrator.IsFixedEndpointVariation η →
      ∑ k : Fin N,
        (μ k (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ)) +
          fMinus k (η k.castSucc) + fPlus k (η k.succ)) = 0) ↔
      IsForcedDiscreteLiePoisson invDRet h ω μ fMinus fPlus := by
  cases N with
  | zero => exact ⟨fun _ k ↦ Fin.elim0 k, fun _ _ _ ↦ by simp⟩
  | succ M =>
    have hrew : (∀ η : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation η →
        ∑ k : Fin (M + 1),
          (μ k (-invDRet (h • ω k) (η k.castSucc) + invDRet (-(h • ω k)) (η k.succ)) +
            fMinus k (η k.castSucc) + fPlus k (η k.succ)) = 0) ↔
        ∀ η : Fin (M + 2) → E, VariationalIntegrator.IsFixedEndpointVariation η →
          ∑ j : Fin M,
            ((μ j.castSucc).comp (invDRet (-(h • ω j.castSucc))) + fPlus j.castSucc -
              (μ j.succ).comp (invDRet (h • ω j.succ)) + fMinus j.succ)
              (η j.castSucc.succ) = 0 := by
      refine forall₂_congr fun η hfix ↦ ?_
      simp_rw [add_assoc, Finset.sum_add_distrib]
      rw [sum_discreteLiePoisson_variation, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
        Fin.castSucc_zero, Fin.succ_last, hfix.1, hfix.2]
      simp only [map_zero, neg_zero, add_zero, zero_add]
      have hjoin : ∑ i : Fin M, fMinus i.succ (η i.succ.castSucc) +
          ∑ i : Fin M, fPlus i.castSucc (η i.castSucc.succ) =
          ∑ j : Fin M, (fPlus j.castSucc + fMinus j.succ) (η j.castSucc.succ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.succ_castSucc, add_apply]; ring
      rw [← add_assoc, add_assoc (∑ j : Fin M, _), hjoin, ← Finset.sum_add_distrib]
      exact iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun j _ ↦ by
        simp only [add_apply, sub_apply]; ring))
    rw [hrew, forall_fixedEndpointVariation_interior_sum_eq_zero_iff]
    refine ⟨fun h0 k hk ↦ ?_, fun hLP j ↦ ?_⟩
    · let j₀ : Fin M := ⟨k.1, by omega⟩
      have hj := h0 j₀
      have hcs : j₀.castSucc = k := Fin.ext rfl
      have hs : j₀.succ = ⟨k.1 + 1, hk⟩ := Fin.ext rfl
      rw [hcs, hs] at hj
      calc (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩))
          = ((μ k).comp (invDRet (-(h • ω k))) + fPlus k + fMinus ⟨k.1 + 1, hk⟩) -
              ((μ k).comp (invDRet (-(h • ω k))) + fPlus k -
                (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) +
                fMinus ⟨k.1 + 1, hk⟩) := by abel
        _ = (μ k).comp (invDRet (-(h • ω k))) + fPlus k + fMinus ⟨k.1 + 1, hk⟩ := by
              rw [hj, sub_zero]
    · have hjlt : j.castSucc.1 + 1 < M + 1 := by simp [Fin.val_castSucc]
      have hj := hLP j.castSucc hjlt
      have hj_s : (⟨j.castSucc.1 + 1, hjlt⟩ : Fin (M + 1)) = j.succ := Fin.ext rfl
      rw [hj_s] at hj
      rw [hj]; abel

/-- **Coadjoint momentum transport**: under symmetric intertwining
`invDRet (-x) = (invDRet x).comp (Ad x)`, the modified discrete momentum
`Π k = (μ k).comp (invDRet (h • ω k))` evolves by `Π (k + 1) = (Π k).comp (Ad (h • ω k))`. -/
theorem IsDiscreteLiePoisson.coadjoint_transport {invDRet : E → E →L[ℝ] E} {h : ℝ} {N : ℕ}
    {ω : Fin N → E} {μ : Fin N → StrongDual ℝ E}
    (hLP : IsDiscreteLiePoisson invDRet h ω μ) (Ad : E → E →L[ℝ] E)
    (hinter : ∀ x : E, invDRet (-x) = (invDRet x).comp (Ad x))
    (k : Fin N) (hk : k.1 + 1 < N) :
    (μ ⟨k.1 + 1, hk⟩).comp (invDRet (h • ω ⟨k.1 + 1, hk⟩)) =
      ((μ k).comp (invDRet (h • ω k))).comp (Ad (h • ω k)) := by
  rw [hLP k hk, hinter (h • ω k), ContinuousLinearMap.comp_assoc]

/-- **Discrete Casimir conservation**: any `Ad^*`-invariant function `C : StrongDual ℝ E → ℝ`
is preserved identically along a symmetric discrete Lie–Poisson sequence. -/
theorem IsDiscreteLiePoisson.casimir_invariant {invDRet : E → E →L[ℝ] E} {h : ℝ} {N : ℕ}
    {ω : Fin (N + 1) → E} {μ : Fin (N + 1) → StrongDual ℝ E}
    (hLP : IsDiscreteLiePoisson invDRet h ω μ) (Ad : E → E →L[ℝ] E)
    (hinter : ∀ x : E, invDRet (-x) = (invDRet x).comp (Ad x))
    (C : StrongDual ℝ E → ℝ)
    (hC : ∀ (k : Fin (N + 1)) (α : StrongDual ℝ E), C (α.comp (Ad (h • ω k))) = C α)
    (k : Fin (N + 1)) :
    C ((μ k).comp (invDRet (h • ω k))) = C ((μ 0).comp (invDRet (h • ω 0))) := by
  refine Fin.induction rfl (fun j ih ↦ ?_) k
  have hjlt : j.castSucc.1 + 1 < N + 1 := by simp [Fin.val_castSucc]
  have hsucc : (⟨j.castSucc.1 + 1, hjlt⟩ : Fin (N + 1)) = j.succ := Fin.ext rfl
  rw [← hsucc, hLP.coadjoint_transport Ad hinter j.castSucc hjlt, hC, ih]

end BouRabeeMarsden

section DiscreteReconstruction

/-- Discrete Lie-group kinematics reconstruction $g : \mathrm{Fin}(N + 1) \to G$ defined via
`Fin.induction` from $g_0$ and $g_{k+1} = g_k\,\mathrm{Ret}(h \cdot \omega_k)$. -/
@[expose] def discreteReconstruct {E G : Type*} [SMul ℝ E] [Monoid G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) : Fin (N + 1) → G :=
  Fin.induction g₀ fun k gk ↦ gk * Ret (h • ω k)

theorem discreteReconstruct_def {E G : Type*} [SMul ℝ E] [Monoid G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) :
    discreteReconstruct Ret h g₀ ω = Fin.induction g₀ fun k gk ↦ gk * Ret (h • ω k) :=
  rfl

@[simp, grind =]
theorem discreteReconstruct_zero {E G : Type*} [SMul ℝ E] [Monoid G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) :
    discreteReconstruct Ret h g₀ ω 0 = g₀ :=
  Fin.induction_zero _ _

@[simp, grind =]
theorem discreteReconstruct_succ {E G : Type*} [SMul ℝ E] [Monoid G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) (k : Fin N) :
    discreteReconstruct Ret h g₀ ω k.succ =
      discreteReconstruct Ret h g₀ ω k.castSucc * Ret (h • ω k) :=
  Fin.induction_succ _ _ k

/-- Uniqueness of discrete Lie-group reconstruction: any sequence `g : Fin (N + 1) → G` satisfying
`g 0 = g₀` and `g k.succ = g k.castSucc * Ret (h • ω k)` equals `discreteReconstruct Ret h g₀ ω`. -/
theorem eq_discreteReconstruct {E G : Type*} [SMul ℝ E] [Monoid G]
    {Ret : E → G} {h : ℝ} {g₀ : G} {N : ℕ} {ω : Fin N → E} {g : Fin (N + 1) → G}
    (hg0 : g 0 = g₀) (hgsucc : ∀ k : Fin N, g k.succ = g k.castSucc * Ret (h • ω k)) :
    g = discreteReconstruct Ret h g₀ ω := by
  ext i
  refine Fin.induction ?_ (fun k ih ↦ ?_) i
  · rw [hg0, discreteReconstruct_zero]
  · rw [hgsucc k, ih, discreteReconstruct_succ]

/-- **Existence and uniqueness of discrete Lie-group reconstruction**: there exists a unique
sequence `g : Fin (N + 1) → G` with `g 0 = g₀` and `g k.succ = g k.castSucc * Ret (h • ω k)` for
all `k : Fin N`. -/
theorem existsUnique_discreteReconstruct {E G : Type*} [SMul ℝ E] [Monoid G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) :
    ∃! g : Fin (N + 1) → G,
      g 0 = g₀ ∧ ∀ k : Fin N, g k.succ = g k.castSucc * Ret (h • ω k) :=
  ⟨discreteReconstruct Ret h g₀ ω,
   ⟨discreteReconstruct_zero Ret h g₀ ω, discreteReconstruct_succ Ret h g₀ ω⟩,
   fun _ hg ↦ eq_discreteReconstruct hg.1 hg.2⟩

/-- In a group `G`, `(g_k)⁻¹ * g_{k+1} = Ret (h • ω_k)` along `discreteReconstruct`. -/
theorem inv_discreteReconstruct_mul_succ {E G : Type*} [SMul ℝ E] [Group G]
    (Ret : E → G) (h : ℝ) (g₀ : G) {N : ℕ} (ω : Fin N → E) (k : Fin N) :
    (discreteReconstruct Ret h g₀ ω k.castSucc)⁻¹ * discreteReconstruct Ret h g₀ ω k.succ =
      Ret (h • ω k) := by
  rw [discreteReconstruct_succ, inv_mul_cancel_left]

end DiscreteReconstruction

/-! ### 4. Concrete Non-Abelian (`SO(3)` Exponential) and Abelian Instantiations + Witnesses -/

section SO3ExponentialRetraction

/-- Continuous linear hat map `x ↦ TauCeti.crossProductMatrix ℝ x` from `Fin 3 → ℝ` into
`Matrix (Fin 3) (Fin 3) ℝ`. -/
@[expose] def crossProductMatrixCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toLinearMap := TauCeti.crossProductMatrix ℝ
  cont := continuous_matrix fun i j ↦ by
    change Continuous fun a : Fin 3 → ℝ ↦ TauCeti.crossProductMatrix ℝ a i j
    fin_cases i <;> fin_cases j <;>
      simp only [TauCeti.crossProductMatrix_apply, Matrix.of_apply, Fin.isValue] <;> fun_prop

theorem crossProductMatrixCLM_def :
    (crossProductMatrixCLM : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) =
      TauCeti.crossProductMatrix ℝ := rfl

@[simp, grind =]
theorem crossProductMatrixCLM_apply (x : Fin 3 → ℝ) :
    crossProductMatrixCLM x = TauCeti.crossProductMatrix ℝ x := rfl

/-- `PaperLib.Dynamics.crossProductMatrixCLM` is injective on `Fin 3 → ℝ`. -/
theorem crossProductMatrixCLM_injective : Function.Injective crossProductMatrixCLM :=
  crossProductMatrix_injective

/-- The `SO(3)` matrix-exponential retraction `x ↦ NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)`
from `Fin 3 → ℝ` into `Matrix (Fin 3) (Fin 3) ℝ`. -/
@[expose] noncomputable def so3ExpRetraction (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)

theorem so3ExpRetraction_def (x : Fin 3 → ℝ) :
    so3ExpRetraction x = NormedSpace.exp (TauCeti.crossProductMatrix ℝ x) := rfl

@[simp, grind =]
theorem so3ExpRetraction_apply (x : Fin 3 → ℝ) :
    so3ExpRetraction x = NormedSpace.exp (TauCeti.crossProductMatrix ℝ x) := rfl

/-- Every value `NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)` lies in `SO(3)`. -/
theorem exp_crossProductMatrix_mem_so3 (x : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ x) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  simpa only [one_smul] using
    _root_.Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup 1 x

private lemma contDiff_exp_matrix_fin3 {k : WithTop ℕ∞} :
    ContDiff ℝ k
      (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
  contDiff_iff_contDiffAt.mpr fun A ↦ (NormedSpace.exp_analytic (𝕂 := ℝ) A).contDiffAt

/-- **Non-Abelian `SO(3)` Exponential Retraction**:
`fun x ↦ NormedSpace.exp (crossProductMatrix ℝ x)` satisfies `IsMatrixRetractionOn` on
`Set.univ : Set (Fin 3 → ℝ)` along `crossProductMatrixCLM`. -/
theorem isMatrixRetractionOn_exp_crossProductMatrix :
    IsMatrixRetractionOn crossProductMatrixCLM
      (fun x : Fin 3 → ℝ ↦ NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)) Set.univ := by
  refine ⟨Set.mem_univ 0, isOpen_univ, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [map_zero, NormedSpace.exp_zero]
  · have hexp0 : HasFDerivAt
        (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
        (ContinuousLinearMap.id ℝ (Matrix (Fin 3) (Fin 3) ℝ)) (crossProductMatrixCLM 0) := by
      have h := TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (0 : Matrix (Fin 3) (Fin 3) ℝ)
      rw [TauCeti.expFDeriv_zero, ContinuousLinearMap.one_def,
        ← map_zero crossProductMatrixCLM] at h
      exact h
    exact (hexp0.comp (0 : Fin 3 → ℝ) crossProductMatrixCLM.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.id_comp _)
  · intro ξ _
    dsimp only
    have hdet1 : (NormedSpace.exp (TauCeti.crossProductMatrix ℝ ξ)).det = 1 :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp (exp_crossProductMatrix_mem_so3 ξ)).2
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (hdet1 ▸ isUnit_one)
  · exact (contDiff_exp_matrix_fin3.comp crossProductMatrixCLM.contDiff).contDiffOn

/-- **Symmetry of the `SO(3)` Exponential Retraction**:
`fun x ↦ NormedSpace.exp (crossProductMatrix ℝ x)` satisfies `IsSymmetricRetractionOn` on
`Set.univ : Set (Fin 3 → ℝ)`. -/
theorem isSymmetricRetractionOn_exp_crossProductMatrix :
    IsSymmetricRetractionOn
      (fun x : Fin 3 → ℝ ↦ NormedSpace.exp (TauCeti.crossProductMatrix ℝ x)) Set.univ := by
  intro ξ _
  let A : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ ξ
  refine ⟨Set.mem_univ (-ξ), ?_, ?_⟩
  · dsimp only
    rw [map_neg, ← Matrix.exp_add_of_commute (-A) A (Commute.neg_left (Commute.refl A)),
      neg_add_cancel, NormedSpace.exp_zero]
  · dsimp only
    rw [map_neg, ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)),
      add_neg_cancel, NormedSpace.exp_zero]

/-- Continuous linear map `v ↦ R *ᵥ v` realizing the `SO(3)` adjoint action on `Fin 3 → ℝ`. -/
@[expose] def so3Adjoint (R : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) where
  toLinearMap := Matrix.mulVecLin R
  cont := Continuous.matrix_mulVec continuous_const continuous_id

@[simp, grind =]
theorem so3Adjoint_apply (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    so3Adjoint R v = R *ᵥ v := rfl

/-- For every `x, v : Fin 3 → ℝ`, `so3Adjoint (so3ExpRetraction x)` intertwines matrix conjugation
under `crossProductMatrixCLM`. -/
theorem crossProductMatrixCLM_so3Adjoint_so3ExpRetraction (x v : Fin 3 → ℝ) :
    crossProductMatrixCLM (so3Adjoint (so3ExpRetraction x) v) =
      so3ExpRetraction x * crossProductMatrixCLM v * (so3ExpRetraction x)⁻¹ := by
  have hso := exp_crossProductMatrix_mem_so3 x
  have hinv : (NormedSpace.exp (TauCeti.crossProductMatrix ℝ x))⁻¹ =
      (NormedSpace.exp (TauCeti.crossProductMatrix ℝ x))ᵀ :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff _ _).mp hso.1)
  simp only [so3ExpRetraction_apply, crossProductMatrixCLM_apply, so3Adjoint_apply, hinv]
  exact (_root_.Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup hso v).symm

/-- Continuous linear map extracting the axial vector `skewAxialVec A` of a `3 × 3` matrix `A`. -/
@[expose] def skewAxialVecCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Fin 3 → ℝ) where
  toLinearMap :=
    { toFun := skewAxialVec
      map_add' := skewAxialVec_add
      map_smul' := fun c A ↦ by ext i; fin_cases i <;> simp [skewAxialVec_def] }
  cont := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp only [LinearMap.coe_mk, AddHom.coe_mk, skewAxialVec_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    · exact (continuous_id.matrix_elem 1 2).neg
    · exact continuous_id.matrix_elem 0 2
    · exact (continuous_id.matrix_elem 0 1).neg

@[simp, grind =]
theorem skewAxialVecCLM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skewAxialVecCLM A = skewAxialVec A := rfl

/-- Lie-algebra-level right-trivialized differential `d exp_x : ℝ³ →L[ℝ] ℝ³` of the `SO(3)`
exponential retraction, extracted via `skewAxialVecCLM` from `matrixRightTrivDiffCLM`. -/
@[expose] noncomputable def so3DRet (x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  skewAxialVecCLM.comp (matrixRightTrivDiffCLM so3ExpRetraction x)

theorem so3DRet_def (x : Fin 3 → ℝ) :
    so3DRet x = skewAxialVecCLM.comp (matrixRightTrivDiffCLM so3ExpRetraction x) := rfl

@[simp, grind =]
theorem so3DRet_apply (x η : Fin 3 → ℝ) :
    so3DRet x η = skewAxialVec (matrixRightTrivDiff so3ExpRetraction x η) := rfl

private def matrixTransposeCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toLinearMap := Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ
  cont := continuous_matrix fun i j ↦ continuous_id.matrix_elem j i

/-- `matrixRightTrivDiff so3ExpRetraction x η` is skew-symmetric for all `x, η : Fin 3 → ℝ`. -/
theorem transpose_matrixRightTrivDiff_so3ExpRetraction (x η : Fin 3 → ℝ) :
    (matrixRightTrivDiff so3ExpRetraction x η)ᵀ = -matrixRightTrivDiff so3ExpRetraction x η := by
  have hRet : IsMatrixRetractionOn crossProductMatrixCLM so3ExpRetraction Set.univ :=
    isMatrixRetractionOn_exp_crossProductMatrix
  have hdiff := hRet.differentiableAt (Set.mem_univ x)
  have hinv : (so3ExpRetraction x)⁻¹ = (so3ExpRetraction x)ᵀ :=
    Matrix.inv_eq_right_inv
      ((Matrix.mem_orthogonalGroup_iff _ _).mp (exp_crossProductMatrix_mem_so3 x).1)
  have hc : HasDerivAt (fun ε : ℝ ↦ x + ε • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x
  have hf : HasDerivAt (fun ε : ℝ ↦ so3ExpRetraction (x + ε • η))
      (fderiv ℝ so3ExpRetraction x η) 0 := by
    have hg : HasFDerivAt so3ExpRetraction (fderiv ℝ so3ExpRetraction x)
        ((fun ε : ℝ ↦ x + ε • η) 0) := by
      simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
    exact hg.comp_hasDerivAt 0 hc
  have hft : HasDerivAt (fun ε : ℝ ↦ (so3ExpRetraction (x + ε • η))ᵀ)
      (fderiv ℝ so3ExpRetraction x η)ᵀ 0 :=
    matrixTransposeCLM.hasFDerivAt.comp_hasDerivAt 0 hf
  have horth : (fun ε : ℝ ↦ so3ExpRetraction (x + ε • η) * (so3ExpRetraction (x + ε • η))ᵀ) =ᶠ[𝓝 0]
      fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := Eventually.of_forall fun ε ↦
    (Matrix.mem_orthogonalGroup_iff _ _).mp (exp_crossProductMatrix_mem_so3 _).1
  have hzero := ((hf.fun_mul hft).congr_of_eventuallyEq horth.symm).unique (hasDerivAt_const 0 1)
  simp only [zero_smul, add_zero] at hzero
  rw [matrixRightTrivDiff_def, hinv]
  have htr : (fderiv ℝ so3ExpRetraction x η * (so3ExpRetraction x)ᵀ)ᵀ =
      so3ExpRetraction x * (fderiv ℝ so3ExpRetraction x η)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [← htr, add_comm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- `so3DRet` satisfies `HasMatrixRightTrivDiffOn` globally on `Set.univ` for `so3ExpRetraction`. -/
theorem hasMatrixRightTrivDiffOn_so3ExpRetraction :
    HasMatrixRightTrivDiffOn crossProductMatrixCLM so3ExpRetraction so3DRet Set.univ := by
  have hRet : IsMatrixRetractionOn crossProductMatrixCLM so3ExpRetraction Set.univ :=
    isMatrixRetractionOn_exp_crossProductMatrix
  intro x hx
  rw [hasMatrixRightTrivDiffAt_iff_matrixRightTrivDiff (hRet.isUnit hx)]
  exact fun η ↦ crossProductMatrix_skewAxialVec_of_transpose_eq_neg
    (transpose_matrixRightTrivDiff_so3ExpRetraction x η)

/-- There exists an open negation-symmetric neighborhood `V` of `0` in `Fin 3 → ℝ` on which
`so3DRet x` is invertible and satisfies the inverse adjoint identity
`(so3DRet (-x)).inverse = (so3DRet x).inverse.comp (so3Adjoint (so3ExpRetraction x))`. -/
theorem exists_open_symm_nhds_isInvertible_so3DRet :
    ∃ V : Set (Fin 3 → ℝ), 0 ∈ V ∧ IsOpen V ∧ (∀ x ∈ V, -x ∈ V) ∧
      (∀ x ∈ V, (so3DRet x).IsInvertible) ∧
      ∀ x ∈ V, (so3DRet (-x)).inverse =
        (so3DRet x).inverse.comp (so3Adjoint (so3ExpRetraction x)) := by
  have hRet : IsMatrixRetractionOn crossProductMatrixCLM so3ExpRetraction Set.univ :=
    isMatrixRetractionOn_exp_crossProductMatrix
  have hSymm : IsSymmetricRetractionOn so3ExpRetraction Set.univ :=
    isSymmetricRetractionOn_exp_crossProductMatrix
  have h0 : so3DRet 0 = ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :=
    dRet_zero_eq_id hRet.hasFDerivAt_zero hRet.map_zero crossProductMatrixCLM_injective
      (hasMatrixRightTrivDiffOn_so3ExpRetraction 0 (Set.mem_univ 0))
  have htop : ContDiff ℝ (⊤ : ℕ∞) so3ExpRetraction :=
    contDiff_exp_matrix_fin3.comp crossProductMatrixCLM.contDiff
  have hcont_dRet : Continuous so3DRet := by
    have heq : so3DRet = fun x ↦ skewAxialVecCLM.comp
        (((ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)).flip
          (so3ExpRetraction (-x))).comp (fderiv ℝ so3ExpRetraction x)) := by
      refine funext fun x ↦ ContinuousLinearMap.ext fun η ↦ ?_
      rw [so3DRet_apply, matrixRightTrivDiff_def, ← hSymm.map_neg_eq_inv (Set.mem_univ x)]
      rfl
    exact heq ▸ continuous_const.clm_comp
      (((ContinuousLinearMap.mul ℝ (Matrix (Fin 3) (Fin 3) ℝ)).flip.continuous.comp
        (htop.continuous.comp continuous_neg)).clm_comp (htop.continuous_fderiv (by simp)))
  obtain ⟨V, h0V, hVopen, hVsymm, hVinv⟩ :=
    exists_open_symm_nhds_isInvertible_dRet hcont_dRet.continuousAt h0
  refine ⟨V, h0V, hVopen, hVsymm, hVinv, fun x hx ↦ ?_⟩
  have hdiff : ∀ z v, matrixRightTrivDiff so3ExpRetraction z v =
      crossProductMatrixCLM (so3DRet z v) := fun z ↦
    (hasMatrixRightTrivDiffAt_iff_matrixRightTrivDiff (hRet.isUnit (Set.mem_univ z))).mp
      (hasMatrixRightTrivDiffOn_so3ExpRetraction z (Set.mem_univ z))
  exact dRet_neg_inverse_eq_dRet_inverse_comp_ad
    (Eventually.of_forall fun z ↦ hSymm.mul_neg_self (Set.mem_univ z))
    (hRet.isUnit (Set.mem_univ x)) (hSymm.map_neg_eq_inv (Set.mem_univ x))
    (hRet.differentiableAt (Set.mem_univ x)) (hRet.differentiableAt (Set.mem_univ (-x)))
    crossProductMatrixCLM_injective (crossProductMatrixCLM_so3Adjoint_so3ExpRetraction x)
    (hdiff x) (hdiff (-x)) (hVinv x hx) (hVinv (-x) (hVsymm x hx))

/-- Forward-Euler `1 × 1` matrix retraction `x ↦ (1 + x) • 1` on `ℝ`, used as a sharpness
witness distinguishing general `C¹` retractions from symmetric retractions. -/
@[expose] def forwardEulerMatrixRetraction (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (1 + x) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem forwardEulerMatrixRetraction_def (x : ℝ) :
    forwardEulerMatrixRetraction x = (1 + x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl

@[simp, grind =]
theorem forwardEulerMatrixRetraction_apply (x : ℝ) (i j : Fin 1) :
    forwardEulerMatrixRetraction x i j = (if i = j then 1 + x else 0) := by
  fin_cases i; fin_cases j; simp [forwardEulerMatrixRetraction_def]

/-- `forwardEulerMatrixRetraction` is a valid `IsMatrixRetractionOn` on `Ioo (-1/2) (1/2)`. -/
theorem isMatrixRetractionOn_forwardEulerMatrixRetraction :
    IsMatrixRetractionOn
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 1) (Fin 1) ℝ))
      forwardEulerMatrixRetraction (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  have hfe : forwardEulerMatrixRetraction = fun x : ℝ ↦
      (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 1) (Fin 1) ℝ)) x :=
    funext fun x ↦ by simp [forwardEulerMatrixRetraction_def, add_smul]
  refine ⟨by norm_num, isOpen_Ioo, ?_, ?_, ?_, ?_⟩
  · simp [forwardEulerMatrixRetraction_def]
  · rw [hfe]
    exact ((hasFDerivAt_const (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : ℝ)).add
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : Matrix (Fin 1) (Fin 1) ℝ)).hasFDerivAt
        (x := 0))).congr_fderiv (zero_add _)
  · intro ξ hξ
    rw [Matrix.isUnit_iff_isUnit_det, forwardEulerMatrixRetraction_def, Matrix.det_smul,
      Fintype.card_fin, pow_one, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    linarith [hξ.1]
  · rw [hfe]
    exact (contDiff_const.add ((ContinuousLinearMap.id ℝ ℝ).smulRight _).contDiff).contDiffOn

/-- **Sharpness witness**: `forwardEulerMatrixRetraction` is **not** a symmetric retraction on
`Ioo (-1/2) (1/2)`, since `(1 - ξ)(1 + ξ) = 1 - ξ² ≠ 1` at `ξ = 1/4`. -/
theorem not_isSymmetricRetractionOn_forwardEulerMatrixRetraction :
    ¬ IsSymmetricRetractionOn forwardEulerMatrixRetraction (Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  intro hsymm
  have hmem : (1 / 4 : ℝ) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hmul := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hsymm.neg_mul_self hmem)
  simp [forwardEulerMatrixRetraction_def, Matrix.mul_apply] at hmul
  norm_num at hmul

end SO3ExponentialRetraction

section AbelianLiePoissonAndWitnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Abelian Instantiation of `IsDiscreteLiePoisson`**: when `invDRet _ = ContinuousLinearMap.id`,
the discrete Lie–Poisson equations reduce to discrete conservation of linear momentum
`μ_{k+1} = μ_k` across every interior node. -/
theorem isDiscreteLiePoisson_id_iff (h : ℝ) {N : ℕ}
    (ω : Fin N → E) (μ : Fin N → StrongDual ℝ E) :
    IsDiscreteLiePoisson (fun _ ↦ ContinuousLinearMap.id ℝ E) h ω μ ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N), μ ⟨k.1 + 1, hk⟩ = μ k := by
  simp [IsDiscreteLiePoisson]

/-- On `N + 1` panels in an abelian Lie group, `IsDiscreteLiePoisson` with `invDRet _ = id` is
equivalent to `μ k = μ 0` for all `k : Fin (N + 1)`. -/
theorem isDiscreteLiePoisson_id_iff_eq_zero_node (h : ℝ) {N : ℕ}
    (ω : Fin (N + 1) → E) (μ : Fin (N + 1) → StrongDual ℝ E) :
    IsDiscreteLiePoisson (fun _ ↦ ContinuousLinearMap.id ℝ E) h ω μ ↔
      ∀ k : Fin (N + 1), μ k = μ 0 := by
  rw [isDiscreteLiePoisson_id_iff]
  constructor
  · intro hstep k
    refine Fin.induction rfl (fun j ih ↦ ?_) k
    have hjlt : j.castSucc.1 + 1 < N + 1 := by simp [Fin.val_castSucc]
    have hsucc : (⟨j.castSucc.1 + 1, hjlt⟩ : Fin (N + 1)) = j.succ := Fin.ext rfl
    exact (hsucc ▸ hstep j.castSucc hjlt).trans ih
  · intro hconst k hk
    rw [hconst ⟨k.1 + 1, hk⟩, hconst k]

/-- Standard quadratic discrete reduced Lagrangian `ℓd(v) = (1 / 2) * v ^ 2` on `ℝ`. -/
@[expose] noncomputable def quadraticReducedLagrangian (v : ℝ) : ℝ := (1 / 2 : ℝ) * v ^ 2

theorem quadraticReducedLagrangian_def (v : ℝ) :
    quadraticReducedLagrangian v = (1 / 2 : ℝ) * v ^ 2 := rfl

@[simp, grind =]
theorem quadraticReducedLagrangian_apply (v : ℝ) :
    quadraticReducedLagrangian v = (1 / 2 : ℝ) * v ^ 2 := rfl

/-- Exact Fréchet derivative of `PaperLib.Dynamics.quadraticReducedLagrangian`:
`fderiv ℝ quadraticReducedLagrangian v = v • ContinuousLinearMap.id ℝ ℝ`. -/
theorem fderiv_quadraticReducedLagrangian (v : ℝ) :
    fderiv ℝ quadraticReducedLagrangian v = v • ContinuousLinearMap.id ℝ ℝ := by
  have hd : HasDerivAt quadraticReducedLagrangian v v := by
    have hprod := ((hasDerivAt_id v).fun_mul (hasDerivAt_id v)).const_mul (1 / 2 : ℝ)
    have hfun : quadraticReducedLagrangian = fun x : ℝ ↦ (1 / 2 : ℝ) * (x * x) :=
      funext fun x ↦ by simp [sq]
    rw [hfun]
    exact hprod.congr_deriv (by dsimp only [id_eq]; ring)
  rw [hd.hasFDerivAt.fderiv]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp [mul_comm]

/-- **Positive constant-velocity witness**: for any time step `h : ℝ`, horizon `N : ℕ`, and
constant velocity `v₀ : ℝ`, `ω = fun _ : Fin N ↦ v₀` satisfies both `IsDiscreteLiePoisson` and
discrete variational stationarity for `quadraticReducedLagrangian`. -/
theorem isDiscreteLiePoisson_id_quadratic_const (h v₀ : ℝ) (N : ℕ) :
    IsDiscreteLiePoisson (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) h (fun _ : Fin N ↦ v₀)
      (fun k ↦ fderiv ℝ quadraticReducedLagrangian ((fun _ : Fin N ↦ v₀) k)) ∧
    ∀ η : Fin (N + 1) → ℝ, VariationalIntegrator.IsFixedEndpointVariation η →
      ∑ k : Fin N,
        fderiv ℝ quadraticReducedLagrangian v₀ (-η k.castSucc + η k.succ) = 0 := by
  have hLP : IsDiscreteLiePoisson (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) h
      (fun _ : Fin N ↦ v₀)
      (fun k ↦ fderiv ℝ quadraticReducedLagrangian ((fun _ : Fin N ↦ v₀) k)) :=
    (isDiscreteLiePoisson_id_iff h _ _).mpr fun _ _ ↦ rfl
  exact ⟨hLP, by simpa using (forall_fixedEndpointVariation_fderiv_eq_zero_iff_isDiscreteLiePoisson
    (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) h quadraticReducedLagrangian
    (fun _ : Fin N ↦ v₀)).mpr hLP⟩

/-- **Negative velocity-spike witness**: on `N = 2` steps, the velocity spike `![1, 0]` violates
`IsDiscreteLiePoisson` for `quadraticReducedLagrangian` and admits an explicit fixed-endpoint
variation `η = ![0, 1, 0]` with nonzero first variation (`= 1 ≠ 0`). -/
theorem not_isDiscreteLiePoisson_id_quadratic_spike (h : ℝ) :
    ¬ IsDiscreteLiePoisson (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) h (![1, 0] : Fin 2 → ℝ)
        (fun k ↦ fderiv ℝ quadraticReducedLagrangian ((![1, 0] : Fin 2 → ℝ) k)) ∧
    ∃ η : Fin 3 → ℝ, VariationalIntegrator.IsFixedEndpointVariation η ∧
      ∑ k : Fin 2,
        fderiv ℝ quadraticReducedLagrangian ((![1, 0] : Fin 2 → ℝ) k)
          (-η k.castSucc + η k.succ) ≠ 0 := by
  refine ⟨fun hLP ↦ ?_, ![0, 1, 0], ⟨rfl, rfl⟩, ?_⟩
  · have h01 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1)
      ((isDiscreteLiePoisson_id_iff h _ _).mp hLP 0 (by decide))
    simp [fderiv_quadraticReducedLagrangian] at h01
  · rw [Fin.sum_univ_two]
    simp [fderiv_quadraticReducedLagrangian]

end AbelianLiePoissonAndWitnesses

end PaperLib.Dynamics

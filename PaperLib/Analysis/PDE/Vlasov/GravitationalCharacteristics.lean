module

public import PaperLib.Analysis.ODE.LiouvilleFlow
public import PaperLib.Analysis.PDE.Vlasov.WallMaxwellian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.ODE.InitialCondition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gravitational Characteristics for Horizontally-Periodic Half-Space Vlasov Transport

This module develops the admissible gravitational potential predicate, phase-space vector field,
global `C¹` characteristic flow, Liouville volume preservation, energy conservation, quotient
descent to the horizontally-periodic upper half-space `𝕋² × ℝ`, and concrete non-vacuity witnesses
for kinetic transport under a uniform downward gravitational field perturbed by a `C²`
horizontally-periodic potential vanishing on `{x₃ = 0}`.

## Main declarations

- `KineticTransport.totalGravPotential`, `KineticTransport.IsGravPotential`,
  `KineticTransport.gradient_totalGravPotential`,
  `KineticTransport.gradient_totalGravPotential_periodic`,
  `KineticTransport.vertical_force_bounds`, `KineticTransport.vertical_force_bounds_half`,
  `KineticTransport.gravPhaseField`, `KineticTransport.contDiff_gravPhaseField`,
  `KineticTransport.lipschitzWith_gravPhaseField`, `KineticTransport.trace_fderiv_gravPhaseField`
- `KineticTransport.gravCharFlow`, `KineticTransport.gravCharPos`,
  `KineticTransport.gravCharVel`, `KineticTransport.gravCharPos_self`,
  `KineticTransport.gravCharVel_self`, `KineticTransport.hasDerivAt_gravCharPos`,
  `KineticTransport.hasDerivAt_gravCharVel`, `KineticTransport.gravCharPos_group`,
  `KineticTransport.gravCharVel_group`, `KineticTransport.gravCharPos_latticeShift`,
  `KineticTransport.gravCharVel_latticeShift`, `KineticTransport.contDiff_gravCharFlow`,
  `KineticTransport.det_fderiv_gravCharFlow`, `KineticTransport.measurePreserving_gravCharFlow`,
  `KineticTransport.gravChar_energy_conserved`, `KineticTransport.halfSpaceLift`,
  `KineticTransport.projToHalfSpace_halfSpaceLift`,
  `KineticTransport.exists_latticeShift_eq_of_projToHalfSpace_eq`,
  `KineticTransport.gravCharPosHS`, `KineticTransport.gravCharVelHS`,
  `KineticTransport.projToHalfSpace_gravCharPos`, `KineticTransport.gravCharVel_eq_gravCharVelHS`
- `KineticTransport.isGravPotential_zero`, `KineticTransport.sampleGravPerturbation`,
  `KineticTransport.exists_isGravPotential_sampleGravPerturbation`
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology Real

namespace KineticTransport

/-! ### 1. Gravitational Potential Predicate and Phase Vector Field -/

/-- Total gravitational potential `Φ(x) = g x₃ + φ(x)` on `ℝ³`. -/
public noncomputable def totalGravPotential (g : ℝ) (φ : Pos3 → ℝ) (x : Pos3) : ℝ :=
  g * x 2 + φ x

/-- Definitional characterization of `totalGravPotential`. -/
theorem totalGravPotential_def (g : ℝ) (φ : Pos3 → ℝ) :
    totalGravPotential g φ = fun x : Pos3 ↦ g * x 2 + φ x := by
  rfl

@[simp]
theorem totalGravPotential_apply (g : ℝ) (φ : Pos3 → ℝ) (x : Pos3) :
    totalGravPotential g φ x = g * x 2 + φ x := by
  rfl

/-- Admissibility predicate for a horizontally-periodic, `C²` gravitational perturbation `φ` on
`ℝ³` with gravity `g > 0`, vertical Hessian decay rate `ϱ₁ > 0`, Hessian bound `ϱ₂ ≥ 0`, and
gradient bound `0 ≤ ϱ₃ ≤ g / 2`. -/
public def IsGravPotential (g ϱ₁ ϱ₂ ϱ₃ : ℝ) (φ : Pos3 → ℝ) : Prop :=
  0 < g ∧ 0 < ϱ₁ ∧ 0 ≤ ϱ₂ ∧ 0 ≤ ϱ₃ ∧ ϱ₃ ≤ g / 2 ∧
    ContDiff ℝ 2 φ ∧
    (∀ m n : ℤ, ∀ x : Pos3, φ (latticeShift m n x) = φ x) ∧
    (∀ x : Pos3, x 2 = 0 → φ x = 0) ∧
    (∀ x : Pos3, ‖gradient φ x‖ ≤ ϱ₃) ∧
    (∀ x : Pos3, ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂) ∧
    (∀ x : Pos3, 0 ≤ x 2 → Real.exp (ϱ₁ * x 2) * ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂)

/-- Definitional characterization of `IsGravPotential`. -/
theorem isGravPotential_def (g ϱ₁ ϱ₂ ϱ₃ : ℝ) (φ : Pos3 → ℝ) :
    IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ =
      (0 < g ∧ 0 < ϱ₁ ∧ 0 ≤ ϱ₂ ∧ 0 ≤ ϱ₃ ∧ ϱ₃ ≤ g / 2 ∧
        ContDiff ℝ 2 φ ∧
        (∀ m n : ℤ, ∀ x : Pos3, φ (latticeShift m n x) = φ x) ∧
        (∀ x : Pos3, x 2 = 0 → φ x = 0) ∧
        (∀ x : Pos3, ‖gradient φ x‖ ≤ ϱ₃) ∧
        (∀ x : Pos3, ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂) ∧
        (∀ x : Pos3, 0 ≤ x 2 → Real.exp (ϱ₁ * x 2) * ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂)) := by
  rfl

@[simp]
theorem isGravPotential_iff (g ϱ₁ ϱ₂ ϱ₃ : ℝ) (φ : Pos3 → ℝ) :
    IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ ↔
      (0 < g ∧ 0 < ϱ₁ ∧ 0 ≤ ϱ₂ ∧ 0 ≤ ϱ₃ ∧ ϱ₃ ≤ g / 2 ∧
        ContDiff ℝ 2 φ ∧
        (∀ m n : ℤ, ∀ x : Pos3, φ (latticeShift m n x) = φ x) ∧
        (∀ x : Pos3, x 2 = 0 → φ x = 0) ∧
        (∀ x : Pos3, ‖gradient φ x‖ ≤ ϱ₃) ∧
        (∀ x : Pos3, ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂) ∧
        (∀ x : Pos3, 0 ≤ x 2 → Real.exp (ϱ₁ * x 2) * ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂)) := by
  rfl

section PotentialAPI

variable {g ϱ₁ ϱ₂ ϱ₃ : ℝ} {φ : Pos3 → ℝ}

/-- Gravity constant is strictly positive. -/
theorem IsGravPotential.g_pos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : 0 < g := by
  exact hφ.1

/-- Vertical decay rate `ϱ₁` is strictly positive. -/
theorem IsGravPotential.ϱ₁_pos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : 0 < ϱ₁ := by
  exact hφ.2.1

/-- Hessian bound `ϱ₂` is nonnegative. -/
theorem IsGravPotential.ϱ₂_nonneg (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : 0 ≤ ϱ₂ := by
  exact hφ.2.2.1

/-- Gradient bound `ϱ₃` is nonnegative. -/
theorem IsGravPotential.ϱ₃_nonneg (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : 0 ≤ ϱ₃ := by
  exact hφ.2.2.2.1

/-- Perturbation gradient is bounded by half the gravitational acceleration. -/
theorem IsGravPotential.ϱ₃_le (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : ϱ₃ ≤ g / 2 := by
  exact hφ.2.2.2.2.1

/-- Perturbation potential `φ` is `C²`. -/
theorem IsGravPotential.contDiff (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) : ContDiff ℝ 2 φ := by
  exact hφ.2.2.2.2.2.1

/-- Perturbation potential `φ` is horizontally `ℤ²`-periodic. -/
theorem IsGravPotential.periodic (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (m n : ℤ) (x : Pos3) :
    φ (latticeShift m n x) = φ x := by
  exact hφ.2.2.2.2.2.2.1 m n x

/-- Perturbation potential `φ` vanishes on the boundary plane `{x₃ = 0}`. -/
theorem IsGravPotential.bdry_zero (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) {x : Pos3} (hx : x 2 = 0) :
    φ x = 0 := by
  exact hφ.2.2.2.2.2.2.2.1 x hx

/-- Uniform gradient norm bound `‖∇φ(x)‖ ≤ ϱ₃`. -/
theorem IsGravPotential.grad_le (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) :
    ‖gradient φ x‖ ≤ ϱ₃ := by
  exact hφ.2.2.2.2.2.2.2.2.1 x

/-- Uniform Hessian operator-norm bound `‖D(∇φ)(x)‖ ≤ ϱ₂`. -/
theorem IsGravPotential.hess_le (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) :
    ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂ := by
  exact hφ.2.2.2.2.2.2.2.2.2.1 x

/-- Exponential vertical decay bound on the Hessian in the upper half-space. -/
theorem IsGravPotential.hess_decay (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) {x : Pos3} (hx : 0 ≤ x 2) :
    Real.exp (ϱ₁ * x 2) * ‖fderiv ℝ (gradient φ) x‖ ≤ ϱ₂ := by
  exact hφ.2.2.2.2.2.2.2.2.2.2 x hx

/-- `φ` is everywhere differentiable. -/
theorem IsGravPotential.differentiable (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    Differentiable ℝ φ :=
  hφ.contDiff.differentiable two_ne_zero

/-- The gradient `∇φ` is `C¹`. -/
theorem IsGravPotential.contDiff_gradient (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    ContDiff ℝ 1 (gradient φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.contDiff.fderiv_right (m := 1) (by norm_num)
  have heq : gradient φ = (InnerProductSpace.toDual ℝ Pos3).symm.toContinuousLinearMap ∘
      fderiv ℝ φ := by
    ext x i
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ Pos3).symm.toContinuousLinearMap.contDiff.comp h1

/-- The gradient `∇φ` is globally `ϱ₂`-Lipschitz. -/
theorem IsGravPotential.lipschitzWith_gradient (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    LipschitzWith ⟨ϱ₂, hφ.ϱ₂_nonneg⟩ (gradient φ) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (hφ.contDiff_gradient.differentiable one_ne_zero) ?_
  intro x
  exact_mod_cast hφ.hess_le x

private lemma inner_verticalVec (g : ℝ) (x : Pos3) :
    inner ℝ (WithLp.toLp 2 ![0, 0, g] : Pos3) x = g * x 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

private lemma latticeShift_eq_add (m n : ℤ) (x : Pos3) :
    latticeShift m n x = x + WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [latticeShift_apply]

/-- Gradient of the total gravitational potential: `∇Φ(x) = (0, 0, g) + ∇φ(x)`. -/
theorem gradient_totalGravPotential (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) :
    gradient (totalGravPotential g φ) x = WithLp.toLp 2 ![0, 0, g] + gradient φ x := by
  have hlin : HasFDerivAt (fun y : Pos3 ↦ g * y 2)
      (InnerProductSpace.toDual ℝ Pos3 (WithLp.toLp 2 ![0, 0, g])) x := by
    have h1 : (fun y : Pos3 ↦ g * y 2) =
        fun y : Pos3 ↦ inner ℝ (WithLp.toLp 2 ![0, 0, g] : Pos3) y :=
      funext fun y ↦ (inner_verticalVec g y).symm
    rw [h1]
    exact (innerSL ℝ (WithLp.toLp 2 ![0, 0, g] : Pos3)).hasFDerivAt
  have hsum : HasGradientAt (totalGravPotential g φ)
      (WithLp.toLp 2 ![0, 0, g] + gradient φ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hlin.add (hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable x).hasGradientAt)
  exact hsum.gradient

/-- The gradient of `totalGravPotential` is horizontally `ℤ²`-periodic. -/
theorem gradient_totalGravPotential_periodic (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (x : Pos3) :
    gradient (totalGravPotential g φ) (latticeShift m n x) =
      gradient (totalGravPotential g φ) x := by
  rw [gradient_totalGravPotential hφ, gradient_totalGravPotential hφ]
  congr 1
  set c : Pos3 := WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0]
  have hshift : (fun y : Pos3 ↦ φ (y + c)) = φ := by
    ext y
    rw [← latticeShift_eq_add]
    exact hφ.periodic m n y
  have hfd : HasFDerivAt (fun y : Pos3 ↦ φ (y + c)) (fderiv ℝ φ (x + c)) x := by
    have hadd : HasFDerivAt (fun y : Pos3 ↦ y + c) (ContinuousLinearMap.id ℝ Pos3) x :=
      ((hasFDerivAt_id x).add (hasFDerivAt_const c x)).congr_fderiv (by simp)
    exact ((hφ.differentiable (x + c)).hasFDerivAt.comp x hadd).congr_fderiv (by simp)
  rw [hshift] at hfd
  have hfeq : fderiv ℝ φ (x + c) = fderiv ℝ φ x := hfd.fderiv.symm
  rw [latticeShift_eq_add]
  change (InnerProductSpace.toDual ℝ Pos3).symm (fderiv ℝ φ (x + c)) =
    (InnerProductSpace.toDual ℝ Pos3).symm (fderiv ℝ φ x)
  rw [hfeq]

/-- Sharp vertical force bounds `g - ϱ₃ ≤ ∂₃Φ(x) ≤ g + ϱ₃`. -/
theorem vertical_force_bounds (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) :
    g - ϱ₃ ≤ gradient (totalGravPotential g φ) x 2 ∧
      gradient (totalGravPotential g φ) x 2 ≤ g + ϱ₃ := by
  rw [gradient_totalGravPotential hφ]
  have hcoord : |gradient φ x 2| ≤ ϱ₃ :=
    (PiLp.norm_apply_le (gradient φ x) 2).trans (hφ.grad_le x)
  have habs := abs_le.mp hcoord
  simp only [PiLp.add_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  constructor <;> linarith

/-- Half-gravity vertical force bounds `g / 2 ≤ ∂₃Φ(x) ≤ 3 g / 2`. -/
theorem vertical_force_bounds_half (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (x : Pos3) :
    g / 2 ≤ gradient (totalGravPotential g φ) x 2 ∧
      gradient (totalGravPotential g φ) x 2 ≤ 3 * g / 2 := by
  have hb := vertical_force_bounds hφ x
  have hϱ := hφ.ϱ₃_le
  constructor <;> linarith

/-- Gravitational characteristic phase-space vector field `(x, v) ↦ (v, -∇Φ(x))`. -/
public noncomputable def gravPhaseField (g : ℝ) (φ : Pos3 → ℝ) (p : Pos3 × Vel3) :
    Pos3 × Vel3 :=
  (p.2, -gradient (totalGravPotential g φ) p.1)

/-- Definitional characterization of `gravPhaseField`. -/
theorem gravPhaseField_def (g : ℝ) (φ : Pos3 → ℝ) :
    gravPhaseField g φ = fun p : Pos3 × Vel3 ↦ (p.2, -gradient (totalGravPotential g φ) p.1) := by
  rfl

@[simp]
theorem gravPhaseField_apply (g : ℝ) (φ : Pos3 → ℝ) (p : Pos3 × Vel3) :
    gravPhaseField g φ p = (p.2, -gradient (totalGravPotential g φ) p.1) := by
  rfl

/-- The gravitational phase vector field is `C¹`. -/
theorem contDiff_gravPhaseField (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    ContDiff ℝ 1 (gravPhaseField g φ) := by
  have heq : gravPhaseField g φ =
      fun p : Pos3 × Vel3 ↦ (p.2, -(WithLp.toLp 2 ![0, 0, g] + gradient φ p.1)) := by
    ext p : 1
    simp [gravPhaseField_apply, gradient_totalGravPotential hφ]
  rw [heq]
  exact contDiff_snd.prodMk ((contDiff_const.add (hφ.contDiff_gradient.comp contDiff_fst)).neg)

/-- The gravitational phase vector field is globally Lipschitz with constant `max 1 ϱ₂`. -/
theorem lipschitzWith_gravPhaseField (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    LipschitzWith (max 1 ⟨ϱ₂, hφ.ϱ₂_nonneg⟩) (gravPhaseField g φ) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  have h1 : dist (gravPhaseField g φ p).1 (gravPhaseField g φ q).1 ≤
      (max 1 ϱ₂) * dist p q := by
    have hle : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    have hmax : (1 : ℝ) ≤ max 1 ϱ₂ := le_max_left _ _
    simp only [gravPhaseField_apply]
    nlinarith [dist_nonneg (x := p) (y := q)]
  have h2 : dist (gravPhaseField g φ p).2 (gravPhaseField g φ q).2 ≤
      (max 1 ϱ₂) * dist p q := by
    simp only [gravPhaseField_apply, gradient_totalGravPotential hφ]
    rw [dist_neg_neg, dist_add_left]
    have hlip := hφ.lipschitzWith_gradient.dist_le_mul p.1 q.1
    have hle : dist p.1 q.1 ≤ dist p q := le_max_left _ _
    have hmax : ϱ₂ ≤ max 1 ϱ₂ := le_max_right _ _
    have hϱ₂ : 0 ≤ ϱ₂ := hφ.ϱ₂_nonneg
    calc dist (gradient φ p.1) (gradient φ q.1)
        ≤ ϱ₂ * dist p.1 q.1 := by exact_mod_cast hlip
      _ ≤ ϱ₂ * dist p q := mul_le_mul_of_nonneg_left hle hϱ₂
      _ ≤ max 1 ϱ₂ * dist p q := mul_le_mul_of_nonneg_right hmax dist_nonneg
  have hdist : dist (gravPhaseField g φ p) (gravPhaseField g φ q) =
      max (dist (gravPhaseField g φ p).1 (gravPhaseField g φ q).1)
        (dist (gravPhaseField g φ p).2 (gravPhaseField g φ q).2) := rfl
  rw [hdist]
  exact_mod_cast max_le h1 h2

/-- The gravitational phase vector field is divergence-free: `tr(D(v, -∇Φ(x))) = 0`. -/
theorem trace_fderiv_gravPhaseField (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (p : Pos3 × Vel3) :
    LinearMap.trace ℝ (Pos3 × Vel3)
      (fderiv ℝ (gravPhaseField g φ) p : (Pos3 × Vel3) →ₗ[ℝ] (Pos3 × Vel3)) = 0 := by
  set A : Pos3 →L[ℝ] Vel3 := -(fderiv ℝ (gradient φ) p.1)
  have hfd : HasFDerivAt (gravPhaseField g φ)
      ((ContinuousLinearMap.snd ℝ Pos3 Vel3).prod
        (A.comp (ContinuousLinearMap.fst ℝ Pos3 Vel3))) p := by
    have heq : gravPhaseField g φ =
        fun q : Pos3 × Vel3 ↦ (q.2, -(WithLp.toLp 2 ![0, 0, g] + gradient φ q.1)) := by
      ext q : 1
      simp [gravPhaseField_apply, gradient_totalGravPotential hφ]
    rw [heq]
    have h1 : HasFDerivAt (fun q : Pos3 × Vel3 ↦ q.2)
        (ContinuousLinearMap.snd ℝ Pos3 Vel3) p := hasFDerivAt_snd
    have hgrad : HasFDerivAt (fun q : Pos3 × Vel3 ↦ gradient φ q.1)
        ((fderiv ℝ (gradient φ) p.1).comp (ContinuousLinearMap.fst ℝ Pos3 Vel3)) p :=
      ((hφ.contDiff_gradient.differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : Pos3 × Vel3 ↦ -(WithLp.toLp 2 ![0, 0, g] + gradient φ q.1))
        (A.comp (ContinuousLinearMap.fst ℝ Pos3 Vel3)) p := by
      have hadd := (hasFDerivAt_const (WithLp.toLp 2 ![0, 0, g] : Pos3) p).add hgrad
      exact hadd.neg.congr_fderiv (by simp [A])
    exact h1.prodMk h2
  rw [hfd.fderiv]
  set T : (Pos3 × Vel3) →ₗ[ℝ] (Pos3 × Vel3) :=
    (((ContinuousLinearMap.snd ℝ Pos3 Vel3).prod
      (A.comp (ContinuousLinearMap.fst ℝ Pos3 Vel3))) : (Pos3 × Vel3) →ₗ[ℝ] (Pos3 × Vel3))
  have hdecomp : T =
      (LinearMap.inl ℝ Pos3 Vel3).comp (LinearMap.snd ℝ Pos3 Vel3) +
      (LinearMap.inr ℝ Pos3 Vel3).comp
        ((A : Pos3 →ₗ[ℝ] Vel3).comp (LinearMap.fst ℝ Pos3 Vel3)) := by
    refine LinearMap.ext fun ⟨dx, dv⟩ ↦ ?_
    simp [T]
  rw [hdecomp, map_add]
  have htr1 : LinearMap.trace ℝ (Pos3 × Vel3)
      ((LinearMap.inl ℝ Pos3 Vel3).comp (LinearMap.snd ℝ Pos3 Vel3)) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have h0 : (LinearMap.snd ℝ Pos3 Vel3).comp (LinearMap.inl ℝ Pos3 Vel3) = 0 := by
      ext dx; simp
    rw [h0, map_zero]
  have htr2 : LinearMap.trace ℝ (Pos3 × Vel3)
      ((LinearMap.inr ℝ Pos3 Vel3).comp
        ((A : Pos3 →ₗ[ℝ] Vel3).comp (LinearMap.fst ℝ Pos3 Vel3))) = 0 := by
    rw [LinearMap.trace_comp_comm']
    have h0 : ((A : Pos3 →ₗ[ℝ] Vel3).comp (LinearMap.fst ℝ Pos3 Vel3)).comp
        (LinearMap.inr ℝ Pos3 Vel3) = 0 := by
      ext dv; simp
    rw [h0, map_zero]
  rw [htr1, htr2, add_zero]

end PotentialAPI

/-! ### 2. Global Gravitational Characteristic Flow, Liouville's Theorem, and Energy Conservation -/

section CharFlow

variable {g ϱ₁ ϱ₂ ϱ₃ : ℝ} {φ : Pos3 → ℝ}

/-- Global gravitational characteristic flow `τ ↦ Φ_τ(x, v)` on `ℝ³ × ℝ³`. -/
public noncomputable def gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (τ : ℝ)
    (p : Pos3 × Vel3) : Pos3 × Vel3 :=
  TauCeti.flowOfLipschitz (gravPhaseField g φ) (lipschitzWith_gravPhaseField hφ) τ p

/-- Definitional characterization of `gravCharFlow`. -/
theorem gravCharFlow_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravCharFlow hφ = fun τ p ↦
      TauCeti.flowOfLipschitz (gravPhaseField g φ) (lipschitzWith_gravPhaseField hφ) τ p := by
  rfl

/-- Evaluation formula for `gravCharFlow`. -/
theorem gravCharFlow_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (τ : ℝ) (p : Pos3 × Vel3) :
    gravCharFlow hφ τ p =
      TauCeti.flowOfLipschitz (gravPhaseField g φ) (lipschitzWith_gravPhaseField hφ) τ p := by
  rfl

/-- Position component `X(s; t, x, v)` of the gravitational characteristic passing through `(x, v)`
at time `t`. -/
public noncomputable def gravCharPos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (x : Pos3) (v : Vel3) : Pos3 :=
  (gravCharFlow hφ (s - t) (x, v)).1

/-- Definitional characterization of `gravCharPos`. -/
theorem gravCharPos_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravCharPos hφ = fun s t x v ↦ (gravCharFlow hφ (s - t) (x, v)).1 := by
  rfl

@[simp]
theorem gravCharPos_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ s t x v = (gravCharFlow hφ (s - t) (x, v)).1 := by
  rfl

/-- Velocity component `V(s; t, x, v)` of the gravitational characteristic passing through `(x, v)`
at time `t`. -/
public noncomputable def gravCharVel (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (x : Pos3) (v : Vel3) : Vel3 :=
  (gravCharFlow hφ (s - t) (x, v)).2

/-- Definitional characterization of `gravCharVel`. -/
theorem gravCharVel_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravCharVel hφ = fun s t x v ↦ (gravCharFlow hφ (s - t) (x, v)).2 := by
  rfl

@[simp]
theorem gravCharVel_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ s t x v = (gravCharFlow hφ (s - t) (x, v)).2 := by
  rfl

@[simp]
theorem gravCharFlow_zero (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (p : Pos3 × Vel3) :
    gravCharFlow hφ 0 p = p := by
  rw [gravCharFlow_apply, TauCeti.flowOfLipschitz_apply, ODE.globalSolution_zero]

/-- Flow group property for `gravCharFlow`. -/
theorem gravCharFlow_add (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (τ₁ τ₂ : ℝ) (p : Pos3 × Vel3) :
    gravCharFlow hφ (τ₁ + τ₂) p = gravCharFlow hφ τ₂ (gravCharFlow hφ τ₁ p) := by
  simp only [gravCharFlow_apply, TauCeti.flowOfLipschitz_apply]
  exact ODE.globalSolution_add _ _ p τ₁ τ₂

/-- Evaluating `gravCharPos` at `s = t` recovers `x`. -/
theorem gravCharPos_self (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ t t x v = x := by
  simp [gravCharPos_apply]

/-- Evaluating `gravCharVel` at `s = t` recovers `v`. -/
theorem gravCharVel_self (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ t t x v = v := by
  simp [gravCharVel_apply]

/-- Time-translation invariance of `gravCharPos`. -/
theorem gravCharPos_shift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ s t x v = gravCharPos hφ (s - t) 0 x v := by
  simp [gravCharPos_apply]

/-- Time-translation invariance of `gravCharVel`. -/
theorem gravCharVel_shift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ s t x v = gravCharVel hφ (s - t) 0 x v := by
  simp [gravCharVel_apply]

/-- Differential equation satisfied by `gravCharFlow`. -/
theorem hasDerivAt_gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (p : Pos3 × Vel3) (τ : ℝ) :
    HasDerivAt (fun s ↦ gravCharFlow hφ s p) (gravPhaseField g φ (gravCharFlow hφ τ p)) τ := by
  simpa only [gravCharFlow_def] using
    TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_gravPhaseField hφ) p τ

/-- Position ODE: `(d/ds) X(s; t, x, v) = V(s; t, x, v)`. -/
theorem hasDerivAt_gravCharPos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun r ↦ gravCharPos hφ r t x v) (gravCharVel hφ s t x v) s := by
  have h1 : HasDerivAt (fun r ↦ gravCharFlow hφ (r - t) (x, v))
      (gravPhaseField g φ (gravCharFlow hφ (s - t) (x, v))) s := by
    have hcomp := (hasDerivAt_gravCharFlow hφ (x, v) (s - t)).scomp s
      ((hasDerivAt_id' s).sub_const t)
    exact hcomp.congr_deriv (by simp)
  exact (hasFDerivAt_fst.comp_hasDerivAt s h1).congr_deriv (by simp)

/-- Velocity ODE: `(d/ds) V(s; t, x, v) = -∇Φ(X(s; t, x, v))`. -/
theorem hasDerivAt_gravCharVel (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (t : ℝ) (x : Pos3) (v : Vel3) (s : ℝ) :
    HasDerivAt (fun r ↦ gravCharVel hφ r t x v)
      (-gradient (totalGravPotential g φ) (gravCharPos hφ s t x v)) s := by
  have h1 : HasDerivAt (fun r ↦ gravCharFlow hφ (r - t) (x, v))
      (gravPhaseField g φ (gravCharFlow hφ (s - t) (x, v))) s := by
    have hcomp := (hasDerivAt_gravCharFlow hφ (x, v) (s - t)).scomp s
      ((hasDerivAt_id' s).sub_const t)
    exact hcomp.congr_deriv (by simp)
  exact (hasFDerivAt_snd.comp_hasDerivAt s h1).congr_deriv (by simp)

/-- Group property for characteristic positions. -/
theorem gravCharPos_group (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s r t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ s r (gravCharPos hφ r t x v) (gravCharVel hφ r t x v) =
      gravCharPos hφ s t x v := by
  simp only [gravCharPos_apply, gravCharVel_apply, Prod.mk.eta]
  rw [← gravCharFlow_add, show (r - t) + (s - r) = s - t by ring]

/-- Group property for characteristic velocities. -/
theorem gravCharVel_group (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s r t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ s r (gravCharPos hφ r t x v) (gravCharVel hφ r t x v) =
      gravCharVel hφ s t x v := by
  simp only [gravCharPos_apply, gravCharVel_apply, Prod.mk.eta]
  rw [← gravCharFlow_add, show (r - t) + (s - r) = s - t by ring]

/-- Horizontal `ℤ²`-equivariance of `gravCharFlow`. -/
theorem gravCharFlow_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (τ : ℝ) (x : Pos3) (v : Vel3) :
    gravCharFlow hφ τ (latticeShift m n x, v) =
      (latticeShift m n (gravCharFlow hφ τ (x, v)).1, (gravCharFlow hφ τ (x, v)).2) := by
  set c : Pos3 := WithLp.toLp 2 ![(m : ℝ), (n : ℝ), 0]
  let γ : ℝ → Pos3 × Vel3 := fun s ↦
    (latticeShift m n (gravCharFlow hφ s (x, v)).1, (gravCharFlow hφ s (x, v)).2)
  have hγ : ∀ s, HasDerivAt γ (gravPhaseField g φ (γ s)) s := by
    intro s
    have hflow := hasDerivAt_gravCharFlow hφ (x, v) s
    have h1 : HasDerivAt (fun r ↦ (gravCharFlow hφ r (x, v)).1 + c)
        (gravCharFlow hφ s (x, v)).2 s := by
      have hpos := hasFDerivAt_fst.comp_hasDerivAt s hflow
      simpa using hpos.add_const c
    have h1' : HasDerivAt (fun r ↦ latticeShift m n (gravCharFlow hφ r (x, v)).1)
        (gravCharFlow hφ s (x, v)).2 s := by
      simpa only [latticeShift_eq_add] using h1
    have h2 : HasDerivAt (fun r ↦ (gravCharFlow hφ r (x, v)).2)
        (-gradient (totalGravPotential g φ)
          (latticeShift m n (gravCharFlow hφ s (x, v)).1)) s := by
      rw [gradient_totalGravPotential_periodic hφ m n]
      exact (hasFDerivAt_snd.comp_hasDerivAt s hflow).congr_deriv (by simp)
    exact h1'.prodMk h2
  have heq := TauCeti.eq_flowOfLipschitz (lipschitzWith_gravPhaseField hφ) hγ τ
  have hγ0 : γ 0 = (latticeShift m n x, v) := by simp [γ]
  rw [hγ0] at heq
  exact heq.symm

/-- Horizontal `ℤ²`-equivariance of characteristic positions. -/
theorem gravCharPos_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharPos hφ s t (latticeShift m n x) v = latticeShift m n (gravCharPos hφ s t x v) := by
  simp only [gravCharPos_apply, gravCharFlow_latticeShift]

/-- Horizontal `ℤ²`-invariance of characteristic velocities. -/
theorem gravCharVel_latticeShift (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (m n : ℤ) (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ s t (latticeShift m n x) v = gravCharVel hφ s t x v := by
  simp only [gravCharVel_apply, gravCharFlow_latticeShift]

/-- Joint `C¹` regularity of the gravitational characteristic flow in `(p, τ)`. -/
theorem contDiff_gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    ContDiff ℝ 1 (fun p : (Pos3 × Vel3) × ℝ ↦ gravCharFlow hφ p.2 p.1) := by
  have heq : (fun p : (Pos3 × Vel3) × ℝ ↦ gravCharFlow hφ p.2 p.1) =
      fun p : (Pos3 × Vel3) × ℝ ↦
        ODE.globalSolution (gravPhaseField g φ) (lipschitzWith_gravPhaseField hφ) p.1 p.2 := by
    ext p : 1
    exact TauCeti.flowOfLipschitz_apply (lipschitzWith_gravPhaseField hφ) p.2 p.1
  rw [heq]
  have h1 := ODE.contDiff_globalSolution (n := (0 : ℕ∞)) (gravPhaseField g φ)
    (lipschitzWith_gravPhaseField hφ) (by simpa using contDiff_gravPhaseField hφ)
  simpa using h1

/-- **Liouville determinant identity**: the phase-space Jacobian determinant of `gravCharFlow` is
identically `1`. -/
theorem det_fderiv_gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (τ : ℝ) (p : Pos3 × Vel3) :
    (fderiv ℝ (gravCharFlow hφ τ) p).det = 1 := by
  have h := ODE.det_fderiv_flowOfLipschitz_eq_one_of_trace_zero
    (lipschitzWith_gravPhaseField hφ) (contDiff_gravPhaseField hφ)
    (trace_fderiv_gravPhaseField hφ) τ p
  simpa only [gravCharFlow_def] using h

/-- **Liouville's theorem**: `gravCharFlow hφ τ` preserves Lebesgue measure on `ℝ³ × ℝ³`. -/
theorem measurePreserving_gravCharFlow (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) (τ : ℝ) :
    MeasurePreserving (gravCharFlow hφ τ) volume volume := by
  have : (volume : Measure (Pos3 × Vel3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := ODE.measurePreserving_flowOfLipschitz_of_trace_zero
    (volume : Measure (Pos3 × Vel3)) (lipschitzWith_gravPhaseField hφ)
    (contDiff_gravPhaseField hφ) (trace_fderiv_gravPhaseField hφ) τ
  simpa only [gravCharFlow_def] using h

/-- **Energy conservation** along gravitational characteristics:
`‖V(s)‖² / 2 + Φ(X(s)) = ‖v‖² / 2 + Φ(x)`. -/
theorem gravChar_energy_conserved (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (x : Pos3) (v : Vel3) :
    ‖gravCharVel hφ s t x v‖ ^ 2 / 2 + totalGravPotential g φ (gravCharPos hφ s t x v) =
      ‖v‖ ^ 2 / 2 + totalGravPotential g φ x := by
  let E : ℝ → ℝ := fun r ↦
    ‖gravCharVel hφ r t x v‖ ^ 2 / 2 + totalGravPotential g φ (gravCharPos hφ r t x v)
  have hE_deriv : ∀ r, HasDerivAt E 0 r := by
    intro r
    have hX := hasDerivAt_gravCharPos hφ t x v r
    have hV := hasDerivAt_gravCharVel hφ t x v r
    have hkin : HasDerivAt (fun u ↦ ‖gravCharVel hφ u t x v‖ ^ 2 / 2)
        (inner ℝ (gravCharVel hφ r t x v)
          (-gradient (totalGravPotential g φ) (gravCharPos hφ r t x v))) r := by
      have hsq : HasDerivAt (fun u ↦ ‖gravCharVel hφ u t x v‖ ^ 2)
          (2 * inner ℝ (gravCharVel hφ r t x v)
            (-gradient (totalGravPotential g φ) (gravCharPos hφ r t x v))) r := by
        have hinner := HasDerivAt.inner ℝ hV hV
        have hnorm : (fun u ↦ ‖gravCharVel hφ u t x v‖ ^ 2) =
            fun u ↦ inner ℝ (gravCharVel hφ u t x v) (gravCharVel hφ u t x v) := by
          ext u
          rw [real_inner_self_eq_norm_sq]
        rw [hnorm]
        refine hinner.congr_deriv ?_
        rw [real_inner_comm (gravCharVel hφ r t x v)]
        ring
      exact (hsq.div_const 2).congr_deriv (by ring)
    have hpot_diff : DifferentiableAt ℝ (totalGravPotential g φ) (gravCharPos hφ r t x v) := by
      have hlin : DifferentiableAt ℝ (fun y : Pos3 ↦ g * y 2) (gravCharPos hφ r t x v) := by
        have heq : (fun y : Pos3 ↦ g * y 2) =
            fun y : Pos3 ↦ inner ℝ (WithLp.toLp 2 ![0, 0, g] : Pos3) y :=
          funext fun y ↦ (inner_verticalVec g y).symm
        rw [heq]
        exact (innerSL ℝ (WithLp.toLp 2 ![0, 0, g] : Pos3)).differentiableAt
      exact hlin.add (hφ.differentiable (gravCharPos hφ r t x v))
    have hpot : HasDerivAt (fun u ↦ totalGravPotential g φ (gravCharPos hφ u t x v))
        (inner ℝ (gradient (totalGravPotential g φ) (gravCharPos hφ r t x v))
          (gravCharVel hφ r t x v)) r := by
      have hgrad := (hasGradientAt_iff_hasFDerivAt.mp hpot_diff.hasGradientAt)
      exact (hgrad.comp_hasDerivAt r hX).congr_deriv
        (by rw [InnerProductSpace.toDual_apply_apply])
    refine (hkin.add hpot).congr_deriv ?_
    rw [inner_neg_right, real_inner_comm]
    ring
  have hconst : E s = E t :=
    is_const_of_deriv_eq_zero (fun r ↦ (hE_deriv r).differentiableAt)
      (fun r ↦ (hE_deriv r).deriv) s t
  simpa [E] using hconst

/-- Canonical fundamental-domain lift from `PeriodicHalfSpace = 𝕋² × ℝ` to `Pos3 = ℝ³`. -/
public noncomputable def halfSpaceLift (y : PeriodicHalfSpace) : Pos3 :=
  WithLp.toLp 2 ![torusLift y.1 0, torusLift y.1 1, y.2]

/-- Definitional characterization of `halfSpaceLift`. -/
theorem halfSpaceLift_def :
    halfSpaceLift = fun y : PeriodicHalfSpace ↦
      WithLp.toLp 2 ![torusLift y.1 0, torusLift y.1 1, y.2] := by
  rfl

@[simp]
theorem halfSpaceLift_apply (y : PeriodicHalfSpace) (i : Fin 3) :
    halfSpaceLift y i = (![torusLift y.1 0, torusLift y.1 1, y.2] : Fin 3 → ℝ) i := by
  rfl

/-- Projecting `halfSpaceLift y` back to `PeriodicHalfSpace` recovers `y`. -/
theorem projToHalfSpace_halfSpaceLift (y : PeriodicHalfSpace) :
    projToHalfSpace (halfSpaceLift y) = y := by
  ext i
  · fin_cases i
    · simp [projToHalfSpace_apply, projToBoundary_apply, halfSpaceLift_apply, torusLift_apply]
    · simp [projToHalfSpace_apply, projToBoundary_apply, halfSpaceLift_apply, torusLift_apply]
  · simp [projToHalfSpace_apply, halfSpaceLift_apply]

/-- Two points in `ℝ³` with the same `PeriodicHalfSpace` projection differ by an integer horizontal
lattice shift. -/
theorem exists_latticeShift_eq_of_projToHalfSpace_eq {x y : Pos3}
    (h : projToHalfSpace x = projToHalfSpace y) :
    ∃ m n : ℤ, x = latticeShift m n y := by
  have h0 : (x 0 : AddCircle (1 : ℝ)) = (y 0 : AddCircle (1 : ℝ)) := by
    have := congrFun (congrArg Prod.fst h) 0
    simpa [projToHalfSpace_apply, projToBoundary_apply] using this
  have h1 : (x 1 : AddCircle (1 : ℝ)) = (y 1 : AddCircle (1 : ℝ)) := by
    have := congrFun (congrArg Prod.fst h) 1
    simpa [projToHalfSpace_apply, projToBoundary_apply] using this
  have h2 : x 2 = y 2 := by
    have := congrArg Prod.snd h
    simpa [projToHalfSpace_apply] using this
  rw [QuotientAddGroup.eq] at h0 h1
  rcases AddSubgroup.mem_zmultiples_iff.mp h0 with ⟨m, hm⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp h1 with ⟨n, hn⟩
  refine ⟨-m, -n, ?_⟩
  ext i
  fin_cases i
  · change x 0 = latticeShift (-m) (-n) y 0
    simp only [latticeShift_apply, Matrix.cons_val_zero, Int.cast_neg]
    simp only [zsmul_eq_mul, mul_one] at hm
    linarith
  · change x 1 = latticeShift (-m) (-n) y 1
    simp only [latticeShift_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_neg]
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  · simp [latticeShift_apply, h2]

/-- Descended gravitational characteristic position on `PeriodicHalfSpace = 𝕋² × ℝ`. -/
public noncomputable def gravCharPosHS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (y : PeriodicHalfSpace) (v : Vel3) : PeriodicHalfSpace :=
  projToHalfSpace (gravCharPos hφ s t (halfSpaceLift y) v)

/-- Definitional characterization of `gravCharPosHS`. -/
theorem gravCharPosHS_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravCharPosHS hφ = fun s t y v ↦ projToHalfSpace (gravCharPos hφ s t (halfSpaceLift y) v) := by
  rfl

@[simp]
theorem gravCharPosHS_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravCharPosHS hφ s t y v = projToHalfSpace (gravCharPos hφ s t (halfSpaceLift y) v) := by
  rfl

/-- Descended gravitational characteristic velocity on `PeriodicHalfSpace = 𝕋² × ℝ`. -/
public noncomputable def gravCharVelHS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (y : PeriodicHalfSpace) (v : Vel3) : Vel3 :=
  gravCharVel hφ s t (halfSpaceLift y) v

/-- Definitional characterization of `gravCharVelHS`. -/
theorem gravCharVelHS_def (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ) :
    gravCharVelHS hφ = fun s t y v ↦ gravCharVel hφ s t (halfSpaceLift y) v := by
  rfl

@[simp]
theorem gravCharVelHS_apply (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (y : PeriodicHalfSpace) (v : Vel3) :
    gravCharVelHS hφ s t y v = gravCharVel hφ s t (halfSpaceLift y) v := by
  rfl

/-- Lift-independence of the descended characteristic position. -/
theorem projToHalfSpace_gravCharPos (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (x : Pos3) (v : Vel3) :
    projToHalfSpace (gravCharPos hφ s t x v) = gravCharPosHS hφ s t (projToHalfSpace x) v := by
  have hproj : projToHalfSpace x = projToHalfSpace (halfSpaceLift (projToHalfSpace x)) :=
    (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq hproj with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravCharPos_latticeShift, projToHalfSpace_latticeShift, gravCharPosHS_apply]

/-- Lift-independence of the descended characteristic velocity. -/
theorem gravCharVel_eq_gravCharVelHS (hφ : IsGravPotential g ϱ₁ ϱ₂ ϱ₃ φ)
    (s t : ℝ) (x : Pos3) (v : Vel3) :
    gravCharVel hφ s t x v = gravCharVelHS hφ s t (projToHalfSpace x) v := by
  have hproj : projToHalfSpace x = projToHalfSpace (halfSpaceLift (projToHalfSpace x)) :=
    (projToHalfSpace_halfSpaceLift (projToHalfSpace x)).symm
  rcases exists_latticeShift_eq_of_projToHalfSpace_eq hproj with ⟨m, n, hmn⟩
  conv_lhs => rw [hmn]
  rw [gravCharVel_latticeShift, gravCharVelHS_apply]

end CharFlow

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- The zero perturbation `φ ≡ 0` satisfies `IsGravPotential` for any `g > 0` and `ϱ₁ > 0`. -/
theorem isGravPotential_zero {g ϱ₁ : ℝ} (hg : 0 < g) (hϱ₁ : 0 < ϱ₁) :
    IsGravPotential g ϱ₁ 0 0 (fun _ ↦ 0) := by
  have hgrad : gradient (fun _ : Pos3 ↦ (0 : ℝ)) = 0 := by
    ext x i
    change ((InnerProductSpace.toDual ℝ Pos3).symm (fderiv ℝ (fun _ : Pos3 ↦ (0 : ℝ)) x)) i = 0
    simp
  have hfderiv : ∀ x : Pos3, fderiv ℝ (gradient (fun _ : Pos3 ↦ (0 : ℝ))) x = 0 := by
    intro x
    rw [hgrad]
    change fderiv ℝ (fun _ : Pos3 ↦ (0 : Pos3)) x = 0
    simp
  refine ⟨hg, hϱ₁, le_rfl, le_rfl, by linarith, contDiff_const, fun _ _ _ ↦ rfl,
    fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x; simp [hgrad]
  · intro x; rw [hfderiv x]; simp
  · intro x _; rw [hfderiv x]; simp

/-- Smooth horizontally-periodic vertically-decaying gravitational perturbation witness
`φ_ε(x) = ε sin(2π x₀) x₂ exp(-x₂²)`. -/
public noncomputable def sampleGravPerturbation (ε : ℝ) (x : Pos3) : ℝ :=
  ε * Real.sin (2 * Real.pi * x 0) * (x 2 * Real.exp (-(x 2 ^ 2)))

/-- Definitional characterization of `sampleGravPerturbation`. -/
theorem sampleGravPerturbation_def (ε : ℝ) :
    sampleGravPerturbation ε =
      fun x : Pos3 ↦ ε * Real.sin (2 * Real.pi * x 0) * (x 2 * Real.exp (-(x 2 ^ 2))) := by
  rfl

@[simp]
theorem sampleGravPerturbation_apply (ε : ℝ) (x : Pos3) :
    sampleGravPerturbation ε x =
      ε * Real.sin (2 * Real.pi * x 0) * (x 2 * Real.exp (-(x 2 ^ 2))) := by
  rfl

private lemma exp_sub_sq_bound (r : ℝ) (_hr : 0 ≤ r) :
    Real.exp (2 * r - r ^ 2) ≤ Real.exp (9 / 4) * Real.exp (-r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (r - 3 / 2)]

private lemma pow_mul_exp_neg_le_six (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : k ≤ 3) :
    r ^ k * Real.exp (-r) ≤ 6 := by
  have hexp := Real.sum_le_exp_of_nonneg hr 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    div_one] at hexp
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac3] at hexp
  have hrk : r ^ k ≤ 6 * Real.exp r := by
    interval_cases k
    · have : (1 : ℝ) ≤ Real.exp r := Real.one_le_exp hr
      simp; linarith
    · simp; linarith [sq_nonneg r, pow_nonneg hr 3]
    · nlinarith [pow_nonneg hr 3]
    · nlinarith [sq_nonneg r]
  have hpos : 0 < Real.exp r := Real.exp_pos r
  rw [Real.exp_neg]
  calc r ^ k * (Real.exp r)⁻¹ ≤ (6 * Real.exp r) * (Real.exp r)⁻¹ :=
        mul_le_mul_of_nonneg_right hrk (inv_nonneg.mpr hpos.le)
    _ = 6 := by field_simp [ne_of_gt hpos]

private lemma weighted_pow_gauss_bound (z : ℝ) (k : ℕ) (hk : k ≤ 3) :
    |z| ^ k * Real.exp (-(z ^ 2)) ≤ 6 * Real.exp (9 / 4) ∧
      (0 ≤ z → Real.exp (2 * z) * (|z| ^ k * Real.exp (-(z ^ 2))) ≤ 6 * Real.exp (9 / 4)) := by
  have hr : 0 ≤ |z| := abs_nonneg z
  have h2 : Real.exp (2 * |z| - |z| ^ 2) ≤ Real.exp (9 / 4) * Real.exp (-|z|) :=
    exp_sub_sq_bound |z| hr
  have hpow : |z| ^ k * Real.exp (-|z|) ≤ 6 := pow_mul_exp_neg_le_six |z| hr k hk
  have hmain : |z| ^ k * Real.exp (2 * |z| - z ^ 2) ≤ 6 * Real.exp (9 / 4) := by
    rw [← sq_abs z]
    calc |z| ^ k * Real.exp (2 * |z| - |z| ^ 2)
        ≤ |z| ^ k * (Real.exp (9 / 4) * Real.exp (-|z|)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hr k)
      _ = Real.exp (9 / 4) * (|z| ^ k * Real.exp (-|z|)) := by ring
      _ ≤ Real.exp (9 / 4) * 6 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = 6 * Real.exp (9 / 4) := by ring
  constructor
  · have hle : Real.exp (-(z ^ 2)) ≤ Real.exp (2 * |z| - z ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hle (pow_nonneg hr k)).trans hmain
  · intro hz
    have heq : Real.exp (2 * z) * (|z| ^ k * Real.exp (-(z ^ 2))) =
        |z| ^ k * Real.exp (2 * |z| - z ^ 2) := by
      rw [abs_of_nonneg hz]
      calc Real.exp (2 * z) * (z ^ k * Real.exp (-(z ^ 2)))
          = z ^ k * (Real.exp (2 * z) * Real.exp (-(z ^ 2))) := by ring
        _ = z ^ k * Real.exp (2 * z - z ^ 2) := by rw [← Real.exp_add, sub_eq_add_neg]
    rw [heq]
    exact hmain

/-- Non-vacuity witness: there exists `ε > 0` such that `sampleGravPerturbation ε` is a
non-identically-zero admissible gravitational perturbation for `(g, ϱ₁, ϱ₂, ϱ₃) =
(10, 2, 1/1000, 1/1000)`. -/
theorem exists_isGravPotential_sampleGravPerturbation :
    ∃ ε > 0, IsGravPotential 10 2 (1 / 1000) (1 / 1000) (sampleGravPerturbation ε) ∧
      sampleGravPerturbation ε ≠ 0 := by
  let u : ℝ → ℝ := fun s ↦ Real.sin (2 * Real.pi * s)
  let u' : ℝ → ℝ := fun s ↦ (2 * Real.pi) * Real.cos (2 * Real.pi * s)
  let u'' : ℝ → ℝ := fun s ↦ -((2 * Real.pi) ^ 2) * Real.sin (2 * Real.pi * s)
  let w : ℝ → ℝ := fun z ↦ z * Real.exp (-(z ^ 2))
  let w' : ℝ → ℝ := fun z ↦ (1 - 2 * z ^ 2) * Real.exp (-(z ^ 2))
  let w'' : ℝ → ℝ := fun z ↦ (4 * z ^ 3 - 6 * z) * Real.exp (-(z ^ 2))
  let e₀ : Pos3 := WithLp.toLp 2 ![1, 0, 0]
  let e₂ : Pos3 := WithLp.toLp 2 ![0, 0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_three]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e₂, Fin.sum_univ_three]
  have he₀_inner : ∀ y : Pos3, inner ℝ e₀ y = y 0 := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, dotProduct, Fin.sum_univ_three]
  have he₂_inner : ∀ y : Pos3, inner ℝ e₂ y = y 2 := fun y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₂, dotProduct, Fin.sum_univ_three]
  have hu' : ∀ s, HasDerivAt u (u' s) s := fun s ↦ by
    have h := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (2 * Real.pi))
    exact h.congr_deriv (by dsimp only [u']; ring)
  have hu'' : ∀ s, HasDerivAt u' (u'' s) s := fun s ↦ by
    have h := ((Real.hasDerivAt_cos (2 * Real.pi * s)).comp s
      ((hasDerivAt_id s).const_mul (2 * Real.pi))).const_mul (2 * Real.pi)
    exact h.congr_deriv (by dsimp only [u'']; ring)
  have hw' : ∀ z, HasDerivAt w (w' z) z := fun z ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(r ^ 2)))
        (Real.exp (-(z ^ 2)) * (-2 * z)) z := by
      have hsq : HasDerivAt (fun r : ℝ ↦ -(r ^ 2)) (-2 * z) z :=
        ((hasDerivAt_neg (z ^ 2)).comp z (hasDerivAt_pow 2 z)).congr_deriv (by ring)
      simpa using hsq.exp
    have hmul := (hasDerivAt_id z).mul hexp
    exact hmul.congr_deriv (by dsimp only [w', id]; ring)
  have hw'' : ∀ z, HasDerivAt w' (w'' z) z := fun z ↦ by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-(r ^ 2)))
        (Real.exp (-(z ^ 2)) * (-2 * z)) z := by
      have hsq : HasDerivAt (fun r : ℝ ↦ -(r ^ 2)) (-2 * z) z :=
        ((hasDerivAt_neg (z ^ 2)).comp z (hasDerivAt_pow 2 z)).congr_deriv (by ring)
      simpa using hsq.exp
    have hpoly : HasDerivAt (fun r : ℝ ↦ 1 - 2 * r ^ 2) (-4 * z) z := by
      have h1 := (hasDerivAt_pow 2 z).const_mul 2
      have h2 := (hasDerivAt_const z (1 : ℝ)).sub h1
      exact h2.congr_deriv (by ring)
    have hmul := hpoly.mul hexp
    exact hmul.congr_deriv (by dsimp only [w'']; ring)
  let p₀ : Pos3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p₂ : Pos3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  set C : ℝ := 6 * Real.exp (9 / 4) * ((2 * Real.pi) ^ 2 + 6 * (2 * Real.pi) + 10)
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := (1000 * (C + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_bound : ε * C ≤ 1 / 1000 := by
    dsimp only [ε]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hgrad_eq : ∀ x : Pos3, gradient (sampleGravPerturbation ε) x =
      (ε * u' (x 0) * w (x 2)) • e₀ + (ε * u (x 0) * w' (x 2)) • e₂ := by
    intro x
    have hp₀ : HasFDerivAt (fun y : Pos3 ↦ y 0) p₀ x := p₀.hasFDerivAt
    have hp₂ : HasFDerivAt (fun y : Pos3 ↦ y 2) p₂ x := p₂.hasFDerivAt
    have h0 : HasFDerivAt (fun y : Pos3 ↦ u (y 0)) (u' (x 0) • p₀) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := u) x (hu' (x 0)) hp₀
    have h2 : HasFDerivAt (fun y : Pos3 ↦ w (y 2)) (w' (x 2) • p₂) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := w) x (hw' (x 2)) hp₂
    have hprod : HasFDerivAt (sampleGravPerturbation ε)
        (innerSL ℝ ((ε * u' (x 0) * w (x 2)) • e₀ + (ε * u (x 0) * w' (x 2)) • e₂)) x := by
      have hraw := ((h0.const_mul ε).mul h2)
      refine hraw.congr_fderiv ?_
      ext y
      simp only [add_apply, smul_apply, p₀, p₂, EuclideanSpace.proj, PiLp.proj_apply,
        innerSL_apply_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        he₀_inner, he₂_inner, smul_eq_mul]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hprod).gradient
  have hfderiv_eq : ∀ x : Pos3, fderiv ℝ (gradient (sampleGravPerturbation ε)) x =
      ((ε * u'' (x 0) * w (x 2)) • p₀ +
        (ε * u' (x 0) * w' (x 2)) • p₂).smulRight e₀ +
      ((ε * u' (x 0) * w' (x 2)) • p₀ +
        (ε * u (x 0) * w'' (x 2)) • p₂).smulRight e₂ := by
    intro x
    have hfun : gradient (sampleGravPerturbation ε) = fun y : Pos3 ↦
        (ε * u' (y 0) * w (y 2)) • e₀ + (ε * u (y 0) * w' (y 2)) • e₂ :=
      funext hgrad_eq
    rw [hfun]
    have hp₀ : HasFDerivAt (fun y : Pos3 ↦ y 0) p₀ x := p₀.hasFDerivAt
    have hp₂ : HasFDerivAt (fun y : Pos3 ↦ y 2) p₂ x := p₂.hasFDerivAt
    have hu0 : HasFDerivAt (fun y : Pos3 ↦ u (y 0)) (u' (x 0) • p₀) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := u) x (hu' (x 0)) hp₀
    have hu0' : HasFDerivAt (fun y : Pos3 ↦ u' (y 0)) (u'' (x 0) • p₀) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := u') x (hu'' (x 0)) hp₀
    have hw2 : HasFDerivAt (fun y : Pos3 ↦ w (y 2)) (w' (x 2) • p₂) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := w) x (hw' (x 2)) hp₂
    have hw2' : HasFDerivAt (fun y : Pos3 ↦ w' (y 2)) (w'' (x 2) • p₂) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := w') x (hw'' (x 2)) hp₂
    have hc1 : HasFDerivAt (fun y : Pos3 ↦ ε * u' (y 0) * w (y 2))
        ((ε * u'' (x 0) * w (x 2)) • p₀ + (ε * u' (x 0) * w' (x 2)) • p₂) x := by
      refine ((hu0'.const_mul ε).mul hw2).congr_fderiv ?_
      ext y; simp [smul_eq_mul]; ring
    have hc2 : HasFDerivAt (fun y : Pos3 ↦ ε * u (y 0) * w' (y 2))
        ((ε * u' (x 0) * w' (x 2)) • p₀ + (ε * u (x 0) * w'' (x 2)) • p₂) x := by
      refine ((hu0.const_mul ε).mul hw2').congr_fderiv ?_
      ext y; simp [smul_eq_mul]; ring
    exact ((hc1.smul_const e₀).add (hc2.smul_const e₂)).fderiv
  have hu_le : ∀ s, |u s| ≤ 1 := fun s ↦ Real.abs_sin_le_one _
  have hu'_le : ∀ s, |u' s| ≤ 2 * Real.pi := fun s ↦ by
    dsimp only [u']
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * s), Real.pi_pos]
  have hu''_le : ∀ s, |u'' s| ≤ (2 * Real.pi) ^ 2 := fun s ↦ by
    dsimp only [u'']
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.abs_sin_le_one (2 * Real.pi * s), sq_nonneg (2 * Real.pi)]
  have hw_le : ∀ z, |w z| ≤ 6 * Real.exp (9 / 4) ∧
      (0 ≤ z → Real.exp (2 * z) * |w z| ≤ 6 * Real.exp (9 / 4)) := by
    intro z
    have h := weighted_pow_gauss_bound z 1 (by omega)
    simpa [w, abs_mul, abs_of_pos (Real.exp_pos _), pow_one] using h
  have hw'_le : ∀ z, |w' z| ≤ 3 * (6 * Real.exp (9 / 4)) ∧
      (0 ≤ z → Real.exp (2 * z) * |w' z| ≤ 3 * (6 * Real.exp (9 / 4))) := by
    intro z
    have h0 := weighted_pow_gauss_bound z 0 (by omega)
    have h2 := weighted_pow_gauss_bound z 2 (by omega)
    have htri : |1 - 2 * z ^ 2| ≤ 1 + 2 * |z| ^ 2 := by
      calc |1 - 2 * z ^ 2| ≤ |1| + |2 * z ^ 2| := abs_sub _ _
        _ = 1 + 2 * |z| ^ 2 := by rw [abs_one, abs_mul, abs_of_pos two_pos, abs_pow]
    have hval : |w' z| ≤ (1 + 2 * |z| ^ 2) * Real.exp (-(z ^ 2)) := by
      dsimp only [w']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    simp only [pow_zero, one_mul] at h0
    constructor
    · linarith [hval, h0.1, h2.1]
    · intro hz
      have := mul_le_mul_of_nonneg_left hval (Real.exp_pos (2 * z)).le
      linarith [this, h0.2 hz, h2.2 hz]
  have hw''_le : ∀ z, |w'' z| ≤ 10 * (6 * Real.exp (9 / 4)) ∧
      (0 ≤ z → Real.exp (2 * z) * |w'' z| ≤ 10 * (6 * Real.exp (9 / 4))) := by
    intro z
    have h1 := weighted_pow_gauss_bound z 1 (by omega)
    have h3 := weighted_pow_gauss_bound z 3 (by omega)
    have htri : |4 * z ^ 3 - 6 * z| ≤ 4 * |z| ^ 3 + 6 * |z| := by
      calc |4 * z ^ 3 - 6 * z| ≤ |4 * z ^ 3| + |6 * z| := abs_sub _ _
        _ = 4 * |z| ^ 3 + 6 * |z| := by
          rw [abs_mul, abs_mul, abs_pow,
            abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hval : |w'' z| ≤ (4 * |z| ^ 3 + 6 * |z|) * Real.exp (-(z ^ 2)) := by
      dsimp only [w'']
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    simp only [pow_one] at h1
    constructor
    · linarith [hval, h1.1, h3.1]
    · intro hz
      have := mul_le_mul_of_nonneg_left hval (Real.exp_pos (2 * z)).le
      linarith [this, h1.2 hz, h3.2 hz]
  have hhess_est : ∀ x : Pos3, ‖fderiv ℝ (gradient (sampleGravPerturbation ε)) x‖ ≤
      ε * (|u'' (x 0)| * |w (x 2)| + 2 * |u' (x 0)| * |w' (x 2)| + |u (x 0)| * |w'' (x 2)|) := by
    intro x
    rw [hfderiv_eq x]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    have hy0 : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
    have hy2 : |y 2| ≤ ‖y‖ := PiLp.norm_apply_le y 2
    simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, p₀, p₂,
      EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    calc ‖(ε * u'' (x 0) * w (x 2) * y 0 + ε * u' (x 0) * w' (x 2) * y 2) • e₀ +
            (ε * u' (x 0) * w' (x 2) * y 0 + ε * u (x 0) * w'' (x 2) * y 2) • e₂‖
        ≤ ‖(ε * u'' (x 0) * w (x 2) * y 0 + ε * u' (x 0) * w' (x 2) * y 2) • e₀‖ +
          ‖(ε * u' (x 0) * w' (x 2) * y 0 + ε * u (x 0) * w'' (x 2) * y 2) • e₂‖ :=
          norm_add_le _ _
      _ = |ε * u'' (x 0) * w (x 2) * y 0 + ε * u' (x 0) * w' (x 2) * y 2| +
          |ε * u' (x 0) * w' (x 2) * y 0 + ε * u (x 0) * w'' (x 2) * y 2| := by
          rw [norm_smul, norm_smul, he₀_norm, he₂_norm, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ |ε * u'' (x 0) * w (x 2) * y 0| + |ε * u' (x 0) * w' (x 2) * y 2| +
          (|ε * u' (x 0) * w' (x 2) * y 0| + |ε * u (x 0) * w'' (x 2) * y 2|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ ≤ ε * (|u'' (x 0)| * |w (x 2)| + 2 * |u' (x 0)| * |w' (x 2)| +
            |u (x 0)| * |w'' (x 2)|) * ‖y‖ := by
          simp only [abs_mul, abs_of_pos hε_pos]
          have h1 := mul_le_mul_of_nonneg_left hy0 (by positivity : 0 ≤ ε * |u'' (x 0)| * |w (x 2)|)
          have h2 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ ε * |u' (x 0)| * |w' (x 2)|)
          have h3 := mul_le_mul_of_nonneg_left hy0 (by positivity : 0 ≤ ε * |u' (x 0)| * |w' (x 2)|)
          have h4 := mul_le_mul_of_nonneg_left hy2 (by positivity : 0 ≤ ε * |u (x 0)| * |w'' (x 2)|)
          linarith
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : ContDiff ℝ 2 (fun x : Pos3 ↦ x 0) := p₀.contDiff
      have h2 : ContDiff ℝ 2 (fun x : Pos3 ↦ x 2) := p₂.contDiff
      have hsin : ContDiff ℝ 2 (fun x : Pos3 ↦ Real.sin (2 * Real.pi * x 0)) :=
        Real.contDiff_sin.of_le le_top |>.comp (contDiff_const.mul h0)
      have hexp : ContDiff ℝ 2 (fun x : Pos3 ↦ Real.exp (-(x 2 ^ 2))) :=
        Real.contDiff_exp.of_le le_top |>.comp (h2.pow 2).neg
      exact (contDiff_const.mul hsin).mul (h2.mul hexp)
    · intro m n x
      simp only [sampleGravPerturbation_apply, latticeShift_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hsin : Real.sin (2 * Real.pi * (x 0 + m)) = Real.sin (2 * Real.pi * x 0) := by
        rw [mul_add, show 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) by ring]
        exact Real.sin_add_int_mul_two_pi (2 * Real.pi * x 0) m
      rw [hsin]
    · intro x hx
      simp [sampleGravPerturbation_apply, hx]
    · intro x
      rw [hgrad_eq x]
      calc ‖(ε * u' (x 0) * w (x 2)) • e₀ + (ε * u (x 0) * w' (x 2)) • e₂‖
          ≤ ‖(ε * u' (x 0) * w (x 2)) • e₀‖ + ‖(ε * u (x 0) * w' (x 2)) • e₂‖ :=
            norm_add_le _ _
        _ = ε * (|u' (x 0)| * |w (x 2)| + |u (x 0)| * |w' (x 2)|) := by
            rw [norm_smul, norm_smul, he₀_norm, he₂_norm, mul_one, mul_one, Real.norm_eq_abs,
              Real.norm_eq_abs]
            simp only [abs_mul, abs_of_pos hε_pos]
            ring
        _ ≤ ε * C := by
            refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
            have h1 := mul_le_mul (hu'_le (x 0)) (hw_le (x 2)).1 (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul (hu_le (x 0)) (hw'_le (x 2)).1 (abs_nonneg _) zero_le_one
            dsimp only [C]
            nlinarith [Real.exp_pos (9 / 4), Real.pi_pos]
        _ ≤ 1 / 1000 := hε_bound
    · intro x
      refine (hhess_est x).trans ((mul_le_mul_of_nonneg_left ?_ hε_pos.le).trans hε_bound)
      have h1 := mul_le_mul (hu''_le (x 0)) (hw_le (x 2)).1 (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hu'_le (x 0)) (hw'_le (x 2)).1 (abs_nonneg _) (by positivity)
      have h3 := mul_le_mul (hu_le (x 0)) (hw''_le (x 2)).1 (abs_nonneg _) zero_le_one
      dsimp only [C]
      linarith
    · intro x hx
      have h1 := mul_le_mul_of_nonneg_left (hhess_est x) (Real.exp_pos (2 * x 2)).le
      have h2 : Real.exp (2 * x 2) *
          (ε * (|u'' (x 0)| * |w (x 2)| + 2 * |u' (x 0)| * |w' (x 2)| +
            |u (x 0)| * |w'' (x 2)|)) =
          ε * (|u'' (x 0)| * (Real.exp (2 * x 2) * |w (x 2)|) +
            2 * |u' (x 0)| * (Real.exp (2 * x 2) * |w' (x 2)|) +
            |u (x 0)| * (Real.exp (2 * x 2) * |w'' (x 2)|)) := by ring
      rw [h2] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left ?_ hε_pos.le).trans hε_bound)
      have ha := mul_le_mul (hu''_le (x 0)) ((hw_le (x 2)).2 hx) (by positivity) (by positivity)
      have hb := mul_le_mul (hu'_le (x 0)) ((hw'_le (x 2)).2 hx) (by positivity) (by positivity)
      have hc := mul_le_mul (hu_le (x 0)) ((hw''_le (x 2)).2 hx) (by positivity) zero_le_one
      dsimp only [C]
      linarith
  · intro hzero
    have hval := congrFun hzero (WithLp.toLp 2 ![1 / 4, 0, 1])
    simp only [sampleGravPerturbation_apply, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow, one_mul] at hval
    have hsin : Real.sin (2 * Real.pi * (1 / 4 : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin, mul_one] at hval
    have hpos : 0 < ε * Real.exp (-1) := mul_pos hε_pos (Real.exp_pos _)
    linarith

end Witnesses

end KineticTransport

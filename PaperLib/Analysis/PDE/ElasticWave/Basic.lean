module

public import PaperLib.Analysis.Elasticity.Poromechanics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Planar Isotropic Linear Elastic Wave Equation and Energy Conservation

Foundational theory of the two-dimensional isotropic linear elastic wave (Navier–Cauchy) equation
on `EuclideanSpace ℝ (Fin 2)` with shear wave speed `a`, compressional wave speed `b`, damping
potential `V`, and external body force `F`:
$$\partial_t^2 u - \bigl(a^2 \Delta u + (b^2 - a^2) \nabla (\mathrm{div}\, u)\bigr)
  + V \partial_t u = F.$$

1. **Canonical Operators, Energy Functional, and Solution Predicates**:
   `PaperLib.Elasticity.timeDeriv`, `PaperLib.Elasticity.gradInner`,
   `PaperLib.Elasticity.gradNormSq`, `PaperLib.Elasticity.elasticEnergyDensity`,
   `PaperLib.Elasticity.elasticEnergy`, `PaperLib.Elasticity.elasticWaveSpatialOp`,
   `PaperLib.Elasticity.IsSmoothElasticWaveSolution`, and
   `PaperLib.Elasticity.IsSmoothElasticWaveCauchy`.
2. **Spacetime Smoothness and Commutation**:
   joint `C^∞` regularity and commutation of `timeDeriv` with `fderiv`, `vectorDiv`, `gradNormSq`,
   `Δ`, and `elasticWaveSpatialOp` via Schwarz symmetry on `ℝ × EuclideanSpace ℝ (Fin 2)`.
3. **Boundary-Free Green Identities**:
   whole-space integration by parts
   `PaperLib.Elasticity.integral_inner_gradient_eq_neg_integral_mul_vectorDiv`,
   `PaperLib.Elasticity.integral_inner_laplacian_eq_neg_integral_gradInner`, and
   `PaperLib.Elasticity.integral_inner_elasticWaveSpatialOp_eq`.
4. **Differentiation Under the Integral Sign and Energy Identities**:
   `PaperLib.Elasticity.hasDerivAt_integral_of_support_subset`,
   `PaperLib.Elasticity.hasDerivAt_elasticEnergy_of_inhomog`,
   `PaperLib.Elasticity.elasticEnergy_add_integral_eq_initial`, and planar shear-wave witness
   `PaperLib.Elasticity.planeShearWave`.

## Main definitions

- `PaperLib.Elasticity.timeDeriv`, `PaperLib.Elasticity.gradInner`,
  `PaperLib.Elasticity.gradNormSq`, `PaperLib.Elasticity.elasticEnergyDensity`,
  `PaperLib.Elasticity.elasticEnergy`, `PaperLib.Elasticity.elasticWaveSpatialOp`,
  `PaperLib.Elasticity.IsSmoothElasticWaveSolution`,
  `PaperLib.Elasticity.IsSmoothElasticWaveCauchy`, `PaperLib.Elasticity.planeShearWave`

## Main results

- `PaperLib.Elasticity.integral_inner_gradient_eq_neg_integral_mul_vectorDiv`,
  `PaperLib.Elasticity.integral_inner_laplacian_eq_neg_integral_gradInner`,
  `PaperLib.Elasticity.integral_inner_elasticWaveSpatialOp_eq`
- `PaperLib.Elasticity.hasDerivAt_integral_of_support_subset`,
  `PaperLib.Elasticity.hasDerivAt_elasticEnergy_of_inhomog`,
  `PaperLib.Elasticity.elasticEnergy_add_integral_eq_initial`,
  `PaperLib.Elasticity.elasticEnergy_eq_initial_of_undamped`

## References

- R. Weder, *Spectral and Scattering Theory for Wave Propagation in Perturbed Stratified Media*,
  Applied Mathematical Sciences, Springer, 1991, DOI:10.1007/978-1-4612-4430-1.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, DOI:10.1090/gsm/019.
- M. E. Taylor, *Partial Differential Equations I*, Applied Mathematical Sciences 115,
  Springer, 2010, DOI:10.1007/978-1-4419-7055-8.
-/

public section

noncomputable section

namespace PaperLib.Elasticity

open _root_.Elasticity (vectorDiv vectorDiv_def vectorDiv_eq_sum_fderiv)
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Canonical Operators, Energy Functional, and Solution Predicates -/

section TimeDeriv

/-- Pointwise time derivative `∂ₜu(t, x)` of a spacetime vector field `u : ℝ → E2 → E2`. -/
def timeDeriv (u : ℝ → E2 → E2) (t : ℝ) (x : E2) : E2 := deriv (fun s ↦ u s x) t

theorem timeDeriv_def (u : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    timeDeriv u t x = deriv (fun s ↦ u s x) t := by rfl

theorem timeDeriv_eq (u : ℝ → E2 → E2) (t : ℝ) :
    timeDeriv u t = fun x ↦ deriv (fun s ↦ u s x) t := by rfl

@[simp, grind =] theorem timeDeriv_zero (t : ℝ) (x : E2) :
    timeDeriv (0 : ℝ → E2 → E2) t x = 0 := by simp [timeDeriv]

@[simp, grind =] theorem timeDeriv_zero_eq :
    timeDeriv (0 : ℝ → E2 → E2) = 0 := by ext t x; simp

theorem timeDeriv_const (v : E2 → E2) (t : ℝ) (x : E2) :
    timeDeriv (fun _ ↦ v) t x = 0 := by simp [timeDeriv]

@[simp, grind =] theorem timeDeriv_neg (u : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    timeDeriv (-u) t x = -timeDeriv u t x := by simp [timeDeriv]

@[simp, grind =] theorem timeDeriv_const_smul (c : ℝ) (u : ℝ → E2 → E2) (t : ℝ) (x : E2) :
    timeDeriv (c • u) t x = c • timeDeriv u t x := by
  simp [timeDeriv, deriv_fun_const_smul_field]

/-- Additivity of `timeDeriv` at a point of time-differentiability. -/
theorem timeDeriv_add {u v : ℝ → E2 → E2} {t : ℝ} {x : E2}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u + v) t x = timeDeriv u t x + timeDeriv v t x := by
  simpa [timeDeriv, Pi.add_def] using deriv_add hu hv

/-- Subtractivity of `timeDeriv` at a point of time-differentiability. -/
theorem timeDeriv_sub {u v : ℝ → E2 → E2} {t : ℝ} {x : E2}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) (hv : DifferentiableAt ℝ (fun s ↦ v s x) t) :
    timeDeriv (u - v) t x = timeDeriv u t x - timeDeriv v t x := by
  simpa [timeDeriv, Pi.sub_def] using deriv_sub hu hv

/-- Identification of `timeDeriv u t x` from a `HasDerivAt` witness. -/
private lemma hasDerivAt_timeDeriv {u : ℝ → E2 → E2} {v : E2} {t : ℝ} {x : E2}
    (h : HasDerivAt (fun s ↦ u s x) v t) : timeDeriv u t x = v := h.deriv

/-- Coordinate projection of `timeDeriv` along `i : Fin 2` for time-differentiable fields. -/
theorem timeDeriv_apply {u : ℝ → E2 → E2} {t : ℝ} {x : E2}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x) t) (i : Fin 2) :
    timeDeriv u t x i = deriv (fun s ↦ u s x i) t := by
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hu.hasDerivAt).deriv.symm

end TimeDeriv

section GradInnerNormSq

private lemma differentiableAt_comp_proj {u : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).differentiableAt

private lemma fderiv_comp_proj {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    fderiv ℝ (fun y ↦ u y i) x = (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv

/-- Componentwise gradient inner product `∑ i : Fin 2, ⟪∇ (u · i) x, ∇ (v · i) x⟫_ℝ` of two
planar vector fields `u` and `v` at `x`. -/
def gradInner (u v : E2 → E2) (x : E2) : ℝ :=
  ∑ i : Fin 2, ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ v y i) x⟫_ℝ

/-- Squared Frobenius norm of the spatial gradient `∑ i : Fin 2, ‖∇ (u · i) x‖ ^ 2` of a
planar vector field `u` at `x`. -/
def gradNormSq (u : E2 → E2) (x : E2) : ℝ := ∑ i : Fin 2, ‖∇ (fun y ↦ u y i) x‖ ^ 2

theorem gradInner_def (u v : E2 → E2) (x : E2) :
    gradInner u v x = ∑ i : Fin 2, ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ v y i) x⟫_ℝ := by rfl

theorem gradNormSq_def (u : E2 → E2) (x : E2) :
    gradNormSq u x = ∑ i : Fin 2, ‖∇ (fun y ↦ u y i) x‖ ^ 2 := by rfl

@[simp, grind =] theorem gradInner_self_eq_gradNormSq (u : E2 → E2) (x : E2) :
    gradInner u u x = gradNormSq u x := by simp [gradInner, gradNormSq]

/-- Symmetry of the componentwise gradient inner product. -/
theorem gradInner_comm (u v : E2 → E2) (x : E2) :
    gradInner u v x = gradInner v u x := by simp only [gradInner, real_inner_comm]

@[simp, grind =] theorem gradInner_zero_left (v : E2 → E2) (x : E2) :
    gradInner 0 v x = 0 := by simp [gradInner]

@[simp, grind =] theorem gradInner_zero_right (u : E2 → E2) (x : E2) :
    gradInner u 0 x = 0 := by simp [gradInner]

@[simp, grind =] theorem gradNormSq_zero (x : E2) : gradNormSq 0 x = 0 := by simp [gradNormSq]

@[simp, grind =] theorem gradInner_neg_left (u v : E2 → E2) (x : E2) :
    gradInner (-u) v x = -gradInner u v x := by
  simp only [gradInner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ (-u) y i) = -(fun y ↦ u y i) from rfl, TauCeti.gradient_neg, inner_neg_left]

@[simp, grind =] theorem gradInner_neg_right (u v : E2 → E2) (x : E2) :
    gradInner u (-v) x = -gradInner u v x := by
  rw [gradInner_comm, gradInner_neg_left, gradInner_comm]

@[simp, grind =] theorem gradNormSq_neg (u : E2 → E2) (x : E2) :
    gradNormSq (-u) x = gradNormSq u x := by
  rw [← gradInner_self_eq_gradNormSq, gradInner_neg_left, gradInner_neg_right, neg_neg,
    gradInner_self_eq_gradNormSq]

@[simp, grind =] theorem gradInner_smul_left (c : ℝ) (u v : E2 → E2) (x : E2) :
    gradInner (c • u) v x = c * gradInner u v x := by
  simp only [gradInner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ (c • u) y i) = c • fun y ↦ u y i from rfl, TauCeti.gradient_const_smul,
      RCLike.conj_to_real, real_inner_smul_left]

@[simp, grind =] theorem gradInner_smul_right (c : ℝ) (u v : E2 → E2) (x : E2) :
    gradInner u (c • v) x = c * gradInner u v x := by
  rw [gradInner_comm, gradInner_smul_left, gradInner_comm]

@[simp, grind =] theorem gradNormSq_smul (c : ℝ) (u : E2 → E2) (x : E2) :
    gradNormSq (c • u) x = c ^ 2 * gradNormSq u x := by
  rw [← gradInner_self_eq_gradNormSq, gradInner_smul_left, gradInner_smul_right,
    gradInner_self_eq_gradNormSq, sq, mul_assoc]

/-- Left additivity of `gradInner` at a point where both left summands are differentiable. -/
theorem gradInner_add_left {u₁ u₂ : E2 → E2} (v : E2 → E2) {x : E2}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    gradInner (u₁ + u₂) v x = gradInner u₁ v x + gradInner u₂ v x := by
  simp only [gradInner, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ (u₁ + u₂) y i) = (fun y ↦ u₁ y i) + fun y ↦ u₂ y i from rfl,
      TauCeti.gradient_add (differentiableAt_comp_proj hu₁ i)
        (differentiableAt_comp_proj hu₂ i), inner_add_left]

/-- Right additivity of `gradInner` at a point where both right summands are differentiable. -/
theorem gradInner_add_right (u : E2 → E2) {v₁ v₂ : E2 → E2} {x : E2}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    gradInner u (v₁ + v₂) x = gradInner u v₁ x + gradInner u v₂ x := by
  rw [gradInner_comm, gradInner_add_left u hv₁ hv₂, gradInner_comm u v₁, gradInner_comm u v₂]

/-- Left subtractivity of `gradInner` at a point where both left terms are differentiable. -/
theorem gradInner_sub_left {u₁ u₂ : E2 → E2} (v : E2 → E2) {x : E2}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    gradInner (u₁ - u₂) v x = gradInner u₁ v x - gradInner u₂ v x := by
  rw [sub_eq_add_neg, gradInner_add_left v hu₁ hu₂.neg, gradInner_neg_left, ← sub_eq_add_neg]

/-- Right subtractivity of `gradInner` at a point where both right terms are differentiable. -/
theorem gradInner_sub_right (u : E2 → E2) {v₁ v₂ : E2 → E2} {x : E2}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    gradInner u (v₁ - v₂) x = gradInner u v₁ x - gradInner u v₂ x := by
  rw [gradInner_comm, gradInner_sub_left u hv₁ hv₂, gradInner_comm u v₁, gradInner_comm u v₂]

/-- Nonnegativity of `gradNormSq`. -/
theorem gradNormSq_nonneg (u : E2 → E2) (x : E2) :
    0 ≤ gradNormSq u x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cauchy–Schwarz inequality `(gradInner u v x) ^ 2 ≤ gradNormSq u x * gradNormSq v x`. -/
theorem gradInner_sq_le (u v : E2 → E2) (x : E2) :
    gradInner u v x ^ 2 ≤ gradNormSq u x * gradNormSq v x := by
  calc gradInner u v x ^ 2
      = |∑ i : Fin 2, ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ v y i) x⟫_ℝ| ^ 2 := (sq_abs _).symm
  _ ≤ (∑ i : Fin 2, |⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ v y i) x⟫_ℝ|) ^ 2 := by
      gcongr; exact Finset.abs_sum_le_sum_abs _ _
  _ ≤ (∑ i : Fin 2, ‖∇ (fun y ↦ u y i) x‖ * ‖∇ (fun y ↦ v y i) x‖) ^ 2 := by
      gcongr; exact abs_real_inner_le_norm _ _
  _ ≤ gradNormSq u x * gradNormSq v x := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- Vanishing characterization of `gradNormSq` in terms of component gradients. -/
theorem gradNormSq_eq_zero_iff (u : E2 → E2) (x : E2) :
    gradNormSq u x = 0 ↔ ∀ i : Fin 2, ∇ (fun y ↦ u y i) x = 0 := by
  rw [gradNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]; simp

/-- Vanishing characterization of `gradNormSq` in terms of `fderiv` at a differentiable point. -/
theorem gradNormSq_eq_zero_iff_fderiv {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x) :
    gradNormSq u x = 0 ↔ fderiv ℝ u x = 0 := by
  rw [gradNormSq_eq_zero_iff]
  simp_rw [TauCeti.gradient_eq_zero_iff, fderiv_comp_proj hu]
  exact ⟨fun h ↦ by ext v i; exact DFunLike.congr_fun (h i) v,
    fun h i ↦ by rw [h, ContinuousLinearMap.comp_zero]⟩

end GradInnerNormSq

section VectorDivAlgebra

@[simp, grind =] theorem vectorDiv_zero (x : E2) : vectorDiv (0 : E2 → E2) x = 0 := by
  change vectorDiv (fun _ : E2 ↦ (0 : E2)) x = 0
  rw [vectorDiv_eq_sum_fderiv (differentiableAt_const (0 : E2))]; simp

theorem vectorDiv_const (c : E2) (x : E2) : vectorDiv (fun _ ↦ c) x = 0 := by
  rw [vectorDiv_eq_sum_fderiv (differentiableAt_const c)]; simp

@[simp, grind =] theorem vectorDiv_neg (u : E2 → E2) (x : E2) :
    vectorDiv (-u) x = -vectorDiv u x := by
  rw [vectorDiv_def, vectorDiv_def, Matrix.deformationMatrix_def, Matrix.deformationMatrix_def,
    fderiv_neg]
  have hneg : ((-fderiv ℝ u x : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) =
      -((fderiv ℝ u x : E2 →L[ℝ] E2) : E2 →ₗ[ℝ] E2) := rfl
  rw [hneg, map_neg, Matrix.trace_neg]

/-- Additivity of `vectorDiv` at a point where both summands are differentiable. -/
theorem vectorDiv_add {u v : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vectorDiv (u + v) x = vectorDiv u x + vectorDiv v x := by
  rw [vectorDiv_eq_sum_fderiv (hu.add hv), vectorDiv_eq_sum_fderiv hu,
    vectorDiv_eq_sum_fderiv hv, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ (u + v) y i) = (fun y ↦ u y i) + fun y ↦ v y i from rfl,
      fderiv_add (differentiableAt_comp_proj hu i) (differentiableAt_comp_proj hv i), add_apply]

/-- Scalar homogeneity of `vectorDiv` at a differentiable point. -/
theorem vectorDiv_smul (c : ℝ) {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x) :
    vectorDiv (c • u) x = c * vectorDiv u x := by
  rw [vectorDiv_eq_sum_fderiv (hu.const_smul c), vectorDiv_eq_sum_fderiv hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show (fun y ↦ (c • u) y i) = c • fun y ↦ u y i from rfl,
      fderiv_const_smul (differentiableAt_comp_proj hu i), smul_apply, smul_eq_mul]

/-- Subtractivity of `vectorDiv` at a point where both terms are differentiable. -/
theorem vectorDiv_sub {u v : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vectorDiv (u - v) x = vectorDiv u x - vectorDiv v x := by
  rw [sub_eq_add_neg, vectorDiv_add hu hv.neg, vectorDiv_neg, ← sub_eq_add_neg]

private lemma contDiff_vectorDiv_of {n : WithTop ℕ∞} {v : E2 → E2}
    (hv : ContDiff ℝ (n + 1) v) : ContDiff ℝ n (vectorDiv v) := by
  have heq : vectorDiv v =
      fun y ↦ ∑ i : Fin 2, fderiv ℝ (fun z ↦ v z i) y (EuclideanSpace.single i (1 : ℝ)) :=
    funext fun y ↦ vectorDiv_eq_sum_fderiv (hv.differentiable (by simp) y)
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).fderiv_right
      (m := n) le_rfl).clm_apply contDiff_const

end VectorDivAlgebra

section EnergyAndWaveOp

/-- Pointwise isotropic elastic wave energy density
`(1 / 2 : ℝ) * (‖v x‖ ^ 2 + a ^ 2 * gradNormSq u x + (b ^ 2 - a ^ 2) * vectorDiv u x ^ 2)`. -/
def elasticEnergyDensity (a b : ℝ) (u v : E2 → E2) (x : E2) : ℝ :=
  (1 / 2 : ℝ) * (‖v x‖ ^ 2 + a ^ 2 * gradNormSq u x + (b ^ 2 - a ^ 2) * vectorDiv u x ^ 2)

theorem elasticEnergyDensity_def (a b : ℝ) (u v : E2 → E2) (x : E2) :
    elasticEnergyDensity a b u v x = (1 / 2 : ℝ) *
      (‖v x‖ ^ 2 + a ^ 2 * gradNormSq u x + (b ^ 2 - a ^ 2) * vectorDiv u x ^ 2) := by rfl

@[simp, grind =] theorem elasticEnergyDensity_zero (a b : ℝ) (x : E2) :
    elasticEnergyDensity a b 0 0 x = 0 := by simp [elasticEnergyDensity]

@[simp, grind =] theorem elasticEnergyDensity_neg (a b : ℝ) (u v : E2 → E2) (x : E2) :
    elasticEnergyDensity a b (-u) (-v) x = elasticEnergyDensity a b u v x := by
  simp [elasticEnergyDensity]

/-- Nonnegativity of `elasticEnergyDensity` when `0 ≤ a` and `a ≤ b`. -/
theorem elasticEnergyDensity_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (u v : E2 → E2) (x : E2) : 0 ≤ elasticEnergyDensity a b u v x := by
  rw [elasticEnergyDensity_def]
  have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
  have hg : 0 ≤ gradNormSq u x := gradNormSq_nonneg u x
  positivity

/-- Total isotropic elastic wave energy `∫ x, elasticEnergyDensity a b (u t) (timeDeriv u t) x`. -/
def elasticEnergy (a b : ℝ) (u : ℝ → E2 → E2) (t : ℝ) : ℝ :=
  ∫ x, elasticEnergyDensity a b (u t) (timeDeriv u t) x

theorem elasticEnergy_def (a b : ℝ) (u : ℝ → E2 → E2) (t : ℝ) :
    elasticEnergy a b u t = ∫ x, elasticEnergyDensity a b (u t) (timeDeriv u t) x := by rfl

@[simp, grind =] theorem elasticEnergy_zero (a b : ℝ) (t : ℝ) :
    elasticEnergy a b (0 : ℝ → E2 → E2) t = 0 := by simp [elasticEnergy]

/-- Nonnegativity of `elasticEnergy` when `0 ≤ a` and `a ≤ b`. -/
theorem elasticEnergy_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ → E2 → E2) (t : ℝ) :
    0 ≤ elasticEnergy a b u t :=
  integral_nonneg fun x ↦ elasticEnergyDensity_nonneg ha hab (u t) (timeDeriv u t) x

/-- Spatial Navier–Cauchy isotropic elastic wave operator
`a ^ 2 • Δ u x + (b ^ 2 - a ^ 2) • ∇ (vectorDiv u) x`. -/
def elasticWaveSpatialOp (a b : ℝ) (u : E2 → E2) (x : E2) : E2 :=
  a ^ 2 • Δ u x + (b ^ 2 - a ^ 2) • ∇ (vectorDiv u) x

theorem elasticWaveSpatialOp_def (a b : ℝ) (u : E2 → E2) (x : E2) :
    elasticWaveSpatialOp a b u x = a ^ 2 • Δ u x + (b ^ 2 - a ^ 2) • ∇ (vectorDiv u) x := by rfl

@[simp, grind =] theorem elasticWaveSpatialOp_zero (a b : ℝ) (x : E2) :
    elasticWaveSpatialOp a b 0 x = 0 := by
  have hdiv : vectorDiv (0 : E2 → E2) = 0 := funext vectorDiv_zero
  have hlap : Δ (0 : E2 → E2) = 0 := by change Δ (fun _ : E2 ↦ (0 : E2)) = 0; simp
  simp [elasticWaveSpatialOp, hdiv, hlap, gradient]

/-- Negation equivariance of `elasticWaveSpatialOp` for `C²` vector fields. -/
theorem elasticWaveSpatialOp_neg (a b : ℝ) {u : E2 → E2} (_hu : ContDiff ℝ 2 u) (x : E2) :
    elasticWaveSpatialOp a b (-u) x = -elasticWaveSpatialOp a b u x := by
  have hdiv : vectorDiv (-u) = -vectorDiv u := funext (vectorDiv_neg u)
  rw [elasticWaveSpatialOp_def, elasticWaveSpatialOp_def, laplacian_neg, Pi.neg_apply,
    hdiv, TauCeti.gradient_neg, smul_neg, smul_neg, neg_add]

/-- Scalar homogeneity of `elasticWaveSpatialOp` for `C²` vector fields. -/
theorem elasticWaveSpatialOp_smul (a b c : ℝ) {u : E2 → E2} (hu : ContDiff ℝ 2 u) (x : E2) :
    elasticWaveSpatialOp a b (c • u) x = c • elasticWaveSpatialOp a b u x := by
  have hdiv : vectorDiv (c • u) = c • vectorDiv u :=
    funext fun y ↦ vectorDiv_smul c (hu.differentiable (by norm_num) y)
  rw [elasticWaveSpatialOp_def, elasticWaveSpatialOp_def,
    laplacian_smul c (hu.contDiffAt (x := x)), hdiv, TauCeti.gradient_const_smul,
    RCLike.conj_to_real, smul_comm (a ^ 2) c, smul_comm (b ^ 2 - a ^ 2) c, smul_add]

/-- Additivity of `elasticWaveSpatialOp` for `C²` vector fields. -/
theorem elasticWaveSpatialOp_add (a b : ℝ) {u v : E2 → E2}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : E2) :
    elasticWaveSpatialOp a b (u + v) x =
      elasticWaveSpatialOp a b u x + elasticWaveSpatialOp a b v x := by
  have hdiv_eq : vectorDiv (u + v) = vectorDiv u + vectorDiv v :=
    funext fun y ↦ vectorDiv_add (hu.differentiable (by norm_num) y)
      (hv.differentiable (by norm_num) y)
  have hdiv_u : ContDiff ℝ 1 (vectorDiv u) := contDiff_vectorDiv_of (n := 1) hu
  have hdiv_v : ContDiff ℝ 1 (vectorDiv v) := contDiff_vectorDiv_of (n := 1) hv
  rw [elasticWaveSpatialOp_def, elasticWaveSpatialOp_def, elasticWaveSpatialOp_def,
    (hu.contDiffAt (x := x)).laplacian_add (hv.contDiffAt (x := x)), hdiv_eq,
    TauCeti.gradient_add (hdiv_u.differentiable one_ne_zero x)
      (hdiv_v.differentiable one_ne_zero x), smul_add, smul_add]
  abel

end EnergyAndWaveOp

section SolutionPredicates

/-- Smooth (`C^∞` in spacetime) solution predicate for the damped inhomogeneous isotropic elastic
wave equation `∂ₜ² u - (a ^ 2 Δ u + (b ^ 2 - a ^ 2) ∇ div u) + V • ∂ₜ u = F` on `ℝ × ℝ²`. -/
def IsSmoothElasticWaveSolution (a b : ℝ) (V : E2 → ℝ) (F u : ℝ → E2 → E2) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry u) ∧
    ∀ t x, timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
      V x • timeDeriv u t x = F t x

theorem isSmoothElasticWaveSolution_def (a b : ℝ) (V : E2 → ℝ) (F u : ℝ → E2 → E2) :
    IsSmoothElasticWaveSolution a b V F u ↔ ContDiff ℝ ∞ (Function.uncurry u) ∧
      ∀ t x, timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = F t x := by rfl

theorem isSmoothElasticWaveSolution_iff
    (a b : ℝ) (V : E2 → ℝ) (F u : ℝ → E2 → E2) :
    IsSmoothElasticWaveSolution a b V F u ↔ ContDiff ℝ ∞ (Function.uncurry u) ∧
      ∀ t x, timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = F t x := by rfl

theorem IsSmoothElasticWaveSolution.contDiff {a b : ℝ} {V : E2 → ℝ} {F u : ℝ → E2 → E2}
    (h : IsSmoothElasticWaveSolution a b V F u) : ContDiff ℝ ∞ (Function.uncurry u) := by
  exact h.1

theorem IsSmoothElasticWaveSolution.pde {a b : ℝ} {V : E2 → ℝ} {F u : ℝ → E2 → E2}
    (h : IsSmoothElasticWaveSolution a b V F u) (t : ℝ) (x : E2) :
    timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
      V x • timeDeriv u t x = F t x := by
  exact h.2 t x

theorem isSmoothElasticWaveSolution_zero (a b : ℝ) (V : E2 → ℝ) :
    IsSmoothElasticWaveSolution a b V 0 0 := by
  exact ⟨contDiff_const, fun _ _ ↦ by simp⟩

/-- Smooth (`C^∞` in spacetime) Cauchy problem predicate for the homogeneous damped isotropic
elastic wave equation with initial data `(u₀, u₁)` at `t = 0`. -/
def IsSmoothElasticWaveCauchy (a b : ℝ) (V : E2 → ℝ) (u₀ u₁ : E2 → E2) (u : ℝ → E2 → E2) :
    Prop := IsSmoothElasticWaveSolution a b V 0 u ∧ u 0 = u₀ ∧ timeDeriv u 0 = u₁

theorem isSmoothElasticWaveCauchy_def (a b : ℝ) (V : E2 → ℝ) (u₀ u₁ : E2 → E2)
    (u : ℝ → E2 → E2) : IsSmoothElasticWaveCauchy a b V u₀ u₁ u ↔
      IsSmoothElasticWaveSolution a b V 0 u ∧ u 0 = u₀ ∧ timeDeriv u 0 = u₁ := by rfl

theorem isSmoothElasticWaveCauchy_iff
    (a b : ℝ) (V : E2 → ℝ) (u₀ u₁ : E2 → E2) (u : ℝ → E2 → E2) :
    IsSmoothElasticWaveCauchy a b V u₀ u₁ u ↔
      IsSmoothElasticWaveSolution a b V 0 u ∧ u 0 = u₀ ∧ timeDeriv u 0 = u₁ := by rfl

theorem IsSmoothElasticWaveCauchy.toSolution {a b : ℝ} {V : E2 → ℝ} {u₀ u₁ : E2 → E2}
    {u : ℝ → E2 → E2} (h : IsSmoothElasticWaveCauchy a b V u₀ u₁ u) :
    IsSmoothElasticWaveSolution a b V 0 u := by
  exact h.1

theorem IsSmoothElasticWaveCauchy.initial_pos {a b : ℝ} {V : E2 → ℝ} {u₀ u₁ : E2 → E2}
    {u : ℝ → E2 → E2} (h : IsSmoothElasticWaveCauchy a b V u₀ u₁ u) : u 0 = u₀ := by
  exact h.2.1

theorem IsSmoothElasticWaveCauchy.initial_vel {a b : ℝ} {V : E2 → ℝ} {u₀ u₁ : E2 → E2}
    {u : ℝ → E2 → E2} (h : IsSmoothElasticWaveCauchy a b V u₀ u₁ u) : timeDeriv u 0 = u₁ := by
  exact h.2.2

theorem isSmoothElasticWaveCauchy_zero (a b : ℝ) (V : E2 → ℝ) :
    IsSmoothElasticWaveCauchy a b V 0 0 0 := by
  exact ⟨isSmoothElasticWaveSolution_zero a b V, rfl, by ext x i; simp⟩

end SolutionPredicates

/-! ### 2. Spacetime Smoothness and Commutation with Time Differentiation -/

section SpacetimeSmoothnessAndCommutation

private lemma contDiff_fderiv_top {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E' → F'} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) le_rfl

private lemma fderiv_slice_eq_comp_inr {u : ℝ → E2 → E2}
    (hu : Differentiable ℝ (Function.uncurry u)) (s : ℝ) (x : E2) :
    fderiv ℝ (u s) x = (fderiv ℝ (Function.uncurry u) (s, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ E2) :=
  ((hu (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)).fderiv

private lemma hasFDerivAt_proj_slice {u : ℝ → E2 → E2}
    (hu : Differentiable ℝ (Function.uncurry u)) (s : ℝ) (x : E2) (i : Fin 2) :
    HasFDerivAt (fun y ↦ u s y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
        ((fderiv ℝ (Function.uncurry u) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E2))) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    ((hu (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x))

/-- Fixed-time spatial slices of a `C^∞` spacetime field are `C^∞`. -/
theorem contDiff_slice {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)

/-- Fixed-point time curves of a `C^∞` spacetime field are `C^∞`. -/
theorem contDiff_timeCurve {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x : E2) :
    ContDiff ℝ ∞ (fun s ↦ u s x) := hu.comp (contDiff_id.prodMk contDiff_const)

/-- Expression of `timeDeriv u t x` as `fderiv ℝ (Function.uncurry u) (t, x) (1, 0)`. -/
theorem timeDeriv_eq_fderiv_uncurry {u : ℝ → E2 → E2} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (x : E2) : timeDeriv u t x = fderiv ℝ (Function.uncurry u) (t, x) (1, 0) :=
  (TauCeti.hasDerivAt_parameterCurve_uncurry (hu.differentiable one_ne_zero (t, x))).deriv

/-- Joint `C^∞` spacetime regularity of `timeDeriv u`. -/
theorem contDiff_uncurry_timeDeriv {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (timeDeriv u)) := by
  have heq : Function.uncurry (timeDeriv u) =
      fun p : ℝ × E2 ↦ fderiv ℝ (Function.uncurry u) p (1, 0) :=
    funext fun p ↦ timeDeriv_eq_fderiv_uncurry (hu.of_le (by simp)) p.1 p.2
  rw [heq]; exact (contDiff_fderiv_top hu).clm_apply contDiff_const

/-- Spatial `C^∞` regularity of `vectorDiv v`. -/
theorem contDiff_vectorDiv {v : E2 → E2} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (vectorDiv v) :=
  contDiff_vectorDiv_of (n := ∞) hv

/-- Joint `C^∞` spacetime regularity of `(s, x) ↦ vectorDiv (u s) x`. -/
theorem contDiff_uncurry_vectorDiv {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun s ↦ vectorDiv (u s)) := by
  have heq : (Function.uncurry fun s ↦ vectorDiv (u s)) = fun p : ℝ × E2 ↦ ∑ i : Fin 2,
      (fderiv ℝ (Function.uncurry u) p (0, EuclideanSpace.single i (1 : ℝ))) i := by
    ext p; rw [Function.uncurry_apply_pair,
      vectorDiv_eq_sum_fderiv ((contDiff_slice hu p.1).differentiable (by simp) p.2)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hasFDerivAt_proj_slice (hu.differentiable (by simp)) p.1 p.2 i).fderiv]; rfl
  rw [heq]; exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((contDiff_fderiv_top hu).clm_apply contDiff_const)

/-- Spatial `C^∞` regularity of `gradNormSq v`. -/
theorem contDiff_gradNormSq {v : E2 → E2} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (gradNormSq v) := by
  rw [show gradNormSq v = fun y ↦ ∑ i : Fin 2, ⟪∇ (fun z ↦ v z i) y, ∇ (fun z ↦ v z i) y⟫_ℝ
    from funext fun y ↦ (gradInner_self_eq_gradNormSq v y).symm]
  refine ContDiff.sum fun i _ ↦ ?_
  have hg := ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).gradient_right (m := ∞) le_rfl
  exact hg.inner ℝ hg

/-- Joint `C^∞` spacetime regularity of `(s, x) ↦ gradNormSq (u s) x`. -/
theorem contDiff_uncurry_gradNormSq {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun s ↦ gradNormSq (u s)) := by
  let G : Fin 2 → ℝ × E2 → E2 := fun i p ↦ (toDual ℝ E2).symm
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
      ((fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inr ℝ ℝ E2)))
  have hG_cd : ∀ i : Fin 2, ContDiff ℝ ∞ (G i) := fun i ↦ (toDual ℝ E2).symm.contDiff.comp
    (contDiff_const.clm_comp ((contDiff_fderiv_top hu).clm_comp contDiff_const))
  have heq : (Function.uncurry fun s ↦ gradNormSq (u s)) =
      fun p : ℝ × E2 ↦ ∑ i : Fin 2, ⟪G i p, G i p⟫_ℝ := by
    ext p; rw [Function.uncurry_apply_pair, ← gradInner_self_eq_gradNormSq, gradInner_def]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gradient, (hasFDerivAt_proj_slice (hu.differentiable (by simp)) p.1 p.2 i).fderiv]
  rw [heq]; exact ContDiff.sum fun i _ ↦ (hG_cd i).inner ℝ (hG_cd i)

/-- Spatial `C^∞` regularity of `elasticWaveSpatialOp a b v`. -/
theorem contDiff_elasticWaveSpatialOp (a b : ℝ) {v : E2 → E2} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (elasticWaveSpatialOp a b v) :=
  ((contDiff_const (c := a ^ 2)).smul (hv.laplacian (m := ∞) le_rfl)).add
    ((contDiff_const (c := b ^ 2 - a ^ 2)).smul
      ((contDiff_vectorDiv hv).gradient_right (m := ∞) le_rfl))

/-- Joint `C^∞` spacetime regularity of `(s, x) ↦ elasticWaveSpatialOp a b (u s) x`. -/
theorem contDiff_uncurry_elasticWaveSpatialOp (a b : ℝ) {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun s ↦ elasticWaveSpatialOp a b (u s)) := by
  let U := Function.uncurry u
  have hu_diff : Differentiable ℝ U := hu.differentiable (by simp)
  have hDU_diff : Differentiable ℝ (fderiv ℝ U) := (contDiff_fderiv_top hu).differentiable (by simp)
  have hlap : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ Δ (u p.1) p.2) := by
    have heq : (fun p : ℝ × E2 ↦ Δ (u p.1) p.2) = fun p : ℝ × E2 ↦ ∑ i : Fin 2,
        fderiv ℝ (fderiv ℝ U) p (0, EuclideanSpace.single i (1 : ℝ))
          (0, EuclideanSpace.single i (1 : ℝ)) := by
      refine funext fun p ↦ ?_
      have hslice : ContDiff ℝ 2 (u p.1) := (contDiff_slice hu p.1).of_le (by simp)
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
        ((hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p.2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      have h1 : (fun y ↦ fderiv ℝ (u p.1) y (EuclideanSpace.single i (1 : ℝ))) =
          fun y ↦ fderiv ℝ U (p.1, y) (0, EuclideanSpace.single i (1 : ℝ)) :=
        funext fun y ↦ by rw [fderiv_slice_eq_comp_inr hu_diff]; rfl
      have hD : HasFDerivAt (fun y ↦ fderiv ℝ U (p.1, y) (0, EuclideanSpace.single i (1 : ℝ)))
          (((fderiv ℝ (fderiv ℝ U) (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ E2)).flip
            (0, EuclideanSpace.single i (1 : ℝ))) p.2 :=
        (((hDU_diff (p.1, p.2)).hasFDerivAt.comp p.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).clm_apply
          (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) p.2)).congr_fderiv
          (by simp)
      rw [h1, hD.fderiv]; rfl
    rw [heq]; exact ContDiff.sum fun i _ ↦
      ((contDiff_fderiv_top (contDiff_fderiv_top hu)).clm_apply contDiff_const).clm_apply
        contDiff_const
  have hgraddiv : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ ∇ (vectorDiv (u p.1)) p.2) := by
    let D := Function.uncurry fun s ↦ vectorDiv (u s)
    have hD : ContDiff ℝ ∞ D := contDiff_uncurry_vectorDiv hu
    have heq : (fun p : ℝ × E2 ↦ ∇ (vectorDiv (u p.1)) p.2) = fun p : ℝ × E2 ↦
        (toDual ℝ E2).symm ((fderiv ℝ D p).comp (ContinuousLinearMap.inr ℝ ℝ E2)) :=
      funext fun p ↦ by
        have hc : HasFDerivAt (fun y ↦ D (p.1, y))
            ((fderiv ℝ D (p.1, p.2)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) p.2 :=
          (hD.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.2
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
        change (toDual ℝ E2).symm (fderiv ℝ (fun y ↦ D (p.1, y)) p.2) = _
        rw [hc.fderiv]
    rw [heq]
    exact (toDual ℝ E2).symm.contDiff.comp ((contDiff_fderiv_top hD).clm_comp contDiff_const)
  exact ((contDiff_const (c := a ^ 2)).smul hlap).add
    ((contDiff_const (c := b ^ 2 - a ^ 2)).smul hgraddiv)

/-- Joint `C^∞` spacetime regularity of
`(s, x) ↦ elasticEnergyDensity a b (u s) (timeDeriv u s) x`. -/
theorem contDiff_uncurry_elasticEnergyDensity (a b : ℝ) {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry fun s ↦ elasticEnergyDensity a b (u s) (timeDeriv u s)) := by
  have hvel : ContDiff ℝ ∞ (Function.uncurry (timeDeriv u)) := contDiff_uncurry_timeDeriv hu
  have hnorm : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ ‖timeDeriv u p.1 p.2‖ ^ 2) := by
    rw [show (fun p : ℝ × E2 ↦ ‖timeDeriv u p.1 p.2‖ ^ 2) = fun p : ℝ × E2 ↦
        ⟪Function.uncurry (timeDeriv u) p, Function.uncurry (timeDeriv u) p⟫_ℝ
      from funext fun p ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hvel.inner ℝ hvel
  exact contDiff_const.mul ((hnorm.add (contDiff_const.mul (contDiff_uncurry_gradNormSq hu))).add
    (contDiff_const.mul ((contDiff_uncurry_vectorDiv hu).pow 2)))

/-- Schwarz symmetry of mixed time–space second Fréchet derivatives on `ℝ × E2`. -/
theorem sndFDeriv_uncurry_time_space_comm {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x w : E2) :
    fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (1, 0) (0, w) =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, x) (0, w) (1, 0) :=
  (hu.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) (1, 0) (0, w)

/-- Commutation of time differentiation with `fderiv`:
`d/dt (fderiv ℝ (u s) x)|_{s = t} = fderiv ℝ (timeDeriv u t) x`. -/
theorem hasDerivAt_fderiv_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) : HasDerivAt (fun s ↦ fderiv ℝ (u s) x) (fderiv ℝ (timeDeriv u t) x) t := by
  have h := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (F := Function.uncurry u) (t := t) (x := x)
    (by simpa [minSmoothness_of_isRCLikeNormedField] using hu.contDiffAt (x := (t, x)))
  have hspatial : spatialFDeriv (𝕜 := ℝ) (Function.uncurry u) x = fun s ↦ fderiv ℝ (u s) x :=
    funext fun s ↦ (fderiv_timeSlice (hu.differentiable (by norm_num) (s, x))).symm
  have htime : timeFDeriv (Function.uncurry u) t = timeDeriv u t :=
    funext fun y ↦ by rw [timeFDeriv_apply, timeDeriv_eq_fderiv_uncurry (hu.of_le one_le_two) t y]
  rwa [hspatial, htime] at h

/-- `deriv` form of commutation of time differentiation with `fderiv`. -/
theorem deriv_fderiv_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) : deriv (fun s ↦ fderiv ℝ (u s) x) t = fderiv ℝ (timeDeriv u t) x :=
  (hasDerivAt_fderiv_time hu t x).deriv

/-- Commutation of time differentiation with directional spatial derivatives. -/
theorem hasDerivAt_fderiv_apply_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x v : E2) :
    HasDerivAt (fun s ↦ fderiv ℝ (u s) x v) (fderiv ℝ (timeDeriv u t) x v) t := by
  simpa using (hasDerivAt_fderiv_time hu t x).clm_apply (hasDerivAt_const t v)

/-- `deriv` form of commutation of time differentiation with directional spatial derivatives. -/
theorem deriv_fderiv_apply_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x v : E2) :
    deriv (fun s ↦ fderiv ℝ (u s) x v) t = fderiv ℝ (timeDeriv u t) x v :=
  (hasDerivAt_fderiv_apply_time hu t x v).deriv

private lemma differentiableAt_timeDeriv_slice {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (x : E2) :
    DifferentiableAt ℝ (timeDeriv u t) x :=
  (TauCeti.contDiffAt_deriv_slice_left (n := (1 : ℕ∞ω))
    (hu.contDiffAt (x := (t, x)))).differentiableAt one_ne_zero

/-- Commutation of time differentiation with component spatial gradients `∇ (fun y ↦ u s y i)`. -/
theorem hasDerivAt_componentGradient_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) (i : Fin 2) :
    HasDerivAt (fun s ↦ ∇ (fun y ↦ u s y i) x) (∇ (fun y ↦ timeDeriv u t y i) x) t := by
  have hu_slice : ∀ s, DifferentiableAt ℝ (u s) x := fun s ↦
    ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) x)
  have ht_slice : DifferentiableAt ℝ (timeDeriv u t) x := differentiableAt_timeDeriv_slice hu t x
  let L : (E2 →L[ℝ] E2) →L[ℝ] E2 :=
    (toDual ℝ E2).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ E2 E2 ℝ) (EuclideanSpace.proj (𝕜 := ℝ) i))
  refine (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_fderiv_time hu t x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by rw [gradient, fderiv_comp_proj (hu_slice s) i]; rfl)
    |>.congr_deriv (by rw [gradient, fderiv_comp_proj ht_slice i]; rfl)

/-- Commutation of time differentiation with `vectorDiv`. -/
theorem hasDerivAt_vectorDiv_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) : HasDerivAt (fun s ↦ vectorDiv (u s) x) (vectorDiv (timeDeriv u t) x) t := by
  have hu_slice : ∀ s, DifferentiableAt ℝ (u s) x := fun s ↦
    ((hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) x)
  have ht_slice : DifferentiableAt ℝ (timeDeriv u t) x := differentiableAt_timeDeriv_slice hu t x
  rw [show (fun s ↦ vectorDiv (u s) x) = fun s ↦ ∑ i : Fin 2,
      fderiv ℝ (fun y ↦ u s y i) x (EuclideanSpace.single i (1 : ℝ))
    from funext fun s ↦ vectorDiv_eq_sum_fderiv (hu_slice s), vectorDiv_eq_sum_fderiv ht_slice]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  simp_rw [fun s ↦ fderiv_comp_proj (hu_slice s) i, fderiv_comp_proj ht_slice i]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_fderiv_apply_time hu t x (EuclideanSpace.single i (1 : ℝ)))

/-- `deriv` form of commutation of time differentiation with `vectorDiv`. -/
theorem deriv_vectorDiv_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) : deriv (fun s ↦ vectorDiv (u s) x) t = vectorDiv (timeDeriv u t) x :=
  (hasDerivAt_vectorDiv_time hu t x).deriv

/-- Product rule for time differentiation of `gradInner`. -/
theorem hasDerivAt_gradInner_time {u v : ℝ → E2 → E2}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (t : ℝ) (x : E2) : HasDerivAt (fun s ↦ gradInner (u s) (v s) x)
      (gradInner (timeDeriv u t) (v t) x + gradInner (u t) (timeDeriv v t) x) t := by
  simp_rw [gradInner_def, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_componentGradient_time hu t x i).inner ℝ
    (hasDerivAt_componentGradient_time hv t x i)).congr_deriv (add_comm _ _)

/-- Commutation of time differentiation with `gradNormSq`. -/
theorem hasDerivAt_gradNormSq_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ gradNormSq (u s) x) (2 * gradInner (u t) (timeDeriv u t) x) t := by
  rw [show (fun s ↦ gradNormSq (u s) x) = fun s ↦ gradInner (u s) (u s) x
    from funext fun s ↦ (gradInner_self_eq_gradNormSq (u s) x).symm]
  exact (hasDerivAt_gradInner_time hu hu t x).congr_deriv
    (by rw [gradInner_comm (timeDeriv u t) (u t) x, two_mul])

/-- `deriv` form of commutation of time differentiation with `gradNormSq`. -/
theorem deriv_gradNormSq_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : E2) :
    deriv (fun s ↦ gradNormSq (u s) x) t = 2 * gradInner (u t) (timeDeriv u t) x :=
  (hasDerivAt_gradNormSq_time hu t x).deriv

private lemma laplacian_eq_sum_single {f : E2 → E2} {x : E2}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    Δ f x = ∑ i : Fin 2, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply,
    ((hf.hasFDerivAt).clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ)) x)).fderiv]
  simp

/-- Commutation of time differentiation with the spatial Laplacian `Δ`. -/
theorem hasDerivAt_laplacian_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (t : ℝ) (x : E2) : HasDerivAt (fun s ↦ Δ (u s) x) (Δ (timeDeriv u t) x) t := by
  have hu_diff : Differentiable ℝ (Function.uncurry u) := hu.differentiable (by norm_num)
  let V : ℝ × E2 → (E2 →L[ℝ] E2) := fun p ↦
    (fderiv ℝ (Function.uncurry u) p).comp (ContinuousLinearMap.inr ℝ ℝ E2)
  have hV_cd : ContDiffAt ℝ (minSmoothness ℝ 2) V (t, x) := by
    have hcd : ContDiff ℝ 2 V := (hu.fderiv_right (m := 2) (by norm_num)).clm_comp contDiff_const
    simpa [minSmoothness_of_isRCLikeNormedField] using hcd.contDiffAt (x := (t, x))
  have hV_eq : ∀ s, (fun z ↦ V (s, z)) = fderiv ℝ (u s) :=
    fun s ↦ funext fun z ↦ (fderiv_slice_eq_comp_inr hu_diff s z).symm
  have hV_vel : ∀ z : E2, HasDerivAt (fun s ↦ V (s, z)) (fderiv ℝ (timeDeriv u t) z) t :=
    fun z ↦ (hasDerivAt_fderiv_time (hu.of_le (by norm_num)) t z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun (hV_eq s) z)
  have hD2 : HasDerivAt (fun s ↦ fderiv ℝ (fderiv ℝ (u s)) x)
      (fderiv ℝ (fderiv ℝ (timeDeriv u t)) x) t := by
    have h := hV_cd.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (W := fderiv ℝ (timeDeriv u t)) (Filter.Eventually.of_forall hV_vel)
    have heq : (fun s ↦ fderiv ℝ (fderiv ℝ (u s)) x) = fun s ↦ fderiv ℝ (fun z ↦ V (s, z)) x :=
      funext fun s ↦ by rw [hV_eq s]
    rwa [heq]
  have ht_d2 : DifferentiableAt ℝ (fderiv ℝ (timeDeriv u t)) x :=
    ((TauCeti.contDiffAt_deriv_slice_left (n := (2 : ℕ∞ω))
      (hu.contDiffAt (x := (t, x)))).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hs_d2 : ∀ s, DifferentiableAt ℝ (fderiv ℝ (u s)) x := fun s ↦
    (((hu.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num) :
      ContDiff ℝ 2 (u s)).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero x
  rw [show (fun s ↦ Δ (u s) x) = fun s ↦ ∑ i : Fin 2, fderiv ℝ (fderiv ℝ (u s)) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))
      from funext fun s ↦ laplacian_eq_sum_single (hs_d2 s),
    laplacian_eq_sum_single ht_d2]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  simpa using (hD2.clm_apply (hasDerivAt_const t (EuclideanSpace.single i (1 : ℝ)))).clm_apply
    (hasDerivAt_const t (EuclideanSpace.single i (1 : ℝ)))

/-- `deriv` form of commutation of time differentiation with `Δ`. -/
theorem deriv_laplacian_time {u : ℝ → E2 → E2} (hu : ContDiff ℝ 3 (Function.uncurry u))
    (t : ℝ) (x : E2) : deriv (fun s ↦ Δ (u s) x) t = Δ (timeDeriv u t) x :=
  (hasDerivAt_laplacian_time hu t x).deriv

/-- Commutation of time differentiation with `∇ (vectorDiv ·)`. -/
theorem hasDerivAt_gradient_vectorDiv_time {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ ∇ (vectorDiv (u s)) x) (∇ (vectorDiv (timeDeriv u t)) x) t := by
  let D : ℝ × E2 → ℝ := fun p ↦ ∑ i : Fin 2,
    (fderiv ℝ (Function.uncurry u) p (0, EuclideanSpace.single i (1 : ℝ))) i
  have hD_cd : ContDiffAt ℝ (minSmoothness ℝ 2) D (t, x) := by
    have hcd : ContDiff ℝ 2 D := ContDiff.sum fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
        ((hu.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const)
    simpa [minSmoothness_of_isRCLikeNormedField] using hcd.contDiffAt (x := (t, x))
  have hD_eq : ∀ s, (fun z ↦ D (s, z)) = vectorDiv (u s) := fun s ↦ by
    ext z
    have hs : DifferentiableAt ℝ (u s) z := (hu.differentiable (by norm_num) (s, z)).comp z
      (differentiableAt_const s |>.prodMk differentiableAt_id)
    rw [vectorDiv_eq_sum_fderiv hs]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(hasFDerivAt_proj_slice (hu.differentiable (by norm_num)) s z i).fderiv]; rfl
  have hD_vel : ∀ z : E2, HasDerivAt (fun s ↦ D (s, z)) (vectorDiv (timeDeriv u t) z) t :=
    fun z ↦ (hasDerivAt_vectorDiv_time (hu.of_le (by norm_num)) t z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ congrFun (hD_eq s) z)
  have hfderiv : HasDerivAt (fun s ↦ fderiv ℝ (vectorDiv (u s)) x)
      (fderiv ℝ (vectorDiv (timeDeriv u t)) x) t := by
    have h := hD_cd.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (W := vectorDiv (timeDeriv u t)) (Filter.Eventually.of_forall hD_vel)
    have heq : (fun s ↦ fderiv ℝ (vectorDiv (u s)) x) = fun s ↦ fderiv ℝ (fun z ↦ D (s, z)) x :=
      funext fun s ↦ by rw [hD_eq s]
    rwa [heq]
  exact (toDual ℝ E2).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hfderiv

/-- Commutation of time differentiation with `elasticWaveSpatialOp`. -/
theorem hasDerivAt_elasticWaveSpatialOp_time {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (a b t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ elasticWaveSpatialOp a b (u s) x)
      (elasticWaveSpatialOp a b (timeDeriv u t) x) t :=
  ((hasDerivAt_laplacian_time hu t x).const_smul (a ^ 2)).add
    ((hasDerivAt_gradient_vectorDiv_time hu t x).const_smul (b ^ 2 - a ^ 2))

/-- `deriv` form of commutation of time differentiation with `elasticWaveSpatialOp`. -/
theorem deriv_elasticWaveSpatialOp_time {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (a b t : ℝ) (x : E2) :
    deriv (fun s ↦ elasticWaveSpatialOp a b (u s) x) t =
      elasticWaveSpatialOp a b (timeDeriv u t) x :=
  (hasDerivAt_elasticWaveSpatialOp_time hu a b t x).deriv

/-- `timeDeriv` commutes with `elasticWaveSpatialOp` for `C^∞` spacetime fields. -/
theorem timeDeriv_elasticWaveSpatialOp {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (a b t : ℝ) (x : E2) :
    timeDeriv (fun s ↦ elasticWaveSpatialOp a b (u s)) t x =
      elasticWaveSpatialOp a b (timeDeriv u t) x :=
  deriv_elasticWaveSpatialOp_time (hu.of_le (by simp)) a b t x

/-- Pointwise time derivative of `elasticEnergyDensity a b (u s) (timeDeriv u s) x`. -/
theorem hasDerivAt_elasticEnergyDensity_time {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (a b t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ elasticEnergyDensity a b (u s) (timeDeriv u s) x)
      (⟪timeDeriv (timeDeriv u) t x, timeDeriv u t x⟫_ℝ +
        a ^ 2 * gradInner (u t) (timeDeriv u t) x +
        (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv (timeDeriv u t) x) t := by
  have hvel_curve : DifferentiableAt ℝ (fun s ↦ timeDeriv u s x) t := by
    have hcd : ContDiff ℝ 1 (fun p : ℝ × E2 ↦ fderiv ℝ (Function.uncurry u) p (1, 0)) :=
      (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    rw [show (fun s ↦ timeDeriv u s x) = fun s ↦ fderiv ℝ (Function.uncurry u) (s, x) (1, 0)
      from funext fun s ↦ timeDeriv_eq_fderiv_uncurry (hu.of_le one_le_two) s x]
    exact (hcd.differentiable one_ne_zero (t, x)).comp t
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const x))
  have hkin : HasDerivAt (fun s ↦ ‖timeDeriv u s x‖ ^ 2)
      (2 * ⟪timeDeriv (timeDeriv u) t x, timeDeriv u t x⟫_ℝ) t := by
    have hd : HasDerivAt (fun s ↦ timeDeriv u s x) (timeDeriv (timeDeriv u) t x) t :=
      hvel_curve.hasDerivAt
    rw [show (fun s ↦ ‖timeDeriv u s x‖ ^ 2) = fun s ↦ ⟪timeDeriv u s x, timeDeriv u s x⟫_ℝ
      from funext fun s ↦ (real_inner_self_eq_norm_sq _).symm]
    exact (hd.inner ℝ hd).congr_deriv (by rw [real_inner_comm (timeDeriv u t x)]; ring)
  have hdiv : HasDerivAt (fun s ↦ vectorDiv (u s) x ^ 2)
      (2 * vectorDiv (u t) x * vectorDiv (timeDeriv u t) x) t :=
    ((hasDerivAt_vectorDiv_time hu t x).pow 2).congr_deriv (by ring)
  refine (((hkin.add ((hasDerivAt_gradNormSq_time hu t x).const_mul (a ^ 2))).add
    (hdiv.const_mul (b ^ 2 - a ^ 2))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

end SpacetimeSmoothnessAndCommutation

/-! ### 3. Boundary-Free Green Identities on `EuclideanSpace ℝ (Fin 2)` -/

section GreenIdentities

private lemma inner_eq_sum_fin2 (u v : E2) : ⟪u, v⟫_ℝ = ∑ i : Fin 2, u i * v i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma apply_eq_inner_single (v : E2) (j : Fin 2) :
    v j = ⟪v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
  rw [inner_eq_sum_fin2, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma hasCompactSupport_comp_proj {w : E2 → E2} (hwc : HasCompactSupport w) (i : Fin 2) :
    HasCompactSupport (fun y ↦ w y i) := hwc.comp_left (g := fun z : E2 ↦ z i) rfl

private lemma hasCompactSupport_inner_right (f : E2 → E2) {g : E2 → E2} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x ↦ ⟪f x, g x⟫_ℝ) := hg.mono fun _ hx hgx ↦ hx (by simp [hgx])

private lemma hasCompactSupport_vectorDiv {w : E2 → E2} (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) : HasCompactSupport (vectorDiv w) := by
  refine hwc.mono' fun x hx ↦ ?_
  by_contra hxn; apply hx
  have h0 : w =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
  rw [vectorDiv_eq_sum_fderiv (hw.differentiable one_ne_zero x)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : (fun y ↦ w y i) =ᶠ[𝓝 x] 0 := h0.mono fun y hy ↦ by simp [hy]
  rw [hi.fderiv_eq]; simp

private lemma integrable_gradInner {u w : E2 → E2} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w)
    (hwc : HasCompactSupport w) : Integrable (gradInner u w) volume := by
  have hint : ∀ i : Fin 2,
      Integrable (fun x ↦ ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ) volume := fun i ↦
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu).of_le one_le_two).continuous_gradient
      one_ne_zero |>.inner (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      hw).continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right _ (hasCompactSupport_comp_proj hwc i).gradient)
  have heq : gradInner u w =
      (fun x ↦ ⟪∇ (fun y ↦ u y 0) x, ∇ (fun y ↦ w y 0) x⟫_ℝ) +
        fun x ↦ ⟪∇ (fun y ↦ u y 1) x, ∇ (fun y ↦ w y 1) x⟫_ℝ := by
    ext x; simp [gradInner, Fin.sum_univ_two]
  rw [heq]; exact (hint 0).add (hint 1)

/-- Boundary-free Green identity pairing a scalar gradient with a compactly supported vector field
on `EuclideanSpace ℝ (Fin 2)`: `∫ x, ⟪∇ φ x, w x⟫_ℝ = -∫ x, φ x * vectorDiv w x`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_vectorDiv {φ : E2 → ℝ} {w : E2 → E2}
    (hφ : ContDiff ℝ 1 φ) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ⟪∇ φ x, w x⟫_ℝ = -∫ x, φ x * vectorDiv w x := by
  have hwi : ∀ i : Fin 2, ContDiff ℝ 1 (fun y ↦ w y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw
  have hwic : ∀ i : Fin 2, HasCompactSupport (fun y ↦ w y i) := hasCompactSupport_comp_proj hwc
  have hint1 : ∀ i : Fin 2,
      Integrable (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * w x i) volume :=
    fun i ↦ (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hwi i).continuous).integrable_of_hasCompactSupport (hwic i).mul_left
  have hint2 : ∀ i : Fin 2, Integrable
      (fun x ↦ φ x * fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single i (1 : ℝ))) volume :=
    fun i ↦ (hφ.continuous.mul (((hwi i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
      ((hwic i).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ))).mul_left
  have hint3 : ∀ i : Fin 2, Integrable (fun x ↦ φ x * w x i) volume := fun i ↦
    (hφ.continuous.mul (hwi i).continuous).integrable_of_hasCompactSupport (hwic i).mul_left
  have hleft : (fun x ↦ ⟪∇ φ x, w x⟫_ℝ) = fun x ↦ ∑ i : Fin 2,
      fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ)) * w x i := by
    ext x; rw [inner_eq_sum_fin2]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [apply_eq_inner_single, inner_gradient_left]
  have hright : (fun x ↦ φ x * vectorDiv w x) = fun x ↦ ∑ i : Fin 2,
      φ x * fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single i (1 : ℝ)) := by
    ext x; rw [vectorDiv_eq_sum_fderiv (hw.differentiable one_ne_zero x), Finset.mul_sum]
  rw [hleft, hright, integral_finsetSum _ fun i _ ↦ hint1 i,
    integral_finsetSum _ fun i _ ↦ hint2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := φ)
    (g := fun y ↦ w y i) (v := EuclideanSpace.single i (1 : ℝ)) (hint1 i) (hint2 i) (hint3 i)
    (fun x _ ↦ hφ.differentiable one_ne_zero x) (fun x _ ↦ (hwi i).differentiable one_ne_zero x)
  linarith

/-- Boundary-free Green identity for the vector Laplacian on `EuclideanSpace ℝ (Fin 2)`:
`∫ x, ⟪Δ u x, w x⟫_ℝ = -∫ x, gradInner u w x`. -/
theorem integral_inner_laplacian_eq_neg_integral_gradInner {u w : E2 → E2}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ⟪Δ u x, w x⟫_ℝ = -∫ x, gradInner u w x := by
  have hui : ∀ i : Fin 2, ContDiff ℝ 2 (fun y ↦ u y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hwi : ∀ i : Fin 2, ContDiff ℝ 1 (fun y ↦ w y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw
  have hwic : ∀ i : Fin 2, HasCompactSupport (fun y ↦ w y i) := hasCompactSupport_comp_proj hwc
  have hint1 : ∀ i : Fin 2, Integrable (fun x ↦ w x i * Δ (fun y ↦ u y i) x) volume := fun i ↦
    ((hwi i).continuous.mul (hui i).continuous_laplacian).integrable_of_hasCompactSupport
      (hwic i).mul_right
  have hint2 : ∀ i : Fin 2,
      Integrable (fun x ↦ ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ) volume := fun i ↦
    (((hui i).of_le one_le_two).continuous_gradient one_ne_zero |>.inner
      ((hwi i).continuous_gradient one_ne_zero)).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right _ (hwic i).gradient)
  have hleft : (fun x ↦ ⟪Δ u x, w x⟫_ℝ) =
      fun x ↦ ∑ i : Fin 2, w x i * Δ (fun y ↦ u y i) x := by
    ext x; rw [inner_eq_sum_fin2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp : (Δ u x) i = Δ (fun y ↦ u y i) x :=
      (hu.contDiffAt.laplacian_CLM_comp_left (l := EuclideanSpace.proj (𝕜 := ℝ) i)).symm
    rw [hp, mul_comm]
  rw [hleft, integral_finsetSum _ fun i _ ↦ hint1 i]
  simp_rw [gradInner_def]
  rw [integral_finsetSum _ fun i _ ↦ hint2 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hg := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    (hui i) (hwi i) (hwic i)
  linarith

/-- Boundary-free Green identity for `elasticWaveSpatialOp a b` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integral_inner_elasticWaveSpatialOp_eq (a b : ℝ) {u w : E2 → E2}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) (hwc : HasCompactSupport w) :
    ∫ x, ⟪elasticWaveSpatialOp a b u x, w x⟫_ℝ =
      -∫ x, (a ^ 2 * gradInner u w x + (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x) := by
  have hdiv_u : ContDiff ℝ 1 (vectorDiv u) := contDiff_vectorDiv_of (n := 1) hu
  have hint1 : Integrable (fun x ↦ a ^ 2 * ⟪Δ u x, w x⟫_ℝ) volume :=
    ((hu.continuous_laplacian.inner hw.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right _ hwc)).const_mul (a ^ 2)
  have hint2 : Integrable (fun x ↦ (b ^ 2 - a ^ 2) * ⟪∇ (vectorDiv u) x, w x⟫_ℝ) volume :=
    (((hdiv_u.continuous_gradient one_ne_zero).inner
      hw.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right _ hwc)).const_mul (b ^ 2 - a ^ 2)
  have hint3 : Integrable (fun x ↦ a ^ 2 * gradInner u w x) volume :=
    (integrable_gradInner hu hw hwc).const_mul (a ^ 2)
  have hint4 : Integrable (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x) volume := by
    rw [show (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x) =
        fun x ↦ ((b ^ 2 - a ^ 2) * vectorDiv u x) * vectorDiv w x from funext fun x ↦ by ring]
    exact ((continuous_const.mul hdiv_u.continuous).mul
      (contDiff_vectorDiv_of (n := 0) hw).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_vectorDiv hw hwc).mul_left
  rw [show (fun x ↦ ⟪elasticWaveSpatialOp a b u x, w x⟫_ℝ) =
      fun x ↦ a ^ 2 * ⟪Δ u x, w x⟫_ℝ + (b ^ 2 - a ^ 2) * ⟪∇ (vectorDiv u) x, w x⟫_ℝ
      from funext fun x ↦ by simp [elasticWaveSpatialOp, inner_add_left, real_inner_smul_left],
    integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_inner_laplacian_eq_neg_integral_gradInner hu hw hwc,
    integral_inner_gradient_eq_neg_integral_mul_vectorDiv hdiv_u hw hwc,
    integral_add hint3 hint4, integral_const_mul,
    show ∫ x, (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x =
        (b ^ 2 - a ^ 2) * ∫ x, vectorDiv u x * vectorDiv w x
      from by rw [← integral_const_mul]; congr 1; ext x; ring]
  ring

end GreenIdentities

/-! ### 4. Differentiation Under the Integral Sign and Energy Identities -/

section EnergyIdentities

private lemma deriv_eq_zero_of_eqOn_closedBall_compl
    {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E → ℝ} {t₀ δ R : ℝ}
    (hsupp : ∀ s ∈ ball t₀ δ, Function.support (φ s) ⊆ closedBall 0 R)
    {s : ℝ} (hs : s ∈ ball t₀ δ) {x : E} (hx : x ∉ closedBall 0 R) :
    deriv (fun r ↦ φ r x) s = 0 := by
  have hev : (fun r ↦ φ r x) =ᶠ[𝓝 s] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hs] with r hr
    by_contra hne; exact hx (hsupp r hr (Function.mem_support.mpr hne))
  rw [hev.deriv_eq]; simp

private lemma integrable_indicator_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] (R M : ℝ) :
    Integrable ((closedBall (0 : E) R).indicator fun _ ↦ M) volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (hs := measure_closedBall_lt_top.ne))

/-- Differentiation under the integral sign for a `C¹` spacetime family whose spatial support
stays inside `closedBall 0 R` on a neighborhood of `t`. -/
theorem hasDerivAt_integral_of_support_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {φ : ℝ → E → ℝ} (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    {t R : ℝ} (hsupp : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ closedBall 0 R) :
    HasDerivAt (fun s ↦ ∫ x, φ s x) (∫ x, deriv (fun r ↦ φ r x) t) t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsupp
  let Φ := Function.uncurry φ
  have hΦ_diff : Differentiable ℝ Φ := hφ.differentiable one_ne_zero
  have hderiv_eq : ∀ s x, deriv (fun r ↦ φ r x) s = fderiv ℝ Φ (s, x) (1, 0) := fun s x ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (hΦ_diff (s, x))).deriv
  have hderiv_cont : Continuous fun p : ℝ × E ↦ deriv (fun r ↦ φ r p.2) p.1 := by
    simp_rw [hderiv_eq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t (δ / 2)).prod
    (isCompact_closedBall 0 R)).exists_bound_of_continuousOn hderiv_cont.continuousOn
  let M' : ℝ := max M 0
  let bound : E → ℝ := (closedBall (0 : E) R).indicator (fun _ ↦ M')
  have h_int : ∀ᶠ s in 𝓝 t, Integrable (φ s) volume := by
    filter_upwards [ball_mem_nhds t (half_pos hδ)] with s hs
    exact (hφ.continuous.comp (continuous_const.prodMk
      continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
        (hball (ball_subset_ball (half_le_self hδ.le) hs)))
  have h_int_deriv : Integrable (fun x ↦ deriv (fun r ↦ φ r x) t) volume :=
    (hderiv_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx ↦ by
        by_contra hx'; exact hx (deriv_eq_zero_of_eqOn_closedBall_compl hball
          (mem_ball_self hδ) hx'))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos hδ))
    (F := φ) (F' := fun s x ↦ deriv (fun r ↦ φ r x) s) (bound := bound)
    (h_int.mono fun _ hs ↦ hs.aestronglyMeasurable) h_int.self_of_nhds
    h_int_deriv.aestronglyMeasurable (Filter.Eventually.of_forall fun x s hs ↦ ?_)
    (integrable_indicator_closedBall R M') (Filter.Eventually.of_forall fun x s _ ↦
      (TauCeti.hasDerivAt_parameterCurve_uncurry (hΦ_diff (s, x))).congr_deriv
        (hderiv_eq s x).symm)).2
  by_cases hx : x ∈ closedBall (0 : E) R
  · simpa [bound, hx, M'] using (hM (s, x) ⟨ball_subset_closedBall hs, hx⟩).trans (le_max_left M 0)
  · rw [deriv_eq_zero_of_eqOn_closedBall_compl hball
      (ball_subset_ball (half_le_self hδ.le) hs) hx, norm_zero]
    simp [bound, hx]

private lemma elasticEnergyDensity_support_subset {a b : ℝ} {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) {s R : ℝ}
    (hs_u : Function.support (u s) ⊆ closedBall 0 R)
    (hs_vel : Function.support (timeDeriv u s) ⊆ closedBall 0 R) :
    Function.support (fun x ↦ elasticEnergyDensity a b (u s) (timeDeriv u s) x) ⊆
      closedBall 0 R := by
  intro x hx; by_contra hx'
  have h1 : timeDeriv u s x = 0 := Function.notMem_support.mp fun h ↦ hx' (hs_vel h)
  have hu0 : u s =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    exact Function.notMem_support.mp fun h ↦ hy (hs_u h)
  have hgrad : gradNormSq (u s) x = 0 := (gradNormSq_eq_zero_iff (u s) x).mpr fun i ↦ by
    have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := hu0.mono fun y hy ↦ by simp [hy]
    rw [gradient, hi.fderiv_eq]; simp
  have hdiv : vectorDiv (u s) x = 0 := by
    rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hu s).differentiable (by simp) x)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : (fun y ↦ u s y i) =ᶠ[𝓝 x] 0 := hu0.mono fun y hy ↦ by simp [hy]
    rw [hi.fderiv_eq]; simp
  exact hx (by simp [elasticEnergyDensity, h1, hgrad, hdiv])

/-- **Inhomogeneous energy rate identity.** If `u` is a smooth solution of
`∂ₜ² u - (a² Δ u + (b² - a²) ∇ div u) + V • ∂ₜ u = F` and on a neighborhood of `t` the
spatial support of `u s` stays inside `closedBall 0 R`, then
`d/dt (elasticEnergy a b u t) = ∫ x, ⟪F t x - V x • timeDeriv u t x, timeDeriv u t x⟫_ℝ`. -/
theorem hasDerivAt_elasticEnergy_of_inhomog {a b : ℝ} {V : E2 → ℝ} {F u : ℝ → E2 → E2}
    (hsol : IsSmoothElasticWaveSolution a b V F u)
    {t R : ℝ} (hsupp : ∀ᶠ s in 𝓝 t, Function.support (u s) ⊆ closedBall 0 R) :
    HasDerivAt (elasticEnergy a b u)
      (∫ x, ⟪F t x - V x • timeDeriv u t x, timeDeriv u t x⟫_ℝ) t := by
  have hu := hsol.contDiff
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hsupp
  let φ : ℝ → E2 → ℝ := fun s x ↦ elasticEnergyDensity a b (u s) (timeDeriv u s) x
  have hvel_supp : ∀ s ∈ ball t δ, Function.support (timeDeriv u s) ⊆ closedBall 0 R := by
    intro s hs x hx; by_contra hx'
    have hev : (fun r ↦ u r x) =ᶠ[𝓝 s] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hs] with r hr
      exact Function.notMem_support.mp fun h ↦ hx' (hball hr h)
    exact hx (by rw [timeDeriv_def, hev.deriv_eq]; simp)
  have hφ_supp : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ closedBall 0 R := by
    filter_upwards [ball_mem_nhds t hδ] with s hs
    exact elasticEnergyDensity_support_subset hu (hball hs) (hvel_supp s hs)
  have hderiv_int := hasDerivAt_integral_of_support_subset
    ((contDiff_uncurry_elasticEnergyDensity a b hu).of_le (by simp)) hφ_supp
  let w : E2 → E2 := timeDeriv u t
  have hw_cd : ContDiff ℝ ∞ w := contDiff_slice (contDiff_uncurry_timeDeriv hu) t
  have hw_cs : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) (hvel_supp t (mem_ball_self hδ))
  have hut_cd : ContDiff ℝ ∞ (u t) := contDiff_slice hu t
  have hint_kin : Integrable (fun x ↦ ⟪timeDeriv (timeDeriv u) t x, w x⟫_ℝ) volume :=
    ((contDiff_slice (contDiff_uncurry_timeDeriv (contDiff_uncurry_timeDeriv hu))
      t).continuous.inner hw_cd.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_inner_right _ hw_cs)
  have hint_pot : Integrable (fun x ↦ a ^ 2 * gradInner (u t) w x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x) volume := by
    have h1 := (integrable_gradInner (hut_cd.of_le (by simp)) (hw_cd.of_le (by simp))
      hw_cs).const_mul (a ^ 2)
    have h2 : Integrable
        (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x) volume := by
      have heq : (fun x ↦ (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x) =
          fun x ↦ ((b ^ 2 - a ^ 2) * vectorDiv (u t) x) * vectorDiv w x := by ext x; ring
      rw [heq]
      exact ((continuous_const.mul (contDiff_vectorDiv hut_cd).continuous).mul
        (contDiff_vectorDiv hw_cd).continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_vectorDiv (hw_cd.of_le (by simp)) hw_cs).mul_left
    exact h1.add h2
  have hint_op : Integrable (fun x ↦ ⟪elasticWaveSpatialOp a b (u t) x, w x⟫_ℝ) volume :=
    ((contDiff_elasticWaveSpatialOp a b hut_cd).continuous.inner
      hw_cd.continuous).integrable_of_hasCompactSupport (hasCompactSupport_inner_right _ hw_cs)
  have hgreen := integral_inner_elasticWaveSpatialOp_eq a b
    (hut_cd.of_le (by simp)) (hw_cd.of_le (by simp)) hw_cs
  have hop : ∫ x, (a ^ 2 * gradInner (u t) w x +
      (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x) =
      -∫ x, ⟪elasticWaveSpatialOp a b (u t) x, w x⟫_ℝ := by rw [hgreen, neg_neg]
  have hpoint : (fun x ↦ deriv (fun r ↦ φ r x) t) =
      fun x ↦ ⟪timeDeriv (timeDeriv u) t x, w x⟫_ℝ +
        (a ^ 2 * gradInner (u t) w x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x) := by
    ext x; rw [(hasDerivAt_elasticEnergyDensity_time (hu.of_le (by simp)) a b t x).deriv]; ring
  refine hderiv_int.congr_deriv ?_
  rw [hpoint, integral_add hint_kin hint_pot, hop, ← sub_eq_add_neg,
    ← integral_sub hint_kin hint_op]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hpde : timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x =
      F t x - V x • w x := by have h := hsol.pde t x; dsimp [w]; rw [← h]; abel
  rw [← inner_sub_left, hpde]

private lemma deriv_eq_zero_on_Icc_of_support_subset {u : ℝ → E2 → E2}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) {t R : ℝ} (ht : 0 < t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R)
    {s : ℝ} (hs : s ∈ Icc 0 t) {x : E2} (hx : x ∉ closedBall 0 R) : timeDeriv u s x = 0 := by
  rw [timeDeriv_def, ← ((contDiff_timeCurve hu x).differentiable (by simp) s).derivWithin
    (uniqueDiffOn_Icc ht s hs)]
  have hcongr : EqOn (fun r ↦ u r x) (fun _ ↦ (0 : E2)) (Icc 0 t) := fun r hr ↦
    Function.notMem_support.mp fun h ↦ hx (hsupp r hr h)
  rw [derivWithin_congr hcongr (hcongr hs)]; simp

private lemma continuousOn_integral_Icc_of_support_subset {f : ℝ → E2 → ℝ}
    (hf : Continuous (Function.uncurry f)) {t R : ℝ}
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ closedBall (0 : E2) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, f s x) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : E2) R)).exists_bound_of_continuousOn hf.continuousOn
  let M' : ℝ := max M 0
  let bound : E2 → ℝ := (closedBall (0 : E2) R).indicator (fun _ ↦ M')
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_) (integrable_indicator_closedBall R M')
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ closedBall (0 : E2) R
  · simpa [bound, hx, M'] using (hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0)
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

/-- **Homogeneous damped elastic energy balance on `[0, t]`.** For any smooth solution `u` of the
homogeneous damped elastic wave equation (`F = 0`) whose spatial support stays inside
`closedBall 0 R` uniformly for `s ∈ [0, t]` (`0 ≤ t`),
`elasticEnergy a b u t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖timeDeriv u s x‖ ^ 2 =
  elasticEnergy a b u 0`. -/
theorem elasticEnergy_add_integral_eq_initial {a b : ℝ} {V : E2 → ℝ} {u : ℝ → E2 → E2}
    (hsol : IsSmoothElasticWaveSolution a b V 0 u) {t R : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R) :
    elasticEnergy a b u t + ∫ s in (0 : ℝ)..t, ∫ x, V x * ‖timeDeriv u s x‖ ^ 2 =
      elasticEnergy a b u 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hu := hsol.contDiff
  have hvel_supp : ∀ s ∈ Icc 0 t, Function.support (timeDeriv u s) ⊆ closedBall 0 R :=
    fun s hs x hx ↦ by by_contra hx'; exact hx (deriv_eq_zero_on_Icc_of_support_subset
      hu ht_pos hsupp hs hx')
  have hE_cont : ContinuousOn (elasticEnergy a b u) (Icc 0 t) :=
    continuousOn_integral_Icc_of_support_subset
      (contDiff_uncurry_elasticEnergyDensity a b hu).continuous fun s hs x hx ↦
        Function.notMem_support.mp fun h ↦
          hx (elasticEnergyDensity_support_subset hu (hsupp s hs) (hvel_supp s hs) h)
  let ψ : ℝ → E2 → ℝ := fun s x ↦
    ⟪elasticWaveSpatialOp a b (u s) x - timeDeriv (timeDeriv u) s x, timeDeriv u s x⟫_ℝ
  have hψ_eq : ∀ s x, V x * ‖timeDeriv u s x‖ ^ 2 = ψ s x := fun s x ↦ by
    have hpde : V x • timeDeriv u s x =
        elasticWaveSpatialOp a b (u s) x - timeDeriv (timeDeriv u) s x := by
      have h := hsol.pde s x; simp only [Pi.zero_apply] at h; rw [← sub_eq_zero]
      calc V x • timeDeriv u s x - (elasticWaveSpatialOp a b (u s) x - timeDeriv (timeDeriv u) s x)
          = timeDeriv (timeDeriv u) s x - elasticWaveSpatialOp a b (u s) x +
              V x • timeDeriv u s x := by abel
      _ = 0 := h
    dsimp [ψ]; rw [← hpde, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hψ_cont : Continuous (Function.uncurry ψ) :=
    (((contDiff_uncurry_elasticWaveSpatialOp a b hu).sub
      (contDiff_uncurry_timeDeriv (contDiff_uncurry_timeDeriv hu))).inner ℝ
      (contDiff_uncurry_timeDeriv hu)).continuous
  have hD_cont : ContinuousOn (fun s ↦ ∫ x, V x * ‖timeDeriv u s x‖ ^ 2) (Icc 0 t) := by
    simp_rw [hψ_eq]
    exact continuousOn_integral_Icc_of_support_subset hψ_cont (R := R) fun s hs x hx ↦ by
      simp [ψ, Function.notMem_support.mp fun h ↦ hx (hvel_supp s hs h)]
  have hderiv_Ioo : ∀ s ∈ Ioo 0 t,
      HasDerivAt (elasticEnergy a b u) (-∫ x, V x * ‖timeDeriv u s x‖ ^ 2) s := fun s hs ↦ by
    have hnhds : ∀ᶠ r in 𝓝 s, Function.support (u r) ⊆ closedBall 0 R := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr; exact hsupp r hr
    refine (hasDerivAt_elasticEnergy_of_inhomog hsol hnhds).congr_deriv ?_
    have heq : (fun x ↦ ⟪(0 : ℝ → E2 → E2) s x - V x • timeDeriv u s x, timeDeriv u s x⟫_ℝ) =
        fun x ↦ -(V x * ‖timeDeriv u s x‖ ^ 2) := by ext x; simp [real_inner_smul_left]
    rw [heq, integral_neg]
  have hint : IntervalIntegrable (fun s ↦ -∫ x, V x * ‖timeDeriv u s x‖ ^ 2) volume 0 t :=
    hD_cont.neg.intervalIntegrable_of_Icc ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont hderiv_Ioo hint
  rw [intervalIntegral.integral_neg] at hFTC; linarith

/-- Energy conservation for undamped (`V = 0`) smooth elastic waves with uniform spatial
support on `[0, t]`. -/
theorem elasticEnergy_eq_initial_of_undamped {a b : ℝ} {u : ℝ → E2 → E2}
    (hsol : IsSmoothElasticWaveSolution a b 0 0 u) {t R : ℝ} (ht : 0 ≤ t)
    (hsupp : ∀ s ∈ Icc 0 t, Function.support (u s) ⊆ closedBall 0 R) :
    elasticEnergy a b u t = elasticEnergy a b u 0 := by
  simpa using elasticEnergy_add_integral_eq_initial hsol ht hsupp

end EnergyIdentities

/-! ### 5. Plane-Wave Cauchy Witness -/

section Witness

/-- Planar transverse shear wave `u(t, x) = cos(a t) sin(x₁) e₀` on `EuclideanSpace ℝ (Fin 2)`
solving the undamped isotropic elastic wave equation with shear speed `a`. -/
def planeShearWave (a t : ℝ) (x : E2) : E2 :=
  (Real.cos (a * t) * Real.sin (x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

theorem planeShearWave_def (a t : ℝ) (x : E2) : planeShearWave a t x =
    (Real.cos (a * t) * Real.sin (x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

private lemma contDiff_uncurry_planeShearWave (a : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (planeShearWave a)) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ Real.cos (a * p.1)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ Real.sin (p.2 1)) :=
    Real.contDiff_sin.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp (contDiff_snd (E := ℝ) (F := E2)))
  exact (h1.mul h2).smul contDiff_const

private lemma timeDeriv_planeShearWave (a t : ℝ) (x : E2) : timeDeriv (planeShearWave a) t x =
    (-a * Real.sin (a * t) * Real.sin (x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have hcos : HasDerivAt (fun s ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  exact hasDerivAt_timeDeriv (((hcos.mul_const (Real.sin (x 1))).congr_deriv (by ring)).smul_const
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private lemma timeDeriv_timeDeriv_planeShearWave (a t : ℝ) (x : E2) :
    timeDeriv (timeDeriv (planeShearWave a)) t x =
      (-(a ^ 2 * Real.cos (a * t) * Real.sin (x 1))) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have heq : timeDeriv (planeShearWave a) =
      fun s y ↦ (-a * Real.sin (a * s) * Real.sin (y 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by ext s y i; rw [timeDeriv_planeShearWave]
  rw [heq]
  have hsin : HasDerivAt (fun s ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (a * t)).comp t ((hasDerivAt_id t).const_mul a)
  exact hasDerivAt_timeDeriv ((((hsin.const_mul (-a)).mul_const (Real.sin (x 1))).congr_deriv
    (by ring)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))

private lemma hasFDerivAt_cos_mul_sin (c : ℝ) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ c * Real.sin (y 1))
      ((c * Real.cos (x 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
  have hs : HasFDerivAt (fun y : E2 ↦ Real.sin (y 1))
      (Real.cos (x 1) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine (hs.const_mul c).congr_fderiv ?_; ext v; simp [mul_assoc]

private lemma hasFDerivAt_cos_mul_cos (c : ℝ) (x : E2) :
    HasFDerivAt (fun y : E2 ↦ c * Real.cos (y 1))
      ((-(c * Real.sin (x 1))) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
  have hc : HasFDerivAt (fun y : E2 ↦ Real.cos (y 1))
      ((-Real.sin (x 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cos (x 1)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine (hc.const_mul c).congr_fderiv ?_; ext v; simp [mul_assoc]

private lemma vectorDiv_planeShearWave (a t : ℝ) (x : E2) :
    vectorDiv (planeShearWave a t) x = 0 := by
  rw [vectorDiv_eq_sum_fderiv ((contDiff_slice (contDiff_uncurry_planeShearWave a)
    t).differentiable (by simp) x), Fin.sum_univ_two]
  have h0 : fderiv ℝ (fun y ↦ planeShearWave a t y 0) x
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    have hfun : (fun y ↦ planeShearWave a t y 0) = fun y ↦ Real.cos (a * t) * Real.sin (y 1) := by
      ext y; simp [planeShearWave]
    rw [hfun, (hasFDerivAt_cos_mul_sin (Real.cos (a * t)) x).fderiv]; simp
  have h1 : fderiv ℝ (fun y ↦ planeShearWave a t y 1) x
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by
    have hfun : (fun y ↦ planeShearWave a t y 1) = 0 := by ext y; simp [planeShearWave]
    rw [hfun]; simp
  simp [h0, h1]

private lemma laplacian_planeShearWave (a t : ℝ) (x : E2) :
    Δ (planeShearWave a t) x =
      (-(Real.cos (a * t) * Real.sin (x 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  have hslice := contDiff_slice (contDiff_uncurry_planeShearWave a) t
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    ((hslice.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x), Fin.sum_univ_two,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  have hfirst : ∀ y, fderiv ℝ (planeShearWave a t) y =
      (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight
        ((Real.cos (a * t) * Real.cos (y 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) :=
    fun y ↦ ((hasFDerivAt_cos_mul_sin (Real.cos (a * t)) y).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv.trans (by
      ext v i; simp [smul_smul, mul_comm])
  have ht0 : fderiv ℝ (fun y ↦ fderiv ℝ (planeShearWave a t) y
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) x
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := by
    have hfun : (fun y ↦ fderiv ℝ (planeShearWave a t) y
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) = 0 := by ext y i; rw [hfirst y]; simp
    rw [hfun]; simp
  have ht1 : fderiv ℝ (fun y ↦ fderiv ℝ (planeShearWave a t) y
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) x
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      (-(Real.cos (a * t) * Real.sin (x 1))) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    have hfun : (fun y ↦ fderiv ℝ (planeShearWave a t) y
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
        fun y ↦ (Real.cos (a * t) * Real.cos (y 1)) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by ext y i; rw [hfirst y]; simp
    rw [hfun, ((hasFDerivAt_cos_mul_cos (Real.cos (a * t)) x).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fderiv]; simp
  rw [ht0, ht1, zero_add]

/-- `planeShearWave a` is a smooth Cauchy solution of the undamped isotropic elastic wave
equation with initial displacement `planeShearWave a 0` and zero initial velocity. -/
theorem isSmoothElasticWaveCauchy_planeShearWave (a b : ℝ) :
    IsSmoothElasticWaveCauchy a b 0 (planeShearWave a 0) 0 (planeShearWave a) := by
  refine ⟨⟨contDiff_uncurry_planeShearWave a, fun t x ↦ ?_⟩, rfl, ?_⟩
  · have hdiv : vectorDiv (planeShearWave a t) = 0 := funext (vectorDiv_planeShearWave a t)
    have hgrad0 : ∇ (0 : E2 → ℝ) x = 0 := by simp [gradient]
    rw [elasticWaveSpatialOp_def, hdiv, hgrad0, timeDeriv_timeDeriv_planeShearWave,
      laplacian_planeShearWave]
    simp [smul_smul, mul_assoc]
  · ext x i; rw [timeDeriv_planeShearWave]; simp

/-- For nonzero shear speed `a ≠ 0`, `planeShearWave a 0` has strictly positive elastic energy
density at the origin. -/
theorem elasticEnergyDensity_planeShearWave_pos {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    0 < elasticEnergyDensity a b (planeShearWave a 0) 0 0 := by
  have hdiv : vectorDiv (planeShearWave a 0) 0 = 0 := vectorDiv_planeShearWave a 0 0
  have hgrad : gradNormSq (planeShearWave a 0) 0 = 1 := by
    rw [gradNormSq_def, Fin.sum_univ_two]
    have h0 : ∇ (fun y ↦ planeShearWave a 0 y 0) 0 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      have hd : HasFDerivAt (fun y : E2 ↦ Real.sin (y 1)) (EuclideanSpace.proj (𝕜 := ℝ) 1) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (0 : ℝ)).comp_hasFDerivAt (0 : E2)
          (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
      have hfun : (fun y ↦ planeShearWave a 0 y 0) = fun y ↦ Real.sin (y 1) := by
        ext y; simp [planeShearWave]
      rw [hfun]; ext j; rw [apply_eq_inner_single, inner_gradient_left, hd.fderiv]
      simp [PiLp.single_apply, eq_comm]
    have h1 : ∇ (fun y ↦ planeShearWave a 0 y 1) 0 = 0 := by
      have hfun : (fun y ↦ planeShearWave a 0 y 1) = 0 := by ext y; simp [planeShearWave]
      rw [hfun]; simp [gradient]
    rw [h0, h1]; simp
  rw [elasticEnergyDensity_def, hdiv, hgrad]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, mul_one, mul_zero, add_zero]
  positivity

end Witness

end PaperLib.Elasticity

end

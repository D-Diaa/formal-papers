/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HermitianManifold.ChernCurvature
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Metric Comparison Endomorphism, Jacobi Trace Formula, and Cartan Curvature Trace

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops
the local-to-global comparison infrastructure for two smooth Hermitian metrics `h₀, h₁` on a
finite-rank holomorphic vector bundle `V → M`:

1. **Metric comparison endomorphism** (`PaperLib.HermitianManifold.metricComparisonEnd`):
   unique smooth bundle endomorphism `H ∈ C^∞(M, End_ℂ(V))` satisfying `h₁(u, w) = h₀(H u, w)`,
   together with Hermitian self-adjointness, strict positivity, invertibility
   (`metricComparisonEquiv`), positive real determinant (`detMetricComparison`), smooth logarithm
   (`logDetMetricComparison`), and local Gram-matrix formulas `G₁ = G₀ * M_H`, `M_H = G₀⁻¹ * G₁`,
   and `det H = det G₁ / det G₀`.
2. **Jacobi determinant/trace formulas**: manifold derivative of `Matrix.det` via adjugate
   (`mvfderiv_matrix_det`), invertible logarithmic derivative (`mvfderiv_log_det_matrix`), and the
   local holomorphic frame trace identity `∂ log det G = tr_ℂ θ`
   (`oneZeroPart_mvfderiv_log_det_holomorphicFrameGramMatrix_eq_trace`).
3. **Cartan curvature trace formula**: local holomorphic frame identity
   `tr_ℂ Θ(V, h)_{x₀}(u, v) = d(tr_ℂ θ~)_{x₀}(u, v) = (∂̄ ∂ (χ log det G))_{x₀}(u, v)`
   (`trace_chernCurvatureOp_eq_mextDeriv_cutoffTrace`,
   `trace_chernCurvatureOp_eq_delBar_del_cutoffLogDetGram`).

## References

- S. Kobayashi, *Differential Geometry of Complex Vector Bundles*, Princeton University Press,
  1987, Chapter I & Chapter III.
- P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978 / 1994, Chapter 1.
-/

public section

noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Finset Module Set TauCeti
open TopologicalSpace VectorField _root_.HermitianManifold
open scoped Bundle ComplexConjugate ComplexOrder ContDiff InnerProductSpace Manifold
open scoped Matrix TauCeti.ComplexManifold Topology

open SmoothAlmostComplexStructure

namespace PaperLib.HermitianManifold

private lemma complex_smul_decomp {G : Type*} [AddCommGroup G] [Module ℂ G] [Module ℝ G]
    [IsScalarTower ℝ ℂ G] (c : ℂ) (v : G) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← algebraMap_smul ℂ c.re v, ← algebraMap_smul ℂ c.im (Complex.I • v),
    smul_smul, ← add_smul, Complex.coe_algebraMap, Complex.re_add_im]

private theorem contMDiffOn_mul_complex {EB HB X : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    [TopologicalSpace X] [ChartedSpace HB X] {n : ℕ∞ω} {f g : X → ℂ} {s : Set X}
    (hf : ContMDiffOn IB 𝓘(ℝ, ℂ) n f s) (hg : ContMDiffOn IB 𝓘(ℝ, ℂ) n g s) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ f x * g x) s :=
  ((ContinuousLinearMap.mul ℝ ℂ).contDiff.contMDiff.comp_contMDiffOn hf).clm_apply hg

private theorem contMDiffOn_matrix_det_comp {EB HB X : Type*} [NormedAddCommGroup EB]
    [NormedSpace ℝ EB] [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    [TopologicalSpace X] [ChartedSpace HB X] {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : X → Matrix ι ι ℂ} {s : Set X}
    (hA : ∀ i j, ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ A x i j) s) :
    ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ (A x).det) s := by
  rw [show (fun x : X ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, A x (σ i) i
    from funext fun x ↦ by rw [Matrix.det_apply]; simp [Units.smul_def]]
  refine contMDiffOn_finsetSum fun σ _ ↦ contMDiffOn_mul_complex contMDiffOn_const ?_
  have hprod (S : Finset ι) : ContMDiffOn IB 𝓘(ℝ, ℂ) n (fun x ↦ ∏ i ∈ S, A x (σ i) i) s := by
    induction S using Finset.induction_on with
    | empty => simpa using contMDiffOn_const (c := (1 : ℂ))
    | insert i S hi ih =>
      simpa only [Finset.prod_insert hi] using contMDiffOn_mul_complex (hA (σ i) i) ih
  exact hprod Finset.univ

/-! ### 1. The Metric Comparison Endomorphism `H` -/

section MetricComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]

private def metricComparisonLinear
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : V x →ₗ[ℂ] V x := by
  let _ : RiemannianBundle V := ⟨h₀.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (V x) := h₀.complexInnerProductSpace hI₀ x
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have _ : CompleteSpace (V x) := FiniteDimensional.completeSpace ℂ (V x)
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  let φ : V x → StrongDual ℂ (V x) := fun w ↦
    let L : V x →ₗ[ℂ] ℂ :=
      { toFun := fun u ↦ hermitianInner h₁ hI₁ x w u
        map_add' := fun u₁ u₂ ↦ hermitianInner_add_right h₁ hI₁ x w u₁ u₂
        map_smul' := fun c u ↦ hermitianInner_smul_right h₁ hI₁ x c w u }
    ⟨L, L.continuous_of_finiteDimensional⟩
  exact
    { toFun := fun w ↦ (InnerProductSpace.toDual ℂ (V x)).symm (φ w)
      map_add' := fun w₁ w₂ ↦ by
        rw [show φ (w₁ + w₂) = φ w₁ + φ w₂ from by ext u; exact hermitianInner_add_left .., map_add]
      map_smul' := fun c w ↦ by
        have hsm : φ (c • w) = star c • φ w := by
          ext u; exact hermitianInner_smul_left h₁ hI₁ x c w u
        rw [hsm, map_smulₛₗ, starRingEnd_apply, star_star, RingHom.id_apply] }

private theorem hermitianInner_metricComparisonLinear_left
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h₀ hI₀ x (metricComparisonLinear h₀ hI₀ h₁ hI₁ x u) w =
      hermitianInner h₁ hI₁ x u w := by
  let _ : RiemannianBundle V := ⟨h₀.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (V x) := h₀.complexInnerProductSpace hI₀ x
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have _ : CompleteSpace (V x) := FiniteDimensional.completeSpace ℂ (V x)
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  rw [← inner_complexInnerProductSpace_eq_hermitianInner h₀ hI₀ x]
  dsimp only [metricComparisonLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- The **metric comparison endomorphism** `H : ∀ x : M, V x →L[ℂ] V x` relating two smooth
Hermitian metrics `h₀, h₁` on `V` via `h₁(u, w) = h₀(H_x u, w)` (and equivalently
`⟨u, w⟩_{h₁} = ⟨H_x u, w⟩_{h₀} = ⟨u, H_x w⟩_{h₀}`). -/
def metricComparisonEnd
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : V x →L[ℂ] V x :=
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  ⟨metricComparisonLinear h₀ hI₀ h₁ hI₁ x,
    (metricComparisonLinear h₀ hI₀ h₁ hI₁ x).continuous_of_finiteDimensional⟩

/-- Hermitian pairing relation on the left: `⟨H_x u, w⟩_{h₀} = ⟨u, w⟩_{h₁}`. -/
@[simp]
theorem hermitianInner_metricComparisonEnd_left
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h₀ hI₀ x (metricComparisonEnd h₀ hI₀ h₁ hI₁ x u) w =
      hermitianInner h₁ hI₁ x u w :=
  hermitianInner_metricComparisonLinear_left h₀ hI₀ h₁ hI₁ x u w

/-- Hermitian pairing relation on the right (and self-adjointness):
`⟨u, H_x w⟩_{h₀} = ⟨u, w⟩_{h₁}`. -/
@[simp]
theorem hermitianInner_metricComparisonEnd_right
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h₀ hI₀ x u (metricComparisonEnd h₀ hI₀ h₁ hI₁ x w) =
      hermitianInner h₁ hI₁ x u w := by
  rw [← hermitianInner_conj_symm h₀ hI₀, hermitianInner_metricComparisonEnd_left,
    hermitianInner_conj_symm]

/-- Self-adjointness of `metricComparisonEnd` with respect to `h₀`:
`⟨H_x u, w⟩_{h₀} = ⟨u, H_x w⟩_{h₀}`. -/
theorem hermitianInner_metricComparisonEnd_symm
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    hermitianInner h₀ hI₀ x (metricComparisonEnd h₀ hI₀ h₁ hI₁ x u) w =
      hermitianInner h₀ hI₀ x u (metricComparisonEnd h₀ hI₀ h₁ hI₁ x w) := by
  rw [hermitianInner_metricComparisonEnd_left, hermitianInner_metricComparisonEnd_right]

/-- Defining real inner-product relation `h₀(H_x u, w) = h₁(u, w)`. -/
@[simp]
theorem inner_metricComparisonEnd_left
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    h₀.inner x (metricComparisonEnd h₀ hI₀ h₁ hI₁ x u) w = h₁.inner x u w := by
  rw [← hermitianInner_re h₀ hI₀, hermitianInner_metricComparisonEnd_left,
    hermitianInner_re h₁ hI₁]

/-- Defining real inner-product relation `h₀(u, H_x w) = h₁(u, w)`. -/
@[simp]
theorem inner_metricComparisonEnd_right
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u w : V x) :
    h₀.inner x u (metricComparisonEnd h₀ hI₀ h₁ hI₁ x w) = h₁.inner x u w := by
  rw [h₀.symm, inner_metricComparisonEnd_left, h₁.symm]

/-- Uniqueness of `metricComparisonEnd`: any fiber map `T` satisfying `h₀(T u, w) = h₁(u, w)`
for all `u, w ∈ V_x` agrees with `metricComparisonEnd h₀ hI₀ h₁ hI₁ x`. -/
theorem eq_metricComparisonEnd_of_inner_eq
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (T : V x → V x) (hT : ∀ u w : V x, h₀.inner x (T u) w = h₁.inner x u w)
    (u : V x) : T u = metricComparisonEnd h₀ hI₀ h₁ hI₁ x u := by
  by_contra hne; have hpos := h₀.pos x _ (sub_ne_zero.mpr hne)
  have h0 : h₀.inner x (T u - metricComparisonEnd h₀ hI₀ h₁ hI₁ x u)
      (T u - metricComparisonEnd h₀ hI₀ h₁ hI₁ x u) = 0 := by
    simp only [map_sub, sub_apply, hT, inner_metricComparisonEnd_left, sub_self]
  linarith

/-- Strict positivity of `metricComparisonEnd` in `⟨H_x u, u⟩_{h₀} = h₁(u, u) > 0`. -/
theorem hermitianInner_metricComparisonEnd_self_pos
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) {u : V x} (hu : u ≠ 0) :
    0 < (hermitianInner h₀ hI₀ x (metricComparisonEnd h₀ hI₀ h₁ hI₁ x u) u).re := by
  rw [hermitianInner_metricComparisonEnd_left, hermitianInner_re]; exact h₁.pos x u hu

/-- Injectivity of `metricComparisonEnd h₀ hI₀ h₁ hI₁ x`. -/
theorem injective_metricComparisonEnd
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : Function.Injective (metricComparisonEnd h₀ hI₀ h₁ hI₁ x) := by
  rw [injective_iff_map_eq_zero]; intro u hu; by_contra hu0
  have hpos := h₁.pos x u hu0
  have h0 : h₁.inner x u u = 0 := by
    rw [← inner_metricComparisonEnd_left h₀ hI₀ h₁ hI₁ x u u, hu, map_zero, zero_apply]
  linarith

/-- Bijectivity of `metricComparisonEnd h₀ hI₀ h₁ hI₁ x`. -/
theorem bijective_metricComparisonEnd
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : Function.Bijective (metricComparisonEnd h₀ hI₀ h₁ hI₁ x) :=
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have hinj := injective_metricComparisonEnd h₀ hI₀ h₁ hI₁ x
  ⟨hinj, (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap.injective_iff_surjective.mp hinj⟩

/-- Continuous `ℂ`-linear equivalence `H_x : V_x ≃L[ℂ] V_x` induced by `metricComparisonEnd`. -/
def metricComparisonEquiv
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : V x ≃L[ℂ] V x :=
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  have _ : T2Space (V x) := FiberBundle.t2Space F V x
  let e := LinearEquiv.ofBijective (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap
    (bijective_metricComparisonEnd h₀ hI₀ h₁ hI₁ x)
  { e with
    continuous_toFun := (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).continuous
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }

@[simp]
theorem metricComparisonEquiv_apply
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u : V x) :
    metricComparisonEquiv h₀ hI₀ h₁ hI₁ x u = metricComparisonEnd h₀ hI₀ h₁ hI₁ x u := by rfl

/-- The inverse comparison equivalence `(metricComparisonEquiv h₀ hI₀ h₁ hI₁ x).symm` equals
`metricComparisonEnd h₁ hI₁ h₀ hI₀ x`. -/
theorem metricComparisonEquiv_symm_apply
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (u : V x) :
    (metricComparisonEquiv h₀ hI₀ h₁ hI₁ x).symm u =
      metricComparisonEnd h₁ hI₁ h₀ hI₀ x u := by
  refine eq_metricComparisonEnd_of_inner_eq h₁ hI₁ h₀ hI₀ x _ (fun v w ↦ ?_) u
  rw [← inner_metricComparisonEnd_left h₀ hI₀ h₁ hI₁ x _ w,
    ← metricComparisonEquiv_apply h₀ hI₀ h₁ hI₁ x, ContinuousLinearEquiv.apply_symm_apply]

/-- Algebraic Gram-matrix identity `G₁ = G₀ * M_H` relative to any `ℂ`-basis `b` of `V_x`. -/
theorem gramMatrix_eq_mul_toMatrix_metricComparisonEnd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (b : Module.Basis ι ℂ (V x)) :
    Matrix.of (fun i j ↦ hermitianInner h₁ hI₁ x (b i) (b j)) =
      Matrix.of (fun i j ↦ hermitianInner h₀ hI₀ x (b i) (b j)) *
        LinearMap.toMatrix b b (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap := by
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply,
    ← hermitianInner_metricComparisonEnd_right h₀ hI₀ h₁ hI₁ x (b i) (b j)]
  have hrep : (metricComparisonEnd h₀ hI₀ h₁ hI₁ x) (b j) =
      ∑ a : ι, LinearMap.toMatrix b b (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap a j •
        b a := by
    conv_lhs => rw [← b.sum_repr ((metricComparisonEnd h₀ hI₀ h₁ hI₁ x) (b j))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.toMatrix_apply]; rfl
  rw [hrep, hermitianInner_sum_right]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hermitianInner_smul_right, Matrix.of_apply, mul_comm]

omit [FiniteDimensional ℂ F] [∀ (x : M), IsTopologicalAddGroup (V x)]
  [∀ (x : M), ContinuousSMul ℝ (V x)] [∀ (x : M), ContinuousSMul ℂ (V x)] [VectorBundle ℂ F V] in
private theorem posDef_gramMatrix_of_basis {ι : Type*}
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    (x : M) (b : Module.Basis ι ℂ (V x)) :
    (Matrix.of (fun i j ↦ hermitianInner h hI x (b i) (b j))).PosDef := by
  classical
  have hherm : (Matrix.of (fun i j ↦ hermitianInner h hI x (b i) (b j))).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hermitianInner_conj_symm]
  refine ⟨hherm, fun v hv ↦ ?_⟩
  let u : V x := v.sum fun j c ↦ c • b j
  have hu : u ≠ 0 := by
    intro h0; apply hv
    have hrepr : b.repr u = v := b.repr_linearCombination v
    rw [h0, map_zero] at hrepr; exact hrepr.symm
  have hquad :
      (v.sum fun i xi ↦ v.sum fun j xj ↦
        star xi * (Matrix.of (fun i j ↦ hermitianInner h hI x (b i) (b j)) i j) * xj) =
      hermitianInner h hI x u u := by
    simp only [Finsupp.sum, u, hermitianInner_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hermitianInner_sum_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hermitianInner_smul_left, hermitianInner_smul_right, starRingEnd_apply, Matrix.of_apply]
    ring
  rw [hquad, hermitianInner_self]
  exact Complex.lt_def.mpr ⟨h.pos x u hu, rfl⟩

/-- Inverse Gram-matrix formula `M_H = G₀⁻¹ * G₁` relative to any `ℂ`-basis `b` of `V_x`. -/
theorem toMatrix_metricComparisonEnd_eq_inv_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (b : Module.Basis ι ℂ (V x)) :
    LinearMap.toMatrix b b (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap =
      (Matrix.of (fun i j ↦ hermitianInner h₀ hI₀ x (b i) (b j)))⁻¹ *
        Matrix.of (fun i j ↦ hermitianInner h₁ hI₁ x (b i) (b j)) := by
  have hdet : IsUnit (Matrix.of (fun i j ↦ hermitianInner h₀ hI₀ x (b i) (b j))).det :=
    (posDef_gramMatrix_of_basis h₀ hI₀ x b).det_pos.ne'.isUnit
  rw [gramMatrix_eq_mul_toMatrix_metricComparisonEnd h₀ hI₀ h₁ hI₁ x b, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Positivity of `det_ℂ H_x` under `ComplexOrder` (`0 < LinearMap.det (H x)`). -/
theorem det_metricComparisonEnd_pos_complexOrder
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) :
    0 < LinearMap.det (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap := by
  let _ : RiemannianBundle V := ⟨h₀.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (V x) := h₀.complexInnerProductSpace hI₀ x
  have _ : FiniteDimensional ℂ (V x) := VectorBundle.finiteDimensional ℂ F V x
  let b := stdOrthonormalBasis ℂ (V x)
  rw [← LinearMap.det_toMatrix b.toBasis]
  have hG₀ : Matrix.of (fun i j ↦ hermitianInner h₀ hI₀ x (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.of_apply, ← inner_complexInnerProductSpace_eq_hermitianInner h₀ hI₀ x,
      orthonormal_iff_ite.mp b.orthonormal i j, Matrix.one_apply]
  have hM : LinearMap.toMatrix b.toBasis b.toBasis
      (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap =
      Matrix.of (fun i j ↦ hermitianInner h₁ hI₁ x (b i) (b j)) := by
    rw [toMatrix_metricComparisonEnd_eq_inv_mul h₀ hI₀ h₁ hI₁ x b.toBasis]
    simpa only [OrthonormalBasis.coe_toBasis] using by rw [hG₀, inv_one, Matrix.one_mul]
  rw [hM]; exact (posDef_gramMatrix_of_basis h₁ hI₁ x b.toBasis).det_pos

/-- Strictly positive real determinant `detMetricComparison h₀ hI₀ h₁ hI₁ x = (det_ℂ H_x).re`. -/
def detMetricComparison
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : ℝ :=
  (LinearMap.det (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap).re

/-- Strict positivity `0 < detMetricComparison h₀ hI₀ h₁ hI₁ x`. -/
theorem detMetricComparison_pos
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : 0 < detMetricComparison h₀ hI₀ h₁ hI₁ x :=
  (Complex.lt_def.mp (det_metricComparisonEnd_pos_complexOrder h₀ hI₀ h₁ hI₁ x)).1

/-- Vanishing imaginary part `(LinearMap.det (H x)).im = 0`. -/
theorem det_metricComparisonEnd_im_eq_zero
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) : (LinearMap.det (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap).im = 0 :=
  (Complex.lt_def.mp (det_metricComparisonEnd_pos_complexOrder h₀ hI₀ h₁ hI₁ x)).2.symm

/-- Real embedding `(detMetricComparison h₀ hI₀ h₁ hI₁ x : ℂ) = det_ℂ H_x`. -/
@[simp]
theorem coe_detMetricComparison
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) :
    (detMetricComparison h₀ hI₀ h₁ hI₁ x : ℂ) =
      LinearMap.det (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap :=
  Complex.ext rfl (det_metricComparisonEnd_im_eq_zero h₀ hI₀ h₁ hI₁ x).symm

/-- Determinant ratio formula `det_ℂ H_x = det G₁(x) / det G₀(x)` in any `ℂ`-basis `b` of `V_x`. -/
theorem det_metricComparisonEnd_eq_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) (b : Module.Basis ι ℂ (V x)) :
    LinearMap.det (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap =
      (Matrix.of (fun i j ↦ hermitianInner h₁ hI₁ x (b i) (b j))).det /
        (Matrix.of (fun i j ↦ hermitianInner h₀ hI₀ x (b i) (b j))).det := by
  rw [← LinearMap.det_toMatrix b, toMatrix_metricComparisonEnd_eq_inv_mul h₀ hI₀ h₁ hI₁ x b,
    Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_comm, ← div_eq_mul_inv]

/-- Local frame Gram-matrix equations `G₁ = G₀ * M_H`, `M_H = G₀⁻¹ * G₁`, and
`det H = det G₁ / det G₀` for any local `ℂ`-frame `hframe`. -/
theorem holomorphicFrameGramMatrix_comparison {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} {n : ℕ∞ω}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F n frame U) {x : M} (hx : x ∈ U) :
    let b := hframe.toBasisAt hx
    let MH := LinearMap.toMatrix b b (metricComparisonEnd h₀ hI₀ h₁ hI₁ x).toLinearMap
    holomorphicFrameGramMatrix h₁ hI₁ frame x =
        holomorphicFrameGramMatrix h₀ hI₀ frame x * MH ∧
      MH = (holomorphicFrameGramMatrix h₀ hI₀ frame x)⁻¹ *
        holomorphicFrameGramMatrix h₁ hI₁ frame x ∧
      (detMetricComparison h₀ hI₀ h₁ hI₁ x : ℂ) =
        (holomorphicFrameGramMatrix h₁ hI₁ frame x).det /
          (holomorphicFrameGramMatrix h₀ hI₀ frame x).det := by
  intro b MH
  have hG (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
      (hI : ∀ y (u w : V y), h.inner y (Complex.I • u) (Complex.I • w) = h.inner y u w) :
      Matrix.of (fun i j ↦ hermitianInner h hI x (b i) (b j)) =
        holomorphicFrameGramMatrix h hI frame x := by
    ext i j; simp [b, hframe.toBasisAt_coe hx]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hG] using gramMatrix_eq_mul_toMatrix_metricComparisonEnd h₀ hI₀ h₁ hI₁ x b
  · simpa only [hG] using toMatrix_metricComparisonEnd_eq_inv_mul h₀ hI₀ h₁ hI₁ x b
  · rw [coe_detMetricComparison]
    simpa only [hG] using det_metricComparisonEnd_eq_div h₀ hI₀ h₁ hI₁ x b

/-- Real determinant ratio formula in any local `ℂ`-frame `hframe`:
`detMetricComparison h₀ hI₀ h₁ hI₁ x = (det G₁ x).re / (det G₀ x).re`. -/
theorem detMetricComparison_eq_div_holomorphicFrameGramMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} {n : ℕ∞ω}
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F n frame U) {x : M} (hx : x ∈ U) :
    detMetricComparison h₀ hI₀ h₁ hI₁ x =
      (holomorphicFrameGramMatrix h₁ hI₁ frame x).det.re /
        (holomorphicFrameGramMatrix h₀ hI₀ frame x).det.re := by
  have hc := (holomorphicFrameGramMatrix_comparison h₀ hI₀ h₁ hI₁ hframe hx).2.2
  have him₀ : (holomorphicFrameGramMatrix h₀ hI₀ frame x).det.im = 0 :=
    (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h₀ hI₀ hframe hx).det_pos).2.symm
  have him₁ : (holomorphicFrameGramMatrix h₁ hI₁ frame x).det.im = 0 :=
    (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h₁ hI₁ hframe hx).det_pos).2.symm
  have hre_c := congrArg Complex.re hc; rw [Complex.ofReal_re] at hre_c
  have h0 : (holomorphicFrameGramMatrix h₀ hI₀ frame x).det =
      ((holomorphicFrameGramMatrix h₀ hI₀ frame x).det.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact him₀)
  have h1 : (holomorphicFrameGramMatrix h₁ hI₁ frame x).det =
      ((holomorphicFrameGramMatrix h₁ hI₁ frame x).det.re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact him₁)
  conv_lhs => rw [hre_c, h0, h1, ← Complex.ofReal_div, Complex.ofReal_re]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- Smoothness (`C^∞`) of `metricComparisonEnd` as a global section of `End_ℝ(V)`. -/
theorem contMDiff_metricComparisonEnd_real [T2Space M]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) x
        ((metricComparisonEnd h₀ hI₀ h₁ hI₁ x).restrictScalars ℝ)) := by
  classical
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  intro _ _ x₀
  let e := trivializationAt F V x₀; let b := Module.finBasis ℂ F; let frame := e.localFrame b
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  have hMH_smooth (a j : Fin (Module.finrank ℂ F)) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ if hy : y ∈ e.baseSet then
          LinearMap.toMatrix (hframe.toBasisAt hy) (hframe.toBasisAt hy)
            (metricComparisonEnd h₀ hI₀ h₁ hI₁ y).toLinearMap a j else 0)
        e.baseSet := by
    have hsum : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ ∑ k : Fin (Module.finrank ℂ F),
          (holomorphicFrameGramMatrix h₀ hI₀ frame y)⁻¹ a k *
            holomorphicFrameGramMatrix h₁ hI₁ frame y k j) e.baseSet :=
      contMDiffOn_finsetSum fun k _ ↦ contMDiffOn_mul_complex
        (contMDiffOn_inv_holomorphicFrameGramMatrix_entry h₀ hI₀ hframe a k)
        (contMDiffOn_holomorphicFrameGramMatrix_entry h₁ hI₁ hframe k j)
    refine hsum.congr fun y hy ↦ ?_
    rw [dite_eq_left_of_eq_true (eq_true hy),
      (holomorphicFrameGramMatrix_comparison h₀ hI₀ h₁ hI₁ hframe hy).2.1, Matrix.mul_apply]
  have h_on : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) x
        ((metricComparisonEnd h₀ hI₀ h₁ hI₁ x).restrictScalars ℝ)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_forall_contMDiff
      (V := V) (W := V) (G := F) le_rfl fun s hs ↦ ?_
    let coordCLM (j : Fin (Module.finrank ℂ F)) : F →L[ℝ] ℂ :=
      (b.coord j).toContinuousLinearMap.restrictScalars ℝ
    have hs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, s y⟩).2) e.baseSet :=
      (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp
        ((show ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s) from hs).contMDiffOn)
    have hc_on (j) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun y ↦ coordCLM j (e ⟨y, s y⟩).2) e.baseSet :=
      (coordCLM j).contMDiff.comp_contMDiffOn hs_on
    let matEntry (y : M) (a j : Fin (Module.finrank ℂ F)) : ℂ :=
      if hy : y ∈ e.baseSet then LinearMap.toMatrix (hframe.toBasisAt hy) (hframe.toBasisAt hy)
        (metricComparisonEnd h₀ hI₀ h₁ hI₁ y).toLinearMap a j else 0
    have htriv_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
        (fun y ↦ (e ⟨y, (metricComparisonEnd h₀ hI₀ h₁ hI₁ y) (s y)⟩).2) e.baseSet := by
      have hcoef_sm (a) : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
          (fun y ↦ ∑ j, matEntry y a j * coordCLM j (e ⟨y, s y⟩).2) e.baseSet :=
        contMDiffOn_finsetSum fun j _ ↦ contMDiffOn_mul_complex (hMH_smooth a j) (hc_on j)
      have hsum_f : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞
          (fun y ↦ ∑ a, (∑ j, matEntry y a j * coordCLM j (e ⟨y, s y⟩).2) • b a) e.baseSet := by
        refine contMDiffOn_finsetSum fun a _ ↦ ?_
        have hre := (Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn (hcoef_sm a)).smul
          (contMDiffOn_const (I' := 𝓘(ℝ, F)) (c := b a))
        have him := (Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn (hcoef_sm a)).smul
          (contMDiffOn_const (I' := 𝓘(ℝ, F)) (c := Complex.I • b a))
        exact (hre.add him).congr fun y _ ↦ complex_smul_decomp _ (b a)
      refine hsum_f.congr fun y hy ↦ ?_
      have hsy_exp : s y = ∑ j, coordCLM j (e ⟨y, s y⟩).2 • frame j y :=
        (e.eq_sum_localFrameCoeff_smul (I := 𝓘(ℂ, E)) (b := b) (s := s) hy).trans
          (Finset.sum_congr rfl fun j _ ↦ by
            rw [e.localFrameCoeff_eq_coeff (I := 𝓘(ℂ, E)) (b := b) (s := s) hy]; rfl)
      have hHy_exp : metricComparisonEnd h₀ hI₀ h₁ hI₁ y (s y) =
          ∑ a, (∑ j, matEntry y a j * coordCLM j (e ⟨y, s y⟩).2) • frame a y := by
        nth_rw 1 [hsy_exp]; rw [map_sum]; simp_rw [map_smul]
        have hfr_exp (j) : metricComparisonEnd h₀ hI₀ h₁ hI₁ y (frame j y) =
            ∑ a, LinearMap.toMatrix (hframe.toBasisAt hy) (hframe.toBasisAt hy)
              (metricComparisonEnd h₀ hI₀ h₁ hI₁ y).toLinearMap a j • frame a y := by
          conv_lhs =>
            rw [← (hframe.toBasisAt hy).sum_repr (metricComparisonEnd h₀ hI₀ h₁ hI₁ y (frame j y))]
          exact Finset.sum_congr rfl fun a _ ↦ by
            simp only [LinearMap.toMatrix_apply, hframe.toBasisAt_coe hy,
              ContinuousLinearMap.coe_coe]
        simp_rw [hfr_exp, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← Finset.sum_smul]
        exact congrArg (· • frame a y) (Finset.sum_congr rfl fun j _ ↦ by
          simp only [matEntry, dite_eq_left_of_eq_true (eq_true hy), mul_comm])
      change (e ⟨y, metricComparisonEnd h₀ hI₀ h₁ hI₁ y (s y)⟩).2 = _
      rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ e hy, hHy_exp, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul]; dsimp only [frame]
      rw [e.localFrame_apply_of_mem_baseSet b hy, TauCeti.Manifold.basisAt_apply,
        Trivialization.continuousLinearMapAt_symmL e hy]
    exact (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mpr htriv_on
  exact h_on.contMDiffAt (e.open_baseSet.mem_nhds hx₀)

/-- Smoothness (`C^∞`) of `H⁻¹` as a global section of `End_ℝ(V)`. -/
theorem contMDiff_metricComparisonEnd_symm_real [T2Space M]
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) x
        (((metricComparisonEquiv h₀ hI₀ h₁ hI₁ x).symm : V x →L[ℂ] V x).restrictScalars ℝ)) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  intro _ _; refine (contMDiff_metricComparisonEnd_real h₁ hI₁ h₀ hI₀).congr fun x ↦ ?_
  refine congrArg (TotalSpace.mk' (F →L[ℝ] F) x) ?_; ext u
  exact metricComparisonEquiv_symm_apply h₀ hI₀ h₁ hI₁ x u

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Smoothness (`C^∞`) of `detMetricComparison h₀ hI₀ h₁ hI₁ : M → ℝ`. -/
theorem contMDiff_detMetricComparison
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (detMetricComparison h₀ hI₀ h₁ hI₁) := by
  intro x₀
  let e := trivializationAt F V x₀; let b := Module.finBasis ℂ F; let frame := e.localFrame b
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V x₀
  have hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet 𝓘(ℂ, E) ∞ b
  have hdet (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
      (hI : ∀ y (u w : V y), h.inner y (Complex.I • u) (Complex.I • w) = h.inner y u w) :
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ (holomorphicFrameGramMatrix h hI frame y).det.re) e.baseSet :=
    Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_matrix_det_comp fun i j ↦
        contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe i j)
  have hinv₀ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y ↦ ((holomorphicFrameGramMatrix h₀ hI₀ frame y).det.re)⁻¹) e.baseSet :=
    (contDiffOn_inv (𝕜 := ℝ) (n := ∞)).contMDiffOn.comp (hdet h₀ hI₀) fun y hy ↦
      (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h₀ hI₀ hframe hy).det_pos).1.ne'
  exact (((hdet h₁ hI₁).mul hinv₀).congr fun y hy ↦ by
    dsimp only [Pi.mul_apply]
    rw [← div_eq_mul_inv, ← detMetricComparison_eq_div_holomorphicFrameGramMatrix
      h₀ hI₀ h₁ hI₁ hframe hy]).contMDiffAt (e.open_baseSet.mem_nhds hx₀)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Smoothness (`C^∞`) of `x ↦ Real.log (detMetricComparison h₀ hI₀ h₁ hI₁ x)` on `M`. -/
theorem contMDiff_log_detMetricComparison
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x ↦ Real.log (detMetricComparison h₀ hI₀ h₁ hI₁ x)) :=
  (Real.contDiffOn_log.contMDiffOn.comp_contMDiff (contMDiff_detMetricComparison h₀ hI₀ h₁ hI₁)
    fun x ↦ (detMetricComparison_pos h₀ hI₀ h₁ hI₁ x).ne')

/-- The globally defined smooth real function `log det H : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` comparing
two smooth Hermitian metrics `h₀, h₁` on `V`. -/
def logDetMetricComparison
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.log (detMetricComparison h₀ hI₀ h₁ hI₁ x),
    contMDiff_log_detMetricComparison h₀ hI₀ h₁ hI₁⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Pointwise evaluation of `logDetMetricComparison`. -/
@[simp, grind =]
theorem logDetMetricComparison_apply
    (h₀ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₀ : ∀ x (u w : V x), h₀.inner x (Complex.I • u) (Complex.I • w) = h₀.inner x u w)
    (h₁ : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI₁ : ∀ x (u w : V x), h₁.inner x (Complex.I • u) (Complex.I • w) = h₁.inner x u w)
    (x : M) :
    logDetMetricComparison h₀ hI₀ h₁ hI₁ x = Real.log (detMetricComparison h₀ hI₀ h₁ hI₁ x) := by
  dsimp only [logDetMetricComparison]; rfl

end MetricComparison

/-! ### 2. Jacobi Logarithmic Derivative Formula and Gram Trace Identity -/

section JacobiFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

private theorem mdifferentiableAt_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ f y * g y) x :=
  ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ) (n := 1)).differentiable
    one_ne_zero (f x, g x)).mdifferentiableAt.comp x (hf.prodMk_space hg)

private theorem mvfderiv_mul_complex {f g : M → ℂ} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) g x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ f y * g y) x v =
      f x * mvfderiv 𝓘(ℝ, E) g x v + mvfderiv 𝓘(ℝ, E) f x v * g x := by
  have hfre : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.reCLM ∘ f) x :=
    Complex.reCLM.mdifferentiableAt.comp x hf
  have hfim : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (Complex.imCLM ∘ f) x :=
    Complex.imCLM.mdifferentiableAt.comp x hf
  let LI : ℂ →L[ℝ] ℂ := Complex.I • ContinuousLinearMap.id ℝ ℂ
  have hIg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (LI ∘ g) x := LI.mdifferentiableAt.comp x hg
  have hsplit : (fun y ↦ f y * g y) =
      ((Complex.reCLM ∘ f) • g) + ((Complex.imCLM ∘ f) • (LI ∘ g)) := funext fun y ↦ by
    change f y * g y = (f y).re • g y + (f y).im • (LI (g y))
    rw [smul_apply, id_apply, Complex.real_smul, Complex.real_smul, smul_eq_mul]
    conv_lhs => rw [← Complex.re_add_im (f y)]
    ring
  rw [hsplit, mvfderiv_add (hfre.smul hg) (hfim.smul hIg), add_apply, mvfderiv_smul hfre hg,
    mvfderiv_smul hfim hIg, add_apply, add_apply, smul_apply, smul_apply, smulRight_apply,
    smulRight_apply, LI.mvfderiv_comp_apply hg v, Complex.reCLM.mvfderiv_comp_apply hf v,
    Complex.imCLM.mvfderiv_comp_apply hf v]
  dsimp only [LI, Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]
  simp only [smul_apply, id_apply, Complex.real_smul, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im (f x), ← Complex.re_add_im (mvfderiv 𝓘(ℝ, E) f x v)]
  ring

private theorem mdiff_and_mvfderiv_finsetProd_ℂ {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → M → ℂ) {x : M} (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f i) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ ∏ i ∈ s, f i y) x ∧
      ∀ v, mvfderiv 𝓘(ℝ, E) (fun y ↦ ∏ i ∈ s, f i y) x v =
        ∑ k ∈ s, (∏ i ∈ s.erase k, f i x) * mvfderiv 𝓘(ℝ, E) (f k) x v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using mdifferentiableAt_const, fun v ↦ ?_⟩
    rw [show (fun y ↦ ∏ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ (1 : ℂ) from by simp,
      mvfderiv_const, zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hgd, hgm⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
      funext fun y ↦ Finset.prod_insert ha
    refine ⟨hfn ▸ mdifferentiableAt_mul_complex hfa hgd, fun v ↦ ?_⟩
    rw [hfn, mvfderiv_mul_complex hfa hgd v, hgm v, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (mvfderiv 𝓘(ℝ, E) (f a) x v) (∏ i ∈ s, f i x),
      add_comm]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
    have ha_er : a ∉ s.erase k := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er, mul_assoc]

private theorem mdiff_and_mvfderiv_finsetSum_ℂ {ι : Type*} (s : Finset ι) (f : ι → M → ℂ)
    {x : M} (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (f i) x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ ∑ i ∈ s, f i y) x ∧
      ∀ v, mvfderiv 𝓘(ℝ, E) (fun y ↦ ∑ i ∈ s, f i y) x v =
        ∑ i ∈ s, mvfderiv 𝓘(ℝ, E) (f i) x v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using mdifferentiableAt_const, fun v ↦ ?_⟩
    rw [show (fun y ↦ ∑ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ (0 : ℂ) from by simp,
      mvfderiv_const, zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hgd, hgm⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    refine ⟨hfn ▸ hfa.add hgd, fun v ↦ ?_⟩
    rw [hfn, mvfderiv_add hfa hgd, add_apply, Finset.sum_insert ha, hgm v]

private theorem adjugate_apply_eq_sum_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (j k : ι) :
    B.adjugate j k =
      ∑ σ : Equiv.Perm ι, if σ k = j then
        (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, B i (σ i) else 0 := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∏ i : ι, (B.updateRow k (Pi.single j (1 : ℂ)))ᵀ (σ i) i =
      (Pi.single j (1 : ℂ) : ι → ℂ) (σ k) * ∏ i ∈ Finset.univ.erase k, B i (σ i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Matrix.transpose_apply, Matrix.updateRow_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi ↦ by
      simp only [Matrix.updateRow_ne (Finset.mem_erase.mp hi).1])
  rw [hprod]; by_cases hσ : σ k = j <;> simp [hσ]

/-- **Jacobi's derivative formula for `Matrix.det`** on a complex manifold `M`:
`d(det A)_x(v) = tr_ℂ (adj(A(x)) * dA_x(v))`. -/
theorem mvfderiv_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℂ} {x : M}
    (hA : ∀ i j : ι, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ A y i j) x)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x v =
      Matrix.trace ((A x).adjugate *
        Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x v) := by
  have hσ (σ : Equiv.Perm ι) :
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ)
        (fun y ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A y i (σ i)) x ∧
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A y i (σ i)) x v =
        (Equiv.Perm.sign σ : ℂ) *
          ∑ k : ι, (∏ i ∈ Finset.univ.erase k, A x i (σ i)) *
            mvfderiv 𝓘(ℝ, E) (fun y ↦ A y k (σ k)) x v := by
    obtain ⟨hpd, hpm⟩ := mdiff_and_mvfderiv_finsetProd_ℂ Finset.univ
      (fun i y ↦ A y i (σ i)) (fun i _ ↦ hA i (σ i))
    refine ⟨mdifferentiableAt_mul_complex mdifferentiableAt_const hpd, ?_⟩
    rw [mvfderiv_mul_complex mdifferentiableAt_const hpd v, mvfderiv_const, zero_apply, zero_mul,
      add_zero, hpm v]
  have hfn : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A y i (σ i) := by
    funext y; rw [← Matrix.det_transpose (A y), Matrix.det_apply']; rfl
  have hsum := (mdiff_and_mvfderiv_finsetSum_ℂ Finset.univ
    (fun σ y ↦ (Equiv.Perm.sign σ : ℂ) * ∏ i : ι, A y i (σ i))
    (fun σ _ ↦ (hσ σ).1)).2 v
  rw [hfn, hsum]; simp_rw [fun σ ↦ (hσ σ).2]
  have h1 :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ k : ι, (∏ i ∈ Finset.univ.erase k, A x i (σ i)) *
          mvfderiv 𝓘(ℝ, E) (fun y ↦ A y k (σ k)) x v) =
      ∑ k : ι, ∑ j : ι,
        (∑ σ : Equiv.Perm ι, if σ k = j then
          (Equiv.Perm.sign σ : ℂ) * ∏ i ∈ Finset.univ.erase k, A x i (σ i) else 0) *
          mvfderiv 𝓘(ℝ, E) (fun y ↦ A y k j) x v := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_mul]; conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
  rw [h1, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [adjugate_apply_eq_sum_perm]

/-- Invertible Jacobi formula: whenever `det(A(x)) ≠ 0`,
`d(det A)_x(v) = det(A(x)) * tr_ℂ (A(x)⁻¹ * dA_x(v))`. -/
theorem mvfderiv_matrix_det_eq_mul_trace_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℂ} {x : M}
    (hA : ∀ i j : ι, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ A y i j) x)
    (hdet : (A x).det ≠ 0) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x v =
      (A x).det * Matrix.trace ((A x)⁻¹ *
        Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x v) := by
  have hadj : (A x).adjugate = (A x).det • (A x)⁻¹ := by
    have hmul := congrArg (· * (A x)⁻¹) (Matrix.adjugate_mul (A x))
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at hmul
  rw [mvfderiv_matrix_det hA v, hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
/-- Differential of `log (det A)` for a matrix-valued function with strictly positive real
determinant on an open set `U`:
1. `d(log det A)_x(v) = tr_ℂ (A(x)⁻¹ * dA_x(v))` (in `ℂ`);
2. `∂(log det A)_x(v) = tr_ℂ (A(x)⁻¹ * ∂A_x(v))`. -/
theorem mvfderiv_log_det_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℂ} {U : Set M} (hU : IsOpen U)
    (hA : ∀ i j : ι, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ A y i j) U)
    (hpos : ∀ y ∈ U, 0 < (A y).det) {x : M} (hx : x ∈ U) (v : TangentSpace 𝓘(ℝ, E) x) :
    (mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (A y).det.re) x v : ℂ) =
        Matrix.trace ((A x)⁻¹ * Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x v) ∧
      (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
          (mvfderiv 𝓘(ℝ, E) (fun y ↦ (Real.log (A y).det.re : ℂ)) x) v =
        Matrix.trace ((A x)⁻¹ * Matrix.of fun i j ↦
          (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
            (mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x) v) := by
  have hA_diff (i j : ι) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ A y i j) x :=
    ((hA i j).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdet_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ (A y).det) U :=
    contMDiffOn_matrix_det_comp hA
  have hdet_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y ↦ (A y).det) x :=
    (hdet_on.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hre_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ (A y).det.re) U :=
    Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hdet_on
  have hre_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ (A y).det.re) x :=
    (hre_on.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdet_pos := Complex.lt_def.mp (hpos x hx)
  have hre_pos : 0 < (A x).det.re := hdet_pos.1
  have hdet_eq : (A x).det = ((A x).det.re : ℂ) := Complex.ext rfl (by simp [hdet_pos.2.symm])
  have hlog_mvf (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (A y).det.re) x w =
        (A x).det.re⁻¹ * mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det.re) x w := by
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (A y).det.re) (φ := Real.log)
      (Real.differentiableAt_log hre_pos.ne') hre_diff w
    rw [(Real.hasDerivAt_log hre_pos.ne').hasFDerivAt.fderiv] at hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_comm] using hcomp
  have hre_mvf (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det.re) x w = (mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x w).re :=
    Complex.reCLM.mvfderiv_comp_apply hdet_diff w
  have him_zero_on : (fun y ↦ (A y).det.im) =ᶠ[𝓝 x] fun _ : M ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ (Complex.lt_def.mp (hpos y hy)).2.symm
  have him_mvf (w : TangentSpace 𝓘(ℝ, E) x) :
      (mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x w).im = 0 := by
    have him_eq : mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det.im) x w = 0 := by
      rw [him_zero_on.mvfderiv_eq, mvfderiv_const, zero_apply]
    have hcomp := Complex.imCLM.mvfderiv_comp_apply hdet_diff w
    change mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det.im) x w = _ at hcomp; rwa [hcomp] at him_eq
  have hm_real (w : TangentSpace 𝓘(ℝ, E) x) :
      (mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (A y).det.re) x w : ℂ) =
        Matrix.trace ((A x)⁻¹ * Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x w) := by
    rw [hlog_mvf w, hre_mvf w]
    have hdet_real : (mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x w) =
        ((mvfderiv 𝓘(ℝ, E) (fun y ↦ (A y).det) x w).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact him_mvf w)
    have hmul := mvfderiv_matrix_det_eq_mul_trace_inv hA_diff (hpos x hx).ne' w
    rw [hdet_real, hdet_eq] at hmul; push_cast
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hre_pos.ne'), one_mul]
  refine ⟨hm_real v, ?_⟩
  have hlog_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ Real.log (A y).det.re) U :=
    Real.contDiffOn_log.contMDiffOn.comp hre_on fun y hy ↦ (Complex.lt_def.mp (hpos y hy)).1.ne'
  have hlog_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y ↦ Real.log (A y).det.re) x :=
    (hlog_on.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hcoe_mvf (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ (Real.log (A y).det.re : ℂ)) x w =
        (mvfderiv 𝓘(ℝ, E) (fun y ↦ Real.log (A y).det.re) x w : ℂ) :=
    Complex.ofRealCLM.mvfderiv_comp_apply hlog_diff w
  rw [oneZeroPart_apply, hcoe_mvf v, hcoe_mvf (ofComplexManifold E M x v),
    hm_real v, hm_real (ofComplexManifold E M x v),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]
  let M1 := Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x v
  let M2 := Matrix.of fun i j ↦ mvfderiv 𝓘(ℝ, E) (fun y ↦ A y i j) x (ofComplexManifold E M x v)
  have htr : (2⁻¹ : ℂ) * (Matrix.trace ((A x)⁻¹ * M1) - Complex.I * Matrix.trace ((A x)⁻¹ * M2)) =
      Matrix.trace ((A x)⁻¹ * ((2⁻¹ : ℂ) • (M1 - Complex.I • M2))) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  rw [htr]; congr 2; ext i j
  simp only [M1, M2, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, oneZeroPart_apply,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]

omit [FiniteDimensional ℂ E] in
/-- **Gram-matrix logarithmic trace formula `∂ log det G = tr_ℂ θ`**: in any local holomorphic
frame `hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U` over an open set `U`, at every `x ∈ U` and
`v ∈ T_x M`, `(∂ log det G)_x(v) = ∑ i, θ^i_i(x)(v)`. -/
theorem oneZeroPart_mvfderiv_log_det_holomorphicFrameGramMatrix_eq_trace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U) {x : M} (hx : x ∈ U)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
        (mvfderiv 𝓘(ℝ, E)
          (fun y ↦ (Real.log (holomorphicFrameGramMatrix h hI frame y).det.re : ℂ)) x) v =
      ∑ i : ι, holomorphicFrameConnectionForm h hI hframe i i x v := by
  have hlog := (mvfderiv_log_det_matrix hu
    (fun i j ↦ contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe i j)
    (fun y hy ↦ (posDef_holomorphicFrameGramMatrix h hI hframe hy).det_pos) hx v).2
  have hdel : delHolomorphicFrameGramMatrix h hI frame x v = Matrix.of fun i j ↦
      (ofComplexManifold E M).oneZeroPart (V := Trivial M ℂ)
        (mvfderiv 𝓘(ℝ, E) (fun y ↦ holomorphicFrameGramMatrix h hI frame y i j) x) v := by
    ext i j; rw [delHolomorphicFrameGramMatrix_apply, Matrix.of_apply, oneZeroPart_apply]
  have htr := congrArg Matrix.trace
    (holomorphicFrameConnectionForm_matrix_eq_inv_mul h hI hu hframe hx v)
  rw [hdel] at htr; rw [hlog, ← htr]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]

end JacobiFormula

/-! ### 3. Cartan Curvature Trace Formula in a Local Holomorphic Frame -/

section CartanCurvatureTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

omit [FiniteDimensional ℂ E] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem contMDiffOn_of_tsupport_subset_open {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set M} [∀ y : M, Decidable (y ∈ U)] (hU : IsOpen U) {χ : M → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ) (hsupp : tsupport χ ⊆ U)
    {g : M → G} (hg : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ g U) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (fun y ↦ if y ∈ U then χ y • g y else 0) := by
  classical
  intro y₀; by_cases hy₀ : y₀ ∈ U
  · exact ((hχ.contMDiffOn.smul hg).congr fun y hy ↦ by
      simp only [hy, ite_true]; rfl).contMDiffAt (hU.mem_nhds hy₀)
  · refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds
      (fun hmem ↦ hy₀ (hsupp hmem))] with y hy
    by_cases hyU : y ∈ U
    · simp only [hyU, ite_true, image_eq_zero_of_notMem_tsupport hy, zero_smul]
    · simp only [hyU, ite_false]

/-- Given a smooth real cutoff `χ ∈ C^∞(M, ℝ)` with `tsupport χ ⊆ U` on a local holomorphic
frame domain `U`, the globally smooth real function `χ * log det G` on `M`. -/
def cutoffLogDetGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  ⟨fun y ↦ if y ∈ U then χ y * Real.log (holomorphicFrameGramMatrix h hI frame y).det.re else 0, by
    have hdet_on := Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_matrix_det_comp fun i j ↦
        contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe i j)
    have hlog_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        (fun y ↦ Real.log (holomorphicFrameGramMatrix h hI frame y).det.re) U :=
      Real.contDiffOn_log.contMDiffOn.comp hdet_on fun y hy ↦
        (Complex.lt_def.mp (posDef_holomorphicFrameGramMatrix h hI hframe hy).det_pos).1.ne'
    simpa only [smul_eq_mul] using contMDiffOn_of_tsupport_subset_open hu χ.contMDiff hsupp hlog_on⟩

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp, grind =]
theorem cutoffLogDetGram_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    {y : M} (hy : y ∈ U) :
    cutoffLogDetGram h hI hu hframe χ hsupp y =
      χ y * Real.log (holomorphicFrameGramMatrix h hI frame y).det.re := by
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  dsimp only [cutoffLogDetGram]; change (if y ∈ U then _ else 0) = _; simp only [hy, ite_true]

omit [T2Space M] in
private theorem contMDiff_smoothForm_eval_one (φ : SmoothForm 𝓘(ℝ, E) M ℂ 1)
    {Z : Π y : M, TangentSpace 𝓘(ℝ, E) y}
    (hZ : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun y ↦ φ.1 y ![Z y]) := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  intro z
  have hz := ((SmoothForm.degreeOneEquiv φ).contMDiff z).clm_bundle_apply
    (E₂ := Bundle.Trivial M ℂ) (hZ z)
  rw [contMDiffAt_section_iff] at hz
  have hz' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x ↦ (SmoothForm.degreeOneEquiv φ x) (Z x)) z := by
    simpa only [Trivial.eq_trivialization M ℂ, Trivial.trivialization_apply] using hz
  exact hz'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    (SmoothForm.degreeOneEquiv_apply_apply_vec φ y (Z y)).symm)

private noncomputable def complexFunSMul
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (α : SmoothForm 𝓘(ℝ, E) M ℂ 1) :
    SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  SmoothForm.funSMulₗ
      ⟨fun y ↦ Complex.reCLM (f y), Complex.reCLM.contDiff.contMDiff.comp f.contMDiff⟩ α +
    Complex.I • SmoothForm.funSMulₗ
      ⟨fun y ↦ Complex.imCLM (f y), Complex.imCLM.contDiff.contMDiff.comp f.contMDiff⟩ α

omit [FiniteDimensional ℂ E] [T2Space M] in
private theorem complexFunSMul_apply
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯) (α : SmoothForm 𝓘(ℝ, E) M ℂ 1)
    (y : M) (v : TangentSpace 𝓘(ℝ, E) y) :
    (complexFunSMul f α).1 y ![v] = f y * α.1 y ![v] := by
  have hre := SmoothForm.coe_funSMulₗ (⟨fun y ↦ Complex.reCLM (f y),
    Complex.reCLM.contDiff.contMDiff.comp f.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) α
  have him := SmoothForm.coe_funSMulₗ (⟨fun y ↦ Complex.imCLM (f y),
    Complex.imCLM.contDiff.contMDiff.comp f.contMDiff⟩ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) α
  rw [complexFunSMul, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hre, him]
  simp only [ContMDiffMap.coeFn_mk, Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm Complex.I _, ← add_mul, Complex.re_add_im]

omit [FiniteDimensional ℂ E] [T2Space M] in
private theorem smoothForm_finsetSum_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} {κ : Type*} (s : Finset κ) (φ : κ → SmoothForm 𝓘(ℝ, E) M G k)
    (y : M) (v : Fin k → TangentSpace 𝓘(ℝ, E) y) :
    (∑ i ∈ s, φ i).1 y v = ∑ i ∈ s, (φ i).1 y v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
      Pi.add_apply, ContinuousAlternatingMap.add_apply, ih]

private noncomputable def cutoffConnectionForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    (k j : ι) : SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  ⟨fun y ↦ if y ∈ U then
      let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, E) y) ℂ (0 : Fin 1)
        ((χ y : ℂ) • holomorphicFrameConnectionForm h hI hframe k j y)
    else 0, by
    let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let mkT (y : M) (w : TangentSpace 𝓘(ℝ, E) y [⋀^Fin 1]→L[ℝ] ℂ) :=
      TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℂ)
        (E := fun z ↦ TangentSpace 𝓘(ℝ, E) z [⋀^Fin 1]→L[ℝ] ℂ) y w
    refine TauCeti.mem_smoothBundleForms.mpr ((TauCeti.isSmoothBundleForm_def ∞ _).mpr fun y₀ ↦ ?_)
    by_cases hy₀ : y₀ ∈ U
    · obtain ⟨η, -, hη⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) y₀).mem_iff.mp
        (hu.mem_nhds hy₀)
      let W := interior {z : M | (η : M → ℝ) z = 1} ∩ U
      have hW_open : IsOpen W := isOpen_interior.inter hu
      have hy₀W : y₀ ∈ W := ⟨mem_interior_iff_mem_nhds.mpr η.eventuallyEq_one, hy₀⟩
      let Gext (a b : ι) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
        ⟨fun z ↦ if z ∈ U then (η z : ℂ) * holomorphicFrameGramMatrix h hI frame z a b else 0, by
          simpa only [Complex.real_smul] using contMDiffOn_of_tsupport_subset_open hu η.contMDiff hη
            (contMDiffOn_holomorphicFrameGramMatrix_entry h hI hframe a b)⟩
      let invExt (a : ι) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℂ), ℂ⟯ :=
        ⟨fun z ↦ if z ∈ U then
            (χ z : ℂ) * (holomorphicFrameGramMatrix h hI frame z)⁻¹ k a else 0, by
          simpa only [Complex.real_smul] using contMDiffOn_of_tsupport_subset_open hu χ.contMDiff
            hsupp (contMDiffOn_inv_holomorphicFrameGramMatrix_entry h hI hframe k a)⟩
      let formLoc : SmoothForm 𝓘(ℝ, E) M ℂ 1 := ∑ a : ι, complexFunSMul (invExt a)
        ((ofComplexManifold E M).del (SmoothForm.ofFunction (F := ℂ) (Gext a j)))
      have hEq : (fun y ↦ mkT y (if y ∈ U then ContinuousAlternatingMap.ofSubsingleton ℝ
            (TangentSpace 𝓘(ℝ, E) y) ℂ (0 : Fin 1)
              ((χ y : ℂ) • holomorphicFrameConnectionForm h hI hframe k j y) else 0)) =ᶠ[𝓝 y₀]
          fun y ↦ mkT y (formLoc.1 y) := by
        filter_upwards [hW_open.mem_nhds hy₀W] with y hy
        refine congrArg (mkT y) ?_; ext v
        rw [show v = ![v 0] from by ext i; fin_cases i; rfl]; have hyU : y ∈ U := hy.2
        have hα_pt : (if y ∈ U then ContinuousAlternatingMap.ofSubsingleton ℝ
            (TangentSpace 𝓘(ℝ, E) y) ℂ (0 : Fin 1)
              ((χ y : ℂ) • holomorphicFrameConnectionForm h hI hframe k j y) else 0) ![v 0] =
            (χ y : ℂ) * holomorphicFrameConnectionForm h hI hframe k j y (v 0) := by
          simp only [hyU, ite_true, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
            smul_apply, smul_eq_mul]; rfl
        have hG_ev (a : ι) : (fun z ↦ (SmoothForm.ofFunction (F := ℂ) (Gext a j)).1 z 0) =ᶠ[𝓝 y]
            fun z ↦ holomorphicFrameGramMatrix h hI frame z a j := by
          filter_upwards [hW_open.mem_nhds hy] with z hz
          rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
          simp only [Gext, ContMDiffMap.coeFn_mk, hz.2, ite_true,
            show (η : M → ℝ) z = 1 from interior_subset hz.1, Complex.ofReal_one, one_mul]
        have hdel_pt (a : ι) :
            ((ofComplexManifold E M).del
              (SmoothForm.ofFunction (F := ℂ) (Gext a j))).1 y ![v 0] =
              delHolomorphicFrameGramMatrix h hI frame y (v 0) a j := by
          rw [SmoothAlmostComplexStructure.del_apply_apply, (hG_ev a).mvfderiv_eq,
            delHolomorphicFrameGramMatrix_apply]
          simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]
        have hsum_pt : formLoc.1 y ![v 0] = ∑ a : ι, invExt a y * ((ofComplexManifold E M).del
            (SmoothForm.ofFunction (F := ℂ) (Gext a j))).1 y ![v 0] := by
          dsimp only [formLoc]; rw [smoothForm_finsetSum_apply]
          exact Finset.sum_congr rfl fun a _ ↦ complexFunSMul_apply (invExt a) _ y (v 0)
        rw [hα_pt, hsum_pt]
        have hmat := congrFun (congrFun
          (holomorphicFrameConnectionForm_matrix_eq_inv_mul h hI hu hframe hyU (v 0)) k) j
        rw [Matrix.of_apply, Matrix.mul_apply] at hmat; rw [hmat, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hdel_pt a]; simp [invExt, hyU, mul_assoc]
      exact ((TauCeti.isSmoothBundleForm_def ∞ _).mp
        (TauCeti.mem_smoothBundleForms.mp formLoc.2) y₀).congr_of_eventuallyEq hEq
    · have hEq : (fun y ↦ mkT y (if y ∈ U then ContinuousAlternatingMap.ofSubsingleton ℝ
            (TangentSpace 𝓘(ℝ, E) y) ℂ (0 : Fin 1)
              ((χ y : ℂ) • holomorphicFrameConnectionForm h hI hframe k j y) else 0)) =ᶠ[𝓝 y₀]
          fun y ↦ mkT y ((0 : SmoothForm 𝓘(ℝ, E) M ℂ 1).1 y) := by
        filter_upwards [(isClosed_tsupport (χ : M → ℝ)).isOpen_compl.mem_nhds
          (fun hmem ↦ hy₀ (hsupp hmem))] with y hy
        refine congrArg (mkT y) ?_; ext v
        have hχ0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyU : y ∈ U <;> simp [hyU, hχ0]
      exact ((TauCeti.isSmoothBundleForm_def ∞ _).mp (TauCeti.mem_smoothBundleForms.mp
        (0 : SmoothForm 𝓘(ℝ, E) M ℂ 1).2) y₀).congr_of_eventuallyEq hEq⟩

private theorem cutoffConnectionForm_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    (k j : ι) {y : M} (hy : y ∈ U) (v : TangentSpace 𝓘(ℝ, E) y) :
    (cutoffConnectionForm h hI hu hframe χ hsupp k j).1 y ![v] =
      (χ y : ℂ) * holomorphicFrameConnectionForm h hI hframe k j y v := by
  let _ : DecidablePred (· ∈ U) := Classical.decPred _
  dsimp only [cutoffConnectionForm]
  simp only [hy, ite_true, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    smul_apply, smul_eq_mul]; rfl

private theorem mextDerivₗ_one_congr_of_eventuallyEq
    {η₁ η₂ : SmoothForm 𝓘(ℝ, E) M ℂ 1} {x₀ : M}
    (hEq : ∀ᶠ y in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) y, η₁.1 y ![v] = η₂.1 y ![v]) :
    (mextDerivₗ 𝓘(ℝ, E) 1 η₁).1 x₀ = (mextDerivₗ 𝓘(ℝ, E) 1 η₂).1 x₀ := by
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  ext v; rw [show v = ![v 0, v 1] from by ext i; fin_cases i <;> rfl]
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 0)
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ (v 1)
  have hY_ev : (fun y ↦ η₁.1 y ![Y y]) =ᶠ[𝓝 x₀] fun y ↦ η₂.1 y ![Y y] := by
    filter_upwards [hEq] with y hy; exact hy (Y y)
  have hX_ev : (fun y ↦ η₁.1 y ![X y]) =ᶠ[𝓝 x₀] fun y ↦ η₂.1 y ![X y] := by
    filter_upwards [hEq] with y hy; exact hy (X y)
  rw [← hXx, ← hYx, mextDerivₗ_apply, mextDerivₗ_apply,
    SmoothForm.mextDeriv_apply_one (φ := η₁)
      (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀),
    SmoothForm.mextDeriv_apply_one (φ := η₂)
      (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀),
    hY_ev.mvfderiv_eq, hX_ev.mvfderiv_eq, hEq.self_of_nhds (mlieBracket 𝓘(ℝ, E) X Y x₀)]

/-- Given a smooth real cutoff `χ` with `tsupport χ ⊆ U` on a local holomorphic frame domain `U`,
the global smooth `1`-form `∑ k, χ • θ^k_k` representing the cutoff connection trace. -/
def cutoffTraceConnectionForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U) :
    SmoothForm 𝓘(ℝ, E) M ℂ 1 :=
  ∑ k : ι, cutoffConnectionForm h hI hu hframe χ hsupp k k

@[simp, grind =]
theorem cutoffTraceConnectionForm_apply_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    {y : M} (hy : y ∈ U) (v : TangentSpace 𝓘(ℝ, E) y) :
    (cutoffTraceConnectionForm h hI hu hframe χ hsupp).1 y ![v] =
      (χ y : ℂ) * ∑ k : ι, holomorphicFrameConnectionForm h hI hframe k k y v := by
  dsimp only [cutoffTraceConnectionForm]; rw [smoothForm_finsetSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    cutoffConnectionForm_apply_of_mem h hI hu hframe χ hsupp k k hy v

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [∀ (x : M), IsTopologicalAddGroup (V x)]
  [∀ (x : M), ContinuousSMul ℝ (V x)] [∀ (x : M), ContinuousSMul ℂ (V x)] in
private theorem contMDiff_smul_section_complex {c : M → ℂ} {s : Π y : M, V y}
    (hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ c)
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% s)) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ c y • s y)) := by
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  intro _ x₀; let e := trivializationAt F V x₀
  have hs_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, s y⟩).2) e.baseSet :=
    (e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mp hs.contMDiffOn
  have hre := (Complex.reCLM.contDiff.contMDiff.comp_contMDiffOn hc.contMDiffOn).smul hs_on
  have him := (Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hc.contMDiffOn).smul
    ((Complex.I • ContinuousLinearMap.id ℝ F).contDiff.contMDiff.comp_contMDiffOn hs_on)
  have htriv : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, c y • s y⟩).2) e.baseSet :=
    (hre.add him).congr fun y hy ↦ by
      rw [(e.linear ℂ hy).map_smul (c y) (s y), complex_smul_decomp]; rfl
  exact ((e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mpr htriv).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [∀ (x : M), IsTopologicalAddGroup (V x)]
  [∀ (x : M), ContinuousSMul ℝ (V x)] [∀ (x : M), ContinuousSMul ℂ (V x)] in
private theorem contMDiff_finsetSum_section {κ : Type*} (S : Finset κ) (f : κ → Π y : M, V y)
    (hf : ∀ k ∈ S, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (f k))) :
    let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (fun y ↦ ∑ k ∈ S, f k y)) := by
  classical
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  intro _
  induction S using Finset.induction_on with
  | empty =>
    intro x₀; let e := trivializationAt F V x₀
    have h0 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ (fun y ↦ (e ⟨y, (0 : V y)⟩).2) e.baseSet :=
      (contMDiffOn_const (I' := 𝓘(ℝ, F)) (c := (0 : F))).congr fun y hy ↦ (e.linear ℂ hy).map_zero
    exact (((e.contMDiffOn_section_baseSet_iff (IB := 𝓘(ℝ, E))).mpr h0).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V x₀))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp)
  | @insert a S ha ih =>
    have hfn : (T% (fun y ↦ ∑ k ∈ insert a S, f k y)) =
        T% (fun y ↦ f a y + ∑ k ∈ S, f k y) := funext fun y ↦ by simp [Finset.sum_insert ha]
    rw [hfn]; exact (hf a (Finset.mem_insert_self a S)).add_section
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [∀ (x : M), IsScalarTower ℝ ℂ (V x)] [∀ (x : M), ContinuousSMul ℂ (V x)] in
private theorem cov_finsetSum_apply (cov : CovariantDerivative 𝓘(ℝ, E) F V)
    {κ : Type*} (S : Finset κ) (f : κ → Π y : M, V y) {x₀ : M}
    (hf : ∀ k ∈ S, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (f k)))
    (v : TangentSpace 𝓘(ℝ, E) x₀) :
    cov (fun y ↦ ∑ k ∈ S, f k y) x₀ v = ∑ k ∈ S, cov (f k) x₀ v := by
  classical
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (T% (fun y : M ↦ (0 : V y))) x₀ :=
      ((contMDiff_finsetSum_section (∅ : Finset κ) f (fun _ h ↦ by simp at h)) x₀).mdifferentiableAt
        (by simp)
    have hadd := cov.isCovariantDerivativeOnUniv.add h0 h0 (mem_univ x₀)
    rw [show ((fun y : M ↦ (0 : V y)) + fun _ ↦ 0) = fun _ ↦ 0 from funext fun _ ↦ add_zero 0]
      at hadd
    have hv := congrArg (fun L ↦ L v) hadd; rw [add_apply] at hv
    exact (by simpa [sub_self, add_sub_cancel_right] using
      congrArg (· - cov (fun _ ↦ (0 : V _)) x₀ v) hv :
      (0 : V x₀) = cov (fun _ ↦ (0 : V _)) x₀ v).symm
  | @insert a S ha ih =>
    have hfn : (fun y ↦ ∑ k ∈ insert a S, f k y) = f a + fun y ↦ ∑ k ∈ S, f k y :=
      funext fun y ↦ Finset.sum_insert ha
    have ha_d := ((hf a (Finset.mem_insert_self a S)) x₀).mdifferentiableAt (by simp)
    have hS_d := ((contMDiff_finsetSum_section S f fun k hk ↦
      hf k (Finset.mem_insert_of_mem hk)) x₀).mdifferentiableAt (by simp)
    rw [hfn, cov.isCovariantDerivativeOnUniv.add ha_d hS_d (mem_univ x₀),
      add_apply, Finset.sum_insert ha, ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

/-- **Cartan curvature trace formula** (`tr_ℂ Θ = d (tr_ℂ θ)`): for any smooth `1`-form
`η : SmoothForm 𝓘(ℝ, E) M ℂ 1` agreeing with `∑ i, θ^i_i` on an open neighborhood `W ⊆ U` of `x₀`
over a local holomorphic frame `hframe`, `tr_ℂ Θ(V, h)_{x₀}(u, v) = (dη)_{x₀}(u, v)`. -/
theorem trace_chernCurvatureOp_eq_mextDeriv_of_eqOn {ι : Type*} [Fintype ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    {x₀ : M} (hx₀ : x₀ ∈ U) {W : Set M} (hW : IsOpen W) (hx₀W : x₀ ∈ W) (_ : W ⊆ U)
    {η : SmoothForm 𝓘(ℝ, E) M ℂ 1}
    (hη : ∀ y ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) y,
      η.1 y ![v] = ∑ i : ι, holomorphicFrameConnectionForm h hI hframe i i y v)
    (u v : TangentSpace 𝓘(ℝ, E) x₀) :
    LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ u v) =
      (mextDerivₗ 𝓘(ℝ, E) 1 η).1 x₀ ![u, v] := by
  classical
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  let _ : IsManifold 𝓘(ℝ, E) ∞ M := IsManifold.restrictScalars ℝ ‹_›
  let _ : ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E) := contMDiffVectorBundle_restrictScalars_real E F V
  obtain ⟨χb, -, hχsupp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.mp
    (hu.mem_nhds hx₀)
  let χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨χb, χb.contMDiff⟩
  let W₀ := interior {y : M | (χb : M → ℝ) y = 1} ∩ U
  have hW₀ : IsOpen W₀ := isOpen_interior.inter hu
  have hx₀W₀ : x₀ ∈ W₀ := ⟨mem_interior_iff_mem_nhds.mpr χb.eventuallyEq_one, hx₀⟩
  have hη_eq : (mextDerivₗ 𝓘(ℝ, E) 1 η).1 x₀ =
      (mextDerivₗ 𝓘(ℝ, E) 1 (cutoffTraceConnectionForm h hI hu hframe χ hχsupp)).1 x₀ := by
    refine mextDerivₗ_one_congr_of_eventuallyEq ?_
    filter_upwards [(hW.inter hW₀).mem_nhds ⟨hx₀W, hx₀W₀⟩] with y ⟨hyW, hyW₀⟩ w
    rw [hη y hyW w, cutoffTraceConnectionForm_apply_of_mem h hI hu hframe χ hχsupp hyW₀.2 w,
      show χ y = 1 from interior_subset hyW₀.1, Complex.ofReal_one, one_mul]
  rw [hη_eq]
  let eTilde (j : ι) : Π y : M, V y := fun y ↦ (χb : M → ℝ) y • frame j y
  have hfr_real (j : ι) : ContMDiffOn 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (frame j)) U := by
    simpa only [ModelWithCorners.restrictScalars_prod, modelWithCornersSelf_restrictScalars] using
      (hframe.contMDiffOn j).restrictScalars ℝ
  have heTilde (j : ι) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (eTilde j)) :=
    χb.contMDiff.contMDiffOn.smul_section_of_tsupport hu hχsupp (hfr_real j)
  have hcut_eq {y : M} (hy : y ∈ W₀) (j : ι) : eTilde j y = frame j y := by
    change (χb : M → ℝ) y • frame j y = frame j y
    rw [show (χb : M → ℝ) y = 1 from interior_subset hy.1, one_smul]
  have he_ev (j : ι) : ∀ᶠ y in 𝓝 x₀, eTilde j y = frame j y :=
    Filter.eventually_of_mem (hW₀.mem_nhds hx₀W₀) fun y hy ↦ hcut_eq hy j
  let θTilde (k j : ι) := cutoffConnectionForm h hI hu hframe χ hχsupp k j
  obtain ⟨X, hX, hXx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ u
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ v
  let cov := chernConnection E F V h hI
  let _ : ContMDiffCovariantDerivative cov ∞ :=
    inferInstanceAs (ContMDiffCovariantDerivative (chernConnection E F V h hI) ∞)
  have hcov_loc (j : ι) {Z : Π y : M, TangentSpace 𝓘(ℝ, E) y} :
      ∀ᶠ y in 𝓝 x₀, cov (eTilde j) y (Z y) = ∑ k : ι, (θTilde k j).1 y ![Z y] • eTilde k y := by
    filter_upwards [hW₀.mem_nhds hx₀W₀] with y hy
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((heTilde j y).mdifferentiableAt (by simp))
      (((hfr_real j).contMDiffAt (hu.mem_nhds hy.2)).mdifferentiableAt (by simp))
      Filter.univ_mem (Filter.eventually_of_mem (hW₀.mem_nhds hy) fun z hz ↦ hcut_eq hz j),
      chernConnection_frame_eq_sum h hI hframe hy.2 j (Z y)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [cutoffConnectionForm_apply_of_mem h hI hu hframe χ hχsupp k j hy.2 (Z y),
      show χ y = 1 from interior_subset hy.1, Complex.ofReal_one, one_mul, hcut_eq hy k]
  have hcov_deriv (j : ι) {A B : Π y : M, TangentSpace 𝓘(ℝ, E) y}
      (hA : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% A))
      (hB : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% B)) :
      cov (fun y ↦ cov (eTilde j) y (B y)) x₀ (A x₀) =
        ∑ k : ι, ((θTilde k j).1 x₀ ![B x₀] •
          (∑ l : ι, (θTilde l k).1 x₀ ![A x₀] • frame l x₀) +
          mvfderiv 𝓘(ℝ, E) (fun y ↦ (θTilde k j).1 y ![B y]) x₀ (A x₀) • frame k x₀) := by
    let S (k : ι) : Π y : M, V y := fun y ↦ (θTilde k j).1 y ![B y] • eTilde k y
    have hS (k : ι) : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ (T% (S k)) :=
      contMDiff_smul_section_complex (contMDiff_smoothForm_eval_one (θTilde k j) hB) (heTilde k)
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((cov.contMDiff_apply hB (heTilde j) x₀).mdifferentiableAt (by simp))
      (((contMDiff_finsetSum_section Finset.univ S fun k _ ↦ hS k) x₀).mdifferentiableAt (by simp))
      Filter.univ_mem (hcov_loc j),
      cov_finsetSum_apply cov Finset.univ S (fun k _ ↦ hS k) (A x₀)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [S]
    rw [show (fun y ↦ (θTilde k j).1 y ![B y] • eTilde k y) =
        (fun y ↦ (θTilde k j).1 y ![B y]) • eTilde k from rfl,
      leibniz_complex_chernConnection E F V h hI
        (((contMDiff_smoothForm_eval_one (θTilde k j) hB) x₀).mdifferentiableAt (by simp))
        ((heTilde k x₀).mdifferentiableAt (by simp)) (A x₀),
      (by simpa only [fun l ↦ (he_ev l).self_of_nhds] using (hcov_loc k).self_of_nhds :
        cov (eTilde k) x₀ (A x₀) = ∑ l : ι, (θTilde l k).1 x₀ ![A x₀] • frame l x₀),
      (he_ev k).self_of_nhds]
  have hcoeff (a b : ι) : hframe.coeff a x₀ (frame b x₀) = if a = b then 1 else 0 := by
    let t : Π y : M, V y := fun y ↦ if hyx₀ : y = x₀ then hyx₀ ▸ frame b x₀ else 0
    have h1 := (hframe.coeff_apply_of_mem hx₀ t a).symm
    rw [show t x₀ = frame b x₀ from by simp [t], ← hframe.toBasisAt_coe hx₀, Basis.repr_self,
      Finsupp.single_apply] at h1
    rw [← hframe.toBasisAt_coe hx₀, ← h1]; simp only [eq_comm]
  have hcurv_entry (i j : ι) :
      hframe.coeff i x₀ (chernCurvatureOp E F V h hI x₀ (X x₀) (Y x₀) (frame j x₀)) =
        (mextDerivₗ 𝓘(ℝ, E) 1 (θTilde i j)).1 x₀ ![X x₀, Y x₀] +
          ∑ k : ι, ((θTilde i k).1 x₀ ![X x₀] * (θTilde k j).1 x₀ ![Y x₀] -
            (θTilde i k).1 x₀ ![Y x₀] * (θTilde k j).1 x₀ ![X x₀]) := by
    rw [(he_ev j).self_of_nhds.symm,
      chernCurvatureOp_curvatureOperator E F V h hI hX hY (heTilde j) x₀,
      curvatureOperator_apply cov X Y (eTilde j) x₀, hcov_deriv j hX hY, hcov_deriv j hY hX,
      (by simpa only [fun k ↦ (he_ev k).self_of_nhds] using (hcov_loc j).self_of_nhds :
        cov (eTilde j) x₀ (mlieBracket 𝓘(ℝ, E) X Y x₀) =
          ∑ k : ι, (θTilde k j).1 x₀ ![mlieBracket 𝓘(ℝ, E) X Y x₀] • frame k x₀)]
    simp only [map_sub, map_add, map_sum, LinearMap.map_smul, smul_eq_mul, hcoeff, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mextDerivₗ_apply,
      SmoothForm.mextDeriv_apply_one (φ := θTilde i j)
        (hX.mdifferentiable (by simp) x₀) (hY.mdifferentiable (by simp) x₀),
      Finset.sum_add_distrib]
    have hsw (A B : ι → ℂ) : (∑ k : ι, A k * B k) = ∑ k : ι, B k * A k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hsw (fun k ↦ (θTilde k j).1 x₀ ![Y x₀]), hsw (fun k ↦ (θTilde k j).1 x₀ ![X x₀])]
    simp_rw [Finset.sum_sub_distrib]; ring
  have htr : LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ u v) =
      ∑ i : ι, hframe.coeff i x₀ (chernCurvatureOp E F V h hI x₀ u v (frame i x₀)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (hframe.toBasisAt hx₀)]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, hframe.toBasisAt_coe hx₀]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let t : Π y : M, V y :=
      fun y ↦ if hyx₀ : y = x₀ then hyx₀ ▸ chernCurvatureOp E F V h hI x₀ u v (frame i x₀) else 0
    simpa [t] using (hframe.coeff_apply_of_mem hx₀ t i).symm
  rw [htr, ← hXx, ← hYx]; simp_rw [hcurv_entry, Finset.sum_add_distrib]
  have hcomm_zero :
      ∑ i : ι, ∑ k : ι, ((θTilde i k).1 x₀ ![X x₀] * (θTilde k i).1 x₀ ![Y x₀] -
        (θTilde i k).1 x₀ ![Y x₀] * (θTilde k i).1 x₀ ![X x₀]) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [show ∑ i : ι, ∑ k : ι, (θTilde i k).1 x₀ ![Y x₀] * (θTilde k i).1 x₀ ![X x₀] =
        ∑ i : ι, ∑ k : ι, (θTilde i k).1 x₀ ![X x₀] * (θTilde k i).1 x₀ ![Y x₀] from by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, sub_self]
  rw [hcomm_zero, add_zero, ← smoothForm_finsetSum_apply, ← map_sum]; rfl

/-- **Cartan curvature trace formula** with explicit cutoff trace `1`-form
`cutoffTraceConnectionForm`. -/
theorem trace_chernCurvatureOp_eq_mextDeriv_cutoffTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    {x₀ : M} {W : Set M} (hW : IsOpen W) (hx₀W : x₀ ∈ W) (hWU : W ⊆ U)
    (hχW : ∀ y ∈ W, χ y = 1) (u v : TangentSpace 𝓘(ℝ, E) x₀) :
    LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ u v) =
      (mextDerivₗ 𝓘(ℝ, E) 1 (cutoffTraceConnectionForm h hI hu hframe χ hsupp)).1 x₀ ![u, v] :=
  trace_chernCurvatureOp_eq_mextDeriv_of_eqOn h hI hu hframe (hWU hx₀W) hW hx₀W hWU
    (fun y hy w ↦ by
      rw [cutoffTraceConnectionForm_apply_of_mem h hI hu hframe χ hsupp (hWU hy) w, hχW y hy,
        Complex.ofReal_one, one_mul])
    u v

/-- **Cartan `∂̄ ∂ log det G` curvature trace formula**: in a local holomorphic frame `hframe` over
`U`, for any smooth real cutoff `χ` with `tsupport χ ⊆ U` equal to `1` on an open neighborhood
`W ⊆ U` of `x₀`, `tr_ℂ Θ(V, h)_{x₀}(u, v) = (∂̄ ∂ (χ log det G))_{x₀}(u, v)`. -/
theorem trace_chernCurvatureOp_eq_delBar_del_cutoffLogDetGram
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V)
    (hI : ∀ x (u w : V x), h.inner x (Complex.I • u) (Complex.I • w) = h.inner x u w)
    {frame : ι → Π x : M, V x} {U : Set M} (hu : IsOpen U)
    (hframe : IsLocalFrameOn 𝓘(ℂ, E) F ∞ frame U)
    (χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hsupp : tsupport (χ : M → ℝ) ⊆ U)
    {x₀ : M} {W : Set M} (hW : IsOpen W) (hx₀W : x₀ ∈ W) (hWU : W ⊆ U)
    (hχW : ∀ y ∈ W, χ y = 1) (u v : TangentSpace 𝓘(ℝ, E) x₀) :
    LinearMap.trace ℂ (V x₀) (chernCurvatureOp E F V h hI x₀ u v) =
      ((ofComplexManifold E M).delBar ((ofComplexManifold E M).del
        (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction (F := ℝ)
          (cutoffLogDetGram h hI hu hframe χ hsupp))))).1 x₀ ![u, v] := by
  let φ := SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (F := ℝ) (cutoffLogDetGram h hI hu hframe χ hsupp))
  let η : SmoothForm 𝓘(ℝ, E) M ℂ 1 := (ofComplexManifold E M).del φ
  have hη : ∀ y ∈ W, ∀ w : TangentSpace 𝓘(ℝ, E) y,
      η.1 y ![w] = ∑ i : ι, holomorphicFrameConnectionForm h hI hframe i i y w := by
    intro y hy w
    have hfn_ev : (fun z ↦ φ.1 z 0) =ᶠ[𝓝 y]
        fun z ↦ (Real.log (holomorphicFrameGramMatrix h hI frame z).det.re : ℂ) := by
      filter_upwards [hW.mem_nhds hy] with z hz
      simp only [φ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction,
        RoughForm.ofFunction_apply, Complex.ofRealCLM_apply,
        cutoffLogDetGram_apply_of_mem h hI hu hframe χ hsupp (hWU hz), hχW z hz, one_mul]
    dsimp only [η]
    rw [SmoothAlmostComplexStructure.del_apply_apply, hfn_ev.mvfderiv_eq,
      ← oneZeroPart_mvfderiv_log_det_holomorphicFrameGramMatrix_eq_trace h hI hu hframe (hWU hy) w,
      SmoothAlmostComplexStructure.oneZeroPart_apply]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_eq_mul]
  rw [trace_chernCurvatureOp_eq_mextDeriv_of_eqOn h hI hu hframe (hWU hx₀W) hW hx₀W hWU hη u v,
    SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold η,
    show (ofComplexManifold E M).del η = 0 from
      SmoothAlmostComplexStructure.del_del_ofComplexManifold φ, zero_add]

end CartanCurvatureTrace

end PaperLib.HermitianManifold

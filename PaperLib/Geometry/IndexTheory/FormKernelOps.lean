/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.TransportFamily
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Operations
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Alternating-Form Kernel Algebra, Volume Bridge, and Rough Hodge Laplacian

Provides the core analytic and geometric infrastructure for middle-degree differential-form
heat kernels on closed oriented smooth Riemannian `4k`-manifolds:

1. **Fiberwise kernel algebra** on linear maps of alternating `p`-forms via the isometry
   `alternatingFormEquiv V p`: adjoint, Hilbert–Schmidt inner product `formKernelHSInner` and
   norm `formKernelHSNorm`, trace `formKernelTrace`, pointwise norm `formNorm`, exterior
   conjugation `extEndToFormKernel`, and Hodge star `formHodgeStarCLMFormKernelOps`.
2. **Volume-form integration bridge**: on a compact oriented Riemannian manifold of positive
   dimension, `integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) = ∫ x, f x ∂vol`.
3. **Normal-coordinate Bochner change of variables**: integration over a normal ball in
   `NormalFramePatch` converts directly to Lebesgue integration on `Metric.ball 0 P.radius`
   weighted by `P.jacobianCoord`.
4. **`C²` rough Hodge Laplacian**: `roughCodifferential` and `roughHodgeLaplacian` on
   `RoughForm`, agreeing with `SmoothForm.hodgeLaplacian`, commuting with the Hodge star, and
   satisfying exact `L²` symmetry and nonnegativity for `IsSmoothForm I 2`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

open PaperLib (NormalFramePatch)

/-! ### 1. Fiberwise kernel algebra on alternating forms -/

section FiberKernelAlgebra

variable {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]

/-- Bundle fiber of linear maps between alternating `p`-forms on tangent spaces at `y` and `x`. -/
abbrev FormKernelFiber {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    (p : ℕ) (x y : M) : Type _ :=
  (TangentSpace I y [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)

variable (V) in
/-- Continuous linear equivalence between alternating `p`-forms on `V` and `⋀[ℝ]^p V`. -/
def formToExtPow (p : ℕ) : (V [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] ⋀[ℝ]^p V :=
  (alternatingFormEquiv V p).symm.toContinuousLinearEquiv

variable (V) in
/-- Pointwise Euclidean norm `√⟨α, α⟩` on alternating `p`-forms. -/
def formNorm (p : ℕ) (α : V [⋀^Fin p]→L[ℝ] ℝ) : ℝ :=
  Real.sqrt (alternatingFormInner V p α α)

/-- Conjugation of a linear map of alternating `p`-forms to `⋀^p V →L ⋀^p W`. -/
def formKernelToExtPow {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    ⋀[ℝ]^p V →L[ℝ] ⋀[ℝ]^p W :=
  (formToExtPow W p).toContinuousLinearMap.comp
    (A.comp (formToExtPow V p).symm.toContinuousLinearMap)

/-- Metric adjoint of a linear map between alternating `p`-forms. -/
def formKernelAdjoint {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ) :=
  (formToExtPow V p).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.adjoint (formKernelToExtPow A)).comp
      (formToExtPow W p).toContinuousLinearMap)

/-- Basis-free Hilbert–Schmidt inner product `tr(A* B)` on maps of alternating `p`-forms. -/
def formKernelHSInner {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) : ℝ :=
  LinearMap.trace ℝ (⋀[ℝ]^p V)
    (((ContinuousLinearMap.adjoint (formKernelToExtPow A)).comp
      (formKernelToExtPow B)).toLinearMap)

/-- Basis-free Hilbert–Schmidt norm `√tr(A* A)` on linear maps of alternating `p`-forms. -/
def formKernelHSNorm {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) : ℝ :=
  Real.sqrt (formKernelHSInner A A)

/-- Trace of an endomorphism of alternating `p`-forms. -/
def formKernelTrace {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) : ℝ :=
  LinearMap.trace ℝ (V [⋀^Fin p]→L[ℝ] ℝ) A.toLinearMap

theorem formNorm_eq_norm_formToExtPow (p : ℕ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    formNorm V p α = ‖formToExtPow V p α‖ := by
  rw [formNorm, alternatingFormInner_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]; rfl

@[simp] theorem formNorm_nonneg (p : ℕ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    0 ≤ formNorm V p α := Real.sqrt_nonneg _

@[simp] theorem formNorm_zero (p : ℕ) : formNorm V p 0 = 0 := by
  simp [formNorm_eq_norm_formToExtPow]

@[simp] theorem formNorm_smul (p : ℕ) (c : ℝ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    formNorm V p (c • α) = |c| * formNorm V p α := by
  simp [formNorm_eq_norm_formToExtPow, norm_smul]

theorem formNorm_sq (p : ℕ) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    (formNorm V p α) ^ 2 = alternatingFormInner V p α α :=
  Real.sq_sqrt (alternatingFormInner_self_nonneg α)

theorem formNorm_add_le (p : ℕ) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    formNorm V p (α + β) ≤ formNorm V p α + formNorm V p β := by
  simp only [formNorm_eq_norm_formToExtPow, map_add]; exact norm_add_le _ _

theorem abs_alternatingFormInner_le (p : ℕ) (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    |alternatingFormInner V p α β| ≤ formNorm V p α * formNorm V p β := by
  rw [alternatingFormInner_apply, formNorm_eq_norm_formToExtPow, formNorm_eq_norm_formToExtPow]
  exact abs_real_inner_le_norm _ _

@[simp] theorem formKernelToExtPow_zero (p : ℕ) :
    formKernelToExtPow
      (0 : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) = 0 := by
  ext x; simp [formKernelToExtPow]

@[simp] theorem formKernelToExtPow_add {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtPow (A + B) = formKernelToExtPow A + formKernelToExtPow B := by
  ext x; simp [formKernelToExtPow]

@[simp] theorem formKernelToExtPow_smul {p : ℕ} (c : ℝ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtPow (c • A) = c • formKernelToExtPow A := by
  ext x; simp [formKernelToExtPow]

@[simp] theorem formKernelToExtPow_id (p : ℕ) :
    formKernelToExtPow (ContinuousLinearMap.id ℝ (V [⋀^Fin p]→L[ℝ] ℝ)) =
      ContinuousLinearMap.id ℝ (⋀[ℝ]^p V) := by
  ext x; simp [formKernelToExtPow]

@[simp] theorem formKernelToExtPow_comp {p : ℕ}
    (A : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (U [⋀^Fin p]→L[ℝ] ℝ))
    (B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtPow (A.comp B) = (formKernelToExtPow A).comp (formKernelToExtPow B) := by
  ext x; simp [formKernelToExtPow]

@[simp] theorem formKernelToExtPow_adjoint {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelToExtPow (formKernelAdjoint A) =
      ContinuousLinearMap.adjoint (formKernelToExtPow A) := by
  ext x; simp [formKernelToExtPow, formKernelAdjoint]

theorem alternatingFormInner_apply_left {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ))
    (α : V [⋀^Fin p]→L[ℝ] ℝ) (β : W [⋀^Fin p]→L[ℝ] ℝ) :
    alternatingFormInner W p (A α) β =
      alternatingFormInner V p α (formKernelAdjoint A β) := by
  simp only [alternatingFormInner_apply, formKernelAdjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  change ⟪formToExtPow W p (A α), formToExtPow W p β⟫_ℝ =
    ⟪formToExtPow V p α, formToExtPow V p ((formToExtPow V p).symm
      (ContinuousLinearMap.adjoint (formKernelToExtPow A) (formToExtPow W p β)))⟫_ℝ
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_right]
  congr 1; simp [formKernelToExtPow]

@[simp] theorem formKernelAdjoint_zero (p : ℕ) :
    formKernelAdjoint
      (0 : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) = 0 := by
  ext α v; simp [formKernelAdjoint]

@[simp] theorem formKernelAdjoint_add {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelAdjoint (A + B) = formKernelAdjoint A + formKernelAdjoint B := by
  ext α v; simp [formKernelAdjoint]

@[simp] theorem formKernelAdjoint_smul {p : ℕ} (c : ℝ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelAdjoint (c • A) = c • formKernelAdjoint A := by
  ext α v; simp [formKernelAdjoint]

@[simp] theorem formKernelAdjoint_id (p : ℕ) :
    formKernelAdjoint (ContinuousLinearMap.id ℝ (V [⋀^Fin p]→L[ℝ] ℝ)) =
      ContinuousLinearMap.id ℝ (V [⋀^Fin p]→L[ℝ] ℝ) := by
  ext α v; simp [formKernelAdjoint, ContinuousLinearMap.adjoint_id]

@[simp] theorem formKernelAdjoint_adjoint {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelAdjoint (formKernelAdjoint A) = A := by
  ext α v
  rw [formKernelAdjoint, formKernelToExtPow_adjoint, ContinuousLinearMap.adjoint_adjoint]
  simp [formKernelToExtPow]

@[simp] theorem formKernelAdjoint_comp {p : ℕ}
    (A : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (U [⋀^Fin p]→L[ℝ] ℝ))
    (B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelAdjoint (A.comp B) = (formKernelAdjoint B).comp (formKernelAdjoint A) := by
  ext α v; simp [formKernelAdjoint, ContinuousLinearMap.adjoint_comp]

theorem formKernelHSInner_eq_sum {ι : Type*} [Fintype ι] {p : ℕ}
    (e : OrthonormalBasis ι ℝ (⋀[ℝ]^p V))
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner A B =
      ∑ i : ι, ⟪formKernelToExtPow A (e i), formKernelToExtPow B (e i)⟫_ℝ := by
  classical
  rw [formKernelHSInner, LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, e.coe_toBasis_repr_apply,
    e.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  exact ContinuousLinearMap.adjoint_inner_right (formKernelToExtPow A) _ _

theorem formKernelHSInner_comm {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner A B = formKernelHSInner B A := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  rw [formKernelHSInner_eq_sum e, formKernelHSInner_eq_sum e]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _

theorem formKernelHSInner_self_nonneg {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    0 ≤ formKernelHSInner A A := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  rw [formKernelHSInner_eq_sum e]
  exact Finset.sum_nonneg fun i _ ↦ real_inner_self_nonneg

theorem formKernelHSInner_add_left {p : ℕ}
    (A B C : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner (A + B) C = formKernelHSInner A C + formKernelHSInner B C := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  simp only [formKernelHSInner_eq_sum e, formKernelToExtPow_add, add_apply,
    inner_add_left, Finset.sum_add_distrib]

theorem formKernelHSInner_add_right {p : ℕ}
    (A B C : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner A (B + C) = formKernelHSInner A B + formKernelHSInner A C := by
  rw [formKernelHSInner_comm, formKernelHSInner_add_left,
    formKernelHSInner_comm B A, formKernelHSInner_comm C A]

theorem formKernelHSInner_smul_left {p : ℕ} (c : ℝ)
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner (c • A) B = c * formKernelHSInner A B := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  simp only [formKernelHSInner_eq_sum e, formKernelToExtPow_smul, smul_apply,
    real_inner_smul_left, Finset.mul_sum]

theorem formKernelHSInner_smul_right {p : ℕ} (c : ℝ)
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner A (c • B) = c * formKernelHSInner A B := by
  rw [formKernelHSInner_comm, formKernelHSInner_smul_left, formKernelHSInner_comm]

@[simp] theorem formKernelHSInner_adjoint {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSInner (formKernelAdjoint A) (formKernelAdjoint B) = formKernelHSInner B A := by
  simp only [formKernelHSInner, formKernelToExtPow_adjoint, ContinuousLinearMap.adjoint_adjoint]
  exact LinearMap.trace_comp_comm'
    (ContinuousLinearMap.adjoint (formKernelToExtPow B)).toLinearMap
    (formKernelToExtPow A).toLinearMap

@[simp] theorem formKernelHSNorm_nonneg {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    0 ≤ formKernelHSNorm A := Real.sqrt_nonneg _

theorem formKernelHSNorm_sq {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    (formKernelHSNorm A) ^ 2 = formKernelHSInner A A :=
  Real.sq_sqrt (formKernelHSInner_self_nonneg A)

@[simp] theorem formKernelHSNorm_zero (p : ℕ) :
    formKernelHSNorm
      (0 : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) = 0 := by
  simp [formKernelHSNorm, formKernelHSInner]

@[simp] theorem formKernelHSNorm_smul {p : ℕ} (c : ℝ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (c • A) = |c| * formKernelHSNorm A := by
  rw [formKernelHSNorm, formKernelHSNorm, formKernelHSInner_smul_left,
    formKernelHSInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp] theorem formKernelHSNorm_neg {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (-A) = formKernelHSNorm A := by
  rw [← neg_one_smul ℝ A, formKernelHSNorm_smul, abs_neg, abs_one, one_mul]

@[simp] theorem formKernelHSNorm_adjoint {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (formKernelAdjoint A) = formKernelHSNorm A := by
  rw [formKernelHSNorm, formKernelHSNorm, formKernelHSInner_adjoint]

theorem abs_formKernelHSInner_le {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    |formKernelHSInner A B| ≤ formKernelHSNorm A * formKernelHSNorm B := by
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
  have h1 : |formKernelHSInner A B| ≤
      ∑ i, ‖formKernelToExtPow A (e i)‖ * ‖formKernelToExtPow B (e i)‖ := by
    rw [formKernelHSInner_eq_sum e]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
  have hsq : (∑ i, ‖formKernelToExtPow A (e i)‖ * ‖formKernelToExtPow B (e i)‖) ^ 2 ≤
      (formKernelHSNorm A * formKernelHSNorm B) ^ 2 := by
    rw [mul_pow, formKernelHSNorm_sq, formKernelHSNorm_sq,
      formKernelHSInner_eq_sum e, formKernelHSInner_eq_sum e]
    simp_rw [real_inner_self_eq_norm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  exact h1.trans (le_of_sq_le_sq hsq
    (mul_nonneg (formKernelHSNorm_nonneg A) (formKernelHSNorm_nonneg B)))

theorem formKernelHSNorm_add_le {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (A + B) ≤ formKernelHSNorm A + formKernelHSNorm B := by
  have hsq : (formKernelHSNorm (A + B)) ^ 2 ≤ (formKernelHSNorm A + formKernelHSNorm B) ^ 2 := by
    rw [formKernelHSNorm_sq, formKernelHSInner_add_left, formKernelHSInner_add_right,
      formKernelHSInner_add_right, formKernelHSInner_comm B A, add_sq,
      formKernelHSNorm_sq, formKernelHSNorm_sq]
    have hcs := (le_abs_self (formKernelHSInner A B)).trans (abs_formKernelHSInner_le A B)
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (formKernelHSNorm_nonneg A) (formKernelHSNorm_nonneg B))

theorem formKernelHSNorm_sub_le {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (A - B) ≤ formKernelHSNorm A + formKernelHSNorm B := by
  rw [sub_eq_add_neg]
  simpa using formKernelHSNorm_add_le A (-B)

theorem formNorm_apply_le {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ))
    (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    formNorm W p (A α) ≤ formKernelHSNorm A * formNorm V p α := by
  have hsq : (formNorm W p (A α)) ^ 2 ≤ (formKernelHSNorm A * formNorm V p α) ^ 2 := by
    rw [mul_pow, formKernelHSNorm_sq, formNorm_eq_norm_formToExtPow,
      formNorm_eq_norm_formToExtPow]
    let eW := stdOrthonormalBasis ℝ (⋀[ℝ]^p W)
    let x := formToExtPow V p α
    let y := formKernelToExtPow A x
    let Astar := ContinuousLinearMap.adjoint (formKernelToExtPow A)
    have hAx : formToExtPow W p (A α) = y := by simp [formKernelToExtPow, x, y]
    have hnorm : ‖y‖ ^ 2 = ∑ i, ⟪eW i, y⟫_ℝ ^ 2 := by
      rw [← eW.repr.norm_map, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [eW.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hAx, hnorm]
    calc ∑ i, ⟪eW i, formKernelToExtPow A x⟫_ℝ ^ 2
        = ∑ i, ⟪Astar (eW i), x⟫_ℝ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∑ i, (‖Astar (eW i)‖ * ‖x‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr ?_
          rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact abs_real_inner_le_norm _ _
      _ = (∑ i, ‖Astar (eW i)‖ ^ 2) * ‖x‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.sum_mul]
      _ = formKernelHSInner A A * ‖x‖ ^ 2 := by
          congr 1
          rw [← formKernelHSInner_adjoint A A, formKernelHSInner_eq_sum eW]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [formKernelToExtPow_adjoint, real_inner_self_eq_norm_sq]
  exact le_of_sq_le_sq hsq (mul_nonneg (formKernelHSNorm_nonneg A) (formNorm_nonneg p α))

theorem formKernelHSNorm_comp_le {p : ℕ}
    (A : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (U [⋀^Fin p]→L[ℝ] ℝ))
    (B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelHSNorm (A.comp B) ≤ formKernelHSNorm A * formKernelHSNorm B := by
  have hsq : (formKernelHSNorm (A.comp B)) ^ 2 ≤
      (formKernelHSNorm A * formKernelHSNorm B) ^ 2 := by
    rw [mul_pow, formKernelHSNorm_sq, formKernelHSNorm_sq, formKernelHSNorm_sq]
    let eV := stdOrthonormalBasis ℝ (⋀[ℝ]^p V)
    rw [formKernelHSInner_eq_sum eV, formKernelHSInner_eq_sum eV, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [formKernelToExtPow_comp, ContinuousLinearMap.comp_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    let β : W [⋀^Fin p]→L[ℝ] ℝ := (formToExtPow W p).symm (formKernelToExtPow B (eV i))
    have h1 := formNorm_apply_le A β
    have h2 : (formNorm U p (A β)) ^ 2 ≤ (formKernelHSNorm A * formNorm W p β) ^ 2 :=
      sq_le_sq' (by linarith [formNorm_nonneg p (A β), formKernelHSNorm_nonneg A,
        formNorm_nonneg p β]) h1
    rw [mul_pow, formKernelHSNorm_sq, formNorm_eq_norm_formToExtPow,
      formNorm_eq_norm_formToExtPow] at h2
    have hAβ : formToExtPow U p (A β) = formKernelToExtPow A (formKernelToExtPow B (eV i)) := by
      simp [formKernelToExtPow, β]
    have hβ : formToExtPow W p β = formKernelToExtPow B (eV i) := by
      simp [β]
    rwa [hAβ, hβ] at h2
  exact le_of_sq_le_sq hsq (mul_nonneg (formKernelHSNorm_nonneg A) (formKernelHSNorm_nonneg B))

omit [FiniteDimensional ℝ V] in
theorem formKernelTrace_def {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace A = LinearMap.trace ℝ (V [⋀^Fin p]→L[ℝ] ℝ) A.toLinearMap := by rfl

omit [FiniteDimensional ℝ V] in
@[simp] theorem formKernelTrace_zero (p : ℕ) :
    formKernelTrace (0 : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) = 0 := by
  simp [formKernelTrace]

omit [FiniteDimensional ℝ V] in
@[simp] theorem formKernelTrace_add {p : ℕ}
    (A B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace (A + B) = formKernelTrace A + formKernelTrace B := by simp [formKernelTrace]

omit [FiniteDimensional ℝ V] in
@[simp] theorem formKernelTrace_smul {p : ℕ} (c : ℝ)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace (c • A) = c * formKernelTrace A := by simp [formKernelTrace]

theorem formKernelTrace_eq_trace_extPow {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace A = LinearMap.trace ℝ (⋀[ℝ]^p V) (formKernelToExtPow A).toLinearMap := by
  rw [formKernelTrace, formKernelToExtPow]
  exact (LinearMap.trace_conj' A.toLinearMap (formToExtPow V p).toLinearEquiv).symm

theorem formKernelTrace_comp_comm {p : ℕ}
    (A : (W [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ))
    (B : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace (A.comp B) = formKernelTrace (B.comp A) := by
  simp only [formKernelTrace]; exact LinearMap.trace_comp_comm' B.toLinearMap A.toLinearMap

theorem formKernelTrace_eq_hsInner_id {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    formKernelTrace A = formKernelHSInner (ContinuousLinearMap.id ℝ _) A := by
  rw [formKernelTrace_eq_trace_extPow, formKernelHSInner, formKernelToExtPow_id,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]

theorem formKernelHSNorm_id {p : ℕ} :
    formKernelHSNorm (ContinuousLinearMap.id ℝ (V [⋀^Fin p]→L[ℝ] ℝ)) =
      Real.sqrt (Module.finrank ℝ (⋀[ℝ]^p V)) := by
  rw [formKernelHSNorm, ← formKernelTrace_eq_hsInner_id, formKernelTrace_eq_trace_extPow,
    formKernelToExtPow_id]
  simp [LinearMap.trace_id]

theorem abs_formKernelTrace_le {p : ℕ}
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℝ)) :
    |formKernelTrace A| ≤ Real.sqrt (Module.finrank ℝ (⋀[ℝ]^p V)) * formKernelHSNorm A := by
  rw [formKernelTrace_eq_hsInner_id, ← formKernelHSNorm_id]
  exact abs_formKernelHSInner_le _ A

theorem formKernelHSNorm_eq_sum_orthonormalBasis {n p : ℕ}
    (eV : OrthonormalBasis (Fin n) ℝ V) (eW : OrthonormalBasis (Fin n) ℝ W)
    (A : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ)) :
    (formKernelHSNorm A) ^ 2 =
      ∑ s : Set.powersetCard (Fin n) p,
        ‖formToExt eW p (A (alternatingFormEquiv V p (eV.exteriorPower p s)))‖ ^ 2 := by
  rw [formKernelHSNorm_sq, formKernelHSInner_eq_sum (eV.exteriorPower p)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hinner :
      ⟪formKernelToExtPow A (eV.exteriorPower p s),
        formKernelToExtPow A (eV.exteriorPower p s)⟫_ℝ =
      alternatingFormInner W p
        (A (alternatingFormEquiv V p (eV.exteriorPower p s)))
        (A (alternatingFormEquiv V p (eV.exteriorPower p s))) := by
    rw [alternatingFormInner_apply]
    rfl
  rw [hinner, ← inner_formToExt eW p, real_inner_self_eq_norm_sq]

/-- Convert an endomorphism of `ExteriorSpace n` into a linear map of alternating `p`-forms via
orthonormal bases `eW` and `eV`. -/
def extEndToFormKernel {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) :
    (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin p]→L[ℝ] ℝ) :=
  (extToForm eW p).toContinuousLinearMap.comp
    (T.comp (formToExt eV p).toContinuousLinearMap)

@[simp] theorem extEndToFormKernel_apply {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) (α : V [⋀^Fin p]→L[ℝ] ℝ) :
    extEndToFormKernel eW eV p T α = extToForm eW p (T (formToExt eV p α)) := by rfl

@[simp] theorem extEndToFormKernel_zero {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ) :
    extEndToFormKernel eW eV p 0 = 0 := by ext α v; simp

@[simp] theorem extEndToFormKernel_smul {n : ℕ} (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V) (p : ℕ) (c : ℝ)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) :
    extEndToFormKernel eW eV p (c • T) = c • extEndToFormKernel eW eV p T := by
  ext α v; simp

private theorem extSpace_eq_sum_extBasis {n : ℕ} (v : ExteriorSpace n) :
    v = ∑ T : Finset (Fin n), v T • extBasis T := by
  ext U
  simp_rw [← inner_extBasis_left, inner_sum, real_inner_smul_right, inner_extBasis]
  rw [Finset.sum_eq_single U]
  · simp
  · intro T _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem formToExt_extToForm_apply_of_card {n p : ℕ}
    (eW : OrthonormalBasis (Fin n) ℝ W) (v : ExteriorSpace n)
    {S : Finset (Fin n)} (hS : S.card = p) :
    formToExt eW p (extToForm eW p v) S = v S := by
  conv_lhs => rw [extSpace_eq_sum_extBasis v]
  rw [map_sum, map_sum, ← inner_extBasis_left, inner_sum]
  rw [Finset.sum_eq_single S]
  · rw [map_smul, map_smul, extToForm_extBasis, dite_eq_left hS, formToExt_basis,
      real_inner_smul_right, inner_extBasis, ite_eq_left rfl, mul_one]
  · intro T _ hne
    rw [map_smul, map_smul, extToForm_extBasis]
    split_ifs with hT
    · rw [formToExt_basis, real_inner_smul_right, inner_extBasis, ite_eq_right hne.symm, mul_zero]
    · simp
  · intro h; exact False.elim (h (Finset.mem_univ _))

theorem formKernelHSNorm_extEndToFormKernel_le {n p : ℕ}
    (eW : OrthonormalBasis (Fin n) ℝ W) (eV : OrthonormalBasis (Fin n) ℝ V)
    (T : ExteriorSpace n →L[ℝ] ExteriorSpace n) :
    formKernelHSNorm (extEndToFormKernel eW eV p T) ≤
      Real.sqrt (Fintype.card (Set.powersetCard (Fin n) p)) * ‖T‖ := by
  have hsq : (formKernelHSNorm (extEndToFormKernel eW eV p T)) ^ 2 ≤
      (Real.sqrt (Fintype.card (Set.powersetCard (Fin n) p)) * ‖T‖) ^ 2 := by
    rw [formKernelHSNorm_eq_sum_orthonormalBasis eV eW, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ s : Set.powersetCard (Fin n) p,
            ‖formToExt eW p (extEndToFormKernel eW eV p T
              (alternatingFormEquiv V p (eV.exteriorPower p s)))‖ ^ 2
        ≤ ∑ _s : Set.powersetCard (Fin n) p, ‖T‖ ^ 2 := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 : extEndToFormKernel eW eV p T
              (alternatingFormEquiv V p (eV.exteriorPower p s)) =
              extToForm eW p (T (extBasis s.1)) := by
            simp only [extEndToFormKernel, ContinuousLinearMap.comp_apply,
              LinearMap.coe_toContinuousLinearMap', formToExt_basis]
          rw [h1]
          have hproj : ‖formToExt eW p (extToForm eW p (T (extBasis s.1)))‖ ^ 2 ≤
              ‖T (extBasis s.1)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun S _ ↦ ?_
            by_cases hS : S.card = p
            · rw [formToExt_extToForm_apply_of_card eW _ hS]
            · rw [formToExt_apply_coord, dite_eq_right hS]; simp [sq_nonneg]
          refine hproj.trans ?_
          have hle := T.le_opNorm (extBasis s.1)
          have hbn : ‖(extBasis s.1 : ExteriorSpace n)‖ = 1 := by
            rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
              inner_extBasis, ite_eq_left rfl, Real.sqrt_one]
          rw [hbn, mul_one] at hle
          exact sq_le_sq' (by linarith [norm_nonneg (T (extBasis s.1)), norm_nonneg T]) hle
      _ = (Fintype.card (Set.powersetCard (Fin n) p) : ℝ) * ‖T‖ ^ 2 := by simp
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg T))

theorem extEndToFormKernel_comp_of_preserves_degree {n p : ℕ}
    (eU : OrthonormalBasis (Fin n) ℝ U) (eW : OrthonormalBasis (Fin n) ℝ W)
    (eV : OrthonormalBasis (Fin n) ℝ V)
    (T₁ T₂ : ExteriorSpace n →L[ℝ] ExteriorSpace n)
    (hdeg : ∀ S₁ S₂ : Finset (Fin n), S₁.card ≠ S₂.card →
      ⟪extBasis S₂, T₂ (extBasis S₁)⟫_ℝ = 0) :
    (extEndToFormKernel eU eW p T₁).comp (extEndToFormKernel eW eV p T₂) =
      extEndToFormKernel eU eV p (T₁.comp T₂) := by
  ext α v
  simp only [extEndToFormKernel, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  congr 2
  have hmid : formToExt eW p (extToForm eW p (T₂ (formToExt eV p α))) =
      T₂ (formToExt eV p α) := by
    ext S
    by_cases hS : S.card = p
    · exact formToExt_extToForm_apply_of_card eW _ hS
    · rw [formToExt_apply_coord, dite_eq_right hS, ← inner_extBasis_left]
      conv_rhs => rw [extSpace_eq_sum_extBasis (formToExt eV p α)]
      rw [map_sum, inner_sum]
      refine (Finset.sum_eq_zero fun T _ ↦ ?_).symm
      rw [map_smul, real_inner_smul_right]
      by_cases hT : T.card = p
      · rw [hdeg T S (by omega), mul_zero]
      · rw [formToExt_apply_coord, dite_eq_right hT, zero_mul]
  rw [hmid]

end FiberKernelAlgebra

/-! ### 2. Pointwise Hodge star, inner-product continuity, and volume-form bridge -/

section VolumeBridge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise middle-degree Hodge star as a continuous linear operator on `2k`-forms at `x`. -/
def formHodgeStarCLMFormKernelOps {k : ℕ} (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    FormKernelFiber I (2 * k) x x :=
  let _ := o.fact_finrank_tangentSpace x
  ((o.orientationAt x).formHodgeStar
    (by rw [(o.fact_finrank_tangentSpace x).out]; omega)).toLinearMap.toContinuousLinearMap

theorem formHodgeStarCLM_apply_form_kernel_ops {k : ℕ}
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) (α : RoughForm I M ℝ (2 * k)) :
    formHodgeStarCLMFormKernelOps o x (α x) =
      RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α x := by
  rw [RoughForm.hodgeStar_apply]; rfl

@[simp] theorem formHodgeStarCLM_comp_self {k : ℕ}
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    (formHodgeStarCLMFormKernelOps o x).comp (formHodgeStarCLMFormKernelOps o x) =
      ContinuousLinearMap.id ℝ _ := by
  ext α v
  let _ := o.fact_finrank_tangentSpace x
  simp only [formHodgeStarCLMFormKernelOps, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, ContinuousLinearMap.id_apply]
  have hev : Even (2 * k * (2 * k)) := ⟨2 * k * k, by ring⟩
  rw [Orientation.formHodgeStar_formHodgeStar, hev.neg_one_pow, one_smul]

@[simp] theorem formKernelAdjoint_formHodgeStarCLM {k : ℕ}
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    formKernelAdjoint (formHodgeStarCLMFormKernelOps o x) = formHodgeStarCLMFormKernelOps o x := by
  have hinner : ∀ α β, alternatingFormInner (TangentSpace I x) (2 * k)
      (formHodgeStarCLMFormKernelOps o x α) β =
      alternatingFormInner (TangentSpace I x) (2 * k) α (formHodgeStarCLMFormKernelOps o x β) := by
    intro α β
    let _ := o.fact_finrank_tangentSpace x
    exact (o.orientationAt x).alternatingFormInner_formHodgeStar_left
      ⟨k, by omega⟩ (by rw [(o.fact_finrank_tangentSpace x).out]; omega) α β
  ext α v
  let δ := formKernelAdjoint (formHodgeStarCLMFormKernelOps o x) α -
    formHodgeStarCLMFormKernelOps o x α
  have hzero : alternatingFormInner (TangentSpace I x) (2 * k) δ δ = 0 := by
    dsimp only [δ]; rw [LinearMap.map_sub, ← alternatingFormInner_apply_left, hinner, sub_self]
  exact congrArg (fun f ↦ f v) (sub_eq_zero.mp (alternatingFormInner_self_eq_zero.mp hzero))

@[simp] theorem formKernelHSNorm_formHodgeStarCLM_comp {k : ℕ}
    (o : Manifold.Orientation I M (Fin (4 * k))) {x y : M}
    (A : FormKernelFiber I (2 * k) x y) :
    formKernelHSNorm ((formHodgeStarCLMFormKernelOps o x).comp A) = formKernelHSNorm A := by
  rw [formKernelHSNorm, formKernelHSNorm]
  congr 1
  let e := stdOrthonormalBasis ℝ (⋀[ℝ]^(2 * k) (TangentSpace I y))
  rw [formKernelHSInner_eq_sum e, formKernelHSInner_eq_sum e]
  let T := formKernelToExtPow (formHodgeStarCLMFormKernelOps o x)
  have hTadj : ContinuousLinearMap.adjoint T = T := by
    rw [← formKernelToExtPow_adjoint, formKernelAdjoint_formHodgeStarCLM]
  have hTsq : T.comp T = ContinuousLinearMap.id ℝ _ := by
    rw [← formKernelToExtPow_comp, formHodgeStarCLM_comp_self, formKernelToExtPow_id]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [formKernelToExtPow_comp, ContinuousLinearMap.comp_apply]
  let v := formKernelToExtPow A (e i)
  change ⟪T v, T v⟫_ℝ = ⟪v, v⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right T v (T v), hTadj,
    ← ContinuousLinearMap.comp_apply, hTsq, ContinuousLinearMap.id_apply]

private theorem alternatingFormInner_eq_sum_invGram {V : Type*} {n p : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (B : Module.Basis (Fin n) ℝ V) (G' : Matrix (Fin n) (Fin n) ℝ)
    (hinv : ∀ a c : Fin n, ∑ r : Fin n, G' a r * ⟪B r, B c⟫_ℝ = if a = c then 1 else 0)
    (α β : V [⋀^Fin p]→L[ℝ] ℝ) :
    alternatingFormInner V p α β =
      ∑ s : Set.powersetCard (Fin n) p, ∑ t : Set.powersetCard (Fin n) p,
        α (B ∘ Set.powersetCard.ofFinEmbEquiv.symm s) *
          β (B ∘ Set.powersetCard.ofFinEmbEquiv.symm t) *
          (Matrix.of fun i j : Fin p ↦
            G' (Set.powersetCard.ofFinEmbEquiv.symm s i)
              (Set.powersetCard.ofFinEmbEquiv.symm t j)).det := by
  let Bdual : Fin n → V := fun a ↦ ∑ r, G' a r • B r
  have hBdual : ∀ a c, ⟪Bdual a, B c⟫_ℝ = if a = c then 1 else 0 := fun a c ↦ by
    simp only [Bdual, sum_inner, real_inner_smul_left, hinv]
  have hBdual_inner : ∀ a c, ⟪Bdual a, Bdual c⟫_ℝ = G' a c := fun a c ↦ by
    conv_lhs => rw [show Bdual a = ∑ r, G' a r • B r from rfl]
    simp only [sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single c]
    · rw [real_inner_comm, hBdual]; simp
    · intro r _ hne; rw [real_inner_comm, hBdual]; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hrepr : ∀ γ : V [⋀^Fin p]→L[ℝ] ℝ,
      (alternatingFormEquiv V p).symm γ =
        ∑ s : Set.powersetCard (Fin n) p,
          γ (B ∘ Set.powersetCard.ofFinEmbEquiv.symm s) •
            exteriorPower.ιMulti ℝ p (Bdual ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    intro γ
    apply (alternatingFormEquiv V p).injective
    rw [LinearEquiv.apply_symm_apply]
    ext v
    have hv : ∀ i, v i = ∑ j, (B.repr (v i) j) • B j := fun i ↦ (B.sum_repr (v i)).symm
    have hexpand : ∀ η : V [⋀^Fin p]→L[ℝ] ℝ,
        η v = ∑ f : Fin p → Fin n, (∏ i, B.repr (v i) (f i)) * η (B ∘ f) := fun η ↦ by
      conv_lhs => rw [show v = fun i ↦ ∑ j, B.repr (v i) j • B j from funext hv]
      rw [ContinuousAlternatingMap.map_sum_finset]
      exact Finset.sum_congr rfl fun f _ ↦ by
        rw [ContinuousAlternatingMap.map_smul_univ]; rfl
    rw [hexpand γ, hexpand _]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    congr 1
    by_cases hinj : Function.Injective f
    · let S : Finset (Fin n) := Finset.univ.image f
      have hScard : S.card = p := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let s₀ : Set.powersetCard (Fin n) p := ⟨S, hScard⟩
      let u := Set.powersetCard.ofFinEmbEquiv.symm s₀
      have hrange : Set.range u = Set.range f := by
        ext a
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change a ∈ S ↔ a ∈ Set.range f; simp [S]
      have hσ_ex : ∃ σ : Equiv.Perm (Fin p), f = u ∘ σ := by
        let g : Fin p → Fin p := fun i ↦
          Classical.choose (hrange ▸ Set.mem_range_self i : f i ∈ Set.range u)
        have hg : ∀ i, u (g i) = f i := fun i ↦
          Classical.choose_spec (hrange ▸ Set.mem_range_self i : f i ∈ Set.range u)
        have hginj : Function.Injective g := fun i j h ↦ hinj (by rw [← hg i, ← hg j, h])
        exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
          funext fun i ↦ (hg i).symm⟩
      obtain ⟨σ, hσ⟩ := hσ_ex
      have hperm : ∀ η : V [⋀^Fin p]→L[ℝ] ℝ,
          η ((B ∘ u) ∘ σ) = Equiv.Perm.sign σ • η (B ∘ u) :=
        fun η ↦ η.toAlternatingMap.map_perm (B ∘ u) σ
      rw [hσ, map_sum, ContinuousAlternatingMap.sum_apply,
        show B ∘ (u ∘ σ) = (B ∘ u) ∘ σ from rfl, hperm γ, Finset.sum_eq_single s₀]
      · rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hperm _,
          alternatingFormEquiv_ιMulti_apply]
        have hM : (Matrix.of fun i j : Fin p ↦ ⟪(Bdual ∘ u) j, (B ∘ u) i⟫_ℝ) = 1 := by
          ext i j; simp only [Matrix.of_apply, Function.comp_apply, hBdual, Matrix.one_apply]
          simp [u.injective.eq_iff, eq_comm]
        rw [hM, Matrix.det_one, Units.smul_def, Units.smul_def,
          zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
      · intro t _ hne
        rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hperm _,
          alternatingFormEquiv_ιMulti_apply]
        have hnot : ∃ i : Fin p, Set.powersetCard.ofFinEmbEquiv.symm t i ∉ s₀.1 := by
          by_contra hall; push Not at hall
          have hsub : t.1 ⊆ s₀.1 := fun a ha ↦ by
            obtain ⟨i, rfl⟩ :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t a).mpr ha
            exact hall i
          exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [t.2, s₀.2])))
        obtain ⟨i₀, hi₀⟩ := hnot
        have hcol : ∀ j : Fin p,
            (Matrix.of fun i j : Fin p ↦
              ⟪(Bdual ∘ Set.powersetCard.ofFinEmbEquiv.symm t) j,
                (B ∘ u) i⟫_ℝ).transpose i₀ j = 0 := fun j ↦ by
          simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply, hBdual]
          have hne' : Set.powersetCard.ofFinEmbEquiv.symm t i₀ ≠ u j := fun h ↦
            hi₀ (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s₀ (u j)).mp
              (Set.mem_range_self j))
          simp [hne']
        rw [← Matrix.det_transpose, Matrix.det_eq_zero_of_row_eq_zero i₀ hcol,
          smul_zero, mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
      rw [ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne,
        ContinuousAlternatingMap.map_eq_zero_of_eq _ _ (by simp [hij]) hne]
  rw [alternatingFormInner_apply, hrepr α, hrepr β, sum_inner]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, exteriorPower.inner_ιMulti_ιMulti]
  have hM : (Matrix.of fun i j : Fin p ↦
      ⟪(Bdual ∘ Set.powersetCard.ofFinEmbEquiv.symm s) j,
        (Bdual ∘ Set.powersetCard.ofFinEmbEquiv.symm t) i⟫_ℝ).det =
      (Matrix.of fun i j : Fin p ↦
        G' (Set.powersetCard.ofFinEmbEquiv.symm s i)
          (Set.powersetCard.ofFinEmbEquiv.symm t j)).det := by
    rw [← Matrix.det_transpose]; congr 1; ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp_apply, hBdual_inner]
  rw [hM]; ring

private theorem continuousAt_matrix_det {X : Type*} [TopologicalSpace X] {p : ℕ}
    {A : X → Matrix (Fin p) (Fin p) ℝ} {x : X}
    (hA : ∀ i j, ContinuousAt (fun y ↦ A y i j) x) :
    ContinuousAt (fun y ↦ (A y).det) x := by
  have h : (fun y ↦ (A y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin p, A y (σ i) i := by
    funext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [h]
  exact tendsto_finsetSum Finset.univ fun σ _ ↦
    tendsto_const_nhds.mul (tendsto_finsetProd Finset.univ fun i _ ↦ hA (σ i) i)

/-- Pointwise inner product of two `C^0` rough `p`-forms is continuous on `M`. -/
theorem continuous_alternatingFormInner
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} {α β : RoughForm I M ℝ p}
    (hα : IsSmoothForm I 0 α) (hβ : IsSmoothForm I 0 β) :
    Continuous (fun x ↦ alternatingFormInner (TangentSpace I x) p (α x) (β x)) := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := 1) (by simp)
  rw [continuous_iff_continuousAt]; intro x
  set e := trivializationAt E (TangentSpace I) x
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  let b := Module.finBasis ℝ E
  let G' : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Riemannian.Tensor.chartInvGramMatrix (I := I) x
  have hG' : ∀ i j, ContinuousAt (fun y ↦ G' y i j) x := fun i j ↦
    ((Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) x i j).contMDiffAt
      hbase).continuousAt
  have hα_c : ∀ v : Fin p → E,
      ContinuousAt (fun y ↦ α y (fun i ↦ e.symmL ℝ y (v i))) x := fun v ↦
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hα x v).continuousAt
  have hβ_c : ∀ v : Fin p → E,
      ContinuousAt (fun y ↦ β y (fun i ↦ e.symmL ℝ y (v i))) x := fun v ↦
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hβ x v).continuousAt
  let F (s t : Set.powersetCard (Fin (Module.finrank ℝ E)) p) (y : M) : ℝ :=
    α y (fun i ↦ e.symmL ℝ y (b (Set.powersetCard.ofFinEmbEquiv.symm s i))) *
      β y (fun i ↦ e.symmL ℝ y (b (Set.powersetCard.ofFinEmbEquiv.symm t i))) *
      (Matrix.of fun i j : Fin p ↦ G' y (Set.powersetCard.ofFinEmbEquiv.symm s i)
        (Set.powersetCard.ofFinEmbEquiv.symm t j)).det
  have hEq : (fun y ↦ alternatingFormInner (TangentSpace I y) p (α y) (β y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ s, ∑ t, F s t y := by
    filter_upwards [hbase] with y hy
    let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I y) := e.basisAt b hy
    have hB : ∀ i, B i = e.symmL ℝ y (b i) := fun i ↦ Manifold.basisAt_apply b hy i
    have hinv : ∀ a c : Fin (Module.finrank ℝ E),
        ∑ r : Fin (Module.finrank ℝ E), G' y a r * ⟪B r, B c⟫_ℝ =
          if a = c then 1 else 0 := fun a c ↦ by
      have hmul : G' y * Riemannian.Tensor.chartGramMatrix (I := I) x y = 1 :=
        Riemannian.Tensor.chartInvGramMatrix_mul_chartGramMatrix x
          (by simpa only [e, TangentBundle.trivializationAt_baseSet] using hy)
      have hent := congrFun (congrFun hmul a) c
      simp only [Matrix.mul_apply, Riemannian.Tensor.chartGramMatrix_apply,
        Riemannian.Tensor.chartLocalFrame_eq_symmL, Matrix.one_apply] at hent
      simpa only [hB] using hent
    rw [alternatingFormInner_eq_sum_invGram B (G' y) hinv (α y) (β y)]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [F, Function.comp_def, hB]
  have hsum_c : ContinuousAt (fun y ↦ ∑ s, ∑ t, F s t y) x :=
    tendsto_finsetSum Finset.univ fun s _ ↦
      tendsto_finsetSum Finset.univ fun t _ ↦
        ((hα_c (fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm s i))).mul
          (hβ_c (fun i ↦ b (Set.powersetCard.ofFinEmbEquiv.symm t i)))).mul
          (continuousAt_matrix_det fun i j ↦
            hG' (Set.powersetCard.ofFinEmbEquiv.symm s i)
              (Set.powersetCard.ofFinEmbEquiv.symm t j))
  exact hsum_c.congr hEq.symm

/-- **Volume-form vs Riemannian-volume integration bridge**: on a compact oriented Riemannian
manifold of positive dimension, integrating `f • vol` as a top form agrees with the Bochner
integral of `f` against `riemannianVolume I M`. -/
theorem integralTopForm_smul_riemannianVolumeForm_eq
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} [NeZero m] (o : Manifold.Orientation I M (Fin m))
    {f : M → ℝ} (hf : Continuous f) :
    integralTopForm o (fun x ↦ f x • riemannianVolumeForm o x) =
      ∫ x, f x ∂riemannianVolume I M := by
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE
  let _ : BorelSpace E := extChartAtBorelSpaceE
  obtain ⟨l, rfl⟩ := o.exists_lift
  have hm : Module.finrank ℝ E = m := by simpa using l.card_eq.symm
  let σ : Fin (Module.finrank ℝ E) ≃ Fin m := finCongr hm
  let b : Module.Basis (Fin m) ℝ E := (Module.finBasis ℝ E).reindex σ
  have hb_haar : b.addHaar = (Module.finBasis ℝ E).addHaar :=
    Module.Basis.addHaar_reindex (Module.finBasis ℝ E) σ
  obtain ⟨n, α, s, hsm, hssub, hdisj, huniv, hpart⟩ :=
    exists_chart_partition_integralTopForm l b
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := 1) (by simp)
  have hvol_sm : IsSmoothForm I 0 (riemannianVolumeForm (Manifold.Orientation.mk l)) :=
    isSmoothForm_riemannianVolumeForm (n := 0) (Manifold.Orientation.mk l)
  have hf_sm : IsSmoothForm I 0
      (fun x ↦ f x • riemannianVolumeForm (Manifold.Orientation.mk l) x) :=
    hvol_sm.fun_smul (contMDiff_zero_iff.mpr hf)
  have hfi : IntegrableTopForm
      (fun x ↦ f x • riemannianVolumeForm (Manifold.Orientation.mk l) x) :=
    hf_sm.integrableTopForm
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _)) b
  rw [hpart _ hfi, hb_haar, Finset.mul_sum]
  have hmeas_s : ∀ i : Fin n, MeasurableSet (s i) := fun i ↦ by
    have himg : MeasurableSet ((extChartAt I (α i)) '' s i) :=
      (hsm i).image_extChartAt (α i) (hssub i)
    have hpre : MeasurableSet
        ((extChartAt I (α i)).source.domRestrict (extChartAt I (α i)) ⁻¹'
          ((extChartAt I (α i)) '' s i)) :=
      (continuousOn_extChartAt (α i)).domRestrict.measurable himg
    have heq : s i = Subtype.val ''
        ((extChartAt I (α i)).source.domRestrict (extChartAt I (α i)) ⁻¹'
          ((extChartAt I (α i)) '' s i)) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun hx ↦ ⟨hssub i hx, x, hx, rfl⟩, fun ⟨hxs, y, hy, hEq⟩ ↦
        (extChartAt I (α i)).injOn (hssub i hy) hxs hEq ▸ hy⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe
      (isOpen_extChartAt_source (α i)).measurableSet).measurableSet_image.mpr hpre
  have hfin : IsFiniteMeasure (riemannianVolume I M) :=
    ⟨isCompact_univ.measure_lt_top⟩
  have hf_int : Integrable f (riemannianVolume I M) := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)
  have hsum_vol : ∫ x, f x ∂riemannianVolume I M =
      ∑ i : Fin n, ∫ x in s i, f x ∂riemannianVolume I M := by
    rw [← setIntegral_univ, ← huniv,
      show (⋃ i : Fin n, s i) = ⋃ i ∈ (Finset.univ : Finset (Fin n)), s i by simp,
      MeasureTheory.integral_biUnion_finset Finset.univ (fun i _ ↦ hmeas_s i)
        (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hf_int.integrableOn)]
  rw [hsum_vol]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_riemannianVolume_of_subset
      (by simpa only [extChartAt_source] using hssub i) (hmeas_s i),
    ← integral_const_mul]
  refine setIntegral_congr_fun ((hsm i).image_extChartAt (α i) (hssub i)) fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hxs : x ∈ (extChartAt I (α i)).source := hssub i hx
  have hxt : extChartAt I (α i) x ∈ (extChartAt I (α i)).target :=
    (extChartAt I (α i)).map_source hxs
  rw [RoughForm.signedInChartAt_fun_smul, (extChartAt I (α i)).left_inv hxs, smul_eq_mul]
  have hcoeff : (Orientation.signBasis l.modelOrientation b : ℝ) *
      (riemannianVolumeForm (Manifold.Orientation.mk l)).signedInChartAt b (α i)
        (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) =
      chartVolumeDensity (I := I) (α i) x := by
    let φ := riemannianVolumeForm (Manifold.Orientation.mk l)
    have hnn : 0 ≤ (Orientation.signBasis l.modelOrientation b : ℝ) *
        φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) := by
      have hαc : x ∈ (chartAt H (α i)).source := by rwa [extChartAt_source] at hxs
      have hxx : x ∈ (chartAt H x).source := mem_chart_source H x
      let D := fderivWithin ℝ (extChartAt I x ∘ (extChartAt I (α i)).symm)
        (range I) (extChartAt I (α i) x)
      have hD : 0 < (l.signAt (α i) x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det := by
        rw [l.signAt_of_mem hαc, l.signAt_of_mem hxx]
        exact l.compatible (α i) x x hαc hxx
      let c : Module.Basis (Fin m) ℝ (TangentSpace I x) :=
        b.adjustToOrientation (l.orientationAt x)
      have hc : c.orientation = l.orientationAt x := b.orientation_adjustToOrientation _
      have hcoef := φ.inChartAt_apply_basis_eq_det_mul b hxt
        (x := x) (by rw [(extChartAt I (α i)).left_inv hxs]; exact mem_extChartAt_source x)
      rw [(extChartAt I (α i)).left_inv hxs,
        RoughForm.inChartAt_chart_apply φ x (mem_extChartAt_source x)] at hcoef
      simp only [tangentCoordChange_self (mem_extChartAt_source x)] at hcoef
      have key : (Orientation.signBasis (l.orientationAt x) b : ℝ) * φ x b =
          |c.det b| * φ x c := by
        have h := (φ x).toAlternatingMap.signBasis_mul_apply_eq_abs_det_mul c b
        rw [hc] at h; exact h
      rw [l.signBasis_orientationAt b x, Units.val_mul, Int.cast_mul] at key
      have hsq : (l.signAt x x : ℝ) * l.signAt x x = 1 := by
        exact_mod_cast Int.isUnit_mul_self (l.signAt x x).isUnit
      have heq : (Orientation.signBasis l.modelOrientation b : ℝ) *
          φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x) =
          (l.signAt (α i) x : ℝ) * (l.signAt x x : ℝ) * D.toLinearMap.det *
            |c.det b| * φ x c := by
        rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hxs, hcoef,
          mul_assoc _ |c.det b|, ← key]
        linear_combination
          -((Orientation.signBasis l.modelOrientation b : ℝ) * l.signAt (α i) x *
            D.toLinearMap.det * φ x b) * hsq
      rw [heq]
      let _ := (Manifold.Orientation.mk l).fact_finrank_tangentSpace x
      have hφc : 0 ≤ φ x c := by
        rw [show φ x c = riemannianVolumeForm (Manifold.Orientation.mk l) x c from rfl,
          riemannianVolumeForm_apply, Manifold.Orientation.orientationAt_mk]
        exact (Orientation.volumeForm_apply_pos_iff.mpr hc).le
      exact mul_nonneg (mul_pos hD (abs_pos.mpr (c.isUnit_det b).ne_zero)).le hφc
    have habs : |(Orientation.signBasis l.modelOrientation b : ℝ) *
        φ.signedInChartAt b (α i) (fun z ↦ l.signAt (α i) z) (extChartAt I (α i) x)| =
        chartVolumeDensity (I := I) (α i) x := by
      have hx' : x ∈ (chartAt H (α i)).source := by simpa only [extChartAt_source] using hxs
      rw [RoughForm.signedInChartAt_apply_of_mem_source _ _ _ _ hxs, abs_mul, abs_mul,
        show |(Orientation.signBasis l.modelOrientation b : ℝ)| = 1 from by
          rcases Int.units_eq_one_or (Orientation.signBasis l.modelOrientation b) with h | h <;>
            simp [h],
        show |(l.signAt (α i) x : ℝ)| = 1 from by
          rcases Int.units_eq_one_or (l.signAt (α i) x) with h | h <;> simp [h],
        one_mul, one_mul, RoughForm.inChartAt_apply,
        ← TangentBundle.symmL_trivializationAt hx', (extChartAt I (α i)).left_inv hxs]
      let e := trivializationAt E (TangentSpace I) (α i)
      have hxe : x ∈ e.baseSet := by simpa [e, extChartAt_source] using hxs
      change |φ x (fun j ↦ e.symmL ℝ x (b j))| = _
      rw [show (fun j ↦ e.symmL ℝ x (b j)) = ⇑(e.basisAt b hxe) from
        funext fun j ↦ (Manifold.basisAt_apply b hxe j).symm]
      let _ := (Manifold.Orientation.mk l).fact_finrank_tangentSpace x
      rw [show φ x (e.basisAt b hxe) =
          riemannianVolumeForm (Manifold.Orientation.mk l) x (e.basisAt b hxe) from rfl,
        riemannianVolumeForm_apply,
        Orientation.abs_volumeForm_apply_eq_sqrt_det_gram,
        Riemannian.Tensor.gram_basisAt_finBasis_reindex, Matrix.det_submatrix_equiv_self,
        ← chartVolumeDensity_def]
    rw [← abs_of_nonneg hnn, habs]
  linear_combination f x * hcoeff

end VolumeBridge

/-! ### 3. Normal-coordinate Bochner change of variables -/

section NormalChangeOfVariables

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **Normal-coordinate Bochner change of variables**: on a `NormalFramePatch`, the Riemannian
integral over `exp_y(B(0, r))` equals the Lebesgue integral over `B(0, r) ⊆ ℝ^{4k}` weighted by
`P.jacobianCoord`. -/
theorem setIntegral_expMap_eq {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}
    (P : NormalFramePatch hdim o) {y : M} (hy : y ∈ P.baseSet)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} (hg : AEStronglyMeasurable g
      ((riemannianVolume 𝓘(ℝ, E) M).restrict
        (riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius))) :
    ∫ x in riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius,
        g x ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) P.radius,
        P.jacobianCoord (P.chartToV y, ξ) • g (P.expMap (P.chartToV y, ξ)) := by
  let h := P.normalDomain y hy
  let e_y := P.frameBasisAt (P.baseSet_subset_frameSet hy)
  let A : EuclideanSpace ℝ (Fin (4 * k)) ≃L[ℝ] TangentSpace 𝓘(ℝ, E) y :=
    e_y.repr.symm.toContinuousLinearEquiv
  have hA : ∀ ξ, A ξ = e_y.repr.symm ξ := fun _ ↦ rfl
  have hmap : MapsTo A (Metric.ball 0 P.radius) (Metric.ball 0 P.radius) := fun ξ hξ ↦ by
    rw [Metric.mem_ball, dist_zero_right, hA, LinearIsometryEquiv.norm_map]
    rwa [Metric.mem_ball, dist_zero_right] at hξ
  obtain ⟨Φ, hΦ_src, hΦ_coe⟩ :=
    h.exists_partialDiffeomorph_riemannianExp_comp A Metric.isOpen_ball hmap
  have hΦ_tgt : Φ.target = riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius := by
    rw [← Φ.toPartialEquiv.image_source_eq_target, hΦ_src, hΦ_coe, Set.image_comp]
    congr 1; ext v
    refine ⟨fun ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ hmap hξ, fun hv ↦ ⟨e_y.repr v, ?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      rwa [Metric.mem_ball, dist_zero_right] at hv
    · rw [hA, LinearIsometryEquiv.symm_apply_apply]
  let b := (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).toBasis
  have hb_haar : b.addHaar = (volume : Measure (EuclideanSpace ℝ (Fin (4 * k)))) :=
    (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).addHaar_eq_volume
  let ρ : EuclideanSpace ℝ (Fin (4 * k)) → ENNReal := fun ξ ↦ ENNReal.ofReal
    (riemannianJacobian (I := 𝓘(ℝ, E)) b (riemannianExp 𝓘(ℝ, E) M y ∘ A) ξ)
  have hcd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 * k))) 𝓘(ℝ, E) 1
      (riemannianExp 𝓘(ℝ, E) M y ∘ A) (Metric.ball 0 P.radius) := by
    simpa only [hΦ_coe, hΦ_src] using Φ.contMDiffOn_toFun.of_le (by simp)
  have hmeas_eq : Measure.map (riemannianExp 𝓘(ℝ, E) M y ∘ A)
      ((volume.restrict (Metric.ball 0 P.radius)).withDensity ρ) =
        (riemannianVolume 𝓘(ℝ, E) M).restrict
          (riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius) := by
    have hm := Φ.map_withDensity_riemannianJacobian (by simp) b
    rwa [hb_haar, hΦ_src, hΦ_tgt, hΦ_coe] at hm
  have hρ_aem : AEMeasurable ρ (volume.restrict (Metric.ball 0 P.radius)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (continuousOn_riemannianJacobian b hcd Metric.isOpen_ball)).aemeasurable
      Metric.isOpen_ball.measurableSet
  have hΦ_aem : AEMeasurable (riemannianExp 𝓘(ℝ, E) M y ∘ A)
      ((volume.restrict (Metric.ball 0 P.radius)).withDensity ρ) :=
    (hcd.continuousOn.aemeasurable Metric.isOpen_ball.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hg' : AEStronglyMeasurable g (Measure.map (riemannianExp 𝓘(ℝ, E) M y ∘ A)
      ((volume.restrict (Metric.ball 0 P.radius)).withDensity ρ)) := by rwa [hmeas_eq]
  rw [← hmeas_eq, integral_map hΦ_aem hg',
    integral_withDensity_eq_integral_toReal_smul₀ hρ_aem
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hmap_basis : b.map A.toLinearEquiv = e_y.toBasis := by
    ext i
    rw [Module.Basis.map_apply, ContinuousLinearEquiv.coe_toLinearEquiv, hA,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, e_y.repr_symm_single]
  refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun ξ hξ ↦ ?_
  have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace 𝓘(ℝ, E) y) 𝓘(ℝ, E)
      (riemannianExp 𝓘(ℝ, E) M y) (A ξ) :=
    (contMDiffAt_riemannianExp (h.subset_expDomain (hmap hξ))).mdifferentiableAt (by norm_num)
  have hjac : riemannianJacobian (I := 𝓘(ℝ, E)) b (riemannianExp 𝓘(ℝ, E) M y ∘ A) ξ =
      P.jacobianCoord (P.chartToV y, ξ) := by
    rw [riemannianJacobian_comp_continuousLinearEquiv A b hmd, hmap_basis,
      P.jacobianCoord_eq hy hξ, hA]
  have hjpos : 0 < P.jacobianCoord (P.chartToV y, ξ) :=
    P.jacobianCoord_pos ⟨P.chartToV_mem_baseCoord hy, hξ⟩
  dsimp only [ρ, Function.comp_apply]
  rw [hjac, ENNReal.toReal_ofReal hjpos.le, hA, P.expMap_eq_riemannianExp hy ξ]

/-- If `g` vanishes outside `exp_y(B(0, r))`, its global integral over `M` equals the
normal-coordinate integral over `Metric.ball 0 P.radius`. -/
theorem integral_eq_setIntegral_expMap_of_support_subset {k : ℕ}
    {hdim : Module.finrank ℝ E = 4 * k}
    {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}
    (P : NormalFramePatch hdim o) {y : M} (hy : y ∈ P.baseSet)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : M → F} (hg : AEStronglyMeasurable g (riemannianVolume 𝓘(ℝ, E) M))
    (hsupp : Function.support g ⊆ riemannianExp 𝓘(ℝ, E) M y '' Metric.ball 0 P.radius) :
    ∫ x, g x ∂riemannianVolume 𝓘(ℝ, E) M =
      ∫ ξ in Metric.ball (0 : EuclideanSpace ℝ (Fin (4 * k))) P.radius,
        P.jacobianCoord (P.chartToV y, ξ) • g (P.expMap (P.chartToV y, ξ)) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      by_contra hne; exact hx (hsupp hne)),
    setIntegral_expMap_eq P hy hg.restrict]

end NormalChangeOfVariables

/-! ### 4. `C²` rough codifferential and rough Hodge Laplacian -/

section RoughHodgeLaplacian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Rough codifferential `d* β = (-1)^{m(p+2)+1} ⋆ d ⋆ β` on rough `(p + 1)`-forms. -/
def roughCodifferential {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + l = m) (β : RoughForm I M ℝ (p + 1)) : RoughForm I M ℝ p :=
  (-1 : ℝ) ^ (m * (p + 2) + 1) •
    RoughForm.hodgeStar o (by omega : l + 1 + p = m)
      (mextDeriv (RoughForm.hodgeStar o hpl β))

/-- Rough Hodge Laplacian `Δ α = d* d α + d d* α` on rough `(p + 1)`-forms in interior degree
`p + 1 + (l + 1) = m`. -/
def roughHodgeLaplacian {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + (l + 1) = m) (α : RoughForm I M ℝ (p + 1)) : RoughForm I M ℝ (p + 1) :=
  roughCodifferential o (by omega : p + 1 + 1 + l = m) (mextDeriv α) +
    mextDeriv (roughCodifferential o hpl α)

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughHodgeLaplacian_def {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + (l + 1) = m) (α : RoughForm I M ℝ (p + 1)) :
    roughHodgeLaplacian o hpl α =
      roughCodifferential o (by omega : p + 1 + 1 + l = m) (mextDeriv α) +
        mextDeriv (roughCodifferential o hpl α) := by rfl

@[simp]
theorem roughCodifferential_coe_smoothForm {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + l = m) (β : SmoothForm I M ℝ (p + 1)) :
    roughCodifferential o hpl β.1 = (SmoothForm.codifferential o hpl β).1 := by
  rw [roughCodifferential, SmoothForm.codifferential_apply o hpl (by omega : l + 1 + p = m),
    Submodule.coe_smul, SmoothForm.coe_hodgeStar, mextDerivₗ_apply, SmoothForm.coe_hodgeStar]

@[simp]
theorem roughHodgeLaplacian_coe_smoothForm {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + (l + 1) = m) (α : SmoothForm I M ℝ (p + 1)) :
    roughHodgeLaplacian o hpl α.1 = (SmoothForm.hodgeLaplacian o hpl α).1 := by
  rw [roughHodgeLaplacian,
    SmoothForm.hodgeLaplacian_add_one_add_one o hpl (by omega : p + 1 + 1 + l = m),
    Submodule.coe_add, ← roughCodifferential_coe_smoothForm, mextDerivₗ_apply,
    mextDerivₗ_apply, ← roughCodifferential_coe_smoothForm]

theorem isSmoothForm_roughCodifferential {m p l : ℕ} {n : ℕ∞}
    (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + l = m)
    {β : RoughForm I M ℝ (p + 1)} (hβ : IsSmoothForm I ((n : WithTop ℕ∞) + 1) β) :
    IsSmoothForm I (n : WithTop ℕ∞) (roughCodifferential o hpl β) := by
  have hn0 : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hn1 : (n : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr le_top
  have hn2 : (n : WithTop ℕ∞) + 1 + 1 ≤ ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, ← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr le_top
  let _ : IsManifold I ((n : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) hn1
  let _ : IsManifold I ((n : WithTop ℕ∞) + 1 + 1) M := IsManifold.of_le (n := ∞) hn2
  let _ : IsContMDiffRiemannianBundle I (n : WithTop ℕ∞) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) hn0
  let _ : IsContMDiffRiemannianBundle I ((n : WithTop ℕ∞) + 1) E
      (fun x : M ↦ TangentSpace I x) := IsContMDiffRiemannianBundle.of_le (n := ∞) hn1
  have h1 := hβ.hodgeStar o hpl
  have h2 : IsSmoothForm I (n : WithTop ℕ∞) (mextDeriv (RoughForm.hodgeStar o hpl β)) :=
    isSmoothForm_mextDeriv h1 le_rfl
  exact (h2.hodgeStar o (by omega : l + 1 + p = m)).smul _

theorem isSmoothForm_roughHodgeLaplacian {m p l : ℕ} {n : ℕ∞}
    (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + (l + 1) = m)
    {α : RoughForm I M ℝ (p + 1)} (hα : IsSmoothForm I ((n : WithTop ℕ∞) + 2) α) :
    IsSmoothForm I (n : WithTop ℕ∞) (roughHodgeLaplacian o hpl α) := by
  have h12 : ((n : WithTop ℕ∞) + 1) + 1 = (n : WithTop ℕ∞) + 2 := by
    rw [add_assoc]; rfl
  have h1 : IsSmoothForm I ((n : WithTop ℕ∞) + 1) (mextDeriv α) :=
    isSmoothForm_mextDeriv hα h12.le
  have h2 := isSmoothForm_roughCodifferential (n := n) o (by omega : p + 1 + 1 + l = m) h1
  have h3 : IsSmoothForm I ((n + 1 : ℕ∞) : WithTop ℕ∞) (roughCodifferential o hpl α) :=
    isSmoothForm_roughCodifferential (n := n + 1) o hpl
      (by simpa only [WithTop.coe_add, WithTop.coe_one, h12] using hα)
  have h4 : IsSmoothForm I (n : WithTop ℕ∞) (mextDeriv (roughCodifferential o hpl α)) :=
    isSmoothForm_mextDeriv (by simpa only [WithTop.coe_add, WithTop.coe_one] using h3) le_rfl
  exact h2.add h4

theorem roughCodifferential_add {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + l = m) {β₁ β₂ : RoughForm I M ℝ (p + 1)}
    (h₁ : IsSmoothForm I 1 β₁) (h₂ : IsSmoothForm I 1 β₂) :
    roughCodifferential o hpl (β₁ + β₂) =
      roughCodifferential o hpl β₁ + roughCodifferential o hpl β₂ := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hs1 := h₁.hodgeStar o hpl
  have hs2 := h₂.hodgeStar o hpl
  have hmd : mextDeriv (RoughForm.hodgeStar o hpl β₁ + RoughForm.hodgeStar o hpl β₂) =
      mextDeriv (RoughForm.hodgeStar o hpl β₁) + mextDeriv (RoughForm.hodgeStar o hpl β₂) :=
    funext fun x ↦ mextDeriv_add
      ((RoughForm.hodgeStar o hpl β₁).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (hs1.contMDiff.mdifferentiable one_ne_zero x))
      ((RoughForm.hodgeStar o hpl β₂).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (hs2.contMDiff.mdifferentiable one_ne_zero x))
  simp only [roughCodifferential, map_add, hmd, smul_add]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughCodifferential_smul {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + l = m) (c : ℝ) (β : RoughForm I M ℝ (p + 1)) :
    roughCodifferential o hpl (c • β) = c • roughCodifferential o hpl β := by
  rw [roughCodifferential, roughCodifferential, map_smul, mextDeriv_smul, map_smul, smul_comm]

theorem roughHodgeLaplacian_add {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + (l + 1) = m) {α₁ α₂ : RoughForm I M ℝ (p + 1)}
    (h₁ : IsSmoothForm I 2 α₁) (h₂ : IsSmoothForm I 2 α₂) :
    roughHodgeLaplacian o hpl (α₁ + α₂) =
      roughHodgeLaplacian o hpl α₁ + roughHodgeLaplacian o hpl α₂ := by
  have hd1 : IsSmoothForm I 1 (mextDeriv α₁) := isSmoothForm_mextDeriv h₁ (by norm_num)
  have hd2 : IsSmoothForm I 1 (mextDeriv α₂) := isSmoothForm_mextDeriv h₂ (by norm_num)
  have hc1 : IsSmoothForm I 1 (roughCodifferential o hpl α₁) :=
    isSmoothForm_roughCodifferential (n := 1) o hpl h₁
  have hc2 : IsSmoothForm I 1 (roughCodifferential o hpl α₂) :=
    isSmoothForm_roughCodifferential (n := 1) o hpl h₂
  have h1' : IsSmoothForm I 1 α₁ := h₁.of_le (by norm_num)
  have h2' : IsSmoothForm I 1 α₂ := h₂.of_le (by norm_num)
  have hda : mextDeriv (α₁ + α₂) = mextDeriv α₁ + mextDeriv α₂ :=
    funext fun x ↦ mextDeriv_add
      (α₁.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (h1'.contMDiff.mdifferentiable one_ne_zero x))
      (α₂.differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (h2'.contMDiff.mdifferentiable one_ne_zero x))
  have hdc : mextDeriv (roughCodifferential o hpl α₁ + roughCodifferential o hpl α₂) =
      mextDeriv (roughCodifferential o hpl α₁) + mextDeriv (roughCodifferential o hpl α₂) :=
    funext fun x ↦ mextDeriv_add
      ((roughCodifferential o hpl α₁).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (hc1.contMDiff.mdifferentiable one_ne_zero x))
      ((roughCodifferential o hpl α₂).differentiableWithinAt_range_inChartAt_of_mdifferentiableAt
        (hc2.contMDiff.mdifferentiable one_ne_zero x))
  rw [roughHodgeLaplacian, roughHodgeLaplacian, roughHodgeLaplacian, hda,
    roughCodifferential_add o _ hd1 hd2, roughCodifferential_add o hpl h1' h2', hdc]
  abel

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem roughHodgeLaplacian_smul {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + (l + 1) = m) (c : ℝ) (α : RoughForm I M ℝ (p + 1)) :
    roughHodgeLaplacian o hpl (c • α) = c • roughHodgeLaplacian o hpl α := by
  simp only [roughHodgeLaplacian, mextDeriv_smul, roughCodifferential_smul, smul_add]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeStar_roughCodifferential {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + 1 + l = m) (hpl' : p + (l + 1) = m) (β : RoughForm I M ℝ (p + 1)) :
    RoughForm.hodgeStar o hpl' (roughCodifferential o hpl β) =
      (-1 : ℝ) ^ (p + 1) • mextDeriv (RoughForm.hodgeStar o hpl β) := by
  rw [roughCodifferential, map_smul, RoughForm.hodgeStar_hodgeStar, smul_smul]
  congr 1
  rw [← pow_add]
  have hev : Even (m * (p + 2) + 1 + (l + 1) * p + (p + 1)) := by
    subst hpl; simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]; tauto
  have h1 : (-1 : ℝ) ^ (m * (p + 2) + 1 + (l + 1) * p) * (-1 : ℝ) ^ (p + 1) = 1 := by
    rw [← pow_add]; exact hev.neg_one_pow
  have h2 : ((-1 : ℝ) ^ (p + 1)) * (-1 : ℝ) ^ (p + 1) = 1 := by
    rw [← pow_add, ← two_mul]; exact (even_two_mul _).neg_one_pow
  linear_combination (-1 : ℝ) ^ (p + 1) * h1 -
    (-1 : ℝ) ^ (m * (p + 2) + 1 + (l + 1) * p) * h2

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem hodgeStar_mextDeriv_rough {m p l : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hpl : p + (l + 1) = m) (hlp : l + 1 + p = m) (hpl' : p + 1 + l = m)
    (α : RoughForm I M ℝ p) :
    RoughForm.hodgeStar o hpl' (mextDeriv α) =
      (-1 : ℝ) ^ (p + 1) • roughCodifferential o hlp (RoughForm.hodgeStar o hpl α) := by
  rw [roughCodifferential, RoughForm.hodgeStar_hodgeStar, mextDeriv_smul, map_smul,
    smul_smul, smul_smul]
  have hsign : (-1 : ℝ) ^ (p + 1) * (-1 : ℝ) ^ (m * (l + 2) + 1) *
      (-1 : ℝ) ^ (p * (l + 1)) = 1 := by
    subst hpl; rw [← pow_add, ← pow_add]
    refine Even.neg_one_pow ?_; simp only [Nat.even_add, Nat.even_mul, Nat.even_add_one]; tauto
  rw [hsign, one_smul]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Hodge star commutes with `roughHodgeLaplacian` on middle-degree `2k`-forms. -/
theorem hodgeStar_roughHodgeLaplacian {k : ℕ} (hk : 1 ≤ k)
    (o : Manifold.Orientation I M (Fin (4 * k)))
    (α : RoughForm I M ℝ (2 * k)) :
    RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k)
        (cast (by congr 1; omega)
          (roughHodgeLaplacian o (p := 2 * k - 1) (l := 2 * k - 1) (by omega)
            (cast (by congr 1; omega) α))) =
      cast (by congr 1; omega)
        (roughHodgeLaplacian o (p := 2 * k - 1) (l := 2 * k - 1) (by omega)
          (cast (by congr 1; omega)
            (RoughForm.hodgeStar o (by omega : 2 * k + 2 * k = 4 * k) α))) := by
  have haux : ∀ {d r : ℕ} (hd : d = r + 1) (hdd : d + d = 4 * k)
      (hrr : r + 1 + (r + 1) = 4 * k) (β : RoughForm I M ℝ d),
      RoughForm.hodgeStar o hdd
          (cast (by rw [hd]) (roughHodgeLaplacian o hrr (cast (by rw [hd]) β))) =
        cast (by rw [hd])
          (roughHodgeLaplacian o hrr (cast (by rw [hd]) (RoughForm.hodgeStar o hdd β))) := by
    intro d r hd; subst hd; intro hdd hrr β; simp only [cast_eq]
    have hsq : (-1 : ℝ) ^ (r + 2) * (-1 : ℝ) ^ (r + 2) = 1 := by rw [← mul_pow]; norm_num
    have hsq' : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1) = 1 := by rw [← mul_pow]; norm_num
    rw [roughHodgeLaplacian, roughHodgeLaplacian, map_add,
      hodgeStar_roughCodifferential o (by omega : r + 1 + 1 + r = 4 * k) hdd,
      hodgeStar_mextDeriv_rough o hdd hdd (by omega : r + 1 + 1 + r = 4 * k) β,
      mextDeriv_smul, smul_smul, hsq, one_smul,
      hodgeStar_mextDeriv_rough o (by omega : r + (r + 1 + 1) = 4 * k)
        (by omega : r + 1 + 1 + r = 4 * k) hdd,
      hodgeStar_roughCodifferential o hdd (by omega : r + (r + 1 + 1) = 4 * k) β,
      roughCodifferential_smul, smul_smul, hsq', one_smul]
    exact add_comm _ _
  exact haux (by omega : 2 * k = 2 * k - 1 + 1) _ _ α

/-- **Rough Green's formula** for `C^1` forms `α` (degree `p`) and `β` (degree `p + 1`):
`d(α ∧ ⋆β) = ⟨dα, β⟩ vol - ⟨α, d*β⟩ vol`. -/
theorem mextDeriv_wedge_hodgeStar_rough {p l : ℕ}
    (o : Manifold.Orientation I M (Fin (p + l + 1)))
    {α : RoughForm I M ℝ p} {β : RoughForm I M ℝ (p + 1)}
    (hα : IsSmoothForm I 1 α) (hβ : IsSmoothForm I 1 β) :
    mextDeriv (α.wedge (RoughForm.hodgeStar o (add_right_comm p 1 l) β)) =
      (fun x ↦ alternatingFormInner (TangentSpace I x) (p + 1) (mextDeriv α x) (β x) •
        riemannianVolumeForm o x) -
      fun x ↦ alternatingFormInner (TangentSpace I x) p (α x)
        (roughCodifferential o (add_right_comm p 1 l) β x) • riemannianVolumeForm o x := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hpl' : p + (l + 1) = p + l + 1 := (add_assoc p l 1).symm
  have hdβ : mextDeriv (RoughForm.hodgeStar o (add_right_comm p 1 l) β) =
      (-1 : ℝ) ^ (p + 1) •
        RoughForm.hodgeStar o hpl' (roughCodifferential o (add_right_comm p 1 l) β) := by
    rw [hodgeStar_roughCodifferential o _ hpl', smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ (p + 1) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨p, by ring⟩
  have hβstar : IsSmoothForm I 1 (RoughForm.hodgeStar o (add_right_comm p 1 l) β) :=
    hβ.hodgeStar o _
  funext x; ext v
  rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
    mextDeriv_wedge ((hα.contMDiff.mdifferentiable one_ne_zero) x)
      ((hβstar.contMDiff.mdifferentiable one_ne_zero) x) v,
    hdβ, RoughForm.wedge_smul_right]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    RoughForm.wedge_def, RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def,
    RoughForm.wedge_hodgeStar_apply, smul_eq_mul, Function.comp_def,
    finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  linear_combination (alternatingFormInner (TangentSpace I x) p (α x)
    (roughCodifferential o _ β x) * riemannianVolumeForm o x v) * hsign

/-- **Rough formal adjoint identity** on a closed oriented boundaryless Riemannian manifold:
`∫ ⟨dα, β⟩ dV = ∫ ⟨α, d*β⟩ dV` for `C^1` rough forms `α, β`. -/
theorem integral_inner_mextDeriv_eq_inner_roughCodifferential
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m p l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + l = m)
    {α : RoughForm I M ℝ p} {β : RoughForm I M ℝ (p + 1)}
    (hα : IsSmoothForm I 1 α) (hβ : IsSmoothForm I 1 β) :
    ∫ x, alternatingFormInner (TangentSpace I x) (p + 1) (mextDeriv α x) (β x)
        ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) p (α x) (roughCodifferential o hpl β x)
        ∂riemannianVolume I M := by
  obtain rfl : m = p + l + 1 := by omega
  let _ : NeZero (p + l + 1) := ⟨by omega⟩
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hdα : IsSmoothForm I 0 (mextDeriv α) := isSmoothForm_mextDeriv hα (by simp)
  have hδβ : IsSmoothForm I 0 (roughCodifferential o hpl β) :=
    isSmoothForm_roughCodifferential (n := 0) o hpl hβ
  have hc1 := continuous_alternatingFormInner hdα (hβ.of_le (by simp))
  have hc2 := continuous_alternatingFormInner (hα.of_le (by simp)) hδβ
  rw [← integralTopForm_smul_riemannianVolumeForm_eq o hc1,
    ← integralTopForm_smul_riemannianVolumeForm_eq o hc2]
  have hwedge : IsSmoothForm I 1 (α.wedge (RoughForm.hodgeStar o (add_right_comm p 1 l) β)) :=
    hα.wedge (hβ.hodgeStar o _)
  have hdwedge : IsSmoothForm I 0
      (mextDeriv (α.wedge (RoughForm.hodgeStar o (add_right_comm p 1 l) β))) :=
    isSmoothForm_mextDeriv hwedge (by simp)
  have hvol0 : IsSmoothForm I 0 (riemannianVolumeForm o) :=
    isSmoothForm_riemannianVolumeForm (n := 0) o
  have hterm2 : IsSmoothForm I 0
      (fun x ↦ alternatingFormInner (TangentSpace I x) p (α x)
        (roughCodifferential o (add_right_comm p 1 l) β x) • riemannianVolumeForm o x) :=
    hvol0.fun_smul (contMDiff_zero_iff.mpr hc2)
  have hgreen := sub_eq_iff_eq_add.mp (mextDeriv_wedge_hodgeStar_rough o hα hβ).symm
  rw [hgreen,
    integralTopForm_add o hdwedge hterm2
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _))
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _)),
    integralTopForm_mextDeriv_eq_zero o hwedge
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _)),
    zero_add]

/-- **Rough Dirichlet pairing** for `C^2` forms on a closed oriented boundaryless Riemannian
manifold: `∫ ⟨Δα, β⟩ dV = ∫ ⟨dα, dβ⟩ dV + ∫ ⟨d*α, d*β⟩ dV`. -/
theorem integral_inner_roughHodgeLaplacian_eq_dirichlet
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m p l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + (l + 1) = m)
    {α β : RoughForm I M ℝ (p + 1)} (hα : IsSmoothForm I 2 α) (hβ : IsSmoothForm I 2 β) :
    ∫ x, alternatingFormInner (TangentSpace I x) (p + 1)
        (roughHodgeLaplacian o hpl α x) (β x) ∂riemannianVolume I M =
      (∫ x, alternatingFormInner (TangentSpace I x) (p + 1 + 1)
        (mextDeriv α x) (mextDeriv β x) ∂riemannianVolume I M) +
      (∫ x, alternatingFormInner (TangentSpace I x) p
        (roughCodifferential o hpl α x) (roughCodifferential o hpl β x)
          ∂riemannianVolume I M) := by
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hfin : IsFiniteMeasure (riemannianVolume I M) := ⟨isCompact_univ.measure_lt_top⟩
  have hdα1 : IsSmoothForm I 1 (mextDeriv α) := isSmoothForm_mextDeriv hα (by norm_num)
  have hδdα0 := isSmoothForm_roughCodifferential (n := 0) o (by omega : p + 1 + 1 + l = m) hdα1
  have hδα1 := isSmoothForm_roughCodifferential (n := 1) o hpl hα
  have hdδα0 : IsSmoothForm I 0 (mextDeriv (roughCodifferential o hpl α)) :=
    isSmoothForm_mextDeriv hδα1 (by simp)
  have hint1 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) (p + 1)
      (roughCodifferential o (by omega : p + 1 + 1 + l = m) (mextDeriv α) x) (β x))
      (riemannianVolume I M) :=
    (continuous_alternatingFormInner hδdα0 (hβ.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x ↦ alternatingFormInner (TangentSpace I x) (p + 1)
      (mextDeriv (roughCodifferential o hpl α) x) (β x)) (riemannianVolume I M) :=
    (continuous_alternatingFormInner hdδα0 (hβ.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (fun x ↦ alternatingFormInner (TangentSpace I x) (p + 1)
      (roughHodgeLaplacian o hpl α x) (β x)) = fun x ↦
        alternatingFormInner (TangentSpace I x) (p + 1)
          (roughCodifferential o (by omega : p + 1 + 1 + l = m) (mextDeriv α) x) (β x) +
        alternatingFormInner (TangentSpace I x) (p + 1)
          (mextDeriv (roughCodifferential o hpl α) x) (β x) from
      funext fun x ↦ by rw [roughHodgeLaplacian, Pi.add_apply, LinearMap.map_add₂],
    integral_add hint1 hint2]
  congr 1
  · simp_rw [alternatingFormInner_comm _ (β _)]
    rw [← integral_inner_mextDeriv_eq_inner_roughCodifferential o _
      (hβ.of_le (by norm_num)) hdα1]
    simp_rw [alternatingFormInner_comm (mextDeriv β _)]
  · exact integral_inner_mextDeriv_eq_inner_roughCodifferential o hpl hδα1
      (hβ.of_le (by norm_num))

/-- Symmetry of `roughHodgeLaplacian` on `C^2` forms: `∫ ⟨Δα, β⟩ = ∫ ⟨α, Δβ⟩`. -/
theorem integral_inner_roughHodgeLaplacian_comm
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m p l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + (l + 1) = m)
    {α β : RoughForm I M ℝ (p + 1)} (hα : IsSmoothForm I 2 α) (hβ : IsSmoothForm I 2 β) :
    ∫ x, alternatingFormInner (TangentSpace I x) (p + 1)
        (roughHodgeLaplacian o hpl α x) (β x) ∂riemannianVolume I M =
      ∫ x, alternatingFormInner (TangentSpace I x) (p + 1)
        (α x) (roughHodgeLaplacian o hpl β x) ∂riemannianVolume I M := by
  rw [integral_inner_roughHodgeLaplacian_eq_dirichlet o hpl hα hβ]
  simp_rw [alternatingFormInner_comm (α _)]
  rw [integral_inner_roughHodgeLaplacian_eq_dirichlet o hpl hβ hα]
  congr 1 <;> simp_rw [alternatingFormInner_comm]

/-- **Nonnegativity of `roughHodgeLaplacian`** on `C^2` forms: `0 ≤ ∫ ⟨Δα, α⟩ dV`. -/
theorem integral_inner_roughHodgeLaplacian_self_nonneg
    [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m p l : ℕ} (o : Manifold.Orientation I M (Fin m)) (hpl : p + 1 + (l + 1) = m)
    {α : RoughForm I M ℝ (p + 1)} (hα : IsSmoothForm I 2 α) :
    0 ≤ ∫ x, alternatingFormInner (TangentSpace I x) (p + 1)
        (roughHodgeLaplacian o hpl α x) (α x) ∂riemannianVolume I M := by
  rw [integral_inner_roughHodgeLaplacian_eq_dirichlet o hpl hα hα]
  exact add_nonneg (integral_nonneg fun _ ↦ alternatingFormInner_self_nonneg _)
    (integral_nonneg fun _ ↦ alternatingFormInner_self_nonneg _)

/-- **Definiteness of the Riemannian `L²` norm** on continuous `p`-forms:
if `∫ ⟨α, α⟩ dV = 0`, then `α = 0`. -/
theorem eq_zero_of_integral_alternatingFormInner_self_eq_zero
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {m p : ℕ} [NeZero m] (o : Manifold.Orientation I M (Fin m))
    {α : RoughForm I M ℝ p} (hα : IsSmoothForm I 0 α)
    (h0 : ∫ x, alternatingFormInner (TangentSpace I x) p (α x) (α x)
      ∂riemannianVolume I M = 0) : α = 0 := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hcont := continuous_alternatingFormInner hα hα
  rw [← integralTopForm_smul_riemannianVolumeForm_eq o hcont] at h0
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, α x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hpos : 0 < alternatingFormInner (TangentSpace I x₀) p (α x₀) (α x₀) :=
    lt_of_le_of_ne (alternatingFormInner_self_nonneg _)
      (Ne.symm (mt alternatingFormInner_self_eq_zero.mp hx₀))
  have htop_pos : 0 < integralTopForm o
      (fun x ↦ alternatingFormInner (TangentSpace I x) p (α x) (α x) •
        riemannianVolumeForm o x) := by
    have hsm := (isSmoothForm_riemannianVolumeForm (n := 0) o).fun_smul
      (contMDiff_zero_iff.mpr hcont)
    refine integralTopForm_pos o hsm
      (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (subset_univ _))
      (fun x c hc ↦ by
        let _ := o.fact_finrank_tangentSpace x
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, riemannianVolumeForm_apply]
        exact mul_nonneg (alternatingFormInner_self_nonneg _)
          (Orientation.volumeForm_apply_pos_iff.mpr hc).le)
      ⟨x₀, by
        let _ := o.fact_finrank_tangentSpace x₀
        let b := (stdOrthonormalBasis ℝ (TangentSpace I x₀)).toBasis.reindex
          (finCongr (o.fact_finrank_tangentSpace x₀).out)
        refine ⟨b.adjustToOrientation (o.orientationAt x₀), b.orientation_adjustToOrientation _, ?_⟩
        rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, riemannianVolumeForm_apply]
        exact mul_pos hpos (Orientation.volumeForm_apply_pos_iff.mpr
          (b.orientation_adjustToOrientation _))⟩
  linarith

end RoughHodgeLaplacian
end TauCeti
end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Topology.Algebra.Module.Trace

/-!
# The Cheng–Yau Self-Adjoint Operator and Bochner Identity for Codazzi Tensors

This module develops the intrinsic calculus of smooth $(1, 1)$-tensor (tangent endomorphism) fields
on smooth Riemannian manifolds, the Cheng–Yau second-order differential operator $\square_\Phi$,
its formal self-adjointness when $\Phi$ is symmetric and divergence-free, and the Cheng–Yau
Bochner-type identity for symmetric Codazzi endomorphism fields.

Let $(M, g)$ be a smooth Riemannian manifold modelled on a finite-dimensional real normed space
$E$, with Levi–Civita connection $\nabla$ and Laplace–Beltrami operator
$\Delta = \mathrm{div} \circ \mathrm{grad} = \mathrm{tr}_g(\mathrm{Hess})$
(`TauCeti.Manifold.laplaceBeltrami`). For a smooth $(1, 1)$-tensor field $S$ on $M$, we consider:

* The induced Levi–Civita covariant derivative $\nabla S$ (`Riemannian.endoCovDeriv`), the
  symmetry predicate (`Riemannian.IsSymmetricEndo`), and the Codazzi condition
  $(\nabla_u S) v = (\nabla_v S) u$ (`Riemannian.IsCodazziEndo`).
* The pointwise Hilbert–Schmidt inner product $\langle S_1, S_2 \rangle$, squared norm $|S|^2$,
  covariant-derivative squared norm $|\nabla S|^2$, trace $\mathrm{tr}(S)$, and divergence
  $\mathrm{div}(S) = \sum_i (\nabla_{e_i} S) e_i$, together with basis-independence, smoothness,
  the product rule $\mathrm{div}(g S) = g\,\mathrm{div}(S) + S(\mathrm{grad}\,g)$, and the Codazzi
  divergence identity $\mathrm{div}(S) = \mathrm{grad}(\mathrm{tr}\,S)$.
* The Cheng–Yau operator $\square_\Phi \alpha = \langle \Phi, \mathrm{Hess}\,\alpha \rangle$
  (`Riemannian.chengYauOp`), satisfying
  $\mathrm{div}(\Phi(\mathrm{grad}\,\alpha)) =
    \langle \mathrm{div}\,\Phi, \mathrm{grad}\,\alpha \rangle + \square_\Phi \alpha$.
  On a compact boundaryless Hausdorff Riemannian manifold, a smooth symmetric divergence-free
  endomorphism field $\Phi$ makes $\square_\Phi$ formally self-adjoint with respect to the
  Riemannian volume measure.
* The Cheng–Yau Bochner-type identity for a smooth symmetric Codazzi endomorphism field $S$: in any
  orthonormal eigenbasis $\{b_i\}$ of $S_x$ with eigenvalues $\{\mu_i\}$,
  $$
    \frac{1}{2}\,\Delta |S|^2(x)
    = |\nabla S|^2(x) + \square_S(\mathrm{tr}\,S)(x)
      + \frac{1}{2} \sum_{i, j} \langle R_x(b_i, b_j) b_j, b_i \rangle (\mu_i - \mu_j)^2,
  $$
  where the curvature sum is nonnegative whenever all sectional curvatures at $x$ are nonnegative.

## Main declarations

* `Riemannian.IsSmoothEndo`, `Riemannian.IsSymmetricEndo`, `Riemannian.endoCovDeriv`,
  `Riemannian.IsCodazziEndo`: smoothness, symmetry, induced Levi–Civita derivative, and Codazzi
  property for $(1, 1)$-tensor fields.
* `Riemannian.hilbertSchmidtInner`, `Riemannian.hilbertSchmidtNormSq`,
  `Riemannian.covDerivNormSq`, `Riemannian.endoTrace`: Hilbert–Schmidt pairing, squared norms,
  trace, basis-independence, and smoothness.
* `Riemannian.endoDiv`, `Riemannian.endoDiv_eq_sum`, `Riemannian.contMDiff_endoDiv`,
  `Riemannian.endoDiv_smul_fun`, `Riemannian.endoDiv_eq_mgradient_endoTrace_of_isCodazziEndo`,
  `Riemannian.divergence_apply_mgradient`: divergence of an endomorphism field and its Codazzi
  and gradient-contraction identities.
* `Riemannian.chengYauOp`, `Riemannian.chengYauOp_eq_sum`,
  `Riemannian.chengYauOp_eq_sum_inner`, `Riemannian.chengYauOp_smul_fun`,
  `Riemannian.chengYauOp_id`, `Riemannian.integral_chengYauOp_eq_zero`,
  `Riemannian.integral_mul_chengYauOp_eq`: the Cheng–Yau operator and its integral
  self-adjointness.
* `Riemannian.exists_eigenbasis_of_isSymmetricEndo`, `Riemannian.chengYau_bochner_identity`,
  `Riemannian.nonneg_curvature_sum_of_sectionalCurvature_nonneg`: spectral eigenbasis existence,
  the Cheng–Yau Bochner identity, and nonnegativity of the curvature term under nonnegative
  sectional curvature.
* `Riemannian.isSmoothEndo_id`, `Riemannian.isSymmetricEndo_id`, `Riemannian.isCodazziEndo_id`,
  `Riemannian.endoDiv_id`, `Riemannian.witness_id_euclidean`: concrete non-vacuity witnesses for
  the identity endomorphism field and Euclidean space.

## References

* S.-Y. Cheng and S.-T. Yau, *Hypersurfaces with constant scalar curvature*, Math. Ann. 225
  (1977), 195–204.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapters 4
  and 7.
-/

noncomputable section
public section

open Bundle CovariantDerivative FiberBundle MeasureTheory Riemannian.Tensor
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Riemannian

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smoothness of a $(1, 1)$-tensor (tangent endomorphism) field on `(M, I)`, phrased as
smoothness of its section of the native Hom bundle `Hom(TM, TM)`. -/
def IsSmoothEndo (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S x))

theorem isSmoothEndo_def (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsSmoothEndo I S ↔
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S x)) := by
  rw [IsSmoothEndo]

/-- Symmetry (pointwise self-adjointness) of a $(1, 1)$-tensor field with respect to the
Riemannian metric on the tangent bundle. -/
def IsSymmetricEndo {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), inner ℝ (S x u) v = inner ℝ u (S x v)

@[simp]
theorem isSymmetricEndo_iff {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsSymmetricEndo S ↔
      ∀ (x : M) (u v : TangentSpace I x), inner ℝ (S x u) v = inner ℝ u (S x v) := by
  rw [IsSymmetricEndo]

/-- The pointwise trace `tr(S)(x)` of a $(1, 1)$-tensor field `S`. -/
def endoTrace (I : ModelWithCorners ℝ E H)
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x) (S x).toLinearMap

theorem endoTrace_def (I : ModelWithCorners ℝ E H)
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    endoTrace I S x = LinearMap.trace ℝ (TangentSpace I x) (S x).toLinearMap := by rw [endoTrace]

variable [FiniteDimensional ℝ E]

/-- The induced Levi–Civita covariant derivative `∇S` of a $(1, 1)$-tensor field `S`, evaluated
at a point `x : M` as a continuous bilinear operator `T_x M →L[ℝ] T_x M →L[ℝ] T_x M`. -/
def endoCovDeriv (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (leviCivitaConnection I M).hom (leviCivitaConnection I M) S x

theorem endoCovDeriv_def (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    endoCovDeriv I S x =
      (leviCivitaConnection I M).hom (leviCivitaConnection I M) S x := by rw [endoCovDeriv]

/-- The Codazzi condition for a $(1, 1)$-tensor field `S`: `(∇_u S) v = (∇_v S) u` at every point
`x : M` and for all tangent vectors `u, v ∈ T_x M`. -/
def IsCodazziEndo (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x), endoCovDeriv I S x u v = endoCovDeriv I S x v u

@[simp]
theorem isCodazziEndo_iff (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :
    IsCodazziEndo I S ↔
      ∀ (x : M) (u v : TangentSpace I x), endoCovDeriv I S x u v = endoCovDeriv I S x v u := by
  rw [IsCodazziEndo]

/-- The pointwise Hilbert–Schmidt inner product `⟪S₁, S₂⟫_x = ∑_i ⟪S₁ e_i, S₂ e_i⟫` of two
$(1, 1)$-tensor fields at `x : M`. -/
def hilbertSchmidtInner (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S₁ S₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) : ℝ :=
  ∑ i, inner ℝ (S₁ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
    (S₂ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))

theorem hilbertSchmidtInner_def (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S₁ S₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    hilbertSchmidtInner I S₁ S₂ x =
      ∑ i, inner ℝ (S₁ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (S₂ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) := by rw [hilbertSchmidtInner]

/-- The pointwise squared Hilbert–Schmidt norm `|S|²(x) = ⟪S, S⟫_x` of a $(1, 1)$-tensor field. -/
def hilbertSchmidtNormSq (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) : ℝ :=
  hilbertSchmidtInner I S S x

theorem hilbertSchmidtNormSq_def (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    hilbertSchmidtNormSq I S x = hilbertSchmidtInner I S S x := by rw [hilbertSchmidtNormSq]

/-- The pointwise squared Hilbert–Schmidt norm `|∇S|²(x) = ∑_{i, j} ‖(∇_{e_i} S) e_j‖²` of the
covariant derivative of a $(1, 1)$-tensor field `S`. -/
def covDerivNormSq (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) : ℝ :=
  ∑ i, ∑ j, ‖endoCovDeriv I S x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2

theorem covDerivNormSq_def (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    covDerivNormSq I S x =
      ∑ i, ∑ j, ‖endoCovDeriv I S x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) j)‖ ^ 2 := by rw [covDerivNormSq]

/-- The Riemannian divergence `div(S)(x) = ∑_i (∇_{e_i} S) e_i` of a $(1, 1)$-tensor field `S`. -/
def endoDiv (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) : TangentSpace I x :=
  ∑ i, endoCovDeriv I S x
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

theorem endoDiv_def (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    endoDiv I S x =
      ∑ i, endoCovDeriv I S x
        (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by rw [endoDiv]

/-- The Cheng–Yau second-order differential operator
`□_Φ α (x) = ∑_i Hess α (Φ e_i, e_i) = ⟨Φ, Hess α⟩_x` associated to a $(1, 1)$-tensor field `Φ`. -/
def chengYauOp (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (α : M → ℝ) (x : M) : ℝ :=
  ∑ i, hessian I α x
    (Φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
    (stdOrthonormalBasis ℝ (TangentSpace I x) i)

theorem chengYauOp_def (I : ModelWithCorners ℝ E H) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (α : M → ℝ) (x : M) :
    chengYauOp I Φ α x =
      ∑ i, hessian I α x
        (Φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i))
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) := by rw [chengYauOp]

end BasicDefs

section PointwiseAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In any orthonormal basis, `tr(S)(x) = ∑_i ⟪S x (b i), b i⟫`. -/
theorem endoTrace_eq_sum [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    endoTrace I S x = ∑ i, inner ℝ (S x (b i)) (b i) := by
  rw [endoTrace_def, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm]
  rfl

variable [FiniteDimensional ℝ E]

/-- Helper: contracting a bilinear map into any real vector space against an orthonormal basis is
independent of the orthonormal basis. -/
private theorem sum_bilin_orthonormalBasis_eq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) :
    ∑ i, B (b₁ i) (b₁ i) = ∑ j, B (b₂ j) (b₂ j) := by
  have h1 : ∑ i, B (b₁ i) (b₁ i) =
      ∑ i, ∑ j, (inner ℝ (b₂ j) (b₁ i)) • B (b₂ j) (b₁ i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp := congrArg (fun v ↦ B v (b₁ i)) (b₂.sum_repr' (b₁ i)).symm
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] using hexp
  have h2 : ∑ i, ∑ j, (inner ℝ (b₂ j) (b₁ i)) • B (b₂ j) (b₁ i) =
      ∑ j, ∑ i, (inner ℝ (b₁ i) (b₂ j)) • B (b₂ j) (b₁ i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp := congrArg (fun v ↦ B (b₂ j) v) (b₁.sum_repr' (b₂ j)).symm
  simpa only [map_sum, map_smul] using hexp.symm

/-- Helper: the bilinear contraction equals the sum over a chart local frame and its metric-dual
frame, using `sum_inner_chartDualFrame_smul`. -/
private theorem sum_bilin_eq_sum_chartDualFrame
    [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ι : Type*} [Fintype ι] {α y : M} (hy : y ∈ (chartAt H α).source)
    (b : OrthonormalBasis ι ℝ (TangentSpace I y))
    (B : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] W) :
    ∑ i, B (b i) (b i) =
      ∑ k, B (chartLocalFrame (I := I) α k y) (chartDualFrame (I := I) α k y) := by
  set F := chartLocalFrame (I := I) α
  set D := chartDualFrame (I := I) α
  have h1 : ∑ i, B (b i) (b i) =
      ∑ i, ∑ k, inner ℝ (D k y) (b i) • B (F k y) (b i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp := congrArg (fun v ↦ B v (b i))
      (sum_inner_chartDualFrame_smul (I := I) α hy (b i)).1.symm
    simpa only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, F, D] using hexp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp := congrArg (fun v ↦ B (F k y) v) (b.sum_repr' (D k y)).symm
  simpa only [map_sum, map_smul, real_inner_comm (b _)] using hexp.symm

/-- Helper: in any finite-dimensional real inner product space, `∑ i, ⟪A (b i), B (b i)⟫` equals
`tr(A† ∘ B)`. -/
private theorem sum_inner_apply_eq_trace_adjoint_comp {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (A B : V →L[ℝ] V) :
    ∑ i, inner ℝ (A (b i)) (B (b i)) =
      LinearMap.trace ℝ V ((ContinuousLinearMap.adjoint A).comp B).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (A (b i)) (B (b i)) =
    inner ℝ (b i) ((ContinuousLinearMap.adjoint A) (B (b i)))
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- The Hilbert–Schmidt inner product is independent of the choice of orthonormal basis. -/
theorem hilbertSchmidtInner_eq_sum [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S₁ S₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hilbertSchmidtInner I S₁ S₂ x = ∑ i, inner ℝ (S₁ x (b i)) (S₂ x (b i)) := by
  rw [hilbertSchmidtInner_def, sum_inner_apply_eq_trace_adjoint_comp,
    ← sum_inner_apply_eq_trace_adjoint_comp b]

/-- When `S₁` is symmetric, the Hilbert–Schmidt inner product equals `tr(S₁ ∘ S₂)`. -/
theorem hilbertSchmidtInner_eq_trace_comp [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S₁ S₂ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS₁ : IsSymmetricEndo S₁) (x : M) :
    hilbertSchmidtInner I S₁ S₂ x =
      LinearMap.trace ℝ (TangentSpace I x) ((S₁ x).comp (S₂ x)).toLinearMap := by
  rw [hilbertSchmidtInner_def, sum_inner_apply_eq_trace_adjoint_comp]
  have hadj : ContinuousLinearMap.adjoint (S₁ x) = S₁ x := by
    ext v
    apply ext_inner_left ℝ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hS₁ x u v
  rw [hadj]

/-- In any orthonormal basis, `|S|²(x) = ∑_i ‖S x (b i)‖²`. -/
theorem hilbertSchmidtNormSq_eq_sum [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hilbertSchmidtNormSq I S x = ∑ i, ‖S x (b i)‖ ^ 2 := by
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_eq_sum S S x b]
  refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq _

/-- In any orthonormal basis, `|S|²(x) = ∑_{i, j} ⟪S x (b i), b j⟫²`. -/
theorem hilbertSchmidtNormSq_eq_sum_inner [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    hilbertSchmidtNormSq I S x = ∑ i, ∑ j, (inner ℝ (S x (b i)) (b j)) ^ 2 := by
  rw [hilbertSchmidtNormSq_eq_sum S x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← b.sum_sq_inner_right (S x (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]

/-- The squared Hilbert–Schmidt norm is nonnegative. -/
theorem hilbertSchmidtNormSq_nonneg [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    0 ≤ hilbertSchmidtNormSq I S x := by
  rw [hilbertSchmidtNormSq_eq_sum S x (stdOrthonormalBasis ℝ (TangentSpace I x))]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- For a symmetric endomorphism field `S`, `|S|²(x) = tr(S_x ∘ S_x)`. -/
theorem hilbertSchmidtNormSq_eq_trace_comp [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSymmetricEndo S) (x : M) :
    hilbertSchmidtNormSq I S x =
      LinearMap.trace ℝ (TangentSpace I x) ((S x).comp (S x)).toLinearMap :=
  hilbertSchmidtInner_eq_trace_comp hS x

/-- Helper: `∑ i, ‖T (b₁ i)‖ ^ 2 = ∑ j, ‖T (b₂ j)‖ ^ 2` for any two orthonormal bases. -/
private theorem sum_norm_sq_orthonormalBasis_eq {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℝ V) (b₂ : OrthonormalBasis ι₂ ℝ V) (T : V →L[ℝ] W) :
    ∑ i, ‖T (b₁ i)‖ ^ 2 = ∑ j, ‖T (b₂ j)‖ ^ 2 := by
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (T u) (T v))
      (fun u₁ u₂ v ↦ by simp [map_add, inner_add_left])
      (fun c u v ↦ by simp [map_smul, real_inner_smul_left])
      (fun u v₁ v₂ ↦ by simp [map_add, inner_add_right])
      (fun c u v ↦ by simp [map_smul, real_inner_smul_right])
  have h := sum_bilin_orthonormalBasis_eq b₁ b₂ B
  simpa only [B, LinearMap.mk₂_apply, real_inner_self_eq_norm_sq] using h

/-- The squared norm `|∇S|²(x)` is independent of the orthonormal basis. -/
theorem covDerivNormSq_eq_sum [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    covDerivNormSq I S x = ∑ i, ∑ j, ‖endoCovDeriv I S x (b i) (b j)‖ ^ 2 := by
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [covDerivNormSq_def]
  have hinner : ∀ u : TangentSpace I x,
      ∑ j, ‖endoCovDeriv I S x u (b₀ j)‖ ^ 2 = ∑ j, ‖endoCovDeriv I S x u (b j)‖ ^ 2 :=
    fun u ↦ sum_norm_sq_orthonormalBasis_eq b₀ b (endoCovDeriv I S x u)
  have houter : ∀ v : TangentSpace I x,
      ∑ i, ‖endoCovDeriv I S x (b₀ i) v‖ ^ 2 = ∑ i, ‖endoCovDeriv I S x (b i) v‖ ^ 2 :=
    fun v ↦ sum_norm_sq_orthonormalBasis_eq b₀ b ((endoCovDeriv I S x).flip v)
  calc
    ∑ i, ∑ j, ‖endoCovDeriv I S x (b₀ i) (b₀ j)‖ ^ 2
      = ∑ i, ∑ j, ‖endoCovDeriv I S x (b₀ i) (b j)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hinner (b₀ i)
    _ = ∑ j, ∑ i, ‖endoCovDeriv I S x (b₀ i) (b j)‖ ^ 2 := Finset.sum_comm
    _ = ∑ j, ∑ i, ‖endoCovDeriv I S x (b i) (b j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ houter (b j)
    _ = ∑ i, ∑ j, ‖endoCovDeriv I S x (b i) (b j)‖ ^ 2 := Finset.sum_comm

/-- The squared norm `|∇S|²(x)` is nonnegative. -/
theorem covDerivNormSq_nonneg [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    0 ≤ covDerivNormSq I S x := by
  rw [covDerivNormSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `|∇S|²(x) = 0` if and only if `(∇S)_x = 0`. -/
theorem covDerivNormSq_eq_zero_iff [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M) :
    covDerivNormSq I S x = 0 ↔ endoCovDeriv I S x = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  constructor
  · intro h0
    rw [covDerivNormSq_def, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at h0
    have hbij : ∀ i j, endoCovDeriv I S x (b i) (b j) = 0 := by
      intro i j
      have hi := h0 i (Finset.mem_univ i)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hi
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hi j (Finset.mem_univ j)))
    ext u v
    rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp [map_sum, map_smul, hbij]
  · intro h0
    simp [covDerivNormSq_def, h0]

/-- In any orthonormal basis, `div(S)(x) = ∑_i (∇_{b i} S) (b i)`. -/
theorem endoDiv_eq_sum [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    endoDiv I S x = ∑ i, endoCovDeriv I S x (b i) (b i) := by
  rw [endoDiv_def]
  exact sum_bilin_orthonormalBasis_eq (stdOrthonormalBasis ℝ (TangentSpace I x)) b
    (endoCovDeriv I S x).toLinearMap₁₂

/-- In any orthonormal basis, `□_Φ α (x) = ∑_i Hess α (Φ (b i), b i)`. -/
theorem chengYauOp_eq_sum [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) (α : M → ℝ) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    chengYauOp I Φ α x = ∑ i, hessian I α x (Φ x (b i)) (b i) := by
  rw [chengYauOp_def]
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ hessian I α x (Φ x u) v)
      (fun u₁ u₂ v ↦ by simp [map_add])
      (fun c u v ↦ by simp [map_smul])
      (fun u v₁ v₂ ↦ by simp)
      (fun c u v ↦ by simp)
  exact sum_bilin_orthonormalBasis_eq (stdOrthonormalBasis ℝ (TangentSpace I x)) b B

/-- In any orthonormal basis, `□_Φ α (x) = ∑_{i, j} ⟪Φ (b i), b j⟫ Hess α (b i, b j)` when `α`
is `C²` at `x` (so `Hess α` is symmetric). -/
theorem chengYauOp_eq_sum_inner [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι]
    (Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) {α : M → ℝ} {x : M}
    (hα : ContMDiffAt I 𝓘(ℝ) 2 α x)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    chengYauOp I Φ α x =
      ∑ i, ∑ j, inner ℝ (Φ x (b i)) (b j) * hessian I α x (b i) (b j) := by
  rw [chengYauOp_eq_sum Φ α x b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum : ∀ (s : Finset ι) (f : ι → TangentSpace I x) (w : TangentSpace I x),
      hessian I α x (∑ j ∈ s, f j) w = ∑ j ∈ s, hessian I α x (f j) w := by
    intro s f w
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hexp := congrArg (fun v ↦ hessian I α x v (b i)) (b.sum_repr' (Φ x (b i))).symm
  rw [hexp, hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessian_smul_left, real_inner_comm (b j), hessian_symm x hα (b j) (b i)]

/-- Scaling the endomorphism field by a function scales the Cheng–Yau operator pointwise. -/
@[simp]
theorem chengYauOp_smul_fun [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (g : M → ℝ) (Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x)
    (α : M → ℝ) (x : M) :
    chengYauOp I (fun y ↦ g y • Φ y) α x = g x * chengYauOp I Φ α x := by
  simp only [chengYauOp_def, smul_apply, hessian_smul_left, Finset.mul_sum]

/-- For the identity endomorphism field, the Cheng–Yau operator is the Laplace–Beltrami operator. -/
@[simp]
theorem chengYauOp_id [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (α : M → ℝ) (x : M) :
    chengYauOp I (fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) α x =
      laplaceBeltrami I α x := by
  rw [chengYauOp_def, laplaceBeltrami_eq_sum_hessian I α x
    (stdOrthonormalBasis ℝ (TangentSpace I x))]
  rfl

/-- Every pointwise symmetric $(1, 1)$-tensor admits an orthonormal eigenbasis of the tangent space
at `x : M`. -/
theorem exists_eigenbasis_of_isSymmetricEndo [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hS : IsSymmetricEndo S) (x : M) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ (TangentSpace I x))) ℝ (TangentSpace I x))
      (μ : Fin (Module.finrank ℝ (TangentSpace I x)) → ℝ),
      ∀ i, S x (b i) = μ i • b i := by
  have hsymm : (S x).toLinearMap.IsSymmetric := fun u v ↦ hS x u v
  refine ⟨hsymm.eigenvectorBasis rfl, hsymm.eigenvalues rfl, fun i ↦ ?_⟩
  exact hsymm.apply_eigenvectorBasis rfl i

end PointwiseAlgebra

section SmoothnessAndIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The identity $(1, 1)$-tensor field on any smooth manifold is smooth. -/
theorem isSmoothEndo_id :
    IsSmoothEndo I (fun y : M ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
  rw [isSmoothEndo_def]
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ContinuousLinearMap.id ℝ E) ?_
  intro a y ha _
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]
  exact (trivializationAt E (TangentSpace I) a).continuousLinearMapAt_symmL ha v

variable [FiniteDimensional ℝ E]

/-- Smoothness of the trace of a smooth $(1, 1)$-tensor field. -/
theorem contMDiff_endoTrace {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) :
    ContMDiff I 𝓘(ℝ) ∞ (endoTrace I S) := by
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have he : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) e.baseSet :=
    ((isSmoothEndo_def I S).mp hS).contMDiffOn
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ (fun y ↦ (eh ⟨y, S y⟩).2) e.baseSet := by
    rw [← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh])]
    exact he
  have ht : ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ TauCeti.traceCLM ℝ E ((eh ⟨y, S y⟩).2)) e.baseSet :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  have hEq : ∀ y ∈ e.baseSet, TauCeti.traceCLM ℝ E ((eh ⟨y, S y⟩).2) = endoTrace I S y := by
    intro y hy
    let L := e.continuousLinearEquivAt ℝ y hy
    have hconj : (eh ⟨y, S y⟩).2 =
        L.toContinuousLinearMap.comp ((S y).comp L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hy]
    rw [hconj, TauCeti.traceCLM_apply, endoTrace_def]
    have hcomp :
        (L.toContinuousLinearMap.comp ((S y).comp L.symm.toContinuousLinearMap)).toLinearMap =
          L.toLinearEquiv.conj (S y).toLinearMap := by ext v; rfl
    rw [hcomp, LinearMap.trace_conj']
  exact (ht.congr (fun y hy ↦ (hEq y hy).symm)).contMDiffAt
    (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Helper: at any point `x`, the trivialization base set is a neighbourhood of `x` on which both
the chart-local frame and its metric-dual frame are `C^∞` at `x`. -/
private lemma chartFrames_contMDiffAt (x : M) :
    (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x ∧
      (∀ k : Fin (Module.finrank ℝ E),
        CMDiffAt ∞ (T% (chartLocalFrame (I := I) x k)) x) ∧
      (∀ k : Fin (Module.finrank ℝ E),
        CMDiffAt ∞ (T% (chartDualFrame (I := I) x k)) x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hU : (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x :=
    (trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx
  exact ⟨hU, fun k ↦ (contMDiffOn_chartLocalFrame (n := ∞) x k).contMDiffAt hU,
    fun k ↦ contMDiffAt_chartDualFrame (n := ∞) x hx k⟩

/-- Smoothness of the squared Hilbert–Schmidt norm of a smooth $(1, 1)$-tensor field. -/
theorem contMDiff_hilbertSchmidtNormSq {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) :
    ContMDiff I 𝓘(ℝ) ∞ (hilbertSchmidtNormSq I S) := by
  have hS' := (isSmoothEndo_def I S).mp hS
  intro x
  obtain ⟨hU, hF, hD⟩ := chartFrames_contMDiffAt (I := I) x
  have hterm (k : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ inner ℝ (S y (chartLocalFrame (I := I) x k y))
          (S y (chartDualFrame (I := I) x k y))) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      ((hS' x).clm_bundle_apply (hF k)) ((hS' x).clm_bundle_apply (hD k))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, inner ℝ (S y (chartLocalFrame (I := I) x k y))
        (S y (chartDualFrame (I := I) x k y))) x :=
    ContMDiffAt.sum fun k _ ↦ hterm k
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  have hyc : y ∈ (chartAt H x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  rw [hilbertSchmidtNormSq_def, hilbertSchmidtInner_def]
  let B : TangentSpace I y →ₗ[ℝ] TangentSpace I y →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v ↦ inner ℝ (S y u) (S y v))
      (fun u₁ u₂ v ↦ by simp [map_add, inner_add_left])
      (fun c u v ↦ by simp [map_smul, real_inner_smul_left])
      (fun u v₁ v₂ ↦ by simp [map_add, inner_add_right])
      (fun c u v ↦ by simp [map_smul, real_inner_smul_right])
  exact sum_bilin_eq_sum_chartDualFrame hyc (stdOrthonormalBasis ℝ (TangentSpace I y)) B

/-- The covariant derivative of a smooth symmetric $(1, 1)$-tensor field is pointwise symmetric:
`⟪(∇_w S) u, v⟫ = ⟪u, (∇_w S) v⟫`. -/
private theorem inner_endoCovDeriv_comm
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hsymm : IsSymmetricEndo S)
    (x : M) (w u v : TangentSpace I x) :
    inner ℝ (endoCovDeriv I S x w u) v = inner ℝ u (endoCovDeriv I S x w v) := by
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hSdiff : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    (((isSmoothEndo_def I S).mp hS) x).mdifferentiableAt (by simp)
  let U : Π y : M, TangentSpace I y := extend E u
  let V : Π y : M, TangentSpace I y := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hSU : MDiffAt (T% (fun y ↦ S y (U y))) x := hSdiff.clm_bundle_apply hU
  have hSV : MDiffAt (T% (fun y ↦ S y (V y))) x := hSdiff.clm_bundle_apply hV
  have hfun : (fun y ↦ inner ℝ (S y (U y)) (V y)) = fun y ↦ inner ℝ (U y) (S y (V y)) :=
    funext fun y ↦ hsymm y (U y) (V y)
  have hL := hcov.mvfderiv_inner_eq (fun _ ↦ w) hSU hV
  have hR := hcov.mvfderiv_inner_eq (fun _ ↦ w) hU hSV
  rw [hfun] at hL
  have heq : inner ℝ (cov (fun y ↦ S y (U y)) x w) (V x) + inner ℝ (S x (U x)) (cov V x w) =
      inner ℝ (cov U x w) (S x (V x)) + inner ℝ (U x) (cov (fun y ↦ S y (V y)) x w) :=
    hL.symm.trans hR
  have h1 := CovariantDerivative.hom_apply cov cov hSdiff hU w
  have h2 := CovariantDerivative.hom_apply cov cov hSdiff hV w
  simp only [U, V, extend_apply_self] at heq h1 h2
  rw [endoCovDeriv_def, h1, h2, inner_sub_left, inner_sub_right]
  have hsym1 : inner ℝ (S x (cov U x w)) v = inner ℝ (cov U x w) (S x v) := hsymm x _ v
  have hsym2 : inner ℝ u (S x (cov V x w)) = inner ℝ (S x u) (cov V x w) := (hsymm x u _).symm
  linarith

/-- Product rule for the divergence of an endomorphism field:
`div(g • S) = g • div(S) + S(grad g)`. -/
theorem endoDiv_smul_fun {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) 1 g)
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hS : IsSmoothEndo I S) (x : M) :
    endoDiv I (fun y ↦ g y • S y) x = g x • endoDiv I S x + S x (mgradient I g x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hSdiff : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    (((isSmoothEndo_def I S).mp hS) x).mdifferentiableAt (by simp)
  have hgdiff : MDiffAt g x := (hg x).mdifferentiableAt one_ne_zero
  have hleib : endoCovDeriv I (fun y ↦ g y • S y) x =
      g x • endoCovDeriv I S x + (mvfderiv I g x).smulRight (S x) := by
    have hl := ((leviCivitaConnection I M).hom
      (leviCivitaConnection I M)).isCovariantDerivativeOnUniv.leibniz
        hSdiff hgdiff (Set.mem_univ x)
    rw [endoCovDeriv_def, endoCovDeriv_def]
    exact hl
  rw [endoDiv_def, endoDiv_def, hleib]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Finset.sum_add_distrib,
    Finset.smul_sum]
  congr 1
  have hgrad : mgradient I g x = ∑ i, mvfderiv I g x (b i) • b i := by
    conv_lhs => rw [← b.sum_repr' (mgradient I g x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_mgradient]
  conv_rhs => rw [hgrad, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

/-- For a smooth symmetric Codazzi $(1, 1)$-tensor field `S`, `div(S) = grad(tr S)`. -/
theorem endoDiv_eq_mgradient_endoTrace_of_isCodazziEndo
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hsymm : IsSymmetricEndo S) (hcod : IsCodazziEndo I S) (x : M) :
    endoDiv I S x = mgradient I (endoTrace I S) x := by
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hSdiff : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    (((isSmoothEndo_def I S).mp hS) x).mdifferentiableAt (by simp)
  let B : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (innerSL ℝ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ).comp (S y)
  have hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x := by
    intro σ τ hσ hτ
    simpa [B] using TauCeti.Manifold.mdifferentiableAt_inner (hSdiff.clm_bundle_apply hσ) hτ
  have htr_fun : (fun y ↦ TauCeti.bilinFormTrace (B y).toLinearMap₁₂) = endoTrace I S := by
    funext y
    rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y)),
      endoTrace_eq_sum S y (stdOrthonormalBasis ℝ (TangentSpace I y))]
    simp [B]
  apply ext_inner_right ℝ
  intro v
  rw [inner_mgradient, ← htr_fun]
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [hcov.mvfderiv_bilinFormTrace hB b v, endoDiv_def, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : MDiffAt (T% (extend E (b i))) x := mdifferentiableAt_extend I E (b i)
  have hderiv := cov.derivBilinearTensor_apply hB hbi hbi v
  simp only [extend_apply_self, B, ContinuousLinearMap.coe_comp, Function.comp_apply,
    innerSL_apply_apply] at hderiv
  have hmet := hcov.mvfderiv_inner_eq (fun _ ↦ v) (hSdiff.clm_bundle_apply hbi) hbi
  simp only [extend_apply_self] at hmet
  have hhom := CovariantDerivative.hom_apply cov cov hSdiff hbi v
  simp only [extend_apply_self] at hhom
  have hval : cov.derivBilinearTensor B x (b i) (b i) v =
      inner ℝ (endoCovDeriv I S x v (b i)) (b i) := by
    rw [hderiv, hmet, endoCovDeriv_def, hhom, inner_sub_left]
    ring
  rw [hval, inner_endoCovDeriv_comm hS hsymm x (b i) (b i) v, hcod x (b i) v,
    real_inner_comm (b i)]

/-- Divergence of `S(grad α)` for a smooth symmetric $(1, 1)$-tensor field `S` and `C²` function
`α`: `div(S(grad α)) = ⟪div S, grad α⟫ + □_S α`. -/
theorem divergence_apply_mgradient
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hsymm : IsSymmetricEndo S)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) 2 α) (x : M) :
    divergence I (fun y ↦ S y (mgradient I α y)) x =
      inner ℝ (endoDiv I S x) (mgradient I α x) + chengYauOp I S α x := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let cov := leviCivitaConnection I M
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hSdiff : MDiffAt
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S y)) x :=
    (((isSmoothEndo_def I S).mp hS) x).mdifferentiableAt (by simp)
  have hG : ContMDiff I I.tangent 1 (T% (mgradient I α)) :=
    contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
  have hGdiff : MDiffAt (T% (mgradient I α)) x := (hG x).mdifferentiableAt one_ne_zero
  rw [divergence_eq_sum_inner I _ x b, endoDiv_def, sum_inner, chengYauOp_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhom := CovariantDerivative.hom_apply cov cov hSdiff hGdiff (b i)
  have hcov_eq : cov (fun y ↦ S y (mgradient I α y)) x (b i) =
      endoCovDeriv I S x (b i) (mgradient I α x) + S x (cov (mgradient I α) x (b i)) := by
    rw [endoCovDeriv_def, hhom]
    abel
  rw [hcov_eq, inner_add_left, inner_endoCovDeriv_comm hS hsymm x (b i) (mgradient I α x) (b i),
    real_inner_comm (mgradient I α x), hsymm x (cov (mgradient I α) x (b i)) (b i),
    ← hessian_def, hessian_symm x (hα.contMDiffAt)]

/-- Helper: continuous bilinear form `(a₁, a₂) ↦ ⟪A a₁, B a₂⟫` for endomorphisms `A, B`. -/
private def innerCompBilin {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B : V →L[ℝ] V) : V →L[ℝ] V →L[ℝ] ℝ :=
  (((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).comp A).flip.comp B).flip

private theorem innerCompBilin_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A B : V →L[ℝ] V) (u v : V) :
    innerCompBilin A B u v = inner ℝ (A u) (B v) :=
  rfl

/-- Helper: differentiability and covariant derivative of `y ↦ innerCompBilin (A y) (B y)` for
differentiable endomorphism fields `A, B` at `y`. -/
private lemma innerCompBilin_diff_and_deriv
    {A B : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y} {y : M}
    (hA : MDiffAt
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w) z (A z)) y)
    (hB : MDiffAt
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w) z (B z)) y) :
    (∀ ⦃σ τ : Π z : M, TangentSpace I z⦄, MDiffAt (T% σ) y → MDiffAt (T% τ) y →
      MDiffAt (fun z ↦ innerCompBilin (A z) (B z) (σ z) (τ z)) y) ∧
    (∀ (a₁ a₂ w : TangentSpace I y),
      (leviCivitaConnection I M).derivBilinearTensor
        (fun z ↦ innerCompBilin (A z) (B z)) y a₁ a₂ w =
        inner ℝ (((leviCivitaConnection I M).hom (leviCivitaConnection I M)) A y w a₁) (B y a₂) +
          inner ℝ (A y a₁)
            (((leviCivitaConnection I M).hom (leviCivitaConnection I M)) B y w a₂)) := by
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have hdiff : ∀ ⦃σ τ : Π z : M, TangentSpace I z⦄, MDiffAt (T% σ) y → MDiffAt (T% τ) y →
      MDiffAt (fun z ↦ innerCompBilin (A z) (B z) (σ z) (τ z)) y := by
    intro σ τ hσ hτ
    simpa [innerCompBilin_apply] using TauCeti.Manifold.mdifferentiableAt_inner
      (hA.clm_bundle_apply hσ) (hB.clm_bundle_apply hτ)
  refine ⟨hdiff, fun a₁ a₂ w ↦ ?_⟩
  have ha₁ : MDiffAt (T% (extend E a₁)) y := mdifferentiableAt_extend I E a₁
  have ha₂ : MDiffAt (T% (extend E a₂)) y := mdifferentiableAt_extend I E a₂
  have h1 := cov.derivBilinearTensor_apply hdiff ha₁ ha₂ w
  have hmet := hcov.mvfderiv_inner_eq (fun _ ↦ w)
    (hA.clm_bundle_apply ha₁) (hB.clm_bundle_apply ha₂)
  have hh1 := CovariantDerivative.hom_apply cov cov hA ha₁ w
  have hh2 := CovariantDerivative.hom_apply cov cov hB ha₂ w
  simp only [extend_apply_self, innerCompBilin_apply] at h1 hmet hh1 hh2
  rw [h1, hmet, hh1, hh2, inner_sub_left, inner_sub_right]
  ring

/-- Helper: first derivative of `|S|²` in any orthonormal basis `b`. -/
private theorem mvfderiv_hilbertSchmidtNormSq_eq
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hS : IsSmoothEndo I S)
    {ι : Type*} [Fintype ι] (y : M) (b : OrthonormalBasis ι ℝ (TangentSpace I y))
    (w : TangentSpace I y) :
    mvfderiv I (hilbertSchmidtNormSq I S) y w =
      2 * ∑ i, inner ℝ (endoCovDeriv I S y w (b i)) (S y (b i)) := by
  let cov := leviCivitaConnection I M
  have hS' := (isSmoothEndo_def I S).mp hS
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  let B₀ : (z : M) → TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
    fun z ↦ innerCompBilin (S z) (S z)
  have hB₀ := innerCompBilin_diff_and_deriv (A := S) (B := S)
    ((hS' y).mdifferentiableAt (by simp)) ((hS' y).mdifferentiableAt (by simp))
  have hB₀_tr :
      (fun z ↦ TauCeti.bilinFormTrace (B₀ z).toLinearMap₁₂) = hilbertSchmidtNormSq I S := by
    funext z
    rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I z)),
      hilbertSchmidtNormSq_def, hilbertSchmidtInner_def]; rfl
  rw [← hB₀_tr, hcov.mvfderiv_bilinFormTrace hB₀.1 b w]
  have hsum : ∑ i, cov.derivBilinearTensor B₀ y (b i) (b i) w =
      ∑ i, (inner ℝ (endoCovDeriv I S y w (b i)) (S y (b i)) +
        inner ℝ (endoCovDeriv I S y w (b i)) (S y (b i))) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [hB₀.2, endoCovDeriv_def, real_inner_comm (S y _)]
  rw [hsum, Finset.sum_add_distrib, two_mul]

/-- Helper: first derivative of `tr(S)` in any orthonormal basis `b`. -/
private theorem mvfderiv_endoTrace_eq
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hS : IsSmoothEndo I S)
    {ι : Type*} [Fintype ι] (y : M) (b : OrthonormalBasis ι ℝ (TangentSpace I y))
    (w : TangentSpace I y) :
    mvfderiv I (endoTrace I S) y w = ∑ i, inner ℝ (endoCovDeriv I S y w (b i)) (b i) := by
  let cov := leviCivitaConnection I M
  have hS' := (isSmoothEndo_def I S).mp hS
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  let idEndo : Π z : M, TangentSpace I z →L[ℝ] TangentSpace I z :=
    fun z ↦ ContinuousLinearMap.id ℝ (TangentSpace I z)
  have hid_diff : MDiffAt
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w) z (idEndo z)) y :=
    (((isSmoothEndo_def I idEndo).mp isSmoothEndo_id) y).mdifferentiableAt (by simp)
  let B₀ : (z : M) → TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
    fun z ↦ innerCompBilin (S z) (idEndo z)
  have hB₀ := innerCompBilin_diff_and_deriv (A := S) (B := idEndo)
    ((hS' y).mdifferentiableAt (by simp)) hid_diff
  have hB₀_tr : (fun z ↦ TauCeti.bilinFormTrace (B₀ z).toLinearMap₁₂) = endoTrace I S := by
    funext z
    rw [TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I z)),
      endoTrace_eq_sum S z (stdOrthonormalBasis ℝ (TangentSpace I z))]; rfl
  rw [← hB₀_tr, hcov.mvfderiv_bilinFormTrace hB₀.1 b w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := hB₀.2 (b i) (b i) w
  simp only [idEndo, ContinuousLinearMap.id_apply, CovariantDerivative.hom_id,
    zero_apply, inner_zero_right, add_zero] at hd
  simpa only [endoCovDeriv_def] using hd

variable [T2Space M]

/-- Helper: smoothness of the induced covariant derivative `∇S` as a Hom-bundle section. -/
private lemma contMDiff_endoCovDeriv {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] TangentSpace I z)
        y (endoCovDeriv I S y)) := by
  simpa only [endoCovDeriv_def] using
    CovariantDerivative.contMDiff_hom (leviCivitaConnection I M) (leviCivitaConnection I M)
      ((isSmoothEndo_def I S).mp hS)

/-- Smoothness of the squared covariant-derivative norm `|∇S|²` of a smooth $(1, 1)$-tensor
field. -/
theorem contMDiff_covDerivNormSq {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) :
    ContMDiff I 𝓘(ℝ) ∞ (covDerivNormSq I S) := by
  have hcovS := contMDiff_endoCovDeriv hS
  intro x
  obtain ⟨hU, hF, hD⟩ := chartFrames_contMDiffAt (I := I) x
  have hterm (k l : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) ∞
        (fun y ↦ inner ℝ
          (endoCovDeriv I S y (chartLocalFrame (I := I) x k y) (chartLocalFrame (I := I) x l y))
          (endoCovDeriv I S y (chartDualFrame (I := I) x k y) (chartDualFrame (I := I) x l y)))
        x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
      (((hcovS x).clm_bundle_apply (hF k)).clm_bundle_apply (hF l))
      (((hcovS x).clm_bundle_apply (hD k)).clm_bundle_apply (hD l))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ k, ∑ l, inner ℝ
        (endoCovDeriv I S y (chartLocalFrame (I := I) x k y) (chartLocalFrame (I := I) x l y))
        (endoCovDeriv I S y (chartDualFrame (I := I) x k y) (chartDualFrame (I := I) x l y))) x :=
    ContMDiffAt.sum (t := Finset.univ) fun k _ ↦ ContMDiffAt.sum (t := Finset.univ) fun l _ ↦
      hterm k l
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  have hyc : y ∈ (chartAt H x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  let b := stdOrthonormalBasis ℝ (TangentSpace I y)
  rw [covDerivNormSq_def]
  have hstep1 : ∑ i, ∑ j, ‖endoCovDeriv I S y (b i) (b j)‖ ^ 2 =
      ∑ i, ∑ l, inner ℝ
        (endoCovDeriv I S y (b i) (chartLocalFrame (I := I) x l y))
        (endoCovDeriv I S y (b i) (chartDualFrame (I := I) x l y)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [innerCompBilin_apply, real_inner_self_eq_norm_sq] using sum_bilin_eq_sum_chartDualFrame
      hyc b (innerCompBilin (endoCovDeriv I S y (b i)) (endoCovDeriv I S y (b i))).toLinearMap₁₂
  rw [hstep1, Finset.sum_comm]
  have hstep2 : ∀ l : Fin (Module.finrank ℝ E),
      ∑ i, inner ℝ
        (endoCovDeriv I S y (b i) (chartLocalFrame (I := I) x l y))
        (endoCovDeriv I S y (b i) (chartDualFrame (I := I) x l y)) =
      ∑ k, inner ℝ
        (endoCovDeriv I S y (chartLocalFrame (I := I) x k y) (chartLocalFrame (I := I) x l y))
        (endoCovDeriv I S y (chartDualFrame (I := I) x k y) (chartDualFrame (I := I) x l y)) := by
    intro l
    simpa [innerCompBilin_apply] using sum_bilin_eq_sum_chartDualFrame hyc b
      (innerCompBilin ((endoCovDeriv I S y).flip (chartLocalFrame (I := I) x l y))
        ((endoCovDeriv I S y).flip (chartDualFrame (I := I) x l y))).toLinearMap₁₂
  simp_rw [hstep2]
  rw [Finset.sum_comm]

/-- Smoothness of the divergence vector field `div(S)` of a smooth $(1, 1)$-tensor field. -/
theorem contMDiff_endoDiv {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) :
    CMDiff ∞ (T% (endoDiv I S)) := by
  have hcovS := contMDiff_endoCovDeriv hS
  intro x
  obtain ⟨hU, hF, hD⟩ := chartFrames_contMDiffAt (I := I) x
  have hterm (k : Fin (Module.finrank ℝ E)) :
      CMDiffAt ∞ (T% (fun y ↦
        endoCovDeriv I S y (chartLocalFrame (I := I) x k y) (chartDualFrame (I := I) x k y))) x :=
    ((hcovS x).clm_bundle_apply (hF k)).clm_bundle_apply (hD k)
  have hsum : CMDiffAt ∞ (T% (fun y ↦
      ∑ k, endoCovDeriv I S y (chartLocalFrame (I := I) x k y)
        (chartDualFrame (I := I) x k y))) x :=
    ContMDiffAt.sum_section (s := Finset.univ) fun k _ ↦ hterm k
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [hU] with y hy
  have hyc : y ∈ (chartAt H x).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  congr 1
  rw [endoDiv_def]
  exact sum_bilin_eq_sum_chartDualFrame hyc (stdOrthonormalBasis ℝ (TangentSpace I y))
    (endoCovDeriv I S y).toLinearMap₁₂

end SmoothnessAndIdentities

section SelfAdjointness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- On a compact boundaryless Riemannian manifold, `∫ □_Φ α dV = 0` for any smooth symmetric
divergence-free $(1, 1)$-tensor field `Φ` and `C²` function `α`. -/
theorem integral_chengYauOp_eq_zero
    {Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hΦ : IsSmoothEndo I Φ) (hsymm : IsSymmetricEndo Φ)
    (hdiv : ∀ x, endoDiv I Φ x = 0)
    {α : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) 2 α) :
    ∫ x, chengYauOp I Φ α x ∂riemannianVolume I M = 0 := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hG : ContMDiff I I.tangent 1 (T% (mgradient I α)) :=
    contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
  have hX : ContMDiff I I.tangent 1 (T% (fun y ↦ Φ y (mgradient I α y))) :=
    (((isSmoothEndo_def I Φ).mp hΦ).of_le (by simp)).clm_bundle_apply hG
  have hpt : ∀ x, chengYauOp I Φ α x = divergence I (fun y ↦ Φ y (mgradient I α y)) x := by
    intro x
    rw [divergence_apply_mgradient hΦ hsymm hα x, hdiv x, inner_zero_left, zero_add]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact integral_divergence_eq_zero hX (HasCompactSupport.of_compactSpace _)

/-- Formal self-adjointness of the Cheng–Yau operator `□_Φ`: on a compact boundaryless Riemannian
manifold, if `Φ` is smooth, symmetric, and divergence-free, then
`∫ α (□_Φ β) dV = ∫ β (□_Φ α) dV` for all `C²` functions `α, β`. -/
theorem integral_mul_chengYauOp_eq
    {Φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hΦ : IsSmoothEndo I Φ) (hsymm : IsSymmetricEndo Φ)
    (hdiv : ∀ x, endoDiv I Φ x = 0)
    {α β : M → ℝ} (hα : ContMDiff I 𝓘(ℝ) 2 α) (hβ : ContMDiff I 𝓘(ℝ) 2 β) :
    ∫ x, α x * chengYauOp I Φ β x ∂riemannianVolume I M =
      ∫ x, β x * chengYauOp I Φ α x ∂riemannianVolume I M := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let hX (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) :
      ContMDiff I I.tangent 1 (T% (fun y ↦ Φ y (mgradient I f y))) :=
    (((isSmoothEndo_def I Φ).mp hΦ).of_le (by simp)).clm_bundle_apply
      (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))
  have hint (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) 2 f) (hg : ContMDiff I 𝓘(ℝ) 2 g) :
      ∫ x, f x * chengYauOp I Φ g x ∂riemannianVolume I M =
        -∫ x, mvfderiv I f x (Φ x (mgradient I g x)) ∂riemannianVolume I M := by
    have hpt : ∀ x, chengYauOp I Φ g x = divergence I (fun y ↦ Φ y (mgradient I g y)) x := fun x ↦
      by rw [divergence_apply_mgradient hΦ hsymm hg x, hdiv x, inner_zero_left, zero_add]
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by rw [hpt x])]
    exact integral_mul_divergence (hf.of_le (by norm_num)) (HasCompactSupport.of_compactSpace _)
      (hX g hg)
  rw [hint α β hα hβ, hint β α hβ hα]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← inner_mgradient, ← inner_mgradient, ← hsymm x (mgradient I α x) (mgradient I β x),
    real_inner_comm]

end SelfAdjointness

section BochnerIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Helper: the second covariant derivative of a smooth symmetric $(1, 1)$-tensor field is
pointwise symmetric: `⟪(∇²_{u, v} S) w, z⟫ = ⟪w, (∇²_{u, v} S) z⟫`. -/
private theorem inner_secondCovDeriv_endo_comm
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hsymm : IsSymmetricEndo S) (x : M) (u v w z : TangentSpace I x) :
    inner ℝ (((leviCivitaConnection I M).hom
      (leviCivitaConnection I M)).secondCovariantDerivative
        (leviCivitaConnection I M) S x u v w) z =
      inner ℝ w (((leviCivitaConnection I M).hom
        (leviCivitaConnection I M)).secondCovariantDerivative
          (leviCivitaConnection I M) S x u v z) := by
  let cov := leviCivitaConnection I M
  let covH := cov.hom cov
  have hS' := (isSmoothEndo_def I S).mp hS
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hVS_deriv := inner_endoCovDeriv_comm
    ((isSmoothEndo_def I _).mpr (covH.contMDiff_apply hV hS'))
    (fun y a b ↦ inner_endoCovDeriv_comm hS hsymm y (V y) a b) x u (W x) (Z x)
  have hSV_deriv := inner_endoCovDeriv_comm hS hsymm x (cov V x u) (W x) (Z x)
  simp only [endoCovDeriv_def] at hVS_deriv hSV_deriv
  change inner ℝ (covH.secondCovariantDerivative cov S x u (V x) (W x)) (Z x) =
    inner ℝ (W x) (covH.secondCovariantDerivative cov S x u (V x) (Z x))
  rw [covH.secondCovariantDerivative_apply cov hS' x hV u]
  simp only [sub_apply, inner_sub_left, inner_sub_right]
  linarith

/-- Helper: for a smooth Codazzi $(1, 1)$-tensor field `S`, its second covariant derivative is
symmetric in the second and third slots: `(∇²_{u, v} S) w = (∇²_{u, w} S) v`. -/
private theorem secondCovDeriv_endo_codazzi
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hcod : IsCodazziEndo I S) (x : M) (u v w : TangentSpace I x) :
    ((leviCivitaConnection I M).hom
      (leviCivitaConnection I M)).secondCovariantDerivative
        (leviCivitaConnection I M) S x u v w =
      ((leviCivitaConnection I M).hom
        (leviCivitaConnection I M)).secondCovariantDerivative
          (leviCivitaConnection I M) S x u w v := by
  let cov := leviCivitaConnection I M
  let covH := cov.hom cov
  have hS' := (isSmoothEndo_def I S).mp hS
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have h1 := CovariantDerivative.hom_apply cov cov
    ((covH.contMDiff_apply hV hS').mdifferentiableAt (by simp))
    (hW.mdifferentiableAt (by simp)) u
  have h2 := CovariantDerivative.hom_apply cov cov
    ((covH.contMDiff_apply hW hS').mdifferentiableAt (by simp))
    (hV.mdifferentiableAt (by simp)) u
  have heq : (fun y ↦ covH S y (V y) (W y)) = fun y ↦ covH S y (W y) (V y) :=
    funext fun y ↦ hcod y (V y) (W y)
  change covH.secondCovariantDerivative cov S x u (V x) (W x) =
    covH.secondCovariantDerivative cov S x u (W x) (V x)
  rw [covH.secondCovariantDerivative_apply cov hS' x hW u,
    covH.secondCovariantDerivative_apply cov hS' x hV u]
  have hcod1 : covH S x (V x) (cov W x u) = covH S x (cov W x u) (V x) :=
    hcod x (V x) (cov W x u)
  have hcod2 : covH S x (W x) (cov V x u) = covH S x (cov V x u) (W x) :=
    hcod x (W x) (cov V x u)
  simp only [sub_apply]
  rw [h1, h2, heq, hcod1, hcod2]
  abel

/-- Helper: Hessian of `|S|²` for a smooth $(1, 1)$-tensor field `S` in any orthonormal basis `b`:
`Hess(|S|²)(u, v) = 2 ∑_i (⟪(∇²_{u, v} S)(b i), S(b i)⟫ + ⟪(∇_u S)(b i), (∇_v S)(b i)⟫)`. -/
private theorem hessian_hilbertSchmidtNormSq_eq
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) {ι : Type*} [Fintype ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    hessian I (hilbertSchmidtNormSq I S) x u v =
      2 * ∑ i, (inner ℝ (((leviCivitaConnection I M).hom
          (leviCivitaConnection I M)).secondCovariantDerivative
            (leviCivitaConnection I M) S x u v (b i)) (S x (b i)) +
        inner ℝ (endoCovDeriv I S x u (b i)) (endoCovDeriv I S x v (b i))) := by
  let cov := leviCivitaConnection I M
  let covH := cov.hom cov
  have hS' := (isSmoothEndo_def I S).mp hS
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hsq2 : ContMDiffAt I 𝓘(ℝ) 2 (hilbertSchmidtNormSq I S) x :=
    ((contMDiff_hilbertSchmidtNormSq hS).of_le (by simp)).contMDiffAt
  rw [hessian_apply_eq_mvfderiv_sub x hsq2 U V (hV.mdifferentiableAt (by simp))]
  let B₁ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ innerCompBilin (covH S y (V y)) (S y)
  have hB₁ := innerCompBilin_diff_and_deriv (A := fun y ↦ covH S y (V y)) (B := S)
    (((covH.contMDiff_apply hV hS') x).mdifferentiableAt (by simp))
    ((hS' x).mdifferentiableAt (by simp))
  have hfunV : (fun y ↦ mvfderiv I (hilbertSchmidtNormSq I S) y (V y)) =
      fun y ↦ (2 : ℝ) * TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂ := by
    funext y
    rw [mvfderiv_hilbertSchmidtNormSq_eq hS y (stdOrthonormalBasis ℝ (TangentSpace I y)) (V y),
      TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]; rfl
  have hB₁_tr_diff : MDiffAt (fun y ↦ TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂) x := by
    have hfun' : (fun y ↦ TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂) =
        fun y ↦ (2 : ℝ)⁻¹ * mvfderiv I (hilbertSchmidtNormSq I S) y (V y) :=
      funext fun y ↦ by rw [congrFun hfunV y]; ring
    rw [hfun']
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ mvfderiv I (hilbertSchmidtNormSq I S) y (V y)) := by
      let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
      have hsq_inf : ContMDiff I 𝓘(ℝ) (∞ + 1) (hilbertSchmidtNormSq I S) := by
        convert contMDiff_hilbertSchmidtNormSq hS; simp
      have heq : (fun y ↦ mvfderiv I (hilbertSchmidtNormSq I S) y (V y)) =
          fun y ↦ inner ℝ (mgradient I (hilbertSchmidtNormSq I S) y) (V y) :=
        funext fun y ↦ (inner_mgradient (V y)).symm
      rw [heq]
      exact ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
        (b := id) (contMDiff_mgradient (n := ∞) hsq_inf) hV
    exact mdifferentiableAt_const.mul ((h1 x).mdifferentiableAt (by simp))
  have hmul : mvfderiv I (fun y ↦ (2 : ℝ) * TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂) x (U x) =
      2 * mvfderiv I (fun y ↦ TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂) x (U x) := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const hB₁_tr_diff, mvfderiv_const]
    simp only [smul_zero, add_zero, smul_apply]
    exact smul_eq_mul (2 : ℝ) _
  rw [hfunV, hmul, hcov.mvfderiv_bilinFormTrace hB₁.1 b (U x),
    mvfderiv_hilbertSchmidtNormSq_eq hS x b (cov V x (U x))]
  have hB₁_sum : ∑ i, cov.derivBilinearTensor B₁ x (b i) (b i) (U x) =
      ∑ i, (inner ℝ (covH (fun y ↦ covH S y (V y)) x (U x) (b i)) (S x (b i)) +
        inner ℝ (covH S x (V x) (b i)) (covH S x (U x) (b i))) :=
    Finset.sum_congr rfl fun i _ ↦ hB₁.2 (b i) (b i) (U x)
  rw [hB₁_sum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change inner ℝ (covH (fun y ↦ covH S y (V y)) x (U x) (b i)) (S x (b i)) +
      inner ℝ (covH S x (V x) (b i)) (covH S x (U x) (b i)) -
      inner ℝ (endoCovDeriv I S x (cov V x (U x)) (b i)) (S x (b i)) =
    inner ℝ (covH.secondCovariantDerivative cov S x (U x) (V x) (b i)) (S x (b i)) +
      inner ℝ (covH S x (U x) (b i)) (covH S x (V x) (b i))
  rw [endoCovDeriv_def, covH.secondCovariantDerivative_apply cov hS' x hV (U x)]
  simp only [sub_apply, inner_sub_left, real_inner_comm (covH S x (V x) (b i))]; ring

/-- Helper: Hessian of `tr(S)` expressed via the second covariant derivative of `S`:
`Hess(tr S)(u, v) = ∑_i ⟪(∇²_{u, v} S)(b i), b i⟫`. -/
private theorem hessian_endoTrace_eq
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) {ι : Type*} [Fintype ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    hessian I (endoTrace I S) x u v =
      ∑ i, inner ℝ (((leviCivitaConnection I M).hom
        (leviCivitaConnection I M)).secondCovariantDerivative
          (leviCivitaConnection I M) S x u v (b i)) (b i) := by
  let cov := leviCivitaConnection I M
  let covH := cov.hom cov
  have hS' := (isSmoothEndo_def I S).mp hS
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  let idEndo : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y :=
    fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)
  have hid_diff : MDiffAt
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun w : M ↦ TangentSpace I w →L[ℝ] TangentSpace I w) z (idEndo z)) x :=
    (((isSmoothEndo_def I idEndo).mp isSmoothEndo_id) x).mdifferentiableAt (by simp)
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have htr2 : ContMDiffAt I 𝓘(ℝ) 2 (endoTrace I S) x :=
    ((contMDiff_endoTrace hS).of_le (by simp)).contMDiffAt
  rw [hessian_apply_eq_mvfderiv_sub x htr2 U V (hV.mdifferentiableAt (by simp))]
  let B₁ : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ innerCompBilin (covH S y (V y)) (idEndo y)
  have hB₁ := innerCompBilin_diff_and_deriv (A := fun y ↦ covH S y (V y)) (B := idEndo)
    (((covH.contMDiff_apply hV hS') x).mdifferentiableAt (by simp)) hid_diff
  have hfunV : (fun y ↦ mvfderiv I (endoTrace I S) y (V y)) =
      fun y ↦ TauCeti.bilinFormTrace (B₁ y).toLinearMap₁₂ := by
    funext y
    rw [mvfderiv_endoTrace_eq hS y (stdOrthonormalBasis ℝ (TangentSpace I y)) (V y),
      TauCeti.bilinFormTrace_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I y))]; rfl
  rw [hfunV, hcov.mvfderiv_bilinFormTrace hB₁.1 b (U x),
    mvfderiv_endoTrace_eq hS x b (cov V x (U x)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB₁.2 (b i) (b i) (U x)]
  simp only [idEndo, ContinuousLinearMap.id_apply, covH, CovariantDerivative.hom_id,
    zero_apply, inner_zero_right, add_zero]
  change inner ℝ (covH (fun y ↦ covH S y (V y)) x (U x) (b i)) (b i) -
      inner ℝ (endoCovDeriv I S x (cov V x (U x)) (b i)) (b i) =
    inner ℝ (covH.secondCovariantDerivative cov S x (U x) (V x) (b i)) (b i)
  rw [endoCovDeriv_def, covH.secondCovariantDerivative_apply cov hS' x hV (U x)]
  simp only [sub_apply, inner_sub_left]; rfl

/-- **The Cheng–Yau Bochner-type identity for symmetric Codazzi $(1, 1)$-tensors.**
For a smooth, symmetric, Codazzi $(1, 1)$-tensor field `S` on a smooth Riemannian manifold
`(M, I)` and any orthonormal eigenbasis `(b, μ)` of `S x`,
`(1 / 2) * Δ(|S|²)(x) = |∇S|²(x) + □_S(tr S)(x) +`
`(1 / 2) ∑_{i, j} ⟪R(b_i, b_j) b_j, b_i⟫ (μ_i - μ_j)²`,
where `Δ = div ∘ grad` is `TauCeti.Manifold.laplaceBeltrami`. -/
theorem chengYau_bochner_identity
    {S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x}
    (hS : IsSmoothEndo I S) (hsymm : IsSymmetricEndo S) (hcod : IsCodazziEndo I S)
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (μ : ι → ℝ)
    (heig : ∀ i, S x (b i) = μ i • b i) :
    (1 / 2 : ℝ) * laplaceBeltrami I (hilbertSchmidtNormSq I S) x =
      covDerivNormSq I S x + chengYauOp I S (endoTrace I S) x +
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b j)) (b i) *
            (μ i - μ j) ^ 2 := by
  let cov := leviCivitaConnection I M
  let covH := cov.hom cov
  have hS' := (isSmoothEndo_def I S).mp hS
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  have ht : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero cov).2 (torsion_leviCivitaConnection_eq_zero I)
  have hlap : (1 / 2 : ℝ) * laplaceBeltrami I (hilbertSchmidtNormSq I S) x =
      covDerivNormSq I S x + ∑ k, ∑ i,
        μ i * inner ℝ (covH.secondCovariantDerivative cov S x (b k) (b k) (b i)) (b i) := by
    rw [laplaceBeltrami_eq_sum_hessian I (hilbertSchmidtNormSq I S) x b]
    simp_rw [hessian_hilbertSchmidtNormSq_eq hS x b, ← Finset.mul_sum, ← mul_assoc]
    rw [one_div, inv_mul_cancel₀ two_ne_zero, one_mul]
    simp_rw [Finset.sum_add_distrib, real_inner_self_eq_norm_sq, heig, real_inner_smul_right]
    rw [← covDerivNormSq_eq_sum S x b, add_comm]
  have hcomm (k i : ι) :
      inner ℝ (covH.secondCovariantDerivative cov S x (b k) (b k) (b i)) (b i) =
        inner ℝ (covH.secondCovariantDerivative cov S x (b i) (b i) (b k)) (b k) +
          (μ i - μ k) * inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i) := by
    have hstep1 := secondCovDeriv_endo_codazzi hS hcod x (b k) (b k) (b i)
    have hricci := covH.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hS' x (b k) (b i)
    have hstep2 : covH.secondCovariantDerivative cov S x (b k) (b i) (b k) =
        covH.secondCovariantDerivative cov S x (b i) (b k) (b k) +
          (cov.curvatureTensor x (b k) (b i) (S x (b k)) -
            S x (cov.curvatureTensor x (b k) (b i) (b k))) := by
      have hsub := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x ↦ T (b k)) hricci
      simp only [sub_apply] at hsub
      rw [CovariantDerivative.curvatureTensor_hom_apply cov cov x (b k) (b i) (S x) (b k)] at hsub
      exact eq_add_of_sub_eq' hsub
    have hstep3 : inner ℝ (covH.secondCovariantDerivative cov S x (b i) (b k) (b k)) (b i) =
        inner ℝ (covH.secondCovariantDerivative cov S x (b i) (b i) (b k)) (b k) := by
      rw [inner_secondCovDeriv_endo_comm hS hsymm x (b i) (b k) (b k) (b i),
        secondCovDeriv_endo_codazzi hS hcod x (b i) (b k) (b i), real_inner_comm (b k)]
    have hcurv :
        inner ℝ (cov.curvatureTensor x (b k) (b i) (S x (b k)) -
            S x (cov.curvatureTensor x (b k) (b i) (b k))) (b i) =
          (μ i - μ k) * inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i) := by
      rw [heig k, map_smul, inner_sub_left, real_inner_smul_left, hsymm x _ (b i), heig i,
        real_inner_smul_right, cov.curvatureTensor_antisymm x (b k) (b i)]
      simp only [LinearMap.neg_apply, inner_neg_left]; ring
    rw [hstep1, hstep2, inner_add_left, hstep3, hcurv]
  have htrace_term :
      ∑ i, μ i * ∑ k, inner ℝ (covH.secondCovariantDerivative cov S x (b i) (b i) (b k)) (b k) =
        chengYauOp I S (endoTrace I S) x := by
    rw [chengYauOp_eq_sum S (endoTrace I S) x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [heig i, hessian_smul_left, hessian_endoTrace_eq hS x b (b i) (b i)]
  have hcurv_symm (i k : ι) :
      inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i) =
        inner ℝ (cov.curvatureTensor x (b k) (b i) (b i)) (b k) := by
    have hpair := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_swap_pairs
      cov hcov (torsion_leviCivitaConnection_eq_zero I) x (b i) (b k) (b k) (b i)
    have hanti1 := cov.riemannCurvatureTensor_antisymm_first x (b k) (b i) (b i) (b k)
    have hanti2 := CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      cov hcov x (b k) (b i) (b k) (b i)
    simp only [riemannCurvatureTensor_apply] at hpair hanti1 hanti2; linarith
  have hcurv_sum :
      ∑ i, ∑ k, μ i * ((μ i - μ k) * inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i)) =
        (1 / 2 : ℝ) * ∑ i, ∑ j,
          inner ℝ (cov.curvatureTensor x (b i) (b j) (b j)) (b i) * (μ i - μ j) ^ 2 := by
    set R := fun i k ↦ inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i)
    have hswap : ∑ i, ∑ k, μ i * ((μ i - μ k) * R i k) =
        ∑ i, ∑ k, μ k * ((μ k - μ i) * R i k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [R]; rw [hcurv_symm k i]
    have hdouble :
        2 * ∑ i, ∑ k, μ i * ((μ i - μ k) * R i k) = ∑ i, ∑ k, R i k * (μ i - μ k) ^ 2 := by
      rw [two_mul]; conv_lhs => arg 2; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hlap, add_assoc]
  congr 1
  rw [Finset.sum_comm]
  calc
    ∑ i, ∑ k, μ i * inner ℝ (covH.secondCovariantDerivative cov S x (b k) (b k) (b i)) (b i)
      = (∑ i, μ i *
          ∑ k, inner ℝ (covH.secondCovariantDerivative cov S x (b i) (b i) (b k)) (b k)) +
        ∑ i, ∑ k, μ i *
          ((μ i - μ k) * inner ℝ (cov.curvatureTensor x (b i) (b k) (b k)) (b i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hcomm k i, mul_add]
    _ = chengYauOp I S (endoTrace I S) x + (1 / 2 : ℝ) * ∑ i, ∑ j,
          inner ℝ (cov.curvatureTensor x (b i) (b j) (b j)) (b i) * (μ i - μ j) ^ 2 := by
        rw [htrace_term, hcurv_sum]

/-- Under nonnegative sectional curvature at `x`, the curvature sum in the Cheng–Yau Bochner
identity is nonnegative. -/
theorem nonneg_curvature_sum_of_sectionalCurvature_nonneg
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (μ : ι → ℝ)
    (hsec : ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v) :
    0 ≤ ∑ i, ∑ j,
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x (b i) (b j) (b j)) (b i) *
        (μ i - μ j) ^ 2 := by
  classical
  let cov := leviCivitaConnection I M
  have hcov := isMetricCompatible_leviCivitaConnection I (M := M)
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · have horth : Orthonormal ℝ ![b i, b j] := by
      refine (orthonormal_iff_ite (v := ![b i, b j])).2 fun p q ↦ ?_
      have hb := orthonormal_iff_ite.mp b.orthonormal
      fin_cases p <;> fin_cases q <;> simp [hb, hij, Ne.symm hij]
    have hK : 0 ≤ inner ℝ (cov.curvatureTensor x (b i) (b j) (b j)) (b i) := by
      rw [← cov.sectionalCurvature_eq_of_orthonormal hcov x (b i) (b j) horth]
      exact hsec (b i) (b j) horth.linearIndependent
    exact mul_nonneg hK (sq_nonneg _)

end BochnerIdentity

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The identity $(1, 1)$-tensor field on any Riemannian manifold is symmetric. -/
theorem isSymmetricEndo_id [RiemannianBundle (fun x : M ↦ TangentSpace I x)] :
    IsSymmetricEndo (I := I) (fun y : M ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
  intro x u v
  rfl

variable [FiniteDimensional ℝ E]

/-- The identity $(1, 1)$-tensor field is parallel, hence Codazzi. -/
theorem isCodazziEndo_id [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] :
    IsCodazziEndo I (fun y : M ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) := by
  intro x u v
  simp [endoCovDeriv_def, CovariantDerivative.hom_id]

/-- The identity $(1, 1)$-tensor field is divergence-free. -/
@[simp]
theorem endoDiv_id [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (x : M) :
    endoDiv I (fun y : M ↦ ContinuousLinearMap.id ℝ (TangentSpace I y)) x = 0 := by
  simp [endoDiv_def, endoCovDeriv_def, CovariantDerivative.hom_id]

/-- Concrete non-vacuity witness on Euclidean space `EuclideanSpace ℝ (Fin 2)`: the identity
endomorphism field is smooth, symmetric, Codazzi, divergence-free, has trace `2`, squared
Hilbert–Schmidt norm `2`, and its Cheng–Yau operator agrees with the Laplace–Beltrami operator. -/
theorem witness_id_euclidean (x : EuclideanSpace ℝ (Fin 2)) (α : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let idEndo : Π y : EuclideanSpace ℝ (Fin 2),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
      fun y ↦ ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    IsSmoothEndo 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo ∧
      IsSymmetricEndo idEndo ∧
      IsCodazziEndo 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo ∧
      endoDiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo x = 0 ∧
      endoTrace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo x = 2 ∧
      hilbertSchmidtNormSq 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo x = 2 ∧
      chengYauOp 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) idEndo α x =
        laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) α x := by
  refine ⟨isSmoothEndo_id, isSymmetricEndo_id, isCodazziEndo_id, endoDiv_id x, ?_, ?_,
    chengYauOp_id α x⟩
  · rw [endoTrace_def]
    simp [LinearMap.trace_id, TauCeti.finrank_tangentSpace]
  · rw [hilbertSchmidtNormSq_eq_trace_comp isSymmetricEndo_id]
    simp [LinearMap.trace_id, TauCeti.finrank_tangentSpace]

end Witnesses

end Riemannian

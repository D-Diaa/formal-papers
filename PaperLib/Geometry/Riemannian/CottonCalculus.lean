/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.ConformalCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial

import PaperLib.Geometry.GeometricFlowsMinMax.TensorLaplacian
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Sum
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trace
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Cotton Tensor Traces, Covariant Derivative, and First-Slot Divergence

This module develops the conformal curvature calculus of the Cotton tensor on smooth Riemannian
manifolds, together with the multilinear packaging, local orthonormal frame calculus, and local
Riemannian isometry naturality of $\nabla C$:

1. **Multilinear packaging and orthonormal frame helpers**: continuous multilinear wrappers
   `CovariantDerivative.toCLM₃` and `CovariantDerivative.toCLM₄`, orthonormal basis trace
   invariance (`CovariantDerivative.sum_diag_orthonormalBasis_eq`), symmetric–antisymmetric
   contraction vanishing (`CovariantDerivative.sum_symm_mul_antisymm_eq_zero`), finite-sum
   differentiation (`CovariantDerivative.mvfderiv_finset_sum_apply`), Hom-bundle second covariant
   derivatives (`CovariantDerivative.hom_covariantDerivative_eq_secondCovariantDerivative`), and
   metric-compatible local-frame derivative cancellation
   (`CovariantDerivative.IsMetricCompatible.sum_frame_covDeriv_cancel`).
2. **Cotton traces**: vanishing of all three orthonormal traces of the Cotton tensor ($n \ne 2$).
3. **Covariant derivative of the Cotton tensor and first-slot divergence**: the induced
   $(0, 3)$-tensor bundle connection `CovariantDerivative.trilinTensorConn`, smoothness of
   `CovariantDerivative.cottonTensorCLM`, `CovariantDerivative.derivCottonTensor` with its Leibniz
   rule, antisymmetry, algebraic Bianchi cyclic identity, trace-freeness ($n \ne 2$), and the
   universal vanishing of the first-slot divergence $\sum_k (\nabla_{e_k} C)(e_k, u, v) = 0$
   ($n \ge 3$).
4. **Local Riemannian isometry naturality**: preservation of `derivCottonTensor` under smooth
   local Riemannian isometries (`TauCeti.IsLocalRiemannianIsometry.derivCottonTensor_mfderiv`).

## Main declarations

- `CovariantDerivative.toCLM₃`, `CovariantDerivative.toCLM₃_apply`, `CovariantDerivative.toCLM₄`,
  `CovariantDerivative.toCLM₄_apply`, `CovariantDerivative.sum_diag_orthonormalBasis_eq`,
  `CovariantDerivative.sum_symm_mul_antisymm_eq_zero`,
  `CovariantDerivative.mvfderiv_finset_sum_apply`,
  `CovariantDerivative.hom_covariantDerivative_eq_secondCovariantDerivative`,
  `CovariantDerivative.IsMetricCompatible.sum_frame_covDeriv_cancel`,
  `CovariantDerivative.trilinSection`, `CovariantDerivative.trilinTensorConn`,
  `CovariantDerivative.trilinTensorConn_def`, `CovariantDerivative.trilinTensorConn_apply`:
  reusable multilinear continuous packaging, $(0, 3)$-tensor connection, and orthonormal frame
  helpers.
- `CovariantDerivative.sum_cottonTensor_self_second_third_eq_zero`,
  `CovariantDerivative.IsMetricCompatible.sum_cottonTensor_self_first_second_eq_zero`,
  `CovariantDerivative.sum_cottonTensor_self_first_second_eq_zero`,
  `CovariantDerivative.IsMetricCompatible.sum_cottonTensor_self_first_third_eq_zero`,
  `CovariantDerivative.sum_cottonTensor_self_first_third_eq_zero`:
  vanishing of all three orthonormal traces of the Cotton tensor.
- `CovariantDerivative.cottonTensorCLM`, `CovariantDerivative.contMDiff_cottonTensorCLM`,
  `CovariantDerivative.derivCottonTensor`, `CovariantDerivative.derivCottonTensor_def`,
  `CovariantDerivative.derivCottonTensor_apply_of_mdifferentiableAt`,
  `CovariantDerivative.derivCottonTensor_antisymm_last`,
  `CovariantDerivative.IsMetricCompatible.derivCottonTensor_cyclic_eq_zero`,
  `CovariantDerivative.derivCottonTensor_cyclic_eq_zero`,
  `CovariantDerivative.sum_derivCottonTensor_self_second_third_eq_zero`,
  `CovariantDerivative.IsMetricCompatible.sum_derivCottonTensor_self_first_second_eq_zero`,
  `CovariantDerivative.sum_derivCottonTensor_self_first_second_eq_zero`,
  `CovariantDerivative.IsMetricCompatible.sum_derivCottonTensor_self_first_third_eq_zero`,
  `CovariantDerivative.sum_derivCottonTensor_self_first_third_eq_zero`,
  `CovariantDerivative.sum_derivCottonTensor_self_first_eq_zero`:
  covariant derivative of the Cotton tensor, algebraic symmetries, trace-freeness, and vanishing of
  its first-slot divergence.
- `TauCeti.IsLocalRiemannianIsometry.derivCottonTensor_mfderiv`:
  naturality of `derivCottonTensor` under local Riemannian isometries.
-/

public noncomputable section

open Bundle FiberBundle Filter Function Manifold Module Set
open TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace CovariantDerivative

/-! ### 0. Multilinear Continuous Packaging & Orthonormal Frame Helpers -/

section Helpers

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Package a real trilinear map on a finite-dimensional inner product space as an iterated
continuous linear map. -/
def toCLM₃ [FiniteDimensional ℝ W] (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (T u).toContinuousBilinearMap
      map_add' := fun u₁ u₂ ↦ by ext v w; simp
      map_smul' := fun c u ↦ by ext v w; simp }

/-- Evaluation of `toCLM₃` agrees with `T`. -/
@[simp, grind =]
theorem toCLM₃_apply [FiniteDimensional ℝ W]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v w : W) :
    toCLM₃ T u v w = T u v w := by
  rw [toCLM₃]
  rfl

/-- Package a real quadrilinear map on a finite-dimensional inner product space as an iterated
continuous linear map. -/
def toCLM₄ [FiniteDimensional ℝ W] (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) :
    W →L[ℝ] W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ toCLM₃ (T u)
      map_add' := fun u₁ u₂ ↦ by ext v w z; simp
      map_smul' := fun c u ↦ by ext v w z; simp }

/-- Evaluation of `toCLM₄` agrees with `T`. -/
@[simp, grind =]
theorem toCLM₄_apply [FiniteDimensional ℝ W]
    (T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (u v w z : W) :
    toCLM₄ T u v w z = T u v w z := by
  rw [toCLM₄]
  rfl

/-- Orthonormal basis invariance of the diagonal sum of any real bilinear form. -/
theorem sum_diag_orthonormalBasis_eq [FiniteDimensional ℝ W]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (e₁ : OrthonormalBasis ι₁ ℝ W) (e₂ : OrthonormalBasis ι₂ ℝ W) :
    ∑ i, B (e₁ i) (e₁ i) = ∑ j, B (e₂ j) (e₂ j) := by
  rw [← TauCeti.bilinFormTrace_eq_sum B e₁, TauCeti.bilinFormTrace_eq_sum B e₂]

/-- Vanishing of the contraction of a symmetric bilinear form against an antisymmetric bilinear
form on any indexed family of vectors. -/
theorem sum_symm_mul_antisymm_eq_zero {ι : Type*} [Fintype ι] (a : ι → W)
    (S A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hS : ∀ u v, S u v = S v u) (hA : ∀ u v, A u v = -A v u) :
    ∑ i, ∑ j, S (a i) (a j) * A (a i) (a j) = 0 := by
  have hswap : ∑ i, ∑ j, S (a i) (a j) * A (a i) (a j) =
      -∑ i, ∑ j, S (a i) (a j) * A (a i) (a j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hS (a j) (a i), hA (a j) (a i)]
    ring
  linarith

end Helpers

section FrameHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Directional derivative of a finite sum of differentiable scalar functions at `x`. -/
theorem mvfderiv_finset_sum_apply {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, MDiffAt (f i) x) (d : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ i ∈ s, f i y) x d = ∑ i ∈ s, mvfderiv I (f i) x d := by
  have hfun : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  have hH : HasMFDerivAt I 𝓘(ℝ) (∑ i ∈ s, f i) x (∑ i ∈ s, mvfderiv I (f i) x) :=
    HasMFDerivAt.sum fun i hi ↦ (hf i hi).hasMFDerivAt
  rw [hfun, mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]
  exact _root_.sum_apply ..

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Pointwise identification between `covT.hom covV (covV σ)` and `secondCovariantDerivative` for
any smooth section `σ` of a smooth vector bundle `V`. -/
theorem hom_covariantDerivative_eq_secondCovariantDerivative [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
    [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    (covV : CovariantDerivative I F V) [ContMDiffCovariantDerivative covV ∞]
    (covT : CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ : Π y : M, V y} (hσ : CMDiff ∞ (T% σ)) (x : M) (d z : TangentSpace I x) :
    covT.hom covV (fun y ↦ covV σ y) x d z = covV.secondCovariantDerivative covT σ x d z := by
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hdσ : CMDiff ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] F)
      (E := fun w ↦ TangentSpace I w →L[ℝ] V w) y (covV σ y)) :=
    contMDiffOn_univ.mp
      (ContMDiffCovariantDerivative.contMDiff.contMDiff (by simpa using hσ.contMDiffOn))
  rw [CovariantDerivative.hom_apply covT covV (hdσ.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) d,
    CovariantDerivative.secondCovariantDerivative_apply covV covT hσ x hZ d]

/-- In a local orthonormal frame `u` around `x`, metric compatibility makes the connection
coefficients skew-symmetric, cancelling `∑ i, (Φ (∇_d u_i, u_i) + Φ (u_i, ∇_d u_i)) = 0` for
every bilinear form `Φ` on `T_x M`. -/
theorem IsMetricCompatible.sum_frame_covDeriv_cancel
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    {U : Set M} (hU : IsOpen U) {x : M} (hxU : x ∈ U)
    {u : Fin (finrank ℝ E) → Π y : M, TangentSpace I y}
    (hu_at : ∀ i, MDiffAt (T% (u i)) x)
    (hu_ortho : ∀ y ∈ U, Orthonormal ℝ (fun i ↦ u i y))
    (Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (d : TangentSpace I x) :
    ∑ i, (Φ (cov (u i) x d) (u i x) + Φ (u i x) (cov (u i) x d)) = 0 := by
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hu_ortho x hxU)
      ((hu_ortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
  have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := by simp [bx, OrthonormalBasis.coe_mk]
  have hskew (i j : Fin (finrank ℝ E)) :
      inner ℝ (cov (u i) x d) (u j x) + inner ℝ (u i x) (cov (u j) x d) = 0 := by
    have hconst : (fun y ↦ inner ℝ (u i y) (u j y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact orthonormal_iff_ite.mp (hu_ortho y hy) i j
    have hm := hcov.mvfderiv_inner_eq (extend E d) (hu_at i) (hu_at j)
    rw [hconst.mvfderiv_eq, mvfderiv_const] at hm
    simpa [extend_apply_self] using hm.symm
  have h1 (i : Fin (finrank ℝ E)) :
      Φ (cov (u i) x d) (u i x) = ∑ j, inner ℝ (u j x) (cov (u i) x d) * Φ (u j x) (u i x) := by
    conv_lhs => rw [← bx.sum_repr' (cov (u i) x d)]
    simp only [hbx, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have h2 (i : Fin (finrank ℝ E)) :
      Φ (u i x) (cov (u i) x d) = ∑ j, inner ℝ (u j x) (cov (u i) x d) * Φ (u i x) (u j x) := by
    conv_lhs => rw [← bx.sum_repr' (cov (u i) x d)]
    simp only [hbx, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [h1, h2]
  rw [Finset.sum_comm (f := fun i j ↦ inner ℝ (u j x) (cov (u i) x d) * Φ (u j x) (u i x)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hs := hskew j i
  rw [real_inner_comm _ (u i x)]
  linear_combination Φ (u i x) (u j x) * hs

end FrameHelpers

section TrilinTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Total-space section packaging for a `(0, 3)`-tensor field on `M`. -/
abbrev trilinSection
    (T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    M → TotalSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    x (T x)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- The induced connection on `(0, 3)`-tensors associated to `cov`. -/
def trilinTensorConn :
    CovariantDerivative I (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :=
  cov.hom (cov.hom (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ)))

/-- Unfolding identity for `CovariantDerivative.trilinTensorConn`. -/
theorem trilinTensorConn_def :
    cov.trilinTensorConn =
      cov.hom (cov.hom (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ))) := by
  rw [trilinTensorConn]

/-- Smoothness of the induced `(0, 3)`-tensor connection associated to a smooth connection `cov`. -/
instance instContMDiffCovariantDerivativeTrilinTensorConn [T2Space M]
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative cov.trilinTensorConn ∞ := by
  dsimp only [trilinTensorConn]
  infer_instance

/-- Evaluation of a `(0, 3)`-tensor connection on vector fields differentiable at `x`. -/
theorem trilinTensorConn_apply
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    {U V W : Π y : M, TangentSpace I y} {x : M}
    (hT : MDiffAt (trilinSection T) x)
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (d : TangentSpace I x) :
    cov.trilinTensorConn T x d (U x) (V x) (W x) =
      mvfderiv I (fun y ↦ T y (U y) (V y) (W y)) x d -
        T x (cov U x d) (V x) (W x) -
        T x (U x) (cov V x d) (W x) -
        T x (U x) (V x) (cov W x d) := by
  have hTU := hT.clm_bundle_apply hU
  have hTUV := hTU.clm_bundle_apply hV
  have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ L (V x) (W x))
    (CovariantDerivative.hom_apply cov
      (cov.hom (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ))) hT hU d)
  have h2 := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (W x))
    (CovariantDerivative.hom_apply cov
      (cov.hom (CovariantDerivative.trivial (I := I) (M := M) ℝ)) hTU hV d)
  have h3 := CovariantDerivative.hom_apply cov
    (CovariantDerivative.trivial (I := I) (M := M) ℝ) hTUV hW d
  have htriv : CovariantDerivative.trivial (I := I) (M := M) ℝ
      (fun y ↦ T y (U y) (V y) (W y)) x d = mvfderiv I (fun y ↦ T y (U y) (V y) (W y)) x d :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L d)
      (CovariantDerivative.trivial_apply (I := I) (F := ℝ) (fun y ↦ T y (U y) (V y) (W y)) x)
  simp only [sub_apply, htriv] at h1 h2 h3
  dsimp only [trilinTensorConn]
  linarith

end TrilinTensor

/-! ### 1. Cotton Traces, Covariant Derivative, and First-Slot Divergence -/

section CottonCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative cov ∞]

/-- The `(2, 3)`-trace of the Cotton tensor vanishes identically in every dimension, by
antisymmetry in its last two arguments: `∑ i, C(u, e i, e i) = 0`. -/
theorem sum_cottonTensor_self_second_third_eq_zero {ι : Type*} [Fintype ι] (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u : TangentSpace I x) :
    ∑ i, cov.cottonTensor x u (e i) (e i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [cottonTensor_apply]

section SmoothCotton

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

variable {cov} in
/-- **First-second trace of the Cotton tensor**: for a metric-compatible torsion-free connection in
dimension `n ≠ 2`, `∑ i, C(e i, e i, w) = 0` in any orthonormal basis `e`. -/
theorem IsMetricCompatible.sum_cottonTensor_self_first_second_eq_zero {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    ∑ i, cov.cottonTensor x (e i) (e i) w = 0 := by
  have hn2 : (finrank ℝ E : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  have hb1 := hcov.sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x e w
  have hb2 := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht x e w
  have hcard : (Fintype.card ι : ℝ) = (finrank ℝ E : ℝ) := by
    have hfin := Module.finrank_eq_card_basis e.toBasis
    rw [TauCeti.finrank_tangentSpace] at hfin
    exact_mod_cast hfin.symm
  simp only [cottonTensor_apply, hcov.derivSchoutenTensor_eq, e.inner_eq_one, mul_one,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, div_mul_eq_mul_div,
    e.sum_apply_mul_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  by_cases hn1 : (finrank ℝ E : ℝ) - 1 = 0
  · have hdim1 : finrank ℝ E ≤ 1 := by
      have h1 : (finrank ℝ E : ℝ) = 1 := sub_eq_zero.mp hn1
      exact_mod_cast h1.le
    have hzero : cov.scalarCurvature = 0 := funext fun y ↦
      cov.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero y
        (cov.curvatureTensor_eq_zero_of_finrank_le_one y
          (by rwa [TauCeti.finrank_tangentSpace]))
    have hric_const : ∀ y, cov.ricciTensor y = 0 := fun y ↦
      cov.ricciTensor_eq_zero_of_finrank_le_one y hdim1
    have hderiv_ric : cov.derivRicciTensor x = 0 := by
      ext a b c
      obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
      obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
      rw [cov.derivRicciTensor_apply ((hA x).mdifferentiableAt (by simp))
        ((hB x).mdifferentiableAt (by simp)) c,
        show (fun y ↦ cov.ricciTensor y (A y) (B y)) = fun _ ↦ 0 from
          funext fun y ↦ by simp [hric_const],
        mvfderiv_const]
      simp [hric_const]
    have hdiv1 : ∑ i, cov.derivRicciTensor x (e i) (e i) w = 0 := by simp [hderiv_ric]
    have hdiv2 : ∑ i, cov.derivRicciTensor x (e i) w (e i) = 0 := by simp [hderiv_ric]
    rw [hdiv1, hdiv2, hzero]
    simp
  · field_simp
    linear_combination ((finrank ℝ E : ℝ) - 1) * (2 * hb1 - hb2)

/-- **First-second trace of the Levi-Civita Cotton tensor** (`dim M ≠ 2`):
`∑ i, C(e i, e i, w) = 0`. -/
theorem sum_cottonTensor_self_first_second_eq_zero {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w : TangentSpace I x) :
    ∑ i, (leviCivitaConnection I M).cottonTensor x (e i) (e i) w = 0 :=
  (isMetricCompatible_leviCivitaConnection I).sum_cottonTensor_self_first_second_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) hn x e w

variable {cov} in
/-- **First-third trace of the Cotton tensor**: for a metric-compatible torsion-free connection in
dimension `n ≠ 2`, `∑ i, C(e i, v, e i) = 0` in any orthonormal basis `e`. -/
theorem IsMetricCompatible.sum_cottonTensor_self_first_third_eq_zero {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    ∑ i, cov.cottonTensor x (e i) v (e i) = 0 := by
  have hanti (i : ι) : cov.cottonTensor x (e i) v (e i) = -cov.cottonTensor x (e i) (e i) v :=
    cov.cottonTensor_antisymm_last x (e i) v (e i)
  simp_rw [hanti, Finset.sum_neg_distrib,
    hcov.sum_cottonTensor_self_first_second_eq_zero ht hn x e v, neg_zero]

/-- **First-third trace of the Levi-Civita Cotton tensor** (`dim M ≠ 2`):
`∑ i, C(e i, v, e i) = 0`. -/
theorem sum_cottonTensor_self_first_third_eq_zero {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v : TangentSpace I x) :
    ∑ i, (leviCivitaConnection I M).cottonTensor x (e i) v (e i) = 0 :=
  (isMetricCompatible_leviCivitaConnection I).sum_cottonTensor_self_first_third_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) hn x e v

end SmoothCotton

/-- The Cotton tensor packaged as a continuous `(0, 3)`-tensor at `x : M`. -/
def cottonTensorCLM (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  toCLM₃ (cov.cottonTensor x)

/-- Evaluation of `cottonTensorCLM` agrees with `cottonTensor`. -/
@[simp, grind =]
theorem cottonTensorCLM_apply (x : M) (u v w : TangentSpace I x) :
    cov.cottonTensorCLM x u v w = cov.cottonTensor x u v w := by
  rw [cottonTensorCLM]
  rfl

/-- **Covariant derivative of the Cotton tensor**: `cov.derivCottonTensor x d u v w =
(∇_d C)(u, v, w)`, defined via the induced connection on `(0, 3)`-tensors and continuous and linear
in all four tangent arguments `d, u, v, w`. -/
def derivCottonTensor (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  cov.trilinTensorConn cov.cottonTensorCLM x

/-- Unfolding identity for `CovariantDerivative.derivCottonTensor`. -/
theorem derivCottonTensor_def (x : M) :
    cov.derivCottonTensor x = cov.trilinTensorConn cov.cottonTensorCLM x := by
  rw [derivCottonTensor]

section SmoothDerivCotton

variable [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- Smoothness of the Schouten `(0, 2)`-tensor field. -/
private theorem contMDiff_schoutenCLM :
    CMDiff ∞ (bilinTensorSection I M
      (fun y ↦ (cov.schoutenTensor y).toContinuousBilinearMap)) := by
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.schoutenTensor y).toContinuousBilinearMap
  apply (TauCeti.Manifold.contMDiff_hom_iff P).2
  intro A hA
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ P y (A y))).2
  intro B hB z
  simp only [contMDiffAt_totalSpace_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply]
  refine ⟨contMDiffAt_id, ?_⟩
  have hfun : (fun y ↦ P y (A y) (B y)) =
      fun y ↦ ((finrank ℝ E : ℝ) - 2)⁻¹ *
        (cov.ricciTensor y (A y) (B y) - cov.scalarCurvature y /
          (2 * ((finrank ℝ E : ℝ) - 1)) * inner ℝ (A y) (B y)) := by
    funext y
    simp only [P, LinearMap.toContinuousBilinearMap_apply, schoutenTensor_apply,
      TauCeti.finrank_tangentSpace]
  rw [hfun]
  have hAB := ContMDiff.inner_bundle (IB := I) (F := E)
    (E := fun y : M ↦ TangentSpace I y) (b := id) hA hB
  exact contMDiffAt_const.mul ((cov.contMDiffAt_ricciTensor_apply (hA z) (hB z)).sub
    (((cov.contMDiff_scalarCurvature z).div_const _).mul (hAB z)))

/-- Smoothness of `derivSchoutenTensor` evaluated on smooth vector fields. -/
private theorem contMDiff_derivSchoutenTensor_apply {A B Z : Π y : M, TangentSpace I y}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hZ : CMDiff ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (Z y)) := by
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (cov.schoutenTensor y).toContinuousBilinearMap
  have hP := cov.contMDiff_schoutenCLM
  have hpair (C D : Π y : M, TangentSpace I y) (hC : CMDiff ∞ (T% C)) (hD : CMDiff ∞ (T% D)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ P y (C y) (D y)) := fun z ↦
    (contMDiffAt_totalSpace_iff.mp
      ((hP z).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hC z) (hD z))).2
  have heq : (fun y ↦ cov.derivSchoutenTensor y (A y) (B y) (Z y)) =
      fun y ↦ mvfderiv I (fun w ↦ P w (A w) (B w)) y (Z y) -
        P y (cov A y (Z y)) (B y) - P y (A y) (cov B y (Z y)) := by
    funext y
    exact cov.derivSchoutenTensor_apply ((hA y).mdifferentiableAt (by simp))
      ((hB y).mdifferentiableAt (by simp)) (Z y)
  have hcA : CMDiff ∞ (T% (fun y ↦ cov A y (Z y))) :=
    cov.contMDiff_apply hZ (by simpa using hA)
  have hcB : CMDiff ∞ (T% (fun y ↦ cov B y (Z y))) :=
    cov.contMDiff_apply hZ (by simpa using hB)
  rw [heq]
  exact ((((hpair A B hA hB).contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hZ).sub
    (hpair _ B hcA hB)).sub (hpair A _ hA hcB)

/-- Smoothness of `cottonTensorCLM` as a section of the `(0, 3)`-tensor bundle. -/
theorem contMDiff_cottonTensorCLM : CMDiff ∞ (trilinSection cov.cottonTensorCLM) := by
  apply (TauCeti.Manifold.contMDiff_hom_iff cov.cottonTensorCLM).2
  intro U hU
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ cov.cottonTensorCLM y (U y))).2
  intro V hV
  apply (TauCeti.Manifold.contMDiff_hom_iff (fun y ↦ cov.cottonTensorCLM y (U y) (V y))).2
  intro W hW x
  simp only [contMDiffAt_totalSpace_iff, Trivial.fiberBundle_trivializationAt',
    Trivial.trivialization_apply]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa only [cottonTensorCLM_apply, cottonTensor_apply] using
    ((cov.contMDiff_derivSchoutenTensor_apply hU hV hW x).sub
      (cov.contMDiff_derivSchoutenTensor_apply hU hW hV x))

/-- **Leibniz rule for the covariant derivative of the Cotton tensor** on vector fields
differentiable at `x`:
`(∇_d C)(U, V, W) = d(C(U, V, W)) - C(∇_d U, V, W) - C(U, ∇_d V, W) - C(U, V, ∇_d W)`. -/
theorem derivCottonTensor_apply_of_mdifferentiableAt
    {U V W : Π y : M, TangentSpace I y} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (hW : MDiffAt (T% W) x)
    (d : TangentSpace I x) :
    cov.derivCottonTensor x d (U x) (V x) (W x) =
      mvfderiv I (fun y ↦ cov.cottonTensor y (U y) (V y) (W y)) x d -
        cov.cottonTensor x (cov U x d) (V x) (W x) -
        cov.cottonTensor x (U x) (cov V x d) (W x) -
        cov.cottonTensor x (U x) (V x) (cov W x d) := by
  simpa only [derivCottonTensor_def, cottonTensorCLM_apply] using
    cov.trilinTensorConn_apply ((cov.contMDiff_cottonTensorCLM x).mdifferentiableAt (by simp))
      hU hV hW d

/-- `derivCottonTensor` is antisymmetric in its last two arguments:
`(∇_d C)(u, v, w) = -(∇_d C)(u, w, v)`. -/
theorem derivCottonTensor_antisymm_last (x : M) (d u v w : TangentSpace I x) :
    cov.derivCottonTensor x d u v w = -cov.derivCottonTensor x d u w v := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hUx : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVx : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hWx : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ cov.cottonTensor y (U y) (V y) (W y)) =
      -(fun y ↦ cov.cottonTensor y (U y) (W y) (V y)) :=
    funext fun y ↦ cov.cottonTensor_antisymm_last y (U y) (V y) (W y)
  rw [cov.derivCottonTensor_apply_of_mdifferentiableAt hUx hVx hWx d,
    cov.derivCottonTensor_apply_of_mdifferentiableAt hUx hWx hVx d, hfun, mvfderiv_neg]
  simp only [neg_apply,
    cov.cottonTensor_antisymm_last x (cov U x d) (V x) (W x),
    cov.cottonTensor_antisymm_last x (U x) (cov V x d) (W x),
    cov.cottonTensor_antisymm_last x (U x) (V x) (cov W x d)]
  ring

variable {cov} in
/-- **Algebraic Bianchi cyclic sum for `derivCottonTensor`** of a metric-compatible torsion-free
connection: `(∇_d C)(u, v, w) + (∇_d C)(v, w, u) + (∇_d C)(w, u, v) = 0`. -/
theorem IsMetricCompatible.derivCottonTensor_cyclic_eq_zero
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (x : M) (d u v w : TangentSpace I x) :
    cov.derivCottonTensor x d u v w + cov.derivCottonTensor x d v w u +
      cov.derivCottonTensor x d w u v = 0 := by
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hUx : MDiffAt (T% U) x := (hU x).mdifferentiableAt (by simp)
  have hVx : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hWx : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hcd (A B Z : Π y : M, TangentSpace I y) (hA : MDiffAt (T% A) x)
      (hB : MDiffAt (T% B) x) (hZ : MDiffAt (T% Z) x) :
      MDiffAt (fun y ↦ cov.cottonTensor y (A y) (B y) (Z y)) x := by
    have hc := (((cov.contMDiff_cottonTensorCLM x).mdifferentiableAt (by simp)).clm_bundle_apply
      hA).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hB hZ
    rw [mdifferentiableAt_totalSpace] at hc
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
      cottonTensorCLM_apply] using hc.2
  have hsum_zero : (fun y ↦ cov.cottonTensor y (U y) (V y) (W y) +
      cov.cottonTensor y (V y) (W y) (U y) + cov.cottonTensor y (W y) (U y) (V y)) =
      fun _ ↦ 0 :=
    funext fun y ↦ IsMetricCompatible.cottonTensor_cyclic_eq_zero (cov := cov) hcov ht y
      (U y) (V y) (W y)
  have hm0 : mvfderiv I (fun y ↦ cov.cottonTensor y (U y) (V y) (W y)) x d +
      mvfderiv I (fun y ↦ cov.cottonTensor y (V y) (W y) (U y)) x d +
      mvfderiv I (fun y ↦ cov.cottonTensor y (W y) (U y) (V y)) x d = 0 := by
    have h1 := mvfderiv_fun_add ((hcd U V W hUx hVx hWx).add (hcd V W U hVx hWx hUx))
      (hcd W U V hWx hUx hVx)
    have h2 := mvfderiv_fun_add (hcd U V W hUx hVx hWx) (hcd V W U hVx hWx hUx)
    change mvfderiv I ((fun y ↦ cov.cottonTensor y (U y) (V y) (W y)) +
      (fun y ↦ cov.cottonTensor y (V y) (W y) (U y))) x = _ at h2
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L d) h1
    change mvfderiv I (fun y ↦ cov.cottonTensor y (U y) (V y) (W y) +
      cov.cottonTensor y (V y) (W y) (U y) + cov.cottonTensor y (W y) (U y) (V y)) x d = _
      at happ
    rw [hsum_zero, mvfderiv_const, h2] at happ
    simpa only [zero_apply, add_apply] using happ.symm
  rw [cov.derivCottonTensor_apply_of_mdifferentiableAt hUx hVx hWx d,
    cov.derivCottonTensor_apply_of_mdifferentiableAt hVx hWx hUx d,
    cov.derivCottonTensor_apply_of_mdifferentiableAt hWx hUx hVx d]
  have hc1 := IsMetricCompatible.cottonTensor_cyclic_eq_zero (cov := cov) hcov ht x
    (cov U x d) (V x) (W x)
  have hc2 := IsMetricCompatible.cottonTensor_cyclic_eq_zero (cov := cov) hcov ht x
    (U x) (cov V x d) (W x)
  have hc3 := IsMetricCompatible.cottonTensor_cyclic_eq_zero (cov := cov) hcov ht x
    (U x) (V x) (cov W x d)
  linarith

/-- **Algebraic Bianchi cyclic sum for the Levi-Civita `derivCottonTensor`**:
`(∇_d C)(u, v, w) + (∇_d C)(v, w, u) + (∇_d C)(w, u, v) = 0`. -/
theorem derivCottonTensor_cyclic_eq_zero (x : M) (d u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivCottonTensor x d u v w +
      (leviCivitaConnection I M).derivCottonTensor x d v w u +
      (leviCivitaConnection I M).derivCottonTensor x d w u v = 0 :=
  (isMetricCompatible_leviCivitaConnection I).derivCottonTensor_cyclic_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) x d u v w

/-- The `(2, 3)`-trace of `derivCottonTensor` vanishes in every orthonormal basis:
`∑ i, (∇_d C)(u, e i, e i) = 0`. -/
theorem sum_derivCottonTensor_self_second_third_eq_zero {ι : Type*} [Fintype ι] (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d u : TangentSpace I x) :
    ∑ i, cov.derivCottonTensor x d u (e i) (e i) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h := cov.derivCottonTensor_antisymm_last x d u (e i) (e i)
  linarith

variable {cov} in
/-- The `(1, 2)`-trace of `derivCottonTensor` vanishes for a metric-compatible torsion-free
connection in dimension `n ≠ 2`: `∑ i, (∇_d C)(e i, e i, w) = 0`. -/
theorem IsMetricCompatible.sum_derivCottonTensor_self_first_second_eq_zero {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d w : TangentSpace I x) :
    ∑ i, cov.derivCottonTensor x d (e i) (e i) w = 0 := by
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hu_ortho x hxU)
      ((hu_ortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
  have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := by simp [bx, OrthonormalBasis.coe_mk]
  let B : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ cov.derivCottonTensor x d a b (W x))
      (by simp) (by simp) (by simp) (by simp)
  rw [show ∑ i, cov.derivCottonTensor x d (e i) (e i) (W x) = ∑ i, B (e i) (e i) from rfl,
    sum_diag_orthonormalBasis_eq B e bx]
  simp only [B, LinearMap.mk₂_apply, hbx]
  have hu_at (i : Fin (finrank ℝ E)) : MDiffAt (T% (u i)) x :=
    (hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp)
  have hW_at : MDiffAt (T% W) x := (hW x).mdifferentiableAt (by simp)
  have hterm_diff (i : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ cov.cottonTensor y (u i y) (u i y) (W y)) x := by
    have hc := (((cov.contMDiff_cottonTensorCLM x).mdifferentiableAt (by simp)).clm_bundle_apply
      (hu_at i)).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hu_at i) hW_at
    rw [mdifferentiableAt_totalSpace] at hc
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
      cottonTensorCLM_apply] using hc.2
  have hev : (fun y ↦ ∑ i, cov.cottonTensor y (u i y) (u i y) (W y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hu_ortho y hy)
        ((hu_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
    simpa [by_, OrthonormalBasis.coe_mk] using
      hcov.sum_cottonTensor_self_first_second_eq_zero ht hn y by_ (W y)
  have hd_sum : ∑ i, mvfderiv I (fun y ↦ cov.cottonTensor y (u i y) (u i y) (W y)) x d = 0 := by
    rw [← mvfderiv_finset_sum_apply Finset.univ (fun i _ ↦ hterm_diff i) d,
      hev.mvfderiv_eq, mvfderiv_const]
    rfl
  let Φ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ cov.cottonTensor x a b (W x))
      (by simp) (by simp) (by simp) (by simp)
  have hcancel := hcov.sum_frame_covDeriv_cancel hU hxU hu_at hu_ortho Φ d
  simp only [Φ, LinearMap.mk₂_apply, Finset.sum_add_distrib] at hcancel
  have htrW : ∑ i, cov.cottonTensor x (u i x) (u i x) (cov W x d) = 0 := by
    simpa only [hbx] using
      hcov.sum_cottonTensor_self_first_second_eq_zero ht hn x bx (cov W x d)
  have hleib (i : Fin (finrank ℝ E)) :=
    cov.derivCottonTensor_apply_of_mdifferentiableAt (hu_at i) (hu_at i) hW_at d
  simp_rw [hleib]
  simp only [Finset.sum_sub_distrib]
  linarith

/-- The `(1, 2)`-trace of the Levi-Civita `derivCottonTensor` vanishes (`dim M ≠ 2`):
`∑ i, (∇_d C)(e i, e i, w) = 0`. -/
theorem sum_derivCottonTensor_self_first_second_eq_zero {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (d w : TangentSpace I x) :
    ∑ i, (leviCivitaConnection I M).derivCottonTensor x d (e i) (e i) w = 0 :=
  (isMetricCompatible_leviCivitaConnection I).sum_derivCottonTensor_self_first_second_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) hn x e d w

variable {cov} in
/-- The `(1, 3)`-trace of `derivCottonTensor` vanishes for a metric-compatible torsion-free
connection in dimension `n ≠ 2`: `∑ i, (∇_d C)(e i, v, e i) = 0`. -/
theorem IsMetricCompatible.sum_derivCottonTensor_self_first_third_eq_zero {ι : Type*} [Fintype ι]
    (hcov : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) cov)
    (ht : cov.torsion = 0) (hn : finrank ℝ E ≠ 2) (x : M)
    (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (d v : TangentSpace I x) :
    ∑ i, cov.derivCottonTensor x d (e i) v (e i) = 0 := by
  have hanti (i : ι) :
      cov.derivCottonTensor x d (e i) v (e i) = -cov.derivCottonTensor x d (e i) (e i) v :=
    cov.derivCottonTensor_antisymm_last x d (e i) v (e i)
  simp_rw [hanti, Finset.sum_neg_distrib,
    hcov.sum_derivCottonTensor_self_first_second_eq_zero ht hn x e d v, neg_zero]

/-- The `(1, 3)`-trace of the Levi-Civita `derivCottonTensor` vanishes (`dim M ≠ 2`):
`∑ i, (∇_d C)(e i, v, e i) = 0`. -/
theorem sum_derivCottonTensor_self_first_third_eq_zero {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (d v : TangentSpace I x) :
    ∑ i, (leviCivitaConnection I M).derivCottonTensor x d (e i) v (e i) = 0 :=
  (isMetricCompatible_leviCivitaConnection I).sum_derivCottonTensor_self_first_third_eq_zero
    (torsion_leviCivitaConnection_eq_zero I) hn x e d v

private theorem derivCottonTensor_leviCivita_eq_sub_secondCovariantDerivative
    (x : M) (d a b c : TangentSpace I x) :
    (leviCivitaConnection I M).derivCottonTensor x d a b c =
      (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (fun y ↦ ((leviCivitaConnection I M).schoutenTensor y).toContinuousBilinearMap)
          x d c a b -
        (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
          (fun y ↦ ((leviCivitaConnection I M).schoutenTensor y).toContinuousBilinearMap)
          x d b a c := by
  let lc := leviCivitaConnection I M
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (lc.schoutenTensor y).toContinuousBilinearMap
  have hP_smooth : CMDiff ∞ (bilinTensorSection I M P) := lc.contMDiff_schoutenCLM
  have hP_conn (y : M) (u v w : TangentSpace I y) :
      bilinTensorConn I M P y w u v = lc.derivSchoutenTensor y u v w := by
    rw [lc.derivSchoutenTensor_def y]
    exact bilinTensorConn_eq_derivBilinearTensor I M ((hP_smooth y).mdifferentiableAt (by simp))
      u v w
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq I E ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ b
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ c
  have hAx : MDiffAt (T% A) x := (hA x).mdifferentiableAt (by simp)
  have hBx : MDiffAt (T% B) x := (hB x).mdifferentiableAt (by simp)
  have hCx : MDiffAt (T% C) x := (hC x).mdifferentiableAt (by simp)
  have hdP1 : CMDiff ∞ (bilinTensorSection I M (fun y ↦ bilinTensorConn I M P y (C y))) :=
    (bilinTensorConn I M).contMDiff_apply hC (by simpa using hP_smooth)
  have hdP2 : CMDiff ∞ (bilinTensorSection I M (fun y ↦ bilinTensorConn I M P y (B y))) :=
    (bilinTensorConn I M).contMDiff_apply hB (by simpa using hP_smooth)
  have h1 := bilinTensorConn_apply I M ((hdP1 x).mdifferentiableAt (by simp)) hAx hBx d
  have h2 := bilinTensorConn_apply I M ((hdP2 x).mdifferentiableAt (by simp)) hAx hCx d
  have hs1 := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (A x) (B x))
    (CovariantDerivative.secondCovariantDerivative_apply
      (bilinTensorConn I M) lc hP_smooth x hC d)
  have hs2 := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (A x) (C x))
    (CovariantDerivative.secondCovariantDerivative_apply
      (bilinTensorConn I M) lc hP_smooth x hB d)
  simp only [FunLike.coe_sub, Pi.sub_apply] at hs1 hs2
  have hfun : (fun y ↦ lc.cottonTensor y (A y) (B y) (C y)) =
      (fun y ↦ bilinTensorConn I M P y (C y) (A y) (B y)) -
        fun y ↦ bilinTensorConn I M P y (B y) (A y) (C y) := by
    funext y
    simp only [cottonTensor_apply, Pi.sub_apply, hP_conn]
  have hm1 : MDiffAt (fun y ↦ bilinTensorConn I M P y (C y) (A y) (B y)) x := by
    have hc := ((hdP1 x).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hAx hBx
    rw [mdifferentiableAt_totalSpace] at hc
    exact hc.2
  have hm2 : MDiffAt (fun y ↦ bilinTensorConn I M P y (B y) (A y) (C y)) x := by
    have hc := ((hdP2 x).mdifferentiableAt (by simp)).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hAx hCx
    rw [mdifferentiableAt_totalSpace] at hc
    exact hc.2
  rw [lc.derivCottonTensor_apply_of_mdifferentiableAt hAx hBx hCx d, hfun,
    mvfderiv_sub hm1 hm2, sub_apply]
  simp only [cottonTensor_apply, ← hP_conn] at *
  linarith

private theorem sum_secondCovariantDerivative_schouten_eq_hessian {ι : Type*} [Fintype ι]
    (hn : finrank ℝ E ≠ 2) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (w z : TangentSpace I x) :
    ∑ k, (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
        (fun y ↦ ((leviCivitaConnection I M).schoutenTensor y).toContinuousBilinearMap)
        x w (e k) (e k) z =
      hessian I (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂
        ((leviCivitaConnection I M).schoutenTensor y).toContinuousBilinearMap)) x w z := by
  let lc := leviCivitaConnection I M
  have hmc : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) lc :=
    isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : lc.torsion = 0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (lc.schoutenTensor y).toContinuousBilinearMap
  have hP_smooth : CMDiff ∞ (bilinTensorSection I M P) := lc.contMDiff_schoutenCLM
  have hP_conn (y : M) (a b c : TangentSpace I y) :
      bilinTensorConn I M P y c a b = lc.derivSchoutenTensor y a b c := by
    rw [lc.derivSchoutenTensor_def y]
    exact bilinTensorConn_eq_derivBilinearTensor I M ((hP_smooth y).mdifferentiableAt (by simp))
      a b c
  obtain ⟨U, hU, hxU, f, hf_frame, hf_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  let bx : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (hf_ortho x hxU)
      ((hf_ortho x hxU).linearIndependent.span_eq_top_of_card_eq_finrank'
        (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
  have hbx (i : Fin (finrank ℝ E)) : bx i = f i x := by simp [bx, OrthonormalBasis.coe_mk]
  let B₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ (bilinTensorConn I M).secondCovariantDerivative lc P x w a b (Z x))
      (by simp) (by simp) (by simp) (by simp)
  rw [show ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x w (e k) (e k) (Z x) =
        ∑ k, B₁ (e k) (e k) from rfl,
    sum_diag_orthonormalBasis_eq B₁ e bx,
    hessian_bilinFormTrace_eq_sum_secondCovariantDerivative I M hP_smooth x bx w (Z x)]
  simp only [B₁, LinearMap.mk₂_apply, hbx]
  have hf_at (i : Fin (finrank ℝ E)) : MDiffAt (T% (f i)) x :=
    (hf_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp)
  have hZ_at : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hdP : CMDiff ∞ (trilinSection (fun y ↦ bilinTensorConn I M P y)) :=
    contMDiffOn_univ.mp
      (ContMDiffCovariantDerivative.contMDiff.contMDiff (by simpa using hP_smooth.contMDiffOn))
  have hcot_ev : (fun y ↦ ∑ i, bilinTensorConn I M P y (f i y) (f i y) (Z y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, bilinTensorConn I M P y (Z y) (f i y) (f i y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    let by_ : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I y) :=
      OrthonormalBasis.mk (hf_ortho y hy)
        ((hf_ortho y hy).linearIndependent.span_eq_top_of_card_eq_finrank'
          (by simp only [Fintype.card_fin, TauCeti.finrank_tangentSpace])).ge
    have h0 := hmc.sum_cottonTensor_self_first_second_eq_zero ht hn y by_ (Z y)
    simp only [cottonTensor_apply, Finset.sum_sub_distrib, sub_eq_zero, by_,
      OrthonormalBasis.coe_mk] at h0
    simpa only [← hP_conn] using h0.symm
  have hdiff_lhs (i : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ bilinTensorConn I M P y (f i y) (f i y) (Z y)) x := by
    have hc := (((hdP x).mdifferentiableAt (by simp)).clm_bundle_apply (hf_at i)
      ).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hf_at i) hZ_at
    rw [mdifferentiableAt_totalSpace] at hc
    exact hc.2
  have hdiff_rhs (i : Fin (finrank ℝ E)) :
      MDiffAt (fun y ↦ bilinTensorConn I M P y (Z y) (f i y) (f i y)) x := by
    have hc := (((hdP x).mdifferentiableAt (by simp)).clm_bundle_apply hZ_at
      ).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (hf_at i) (hf_at i)
    rw [mdifferentiableAt_totalSpace] at hc
    exact hc.2
  have hm_eq : ∑ i, mvfderiv I (fun y ↦ bilinTensorConn I M P y (f i y) (f i y) (Z y)) x w =
      ∑ i, mvfderiv I (fun y ↦ bilinTensorConn I M P y (Z y) (f i y) (f i y)) x w := by
    rw [← mvfderiv_finset_sum_apply Finset.univ (fun i _ ↦ hdiff_lhs i) w,
      hcot_ev.mvfderiv_eq, mvfderiv_finset_sum_apply Finset.univ (fun i _ ↦ hdiff_rhs i) w]
  have hexp_term (A B C : Π y : M, TangentSpace I y)
      (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) (hC : MDiffAt (T% C) x) :
      mvfderiv I (fun y ↦ bilinTensorConn I M P y (A y) (B y) (C y)) x w =
        (bilinTensorConn I M).secondCovariantDerivative lc P x w (A x) (B x) (C x) +
          bilinTensorConn I M P x (lc A x w) (B x) (C x) +
          bilinTensorConn I M P x (A x) (lc B x w) (C x) +
          bilinTensorConn I M P x (A x) (B x) (lc C x w) := by
    let β : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
      fun y ↦ bilinTensorConn I M P y (A y)
    have hβ_at : MDiffAt (bilinTensorSection I M β) x :=
      ((hdP x).mdifferentiableAt (by simp)).clm_bundle_apply hA
    have h1 := bilinTensorConn_apply I M hβ_at hB hC w
    have hhom := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (B x) (C x))
      (CovariantDerivative.hom_apply lc (bilinTensorConn I M)
        ((hdP x).mdifferentiableAt (by simp)) hA w)
    have hsec := congrArg
      (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T (B x) (C x))
      (hom_covariantDerivative_eq_secondCovariantDerivative (bilinTensorConn I M) lc
        hP_smooth x w (A x))
    simp only [FunLike.coe_sub, Pi.sub_apply] at hhom
    dsimp only [β] at h1
    linarith
  have hexp_lhs (i : Fin (finrank ℝ E)) := hexp_term (f i) (f i) Z (hf_at i) (hf_at i) hZ_at
  have hexp_rhs (i : Fin (finrank ℝ E)) := hexp_term Z (f i) (f i) hZ_at (hf_at i) (hf_at i)
  let Φ₁ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ bilinTensorConn I M P x a b (Z x))
      (by simp) (by simp) (by simp) (by simp)
  let Φ₂ : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ bilinTensorConn I M P x (Z x) a b)
      (by simp) (by simp) (by simp) (by simp)
  have hc1 := hmc.sum_frame_covDeriv_cancel hU hxU hf_at hf_ortho Φ₁ w
  have hc2 := hmc.sum_frame_covDeriv_cancel hU hxU hf_at hf_ortho Φ₂ w
  simp only [Φ₁, Φ₂, LinearMap.mk₂_apply, Finset.sum_add_distrib] at hc1 hc2
  have hcot_dZ : ∑ i, bilinTensorConn I M P x (f i x) (f i x) (lc Z x w) =
      ∑ i, bilinTensorConn I M P x (lc Z x w) (f i x) (f i x) := by
    have h0 := hmc.sum_cottonTensor_self_first_second_eq_zero ht hn x bx (lc Z x w)
    simp only [cottonTensor_apply, Finset.sum_sub_distrib, sub_eq_zero, hbx] at h0
    simpa only [← hP_conn] using h0.symm
  simp_rw [hexp_lhs, hexp_rhs] at hm_eq
  simp only [Finset.sum_add_distrib] at hm_eq
  linarith

private theorem sum_schouten_curvature_diag_comm {ι : Type*} [Fintype ι]
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ k, (leviCivitaConnection I M).schoutenTensor x
        ((leviCivitaConnection I M).curvatureTensor x (e k) v (e k)) u =
      ∑ k, (leviCivitaConnection I M).schoutenTensor x
        ((leviCivitaConnection I M).curvatureTensor x (e k) u (e k)) v := by
  let lc := leviCivitaConnection I M
  have hmc : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) lc :=
    isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : lc.torsion = 0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hexp (w z : TangentSpace I x) :
      ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) w (e k)) z =
        -((finrank ℝ E : ℝ) - 2)⁻¹ * ∑ l, lc.ricciTensor x w (e l) * lc.ricciTensor x (e l) z +
        ((finrank ℝ E : ℝ) - 2)⁻¹ * (lc.scalarCurvature x / (2 * ((finrank ℝ E : ℝ) - 1))) *
          lc.ricciTensor x w z := by
    have hk (k : ι) : lc.schoutenTensor x (lc.curvatureTensor x (e k) w (e k)) z =
        ∑ l, inner ℝ (e l) (lc.curvatureTensor x (e k) w (e k)) *
          lc.schoutenTensor x (e l) z := by
      conv_lhs => rw [← e.sum_repr' (lc.curvatureTensor x (e k) w (e k))]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hric_sum (l : ι) :
        ∑ k, inner ℝ (e l) (lc.curvatureTensor x (e k) w (e k)) = -lc.ricciTensor x w (e l) := by
      rw [lc.ricciTensor_eq_sum_riemannCurvatureTensor x e w (e l), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm, ← riemannCurvatureTensor_apply,
        IsMetricCompatible.riemannCurvatureTensor_antisymm_last (cov := lc) hmc x (e k) w
          (e k) (e l)]
    have hlin : ∑ l, lc.ricciTensor x w (e l) * inner ℝ (e l) z = lc.ricciTensor x w z := by
      conv_rhs => rw [← e.sum_repr' z]
      simp only [map_sum, map_smul, smul_eq_mul, mul_comm (inner ℝ (e _) z)]
    calc ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) w (e k)) z
        = ∑ l, (∑ k, inner ℝ (e l) (lc.curvatureTensor x (e k) w (e k))) *
            lc.schoutenTensor x (e l) z := by
            simp_rw [hk]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ ↦ (Finset.sum_mul _ _ _).symm
      _ = -∑ l, lc.ricciTensor x w (e l) * lc.schoutenTensor x (e l) z := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hric_sum l, neg_mul]
      _ = -((finrank ℝ E : ℝ) - 2)⁻¹ *
            (∑ l, lc.ricciTensor x w (e l) * lc.ricciTensor x (e l) z -
              lc.scalarCurvature x / (2 * ((finrank ℝ E : ℝ) - 1)) *
                ∑ l, lc.ricciTensor x w (e l) * inner ℝ (e l) z) := by
            have hterm (l : ι) :
                lc.ricciTensor x w (e l) * lc.schoutenTensor x (e l) z =
                  ((finrank ℝ E : ℝ) - 2)⁻¹ *
                    (lc.ricciTensor x w (e l) * lc.ricciTensor x (e l) z) -
                  ((finrank ℝ E : ℝ) - 2)⁻¹ *
                    (lc.scalarCurvature x / (2 * ((finrank ℝ E : ℝ) - 1))) *
                    (lc.ricciTensor x w (e l) * inner ℝ (e l) z) := by
              simp only [schoutenTensor_apply, TauCeti.finrank_tangentSpace]
              ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
      _ = _ := by rw [hlin]; ring
  have hric_symm (a b : TangentSpace I x) : lc.ricciTensor x a b = lc.ricciTensor x b a :=
    IsMetricCompatible.ricciTensor_comm (cov := lc) hmc ht x a b
  have hsq : ∑ l, lc.ricciTensor x v (e l) * lc.ricciTensor x (e l) u =
      ∑ l, lc.ricciTensor x u (e l) * lc.ricciTensor x (e l) v := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hric_symm (e l) u, hric_symm (e l) v, mul_comm]
  change ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) v (e k)) u =
    ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) u (e k)) v
  rw [hexp v u, hexp u v, hsq, hric_symm v u]

private theorem sum_schouten_curvature_offdiag_sub {ι : Type*} [Fintype ι]
    (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    ∑ k, (leviCivitaConnection I M).schoutenTensor x (e k)
        ((leviCivitaConnection I M).curvatureTensor x (e k) v u) -
      ∑ k, (leviCivitaConnection I M).schoutenTensor x (e k)
        ((leviCivitaConnection I M).curvatureTensor x (e k) u v) = 0 := by
  let lc := leviCivitaConnection I M
  have hmc : CovariantDerivative.IsMetricCompatible (V := fun y : M ↦ TangentSpace I y) lc :=
    isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : lc.torsion = 0 := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hexp (w z : TangentSpace I x) :
      ∑ k, lc.schoutenTensor x (e k) (lc.curvatureTensor x (e k) w z) =
        ∑ k, ∑ l, lc.schoutenTensor x (e k) (e l) *
          lc.riemannCurvatureTensor x (e k) w z (e l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← e.sum_repr' (lc.curvatureTensor x (e k) w z)]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [real_inner_comm, ← riemannCurvatureTensor_apply, mul_comm]
  change ∑ k, lc.schoutenTensor x (e k) (lc.curvatureTensor x (e k) v u) -
    ∑ k, lc.schoutenTensor x (e k) (lc.curvatureTensor x (e k) u v) = 0
  rw [hexp v u, hexp u v, ← Finset.sum_sub_distrib]
  have hcomb : ∑ k, (∑ l, lc.schoutenTensor x (e k) (e l) *
      lc.riemannCurvatureTensor x (e k) v u (e l) -
      ∑ l, lc.schoutenTensor x (e k) (e l) *
        lc.riemannCurvatureTensor x (e k) u v (e l)) =
      ∑ k, ∑ l, lc.schoutenTensor x (e k) (e l) *
        lc.riemannCurvatureTensor x u v (e k) (e l) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hcy := lc.riemannCurvatureTensor_cyclic_eq_zero ht x (e k) u v (e l)
    have ha := lc.riemannCurvatureTensor_antisymm_first x (e k) v u (e l)
    have hrm : lc.riemannCurvatureTensor x (e k) v u (e l) -
        lc.riemannCurvatureTensor x (e k) u v (e l) =
        lc.riemannCurvatureTensor x u v (e k) (e l) := by linarith
    rw [← mul_sub, hrm]
  rw [hcomb]
  exact sum_symm_mul_antisymm_eq_zero e (lc.schoutenTensor x) (lc.riemannCurvatureTensor x u v)
    (IsMetricCompatible.schoutenTensor_isSymm (cov := lc) hmc ht x).eq
    (IsMetricCompatible.riemannCurvatureTensor_antisymm_last (cov := lc) hmc x u v)

/-- **Vanishing of the first-slot divergence of the Cotton tensor** (`dim M ≥ 3`): for every
orthonormal basis `e` of `T_x M` and all `u, v ∈ T_x M`,
`∑ k, (∇_{e k} C)(e k, u, v) = 0`. -/
theorem sum_derivCottonTensor_self_first_eq_zero {ι : Type*} [Fintype ι]
    (hn : 3 ≤ finrank ℝ E) (x : M) (e : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∑ k, (leviCivitaConnection I M).derivCottonTensor x (e k) (e k) u v = 0 := by
  let lc := leviCivitaConnection I M
  have hn2 : finrank ℝ E ≠ 2 := by omega
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun y ↦ (lc.schoutenTensor y).toContinuousBilinearMap
  have hP_smooth : CMDiff ∞ (bilinTensorSection I M P) := lc.contMDiff_schoutenCLM
  have htrP_smooth : ContMDiff I 𝓘(ℝ) 2
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (P y))) := by
    have hfun : (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (P y))) =
        fun y ↦ lc.scalarCurvature y / (2 * ((finrank ℝ E : ℝ) - 1)) := by
      funext y
      have htr : ContinuousLinearMap.toLinearMap₁₂ (P y) = lc.schoutenTensor y := by
        ext a b; rfl
      rw [htr, lc.bilinFormTrace_schoutenTensor y (by rwa [TauCeti.finrank_tangentSpace]),
        TauCeti.finrank_tangentSpace]
    rw [hfun]
    exact (lc.contMDiff_scalarCurvature.div_const _).of_le (by simp)
  have hhess_symm : hessian I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (P y))) x v u =
      hessian I
      (fun y ↦ TauCeti.bilinFormTrace (ContinuousLinearMap.toLinearMap₁₂ (P y))) x u v :=
    hessian_symm x htrP_smooth.contMDiffAt v u
  have hricci_v (k : ι) :
      (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) v (e k) u -
        (bilinTensorConn I M).secondCovariantDerivative lc P x v (e k) (e k) u =
        -P x (lc.curvatureTensor x (e k) v (e k)) u -
          P x (e k) (lc.curvatureTensor x (e k) v u) :=
    secondCovariantDerivative_bilinTensor_sub_swap I M hP_smooth x (e k) v (e k) u
  have hricci_u (k : ι) :
      (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) u (e k) v -
        (bilinTensorConn I M).secondCovariantDerivative lc P x u (e k) (e k) v =
        -P x (lc.curvatureTensor x (e k) u (e k)) v -
          P x (e k) (lc.curvatureTensor x (e k) u v) :=
    secondCovariantDerivative_bilinTensor_sub_swap I M hP_smooth x (e k) u (e k) v
  have hsum_v : ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) v (e k) u =
      ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x v (e k) (e k) u -
        ∑ k, P x (lc.curvatureTensor x (e k) v (e k)) u -
        ∑ k, P x (e k) (lc.curvatureTensor x (e k) v u) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linarith [hricci_v k]
  have hsum_u : ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) u (e k) v =
      ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x u (e k) (e k) v -
        ∑ k, P x (lc.curvatureTensor x (e k) u (e k)) v -
        ∑ k, P x (e k) (lc.curvatureTensor x (e k) u v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linarith [hricci_u k]
  have hQ2 := sum_schouten_curvature_diag_comm x e u v
  have hQ3 := sum_schouten_curvature_offdiag_sub x e u v
  have hdivP_vu := sum_secondCovariantDerivative_schouten_eq_hessian hn2 x e v u
  have hdivP_uv := sum_secondCovariantDerivative_schouten_eq_hessian hn2 x e u v
  simp only [derivCottonTensor_leviCivita_eq_sub_secondCovariantDerivative,
    Finset.sum_sub_distrib]
  change ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) v (e k) u -
      ∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x (e k) u (e k) v = 0
  rw [hsum_v, hsum_u]
  change (∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x v (e k) (e k) u -
        ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) v (e k)) u -
        ∑ k, lc.schoutenTensor x (e k) (lc.curvatureTensor x (e k) v u)) -
      (∑ k, (bilinTensorConn I M).secondCovariantDerivative lc P x u (e k) (e k) v -
        ∑ k, lc.schoutenTensor x (lc.curvatureTensor x (e k) u (e k)) v -
        ∑ k, lc.schoutenTensor x (e k) (lc.curvatureTensor x (e k) u v)) = 0
  rw [hdivP_vu, hdivP_uv]
  linarith

end SmoothDerivCotton

end CottonCalculus

end CovariantDerivative

/-! ### 2. Local Riemannian Isometry Naturality of `derivCottonTensor` -/

namespace TauCeti.IsLocalRiemannianIsometry

open CovariantDerivative

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
  {f : M' → M}

/-- Naturality of the covariant derivative of the Cotton tensor under a smooth local Riemannian
isometry: `(∇_{df_x d} C)_{f x}(df_x u, df_x v, df_x w) = (∇'_d C')_x(u, v, w)`. -/
theorem derivCottonTensor_mfderiv (hf : IsLocalRiemannianIsometry I' I f) (x : M')
    (d u v w : TangentSpace I' x) :
    (leviCivitaConnection I M).derivCottonTensor (f x) (mfderiv I' I f x d)
        (mfderiv I' I f x u) (mfderiv I' I f x v) (mfderiv I' I f x w) =
      (leviCivitaConnection I' M').derivCottonTensor x d u v w := by
  obtain ⟨U, hU, hUu, -⟩ := hf.exists_contMDiff_mpullback_apply_eq u
  obtain ⟨V, hV, hVv, -⟩ := hf.exists_contMDiff_mpullback_apply_eq v
  obtain ⟨W, hW, hWw, -⟩ := hf.exists_contMDiff_mpullback_apply_eq w
  have hUd := hU.mdifferentiableAt (by simp) (x := f x)
  have hVd := hV.mdifferentiableAt (by simp) (x := f x)
  have hWd := hW.mdifferentiableAt (by simp) (x := f x)
  have hCdiff : MDiffAt
      (fun y ↦ (leviCivitaConnection I M).cottonTensor y (U y) (V y) (W y)) (f x) := by
    have hc := ((((leviCivitaConnection I M).contMDiff_cottonTensorCLM (f x)).mdifferentiableAt
      (by simp)).clm_bundle_apply hUd).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hVd hWd
    rw [mdifferentiableAt_totalSpace] at hc
    simpa only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_apply,
      CovariantDerivative.cottonTensorCLM_apply] using hc.2
  have hpair : (fun y ↦ (leviCivitaConnection I' M').cottonTensor y
      (VectorField.mpullback I' I f U y) (VectorField.mpullback I' I f V y)
      (VectorField.mpullback I' I f W y)) =
      (fun y ↦ (leviCivitaConnection I M).cottonTensor y (U y) (V y) (W y)) ∘ f := by
    funext y
    rw [← hf.cottonTensor_mfderiv, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
      hf.mfderiv_apply_mpullback]
    rfl
  rw [← hUu, ← hVv, ← hWw, hf.mfderiv_apply_mpullback, hf.mfderiv_apply_mpullback,
    hf.mfderiv_apply_mpullback,
    CovariantDerivative.derivCottonTensor_apply_of_mdifferentiableAt _ hUd hVd hWd,
    CovariantDerivative.derivCottonTensor_apply_of_mdifferentiableAt _
      (hf.mdifferentiableAt_mpullback hUd) (hf.mdifferentiableAt_mpullback hVd)
      (hf.mdifferentiableAt_mpullback hWd),
    hpair, mvfderiv_comp_apply x hCdiff (hf.mdifferentiableAt x)]
  simp only [← hf.mfderiv_leviCivitaConnection_mpullback hUd,
    ← hf.mfderiv_leviCivitaConnection_mpullback hVd,
    ← hf.mfderiv_leviCivitaConnection_mpullback hWd,
    ← hf.mfderiv_apply_mpullback U x, ← hf.mfderiv_apply_mpullback V x,
    ← hf.mfderiv_apply_mpullback W x, hf.cottonTensor_mfderiv]

end TauCeti.IsLocalRiemannianIsometry

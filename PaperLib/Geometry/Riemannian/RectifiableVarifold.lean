/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianComparison
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport

/-!
# Rectifiable Varifolds and Subspace Divergence on Riemannian Manifolds

This module develops basis-independent tangential subspace divergence and Hessian trace on smooth
Riemannian manifolds, Riemannian blow-up tangent `k`-planes via `riemannianLog` and their
uniqueness, quotient rectifiable and integral `k`-varifolds modulo `μHE[k]`-almost everywhere
equality, spatial weight measures, first variation and stationarity, and stationary integral
Euclidean `k`-plane witnesses.

## Main declarations

* `TauCeti.Manifold.subspaceDivergence`, `TauCeti.Manifold.subspaceHessianTrace`,
  `TauCeti.Manifold.subspaceDivergence_eq_sum_orthonormalBasis`,
  `TauCeti.Manifold.subspaceHessianTrace_eq_sum_orthonormalBasis`,
  `TauCeti.Manifold.subspaceDivergence_smul_function`,
  `TauCeti.Manifold.subspaceDivergence_comp_smul_mgradient`:
  basis-free tangential divergence and Hessian trace along `P : Submodule ℝ (TangentSpace I x)`,
  orthonormal-frame formulas, and tangential Leibniz/chain rules.
* `TauCeti.Manifold.IsManifoldTangentPlaneAt`,
  `TauCeti.Manifold.IsManifoldTangentPlaneAt.congr_ae`,
  `TauCeti.Manifold.IsManifoldTangentPlaneAt.unique`,
  `TauCeti.Manifold.submodule_inter_ball_euclideanHausdorffMeasure_eq`:
  Riemannian blow-up tangent `k`-planes via `riemannianLog`, `μHE[k]`-null invariance, and
  uniqueness.
* `TauCeti.Manifold.RectifiableWeightedSet`,
  `TauCeti.Manifold.RectifiableManifoldVarifold`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.weightMeasure`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.IsIntegral`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.HasTangentPlaneAt`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.IsRegularPoint`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.tangentSubspaceAt`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.integrable_subspaceDivergence_of_hasCompactSupport`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.firstVariation`,
  `TauCeti.Manifold.RectifiableManifoldVarifold.IsStationary`:
  rectifiable `k`-varifolds on Riemannian manifolds, local finiteness of `weightMeasure`,
  integrality, regular points, compact-support integrability of tangential divergence, first
  variation, and stationarity.
* `TauCeti.Manifold.euclideanSubspaceVarifold`,
  `TauCeti.Manifold.isIntegral_euclideanSubspaceVarifold`,
  `TauCeti.Manifold.isRegularPoint_euclideanSubspaceVarifold`,
  `TauCeti.Manifold.isStationary_euclideanSubspaceVarifold`:
  concrete stationary integral `k`-varifold attached to a `k`-dimensional subspace of a
  finite-dimensional real inner product space.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Subspace divergence and Hessian trace -/

section SubspaceOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- Tangential divergence of a vector field `W` along a linear subspace
`P : Submodule ℝ (TangentSpace I x)` at `x : M`, defined basis-independently as
`trace(P.starProjection ∘ ∇W_x)`. -/
def subspaceDivergence (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
    {x : M} (P : Submodule ℝ (TangentSpace I x)) (W : (y : M) → TangentSpace I y) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (P.starProjection.comp (leviCivitaConnection I M W x)).toLinearMap

/-- Tangential Hessian trace `tr_P(Hess f_x)` of `f : M → ℝ` along `P ≤ TangentSpace I x`, defined
as `subspaceDivergence I P (mgradient I f)`. -/
def subspaceHessianTrace (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]
    {x : M} (P : Submodule ℝ (TangentSpace I x)) (f : M → ℝ) : ℝ :=
  subspaceDivergence I P (mgradient I f)

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y)]

theorem subspaceDivergence_def {x : M} (P : Submodule ℝ (TangentSpace I x))
    (W : (y : M) → TangentSpace I y) :
    subspaceDivergence I P W =
      LinearMap.trace ℝ (TangentSpace I x)
        (P.starProjection.comp (leviCivitaConnection I M W x)).toLinearMap := by
  rfl

theorem subspaceHessianTrace_def {x : M} (P : Submodule ℝ (TangentSpace I x)) (f : M → ℝ) :
    subspaceHessianTrace I P f = subspaceDivergence I P (mgradient I f) := by
  rfl

private theorem trace_starProjection_comp_eq_sum_orthonormalBasis {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Submodule ℝ V) (L : V →L[ℝ] V) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ P) :
    LinearMap.trace ℝ V (P.starProjection.comp L).toLinearMap =
      ∑ i, inner ℝ (L (b i : V)) (b i : V) := by
  have _ : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have hproj (w : V) : P.starProjection w = ∑ i : ι, inner ℝ (b i : V) w • (b i : V) := by
    let pw : P := ⟨P.starProjection w, Submodule.starProjection_apply_mem P w⟩
    have hcoe : (pw : V) = ∑ i : ι, inner ℝ (b i) pw • (b i : V) := by
      simpa only [Submodule.coe_subtype, map_sum, map_smul] using
        congrArg (Submodule.subtype P) (b.sum_repr' pw).symm
    refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := P) w
    have h0 := (Submodule.mem_orthogonal P _).mp horth (b i) (b i).2
    rw [inner_sub_right, sub_eq_zero] at h0
    have hsub_in : inner ℝ (b i) pw = inner ℝ (b i : V) (P.starProjection w) := rfl
    rw [hsub_in, ← h0]
  have hmap : (P.starProjection.comp L).toLinearMap =
      ∑ i : ι, (((innerSL ℝ (b i : V)).toLinearMap.comp L.toLinearMap).smulRight (b i : V)) := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.comp_apply, innerSL_apply_apply]
    exact hproj (L v)
  rw [hmap, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_smulRight]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  exact real_inner_comm _ _

/-- In any orthonormal basis `b` of `P ≤ TangentSpace I x`, `subspaceDivergence I P W` equals
`∑ i, ⟪∇_{b i} W, b i⟫_ℝ`. -/
theorem subspaceDivergence_eq_sum_orthonormalBasis {x : M} (P : Submodule ℝ (TangentSpace I x))
    (W : (y : M) → TangentSpace I y) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ P) :
    subspaceDivergence I P W =
      ∑ i, inner ℝ (leviCivitaConnection I M W x (b i : TangentSpace I x))
        (b i : TangentSpace I x) := by
  rw [subspaceDivergence_def]
  exact trace_starProjection_comp_eq_sum_orthonormalBasis P (leviCivitaConnection I M W x) b

/-- In any orthonormal basis `b` of `P ≤ TangentSpace I x`, `subspaceHessianTrace I P f` equals
`∑ i, hessian I f x (b i) (b i)`. -/
theorem subspaceHessianTrace_eq_sum_orthonormalBasis {x : M} (P : Submodule ℝ (TangentSpace I x))
    (f : M → ℝ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ P) :
    subspaceHessianTrace I P f =
      ∑ i, hessian I f x (b i : TangentSpace I x) (b i : TangentSpace I x) := by
  rw [subspaceHessianTrace_def, subspaceDivergence_eq_sum_orthonormalBasis P (mgradient I f) b]
  simp only [hessian_def]

@[simp]
theorem subspaceDivergence_bot {x : M} (W : (y : M) → TangentSpace I y) :
    subspaceDivergence I (⊥ : Submodule ℝ (TangentSpace I x)) W = 0 := by
  let b := stdOrthonormalBasis ℝ (⊥ : Submodule ℝ (TangentSpace I x))
  rw [subspaceDivergence_eq_sum_orthonormalBasis _ W b]
  have _ : IsEmpty (Fin (Module.finrank ℝ (⊥ : Submodule ℝ (TangentSpace I x)))) := by simp
  exact Finset.sum_of_isEmpty _

@[simp]
theorem subspaceHessianTrace_bot {x : M} (f : M → ℝ) :
    subspaceHessianTrace I (⊥ : Submodule ℝ (TangentSpace I x)) f = 0 := by
  rw [subspaceHessianTrace_def, subspaceDivergence_bot]

@[simp]
theorem subspaceDivergence_zero {x : M} (P : Submodule ℝ (TangentSpace I x)) :
    subspaceDivergence I P 0 = 0 := by
  simp [subspaceDivergence_def, (leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]

/-- On the full tangent space `⊤`, `subspaceDivergence` recovers `divergence`. -/
@[simp]
theorem subspaceDivergence_top {x : M} (W : (y : M) → TangentSpace I y) :
    subspaceDivergence I (⊤ : Submodule ℝ (TangentSpace I x)) W = divergence I W x := by
  have _ : CompleteSpace (⊤ : Submodule ℝ (TangentSpace I x)) := FiniteDimensional.completeSpace ℝ _
  have htop : (⊤ : Submodule ℝ (TangentSpace I x)).starProjection =
      ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    ext v
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero Submodule.mem_top fun _ _ ↦ by simp
  rw [subspaceDivergence_def, divergence_def, htop, ContinuousLinearMap.id_comp]

/-- Off the topological support of `W`, `subspaceDivergence I P W` vanishes. -/
theorem subspaceDivergence_eq_zero_of_notMem_tsupport {x : M}
    (P : Submodule ℝ (TangentSpace I x)) {W : (y : M) → TangentSpace I y}
    (hx : x ∉ tsupport (α := E) W) :
    subspaceDivergence I P W = 0 := by
  have h : (fun y ↦ (W y : E)) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
  have hT : (fun y ↦ (⟨y, W y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
      fun y ↦ (⟨y, (0 : (z : M) → TangentSpace I z) y⟩ : TangentBundle I M) :=
    h.mono fun y hy ↦ congrArg (TotalSpace.mk' E y) hy
  have h0 : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, (0 : (z : M) → TangentSpace I z) y⟩ : TangentBundle I M)) x :=
    mdifferentiableAt_zeroSection ..
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [subspaceDivergence_def,
    hcov.congr_of_eventuallyEq (h0.congr_of_eventuallyEq hT) h0 Filter.univ_mem h, hcov.zero]
  simp

/-- Additivity of `subspaceDivergence` for differentiable vector fields at `x`. -/
theorem subspaceDivergence_add {x : M} (P : Submodule ℝ (TangentSpace I x))
    (X Y : (y : M) → TangentSpace I y)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, Y y⟩ : TangentBundle I M)) x) :
    subspaceDivergence I P (X + Y) = subspaceDivergence I P X + subspaceDivergence I P Y := by
  simp only [subspaceDivergence_def,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hX hY,
    ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]

/-- Constant scalar homogeneity of `subspaceDivergence` at a differentiability point. -/
theorem subspaceDivergence_smul_const {x : M} (P : Submodule ℝ (TangentSpace I x))
    (c : ℝ) (X : (y : M) → TangentSpace I y)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x) :
    subspaceDivergence I P (c • X) = c * subspaceDivergence I P X := by
  simp [subspaceDivergence_def,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hX,
    ContinuousLinearMap.toLinearMap_smul]

/-- **Tangential Leibniz rule.** For scalar `g : M → ℝ` and vector field `X` differentiable at `x`,
`div_P(g • X) = g(x) div_P X + ⟪P.starProjection(∇g_x), P.starProjection(X_x)⟫_ℝ`. -/
theorem subspaceDivergence_smul_function {x : M} (P : Submodule ℝ (TangentSpace I x))
    (g : M → ℝ) (X : (y : M) → TangentSpace I y)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hX : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)) x) :
    subspaceDivergence I P (g • X) =
      g x * subspaceDivergence I P X +
        inner ℝ (P.starProjection (mgradient I g x)) (P.starProjection (X x)) := by
  have _ : CompleteSpace P := FiniteDimensional.completeSpace ℝ P
  have hleib := (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hX hg
  rw [subspaceDivergence_def, hleib, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    smul_eq_mul, ← subspaceDivergence_def]
  congr 1
  have hsmul : (P.starProjection.comp ((d% g x).smulRight (X x))).toLinearMap =
      (d% g x).toLinearMap.smulRight (P.starProjection (X x)) := by
    ext v
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply]
    exact map_smul P.starProjection _ _
  rw [hsmul, LinearMap.trace_smulRight]
  have hcoe : ((d% g x).toLinearMap) (P.starProjection (X x)) =
      mvfderiv I g x (P.starProjection (X x)) := rfl
  rw [hcoe, ← inner_mgradient]
  have horth : mgradient I g x - P.starProjection (mgradient I g x) ∈ Pᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := P) (mgradient I g x)
  have h0 : inner ℝ (P.starProjection (X x))
      (mgradient I g x - P.starProjection (mgradient I g x)) = 0 :=
    (Submodule.mem_orthogonal P _).mp horth _ (Submodule.starProjection_apply_mem P (X x))
  rw [real_inner_comm, inner_sub_left, sub_eq_zero] at h0
  exact h0

/-- **Tangential gradient-composition Leibniz identity.** For `f : M → ℝ` that is `C²` at `x` and
`ψ : ℝ → ℝ` differentiable at `f x`,
`div_P((ψ ∘ f) • ∇f) = ψ(f x) * tr_P(Hess f_x) + ψ'(f x) * ‖P.starProjection(∇f_x)‖ ^ 2`. -/
theorem subspaceDivergence_comp_smul_mgradient {x : M} (P : Submodule ℝ (TangentSpace I x))
    {ψ : ℝ → ℝ} {f : M → ℝ}
    (hψ : DifferentiableAt ℝ ψ (f x)) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    subspaceDivergence I P ((ψ ∘ f) • mgradient I f) =
      ψ (f x) * subspaceHessianTrace I P f +
        deriv ψ (f x) * ‖P.starProjection (mgradient I f x)‖ ^ 2 := by
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := 2) one_add_one_eq_two.le
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := hf.mdifferentiableAt (by simp)
  have hGf : MDifferentiableAt I I.tangent
      (fun y ↦ (⟨y, mgradient I f y⟩ : TangentBundle I M)) x :=
    (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hf)).mdifferentiableAt
      one_ne_zero
  have hcomp_md : MDifferentiableAt I 𝓘(ℝ) (ψ ∘ f) x := hψ.comp_mdifferentiableAt hfd
  rw [subspaceDivergence_smul_function P (ψ ∘ f) (mgradient I f) hcomp_md hGf,
    mgradient_comp_deriv hψ hfd, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq,
    Function.comp_apply, subspaceHessianTrace_def]

end SubspaceOperators

/-! ### 2. Local smooth frames and boundedness of tangential divergence -/

section LocalFrameBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]

omit [FiniteDimensional ℝ E] [T2Space M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] in
private theorem finrank_tangentSpace_eq (x : M) :
    Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
  ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
    (mem_baseSet_trivializationAt E (TangentSpace I) x)).toLinearEquiv.finrank_eq

/-- Near any point `x₀ : M`, extending an orthonormal basis of `TangentSpace I x₀` to global `C^∞`
vector fields yields an open neighborhood `U ∋ x₀` on which `(V i y)` spans with coordinate bound
`|c i| ≤ 2` for every vector `u` of norm `≤ 1`. -/
theorem exists_smooth_frame_nhds (x₀ : M) :
    let d := Module.finrank ℝ (TangentSpace I x₀)
    ∃ (V : Fin d → (y : M) → TangentSpace I y) (U : Set M),
      (∀ i, CMDiff ∞ (T% (V i))) ∧ IsOpen U ∧ x₀ ∈ U ∧
      ∀ y ∈ U, ∀ u : TangentSpace I y, ‖u‖ ≤ 1 →
        ∃ c : Fin d → ℝ, u = ∑ i, c i • V i y ∧ ∀ i, |c i| ≤ 2 := by
  set d := Module.finrank ℝ (TangentSpace I x₀)
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace I x₀)
  choose V hV_smooth hV_at using fun i : Fin d ↦
    FiberBundle.exists_contMDiff_section_eq I E ∞ (b₀ i)
  let δ : ℝ := 1 / (2 * (d + 1 : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let U : Set M := {y | ∀ i j : Fin d,
    |inner ℝ (V i y) (V j y) - (if i = j then 1 else 0)| < δ}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ (i : Fin d) (j : Fin d),
        {y | |inner ℝ (V i y) (V j y) - (if i = j then 1 else 0)| < δ} := by
      ext y; simp [U]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
    have hinner : CMDiff ∞ (fun y ↦ inner ℝ (V i y) (V j y)) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        (hV_smooth i) (hV_smooth j)
    exact isOpen_lt (hinner.continuous.sub continuous_const).abs continuous_const
  have hx₀U : x₀ ∈ U := by
    intro i j
    simp only [hV_at, orthonormal_iff_ite.mp b₀.orthonormal i j, sub_self, abs_zero]
    exact hδ_pos
  refine ⟨V, U, hV_smooth, hU_open, hx₀U, fun y hy u hu ↦ ?_⟩
  have hquad : ∀ c : Fin d → ℝ, (1 / 2 : ℝ) * ∑ i, (c i) ^ 2 ≤ ‖∑ i, c i • V i y‖ ^ 2 := by
    intro c
    have hexp : ‖∑ i, c i • V i y‖ ^ 2 =
        ∑ i, ∑ j, c i * c j * inner ℝ (V i y) (V j y) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, inner_sum]
      refine (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [real_inner_smul_right]
      ring
    have herr : ∑ i, ∑ j, c i * c j * (if i = j then (1 : ℝ) else 0) -
        ∑ i, ∑ j, c i * c j * inner ℝ (V i y) (V j y) ≤
        δ * (d : ℝ) * ∑ i, (c i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i, (∑ j, c i * c j * (if i = j then (1 : ℝ) else 0) -
            ∑ j, c i * c j * inner ℝ (V i y) (V j y))
          = ∑ i, ∑ j, c i * c j * ((if i = j then 1 else 0) - inner ℝ (V i y) (V j y)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, ((c i) ^ 2 + (c j) ^ 2) / 2 * δ := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hij : |(if i = j then 1 else 0) - inner ℝ (V i y) (V j y)| ≤ δ := by
                rw [abs_sub_comm]; exact (hy i j).le
              have hcs : |c i * c j| ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 := by
                rw [abs_mul]
                nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
              calc c i * c j * ((if i = j then 1 else 0) - inner ℝ (V i y) (V j y))
                  ≤ |c i * c j * ((if i = j then 1 else 0) - inner ℝ (V i y) (V j y))| :=
                    le_abs_self _
                _ = |c i * c j| * |(if i = j then 1 else 0) - inner ℝ (V i y) (V j y)| :=
                    abs_mul _ _
                _ ≤ ((c i) ^ 2 + (c j) ^ 2) / 2 * δ :=
                    mul_le_mul hcs hij (abs_nonneg _) (by positivity)
        _ = δ * (d : ℝ) * ∑ i : Fin d, (c i) ^ 2 := by
              have h1 : ∑ i : Fin d, ∑ j : Fin d, ((c i) ^ 2 + (c j) ^ 2) / 2 * δ =
                  (δ / 2) * ∑ i : Fin d, ((d : ℝ) * (c i) ^ 2 + ∑ j : Fin d, (c j) ^ 2) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [show ((d : ℝ) * (c i) ^ 2 + ∑ j : Fin d, (c j) ^ 2) =
                  ∑ j : Fin d, ((c i) ^ 2 + (c j) ^ 2) by
                    simp [Finset.sum_add_distrib, d, nsmul_eq_mul], Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
    have hdiag : ∑ i : Fin d, ∑ j : Fin d, c i * c j * (if i = j then (1 : ℝ) else 0) =
        ∑ i : Fin d, (c i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [sq]
    have hδd : δ * (d : ℝ) ≤ 1 / 2 := by
      dsimp only [δ]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, (c i) ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hmul_le : δ * (d : ℝ) * ∑ i, (c i) ^ 2 ≤ (1 / 2) * ∑ i, (c i) ^ 2 :=
      mul_le_mul_of_nonneg_right hδd hsum_nonneg
    linarith [hexp, herr, hdiag, hmul_le]
  have hli : LinearIndependent ℝ (fun i ↦ V i y) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := hquad c
    rw [hc, norm_zero, zero_pow two_ne_zero] at h0
    have hsum0 : ∑ i, (c i) ^ 2 = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    intro i
    have hci0 : (c i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (c j))).mp hsum0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hci0
  have hfin_eq : Module.finrank ℝ (TangentSpace I y) = d := by
    dsimp only [d]
    rw [finrank_tangentSpace_eq y, finrank_tangentSpace_eq x₀]
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have _ : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I y))) :=
      (hfin_eq.trans hd0) ▸ Fin.isEmpty
    have hsub : Subsingleton (TangentSpace I y) :=
      ⟨fun a b ↦ (stdOrthonormalBasis ℝ (TangentSpace I y)).repr.injective
        (Subsingleton.elim _ _)⟩
    have hEmpty : IsEmpty (Fin d) := hd0 ▸ Fin.isEmpty
    exact ⟨fun i ↦ hEmpty.elim i, Subsingleton.elim _ _, fun i ↦ hEmpty.elim i⟩
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hcard : Fintype.card (Fin d) = Module.finrank ℝ (TangentSpace I y) := by
      rw [Fintype.card_fin, hfin_eq]
    let By : Module.Basis (Fin d) ℝ (TangentSpace I y) :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hBy_coe : ∀ j : Fin d, By j = V j y := fun j ↦ by
      simp [By, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hBy_sum : (∑ j, By.repr u j • V j y) = u := by
      simpa only [hBy_coe] using By.sum_repr u
    refine ⟨By.repr u, hBy_sum.symm, fun i ↦ ?_⟩
    have hsum_le : ∑ j : Fin d, (By.repr u j) ^ 2 ≤ 2 := by
      have h1 := hquad (By.repr u)
      rw [hBy_sum] at h1
      have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      linarith
    have hi_le : (By.repr u i) ^ 2 ≤ 4 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (By.repr u j)) (Finset.mem_univ i)).trans
        (hsum_le.trans (by norm_num))
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Every `C¹` vector field `X` admits around every point `x₀ : M` an open neighborhood `U ∋ x₀`
and a constant `C ≥ 0` bounding `|subspaceDivergence I P X| ≤ C` for all `y ∈ U` and all
`P : Submodule ℝ (TangentSpace I y)`. -/
private theorem exists_open_nhds_abs_subspaceDivergence_le (x₀ : M)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∃ (U : Set M) (C : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 ≤ C ∧
      ∀ y ∈ U, ∀ P : Submodule ℝ (TangentSpace I y), |subspaceDivergence I P X| ≤ C := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let d := Module.finrank ℝ (TangentSpace I x₀)
  obtain ⟨V, U₁, hV_smooth, hU₁_open, hx₀U₁, hframe⟩ := exists_smooth_frame_nhds (I := I) x₀
  let A (i j : Fin d) (y : M) : ℝ :=
    inner ℝ (leviCivitaConnection I M X y (V i y)) (V j y)
  have hA_cont : ∀ i j : Fin d, Continuous (A i j) := by
    intro i j
    have hconn : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 0
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (leviCivitaConnection I M X y)) univ :=
      CovariantDerivative.contMDiffOn_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
        isOpen_univ (by simp) (by simp) (by simpa using hX.contMDiffOn)
    have hVi : ContMDiff I I.tangent 0 (T% (V i)) := (hV_smooth i).of_le (by simp)
    have hVj : ContMDiff I I.tangent 0 (T% (V j)) := (hV_smooth j).of_le (by simp)
    have hcov_i : ContMDiff I I.tangent 0 (T% (fun y ↦ leviCivitaConnection I M X y (V i y))) :=
      (contMDiffOn_univ.mp hconn).clm_bundle_apply hVi
    have hinner : ContMDiff I 𝓘(ℝ) 0 (A i j) :=
      ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) (b := id)
        hcov_i hVj
    exact hinner.continuous
  let M₀ : ℝ := 1 + ∑ i : Fin d, ∑ j : Fin d, |A i j x₀|
  have hM₀_pos : 0 < M₀ := by
    have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j x₀| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let U₂ : Set M := ⋂ (i : Fin d) (j : Fin d), {y | |A i j y| < M₀}
  have hU₂_open : IsOpen U₂ :=
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_lt (hA_cont i j).abs continuous_const
  have hx₀U₂ : x₀ ∈ U₂ := by
    simp only [U₂, mem_iInter, mem_ofPred_eq]
    intro i j
    have h1 : |A i j x₀| ≤ ∑ j' : Fin d, |A i j' x₀| :=
      Finset.single_le_sum (f := fun j' ↦ |A i j' x₀|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j' : Fin d, |A i j' x₀| ≤ ∑ i' : Fin d, ∑ j' : Fin d, |A i' j' x₀| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin d, |A i' j' x₀|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  refine ⟨U₁ ∩ U₂, (d : ℝ) * (4 * (d : ℝ) ^ 2 * M₀), hU₁_open.inter hU₂_open, ⟨hx₀U₁, hx₀U₂⟩,
    by positivity, fun y ⟨hy1, hy2⟩ P ↦ ?_⟩
  let bP := stdOrthonormalBasis ℝ P
  rw [subspaceDivergence_eq_sum_orthonormalBasis P X bP]
  have hterm : ∀ l : Fin (Module.finrank ℝ P),
      |inner ℝ (leviCivitaConnection I M X y (bP l : TangentSpace I y)) (bP l)| ≤
        4 * (d : ℝ) ^ 2 * M₀ := by
    intro l
    have hnorm1 : ‖(bP l : TangentSpace I y)‖ ≤ 1 :=
      (Submodule.norm_coe (bP l)).trans_le (bP.orthonormal.1 l).le
    obtain ⟨c, hc_eq, hc_le⟩ := hframe y hy1 (bP l) hnorm1
    have hexp : inner ℝ (leviCivitaConnection I M X y (bP l : TangentSpace I y)) (bP l) =
        ∑ i : Fin d, ∑ j : Fin d, c i * c j * A i j y := by
      conv_lhs => rw [hc_eq]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, real_inner_smul_left, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right]
      dsimp only [A]
      ring
    rw [hexp]
    calc |∑ i : Fin d, ∑ j : Fin d, c i * c j * A i j y|
        ≤ ∑ i : Fin d, |∑ j : Fin d, c i * c j * A i j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |c i * c j * A i j y| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (4 * M₀) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hA_le : |A i j y| ≤ M₀ :=
            le_of_lt (mem_iInter.mp (mem_iInter.mp hy2 i) j)
          rw [abs_mul, abs_mul]
          calc |c i| * |c j| * |A i j y|
              ≤ (2 * 2) * M₀ := mul_le_mul (mul_le_mul (hc_le i) (hc_le j) (abs_nonneg _)
                zero_le_two) hA_le (abs_nonneg _) (by positivity)
            _ = 4 * M₀ := by ring
      _ = 4 * (d : ℝ) ^ 2 * M₀ := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
  have hdim_le : (Module.finrank ℝ P : ℝ) ≤ d := by
    have hle : Module.finrank ℝ P ≤ Module.finrank ℝ (TangentSpace I y) := Submodule.finrank_le P
    have heq : Module.finrank ℝ (TangentSpace I y) = d := by
      dsimp only [d]; rw [finrank_tangentSpace_eq y, finrank_tangentSpace_eq x₀]
    exact_mod_cast hle.trans_eq heq
  calc |∑ l, inner ℝ (leviCivitaConnection I M X y (bP l)) (bP l)|
      ≤ ∑ l, |inner ℝ (leviCivitaConnection I M X y (bP l)) (bP l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin (Module.finrank ℝ P), (4 * (d : ℝ) ^ 2 * M₀) :=
        Finset.sum_le_sum fun l _ ↦ hterm l
    _ = (Module.finrank ℝ P : ℝ) * (4 * (d : ℝ) ^ 2 * M₀) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (4 * (d : ℝ) ^ 2 * M₀) :=
        mul_le_mul_of_nonneg_right hdim_le (by positivity)

end LocalFrameBound

/-! ### 3. Blow-up tangent planes and rectifiable manifold varifolds -/

section RectifiableVarifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Riemannian blow-up tangent `k`-plane.** A subspace `W : Submodule ℝ (TangentSpace I x)` is
tangent to `A ⊆ M` at `x : M` if `finrank ℝ W = k` and, on every normal ball `Metric.ball x r₀`,
rescaling `riemannianLog` by `λ⁻¹` sends `μHE[k] |_ A` vaguely to `μHE[k] |_ W` as `λ → 0⁺`. -/
def IsManifoldTangentPlaneAt (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (k : ℕ) (A : Set M) (x : M) (W : Submodule ℝ (TangentSpace I x)) : Prop :=
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  Module.finrank ℝ W = k ∧
    ∀ ⦃r₀ : ℝ⦄, 0 < r₀ → IsNormalDomain I M x (Metric.ball 0 r₀) →
      ∀ ⦃φ : TangentSpace I x → ℝ⦄, Continuous φ → HasCompactSupport φ →
        Tendsto (fun lam : ℝ ↦ lam ^ (-(k : ℝ)) *
          ∫ z in A ∩ Metric.ball x r₀,
            φ (lam⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k])
          (𝓝[>] 0)
          (𝓝 (∫ y in (W : Set (TangentSpace I x)), φ y ∂μHE[k]))

theorem isManifoldTangentPlaneAt_def (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (k : ℕ) (A : Set M) (x : M) (W : Submodule ℝ (TangentSpace I x)) :
    IsManifoldTangentPlaneAt I M k A x W ↔
      let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
      let _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
      Module.finrank ℝ W = k ∧
        ∀ ⦃r₀ : ℝ⦄, 0 < r₀ → IsNormalDomain I M x (Metric.ball 0 r₀) →
          ∀ ⦃φ : TangentSpace I x → ℝ⦄, Continuous φ → HasCompactSupport φ →
            Tendsto (fun lam : ℝ ↦ lam ^ (-(k : ℝ)) *
              ∫ z in A ∩ Metric.ball x r₀,
                φ (lam⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k])
              (𝓝[>] 0)
              (𝓝 (∫ y in (W : Set (TangentSpace I x)), φ y ∂μHE[k])) := by
  rfl

/-- `IsManifoldTangentPlaneAt` is invariant at every point `x : M` under `μHE[k]`-almost everywhere
equality of `A` and `A'`. -/
theorem IsManifoldTangentPlaneAt.congr_ae {I : ModelWithCorners ℝ E H} {M : Type*}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {k : ℕ} {A A' : Set M} (hAA' : A =ᵐ[μHE[k]] A') {x : M}
    {W : Submodule ℝ (TangentSpace I x)} :
    IsManifoldTangentPlaneAt I M k A x W ↔ IsManifoldTangentPlaneAt I M k A' x W := by
  have hint (r₀ : ℝ) (φ : TangentSpace I x → ℝ) (lam : ℝ) :
      ∫ z in A ∩ Metric.ball x r₀,
          φ (lam⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k] =
        ∫ z in A' ∩ Metric.ball x r₀,
          φ (lam⁻¹ • riemannianLog I M x (Metric.ball 0 r₀) z) ∂μHE[k] :=
    setIntegral_congr_set (hAA'.inter Filter.EventuallyEqSet.rfl)
  rw [isManifoldTangentPlaneAt_def, isManifoldTangentPlaneAt_def]
  simp only [hint]

/-- On a `k`-dimensional subspace `W` of a finite-dimensional real inner product space `V`, the
`μHE[k]` measure of `W ∩ Metric.ball w δ` (`w ∈ W`) equals `volume (ball 0 δ)` in `ℝ^k`. -/
theorem submodule_inter_ball_euclideanHausdorffMeasure_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} (W : Submodule ℝ V) (hW : Module.finrank ℝ W = k)
    {w : V} (hw : w ∈ W) (δ : ℝ) :
    μHE[k] ((W : Set V) ∩ Metric.ball w δ) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ) := by
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] V := W.subtypeₗᵢ.comp eW.toLinearIsometry
  let φ : EuclideanSpace ℝ (Fin k) → V := fun u ↦ w + Φ u
  have hφ : Isometry φ := (isometry_add_left w).comp Φ.isometry
  have himg : φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin k)) δ =
      (W : Set V) ∩ Metric.ball w δ := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨W.add_mem hw (eW u).2, ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Φ.norm_map]
      exact mem_ball_zero_iff.mp hu
    · rintro ⟨hzW, hzB⟩
      refine ⟨eW.symm ⟨z - w, W.sub_mem hzW hw⟩, ?_, by simp [φ, Φ]⟩
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_eq_norm] using hzB
  rw [← himg, hφ.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

/-- **Uniqueness of the Riemannian blow-up tangent `k`-plane.** -/
theorem IsManifoldTangentPlaneAt.unique {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    {k : ℕ} {A : Set M} {x : M} {W₁ W₂ : Submodule ℝ (TangentSpace I x)}
    (h₁ : IsManifoldTangentPlaneAt I M k A x W₁)
    (h₂ : IsManifoldTangentPlaneAt I M k A x W₂) :
    W₁ = W₂ := by
  let _ : MeasurableSpace (TangentSpace I x) := borel (TangentSpace I x)
  have _ : BorelSpace (TangentSpace I x) := ⟨rfl⟩
  have _ : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r₀, hr₀, hU⟩ := exists_isNormalDomain_ball (I := I) (M := M) x
  rw [isManifoldTangentPlaneAt_def] at h₁ h₂
  have heq_int : ∀ φ : TangentSpace I x → ℝ, Continuous φ → HasCompactSupport φ →
      ∫ y in (W₁ : Set (TangentSpace I x)), φ y ∂μHE[k] =
        ∫ y in (W₂ : Set (TangentSpace I x)), φ y ∂μHE[k] := fun φ hφc hφs ↦
    tendsto_nhds_unique (h₁.2 hr₀ hU hφc hφs) (h₂.2 hr₀ hU hφc hφs)
  suffices hsub : ∀ {U V : Submodule ℝ (TangentSpace I x)},
      Module.finrank ℝ U = k →
      (∀ φ : TangentSpace I x → ℝ, Continuous φ → HasCompactSupport φ →
        ∫ y in (U : Set (TangentSpace I x)), φ y ∂μHE[k] =
          ∫ y in (V : Set (TangentSpace I x)), φ y ∂μHE[k]) →
      U ≤ V from
    le_antisymm (hsub h₁.1 heq_int) (hsub h₂.1 fun φ hφc hφs ↦ (heq_int φ hφc hφs).symm)
  intro U V hUdim hUV w hwU
  by_contra hwV
  have hclosed : IsClosed (V : Set (TangentSpace I x)) := Submodule.isClosed_of_finiteDimensional V
  obtain ⟨ε, hε, hdisj⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hwV)
  let B : ContDiffBump w := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hB_cont : Continuous B := (B.contDiff (n := (⊤ : ℕ∞))).continuous
  have hB_supp : HasCompactSupport B := B.hasCompactSupport
  have hV0 : ∫ y in (V : Set (TangentSpace I x)), B y ∂μHE[k] = 0 := by
    have heq0 : EqOn B 0 (V : Set (TangentSpace I x)) := fun y hyV ↦ by
      by_contra hne
      have hy_ball : y ∈ Metric.ball w ε := B.support_eq ▸ Function.mem_support.mpr hne
      exact hdisj hy_ball hyV
    rw [setIntegral_congr_fun hclosed.measurableSet heq0]
    simp
  have hU_int : IntegrableOn B (U : Set (TangentSpace I x)) μHE[k] := by
    let eU : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] U :=
      ((stdOrthonormalBasis ℝ U).reindex (finCongr hUdim)).repr.symm
    let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] TangentSpace I x :=
      U.subtypeₗᵢ.comp eU.toLinearIsometry
    have hrange : range Φ = (U : Set (TangentSpace I x)) := Set.ext fun z ↦
      ⟨by rintro ⟨u, rfl⟩; exact (eU u).2, fun hz ↦ ⟨eU.symm ⟨z, hz⟩, by simp [Φ]⟩⟩
    have hmeas : μHE[k].restrict (U : Set (TangentSpace I x)) =
        Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
        EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    rw [IntegrableOn, hmeas, integrable_map_measure hB_cont.aestronglyMeasurable
      Φ.continuous.aemeasurable]
    exact (hB_cont.comp Φ.continuous).integrable_of_hasCompactSupport
      (hB_supp.comp_isClosedEmbedding Φ.isometry.isClosedEmbedding)
  have hpos_meas : 0 < (μHE[k] ((U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2))).toReal := by
    rw [submodule_inter_ball_euclideanHausdorffMeasure_eq U hUdim hwU (ε / 2)]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ (half_pos hε)).ne' measure_ball_lt_top.ne
  have hU_ge : (μHE[k] ((U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2))).toReal ≤
      ∫ y in (U : Set (TangentSpace I x)), B y ∂μHE[k] := by
    have hsub_ball : (U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2) ⊆ U := inter_subset_left
    calc (μHE[k] ((U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2))).toReal
        = ∫ _y in (U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2), (1 : ℝ) ∂μHE[k] := by
            simp [Measure.real]
      _ ≤ ∫ y in (U : Set (TangentSpace I x)) ∩ Metric.ball w (ε / 2), B y ∂μHE[k] := by
            refine setIntegral_mono_on (integrableOn_const (hs := by
              rw [submodule_inter_ball_euclideanHausdorffMeasure_eq U hUdim hwU (ε / 2)]
              exact measure_ball_lt_top.ne)) (hU_int.mono_set hsub_ball)
              ((Submodule.isClosed_of_finiteDimensional U).measurableSet.inter measurableSet_ball)
              fun y hy ↦ B.one_of_mem_closedBall (ball_subset_closedBall hy.2) |>.ge
      _ ≤ ∫ y in (U : Set (TangentSpace I x)), B y ∂μHE[k] :=
            setIntegral_mono_set hU_int (Eventually.of_forall fun y ↦ B.nonneg' y)
              hsub_ball.eventuallySubset
  linarith [hUV B hB_cont hB_supp]

/-- Representative pair `(supportSet, multiplicity)` of a rectifiable `k`-varifold on `(I, M)`. -/
structure RectifiableWeightedSet (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)]
    (k : ℕ) where
  /-- Underlying countably `k`-rectifiable Borel set `A ⊆ M`. -/
  supportSet : Set M
  /-- Nonnegative multiplicity function `θ : M → ℝ≥0` supported strictly on `supportSet`. -/
  multiplicity : M → ℝ≥0
  /-- `supportSet` is Borel measurable. -/
  measurableSet_supportSet : MeasurableSet supportSet
  /-- `supportSet` is countably `k`-rectifiable. -/
  countablyRectifiable_supportSet : CountablyRectifiable k supportSet
  /-- `multiplicity` is Borel measurable. -/
  measurable_multiplicity : Measurable multiplicity
  /-- `multiplicity` is strictly positive precisely on `supportSet`. -/
  pos_multiplicity_iff : ∀ x, 0 < multiplicity x ↔ x ∈ supportSet
  /-- Compact finiteness `∫⁻_{K ∩ A} θ dμHE[k] < ⊤` for every compact `K ⊆ M`. -/
  lintegral_multiplicity_lt_top : ∀ K : Set M, IsCompact K →
    ∫⁻ x in K ∩ supportSet, (multiplicity x : ℝ≥0∞) ∂μHE[k] < ⊤
  /-- Almost every point of `supportSet` admits a blow-up tangent `k`-plane. -/
  ae_hasTangentPlane : ∀ᵐ x ∂μHE[k], x ∈ supportSet →
    ∃ W : Submodule ℝ (TangentSpace I x), IsManifoldTangentPlaneAt I M k supportSet x W
  /-- Tangential divergence of any `C¹` vector field is `AEStronglyMeasurable` with respect to the
  weighted Hausdorff measure. -/
  aestronglyMeasurable_subspaceDivergence :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    ∀ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
      AEStronglyMeasurable
        (fun x ↦ subspaceDivergence I
          (@dite _ (∃ W : Submodule ℝ (TangentSpace I x),
              IsManifoldTangentPlaneAt I M k supportSet x W)
            (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ⊥)) X)
        ((μHE[k].restrict supportSet).withDensity fun x ↦ (multiplicity x : ℝ≥0∞))

namespace RectifiableWeightedSet

variable {I : ModelWithCorners ℝ E H} {M : Type*}
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] {k : ℕ}

/-- Spatial weight measure `(μHE[k].restrict supportSet).withDensity multiplicity`. -/
def weightMeasure (R : RectifiableWeightedSet I M k) : Measure M :=
  (μHE[k].restrict R.supportSet).withDensity fun x ↦ (R.multiplicity x : ℝ≥0∞)

theorem supportSet_ae_eq_of_multiplicity_ae_eq {R₁ R₂ : RectifiableWeightedSet I M k}
    (h : R₁.multiplicity =ᵐ[μHE[k]] R₂.multiplicity) :
    R₁.supportSet =ᵐ[μHE[k]] R₂.supportSet := by
  filter_upwards [h] with x hx
  exact
    ⟨fun hx1 ↦ (R₂.pos_multiplicity_iff x).mp (hx ▸ (R₁.pos_multiplicity_iff x).mpr hx1),
     fun hx2 ↦ (R₁.pos_multiplicity_iff x).mp (hx.symm ▸ (R₂.pos_multiplicity_iff x).mpr hx2)⟩

theorem weightMeasure_eq_of_multiplicity_ae_eq {R₁ R₂ : RectifiableWeightedSet I M k}
    (h : R₁.multiplicity =ᵐ[μHE[k]] R₂.multiplicity) :
    R₁.weightMeasure = R₂.weightMeasure := by
  have hsupp := supportSet_ae_eq_of_multiplicity_ae_eq h
  rw [weightMeasure, weightMeasure, Measure.restrict_congr_set hsupp]
  refine withDensity_congr_ae ?_
  exact ae_restrict_of_ae (h.mono fun x hx ↦ congrArg ENNReal.ofNNReal hx)

/-- Pointwise chosen tangent `k`-plane (`⊥` off regular points). -/
def tangentSubspaceAt (R : RectifiableWeightedSet I M k) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  @dite _ (∃ W : Submodule ℝ (TangentSpace I x), IsManifoldTangentPlaneAt I M k R.supportSet x W)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ⊥)

theorem tangentSubspaceAt_eq_of_multiplicity_ae_eq [I.Boundaryless]
    {R₁ R₂ : RectifiableWeightedSet I M k}
    (h : R₁.multiplicity =ᵐ[μHE[k]] R₂.multiplicity) (x : M) :
    R₁.tangentSubspaceAt x = R₂.tangentSubspaceAt x := by
  classical
  have hsupp := supportSet_ae_eq_of_multiplicity_ae_eq h
  have hiff : ∀ W : Submodule ℝ (TangentSpace I x),
      IsManifoldTangentPlaneAt I M k R₁.supportSet x W ↔
        IsManifoldTangentPlaneAt I M k R₂.supportSet x W :=
    fun W ↦ IsManifoldTangentPlaneAt.congr_ae hsupp
  rw [tangentSubspaceAt, tangentSubspaceAt]
  split_ifs with h1 h2 h2
  · exact ((hiff _).mp (Classical.choose_spec h1)).unique (Classical.choose_spec h2)
  · obtain ⟨W, hW⟩ := h1
    exact absurd ⟨W, (hiff W).mp hW⟩ h2
  · obtain ⟨W, hW⟩ := h2
    exact absurd ⟨W, (hiff W).mpr hW⟩ h1
  · rfl

/-- Setoid identifying rectifiable weighted sets when their multiplicities agree `μHE[k]`-a.e. -/
instance instSetoid : Setoid (RectifiableWeightedSet I M k) where
  r R₁ R₂ := R₁.multiplicity =ᵐ[μHE[k]] R₂.multiplicity
  iseqv := ⟨fun _ ↦ EventuallyEq.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

end RectifiableWeightedSet

/-- **Rectifiable `k`-varifold on a Riemannian manifold `(I, M)`.** Defined as the quotient of
`RectifiableWeightedSet I M k` modulo `μHE[k]`-almost everywhere equality. -/
def RectifiableManifoldVarifold (I : ModelWithCorners ℝ E H) (M : Type*)
    [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] (k : ℕ) : Type _ :=
  Quotient (RectifiableWeightedSet.instSetoid (I := I) (M := M) (k := k))

namespace RectifiableManifoldVarifold

variable {I : ModelWithCorners ℝ E H} {M : Type*}
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y)] {k : ℕ}

/-- Quotient constructor `underline_v(A, θ)` for a rectifiable `k`-varifold. -/
def mk (R : RectifiableWeightedSet I M k) : RectifiableManifoldVarifold I M k :=
  Quotient.mk _ R

/-- Every rectifiable `k`-varifold is represented by some `RectifiableWeightedSet I M k`. -/
theorem exists_rep (S : RectifiableManifoldVarifold I M k) :
    ∃ R : RectifiableWeightedSet I M k, S = mk R :=
  Quotient.inductionOn S fun R ↦ ⟨R, rfl⟩

/-- Spatial weight measure `‖S‖` of a rectifiable `k`-varifold `S`. -/
def weightMeasure (S : RectifiableManifoldVarifold I M k) : Measure M :=
  Quotient.liftOn S RectifiableWeightedSet.weightMeasure
    fun _ _ h ↦ RectifiableWeightedSet.weightMeasure_eq_of_multiplicity_ae_eq h

@[simp]
theorem weightMeasure_mk (R : RectifiableWeightedSet I M k) :
    (mk R).weightMeasure = R.weightMeasure := by
  rfl

/-- The weight measure of any rectifiable `k`-varifold is finite on every compact set `K ⊆ M`. -/
theorem weightMeasure_lt_top_of_isCompact (S : RectifiableManifoldVarifold I M k)
    {K : Set M} (hK : IsCompact K) : S.weightMeasure K < ⊤ := by
  refine Quotient.inductionOn S fun R ↦ ?_
  change R.weightMeasure K < ⊤
  rw [RectifiableWeightedSet.weightMeasure, withDensity_apply _ hK.isClosed.measurableSet,
    Measure.restrict_restrict hK.isClosed.measurableSet]
  exact R.lintegral_multiplicity_lt_top K hK

/-- The weight measure of any rectifiable `k`-varifold is locally finite on `M`. -/
instance instIsLocallyFiniteMeasureWeightMeasure [I.Boundaryless]
    (S : RectifiableManifoldVarifold I M k) :
    IsLocallyFiniteMeasure S.weightMeasure := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨r, R₀, hr, hrR₀, hNR₀, _, hK⟩ :=
    exists_isNormalDomain_ball_with_isCompact_riemannianExp_image_closedBall (I := I) (M := M) x
  have hNr : IsNormalDomain I M x (Metric.ball 0 r) :=
    hNR₀.ball (Metric.ball_subset_ball hrR₀.le) hr
  refine ⟨riemannianExp I M x '' Metric.closedBall 0 r,
    Filter.mem_of_superset hNr.image_mem_nhds (image_mono Metric.ball_subset_closedBall),
    S.weightMeasure_lt_top_of_isCompact hK⟩

/-- Integrality predicate: the multiplicity takes positive natural-number values `μHE[k]`-almost
everywhere on the support set. -/
def IsIntegral (S : RectifiableManifoldVarifold I M k) : Prop :=
  Quotient.liftOn S
    (fun R ↦ ∀ᵐ x ∂μHE[k], x ∈ R.supportSet → ∃ m : ℕ, 1 ≤ m ∧ R.multiplicity x = m)
    fun _ _ h ↦ propext <| by
      have hsupp := RectifiableWeightedSet.supportSet_ae_eq_of_multiplicity_ae_eq h
      constructor <;> intro hint
      · filter_upwards [hint, h, hsupp] with x hx hmul hsp hx2
        obtain ⟨m, hm1, hm⟩ := hx (hsp.mpr hx2)
        exact ⟨m, hm1, hmul.symm.trans hm⟩
      · filter_upwards [hint, h, hsupp] with x hx hmul hsp hx1
        obtain ⟨m, hm1, hm⟩ := hx (hsp.mp hx1)
        exact ⟨m, hm1, hmul.trans hm⟩

@[simp]
theorem isIntegral_mk (R : RectifiableWeightedSet I M k) :
    (mk R).IsIntegral ↔
      ∀ᵐ x ∂μHE[k], x ∈ R.supportSet → ∃ m : ℕ, 1 ≤ m ∧ R.multiplicity x = m := by
  rfl

/-- For an integral varifold `mk R`, `μHE[k].restrict R.supportSet ≤ (mk R).weightMeasure`. -/
theorem restrict_le_weightMeasure_of_isIntegral {R : RectifiableWeightedSet I M k}
    (hint : (mk R).IsIntegral) :
    μHE[k].restrict R.supportSet ≤ (mk R).weightMeasure := by
  intro s
  refine Measure.le_iff.mpr (fun t ht ↦ ?_) s
  rw [weightMeasure_mk, RectifiableWeightedSet.weightMeasure, withDensity_apply _ ht]
  calc μHE[k].restrict R.supportSet t
      = ∫⁻ _x in t, 1 ∂(μHE[k].restrict R.supportSet) := by simp
    _ ≤ ∫⁻ x in t, (R.multiplicity x : ℝ≥0∞) ∂(μHE[k].restrict R.supportSet) := by
        refine lintegral_mono_ae ?_
        have hae : ∀ᵐ x ∂(μHE[k].restrict R.supportSet),
            (1 : ℝ≥0∞) ≤ (R.multiplicity x : ℝ≥0∞) := by
          rw [ae_restrict_iff' R.measurableSet_supportSet]
          filter_upwards [hint] with x hx hxR
          obtain ⟨m, hm1, hm⟩ := hx hxR
          rw [hm]
          exact_mod_cast hm1
        exact ae_restrict_of_ae hae

/-- Predicate that `W ≤ TangentSpace I x` is a blow-up tangent `k`-plane of `S` at `x`. -/
def HasTangentPlaneAt (S : RectifiableManifoldVarifold I M k) (x : M)
    (W : Submodule ℝ (TangentSpace I x)) : Prop :=
  Quotient.liftOn S (fun R ↦ IsManifoldTangentPlaneAt I M k R.supportSet x W)
    fun _ _ h ↦ propext <| IsManifoldTangentPlaneAt.congr_ae
      (RectifiableWeightedSet.supportSet_ae_eq_of_multiplicity_ae_eq h)

@[simp]
theorem hasTangentPlaneAt_mk (R : RectifiableWeightedSet I M k) (x : M)
    (W : Submodule ℝ (TangentSpace I x)) :
    (mk R).HasTangentPlaneAt x W ↔ IsManifoldTangentPlaneAt I M k R.supportSet x W := by
  rfl

/-- Regular point predicate: `S` admits a (necessarily unique) blow-up tangent `k`-plane at `x`. -/
def IsRegularPoint (S : RectifiableManifoldVarifold I M k) (x : M) : Prop :=
  ∃ W : Submodule ℝ (TangentSpace I x), S.HasTangentPlaneAt x W

theorem isRegularPoint_def (S : RectifiableManifoldVarifold I M k) (x : M) :
    S.IsRegularPoint x ↔ ∃ W : Submodule ℝ (TangentSpace I x), S.HasTangentPlaneAt x W := by
  rfl

variable [I.Boundaryless]

/-- Tangent `k`-plane `T_x S ≤ TangentSpace I x` at `x` (`⊥` if `x` is not regular). -/
def tangentSubspaceAt (S : RectifiableManifoldVarifold I M k) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  Quotient.liftOn S (fun R ↦ R.tangentSubspaceAt x)
    fun _ _ h ↦ RectifiableWeightedSet.tangentSubspaceAt_eq_of_multiplicity_ae_eq h x

@[simp]
theorem tangentSubspaceAt_mk (R : RectifiableWeightedSet I M k) (x : M) :
    (mk R).tangentSubspaceAt x = R.tangentSubspaceAt x := by
  rfl

/-- At a regular point `x` of `S`, `S.tangentSubspaceAt x` satisfies `HasTangentPlaneAt`. -/
theorem hasTangentPlaneAt_tangentSubspaceAt {S : RectifiableManifoldVarifold I M k} {x : M}
    (hx : S.IsRegularPoint x) :
    S.HasTangentPlaneAt x (S.tangentSubspaceAt x) := by
  classical
  refine Quotient.inductionOn S (fun R hR ↦ ?_) hx
  change IsManifoldTangentPlaneAt I M k R.supportSet x (R.tangentSubspaceAt x)
  rw [RectifiableWeightedSet.tangentSubspaceAt]
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd hR h

theorem finrank_tangentSubspaceAt_of_isRegularPoint {S : RectifiableManifoldVarifold I M k} {x : M}
    (hx : S.IsRegularPoint x) :
    Module.finrank ℝ (S.tangentSubspaceAt x) = k := by
  refine Quotient.inductionOn S (fun R hR ↦ ?_) hx
  have h := hasTangentPlaneAt_tangentSubspaceAt (S := mk R) hR
  rw [hasTangentPlaneAt_mk, isManifoldTangentPlaneAt_def] at h
  exact h.1

theorem tangentSubspaceAt_eq_of_hasTangentPlaneAt {S : RectifiableManifoldVarifold I M k} {x : M}
    {W : Submodule ℝ (TangentSpace I x)} (hW : S.HasTangentPlaneAt x W) :
    S.tangentSubspaceAt x = W := by
  refine Quotient.inductionOn S (fun R hWR ↦ ?_) hW
  have h1 := hasTangentPlaneAt_tangentSubspaceAt (S := mk R) ⟨W, hWR⟩
  rw [hasTangentPlaneAt_mk] at h1
  exact h1.unique hWR

omit [I.Boundaryless] in
/-- Almost every point with respect to `S.weightMeasure` is a regular point of `S`. -/
theorem ae_isRegularPoint (S : RectifiableManifoldVarifold I M k) :
    ∀ᵐ x ∂S.weightMeasure, S.IsRegularPoint x := by
  refine Quotient.inductionOn S fun R ↦ ?_
  change ∀ᵐ x ∂R.weightMeasure, ∃ W, IsManifoldTangentPlaneAt I M k R.supportSet x W
  exact withDensity_absolutelyContinuous _ _
    ((ae_restrict_iff' R.measurableSet_supportSet).mpr R.ae_hasTangentPlane)

/-- `AEStronglyMeasurable` tangential divergence for any `C¹` vector field `X` on `M`. -/
theorem aestronglyMeasurable_subspaceDivergence (S : RectifiableManifoldVarifold I M k)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    AEStronglyMeasurable (fun x ↦ subspaceDivergence I (S.tangentSubspaceAt x) X)
      S.weightMeasure :=
  Quotient.inductionOn S (fun R ↦ R.aestronglyMeasurable_subspaceDivergence X hX)

/-- For any compactly supported `C¹` vector field `X` on `M`, `x ↦ subspaceDivergence I (T_x S) X`
is Bochner integrable with respect to `S.weightMeasure`. -/
theorem integrable_subspaceDivergence_of_hasCompactSupport (S : RectifiableManifoldVarifold I M k)
    {X : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hsupp : HasCompactSupport (β := E) X) :
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    Integrable (fun x ↦ subspaceDivergence I (S.tangentSubspaceAt x) X) S.weightMeasure := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have haesm := S.aestronglyMeasurable_subspaceDivergence hX
  let K : Set M := tsupport (α := E) X
  have hK : IsCompact K := hsupp
  choose U C hU_open hxU hC_nonneg hC_le using
    fun x : K ↦ exists_open_nhds_abs_subspaceDivergence_le (I := I) x.1 hX
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun x ↦ hU_open x)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let Cmax : ℝ := ∑ x ∈ s, C x
  have hpt : ∀ y : M, |subspaceDivergence I (S.tangentSubspaceAt y) X| ≤
      K.indicator (fun _ ↦ Cmax) y := by
    intro y
    by_cases hyK : y ∈ K
    · rw [indicator_of_mem hyK]
      obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp (hs hyK)
      exact (hC_le x y hyU _).trans
        (Finset.single_le_sum (fun z _ ↦ hC_nonneg z) hxs)
    · rw [indicator_of_notMem hyK,
        subspaceDivergence_eq_zero_of_notMem_tsupport _ hyK, abs_zero]
  have hint_ind : Integrable (K.indicator fun _ : M ↦ Cmax) S.weightMeasure :=
    (integrableOn_const (hs := (S.weightMeasure_lt_top_of_isCompact hK).ne)).integrable_indicator
      hK.isClosed.measurableSet
  exact hint_ind.mono' haesm (Eventually.of_forall fun y ↦ by
    rw [Real.norm_eq_abs]; exact hpt y)

/-- **First variation** `δS(X) = ∫_S div_{T_x S} X d‖S‖` of a rectifiable `k`-varifold `S`. -/
def firstVariation (S : RectifiableManifoldVarifold I M k) (X : (x : M) → TangentSpace I x) : ℝ :=
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  ∫ x, subspaceDivergence I (S.tangentSubspaceAt x) X ∂S.weightMeasure

theorem firstVariation_def (S : RectifiableManifoldVarifold I M k)
    (X : (x : M) → TangentSpace I x) :
    S.firstVariation X =
      let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      ∫ x, subspaceDivergence I (S.tangentSubspaceAt x) X ∂S.weightMeasure := by
  rfl

@[simp]
theorem firstVariation_zero (S : RectifiableManifoldVarifold I M k) :
    S.firstVariation 0 = 0 := by
  simp [firstVariation_def]

/-- **Stationarity predicate.** A rectifiable `k`-varifold `S` on `M` is stationary if its first
variation vanishes for every compactly supported `C¹` vector field on `M`. -/
def IsStationary (S : RectifiableManifoldVarifold I M k) : Prop :=
  ∀ X : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
    HasCompactSupport (β := E) X →
    S.firstVariation X = 0

theorem isStationary_def (S : RectifiableManifoldVarifold I M k) :
    S.IsStationary ↔
      ∀ X : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) →
        HasCompactSupport (β := E) X →
        S.firstVariation X = 0 := by
  rfl

end RectifiableManifoldVarifold

end RectifiableVarifolds

/-! ### 4. Concrete Euclidean `k`-plane witnesses -/

section EuclideanWitnesses

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

private theorem isManifoldTangentPlaneAt_euclideanSubspace {k : ℕ} (W : Submodule ℝ F)
    (hW : Module.finrank ℝ W = k) {x : F} (hx : x ∈ W) :
    IsManifoldTangentPlaneAt 𝓘(ℝ, F) F k (W : Set F) x
      (W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap) := by
  let _ : MeasurableSpace (TangentSpace 𝓘(ℝ, F) x) := borel (TangentSpace 𝓘(ℝ, F) x)
  have _ : BorelSpace (TangentSpace 𝓘(ℝ, F) x) := ⟨rfl⟩
  let eT : TangentSpace 𝓘(ℝ, F) x ≃ₗᵢ[ℝ] F :=
    (NormedSpace.fromTangentSpace x).toLinearEquiv.isometryOfInner fun _ _ ↦ rfl
  have heT_symm : ∀ u : F, eT.symm u = (NormedSpace.fromTangentSpace x).symm u := fun _ ↦ rfl
  set WT : Submodule ℝ (TangentSpace 𝓘(ℝ, F) x) :=
    W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap
  have hWT_dim : Module.finrank ℝ WT = k := by
    dsimp only [WT]
    rw [LinearEquiv.finrank_map_eq (NormedSpace.fromTangentSpace x).symm.toLinearEquiv, hW]
  rw [isManifoldTangentPlaneAt_def]
  refine ⟨hWT_dim, fun r₀ hr₀ hU φ hφ_cont hφ_supp ↦ ?_⟩
  obtain ⟨Rφ, hRφ⟩ := hφ_supp.isBounded.subset_closedBall 0
  let R₁ : ℝ := max Rφ 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  have hlog_eq : ∀ z ∈ Metric.ball x r₀,
      riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) z = eT.symm (z - x) :=
    fun z hz ↦ riemannianLog_ball_model_space hz
  let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
    ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
  let ΦW : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] F := W.subtypeₗᵢ.comp eW.toLinearIsometry
  let ΦWT : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, F) x :=
    eT.symm.toLinearIsometry.comp ΦW
  have hrange_WT : range ΦWT = (WT : Set (TangentSpace 𝓘(ℝ, F) x)) := by
    ext v
    dsimp only [WT]
    simp only [ΦWT, LinearIsometry.coe_comp, Function.comp_apply, mem_range]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨ΦW u, (eW u).2, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨eW.symm ⟨w, hw⟩, by simp [ΦW, heT_symm]⟩
  have hmeas_WT : μHE[k].restrict (WT : Set (TangentSpace 𝓘(ℝ, F) x)) =
      Measure.map ΦWT (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    rw [← hrange_WT, ← ΦWT.isometry.map_euclideanHausdorffMeasure,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  have hWT_eval : ∫ y in (WT : Set (TangentSpace 𝓘(ℝ, F) x)), φ y ∂μHE[k] =
      ∫ u : EuclideanSpace ℝ (Fin k), φ (ΦWT u) := by
    rw [hmeas_WT, integral_map ΦWT.continuous.aemeasurable hφ_cont.aestronglyMeasurable]
  rw [hWT_eval]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀ hR₁_pos)] with lam hlam
  have hlam_pos : 0 < lam := hlam.1
  have hlam_R₁ : lam * R₁ < r₀ := (lt_div_iff₀ hR₁_pos).mp hlam.2
  let ψ_lam : EuclideanSpace ℝ (Fin k) → F := fun u ↦ x + ΦW (lam • u)
  have hmeas_W : μHE[k].restrict (W : Set F) =
      (ENNReal.ofReal (lam ^ k)) •
        Measure.map ψ_lam (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    have htrans_isom : Isometry (fun u : EuclideanSpace ℝ (Fin k) ↦ x + ΦW u) :=
      (isometry_add_left x).comp ΦW.isometry
    have hcomp : ψ_lam = (fun u ↦ x + ΦW u) ∘ (fun u : EuclideanSpace ℝ (Fin k) ↦ lam • u) := rfl
    have hmap_smul : Measure.map (fun u : EuclideanSpace ℝ (Fin k) ↦ lam • u)
        (volume : Measure (EuclideanSpace ℝ (Fin k))) =
        (ENNReal.ofReal (|lam⁻¹| ^ k)) • (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      simpa [finrank_euclideanSpace_fin] using
        Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin k))) hlam_pos.ne'
    have hrange_tr : range (fun u : EuclideanSpace ℝ (Fin k) ↦ x + ΦW u) = (W : Set F) := by
      ext z
      exact ⟨by rintro ⟨u, rfl⟩; exact W.add_mem hx (eW u).2,
        fun hz ↦ ⟨eW.symm ⟨z - x, W.sub_mem hz hx⟩, by simp [ΦW]⟩⟩
    have hmap_tr : Measure.map (fun u : EuclideanSpace ℝ (Fin k) ↦ x + ΦW u)
        ((ENNReal.ofReal (|lam⁻¹| ^ k)) • (volume : Measure (EuclideanSpace ℝ (Fin k)))) =
        (ENNReal.ofReal (|lam⁻¹| ^ k)) • Measure.map (fun u : EuclideanSpace ℝ (Fin k) ↦ x + ΦW u)
          (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      ext s hs
      rw [Measure.map_apply htrans_isom.continuous.measurable hs, smul_apply,
        smul_apply, Measure.map_apply htrans_isom.continuous.measurable hs]
    rw [hcomp,
      ← Measure.map_map htrans_isom.continuous.measurable (continuous_const_smul lam).measurable,
      hmap_smul, hmap_tr, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      htrans_isom.map_euclideanHausdorffMeasure, hrange_tr, smul_smul, abs_inv,
      abs_of_pos hlam_pos, inv_pow, ← ENNReal.ofReal_mul (pow_nonneg hlam_pos.le k),
      mul_inv_cancel₀ (pow_ne_zero k hlam_pos.ne'), ENNReal.ofReal_one, one_smul]
  let g_lam : F → ℝ := (Metric.ball x r₀).indicator
    (fun z ↦ φ (lam⁻¹ • riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) z))
  have hg_cont_on : Continuous g_lam := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ Metric.ball x r₀
    · have h1 : ContinuousAt
          (fun q ↦ φ (lam⁻¹ • riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) q)) z :=
        hφ_cont.continuousAt.comp
          ((hU.continuousOn_riemannianLog.continuousAt
            (hU.isOpen_image.mem_nhds (mem_image_riemannianExp_ball_of_mem_ball hU hz))).const_smul
              lam⁻¹)
      refine h1.congr ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with q hq
      simp [g_lam, hq]
    · have hz_out : z ∈ (Metric.closedBall x (lam * max Rφ 0))ᶜ := by
        intro hcb
        apply hz
        rw [Metric.mem_ball, dist_comm]
        have hd : dist x z ≤ lam * max Rφ 0 := by simpa [Metric.mem_closedBall, dist_comm] using hcb
        calc dist x z ≤ lam * max Rφ 0 := hd
          _ < lam * R₁ := mul_lt_mul_of_pos_left (by dsimp only [R₁]; linarith) hlam_pos
          _ < r₀ := hlam_R₁
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_out] with q hq
      dsimp only [g_lam]
      by_cases hqb : q ∈ Metric.ball x r₀
      · rw [indicator_of_mem hqb]
        by_contra hne
        have hmem_supp : lam⁻¹ • riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) q ∈
            Metric.closedBall 0 Rφ :=
          hRφ (subset_tsupport φ (Function.mem_support.mpr (Ne.symm hne)))
        have hnorm_le : ‖lam⁻¹ • riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) q‖ ≤ max Rφ 0 :=
          (mem_closedBall_zero_iff.mp hmem_supp).trans (le_max_left Rφ 0)
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hlam_pos,
          norm_riemannianLog_eq_dist hU hqb, inv_mul_le_iff₀ hlam_pos] at hnorm_le
        exact hq (by simpa [Metric.mem_closedBall, dist_comm] using hnorm_le)
      · simp [hqb]
  have hind_eq : ∫ z in (W : Set F) ∩ Metric.ball x r₀,
      φ (lam⁻¹ • riemannianLog 𝓘(ℝ, F) F x (Metric.ball 0 r₀) z) ∂μHE[k] =
      ∫ z, g_lam z ∂(μHE[k].restrict (W : Set F)) := by
    dsimp only [g_lam]
    rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_comm]
  have hcomp_eq : ∀ u : EuclideanSpace ℝ (Fin k), g_lam (ψ_lam u) = φ (ΦWT u) := by
    intro u
    by_cases hu_ball : ψ_lam u ∈ Metric.ball x r₀
    · dsimp only [g_lam]
      rw [indicator_of_mem hu_ball, hlog_eq (ψ_lam u) hu_ball]
      have hsub : ψ_lam u - x = lam • ΦW u := by
        dsimp only [ψ_lam]; rw [add_sub_cancel_left, map_smul]
      rw [hsub, map_smul, inv_smul_smul₀ hlam_pos.ne']
      rfl
    · dsimp only [g_lam]
      rw [indicator_of_notMem hu_ball]
      symm
      by_contra hne
      have hmem : ΦWT u ∈ Metric.closedBall 0 Rφ := hRφ (subset_tsupport φ hne)
      have hu_norm : ‖u‖ ≤ max Rφ 0 := by
        have : ‖ΦWT u‖ ≤ Rφ := mem_closedBall_zero_iff.mp hmem
        rw [ΦWT.norm_map] at this
        exact this.trans (le_max_left Rφ 0)
      apply hu_ball
      rw [Metric.mem_ball]
      dsimp only [ψ_lam]
      rw [dist_eq_norm, add_sub_cancel_left, ΦW.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos hlam_pos]
      calc lam * ‖u‖ ≤ lam * max Rφ 0 := mul_le_mul_of_nonneg_left hu_norm hlam_pos.le
        _ < lam * R₁ := mul_lt_mul_of_pos_left (by dsimp only [R₁]; linarith) hlam_pos
        _ < r₀ := hlam_R₁
  have hψ_cont : Continuous ψ_lam :=
    continuous_const.add (ΦW.continuous.comp (continuous_const_smul lam))
  rw [hind_eq, hmeas_W, integral_smul_measure,
    integral_map hψ_cont.aemeasurable hg_cont_on.aestronglyMeasurable,
    ENNReal.toReal_ofReal (pow_nonneg hlam_pos.le k), smul_eq_mul, ← mul_assoc]
  have hrpow_inv : lam ^ (-(k : ℝ)) * lam ^ k = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hlam_pos, neg_add_cancel, Real.rpow_zero]
  rw [hrpow_inv, one_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ (hcomp_eq u).symm)

omit [MeasurableSpace F] [BorelSpace F] in
private theorem subspaceDivergence_map_fromTangentSpace_symm (W : Submodule ℝ F) {x : F}
    {X : (y : F) → TangentSpace 𝓘(ℝ, F) y} (hX_at : DifferentiableAt ℝ X x) :
    subspaceDivergence 𝓘(ℝ, F) (W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap) X =
      LinearMap.trace ℝ F (W.starProjection.comp
        (fderiv ℝ (fun y : F ↦ NormedSpace.fromTangentSpace y (X y)) x)).toLinearMap := by
  let eT : TangentSpace 𝓘(ℝ, F) x ≃ₗᵢ[ℝ] F :=
    (NormedSpace.fromTangentSpace x).toLinearEquiv.isometryOfInner fun _ _ ↦ rfl
  let bW := stdOrthonormalBasis ℝ W
  let WT : Submodule ℝ (TangentSpace 𝓘(ℝ, F) x) :=
    W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap
  let eWT : W ≃ₗᵢ[ℝ] WT :=
    (W.equivMapOfInjective _ (NormedSpace.fromTangentSpace x).symm.injective).isometryOfInner
      fun u v ↦ by
        change inner ℝ (eT.symm (u : F)) (eT.symm (v : F)) = inner ℝ (u : F) (v : F)
        exact eT.symm.inner_map_map (u : F) (v : F)
  rw [subspaceDivergence_eq_sum_orthonormalBasis WT X (bW.map eWT),
    trace_starProjection_comp_eq_sum_orthonormalBasis W _ bW]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconn := leviCivitaConnection_eq_fderiv_model_space (V := X) hX_at (bW i : F)
  have hvec : (bW.map eWT i : TangentSpace 𝓘(ℝ, F) x) =
      (tangentSpaceCastModel 𝓘(ℝ, F) x).symm (bW i : F) := rfl
  rw [hvec]
  change inner ℝ (tangentSpaceCastModel 𝓘(ℝ, F) x (leviCivitaConnection 𝓘(ℝ, F) F X x
    ((tangentSpaceCastModel 𝓘(ℝ, F) x).symm (bW i : F)))) (bW i : F) =
    inner ℝ (fderiv ℝ X x (bW i : F)) (bW i : F)
  rw [hconn]

/-- Unit-multiplicity weighted set attached to a `k`-dimensional linear subspace `W ≤ F`. -/
def euclideanSubspaceWeightedSet {k : ℕ} (W : Submodule ℝ F) (hW : Module.finrank ℝ W = k) :
    RectifiableWeightedSet 𝓘(ℝ, F) F k where
  supportSet := (W : Set F)
  multiplicity := (W : Set F).indicator fun _ ↦ 1
  measurableSet_supportSet := (Submodule.isClosed_of_finiteDimensional W).measurableSet
  countablyRectifiable_supportSet := by
    let eW : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] W :=
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
    let Φ : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] F := W.subtypeₗᵢ.comp eW.toLinearIsometry
    have himg : Φ '' univ = (W : Set F) := by
      rw [image_univ]
      exact Set.ext fun z ↦
        ⟨by rintro ⟨u, rfl⟩; exact (eW u).2, fun hz ↦ ⟨eW.symm ⟨z, hz⟩, by simp [Φ]⟩⟩
    rw [← himg]
    exact CountablyRectifiable.of_lipschitzOnWith Φ.isometry.lipschitzWith.lipschitzOnWith
  measurable_multiplicity :=
    measurable_const.indicator (Submodule.isClosed_of_finiteDimensional W).measurableSet
  pos_multiplicity_iff x := by
    by_cases hx : x ∈ (W : Set F) <;> simp [hx]
  lintegral_multiplicity_lt_top K hK := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
    have hsub : K ∩ (W : Set F) ⊆ (W : Set F) ∩ Metric.ball 0 (max R 1) := fun z ⟨hzK, hzW⟩ ↦
      ⟨hzW, Metric.ball_subset_ball (le_max_left R 1) (hR hzK)⟩
    calc ∫⁻ x in K ∩ (W : Set F),
          (((W : Set F).indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ≥0∞) ∂μHE[k]
        ≤ ∫⁻ _x in K ∩ (W : Set F), 1 ∂μHE[k] := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ (W : Set F) <;> simp [hx]
      _ = μHE[k] (K ∩ (W : Set F)) := by simp
      _ ≤ μHE[k] ((W : Set F) ∩ Metric.ball 0 (max R 1)) := measure_mono hsub
      _ = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) (max R 1)) :=
          submodule_inter_ball_euclideanHausdorffMeasure_eq W hW W.zero_mem (max R 1)
      _ < ⊤ := measure_ball_lt_top
  ae_hasTangentPlane := Eventually.of_forall fun x hx ↦
    ⟨W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap,
      isManifoldTangentPlaneAt_euclideanSubspace W hW hx⟩
  aestronglyMeasurable_subspaceDivergence := by
    intro _ _ X hX
    have _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    have hX_diff : ContDiff ℝ 1 (fun y : F ↦ NormedSpace.fromTangentSpace y (X y)) :=
      contMDiff_vectorSpace_iff_contDiff.mp hX
    let f_cont : F → ℝ := fun x ↦
      LinearMap.trace ℝ F (W.starProjection.comp
        (fderiv ℝ (fun y : F ↦ NormedSpace.fromTangentSpace y (X y)) x)).toLinearMap
    have hf_cont : Continuous f_cont := by
      let trL : (F →L[ℝ] F) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ F).comp (ContinuousLinearMap.coeLM ℝ)
      exact trL.continuous_of_finiteDimensional.comp
        (continuous_const.mul (hX_diff.continuous_fderiv one_ne_zero))
    refine hf_cont.aestronglyMeasurable.congr ?_
    have hae_W : ∀ᵐ x ∂((μHE[k].restrict (W : Set F)).withDensity fun x ↦
        (((W : Set F).indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ≥0∞)), x ∈ W :=
      withDensity_absolutelyContinuous _ _
        ((ae_restrict_iff' (Submodule.isClosed_of_finiteDimensional W).measurableSet).mpr
          (Eventually.of_forall fun _ hx ↦ hx))
    filter_upwards [hae_W] with x hxW
    have htan_x := isManifoldTangentPlaneAt_euclideanSubspace W hW hxW
    have hex : ∃ P, IsManifoldTangentPlaneAt 𝓘(ℝ, F) F k (W : Set F) x P := ⟨_, htan_x⟩
    have hchoose : @dite _ (∃ P, IsManifoldTangentPlaneAt 𝓘(ℝ, F) F k (W : Set F) x P)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ ⊥) =
        W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap := by
      cases Classical.propDecidable (∃ P, IsManifoldTangentPlaneAt 𝓘(ℝ, F) F k (W : Set F) x P) with
      | isFalse h => exact absurd hex h
      | isTrue h => exact (Classical.choose_spec h).unique htan_x
    rw [hchoose]
    exact (subspaceDivergence_map_fromTangentSpace_symm W
      (hX_diff.differentiable one_ne_zero).differentiableAt).symm

/-- **Rectifiable `k`-varifold attached to a `k`-dimensional subspace `W ≤ F`.** -/
def euclideanSubspaceVarifold {k : ℕ} (W : Submodule ℝ F) (hW : Module.finrank ℝ W = k) :
    RectifiableManifoldVarifold 𝓘(ℝ, F) F k :=
  RectifiableManifoldVarifold.mk (euclideanSubspaceWeightedSet W hW)

/-- `euclideanSubspaceVarifold W hW` is an integral `k`-varifold. -/
theorem isIntegral_euclideanSubspaceVarifold {k : ℕ} (W : Submodule ℝ F)
    (hW : Module.finrank ℝ W = k) :
    (euclideanSubspaceVarifold W hW).IsIntegral := by
  rw [euclideanSubspaceVarifold, RectifiableManifoldVarifold.isIntegral_mk]
  refine Eventually.of_forall fun x hx ↦ ⟨1, le_rfl, ?_⟩
  dsimp only [euclideanSubspaceWeightedSet] at hx ⊢
  rw [indicator_of_mem hx, Nat.cast_one]

/-- Every point `x ∈ W` is a regular point of `euclideanSubspaceVarifold W hW`. -/
theorem isRegularPoint_euclideanSubspaceVarifold {k : ℕ} (W : Submodule ℝ F)
    (hW : Module.finrank ℝ W = k) {x : F} (hx : x ∈ W) :
    (euclideanSubspaceVarifold W hW).IsRegularPoint x :=
  ⟨W.map (NormedSpace.fromTangentSpace x).symm.toLinearMap,
    isManifoldTangentPlaneAt_euclideanSubspace W hW hx⟩

/-- **Stationarity of Euclidean `k`-planes.** Every `k`-dimensional linear subspace `W ≤ F` defines
a stationary integral `k`-varifold `euclideanSubspaceVarifold W hW`. -/
theorem isStationary_euclideanSubspaceVarifold {k : ℕ} (W : Submodule ℝ F)
    (hW : Module.finrank ℝ W = k) :
    (euclideanSubspaceVarifold W hW).IsStationary := by
  intro X hX hX_supp
  have _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hX_c1 : ContDiff ℝ 1 (fun y : F ↦ NormedSpace.fromTangentSpace y (X y)) :=
    contMDiff_vectorSpace_iff_contDiff.mp hX
  have hweight : (euclideanSubspaceVarifold W hW).weightMeasure = μHE[k].restrict (W : Set F) := by
    rw [euclideanSubspaceVarifold, RectifiableManifoldVarifold.weightMeasure_mk,
      RectifiableWeightedSet.weightMeasure]
    dsimp only [euclideanSubspaceWeightedSet]
    have hae1 : (fun x : F ↦ (((W : Set F).indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ≥0∞)) =ᵐ[
        μHE[k].restrict (W : Set F)] 1 := by
      change ∀ᵐ x ∂(μHE[k].restrict (W : Set F)),
        (((W : Set F).indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ≥0∞) = 1
      rw [ae_restrict_iff' (Submodule.isClosed_of_finiteDimensional W).measurableSet]
      exact Eventually.of_forall fun x hx ↦ by rw [indicator_of_mem hx, ENNReal.coe_one]
    rw [withDensity_congr_ae hae1, withDensity_one]
  rw [RectifiableManifoldVarifold.firstVariation_def, hweight]
  cases k with
  | zero =>
    have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hW
    subst hW_bot
    have hpt : ∀ x ∈ (⊥ : Submodule ℝ F),
        subspaceDivergence 𝓘(ℝ, F) ((euclideanSubspaceVarifold ⊥ hW).tangentSubspaceAt x) X = 0 :=
      fun x hx ↦ by
        have htan := isManifoldTangentPlaneAt_euclideanSubspace (⊥ : Submodule ℝ F) hW hx
        have heq := (euclideanSubspaceVarifold ⊥ hW).tangentSubspaceAt_eq_of_hasTangentPlaneAt htan
        rw [heq, Submodule.map_bot, subspaceDivergence_bot]
    rw [setIntegral_congr_fun (Submodule.isClosed_of_finiteDimensional _).measurableSet hpt]
    simp
  | succ m =>
    let eW : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] W :=
      ((stdOrthonormalBasis ℝ W).reindex (finCongr hW)).repr.symm
    let Φ : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] F := W.subtypeₗᵢ.comp eW.toLinearIsometry
    have hrange : range Φ = (W : Set F) := Set.ext fun z ↦
      ⟨by rintro ⟨u, rfl⟩; exact (eW u).2, fun hz ↦ ⟨eW.symm ⟨z, hz⟩, by simp [Φ]⟩⟩
    let L : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] F := Φ.toContinuousLinearMap
    let Ψ : (Fin (m + 1) → ℝ) →L[ℝ] F := A.comp L.symm.toContinuousLinearMap
    let projW : F →L[ℝ] (Fin (m + 1) → ℝ) := L.toContinuousLinearMap.comp A.adjoint
    have hmap_W : μHE[m + 1].restrict (W : Set F) =
        Measure.map Ψ (volume : Measure (Fin (m + 1) → ℝ)) := by
      have hmeas_W : μHE[m + 1].restrict (W : Set F) =
          Measure.map Φ (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [← hrange, ← Φ.isometry.map_euclideanHausdorffMeasure,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) =
          Measure.map L.symm (volume : Measure (Fin (m + 1) → ℝ)) :=
        (PiLp.volume_preserving_toLp (Fin (m + 1))).map_eq.symm
      rw [hmeas_W, hvol, Measure.map_map Φ.continuous.measurable L.symm.continuous.measurable]
      rfl
    let Xf : F → F := fun y ↦ NormedSpace.fromTangentSpace y (X y)
    let Y : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun u ↦ projW (Xf (Ψ u))
    have hY_c1 : ContDiff ℝ 1 Y := projW.contDiff.comp (hX_c1.comp Ψ.contDiff)
    have hY_supp : HasCompactSupport Y := by
      obtain ⟨R, hR⟩ := hX_supp.isBounded.subset_closedBall 0
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin (m + 1) → ℝ) (max R 0)) fun u hu ↦ ?_
      have hXne : X (Ψ u) ≠ 0 := fun h0 ↦ hu (by simp [Y, Xf, h0])
      have hΨR : ‖Ψ u‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport X hXne))
      have hLpR : ‖L.symm u‖ ≤ R := by simpa [Ψ, A, Φ.norm_map] using hΨR
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      exact fun i ↦ (PiLp.norm_apply_le (L.symm u) i).trans (hLpR.trans (le_max_left R 0))
    have hPW : W.starProjection = Ψ.comp projW := by
      have hcomp : Ψ.comp projW = A.comp A.adjoint := by ext v; simp [Ψ, projW]
      rw [hcomp]; ext v
      have hmem : (A.comp A.adjoint) v ∈ W := by
        change Φ (A.adjoint v) ∈ (W : Set F); rw [← hrange]; exact mem_range_self _
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw ↦ ?_
      obtain ⟨u, rfl⟩ : w ∈ range Φ := hrange.symm ▸ show w ∈ (W : Set F) from hw
      change inner ℝ (v - Φ (A.adjoint v)) (Φ u) = 0
      have hadj : inner ℝ (A.adjoint v) u = inner ℝ v (Φ u) := A.adjoint_inner_left u v
      rw [inner_sub_left, Φ.inner_map_map, hadj, sub_self]
    let f_cont : F → ℝ := fun x ↦
      LinearMap.trace ℝ F (W.starProjection.comp (fderiv ℝ Xf x)).toLinearMap
    have hf_cont : Continuous f_cont := by
      let trL : (F →L[ℝ] F) →ₗ[ℝ] ℝ := (LinearMap.trace ℝ F).comp (ContinuousLinearMap.coeLM ℝ)
      exact trL.continuous_of_finiteDimensional.comp
        (continuous_const.mul (hX_c1.continuous_fderiv one_ne_zero))
    have hpt_W : ∀ x ∈ (W : Set F),
        subspaceDivergence 𝓘(ℝ, F) ((euclideanSubspaceVarifold W hW).tangentSubspaceAt x) X =
          f_cont x := fun x hxW ↦ by
      have htan := isManifoldTangentPlaneAt_euclideanSubspace W hW hxW
      have heq := (euclideanSubspaceVarifold W hW).tangentSubspaceAt_eq_of_hasTangentPlaneAt htan
      rw [heq]
      exact subspaceDivergence_map_fromTangentSpace_symm W
        (hX_c1.differentiable one_ne_zero).differentiableAt
    rw [setIntegral_congr_fun (Submodule.isClosed_of_finiteDimensional W).measurableSet hpt_W,
      hmap_W, integral_map Ψ.continuous.aemeasurable hf_cont.aestronglyMeasurable]
    have hdiv_pt (u : Fin (m + 1) → ℝ) :
        (∑ i : Fin (m + 1), fderiv ℝ Y u (Pi.single i 1) i) = f_cont (Ψ u) := by
      have hdY : HasFDerivAt Y (projW.comp ((fderiv ℝ Xf (Ψ u)).comp Ψ)) u :=
        projW.hasFDerivAt.comp u (((hX_c1.differentiable one_ne_zero (Ψ u)).hasFDerivAt).comp u
          Ψ.hasFDerivAt)
      have htr1 : (∑ i : Fin (m + 1), fderiv ℝ Y u (Pi.single i 1) i) =
          LinearMap.trace ℝ (Fin (m + 1) → ℝ) (fderiv ℝ Y u).toLinearMap := by
        rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin (m + 1)))
          (fderiv ℝ Y u).toLinearMap]; simp [Matrix.trace]
      rw [htr1, hdY.fderiv, ← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.trace_comp_comm',
        ← ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.comp_assoc, ← hPW]
    simp_rw [← hdiv_pt]
    exact (integral_divergence_eq_zero hY_c1 hY_supp).2

end EuclideanWitnesses

end TauCeti.Manifold

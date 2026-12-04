/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.ClosedRange
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SubmoduleAdjoint

/-!
# Real Hilbert Complexes, Hodge Decomposition, and the Mixed Hodge–Laplacian

Foundational theory of real Hilbert complexes `W₀ →ₗ.[ℝ] W₁ →ₗ.[ℝ] W₂`: bounded embeddings,
`graphL2`, `interDomainL2`, `IsCochainPair`, `HasPoincareBound`, `poincareLiftL`,
Hodge decomposition projections, compactness criteria, mixed Hodge–Laplacian well-posedness
(`HodgeMixedSpace`, `hodgeLaplacianSol`), and `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` witnesses.
All theorems compile `sorry`-free under standard Lean axioms.

## Main declarations
* `PaperLib.FiniteElement.HilbertComplex.toClosedLinearPMap`, `graphL2`, `mkGraphL2`, `graphFstL`,
  `graphApplyL`, `l1GraphNorm`, `interDomainL2`, `mkInterDomainL2`, `interFstL`, `interApplyL`,
  `interAdjointApplyL`.
* `PaperLib.FiniteElement.HilbertComplex.IsCochainPair`, `HasPoincareBound`,
  `isClosed_range_iff_exists_hasPoincareBound`, `poincareLiftEquiv`, `poincareLiftL`.
* `PaperLib.FiniteElement.HilbertComplex.cocycleSubmodule`, `exactSubmodule`, `coexactSubmodule`,
  `harmonicSubmodule`, `projExactL`, `projHarmonicL`, `projCocycleL`, `projCoexactL`,
  `eq_projExactL_add_projHarmonicL_add_projCoexactL`.
* `PaperLib.FiniteElement.HilbertComplex.finiteDimensional_harmonicSubmodule_of_isCompactOperator`,
  `exists_hasPoincareBound_of_isCompactOperator_interFstL`.
* `PaperLib.FiniteElement.HilbertComplex.HodgeMixedSpace`, `hodgeLaplacianBilin`,
  `hodgeInfSupConst`, `hodgeMixedRhs`, `hodgeLaplacianEquiv`, `hodgeLaplacianSol`,
  `existsUnique_hodgeLaplacianSol`, and witnesses.
-/

public section
noncomputable section
open scoped InnerProductSpace LinearPMap
open LinearPMap hiding map_add map_sub map_neg map_zero map_smul smul_apply
namespace PaperLib.FiniteElement.HilbertComplex

/-! ### 1. Embedding Bounded Operators as Closed Partial Linear Maps -/
section ToClosedLinearPMap
variable {R W₀ W₁ : Type*} [CommRing R] [AddCommGroup W₀] [Module R W₀]
  [TopologicalSpace W₀] [AddCommGroup W₁] [Module R W₁] [TopologicalSpace W₁]

/-- Embed a continuous linear map `A : W₀ →L[R] W₁` as a partial linear map on `⊤`. -/
@[expose] def toClosedLinearPMap (A : W₀ →L[R] W₁) : W₀ →ₗ.[R] W₁ := A.toPMap ⊤
/-- Definitional unfolding of `toClosedLinearPMap`. -/
theorem toClosedLinearPMap_def (A : W₀ →L[R] W₁) :
    toClosedLinearPMap A = A.toPMap ⊤ := rfl
/-- The domain of `toClosedLinearPMap A` is `⊤`. -/
@[simp] theorem toClosedLinearPMap_domain (A : W₀ →L[R] W₁) :
    (toClosedLinearPMap A).domain = ⊤ := rfl
/-- Evaluating `toClosedLinearPMap A` applies `A` to the underlying vector. -/
@[simp, grind =] theorem toClosedLinearPMap_apply (A : W₀ →L[R] W₁)
    (x : (toClosedLinearPMap A).domain) : toClosedLinearPMap A x = A x.1 := rfl
/-- The kernel of `toClosedLinearPMap A` coincides with `A.ker`. -/
@[simp] theorem toClosedLinearPMap_ker (A : W₀ →L[R] W₁) :
    (toClosedLinearPMap A).ker = A.ker := by ext x; simp [toClosedLinearPMap_def]
/-- The range of `toClosedLinearPMap A` coincides with `A.range`. -/
@[simp] theorem toClosedLinearPMap_range (A : W₀ →L[R] W₁) :
    PaperLib.LinearPMap.range (toClosedLinearPMap A) = A.range := by
  ext y
  rw [toClosedLinearPMap_def, PaperLib.LinearPMap.mem_range, LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨x, trivial⟩, hx⟩⟩
/-- `toClosedLinearPMap A` has dense domain `⊤`. -/
theorem dense_toClosedLinearPMap_domain (A : W₀ →L[R] W₁) :
    Dense ((toClosedLinearPMap A).domain : Set W₀) := by
  rw [toClosedLinearPMap_domain, Submodule.top_coe]; exact dense_univ
/-- Every continuous linear map into a Hausdorff space defines a closed partial linear map. -/
@[simp] theorem isClosed_toClosedLinearPMap [T2Space W₁] (A : W₀ →L[R] W₁) :
    (toClosedLinearPMap A).IsClosed := by
  have hgraph : ((toClosedLinearPMap A).graph : Set (W₀ × W₁)) = {p | A p.1 = p.2} := by
    ext ⟨x, y⟩; rw [SetLike.mem_coe, LinearPMap.mem_graph_iff,
      toClosedLinearPMap_def, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ h1 ▸ h2, fun h ↦ ⟨⟨x, trivial⟩, rfl, h⟩⟩
  rw [LinearPMap.IsClosed, hgraph]
  exact isClosed_eq (A.continuous.comp continuous_fst) continuous_snd
end ToClosedLinearPMap
section ToClosedLinearPMapAdjoint
variable {𝕜 W₀ W₁ : Type*} [RCLike 𝕜] [NormedAddCommGroup W₀] [InnerProductSpace 𝕜 W₀]
  [CompleteSpace W₀] [NormedAddCommGroup W₁] [InnerProductSpace 𝕜 W₁] [CompleteSpace W₁]
/-- The unbounded adjoint of `toClosedLinearPMap A` equals `toClosedLinearPMap A.adjoint`. -/
@[simp] theorem toClosedLinearPMap_adjoint (A : W₀ →L[𝕜] W₁) :
    (toClosedLinearPMap A).adjoint = toClosedLinearPMap (ContinuousLinearMap.adjoint A) :=
  ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense A (by simp)
end ToClosedLinearPMapAdjoint

/-! ### 2. Graph-`L²` Space and Graph Norm API -/
section GraphL2Algebra
variable {W₀ W₁ : Type*} [AddCommGroup W₀] [Module ℝ W₀] [AddCommGroup W₁] [Module ℝ W₁]
/-- The graph of `T : W₀ →ₗ.[ℝ] W₁` viewed as a submodule of `WithLp 2 (W₀ × W₁)`. -/
@[expose] def graphL2 (T : W₀ →ₗ.[ℝ] W₁) : Submodule ℝ (WithLp 2 (W₀ × W₁)) :=
  T.graph.comap (WithLp.linearEquiv 2 ℝ (W₀ × W₁)).toLinearMap
/-- Definitional unfolding of `graphL2`. -/
theorem graphL2_def (T : W₀ →ₗ.[ℝ] W₁) :
    graphL2 T = T.graph.comap (WithLp.linearEquiv 2 ℝ (W₀ × W₁)).toLinearMap := rfl
/-- Membership in `graphL2 T` characterizes graph pairs `(p.fst, p.snd)`. -/
@[simp, grind =] theorem mem_graphL2 {T : W₀ →ₗ.[ℝ] W₁} {p : WithLp 2 (W₀ × W₁)} :
    p ∈ graphL2 T ↔ ∃ hx : p.fst ∈ T.domain, T ⟨p.fst, hx⟩ = p.snd := by
  rw [graphL2_def, Submodule.mem_comap, mem_graph_iff]
  exact ⟨by rintro ⟨⟨x, hx⟩, hx1, hx2⟩; subst hx1; exact ⟨hx, hx2⟩,
    fun ⟨hx, hTx⟩ ↦ ⟨⟨p.fst, hx⟩, rfl, hTx⟩⟩
/-- Canonical graph-`L²` embedding of a domain element `x : T.domain`. -/
@[expose] def mkGraphL2 (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) : graphL2 T :=
  ⟨WithLp.toLp 2 (x.1, T x), mem_graphL2.mpr ⟨x.2, rfl⟩⟩
/-- Definitional unfolding of `mkGraphL2`. -/
theorem mkGraphL2_def (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) :
    mkGraphL2 T x = ⟨WithLp.toLp 2 (x.1, T x), mem_graphL2.mpr ⟨x.2, rfl⟩⟩ := rfl
/-- Linear isomorphism between `T.domain` and `graphL2 T`. -/
@[expose] def domainEquivGraphL2 (T : W₀ →ₗ.[ℝ] W₁) : T.domain ≃ₗ[ℝ] graphL2 T where
  toFun := mkGraphL2 T
  map_add' x y := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (T.map_add x y)))
  map_smul' c x := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (T.map_smul c x)))
  invFun u := ⟨(u : WithLp 2 (W₀ × W₁)).fst, (mem_graphL2.mp u.2).1⟩; left_inv _ := rfl
  right_inv u := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (mem_graphL2.mp u.2).2))
/-- Definitional unfolding of `domainEquivGraphL2`. -/
theorem domainEquivGraphL2_def (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) :
    domainEquivGraphL2 T x = mkGraphL2 T x := rfl
/-- Forward application of `domainEquivGraphL2 T` equals `mkGraphL2 T`. -/
@[simp] theorem domainEquivGraphL2_apply (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) :
    domainEquivGraphL2 T x = mkGraphL2 T x := rfl
end GraphL2Algebra

section GraphL2Normed
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
/-- Continuous projection from `graphL2 T` onto the domain component in `W₀`. -/
@[expose] def graphFstL (T : W₀ →ₗ.[ℝ] W₁) : graphL2 T →L[ℝ] W₀ :=
  (WithLp.fstL 2 ℝ W₀ W₁).comp (graphL2 T).subtypeL
/-- Definitional unfolding of `graphFstL`. -/
theorem graphFstL_def (T : W₀ →ₗ.[ℝ] W₁) :
    graphFstL T = (WithLp.fstL 2 ℝ W₀ W₁).comp (graphL2 T).subtypeL := rfl
/-- Evaluation of `graphFstL T` returns the first coordinate. -/
@[simp, grind =] theorem graphFstL_apply (T : W₀ →ₗ.[ℝ] W₁) (u : graphL2 T) :
    graphFstL T u = (u : WithLp 2 (W₀ × W₁)).fst := rfl
/-- The first coordinate of any `u : graphL2 T` lies in `T.domain`. -/
theorem graphFstL_mem_domain {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) :
    graphFstL T u ∈ T.domain := (mem_graphL2.mp u.2).1
/-- Applying `graphFstL T` to `mkGraphL2 T x` recovers `(x : W₀)`. -/
theorem graphFstL_mkGraphL2 (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) :
    graphFstL T (mkGraphL2 T x) = x.1 := rfl
/-- Continuous projection from `graphL2 T` onto the value component `T x` in `W₁`. -/
@[expose] def graphApplyL (T : W₀ →ₗ.[ℝ] W₁) : graphL2 T →L[ℝ] W₁ :=
  (WithLp.sndL 2 ℝ W₀ W₁).comp (graphL2 T).subtypeL
/-- Definitional unfolding of `graphApplyL`. -/
theorem graphApplyL_def (T : W₀ →ₗ.[ℝ] W₁) :
    graphApplyL T = (WithLp.sndL 2 ℝ W₀ W₁).comp (graphL2 T).subtypeL := rfl
/-- Evaluation of `graphApplyL T` returns the second coordinate. -/
@[simp, grind =] theorem graphApplyL_apply (T : W₀ →ₗ.[ℝ] W₁) (u : graphL2 T) :
    graphApplyL T u = (u : WithLp 2 (W₀ × W₁)).snd := rfl
/-- On `u : graphL2 T`, `T` evaluated at `graphFstL T u` equals `graphApplyL T u`. -/
theorem graphApplyL_eq_apply {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) :
    T ⟨graphFstL T u, graphFstL_mem_domain u⟩ = graphApplyL T u := (mem_graphL2.mp u.2).2
/-- Applying `graphApplyL T` to `mkGraphL2 T x` returns `T x`. -/
theorem graphApplyL_mkGraphL2 (T : W₀ →ₗ.[ℝ] W₁) (x : T.domain) :
    graphApplyL T (mkGraphL2 T x) = T x := rfl
/-- Reconstructing `mkGraphL2 T` from `graphFstL T u` recovers `u`. -/
theorem mkGraphL2_graphFstL {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) :
    mkGraphL2 T ⟨graphFstL T u, graphFstL_mem_domain u⟩ = u :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl (graphApplyL_eq_apply u)))
/-- Inverse application of `domainEquivGraphL2 T` projects onto `graphFstL T`. -/
@[simp] theorem domainEquivGraphL2_symm_apply (T : W₀ →ₗ.[ℝ] W₁) (u : graphL2 T) :
    (domainEquivGraphL2 T).symm u = ⟨graphFstL T u, graphFstL_mem_domain u⟩ := rfl
/-- Inner product on `graphL2 T` splits as the sum of domain and range inner products. -/
theorem graphL2_inner_eq {T : W₀ →ₗ.[ℝ] W₁} (u v : graphL2 T) :
    ⟪u, v⟫_ℝ = ⟪graphFstL T u, graphFstL T v⟫_ℝ + ⟪graphApplyL T u, graphApplyL T v⟫_ℝ :=
  WithLp.prod_inner_apply (u : WithLp 2 (W₀ × W₁)) (v : WithLp 2 (W₀ × W₁))
/-- Squared graph-`L²` norm identity `‖u‖² = ‖u₁‖² + ‖T u₁‖²`. -/
theorem graphL2_norm_sq {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) :
    ‖u‖ ^ 2 = ‖graphFstL T u‖ ^ 2 + ‖graphApplyL T u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, graphL2_inner_eq]
/-- The domain coordinate norm is bounded by the graph-`L²` norm. -/
theorem norm_graphFstL_le {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) : ‖graphFstL T u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (graphL2_norm_sq u ▸ le_add_of_nonneg_right (sq_nonneg _))
/-- The value coordinate norm is bounded by the graph-`L²` norm. -/
theorem norm_graphApplyL_le {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) : ‖graphApplyL T u‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (graphL2_norm_sq u ▸ le_add_of_nonneg_left (sq_nonneg _))
/-- The `L¹`-type graph norm `‖u₁‖ + ‖T u₁‖` on `graphL2 T`. -/
@[expose] def l1GraphNorm {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) : ℝ :=
  ‖graphFstL T u‖ + ‖graphApplyL T u‖
/-- Definitional unfolding of `l1GraphNorm`. -/
theorem l1GraphNorm_def {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) :
    l1GraphNorm u = ‖graphFstL T u‖ + ‖graphApplyL T u‖ := rfl
/-- The `L²` graph norm is bounded above by the `L¹` graph norm. -/
theorem norm_le_l1GraphNorm {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) : ‖u‖ ≤ l1GraphNorm u := by
  refine (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [graphL2_norm_sq, add_sq]
  linarith [mul_nonneg (norm_nonneg (graphFstL T u)) (norm_nonneg (graphApplyL T u))]
/-- The `L¹` graph norm is bounded above by `√2` times the `L²` graph norm. -/
theorem l1GraphNorm_le {T : W₀ →ₗ.[ℝ] W₁} (u : graphL2 T) : l1GraphNorm u ≤ Real.sqrt 2 * ‖u‖ := by
  refine (sq_le_sq₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), graphL2_norm_sq]
  nlinarith [sq_nonneg (‖graphFstL T u‖ - ‖graphApplyL T u‖)]
/-- When `T` is closed, `graphL2 T` is a closed submodule of `WithLp 2 (W₀ × W₁)`. -/
theorem isClosed_graphL2 {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) :
    _root_.IsClosed (graphL2 T : Set (WithLp 2 (W₀ × W₁))) := by
  rw [graphL2_def]; exact hcl.preimage (WithLp.prodContinuousLinearEquiv 2 ℝ W₀ W₁).continuous
/-- When `W₀` and `W₁` are Hilbert spaces and `T` is closed, `graphL2 T` is complete. -/
theorem completeSpace_graphL2 [CompleteSpace W₀] [CompleteSpace W₁] {T : W₀ →ₗ.[ℝ] W₁}
    (hcl : T.IsClosed) : CompleteSpace (graphL2 T) := (isClosed_graphL2 hcl).completeSpace_coe
/-- Typeclass instance witnessing completeness of `graphL2 T` when `[Fact T.IsClosed]`. -/
instance instCompleteSpaceGraphL2 [CompleteSpace W₀] [CompleteSpace W₁]
    (T : W₀ →ₗ.[ℝ] W₁) [Fact T.IsClosed] : CompleteSpace (graphL2 T) :=
  completeSpace_graphL2 Fact.out
end GraphL2Normed

/-! ### 3. Intersection Domain `D(d₁) ∩ D(d₀†)` with `L²` Graph Norm -/
section InterDomainL2
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
/-- The intersection domain `D(d₁) ∩ D(d₀†)` equipped with `‖u‖² + ‖d₁ u‖² + ‖d₀† u‖²`. -/
@[expose] def interDomainL2 (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    Submodule ℝ (WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))) :=
  let π₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₂).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ W₁ _).prod ((WithLp.fstL 2 ℝ W₂ W₀).comp (WithLp.sndL 2 ℝ W₁ _)))
  let π₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₀).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ W₁ _).prod ((WithLp.sndL 2 ℝ W₂ W₀).comp (WithLp.sndL 2 ℝ W₁ _)))
  (graphL2 d₁).comap π₁.toLinearMap ⊓ (graphL2 d₀.adjoint).comap π₀.toLinearMap
/-- Membership characterization for `interDomainL2`. -/
@[simp, grind =] theorem mem_interDomainL2 {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    {p : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))} :
    p ∈ interDomainL2 d₀ d₁ ↔ (∃ h₁ : p.fst ∈ d₁.domain, d₁ ⟨p.fst, h₁⟩ = p.snd.fst) ∧
      (∃ h₀ : p.fst ∈ d₀.adjoint.domain, d₀.adjoint ⟨p.fst, h₀⟩ = p.snd.snd) := by
  simp only [interDomainL2, Submodule.mem_inf, Submodule.mem_comap, mem_graphL2]; rfl
/-- Construct an element of `interDomainL2 d₀ d₁` from `u ∈ D(d₁) ∩ D(d₀†)`. -/
@[expose] def mkInterDomainL2 (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (u : W₁)
    (h₁ : u ∈ d₁.domain) (h₀ : u ∈ d₀.adjoint.domain) : interDomainL2 d₀ d₁ :=
  ⟨WithLp.toLp 2 (u, WithLp.toLp 2 (d₁ ⟨u, h₁⟩, d₀.adjoint ⟨u, h₀⟩)),
    mem_interDomainL2.mpr ⟨⟨h₁, rfl⟩, ⟨h₀, rfl⟩⟩⟩
/-- Continuous projection from `interDomainL2 d₀ d₁` onto the underlying vector in `W₁`. -/
@[expose] def interFstL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) : interDomainL2 d₀ d₁ →L[ℝ] W₁ :=
  (WithLp.fstL 2 ℝ W₁ (WithLp 2 (W₂ × W₀))).comp (interDomainL2 d₀ d₁).subtypeL
/-- Evaluation of `interFstL d₀ d₁` returns the `W₁` component. -/
@[simp, grind =] theorem interFstL_apply (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (u : interDomainL2 d₀ d₁) :
    interFstL d₀ d₁ u = (u : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))).fst := rfl
/-- The `W₁` component of `u : interDomainL2 d₀ d₁` belongs to `d₁.domain`. -/
theorem interFstL_mem_domain {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (u : interDomainL2 d₀ d₁) :
    interFstL d₀ d₁ u ∈ d₁.domain := (mem_interDomainL2.mp u.2).1.1
/-- The `W₁` component of `u : interDomainL2 d₀ d₁` belongs to `d₀.adjoint.domain`. -/
theorem interFstL_mem_adjoint_domain {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (u : interDomainL2 d₀ d₁) : interFstL d₀ d₁ u ∈ d₀.adjoint.domain :=
  (mem_interDomainL2.mp u.2).2.1
/-- Continuous projection from `interDomainL2 d₀ d₁` onto `d₁ u` in `W₂`. -/
@[expose] def interApplyL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) : interDomainL2 d₀ d₁ →L[ℝ] W₂ :=
  (WithLp.fstL 2 ℝ W₂ W₀).comp
    ((WithLp.sndL 2 ℝ W₁ (WithLp 2 (W₂ × W₀))).comp (interDomainL2 d₀ d₁).subtypeL)
/-- Evaluation of `interApplyL d₀ d₁` returns the `W₂` component. -/
@[simp, grind =] theorem interApplyL_apply (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (u : interDomainL2 d₀ d₁) :
    interApplyL d₀ d₁ u = (u : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))).snd.fst := rfl
/-- On `u : interDomainL2 d₀ d₁`, `d₁ (interFstL u) = interApplyL u`. -/
theorem interApplyL_eq_apply {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (u : interDomainL2 d₀ d₁) :
    d₁ ⟨interFstL d₀ d₁ u, interFstL_mem_domain u⟩ = interApplyL d₀ d₁ u :=
  (mem_interDomainL2.mp u.2).1.2
/-- Continuous projection from `interDomainL2 d₀ d₁` onto `d₀† u` in `W₀`. -/
@[expose] def interAdjointApplyL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    interDomainL2 d₀ d₁ →L[ℝ] W₀ :=
  (WithLp.sndL 2 ℝ W₂ W₀).comp
    ((WithLp.sndL 2 ℝ W₁ (WithLp 2 (W₂ × W₀))).comp (interDomainL2 d₀ d₁).subtypeL)
/-- Evaluation of `interAdjointApplyL d₀ d₁` returns the `W₀` component. -/
@[simp, grind =] theorem interAdjointApplyL_apply (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (u : interDomainL2 d₀ d₁) :
    interAdjointApplyL d₀ d₁ u = (u : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))).snd.snd := rfl
/-- On `u : interDomainL2 d₀ d₁`, `d₀† (interFstL u) = interAdjointApplyL u`. -/
theorem interAdjointApplyL_eq_apply {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (u : interDomainL2 d₀ d₁) : d₀.adjoint ⟨interFstL d₀ d₁ u, interFstL_mem_adjoint_domain u⟩ =
      interAdjointApplyL d₀ d₁ u := (mem_interDomainL2.mp u.2).2.2
/-- Inner product identity on `interDomainL2 d₀ d₁`. -/
theorem interDomainL2_inner_eq {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (u v : interDomainL2 d₀ d₁) :
    ⟪u, v⟫_ℝ = ⟪interFstL d₀ d₁ u, interFstL d₀ d₁ v⟫_ℝ +
      ⟪interApplyL d₀ d₁ u, interApplyL d₀ d₁ v⟫_ℝ +
      ⟪interAdjointApplyL d₀ d₁ u, interAdjointApplyL d₀ d₁ v⟫_ℝ := by
  change ⟪(u : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀))), (v : WithLp 2 (W₁ × WithLp 2 (W₂ × W₀)))⟫_ℝ = _
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, add_assoc]; rfl
/-- Squared norm identity `‖u‖² + ‖d₁ u‖² + ‖d₀† u‖²` on `interDomainL2 d₀ d₁`. -/
theorem interDomainL2_norm_sq {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (u : interDomainL2 d₀ d₁) :
    ‖u‖ ^ 2 = ‖interFstL d₀ d₁ u‖ ^ 2 + ‖interApplyL d₀ d₁ u‖ ^ 2 +
      ‖interAdjointApplyL d₀ d₁ u‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, interDomainL2_inner_eq]
/-- When `d₁` is closed and `d₀` is densely defined, `interDomainL2 d₀ d₁` is closed. -/
theorem isClosed_interDomainL2 {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hd₁ : d₁.IsClosed) (hd₀ : Dense (d₀.domain : Set W₀)) :
    _root_.IsClosed (interDomainL2 d₀ d₁ : Set (WithLp 2 (W₁ × WithLp 2 (W₂ × W₀)))) := by
  let π₁ := (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₂).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ W₁ _).prod ((WithLp.fstL 2 ℝ W₂ W₀).comp (WithLp.sndL 2 ℝ W₁ _)))
  let π₀ := (WithLp.prodContinuousLinearEquiv 2 ℝ W₁ W₀).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ W₁ _).prod ((WithLp.sndL 2 ℝ W₂ W₀).comp (WithLp.sndL 2 ℝ W₁ _)))
  exact ((isClosed_graphL2 hd₁).preimage π₁.continuous).inter
    ((isClosed_graphL2 (adjoint_isClosed hd₀)).preimage π₀.continuous)
/-- Completeness of `interDomainL2 d₀ d₁` when `d₁` is closed and `d₀` is densely defined. -/
theorem completeSpace_interDomainL2 [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hd₁ : d₁.IsClosed) (hd₀ : Dense (d₀.domain : Set W₀)) :
    CompleteSpace (interDomainL2 d₀ d₁) := (isClosed_interDomainL2 hd₁ hd₀).completeSpace_coe
end InterDomainL2

/-! ### 4. Cochain Pairs and Poincaré Inequalities -/
section CochainPair
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- Closed, densely defined `(d₀, d₁)` is a *cochain pair* if `d₀.range ≤ d₁.ker`. -/
@[expose] def IsCochainPair (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) : Prop :=
  d₀.IsClosed ∧ Dense (d₀.domain : Set W₀) ∧ d₁.IsClosed ∧ Dense (d₁.domain : Set W₁) ∧
    PaperLib.LinearPMap.range d₀ ≤ d₁.ker
/-- Definitional unfolding of `IsCochainPair`. -/
theorem isCochainPair_def (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    IsCochainPair d₀ d₁ = (d₀.IsClosed ∧ Dense (d₀.domain : Set W₀) ∧ d₁.IsClosed ∧
      Dense (d₁.domain : Set W₁) ∧ PaperLib.LinearPMap.range d₀ ≤ d₁.ker) := rfl
/-- Equivalence characterization of `IsCochainPair`. -/
@[grind =] theorem isCochainPair_iff {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} :
    IsCochainPair d₀ d₁ ↔ d₀.IsClosed ∧ Dense (d₀.domain : Set W₀) ∧ d₁.IsClosed ∧
      Dense (d₁.domain : Set W₁) ∧ PaperLib.LinearPMap.range d₀ ≤ d₁.ker := Iff.rfl
/-- Closedness of `d₀` from `IsCochainPair d₀ d₁`. -/
theorem IsCochainPair.isClosed_fst {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (h : IsCochainPair d₀ d₁) : d₀.IsClosed := h.1
/-- Domain density of `d₀` from `IsCochainPair d₀ d₁`. -/
theorem IsCochainPair.dense_fst {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (h : IsCochainPair d₀ d₁) : Dense (d₀.domain : Set W₀) := h.2.1
/-- Closedness of `d₁` from `IsCochainPair d₀ d₁`. -/
theorem IsCochainPair.isClosed_snd {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (h : IsCochainPair d₀ d₁) : d₁.IsClosed := h.2.2.1
/-- Domain density of `d₁` from `IsCochainPair d₀ d₁`. -/
theorem IsCochainPair.dense_snd {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (h : IsCochainPair d₀ d₁) : Dense (d₁.domain : Set W₁) := h.2.2.2.1
/-- Complex inclusion `d₀.range ≤ d₁.ker` from `IsCochainPair d₀ d₁`. -/
theorem IsCochainPair.range_le_ker {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (h : IsCochainPair d₀ d₁) : PaperLib.LinearPMap.range d₀ ≤ d₁.ker := h.2.2.2.2
/-- The adjoint pair `(d₁†, d₀†)` of a cochain pair `(d₀, d₁)` is again a cochain pair. -/
theorem IsCochainPair.adjoint [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (h : IsCochainPair d₀ d₁) :
    IsCochainPair d₁.adjoint d₀.adjoint := by
  refine ⟨adjoint_isClosed h.dense_snd, dense_adjoint_domain h.isClosed_snd.isClosable,
    adjoint_isClosed h.dense_fst, dense_adjoint_domain h.isClosed_fst.isClosable, ?_⟩
  rw [ker_adjoint_eq_orthogonal_range h.dense_fst]
  intro y hy w hw
  obtain ⟨g, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
  have hw1 := h.range_le_ker hw
  rw [real_inner_comm, adjoint_isFormalAdjoint h.dense_snd g ⟨w, ker_le_domain hw1⟩,
    coe_mem_ker_iff.mp hw1, inner_zero_right]
end CochainPair

section PoincareBound
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
/-- `T` has a *Poincaré bound* `c_p > 0` if `‖x‖ ≤ c_p * ‖T x‖` on `D(T) ∩ ker(T)ᗮ`. -/
@[expose] def HasPoincareBound (T : W₀ →ₗ.[ℝ] W₁) (c_p : ℝ) : Prop :=
  0 < c_p ∧ ∀ x : T.domain, (x : W₀) ∈ T.kerᗮ → ‖(x : W₀)‖ ≤ c_p * ‖T x‖
/-- Definitional unfolding of `HasPoincareBound`. -/
theorem hasPoincareBound_def (T : W₀ →ₗ.[ℝ] W₁) (c_p : ℝ) : HasPoincareBound T c_p =
    (0 < c_p ∧ ∀ x : T.domain, (x : W₀) ∈ T.kerᗮ → ‖(x : W₀)‖ ≤ c_p * ‖T x‖) := rfl
/-- Equivalence characterization of `HasPoincareBound`. -/
@[grind =] theorem hasPoincareBound_iff {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} :
    HasPoincareBound T c_p ↔
      0 < c_p ∧ ∀ x : T.domain, (x : W₀) ∈ T.kerᗮ → ‖(x : W₀)‖ ≤ c_p * ‖T x‖ := Iff.rfl
/-- Positivity of the Poincaré constant `c_p`. -/
theorem HasPoincareBound.pos {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} (hp : HasPoincareBound T c_p) :
    0 < c_p := hp.1
/-- The a priori bound `‖x‖ ≤ c_p * ‖T x‖` on `D(T) ∩ ker(T)ᗮ`. -/
theorem HasPoincareBound.norm_le {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} (hp : HasPoincareBound T c_p)
    (x : T.domain) (hx : (x : W₀) ∈ T.kerᗮ) : ‖(x : W₀)‖ ≤ c_p * ‖T x‖ := hp.2 x hx
/-- Monotonicity of `HasPoincareBound` with respect to larger constants. -/
theorem HasPoincareBound.mono {T : W₀ →ₗ.[ℝ] W₁} {c₁ c₂ : ℝ}
    (hp : HasPoincareBound T c₁) (hle : c₁ ≤ c₂) : HasPoincareBound T c₂ :=
  ⟨lt_of_lt_of_le hp.1 hle, fun x hx ↦
    (hp.2 x hx).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
private lemma exists_mem_orthogonal_ker_apply_eq [CompleteSpace W₀] {T : W₀ →ₗ.[ℝ] W₁}
    (hcl : T.IsClosed) {y : W₁} (hy : y ∈ PaperLib.LinearPMap.range T) :
    ∃ x : T.domain, (x : W₀) ∈ T.kerᗮ ∧ T x = y := by
  obtain ⟨x', hx'⟩ := PaperLib.LinearPMap.mem_range.mp hy
  let _ : CompleteSpace T.ker := (isClosed_ker hcl).completeSpace_coe
  let _ : T.ker.HasOrthogonalProjection := .ofCompleteSpace _
  have hk_ker := T.ker.starProjection_apply_mem (x' : W₀)
  refine ⟨x' - ⟨T.ker.starProjection (x' : W₀), ker_le_domain hk_ker⟩,
    T.ker.sub_starProjection_mem_orthogonal (x' : W₀), ?_⟩
  rw [T.map_sub, hx', coe_mem_ker_iff.mp hk_ker, sub_zero]
/-- A closed operator on a Hilbert space satisfying a Poincaré bound has closed range. -/
theorem HasPoincareBound.isClosed_range [CompleteSpace W₀] {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ}
    (hp : HasPoincareBound T c_p) (hcl : T.IsClosed) :
    _root_.IsClosed (PaperLib.LinearPMap.range T : Set W₁) := by
  rw [← isSeqClosed_iff_isClosed]; intro u y hu hy
  choose x hx_orth hx_eq using fun n ↦ exists_mem_orthogonal_ker_apply_eq hcl (hu n)
  have hcauchy : CauchySeq fun n ↦ (x n : W₀) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / c_p) (div_pos hε hp.pos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hbound := hp.norm_le (x m - x n) (T.kerᗮ.sub_mem (hx_orth m) (hx_orth n))
    rw [T.map_sub, hx_eq m, hx_eq n] at hbound; rw [dist_eq_norm]
    exact hbound.trans_lt ((mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN m hm n hn)
      hp.pos).trans_eq (mul_div_cancel₀ _ hp.pos.ne'))
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨z, _, hz2⟩ := (T.mem_graph_iff).mp (hcl.mem_of_tendsto
    (by rw [nhds_prod_eq]; exact hx₀.prodMk hy)
    (Filter.Eventually.of_forall fun n ↦ by rw [← hx_eq n]; exact T.mem_graph (x n)))
  exact PaperLib.LinearPMap.mem_range.mpr ⟨z, hz2⟩
/-- A closed operator between Hilbert spaces with closed range admits a Poincaré bound `c_p > 0`. -/
theorem exists_hasPoincareBound_of_isClosed_range [CompleteSpace W₀] [CompleteSpace W₁]
    {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed)
    (hR : _root_.IsClosed (PaperLib.LinearPMap.range T : Set W₁)) :
    ∃ c_p : ℝ, c_p > 0 ∧ HasPoincareBound T c_p := by
  obtain ⟨C, hC, hsol⟩ := exists_apply_eq_and_norm_le_of_range_eq hcl hR rfl
  refine ⟨C, hC, hC, fun x hx ↦ ?_⟩
  obtain ⟨x', hx', hx'norm⟩ := hsol (T x) (PaperLib.LinearPMap.apply_mem_range T x)
  have horth : ⟪(x : W₀), (x' : W₀) - (x : W₀)⟫_ℝ = 0 := (Submodule.mem_orthogonal' T.ker _).mp hx _
    (mem_ker_iff.mpr ⟨x' - x, rfl, by rw [T.map_sub, hx', sub_self]⟩)
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).trans hx'norm
  conv_rhs => rw [show (x' : W₀) = (x : W₀) + ((x' : W₀) - (x : W₀)) by abel,
    norm_add_sq_real, horth]
  linarith [sq_nonneg ‖(x' : W₀) - (x : W₀)‖]
/-- Closedness of the range of a closed operator is equivalent to a Poincaré bound. -/
theorem isClosed_range_iff_exists_hasPoincareBound [CompleteSpace W₀] [CompleteSpace W₁]
    {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) :
    _root_.IsClosed (PaperLib.LinearPMap.range T : Set W₁) ↔ ∃ c_p : ℝ, HasPoincareBound T c_p :=
  ⟨fun hR ↦ let ⟨c_p, _, hp⟩ := exists_hasPoincareBound_of_isClosed_range hcl hR; ⟨c_p, hp⟩,
    fun ⟨_, hp⟩ ↦ hp.isClosed_range hcl⟩
/-- A Poincaré bound for a closed densely defined operator transfers to its adjoint `T†`. -/
theorem HasPoincareBound.adjoint [CompleteSpace W₀] [CompleteSpace W₁]
    {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} (hp : HasPoincareBound T c_p)
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set W₀)) : HasPoincareBound T.adjoint c_p := by
  refine ⟨hp.pos, fun g hg ↦ ?_⟩
  have hrange : T.adjoint.kerᗮ = PaperLib.LinearPMap.range T := by
    rw [← topologicalClosure_range_eq_orthogonal_ker_adjoint hT,
      (hp.isClosed_range hcl).submodule_topologicalClosure_eq]
  obtain ⟨x, hx_orth, hx_eq⟩ := exists_mem_orthogonal_ker_apply_eq hcl (hrange ▸ hg)
  by_cases hg0 : ‖(g : W₁)‖ = 0; · rw [hg0]; exact mul_nonneg hp.pos.le (norm_nonneg _)
  refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0))
  calc ‖(g : W₁)‖ * ‖(g : W₁)‖ = ⟪(g : W₁), T x⟫_ℝ := by
        rw [← sq, ← real_inner_self_eq_norm_sq, hx_eq]
    _ = ⟪T† g, (x : W₀)⟫_ℝ := (adjoint_isFormalAdjoint hT g x).symm
    _ ≤ ‖T† g‖ * ‖(x : W₀)‖ := real_inner_le_norm _ _
    _ ≤ ‖T† g‖ * (c_p * ‖T x‖) := by gcongr; exact hp.norm_le x hx_orth
    _ = (c_p * ‖T† g‖) * ‖(g : W₁)‖ := by rw [hx_eq]; ring
/-- A Poincaré bound for a closed densely defined operator implies closedness of `T†.range`. -/
theorem HasPoincareBound.isClosed_range_adjoint [CompleteSpace W₀] [CompleteSpace W₁]
    {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} (hp : HasPoincareBound T c_p)
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set W₀)) :
    _root_.IsClosed (PaperLib.LinearPMap.range T.adjoint : Set W₀) :=
  (hp.adjoint hcl hT).isClosed_range (adjoint_isClosed hT)
/-- For a closed densely defined operator with a Poincaré bound, `T†.range = T.kerᗮ`. -/
theorem HasPoincareBound.range_adjoint_eq_orthogonal_ker [CompleteSpace W₀] [CompleteSpace W₁]
    {T : W₀ →ₗ.[ℝ] W₁} {c_p : ℝ} (hp : HasPoincareBound T c_p)
    (hcl : T.IsClosed) (hT : Dense (T.domain : Set W₀)) :
    PaperLib.LinearPMap.range T.adjoint = T.kerᗮ := by
  rw [ker_eq_orthogonal_range_adjoint hcl hT, Submodule.orthogonal_orthogonal_eq_closure,
    (hp.isClosed_range_adjoint hcl hT).submodule_topologicalClosure_eq]
end PoincareBound

/-! ### 5. Poincaré Lifting Equivalence and Bounded Right Inverse -/
section PoincareLift
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
/-- Continuous linear isomorphism between `graphL2 T ∩ (graphFstL T)⁻¹(T.kerᗮ)` and `T.range`. -/
@[expose] def poincareLiftEquiv {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) :
    (T.kerᗮ.comap (graphFstL T).toLinearMap) ≃L[ℝ] PaperLib.LinearPMap.range T :=
  have : CompleteSpace (graphL2 T) := completeSpace_graphL2 hcl
  have : CompleteSpace (T.kerᗮ.comap (graphFstL T).toLinearMap) :=
    ((Submodule.isClosed_orthogonal T.ker).preimage (graphFstL T).continuous).completeSpace_coe
  have : CompleteSpace (PaperLib.LinearPMap.range T) := (hp.isClosed_range hcl).completeSpace_coe
  let K := T.kerᗮ.comap (graphFstL T).toLinearMap
  ContinuousLinearEquiv.ofBijective
    { toLinearMap := ((graphApplyL T).toLinearMap.comp K.subtype).codRestrict
        (PaperLib.LinearPMap.range T) fun u ↦
        PaperLib.LinearPMap.mem_range.mpr
          ⟨⟨graphFstL T u.1, graphFstL_mem_domain u.1⟩, graphApplyL_eq_apply u.1⟩
      cont := ((graphApplyL T).continuous.comp continuous_subtype_val).subtype_mk _ }
    (by
      rw [Submodule.eq_bot_iff]; intro u hu
      have happ : graphApplyL T u.1 = 0 := congrArg Subtype.val hu
      have hker : graphFstL T u.1 ∈ T.ker := mem_ker_iff.mpr
        ⟨⟨graphFstL T u.1, graphFstL_mem_domain u.1⟩, rfl, (graphApplyL_eq_apply u.1).trans happ⟩
      have hfst : graphFstL T u.1 = 0 := (Submodule.mem_bot ℝ).mp <|
        T.ker.orthogonal_disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hker, u.2⟩
      exact Subtype.ext (Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext hfst happ))))
    (by
      rw [Submodule.eq_top_iff']; intro y
      obtain ⟨x, hx_orth, hx_eq⟩ := exists_mem_orthogonal_ker_apply_eq hcl y.2
      exact ⟨⟨mkGraphL2 T x, hx_orth⟩, Subtype.ext hx_eq⟩)
/-- Applying `poincareLiftEquiv` returns `graphApplyL T u.1`. -/
@[simp] theorem poincareLiftEquiv_apply {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) (u : T.kerᗮ.comap (graphFstL T).toLinearMap) :
    (poincareLiftEquiv hcl hp u : W₁) = graphApplyL T u.1 := rfl
/-- Bounded right-inverse lift `T.range →L[ℝ] graphL2 T` landing in `T.kerᗮ`. -/
@[expose] def poincareLiftL {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) : PaperLib.LinearPMap.range T →L[ℝ] graphL2 T :=
  (T.kerᗮ.comap (graphFstL T).toLinearMap).subtypeL.comp
    (poincareLiftEquiv hcl hp).symm.toContinuousLinearMap
/-- `poincareLiftL` is a right inverse to `graphApplyL T`. -/
theorem graphApplyL_poincareLiftL {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) (y : PaperLib.LinearPMap.range T) :
    graphApplyL T (poincareLiftL hcl hp y) = y.1 :=
  congrArg Subtype.val ((poincareLiftEquiv hcl hp).apply_symm_apply y)
/-- The domain component of `poincareLiftL hcl hp y` is orthogonal to `T.ker`. -/
theorem graphFstL_poincareLiftL_mem_orthogonal_ker {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed)
    {c_p : ℝ} (hp : HasPoincareBound T c_p) (y : PaperLib.LinearPMap.range T) :
    graphFstL T (poincareLiftL hcl hp y) ∈ T.kerᗮ := ((poincareLiftEquiv hcl hp).symm y).2
/-- Poincaré stability bound `‖graphFstL T (poincareLiftL hcl hp y)‖ ≤ c_p * ‖y‖`. -/
theorem norm_graphFstL_poincareLiftL_le {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) (y : PaperLib.LinearPMap.range T) :
    ‖graphFstL T (poincareLiftL hcl hp y)‖ ≤ c_p * ‖y.1‖ := by
  simpa only [graphApplyL_eq_apply, graphApplyL_poincareLiftL] using hp.norm_le
    ⟨graphFstL T (poincareLiftL hcl hp y), graphFstL_mem_domain _⟩
    (graphFstL_poincareLiftL_mem_orthogonal_ker hcl hp y)
/-- Graph-`L²` norm bound `‖poincareLiftL hcl hp y‖ ≤ √(1 + c_p²) * ‖y‖`. -/
theorem norm_poincareLiftL_le {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) (y : PaperLib.LinearPMap.range T) :
    ‖poincareLiftL hcl hp y‖ ≤ Real.sqrt (1 + c_p ^ 2) * ‖y.1‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [graphL2_norm_sq, mul_pow, Real.sq_sqrt (by positivity), graphApplyL_poincareLiftL]
  have := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.pos.le (norm_nonneg _))).mpr
    (norm_graphFstL_poincareLiftL_le hcl hp y)
  nlinarith
/-- Uniqueness of the orthogonal-to-kernel lift in `graphL2 T`. -/
theorem eq_poincareLiftL_of_mem_orthogonal_ker {T : W₀ →ₗ.[ℝ] W₁} (hcl : T.IsClosed) {c_p : ℝ}
    (hp : HasPoincareBound T c_p) {y : PaperLib.LinearPMap.range T} {u : graphL2 T}
    (hu_ker : graphFstL T u ∈ T.kerᗮ) (hu_app : graphApplyL T u = y.1) :
    u = poincareLiftL hcl hp y :=
  congrArg Subtype.val ((poincareLiftEquiv hcl hp).eq_symm_apply.mpr (Subtype.ext hu_app) :
    (⟨u, hu_ker⟩ : T.kerᗮ.comap (graphFstL T).toLinearMap) = (poincareLiftEquiv hcl hp).symm y)
end PoincareLift

/-! ### 6. Hodge Decomposition and Orthogonal Projections -/
section HodgeSubmodulesUnary
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
/-- The submodule of cocycles `ker(d₁)` in `W₀`. -/
@[expose] def cocycleSubmodule (d₁ : W₀ →ₗ.[ℝ] W₁) : Submodule ℝ W₀ := d₁.ker
/-- The submodule of exact cochains `range(d₀)` in `W₁`. -/
@[expose] def exactSubmodule (d₀ : W₀ →ₗ.[ℝ] W₁) : Submodule ℝ W₁ := PaperLib.LinearPMap.range d₀
/-- The submodule of coexact cochains `range(d₁†)` in `W₀`. -/
@[expose] def coexactSubmodule [CompleteSpace W₀] (d₁ : W₀ →ₗ.[ℝ] W₁) : Submodule ℝ W₀ :=
  PaperLib.LinearPMap.range d₁.adjoint
/-- For closed `d₁`, `cocycleSubmodule d₁` is closed in `W₀`. -/
theorem isClosed_cocycleSubmodule {d₁ : W₀ →ₗ.[ℝ] W₁} (hd₁ : d₁.IsClosed) :
    _root_.IsClosed (cocycleSubmodule d₁ : Set W₀) := isClosed_ker hd₁
end HodgeSubmodulesUnary

section HodgeSubmodules
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
/-- The submodule of harmonic forms `ker(d₁) ∩ range(d₀)ᗮ` in `W₁`. -/
@[expose] def harmonicSubmodule (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) : Submodule ℝ W₁ :=
  d₁.ker ⊓ (PaperLib.LinearPMap.range d₀)ᗮ
/-- When `d₀` is densely defined, `harmonicSubmodule d₀ d₁ = ker(d₁) ∩ ker(d₀†)`. -/
theorem harmonicSubmodule_eq_inf_ker_adjoint [CompleteSpace W₀]
    {d₀ : W₀ →ₗ.[ℝ] W₁} (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₀ : Dense (d₀.domain : Set W₀)) :
    harmonicSubmodule d₀ d₁ = d₁.ker ⊓ d₀.adjoint.ker := by
  rw [harmonicSubmodule, ker_adjoint_eq_orthogonal_range hd₀]
/-- Harmonic forms of `(d₁†, d₀†)` coincide with `harmonicSubmodule d₀ d₁`. -/
theorem harmonicSubmodule_adjoint [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁) :
    harmonicSubmodule d₁.adjoint d₀.adjoint = harmonicSubmodule d₀ d₁ := by
  rw [harmonicSubmodule, harmonicSubmodule, ker_adjoint_eq_orthogonal_range hpair.dense_fst,
    ← ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd, inf_comm]
/-- For closed `d₁`, `harmonicSubmodule d₀ d₁` is closed in `W₁`. -/
theorem isClosed_harmonicSubmodule {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hd₁ : d₁.IsClosed) :
    _root_.IsClosed (harmonicSubmodule d₀ d₁ : Set W₁) :=
  (isClosed_ker hd₁).inter (Submodule.isClosed_orthogonal (PaperLib.LinearPMap.range d₀))
/-- For closed `d₁` on a Hilbert space `W₁`, `harmonicSubmodule d₀ d₁` is complete. -/
theorem completeSpace_harmonicSubmodule [CompleteSpace W₁]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hd₁ : d₁.IsClosed) :
    CompleteSpace (harmonicSubmodule d₀ d₁) := (isClosed_harmonicSubmodule hd₁).completeSpace_coe
/-- Completeness instance on `harmonicSubmodule d₀ d₁` when `[Fact d₁.IsClosed]`. -/
instance instCompleteSpaceHarmonicSubmodule [CompleteSpace W₁]
    (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) [Fact d₁.IsClosed] :
    CompleteSpace (harmonicSubmodule d₀ d₁) := completeSpace_harmonicSubmodule Fact.out
end HodgeSubmodules

section HodgeProjectionsUnary
variable {W₀ W₁ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
/-- Orthogonal projector onto `exactSubmodule d₀ = range(d₀)` when `range(d₀)` is closed. -/
@[expose] def projExactL [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁)) : W₁ →L[ℝ] W₁ :=
  have : CompleteSpace (exactSubmodule d₀) := h₀.completeSpace_coe
  (exactSubmodule d₀).starProjection
/-- Values of `projExactL d₀ h₀` belong to `exactSubmodule d₀`. -/
theorem projExactL_mem [CompleteSpace W₁] (d₀ : W₀ →ₗ.[ℝ] W₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁)) (u : W₁) :
    projExactL d₀ h₀ u ∈ exactSubmodule d₀ :=
  have : CompleteSpace (exactSubmodule d₀) := h₀.completeSpace_coe
  (exactSubmodule d₀).starProjection_apply_mem u
/-- Orthogonal projector onto `cocycleSubmodule d₁ = ker(d₁)` when `d₁` is closed. -/
@[expose] def projCocycleL [CompleteSpace W₀] (d₁ : W₀ →ₗ.[ℝ] W₁) (hd₁ : d₁.IsClosed) :
    W₀ →L[ℝ] W₀ :=
  have : CompleteSpace (cocycleSubmodule d₁) := (isClosed_cocycleSubmodule hd₁).completeSpace_coe
  (cocycleSubmodule d₁).starProjection
/-- Values of `projCocycleL d₁ hd₁` belong to `cocycleSubmodule d₁`. -/
theorem projCocycleL_mem [CompleteSpace W₀] (d₁ : W₀ →ₗ.[ℝ] W₁) (hd₁ : d₁.IsClosed) (u : W₀) :
    projCocycleL d₁ hd₁ u ∈ cocycleSubmodule d₁ :=
  have : CompleteSpace (cocycleSubmodule d₁) := (isClosed_cocycleSubmodule hd₁).completeSpace_coe
  (cocycleSubmodule d₁).starProjection_apply_mem u
/-- Orthogonal projector onto `coexactSubmodule d₁ = range(d₁†)` when `d₁` has closed range. -/
@[expose] def projCoexactL [CompleteSpace W₀] [CompleteSpace W₁] (d₁ : W₀ →ₗ.[ℝ] W₁)
    (hd₁ : d₁.IsClosed) (hd₁_dense : Dense (d₁.domain : Set W₀))
    (hd₁_range : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₁)) : W₀ →L[ℝ] W₀ :=
  have : CompleteSpace (coexactSubmodule d₁) :=
    ((exists_hasPoincareBound_of_isClosed_range hd₁ hd₁_range).choose_spec.2.isClosed_range_adjoint
      hd₁ hd₁_dense).completeSpace_coe
  (coexactSubmodule d₁).starProjection
/-- Values of `projCoexactL d₁` belong to `coexactSubmodule d₁`. -/
theorem projCoexactL_mem [CompleteSpace W₀] [CompleteSpace W₁] (d₁ : W₀ →ₗ.[ℝ] W₁)
    (hd₁ : d₁.IsClosed) (hd₁_dense : Dense (d₁.domain : Set W₀))
    (hd₁_range : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₁)) (u : W₀) :
    projCoexactL d₁ hd₁ hd₁_dense hd₁_range u ∈ coexactSubmodule d₁ :=
  have : CompleteSpace (coexactSubmodule d₁) :=
    ((exists_hasPoincareBound_of_isClosed_range hd₁ hd₁_range).choose_spec.2.isClosed_range_adjoint
      hd₁ hd₁_dense).completeSpace_coe
  (coexactSubmodule d₁).starProjection_apply_mem u
/-- Coexact projection identity `projCoexactL u = u - projCocycleL u`. -/
theorem projCoexactL_eq_sub_projCocycleL [CompleteSpace W₀] [CompleteSpace W₁]
    {d₁ : W₀ →ₗ.[ℝ] W₁} (hd₁ : d₁.IsClosed) (hd₁_dense : Dense (d₁.domain : Set W₀))
    (hd₁_range : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₁)) (u : W₀) :
    projCoexactL d₁ hd₁ hd₁_dense hd₁_range u = u - projCocycleL d₁ hd₁ u := by
  have : CompleteSpace (coexactSubmodule d₁) :=
    ((exists_hasPoincareBound_of_isClosed_range hd₁ hd₁_range).choose_spec.2.isClosed_range_adjoint
      hd₁ hd₁_dense).completeSpace_coe
  have : CompleteSpace (cocycleSubmodule d₁) := (isClosed_cocycleSubmodule hd₁).completeSpace_coe
  have hker : cocycleSubmodule d₁ = (coexactSubmodule d₁)ᗮ :=
    ker_eq_orthogonal_range_adjoint hd₁ hd₁_dense
  exact Submodule.eq_starProjection_of_mem_orthogonal
    ((coexactSubmodule d₁).orthogonal_orthogonal.le
      (hker ▸ (cocycleSubmodule d₁).sub_starProjection_mem_orthogonal u))
    (by rw [sub_sub_cancel, ← hker]; exact projCocycleL_mem d₁ hd₁ u)
/-- For `u ∈ D(d₁)`, `projCoexactL d₁ u ∈ D(d₁)` and `d₁ (projCoexactL d₁ u) = d₁ u`. -/
theorem projCoexactL_mem_domain [CompleteSpace W₀] [CompleteSpace W₁] {d₁ : W₀ →ₗ.[ℝ] W₁}
    (hd₁ : d₁.IsClosed) (hd₁_dense : Dense (d₁.domain : Set W₀))
    (hd₁_range : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₁)) {u : W₀}
    (hu : u ∈ d₁.domain) :
    ∃ hmem : projCoexactL d₁ hd₁ hd₁_dense hd₁_range u ∈ d₁.domain,
      d₁ ⟨projCoexactL d₁ hd₁ hd₁_dense hd₁_range u, hmem⟩ = d₁ ⟨u, hu⟩ := by
  have hker := projCocycleL_mem d₁ hd₁ u
  have hmem : projCoexactL d₁ hd₁ hd₁_dense hd₁_range u ∈ d₁.domain := by
    rw [projCoexactL_eq_sub_projCocycleL]; exact d₁.domain.sub_mem hu (ker_le_domain hker)
  refine ⟨hmem, ?_⟩
  let v : d₁.domain := ⟨projCocycleL d₁ hd₁ u, ker_le_domain hker⟩
  rw [show (⟨projCoexactL d₁ hd₁ hd₁_dense hd₁_range u, hmem⟩ : d₁.domain) = ⟨u, hu⟩ - v from
    Subtype.ext (projCoexactL_eq_sub_projCocycleL hd₁ hd₁_dense hd₁_range u),
    d₁.map_sub, coe_mem_ker_iff (x := v) |>.mp hker, sub_zero]
end HodgeProjectionsUnary

section HodgeProjections
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
/-- Orthogonal projector onto `harmonicSubmodule d₀ d₁` when `d₁` is closed. -/
@[expose] def projHarmonicL (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₁ : d₁.IsClosed) :
    W₁ →L[ℝ] W₁ :=
  have : CompleteSpace (harmonicSubmodule d₀ d₁) := completeSpace_harmonicSubmodule hd₁
  (harmonicSubmodule d₀ d₁).starProjection
/-- Values of `projHarmonicL d₀ d₁ hd₁` belong to `harmonicSubmodule d₀ d₁`. -/
theorem projHarmonicL_mem (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (hd₁ : d₁.IsClosed)
    (u : W₁) : projHarmonicL d₀ d₁ hd₁ u ∈ harmonicSubmodule d₀ d₁ :=
  have : CompleteSpace (harmonicSubmodule d₀ d₁) := completeSpace_harmonicSubmodule hd₁
  (harmonicSubmodule d₀ d₁).starProjection_apply_mem u
/-- Cocycle projection splits orthogonally as `projExactL u + projHarmonicL u`. -/
theorem projCocycleL_eq_projExactL_add_projHarmonicL
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁)) (u : W₁) :
    projCocycleL d₁ hpair.isClosed_snd u =
      projExactL d₀ h₀ u + projHarmonicL d₀ d₁ hpair.isClosed_snd u := by
  have : CompleteSpace (cocycleSubmodule d₁) :=
    (isClosed_cocycleSubmodule hpair.isClosed_snd).completeSpace_coe
  have : CompleteSpace (exactSubmodule d₀) := h₀.completeSpace_coe
  have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
    completeSpace_harmonicSubmodule hpair.isClosed_snd
  let p₁ := projExactL d₀ h₀ u; let p₂ := projHarmonicL d₀ d₁ hpair.isClosed_snd u
  refine Submodule.eq_starProjection_of_mem_orthogonal (d₁.ker.add_mem
    (hpair.range_le_ker (projExactL_mem d₀ h₀ u)) (projHarmonicL_mem d₀ d₁ hpair.isClosed_snd u).1)
    ((Submodule.mem_orthogonal' _ _).mpr fun z hz ↦ ?_)
  let z₁ := projExactL d₀ h₀ z; have hz₁ := projExactL_mem d₀ h₀ z
  have h1 : ⟪u - p₁, z₁⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hz₁
    ((exactSubmodule d₀).sub_starProjection_mem_orthogonal u)
  have hz₂ : z - z₁ ∈ harmonicSubmodule d₀ d₁ := ⟨d₁.ker.sub_mem hz (hpair.range_le_ker hz₁),
    (exactSubmodule d₀).sub_starProjection_mem_orthogonal z⟩
  have h2 := Submodule.inner_left_of_mem_orthogonal hz₁
    (projHarmonicL_mem d₀ d₁ hpair.isClosed_snd u).2
  have h3 : ⟪u - p₂, z - z₁⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hz₂
    ((harmonicSubmodule d₀ d₁).sub_starProjection_mem_orthogonal u)
  have h4 := Submodule.inner_right_of_mem_orthogonal (projExactL_mem d₀ h₀ u) hz₂.2
  rw [show z = z₁ + (z - z₁) by abel, inner_add_right]
  have hid : ⟪u - (p₁ + p₂), z₁⟫_ℝ + ⟪u - (p₁ + p₂), z - z₁⟫_ℝ =
      (⟪u - p₁, z₁⟫_ℝ - ⟪p₂, z₁⟫_ℝ) + (⟪u - p₂, z - z₁⟫_ℝ - ⟪p₁, z - z₁⟫_ℝ) := by
    rw [show u - (p₁ + p₂) = u - p₁ - p₂ by abel, show u - p₁ - p₂ = u - p₂ - p₁ by abel]
    simp only [inner_sub_left]; ring
  rw [hid, h1, h2, h3, h4, sub_zero, add_zero]
/-- **Orthogonal Hodge decomposition** `u = projExactL u + projHarmonicL u + projCoexactL u`. -/
theorem eq_projExactL_add_projHarmonicL_add_projCoexactL [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (h₁ : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₂)) (u : W₁) :
    u = projExactL d₀ h₀ u + projHarmonicL d₀ d₁ hpair.isClosed_snd u +
      projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd h₁ u := by
  rw [projCoexactL_eq_sub_projCocycleL, projCocycleL_eq_projExactL_add_projHarmonicL hpair h₀]; abel
/-- Exact and harmonic components are orthogonal. -/
theorem inner_projExactL_projHarmonicL {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hd₁ : d₁.IsClosed) (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁)) (u v : W₁) :
    ⟪projExactL d₀ h₀ u, projHarmonicL d₀ d₁ hd₁ v⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (projExactL_mem d₀ h₀ u) (projHarmonicL_mem d₀ d₁ hd₁ v).2
/-- Exact and coexact components are orthogonal. -/
theorem inner_projExactL_projCoexactL [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (h₁ : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₂)) (u v : W₁) :
    ⟪projExactL d₀ h₀ u, projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd h₁ v⟫_ℝ = 0 := by
  refine Submodule.inner_right_of_mem_orthogonal (hpair.range_le_ker (projExactL_mem d₀ h₀ u)) ?_
  rw [ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd]
  exact Submodule.le_orthogonal_orthogonal _
    (projCoexactL_mem d₁ hpair.isClosed_snd hpair.dense_snd h₁ v)
/-- Harmonic and coexact components are orthogonal. -/
theorem inner_projHarmonicL_projCoexactL [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hd₁ : d₁.IsClosed)
    (hd₁_dense : Dense (d₁.domain : Set W₁))
    (h₁ : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₂)) (u v : W₁) :
    ⟪projHarmonicL d₀ d₁ hd₁ u, projCoexactL d₁ hd₁ hd₁_dense h₁ v⟫_ℝ = 0 := by
  refine Submodule.inner_right_of_mem_orthogonal (projHarmonicL_mem d₀ d₁ hd₁ u).1 ?_
  rw [ker_eq_orthogonal_range_adjoint hd₁ hd₁_dense]
  exact Submodule.le_orthogonal_orthogonal _ (projCoexactL_mem d₁ hd₁ hd₁_dense h₁ v)
/-- **Pythagorean identity** for the orthogonal Hodge decomposition. -/
theorem norm_sq_eq_projExactL_add_projHarmonicL_add_projCoexactL [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁)
    (h₀ : _root_.IsClosed (PaperLib.LinearPMap.range d₀ : Set W₁))
    (h₁ : _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₂)) (u : W₁) :
    ‖u‖ ^ 2 = ‖projExactL d₀ h₀ u‖ ^ 2 + ‖projHarmonicL d₀ d₁ hpair.isClosed_snd u‖ ^ 2 +
        ‖projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd h₁ u‖ ^ 2 := by
  conv_lhs => rw [eq_projExactL_add_projHarmonicL_add_projCoexactL hpair h₀ h₁ u]
  rw [norm_add_sq_real, norm_add_sq_real,
    inner_projExactL_projHarmonicL hpair.isClosed_snd h₀ u u, inner_add_left,
    inner_projExactL_projCoexactL hpair h₀ h₁ u u,
    inner_projHarmonicL_projCoexactL hpair.isClosed_snd hpair.dense_snd h₁ u u]; ring
end HodgeProjections

/-! ### 7. Compactness Criteria for Harmonic Forms and Poincaré Bounds -/
section Compactness
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
/-- If `interFstL d₀ d₁` is compact for a cochain pair, `harmonicSubmodule d₀ d₁` is finite-dim. -/
theorem finiteDimensional_harmonicSubmodule_of_isCompactOperator [CompleteSpace W₀]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) (hcomp : IsCompactOperator (interFstL d₀ d₁)) :
    FiniteDimensional ℝ (harmonicSubmodule d₀ d₁) := by
  refine FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one ?_
  have himg : (Subtype.val : harmonicSubmodule d₀ d₁ → W₁) '' Metric.closedBall 0 1 ⊆
      (harmonicSubmodule d₀ d₁ : Set W₁) ∩
        _root_.closure ((interFstL d₀ d₁) '' Metric.closedBall 0 1) := by
    rintro _ ⟨x, hx, rfl⟩; refine ⟨x.2, subset_closure ?_⟩
    have hx0 : (x : W₁) ∈ d₀.adjoint.ker :=
      (ker_adjoint_eq_orthogonal_range hpair.dense_fst).symm ▸ x.2.2
    let u := mkInterDomainL2 d₀ d₁ (x : W₁) (ker_le_domain x.2.1) (ker_le_domain hx0)
    refine ⟨u, mem_closedBall_zero_iff.mpr ((sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_), rfl⟩
    rw [interDomainL2_norm_sq, show interApplyL d₀ d₁ u = 0 from
        (interApplyL_eq_apply u).symm.trans (coe_mem_ker_iff.mp x.2.1),
      show interAdjointApplyL d₀ d₁ u = 0 from
        (interAdjointApplyL_eq_apply u).symm.trans (coe_mem_ker_iff.mp hx0),
      show interFstL d₀ d₁ u = (x : W₁) from rfl]
    simp only [norm_zero, zero_pow two_ne_zero, add_zero]
    exact (sq_le_sq₀ (norm_nonneg (x : W₁)) zero_le_one).mpr (mem_closedBall_zero_iff.mp hx)
  have hcl : _root_.IsClosed ((Subtype.val : harmonicSubmodule d₀ d₁ → W₁) ''
      Metric.closedBall 0 1) := by
    rw [show (Subtype.val : harmonicSubmodule d₀ d₁ → W₁) '' Metric.closedBall 0 1 =
        (harmonicSubmodule d₀ d₁ : Set W₁) ∩ Metric.closedBall 0 1 from by
      ext y; exact ⟨by rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩, fun ⟨hy, h⟩ ↦ ⟨⟨y, hy⟩, h, rfl⟩⟩]
    exact (isClosed_harmonicSubmodule hpair.isClosed_snd).inter Metric.isClosed_closedBall
  exact Subtype.isCompact_iff.mpr (((hcomp.isCompact_closure_image_closedBall 1).inter_left
    (isClosed_harmonicSubmodule hpair.isClosed_snd)).of_isClosed_subset hcl himg)
/-- If `interFstL d₀ d₁` is compact for `(d₀, d₁)`, `d₁` satisfies a Poincaré bound `c₁ > 0`. -/
theorem exists_hasPoincareBound_of_isCompactOperator_interFstL [CompleteSpace W₀]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) (hcomp : IsCompactOperator (interFstL d₀ d₁)) :
    ∃ c₁ : ℝ, c₁ > 0 ∧ HasPoincareBound d₁ c₁ := by
  by_contra hno; push Not at hno
  have hstep : ∀ n : ℕ, ∃ y : d₁.domain,
      (y : W₁) ∈ d₁.kerᗮ ∧ ‖(y : W₁)‖ = 1 ∧ ‖d₁ y‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hnot := hno ((n : ℝ) + 1) hn; rw [hasPoincareBound_iff] at hnot; push Not at hnot
    obtain ⟨x, hx_orth, hx_lt⟩ := hnot hn
    have hx_pos : 0 < ‖(x : W₁)‖ := lt_of_le_of_lt (mul_nonneg hn.le (norm_nonneg _)) hx_lt
    refine ⟨‖(x : W₁)‖⁻¹ • x, d₁.kerᗮ.smul_mem _ hx_orth, by simp [norm_smul, hx_pos.ne'], ?_⟩
    rw [d₁.map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ hx_pos,
      mul_comm ‖(x : W₁)‖ _, ← div_eq_inv_mul]; exact (lt_div_iff₀' hn).mpr hx_lt
  choose y hy_orth hy_norm hy_d1 using hstep
  have hy0 : ∀ n, (y n : W₁) ∈ d₀.adjoint.ker := fun n ↦
    (ker_adjoint_eq_orthogonal_range hpair.dense_fst).symm ▸
      Submodule.orthogonal_le hpair.range_le_ker (hy_orth n)
  let u : ℕ → interDomainL2 d₀ d₁ := fun n ↦
    mkInterDomainL2 d₀ d₁ (y n : W₁) (y n).2 (ker_le_domain (hy0 n))
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨Real.sqrt 2, ?_⟩
    rintro _ ⟨n, rfl⟩; rw [mem_closedBall_zero_iff]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [interDomainL2_norm_sq, Real.sq_sqrt (by norm_num),
      show interAdjointApplyL d₀ d₁ (u n) = 0 from
        (interAdjointApplyL_eq_apply (u n)).symm.trans (coe_mem_ker_iff.mp (hy0 n)),
      norm_zero, zero_pow two_ne_zero, add_zero,
      show interFstL d₀ d₁ (u n) = (y n : W₁) from rfl, hy_norm n, one_pow]
    have : ‖interApplyL d₀ d₁ (u n)‖ ≤ 1 :=
      (hy_d1 n).le.trans (inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from n.cast_nonneg]))
    nlinarith [norm_nonneg (interApplyL d₀ d₁ (u n))]
  obtain ⟨z, _, φ, hφ, hz⟩ := (hcomp.isCompact_closure_image_of_bounded hu_bdd).isSeqCompact
    fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  have hnz : ‖z‖ = 1 := (tendsto_const_nhds_iff.mp <| (show (fun n ↦ ‖(y (φ n) : W₁)‖) =
    fun _ ↦ (1 : ℝ) from funext fun n ↦ hy_norm (φ n)) ▸ hz.norm).symm
  have hd1 : Filter.Tendsto (fun n ↦ d₁ (y (φ n))) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hy_d1 (φ n)).le) (tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right
        _ 1 (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)))
  obtain ⟨w, hw1, hw2⟩ := (d₁.mem_graph_iff).mp (hpair.isClosed_snd.mem_of_tendsto
    (by rw [nhds_prod_eq]; exact (hz : Filter.Tendsto _ _ (nhds z)).prodMk hd1)
    (Filter.Eventually.of_forall fun n ↦ d₁.mem_graph (y (φ n))))
  have hz0 : z = 0 := (Submodule.mem_bot ℝ).mp <| d₁.ker.orthogonal_disjoint.eq_bot ▸
    Submodule.mem_inf.mpr ⟨mem_ker_iff.mpr ⟨w, hw1.symm, hw2⟩,
      (Submodule.isClosed_orthogonal d₁.ker).mem_of_tendsto hz
        (Filter.Eventually.of_forall fun n ↦ hy_orth (φ n))⟩
  rw [hz0, norm_zero] at hnz; exact zero_ne_one hnz
/-- If `interFstL d₀ d₁` is compact with complete `W₁`, then `d₁` has closed range. -/
theorem isClosed_range_of_isCompactOperator_interFstL [CompleteSpace W₀] [CompleteSpace W₁]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) (hcomp : IsCompactOperator (interFstL d₀ d₁)) :
    _root_.IsClosed (PaperLib.LinearPMap.range d₁ : Set W₂) :=
  let ⟨_, _, hp₁⟩ := exists_hasPoincareBound_of_isCompactOperator_interFstL hpair hcomp
  hp₁.isClosed_range hpair.isClosed_snd
end Compactness


/-! ### 8. Mixed Hodge–Laplacian Variational Formulation and Well-Posedness -/

section MixedFormulation
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]

/-- The mixed Hilbert space `D(d₀) × D(d₁) × ℌ` for the mixed Hodge–Laplacian of `(d₀, d₁)`. -/
abbrev HodgeMixedSpace (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) : Type _ :=
  WithLp 2 ((graphL2 d₀) × WithLp 2 ((graphL2 d₁) × harmonicSubmodule d₀ d₁))
/-- `NormedAddCommGroup` instance on `HodgeMixedSpace`. -/
instance instNormedAddCommGroupHodgeMixedSpace (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    NormedAddCommGroup (HodgeMixedSpace d₀ d₁) := WithLp.instProdNormedAddCommGroup 2 _ _
/-- `InnerProductSpace ℝ` instance on `HodgeMixedSpace`. -/
instance instInnerProductSpaceHodgeMixedSpace (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    InnerProductSpace ℝ (HodgeMixedSpace d₀ d₁) := WithLp.instProdInnerProductSpace
/-- Completeness of `HodgeMixedSpace d₀ d₁` for a cochain pair on Hilbert spaces. -/
theorem completeSpace_hodgeMixedSpace [CompleteSpace W₀] [CompleteSpace W₁] [CompleteSpace W₂]
    {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂} (hpair : IsCochainPair d₀ d₁) :
    CompleteSpace (HodgeMixedSpace d₀ d₁) :=
  have : CompleteSpace (graphL2 d₀) := completeSpace_graphL2 hpair.isClosed_fst
  have : CompleteSpace (graphL2 d₁) := completeSpace_graphL2 hpair.isClosed_snd
  have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
    completeSpace_harmonicSubmodule hpair.isClosed_snd
  WithLp.instProdCompleteSpace 2 _ _
/-- Continuous bilinear form for the mixed Hodge–Laplacian on `HodgeMixedSpace d₀ d₁`. -/
@[expose] def hodgeLaplacianBilin (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    HodgeMixedSpace d₀ d₁ →L[ℝ] HodgeMixedSpace d₀ d₁ →L[ℝ] ℝ :=
  let fst0 : HodgeMixedSpace d₀ d₁ →L[ℝ] graphL2 d₀ := WithLp.fstL 2 ℝ _ _
  let snd0 := WithLp.sndL 2 ℝ (graphL2 d₀) (WithLp 2 ((graphL2 d₁) × harmonicSubmodule d₀ d₁))
  let fst1 := (WithLp.fstL 2 ℝ (graphL2 d₁) (harmonicSubmodule d₀ d₁)).comp snd0
  let harm1 := (WithLp.sndL 2 ℝ (graphL2 d₁) (harmonicSubmodule d₀ d₁)).comp snd0
  let σMap := (graphFstL d₀).comp fst0; let dσMap := (graphApplyL d₀).comp fst0
  let uMap := (graphFstL d₁).comp fst1; let duMap := (graphApplyL d₁).comp fst1
  let pMap := (harmonicSubmodule d₀ d₁).subtypeL.comp harm1
  (innerSL ℝ).bilinearComp σMap σMap - (innerSL ℝ).bilinearComp uMap dσMap +
    (innerSL ℝ).bilinearComp dσMap uMap + (innerSL ℝ).bilinearComp duMap duMap +
    (innerSL ℝ).bilinearComp pMap uMap + (innerSL ℝ).bilinearComp uMap pMap
/-- Pointwise evaluation formula for `hodgeLaplacianBilin`. -/
@[simp] theorem hodgeLaplacianBilin_apply (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂)
    (x y : HodgeMixedSpace d₀ d₁) : hodgeLaplacianBilin d₀ d₁ x y =
      ⟪graphFstL d₀ x.fst, graphFstL d₀ y.fst⟫_ℝ -
        ⟪graphFstL d₁ x.snd.fst, graphApplyL d₀ y.fst⟫_ℝ +
        ⟪graphApplyL d₀ x.fst, graphFstL d₁ y.snd.fst⟫_ℝ +
        ⟪graphApplyL d₁ x.snd.fst, graphApplyL d₁ y.snd.fst⟫_ℝ +
        ⟪(x.snd.snd : W₁), graphFstL d₁ y.snd.fst⟫_ℝ +
        ⟪graphFstL d₁ x.snd.fst, (y.snd.snd : W₁)⟫_ℝ := rfl
private lemma norm_sq_hodgeMixedSpace {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (x : HodgeMixedSpace d₀ d₁) : ‖x‖ ^ 2 = ‖graphFstL d₀ x.fst‖ ^ 2 + ‖graphApplyL d₀ x.fst‖ ^ 2 +
      ‖graphFstL d₁ x.snd.fst‖ ^ 2 + ‖graphApplyL d₁ x.snd.fst‖ ^ 2 + ‖(x.snd.snd : W₁)‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2 (x : WithLp 2 ((graphL2 d₀) × _)), WithLp.prod_norm_sq_eq_of_L2,
    graphL2_norm_sq, graphL2_norm_sq]
  change _ = _ + _ + _ + _ + ‖x.snd.snd‖ ^ 2; ring
private lemma abs_inner_le_half_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) : |⟪a, b⟫_ℝ| ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have := abs_real_inner_le_norm a b; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
private lemma abs_hodgeLaplacianBilin_le_norm_sq {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (x y : HodgeMixedSpace d₀ d₁) : |hodgeLaplacianBilin d₀ d₁ x y| ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [hodgeLaplacianBilin_apply, norm_sq_hodgeMixedSpace x, norm_sq_hodgeMixedSpace y]
  have htri : ∀ a b c d e f : ℝ, |a - b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| :=
    fun a b c d e f ↦ by
      have h0 : |a - b| ≤ |a| + |b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
      linarith [abs_add_le (a - b) c, abs_add_le (a - b + c) d, abs_add_le (a - b + c + d) e,
        abs_add_le (a - b + c + d + e) f]
  linarith [abs_inner_le_half_sq (graphFstL d₀ x.fst) (graphFstL d₀ y.fst),
    abs_inner_le_half_sq (graphFstL d₁ x.snd.fst) (graphApplyL d₀ y.fst),
    abs_inner_le_half_sq (graphApplyL d₀ x.fst) (graphFstL d₁ y.snd.fst),
    abs_inner_le_half_sq (graphApplyL d₁ x.snd.fst) (graphApplyL d₁ y.snd.fst),
    abs_inner_le_half_sq (x.snd.snd : W₁) (graphFstL d₁ y.snd.fst),
    abs_inner_le_half_sq (graphFstL d₁ x.snd.fst) (y.snd.snd : W₁),
    htri ⟪graphFstL d₀ x.fst, graphFstL d₀ y.fst⟫_ℝ ⟪graphFstL d₁ x.snd.fst, graphApplyL d₀ y.fst⟫_ℝ
      ⟪graphApplyL d₀ x.fst, graphFstL d₁ y.snd.fst⟫_ℝ
      ⟪graphApplyL d₁ x.snd.fst, graphApplyL d₁ y.snd.fst⟫_ℝ
      ⟪(x.snd.snd : W₁), graphFstL d₁ y.snd.fst⟫_ℝ ⟪graphFstL d₁ x.snd.fst, (y.snd.snd : W₁)⟫_ℝ,
    sq_nonneg ‖graphFstL d₀ x.fst‖, sq_nonneg ‖graphApplyL d₀ x.fst‖,
    sq_nonneg ‖graphApplyL d₁ x.snd.fst‖, sq_nonneg ‖(x.snd.snd : W₁)‖,
    sq_nonneg ‖graphFstL d₀ y.fst‖, sq_nonneg ‖graphApplyL d₀ y.fst‖,
    sq_nonneg ‖graphApplyL d₁ y.snd.fst‖, sq_nonneg ‖(y.snd.snd : W₁)‖]
/-- Bilinear continuity bound `|hodgeLaplacianBilin d₀ d₁ x y| ≤ 2 * ‖x‖ * ‖y‖`. -/
theorem abs_hodgeLaplacianBilin_le {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (x y : HodgeMixedSpace d₀ d₁) : |hodgeLaplacianBilin d₀ d₁ x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  by_cases hx : ‖x‖ = 0; · simp [norm_eq_zero.mp hx]
  by_cases hy : ‖y‖ = 0; · rw [norm_eq_zero.mp hy, map_zero, abs_zero]; positivity
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
  have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  have hunit := abs_hodgeLaplacianBilin_le_norm_sq (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
  rw [show ‖‖x‖⁻¹ • x‖ = 1 by simp [norm_smul, hxpos.ne'],
    show ‖‖y‖⁻¹ • y‖ = 1 by simp [norm_smul, hypos.ne'], one_pow,
    show hodgeLaplacianBilin d₀ d₁ (‖x‖⁻¹ • x) (‖y‖⁻¹ • y) =
      (‖x‖ * ‖y‖)⁻¹ * hodgeLaplacianBilin d₀ d₁ x y by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]; ring,
    abs_mul, abs_of_pos (inv_pos.mpr (mul_pos hxpos hypos)),
    inv_mul_le_iff₀ (mul_pos hxpos hypos)] at hunit
  linarith
/-- Operator-norm bound `‖hodgeLaplacianBilin d₀ d₁‖ ≤ 2`. -/
theorem norm_hodgeLaplacianBilin_le (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) :
    ‖hodgeLaplacianBilin d₀ d₁‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_two (norm_nonneg x)) fun y ↦ by
      simpa only [Real.norm_eq_abs, mul_assoc] using abs_hodgeLaplacianBilin_le x y
/-- Mixed Hodge–Laplacian right-hand side functional `(τ, v, q) ↦ ⟪f, v⟫`. -/
@[expose] def hodgeMixedRhs (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (f : W₁) :
    StrongDual ℝ (HodgeMixedSpace d₀ d₁) := (innerSL ℝ f).comp ((graphFstL d₁).comp
  ((WithLp.fstL 2 ℝ (graphL2 d₁) (harmonicSubmodule d₀ d₁)).comp (WithLp.sndL 2 ℝ (graphL2 d₀) _)))
/-- Evaluation of `hodgeMixedRhs`. -/
@[simp] theorem hodgeMixedRhs_apply (d₀ : W₀ →ₗ.[ℝ] W₁) (d₁ : W₁ →ₗ.[ℝ] W₂) (f : W₁)
    (y : HodgeMixedSpace d₀ d₁) : hodgeMixedRhs d₀ d₁ f y = ⟪f, graphFstL d₁ y.snd.fst⟫_ℝ := rfl
end MixedFormulation

section InfSupConst
/-- Quantitative inf–sup constant `(2 * √7 * (1 + max c₀ c₁ ^ 2))⁻¹`. -/
@[expose] def hodgeInfSupConst (c₀ c₁ : ℝ) : ℝ := (2 * Real.sqrt 7 * (1 + max c₀ c₁ ^ 2))⁻¹
/-- Definitional unfolding of `hodgeInfSupConst`. -/
theorem hodgeInfSupConst_def (c₀ c₁ : ℝ) :
    hodgeInfSupConst c₀ c₁ = (2 * Real.sqrt 7 * (1 + max c₀ c₁ ^ 2))⁻¹ := rfl
/-- Positivity of `hodgeInfSupConst c₀ c₁` for all `c₀, c₁ : ℝ`. -/
theorem hodgeInfSupConst_pos (c₀ c₁ : ℝ) : 0 < hodgeInfSupConst c₀ c₁ := by
  rw [hodgeInfSupConst_def]; positivity
/-- Specialization of `hodgeInfSupConst` to equal Poincaré constants. -/
theorem hodgeInfSupConst_self (c : ℝ) :
    hodgeInfSupConst c c = (2 * Real.sqrt 7 * (1 + c ^ 2))⁻¹ := by
  rw [hodgeInfSupConst_def, max_self]
end InfSupConst

section MixedWellPosedness
variable {W₀ W₁ W₂ : Type*} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [CompleteSpace W₀]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]

private lemma norm_add_sq_le_two {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := (sq_le_sq₀ (norm_nonneg (a + b)) (add_nonneg (norm_nonneg a) (norm_nonneg b))).mpr
    (norm_add_le a b); nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
private lemma hodge_test_ineq {a b c d e f g t δ' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g) (hdu : δ' ≤ 1)
    (ht : t ≤ (1 / 2) * a + (1 / 2) * δ' * c) (heq : δ' * e ≤ f) :
    (1 / 2) * δ' * (a + b + (c + d + e) + f + g) ≤ a - t + δ' * c + b + f + g + d := by nlinarith
private lemma poincare_sq_le {c₀ c₁ c r a : ℝ} (hc : c ≤ max c₀ c₁) (hc0 : 0 ≤ c) (hr0 : 0 ≤ r)
    (ha : 0 ≤ a) (h : r ≤ c * a) : r ^ 2 ≤ (1 + max c₀ c₁ ^ 2) * a ^ 2 := by
  have hsq : r ^ 2 ≤ c ^ 2 * a ^ 2 :=
    ((sq_le_sq₀ hr0 (mul_nonneg hc0 ha)).mpr h).trans_eq (mul_pow c a 2)
  have hmc : c ^ 2 ≤ max c₀ c₁ ^ 2 := (sq_le_sq₀ hc0 (hc0.trans hc)).mpr hc
  exact hsq.trans (by nlinarith [sq_nonneg a])
/-- Bounded test vector `y` (`‖y‖ ≤ √7 ‖x‖`) coercing `hodgeLaplacianBilin` on `x`. -/
theorem exists_test_hodgeLaplacianBilin {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (x : HodgeMixedSpace d₀ d₁) :
    ∃ y : HodgeMixedSpace d₀ d₁, ‖y‖ ≤ Real.sqrt 7 * ‖x‖ ∧
      (2 * (1 + max c₀ c₁ ^ 2))⁻¹ * ‖x‖ ^ 2 ≤ hodgeLaplacianBilin d₀ d₁ x y := by
  have h₀ := hp₀.isClosed_range hpair.isClosed_fst; have h₁ := hp₁.isClosed_range hpair.isClosed_snd
  let σ := x.fst; let u := x.snd.fst; let p := x.snd.snd
  let σ₀ := graphFstL d₀ σ; let d₀σ := graphApplyL d₀ σ
  let u₀ := graphFstL d₁ u; let d₁u := graphApplyL d₁ u
  let u_ex := projExactL d₀ h₀ u₀; let u_hm := projHarmonicL d₀ d₁ hpair.isClosed_snd u₀
  let u_ce := projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd h₁ u₀
  have hu_ex := projExactL_mem d₀ h₀ u₀
  let M : ℝ := 1 + max c₀ c₁ ^ 2; let δ : ℝ := M⁻¹
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (sq_nonneg _)
  have hδ0 : 0 < δ := inv_pos.mpr (lt_of_lt_of_le zero_lt_one hM1)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hM1
  let η := poincareLiftL hpair.isClosed_fst hp₀ ⟨u_ex, hu_ex⟩
  have hd₀σ_mem : d₀σ ∈ PaperLib.LinearPMap.range d₀ := PaperLib.LinearPMap.mem_range.mpr
    ⟨⟨σ₀, graphFstL_mem_domain σ⟩, graphApplyL_eq_apply σ⟩
  have hw_ker : d₀σ + (p : W₁) ∈ d₁.ker := d₁.ker.add_mem (hpair.range_le_ker hd₀σ_mem) p.2.1
  let w := mkGraphL2 d₁ ⟨d₀σ + (p : W₁), LinearPMap.ker_le_domain hw_ker⟩
  let q : harmonicSubmodule d₀ d₁ := -p + ⟨u_hm, projHarmonicL_mem _ _ _ _⟩
  let y : HodgeMixedSpace d₀ d₁ := WithLp.toLp 2 (σ - δ • η, WithLp.toLp 2 (u + w, q))
  have hη_sq : ‖η‖ ^ 2 ≤ M * ‖u_ex‖ ^ 2 := by
    have hsq := (sq_le_sq₀ (norm_nonneg η) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u_ex))).mpr
      (norm_poincareLiftL_le hpair.isClosed_fst hp₀ ⟨u_ex, hu_ex⟩)
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hc0 : c₀ ^ 2 ≤ max c₀ c₁ ^ 2 :=
      (sq_le_sq₀ hp₀.pos.le (hp₀.pos.le.trans (le_max_left _ _))).mpr (le_max_left _ _)
    exact hsq.trans (by nlinarith [sq_nonneg ‖u_ex‖])
  have hη₀_sq : ‖graphFstL d₀ η‖ ^ 2 ≤ M * ‖u_ex‖ ^ 2 := poincare_sq_le (le_max_left _ _)
    hp₀.pos.le (norm_nonneg _) (norm_nonneg _)
    (norm_graphFstL_poincareLiftL_le hpair.isClosed_fst hp₀ _)
  have hw_app : graphApplyL d₁ w = 0 :=
    (graphApplyL_mkGraphL2 d₁ _).trans (LinearPMap.coe_mem_ker_iff.mp hw_ker)
  have hw_orth : ⟪d₀σ, (p : W₁)⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hd₀σ_mem p.2.2
  have hw_sq : ‖w‖ ^ 2 = ‖d₀σ‖ ^ 2 + ‖(p : W₁)‖ ^ 2 := by
    rw [graphL2_norm_sq, hw_app, norm_zero, zero_pow two_ne_zero, add_zero]
    change ‖d₀σ + (p : W₁)‖ ^ 2 = _; rw [norm_add_sq_real, hw_orth]; ring
  have hu₀_sq := norm_sq_eq_projExactL_add_projHarmonicL_add_projCoexactL hpair h₀ h₁ u₀
  refine ⟨y, (sq_le_sq₀ (norm_nonneg y) (mul_nonneg (Real.sqrt_nonneg 7) (norm_nonneg x))).mp
    (by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hδη : ‖-(δ • η)‖ ^ 2 ≤ ‖u_ex‖ ^ 2 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le, mul_pow]
      exact ((mul_le_mul_of_nonneg_left hη_sq (sq_nonneg δ)).trans_eq
        (by simp only [δ]; field_simp)).trans (mul_le_of_le_one_left (sq_nonneg _) hδ1)
    have hτ_sq : ‖σ - δ • η‖ ^ 2 ≤ 2 * ‖σ‖ ^ 2 + 2 * ‖u_ex‖ ^ 2 :=
      sub_eq_add_neg σ (δ • η) ▸ (norm_add_sq_le_two σ (-(δ • η))).trans (by linarith)
    have hv_sq := (norm_add_sq_le_two u w).trans_eq (by rw [hw_sq])
    have hq_sq : ‖(q : W₁)‖ ^ 2 ≤ 2 * ‖(p : W₁)‖ ^ 2 + 2 * ‖u_hm‖ ^ 2 := by
      change ‖-(p : W₁) + u_hm‖ ^ 2 ≤ _; simpa [norm_neg] using norm_add_sq_le_two (-(p : W₁)) u_hm
    have hy1 := WithLp.prod_norm_sq_eq_of_L2 y
    have hy2 := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u + w, q))
    change ‖y‖ ^ 2 = ‖σ - δ • η‖ ^ 2 + ‖WithLp.toLp 2 (u + w, q)‖ ^ 2 at hy1
    change ‖WithLp.toLp 2 (u + w, q)‖ ^ 2 = ‖u + w‖ ^ 2 + ‖(q : W₁)‖ ^ 2 at hy2
    have hx_sq : ‖x‖ ^ 2 = ‖σ‖ ^ 2 + ‖u‖ ^ 2 + ‖(p : W₁)‖ ^ 2 := by
      rw [norm_sq_hodgeMixedSpace x, graphL2_norm_sq, graphL2_norm_sq]; ring
    linarith [graphL2_norm_sq σ ▸ le_add_of_nonneg_left (sq_nonneg ‖σ₀‖),
      graphL2_norm_sq u ▸ le_add_of_nonneg_right (sq_nonneg ‖d₁u‖),
      sq_nonneg ‖σ‖, sq_nonneg ‖u‖, sq_nonneg ‖(p : W₁)‖, sq_nonneg ‖u_ce‖]), ?_⟩
  rw [hodgeLaplacianBilin_apply]
  have h12 := real_inner_comm u_ex u_hm ▸
    inner_projExactL_projHarmonicL (d₀ := d₀) hpair.isClosed_snd h₀ u₀ u₀
  have h13 := real_inner_comm u_ex u_ce ▸ inner_projExactL_projCoexactL hpair h₀ h₁ u₀ u₀
  have h23 := real_inner_comm u_hm u_ce ▸ inner_projHarmonicL_projCoexactL
    (d₀ := d₀) hpair.isClosed_snd hpair.dense_snd h₁ u₀ u₀
  have hu₀_ex : ⟪u₀, u_ex⟫_ℝ = ‖u_ex‖ ^ 2 := by
    conv_lhs => rw [eq_projExactL_add_projHarmonicL_add_projCoexactL hpair h₀ h₁ u₀]
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq, h12, h13]; ring
  have hu₀_hm : ⟪u₀, u_hm⟫_ℝ = ‖u_hm‖ ^ 2 := by
    conv_lhs => rw [eq_projExactL_add_projHarmonicL_add_projCoexactL hpair h₀ h₁ u₀]
    rw [inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      inner_projExactL_projHarmonicL hpair.isClosed_snd h₀, h23]; ring
  have hw_orth' : ⟪(p : W₁), d₀σ⟫_ℝ = 0 := real_inner_comm d₀σ (p : W₁) ▸ hw_orth
  have hcalc : ⟪σ₀, graphFstL d₀ y.fst⟫_ℝ - ⟪u₀, graphApplyL d₀ y.fst⟫_ℝ +
      ⟪d₀σ, graphFstL d₁ y.snd.fst⟫_ℝ + ⟪d₁u, graphApplyL d₁ y.snd.fst⟫_ℝ +
      ⟪(p : W₁), graphFstL d₁ y.snd.fst⟫_ℝ + ⟪u₀, (y.snd.snd : W₁)⟫_ℝ = ‖σ₀‖ ^ 2 -
      δ * ⟪σ₀, graphFstL d₀ η⟫_ℝ + δ * ‖u_ex‖ ^ 2 + ‖d₀σ‖ ^ 2 + ‖d₁u‖ ^ 2 +
      ‖(p : W₁)‖ ^ 2 + ‖u_hm‖ ^ 2 := by
    rw [show graphFstL d₀ y.fst = σ₀ - δ • graphFstL d₀ η from by
        change graphFstL d₀ (σ - δ • η) = _; rw [map_sub, map_smul],
      show graphApplyL d₀ y.fst = d₀σ - δ • u_ex from by
        change graphApplyL d₀ (σ - δ • η) = _
        rw [map_sub, map_smul, graphApplyL_poincareLiftL],
      show graphFstL d₁ y.snd.fst = u₀ + (d₀σ + (p : W₁)) from by
        change graphFstL d₁ (u + w) = _; rw [map_add, graphFstL_mkGraphL2],
      show graphApplyL d₁ y.snd.fst = d₁u from by
        change graphApplyL d₁ (u + w) = _; rw [map_add, hw_app, add_zero],
      show (y.snd.snd : W₁) = -(p : W₁) + u_hm from rfl]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, inner_neg_right,
      real_inner_self_eq_norm_sq, hu₀_ex, hu₀_hm, hw_orth, hw_orth',
      real_inner_comm d₀σ u₀, real_inner_comm (p : W₁) u₀]; ring
  have hcross : δ * ⟪σ₀, graphFstL d₀ η⟫_ℝ ≤ (1 / 2) * ‖σ₀‖ ^ 2 + (1 / 2) * δ * ‖u_ex‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (real_inner_le_norm σ₀ (graphFstL d₀ η)) hδ0.le
    have : δ ^ 2 * ‖graphFstL d₀ η‖ ^ 2 ≤ δ * ‖u_ex‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hη₀_sq (sq_nonneg δ)).trans_eq (by simp only [δ]; field_simp)
    nlinarith [sq_nonneg (‖σ₀‖ - δ * ‖graphFstL d₀ η‖)]
  have hce_bound : δ * ‖u_ce‖ ^ 2 ≤ ‖d₁u‖ ^ 2 := by
    have hce_orth : u_ce ∈ d₁.kerᗮ :=
      (LinearPMap.ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd).symm ▸
        Submodule.le_orthogonal_orthogonal _ (projCoexactL_mem _ _ _ _ _)
    obtain ⟨hce_dom, hce_eq⟩ := projCoexactL_mem_domain
      hpair.isClosed_snd hpair.dense_snd h₁ (graphFstL_mem_domain u)
    have hce_M := poincare_sq_le (le_max_right c₀ c₁) hp₁.pos.le (norm_nonneg _) (norm_nonneg d₁u)
      ((hp₁.norm_le ⟨u_ce, hce_dom⟩ hce_orth).trans_eq
        (by rw [hce_eq, graphApplyL_eq_apply]))
    exact (mul_le_mul_of_nonneg_left hce_M hδ0.le).trans_eq (by simp only [δ, M]; field_simp)
  change _ ≤ ⟪σ₀, graphFstL d₀ y.fst⟫_ℝ - ⟪u₀, graphApplyL d₀ y.fst⟫_ℝ +
    ⟪d₀σ, graphFstL d₁ y.snd.fst⟫_ℝ + ⟪d₁u, graphApplyL d₁ y.snd.fst⟫_ℝ +
    ⟪(p : W₁), graphFstL d₁ y.snd.fst⟫_ℝ + ⟪u₀, (y.snd.snd : W₁)⟫_ℝ
  rw [hcalc, show (2 * (1 + max c₀ c₁ ^ 2))⁻¹ = (1 / 2) * δ from by
      change (2 * M)⁻¹ = (1 / 2) * M⁻¹; rw [mul_inv, one_div], norm_sq_hodgeMixedSpace x, hu₀_sq]
  exact hodge_test_ineq (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    hδ1 hcross hce_bound
/-- Trial inf–sup stability of `hodgeLaplacianBilin` with `hodgeInfSupConst`. -/
theorem hodgeLaplacianBilin_satisfiesInfSupWith {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) :
    (hodgeLaplacianBilin d₀ d₁).SatisfiesInfSupWith (hodgeInfSupConst c₀ c₁) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hodgeInfSupConst_pos c₀ c₁, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0; · simp [hx]
  obtain ⟨y, hy_norm, hy_bil⟩ := exists_test_hodgeLaplacianBilin hpair hp₀ hp₁ x
  refine le_of_mul_le_mul_right ?_ (mul_pos (Real.sqrt_pos.mpr (show (0 : ℝ) < 7 by norm_num))
    (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)))
  rw [show hodgeInfSupConst c₀ c₁ * ‖x‖ * (Real.sqrt 7 * ‖x‖) =
      (2 * (1 + max c₀ c₁ ^ 2))⁻¹ * ‖x‖ ^ 2 by rw [hodgeInfSupConst_def]; field_simp]
  calc (2 * (1 + max c₀ c₁ ^ 2))⁻¹ * ‖x‖ ^ 2 ≤ hodgeLaplacianBilin d₀ d₁ x y := hy_bil
    _ ≤ ‖hodgeLaplacianBilin d₀ d₁ x y‖ := (Real.norm_eq_abs _).symm ▸ le_abs_self _
    _ ≤ ‖hodgeLaplacianBilin d₀ d₁ x‖ * ‖y‖ := (hodgeLaplacianBilin d₀ d₁ x).le_opNorm y
    _ ≤ ‖hodgeLaplacianBilin d₀ d₁ x‖ * (Real.sqrt 7 * ‖x‖) :=
        mul_le_mul_of_nonneg_left hy_norm (norm_nonneg _)
/-- Adjoint trial inf–sup stability for `(hodgeLaplacianBilin d₀ d₁).flip`. -/
theorem hodgeLaplacianBilin_flip_satisfiesInfSupWith {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) :
    (hodgeLaplacianBilin d₀ d₁).flip.SatisfiesInfSupWith (hodgeInfSupConst c₀ c₁) := by
  have : CompleteSpace (HodgeMixedSpace d₀ d₁) := completeSpace_hodgeMixedSpace hpair
  let J : HodgeMixedSpace d₀ d₁ ≃ₗᵢ[ℝ] HodgeMixedSpace d₀ d₁ :=
    { toFun := fun x ↦ WithLp.toLp 2 (-x.fst, x.snd)
      invFun := fun x ↦ WithLp.toLp 2 (-x.fst, x.snd)
      left_inv := fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (neg_neg x.fst) rfl)
      right_inv := fun x ↦ WithLp.ofLp_injective 2 (Prod.ext (neg_neg x.fst) rfl)
      map_add' := fun x y ↦ WithLp.ofLp_injective 2 (Prod.ext (neg_add x.fst y.fst) rfl)
      map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (Prod.ext (smul_neg c x.fst).symm rfl)
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_hodgeMixedSpace, norm_sq_hodgeMixedSpace]
        change ‖graphFstL d₀ (-x.fst)‖ ^ 2 + ‖graphApplyL d₀ (-x.fst)‖ ^ 2 +
          ‖graphFstL d₁ x.snd.fst‖ ^ 2 + ‖graphApplyL d₁ x.snd.fst‖ ^ 2 +
          ‖(x.snd.snd : W₁)‖ ^ 2 = _
        rw [map_neg, map_neg, norm_neg, norm_neg] }
  have hflip : ∀ x y : HodgeMixedSpace d₀ d₁,
      (hodgeLaplacianBilin d₀ d₁).flip x y = hodgeLaplacianBilin d₀ d₁ (J x) (J y) := fun x y ↦ by
    simp only [ContinuousLinearMap.flip_apply, hodgeLaplacianBilin_apply]
    change _ = ⟪graphFstL d₀ (-x.fst), graphFstL d₀ (-y.fst)⟫_ℝ -
        ⟪graphFstL d₁ x.snd.fst, graphApplyL d₀ (-y.fst)⟫_ℝ +
        ⟪graphApplyL d₀ (-x.fst), graphFstL d₁ y.snd.fst⟫_ℝ +
        ⟪graphApplyL d₁ x.snd.fst, graphApplyL d₁ y.snd.fst⟫_ℝ +
        ⟪(x.snd.snd : W₁), graphFstL d₁ y.snd.fst⟫_ℝ +
        ⟪graphFstL d₁ x.snd.fst, (y.snd.snd : W₁)⟫_ℝ
    simp only [map_neg, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm (graphFstL d₀ x.fst), real_inner_comm (graphApplyL d₁ x.snd.fst),
      real_inner_comm (graphApplyL d₀ x.fst) (graphFstL d₁ y.snd.fst),
      real_inner_comm (graphFstL d₁ x.snd.fst) (graphApplyL d₀ y.fst),
      real_inner_comm (graphFstL d₁ x.snd.fst) (y.snd.snd : W₁),
      real_inner_comm (x.snd.snd : W₁) (graphFstL d₁ y.snd.fst)]; ring
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨hodgeInfSupConst_pos c₀ c₁, fun x ↦ ?_⟩
  have hinf := (hodgeLaplacianBilin_satisfiesInfSupWith hpair hp₀ hp₁).mul_norm_le (J x)
  rw [J.norm_map] at hinf
  refine hinf.trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_)
  rw [show hodgeLaplacianBilin d₀ d₁ (J x) y = (hodgeLaplacianBilin d₀ d₁).flip x (J.symm y) by
    rw [hflip x (J.symm y), J.apply_symm_apply]]
  simpa only [J.symm.norm_map] using ((hodgeLaplacianBilin d₀ d₁).flip x).le_opNorm (J.symm y)
/-- Adjoint nondegeneracy of `hodgeLaplacianBilin d₀ d₁`. -/
theorem hodgeLaplacianBilin_isAdjointNondegenerate {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) : (hodgeLaplacianBilin d₀ d₁).IsAdjointNondegenerate :=
  ContinuousLinearMap.isAdjointNondegenerate_iff_ker_flip_eq_bot.mpr
    (hodgeLaplacianBilin_flip_satisfiesInfSupWith hpair hp₀ hp₁).ker_eq_bot
/-- Nečas–Babuška isomorphism `HodgeMixedSpace d₀ d₁ ≃L[ℝ] StrongDual ℝ (HodgeMixedSpace d₀ d₁)`. -/
@[expose] def hodgeLaplacianEquiv {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) :
    HodgeMixedSpace d₀ d₁ ≃L[ℝ] StrongDual ℝ (HodgeMixedSpace d₀ d₁) :=
  have : CompleteSpace (HodgeMixedSpace d₀ d₁) := completeSpace_hodgeMixedSpace hpair
  (hodgeLaplacianBilin d₀ d₁).necasBabuskaEquiv
    (hodgeLaplacianBilin_satisfiesInfSupWith hpair hp₀ hp₁)
    (hodgeLaplacianBilin_isAdjointNondegenerate hpair hp₀ hp₁)
/-- Unique mixed Hodge–Laplacian solution `hodgeLaplacianSol hpair hp₀ hp₁ f`. -/
@[expose] def hodgeLaplacianSol {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    HodgeMixedSpace d₀ d₁ := (hodgeLaplacianEquiv hpair hp₀ hp₁).symm (hodgeMixedRhs d₀ d₁ f)
/-- Variational identity satisfied by `hodgeLaplacianSol`. -/
theorem hodgeLaplacianBilin_hodgeLaplacianSol {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) (y : HodgeMixedSpace d₀ d₁) :
    hodgeLaplacianBilin d₀ d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f) y =
      ⟪f, graphFstL d₁ y.snd.fst⟫_ℝ := by
  have : CompleteSpace (HodgeMixedSpace d₀ d₁) := completeSpace_hodgeMixedSpace hpair
  rw [hodgeLaplacianSol, hodgeLaplacianEquiv,
    ContinuousLinearMap.apply_necasBabuskaEquiv_symm, hodgeMixedRhs_apply]
/-- Existence and uniqueness of the mixed Hodge–Laplacian solution. -/
theorem existsUnique_hodgeLaplacianSol {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) : ∃! x : HodgeMixedSpace d₀ d₁,
      ∀ y : HodgeMixedSpace d₀ d₁,
        hodgeLaplacianBilin d₀ d₁ x y = ⟪f, graphFstL d₁ y.snd.fst⟫_ℝ := by
  have : CompleteSpace (HodgeMixedSpace d₀ d₁) := completeSpace_hodgeMixedSpace hpair
  simpa only [hodgeMixedRhs_apply] using
    (hodgeLaplacianBilin d₀ d₁).existsUnique_of_satisfiesInfSupWith
      (hodgeLaplacianBilin_satisfiesInfSupWith hpair hp₀ hp₁)
      (hodgeLaplacianBilin_isAdjointNondegenerate hpair hp₀ hp₁) (hodgeMixedRhs d₀ d₁ f)
/-- A priori stability bound `‖hodgeLaplacianSol ... f‖ ≤ (hodgeInfSupConst c₀ c₁)⁻¹ * ‖f‖`. -/
theorem norm_hodgeLaplacianSol_le {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    ‖hodgeLaplacianSol hpair hp₀ hp₁ f‖ ≤ (hodgeInfSupConst c₀ c₁)⁻¹ * ‖f‖ := by
  have : CompleteSpace (HodgeMixedSpace d₀ d₁) := completeSpace_hodgeMixedSpace hpair
  have hnb := (hodgeLaplacianBilin d₀ d₁).norm_necasBabuskaEquiv_symm_apply_le
    (hodgeLaplacianBilin_satisfiesInfSupWith hpair hp₀ hp₁)
    (hodgeLaplacianBilin_isAdjointNondegenerate hpair hp₀ hp₁) (hodgeMixedRhs d₀ d₁ f)
  have hrhs : ‖hodgeMixedRhs d₀ d₁ f‖ ≤ ‖f‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    fun y ↦ by
      have hy2 : ‖y.snd.fst‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [norm_sq_hodgeMixedSpace y, graphL2_norm_sq]
        linarith [sq_nonneg ‖graphFstL d₀ y.fst‖, sq_nonneg ‖graphApplyL d₀ y.fst‖,
          sq_nonneg ‖(y.snd.snd : W₁)‖]
      rw [Real.norm_eq_abs, hodgeMixedRhs_apply]
      exact (abs_real_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left
        ((norm_graphFstL_le y.snd.fst).trans hy2) (norm_nonneg f))
  exact hnb.trans ((div_eq_inv_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hrhs (inv_nonneg.mpr (hodgeInfSupConst_pos c₀ c₁).le)))
private lemma hodgeLaplacianSol_eval_test {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) (τ : (graphL2 d₀)) (v : graphL2 d₁)
    (q : harmonicSubmodule d₀ d₁) : let x := hodgeLaplacianSol hpair hp₀ hp₁ f
    ⟪graphFstL d₀ x.fst, graphFstL d₀ τ⟫_ℝ - ⟪graphFstL d₁ x.snd.fst, graphApplyL d₀ τ⟫_ℝ +
      ⟪graphApplyL d₀ x.fst, graphFstL d₁ v⟫_ℝ + ⟪graphApplyL d₁ x.snd.fst, graphApplyL d₁ v⟫_ℝ +
      ⟪(x.snd.snd : W₁), graphFstL d₁ v⟫_ℝ + ⟪graphFstL d₁ x.snd.fst, (q : W₁)⟫_ℝ =
      ⟪f, graphFstL d₁ v⟫_ℝ :=
  (hodgeLaplacianBilin_apply d₀ d₁ _ _).symm.trans (hodgeLaplacianBilin_hodgeLaplacianSol
    hpair hp₀ hp₁ f (WithLp.toLp 2 (τ, WithLp.toLp 2 (v, q))))
/-- The primal component `u` of `hodgeLaplacianSol` is orthogonal to harmonic forms. -/
theorem hodgeLaplacianSol_u_mem_orthogonal_harmonic {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    graphFstL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst ∈ (harmonicSubmodule d₀ d₁)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro q hq
  have h := hodgeLaplacianSol_eval_test hpair hp₀ hp₁ f 0 0 ⟨q, hq⟩
  simp only [map_zero, inner_zero_right, sub_self, add_zero, zero_add] at h; rwa [real_inner_comm]
/-- The primal component `u` of `hodgeLaplacianSol` lies in `D(d₀†)` with `d₀† u = σ`. -/
theorem hodgeLaplacianSol_u_mem_adjoint_domain {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    ∃ hu : graphFstL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst ∈ d₀.adjoint.domain,
      d₀.adjoint ⟨graphFstL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst, hu⟩ =
        graphFstL d₀ (hodgeLaplacianSol hpair hp₀ hp₁ f).fst := by
  have hpair_eq : ∀ z : d₀.domain,
      ⟪graphFstL d₀ (hodgeLaplacianSol hpair hp₀ hp₁ f).fst, (z : W₀)⟫_ℝ =
        ⟪graphFstL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst, d₀ z⟫_ℝ := fun z ↦ by
    have h := hodgeLaplacianSol_eval_test hpair hp₀ hp₁ f (mkGraphL2 d₀ z) 0 0
    simp only [graphFstL_mkGraphL2, graphApplyL_mkGraphL2,
      map_zero, ZeroMemClass.coe_zero, inner_zero_right, add_zero] at h; exact sub_eq_zero.mp h
  have hu := LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hpair_eq⟩
  exact ⟨hu, LinearPMap.adjoint_apply_eq hpair.dense_fst ⟨_, hu⟩ hpair_eq⟩
/-- The auxiliary component `σ` of `hodgeLaplacianSol` is orthogonal to `ker(d₀)`. -/
theorem hodgeLaplacianSol_graphFstL_mem_orthogonal_ker {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    graphFstL d₀ (hodgeLaplacianSol hpair hp₀ hp₁ f).fst ∈ d₀.kerᗮ := by
  obtain ⟨hu, hσ⟩ := hodgeLaplacianSol_u_mem_adjoint_domain hpair hp₀ hp₁ f; rw [← hσ]
  have hcl : PaperLib.LinearPMap.range d₀.adjoint ≤
      (PaperLib.LinearPMap.range d₀.adjoint).topologicalClosure :=
    Submodule.le_topologicalClosure _
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at hcl
  rw [LinearPMap.ker_eq_orthogonal_range_adjoint hpair.isClosed_fst hpair.dense_fst]
  exact hcl (PaperLib.LinearPMap.apply_mem_range d₀.adjoint _)
private lemma hodgeLaplacianSol_du_adjoint_eq {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    ∃ hdu : graphApplyL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst ∈ d₁.adjoint.domain,
      d₁.adjoint ⟨graphApplyL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst, hdu⟩ =
        f - graphApplyL d₀ (hodgeLaplacianSol hpair hp₀ hp₁ f).fst -
          ((hodgeLaplacianSol hpair hp₀ hp₁ f).snd.snd : W₁) := by
  let x := hodgeLaplacianSol hpair hp₀ hp₁ f
  have hpair_eq : ∀ z : d₁.domain, ⟪f - graphApplyL d₀ x.fst - (x.snd.snd : W₁), (z : W₁)⟫_ℝ =
      ⟪graphApplyL d₁ x.snd.fst, d₁ z⟫_ℝ := fun z ↦ by
    have h := hodgeLaplacianSol_eval_test hpair hp₀ hp₁ f 0 (mkGraphL2 d₁ z) 0
    simp only [map_zero, ZeroMemClass.coe_zero, inner_zero_right, sub_zero, zero_add,
      graphFstL_mkGraphL2, graphApplyL_mkGraphL2, add_zero] at h
    rw [inner_sub_left, inner_sub_left]; linarith
  have hdu := LinearPMap.mem_adjoint_domain_of_exists _ ⟨_, hpair_eq⟩
  exact ⟨hdu, LinearPMap.adjoint_apply_eq hpair.dense_snd ⟨_, hdu⟩ hpair_eq⟩
/-- The exterior derivative `d₀ σ` of `hodgeLaplacianSol` equals `projExactL d₀ _ f`. -/
theorem hodgeLaplacianSol_graphApplyL_eq_projExactL {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    graphApplyL d₀ (hodgeLaplacianSol hpair hp₀ hp₁ f).fst =
      projExactL d₀ (hp₀.isClosed_range hpair.isClosed_fst) f := by
  let x := hodgeLaplacianSol hpair hp₀ hp₁ f
  have : CompleteSpace (PaperLib.LinearPMap.range d₀) :=
    (hp₀.isClosed_range hpair.isClosed_fst).completeSpace_coe
  have : CompleteSpace (exactSubmodule d₀) :=
    (hp₀.isClosed_range hpair.isClosed_fst).completeSpace_coe
  obtain ⟨hdu, hdu_eq⟩ := hodgeLaplacianSol_du_adjoint_eq hpair hp₀ hp₁ f
  refine (Submodule.eq_starProjection_of_mem_orthogonal (PaperLib.LinearPMap.mem_range.mpr
    ⟨⟨graphFstL d₀ x.fst, graphFstL_mem_domain x.fst⟩,
      graphApplyL_eq_apply x.fst⟩) ?_).symm
  rw [show f - graphApplyL d₀ x.fst = (x.snd.snd : W₁) + d₁.adjoint ⟨graphApplyL d₁ x.snd.fst, hdu⟩
    by rw [hdu_eq]; abel]
  refine (PaperLib.LinearPMap.range d₀)ᗮ.add_mem x.snd.snd.2.2
    (Submodule.orthogonal_le hpair.range_le_ker ?_)
  rw [LinearPMap.ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd]
  exact Submodule.le_orthogonal_orthogonal _ (PaperLib.LinearPMap.apply_mem_range d₁.adjoint _)
/-- The harmonic component `p` of `hodgeLaplacianSol` equals `projHarmonicL d₀ d₁ _ f`. -/
theorem hodgeLaplacianSol_harmonic_eq_projHarmonicL {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) : ((hodgeLaplacianSol hpair hp₀ hp₁ f).snd.snd : W₁) =
      projHarmonicL d₀ d₁ hpair.isClosed_snd f := by
  let x := hodgeLaplacianSol hpair hp₀ hp₁ f
  have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
    completeSpace_harmonicSubmodule hpair.isClosed_snd
  obtain ⟨hdu, hdu_eq⟩ := hodgeLaplacianSol_du_adjoint_eq hpair hp₀ hp₁ f
  refine (Submodule.eq_starProjection_of_mem_orthogonal x.snd.snd.2 ?_).symm
  rw [show f - (x.snd.snd : W₁) = graphApplyL d₀ x.fst + d₁.adjoint ⟨graphApplyL d₁ x.snd.fst, hdu⟩
    by rw [hdu_eq]; abel]
  refine (harmonicSubmodule d₀ d₁)ᗮ.add_mem (Submodule.orthogonal_le inf_le_right
    (Submodule.le_orthogonal_orthogonal (PaperLib.LinearPMap.range d₀)
      (PaperLib.LinearPMap.mem_range.mpr ⟨⟨graphFstL d₀ x.fst,
        graphFstL_mem_domain x.fst⟩, graphApplyL_eq_apply x.fst⟩)))
    (Submodule.orthogonal_le inf_le_left ?_)
  rw [LinearPMap.ker_eq_orthogonal_range_adjoint hpair.isClosed_snd hpair.dense_snd]
  exact Submodule.le_orthogonal_orthogonal _ (PaperLib.LinearPMap.apply_mem_range d₁.adjoint _)
/-- The codifferential `d₁† (d₁ u)` of `hodgeLaplacianSol` equals `projCoexactL d₁ _ _ _ f`. -/
theorem hodgeLaplacianSol_du_mem_adjoint_domain {d₀ : W₀ →ₗ.[ℝ] W₁} {d₁ : W₁ →ₗ.[ℝ] W₂}
    (hpair : IsCochainPair d₀ d₁) {c₀ c₁ : ℝ} (hp₀ : HasPoincareBound d₀ c₀)
    (hp₁ : HasPoincareBound d₁ c₁) (f : W₁) :
    ∃ hdu : graphApplyL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst ∈ d₁.adjoint.domain,
      d₁.adjoint ⟨graphApplyL d₁ (hodgeLaplacianSol hpair hp₀ hp₁ f).snd.fst, hdu⟩ =
        projCoexactL d₁ hpair.isClosed_snd hpair.dense_snd
          (hp₁.isClosed_range hpair.isClosed_snd) f := by
  obtain ⟨hdu, hdu_eq⟩ := hodgeLaplacianSol_du_adjoint_eq hpair hp₀ hp₁ f; refine ⟨hdu, ?_⟩
  rw [hdu_eq, hodgeLaplacianSol_graphApplyL_eq_projExactL hpair hp₀ hp₁ f,
    hodgeLaplacianSol_harmonic_eq_projHarmonicL hpair hp₀ hp₁ f]
  have hdecomp := eq_projExactL_add_projHarmonicL_add_projCoexactL hpair
    (hp₀.isClosed_range hpair.isClosed_fst) (hp₁.isClosed_range hpair.isClosed_snd) f
  rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]; abel_nf at hdecomp ⊢; exact hdecomp
end MixedWellPosedness

/-! ### 9. Domain-Authentic Non-Vacuity and Separation Witnesses -/
section Witnesses
/-- Zero differential witness on the nontrivial Hilbert space `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def zeroDiffWitness : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toClosedLinearPMap (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
/-- Identity differential witness on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def idDiffWitness : EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toClosedLinearPMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
/-- Coordinate projection differential witness `x ↦ (x i) • eᵢ` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def coordProjDiffWitness (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →ₗ.[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toClosedLinearPMap ((EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.single i (1 : ℝ)))
private lemma coordProjDiffWitness_apply (i : Fin 2) (x : (coordProjDiffWitness i).domain)
    (j : Fin 2) :
    (coordProjDiffWitness i x) j = if j = i then (x : EuclideanSpace ℝ (Fin 2)) i else 0 := by
  change (((x : EuclideanSpace ℝ (Fin 2)) i) • EuclideanSpace.single i (1 : ℝ)) j = _
  simp [PiLp.single_apply, eq_comm]
private lemma coordProjDiffWitness_single_self (i : Fin 2) (c : ℝ) :
    coordProjDiffWitness i ⟨EuclideanSpace.single i c, trivial⟩ = EuclideanSpace.single i c := by
  ext j; rw [coordProjDiffWitness_apply]; simp [PiLp.single_apply, eq_comm]
private lemma coordProjDiffWitness_hasPoincareBound (i : Fin 2) :
    HasPoincareBound (coordProjDiffWitness i) 1 := by
  refine ⟨zero_lt_one, fun x hx ↦ ?_⟩; rw [one_mul]
  have hother : ∀ j : Fin 2, j ≠ i → (x : EuclideanSpace ℝ (Fin 2)) j = 0 := fun j hj ↦ by
    have hker : EuclideanSpace.single j (1 : ℝ) ∈ (coordProjDiffWitness i).ker :=
      LinearPMap.mem_ker_iff.mpr ⟨⟨EuclideanSpace.single j 1, trivial⟩, rfl, by
        ext k; rw [coordProjDiffWitness_apply]; simp [hj.symm]⟩
    simpa [EuclideanSpace.inner_single_left] using
      (Submodule.mem_orthogonal _ (x : EuclideanSpace ℝ (Fin 2))).mp hx _ hker
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; refine Finset.sum_le_sum fun j _ ↦ ?_
  change ‖(x : EuclideanSpace ℝ (Fin 2)) j‖ ^ 2 ≤ ‖(coordProjDiffWitness i x) j‖ ^ 2
  rw [coordProjDiffWitness_apply]; by_cases hji : j = i; · subst hji; simp
  · simp [hji, hother j hji]
private lemma zeroDiffWitness_hasPoincareBound : HasPoincareBound zeroDiffWitness 1 := by
  refine ⟨zero_lt_one, fun x hx ↦ ?_⟩
  have hker : (x : EuclideanSpace ℝ (Fin 2)) ∈ zeroDiffWitness.ker :=
    LinearPMap.mem_ker_iff.mpr ⟨x, rfl, rfl⟩
  simp [(Submodule.mem_bot ℝ).mp <|
    zeroDiffWitness.ker.orthogonal_disjoint.eq_bot ▸ Submodule.mem_inf.mpr ⟨hker, hx⟩]
/-- Exact cochain witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exactCochainWitness :
    IsCochainPair (coordProjDiffWitness 0) (coordProjDiffWitness 1) ∧
      HasPoincareBound (coordProjDiffWitness 0) 1 ∧ HasPoincareBound (coordProjDiffWitness 1) 1 ∧
      harmonicSubmodule (coordProjDiffWitness 0) (coordProjDiffWitness 1) = ⊥ := by
  refine ⟨⟨isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _,
      isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _, fun y hy ↦ ?_⟩,
    coordProjDiffWitness_hasPoincareBound 0, coordProjDiffWitness_hasPoincareBound 1,
    (Submodule.eq_bot_iff _).mpr fun x ⟨hx1, hx0⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
    refine LinearPMap.mem_ker_iff.mpr ⟨⟨coordProjDiffWitness 0 x, trivial⟩, rfl, ?_⟩
    ext j; rw [coordProjDiffWitness_apply, coordProjDiffWitness_apply]; fin_cases j <;> simp
  · have hx1' : x 1 = 0 := by
      have h1 := LinearPMap.coe_mem_ker_iff (x := ⟨x, trivial⟩) |>.mp hx1
      simpa [coordProjDiffWitness_apply] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1
    have hx0' : x 0 = 0 := by
      have horth := (Submodule.mem_orthogonal
        (PaperLib.LinearPMap.range (coordProjDiffWitness 0)) x).mp hx0 _
        (PaperLib.LinearPMap.mem_range.mpr ⟨_, coordProjDiffWitness_single_self 0 1⟩)
      simpa [EuclideanSpace.inner_single_left] using horth
    ext j; fin_cases j <;> simp [hx0', hx1']
/-- Harmonic witness `(zeroDiffWitness, coordProjDiffWitness 1)` with `1`-dim harmonic space. -/
theorem harmonicCochainWitness :
    IsCochainPair zeroDiffWitness (coordProjDiffWitness 1) ∧
      Nontrivial (harmonicSubmodule zeroDiffWitness (coordProjDiffWitness 1)) ∧
      Module.finrank ℝ (harmonicSubmodule zeroDiffWitness (coordProjDiffWitness 1)) = 1 := by
  have hpair : IsCochainPair zeroDiffWitness (coordProjDiffWitness 1) :=
    ⟨isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _,
      isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _, fun _ hy ↦ by
      obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
      rw [show zeroDiffWitness x = 0 from rfl]; exact (coordProjDiffWitness 1).ker.zero_mem⟩
  let H := harmonicSubmodule zeroDiffWitness (coordProjDiffWitness 1)
  have hmem : ∀ c : ℝ, EuclideanSpace.single (0 : Fin 2) c ∈ H := fun c ↦
    ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨EuclideanSpace.single 0 c, trivial⟩, rfl, by
      ext j; rw [coordProjDiffWitness_apply]; fin_cases j <;> simp⟩, fun _ hy ↦ by
      obtain ⟨x, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
      rw [show zeroDiffWitness x = 0 from rfl, inner_zero_left]⟩
  let e : H ≃ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (x : EuclideanSpace ℝ (Fin 2)) 0, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, invFun := fun c ↦ ⟨EuclideanSpace.single 0 c, hmem c⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hx1 : (x : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by
          have h1 := LinearPMap.coe_mem_ker_iff (x := ⟨x.1, trivial⟩) |>.mp x.2.1
          simpa [coordProjDiffWitness_apply] using
            congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) h1
        ext j; fin_cases j <;> simp [hx1]
      right_inv := fun _ ↦ by simp }
  have hfin : Module.finrank ℝ H = 1 := by rw [e.finrank_eq, Module.finrank_self]
  exact ⟨hpair, Module.nontrivial_of_finrank_pos (hfin ▸ Nat.one_pos), hfin⟩
/-- Non-cochain witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem nonCochainWitness : ¬ IsCochainPair idDiffWitness idDiffWitness := fun hpair ↦ by
  have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      PaperLib.LinearPMap.range idDiffWitness :=
    PaperLib.LinearPMap.mem_range.mpr ⟨⟨EuclideanSpace.single 0 1, trivial⟩, rfl⟩
  let v : idDiffWitness.domain := ⟨EuclideanSpace.single 0 1, trivial⟩
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
    (LinearPMap.coe_mem_ker_iff (x := v) |>.mp (hpair.range_le_ker hmem))
  change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 at h0; simp at h0
/-- Cochain pair and Poincaré witnesses for `(coordProjDiffWitness 0, zeroDiffWitness)`. -/
theorem isCochainPair_coordProjDiffWitness_zeroDiffWitness :
    IsCochainPair (coordProjDiffWitness 0) zeroDiffWitness ∧
      HasPoincareBound (coordProjDiffWitness 0) 1 ∧ HasPoincareBound zeroDiffWitness 1 :=
  ⟨⟨isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _,
    isClosed_toClosedLinearPMap _, dense_toClosedLinearPMap_domain _,
    fun _ _ ↦ LinearPMap.mem_ker_iff.mpr ⟨⟨_, trivial⟩, rfl, rfl⟩⟩,
    coordProjDiffWitness_hasPoincareBound 0, zeroDiffWitness_hasPoincareBound⟩
/-- Explicit mixed Hodge–Laplacian solution on `(coordProjDiffWitness 0, zeroDiffWitness)`. -/
theorem hodgeLaplacianSol_coordProjDiffWitness_zeroDiffWitness
    (hpair : IsCochainPair (coordProjDiffWitness 0) zeroDiffWitness) {c₀ c₁ : ℝ}
    (hp₀ : HasPoincareBound (coordProjDiffWitness 0) c₀)
    (hp₁ : HasPoincareBound zeroDiffWitness c₁) :
    graphApplyL (coordProjDiffWitness 0)
        (hodgeLaplacianSol hpair hp₀ hp₁ (WithLp.toLp 2 ![3, 5])).fst = WithLp.toLp 2 ![3, 0] ∧
    graphFstL zeroDiffWitness
        (hodgeLaplacianSol hpair hp₀ hp₁ (WithLp.toLp 2 ![3, 5])).snd.fst = WithLp.toLp 2 ![3, 0] ∧
    ((hodgeLaplacianSol hpair hp₀ hp₁ (WithLp.toLp 2 ![3, 5])).snd.snd :
        EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 5] := by
  let f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 5]
  let f_ex : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let f_hm : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 5]
  let d₀ := coordProjDiffWitness 0; let d₁ := zeroDiffWitness
  let x := hodgeLaplacianSol hpair hp₀ hp₁ f
  have hf_ex : f_ex ∈ PaperLib.LinearPMap.range d₀ :=
    PaperLib.LinearPMap.mem_range.mpr ⟨⟨f_ex, trivial⟩, by
      ext j; rw [coordProjDiffWitness_apply]; fin_cases j <;> simp [f_ex]⟩
  have hsing1 : ∀ c : ℝ, EuclideanSpace.single (1 : Fin 2) c ∈ harmonicSubmodule d₀ d₁ := fun c ↦
    ⟨LinearPMap.mem_ker_iff.mpr ⟨⟨_, trivial⟩, rfl, rfl⟩, fun _ hy ↦ by
      obtain ⟨z, rfl⟩ := PaperLib.LinearPMap.mem_range.mp hy
      simp only [PiLp.inner_apply, Fin.sum_univ_two]
      rw [coordProjDiffWitness_apply, coordProjDiffWitness_apply]; simp⟩
  have hf_hm : f_hm ∈ harmonicSubmodule d₀ d₁ := by
    convert hsing1 5; ext j; fin_cases j <;> simp [f_hm]
  have hd₀σ : graphApplyL d₀ x.fst = f_ex := by
    have : CompleteSpace (exactSubmodule d₀) :=
      (hp₀.isClosed_range hpair.isClosed_fst).completeSpace_coe
    rw [hodgeLaplacianSol_graphApplyL_eq_projExactL hpair hp₀ hp₁ f, projExactL]
    exact Submodule.eq_starProjection_of_mem_orthogonal hf_ex
      (by rw [show f - f_ex = f_hm by ext j; fin_cases j <;> simp [f, f_ex, f_hm]]; exact hf_hm.2)
  have hp : (x.snd.snd : EuclideanSpace ℝ (Fin 2)) = f_hm := by
    have : CompleteSpace (harmonicSubmodule d₀ d₁) :=
      completeSpace_harmonicSubmodule hpair.isClosed_snd
    rw [hodgeLaplacianSol_harmonic_eq_projHarmonicL hpair hp₀ hp₁ f, projHarmonicL]
    refine Submodule.eq_starProjection_of_mem_orthogonal hf_hm ?_
    rw [show f - f_hm = f_ex by ext j; fin_cases j <;> simp [f, f_ex, f_hm]]
    exact Submodule.orthogonal_le inf_le_right (Submodule.le_orthogonal_orthogonal _ hf_ex)
  have hσ0 : (graphFstL d₀ x.fst) 0 = 3 := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      ((graphApplyL_eq_apply x.fst).trans hd₀σ)
    change (d₀ ⟨graphFstL d₀ x.fst, _⟩) 0 = f_ex 0 at h0
    rw [coordProjDiffWitness_apply] at h0; simpa [f_ex] using h0
  obtain ⟨hu, hu_adj⟩ := hodgeLaplacianSol_u_mem_adjoint_domain hpair hp₀ hp₁ f
  have hu0 : (graphFstL d₁ x.snd.fst) 0 = 3 := by
    have hadj := LinearPMap.adjoint_isFormalAdjoint hpair.dense_fst
      ⟨graphFstL d₁ x.snd.fst, hu⟩ ⟨EuclideanSpace.single 0 1, trivial⟩
    rw [hu_adj, coordProjDiffWitness_single_self 0 1] at hadj
    simpa [EuclideanSpace.inner_single_right] using
      hadj.symm.trans (by simpa [EuclideanSpace.inner_single_right] using hσ0)
  have hu1 : (graphFstL d₁ x.snd.fst) 1 = 0 := by
    have horth := (Submodule.mem_orthogonal (harmonicSubmodule d₀ d₁)
      (graphFstL d₁ x.snd.fst)).mp (hodgeLaplacianSol_u_mem_orthogonal_harmonic hpair hp₀ hp₁ f)
      _ (hsing1 1)
    simpa [EuclideanSpace.inner_single_left] using horth
  refine ⟨hd₀σ, ?_, hp⟩
  dsimp only [d₁, x, f] at hu0 hu1; ext j; fin_cases j <;> [exact hu0; exact hu1]
end Witnesses
end PaperLib.FiniteElement.HilbertComplex
end

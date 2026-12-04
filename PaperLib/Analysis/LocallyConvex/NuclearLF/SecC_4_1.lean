/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import PaperLib.Analysis.LocallyConvex.MackeyTopology

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Weak Completion of Hausdorff Locally Convex Spaces

This module develops the weak completion of a Hausdorff locally convex topological vector space
`E` over `𝕜` (with `[RCLike 𝕜]`, specializing to `ℂ` and `ℝ`): the algebraic dual
`Module.Dual 𝕜 (StrongDual 𝕜 E)` equipped with the weak topology
`σ((E')*, E')` induced by evaluation on `E' = StrongDual 𝕜 E`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.WeakCompletion`: the weak completion `(E')*` equipped with the weak topology
  `σ((E')*, E') = WeakBilin (PaperLib.WeakCompletion.pairing 𝕜 E)`.
* `PaperLib.WeakCompletion.pairing`, `PaperLib.WeakCompletion.ofDual`,
  `PaperLib.WeakCompletion.seminormFamily`, `PaperLib.WeakCompletion.instUniformSpace`,
  `PaperLib.WeakCompletion.instWeakSpaceUniformSpace`: canonical evaluation pairing, dual
  identification, generating seminorms, and weak uniformities on `(E')*` and `WeakSpace 𝕜 E`.
* `PaperLib.WeakCompletion.eval`, `PaperLib.WeakCompletion.evalCLM`,
  `PaperLib.WeakCompletion.evalWeakCLM`: the canonical evaluation map `ι_E : E → (E')*` and its
  continuous linear versions from `E` and `WeakSpace 𝕜 E`.
* `PaperLib.WeakCompletion.transposeDual`, `PaperLib.WeakCompletion.transposeWeakDual`,
  `PaperLib.WeakCompletion.transposeWeakCompletion`: functoriality of the topological dual
  `T' : E₂' → E₁'` and its algebraic dual `(T')* : (E₁')* → (E₂')*`.
* `PaperLib.WeakCompletion.abstractCompletion`, `PaperLib.WeakCompletion.completionUniformEquiv`,
  `PaperLib.WeakCompletion.completionEquiv`: identification of the uniform completion
  `UniformSpace.Completion (WeakSpace 𝕜 E)` with `PaperLib.WeakCompletion 𝕜 E`.
* `PaperLib.WeakCompletion.strongBidualToWeakCompletion`,
  `PaperLib.WeakCompletion.strongBidualToWeakCompletionCLM`,
  `PaperLib.WeakCompletion.strongDualCompletionEquiv`: canonical inclusion `E'' → (E')*` and
  isometric identification of `E'` with the dual of the Banach completion of `E`.

## Main results

* `PaperLib.WeakCompletion.withSeminorms`, `PaperLib.WeakCompletion.instLocallyConvexSpace`,
  `PaperLib.WeakCompletion.instT2Space`, `PaperLib.WeakCompletion.instCompleteSpace`:
  Hausdorffness, local convexity, and completeness of `(E')*` in `σ((E')*, E')`.
* `PaperLib.WeakCompletion.separatingDual_of_locallyConvexSpace`,
  `PaperLib.WeakCompletion.nondegenerate_topDualPairing_flip`,
  `PaperLib.WeakCompletion.nondegenerate_pairing`,
  `PaperLib.WeakCompletion.isCompatibleTopology_initial`,
  `PaperLib.WeakCompletion.mackeyTopology_le_initial_le_weakSpace`: Hahn–Banach separation,
  canonical duality `⟨E, E'⟩`, and placement of the initial topology between `τ(E, E')` and
  `σ(E, E')`.
* `PaperLib.WeakCompletion.eval_injective`, `PaperLib.WeakCompletion.isEmbedding_evalWeak`,
  `PaperLib.WeakCompletion.isUniformEmbedding_evalWeak`,
  `PaperLib.WeakCompletion.denseRange_eval`, `PaperLib.WeakCompletion.denseRange_evalWeak`:
  injectivity, topological and uniform embedding of `σ(E, E')` into `σ((E')*, E')`, and weak
  density of `ι_E(E)` in `(E')*`.
* `PaperLib.WeakCompletion.transposeWeakCompletion_comp_evalCLM`: naturality square
  `(T')* ∘ ι_{E₁} = ι_{E₂} ∘ T`.
* `PaperLib.WeakCompletion.closure_eq_weakClosure_of_convex`,
  `PaperLib.WeakCompletion.closure_eval_eq_image_closure_of_isCompact`,
  `PaperLib.WeakCompletion.preimage_closure_eval_of_convex`: Mazur's theorem and convex
  closures in `(E')*`.
* `PaperLib.WeakCompletion.eval_factors_through_isometric_bidual`,
  `PaperLib.WeakCompletion.dualNormTopology_eq_strongDualTopology`: factorization of `ι_E`
  through `c_E : E →ₗᵢ[𝕜] E''` and coincidence of the dual-norm and strong-dual topologies.

## References

* [N. Bourbaki, *Topological Vector Spaces*][bourbaki_tvs_2003] (2003), Springer, Ch. IV, §1,
  doi:10.1007/978-3-642-61715-7.
* [H. H. Schaefer, *Topological Vector Spaces*][schaefer_1971] (1971), Springer, Ch. IV, §§1–3,
  doi:10.1007/978-1-4684-9928-5.
* [G. Köthe, *Topological Vector Spaces I*][kothe_v1_1983] (1983), Springer,
  doi:10.1007/978-3-642-64988-2.
* [H. Jarchow, *Locally Convex Spaces*][jarchow_1981] (1981), Vieweg+Teubner,
  doi:10.1007/978-3-322-90559-8.
* [L. Narici and E. Beckenstein, *Topological Vector Spaces*][narici_beckenstein_2010] (2010),
  Chapman and Hall/CRC, Theorem 8.2.9, doi:10.1201/9781584888673.

## Tags

weak completion, locally convex space, weak topology, mackey topology, uniform completion,
mazur theorem, bidual
-/

public section

noncomputable section

open Filter Function Set Topology UniformSpace
open scoped Pointwise Topology Uniformity

namespace PaperLib

/-! ### Canonical bilinear pairing and weak completion carrier -/

/-- The canonical evaluation bilinear pairing `(E')* × E' → 𝕜` sending `(Λ, φ)` to `Λ φ`. -/
@[expose] def WeakCompletion.pairing (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] : Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
  LinearMap.id

/-- The **weak completion** of a topological vector space `E` over `𝕜`: the algebraic dual
`Module.Dual 𝕜 (StrongDual 𝕜 E)` of the continuous dual `E' = StrongDual 𝕜 E`, equipped with the
weak topology `σ((E')*, E')` of pointwise convergence on `E'`. -/
@[expose] def WeakCompletion (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] : Type _ :=
  WeakBilin (WeakCompletion.pairing 𝕜 E)

namespace WeakCompletion

section BasicCarrier

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Definitional unfolding of `WeakCompletion.pairing`. -/
theorem pairing_def :
    pairing 𝕜 E = (LinearMap.id : Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜) :=
  rfl

/-- Evaluation formula for `WeakCompletion.pairing`. -/
@[simp, grind =]
theorem pairing_apply (Λ : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    pairing 𝕜 E Λ φ = Λ φ :=
  rfl

end BasicCarrier

section AlgebraicInstances

variable {𝕜 𝕝 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Underlying `TopologicalSpace` on `WeakCompletion 𝕜 E`, i.e., `σ((E')*, E')`. -/
instance instTopologicalSpace : TopologicalSpace (WeakCompletion 𝕜 E) :=
  inferInstanceAs (TopologicalSpace (WeakBilin (pairing 𝕜 E)))

/-- Additive commutative monoid structure on `WeakCompletion 𝕜 E`. -/
instance instAddCommMonoid : AddCommMonoid (WeakCompletion 𝕜 E) :=
  inferInstanceAs (AddCommMonoid (WeakBilin (pairing 𝕜 E)))

/-- `ContinuousAdd` instance on `WeakCompletion 𝕜 E`. -/
instance instContinuousAdd : ContinuousAdd (WeakCompletion 𝕜 E) :=
  inferInstanceAs (ContinuousAdd (WeakBilin (pairing 𝕜 E)))

/-- Scalar multiplication on `WeakCompletion 𝕜 E`. -/
instance instSMul [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜] :
    SMul 𝕝 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (SMul 𝕝 (WeakBilin (pairing 𝕜 E)))

/-- Module structure on `WeakCompletion 𝕜 E` over an auxiliary commutative semiring `𝕝`. -/
instance instModuleAux [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜] :
    Module 𝕝 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (Module 𝕝 (WeakBilin (pairing 𝕜 E)))

/-- `𝕜`-module structure on `WeakCompletion 𝕜 E`. -/
instance instModule : Module 𝕜 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (Module 𝕜 (WeakBilin (pairing 𝕜 E)))

/-- Scalar tower compatibility on `WeakCompletion 𝕜 E`. -/
instance instIsScalarTower [CommSemiring 𝕝] [Module 𝕝 𝕜] [SMulCommClass 𝕜 𝕝 𝕜]
    [IsScalarTower 𝕝 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))] :
    IsScalarTower 𝕝 𝕜 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (IsScalarTower 𝕝 𝕜 (WeakBilin (pairing 𝕜 E)))

/-- Continuity of scalar multiplication on `WeakCompletion 𝕜 E`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 𝕜] : ContinuousSMul 𝕜 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (ContinuousSMul 𝕜 (WeakBilin (pairing 𝕜 E)))

/-- Evaluation of an element of `WeakCompletion 𝕜 E` as a `𝕜`-linear functional on
`StrongDual 𝕜 E`. -/
instance instFunLike : FunLike (WeakCompletion 𝕜 E) (StrongDual 𝕜 E) 𝕜 :=
  inferInstanceAs (FunLike (Module.Dual 𝕜 (StrongDual 𝕜 E)) (StrongDual 𝕜 E) 𝕜)

/-- `LinearMapClass` instance on `WeakCompletion 𝕜 E`. -/
instance instLinearMapClass : LinearMapClass (WeakCompletion 𝕜 E) 𝕜 (StrongDual 𝕜 E) 𝕜 :=
  inferInstanceAs (LinearMapClass (Module.Dual 𝕜 (StrongDual 𝕜 E)) 𝕜 (StrongDual 𝕜 E) 𝕜)

/-- Canonical `𝕜`-linear equivalence identifying `Module.Dual 𝕜 (StrongDual 𝕜 E)` with
`WeakCompletion 𝕜 E`. -/
def ofDual : Module.Dual 𝕜 (StrongDual 𝕜 E) ≃ₗ[𝕜] WeakCompletion 𝕜 E :=
  LinearEquiv.refl 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E))

/-- Definitional unfolding of `WeakCompletion.ofDual`. -/
theorem ofDual_def :
    (ofDual (𝕜 := 𝕜) (E := E)) = LinearEquiv.refl 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E)) := by
  rfl

/-- Pointwise evaluation of `ofDual Λ` on `φ : StrongDual 𝕜 E`. -/
@[simp, grind =]
theorem ofDual_apply (Λ : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    (ofDual (𝕜 := 𝕜) (E := E) Λ) φ = Λ φ := by
  rfl

/-- Pointwise evaluation of `ofDual.symm Λ` on `φ : StrongDual 𝕜 E`. -/
@[simp, grind =]
theorem ofDual_symm_apply (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) :
    ((ofDual (𝕜 := 𝕜) (E := E)).symm Λ) φ = Λ φ := by
  rfl

/-- Extensionality for elements of `WeakCompletion 𝕜 E`. -/
@[ext]
theorem ext {Λ₁ Λ₂ : WeakCompletion 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Λ₁ φ = Λ₂ φ) :
    Λ₁ = Λ₂ :=
  DFunLike.ext Λ₁ Λ₂ h

/-- The coercion `WeakCompletion 𝕜 E → (StrongDual 𝕜 E → 𝕜)` is a topological embedding. -/
theorem isEmbedding_coeFn : IsEmbedding (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) :=
  WeakBilin.isEmbedding (B := pairing 𝕜 E) Function.injective_id

/-- Pointwise evaluation at `φ : StrongDual 𝕜 E` is continuous on `WeakCompletion 𝕜 E`. -/
@[fun_prop]
theorem eval_continuous (φ : StrongDual 𝕜 E) :
    Continuous (fun Λ : WeakCompletion 𝕜 E ↦ Λ φ) :=
  WeakBilin.eval_continuous (pairing 𝕜 E) φ

/-- A map into `WeakCompletion 𝕜 E` is continuous iff all its compositions with evaluations at
`φ : StrongDual 𝕜 E` are continuous. -/
theorem continuous_of_continuous_eval {α : Type*} [TopologicalSpace α]
    {g : α → WeakCompletion 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Continuous fun a ↦ g a φ) :
    Continuous g :=
  WeakBilin.continuous_of_continuous_eval (pairing 𝕜 E) h

/-- Hausdorff property of `WeakCompletion 𝕜 E` whenever `𝕜` is Hausdorff. -/
instance instT2Space [T2Space 𝕜] : T2Space (WeakCompletion 𝕜 E) :=
  isEmbedding_coeFn.t2Space

end AlgebraicInstances

section GroupAndUniformInstances

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Additive commutative group structure on `WeakCompletion 𝕜 E`. -/
instance instAddCommGroup : AddCommGroup (WeakCompletion 𝕜 E) :=
  inferInstanceAs (AddCommGroup (WeakBilin (pairing 𝕜 E)))

/-- `WeakCompletion 𝕜 E` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WeakCompletion 𝕜 E) :=
  WeakBilin.instIsTopologicalAddGroup (pairing 𝕜 E)

end GroupAndUniformInstances

section SeminormFamilyDef

variable (𝕜 E : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The family of seminorms `q_φ(Λ) = ‖Λ φ‖` generating the topology `σ((E')*, E')` on
`WeakCompletion 𝕜 E`. -/
def seminormFamily : SeminormFamily 𝕜 (WeakCompletion 𝕜 E) (StrongDual 𝕜 E) :=
  (pairing 𝕜 E).toSeminormFamily

end SeminormFamilyDef

section UniformAndLocallyConvex

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Pointwise evaluation of `WeakCompletion.seminormFamily`. -/
@[simp, grind =]
theorem seminormFamily_apply (φ : StrongDual 𝕜 E) (Λ : WeakCompletion 𝕜 E) :
    seminormFamily 𝕜 E φ Λ = ‖Λ φ‖ := by
  rfl

/-- The topology of `WeakCompletion 𝕜 E` is generated by `WeakCompletion.seminormFamily`. -/
theorem withSeminorms : WithSeminorms (seminormFamily 𝕜 E) :=
  (pairing 𝕜 E).weakBilin_withSeminorms

/-- Real scalar multiplication on `WeakCompletion 𝕜 E` when `𝕜` is a normed `ℝ`-algebra. -/
instance instSMulReal [NormedSpace ℝ 𝕜] [SMulCommClass 𝕜 ℝ 𝕜] :
    SMul ℝ (WeakCompletion 𝕜 E) :=
  inferInstanceAs (SMul ℝ (Module.Dual 𝕜 (StrongDual 𝕜 E)))

/-- Real module structure on `WeakCompletion 𝕜 E` when `𝕜` is a normed `ℝ`-algebra. -/
instance instModuleReal [NormedSpace ℝ 𝕜] [SMulCommClass 𝕜 ℝ 𝕜] :
    Module ℝ (WeakCompletion 𝕜 E) :=
  inferInstanceAs (Module ℝ (Module.Dual 𝕜 (StrongDual 𝕜 E)))

/-- Real-to-`𝕜` scalar tower on `WeakCompletion 𝕜 E` when `𝕜` is a normed `ℝ`-algebra. -/
instance instIsScalarTowerReal [NormedSpace ℝ 𝕜] [SMulCommClass 𝕜 ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 𝕜] : IsScalarTower ℝ 𝕜 (WeakCompletion 𝕜 E) :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E)))

/-- `WeakCompletion 𝕜 E` is locally convex over `ℝ` when `𝕜` is a normed `ℝ`-algebra. -/
instance instLocallyConvexSpace [NormedSpace ℝ 𝕜] [SMulCommClass 𝕜 ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 𝕜] : LocallyConvexSpace ℝ (WeakCompletion 𝕜 E) :=
  (withSeminorms (𝕜 := 𝕜) (E := E)).toLocallyConvexSpace

/-- The uniformity on `WeakCompletion 𝕜 E` induced by the product uniformity on
`StrongDual 𝕜 E → 𝕜`, replacing its induced topology with `WeakCompletion.instTopologicalSpace`
so that the two topologies are definitionally equal. -/
instance instUniformSpace : UniformSpace (WeakCompletion 𝕜 E) :=
  UniformSpace.replaceTopology
    (UniformSpace.comap (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) inferInstance)
    rfl

/-- The coercion `WeakCompletion 𝕜 E → (StrongDual 𝕜 E → 𝕜)` is a uniform embedding. -/
theorem isUniformEmbedding_coeFn :
    IsUniformEmbedding (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) where
  comap_uniformity := rfl
  injective := DFunLike.coe_injective

/-- `WeakCompletion 𝕜 E` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (WeakCompletion 𝕜 E) := by
  let f : WeakCompletion 𝕜 E →+ (StrongDual 𝕜 E → 𝕜) :=
    { toFun := fun Λ φ ↦ Λ φ
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  exact IsUniformAddGroup.comap f

/-- Scalar multiplication by any fixed scalar is uniformly continuous on `WeakCompletion 𝕜 E`. -/
instance instUniformContinuousConstSMul : UniformContinuousConstSMul 𝕜 (WeakCompletion 𝕜 E) :=
  ⟨fun c ↦ isUniformEmbedding_coeFn.isUniformInducing.uniformContinuous_iff.mpr <|
    uniformContinuous_pi.mpr fun φ ↦
      (uniformContinuous_const_smul c).comp <|
        (Pi.uniformContinuous_proj (fun _ : StrongDual 𝕜 E ↦ 𝕜) φ).comp
          isUniformEmbedding_coeFn.uniformContinuous⟩

/-- **Completeness of `(E')*` in the weak topology `σ((E')*, E')`**: when `𝕜` is complete
(e.g. `𝕜 = ℂ` or `ℝ`), `WeakCompletion 𝕜 E` is a complete uniform space, being a closed subspace
of the complete product `StrongDual 𝕜 E → 𝕜`. -/
instance instCompleteSpace [CompleteSpace 𝕜] : CompleteSpace (WeakCompletion 𝕜 E) := by
  rw [completeSpace_iff_isComplete_range isUniformEmbedding_coeFn.isUniformInducing]
  have hrange :
      Set.range (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) =
        Set.range ((↑) : (StrongDual 𝕜 E →ₗ[𝕜] 𝕜) → (StrongDual 𝕜 E → 𝕜)) := rfl
  rw [hrange]
  exact (LinearMap.isClosed_range_coe (StrongDual 𝕜 E) 𝕜 (RingHom.id 𝕜)).isComplete

end UniformAndLocallyConvex

end WeakCompletion

/-! ### Canonical uniformity on `WeakSpace 𝕜 E` -/

namespace WeakCompletion

section WeakSpaceUniformity

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical weak uniformity on `WeakSpace 𝕜 E`, induced by the evaluation map
`x ↦ (φ ↦ φ x) : WeakSpace 𝕜 E → (StrongDual 𝕜 E → 𝕜)`, with underlying topology definitionally
equal to the weak topology on `WeakSpace 𝕜 E`. -/
scoped instance instWeakSpaceUniformSpace : UniformSpace (WeakSpace 𝕜 E) :=
  UniformSpace.replaceTopology
    (UniformSpace.comap
      (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ φ ((toWeakSpace 𝕜 E).symm x))
      inferInstance)
    rfl

/-- `WeakSpace 𝕜 E` is a uniform additive group for its weak uniformity. -/
scoped instance instWeakSpaceIsUniformAddGroup :
    IsUniformAddGroup (WeakSpace 𝕜 E) := by
  let f : WeakSpace 𝕜 E →+ (StrongDual 𝕜 E → 𝕜) :=
    { toFun := fun x φ ↦ φ ((toWeakSpace 𝕜 E).symm x)
      map_zero' := by ext φ; exact map_zero φ
      map_add' := fun x y ↦ by ext φ; exact map_add φ _ _ }
  exact IsUniformAddGroup.comap f

/-- Scalar multiplication by any fixed scalar is uniformly continuous on `WeakSpace 𝕜 E`. -/
scoped instance instWeakSpaceUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (WeakSpace 𝕜 E) :=
  ⟨fun c ↦ by
    have hind : IsUniformInducing
        (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ φ ((toWeakSpace 𝕜 E).symm x)) := ⟨rfl⟩
    refine hind.uniformContinuous_iff.mpr <| uniformContinuous_pi.mpr fun φ ↦ ?_
    change UniformContinuous fun x : WeakSpace 𝕜 E ↦ φ ((toWeakSpace 𝕜 E).symm (c • x))
    have hcomp :
        (fun x : WeakSpace 𝕜 E ↦ φ ((toWeakSpace 𝕜 E).symm (c • x))) =
          fun x ↦ c • φ ((toWeakSpace 𝕜 E).symm x) := by
      ext x
      exact map_smul φ c ((toWeakSpace 𝕜 E).symm x)
    rw [hcomp]
    exact (uniformContinuous_const_smul c).comp <|
      (Pi.uniformContinuous_proj (fun _ : StrongDual 𝕜 E ↦ 𝕜) φ).comp hind.uniformContinuous⟩

end WeakSpaceUniformity

end WeakCompletion

open scoped WeakCompletion

/-! ### Separating dual from Hausdorff local convexity over `RCLike 𝕜` -/

section SeparatingDualRCLike

/-- Every Hausdorff (in fact `T1`) locally convex topological vector space over `𝕜`
(`RCLike 𝕜`, e.g. `ℂ` or `ℝ`) has a separating continuous `𝕜`-dual by the geometric Hahn–Banach
theorem. -/
theorem WeakCompletion.separatingDual_of_locallyConvexSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : SeparatingDual 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨f, hf⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx
  refine ⟨f, fun hfx ↦ ?_⟩
  simp [hfx] at hf

/-- The canonical evaluation pairing `⟨E, E'⟩` of a Hausdorff (`T1`) locally convex space `E` over
`𝕜` (`RCLike 𝕜`) with its continuous dual `E' = StrongDual 𝕜 E` is nondegenerate (so `E` and `E'`
are in duality). -/
theorem WeakCompletion.nondegenerate_topDualPairing_flip {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : (topDualPairing 𝕜 E).flip.Nondegenerate := by
  have := WeakCompletion.separatingDual_of_locallyConvexSpace (𝕜 := 𝕜) (E := E)
  refine ⟨fun x hx ↦ (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := 𝕜) x).mpr hx,
    fun φ hφ ↦ ContinuousLinearMap.ext hφ⟩

/-- The canonical pairing `((E')* × E') → 𝕜` is nondegenerate for any vector space `E` over a
field `𝕜` with a topology (so `(E')*` and `E'` are in duality). -/
theorem WeakCompletion.nondegenerate_pairing {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : (WeakCompletion.pairing 𝕜 E).Nondegenerate := by
  refine ⟨fun Λ hΛ ↦ LinearMap.ext hΛ, fun φ hφ ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x : E, φ x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousLinearMap.ext hall)
  exact hx (hφ { toFun := fun ψ ↦ ψ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })

/-- The initial topology of a locally convex space `E` over `𝕜` (`RCLike 𝕜`) is compatible with
the canonical pairing `(topDualPairing 𝕜 E).flip : E →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜`. -/
theorem WeakCompletion.isCompatibleTopology_initial {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [t : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] : (topDualPairing 𝕜 E).flip.IsCompatibleTopology t := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun φ ↦ ?_⟩
  exact ⟨fun hφ ↦ ⟨⟨φ, hφ⟩, fun _ ↦ rfl⟩,
    fun ⟨ψ, hψ⟩ ↦ (funext hψ : (φ : E → 𝕜) = ψ) ▸ ψ.continuous⟩

/-- By the Mackey–Arens theorem, the initial locally convex topology on `E` sits between the
Mackey topology `τ(E, E')` (finest compatible topology) and the weak topology `σ(E, E')` (coarsest
compatible topology): `τ(E, E') ≤ t_init ≤ σ(E, E')`. -/
theorem WeakCompletion.mackeyTopology_le_initial_le_weakSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [t : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] :
    (topDualPairing 𝕜 E).flip.mackeyTopology ≤ t ∧
      t ≤ (WeakBilin.instTopologicalSpace (topDualPairing 𝕜 E).flip : TopologicalSpace E) := by
  have h := ((topDualPairing 𝕜 E).flip.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
    t).mp (WeakCompletion.isCompatibleTopology_initial (𝕜 := 𝕜) (E := E))
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end SeparatingDualRCLike

/-! ### Canonical evaluation map `ι_E : E → (E')*` -/

namespace WeakCompletion

section EvalMap

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical `𝕜`-linear evaluation map `ι_E : E →ₗ[𝕜] WeakCompletion 𝕜 E`, sending `u : E`
to the linear form `φ ↦ φ u` on `E' = StrongDual 𝕜 E`. -/
def eval : E →ₗ[𝕜] WeakCompletion 𝕜 E where
  toFun u := ofDual
    { toFun := fun φ ↦ φ u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' u v := by ext φ; exact map_add φ u v
  map_smul' c u := by ext φ; exact map_smul φ c u

/-- Pointwise evaluation of `WeakCompletion.eval 𝕜 E u` at `φ : StrongDual 𝕜 E`. -/
@[simp, grind =]
theorem eval_apply (u : E) (φ : StrongDual 𝕜 E) : eval 𝕜 E u φ = φ u := by
  rfl

/-- `ι_E : E → WeakCompletion 𝕜 E` is continuous for the initial topology on `E` and the
`σ((E')*, E')`-topology on `(E')*`. -/
@[fun_prop]
theorem continuous_eval : Continuous (eval 𝕜 E) :=
  continuous_of_continuous_eval fun φ ↦ φ.continuous

/-- The canonical evaluation map `ι_E : E →L[𝕜] WeakCompletion 𝕜 E` bundled as a continuous
linear map from the initial topology on `E` to `σ((E')*, E')`. -/
def evalCLM : E →L[𝕜] WeakCompletion 𝕜 E where
  toLinearMap := eval 𝕜 E
  cont := continuous_eval 𝕜 E

/-- Pointwise evaluation of `WeakCompletion.evalCLM`. -/
@[simp, grind =]
theorem evalCLM_apply (u : E) : evalCLM 𝕜 E u = eval 𝕜 E u := by
  rfl

/-- The canonical evaluation map viewed on the weak space `WeakSpace 𝕜 E →L[𝕜] WeakCompletion 𝕜 E`,
sending `u ∈ (E, σ(E, E'))` to `φ ↦ φ u ∈ ((E')*, σ((E')*, E'))`. -/
def evalWeakCLM : WeakSpace 𝕜 E →L[𝕜] WeakCompletion 𝕜 E where
  toLinearMap := (eval 𝕜 E).comp (toWeakSpace 𝕜 E).symm.toLinearMap
  cont := continuous_of_continuous_eval fun φ ↦
    WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ

/-- Pointwise evaluation of `WeakCompletion.evalWeakCLM`. -/
@[simp, grind =]
theorem evalWeakCLM_apply (u : WeakSpace 𝕜 E) :
    evalWeakCLM 𝕜 E u = eval 𝕜 E ((toWeakSpace 𝕜 E).symm u) := by
  rfl

/-- Evaluation of `evalWeakCLM 𝕜 E (toWeakSpace 𝕜 E u)` recovers `eval 𝕜 E u`. -/
theorem evalWeakCLM_toWeakSpace (u : E) :
    evalWeakCLM 𝕜 E (toWeakSpace 𝕜 E u) = eval 𝕜 E u := by
  rfl

/-- Factorization of `evalCLM` through `toWeakSpaceCLM`:
`evalCLM = evalWeakCLM ∘L toWeakSpaceCLM`. -/
theorem evalWeakCLM_comp_toWeakSpaceCLM :
    (evalWeakCLM 𝕜 E).comp (toWeakSpaceCLM 𝕜 E) = evalCLM 𝕜 E := by
  ext u φ; rfl

end EvalMap

section EvalInjectiveAndEmbedding

variable {𝕜 E : Type*}

/-- Injectivity of `ι_E : E → (E')*` for any space with separating dual. -/
theorem eval_injective_of_separatingDual [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeparatingDual 𝕜 E] : Function.Injective (eval 𝕜 E) := by
  intro u v huv
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).mpr fun φ ↦ by
    simpa only [eval_apply] using DFunLike.congr_fun huv φ

/-- Injectivity of `ι_E : E → (E')*` for any Hausdorff (in fact `T1`) locally convex topological
vector space over `𝕜` (`RCLike 𝕜`, e.g. `ℂ` or `ℝ`), by the Hahn–Banach theorem. -/
theorem eval_injective [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : Function.Injective (eval 𝕜 E) :=
  have := separatingDual_of_locallyConvexSpace (𝕜 := 𝕜) (E := E)
  eval_injective_of_separatingDual

/-- The `σ((E')*, E')`-topology on `(E')*` induces the `σ(E, E')`-topology on `E` via `ι_E`. -/
theorem isInducing_evalWeak [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] :
    IsInducing (evalWeakCLM 𝕜 E) where
  eq_induced := by
    change TopologicalSpace.induced
        (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ φ ((toWeakSpace 𝕜 E).symm x))
        Pi.topologicalSpace =
      TopologicalSpace.induced (evalWeakCLM 𝕜 E)
        (TopologicalSpace.induced
          (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) Pi.topologicalSpace)
    rw [induced_compose]
    rfl

/-- For a space with separating dual, `evalWeakCLM : WeakSpace 𝕜 E →L[𝕜] WeakCompletion 𝕜 E` is a
topological embedding. -/
theorem isEmbedding_evalWeak_of_separatingDual [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [SeparatingDual 𝕜 E] : IsEmbedding (evalWeakCLM 𝕜 E) where
  toIsInducing := isInducing_evalWeak
  injective :=
    (eval_injective_of_separatingDual (𝕜 := 𝕜) (E := E)).comp (toWeakSpace 𝕜 E).symm.injective

/-- For a Hausdorff (`T1`) locally convex space over `𝕜` (`RCLike 𝕜`), `evalWeakCLM` is a
topological embedding of `(E, σ(E, E'))` into `((E')*, σ((E')*, E'))`. -/
theorem isEmbedding_evalWeak [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : IsEmbedding (evalWeakCLM 𝕜 E) :=
  have := separatingDual_of_locallyConvexSpace (𝕜 := 𝕜) (E := E)
  isEmbedding_evalWeak_of_separatingDual

/-- The evaluation map `evalWeakCLM : WeakSpace 𝕜 E →L[𝕜] WeakCompletion 𝕜 E` is always uniform
inducing for the weak uniformities. -/
theorem isUniformInducing_evalWeak [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : IsUniformInducing (evalWeakCLM 𝕜 E) where
  comap_uniformity := by
    change Filter.comap (Prod.map (evalWeakCLM 𝕜 E) (evalWeakCLM 𝕜 E))
        (Filter.comap (Prod.map (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)
          (fun (Λ : WeakCompletion 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)) (𝓤 (StrongDual 𝕜 E → 𝕜))) =
      Filter.comap (Prod.map
        (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ φ ((toWeakSpace 𝕜 E).symm x))
        (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ φ ((toWeakSpace 𝕜 E).symm x)))
        (𝓤 (StrongDual 𝕜 E → 𝕜))
    rw [Filter.comap_comap]
    rfl

/-- For a space with separating dual over a normed field, `evalWeakCLM` is a uniform embedding. -/
theorem isUniformEmbedding_evalWeak_of_separatingDual [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E] :
    IsUniformEmbedding (evalWeakCLM 𝕜 E) where
  toIsUniformInducing := isUniformInducing_evalWeak
  injective :=
    (eval_injective_of_separatingDual (𝕜 := 𝕜) (E := E)).comp (toWeakSpace 𝕜 E).symm.injective

/-- For a Hausdorff (`T1`) locally convex space over `𝕜` (`RCLike 𝕜`), `evalWeakCLM` is a uniform
embedding of `WeakSpace 𝕜 E` into `WeakCompletion 𝕜 E`. -/
theorem isUniformEmbedding_evalWeak [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T1Space E] : IsUniformEmbedding (evalWeakCLM 𝕜 E) :=
  have := separatingDual_of_locallyConvexSpace (𝕜 := 𝕜) (E := E)
  isUniformEmbedding_evalWeak_of_separatingDual

end EvalInjectiveAndEmbedding

/-! ### Functoriality of topological dual and weak completion -/

section Functoriality

variable {𝕜 E₁ E₂ : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜]
  [AddCommMonoid E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommMonoid E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]

/-- The topological transpose `T' : E₂' →ₗ[𝕜] E₁'` of a continuous linear operator
`T : E₁ →L[𝕜] E₂`, sending `φ ∈ E₂'` to `φ ∘L T ∈ E₁'`. -/
def transposeDual (T : E₁ →L[𝕜] E₂) : StrongDual 𝕜 E₂ →ₗ[𝕜] StrongDual 𝕜 E₁ where
  toFun φ := φ.comp T
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Pointwise evaluation of `WeakCompletion.transposeDual`. -/
@[simp, grind =]
theorem transposeDual_apply (T : E₁ →L[𝕜] E₂) (φ : StrongDual 𝕜 E₂) (x : E₁) :
    transposeDual T φ x = φ (T x) := by
  rfl

/-- The topological transpose `T'` is the restriction of the algebraic dual `T*` to the
continuous dual `E₂'`. -/
theorem transposeDual_toLinearMap (T : E₁ →L[𝕜] E₂) (φ : StrongDual 𝕜 E₂) :
    (transposeDual T φ).toLinearMap = T.toLinearMap.dualMap φ.toLinearMap := by
  rfl

/-- Functoriality of `transposeDual` on the identity operator. -/
@[simp]
theorem transposeDual_id :
    transposeDual (ContinuousLinearMap.id 𝕜 E₁) = LinearMap.id := by
  ext φ x; rfl

/-- Contravariant functoriality of `transposeDual` on compositions. -/
theorem transposeDual_comp {E₃ : Type*} [AddCommMonoid E₃] [Module 𝕜 E₃] [TopologicalSpace E₃]
    (S : E₂ →L[𝕜] E₃) (T : E₁ →L[𝕜] E₂) :
    transposeDual (S.comp T) = (transposeDual T).comp (transposeDual S) := by
  ext φ x; rfl

/-- The topological transpose `T'` viewed as a continuous linear map
`WeakDual 𝕜 E₂ →L[𝕜] WeakDual 𝕜 E₁` with respect to the weak-star topologies
`σ(E₂', E₂)` and `σ(E₁', E₁)`. -/
def transposeWeakDual (T : E₁ →L[𝕜] E₂) : WeakDual 𝕜 E₂ →L[𝕜] WeakDual 𝕜 E₁ where
  toLinearMap :=
    StrongDual.toWeakDual.toLinearMap.comp
      ((transposeDual T).comp WeakDual.toStrongDual.toLinearMap)
  cont := WeakDual.continuous_of_continuous_eval fun x ↦ WeakDual.eval_continuous (T x)

/-- Pointwise evaluation of `WeakCompletion.transposeWeakDual`. -/
@[simp, grind =]
theorem transposeWeakDual_apply (T : E₁ →L[𝕜] E₂) (φ : WeakDual 𝕜 E₂) (x : E₁) :
    transposeWeakDual T φ x = φ (T x) := by
  rfl

/-- The algebraic dual `(T')* : (E₁')* → (E₂')*` of the topological dual `T'`, bundled as a
continuous linear map `WeakCompletion 𝕜 E₁ →L[𝕜] WeakCompletion 𝕜 E₂` with respect to
`σ((E₁')*, E₁')` and `σ((E₂')*, E₂')`. -/
def transposeWeakCompletion (T : E₁ →L[𝕜] E₂) :
    WeakCompletion 𝕜 E₁ →L[𝕜] WeakCompletion 𝕜 E₂ where
  toLinearMap :=
    ofDual.toLinearMap.comp ((transposeDual T).dualMap.comp ofDual.symm.toLinearMap)
  cont := continuous_of_continuous_eval fun φ ↦ eval_continuous (transposeDual T φ)

/-- Pointwise evaluation of `WeakCompletion.transposeWeakCompletion`. -/
@[simp, grind =]
theorem transposeWeakCompletion_apply (T : E₁ →L[𝕜] E₂) (Λ : WeakCompletion 𝕜 E₁)
    (φ : StrongDual 𝕜 E₂) :
    transposeWeakCompletion T Λ φ = Λ (transposeDual T φ) := by
  rfl

/-- Functoriality of `transposeWeakCompletion` on the identity operator. -/
@[simp]
theorem transposeWeakCompletion_id :
    transposeWeakCompletion (ContinuousLinearMap.id 𝕜 E₁) = ContinuousLinearMap.id 𝕜 _ := by
  ext Λ φ; rfl

/-- Covariant functoriality of `transposeWeakCompletion` on compositions. -/
theorem transposeWeakCompletion_comp {E₃ : Type*} [AddCommMonoid E₃] [Module 𝕜 E₃]
    [TopologicalSpace E₃] (S : E₂ →L[𝕜] E₃) (T : E₁ →L[𝕜] E₂) :
    transposeWeakCompletion (S.comp T) =
      (transposeWeakCompletion S).comp (transposeWeakCompletion T) := by
  ext Λ φ; rfl

/-- **Naturality square** (commutativity of `(T')* ∘ ι_{E₁} = ι_{E₂} ∘ T`): for every continuous
linear operator `T : E₁ →L[𝕜] E₂`, the diagram linking `ι_{E₁}`, `ι_{E₂}`, `T`, and `(T')*`
commutes. -/
theorem transposeWeakCompletion_comp_evalCLM (T : E₁ →L[𝕜] E₂) :
    (transposeWeakCompletion T).comp (evalCLM 𝕜 E₁) = (evalCLM 𝕜 E₂).comp T := by
  ext u φ; rfl

/-- Pointwise form of the naturality square `(T')* (ι_{E₁}(u)) = ι_{E₂}(T u)`. -/
@[simp, grind =]
theorem transposeWeakCompletion_eval (T : E₁ →L[𝕜] E₂) (u : E₁) :
    transposeWeakCompletion T (eval 𝕜 E₁ u) = eval 𝕜 E₂ (T u) := by
  ext φ; rfl

/-- Naturality square on weak spaces: `(T')* ∘ evalWeakCLM = evalWeakCLM ∘ WeakSpace.map T`. -/
theorem transposeWeakCompletion_comp_evalWeakCLM (T : E₁ →L[𝕜] E₂) :
    (transposeWeakCompletion T).comp (evalWeakCLM 𝕜 E₁) =
      (evalWeakCLM 𝕜 E₂).comp (WeakSpace.map T) := by
  ext u φ; rfl

end Functoriality

/-! ### Density of `ι_E(E)` in `(E')*` and completion isomorphism -/

section DensityAndCompletion

variable {𝕜 E : Type*}

/-- **Weak density of `ι_E(E)` in `(E')*`**: for any vector space `E` over a field `𝕜` equipped
with a topology (e.g. a normed field `𝕜`), the image of `eval 𝕜 E : E → (E')*` is dense in
`WeakCompletion 𝕜 E` for the `σ((E')*, E')`-topology.

The proof uses linear algebra on finite-dimensional subspaces of `E'`: given any finite set
`s ⊆ E'` and `Λ ∈ (E')*`, the evaluation map `E →ₗ[𝕜] (span 𝕜 s →ₗ[𝕜] 𝕜)` is surjective
because `span 𝕜 s` is finite-dimensional and `E` separates elements of `E'`. -/
theorem denseRange_eval [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    DenseRange (eval 𝕜 E) := by
  intro Λ
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [isEmbedding_coeFn.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := hV
  let W : Submodule 𝕜 (StrongDual 𝕜 E) := Submodule.span 𝕜 I
  have hfin : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 hI_fin
  let B : W →ₗ[𝕜] E →ₗ[𝕜] 𝕜 :=
    { toFun := fun w ↦ w.1.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hB_inj : Function.Injective B := by
    intro w₁ w₂ hw
    exact Subtype.ext (ContinuousLinearMap.ext fun x ↦ LinearMap.congr_fun hw x)
  have hB_flip_surj : Function.Surjective B.flip :=
    (@LinearMap.flip_surjective_iff₁ 𝕜 W E _ _ _ _ _ B hfin).mpr hB_inj
  let ΛW : Module.Dual 𝕜 W := (ofDual.symm Λ).comp W.subtype
  obtain ⟨u, hu⟩ := hB_flip_surj ΛW
  refine ⟨eval 𝕜 E u, hVU ?_, mem_range_self u⟩
  refine ht_sub fun φ hφ ↦ ?_
  have hEq : eval 𝕜 E u φ = Λ φ := LinearMap.congr_fun hu ⟨φ, Submodule.subset_span hφ⟩
  dsimp only
  rw [hEq]
  exact mem_of_mem_nhds (ht_nhds φ)

/-- The weak evaluation map `evalWeakCLM 𝕜 E : WeakSpace 𝕜 E →L[𝕜] WeakCompletion 𝕜 E` has dense
range in `WeakCompletion 𝕜 E`. -/
theorem denseRange_evalWeak [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    DenseRange (evalWeakCLM 𝕜 E) := by
  have hrange : Set.range (evalWeakCLM 𝕜 E) = Set.range (eval 𝕜 E) := by
    ext Λ
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨(toWeakSpace 𝕜 E).symm x, hx⟩,
      fun ⟨x, hx⟩ ↦ ⟨toWeakSpace 𝕜 E x, hx⟩⟩
  simpa only [DenseRange, hrange] using denseRange_eval (𝕜 := 𝕜) (E := E)

section CompletionIsomorphism

variable (𝕜 E : Type*) [NormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- `WeakCompletion 𝕜 E` is an `AbstractCompletion` of `WeakSpace 𝕜 E` (for the canonical weak
uniformity on `WeakSpace 𝕜 E`). -/
def abstractCompletion : AbstractCompletion (WeakSpace 𝕜 E) where
  space := WeakCompletion 𝕜 E
  coe := evalWeakCLM 𝕜 E
  uniformStruct := inferInstance
  complete := inferInstance
  separation :=
    @T1Space.t0Space (WeakCompletion 𝕜 E) instUniformSpace.toTopologicalSpace
      (@T2Space.t1Space (WeakCompletion 𝕜 E) instUniformSpace.toTopologicalSpace instT2Space)
  isUniformInducing := isUniformInducing_evalWeak
  dense := denseRange_evalWeak

/-- The uniform equivalence identifying the separated uniform completion
`UniformSpace.Completion (WeakSpace 𝕜 E)` with `WeakCompletion 𝕜 E`. -/
def completionUniformEquiv :
    UniformSpace.Completion (WeakSpace 𝕜 E) ≃ᵤ WeakCompletion 𝕜 E :=
  UniformSpace.Completion.cPkg.compareEquiv (abstractCompletion 𝕜 E)

/-- Action of `completionUniformEquiv` on elements of `WeakSpace 𝕜 E`. -/
@[simp, grind =]
theorem completionUniformEquiv_coe (x : WeakSpace 𝕜 E) :
    completionUniformEquiv 𝕜 E (x : UniformSpace.Completion (WeakSpace 𝕜 E)) = evalWeakCLM 𝕜 E x :=
  UniformSpace.Completion.cPkg.compare_coe (abstractCompletion 𝕜 E) x

/-- Action of `(completionUniformEquiv 𝕜 E).symm` on `eval 𝕜 E u`. -/
@[simp, grind =]
theorem completionUniformEquiv_symm_eval (u : E) :
    (completionUniformEquiv 𝕜 E).symm (eval 𝕜 E u) =
      ((toWeakSpace 𝕜 E u : WeakSpace 𝕜 E) : UniformSpace.Completion (WeakSpace 𝕜 E)) :=
  (abstractCompletion 𝕜 E).compare_coe UniformSpace.Completion.cPkg (toWeakSpace 𝕜 E u)

/-- **Completion Isomorphism Theorem**: the uniform completion of
`WeakSpace 𝕜 E = (E, σ(E, E'))` is isomorphic as a topological `𝕜`-vector space (and uniform
space) to `WeakCompletion 𝕜 E = ((E')*, σ((E')*, E'))`. -/
def completionEquiv :
    UniformSpace.Completion (WeakSpace 𝕜 E) ≃L[𝕜] WeakCompletion 𝕜 E where
  toEquiv := (completionUniformEquiv 𝕜 E).toEquiv
  map_add' x y := by
    have hcont : Continuous (completionUniformEquiv 𝕜 E) :=
      (completionUniformEquiv 𝕜 E).continuous
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq (hcont.comp continuous_add)
        ((hcont.comp continuous_fst).add (hcont.comp continuous_snd))
    | ih a b =>
      change completionUniformEquiv 𝕜 E ((a : UniformSpace.Completion (WeakSpace 𝕜 E)) + b) =
        completionUniformEquiv 𝕜 E a + completionUniformEquiv 𝕜 E b
      rw [← UniformSpace.Completion.coe_add, completionUniformEquiv_coe, completionUniformEquiv_coe,
        completionUniformEquiv_coe, map_add]
  map_smul' c x := by
    have hcont : Continuous (completionUniformEquiv 𝕜 E) :=
      (completionUniformEquiv 𝕜 E).continuous
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (hcont.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp hcont)
    | ih a =>
      change completionUniformEquiv 𝕜 E (c • (a : UniformSpace.Completion (WeakSpace 𝕜 E))) =
        c • completionUniformEquiv 𝕜 E a
      rw [← UniformSpace.Completion.coe_smul, completionUniformEquiv_coe,
        completionUniformEquiv_coe, map_smul]
  continuous_toFun := (completionUniformEquiv 𝕜 E).continuous
  continuous_invFun := (completionUniformEquiv 𝕜 E).symm.continuous

/-- The underlying equivalence of `completionEquiv` agrees with `completionUniformEquiv`. -/
theorem coe_completionEquiv :
    ⇑(completionEquiv 𝕜 E) = ⇑(completionUniformEquiv 𝕜 E) := by
  rfl

/-- `completionEquiv 𝕜 E` is a uniform equivalence. -/
theorem isUniformEmbedding_completionEquiv :
    IsUniformEmbedding (completionEquiv 𝕜 E) := by
  exact (completionUniformEquiv 𝕜 E).isUniformEmbedding

/-- Action of `completionEquiv` on elements of `WeakSpace 𝕜 E`. -/
@[simp, grind =]
theorem completionEquiv_coe (x : WeakSpace 𝕜 E) :
    completionEquiv 𝕜 E (x : UniformSpace.Completion (WeakSpace 𝕜 E)) = evalWeakCLM 𝕜 E x :=
  completionUniformEquiv_coe 𝕜 E x

/-- Action of `(completionEquiv 𝕜 E).symm` on `eval 𝕜 E u`. -/
@[simp, grind =]
theorem completionEquiv_symm_eval (u : E) :
    (completionEquiv 𝕜 E).symm (eval 𝕜 E u) =
      ((toWeakSpace 𝕜 E u : WeakSpace 𝕜 E) : UniformSpace.Completion (WeakSpace 𝕜 E)) :=
  completionUniformEquiv_symm_eval 𝕜 E u

/-- Compatibility of `completionEquiv` with the canonical evaluation `eval 𝕜 E`: on every
`u : E`, `completionEquiv 𝕜 E (toWeakSpace 𝕜 E u) = eval 𝕜 E u`. -/
theorem completionEquiv_toWeakSpace (u : E) :
    completionEquiv 𝕜 E ((toWeakSpace 𝕜 E u : WeakSpace 𝕜 E) :
      UniformSpace.Completion (WeakSpace 𝕜 E)) = eval 𝕜 E u :=
  completionEquiv_coe 𝕜 E (toWeakSpace 𝕜 E u)

end CompletionIsomorphism

end DensityAndCompletion

/-! ### Convex closures and compact convex closures in `(E')*` -/

section ConvexClosures

section CompactClosure

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [T2Space 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- If `closure C` is compact in the initial topology on `E`, then the image `ι_E(closure C)` is
equal to the `σ((E')*, E')`-closure of `ι_E(C)` in `WeakCompletion 𝕜 E`. -/
theorem closure_eval_eq_image_closure_of_isCompact {C : Set E} (hK : IsCompact (closure C)) :
    closure (eval 𝕜 E '' C) = eval 𝕜 E '' closure C := by
  have hclosed_img : IsClosed (eval 𝕜 E '' closure C) := (hK.image (continuous_eval 𝕜 E)).isClosed
  refine Subset.antisymm ?_ ?_
  · exact closure_minimal (image_mono subset_closure) hclosed_img
  · exact (continuous_eval 𝕜 E).continuousOn.image_closure

end CompactClosure

section LocallyConvexClosure

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Mazur's Theorem for convex closures**: if `C ⊆ E` is `ℝ`-convex in a locally convex space
over `𝕜` (`RCLike 𝕜`), then its closure in the initial topology coincides with its closure in
`WeakSpace 𝕜 E = (E, σ(E, E'))`. -/
theorem closure_eq_weakClosure_of_convex {C : Set E} (hC : Convex ℝ C) :
    toWeakSpace 𝕜 E '' closure C = closure (toWeakSpace 𝕜 E '' C) :=
  hC.toWeakSpace_closure 𝕜

/-- **Compact convex closures in the weak completion**: if `C ⊆ E` is convex
and its initial closure is compact in `E`, then its initial closure equals its weak closure in
`WeakSpace 𝕜 E` and its image under `ι_E` equals the `σ((E')*, E')`-closure of `ι_E(C)` in
`WeakCompletion 𝕜 E`. -/
theorem eval_image_closure_and_weakClosure_of_isCompact {C : Set E} (hC : Convex ℝ C)
    (hK : IsCompact (closure C)) :
    toWeakSpace 𝕜 E '' closure C = closure (toWeakSpace 𝕜 E '' C) ∧
      closure (eval 𝕜 E '' C) = eval 𝕜 E '' closure C :=
  ⟨closure_eq_weakClosure_of_convex hC, closure_eval_eq_image_closure_of_isCompact hK⟩

/-- For any `ℝ`-convex set `C ⊆ E`, the preimage under `ι_E` of the `σ((E')*, E')`-closure of
`ι_E(C)` in `(E')*` recovers `closure C` in the initial topology on `E`. -/
theorem preimage_closure_eval_of_convex [T1Space E] {C : Set E} (hC : Convex ℝ C) :
    eval 𝕜 E ⁻¹' closure (eval 𝕜 E '' C) = closure C := by
  have himg : eval 𝕜 E '' C = evalWeakCLM 𝕜 E '' (toWeakSpace 𝕜 E '' C) := by
    rw [image_image]; rfl
  have hind := (isEmbedding_evalWeak (𝕜 := 𝕜) (E := E)).isInducing.closure_eq_preimage_closure_image
    (s := toWeakSpace 𝕜 E '' C)
  have hpre : eval 𝕜 E ⁻¹' closure (eval 𝕜 E '' C) =
      toWeakSpace 𝕜 E ⁻¹'
        (evalWeakCLM 𝕜 E ⁻¹' closure (evalWeakCLM 𝕜 E '' (toWeakSpace 𝕜 E '' C))) := by
    rw [himg]; rfl
  rw [hpre, ← hind, ← hC.toWeakSpace_closure 𝕜, (toWeakSpace 𝕜 E).injective.preimage_image]

end LocallyConvexClosure

end ConvexClosures

/-! ### Factorization through the isometric bidual for normed spaces -/

section NormedFactorization

section SeminormedBidualMap

variable (𝕜 E : Type*) [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Canonical forgetful `𝕜`-linear map `StrongDual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] WeakCompletion 𝕜 E`,
forgetting continuity of a functional on `E'` and viewing it in `(E')*`. -/
def strongBidualToWeakCompletion : StrongDual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] WeakCompletion 𝕜 E where
  toFun Φ := ofDual Φ.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Bundled continuous linear inclusion `E'' →L[𝕜] WeakCompletion 𝕜 E`. -/
def strongBidualToWeakCompletionCLM : StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] WeakCompletion 𝕜 E where
  toLinearMap := strongBidualToWeakCompletion 𝕜 E
  cont := continuous_of_continuous_eval fun φ ↦ (ContinuousLinearMap.apply 𝕜 𝕜 φ).continuous

end SeminormedBidualMap

section SeminormedBidualProps

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Pointwise evaluation of `WeakCompletion.strongBidualToWeakCompletion`. -/
@[simp, grind =]
theorem strongBidualToWeakCompletion_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 E))
    (φ : StrongDual 𝕜 E) :
    strongBidualToWeakCompletion 𝕜 E Φ φ = Φ φ := by
  rfl

/-- `strongBidualToWeakCompletion 𝕜 E` is injective. -/
theorem strongBidualToWeakCompletion_injective :
    Function.Injective (strongBidualToWeakCompletion 𝕜 E) := fun _ _ h ↦
  ContinuousLinearMap.ext fun φ ↦ DFunLike.congr_fun h φ

/-- `strongBidualToWeakCompletion 𝕜 E` is continuous from the dual-norm topology on `E''` to
`σ((E')*, E')` on `(E')*`. -/
@[fun_prop]
theorem continuous_strongBidualToWeakCompletion :
    Continuous (strongBidualToWeakCompletion 𝕜 E) :=
  continuous_of_continuous_eval fun φ ↦ (ContinuousLinearMap.apply 𝕜 𝕜 φ).continuous

/-- Pointwise evaluation of `strongBidualToWeakCompletionCLM`. -/
@[simp, grind =]
theorem strongBidualToWeakCompletionCLM_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 E)) :
    strongBidualToWeakCompletionCLM 𝕜 E Φ = strongBidualToWeakCompletion 𝕜 E Φ := by
  rfl

/-- **Factorization through the isometric bidual**: for any seminormed space
`E` over `𝕜` (`RCLike 𝕜`), the evaluation map `ι_E : E → (E')*` factors as
`strongBidualToWeakCompletion 𝕜 E ∘ c_E`, where `c_E = NormedSpace.inclusionInDoubleDualLi 𝕜` is
the canonical linear isometry `E →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
theorem strongBidualToWeakCompletion_comp_inclusionInDoubleDual :
    (strongBidualToWeakCompletionCLM 𝕜 E).comp (NormedSpace.inclusionInDoubleDual 𝕜 E) =
      evalCLM 𝕜 E := by
  ext u φ; rfl

/-- Pointwise factorization of `eval 𝕜 E` through the linear isometry
`NormedSpace.inclusionInDoubleDualLi 𝕜 : E →ₗᵢ[𝕜] E''`. -/
@[simp, grind =]
theorem strongBidualToWeakCompletion_inclusionInDoubleDualLi (u : E) :
    strongBidualToWeakCompletion 𝕜 E (NormedSpace.inclusionInDoubleDualLi 𝕜 u) = eval 𝕜 E u := by
  rfl

/-- Isometric bidual factorization: `c_E : E →ₗᵢ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` is a
linear isometry (hence an isometric embedding `Isometry c_E`) and `ι_E` factors linearly and
continuously through `c_E`. -/
theorem eval_factors_through_isometric_bidual :
    Isometry (NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := E)) ∧
      (∀ u : E, strongBidualToWeakCompletion 𝕜 E
        (NormedSpace.inclusionInDoubleDualLi 𝕜 u) = eval 𝕜 E u) := by
  exact ⟨(NormedSpace.inclusionInDoubleDualLi (𝕜 := 𝕜) (E := E)).isometry, fun _ ↦ rfl⟩

/-- The strong-dual topology `β(E', E)` of uniform convergence on von Neumann bounded subsets of
`E` coincides with the dual-norm topology on `StrongDual 𝕜 E`, and equally with uniform convergence
on weakly bounded subsets of `E`. -/
theorem dualNormTopology_eq_strongDualTopology :
    (inferInstance : TopologicalSpace (StrongDual 𝕜 E)) =
      (inferInstance : TopologicalSpace
        (UniformConvergenceCLM (RingHom.id 𝕜) (E := E) 𝕜
          {S : Set E | Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' S)})) := by
  have hset : {S : Set E | Bornology.IsVonNBounded 𝕜 S} =
      {S : Set E | Bornology.IsVonNBounded 𝕜 (toWeakSpace 𝕜 E '' S)} := by
    ext S
    simp only [Set.mem_ofPred_eq, TauCeti.NormedSpace.isVonNBounded_toWeakSpace_iff 𝕜,
      NormedSpace.isVonNBounded_iff 𝕜]
  change (inferInstance : TopologicalSpace
      (UniformConvergenceCLM (RingHom.id 𝕜) (E := E) 𝕜
        {S : Set E | Bornology.IsVonNBounded 𝕜 S})) = _
  rw [hset]

/-- The strong dual of a normed space `E` is canonically isometrically isomorphic to the strong
dual of its Banach completion `UniformSpace.Completion E` (via `ContinuousLinearMap.fromCompletion`
and precomposition with `UniformSpace.Completion.toComplL`). -/
def strongDualCompletionEquiv :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 (UniformSpace.Completion E) where
  toFun φ := φ.fromCompletion
  invFun ψ := ψ.comp UniformSpace.Completion.toComplL
  map_add' φ₁ φ₂ := by
    refine ContinuousLinearMap.fromCompletion_unique _ _ fun x ↦ ?_
    simp
  map_smul' c φ := by
    refine ContinuousLinearMap.fromCompletion_unique _ _ fun x ↦ ?_
    simp
  left_inv φ := by ext x; simp
  right_inv ψ := by
    refine (ContinuousLinearMap.fromCompletion_unique _ ψ fun x ↦ ?_)
    simp
  norm_map' φ := by
    change ‖φ.fromCompletion‖ = ‖φ‖
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun x ↦ ?_
      induction x using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le φ.fromCompletion.continuous.norm
          (continuous_const.mul continuous_norm)
      | ih a =>
        simpa only [ContinuousLinearMap.fromCompletion_apply_coe,
          UniformSpace.Completion.norm_coe] using φ.le_opNorm a
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ.fromCompletion) fun a ↦ ?_
      simpa only [ContinuousLinearMap.fromCompletion_apply_coe,
        UniformSpace.Completion.norm_coe] using φ.fromCompletion.le_opNorm (a : _)

/-- Pointwise action of `strongDualCompletionEquiv` on elements of `E`. -/
@[simp, grind =]
theorem strongDualCompletionEquiv_apply_coe (φ : StrongDual 𝕜 E) (x : E) :
    strongDualCompletionEquiv φ (x : UniformSpace.Completion E) = φ x := by
  exact ContinuousLinearMap.fromCompletion_apply_coe φ x

/-- Pointwise action of `(strongDualCompletionEquiv).symm`. -/
@[simp, grind =]
theorem strongDualCompletionEquiv_symm_apply (ψ : StrongDual 𝕜 (UniformSpace.Completion E))
    (x : E) :
    strongDualCompletionEquiv.symm ψ x = ψ (x : UniformSpace.Completion E) := by
  rfl

end SeminormedBidualProps

end NormedFactorization

/-! ### Intended-domain non-vacuity and concrete witness -/

section Witness

/-- Concrete intended-domain non-vacuity witness on the complex Hilbert space
`E = EuclideanSpace ℂ (Fin 2)`: `eval ℂ E` is injective with dense range, `WeakCompletion ℂ E` is
complete and Hausdorff, `completionEquiv ℂ E` is a continuous linear equivalence between the
uniform completion of `WeakSpace ℂ E` and `WeakCompletion ℂ E`, and `eval ℂ E` factors through
the linear isometry `NormedSpace.inclusionInDoubleDualLi ℂ`. -/
private theorem euclideanFinTwo_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    Nontrivial E ∧
      Function.Injective (eval ℂ E) ∧
      IsEmbedding (evalWeakCLM ℂ E) ∧
      DenseRange (eval ℂ E) ∧
      Isometry (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℂ) (E := E)) ∧
      (∀ u : E, strongBidualToWeakCompletion ℂ E
        (NormedSpace.inclusionInDoubleDualLi ℂ u) = eval ℂ E u) := by
  intro E
  exact ⟨inferInstance, eval_injective, isEmbedding_evalWeak, denseRange_eval,
    (eval_factors_through_isometric_bidual (𝕜 := ℂ) (E := E)).1,
    (eval_factors_through_isometric_bidual (𝕜 := ℂ) (E := E)).2⟩

/-- Infinite-dimensional non-normable locally convex Fréchet witness on the complex sequence space
`E = ℕ → ℂ` (product topology): `E` and `E'` are in nondegenerate duality, `eval ℂ E` is an
injective dense-range weak embedding into the complete Hausdorff locally convex space
`WeakCompletion ℂ E`, the initial topology sits between `τ(E, E')` and `σ(E, E')`, and the
completion of `WeakSpace ℂ E` is isomorphic to `WeakCompletion ℂ E`. -/
private theorem natSeqComplex_witness :
    let E := ℕ → ℂ
    Nontrivial E ∧
      (topDualPairing ℂ E).flip.Nondegenerate ∧
      Function.Injective (eval ℂ E) ∧
      IsEmbedding (evalWeakCLM ℂ E) ∧
      DenseRange (eval ℂ E) ∧
      ((topDualPairing ℂ E).flip.mackeyTopology ≤
          (inferInstance : TopologicalSpace E) ∧
        (inferInstance : TopologicalSpace E) ≤
          (WeakBilin.instTopologicalSpace (topDualPairing ℂ E).flip : TopologicalSpace E)) := by
  intro E
  exact ⟨inferInstance, nondegenerate_topDualPairing_flip, eval_injective, isEmbedding_evalWeak,
    denseRange_eval, mackeyTopology_le_initial_le_weakSpace⟩

end Witness

end WeakCompletion

end PaperLib

end

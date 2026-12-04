/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.UniformSpace.Pi

/-!
# Weak Algebraic Bidual of a Topological Vector Space

Given a topological vector space `E` over a scalar field `𝕜`, the algebraic dual `(E')*` of the
continuous dual `E' = StrongDual 𝕜 E` carries the weak topology `σ((E')*, E')` of pointwise
convergence on `E'`. This module defines `WeakAlgebraicBidual 𝕜 E` on Mathlib's `WeakBilin`
infrastructure, equips it with its compatible uniformity and completeness, and constructs the
canonical evaluation embedding `ι_E : E →L[𝕜] WeakAlgebraicBidual 𝕜 E` together with its density
(weak completion property) and continuous linear extension to `UniformSpace.Completion E`.

## Main declarations

- `weakBidualPairing`: the canonical bilinear pairing
  `Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜` given by evaluation
  (`LinearMap.id`).
- `WeakAlgebraicBidual`: the algebraic dual `(E')*` of `StrongDual 𝕜 E` endowed with the weak
  topology `σ((E')*, E')`, together with `FunLike`, `LinearMapClass`, `AddCommGroup`, `Module`,
  `IsScalarTower`, `IsTopologicalAddGroup`, `ContinuousSMul`, `T2Space`, `LocallyConvexSpace ℝ`,
  `UniformSpace`, `IsUniformAddGroup`, `UniformContinuousConstSMul`, and `CompleteSpace` instances.
- `WeakAlgebraicBidual.ext`, `WeakAlgebraicBidual.eval_continuous`,
  `WeakAlgebraicBidual.continuous_iff_forall_eval`,
  `WeakAlgebraicBidual.continuousAt_iff_forall_eval`,
  `WeakAlgebraicBidual.continuousOn_iff_forall_eval`,
  `WeakAlgebraicBidual.tendsto_iff_forall_eval`,
  `WeakAlgebraicBidual.isEmbedding_coeFn`, `WeakAlgebraicBidual.isUniformEmbedding_coeFn`,
  `WeakAlgebraicBidual.isClosed_range_coeFn`.
- `WeakAlgebraicBidual.separatingDual_of_locallyConvex`: every `T1` locally convex space over an
  `RCLike` field has separating continuous dual.
- `WeakAlgebraicBidual.canonicalEval`: the canonical continuous linear evaluation map
  `ι_E : E →L[𝕜] WeakAlgebraicBidual 𝕜 E`, its injectivity (`canonicalEval_injective`), weak-space
  factorization (`canonicalEvalWeakSpace`, `isEmbedding_canonicalEvalWeakSpace`), density
  (`denseRange_canonicalEval`, `denseRange_canonicalEvalWeakSpace`), and continuous extension to
  the uniform completion (`canonicalEvalCompletion`, `canonicalEvalCompletion_coe`).
- `WeakAlgebraicBidual.complex_canonicalEval_injective_and_denseRange`: concrete non-vacuity
  witness on `ℂ`.

## Source correspondence

Foundational locally convex duality infrastructure supporting the weak completion `(E')*` with
topology `σ((E')*, E')` and the canonical evaluation map `ι_E : E → (E')*` and its extension
`Ê → (E')*`.
-/

@[expose] public section

open Filter Set Topology UniformSpace

section Pairing

/-- The canonical evaluation pairing between the algebraic dual `(E')*` of `StrongDual 𝕜 E` and
`StrongDual 𝕜 E`. -/
def weakBidualPairing (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] :
    Module.Dual 𝕜 (StrongDual 𝕜 E) →ₗ[𝕜] StrongDual 𝕜 E →ₗ[𝕜] 𝕜 :=
  LinearMap.id

@[simp]
theorem weakBidualPairing_apply {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜]
    [ContinuousAdd 𝕜] [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [TopologicalSpace E] (Λ : Module.Dual 𝕜 (StrongDual 𝕜 E)) (φ : StrongDual 𝕜 E) :
    weakBidualPairing 𝕜 E Λ φ = Λ φ :=
  rfl

end Pairing

/-- The algebraic dual `(E')*` of the continuous dual `E' = StrongDual 𝕜 E`, endowed with the weak
topology `σ((E')*, E')` of pointwise convergence on `E'`. -/
def WeakAlgebraicBidual (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] :=
  WeakBilin (weakBidualPairing 𝕜 E)
deriving TopologicalSpace, Inhabited, FunLike, LinearMapClass

namespace WeakAlgebraicBidual

section Semiring

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- Equivalence between `WeakAlgebraicBidual 𝕜 E` and `Module.Dual 𝕜 (StrongDual 𝕜 E)`. -/
def toDual : WeakAlgebraicBidual 𝕜 E ≃ Module.Dual 𝕜 (StrongDual 𝕜 E) :=
  Equiv.refl _

instance instAddCommMonoid : AddCommMonoid (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| AddCommMonoid (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instContinuousAdd : ContinuousAdd (WeakAlgebraicBidual 𝕜 E) :=
  WeakBilin.instContinuousAdd (weakBidualPairing 𝕜 E)

instance instSMul (M : Type*) [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜] :
    SMul M (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| SMul M (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instMulAction (M : Type*) [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜] :
    MulAction M (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| MulAction M (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instDistribMulAction (M : Type*) [Monoid M] [DistribMulAction M 𝕜]
    [SMulCommClass 𝕜 M 𝕜] : DistribMulAction M (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| DistribMulAction M (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance (priority := 950) instModule' (R : Type*) [Semiring R] [Module R 𝕜]
    [SMulCommClass 𝕜 R 𝕜] : Module R (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| Module R (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instModule : Module 𝕜 (WeakAlgebraicBidual 𝕜 E) :=
  inferInstance

instance instIsScalarTower (R S : Type*) [Monoid R] [Monoid S] [SMul R S]
    [DistribMulAction R 𝕜] [DistribMulAction S 𝕜] [SMulCommClass 𝕜 R 𝕜] [SMulCommClass 𝕜 S 𝕜]
    [IsScalarTower R S 𝕜] :
    IsScalarTower R S (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| IsScalarTower R S (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instContinuousConstSMul (M : Type*) [Monoid M] [DistribMulAction M 𝕜]
    [SMulCommClass 𝕜 M 𝕜] [ContinuousConstSMul M 𝕜] :
    ContinuousConstSMul M (WeakAlgebraicBidual 𝕜 E) :=
  ⟨fun m ↦ continuous_induced_rng.2 <|
    (WeakBilin.coeFn_continuous (weakBidualPairing 𝕜 E)).const_smul m⟩

instance instContinuousSMul (M : Type*) [Monoid M] [DistribMulAction M 𝕜]
    [SMulCommClass 𝕜 M 𝕜] [TopologicalSpace M] [ContinuousSMul M 𝕜] :
    ContinuousSMul M (WeakAlgebraicBidual 𝕜 E) :=
  ⟨continuous_induced_rng.2 <|
    continuous_fst.smul ((WeakBilin.coeFn_continuous (weakBidualPairing 𝕜 E)).comp continuous_snd)⟩

@[ext]
theorem ext {Λ₁ Λ₂ : WeakAlgebraicBidual 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Λ₁ φ = Λ₂ φ) :
    Λ₁ = Λ₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem zero_apply (φ : StrongDual 𝕜 E) : (0 : WeakAlgebraicBidual 𝕜 E) φ = 0 :=
  rfl

@[simp]
theorem add_apply (Λ₁ Λ₂ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (Λ₁ + Λ₂) φ = Λ₁ φ + Λ₂ φ :=
  rfl

@[simp]
theorem smul_apply {M : Type*} [Monoid M] [DistribMulAction M 𝕜] [SMulCommClass 𝕜 M 𝕜]
    (c : M) (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (c • Λ) φ = c • Λ φ :=
  rfl

@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → WeakAlgebraicBidual 𝕜 E)
    (φ : StrongDual 𝕜 E) :
    (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The coercion `(fun Λ φ ↦ Λ φ) : WeakAlgebraicBidual 𝕜 E → (StrongDual 𝕜 E → 𝕜)` is
continuous. -/
theorem coeFn_continuous :
    Continuous (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) :=
  WeakBilin.coeFn_continuous (weakBidualPairing 𝕜 E)

/-- Evaluation at a continuous linear functional `φ ∈ E'` is continuous on `(E')*` for the
`σ((E')*, E')`-topology. -/
@[fun_prop]
theorem eval_continuous (φ : StrongDual 𝕜 E) :
    Continuous (fun Λ : WeakAlgebraicBidual 𝕜 E ↦ Λ φ) :=
  WeakBilin.eval_continuous (weakBidualPairing 𝕜 E) φ

/-- A map into `WeakAlgebraicBidual 𝕜 E` is continuous if all of its pointwise evaluations on
`StrongDual 𝕜 E` are continuous. -/
theorem continuous_of_continuous_eval {α : Type*} [TopologicalSpace α]
    {g : α → WeakAlgebraicBidual 𝕜 E} (h : ∀ φ : StrongDual 𝕜 E, Continuous (fun a ↦ g a φ)) :
    Continuous g :=
  WeakBilin.continuous_of_continuous_eval (weakBidualPairing 𝕜 E) h

/-- Continuity into `WeakAlgebraicBidual 𝕜 E` is equivalent to continuity of all evaluations on
`StrongDual 𝕜 E`. -/
theorem continuous_iff_forall_eval {α : Type*} [TopologicalSpace α]
    {g : α → WeakAlgebraicBidual 𝕜 E} :
    Continuous g ↔ ∀ φ : StrongDual 𝕜 E, Continuous (fun a ↦ g a φ) :=
  ⟨fun hg φ ↦ (eval_continuous φ).comp hg, continuous_of_continuous_eval⟩

/-- Pointwise evaluation embeds `WeakAlgebraicBidual 𝕜 E` topologically into
`StrongDual 𝕜 E → 𝕜`. -/
theorem isEmbedding_coeFn :
    Topology.IsEmbedding (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) :=
  WeakBilin.isEmbedding (B := weakBidualPairing 𝕜 E) Function.injective_id

/-- Convergence in `WeakAlgebraicBidual 𝕜 E` is equivalent to pointwise convergence on
`StrongDual 𝕜 E`. -/
theorem tendsto_iff_forall_eval {α : Type*} {l : Filter α} {g : α → WeakAlgebraicBidual 𝕜 E}
    {Λ : WeakAlgebraicBidual 𝕜 E} :
    Tendsto g l (𝓝 Λ) ↔ ∀ φ : StrongDual 𝕜 E, Tendsto (fun a ↦ g a φ) l (𝓝 (Λ φ)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto (weakBidualPairing 𝕜 E) Function.injective_id

/-- Continuity at a point `x` into `WeakAlgebraicBidual 𝕜 E` is equivalent to continuity at `x`
of all evaluations on `StrongDual 𝕜 E`. -/
theorem continuousAt_iff_forall_eval {α : Type*} [TopologicalSpace α]
    {g : α → WeakAlgebraicBidual 𝕜 E} {x : α} :
    ContinuousAt g x ↔ ∀ φ : StrongDual 𝕜 E, ContinuousAt (fun a ↦ g a φ) x :=
  tendsto_iff_forall_eval

/-- Continuity on a set `s` into `WeakAlgebraicBidual 𝕜 E` is equivalent to continuity on `s` of
all evaluations on `StrongDual 𝕜 E`. -/
theorem continuousOn_iff_forall_eval {α : Type*} [TopologicalSpace α]
    {g : α → WeakAlgebraicBidual 𝕜 E} {s : Set α} :
    ContinuousOn g s ↔ ∀ φ : StrongDual 𝕜 E, ContinuousOn (fun a ↦ g a φ) s := by
  simp only [ContinuousOn, ContinuousWithinAt, tendsto_iff_forall_eval]
  exact ⟨fun h φ x hx ↦ h x hx φ, fun h x hx φ ↦ h φ x hx⟩

instance instT2Space [T2Space 𝕜] : T2Space (WeakAlgebraicBidual 𝕜 E) :=
  isEmbedding_coeFn.t2Space

end Semiring

section Ring

variable {𝕜 E : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

instance instAddCommGroup : AddCommGroup (WeakAlgebraicBidual 𝕜 E) :=
  inferInstanceAs <| AddCommGroup (Module.Dual 𝕜 (StrongDual 𝕜 E))

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (WeakAlgebraicBidual 𝕜 E) :=
  WeakBilin.instIsTopologicalAddGroup (weakBidualPairing 𝕜 E)

@[simp]
theorem neg_apply (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) : (-Λ) φ = -Λ φ :=
  rfl

@[simp]
theorem sub_apply (Λ₁ Λ₂ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) :
    (Λ₁ - Λ₂) φ = Λ₁ φ - Λ₂ φ :=
  rfl

end Ring

section LocallyConvex

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedSpace ℝ 𝕜] [SMulCommClass 𝕜 ℝ 𝕜]
  [IsScalarTower ℝ 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (WeakAlgebraicBidual 𝕜 E) := by
  have : IsScalarTower ℝ 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E)) :=
    ⟨fun r c Λ ↦ by ext φ; exact smul_mul_assoc r c (Λ φ)⟩
  exact WeakBilin.locallyConvexSpace (B := weakBidualPairing 𝕜 E)

end LocallyConvex

section UniformComplete

variable {𝕜 E : Type*} [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The weak uniformity on `WeakAlgebraicBidual 𝕜 E`, pulled back from the product uniformity on
`StrongDual 𝕜 E → 𝕜`. Its induced topology is explicitly replaced with the weak topology
`σ((E')*, E')` so there is no topology diamond. -/
instance instUniformSpace : UniformSpace (WeakAlgebraicBidual 𝕜 E) :=
  (UniformSpace.comap (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)
    (Pi.uniformSpace fun _ : StrongDual 𝕜 E ↦ 𝕜)).replaceTopology rfl

/-- The evaluation map into `StrongDual 𝕜 E → 𝕜` is a uniform embedding. -/
theorem isUniformEmbedding_coeFn :
    IsUniformEmbedding (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) where
  comap_uniformity := rfl
  injective := DFunLike.coe_injective

instance instIsUniformAddGroup : IsUniformAddGroup (WeakAlgebraicBidual 𝕜 E) :=
  isUniformEmbedding_coeFn.isUniformInducing.isUniformAddGroup
    (AddMonoidHom.mk' (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)
      fun _ _ ↦ rfl)

instance instUniformContinuousConstSMul (M : Type*) [Monoid M] [DistribMulAction M 𝕜]
    [SMulCommClass 𝕜 M 𝕜] [UniformContinuousConstSMul M 𝕜] :
    UniformContinuousConstSMul M (WeakAlgebraicBidual 𝕜 E) := by
  refine ⟨fun c ↦ ?_⟩
  rw [isUniformEmbedding_coeFn.isUniformInducing.uniformContinuous_iff]
  have hpi : UniformContinuous (fun f : StrongDual 𝕜 E → 𝕜 ↦ c • f) :=
    uniformContinuous_pi.2 fun φ ↦
      (uniformContinuous_const_smul c).comp (Pi.uniformContinuous_proj (fun _ ↦ 𝕜) φ)
  exact hpi.comp isUniformEmbedding_coeFn.uniformContinuous

/-- The image of `WeakAlgebraicBidual 𝕜 E` in `StrongDual 𝕜 E → 𝕜` is closed whenever `𝕜` is
Hausdorff, as it is cut out by the closed linearity equations. -/
theorem isClosed_range_coeFn [T2Space 𝕜] :
    IsClosed (Set.range (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)) := by
  have hrange :
      Set.range (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) =
        (⋂ (φ : StrongDual 𝕜 E) (ψ : StrongDual 𝕜 E),
            {g : StrongDual 𝕜 E → 𝕜 | g (φ + ψ) = g φ + g ψ}) ∩
        (⋂ (c : 𝕜) (φ : StrongDual 𝕜 E),
            {g : StrongDual 𝕜 E → 𝕜 | g (c • φ) = c • g φ}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨Λ, rfl⟩
      exact ⟨fun φ ψ ↦ Λ.map_add φ ψ, fun c φ ↦ Λ.map_smul c φ⟩
    · rintro ⟨hadd, hsmul⟩
      refine ⟨(LinearMap.mk (AddHom.mk g hadd) hsmul : WeakAlgebraicBidual 𝕜 E), rfl⟩
  rw [hrange]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun φ ↦ isClosed_iInter fun ψ ↦ ?_
    exact isClosed_eq (continuous_apply (φ + ψ))
      ((continuous_apply φ).add (continuous_apply ψ))
  · refine isClosed_iInter fun c ↦ isClosed_iInter fun φ ↦ ?_
    exact isClosed_eq (continuous_apply (c • φ))
      ((continuous_apply φ).const_smul c)

/-- `(E')*` endowed with the `σ((E')*, E')`-uniformity is complete whenever the scalar field `𝕜`
is complete and Hausdorff. -/
instance instCompleteSpace [CompleteSpace 𝕜] [T2Space 𝕜] :
    CompleteSpace (WeakAlgebraicBidual 𝕜 E) := by
  have hclosed : IsClosed
      (Set.range (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)) :=
    isClosed_range_coeFn
  have hcomp : IsComplete
      (Set.range (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ)) :=
    hclosed.isComplete
  exact (completeSpace_iff_isComplete_range isUniformEmbedding_coeFn.isUniformInducing).2 hcomp

end UniformComplete

section Separating

/-- Every `T1` real locally convex space over an `RCLike` field `𝕜` has separating continuous
`𝕜`-dual, by the complex/real geometric Hahn–Banach theorem. -/
theorem separatingDual_of_locallyConvex {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E] :
    SeparatingDual 𝕜 E := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := 𝕜) hx.symm
  refine ⟨φ, fun h0 ↦ ?_⟩
  simp [h0] at hφ

end Separating

section CanonicalEval

variable (𝕜 E : Type*) [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- The canonical evaluation map `ι_E : E →L[𝕜] WeakAlgebraicBidual 𝕜 E`, sending `x ∈ E` to
the linear functional `φ ↦ φ x` on `StrongDual 𝕜 E`. -/
def canonicalEval : E →L[𝕜] WeakAlgebraicBidual 𝕜 E where
  toLinearMap :=
    { toFun := fun x ↦
        ({ toFun := fun φ : StrongDual 𝕜 E ↦ φ x
           map_add' := fun _ _ ↦ rfl
           map_smul' := fun _ _ ↦ rfl } : Module.Dual 𝕜 (StrongDual 𝕜 E))
      map_add' := fun x y ↦ by
        ext φ
        exact map_add φ x y
      map_smul' := fun c x ↦ by
        ext φ
        exact map_smul φ c x }
  cont := continuous_of_continuous_eval fun φ ↦ φ.continuous

/-- Definitional characterization of `canonicalEval`. -/
theorem canonicalEval_def (x : E) (φ : StrongDual 𝕜 E) :
    canonicalEval 𝕜 E x φ = φ x :=
  rfl

@[simp]
theorem canonicalEval_apply (x : E) (φ : StrongDual 𝕜 E) :
    canonicalEval 𝕜 E x φ = φ x :=
  rfl

/-- The canonical evaluation map viewed on `WeakSpace 𝕜 E`, where it is continuous for the
`σ(E, E')` and `σ((E')*, E')` topologies. -/
noncomputable def canonicalEvalWeakSpace : WeakSpace 𝕜 E →L[𝕜] WeakAlgebraicBidual 𝕜 E where
  toLinearMap := (canonicalEval 𝕜 E).toLinearMap.comp (toWeakSpace 𝕜 E).symm.toLinearMap
  cont := continuous_of_continuous_eval fun φ ↦
    WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ

/-- Definitional characterization of `canonicalEvalWeakSpace`. -/
theorem canonicalEvalWeakSpace_def (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) :
    canonicalEvalWeakSpace 𝕜 E x φ = φ ((toWeakSpace 𝕜 E).symm x) :=
  rfl

@[simp]
theorem canonicalEvalWeakSpace_apply (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) :
    canonicalEvalWeakSpace 𝕜 E x φ = φ ((toWeakSpace 𝕜 E).symm x) :=
  rfl

end CanonicalEval

section CanonicalEvalProps

variable {𝕜 E : Type*}

/-- If `E` has separating continuous dual, then `canonicalEval 𝕜 E` is injective. -/
theorem canonicalEval_injective [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E] :
    Function.Injective (canonicalEval 𝕜 E) := by
  intro x y hxy
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
  intro φ
  exact congrArg (fun Λ : WeakAlgebraicBidual 𝕜 E ↦ Λ φ) hxy

/-- On a `T1` locally convex space over an `RCLike` field, `canonicalEval 𝕜 E` is injective. -/
theorem canonicalEval_injective_of_locallyConvex [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T1Space E] :
    Function.Injective (canonicalEval 𝕜 E) := by
  have : SeparatingDual 𝕜 E := separatingDual_of_locallyConvex
  exact canonicalEval_injective

/-- When `E` has separating continuous dual, `canonicalEvalWeakSpace 𝕜 E` is a topological
embedding of `WeakSpace 𝕜 E` into `WeakAlgebraicBidual 𝕜 E`. -/
theorem isEmbedding_canonicalEvalWeakSpace [CommRing 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
    [ContinuousSMul 𝕜 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E] :
    Topology.IsEmbedding (canonicalEvalWeakSpace 𝕜 E) := by
  have hcomp :
      (fun (Λ : WeakAlgebraicBidual 𝕜 E) (φ : StrongDual 𝕜 E) ↦ Λ φ) ∘
          canonicalEvalWeakSpace 𝕜 E =
        fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦
          (topDualPairing 𝕜 E).flip x φ := by
    funext x φ
    rfl
  have hemb_weak :
      Topology.IsEmbedding
        (fun (x : WeakSpace 𝕜 E) (φ : StrongDual 𝕜 E) ↦ (topDualPairing 𝕜 E).flip x φ) := by
    refine WeakBilin.isEmbedding (B := (topDualPairing 𝕜 E).flip) ?_
    intro x y hxy
    rw [SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)]
    intro φ
    exact congrArg (fun f : StrongDual 𝕜 E →ₗ[𝕜] 𝕜 ↦ f φ) hxy
  exact Topology.IsEmbedding.of_comp (canonicalEvalWeakSpace 𝕜 E).continuous
    coeFn_continuous (hcomp ▸ hemb_weak)

/-- The canonical image of `E` is dense in `WeakAlgebraicBidual 𝕜 E` for the weak topology
`σ((E')*, E')` whenever `𝕜` is `RCLike`, identifying `(E')*` with the weak completion of `E`. -/
theorem denseRange_canonicalEval [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] :
    DenseRange (canonicalEval 𝕜 E) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro Λ
  by_contra hΛ
  have hconv : Convex ℝ (Set.range (canonicalEval 𝕜 E)) := by
    have heq : Set.range (canonicalEval 𝕜 E) =
        (((LinearMap.range (canonicalEval 𝕜 E).toLinearMap).restrictScalars ℝ :
          Submodule ℝ (WeakAlgebraicBidual 𝕜 E)) : Set (WeakAlgebraicBidual 𝕜 E)) := by
      ext Λ
      rfl
    rw [heq]
    exact Submodule.convex _
  have : ContinuousSMul ℝ (WeakAlgebraicBidual 𝕜 E) := IsScalarTower.continuousSMul 𝕜
  obtain ⟨g, u, hrange_lt, hu_lt⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜) hconv.closure isClosed_closure hΛ
  have hzero_on_range : ∀ x : E, g (canonicalEval 𝕜 E x) = 0 := by
    intro x
    by_contra hne
    set c : 𝕜 := ((u + 1 : ℝ) : 𝕜) * (g (canonicalEval 𝕜 E x))⁻¹
    have hmem : canonicalEval 𝕜 E (c • x) ∈ closure (Set.range (canonicalEval 𝕜 E)) :=
      subset_closure ⟨c • x, rfl⟩
    have hlt := hrange_lt _ hmem
    have hval : g (canonicalEval 𝕜 E (c • x)) = ((u + 1 : ℝ) : 𝕜) := by
      rw [map_smul, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [hval, RCLike.ofReal_re] at hlt
    linarith
  have hsurj := LinearMap.dualEmbedding_surjective (weakBidualPairing 𝕜 E)
  obtain ⟨φ, hφ⟩ := hsurj g
  have hφ_zero : φ = 0 := by
    ext x
    have hx := congrArg (fun f : StrongDual 𝕜 (WeakAlgebraicBidual 𝕜 E) ↦
      f (canonicalEval 𝕜 E x)) hφ
    rw [hzero_on_range x] at hx
    exact hx
  have hg_zero : g = 0 := by
    rw [← hφ, hφ_zero, map_zero]
    rfl
  have h0_lt : RCLike.re (g 0) < u :=
    hrange_lt 0 (subset_closure ⟨0, map_zero _⟩)
  rw [hg_zero] at h0_lt hu_lt
  simp only [_root_.zero_apply, map_zero] at h0_lt hu_lt
  linarith

/-- The canonical image of `WeakSpace 𝕜 E` is dense in `WeakAlgebraicBidual 𝕜 E`. -/
theorem denseRange_canonicalEvalWeakSpace [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] :
    DenseRange (canonicalEvalWeakSpace 𝕜 E) := by
  have hrange : Set.range (canonicalEvalWeakSpace 𝕜 E) = Set.range (canonicalEval 𝕜 E) := by
    ext Λ
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(toWeakSpace 𝕜 E).symm x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨toWeakSpace 𝕜 E x, rfl⟩
  rw [denseRange_iff_closure_range, hrange]
  exact denseRange_canonicalEval.closure_range

end CanonicalEvalProps

section CompletionExtension

variable (𝕜 E : Type*) [CommRing 𝕜] [UniformSpace 𝕜] [IsUniformAddGroup 𝕜] [CompleteSpace 𝕜]
  [T2Space 𝕜] [ContinuousSMul 𝕜 𝕜] [UniformContinuousConstSMul 𝕜 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
  [UniformContinuousConstSMul 𝕜 E]

/-- The continuous `𝕜`-linear extension of `canonicalEval 𝕜 E : E →L[𝕜] WeakAlgebraicBidual 𝕜 E`
to the separated uniform completion `UniformSpace.Completion E`. -/
noncomputable def canonicalEvalCompletion :
    UniformSpace.Completion E →L[𝕜] WeakAlgebraicBidual 𝕜 E where
  toLinearMap :=
    { toFun := UniformSpace.Completion.extension (canonicalEval 𝕜 E)
      map_add' := fun x y ↦ by
        have huc : UniformContinuous (canonicalEval 𝕜 E) :=
          uniformContinuous_of_continuousAt_zero (canonicalEval 𝕜 E).toAddMonoidHom
            (canonicalEval 𝕜 E).continuous.continuousAt
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp continuous_add)
            ((UniformSpace.Completion.continuous_extension.comp continuous_fst).add
              (UniformSpace.Completion.continuous_extension.comp continuous_snd))
        | ih a b =>
          simp only [← UniformSpace.Completion.coe_add,
            UniformSpace.Completion.extension_coe huc, map_add]
      map_smul' := fun c x ↦ by
        have huc : UniformContinuous (canonicalEval 𝕜 E) :=
          uniformContinuous_of_continuousAt_zero (canonicalEval 𝕜 E).toAddMonoidHom
            (canonicalEval 𝕜 E).continuous.continuousAt
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            (UniformSpace.Completion.continuous_extension.comp (continuous_const_smul c))
            ((continuous_const_smul c).comp UniformSpace.Completion.continuous_extension)
        | ih a =>
          simp only [← UniformSpace.Completion.coe_smul,
            UniformSpace.Completion.extension_coe huc, map_smul, RingHom.id_apply] }
  cont := UniformSpace.Completion.continuous_extension

/-- Definitional characterization of `canonicalEvalCompletion`. -/
theorem canonicalEvalCompletion_def (x : UniformSpace.Completion E) :
    canonicalEvalCompletion 𝕜 E x = UniformSpace.Completion.extension (canonicalEval 𝕜 E) x :=
  rfl

@[simp]
theorem canonicalEvalCompletion_coe (x : E) :
    canonicalEvalCompletion 𝕜 E (x : UniformSpace.Completion E) = canonicalEval 𝕜 E x := by
  have huc : UniformContinuous (canonicalEval 𝕜 E) :=
    uniformContinuous_of_continuousAt_zero (canonicalEval 𝕜 E).toAddMonoidHom
      (canonicalEval 𝕜 E).continuous.continuousAt
  exact UniformSpace.Completion.extension_coe huc x

/-- Evaluating `canonicalEvalCompletion 𝕜 E` on an embedded element `x : E` recovers `φ x`. -/
theorem canonicalEvalCompletion_apply_coe (x : E) (φ : StrongDual 𝕜 E) :
    canonicalEvalCompletion 𝕜 E (x : UniformSpace.Completion E) φ = φ x := by
  rw [canonicalEvalCompletion_coe, canonicalEval_apply]

end CompletionExtension

section Witness

/-- Concrete non-vacuity witness: on `ℂ`, the canonical evaluation map into
`WeakAlgebraicBidual ℂ ℂ` is injective with dense range, and `WeakAlgebraicBidual ℂ ℂ` is complete
and Hausdorff. -/
theorem complex_canonicalEval_injective_and_denseRange :
    Function.Injective (canonicalEval ℂ ℂ) ∧ DenseRange (canonicalEval ℂ ℂ) ∧
      CompleteSpace (WeakAlgebraicBidual ℂ ℂ) ∧ T2Space (WeakAlgebraicBidual ℂ ℂ) :=
  ⟨canonicalEval_injective, denseRange_canonicalEval, inferInstance, inferInstance⟩

end Witness

end WeakAlgebraicBidual

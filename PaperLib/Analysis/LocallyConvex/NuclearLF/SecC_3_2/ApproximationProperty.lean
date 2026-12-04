/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.CompactConvergenceCLM
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Precompact Convergence, Finite-Rank Operators, and the Locally Convex Approximation Property

This module develops precompact (totally bounded) sets in topological additive groups, the
locally convex topology of uniform convergence on precompact sets (`PrecompactConvergenceCLM`),
continuous finite-rank linear operators (`tensorToCLM`, `finiteRankCLM`) and their well-defined
algebraic trace (`finiteRankTrace`), and Grothendieck's locally convex **approximation property**
(`LocallyConvex.HasApproximationProperty`).

In particular, we establish:
1. Basic permanence properties of precompact sets and the locally convex TVS structure on
   `PrecompactConvergenceCLM 𝕜 E F`, together with continuity of pre-composition and
   post-composition and comparison with compact convergence.
2. The canonical tensor map `tensorToCLM : StrongDual 𝕜 E ⊗[𝕜] F →ₗ[𝕜] (E →L[𝕜] F)`, its range
   `finiteRankCLM 𝕜 E F` (characterized by finite-dimensional / finitely generated range over
   `[RCLike 𝕜]` into Hausdorff targets), and the representation-independent algebraic trace
   `finiteRankTrace` satisfying cyclicity and invariance under injective intertwining.
3. `LocallyConvex.HasApproximationProperty`, its uniform-approximation and density
   characterizations, invariance under continuous linear equivalences, equivalence with
   `TauCeti.HasApproximationProperty` on Banach spaces, and proofs that finite-dimensional
   Hausdorff TVSs, arbitrary complete Hilbert spaces, and arbitrary nuclear locally convex spaces
   (`IsNuclearSpace`) satisfy `LocallyConvex.HasApproximationProperty`.

## Main declarations

- `LocallyConvex.IsPrecompactSet`, `LocallyConvex.isPrecompactSet_def`,
  `LocallyConvex.isPrecompactSet_iff_totallyBounded`, `LocallyConvex.IsCompact.isPrecompactSet`,
  `LocallyConvex.isPrecompactSet_empty`, `LocallyConvex.isPrecompactSet_singleton`,
  `LocallyConvex.IsPrecompactSet.union`, `LocallyConvex.IsPrecompactSet.subset`,
  `LocallyConvex.IsPrecompactSet.closure`, `LocallyConvex.IsPrecompactSet.isCompact_closure`,
  `LocallyConvex.IsPrecompactSet.isVonNBounded`,
  `LocallyConvex.IsPrecompactSet.image_continuousLinearMap`,
  `LocallyConvex.isPrecompactSet_insert_range_of_tendsto`,
  `LocallyConvex.sUnion_isPrecompactSet_eq_univ`.
- `LocallyConvex.PrecompactConvergenceCLM`,
  `LocallyConvex.PrecompactConvergenceCLM.hasBasis_nhds_zero`,
  `LocallyConvex.PrecompactConvergenceCLM.locallyConvexSpace`,
  `LocallyConvex.PrecompactConvergenceCLM.continuousSMul`,
  `LocallyConvex.PrecompactConvergenceCLM.t2Space`,
  `LocallyConvex.PrecompactConvergenceCLM.precomp`,
  `LocallyConvex.PrecompactConvergenceCLM.postcomp`,
  `LocallyConvex.PrecompactConvergenceCLM.toCompactConvergenceCLM`,
  `LocallyConvex.PrecompactConvergenceCLM.continuous_toCompactConvergenceCLM`.
- `LocallyConvex.tensorToCLM`, `LocallyConvex.tensorToCLM_tmul`, `LocallyConvex.finiteRankCLM`,
  `LocallyConvex.smulRight_mem_finiteRankCLM`, `LocallyConvex.mem_finiteRankCLM_iff_exists_sum`,
  `LocallyConvex.mem_finiteRankCLM_iff_finiteDimensional_range`,
  `LocallyConvex.mem_finiteRankCLM_iff_hasFiniteRange`,
  `LocallyConvex.comp_mem_finiteRankCLM_left`, `LocallyConvex.comp_mem_finiteRankCLM_right`.
- `LocallyConvex.sum_dual_apply_eq_of_sum_smulRight_eq`, `LocallyConvex.finiteRankTrace`,
  `LocallyConvex.finiteRankTrace_eq_sum`, `LocallyConvex.finiteRankTrace_of_not_mem`,
  `LocallyConvex.finiteRankTrace_zero`, `LocallyConvex.finiteRankTrace_smulRight`,
  `LocallyConvex.finiteRankTrace_add`, `LocallyConvex.finiteRankTrace_smul`,
  `LocallyConvex.finiteRankTrace_comp_comm`, `LocallyConvex.finiteRankTrace_eq_of_injective_comp`.
- `LocallyConvex.HasApproximationProperty`, `LocallyConvex.hasApproximationProperty_iff`,
  `LocallyConvex.HasApproximationProperty.exists_mem_finiteRankCLM_sub_mem`,
  `LocallyConvex.HasApproximationProperty.dense_finiteRankCLM`,
  `LocallyConvex.HasApproximationProperty.of_continuousLinearEquiv`,
  `LocallyConvex.ContinuousLinearEquiv.hasApproximationProperty_iff`,
  `LocallyConvex.HasApproximationProperty.toTauCeti`,
  `LocallyConvex.HasApproximationProperty.of_tauCeti`,
  `LocallyConvex.hasApproximationProperty_iff_tauCeti`,
  `LocallyConvex.HasApproximationProperty.of_finiteDimensional`,
  `LocallyConvex.HasApproximationProperty.of_innerProductSpace`,
  `LocallyConvex.IsNuclearSpace.hasApproximationProperty`.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder TensorProduct Uniformity

namespace LocallyConvex

/-! ### Section 1: Precompact sets and the topology of precompact convergence -/

section PrecompactSets

/-- A subset `S` of a topological additive group `E` is **precompact** (totally bounded) if it is
totally bounded with respect to the canonical right uniformity on `E`. -/
def IsPrecompactSet {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (S : Set E) : Prop :=
  @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) S

/-- Definitional unfolding of `LocallyConvex.IsPrecompactSet`. -/
theorem isPrecompactSet_def {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (S : Set E) :
    IsPrecompactSet S = @TotallyBounded E (IsTopologicalAddGroup.rightUniformSpace E) S :=
  rfl

/-- On a uniform additive group, `IsPrecompactSet` coincides with `TotallyBounded`. -/
theorem isPrecompactSet_iff_totallyBounded {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] {S : Set E} :
    IsPrecompactSet S ↔ TotallyBounded S := by
  rw [isPrecompactSet_def, IsUniformAddGroup.rightUniformSpace_eq]

section BasicProperties

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Every compact subset of a topological additive group is precompact. -/
theorem IsCompact.isPrecompactSet {S : Set E} (hS : IsCompact S) : IsPrecompactSet S := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2 hS.totallyBounded

/-- The empty set is precompact. -/
@[simp]
theorem isPrecompactSet_empty : IsPrecompactSet (∅ : Set E) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2 totallyBounded_empty

/-- Every singleton is precompact. -/
@[simp]
theorem isPrecompactSet_singleton (x : E) : IsPrecompactSet ({x} : Set E) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2 (totallyBounded_singleton x)

/-- The union of two precompact sets is precompact. -/
theorem IsPrecompactSet.union {S T : Set E} (hS : IsPrecompactSet S) (hT : IsPrecompactSet T) :
    IsPrecompactSet (S ∪ T) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2
    ((isPrecompactSet_iff_totallyBounded.1 hS).union (isPrecompactSet_iff_totallyBounded.1 hT))

/-- A subset of a precompact set is precompact. -/
theorem IsPrecompactSet.subset {S T : Set E} (hT : IsPrecompactSet T) (hST : S ⊆ T) :
    IsPrecompactSet S := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2
    ((isPrecompactSet_iff_totallyBounded.1 hT).subset hST)

/-- The closure of a precompact set is precompact. -/
theorem IsPrecompactSet.closure {S : Set E} (hS : IsPrecompactSet S) :
    IsPrecompactSet (_root_.closure S) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2 (isPrecompactSet_iff_totallyBounded.1 hS).closure

/-- The union of all precompact subsets of `E` is the whole space. -/
theorem sUnion_isPrecompactSet_eq_univ :
    ⋃₀ {S : Set E | IsPrecompactSet S} = (Set.univ : Set E) :=
  Set.eq_univ_iff_forall.2 fun x ↦ ⟨{x}, isPrecompactSet_singleton x, Set.mem_singleton x⟩

/-- If a sequence `u : ℕ → E` converges to `a`, then `insert a (Set.range u)` is precompact. -/
theorem isPrecompactSet_insert_range_of_tendsto {u : ℕ → E} {a : E}
    (hu : Tendsto u atTop (𝓝 a)) : IsPrecompactSet (insert a (Set.range u)) :=
  IsCompact.isPrecompactSet hu.isCompact_insert_range

end BasicProperties

/-- In a complete uniform additive group, the closure of every precompact set is compact. -/
theorem IsPrecompactSet.isCompact_closure {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] {S : Set E} (hS : IsPrecompactSet S) :
    IsCompact (_root_.closure S) :=
  (isPrecompactSet_iff_totallyBounded.1 hS).closure.isCompact_of_isClosed isClosed_closure

/-- Every precompact subset of a topological vector space over a normed field is von Neumann
bounded. -/
theorem IsPrecompactSet.isVonNBounded (𝕜 : Type*) [NormedField 𝕜] {E : Type*} [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    {S : Set E} (hS : IsPrecompactSet S) : Bornology.IsVonNBounded 𝕜 S := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  exact (isPrecompactSet_iff_totallyBounded.1 hS).isVonNBounded 𝕜

/-- The image of a precompact set under a continuous linear map is precompact. -/
theorem IsPrecompactSet.image_continuousLinearMap {𝕜 E F : Type*} [Semiring 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {S : Set E} (hS : IsPrecompactSet S) (L : E →L[𝕜] F) :
    IsPrecompactSet (L '' S) := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  exact isPrecompactSet_iff_totallyBounded.2
    ((isPrecompactSet_iff_totallyBounded.1 hS).image L.uniformContinuous)

end PrecompactSets

section PrecompactConvergence

/-- The space `E →L[𝕜] F` endowed with the topology of uniform convergence on precompact
(totally bounded) subsets of `E`. -/
abbrev PrecompactConvergenceCLM (𝕜 E F : Type*) [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :=
  UniformConvergenceCLM (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}

namespace PrecompactConvergenceCLM

variable {𝕜 E F G : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Neighborhood basis of `0` in `PrecompactConvergenceCLM 𝕜 E F` given by precompact sets in `E`
and neighborhoods of `0` in `F`. -/
protected theorem hasBasis_nhds_zero [IsTopologicalAddGroup F] :
    (𝓝 (0 : PrecompactConvergenceCLM 𝕜 E F)).HasBasis
      (fun SV : Set E × Set F ↦ IsPrecompactSet SV.1 ∧ SV.2 ∈ (𝓝 0 : Filter F))
      fun SV ↦ {f : PrecompactConvergenceCLM 𝕜 E F | ∀ x ∈ SV.1, f x ∈ SV.2} :=
  UniformConvergenceCLM.hasBasis_nhds_zero (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}
    ⟨∅, isPrecompactSet_empty⟩
    (directedOn_of_sup_mem fun _ _ h₁ h₂ ↦ h₁.union h₂)

/-- If `F` is locally convex over `R`, then `PrecompactConvergenceCLM 𝕜 E F` is locally convex
over `R`. -/
instance locallyConvexSpace {R : Type*} [Semiring R] [PartialOrder R]
    [IsTopologicalAddGroup F] [Module R F] [ContinuousConstSMul R F]
    [LocallyConvexSpace R F] [SMulCommClass 𝕜 R F] :
    LocallyConvexSpace R (PrecompactConvergenceCLM 𝕜 E F) :=
  UniformConvergenceCLM.locallyConvexSpace R {S : Set E | IsPrecompactSet S}
    ⟨∅, isPrecompactSet_empty⟩
    (directedOn_of_sup_mem fun _ _ h₁ h₂ ↦ h₁.union h₂)

/-- Scalar multiplication on `PrecompactConvergenceCLM 𝕜 E F` is jointly continuous. -/
instance continuousSMul [ContinuousSMul 𝕜 E] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] :
    ContinuousSMul 𝕜 (PrecompactConvergenceCLM 𝕜 E F) :=
  UniformConvergenceCLM.continuousSMul (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}
    fun _ hS ↦ hS.isVonNBounded 𝕜

/-- If `F` is Hausdorff, then `PrecompactConvergenceCLM 𝕜 E F` is Hausdorff. -/
instance t2Space [IsTopologicalAddGroup F] [T2Space F] :
    T2Space (PrecompactConvergenceCLM 𝕜 E F) :=
  UniformConvergenceCLM.t2Space (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}
    sUnion_isPrecompactSet_eq_univ

/-- Pre-composition by a fixed continuous linear map `L : E →L[𝕜] F` is continuous and linear
for the topology of precompact convergence. -/
def precomp [IsTopologicalAddGroup F] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜 G] (L : E →L[𝕜] F) :
    PrecompactConvergenceCLM 𝕜 F G →L[𝕜] PrecompactConvergenceCLM 𝕜 E G :=
  L.precompUniformConvergenceCLM G {S : Set E | IsPrecompactSet S} {S : Set F | IsPrecompactSet S}
    fun _ hS ↦ hS.image_continuousLinearMap L

/-- Evaluation formula for `PrecompactConvergenceCLM.precomp`. -/
@[simp]
theorem precomp_apply [IsTopologicalAddGroup F] [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜 G] (L : E →L[𝕜] F)
    (f : PrecompactConvergenceCLM 𝕜 F G) (x : E) :
    precomp L f x = f (L x) :=
  rfl

/-- Post-composition by a fixed continuous linear map `L : F →L[𝕜] G` is continuous and linear
for the topology of precompact convergence. -/
def postcomp [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] [AddCommGroup G] [Module 𝕜 G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜 G] (L : F →L[𝕜] G) :
    PrecompactConvergenceCLM 𝕜 E F →L[𝕜] PrecompactConvergenceCLM 𝕜 E G :=
  L.postcompUniformConvergenceCLM {S : Set E | IsPrecompactSet S}

/-- Evaluation formula for `PrecompactConvergenceCLM.postcomp`. -/
@[simp]
theorem postcomp_apply [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] [AddCommGroup G]
    [Module 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousConstSMul 𝕜 G]
    (L : F →L[𝕜] G) (f : PrecompactConvergenceCLM 𝕜 E F) (x : E) :
    postcomp (E := E) L f x = L (f x) :=
  rfl

variable (𝕜 E F) in
/-- Canonical identity map from `PrecompactConvergenceCLM 𝕜 E F` to
`CompactConvergenceCLM (RingHom.id 𝕜) E F`. -/
def toCompactConvergenceCLM :
    PrecompactConvergenceCLM 𝕜 E F → CompactConvergenceCLM (RingHom.id 𝕜) E F :=
  fun f ↦ UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {S : Set E | IsCompact S}
    ((UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}).symm f)

/-- Evaluation formula for `PrecompactConvergenceCLM.toCompactConvergenceCLM`. -/
@[simp]
theorem toCompactConvergenceCLM_apply (f : PrecompactConvergenceCLM 𝕜 E F) (x : E) :
    toCompactConvergenceCLM 𝕜 E F f x = f x :=
  rfl

/-- The topology of uniform convergence on compact sets is coarser than the topology of uniform
convergence on precompact sets: `toCompactConvergenceCLM 𝕜 E F` is continuous. -/
theorem continuous_toCompactConvergenceCLM [IsTopologicalAddGroup F] :
    Continuous (toCompactConvergenceCLM 𝕜 E F) := by
  rw [continuous_def]
  intro s hs
  exact hs.mono (UniformConvergenceCLM.topologicalSpace_mono (RingHom.id 𝕜) F fun _ hK ↦
    IsCompact.isPrecompactSet hK)

end PrecompactConvergenceCLM

end PrecompactConvergence

/-! ### Section 2: Continuous finite-rank operators and algebraic trace -/

section FiniteRank

section BasicFiniteRank

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

variable (𝕜 E F) in
/-- The canonical `𝕜`-linear map `StrongDual 𝕜 E ⊗[𝕜] F →ₗ[𝕜] (E →L[𝕜] F)` sending a pure tensor
`φ ⊗ₜ[𝕜] y` to the rank-one continuous linear operator `x ↦ φ x • y`. -/
def tensorToCLM : StrongDual 𝕜 E ⊗[𝕜] F →ₗ[𝕜] (E →L[𝕜] F) :=
  TensorProduct.lift
    { toFun := fun φ ↦ ContinuousLinearMap.smulRightₗ φ
      map_add' := fun φ₁ φ₂ ↦ by
        ext y x
        simp [add_smul]
      map_smul' := fun c φ ↦ by
        ext y x
        simp [smul_smul] }

/-- Evaluation of `tensorToCLM` on a pure tensor `φ ⊗ₜ[𝕜] y`. -/
@[simp, grind =]
theorem tensorToCLM_tmul (φ : StrongDual 𝕜 E) (y : F) :
    tensorToCLM 𝕜 E F (φ ⊗ₜ[𝕜] y) = φ.smulRight y :=
  rfl

variable (𝕜 E F) in
/-- The submodule of continuous finite-rank linear operators from `E` to `F`, defined as the
range of `tensorToCLM 𝕜 E F`. -/
def finiteRankCLM : Submodule 𝕜 (E →L[𝕜] F) :=
  LinearMap.range (tensorToCLM 𝕜 E F)

/-- Every rank-one continuous linear operator `φ.smulRight y` belongs to `finiteRankCLM 𝕜 E F`. -/
theorem smulRight_mem_finiteRankCLM (φ : StrongDual 𝕜 E) (y : F) :
    φ.smulRight y ∈ finiteRankCLM 𝕜 E F :=
  ⟨φ ⊗ₜ[𝕜] y, tensorToCLM_tmul φ y⟩

/-- A continuous linear map belongs to `finiteRankCLM 𝕜 E F` if and only if it is a finite sum of
rank-one continuous linear operators `(φ i).smulRight (y i)`. -/
theorem mem_finiteRankCLM_iff_exists_sum {A : E →L[𝕜] F} :
    A ∈ finiteRankCLM 𝕜 E F ↔
      ∃ (n : ℕ) (φ : Fin n → StrongDual 𝕜 E) (y : Fin n → F),
        A = ∑ i, (φ i).smulRight (y i) := by
  constructor
  · rintro ⟨t, rfl⟩
    induction t with
    | tmul φ y =>
      exact ⟨1, fun _ ↦ φ, fun _ ↦ y, by simp⟩
    | add t₁ t₂ ih₁ ih₂ =>
      obtain ⟨n₁, φ₁, y₁, h₁⟩ := ih₁
      obtain ⟨n₂, φ₂, y₂, h₂⟩ := ih₂
      refine ⟨n₁ + n₂, Fin.append φ₁ φ₂, Fin.append y₁ y₂, ?_⟩
      rw [map_add, h₁, h₂, Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  · rintro ⟨n, φ, y, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ smulRight_mem_finiteRankCLM (φ i) (y i)

/-- Left composition with a continuous linear map preserves `finiteRankCLM`. -/
theorem comp_mem_finiteRankCLM_left [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G]
    (S : F →L[𝕜] G) {A : E →L[𝕜] F} (hA : A ∈ finiteRankCLM 𝕜 E F) :
    S.comp A ∈ finiteRankCLM 𝕜 E G := by
  obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
  refine mem_finiteRankCLM_iff_exists_sum.2 ⟨n, φ, fun i ↦ S (y i), ?_⟩
  ext x
  simp [map_sum, map_smul]

end BasicFiniteRank

/-- Right composition with a continuous linear map preserves `finiteRankCLM`. -/
theorem comp_mem_finiteRankCLM_right {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G]
    {A : F →L[𝕜] G} (hA : A ∈ finiteRankCLM 𝕜 F G) (R : E →L[𝕜] F) :
    A.comp R ∈ finiteRankCLM 𝕜 E G := by
  obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
  refine mem_finiteRankCLM_iff_exists_sum.2 ⟨n, fun i ↦ (φ i).comp R, y, ?_⟩
  ext x
  simp

section FiniteDimensionalRange

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F]

/-- Over `[RCLike 𝕜]` into a Hausdorff TVS `F`, a continuous linear operator belongs to
`finiteRankCLM 𝕜 E F` if and only if its range is finite-dimensional. -/
theorem mem_finiteRankCLM_iff_finiteDimensional_range {A : E →L[𝕜] F} :
    A ∈ finiteRankCLM 𝕜 E F ↔ FiniteDimensional 𝕜 (LinearMap.range A.toLinearMap) := by
  constructor
  · intro hA
    obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
    have hle : LinearMap.range (∑ i, (φ i).smulRight (y i)).toLinearMap ≤
        Submodule.span 𝕜 (Set.range y) := by
      rintro _ ⟨x, rfl⟩
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range y)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.finite_range y)
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  · intro hfin
    let b := Module.finBasis 𝕜 (LinearMap.range A.toLinearMap)
    let A' : E →L[𝕜] LinearMap.range A.toLinearMap :=
      A.codRestrict (LinearMap.range A.toLinearMap) fun x ↦ ⟨x, rfl⟩
    refine mem_finiteRankCLM_iff_exists_sum.2
      ⟨Module.finrank 𝕜 (LinearMap.range A.toLinearMap),
        fun i ↦ (b.coord i).toContinuousLinearMap.comp A',
        fun i ↦ (b i : F), ?_⟩
    ext x
    have hrepr : ∑ i, b.repr (A' x) i • (b i : F) = (A' x : F) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congr_arg Subtype.val (b.sum_repr (A' x))
    have hAx : (A' x : F) = A x := rfl
    rw [← hAx]
    simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply] using hrepr.symm

/-- Over `[RCLike 𝕜]` into a Hausdorff TVS `F`, a continuous linear operator belongs to
`finiteRankCLM 𝕜 E F` if and only if its underlying linear map has finitely generated range
(`LinearMap.HasFiniteRange`). -/
theorem mem_finiteRankCLM_iff_hasFiniteRange {A : E →L[𝕜] F} :
    A ∈ finiteRankCLM 𝕜 E F ↔ A.toLinearMap.HasFiniteRange := by
  rw [mem_finiteRankCLM_iff_finiteDimensional_range, LinearMap.hasFiniteRange_iff_range,
    ← Module.Finite.iff_fg]

end FiniteDimensionalRange

section FiniteRankTrace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

/-- Well-definedness of the algebraic trace on `finiteRankCLM`: if two finite sums of rank-one
continuous linear operators are equal in `E →L[𝕜] E`, then their contracted scalar sums agree. -/
theorem sum_dual_apply_eq_of_sum_smulRight_eq {m n : ℕ}
    (φ : Fin m → StrongDual 𝕜 E) (y : Fin m → E)
    (ψ : Fin n → StrongDual 𝕜 E) (z : Fin n → E)
    (h : ∑ i, (φ i).smulRight (y i) = ∑ j, (ψ j).smulRight (z j)) :
    ∑ i, φ i (y i) = ∑ j, ψ j (z j) := by
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range y ∪ Set.range z)
  have : FiniteDimensional 𝕜 V :=
    FiniteDimensional.span_of_finite 𝕜 ((Set.finite_range y).union (Set.finite_range z))
  let yV : Fin m → V := fun i ↦
    ⟨y i, Submodule.subset_span (Or.inl (Set.mem_range_self i))⟩
  let zV : Fin n → V := fun j ↦
    ⟨z j, Submodule.subset_span (Or.inr (Set.mem_range_self j))⟩
  let u₁ : Module.Dual 𝕜 V ⊗[𝕜] V :=
    ∑ i, ((φ i).toLinearMap.comp V.subtype) ⊗ₜ[𝕜] yV i
  let u₂ : Module.Dual 𝕜 V ⊗[𝕜] V :=
    ∑ j, ((ψ j).toLinearMap.comp V.subtype) ⊗ₜ[𝕜] zV j
  have hdual : dualTensorHom 𝕜 V V u₁ = dualTensorHom 𝕜 V V u₂ := by
    ext v
    have hv := congr_arg (fun T : E →L[𝕜] E ↦ T (v : E)) h
    simpa [u₁, u₂, yV, zV, map_sum, dualTensorHom_apply] using hv
  have htr := congr_arg (LinearMap.trace 𝕜 V) hdual
  rw [LinearMap.trace_eq_contract_apply, LinearMap.trace_eq_contract_apply] at htr
  simpa [u₁, u₂, yV, zV, map_sum, contractLeft_apply] using htr

variable (𝕜) in
/-- The **algebraic trace** of a continuous linear endomorphism `A : E →L[𝕜] E`, defined as
`∑ i, φ i (y i)` for any finite-rank presentation `A = ∑ i, (φ i).smulRight (y i)`, and `0` when
`A ∉ finiteRankCLM 𝕜 E E`. -/
noncomputable def finiteRankTrace (A : E →L[𝕜] E) : 𝕜 := by
  classical
  exact if h : A ∈ finiteRankCLM 𝕜 E E then
    let hsum := mem_finiteRankCLM_iff_exists_sum.1 h
    let φ := hsum.choose_spec.choose
    let y := hsum.choose_spec.choose_spec.choose
    ∑ i, φ i (y i)
  else 0

/-- For any finite rank-one presentation `A = ∑ i, (φ i).smulRight (y i)`, the algebraic trace
equals `∑ i, φ i (y i)`. -/
theorem finiteRankTrace_eq_sum {n : ℕ} (φ : Fin n → StrongDual 𝕜 E) (y : Fin n → E) :
    finiteRankTrace 𝕜 (∑ i, (φ i).smulRight (y i)) = ∑ i, φ i (y i) := by
  classical
  have hmem : (∑ i, (φ i).smulRight (y i)) ∈ finiteRankCLM 𝕜 E E :=
    mem_finiteRankCLM_iff_exists_sum.2 ⟨n, φ, y, rfl⟩
  simp only [finiteRankTrace, dite_eq_left hmem]
  have hsum := mem_finiteRankCLM_iff_exists_sum.1 hmem
  exact (sum_dual_apply_eq_of_sum_smulRight_eq φ y
    hsum.choose_spec.choose hsum.choose_spec.choose_spec.choose
    hsum.choose_spec.choose_spec.choose_spec).symm

/-- Outside `finiteRankCLM 𝕜 E E`, `finiteRankTrace` takes the default value `0`. -/
theorem finiteRankTrace_of_not_mem {A : E →L[𝕜] E} (hA : A ∉ finiteRankCLM 𝕜 E E) :
    finiteRankTrace 𝕜 A = 0 := by
  classical
  simp only [finiteRankTrace, dite_eq_right hA]

/-- The algebraic trace of the zero operator is `0`. -/
@[simp]
theorem finiteRankTrace_zero : finiteRankTrace 𝕜 (0 : E →L[𝕜] E) = 0 := by
  have h0 : (0 : E →L[𝕜] E) =
      ∑ i : Fin 0, (Fin.elim0 (α := StrongDual 𝕜 E) i).smulRight (Fin.elim0 i) := by
    simp
  rw [h0, finiteRankTrace_eq_sum]
  simp

/-- The algebraic trace of a rank-one operator `φ.smulRight y` is `φ y`. -/
@[simp]
theorem finiteRankTrace_smulRight (φ : StrongDual 𝕜 E) (y : E) :
    finiteRankTrace 𝕜 (φ.smulRight y) = φ y := by
  have h1 : φ.smulRight y = ∑ _ : Fin 1, φ.smulRight y := by simp
  rw [h1, finiteRankTrace_eq_sum]
  simp

/-- The algebraic trace is additive on `finiteRankCLM 𝕜 E E`. -/
theorem finiteRankTrace_add {A B : E →L[𝕜] E}
    (hA : A ∈ finiteRankCLM 𝕜 E E) (hB : B ∈ finiteRankCLM 𝕜 E E) :
    finiteRankTrace 𝕜 (A + B) = finiteRankTrace 𝕜 A + finiteRankTrace 𝕜 B := by
  obtain ⟨m, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
  obtain ⟨n, ψ, z, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hB
  have hsum : (∑ i, (φ i).smulRight (y i)) + ∑ j, (ψ j).smulRight (z j) =
      ∑ k : Fin (m + n), (Fin.append φ ψ k).smulRight (Fin.append y z k) := by
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]
  rw [hsum, finiteRankTrace_eq_sum, finiteRankTrace_eq_sum, finiteRankTrace_eq_sum,
    Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

/-- The algebraic trace is homogeneous with respect to scalar multiplication. -/
@[simp]
theorem finiteRankTrace_smul (c : 𝕜) (A : E →L[𝕜] E) :
    finiteRankTrace 𝕜 (c • A) = c * finiteRankTrace 𝕜 A := by
  by_cases hA : A ∈ finiteRankCLM 𝕜 E E
  · obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA
    have hsmul : c • (∑ i, (φ i).smulRight (y i)) =
        ∑ i, (c • φ i).smulRight (y i) := by
      ext x
      simp [Finset.smul_sum, smul_smul]
    rw [hsmul, finiteRankTrace_eq_sum, finiteRankTrace_eq_sum, Finset.mul_sum]
    simp
  · by_cases hc : c = 0
    · simp [hc]
    · have hcA : c • A ∉ finiteRankCLM 𝕜 E E := fun h ↦ hA <| by
        simpa [inv_smul_smul₀ hc] using Submodule.smul_mem (finiteRankCLM 𝕜 E E) c⁻¹ h
      rw [finiteRankTrace_of_not_mem hcA, finiteRankTrace_of_not_mem hA, mul_zero]

end FiniteRankTrace

section FiniteRankTraceComp

variable {𝕜 E₁ E₂ : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [TopologicalSpace E₁]
  [IsTopologicalAddGroup E₁] [ContinuousSMul 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [TopologicalSpace E₂]
  [IsTopologicalAddGroup E₂] [ContinuousSMul 𝕜 E₂]

/-- **Cyclicity of the algebraic finite-rank trace**: for any finite-rank operator
`A₀ : E₂ →L[𝕜] E₁` and any continuous linear map `T : E₁ →L[𝕜] E₂`,
`finiteRankTrace 𝕜 (A₀.comp T) = finiteRankTrace 𝕜 (T.comp A₀)`. -/
theorem finiteRankTrace_comp_comm
    {A₀ : E₂ →L[𝕜] E₁} (hA₀ : A₀ ∈ finiteRankCLM 𝕜 E₂ E₁) (T : E₁ →L[𝕜] E₂) :
    finiteRankTrace 𝕜 (A₀.comp T) = finiteRankTrace 𝕜 (T.comp A₀) := by
  obtain ⟨n, φ, y, rfl⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA₀
  have hleft : (∑ i, (φ i).smulRight (y i)).comp T =
      ∑ i, ((φ i).comp T).smulRight (y i) := by
    ext x
    simp
  have hright : T.comp (∑ i, (φ i).smulRight (y i)) =
      ∑ i, (φ i).smulRight (T (y i)) := by
    ext x
    simp [map_sum, map_smul]
  rw [hleft, hright, finiteRankTrace_eq_sum, finiteRankTrace_eq_sum]
  rfl

/-- **Trace invariance under injective intertwining**: if `T : E₁ →L[𝕜] E₂` is injective,
`A : E₂ →L[𝕜] E₂` is finite rank, and `A = T.comp A₀`, `A₁ = A₀.comp T` for some
`A₀ : E₂ →L[𝕜] E₁`, then `A₁` is finite rank and `finiteRankTrace 𝕜 A₁ = finiteRankTrace 𝕜 A`. -/
theorem finiteRankTrace_eq_of_injective_comp
    {T : E₁ →L[𝕜] E₂} (hT : Function.Injective T)
    {A : E₂ →L[𝕜] E₂} (hA_fin : A ∈ finiteRankCLM 𝕜 E₂ E₂)
    {A₁ : E₁ →L[𝕜] E₁} {A₀ : E₂ →L[𝕜] E₁}
    (hA : A = T.comp A₀) (hA₁ : A₁ = A₀.comp T) :
    A₁ ∈ finiteRankCLM 𝕜 E₁ E₁ ∧ finiteRankTrace 𝕜 A₁ = finiteRankTrace 𝕜 A := by
  obtain ⟨n, φ, y, hAsum⟩ := mem_finiteRankCLM_iff_exists_sum.1 hA_fin
  let U : Submodule 𝕜 E₂ := LinearMap.range A.toLinearMap
  obtain ⟨P, hP⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have hmemT : ∀ i : Fin n, ∃ w : E₁, T w = (P (y i) : E₂) := fun i ↦ by
    obtain ⟨x, hx⟩ := (P (y i)).2
    refine ⟨A₀ x, ?_⟩
    have hAx : T (A₀ x) = A x := (congr_arg (fun L : E₂ →L[𝕜] E₂ ↦ L x) hA).symm
    exact hAx.trans hx
  choose w hw using hmemT
  have hA₀_eq : A₀ = ∑ i, (φ i).smulRight (w i) := by
    ext x
    apply hT
    have hAx : T (A₀ x) = A x := (congr_arg (fun L : E₂ →L[𝕜] E₂ ↦ L x) hA).symm
    have hPAx : (P (A x) : E₂) = A x := by
      have hfix := congr_arg (fun f : U →ₗ[𝕜] U ↦ f ⟨A x, ⟨x, rfl⟩⟩) hP
      exact congr_arg Subtype.val hfix
    have hAsumx : A x = ∑ i, φ i x • y i := by
      simpa using congr_arg (fun L : E₂ →L[𝕜] E₂ ↦ L x) hAsum
    calc
      T (A₀ x) = A x := hAx
      _ = (P (A x) : E₂) := hPAx.symm
      _ = (P (∑ i, φ i x • y i) : E₂) := by rw [hAsumx]
      _ = ∑ i, φ i x • (P (y i) : E₂) := by
        simp [map_sum, map_smul]
      _ = ∑ i, φ i x • T (w i) := by
        simp [hw]
      _ = T ((∑ i, (φ i).smulRight (w i)) x) := by
        simp [map_sum, map_smul]
  have hA₀_fin : A₀ ∈ finiteRankCLM 𝕜 E₂ E₁ :=
    mem_finiteRankCLM_iff_exists_sum.2 ⟨n, φ, w, hA₀_eq⟩
  refine ⟨hA₁ ▸ comp_mem_finiteRankCLM_right hA₀_fin T, ?_⟩
  rw [hA₁, hA]
  exact finiteRankTrace_comp_comm hA₀_fin T

end FiniteRankTraceComp

end FiniteRank

/-! ### Section 3: Locally convex Approximation Property -/

section ApproximationProperty

/-- A topological vector space `E` over `𝕜` has the **approximation property**
(`LocallyConvex.HasApproximationProperty 𝕜 E`) if the identity operator lies in the closure of
the finite-rank continuous linear operators `finiteRankCLM 𝕜 E E` with respect to the topology of
uniform convergence on precompact sets (`PrecompactConvergenceCLM 𝕜 E E`). -/
class HasApproximationProperty (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] : Prop where
  /-- The identity operator lies in the closure of the finite-rank operators for the topology of
  uniform convergence on precompact sets. -/
  id_mem_closure :
    UniformConvergenceCLM.ofFun (RingHom.id 𝕜) E {S : Set E | IsPrecompactSet S}
      (ContinuousLinearMap.id 𝕜 E) ∈
      _root_.closure
        (UniformConvergenceCLM.ofFun (RingHom.id 𝕜) E {S : Set E | IsPrecompactSet S} ''
          (finiteRankCLM 𝕜 E E : Set (E →L[𝕜] E)))

section Characterization

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Helper neighborhood-basis characterization of closure in `PrecompactConvergenceCLM`. -/
private theorem mem_closure_precompactConvergenceCLM_iff
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {S : Set (E →L[𝕜] F)} {A : E →L[𝕜] F} :
    UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {K : Set E | IsPrecompactSet K} A ∈
        _root_.closure
          (UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {K : Set E | IsPrecompactSet K} '' S) ↔
      ∀ K : Set E, IsPrecompactSet K → ∀ U ∈ 𝓝 (0 : F),
        ∃ R ∈ S, ∀ x ∈ K, R x - A x ∈ U := by
  let e := UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {K : Set E | IsPrecompactSet K}
  have hbasis : (𝓝 (e A)).HasBasis
      (fun KV : Set E × Set F ↦ IsPrecompactSet KV.1 ∧ KV.2 ∈ (𝓝 0 : Filter F))
      fun KV ↦ (e A + ·) ''
        {g : PrecompactConvergenceCLM 𝕜 E F | ∀ x ∈ KV.1, g x ∈ KV.2} := by
    have hmap := PrecompactConvergenceCLM.hasBasis_nhds_zero (𝕜 := 𝕜) (E := E) (F := F)
      |>.map (e A + ·)
    rwa [map_add_left_nhds_zero] at hmap
  rw [mem_closure_iff_nhds_basis hbasis]
  constructor
  · intro h K hK U hU
    obtain ⟨f, hfS, ⟨g, hg, hfg⟩⟩ := h ⟨K, U⟩ ⟨hK, hU⟩
    obtain ⟨R, hRS, rfl⟩ := hfS
    refine ⟨R, hRS, fun x hx ↦ ?_⟩
    have hsub : e R - e A = g := by
      rw [← hfg, add_sub_cancel_left]
    have hx' : R x - A x = g x :=
      congr_arg (fun L : PrecompactConvergenceCLM 𝕜 E F ↦ L x) hsub
    rw [hx']
    exact hg x hx
  · rintro h ⟨K, U⟩ ⟨hK, hU⟩
    obtain ⟨R, hRS, hRA⟩ := h K hK U hU
    refine ⟨e R, ⟨R, hRS, rfl⟩, e R - e A, fun x hx ↦ ?_, add_sub_cancel _ _⟩
    exact hRA x hx

variable [ContinuousSMul 𝕜 E]

/-- Uniform-approximation characterization of `LocallyConvex.HasApproximationProperty`: `E` has
the approximation property if and only if for every precompact `K ⊆ E` and every neighborhood
`U ∈ 𝓝 0`, there is a finite-rank operator `F ∈ finiteRankCLM 𝕜 E E` with `F x - x ∈ U` for all
`x ∈ K`. -/
theorem hasApproximationProperty_iff :
    HasApproximationProperty 𝕜 E ↔
      ∀ K : Set E, IsPrecompactSet K → ∀ U ∈ 𝓝 (0 : E),
        ∃ F ∈ finiteRankCLM 𝕜 E E, ∀ x ∈ K, F x - x ∈ U := by
  constructor
  · intro h
    simpa only [ContinuousLinearMap.id_apply, SetLike.mem_coe] using
      mem_closure_precompactConvergenceCLM_iff.1 h.id_mem_closure
  · intro h
    refine ⟨mem_closure_precompactConvergenceCLM_iff.2 ?_⟩
    simpa only [ContinuousLinearMap.id_apply, SetLike.mem_coe] using h

/-- On a space `E` with the approximation property, every continuous linear operator `A : E →L[𝕜] F`
can be approximated uniformly on any precompact set `K ⊆ E` by a finite-rank operator
`R ∈ finiteRankCLM 𝕜 E F`. -/
theorem HasApproximationProperty.exists_mem_finiteRankCLM_sub_mem
    [h : HasApproximationProperty 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F]
    (A : E →L[𝕜] F) {K : Set E} (hK : IsPrecompactSet K) {V : Set F} (hV : V ∈ 𝓝 (0 : F)) :
    ∃ R ∈ finiteRankCLM 𝕜 E F, ∀ x ∈ K, R x - A x ∈ V := by
  have hU : A ⁻¹' V ∈ 𝓝 (0 : E) := A.continuous.tendsto' 0 0 (map_zero A) hV
  obtain ⟨T, hT, hTK⟩ := hasApproximationProperty_iff.1 h K hK (A ⁻¹' V) hU
  refine ⟨A.comp T, comp_mem_finiteRankCLM_left A hT, fun x hx ↦ ?_⟩
  simpa only [Set.mem_preimage, ContinuousLinearMap.comp_apply, map_sub] using hTK x hx

/-- On a space `E` with the approximation property, the finite-rank operators `finiteRankCLM 𝕜 E F`
are dense in `PrecompactConvergenceCLM 𝕜 E F` for every target TVS `F`. -/
theorem HasApproximationProperty.dense_finiteRankCLM [h : HasApproximationProperty 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] :
    Dense
      (UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S} ''
        (finiteRankCLM 𝕜 E F : Set (E →L[𝕜] F))) := by
  intro f
  let A : E →L[𝕜] F :=
    (UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S}).symm f
  have hf : UniformConvergenceCLM.ofFun (RingHom.id 𝕜) F {S : Set E | IsPrecompactSet S} A = f :=
    rfl
  rw [← hf, mem_closure_precompactConvergenceCLM_iff]
  intro K hK V hV
  exact h.exists_mem_finiteRankCLM_sub_mem A hK hV

/-- The locally convex approximation property transfers backward along a continuous linear
equivalence. -/
theorem HasApproximationProperty.of_continuousLinearEquiv
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] [h : HasApproximationProperty 𝕜 F] (e : E ≃L[𝕜] F) :
    HasApproximationProperty 𝕜 E := by
  rw [hasApproximationProperty_iff]
  intro K hK U hU
  have heK : IsPrecompactSet (e.toContinuousLinearMap '' K) :=
    hK.image_continuousLinearMap e.toContinuousLinearMap
  have hV : e.symm ⁻¹' U ∈ 𝓝 (0 : F) :=
    e.symm.continuous.tendsto' 0 0 (map_zero e.symm) hU
  obtain ⟨T, hT, hTK⟩ := hasApproximationProperty_iff.1 h _ heK _ hV
  refine ⟨e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap),
    comp_mem_finiteRankCLM_left _ (comp_mem_finiteRankCLM_right hT _), fun x hx ↦ ?_⟩
  have hx' := hTK (e x) ⟨x, hx, rfl⟩
  simpa only [Set.mem_preimage, ContinuousLinearMap.comp_apply, map_sub,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using hx'

/-- A continuous linear equivalence preserves `LocallyConvex.HasApproximationProperty`. -/
theorem ContinuousLinearEquiv.hasApproximationProperty_iff
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] (e : E ≃L[𝕜] F) :
    HasApproximationProperty 𝕜 E ↔ HasApproximationProperty 𝕜 F :=
  ⟨fun _ ↦ HasApproximationProperty.of_continuousLinearEquiv e.symm,
    fun _ ↦ HasApproximationProperty.of_continuousLinearEquiv e⟩

end Characterization

section TauCetiBridge

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every normed space over `[RCLike 𝕜]` with `LocallyConvex.HasApproximationProperty` satisfies
`TauCeti.HasApproximationProperty`. -/
theorem HasApproximationProperty.toTauCeti (h : HasApproximationProperty 𝕜 E) :
    TauCeti.HasApproximationProperty 𝕜 E := by
  rw [TauCeti.hasApproximationProperty_iff]
  intro K hK ε hε
  obtain ⟨T, hT, hTK⟩ := hasApproximationProperty_iff.1 h K
    (IsCompact.isPrecompactSet hK) (Metric.ball 0 ε) (Metric.ball_mem_nhds 0 hε)
  refine ⟨T, mem_finiteRankCLM_iff_hasFiniteRange.1 hT, fun x hx ↦ ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hTK x hx

/-- On a Banach space over `[RCLike 𝕜]`, `TauCeti.HasApproximationProperty` implies
`LocallyConvex.HasApproximationProperty`. -/
theorem HasApproximationProperty.of_tauCeti [CompleteSpace E]
    (h : TauCeti.HasApproximationProperty 𝕜 E) : HasApproximationProperty 𝕜 E := by
  rw [hasApproximationProperty_iff]
  intro K hK U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨T, hfin, hTK⟩ := TauCeti.hasApproximationProperty_iff.1 h
    (_root_.closure K) hK.isCompact_closure ε hε
  refine ⟨T, mem_finiteRankCLM_iff_hasFiniteRange.2 hfin, fun x hx ↦ hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using hTK x (subset_closure hx)

/-- On a Banach space over `[RCLike 𝕜]`, `LocallyConvex.HasApproximationProperty` is equivalent to
`TauCeti.HasApproximationProperty`. -/
theorem hasApproximationProperty_iff_tauCeti [CompleteSpace E] :
    HasApproximationProperty 𝕜 E ↔ TauCeti.HasApproximationProperty 𝕜 E :=
  ⟨HasApproximationProperty.toTauCeti, HasApproximationProperty.of_tauCeti⟩

end TauCetiBridge

section KeyExamples

/-- Every finite-dimensional Hausdorff topological vector space over `[RCLike 𝕜]` has the
approximation property. -/
theorem HasApproximationProperty.of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] :
    HasApproximationProperty 𝕜 E := by
  have hid : ContinuousLinearMap.id 𝕜 E ∈ finiteRankCLM 𝕜 E E := by
    rw [mem_finiteRankCLM_iff_finiteDimensional_range]
    exact Module.Finite.range (ContinuousLinearMap.id 𝕜 E).toLinearMap
  exact ⟨subset_closure ⟨ContinuousLinearMap.id 𝕜 E, hid, rfl⟩⟩

/-- Every complete Hilbert space over `[RCLike 𝕜]` (of arbitrary cardinality) has the
approximation property. -/
theorem HasApproximationProperty.of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    HasApproximationProperty 𝕜 H := by
  rw [hasApproximationProperty_iff]
  intro K hK U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  have htot : TotallyBounded K := isPrecompactSet_iff_totallyBounded.1 hK
  obtain ⟨t, _, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded htot ε hε
  let V : Submodule 𝕜 H := Submodule.span 𝕜 t
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 ht_fin
  have hV_closed : IsClosed (V : Set H) := Submodule.isClosed_of_finiteDimensional V
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let P : H →L[𝕜] H := V.starProjection
  have hP_fin : P ∈ finiteRankCLM 𝕜 H H := by
    rw [mem_finiteRankCLM_iff_finiteDimensional_range]
    have hle : LinearMap.range P.toLinearMap ≤ V := by
      rintro _ ⟨x, rfl⟩
      exact V.starProjection_apply_mem x
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  refine ⟨P, hP_fin, fun x hx ↦ hball ?_⟩
  obtain ⟨y, hyt, hxy⟩ := Set.mem_iUnion₂.1 (hcover hx)
  rw [Metric.mem_ball] at hxy ⊢
  rw [dist_zero_right, norm_sub_rev]
  calc
    ‖x - P x‖ = dist x (V.starProjection x) := (dist_eq_norm _ _).symm
    _ = Metric.infDist x (V : Set H) := V.dist_starProjection_eq_infDist x
    _ ≤ dist x y := Metric.infDist_le_dist_of_mem (Submodule.subset_span hyt)
    _ < ε := hxy

/-- **Every nuclear locally convex space has the approximation property**: on any nuclear
locally convex space `E` over `[RCLike 𝕜]`, every continuous seminorm is dominated by a
continuous Hilbert seminorm `q`, and pulling back a finite-rank orthogonal projection on
`q.LocalCompletion` produces a finite-rank approximation to the identity on any precompact set. -/
theorem IsNuclearSpace.hasApproximationProperty {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [h : IsNuclearSpace 𝕜 E] :
    HasApproximationProperty 𝕜 E := by
  have : ContinuousSMul ℝ E :=
    ⟨by
      have hcont : Continuous (fun p : ℝ × E ↦ ((p.1 : 𝕜)) • p.2) :=
        continuous_smul.comp ((RCLike.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)
      simpa only [algebraMap_smul] using hcont⟩
  have : LocallyConvexSpace 𝕜 E :=
    LocallyConvexSpace.ofBases 𝕜 E (fun _ ↦ id) (fun x t ↦ t ∈ 𝓝 x ∧ Convex ℝ t)
      (fun x ↦ LocallyConvexSpace.convex_basis (𝕜 := ℝ) x) fun _ _ ht ↦
        convex_RCLike_iff_convex_real.mpr ht.2
  have : PolynormableSpace 𝕜 E := inferInstance
  rw [hasApproximationProperty_iff]
  intro K hK U hU
  obtain ⟨p, hp_cont, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.1 hU
  obtain ⟨q, hq_cont, hq_hilb, hpq⟩ := h.exists_isHilbert_between hp_cont
  let : InnerProductSpace 𝕜 q.LocalCompletion :=
    Seminorm.LocalCompletion.innerProductSpace hq_hilb
  let π : E →L[𝕜] q.LocalCompletion :=
    ⟨q.toLocalCompletion, q.continuous_toLocalCompletion hq_cont⟩
  have htot : TotallyBounded (π '' K) :=
    isPrecompactSet_iff_totallyBounded.1 (hK.image_continuousLinearMap π)
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded htot 1 one_pos
  let V : Submodule 𝕜 q.LocalCompletion := Submodule.span 𝕜 t
  have : FiniteDimensional 𝕜 V := FiniteDimensional.span_of_finite 𝕜 ht_fin
  have hV_closed : IsClosed (V : Set q.LocalCompletion) := Submodule.isClosed_of_finiteDimensional V
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have hV_range : V ≤ LinearMap.range q.toLocalCompletion := by
    refine Submodule.span_le.2 (ht_sub.trans ?_)
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  let b := Module.finBasis 𝕜 V
  have hlift : ∀ i : Fin (Module.finrank 𝕜 V),
      ∃ v : E, q.toLocalCompletion v = (b i : q.LocalCompletion) :=
    fun i ↦ hV_range (b i).2
  choose v hv using hlift
  let φ : Fin (Module.finrank 𝕜 V) → StrongDual 𝕜 E :=
    fun i ↦ ((b.coord i).toContinuousLinearMap.comp V.orthogonalProjectionOnto).comp π
  let F : E →L[𝕜] E := ∑ i, (φ i).smulRight (v i)
  have hF_fin : F ∈ finiteRankCLM 𝕜 E E :=
    mem_finiteRankCLM_iff_exists_sum.2 ⟨Module.finrank 𝕜 V, φ, v, rfl⟩
  have hπF : ∀ x : E, q.toLocalCompletion (F x) = V.starProjection (π x) := fun x ↦ by
    have hsum : q.toLocalCompletion (F x) =
        ∑ i, b.repr (V.orthogonalProjectionOnto (π x)) i • (b i : q.LocalCompletion) := by
      simp [F, φ, map_sum, map_smul, hv]
    rw [hsum, V.starProjection_apply]
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congr_arg Subtype.val (b.sum_repr (V.orthogonalProjectionOnto (π x)))
  refine ⟨F, hF_fin, fun x hx ↦ hpU ?_⟩
  rw [Seminorm.mem_ball_zero]
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.1 (hcover ⟨x, hx, rfl⟩)
  rw [Metric.mem_ball] at hxz
  have hq_lt : q (F x - x) < 1 := by
    rw [← Seminorm.norm_toLocalCompletion q, map_sub, hπF x, norm_sub_rev]
    calc
      ‖π x - V.starProjection (π x)‖ = dist (π x) (V.starProjection (π x)) :=
        (dist_eq_norm _ _).symm
      _ = Metric.infDist (π x) (V : Set q.LocalCompletion) :=
        V.dist_starProjection_eq_infDist (π x)
      _ ≤ dist (π x) z := Metric.infDist_le_dist_of_mem (Submodule.subset_span hzt)
      _ < 1 := hxz
  exact (hpq (F x - x)).trans_lt hq_lt

end KeyExamples

end ApproximationProperty

end LocallyConvex

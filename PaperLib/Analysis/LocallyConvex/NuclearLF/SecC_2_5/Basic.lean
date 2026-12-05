/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Foundations for the Finest Locally Convex Topology

This module develops the core topological vector space theory of the finest locally convex topology
`TauCeti.finestLocallyConvexTopology` on a vector space over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, together with finite-dimensional Hausdorff uniqueness, weighted $\ell^1$ seminorms
associated to a Hamel basis, the bundled carrier `LocallyConvex.FinestSpace`, and equivalences for
countable linear generation.

## Main declarations

- `LocallyConvex.unique_t2_tvs_topology_of_finiteDimensional`,
  `LocallyConvex.t2_tvs_topology_eq_finestLocallyConvexTopology_of_finiteDimensional`: uniqueness
  of the Hausdorff topological vector space topology on a finite-dimensional space.
- `Seminorm.weightedL1`: weighted $\ell^1$ seminorm associated to a Hamel basis and a weight
  function `ι → ℝ≥0`, dominating every seminorm on the space.
- `LocallyConvex.FinestLocallyConvexTopology`:
  - `continuousSMul`, `locallyConvexSpace`, `polynormableSpace`, `continuous_seminorm`,
    `withSeminorms_all`, `withSeminorms_weightedL1`, `withSeminorms_all_iff_eq`: seminorm
    generation of the finest locally convex topology.
  - `eq_final_finiteDimensional`, `eq_final_lines`: descriptions as the locally convex inductive
    limit of all finite-dimensional subspaces and as the locally convex direct sum of lines.
  - `continuous_linearMap`, `strongDualEquivDual`, `bijective_coeLM_strongDual`,
    `separatingDual`, `t2Space`, `barrelledSpace`, `bornologicalSpace`: continuity of arbitrary
    linear maps, algebraic dual identification, separation, barrelledness, and bornologicity.
  - `isTopCompl_of_isCompl`, `closedComplemented`, `isClosed_submodule`, `induced_subtype_eq`,
    `quotient_eq`, `completeSpace`: closedness and topological complementation of every subspace,
    hereditary permanence on subspaces and quotients, and completeness in arbitrary dimension.
- `LocallyConvex.FinestSpace`: canonical bundled carrier carrying
  `TauCeti.finestLocallyConvexTopology` with its standard locally convex, uniform, and completeness
  instances.
- `Submodule.exists_countable_span_iff_countable_basisIndex`,
  `Submodule.exists_countable_span_iff_rank_le_aleph0`,
  `Submodule.exists_countable_span_iff_exists_monotone_finiteDimensional`: characterizations of
  countably linearly generated vector spaces.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped BigOperators Cardinal ComplexOrder NNReal Pointwise Uniformity

/-! ### Uniqueness of Hausdorff TVS topology in finite dimensions -/

section FiniteDimensionalUniqueness

namespace LocallyConvex

/-- Every finite-dimensional vector space over a complete nontrivially normed field admits at most
one Hausdorff topological vector space topology. -/
theorem unique_t2_tvs_topology_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [FiniteDimensional 𝕜 E]
    (t₁ t₂ : TopologicalSpace E)
    [@IsTopologicalAddGroup E t₁ _] [@ContinuousSMul 𝕜 E _ _ t₁] [@T2Space E t₁]
    [@IsTopologicalAddGroup E t₂ _] [@ContinuousSMul 𝕜 E _ _ t₂] [@T2Space E t₂] :
    t₁ = t₂ := by
  have h₁ : t₁ = moduleTopology 𝕜 E := by
    let _ : TopologicalSpace E := t₁
    have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := E)
    exact eq_moduleTopology 𝕜 E
  have h₂ : t₂ = moduleTopology 𝕜 E := by
    let _ : TopologicalSpace E := t₂
    have := isModuleTopologyOfFiniteDimensional (𝕜 := 𝕜) (E := E)
    exact eq_moduleTopology 𝕜 E
  exact h₁.trans h₂.symm

end LocallyConvex

end FiniteDimensionalUniqueness

/-! ### Weighted $\ell^1$ seminorms on a Hamel basis -/

section WeightedL1

namespace Seminorm

variable {𝕜 E ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]

private lemma weightedL1_sum_subset (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (x : E)
    {s : Finset ι} (hs : (b.repr x).support ⊆ s) :
    ∑ i ∈ (b.repr x).support, (w i : ℝ) * ‖b.repr x i‖ =
      ∑ i ∈ s, (w i : ℝ) * ‖b.repr x i‖ := by
  refine Finset.sum_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, norm_zero, mul_zero]

/-- The weighted $\ell^1$ seminorm associated to a Hamel basis `b : Module.Basis ι 𝕜 E` and
nonnegative weights `w : ι → ℝ≥0`, given by $x \mapsto \sum_i w_i \|(b.\mathrm{repr}\,x)_i\|$. -/
noncomputable def weightedL1 (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) : Seminorm 𝕜 E where
  toFun x := ∑ i ∈ (b.repr x).support, (w i : ℝ) * ‖b.repr x i‖
  map_zero' := by simp
  add_le' x y := by
    classical
    let s : Finset ι := (b.repr x).support ∪ (b.repr y).support
    have hxy : (b.repr (x + y)).support ⊆ s := by
      rw [map_add]
      exact Finsupp.support_add
    rw [weightedL1_sum_subset b w (x + y) hxy,
      weightedL1_sum_subset b w x Finset.subset_union_left,
      weightedL1_sum_subset b w y Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [map_add, Finsupp.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (w i).coe_nonneg
  neg' x := by simp
  smul' c x := by
    have hsub : (b.repr (c • x)).support ⊆ (b.repr x).support := by
      rw [map_smul]
      exact Finsupp.support_smul
    rw [weightedL1_sum_subset b w (c • x) hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul]
    ring

/-- Definitional formula for `Seminorm.weightedL1`. -/
theorem weightedL1_def (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (x : E) :
    weightedL1 b w x = ∑ i ∈ (b.repr x).support, (w i : ℝ) * ‖b.repr x i‖ := rfl

/-- Over any finite set `s` containing `(b.repr x).support`, `weightedL1 b w x` is the finite sum
over `s`. -/
theorem weightedL1_eq_sum_of_support_subset (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (x : E)
    {s : Finset ι} (hs : (b.repr x).support ⊆ s) :
    weightedL1 b w x = ∑ i ∈ s, (w i : ℝ) * ‖b.repr x i‖ :=
  weightedL1_sum_subset b w x hs

/-- On a basis vector `b i`, `weightedL1 b w` evaluates to `w i`. -/
@[simp, grind =]
theorem weightedL1_basis (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (i : ι) :
    weightedL1 b w (b i) = w i := by
  classical
  rw [weightedL1_eq_sum_of_support_subset b w (b i) (s := {i})]
  · simp
  · intro j hj
    rw [b.repr_self, Finsupp.mem_support_iff] at hj
    exact Finset.mem_singleton.mpr (by by_contra hne; exact hj (Finsupp.single_eq_of_ne hne))

/-- Pointwise monotonicity of `weightedL1 b w` in the weight function `w`. -/
theorem weightedL1_mono (b : Module.Basis ι 𝕜 E) {w₁ w₂ : ι → ℝ≥0} (h : w₁ ≤ w₂) :
    weightedL1 b w₁ ≤ weightedL1 b w₂ := fun _ ↦
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (h i)) (norm_nonneg _)

/-- Every single weighted coordinate term is bounded above by `weightedL1 b w x`. -/
theorem mul_norm_repr_le_weightedL1 (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (x : E) (i : ι) :
    (w i : ℝ) * ‖b.repr x i‖ ≤ weightedL1 b w x := by
  by_cases hi : i ∈ (b.repr x).support
  · exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (w j).coe_nonneg (norm_nonneg _)) hi
  · rw [Finsupp.notMem_support_iff.mp hi, norm_zero, mul_zero]
    exact apply_nonneg _ _

/-- Every finite partial sum of weighted coordinate norms is bounded by `weightedL1 b w x`. -/
theorem finset_sum_le_weightedL1 (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (x : E) (s : Finset ι) :
    ∑ i ∈ s, (w i : ℝ) * ‖b.repr x i‖ ≤ weightedL1 b w x := by
  classical
  rw [weightedL1_eq_sum_of_support_subset b w x (s := s ∪ (b.repr x).support)
    Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun i _ _ ↦ mul_nonneg (w i).coe_nonneg (norm_nonneg _)

/-- Every seminorm `q : Seminorm 𝕜 E` is dominated by `weightedL1 b` with weights `i ↦ q (b i)`. -/
theorem le_weightedL1 (b : Module.Basis ι 𝕜 E) (q : Seminorm 𝕜 E) :
    q ≤ weightedL1 b (fun i ↦ ⟨q (b i), apply_nonneg q (b i)⟩) := fun x ↦ by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  calc q (∑ i ∈ (b.repr x).support, b.repr x i • b i)
      ≤ ∑ i ∈ (b.repr x).support, q (b.repr x i • b i) :=
        Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _
    _ = ∑ i ∈ (b.repr x).support, q (b i) * ‖b.repr x i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul_eq_mul, mul_comm]
    _ = weightedL1 b (fun i ↦ ⟨q (b i), apply_nonneg q (b i)⟩) x := rfl

/-- The family `weightedL1 b` is directed upward under the pointwise seminorm order. -/
theorem directed_weightedL1 (b : Module.Basis ι 𝕜 E) : Directed (· ≤ ·) (weightedL1 b) :=
  fun w₁ w₂ ↦ ⟨w₁ ⊔ w₂, weightedL1_mono b le_sup_left, weightedL1_mono b le_sup_right⟩

end Seminorm

end WeightedL1

/-! ### Core properties of `TauCeti.finestLocallyConvexTopology` -/

namespace LocallyConvex.FinestLocallyConvexTopology

section BasicTopology

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

private lemma finestLocallyConvexTopology_eq_final_empty :
    TauCeti.finestLocallyConvexTopology E =
      TauCeti.finalLocallyConvexTopology (E := fun _ : Empty ↦ 𝕜)
        (fun i : Empty ↦ (Empty.elim i : 𝕜 →ₗ[𝕜] E).restrictScalars ℝ) :=
  le_antisymm (TauCeti.FinestLocallyConvexTopology.le _)
    ((TauCeti.FinalLocallyConvexTopology.le_iff _ _).mpr fun i ↦ Empty.elim i)

/-- Scalar multiplication by $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is jointly continuous
for `TauCeti.finestLocallyConvexTopology E`. -/
theorem continuousSMul :
    @ContinuousSMul 𝕜 E _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvexTopology_eq_final_empty (𝕜 := 𝕜)]
  exact TauCeti.FinalLocallyConvexTopology.continuousSMul (E := fun _ : Empty ↦ 𝕜)
    (Empty.elim : ∀ i : Empty, 𝕜 →ₗ[𝕜] E)

/-- `TauCeti.finestLocallyConvexTopology E` is locally convex over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem locallyConvexSpace :
    @LocallyConvexSpace 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvexTopology_eq_final_empty (𝕜 := 𝕜)]
  exact TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (E := fun _ : Empty ↦ 𝕜)
    (Empty.elim : ∀ i : Empty, 𝕜 →ₗ[𝕜] E)

/-- `TauCeti.finestLocallyConvexTopology E` is polynormable over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem polynormableSpace :
    @PolynormableSpace 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvexTopology_eq_final_empty (𝕜 := 𝕜)]
  exact TauCeti.FinalLocallyConvexTopology.polynormableSpace (E := fun _ : Empty ↦ 𝕜)
    (Empty.elim : ∀ i : Empty, 𝕜 →ₗ[𝕜] E)

/-- Every $\mathbb{K}$-seminorm on `E` is continuous for `TauCeti.finestLocallyConvexTopology E`. -/
theorem continuous_seminorm (p : Seminorm 𝕜 E) :
    @Continuous E ℝ (TauCeti.finestLocallyConvexTopology E) _ p := by
  rw [finestLocallyConvexTopology_eq_final_empty (𝕜 := 𝕜)]
  exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (E := fun _ : Empty ↦ 𝕜)
    (Empty.elim : ∀ i : Empty, 𝕜 →ₗ[𝕜] E) p).mpr fun i ↦ Empty.elim i

/-- `TauCeti.finestLocallyConvexTopology E` is generated by the family of all $\mathbb{K}$-seminorms
on `E`. -/
theorem withSeminorms_all :
    @WithSeminorms 𝕜 E (Seminorm 𝕜 E) _ _ _ (id : SeminormFamily 𝕜 E (Seminorm 𝕜 E))
      (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  let _ : PolynormableSpace 𝕜 E := polynormableSpace
  refine IsFundamentalSeminormSystem.withSeminorms ⟨continuous_seminorm, fun q _ ↦ ?_⟩
  exact ⟨q, 1, one_pos, by simp⟩

/-- A topology on `E` is generated by the family of all $\mathbb{K}$-seminorms if and only if it
equals `TauCeti.finestLocallyConvexTopology E`. -/
theorem withSeminorms_all_iff_eq [t : TopologicalSpace E] :
    WithSeminorms (id : SeminormFamily 𝕜 E (Seminorm 𝕜 E)) ↔
      t = TauCeti.finestLocallyConvexTopology E := by
  constructor
  · intro ht
    have hfin : TauCeti.finestLocallyConvexTopology E =
        (SeminormFamily.moduleFilterBasis (id : SeminormFamily 𝕜 E (Seminorm 𝕜 E))).topology :=
      @WithSeminorms.topology_eq_withSeminorms 𝕜 E (Seminorm 𝕜 E) _ _ _ id
        (TauCeti.finestLocallyConvexTopology E) withSeminorms_all
    exact ht.topology_eq_withSeminorms.trans hfin.symm
  · rintro rfl
    exact withSeminorms_all

/-- For any Hamel basis `b : Module.Basis ι 𝕜 E`, the weighted $\ell^1$ seminorms
`Seminorm.weightedL1 b` generate `TauCeti.finestLocallyConvexTopology E`. -/
theorem withSeminorms_weightedL1 {ι : Type*} (b : Module.Basis ι 𝕜 E) :
    @WithSeminorms 𝕜 E (ι → ℝ≥0) _ _ _ (Seminorm.weightedL1 b)
      (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  let _ : PolynormableSpace 𝕜 E := polynormableSpace
  refine IsFundamentalSeminormSystem.withSeminorms
    ⟨fun w ↦ continuous_seminorm (Seminorm.weightedL1 b w), fun q _ ↦ ?_⟩
  exact ⟨fun i ↦ ⟨q (b i), apply_nonneg q (b i)⟩, 1, one_pos, by
    simpa only [one_smul] using Seminorm.le_weightedL1 b q⟩

/-- `TauCeti.finestLocallyConvexTopology E` coincides with the locally convex inductive limit of
all finite-dimensional $\mathbb{K}$-linear subspaces of `E`, each equipped with any Hausdorff
topological vector space topology. -/
theorem eq_final_finiteDimensional
    (tS : ∀ S : { S : Submodule 𝕜 E // FiniteDimensional 𝕜 S }, TopologicalSpace S.1)
    [∀ S, @IsTopologicalAddGroup S.1 (tS S) _]
    [∀ S, @ContinuousSMul 𝕜 S.1 _ _ (tS S)]
    [∀ S, @T2Space S.1 (tS S)] :
    TauCeti.finestLocallyConvexTopology E =
      @TauCeti.finalLocallyConvexTopology { S : Submodule 𝕜 E // FiniteDimensional 𝕜 S }
        (fun S ↦ S.1) E _ _ tS _ _ (fun S ↦ S.1.subtype.restrictScalars ℝ) := by
  refine le_antisymm (TauCeti.FinestLocallyConvexTopology.le _) ?_
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  let _ : ContinuousSMul 𝕜 E := continuousSMul
  refine (@TauCeti.FinalLocallyConvexTopology.le_iff
    { S : Submodule 𝕜 E // FiniteDimensional 𝕜 S } (fun S ↦ S.1) E _ _ tS _ _
    (fun S ↦ S.1.subtype.restrictScalars ℝ) (TauCeti.finestLocallyConvexTopology E)
    inferInstance inferInstance inferInstance).mpr fun S ↦ ?_
  let _ : TopologicalSpace S.1 := tS S
  have : FiniteDimensional 𝕜 S.1 := S.2
  exact LinearMap.continuous_of_finiteDimensional S.1.subtype

/-- For any Hamel basis `b : Module.Basis ι 𝕜 E`, `TauCeti.finestLocallyConvexTopology E` coincides
with the locally convex direct sum of the lines `c ↦ c • b i`. -/
theorem eq_final_lines {ι : Type*} (b : Module.Basis ι 𝕜 E) :
    TauCeti.finestLocallyConvexTopology E =
      TauCeti.finalLocallyConvexTopology
        (fun i : ι ↦ (LinearMap.toSpanSingleton 𝕜 E (b i)).restrictScalars ℝ) := by
  refine le_antisymm (TauCeti.FinestLocallyConvexTopology.le _) ?_
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  let _ : ContinuousSMul 𝕜 E := continuousSMul
  refine (TauCeti.FinalLocallyConvexTopology.le_iff
    (fun i : ι ↦ (LinearMap.toSpanSingleton 𝕜 E (b i)).restrictScalars ℝ)
    (TauCeti.finestLocallyConvexTopology E)).mpr fun i ↦ ?_
  exact continuous_id.smul continuous_const

/-- Every $\mathbb{K}$-linear map out of a space carrying `TauCeti.finestLocallyConvexTopology E`
into any locally convex topological vector space `M` is continuous. -/
theorem continuous_linearMap {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module ℝ M]
    [IsScalarTower ℝ 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M] (T : E →ₗ[𝕜] M) :
    @Continuous E M (TauCeti.finestLocallyConvexTopology E) inferInstance T :=
  TauCeti.FinestLocallyConvexTopology.continuous (T.restrictScalars ℝ)

end BasicTopology

section ExplicitTopology

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- When `E` carries `TauCeti.finestLocallyConvexTopology E`, every linear map into a locally
convex space `M` is continuous. -/
theorem continuous_of_eq {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module ℝ M]
    [IsScalarTower ℝ 𝕜 M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M]
    (ht : t = TauCeti.finestLocallyConvexTopology E) (T : E →ₗ[𝕜] M) : Continuous T := by
  subst ht
  exact continuous_linearMap T

/-- When `E` carries `TauCeti.finestLocallyConvexTopology E`, the continuous dual `StrongDual 𝕜 E`
is linearly equivalent to the algebraic dual `Module.Dual 𝕜 E`. -/
def strongDualEquivDual (ht : t = TauCeti.finestLocallyConvexTopology E) :
    StrongDual 𝕜 E ≃ₗ[𝕜] Module.Dual 𝕜 E where
  toFun φ := φ.toLinearMap
  invFun φ := ⟨φ, continuous_of_eq ht φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem strongDualEquivDual_apply (ht : t = TauCeti.finestLocallyConvexTopology E)
    (φ : StrongDual 𝕜 E) (x : E) :
    strongDualEquivDual ht φ x = φ x := rfl

@[simp]
theorem strongDualEquivDual_symm_apply (ht : t = TauCeti.finestLocallyConvexTopology E)
    (φ : Module.Dual 𝕜 E) (x : E) :
    (strongDualEquivDual ht).symm φ x = φ x := rfl

/-- The canonical inclusion `StrongDual 𝕜 E →ₗ[𝕜] Module.Dual 𝕜 E` is bijective when `E` carries
`TauCeti.finestLocallyConvexTopology E`. -/
theorem bijective_coeLM_strongDual (ht : t = TauCeti.finestLocallyConvexTopology E) :
    Function.Bijective (ContinuousLinearMap.coeLM 𝕜 : StrongDual 𝕜 E →ₗ[𝕜] Module.Dual 𝕜 E) :=
  (strongDualEquivDual ht).bijective

/-- A space carrying `TauCeti.finestLocallyConvexTopology E` has a separating continuous dual. -/
theorem separatingDual (ht : t = TauCeti.finestLocallyConvexTopology E) :
    SeparatingDual 𝕜 E := by
  refine ⟨fun {x} hx ↦ ?_⟩
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have hne : b.repr x ≠ 0 := fun h ↦ hx (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(strongDualEquivDual ht).symm (b.coord i), by simpa using hi⟩

/-- `TauCeti.finestLocallyConvexTopology E` is barrelled over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem barrelledSpace (ht : t = TauCeti.finestLocallyConvexTopology E) :
    BarrelledSpace 𝕜 E := by
  subst ht
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact ⟨fun p _ ↦ continuous_seminorm p⟩

/-- `TauCeti.finestLocallyConvexTopology E` is bornological over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem bornologicalSpace (ht : t = TauCeti.finestLocallyConvexTopology E) :
    BornologicalSpace 𝕜 E := by
  subst ht
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact ⟨fun p _ ↦ continuous_seminorm p⟩

/-- Every algebraic complement pair `(S, T)` in `E` is a topological complement pair for
`TauCeti.finestLocallyConvexTopology E`. -/
theorem isTopCompl_of_isCompl (ht : t = TauCeti.finestLocallyConvexTopology E)
    {S T : Submodule 𝕜 E} (h : IsCompl S T) : S.IsTopCompl T :=
  ⟨h, by
    subst ht
    let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    exact continuous_linearMap (S.projection T h)⟩

/-- Every $\mathbb{K}$-linear subspace of `E` is topologically complemented for
`TauCeti.finestLocallyConvexTopology E`. -/
theorem closedComplemented (ht : t = TauCeti.finestLocallyConvexTopology E)
    (S : Submodule 𝕜 E) : S.ClosedComplemented := by
  obtain ⟨T, hST⟩ := S.exists_isCompl
  exact (isTopCompl_of_isCompl ht hST).closedComplemented

end ExplicitTopology

section RealHausdorff

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [t : TopologicalSpace E]

/-- `TauCeti.finestLocallyConvexTopology E` is Hausdorff. -/
theorem t2Space (ht : t = TauCeti.finestLocallyConvexTopology E) : T2Space E := by
  have : SeparatingDual ℝ E := separatingDual ht
  exact SeparatingDual.t2Space (R := ℝ)

end RealHausdorff

section ClosedSubmodule

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- Every $\mathbb{K}$-linear subspace of `E` is closed for
`TauCeti.finestLocallyConvexTopology E`. -/
theorem isClosed_submodule (ht : t = TauCeti.finestLocallyConvexTopology E)
    (S : Submodule 𝕜 E) : IsClosed (S : Set E) := by
  obtain ⟨T, hTS⟩ := S.exists_isCompl
  have hT2 : T2Space E := t2Space ht
  have : T1Space T := inferInstance
  exact (isTopCompl_of_isCompl ht hTS.symm).isClosed'

end ClosedSubmodule

section SubspaceAndQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

private lemma locallyConvexSpace_quotient_aux [TopologicalSpace E] [IsTopologicalAddGroup E]
    [LocallyConvexSpace ℝ E] (S : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ S) := by
  let qR : E →ₗ[ℝ] E ⧸ S := S.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ S) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using S.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (S.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

/-- The subspace topology inherited by any $\mathbb{K}$-linear subspace `S ≤ E` from
`TauCeti.finestLocallyConvexTopology E` equals `TauCeti.finestLocallyConvexTopology S`. -/
theorem induced_subtype_eq (S : Submodule 𝕜 E) :
    TopologicalSpace.induced (S.subtype : S → E) (TauCeti.finestLocallyConvexTopology E) =
      TauCeti.finestLocallyConvexTopology S := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hST⟩ := S.exists_isCompl
    let p : E →ₗ[𝕜] S := S.projectionOnto T hST
    have hp : @Continuous E S (TauCeti.finestLocallyConvexTopology E)
        (TauCeti.finestLocallyConvexTopology S) p := by
      let _ : TopologicalSpace S := TauCeti.finestLocallyConvexTopology S
      exact continuous_linearMap p
    have hcomp : @Continuous S S
        (TopologicalSpace.induced (S.subtype : S → E) (TauCeti.finestLocallyConvexTopology E))
        (TauCeti.finestLocallyConvexTopology S) (p ∘ S.subtype) :=
      @Continuous.comp S E S
        (TopologicalSpace.induced (S.subtype : S → E) (TauCeti.finestLocallyConvexTopology E))
        (TauCeti.finestLocallyConvexTopology E) (TauCeti.finestLocallyConvexTopology S)
        S.subtype p hp
        (@continuous_induced_dom S E S.subtype (TauCeti.finestLocallyConvexTopology E))
    have hid : (p ∘ S.subtype : S → S) = id := by
      funext x
      exact Submodule.projectionOnto_apply_left hST x
    rw [hid] at hcomp
    exact (@continuous_id_iff_le S _ _).mp hcomp
  · have hsub : @Continuous S E (TauCeti.finestLocallyConvexTopology S)
        (TauCeti.finestLocallyConvexTopology E) S.subtype := by
      let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
      exact continuous_linearMap S.subtype
    exact (@continuous_iff_le_induced S E (S.subtype : S → E)
      (TauCeti.finestLocallyConvexTopology S) (TauCeti.finestLocallyConvexTopology E)).mp hsub

/-- The quotient topology inherited by `E ⧸ S` from `TauCeti.finestLocallyConvexTopology E` equals
`TauCeti.finestLocallyConvexTopology (E ⧸ S)`. -/
theorem quotient_eq (S : Submodule 𝕜 E) :
    TopologicalSpace.coinduced (S.mkQ : E → E ⧸ S) (TauCeti.finestLocallyConvexTopology E) =
      TauCeti.finestLocallyConvexTopology (E ⧸ S) := by
  have hcoind_eq :
      TopologicalSpace.coinduced (S.mkQ : E → E ⧸ S) (TauCeti.finestLocallyConvexTopology E) =
        @instTopologicalSpaceQuotient E (Submodule.quotientRel S)
          (TauCeti.finestLocallyConvexTopology E) := rfl
  refine le_antisymm ?_ ?_
  · have hmkQ : @Continuous E (E ⧸ S) (TauCeti.finestLocallyConvexTopology E)
        (TauCeti.finestLocallyConvexTopology (E ⧸ S)) S.mkQ := by
      let _ : TopologicalSpace (E ⧸ S) := TauCeti.finestLocallyConvexTopology (E ⧸ S)
      exact continuous_linearMap S.mkQ
    exact (@continuous_iff_coinduced_le E (E ⧸ S) (S.mkQ : E → E ⧸ S)
      (TauCeti.finestLocallyConvexTopology E)
      (TauCeti.finestLocallyConvexTopology (E ⧸ S))).mp hmkQ
  · rw [hcoind_eq]
    let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have : ContinuousSMul 𝕜 E := continuousSMul
    have : ContinuousSMul ℝ (E ⧸ S) := IsScalarTower.continuousSMul 𝕜
    have : LocallyConvexSpace ℝ (E ⧸ S) := locallyConvexSpace_quotient_aux S
    exact TauCeti.FinestLocallyConvexTopology.le _

end SubspaceAndQuotient

section Completeness

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private lemma cauchy_exists_mem_weightedL1_lt [u : UniformSpace E] [IsUniformAddGroup E]
    (ht : u.toTopologicalSpace = TauCeti.finestLocallyConvexTopology E)
    {F : Filter E} (hF : Cauchy F) (p : Seminorm ℝ E) {r : ℝ} (hr : 0 < r) :
    ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, p (x - y) < r := by
  have hp_cont : Continuous p := by
    rw [ht]
    exact continuous_seminorm p
  have hball : p.ball 0 r ∈ 𝓝 (0 : E) := p.ball_mem_nhds hp_cont hr
  have hent : { xy : E × E | xy.1 - xy.2 ∈ p.ball 0 r } ∈ 𝓤 E := by
    rw [uniformity_eq_comap_nhds_zero_swapped E]
    exact Filter.mem_comap.mpr ⟨p.ball 0 r, hball, fun _ h ↦ h⟩
  obtain ⟨S, hSF, hSsub⟩ := Filter.mem_prod_self_iff.mp (hF.2 hent)
  refine ⟨S, hSF, fun x hx y hy ↦ ?_⟩
  have hmem : (x, y) ∈ { xy : E × E | xy.1 - xy.2 ∈ p.ball 0 r } :=
    hSsub (Set.mk_mem_prod hx hy)
  simpa only [Set.mem_ofPred_eq, Seminorm.mem_ball_zero] using hmem

/-- Every real vector space equipped with a compatible group uniformity inducing
`TauCeti.finestLocallyConvexTopology E` is complete (in arbitrary dimension). -/
theorem completeSpace [u : UniformSpace E] [IsUniformAddGroup E]
    (ht : u.toTopologicalSpace = TauCeti.finestLocallyConvexTopology E) : CompleteSpace E := by
  classical
  refine ⟨fun {F} hF ↦ ?_⟩
  have : NeBot F := hF.1
  let b := Module.Basis.ofVectorSpace ℝ E
  let ι := Module.Basis.ofVectorSpaceIndex ℝ E
  have hcoord_uc : ∀ i : ι, UniformContinuous (b.coord i) := fun i ↦
    uniformContinuous_of_continuousAt_zero (b.coord i).toAddMonoidHom
      (continuous_of_eq (t := u.toTopologicalSpace) ht (b.coord i)).continuousAt
  have hcoord_lim : ∀ i : ι, ∃ c : ℝ, Tendsto (b.coord i) F (𝓝 c) := fun i ↦ by
    obtain ⟨c, hc⟩ := CompleteSpace.complete (hF.map (hcoord_uc i))
    exact ⟨c, hc⟩
  choose c hc using hcoord_lim
  have hfin : { i : ι | c i ≠ 0 }.Finite := by
    by_contra hinf
    let emb : ℕ ↪ ↥{ i : ι | c i ≠ 0 } := Set.Infinite.natEmbedding _ hinf
    let σ : ℕ ↪ ι := emb.trans (Function.Embedding.subtype _)
    have hσ_mem : ∀ n : ℕ, c (σ n) ≠ 0 := fun n ↦ (emb n).2
    let w : ι → ℝ≥0 := fun i ↦
      if h : ∃ n : ℕ, σ n = i then
        ⟨((h.choose : ℝ) + 1) / ‖c i‖,
          div_nonneg (by positivity) (norm_nonneg _)⟩
      else 0
    have hw_apply : ∀ n : ℕ, (w (σ n) : ℝ) = ((n : ℝ) + 1) / ‖c (σ n)‖ := fun n ↦ by
      have hex : ∃ m : ℕ, σ m = σ n := ⟨n, rfl⟩
      have hch : hex.choose = n := σ.injective hex.choose_spec
      simp only [w, hex, ↓reduceDIte, hch]
      rfl
    let p : Seminorm ℝ E := Seminorm.weightedL1 b w
    obtain ⟨S, hSF, hS⟩ := cauchy_exists_mem_weightedL1_lt ht hF p zero_lt_one
    obtain ⟨x₀, hx₀S⟩ := hF.1.nonempty_of_mem hSF
    let pre : Finset ℕ := (b.repr x₀).support.preimage σ (σ.injective.injOn)
    let N : ℕ := max 2 (pre.sup id + 1)
    have hN_ge : 2 ≤ N := le_max_left _ _
    have hN_notMem : σ N ∉ (b.repr x₀).support := by
      intro hmem
      have hpre : N ∈ pre := Finset.mem_preimage.mpr hmem
      have hle : N ≤ pre.sup id := Finset.le_sup (f := id) hpre
      have hgt : pre.sup id + 1 ≤ N := le_max_right _ _
      omega
    have hc_pos : 0 < ‖c (σ N)‖ := norm_pos_iff.mpr (hσ_mem N)
    have hcoord_near : { y : E | ‖b.coord (σ N) y - c (σ N)‖ < ‖c (σ N)‖ / 2 } ∈ F := by
      have hball : Metric.ball (c (σ N)) (‖c (σ N)‖ / 2) ∈ 𝓝 (c (σ N)) :=
        Metric.ball_mem_nhds _ (half_pos hc_pos)
      exact Filter.mem_of_superset (hc (σ N) hball) fun y hy ↦ by
        rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
        exact hy
    obtain ⟨y, hyS, hyN⟩ := hF.1.nonempty_of_mem (Filter.inter_mem hSF hcoord_near)
    have hy_ge : ‖c (σ N)‖ / 2 < ‖b.repr y (σ N)‖ := by
      have htri := norm_sub_norm_le (c (σ N)) (b.coord (σ N) y)
      rw [norm_sub_rev] at htri
      have hrepr : b.coord (σ N) y = b.repr y (σ N) := rfl
      have hyN' : ‖b.repr y (σ N) - c (σ N)‖ < ‖c (σ N)‖ / 2 := hyN
      rw [hrepr] at htri
      linarith
    have hx₀_zero : b.repr x₀ (σ N) = 0 := Finsupp.notMem_support_iff.mp hN_notMem
    have hsub_ge : (3 / 2 : ℝ) < p (y - x₀) := by
      have hsingle := Seminorm.mul_norm_repr_le_weightedL1 b w (y - x₀) (σ N)
      rw [map_sub, Finsupp.sub_apply, hx₀_zero, sub_zero, hw_apply N] at hsingle
      have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      have hmul : (((N : ℝ) + 1) / ‖c (σ N)‖) * (‖c (σ N)‖ / 2) <
          (((N : ℝ) + 1) / ‖c (σ N)‖) * ‖b.repr y (σ N)‖ :=
        mul_lt_mul_of_pos_left hy_ge (div_pos (by positivity) hc_pos)
      have hsimp : (((N : ℝ) + 1) / ‖c (σ N)‖) * (‖c (σ N)‖ / 2) = ((N : ℝ) + 1) / 2 := by
        field_simp [hc_pos.ne']
      linarith
    have hlt := hS y hyS x₀ hx₀S
    linarith
  let x : E := b.repr.symm (Finsupp.ofSupportFinite c hfin)
  have hx_repr : ∀ i : ι, b.repr x i = c i := fun i ↦ by
    simp only [x, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨x, ?_⟩
  have hws : WithSeminorms (Seminorm.weightedL1 b) := by
    change @WithSeminorms ℝ E (ι → ℝ≥0) _ _ _ (Seminorm.weightedL1 b) u.toTopologicalSpace
    rw [ht]
    exact withSeminorms_weightedL1 b
  change Tendsto id F (𝓝 x)
  rw [hws.tendsto_nhds id x]
  intro w ε hε
  obtain ⟨S, hSF, hS⟩ := cauchy_exists_mem_weightedL1_lt ht hF (Seminorm.weightedL1 b w)
    (half_pos hε)
  obtain ⟨y₀, hy₀S⟩ := hF.1.nonempty_of_mem hSF
  let J : Finset ι := (b.repr y₀).support ∪ (b.repr x).support
  have hJ_sub : (b.repr (y₀ - x)).support ⊆ J := by
    rw [map_sub]
    exact Finsupp.support_sub
  have hsum_tendsto : Tendsto (fun y : E ↦ ∑ i ∈ J, (w i : ℝ) * ‖b.repr y₀ i - b.repr y i‖)
      F (𝓝 (∑ i ∈ J, (w i : ℝ) * ‖b.repr y₀ i - c i‖)) := by
    refine tendsto_finsetSum J fun i _ ↦ ?_
    exact tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hc i)).norm)
  have hsum_le : ∀ᶠ y in F, ∑ i ∈ J, (w i : ℝ) * ‖b.repr y₀ i - b.repr y i‖ ≤ ε / 2 := by
    filter_upwards [hSF] with y hyS
    have hpart := Seminorm.finset_sum_le_weightedL1 b w (y₀ - y) J
    have heq : ∑ i ∈ J, (w i : ℝ) * ‖b.repr y₀ i - b.repr y i‖ =
        ∑ i ∈ J, (w i : ℝ) * ‖b.repr (y₀ - y) i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, Finsupp.sub_apply]
    rw [heq]
    exact hpart.trans (hS y₀ hy₀S y hyS).le
  have hy₀x_le : Seminorm.weightedL1 b w (y₀ - x) ≤ ε / 2 := by
    rw [Seminorm.weightedL1_eq_sum_of_support_subset b w (y₀ - x) hJ_sub]
    have heq : ∑ i ∈ J, (w i : ℝ) * ‖b.repr (y₀ - x) i‖ =
        ∑ i ∈ J, (w i : ℝ) * ‖b.repr y₀ i - c i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_sub, Finsupp.sub_apply, hx_repr i]
    rw [heq]
    exact le_of_tendsto hsum_tendsto hsum_le
  exact Filter.mem_of_superset hSF fun y hyS ↦ by
    change Seminorm.weightedL1 b w (y - x) < ε
    have hsplit : y - x = (y - y₀) + (y₀ - x) := by abel
    rw [hsplit]
    calc Seminorm.weightedL1 b w ((y - y₀) + (y₀ - x))
        ≤ Seminorm.weightedL1 b w (y - y₀) + Seminorm.weightedL1 b w (y₀ - x) :=
          map_add_le_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hS y hyS y₀ hy₀S) hy₀x_le
      _ = ε := add_halves ε

end Completeness

end LocallyConvex.FinestLocallyConvexTopology

/-! ### Finite-dimensional Hausdorff spaces carry the finest locally convex topology -/

section FiniteDimensionalFinest

namespace LocallyConvex

/-- On any finite-dimensional vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every
Hausdorff topological vector space topology coincides with
`TauCeti.finestLocallyConvexTopology E`. -/
theorem t2_tvs_topology_eq_finestLocallyConvexTopology_of_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [FiniteDimensional 𝕜 E]
    (t : TopologicalSpace E) [@IsTopologicalAddGroup E t _] [@ContinuousSMul 𝕜 E _ _ t]
    [@T2Space E t] :
    t = TauCeti.finestLocallyConvexTopology E := by
  have : @ContinuousSMul 𝕜 E _ _ (TauCeti.finestLocallyConvexTopology E) :=
    FinestLocallyConvexTopology.continuousSMul
  have : @T2Space E (TauCeti.finestLocallyConvexTopology E) :=
    FinestLocallyConvexTopology.t2Space (t := TauCeti.finestLocallyConvexTopology E) rfl
  exact unique_t2_tvs_topology_of_finiteDimensional (𝕜 := 𝕜) t
    (TauCeti.finestLocallyConvexTopology E)

end LocallyConvex

end FiniteDimensionalFinest

/-! ### Bundled carrier `LocallyConvex.FinestSpace` -/

namespace LocallyConvex

/-- Type wrapper equipping a real vector space `E` with `TauCeti.finestLocallyConvexTopology`. -/
@[ext]
structure FinestSpace (E : Type*) where
  /-- The underlying element of `E`. -/
  toCarrier : E

namespace FinestSpace

section Algebra

variable (E : Type*)

/-- Forget the `FinestSpace` topology wrapper. -/
def toEquiv : FinestSpace E ≃ E := ⟨toCarrier, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `FinestSpace E`, transported from `E`. -/
instance instAddCommGroup [AddCommGroup E] : AddCommGroup (FinestSpace E) :=
  (toEquiv E).addCommGroup

/-- Additive equivalence forgetting `FinestSpace`. -/
def toAddEquiv [AddCommGroup E] : FinestSpace E ≃+ E :=
  { toEquiv E with map_add' := fun _ _ ↦ rfl }

/-- Scalar multiplication on `FinestSpace E`, transported from `E`. -/
instance instSMul {R : Type*} [SMul R E] : SMul R (FinestSpace E) where
  smul c x := ⟨c • x.toCarrier⟩

/-- `R`-module structure on `FinestSpace E`, transported from `E`. -/
instance instModule {R : Type*} [Semiring R] [AddCommGroup E] [Module R E] :
    Module R (FinestSpace E) where
  one_smul x := FinestSpace.ext (one_smul R x.toCarrier)
  mul_smul r s x := FinestSpace.ext (mul_smul r s x.toCarrier)
  smul_zero r := FinestSpace.ext (smul_zero r)
  smul_add r x y := FinestSpace.ext (smul_add r x.toCarrier y.toCarrier)
  add_smul r s x := FinestSpace.ext (add_smul r s x.toCarrier)
  zero_smul x := FinestSpace.ext (zero_smul R x.toCarrier)

/-- Scalar tower compatibility on `FinestSpace E`. -/
instance instIsScalarTower {R S : Type*} [SMul R S] [SMul R E] [SMul S E]
    [IsScalarTower R S E] : IsScalarTower R S (FinestSpace E) where
  smul_assoc r s x := FinestSpace.ext (smul_assoc r s x.toCarrier)

/-- Linear equivalence `FinestSpace E ≃ₗ[R] E` forgetting topology. -/
def equiv (R : Type*) [Semiring R] [AddCommGroup E] [Module R E] : FinestSpace E ≃ₗ[R] E :=
  { toAddEquiv E with map_smul' := fun _ _ ↦ rfl }

variable {E}

@[simp, grind =] theorem equiv_apply {R : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (x : FinestSpace E) : equiv E R x = x.toCarrier := rfl

@[simp, grind =] theorem equiv_symm_apply {R : Type*} [Semiring R] [AddCommGroup E] [Module R E]
    (x : E) : (equiv E R).symm x = ⟨x⟩ := rfl

@[simp, grind =] theorem toCarrier_zero [AddCommGroup E] : (0 : FinestSpace E).toCarrier = 0 := rfl

@[simp, grind =] theorem toCarrier_add [AddCommGroup E] (x y : FinestSpace E) :
    (x + y).toCarrier = x.toCarrier + y.toCarrier := rfl

@[simp, grind =] theorem toCarrier_neg [AddCommGroup E] (x : FinestSpace E) :
    (-x).toCarrier = -x.toCarrier := rfl

@[simp, grind =] theorem toCarrier_sub [AddCommGroup E] (x y : FinestSpace E) :
    (x - y).toCarrier = x.toCarrier - y.toCarrier := rfl

@[simp, grind =] theorem toCarrier_smul {R : Type*} [SMul R E] (c : R) (x : FinestSpace E) :
    (c • x).toCarrier = c • x.toCarrier := rfl

@[simp, grind =] theorem mk_zero [AddCommGroup E] : (mk 0 : FinestSpace E) = 0 := rfl

@[simp, grind =] theorem mk_add [AddCommGroup E] (x y : E) :
    (mk (x + y) : FinestSpace E) = mk x + mk y := rfl

@[simp, grind =] theorem mk_neg [AddCommGroup E] (x : E) :
    (mk (-x) : FinestSpace E) = -mk x := rfl

@[simp, grind =] theorem mk_sub [AddCommGroup E] (x y : E) :
    (mk (x - y) : FinestSpace E) = mk x - mk y := rfl

@[simp, grind =] theorem mk_smul {R : Type*} [SMul R E] (c : R) (x : E) :
    (mk (c • x) : FinestSpace E) = c • mk x := rfl

/-- `FinestSpace E` inherits `Inhabited` from `E`. -/
instance instInhabited [Inhabited E] : Inhabited (FinestSpace E) := ⟨⟨default⟩⟩

/-- `FinestSpace E` inherits `Subsingleton` from `E`. -/
instance instSubsingleton [Subsingleton E] : Subsingleton (FinestSpace E) :=
  (toEquiv E).subsingleton

/-- `FinestSpace E` inherits `Nontrivial` from `E`. -/
instance instNontrivial [Nontrivial E] : Nontrivial (FinestSpace E) :=
  (toEquiv E).nontrivial

end Algebra

section Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `FinestSpace E` carries `TauCeti.finestLocallyConvexTopology`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (FinestSpace E) :=
  TauCeti.finestLocallyConvexTopology (FinestSpace E)

/-- The topology on `FinestSpace E` is definitionally `TauCeti.finestLocallyConvexTopology`. -/
theorem topologicalSpace_eq :
    (inferInstance : TopologicalSpace (FinestSpace E)) =
      TauCeti.finestLocallyConvexTopology (FinestSpace E) := rfl

/-- `FinestSpace E` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (FinestSpace E) :=
  inferInstanceAs (@IsTopologicalAddGroup (FinestSpace E)
    (TauCeti.finestLocallyConvexTopology (FinestSpace E)) _)

/-- Translation-invariant uniformity on `FinestSpace E`. -/
noncomputable instance instUniformSpace : UniformSpace (FinestSpace E) :=
  IsTopologicalAddGroup.rightUniformSpace (FinestSpace E)

/-- `FinestSpace E` is a uniform additive group. -/
noncomputable instance instIsUniformAddGroup : IsUniformAddGroup (FinestSpace E) :=
  isUniformAddGroup_of_addCommGroup

/-- `FinestSpace E` is locally convex over `ℝ`. -/
noncomputable instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (FinestSpace E) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (FinestSpace E) _ _ _ _
    (TauCeti.finestLocallyConvexTopology (FinestSpace E)))

/-- `FinestSpace E` is Hausdorff. -/
noncomputable instance instT2Space : T2Space (FinestSpace E) :=
  FinestLocallyConvexTopology.t2Space rfl

/-- `FinestSpace E` is complete in arbitrary dimension. -/
noncomputable instance instCompleteSpace : CompleteSpace (FinestSpace E) :=
  FinestLocallyConvexTopology.completeSpace rfl

section RCLikeInstances

variable {𝕜 : Type*} [RCLike 𝕜] [Module 𝕜 E] [IsScalarTower ℝ 𝕜 E]

/-- Scalar multiplication by `𝕜` is jointly continuous on `FinestSpace E`. -/
noncomputable instance instContinuousSMul : ContinuousSMul 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.continuousSMul

/-- Constant scalar multiplication by `𝕜` is uniformly continuous on `FinestSpace E`. -/
noncomputable instance instUniformContinuousConstSMul :
    UniformContinuousConstSMul 𝕜 (FinestSpace E) :=
  uniformContinuousConstSMul_of_continuousConstSMul 𝕜 (FinestSpace E)

/-- `FinestSpace E` is locally convex over `𝕜`. -/
noncomputable instance instLocallyConvexSpace : LocallyConvexSpace 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.locallyConvexSpace

/-- `FinestSpace E` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace : PolynormableSpace 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.polynormableSpace

/-- `FinestSpace E` has a separating continuous dual over `𝕜`. -/
noncomputable instance instSeparatingDual : SeparatingDual 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.separatingDual rfl

/-- `FinestSpace E` is barrelled over `𝕜`. -/
noncomputable instance instBarrelledSpace : BarrelledSpace 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.barrelledSpace rfl

/-- `FinestSpace E` is bornological over `𝕜`. -/
noncomputable instance instBornologicalSpace : BornologicalSpace 𝕜 (FinestSpace E) :=
  FinestLocallyConvexTopology.bornologicalSpace rfl

/-- Promote any $\mathbb{K}$-linear map out of `FinestSpace E` into a locally convex space to a
continuous linear map. -/
def liftCLM {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module ℝ M] [IsScalarTower ℝ 𝕜 M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M]
    (T : FinestSpace E →ₗ[𝕜] M) : FinestSpace E →L[𝕜] M :=
  ⟨T, FinestLocallyConvexTopology.continuous_linearMap T⟩

@[simp, grind =]
theorem liftCLM_apply {M : Type*} [AddCommGroup M] [Module 𝕜 M] [Module ℝ M] [IsScalarTower ℝ 𝕜 M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [LocallyConvexSpace ℝ M]
    (T : FinestSpace E →ₗ[𝕜] M) (x : FinestSpace E) : liftCLM T x = T x := rfl

end RCLikeInstances

end Topology

end FinestSpace

end LocallyConvex

/-! ### Countable linear generation equivalences -/

section CountableDimension

namespace Submodule

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A vector space `E` over a division ring `𝕜` is countably `𝕜`-linearly generated if and only if
its canonical vector-space Hamel basis index is countable. -/
theorem exists_countable_span_iff_countable_basisIndex :
    (∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) ↔
      Countable (Module.Basis.ofVectorSpaceIndex 𝕜 E) := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  constructor
  · rintro ⟨s, hs_cnt, hs_span⟩
    let U : Set (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
      ⋃ x ∈ s, ((b.repr x).support : Set (Module.Basis.ofVectorSpaceIndex 𝕜 E))
    have hU_cnt : U.Countable := hs_cnt.biUnion fun x _ ↦ (b.repr x).support.countable_toSet
    have hsub : Submodule.span 𝕜 s ≤ Submodule.span 𝕜 (b '' U) := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨i, Set.mem_biUnion hx (Finset.mem_coe.mpr hi), rfl⟩
    have hU_univ : U = Set.univ := by
      ext i
      simp only [Set.mem_univ, iff_true]
      by_contra hiU
      have hbi : b i ∈ Submodule.span 𝕜 (b '' U) := hsub (hs_span.symm ▸ Submodule.mem_top)
      have hcoord_zero : ∀ y ∈ Submodule.span 𝕜 (b '' U), b.repr y i = 0 := by
        intro y hy
        refine Submodule.span_induction (p := fun y _ ↦ b.repr y i = 0) ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨j, hjU, rfl⟩
          rw [b.repr_self]
          exact Finsupp.single_eq_of_ne (fun hij ↦ hiU (hij ▸ hjU))
        · simp
        · intro u v _ _ hu hv; rw [map_add, Finsupp.add_apply, hu, hv, add_zero]
        · intro c u _ hu; rw [map_smul, Finsupp.smul_apply, hu, smul_zero]
      have h1 := hcoord_zero (b i) hbi
      rw [b.repr_self, Finsupp.single_eq_same] at h1
      exact one_ne_zero h1
    exact Set.countable_univ_iff.mp (hU_univ ▸ hU_cnt)
  · intro hcnt
    exact ⟨Set.range b, Set.countable_range b, b.span_eq⟩

/-- A vector space `E` is countably `𝕜`-linearly generated if and only if
`Module.rank 𝕜 E ≤ ℵ₀`. -/
theorem exists_countable_span_iff_rank_le_aleph0 :
    (∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) ↔ Module.rank 𝕜 E ≤ ℵ₀ := by
  rw [exists_countable_span_iff_countable_basisIndex, ← Cardinal.mk_le_aleph0_iff,
    (Module.Basis.ofVectorSpace 𝕜 E).mk_eq_rank'']

/-- A vector space `E` is countably `𝕜`-linearly generated if and only if it is the increasing union
of a monotone sequence of finite-dimensional subspaces. -/
theorem exists_countable_span_iff_exists_monotone_finiteDimensional :
    (∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) ↔
      ∃ S : ℕ → Submodule 𝕜 E, Monotone S ∧ (∀ n, FiniteDimensional 𝕜 (S n)) ∧ ⨆ n, S n = ⊤ := by
  classical
  constructor
  · rintro ⟨s, hs_cnt, hs_span⟩
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · refine ⟨fun _ ↦ ⊥, monotone_const, fun _ ↦ inferInstance, ?_⟩
      simpa using hs_span
    · obtain ⟨g, rfl⟩ := hs_cnt.exists_eq_range hs_ne
      let S : ℕ → Submodule 𝕜 E := fun n ↦ Submodule.span 𝕜 (g '' (Finset.range n : Set ℕ))
      refine ⟨S, fun m n hmn ↦ Submodule.span_mono (Set.image_mono (by
          intro k hk
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr
            ((Finset.mem_range.mp (Finset.mem_coe.mp hk)).trans_le hmn)))),
        fun n ↦ FiniteDimensional.span_of_finite 𝕜 ((Finset.range n).finite_toSet.image g), ?_⟩
      refine top_unique ?_
      rw [← hs_span, Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.mem_iSup_of_mem (k + 1) (Submodule.subset_span
        ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self k)), rfl⟩)
  · rintro ⟨S, _, hfin, hsup⟩
    have hfg : ∀ n, ∃ t : Finset E, Submodule.span 𝕜 (t : Set E) = S n := fun n ↦ by
      have : Module.Finite 𝕜 (S n) := hfin n
      obtain ⟨t, ht⟩ := (Module.Finite.fg_top (R := 𝕜) (M := S n))
      refine ⟨t.image (S n).subtype, ?_⟩
      rw [Finset.coe_image, ← Submodule.map_span, ht, Submodule.map_top, Submodule.range_subtype]
    choose t ht using hfg
    refine ⟨⋃ n, (t n : Set E), Set.countable_iUnion fun n ↦ (t n).countable_toSet, ?_⟩
    rw [Submodule.span_iUnion]
    simp_rw [ht]
    exact hsup

end Submodule

end CountableDimension

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde

import Mathlib.Data.Finsupp.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finest Locally Convex Topology

This module develops the theory of the finest locally convex vector topology
`TauCeti.finestLocallyConvexTopology E` on a vector space $E$ over $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$, together with its bounded sets, sequential convergence, completeness, and
identification with inductive limits of finite-dimensional Hausdorff spaces, proved unconditionally
under standard Lean axioms.

## Main results

- `PaperLib.LocallyConvex.finestLocallyConvex_isTopologicalAddGroup`,
  `PaperLib.LocallyConvex.finestLocallyConvex_continuousSMul`,
  `PaperLib.LocallyConvex.finestLocallyConvex_locallyConvexSpace`,
  `PaperLib.LocallyConvex.finestLocallyConvex_polynormableSpace`: basic topological vector space
  and local convexity instances over $\mathbb{K}$.
- `PaperLib.LocallyConvex.finestLocallyConvex_continuous_seminorm`,
  `PaperLib.LocallyConvex.finestLocallyConvex_continuous_linearMap`: continuity of every
  $\mathbb{K}$-seminorm and every $\mathbb{K}$-linear map into a locally convex space.
- `PaperLib.LocallyConvex.finestLocallyConvex_t2Space`,
  `PaperLib.LocallyConvex.finestLocallyConvex_bornologicalSpace`,
  `PaperLib.LocallyConvex.finestLocallyConvex_barrelledSpace`,
  `PaperLib.LocallyConvex.finestLocallyConvex_isClosed_submodule`: Hausdorff separation,
  bornological and barrelled properties, and closedness of every linear subspace.
- `PaperLib.LocallyConvex.finestLocallyConvex_quotient_eq`,
  `PaperLib.LocallyConvex.finestLocallyConvex_subspace_eq`,
  `PaperLib.LocallyConvex.finestLocallyConvex_eq_of_finiteDimensional`,
  `PaperLib.LocallyConvex.t2_tvs_topology_unique_of_finiteDimensional`: compatibility of the finest
  locally convex topology with quotients, subspaces, and uniqueness on finite-dimensional
  Hausdorff spaces.
- `PaperLib.LocallyConvex.finestLocallyConvex_isVonNBounded_imp_exists_finiteDimensional`,
  `PaperLib.LocallyConvex.finestLocallyConvex_isVonNBounded_iff_exists_finiteDimensional`,
  `PaperLib.LocallyConvex.finestLocallyConvex_tendsto_imp_exists_finiteDimensional`,
  `PaperLib.LocallyConvex.exists_step_le_of_finiteDimensional_of_iSup_eq_top`,
  `PaperLib.LocallyConvex.finestLocallyConvex_isVonNBounded_imp_exists_step`,
  `PaperLib.LocallyConvex.finestLocallyConvex_tendsto_imp_exists_step`: finite-dimensional and
  single-step localization of von Neumann bounded sets and convergent sequences.
- `PaperLib.LocallyConvex.finestLocallyConvex_completeSpace`,
  `PaperLib.LocallyConvex.finestLocallyConvex_quotient_completeSpace`: completeness of
  `TauCeti.finestLocallyConvexTopology E` and its quotients with respect to their canonical additive
  uniformities.
- `PaperLib.LocallyConvex.finalLocallyConvexTopology_eq_finest_of_finiteDimensional`,
  `PaperLib.LocallyConvex.finalLocallyConvexTopology_subtype_eq_finest`: identification of final
  locally convex inductive limits of finite-dimensional Hausdorff spaces with
  `TauCeti.finestLocallyConvexTopology`.

## References

* H. H. Schaefer and M. P. H. Wolff, *Topological Vector Spaces*, 2nd ed., Graduate Texts in
  Mathematics, vol. 3, Springer, New York, 1999, DOI: 10.1007/978-1-4612-1468-7.
* N. Bourbaki, *Topological Vector Spaces: Chapters 1–5*, Elements of Mathematics,
  Springer-Verlag, Berlin, 1987/2003, DOI: 10.1007/978-3-642-61715-7.
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder NNReal Pointwise

namespace PaperLib.LocallyConvex

section InternalHelpers

private lemma finestLocallyConvex_eq_final_rclike (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    TauCeti.finestLocallyConvexTopology E =
      TauCeti.finalLocallyConvexTopology
        (fun i : Empty ↦ ((Empty.elim i : 𝕜 →ₗ[𝕜] E).restrictScalars ℝ)) := by
  rw [TauCeti.finestLocallyConvexTopology_def]
  exact le_antisymm
    ((TauCeti.FinalLocallyConvexTopology.le_iff Empty.elim _).mpr fun i ↦ i.elim)
    ((TauCeti.FinalLocallyConvexTopology.le_iff _ _).mpr fun i ↦ i.elim)

private lemma locallyConvexSpace_quotient {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule 𝕜 E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

private lemma basisL1_sum_eq_of_subset {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0)
    {y : E} {s : Finset ι} (hs : (b.repr y).support ⊆ s) :
    ∑ i ∈ (b.repr y).support, (w i : ℝ) * ‖b.repr y i‖ =
      ∑ i ∈ s, (w i : ℝ) * ‖b.repr y i‖ := by
  refine Finset.sum_subset hs fun i _ hi ↦ ?_
  have h0 : b.repr y i = 0 := Finsupp.notMem_support_iff.mp hi
  simp [h0]

private noncomputable def basisL1Seminorm {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) :
    Seminorm 𝕜 E :=
  Seminorm.of (fun y ↦ ∑ i ∈ (b.repr y).support, (w i : ℝ) * ‖b.repr y i‖)
    (fun x y ↦ by
      classical
      let s : Finset ι := (b.repr x).support ∪ (b.repr y).support
      have hxy_sub : (b.repr (x + y)).support ⊆ s := by
        rw [map_add]
        exact Finsupp.support_add
      rw [basisL1_sum_eq_of_subset b w hxy_sub,
        basisL1_sum_eq_of_subset b w Finset.subset_union_left,
        basisL1_sum_eq_of_subset b w Finset.subset_union_right, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [map_add, Finsupp.add_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (w i).coe_nonneg)
    (fun a x ↦ by
      classical
      let s : Finset ι := (b.repr (a • x)).support ∪ (b.repr x).support
      rw [basisL1_sum_eq_of_subset b w Finset.subset_union_left,
        basisL1_sum_eq_of_subset b w Finset.subset_union_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_left_comm])

private lemma basisL1Seminorm_apply {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0) (y : E) :
    basisL1Seminorm b w y = ∑ i ∈ (b.repr y).support, (w i : ℝ) * ‖b.repr y i‖ := rfl

private lemma finset_sum_le_basisL1Seminorm {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0)
    (s : Finset ι) (y : E) :
    ∑ i ∈ s, (w i : ℝ) * ‖b.repr y i‖ ≤ basisL1Seminorm b w y := by
  classical
  rw [basisL1Seminorm_apply, basisL1_sum_eq_of_subset b w Finset.subset_union_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    fun _ _ _ ↦ by positivity

private lemma term_le_basisL1Seminorm {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (w : ι → ℝ≥0)
    (i : ι) (y : E) :
    (w i : ℝ) * ‖b.repr y i‖ ≤ basisL1Seminorm b w y := by
  simpa using finset_sum_le_basisL1Seminorm b w {i} y

private lemma seminorm_le_basisL1Seminorm {ι 𝕜 E : Type*} [NormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) (q : Seminorm 𝕜 E) (z : E) :
    let w : ι → ℝ≥0 := fun i ↦ ⟨q (b i), apply_nonneg q (b i)⟩
    q z ≤ basisL1Seminorm b w z := by
  intro w
  have hz : z = ∑ i ∈ (b.repr z).support, b.repr z i • b i := by
    conv_lhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
  conv_lhs => rw [hz]
  refine (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) _ _).trans ?_
  rw [basisL1Seminorm_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_smul_eq_mul, mul_comm]
  rfl

private lemma exists_mem_cauchy_sub_mem {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] {ℱ : Filter E} (hℱ : Cauchy ℱ) {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    ∃ S ∈ ℱ, ∀ u ∈ S, ∀ v ∈ S, u - v ∈ V := by
  have htend := ((IsUniformAddGroup.cauchy_iff_tendsto ℱ).mp hℱ).2 hV
  rcases Filter.mem_prod_iff.mp htend with ⟨S₁, hS₁, S₂, hS₂, hsub⟩
  exact ⟨S₁ ∩ S₂, inter_mem hS₁ hS₂, fun u hu v hv ↦ hsub (mk_mem_prod hu.1 hv.2)⟩

end InternalHelpers

section BasicInstances

/-- `TauCeti.finestLocallyConvexTopology E` makes `E` a topological additive group. -/
theorem finestLocallyConvex_isTopologicalAddGroup {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @IsTopologicalAddGroup E (TauCeti.finestLocallyConvexTopology E) _ := by
  rw [TauCeti.finestLocallyConvexTopology_def]
  infer_instance

/-- Scalar multiplication by $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is jointly continuous
for `TauCeti.finestLocallyConvexTopology E`. -/
theorem finestLocallyConvex_continuousSMul {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    @ContinuousSMul 𝕜 E _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvex_eq_final_rclike 𝕜 E]
  exact TauCeti.FinalLocallyConvexTopology.continuousSMul (Empty.elim : Empty → 𝕜 →ₗ[𝕜] E)

/-- `TauCeti.finestLocallyConvexTopology E` is locally convex over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem finestLocallyConvex_locallyConvexSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    @LocallyConvexSpace 𝕜 E _ _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvex_eq_final_rclike 𝕜 E]
  exact TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (Empty.elim : Empty → 𝕜 →ₗ[𝕜] E)

/-- `TauCeti.finestLocallyConvexTopology E` is polynormable over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem finestLocallyConvex_polynormableSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    @PolynormableSpace 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  rw [finestLocallyConvex_eq_final_rclike 𝕜 E]
  exact TauCeti.FinalLocallyConvexTopology.polynormableSpace (Empty.elim : Empty → 𝕜 →ₗ[𝕜] E)

/-- Every $\mathbb{K}$-seminorm on $E$ is continuous for
`TauCeti.finestLocallyConvexTopology E`. -/
theorem finestLocallyConvex_continuous_seminorm {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (p : Seminorm 𝕜 E) :
    @Continuous E ℝ (TauCeti.finestLocallyConvexTopology E) _ p := by
  rw [finestLocallyConvex_eq_final_rclike 𝕜 E]
  exact (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff
    (Empty.elim : Empty → 𝕜 →ₗ[𝕜] E) p).mpr fun i ↦ Empty.elim i

/-- Every $\mathbb{K}$-linear map from `TauCeti.finestLocallyConvexTopology E` into a locally
convex topological vector space $G$ is continuous. -/
theorem finestLocallyConvex_continuous_linearMap {𝕜 E G : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G]
    [LocallyConvexSpace ℝ G] (g : E →ₗ[𝕜] G) :
    @Continuous E G (TauCeti.finestLocallyConvexTopology E) inferInstance g := by
  have : ContinuousSMul ℝ G := IsScalarTower.continuousSMul 𝕜
  exact TauCeti.FinestLocallyConvexTopology.continuous (g.restrictScalars ℝ)

/-- `TauCeti.finestLocallyConvexTopology E` is Hausdorff. -/
theorem finestLocallyConvex_t2Space {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @T2Space E (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
  change T2Space E
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  obtain ⟨φ, hxφ, -⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule ℝ E))
    (by simpa using hx)
  refine ⟨φ ⁻¹' ({φ x}ᶜ), (isOpen_compl_singleton.preimage
    (TauCeti.FinestLocallyConvexTopology.continuous φ)).mem_nhds ?_, fun h ↦ h rfl⟩
  simpa only [Set.mem_preimage, map_zero, Set.mem_compl_iff, Set.mem_singleton_iff] using hxφ.symm

/-- `TauCeti.finestLocallyConvexTopology E` is bornological over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem finestLocallyConvex_bornologicalSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    @BornologicalSpace 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact ⟨fun p _ ↦ finestLocallyConvex_continuous_seminorm p⟩

/-- `TauCeti.finestLocallyConvexTopology E` is barrelled over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem finestLocallyConvex_barrelledSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] :
    @BarrelledSpace 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
  have : ContinuousSMul 𝕜 E := finestLocallyConvex_continuousSMul
  refine barrelledSpace_iff_forall_isBarrel_mem_nhds.mpr fun T hT ↦ ?_
  have hcont : Continuous hT.gaugeSeminorm :=
    finestLocallyConvex_continuous_seminorm hT.gaugeSeminorm
  exact mem_of_superset (Seminorm.ball_mem_nhds hcont one_pos)
    ((Seminorm.ball_subset_closedBall _ _ _).trans_eq hT.closedBall_gaugeSeminorm)

/-- Every $\mathbb{K}$-submodule of $E$ is closed in `TauCeti.finestLocallyConvexTopology E`. -/
theorem finestLocallyConvex_isClosed_submodule {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (M : Submodule 𝕜 E) :
    @IsClosed E (TauCeti.finestLocallyConvexTopology E) (M : Set E) := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨φ, hxφ, hMφ⟩ := Submodule.exists_le_ker_of_notMem hx
  have hcont : Continuous φ := finestLocallyConvex_continuous_linearMap φ
  refine mem_nhds_iff.mpr ⟨φ ⁻¹' ({0}ᶜ), ?_, isOpen_compl_singleton.preimage hcont, hxφ⟩
  intro y hy hMy
  exact hy (LinearMap.mem_ker.mp (hMφ hMy))

/-- For any $\mathbb{K}$-submodule $M \subseteq E$, the quotient topology on $E / M$ induced from
`TauCeti.finestLocallyConvexTopology E` coincides with
`TauCeti.finestLocallyConvexTopology (E ⧸ M)`. -/
theorem finestLocallyConvex_quotient_eq {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (M : Submodule 𝕜 E) :
    @QuotientModule.Quotient.topologicalSpace 𝕜 E _ _ _
        (TauCeti.finestLocallyConvexTopology E) M =
      TauCeti.finestLocallyConvexTopology (E ⧸ M) := by
  let tQ : TopologicalSpace (E ⧸ M) :=
    @QuotientModule.Quotient.topologicalSpace 𝕜 E _ _ _
      (TauCeti.finestLocallyConvexTopology E) M
  refine le_antisymm ?_ ?_
  · have hcont : @Continuous E (E ⧸ M) (TauCeti.finestLocallyConvexTopology E)
        (TauCeti.finestLocallyConvexTopology (E ⧸ M)) M.mkQ := by
      let _ : TopologicalSpace (E ⧸ M) := TauCeti.finestLocallyConvexTopology (E ⧸ M)
      exact TauCeti.FinestLocallyConvexTopology.continuous (M.mkQ.restrictScalars ℝ)
    exact continuous_iff_coinduced_le.mp hcont
  · let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
    have : ContinuousSMul 𝕜 E := finestLocallyConvex_continuousSMul
    have : @IsTopologicalAddGroup (E ⧸ M) tQ _ := Submodule.isTopologicalAddGroup_quotient M
    have : @ContinuousSMul 𝕜 (E ⧸ M) _ _ tQ := Submodule.continuousSMul_quotient M
    have : @ContinuousSMul ℝ (E ⧸ M) _ _ tQ := by
      let _ : TopologicalSpace (E ⧸ M) := tQ
      exact IsScalarTower.continuousSMul 𝕜
    have : @LocallyConvexSpace ℝ (E ⧸ M) _ _ _ _ tQ := locallyConvexSpace_quotient M
    exact TauCeti.FinestLocallyConvexTopology.le tQ

/-- For any $\mathbb{K}$-submodule $M \subseteq E$, the subspace topology on $M$ induced from
`TauCeti.finestLocallyConvexTopology E` coincides with
`TauCeti.finestLocallyConvexTopology M`. -/
theorem finestLocallyConvex_subspace_eq {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (M : Submodule 𝕜 E) :
    @instTopologicalSpaceSubtype E (fun x ↦ x ∈ M) (TauCeti.finestLocallyConvexTopology E) =
      TauCeti.finestLocallyConvexTopology M := by
  let tS : TopologicalSpace M :=
    @instTopologicalSpaceSubtype E (fun x ↦ x ∈ M) (TauCeti.finestLocallyConvexTopology E)
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := (LinearMap.id : M →ₗ[𝕜] M).exists_extend
    have hp_cont : @Continuous E M (TauCeti.finestLocallyConvexTopology E)
        (TauCeti.finestLocallyConvexTopology M) p := by
      let _ : TopologicalSpace M := TauCeti.finestLocallyConvexTopology M
      exact TauCeti.FinestLocallyConvexTopology.continuous (p.restrictScalars ℝ)
    have hsub_cont : @Continuous M E tS (TauCeti.finestLocallyConvexTopology E) Subtype.val := by
      let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
      exact continuous_subtype_val
    have hid_eq : (p ∘ Subtype.val : M → M) = id := funext fun x ↦ LinearMap.congr_fun hp x
    have hid : @Continuous M M tS (TauCeti.finestLocallyConvexTopology M) id := by
      rw [← hid_eq]
      exact @Continuous.comp M E M tS (TauCeti.finestLocallyConvexTopology E)
        (TauCeti.finestLocallyConvexTopology M) _ _ hp_cont hsub_cont
    exact (@continuous_id_iff_le M tS (TauCeti.finestLocallyConvexTopology M)).mp hid
  · let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have : @IsTopologicalAddGroup M tS _ :=
      isTopologicalAddGroup_induced (M.subtype.restrictScalars ℝ)
    have : @ContinuousSMul ℝ M _ _ tS :=
      continuousSMul_induced (M.subtype.restrictScalars ℝ)
    have : @LocallyConvexSpace ℝ M _ _ _ _ tS :=
      LocallyConvexSpace.induced (M.subtype.restrictScalars ℝ)
    exact TauCeti.FinestLocallyConvexTopology.le tS

end BasicInstances

section BoundednessAndCompleteness

/-- Every von Neumann bounded subset $B \subseteq E$ in `TauCeti.finestLocallyConvexTopology E`
is contained in a finite-dimensional $\mathbb{K}$-submodule of $E$. -/
theorem finestLocallyConvex_isVonNBounded_imp_exists_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] {B : Set E}
    (hB : @Bornology.IsVonNBounded 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) B) :
    ∃ M : Submodule 𝕜 E, FiniteDimensional 𝕜 M ∧ B ⊆ M := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex 𝕜 E
  let b : Module.Basis ι 𝕜 E := Module.Basis.ofVectorSpace 𝕜 E
  let S : Set ι := ⋃ x ∈ B, ((b.repr x).support : Set ι)
  by_cases hS : S.Finite
  · refine ⟨Submodule.span 𝕜 (b '' S), ?_, fun x hx ↦ ?_⟩
    · exact FiniteDimensional.span_of_finite 𝕜 (hS.image b)
    · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨i, mem_biUnion hx hi, rfl⟩
  · exfalso
    let emb : ℕ ↪ ι := (Set.Infinite.natEmbedding S hS).trans (Function.Embedding.subtype _)
    have hemb_mem : ∀ n : ℕ, emb n ∈ S := fun n ↦ (Set.Infinite.natEmbedding S hS n).2
    have hex : ∀ n : ℕ, ∃ x ∈ B, emb n ∈ (b.repr x).support := fun n ↦ by
      simpa [S] using hemb_mem n
    choose x hxB hxsupp using hex
    let inv : ι → ℕ := Function.invFun (emb : ℕ → ι)
    let w : ι → ℝ≥0 := fun i ↦
      Real.toNNReal (((inv i : ℝ) + 1) / ‖b.repr (x (inv i)) i‖)
    let p : Seminorm 𝕜 E := basisL1Seminorm b w
    let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have hp_cont : Continuous p := finestLocallyConvex_continuous_seminorm p
    obtain ⟨C, hC⟩ := Seminorm.isBornivorous_of_continuous hp_cont B hB
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have hnorm_pos : 0 < ‖b.repr (x n) (emb n)‖ :=
      norm_pos_iff.mpr (Finsupp.mem_support_iff.mp (hxsupp n))
    have hw_val : (w (emb n) : ℝ) = ((n : ℝ) + 1) / ‖b.repr (x n) (emb n)‖ := by
      dsimp only [w, inv]
      rw [Function.leftInverse_invFun emb.injective n, Real.coe_toNNReal _ (by positivity)]
    have hge : (n : ℝ) + 1 ≤ p (x n) := by
      calc (n : ℝ) + 1 = (((n : ℝ) + 1) / ‖b.repr (x n) (emb n)‖) * ‖b.repr (x n) (emb n)‖ :=
            (div_mul_cancel₀ _ hnorm_pos.ne').symm
        _ = (w (emb n) : ℝ) * ‖b.repr (x n) (emb n)‖ := by rw [hw_val]
        _ ≤ p (x n) := term_le_basisL1Seminorm b w (emb n) (x n)
    have hle : p (x n) ≤ C := hC (mem_image_of_mem p (hxB n))
    linarith

private lemma finestLocallyConvex_isVonNBounded_image {𝕜 X Y : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    [AddCommGroup Y] [Module 𝕜 Y] [Module ℝ Y] [IsScalarTower ℝ 𝕜 Y]
    (g : X →ₗ[𝕜] Y) {S : Set X}
    (hS : @Bornology.IsVonNBounded 𝕜 X _ _ _ (TauCeti.finestLocallyConvexTopology X) S) :
    @Bornology.IsVonNBounded 𝕜 Y _ _ _ (TauCeti.finestLocallyConvexTopology Y) (g '' S) := by
  let _ : TopologicalSpace X := TauCeti.finestLocallyConvexTopology X
  let _ : TopologicalSpace Y := TauCeti.finestLocallyConvexTopology Y
  have : IsTopologicalAddGroup Y := finestLocallyConvex_isTopologicalAddGroup
  have : ContinuousSMul 𝕜 Y := finestLocallyConvex_continuousSMul
  have : LocallyConvexSpace ℝ Y := finestLocallyConvex_locallyConvexSpace
  let gCLM : X →L[𝕜] Y := ⟨g, finestLocallyConvex_continuous_linearMap g⟩
  exact hS.image gCLM

/-- A subset $B \subseteq E$ is von Neumann bounded in `TauCeti.finestLocallyConvexTopology E` if
and only if $B$ is contained in a finite-dimensional $\mathbb{K}$-submodule $M \subseteq E$ and
is von Neumann bounded in $M$. -/
theorem finestLocallyConvex_isVonNBounded_iff_exists_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] {B : Set E} :
    @Bornology.IsVonNBounded 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) B ↔
      ∃ M : Submodule 𝕜 E, FiniteDimensional 𝕜 M ∧ B ⊆ M ∧
        @Bornology.IsVonNBounded 𝕜 M _ _ _ (TauCeti.finestLocallyConvexTopology M)
          (Subtype.val ⁻¹' B) := by
  constructor
  · intro hB
    obtain ⟨M, hM_fd, hBM⟩ := finestLocallyConvex_isVonNBounded_imp_exists_finiteDimensional hB
    refine ⟨M, hM_fd, hBM, ?_⟩
    obtain ⟨p, hp⟩ := (LinearMap.id : M →ₗ[𝕜] M).exists_extend
    have himg : p '' B = Subtype.val ⁻¹' B := by
      ext y
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hxB, rfl⟩
        have hxM : x ∈ M := hBM hxB
        have hpx : p x = ⟨x, hxM⟩ := LinearMap.congr_fun hp ⟨x, hxM⟩
        change ((p x : M) : E) ∈ B
        rw [hpx]
        exact hxB
      · intro hyB
        exact ⟨y.1, hyB, LinearMap.congr_fun hp y⟩
    rw [← himg]
    exact finestLocallyConvex_isVonNBounded_image p hB
  · rintro ⟨M, _, hBM, hMB⟩
    have himg : M.subtype '' (Subtype.val ⁻¹' B) = B := by
      ext x
      simp only [mem_image, Submodule.coe_subtype, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨y, _, hyB, hyx⟩ ↦ hyx ▸ hyB, fun hxB ↦ ⟨x, hBM hxB, hxB, rfl⟩⟩
    rw [← himg]
    exact finestLocallyConvex_isVonNBounded_image M.subtype hMB

/-- Every sequence $u : \mathbb{N} \to E$ converging to $x \in E$ in
`TauCeti.finestLocallyConvexTopology E` lies, together with its limit $x$, in a single
finite-dimensional $\mathbb{K}$-submodule $M \subseteq E$. -/
theorem finestLocallyConvex_tendsto_imp_exists_finiteDimensional
    {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] {u : ℕ → E} {x : E}
    (hu : Tendsto u atTop (@nhds E (TauCeti.finestLocallyConvexTopology E) x)) :
    ∃ M : Submodule 𝕜 E, FiniteDimensional 𝕜 M ∧ (∀ n : ℕ, u n ∈ M) ∧ x ∈ M := by
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
  have : ContinuousSMul 𝕜 E := finestLocallyConvex_continuousSMul
  obtain ⟨M, hM_fd, hM_sub⟩ :=
    finestLocallyConvex_isVonNBounded_imp_exists_finiteDimensional (hu.isVonNBounded_range 𝕜)
  refine ⟨M, hM_fd, fun n ↦ hM_sub (mem_range_self n), ?_⟩
  exact (finestLocallyConvex_isClosed_submodule M).mem_of_tendsto hu
    (Eventually.of_forall fun n ↦ hM_sub (mem_range_self n))

/-- `TauCeti.finestLocallyConvexTopology E` is complete with respect to its canonical additive
uniformity `IsTopologicalAddGroup.rightUniformSpace E`. -/
theorem finestLocallyConvex_completeSpace {E : Type*} [AddCommGroup E] [Module ℝ E] :
    @CompleteSpace E (@IsTopologicalAddGroup.rightUniformSpace E _
      (TauCeti.finestLocallyConvexTopology E) finestLocallyConvex_isTopologicalAddGroup) := by
  classical
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : ContinuousSMul ℝ E := finestLocallyConvex_continuousSMul
  have : LocallyConvexSpace ℝ E := finestLocallyConvex_locallyConvexSpace
  have : PolynormableSpace ℝ E := finestLocallyConvex_polynormableSpace
  refine ⟨fun {ℱ} hℱ ↦ ?_⟩
  have hne : ℱ.NeBot := hℱ.1
  let ι := Module.Basis.ofVectorSpaceIndex ℝ E
  let b : Module.Basis ι ℝ E := Module.Basis.ofVectorSpace ℝ E
  have hcoord_tend : ∀ i : ι, ∃ c : ℝ, Tendsto (b.coord i) ℱ (𝓝 c) := fun i ↦ by
    have hcont : Continuous (b.coord i) :=
      TauCeti.FinestLocallyConvexTopology.continuous (b.coord i)
    have huc : UniformContinuous (b.coord i) :=
      uniformContinuous_of_continuousAt_zero (b.coord i).toAddMonoidHom hcont.continuousAt
    exact CompleteSpace.complete (hℱ.map huc)
  choose a ha using hcoord_tend
  have hfin : ({i : ι | a i ≠ 0}).Finite := by
    by_contra hinf
    let w : ι → ℝ≥0 := fun i ↦ if a i ≠ 0 then Real.toNNReal (2 / ‖a i‖) else 0
    let p : Seminorm ℝ E := basisL1Seminorm b w
    have hp_cont : Continuous p := finestLocallyConvex_continuous_seminorm p
    obtain ⟨S, hS, hS_sub⟩ := exists_mem_cauchy_sub_mem hℱ (p.ball_mem_nhds hp_cont one_pos)
    obtain ⟨x₀, hx₀⟩ := hne.nonempty_of_mem hS
    have hdiff : ({i : ι | a i ≠ 0} \ ((b.repr x₀).support : Set ι)).Nonempty :=
      (Set.Infinite.sdiff hinf (b.repr x₀).support.finite_toSet).nonempty
    obtain ⟨i₀, hi₀_ne, hi₀_supp⟩ := hdiff
    have hi₀_ne' : a i₀ ≠ 0 := hi₀_ne
    have hnorm_pos : 0 < ‖a i₀‖ := norm_pos_iff.mpr hi₀_ne'
    have hball_mem : ∀ᶠ v in ℱ, ‖b.coord i₀ v - a i₀‖ < ‖a i₀‖ / 2 := by
      simpa only [Real.dist_eq, ← Real.norm_eq_abs] using
        Metric.tendsto_nhds.mp (ha i₀) (‖a i₀‖ / 2) (half_pos hnorm_pos)
    obtain ⟨v, hvS, hv_close⟩ := hne.nonempty_of_mem (inter_mem hS hball_mem)
    have hv_close' : ‖b.coord i₀ v - a i₀‖ < ‖a i₀‖ / 2 := hv_close
    have hv_norm : ‖a i₀‖ / 2 < ‖b.coord i₀ v‖ := by
      have htri : ‖a i₀‖ ≤ ‖b.coord i₀ v - a i₀‖ + ‖b.coord i₀ v‖ := by
        calc ‖a i₀‖ = ‖-(b.coord i₀ v - a i₀) + b.coord i₀ v‖ := by ring_nf
          _ ≤ ‖-(b.coord i₀ v - a i₀)‖ + ‖b.coord i₀ v‖ := norm_add_le _ _
          _ = ‖b.coord i₀ v - a i₀‖ + ‖b.coord i₀ v‖ := by rw [norm_neg]
      linarith
    have hx₀_zero : b.coord i₀ x₀ = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa using hi₀_supp)
    have hrepr_sub : b.repr (v - x₀) i₀ = b.coord i₀ v := by
      rw [map_sub, Finsupp.sub_apply]
      change b.coord i₀ v - b.coord i₀ x₀ = b.coord i₀ v
      rw [hx₀_zero, sub_zero]
    have hp_gt : 1 < p (v - x₀) := by
      have hw_val : (w i₀ : ℝ) = 2 / ‖a i₀‖ := by
        dsimp only [w]
        split_ifs
        rw [Real.coe_toNNReal _ (by positivity)]
      calc (1 : ℝ) = (2 / ‖a i₀‖) * (‖a i₀‖ / 2) := by field_simp [hnorm_pos.ne']
        _ < (w i₀ : ℝ) * ‖b.repr (v - x₀) i₀‖ := by
          rw [hw_val, hrepr_sub]
          exact mul_lt_mul_of_pos_left hv_norm (by positivity)
        _ ≤ p (v - x₀) := term_le_basisL1Seminorm b w i₀ (v - x₀)
    have hp_lt : p (v - x₀) < 1 := p.mem_ball_zero.mp (hS_sub v hvS x₀ hx₀)
    linarith
  let aFin : ι →₀ ℝ := Finsupp.onFinset hfin.toFinset a fun i hi ↦ by
    by_contra hnot
    exact hnot (hfin.mem_toFinset.mpr hi)
  let xLim : E := b.repr.symm aFin
  have hxLim_coord : ∀ i : ι, b.coord i xLim = a i := fun i ↦ by
    change b.repr (b.repr.symm aFin) i = a i
    rw [LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨xLim, fun U hU ↦ ?_⟩
  obtain ⟨s, ε, hε, hball⟩ := (PolynormableSpace.withSeminorms ℝ E).mem_nhds_iff xLim U |>.mp hU
  let q : Seminorm ℝ E := s.sup Subtype.val
  let wq : ι → ℝ≥0 := fun i ↦ ⟨q (b i), apply_nonneg q (b i)⟩
  let pq : Seminorm ℝ E := basisL1Seminorm b wq
  have hpq_cont : Continuous pq := finestLocallyConvex_continuous_seminorm pq
  obtain ⟨S, hS, hS_sub⟩ := exists_mem_cauchy_sub_mem hℱ (pq.ball_mem_nhds hpq_cont (half_pos hε))
  refine mem_of_superset hS fun u hu ↦ hball ?_
  rw [Seminorm.mem_ball]
  let F : Finset ι := (b.repr (u - xLim)).support
  have hsum_tend : Tendsto (fun v ↦ ∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - b.coord i v‖)
      ℱ (𝓝 (∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - a i‖)) :=
    tendsto_finsetSum F fun i _ ↦
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (ha i)).norm
  have hsum_le : ∀ᶠ v in ℱ, ∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - b.coord i v‖ ≤ ε / 2 := by
    filter_upwards [hS] with v hv
    have heq : ∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - b.coord i v‖ =
        ∑ i ∈ F, (wq i : ℝ) * ‖b.repr (u - v) i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub, Finsupp.sub_apply]
      rfl
    rw [heq]
    exact (finset_sum_le_basisL1Seminorm b wq F (u - v)).trans
      (pq.mem_ball_zero.mp (hS_sub u hu v hv)).le
  have hpq_le : pq (u - xLim) ≤ ε / 2 := by
    have hlim_le : ∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - a i‖ ≤ ε / 2 :=
      le_of_tendsto hsum_tend hsum_le
    have heq_lim : pq (u - xLim) = ∑ i ∈ F, (wq i : ℝ) * ‖b.coord i u - a i‖ := by
      rw [basisL1Seminorm_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sub, Finsupp.sub_apply, ← hxLim_coord i]
      rfl
    rwa [heq_lim]
  exact (seminorm_le_basisL1Seminorm b q (u - xLim)).trans_lt (hpq_le.trans_lt (half_lt_self hε))

end BoundednessAndCompleteness

section InductiveLimitFiniteDimensional

/-- Any final locally convex topology on $E$ induced by $\mathbb{K}$-linear maps from a family
of finite-dimensional Hausdorff $\mathbb{K}$-topological vector spaces coincides with
`TauCeti.finestLocallyConvexTopology E`. -/
theorem finalLocallyConvexTopology_eq_finest_of_finiteDimensional
    {𝕜 ι : Type*} [RCLike 𝕜] {E_i : ι → Type*} {E : Type*}
    [∀ i, AddCommGroup (E_i i)] [∀ i, Module 𝕜 (E_i i)] [∀ i, Module ℝ (E_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E_i i)]
    [∀ i, TopologicalSpace (E_i i)] [∀ i, IsTopologicalAddGroup (E_i i)]
    [∀ i, ContinuousSMul 𝕜 (E_i i)] [∀ i, T2Space (E_i i)] [∀ i, FiniteDimensional 𝕜 (E_i i)]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (f : ∀ i, E_i i →ₗ[𝕜] E) :
    TauCeti.finalLocallyConvexTopology (fun i ↦ (f i).restrictScalars ℝ) =
      TauCeti.finestLocallyConvexTopology E := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.FinalLocallyConvexTopology.le_iff]
    intro i
    let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
    have : ContinuousSMul 𝕜 E := finestLocallyConvex_continuousSMul
    exact (f i).continuous_of_finiteDimensional
  · let tLim : TopologicalSpace E :=
      TauCeti.finalLocallyConvexTopology (fun i ↦ (f i).restrictScalars ℝ)
    exact TauCeti.FinestLocallyConvexTopology.le tLim

/-- Specialization of `finalLocallyConvexTopology_eq_finest_of_finiteDimensional` to a family of
finite-dimensional $\mathbb{K}$-submodules $V_i \subseteq E$ endowed with their finest locally
convex topologies. -/
theorem finalLocallyConvexTopology_subtype_eq_finest
    {𝕜 ι E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] (V : ι → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (V i)] :
    @TauCeti.finalLocallyConvexTopology ι (fun i ↦ V i) E _ _
        (fun i ↦ TauCeti.finestLocallyConvexTopology (V i)) _ _
        (fun i ↦ (V i).subtype.restrictScalars ℝ) =
      TauCeti.finestLocallyConvexTopology E := by
  let _ : ∀ i, TopologicalSpace (V i) := fun i ↦ TauCeti.finestLocallyConvexTopology (V i)
  have : ∀ i, IsTopologicalAddGroup (V i) := fun i ↦ finestLocallyConvex_isTopologicalAddGroup
  have : ∀ i, ContinuousSMul 𝕜 (V i) := fun i ↦ finestLocallyConvex_continuousSMul
  have : ∀ i, T2Space (V i) := fun i ↦ finestLocallyConvex_t2Space
  exact finalLocallyConvexTopology_eq_finest_of_finiteDimensional fun i ↦ (V i).subtype

/-- Every Hausdorff vector topology on a finite-dimensional vector space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ coincides with
`TauCeti.finestLocallyConvexTopology E`. -/
theorem finestLocallyConvex_eq_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [FiniteDimensional 𝕜 E] (t : TopologicalSpace E)
    [@IsTopologicalAddGroup E t _] [@ContinuousSMul 𝕜 E _ _ t] [@T2Space E t] :
    t = TauCeti.finestLocallyConvexTopology E := by
  have h₁ : @IsModuleTopology 𝕜 _ E _ _ t := by
    let _ : TopologicalSpace E := t
    exact isModuleTopologyOfFiniteDimensional
  have h₂ : @IsModuleTopology 𝕜 _ E _ _ (TauCeti.finestLocallyConvexTopology E) := by
    let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
    have : IsTopologicalAddGroup E := finestLocallyConvex_isTopologicalAddGroup
    have : ContinuousSMul 𝕜 E := finestLocallyConvex_continuousSMul
    have : T2Space E := finestLocallyConvex_t2Space
    exact isModuleTopologyOfFiniteDimensional
  exact h₁.eq_moduleTopology'.trans h₂.eq_moduleTopology'.symm

/-- **Uniqueness of Hausdorff vector topology on finite-dimensional spaces**: any two Hausdorff
topological vector space topologies on a finite-dimensional space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ are equal. -/
theorem t2_tvs_topology_unique_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [FiniteDimensional 𝕜 E] (t₁ t₂ : TopologicalSpace E)
    [@IsTopologicalAddGroup E t₁ _] [@ContinuousSMul 𝕜 E _ _ t₁] [@T2Space E t₁]
    [@IsTopologicalAddGroup E t₂ _] [@ContinuousSMul 𝕜 E _ _ t₂] [@T2Space E t₂] :
    t₁ = t₂ :=
  (finestLocallyConvex_eq_of_finiteDimensional (𝕜 := 𝕜) t₁).trans
    (finestLocallyConvex_eq_of_finiteDimensional (𝕜 := 𝕜) t₂).symm

/-- For any $\mathbb{K}$-submodule $M \le E$, the quotient $E / M$ equipped with the quotient
topology from `TauCeti.finestLocallyConvexTopology E` is complete with respect to its canonical
additive uniformity. -/
theorem finestLocallyConvex_quotient_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (M : Submodule 𝕜 E) :
    @CompleteSpace (E ⧸ M)
      (@IsTopologicalAddGroup.rightUniformSpace (E ⧸ M) _
        (@QuotientModule.Quotient.topologicalSpace 𝕜 E _ _ _
          (TauCeti.finestLocallyConvexTopology E) M)
        (@Submodule.isTopologicalAddGroup_quotient 𝕜 E _ _ _
          (TauCeti.finestLocallyConvexTopology E) M
          finestLocallyConvex_isTopologicalAddGroup)) := by
  have htQ : @QuotientModule.Quotient.topologicalSpace 𝕜 E _ _ _
      (TauCeti.finestLocallyConvexTopology E) M =
        TauCeti.finestLocallyConvexTopology (E ⧸ M) :=
    finestLocallyConvex_quotient_eq (𝕜 := 𝕜) M
  have hcomp : @CompleteSpace (E ⧸ M)
      (@IsTopologicalAddGroup.rightUniformSpace (E ⧸ M) _
        (TauCeti.finestLocallyConvexTopology (E ⧸ M))
        finestLocallyConvex_isTopologicalAddGroup) :=
    finestLocallyConvex_completeSpace
  generalize_proofs hgrp
  revert hgrp
  rw [htQ]
  intro _
  exact hcomp

/-- If $V : \mathbb{N} \to \mathrm{Submodule}\,\mathbb{K}\,E$ is a monotone ascending exhaustion
with $\bigsqcup_n V_n = \top$, then every finite-dimensional submodule $M \le E$ is contained in a
single step $V_N$. -/
theorem exists_step_le_of_finiteDimensional_of_iSup_eq_top {𝕜 E : Type*} [DivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {V : ℕ → Submodule 𝕜 E} (hV_mono : Monotone V)
    (hV_top : ⨆ n : ℕ, V n = ⊤) (M : Submodule 𝕜 E) [FiniteDimensional 𝕜 M] :
    ∃ N : ℕ, M ≤ V N := by
  classical
  let b := Module.Basis.ofVectorSpace 𝕜 M
  have _ : Finite (Module.Basis.ofVectorSpaceIndex 𝕜 M) := Module.Finite.finite_basis b
  let s : Finset (Module.Basis.ofVectorSpaceIndex 𝕜 M) := Set.toFinite Set.univ |>.toFinset
  have hmem : ∀ x : E, ∃ n : ℕ, x ∈ V n := fun x ↦ by
    have hx : x ∈ ⨆ n : ℕ, V n := hV_top.symm ▸ trivial
    exact (Submodule.mem_iSup_of_directed V hV_mono.directed_le).mp hx
  choose idx hidx using hmem
  refine ⟨s.sup fun i ↦ idx (b i : E), fun x hxM ↦ ?_⟩
  have hrepr : (⟨x, hxM⟩ : M) = ∑ i ∈ (b.repr ⟨x, hxM⟩).support, b.repr ⟨x, hxM⟩ i • b i := by
    conv_lhs =>
      rw [← b.linearCombination_repr ⟨x, hxM⟩, Finsupp.linearCombination_apply, Finsupp.sum]
  have hx_eq : x = ∑ i ∈ (b.repr ⟨x, hxM⟩).support, b.repr ⟨x, hxM⟩ i • (b i : E) := by
    simpa using congrArg Subtype.val hrepr
  rw [hx_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  have his : i ∈ s := (Set.toFinite Set.univ).mem_toFinset.mpr trivial
  exact hV_mono (Finset.le_sup (f := fun j ↦ idx (b j : E)) his) (hidx (b i : E))

/-- In `TauCeti.finestLocallyConvexTopology E` with a countable monotone exhaustion $V$ of $E$,
every von Neumann bounded subset $B \subseteq E$ is contained in a single step $V_N$. -/
theorem finestLocallyConvex_isVonNBounded_imp_exists_step {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {V : ℕ → Submodule 𝕜 E} (hV_mono : Monotone V) (hV_top : ⨆ n : ℕ, V n = ⊤)
    {B : Set E}
    (hB : @Bornology.IsVonNBounded 𝕜 E _ _ _ (TauCeti.finestLocallyConvexTopology E) B) :
    ∃ N : ℕ, B ⊆ V N := by
  obtain ⟨M, hM_fd, hBM⟩ := finestLocallyConvex_isVonNBounded_imp_exists_finiteDimensional hB
  obtain ⟨N, hMN⟩ := exists_step_le_of_finiteDimensional_of_iSup_eq_top hV_mono hV_top M
  exact ⟨N, hBM.trans hMN⟩

/-- In `TauCeti.finestLocallyConvexTopology E` with a countable monotone exhaustion $V$ of $E$,
every convergent sequence $u : \mathbb{N} \to E$ with limit $x$ lies (together with $x$) in a
single step $V_N$ and converges in the subspace (= finest locally convex) topology on $V_N$. -/
theorem finestLocallyConvex_tendsto_imp_exists_step {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {V : ℕ → Submodule 𝕜 E} (hV_mono : Monotone V) (hV_top : ⨆ n : ℕ, V n = ⊤)
    {u : ℕ → E} {x : E}
    (hu : Tendsto u atTop (@nhds E (TauCeti.finestLocallyConvexTopology E) x)) :
    ∃ (N : ℕ) (huN : ∀ k : ℕ, u k ∈ V N) (hxN : x ∈ V N),
      Tendsto (fun k ↦ (⟨u k, huN k⟩ : V N)) atTop
        (@nhds (V N) (TauCeti.finestLocallyConvexTopology (V N)) ⟨x, hxN⟩) := by
  obtain ⟨M, hM_fd, huM, hxM⟩ :=
    finestLocallyConvex_tendsto_imp_exists_finiteDimensional (𝕜 := 𝕜) hu
  obtain ⟨N, hMN⟩ := exists_step_le_of_finiteDimensional_of_iSup_eq_top hV_mono hV_top M
  have huN : ∀ k : ℕ, u k ∈ V N := fun k ↦ hMN (huM k)
  have hxN : x ∈ V N := hMN hxM
  refine ⟨N, huN, hxN, ?_⟩
  rw [← finestLocallyConvex_subspace_eq (𝕜 := 𝕜) (V N)]
  let _ : TopologicalSpace E := TauCeti.finestLocallyConvexTopology E
  exact tendsto_subtype_rng.mpr hu

end InductiveLimitFiniteDimensional

end PaperLib.LocallyConvex

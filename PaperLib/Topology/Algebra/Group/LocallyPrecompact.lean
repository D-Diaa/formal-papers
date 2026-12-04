module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Group.Subgroup

import PaperLib.Topology.Algebra.Group.VectorSplitting
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieAlgebra
import Mathlib.Algebra.Module.Injective
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Topology.Algebra.UniformMulAction

/-!
# Locally Precompact Topological Groups and Subgroups of Real Topological Vector Spaces

This module develops precompact subsets (`TopologicalGroup.IsPrecompactSet`,
`TopologicalAddGroup.IsPrecompactSet`) and locally precompact topological groups
(`TopologicalGroup.IsLocallyPrecompact`, `TopologicalAddGroup.IsLocallyPrecompact`), their
characterizations via Weil/bilateral total boundedness and Raïkov completions, and the structure
theory of locally compact and locally finite-dimensional additive subgroups of Hausdorff real
topological vector spaces (proved under standard Lean axioms).

## Main declarations

- `TopologicalGroup.IsPrecompactSet`, `TopologicalAddGroup.IsPrecompactSet`: precompact subsets
  of topological groups, total-boundedness equivalences, subgroup and inducing-homomorphism
  characterizations, permanence under subsets, unions, continuous homomorphic images, products,
  closures, compact sets, and convex hulls in locally convex real topological vector spaces
  (`Convex.isPrecompactSet_convexHull`).
- `TopologicalGroup.IsLocallyPrecompact`, `TopologicalAddGroup.IsLocallyPrecompact`: locally
  precompact topological groups, inheritance from local compactness and along inducing
  homomorphisms, and characterization `isLocallyPrecompact_iff_locallyCompactSpace_raikovCompletion`
  via local compactness of the two-sided Raïkov completion.
- `TopologicalAddGroup.isClosed_of_locallyCompactSpace`,
  `TopologicalAddGroup.eq_bot_of_compactSpace_tvs`,
  `TopologicalAddGroup.finiteDimensional_submodule_of_continuousAddEquiv`: closedness of locally
  compact subgroups in Hausdorff groups, absence of nontrivial compact additive subgroups in
  Hausdorff real topological vector spaces, and linearity of continuous additive equivalences from
  finite-dimensional real topological vector spaces onto subgroups.
- `TopologicalAddGroup.IsLocallyFiniteDim`,
  `TopologicalAddGroup.locallyCompact_subgroup_tvs_tfae`,
  `TopologicalAddGroup.isLocallyFiniteDim_tfae`,
  `Submodule.isLocallyFiniteDim_iff_finiteDimensional`: locally finite-dimensional subgroups of
  real topological vector spaces, the six-way classification of locally compact subgroups of
  Hausdorff real topological vector spaces (including Lie structure, metrizability, open
  finite-dimensional linear subspaces, and direct-sum splitting `E × H`), and the three-way
  equivalence between local finite-dimensionality, local compactness of the closure, and local
  precompactness.
- Concrete positive and negative witnesses on `ℝ`, `ℤ ≤ ℝ`, `ℚ ≤ ℝ`, and `ℕ → ℝ`.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise Uniformity

universe u

/-! ### Section 1: Precompact Subsets of Topological Groups -/

namespace TopologicalGroup

section PrecompactSetDefs

/-- A subset `A` of a group `G` equipped with a topology is **precompact** if every neighborhood of
`1` covers `A` by finitely many left translates `g • U`. -/
@[to_additive TopologicalAddGroup.IsPrecompactSet
  /-- A subset `A` of an additive group `G` equipped with a topology is **precompact** if every
  neighborhood of `0` covers `A` by finitely many left translates `g +ᵥ U`. -/]
def IsPrecompactSet (G : Type*) [Group G] [TopologicalSpace G] (A : Set G) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, A ⊆ ⋃ g ∈ F, g • U

/-- Definitional characterization of `TopologicalGroup.IsPrecompactSet`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_def
  /-- Definitional characterization of `TopologicalAddGroup.IsPrecompactSet`. -/]
lemma isPrecompactSet_def (G : Type*) [Group G] [TopologicalSpace G] (A : Set G) :
    IsPrecompactSet G A = (∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, A ⊆ ⋃ g ∈ F, g • U) :=
  rfl

@[to_additive TopologicalAddGroup.isPrecompactSet_iff]
theorem isPrecompactSet_iff {G : Type*} [Group G] [TopologicalSpace G] (A : Set G) :
    IsPrecompactSet G A ↔ ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, A ⊆ ⋃ g ∈ F, g • U :=
  Iff.rfl

end PrecompactSetDefs

section PrecompactSetUniformity

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A subset `A : Set G` is precompact if and only if it is totally bounded with respect to
`IsTopologicalGroup.leftUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_left
  /-- A subset `A : Set G` is precompact if and only if it is totally bounded with respect to
  `IsTopologicalAddGroup.leftUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_left (A : Set G) :
    IsPrecompactSet G A ↔ @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) A := by
  rw [isPrecompactSet_iff]
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
      (fun U ↦ { p : G × G | p.1⁻¹ * p.2 ∈ U }) :=
    (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  rw [hbas.totallyBounded_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U⁻¹ (inv_mem_nhds_one G hU) with ⟨F, hF⟩
    refine ⟨(F : Set G), F.finite_toSet, fun y hyA ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hF hyA) with ⟨g, hg, u, hu, rfl⟩
    refine Set.mem_biUnion hg ?_
    change (g * u)⁻¹ * g ∈ U
    simpa [mul_assoc] using Set.mem_inv.mp hu
  · rcases h U⁻¹ (inv_mem_nhds_one G hU) with ⟨t, ht, hcov⟩
    refine ⟨ht.toFinset, fun y hyA ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov hyA) with ⟨g, hg, hy⟩
    have hgy : y⁻¹ * g ∈ U⁻¹ := hy
    exact Set.mem_biUnion (ht.mem_toFinset.mpr hg) (Set.mem_smul_set.mpr
      ⟨g⁻¹ * y, by simpa [mul_inv_rev] using Set.mem_inv.mp hgy, mul_inv_cancel_left g y⟩)

/-- A subset `A : Set G` is totally bounded in `rightUniformSpace G` if and only if `A⁻¹` is
precompact. -/
@[to_additive TopologicalAddGroup.totallyBounded_right_iff_isPrecompactSet_neg
  /-- A subset `A : Set G` is totally bounded in `rightUniformSpace G` if and only if `-A` is
  precompact. -/]
theorem totallyBounded_right_iff_isPrecompactSet_inv (A : Set G) :
    @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A ↔ IsPrecompactSet G A⁻¹ := by
  classical
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
      (fun U ↦ { p : G × G | p.2 * p.1⁻¹ ∈ U }) :=
    (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.2 * p.1⁻¹)
  rw [hbas.totallyBounded_iff, isPrecompactSet_iff]
  refine ⟨fun h U hU ↦ ?_, fun h U hU ↦ ?_⟩
  · rcases h U hU with ⟨t, ht, hcov⟩
    refine ⟨ht.toFinset.image Inv.inv, fun z hzA ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov (Set.mem_inv.mp hzA)) with ⟨g, hg, hz⟩
    have hgz : g * z ∈ U := by simpa using hz
    exact Set.mem_biUnion (Finset.mem_image_of_mem Inv.inv (ht.mem_toFinset.mpr hg))
      ⟨g * z, hgz, inv_mul_cancel_left g z⟩
  · rcases h U hU with ⟨F, hF⟩
    refine ⟨(F.image Inv.inv : Set G), (F.image Inv.inv).finite_toSet, fun y hyA ↦ ?_⟩
    have hy_inv : y⁻¹ ∈ A⁻¹ := Set.mem_inv.mpr (by simpa using hyA)
    rcases Set.mem_iUnion₂.mp (hF hy_inv) with ⟨g, hg, u, hu, hygu⟩
    have hygu' : g * u = y⁻¹ := hygu
    refine Set.mem_biUnion (Finset.mem_image_of_mem Inv.inv hg) ?_
    change g⁻¹ * y⁻¹ ∈ U
    rw [← hygu', inv_mul_cancel_left]
    exact hu

/-- A subset `A : Set G` is totally bounded in `twoSidedUniformSpace G` if and only if both `A`
and `A⁻¹` are precompact. -/
@[to_additive TopologicalAddGroup.totallyBounded_twoSided_iff
  /-- A subset `A : Set G` is totally bounded in `twoSidedUniformSpace G` if and only if both `A`
  and `-A` are precompact. -/]
theorem totallyBounded_twoSided_iff (A : Set G) :
    @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A ↔
      IsPrecompactSet G A ∧ IsPrecompactSet G A⁻¹ := by
  have hiff : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A ↔
      @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) A ∧
      @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A := by
    simp_rw [@totallyBounded_iff_ultrafilter G]
    refine ⟨fun h ↦ ⟨fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G)⟩,
      fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_rightUniformSpace G)⟩⟩,
      fun ⟨hL, hR⟩ f hf ↦ ⟨(hL f hf).1, ?_⟩⟩
    rw [IsTopologicalGroup.twoSidedUniformSpace_eq_inf]
    exact le_inf (hL f hf).2 (hR f hf).2
  rw [hiff, ← isPrecompactSet_iff_totallyBounded_left,
    totallyBounded_right_iff_isPrecompactSet_inv]

end PrecompactSetUniformity

/-- For an inversion-symmetric subset `A⁻¹ = A`, `IsPrecompactSet G A` is equivalent to total
boundedness in `rightUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_right_of_neg_eq
  /-- For a negation-symmetric subset `-A = A`, `IsPrecompactSet G A` is equivalent to total
  boundedness in `rightUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_right_of_inv_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {A : Set G} (hA : A⁻¹ = A) :
    IsPrecompactSet G A ↔ @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A := by
  rw [totallyBounded_right_iff_isPrecompactSet_inv, hA]

/-- For an inversion-symmetric subset `A⁻¹ = A`, `IsPrecompactSet G A` is equivalent to total
boundedness in `twoSidedUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_twoSided_of_neg_eq
  /-- For a negation-symmetric subset `-A = A`, `IsPrecompactSet G A` is equivalent to total
  boundedness in `twoSidedUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_twoSided_of_inv_eq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {A : Set G} (hA : A⁻¹ = A) :
    IsPrecompactSet G A ↔ @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A := by
  rw [totallyBounded_twoSided_iff, hA, and_self]

/-- For a subgroup `H : Subgroup G`, `IsPrecompactSet G (H : Set G)` is equivalent to total
boundedness in `rightUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_addSubgroup_iff_totallyBounded_right
  /-- For an additive subgroup `H : AddSubgroup G`, `IsPrecompactSet G (H : Set G)` is equivalent
  to total boundedness in `rightUniformSpace G`. -/]
theorem isPrecompactSet_subgroup_iff_totallyBounded_right {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    IsPrecompactSet G (H : Set G) ↔
      @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) (H : Set G) :=
  isPrecompactSet_iff_totallyBounded_right_of_inv_eq (by ext x; simp)

/-- For a subgroup `H : Subgroup G`, `IsPrecompactSet G (H : Set G)` is equivalent to total
boundedness in `twoSidedUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_addSubgroup_iff_totallyBounded_twoSided
  /-- For an additive subgroup `H : AddSubgroup G`, `IsPrecompactSet G (H : Set G)` is equivalent
  to total boundedness in `twoSidedUniformSpace G`. -/]
theorem isPrecompactSet_subgroup_iff_totallyBounded_twoSided {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) :
    IsPrecompactSet G (H : Set G) ↔
      @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) (H : Set G) :=
  isPrecompactSet_iff_totallyBounded_twoSided_of_inv_eq (by ext x; simp)

section PrecompactSetPermanence

variable {G H : Type*} [Group G] [TopologicalSpace G]

/-- The empty set is precompact. -/
@[to_additive (attr := simp) TopologicalAddGroup.isPrecompactSet_empty
  /-- The empty set is precompact. -/]
theorem isPrecompactSet_empty : IsPrecompactSet G (∅ : Set G) :=
  fun _ _ ↦ ⟨∅, by simp⟩

/-- Every singleton `{x}` is precompact. -/
@[to_additive (attr := simp) TopologicalAddGroup.isPrecompactSet_singleton
  /-- Every singleton `{x}` is precompact. -/]
theorem isPrecompactSet_singleton (x : G) : IsPrecompactSet G ({x} : Set G) := by
  classical
  intro U hU
  refine ⟨{x}, fun y hy ↦ ?_⟩
  rcases hy with rfl
  exact Set.mem_biUnion (Finset.mem_singleton_self y) ⟨1, mem_of_mem_nhds hU, mul_one y⟩

/-- Subsets of precompact sets are precompact. -/
@[to_additive
  /-- Subsets of precompact sets are precompact. -/]
theorem IsPrecompactSet.subset {A B : Set G} (hB : IsPrecompactSet G B) (hAB : A ⊆ B) :
    IsPrecompactSet G A := fun U hU ↦
  let ⟨F, hF⟩ := hB U hU
  ⟨F, hAB.trans hF⟩

/-- Finite unions of precompact sets are precompact. -/
@[to_additive
  /-- Finite unions of precompact sets are precompact. -/]
theorem IsPrecompactSet.union {A B : Set G} (hA : IsPrecompactSet G A)
    (hB : IsPrecompactSet G B) : IsPrecompactSet G (A ∪ B) := by
  classical
  intro U hU
  obtain ⟨F₁, hF₁⟩ := hA U hU
  obtain ⟨F₂, hF₂⟩ := hB U hU
  refine ⟨F₁ ∪ F₂, Set.union_subset ?_ ?_⟩
  · exact hF₁.trans (Set.iUnion₂_mono' fun g hg ↦ ⟨g, Finset.mem_union_left F₂ hg, Subset.rfl⟩)
  · exact hF₂.trans (Set.iUnion₂_mono' fun g hg ↦ ⟨g, Finset.mem_union_right F₁ hg, Subset.rfl⟩)

/-- A union `A ∪ B` is precompact if and only if both `A` and `B` are precompact. -/
@[to_additive (attr := simp) TopologicalAddGroup.isPrecompactSet_union
  /-- A union `A ∪ B` is precompact if and only if both `A` and `B` are precompact. -/]
theorem isPrecompactSet_union {A B : Set G} :
    IsPrecompactSet G (A ∪ B) ↔ IsPrecompactSet G A ∧ IsPrecompactSet G B :=
  ⟨fun h ↦ ⟨h.subset Set.subset_union_left, h.subset Set.subset_union_right⟩,
   fun ⟨hA, hB⟩ ↦ hA.union hB⟩

/-- Images of precompact sets under continuous group homomorphisms are precompact. -/
@[to_additive
  /-- Images of precompact sets under continuous additive group homomorphisms are precompact. -/]
theorem IsPrecompactSet.image [Group H] [TopologicalSpace H] {F : Type*} [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (hf : Continuous f) {A : Set G}
    (hA : IsPrecompactSet G A) : IsPrecompactSet H (f '' A) := by
  classical
  intro V hV
  have hpre : f ⁻¹' V ∈ 𝓝 (1 : G) :=
    hf.continuousAt.preimage_mem_nhds (by simpa [map_one] using hV)
  obtain ⟨S, hS⟩ := hA (f ⁻¹' V) hpre
  refine ⟨S.image f, ?_⟩
  rintro _ ⟨x, hxA, rfl⟩
  rcases Set.mem_iUnion₂.mp (hS hxA) with ⟨g, hgS, u, hu, rfl⟩
  exact Set.mem_biUnion (Finset.mem_image_of_mem f hgS) ⟨f u, hu, (map_mul f g u).symm⟩

/-- Every compact subset of a group with continuous multiplication is precompact. -/
@[to_additive TopologicalAddGroup.isCompact_isPrecompactSet
  /-- Every compact subset of an additive group with continuous addition is precompact. -/]
theorem isCompact_isPrecompactSet [ContinuousMul G] {K : Set G} (hK : IsCompact K) :
    IsPrecompactSet G K := by
  intro U hU
  have hnhds : ∀ g : G, g • U ∈ 𝓝 g := fun g ↦ by
    have hpre : (fun y : G ↦ g⁻¹ * y) ⁻¹' U ∈ 𝓝 g :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
    have heq : (fun y : G ↦ g⁻¹ * y) ⁻¹' U = g • U := by
      ext y
      exact ⟨fun hy ↦ ⟨g⁻¹ * y, hy, mul_inv_cancel_left g y⟩,
        fun ⟨u, hu, hy⟩ ↦ by simpa [← hy] using hu⟩
    rwa [heq] at hpre
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover (fun g ↦ g • U) (fun g _ ↦ hnhds g)
  exact ⟨F, hF.2⟩

/-- Pulling back precompactness of `f '' A` along an inducing group homomorphism `f`. -/
@[to_additive
  /-- Pulling back precompactness of `f '' A` along an inducing additive homomorphism `f`. -/]
theorem IsPrecompactSet.of_isInducing [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (hf : IsInducing f) {A : Set G} (hA : IsPrecompactSet H (f '' A)) :
    IsPrecompactSet G A := by
  rw [isPrecompactSet_iff_totallyBounded_left] at hA ⊢
  exact (@totallyBounded_image_iff G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H) f A
    (IsTopologicalGroup.isUniformInducing_left_of_isInducing hf)).mp hA

/-- The closure of a precompact set in a topological group is precompact. -/
@[to_additive
  /-- The closure of a precompact set in a topological additive group is precompact. -/]
theorem IsPrecompactSet.closure [IsTopologicalGroup G] {A : Set G} (hA : IsPrecompactSet G A) :
    IsPrecompactSet G (closure A) := by
  rw [isPrecompactSet_iff_totallyBounded_left] at hA ⊢
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  exact hA.closure

/-- A closure `closure A` is precompact if and only if `A` is precompact. -/
@[to_additive (attr := simp) TopologicalAddGroup.isPrecompactSet_closure_iff
  /-- A closure `closure A` is precompact if and only if `A` is precompact. -/]
theorem isPrecompactSet_closure_iff [IsTopologicalGroup G] (A : Set G) :
    IsPrecompactSet G (closure A) ↔ IsPrecompactSet G A :=
  ⟨fun h ↦ h.subset subset_closure, fun h ↦ h.closure⟩

/-- Pointwise product of two precompact sets in a topological group is precompact. -/
@[to_additive
  /-- Pointwise sum of two precompact sets in a topological additive group is precompact. -/]
theorem IsPrecompactSet.mul [IsTopologicalGroup G] {A B : Set G} (hA : IsPrecompactSet G A)
    (hB : IsPrecompactSet G B) : IsPrecompactSet G (A * B) := by
  classical
  intro U hU
  obtain ⟨V, hV, hVV⟩ := exists_nhds_one_split hU
  obtain ⟨F₂, hF₂⟩ := hB V hV
  have hW : (⋂ f₂ ∈ F₂, (fun x : G ↦ f₂⁻¹ * x * f₂) ⁻¹' V) ∈ 𝓝 (1 : G) :=
    (Filter.biInter_finset_mem F₂).mpr fun f₂ _ ↦
      (show ContinuousAt (fun x : G ↦ f₂⁻¹ * x * f₂) 1 by fun_prop).preimage_mem_nhds
        (by simpa using hV)
  obtain ⟨F₁, hF₁⟩ := hA _ hW
  refine ⟨F₁ * F₂, ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rcases Set.mem_iUnion₂.mp (hF₁ ha) with ⟨f₁, hf₁, w, hw, rfl⟩
  rcases Set.mem_iUnion₂.mp (hF₂ hb) with ⟨f₂, hf₂, v, hv, rfl⟩
  refine Set.mem_biUnion (Finset.mul_mem_mul hf₁ hf₂) ?_
  have hw' : f₂⁻¹ * w * f₂ ∈ V := Set.mem_iInter₂.mp hw f₂ hf₂
  refine ⟨(f₂⁻¹ * w * f₂) * v, hVV _ hw' _ hv, ?_⟩
  change (f₁ * f₂) * (f₂⁻¹ * w * f₂ * v) = (f₁ * w) * (f₂ * v)
  simp only [mul_assoc, mul_inv_cancel_left]

end PrecompactSetPermanence

/-- In a commutative topological group `G`, `IsPrecompactSet G A` is equivalent to total
boundedness in `rightUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_right
  /-- In an abelian topological additive group `G`, `IsPrecompactSet G A` is equivalent to total
  boundedness in `rightUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_right (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (A : Set G) :
    IsPrecompactSet G A ↔ @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A := by
  rw [totallyBounded_right_iff_isPrecompactSet_inv]
  let invHom : G →* G := { toFun := Inv.inv, map_one' := inv_one, map_mul' := mul_inv }
  have himg : ∀ S : Set G, invHom '' S = S⁻¹ := fun S ↦ by ext x; simp [invHom, Set.mem_inv]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [himg A] using h.image invHom continuous_inv
  · simpa [himg A⁻¹] using h.image invHom continuous_inv

/-- In a commutative topological group `G`, `IsPrecompactSet G A` is equivalent to total
boundedness in `twoSidedUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_twoSided
  /-- In an abelian topological additive group `G`, `IsPrecompactSet G A` is equivalent to total
  boundedness in `twoSidedUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_twoSided (G : Type*) [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] (A : Set G) :
    IsPrecompactSet G A ↔ @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A := by
  rw [totallyBounded_twoSided_iff, ← totallyBounded_right_iff_isPrecompactSet_inv,
    ← isPrecompactSet_iff_totallyBounded_right, and_self]

/-- `Set.univ` is precompact if and only if `G` is a precompact topological group. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_univ_iff
  /-- `Set.univ` is precompact if and only if `G` is a precompact topological additive group. -/]
theorem isPrecompactSet_univ_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsPrecompactSet G (Set.univ : Set G) ↔ IsPrecompact G := by
  rw [isPrecompactSet_iff, isPrecompact_iff]
  simp [Set.univ_subset_iff]

section SubgroupPrecompact

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Precompactness of `Subtype.val ⁻¹' A` in a subgroup `K` for `A ⊆ K`. -/
@[to_additive TopologicalAddGroup.isPrecompactSet_preimage_subtypeVal_iff
  /-- Precompactness of `Subtype.val ⁻¹' A` in an additive subgroup `K` for `A ⊆ K`. -/]
theorem isPrecompactSet_preimage_subtypeVal_iff [IsTopologicalGroup G] (K : Subgroup G)
    {A : Set G} (hAK : A ⊆ K) :
    IsPrecompactSet K ((Subtype.val : K → G) ⁻¹' A) ↔ IsPrecompactSet G A := by
  have himg : (Subtype.val : K → G) '' ((Subtype.val : K → G) ⁻¹' A) = A :=
    Set.image_preimage_eq_of_subset (by simpa [Subtype.range_coe] using hAK)
  constructor
  · intro h
    simpa [himg] using h.image K.subtype continuous_subtype_val
  · intro h
    let _ : IsTopologicalGroup K := inferInstance
    have hind : IsInducing (K.subtype : K → G) := ⟨rfl⟩
    refine IsPrecompactSet.of_isInducing K.subtype hind ?_
    simpa [Subgroup.coe_subtype, himg] using h

/-- A subgroup `H : Subgroup G` is a precompact topological group if and only if its carrier
`(H : Set G)` is a precompact subset of `G`. -/
@[to_additive TopologicalAddGroup.isPrecompact_addSubgroup_iff
  /-- An additive subgroup `H : AddSubgroup G` is a precompact topological additive group if and
  only if its carrier `(H : Set G)` is a precompact subset of `G`. -/]
theorem isPrecompact_subgroup_iff [IsTopologicalGroup G] (H : Subgroup G) :
    IsPrecompact H ↔ IsPrecompactSet G (H : Set G) := by
  rw [← isPrecompactSet_univ_iff H]
  have huniv : (Set.univ : Set H) = (Subtype.val : H → G) ⁻¹' (H : Set G) := by ext x; simp
  rw [huniv]
  exact isPrecompactSet_preimage_subtypeVal_iff H Subset.rfl

/-- For subgroups `H ≤ K` of `G`, `H.subgroupOf K` (whose carrier is
`(Subtype.val : K → G) ⁻¹' (H : Set G)`) is a precompact topological group if and only if
`(H : Set G)` is a precompact subset of `G`. -/
@[to_additive TopologicalAddGroup.isPrecompact_addSubgroupOf_iff
  /-- For additive subgroups `H ≤ K` of `G`, `H.addSubgroupOf K` (whose carrier is
  `(Subtype.val : K → G) ⁻¹' (H : Set G)`) is a precompact topological additive group if and only
  if `(H : Set G)` is a precompact subset of `G`. -/]
theorem isPrecompact_subgroupOf_iff [IsTopologicalGroup G] {H K : Subgroup G} (hHK : H ≤ K) :
    IsPrecompact (H.subgroupOf K) ↔ IsPrecompactSet G (H : Set G) := by
  rw [isPrecompact_subgroup_iff (H.subgroupOf K)]
  exact isPrecompactSet_preimage_subtypeVal_iff K hHK

end SubgroupPrecompact

end TopologicalGroup

/-- Every compact subset of a group with continuous multiplication is precompact. -/
@[to_additive IsCompact.isPrecompactAddSet
  /-- Every compact subset of an additive group with continuous addition is precompact. -/]
theorem IsCompact.isPrecompactSet {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {K : Set G} (hK : IsCompact K) :
    TopologicalGroup.IsPrecompactSet G K :=
  TopologicalGroup.isCompact_isPrecompactSet hK

section ConvexPrecompact

/-- In a locally convex real topological vector space, the convex hull of a precompact set is
precompact. -/
theorem Convex.isPrecompactSet_convexHull {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    {s : Set V} (hs : TopologicalAddGroup.IsPrecompactSet V s) :
    TopologicalAddGroup.IsPrecompactSet V (convexHull ℝ s) := by
  let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
  have _ : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  exact (TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_right V (convexHull ℝ s)).mpr
    ((TopologicalAddGroup.isPrecompactSet_iff_totallyBounded_right V s).mp hs).convexHull

end ConvexPrecompact

/-! ### Section 2: Locally Precompact Topological Groups and Raïkov Completions -/

/-- A topological additive group `G` is **locally precompact** if it admits a precompact
neighborhood of `0`. -/
class TopologicalAddGroup.IsLocallyPrecompact (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Existence of a precompact neighborhood of `0`. -/
  exists_isPrecompactSet_nhds_zero :
    ∃ U ∈ 𝓝 (0 : G), TopologicalAddGroup.IsPrecompactSet G U

/-- A topological group `G` is **locally precompact** if it admits a precompact neighborhood of
`1`. -/
@[to_additive existing TopologicalAddGroup.IsLocallyPrecompact]
class TopologicalGroup.IsLocallyPrecompact (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Existence of a precompact identity neighborhood. -/
  exists_isPrecompactSet_nhds_one :
    ∃ U ∈ 𝓝 (1 : G), TopologicalGroup.IsPrecompactSet G U

namespace TopologicalGroup

/-- Definitional characterization of `TopologicalGroup.IsLocallyPrecompact`. -/
@[to_additive TopologicalAddGroup.isLocallyPrecompact_def
  /-- Definitional characterization of `TopologicalAddGroup.IsLocallyPrecompact`. -/]
lemma isLocallyPrecompact_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsLocallyPrecompact G ↔ ∃ U ∈ 𝓝 (1 : G), IsPrecompactSet G U :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

@[to_additive (attr := simp, grind =) TopologicalAddGroup.isLocallyPrecompact_iff]
theorem isLocallyPrecompact_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsLocallyPrecompact G ↔ ∃ U ∈ 𝓝 (1 : G), IsPrecompactSet G U :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every locally compact topological group is locally precompact. -/
@[to_additive /-- Every locally compact topological additive group is locally precompact. -/]
instance (priority := 100) IsLocallyPrecompact.of_locallyCompactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] :
    IsLocallyPrecompact G := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  exact ⟨⟨K, hK_nhds, isCompact_isPrecompactSet hK_comp⟩⟩

/-- Every precompact topological group is locally precompact. -/
@[to_additive /-- Every precompact topological additive group is locally precompact. -/]
instance (priority := 90) IsLocallyPrecompact.of_isPrecompact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [hG : IsPrecompact G] :
    IsLocallyPrecompact G :=
  ⟨⟨Set.univ, Filter.univ_mem, (isPrecompactSet_univ_iff G).mpr hG⟩⟩

/-- Local precompactness pulls back along any inducing group homomorphism. -/
@[to_additive /-- Local precompactness pulls back along any inducing additive homomorphism. -/]
theorem IsLocallyPrecompact.of_isInducing {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {F : Type*} [FunLike F G H] [MonoidHomClass F G H]
    (f : F) (hf : IsInducing f) (hH : IsLocallyPrecompact H) :
    IsLocallyPrecompact G := by
  obtain ⟨V, hV_nhds, hV_pre⟩ := hH.1
  have hU_nhds : f ⁻¹' V ∈ 𝓝 (1 : G) :=
    hf.continuous.continuousAt.preimage_mem_nhds (by simpa [map_one] using hV_nhds)
  refine ⟨⟨f ⁻¹' V, hU_nhds, IsPrecompactSet.of_isInducing f hf ?_⟩⟩
  exact hV_pre.subset (Set.image_preimage_subset f V)

/-- Every subgroup of a locally precompact topological group is locally precompact. -/
@[to_additive TopologicalAddGroup.IsLocallyPrecompact.subgroup
  /-- Every additive subgroup of a locally precompact group is locally precompact. -/]
theorem IsLocallyPrecompact.subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsLocallyPrecompact G) (S : Subgroup G) :
    IsLocallyPrecompact S :=
  IsLocallyPrecompact.of_isInducing S.subtype IsInducing.subtypeVal hG

/-- Instance version of `IsLocallyPrecompact.subgroup`. -/
@[to_additive TopologicalAddGroup.instIsLocallyPrecompactAddSubgroup]
instance instIsLocallyPrecompactSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsLocallyPrecompact G] (S : Subgroup G) :
    IsLocallyPrecompact S :=
  ‹IsLocallyPrecompact G›.subgroup S

/-- Binary product of locally precompact topological groups is locally precompact. -/
@[to_additive TopologicalAddGroup.IsLocallyPrecompact.prod
  /-- Binary product of locally precompact additive groups is locally precompact. -/]
theorem IsLocallyPrecompact.prod {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hG : IsLocallyPrecompact G) (hH : IsLocallyPrecompact H) :
    IsLocallyPrecompact (G × H) := by
  obtain ⟨U, hU_nhds, hU_pre⟩ := hG.1
  obtain ⟨V, hV_nhds, hV_pre⟩ := hH.1
  refine ⟨⟨U ×ˢ V, prod_mem_nhds hU_nhds hV_nhds, ?_⟩⟩
  have heq : U ×ˢ V = (MonoidHom.inl G H '' U) * (MonoidHom.inr G H '' V) := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(a, 1), ⟨a, ha, rfl⟩, (1, b), ⟨b, hb, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩
      have hxy' : (x, y) = (a, b) := by
        simpa [MonoidHom.inl_apply, MonoidHom.inr_apply] using hxy
      rcases Prod.mk.inj hxy' with ⟨rfl, rfl⟩
      exact ⟨hx, hy⟩
  rw [heq]
  exact (hU_pre.image (MonoidHom.inl G H) (continuous_id.prodMk continuous_const)).mul
    (hV_pre.image (MonoidHom.inr G H) (continuous_const.prodMk continuous_id))

/-- Instance version of `IsLocallyPrecompact.prod`. -/
@[to_additive TopologicalAddGroup.instIsLocallyPrecompactProd]
instance instIsLocallyPrecompactProd {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [IsLocallyPrecompact G] [IsLocallyPrecompact H] : IsLocallyPrecompact (G × H) :=
  ‹IsLocallyPrecompact G›.prod ‹IsLocallyPrecompact H›

/-- **Raïkov completion characterization of local precompactness**: a topological group `G` is
locally precompact if and only if its two-sided Raïkov completion `RaikovCompletion G` is locally
compact. -/
@[to_additive TopologicalAddGroup.isLocallyPrecompact_iff_locallyCompactSpace_addRaikovCompletion
  /-- **Raïkov completion characterization of local precompactness**: a topological additive group
  `G` is locally precompact if and only if its two-sided Raïkov completion
  `AddRaikovCompletion G` is locally compact. -/]
theorem isLocallyPrecompact_iff_locallyCompactSpace_raikovCompletion (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsLocallyPrecompact G ↔ LocallyCompactSpace (RaikovCompletion G) := by
  constructor
  · rintro ⟨⟨U, hU_nhds, hU_pre⟩⟩
    let W : Set G := U ∩ U⁻¹
    have hW_nhds : W ∈ 𝓝 (1 : G) := inter_mem hU_nhds (inv_mem_nhds_one G hU_nhds)
    have hW_pre : IsPrecompactSet G W := hU_pre.subset inter_subset_left
    have hWinv_pre : IsPrecompactSet G W⁻¹ := by
      refine hU_pre.subset fun x hx ↦ ?_
      have hx' : x⁻¹ ∈ W := Set.mem_inv.mp hx
      simpa using hx'.2
    have hW_tb : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) W :=
      (totallyBounded_twoSided_iff G W).mpr ⟨hW_pre, hWinv_pre⟩
    have huc : @UniformContinuous G (RaikovCompletion G)
        (IsTopologicalGroup.twoSidedUniformSpace G) _ (RaikovCompletion.coeHom G) :=
      @IsUniformInducing.uniformContinuous G (RaikovCompletion G)
        (IsTopologicalGroup.twoSidedUniformSpace G) _ (RaikovCompletion.coeHom G)
        (RaikovCompletion.isUniformInducing_coeHom G)
    have himg_tb : TotallyBounded ((RaikovCompletion.coeHom G) '' W) :=
      @TotallyBounded.image G (RaikovCompletion G) (IsTopologicalGroup.twoSidedUniformSpace G)
        _ (RaikovCompletion.coeHom G) W hW_tb huc
    let K : Set (RaikovCompletion G) := closure ((RaikovCompletion.coeHom G) '' W)
    have hK_comp : IsCompact K := himg_tb.closure.isCompact_of_isClosed isClosed_closure
    have hK_nhds : K ∈ 𝓝 (1 : RaikovCompletion G) := by
      simpa [K, map_one] using
        (RaikovCompletion.isDenseInducing_coeHom G).closure_image_mem_nhds hW_nhds
    have hWLC : WeaklyLocallyCompactSpace (RaikovCompletion G) := ⟨fun x ↦ by
      refine ⟨x • K, hK_comp.image (continuous_const_mul x), ?_⟩
      have hpre : (Homeomorph.mulLeft x).symm ⁻¹' K = x • K := by
        ext y
        refine ⟨fun hy ↦ ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩, fun ⟨k, hk, hy⟩ ↦ ?_⟩
        rw [← hy]; change x⁻¹ * (x * k) ∈ K; simpa using hk
      rw [← hpre]
      have hmem : K ∈ 𝓝 ((Homeomorph.mulLeft x).symm x) := by
        change K ∈ 𝓝 (x⁻¹ * x); simpa using hK_nhds
      exact (Homeomorph.mulLeft x).symm.continuous.continuousAt.preimage_mem_nhds hmem⟩
    exact inferInstance
  · intro hLC
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : RaikovCompletion G)
    have hK_tb : TotallyBounded K := hK_comp.totallyBounded
    let U : Set G := (RaikovCompletion.coeHom G) ⁻¹' K
    have hU_nhds : U ∈ 𝓝 (1 : G) :=
      (map_continuous (RaikovCompletion.coeHom G)).continuousAt.preimage_mem_nhds
        (by simpa [map_one] using hK_nhds)
    have himg_tb : TotallyBounded ((RaikovCompletion.coeHom G) '' U) :=
      hK_tb.subset (Set.image_preimage_subset _ K)
    have hU_tb2 : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) U :=
      (@totallyBounded_image_iff G (RaikovCompletion G)
        (IsTopologicalGroup.twoSidedUniformSpace G) _ (RaikovCompletion.coeHom G) U
        (RaikovCompletion.isUniformInducing_coeHom G)).mp himg_tb
    exact ⟨⟨U, hU_nhds, (totallyBounded_twoSided_iff G U).mp hU_tb2 |>.1⟩⟩

end TopologicalGroup

/-- Invariance of `TopologicalGroup.IsLocallyPrecompact` under continuous multiplicative
equivalences. -/
@[to_additive
  /-- Invariance of `TopologicalAddGroup.IsLocallyPrecompact` under continuous additive
  equivalences. -/]
theorem ContinuousMulEquiv.isLocallyPrecompact_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) :
    TopologicalGroup.IsLocallyPrecompact G ↔ TopologicalGroup.IsLocallyPrecompact H :=
  ⟨fun h ↦ h.of_isInducing e.symm e.symm.isEmbedding.isInducing,
   fun h ↦ h.of_isInducing e e.isEmbedding.isInducing⟩

/-! ### Section 3: Locally Compact and Locally Finite-Dimensional Subgroups of Real TVSs -/

section TVSPreliminaries

/-- Every locally compact subgroup of a Hausdorff topological group is closed. -/
@[to_additive TopologicalAddGroup.isClosed_of_locallyCompactSpace
  /-- Every locally compact additive subgroup of a Hausdorff topological additive group is
  closed. -/]
theorem TopologicalGroup.isClosed_of_locallyCompactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (H : Subgroup G) [LocallyCompactSpace H] :
    IsClosed (H : Set G) := by
  refine H.isClosed_of_isLocallyClosedAt H.one_mem ?_
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : H)
  rw [nhds_induced] at hK_nhds
  obtain ⟨V, hV_nhds, hVK⟩ := Filter.mem_comap.mp hK_nhds
  obtain ⟨U, hUV, hU_open, h1U⟩ := mem_nhds_iff.mp hV_nhds
  have hK'_closed : IsClosed ((Subtype.val : H → G) '' K) :=
    (hK_comp.image continuous_subtype_val).isClosed
  refine isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mpr
    ⟨(Subtype.val : H → G) '' K, hK'_closed, ?_⟩
  filter_upwards [hU_open.mem_nhds h1U] with x hxU
  exact ⟨fun hxH ↦ ⟨⟨x, hxH⟩, hVK (hUV hxU), rfl⟩, fun ⟨h, _, hhx⟩ ↦ hhx ▸ h.2⟩

namespace TopologicalAddGroup

/-- Every compact additive subgroup `H` (in the subspace topology) of a Hausdorff real topological
vector space `V` is trivial (`H = ⊥`). -/
theorem eq_bot_of_isCompact_addSubgroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (H : AddSubgroup V) (hH_comp : IsCompact (H : Set V)) : H = ⊥ := by
  rw [eq_bot_iff]
  intro x hxH
  by_contra hx0
  have hpre_comp : IsCompact ((fun t : ℝ ↦ t • x) ⁻¹' (H : Set V)) :=
    (isClosedEmbedding_smul_left hx0).isCompact_preimage hH_comp
  obtain ⟨R, hR⟩ := hpre_comp.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hn_mem : (n : ℝ) ∈ (fun t : ℝ ↦ t • x) ⁻¹' (H : Set V) := by
    change (n : ℝ) • x ∈ H
    rw [Nat.cast_smul_eq_nsmul]
    exact H.nsmul_mem hxH n
  linarith [hR hn_mem]

/-- Every compact additive subgroup `H` (`[CompactSpace H]`) of a Hausdorff real topological
vector space `V` is trivial (`H = ⊥`). -/
theorem eq_bot_of_compactSpace_tvs {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (H : AddSubgroup V) [CompactSpace H] : H = ⊥ :=
  eq_bot_of_isCompact_addSubgroup H
    (Subtype.range_coe (s := (H : Set V)) ▸ isCompact_range continuous_subtype_val)

/-- If an additive subgroup `G` of a Hausdorff real topological vector space `V` is topologically
isomorphic to a finite-dimensional real topological vector space `W`, then `G` is the carrier of a
finite-dimensional real linear subspace of `V`. -/
theorem finiteDimensional_submodule_of_continuousAddEquiv {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] [T2Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousSMul ℝ W]
    [FiniteDimensional ℝ W] (G : AddSubgroup V) (e : W ≃ₜ+ G) :
    ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧ (E : Set V) = G := by
  let f : W →+ V := G.subtype.comp e.toAddMonoidHom
  let φ : W →L[ℝ] V := f.toRealLinearMap (continuous_subtype_val.comp e.continuous)
  refine ⟨LinearMap.range φ.toLinearMap, inferInstance, ?_⟩
  ext y
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ (e w).2, fun hyG ↦ ⟨e.symm ⟨y, hyG⟩, ?_⟩⟩
  change (e (e.symm ⟨y, hyG⟩) : V) = y
  rw [e.apply_symm_apply]

end TopologicalAddGroup

end TVSPreliminaries

/-! ### Section 4: Locally Finite-Dimensional Subgroups and Structure Theorems -/

namespace TopologicalAddGroup

section LocallyFiniteDimDefs

/-- An additive subgroup `G` of a real topological vector space `V` is **locally
finite-dimensional** if there exists a finite-dimensional real linear subspace `E ≤ V` whose
preimage in `G` is open. -/
def IsLocallyFiniteDim {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : AddSubgroup V) : Prop :=
  ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧
    IsOpen ((Subtype.val : G → V) ⁻¹' (E : Set V))

/-- Definitional characterization of `TopologicalAddGroup.IsLocallyFiniteDim`. -/
lemma isLocallyFiniteDim_def {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : AddSubgroup V) :
    IsLocallyFiniteDim G =
      (∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧
        IsOpen ((Subtype.val : G → V) ⁻¹' (E : Set V))) :=
  rfl

@[simp, grind =]
theorem isLocallyFiniteDim_iff {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (G : AddSubgroup V) :
    IsLocallyFiniteDim G ↔
      ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧
        IsOpen ((Subtype.val : G → V) ⁻¹' (E : Set V)) :=
  Iff.rfl

/-- `IsLocallyFiniteDim G` is equivalent to the existence of an open additive subgroup `U` of `G`
whose image in `V` spans a finite-dimensional real vector subspace. -/
theorem isLocallyFiniteDim_iff_exists_openAddSubgroup {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    (G : AddSubgroup V) :
    IsLocallyFiniteDim G ↔
      ∃ U : OpenAddSubgroup G,
        FiniteDimensional ℝ (Submodule.span ℝ ((Subtype.val : G → V) '' (U : Set G))) := by
  rw [isLocallyFiniteDim_iff]
  constructor
  · rintro ⟨E, hE_fd, hU_open⟩
    let U : OpenAddSubgroup G := ⟨E.toAddSubgroup.comap G.subtype, hU_open⟩
    exact ⟨U, Submodule.finiteDimensional_of_le
      (Submodule.span_le.mpr (Set.image_preimage_subset _ _))⟩
  · rintro ⟨U, hU_fd⟩
    let E : Submodule ℝ V := Submodule.span ℝ ((Subtype.val : G → V) '' (U : Set G))
    have hle : U.toAddSubgroup ≤ E.toAddSubgroup.comap G.subtype := fun u hu ↦
      Submodule.subset_span ⟨u, hu, rfl⟩
    have hE_open : IsOpen ((Subtype.val : G → V) ⁻¹' (E : Set V)) :=
      AddSubgroup.isOpen_mono hle U.isOpen
    exact ⟨E, hU_fd, hE_open⟩

/-- Monotonicity of `IsLocallyFiniteDim` under subgroup inclusion `H ≤ G`. -/
theorem IsLocallyFiniteDim.mono {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    {G H : AddSubgroup V} (hG : IsLocallyFiniteDim G) (hHG : H ≤ G) :
    IsLocallyFiniteDim H := by
  obtain ⟨E, hE_fd, hU_open⟩ := hG
  have hsub : (H : Set V) ⊆ (G : Set V) := hHG
  have hpre : (Subtype.val : H → V) ⁻¹' (E : Set V) =
      Set.inclusion hsub ⁻¹' ((Subtype.val : G → V) ⁻¹' (E : Set V)) := rfl
  rw [isLocallyFiniteDim_iff]
  exact ⟨E, hE_fd, hpre ▸ hU_open.preimage (continuous_inclusion hsub)⟩

/-- Any subgroup of a locally finite-dimensional subgroup of `V` is locally finite-dimensional. -/
theorem IsLocallyFiniteDim.subgroup {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {G : AddSubgroup V} (hG : IsLocallyFiniteDim G) (S : AddSubgroup G) :
    IsLocallyFiniteDim (S.map G.subtype) :=
  hG.mono (AddSubgroup.map_subtype_le S)

/-- The topological closure of a locally finite-dimensional subgroup in a Hausdorff real
topological vector space is again locally finite-dimensional. -/
theorem IsLocallyFiniteDim.topologicalClosure {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    {G : AddSubgroup V} (hG : IsLocallyFiniteDim G) :
    IsLocallyFiniteDim G.topologicalClosure := by
  obtain ⟨E, hE_fd, hU_open⟩ := hG
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hU_open
  have h0W : (0 : V) ∈ W := by
    have h0_pre : (0 : G) ∈ (Subtype.val : G → V) ⁻¹' W := hW_eq ▸ E.zero_mem
    exact h0_pre
  have hGW_sub : (G : Set V) ∩ W ⊆ (E : Set V) := by
    rintro x ⟨hxG, hxW⟩
    have hx_pre : (⟨x, hxG⟩ : G) ∈ (Subtype.val : G → V) ⁻¹' W := hxW
    rwa [hW_eq] at hx_pre
  have hcl_sub : (G.topologicalClosure : Set V) ∩ W ⊆ (E : Set V) := by
    rintro x ⟨hx_cl, hxW⟩
    have hx_clGW : x ∈ closure ((G : Set V) ∩ W) := by
      rw [AddSubgroup.topologicalClosure_coe] at hx_cl
      rw [mem_closure_iff_nhds]
      intro O hO
      rcases mem_closure_iff_nhds.mp hx_cl (O ∩ W) (inter_mem hO (hW_open.mem_nhds hxW)) with
        ⟨y, ⟨hyO, hyW⟩, hyG⟩
      exact ⟨y, hyO, hyG, hyW⟩
    exact closure_minimal hGW_sub E.isClosed_of_finiteDimensional hx_clGW
  refine ⟨E, hE_fd, AddSubgroup.isOpen_of_mem_nhds
    (E.toAddSubgroup.comap G.topologicalClosure.subtype) (g := 0) ?_⟩
  filter_upwards [(hW_open.preimage continuous_subtype_val).mem_nhds h0W] with x hxW
  exact hcl_sub ⟨x.2, hxW⟩

end LocallyFiniteDimDefs

section TFAEHelpers

private lemma baer_pi_real (n : ℕ) : Module.Baer ℤ (Fin n → ℝ) := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | hm := eq_or_ne m 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hx
    subst hx
    exact (map_zero g).symm
  let gm : Fin n → ℝ := g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
  have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
  refine ⟨LinearMap.toSpanSingleton ℤ (Fin n → ℝ) ((1 / (m : ℝ)) • gm), fun x hx ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hx with ⟨k, rfl⟩
  rw [map_zsmul, LinearMap.toSpanSingleton_apply, ← Int.cast_smul_eq_zsmul ℝ m, smul_smul,
    mul_one_div_cancel hm_ne, one_smul, ← map_zsmul g, SetLike.mk_smul_mk]

private lemma baer_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.Baer ℤ A) (e : A ≃+ B) : Module.Baer ℤ B := fun I g ↦ by
  obtain ⟨φ, hφ⟩ := hA I (e.symm.toAddMonoidHom.toIntLinearMap.comp g)
  refine ⟨e.toAddMonoidHom.toIntLinearMap.comp φ, fun x hx ↦ ?_⟩
  have h1 := hφ x hx
  simp only [LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, AddEquiv.coe_toAddMonoidHom]
    at h1 ⊢
  rw [h1]
  exact e.apply_symm_apply _

private lemma firstCountableTopology_of_isFiniteDimRealLieGroup {G : Type*} [Group G]
    [TopologicalSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) :
    FirstCountableTopology G := by
  obtain ⟨_, d, cs, _⟩ := hG
  let _ := cs
  refine ⟨fun x ↦ ?_⟩
  rw [← (chartAt (EuclideanSpace ℝ (Fin d)) x).symm_map_nhds_eq (mem_chart_source _ x)]
  exact Filter.map.isCountablyGenerated _ _

private lemma hasNoSmallSubgroups_multiplicative_of_locallyCompactSpace {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (G : AddSubgroup V) [LocallyCompactSpace G] :
    TopologicalGroup.HasNoSmallSubgroups (Multiplicative G) := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (0 : G)
  refine ⟨K, hK_nhds, fun H hHK ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  let H_add : AddSubgroup G :=
    { carrier := Multiplicative.ofAdd ⁻¹' (H : Set (Multiplicative G))
      zero_mem' := H.one_mem
      add_mem' := fun ha hb ↦ H.mul_mem ha hb
      neg_mem' := fun ha ↦ H.inv_mem ha }
  have hcl_comp : IsCompact (closure (H_add : Set G)) :=
    hK_comp.of_isClosed_subset isClosed_closure (hK_comp.isClosed.closure_subset_iff.mpr hHK)
  let H_V : AddSubgroup V := H_add.topologicalClosure.map G.subtype
  have hHV_bot : H_V = ⊥ :=
    eq_bot_of_isCompact_addSubgroup H_V (hcl_comp.image continuous_subtype_val)
  have hxV : ((Multiplicative.toAdd x : G) : V) ∈ H_V :=
    ⟨Multiplicative.toAdd x, subset_closure hx, rfl⟩
  rw [hHV_bot, AddSubgroup.mem_bot] at hxV
  exact Multiplicative.toAdd.injective (Subtype.ext hxV)

private lemma locallyCompactSpace_of_openAddSubgroup {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (U : OpenAddSubgroup G) [LocallyCompactSpace U] :
    LocallyCompactSpace G := by
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (0 : U)
  have hK'_comp : IsCompact ((Subtype.val : U → G) '' K) := hK_comp.image continuous_subtype_val
  have hK'_nhds : (Subtype.val : U → G) '' K ∈ 𝓝 (0 : G) := by
    convert U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hK_nhds
  have hWLC : WeaklyLocallyCompactSpace G := ⟨fun g ↦ by
    refine ⟨g +ᵥ ((Subtype.val : U → G) '' K), hK'_comp.image (continuous_const_add g), ?_⟩
    have hpre : (Homeomorph.addLeft g).symm ⁻¹' ((Subtype.val : U → G) '' K) =
        g +ᵥ ((Subtype.val : U → G) '' K) := by
      ext y
      refine ⟨fun hy ↦ ⟨-g + y, hy, add_neg_cancel_left g y⟩, fun ⟨k, hk, hy⟩ ↦ ?_⟩
      rw [← hy]; change -g + (g + k) ∈ (Subtype.val : U → G) '' K; simpa using hk
    rw [← hpre]
    have hmem : (Subtype.val : U → G) '' K ∈ 𝓝 ((Homeomorph.addLeft g).symm g) := by
      change (Subtype.val : U → G) '' K ∈ 𝓝 (-g + g); simpa using hK'_nhds
    exact (Homeomorph.addLeft g).symm.continuous.continuousAt.preimage_mem_nhds hmem⟩
  exact inferInstance

private lemma exists_splitting_of_isFiniteDimRealLieGroup {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (G : AddSubgroup V) (hLie : TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative G)) :
    ∃ (E : Submodule ℝ V) (hEG : (E : Set V) ⊆ G) (H : AddSubgroup G),
      FiniteDimensional ℝ E ∧ DiscreteTopology H ∧
        IsClosed ((Subtype.val : G → V) '' (H : Set G)) ∧
        ∃ e : (E × H) ≃ₜ+ G, ∀ x y, e (x, y) = ⟨x.1, hEG x.2⟩ + y := by
  let L := Multiplicative G
  let L₀ : OpenSubgroup L :=
    { Subgroup.connectedComponentOfOne L with isOpen' := hLie.isOpen_connectedComponent 1 }
  let _ : PreconnectedSpace L₀ :=
    Subtype.preconnectedSpace (s := (L₀ : Set L)) isPreconnected_connectedComponent
  obtain ⟨a, b, ⟨eL₀⟩⟩ :=
    (hLie.openSubgroup L₀).exists_continuousMulEquiv_euclidean_prod_torus
  have htorus_triv : ∀ z : Fin b → Circle, (eL₀.symm (1, z) : L) = 1 := fun z ↦ by
    let T_sub : Subgroup L := (Subgroup.prod ⊥ (⊤ : Subgroup (Fin b → Circle))).map
      (L₀.toSubgroup.subtype.comp eL₀.symm.toMonoidHom)
    let T_add : AddSubgroup V :=
      { carrier := (Subtype.val : G → V) ''
          (Multiplicative.toAdd '' (T_sub : Set (Multiplicative G)))
        zero_mem' := ⟨0, ⟨1, T_sub.one_mem, rfl⟩, rfl⟩
        add_mem' := by
          rintro _ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨_, ⟨x * y, T_sub.mul_mem hx hy, rfl⟩, rfl⟩
        neg_mem' := by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨_, ⟨x⁻¹, T_sub.inv_mem hx, rfl⟩, rfl⟩ }
    have hT_comp : IsCompact (T_add : Set V) := by
      let φ : (Fin b → Circle) → V := fun w ↦
        ((Multiplicative.toAdd (eL₀.symm (1, w) : L) : G) : V)
      have hφ_cont : Continuous φ := continuous_subtype_val.comp (continuous_toAdd.comp
        (continuous_subtype_val.comp (eL₀.symm.continuous.comp
          (continuous_const.prodMk continuous_id))))
      have himg : (T_add : Set V) = Set.range φ := by
        ext v
        constructor
        · rintro ⟨_, ⟨_, ⟨⟨u, w⟩, ⟨hu, _⟩, rfl⟩, rfl⟩, rfl⟩
          obtain rfl : u = 1 := hu; exact ⟨w, rfl⟩
        · rintro ⟨w, rfl⟩
          exact ⟨_, ⟨_, ⟨(1, w), ⟨rfl, trivial⟩, rfl⟩, rfl⟩, rfl⟩
      rw [himg]
      exact isCompact_range hφ_cont
    have hz_mem : ((Multiplicative.toAdd (eL₀.symm (1, z) : L) : G) : V) ∈ T_add :=
      ⟨_, ⟨_, ⟨(1, z), ⟨rfl, trivial⟩, rfl⟩, rfl⟩, rfl⟩
    rw [eq_bot_of_isCompact_addSubgroup T_add hT_comp, AddSubgroup.mem_bot] at hz_mem
    exact Multiplicative.toAdd.injective (Subtype.ext hz_mem)
  let eMul : Multiplicative (Fin a → ℝ) ≃ₜ* Multiplicative (Fin a → ℝ) × (Fin b → Circle) :=
    { toFun := fun v ↦ (v, 1)
      invFun := fun p ↦ p.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, z⟩ ↦ by
        refine Prod.ext rfl ?_
        have h1 : eL₀.symm (1, z) = 1 := Subtype.ext (htorus_triv z)
        have h2 := congrArg eL₀ h1
        rw [eL₀.apply_symm_apply, map_one] at h2
        exact (Prod.mk.injEq _ _ _ _).mp h2 |>.2.symm
      map_mul' := fun _ _ ↦ Prod.ext rfl (one_mul 1).symm
      continuous_toFun := continuous_id.prodMk continuous_const
      continuous_invFun := continuous_fst }
  let eL₀_mul : Multiplicative (Fin a → ℝ) ≃ₜ* L₀ := eMul.trans eL₀.symm
  let G₀ : OpenAddSubgroup G :=
    { carrier := Multiplicative.toAdd '' (L₀ : Set L)
      zero_mem' := ⟨1, L₀.one_mem, rfl⟩
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x * y, L₀.mul_mem hx hy, rfl⟩
      neg_mem' := by rintro _ ⟨x, hx, rfl⟩; exact ⟨x⁻¹, L₀.inv_mem hx, rfl⟩
      isOpen' := by
        have heq : (Multiplicative.toAdd '' (L₀ : Set L) : Set G) =
            Multiplicative.ofAdd ⁻¹' (L₀ : Set L) := by
          ext g; exact ⟨fun ⟨x, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨Multiplicative.ofAdd g, hg, rfl⟩⟩
        exact heq ▸ L₀.isOpen.preimage continuous_ofAdd }
  have hG₀_mem : ∀ {g : G} (hg : g ∈ G₀), Multiplicative.ofAdd g ∈ L₀ := by
    rintro g ⟨x, hx, rfl⟩; exact hx
  let eG₀ : (Fin a → ℝ) ≃ₜ+ G₀ :=
    { toFun := fun v ↦
        ⟨Multiplicative.toAdd (eL₀_mul (Multiplicative.ofAdd v)).1,
          (eL₀_mul (Multiplicative.ofAdd v)).1, (eL₀_mul (Multiplicative.ofAdd v)).2, rfl⟩
      invFun := fun y ↦ Multiplicative.toAdd (eL₀_mul.symm ⟨Multiplicative.ofAdd y.1, hG₀_mem y.2⟩)
      left_inv := fun v ↦ by simp
      right_inv := fun y ↦ by ext1; simp
      map_add' := fun x y ↦ by
        ext1
        change Multiplicative.toAdd (eL₀_mul (Multiplicative.ofAdd (x + y))).1 =
          Multiplicative.toAdd (eL₀_mul (Multiplicative.ofAdd x)).1 +
            Multiplicative.toAdd (eL₀_mul (Multiplicative.ofAdd y)).1
        rw [ofAdd_add, map_mul, Subgroup.coe_mul]
        rfl
      continuous_toFun := (continuous_toAdd.comp (continuous_subtype_val.comp
        (eL₀_mul.continuous.comp continuous_ofAdd))).subtype_mk _
      continuous_invFun := continuous_toAdd.comp (eL₀_mul.symm.continuous.comp
        ((continuous_ofAdd.comp continuous_subtype_val).subtype_mk _)) }
  let G₀_V : AddSubgroup V := G₀.toAddSubgroup.map G.subtype
  have hG₀V_sub : ∀ {v : V}, v ∈ G₀_V → v ∈ G := by rintro _ ⟨g, _, rfl⟩; exact g.2
  have hG₀V_mem : ∀ {v : V} (hv : v ∈ G₀_V), (⟨v, hG₀V_sub hv⟩ : G) ∈ G₀ := by
    rintro _ ⟨g, hg, rfl⟩; exact hg
  let eG₀V : G₀ ≃ₜ+ G₀_V :=
    { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
      invFun := fun y ↦ ⟨⟨y.1, hG₀V_sub y.2⟩, hG₀V_mem y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  obtain ⟨E, hE_fd, hE_eq⟩ :=
    finiteDimensional_submodule_of_continuousAddEquiv G₀_V (eG₀.trans eG₀V)
  have hEG : (E : Set V) ⊆ G :=
    fun v hv ↦ hG₀V_sub (by rw [← SetLike.mem_coe, ← hE_eq]; exact hv)
  have hE_G₀ : ∀ {v : V} (hv : v ∈ E), (⟨v, hEG hv⟩ : G) ∈ G₀ :=
    fun hv ↦ hG₀V_mem (by rw [← SetLike.mem_coe, ← hE_eq]; exact hv)
  have hBaer : Module.Baer ℤ G₀ := baer_of_addEquiv (baer_pi_real a) eG₀.toAddEquiv
  obtain ⟨r, hr⟩ := hBaer.extension_property_addMonoidHom G₀.toAddSubgroup.subtype
    G₀.toAddSubgroup.subtype_injective (AddMonoidHom.id G₀)
  have hr_id : ∀ x : G₀, r x.1 = x := fun x ↦ DFunLike.congr_fun hr x
  have hr_cont : Continuous r := by
    refine continuous_of_continuousAt_zero r ?_
    rw [ContinuousAt, map_zero]
    intro W hW
    have hpre : (Subtype.val : G₀ → G) ⁻¹' (r ⁻¹' W) ∈ 𝓝 (0 : G₀) := by
      have heq : (Subtype.val : G₀ → G) ⁻¹' (r ⁻¹' W) = W := by ext x; simp [hr_id x]
      rwa [heq]
    have himg_nhds :
        (Subtype.val : G₀ → G) '' ((Subtype.val : G₀ → G) ⁻¹' (r ⁻¹' W)) ∈ 𝓝 (0 : G) :=
      G₀.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hpre
    have hgoal : r ⁻¹' W ∈ 𝓝 (0 : G) := Filter.mem_of_superset himg_nhds
      (Set.image_preimage_subset (Subtype.val : G₀ → G) (r ⁻¹' W))
    exact hgoal
  let H : AddSubgroup G := r.ker
  have hH_disc : DiscreteTopology H := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have heq : ({(0 : H)} : Set H) = (Subtype.val : H → G) ⁻¹' (G₀ : Set G) := by
      ext ⟨y, hy⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, SetLike.mem_coe]
      refine ⟨fun h ↦ ?_, fun hyG₀ ↦ ?_⟩
      · obtain rfl : y = 0 := Subtype.ext_iff.mp h; exact G₀.zero_mem
      · exact Subtype.ext (congrArg (Subtype.val : G₀ → G) ((hr_id ⟨y, hyG₀⟩).symm.trans hy))
    rw [heq]
    exact G₀.isOpen.preimage continuous_subtype_val
  have hH_closed : IsClosed ((Subtype.val : G → V) '' (H : Set G)) := by
    let H_V : AddSubgroup V := H.map G.subtype
    change IsClosed (H_V : Set V)
    have hHV_sub : ∀ {v : V}, v ∈ H_V → v ∈ G := by rintro _ ⟨y, _, rfl⟩; exact y.2
    have hHV_mem : ∀ {v : V} (hv : v ∈ H_V), (⟨v, hHV_sub hv⟩ : G) ∈ H := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    let eHV : H ≃ₜ H_V :=
      { toFun := fun y ↦ ⟨y.1.1, y.1, y.2, rfl⟩
        invFun := fun z ↦ ⟨⟨z.1, hHV_sub z.2⟩, hHV_mem z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let _ : DiscreteTopology H_V := eHV.symm.isEmbedding.discreteTopology
    exact H_V.isClosed_of_discreteTopology
  have hr_mem_E : ∀ g : G, ((r g : G₀) : V) ∈ E := fun g ↦ by
    rw [← SetLike.mem_coe, hE_eq]; exact ⟨(r g : G), (r g).2, rfl⟩
  let e : (E × H) ≃ₜ+ G :=
    { toFun := fun p ↦ ⟨p.1.1, hEG p.1.2⟩ + p.2.1
      invFun := fun g ↦ (⟨((r g : G₀) : V), hr_mem_E g⟩, ⟨g - (r g : G), by
        change r (g - (r g : G)) = 0
        rw [map_sub, hr_id (r g), sub_self]⟩)
      left_inv := fun ⟨⟨v, hvE⟩, ⟨y, hyH⟩⟩ ↦ by
        have hvG₀ : (⟨v, hEG hvE⟩ : G) ∈ G₀ := hE_G₀ hvE
        have hrv : r (⟨v, hEG hvE⟩ + y) = ⟨⟨v, hEG hvE⟩, hvG₀⟩ := by
          rw [map_add, hr_id ⟨⟨v, hEG hvE⟩, hvG₀⟩, show r y = 0 from hyH, add_zero]
        refine Prod.ext (Subtype.ext (congrArg (fun z : G₀ ↦ (z : V)) hrv)) (Subtype.ext ?_)
        change (⟨v, hEG hvE⟩ + y) - (r (⟨v, hEG hvE⟩ + y) : G) = y
        rw [hrv]; simp
      right_inv := fun g ↦ by
        change ⟨((r g : G₀) : V), _⟩ + (g - (r g : G)) = g
        ext1; simp
      map_add' := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ↦ by
        ext1; simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Submodule.coe_add]; abel
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_fst).subtype_mk _).add
          (continuous_subtype_val.comp continuous_snd)
      continuous_invFun :=
        ((continuous_subtype_val.comp (continuous_subtype_val.comp hr_cont)).subtype_mk
          hr_mem_E).prodMk
          ((continuous_id.sub (continuous_subtype_val.comp hr_cont)).subtype_mk fun g ↦ by
            change r (g - (r g : G)) = 0
            rw [map_sub, hr_id (r g), sub_self]) }
  exact ⟨E, hEG, H, hE_fd, hH_disc, hH_closed, ⟨e, fun _ _ ↦ rfl⟩⟩

end TFAEHelpers

/-- **Classification of locally compact subgroups of Hausdorff real topological vector spaces**:
for an additive subgroup `G` of a Hausdorff real topological vector space `V`, the following six
conditions are equivalent:
1. `G` is locally compact in the subspace topology.
2. `G` is locally compact and metrizable.
3. `Multiplicative G` is a Hausdorff finite-dimensional smooth real Lie group.
4. `G` is closed in `V` and locally finite-dimensional.
5. There exists a finite-dimensional linear subspace `E ≤ V` contained in `G` whose preimage in
   `G` is open.
6. `G` decomposes internally as a topological direct sum `E × H ≃ₜ+ G` where `E ≤ V` is a
   finite-dimensional linear subspace contained in `G` and `H ≤ G` is a discrete subgroup closed
   in `V`. -/
theorem locallyCompact_subgroup_tvs_tfae {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (G : AddSubgroup V) :
    List.TFAE
      [LocallyCompactSpace G,
       LocallyCompactSpace G ∧ TopologicalSpace.MetrizableSpace G,
       TopologicalGroup.IsFiniteDimRealLieGroup (Multiplicative G),
       IsClosed (G : Set V) ∧ IsLocallyFiniteDim G,
       ∃ E : Submodule ℝ V, FiniteDimensional ℝ E ∧ (E : Set V) ⊆ G ∧
         IsOpen ((Subtype.val : G → V) ⁻¹' (E : Set V)),
       ∃ (E : Submodule ℝ V) (hEG : (E : Set V) ⊆ G) (H : AddSubgroup G),
         FiniteDimensional ℝ E ∧ DiscreteTopology H ∧
           IsClosed ((Subtype.val : G → V) '' (H : Set G)) ∧
           ∃ e : (E × H) ≃ₜ+ G, ∀ x y, e (x, y) = ⟨x.1, hEG x.2⟩ + y] := by
  tfae_have 1 → 3 := fun hLC ↦ by
    let _ : LocallyCompactSpace (Multiplicative G) := hLC
    let _ : T2Space (Multiplicative G) := inferInstanceAs (T2Space G)
    exact TopologicalGroup.isFiniteDimRealLieGroup_of_hasNoSmallSubgroups
      (hasNoSmallSubgroups_multiplicative_of_locallyCompactSpace G)
  tfae_have 3 → 2 := fun hLie ↦ by
    let _ : T2Space (Multiplicative G) := inferInstanceAs (T2Space G)
    have hLC : LocallyCompactSpace G := hLie.locallyCompactSpace
    have hFC : FirstCountableTopology (Multiplicative G) :=
      firstCountableTopology_of_isFiniteDimRealLieGroup hLie
    exact ⟨hLC,
      (TopologicalGroup.firstCountableTopology_iff_metrizableSpace (G := Multiplicative G)).mp hFC⟩
  tfae_have 2 → 1 := fun h ↦ h.1
  tfae_have 3 → 6 := fun hLie ↦ exists_splitting_of_isFiniteDimRealLieGroup G hLie
  tfae_have 6 → 1 := by
    rintro ⟨E, _, H, hE_fd, hH_disc, _, ⟨e, _⟩⟩
    let _ : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
    let _ : LocallyCompactSpace H := inferInstance
    exact e.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  tfae_have 6 → 5 := by
    rintro ⟨E, hEG, H, hE_fd, hH_disc, _, ⟨e, he⟩⟩
    refine ⟨E, hE_fd, hEG, ?_⟩
    have heq : (Subtype.val : G → V) ⁻¹' (E : Set V) = e '' (Set.univ ×ˢ {(0 : H)}) := by
      ext g
      constructor
      · intro hgE
        refine ⟨(⟨g.1, hgE⟩, 0), ⟨trivial, rfl⟩, ?_⟩
        rw [he]
        ext1
        simp
      · rintro ⟨⟨x, y⟩, ⟨_, hy0⟩, rfl⟩
        obtain rfl : y = 0 := hy0
        rw [he]
        change (⟨x.1, hEG x.2⟩ + (0 : G)).1 ∈ E
        rw [add_zero]
        exact x.2
    rw [heq]
    exact e.toHomeomorph.isOpenMap _ (isOpen_univ.prod (isOpen_discrete _))
  tfae_have 5 → 4 := by
    rintro ⟨E, hE_fd, hEG, hU_open⟩
    refine ⟨?_, ⟨E, hE_fd, hU_open⟩⟩
    let U : OpenAddSubgroup G := ⟨E.toAddSubgroup.comap G.subtype, hU_open⟩
    let eUE : U ≃ₜ E :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hEG x.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let _ : LocallyCompactSpace E := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E
    let _ : LocallyCompactSpace U := eUE.isClosedEmbedding.locallyCompactSpace
    let _ : LocallyCompactSpace G := locallyCompactSpace_of_openAddSubgroup U
    exact isClosed_of_locallyCompactSpace G
  tfae_have 4 → 1 := by
    rintro ⟨hG_closed, ⟨E₀, hE₀_fd, hU_open⟩⟩
    let U : OpenAddSubgroup G := ⟨E₀.toAddSubgroup.comap G.subtype, hU_open⟩
    have hU_img_closed : IsClosed ((Subtype.val : G → V) '' (U : Set G)) :=
      hG_closed.isClosedEmbedding_subtypeVal.isClosedMap _ U.isClosed
    let G_E : AddSubgroup E₀ := G.comap E₀.subtype.toAddMonoidHom
    have hGE_eq : (G_E : Set E₀) =
        (E₀.subtype : E₀ → V) ⁻¹' ((Subtype.val : G → V) '' (U : Set G)) := by
      ext x
      constructor
      · intro hxG; exact ⟨⟨x.1, hxG⟩, x.2, rfl⟩
      · rintro ⟨⟨y, hyG⟩, _, hyx⟩; change (x : V) ∈ G; rw [← show y = x.1 from hyx]; exact hyG
    have hGE_closed : IsClosed (G_E : Set E₀) :=
      hGE_eq ▸ hU_img_closed.preimage continuous_subtype_val
    let _ : LocallyCompactSpace E₀ := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ E₀
    let _ : LocallyCompactSpace G_E := hGE_closed.locallyCompactSpace
    let eUGE : U ≃ₜ G_E :=
      { toFun := fun u ↦ ⟨⟨u.1.1, u.2⟩, u.1.2⟩
        invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
        continuous_invFun :=
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
    let _ : LocallyCompactSpace U := eUGE.isClosedEmbedding.locallyCompactSpace
    exact locallyCompactSpace_of_openAddSubgroup U
  tfae_finish

/-- **Three-way characterization of locally finite-dimensional subgroups**: for an additive
subgroup `G` of a Hausdorff real topological vector space `V`, the following are equivalent:
1. `G` is locally finite-dimensional (`IsLocallyFiniteDim G`).
2. The topological closure `G.topologicalClosure` in `V` is locally compact.
3. `G` is locally precompact (`TopologicalAddGroup.IsLocallyPrecompact G`). -/
theorem isLocallyFiniteDim_tfae {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    (G : AddSubgroup V) :
    List.TFAE
      [IsLocallyFiniteDim G,
       LocallyCompactSpace G.topologicalClosure,
       IsLocallyPrecompact G] := by
  tfae_have 1 → 2 := fun hG ↦ by
    have hiff := (locallyCompact_subgroup_tvs_tfae G.topologicalClosure).out 4 1
    exact hiff.mp ⟨G.isClosed_topologicalClosure, hG.topologicalClosure⟩
  tfae_have 2 → 3 := fun hLC ↦ by
    have hLP : IsLocallyPrecompact G.topologicalClosure :=
      IsLocallyPrecompact.of_locallyCompactSpace
    let ι : G →+ G.topologicalClosure := AddSubgroup.inclusion G.le_topologicalClosure
    have hι_cont : Continuous ι := continuous_inclusion G.le_topologicalClosure
    exact hLP.of_isInducing ι
      (IsInducing.of_comp hι_cont continuous_subtype_val IsInducing.subtypeVal)
  tfae_have 3 → 1 := fun hLP ↦ by
    let _ : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace V
    let _ : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
    let _ : UniformContinuousConstSMul ℝ V := ⟨fun c ↦ by
      let f : V →+ V :=
        { toFun := fun x ↦ c • x
          map_zero' := smul_zero c
          map_add' := smul_add c }
      change UniformContinuous f
      exact uniformContinuous_addMonoidHom_of_continuous (continuous_const_smul c)⟩
    let Vhat := UniformSpace.Completion V
    let ι : V →L[ℝ] Vhat :=
      UniformSpace.Completion.toCompl.toRealLinearMap UniformSpace.Completion.continuous_toCompl
    have hι_emb : IsEmbedding ι := (UniformSpace.Completion.isUniformEmbedding_coe V).isEmbedding
    let G_hat : AddSubgroup Vhat := G.map ι.toAddMonoidHom
    have hGhat_mem : ∀ y : G_hat, ∃ x ∈ G, ι x = y.1 := fun y ↦ y.2
    let eGG : G ≃ₜ+ G_hat :=
      { toFun := fun g ↦ ⟨ι g.1, g.1, g.2, rfl⟩
        invFun := fun y ↦ ⟨(hGhat_mem y).choose, (hGhat_mem y).choose_spec.1⟩
        left_inv := fun g ↦
          Subtype.ext (hι_emb.injective (hGhat_mem ⟨ι g.1, g.1, g.2, rfl⟩).choose_spec.2)
        right_inv := fun y ↦ Subtype.ext (hGhat_mem y).choose_spec.2
        map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add ι g₁.1 g₂.1)
        continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := by
          rw [continuous_induced_rng, hι_emb.continuous_iff]
          have heq : (fun y : G_hat ↦ ι (hGhat_mem y).choose) = (Subtype.val : G_hat → Vhat) :=
            funext fun y ↦ (hGhat_mem y).choose_spec.2
          change Continuous (fun y : G_hat ↦ ι (hGhat_mem y).choose)
          rw [heq]
          exact continuous_subtype_val }
    have hLP_hat : IsLocallyPrecompact G_hat := (eGG.isLocallyPrecompact_iff).mp hLP
    obtain ⟨U, hU_nhds, hU_pre⟩ := hLP_hat.1
    rw [nhds_induced] at hU_nhds
    obtain ⟨V₀, hV₀_nhds, hV₀U⟩ := Filter.mem_comap.mp hU_nhds
    obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hV₀_nhds
    let A : Set Vhat := (G_hat : Set Vhat) ∩ W
    have hA_eq : A = (Subtype.val : G_hat → Vhat) '' ((Subtype.val : G_hat → Vhat) ⁻¹' W) := by
      ext y
      exact ⟨fun ⟨hyG, hyW⟩ ↦ ⟨⟨y, hyG⟩, hyW, rfl⟩, fun ⟨g, hgW, hgy⟩ ↦ hgy ▸ ⟨g.2, hgW⟩⟩
    have hA_pre : IsPrecompactSet Vhat A :=
      hA_eq ▸ (hU_pre.subset fun _ hxW ↦ hV₀U (hW_sub hxW)).image G_hat.subtype
        continuous_subtype_val
    have hA_tb : TotallyBounded A := by
      have hunif : IsTopologicalAddGroup.rightUniformSpace Vhat =
          (inferInstance : UniformSpace Vhat) :=
        UniformSpace.ext (IsRightUniformAddGroup.uniformity_eq (G := Vhat)).symm
      have htb := (isPrecompactSet_iff_totallyBounded_right Vhat A).mp hA_pre
      rwa [hunif] at htb
    have hcl_comp : IsCompact (closure A) :=
      hA_tb.closure.isCompact_of_isClosed isClosed_closure
    let K : AddSubgroup Vhat := G_hat.topologicalClosure
    have hKW_sub : (K : Set Vhat) ∩ W ⊆ closure A := by
      rintro y ⟨hyK, hyW⟩
      rw [AddSubgroup.topologicalClosure_coe] at hyK
      rw [mem_closure_iff_nhds] at hyK ⊢
      intro O hO
      rcases hyK (O ∩ W) (inter_mem hO (hW_open.mem_nhds hyW)) with ⟨z, ⟨hzO, hzW⟩, hzG⟩
      exact ⟨z, hzO, hzG, hzW⟩
    have hK_nhds_comp : IsCompact ((Subtype.val : K → Vhat) ⁻¹' closure A) :=
      G_hat.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.isCompact_preimage hcl_comp
    have hK_nhds : (Subtype.val : K → Vhat) ⁻¹' closure A ∈ 𝓝 (0 : K) :=
      Filter.mem_of_superset ((hW_open.preimage continuous_subtype_val).mem_nhds h0W)
        fun k hkW ↦ hKW_sub ⟨k.2, hkW⟩
    have hWLC_K : WeaklyLocallyCompactSpace K := ⟨fun k ↦ by
      refine ⟨k +ᵥ ((Subtype.val : K → Vhat) ⁻¹' closure A),
        hK_nhds_comp.image (continuous_const_add k), ?_⟩
      have hpre : (Homeomorph.addLeft k).symm ⁻¹' ((Subtype.val : K → Vhat) ⁻¹' closure A) =
          k +ᵥ ((Subtype.val : K → Vhat) ⁻¹' closure A) := by
        ext y
        refine ⟨fun hy ↦ ⟨-k + y, hy, add_neg_cancel_left k y⟩, fun ⟨m, hm, hy⟩ ↦ ?_⟩
        rw [← hy]; change -k + (k + m) ∈ (Subtype.val : K → Vhat) ⁻¹' closure A; simpa using hm
      rw [← hpre]
      have hmem :
          (Subtype.val : K → Vhat) ⁻¹' closure A ∈ 𝓝 ((Homeomorph.addLeft k).symm k) := by
        change (Subtype.val : K → Vhat) ⁻¹' closure A ∈ 𝓝 (-k + k); simpa using hK_nhds
      exact (Homeomorph.addLeft k).symm.continuous.continuousAt.preimage_mem_nhds hmem⟩
    let _ : LocallyCompactSpace K := inferInstance
    have hiff := (locallyCompact_subgroup_tvs_tfae K).out 1 5
    obtain ⟨E_hat, hEhat_fd, _, hEhat_open⟩ := hiff.mp inferInstance
    let E : Submodule ℝ V := E_hat.comap ι.toLinearMap
    let φ : E →ₗ[ℝ] E_hat :=
      Submodule.inclusion (Submodule.map_comap_le ι.toLinearMap E_hat) ∘ₗ
        (E.equivMapOfInjective ι.toLinearMap hι_emb.injective).toLinearMap
    have hE_fd : FiniteDimensional ℝ E :=
      FiniteDimensional.of_injective φ fun x y hxy ↦
        Subtype.ext (hι_emb.injective (Subtype.ext_iff.mp hxy))
    refine ⟨E, hE_fd, ?_⟩
    let j : G → K := fun g ↦ ⟨ι g.1, subset_closure ⟨g.1, g.2, rfl⟩⟩
    have hpre_eq : (Subtype.val : G → V) ⁻¹' (E : Set V) =
        j ⁻¹' ((Subtype.val : K → Vhat) ⁻¹' (E_hat : Set Vhat)) := by ext g; rfl
    rw [hpre_eq]
    exact hEhat_open.preimage ((ι.continuous.comp continuous_subtype_val).subtype_mk _)
  tfae_finish

end TopologicalAddGroup

section SubmoduleCharacterization

/-- A real linear subspace `W` of a real topological vector space `V` is locally
finite-dimensional as an additive subgroup if and only if `W` is finite-dimensional over `ℝ`. -/
theorem Submodule.isLocallyFiniteDim_iff_finiteDimensional {V : Type*} [AddCommGroup V]
    [Module ℝ V] [TopologicalSpace V] [ContinuousSMul ℝ V] (W : Submodule ℝ V) :
    TopologicalAddGroup.IsLocallyFiniteDim W.toAddSubgroup ↔ FiniteDimensional ℝ W := by
  constructor
  · rintro ⟨E, hE_fd, hU_open⟩
    have hle : W ≤ E := by
      intro w hwW
      have h0U : (0 : W.toAddSubgroup) ∈ (Subtype.val : W.toAddSubgroup → V) ⁻¹' (E : Set V) :=
        E.zero_mem
      have hsm : Continuous (fun t : ℝ ↦ (⟨t • w, W.smul_mem t hwW⟩ : W.toAddSubgroup)) :=
        (continuous_id.smul continuous_const).subtype_mk _
      have h0_eq : (⟨(0 : ℝ) • w, W.smul_mem 0 hwW⟩ : W.toAddSubgroup) = 0 :=
        Subtype.ext (zero_smul ℝ w)
      have hpre : (fun t : ℝ ↦ (⟨t • w, W.smul_mem t hwW⟩ : W.toAddSubgroup)) ⁻¹'
          ((Subtype.val : W.toAddSubgroup → V) ⁻¹' (E : Set V)) ∈ 𝓝 (0 : ℝ) := by
        refine hsm.continuousAt.preimage_mem_nhds ?_
        rw [h0_eq]
        exact hU_open.mem_nhds h0U
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hpre
      have hhalf : (δ / 2 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hmemE : (δ / 2 : ℝ) • w ∈ E := hδ_sub hhalf
      have hne : (δ / 2 : ℝ) ≠ 0 := (half_pos hδ_pos).ne'
      have hw_eq : (δ / 2 : ℝ)⁻¹ • ((δ / 2 : ℝ) • w) = w := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [← hw_eq]
      exact E.smul_mem (δ / 2)⁻¹ hmemE
    exact Submodule.finiteDimensional_of_le hle
  · intro hW_fd
    refine ⟨W, hW_fd, ?_⟩
    have huniv : (Subtype.val : W.toAddSubgroup → V) ⁻¹' (W : Set V) = Set.univ := by ext x; simp
    rw [huniv]
    exact isOpen_univ

end SubmoduleCharacterization

/-! ### Section 5: Concrete Witnesses and Separating Examples -/

namespace TopologicalAddGroup

/-- Positive witness: the closed unit ball `[-1, 1]` in `ℝ` is precompact. -/
theorem isPrecompactSet_closedBall_real :
    IsPrecompactSet ℝ (Metric.closedBall (0 : ℝ) 1) :=
  isCompact_isPrecompactSet (isCompact_closedBall (0 : ℝ) 1)

/-- Positive witness: `(ℝ, +)` is locally precompact. -/
theorem isLocallyPrecompact_real : IsLocallyPrecompact ℝ :=
  inferInstance

/-- Positive witness: `(⊤ : AddSubgroup ℝ)` is locally finite-dimensional. -/
theorem isLocallyFiniteDim_top_real : IsLocallyFiniteDim (⊤ : AddSubgroup ℝ) :=
  ⟨⊤, inferInstance, by simp⟩

/-- Positive witness: the discrete subgroup `ℤ ≤ ℝ` is locally finite-dimensional. -/
theorem isLocallyFiniteDim_int_range : IsLocallyFiniteDim (Int.castAddHom ℝ).range :=
  ⟨⊤, inferInstance, by simp⟩

/-- Positive witness: the discrete subgroup `ℤ ≤ ℝ` is locally compact. -/
theorem locallyCompactSpace_int_range : LocallyCompactSpace (Int.castAddHom ℝ).range := by
  have hdisc : DiscreteTopology (Int.castAddHom ℝ).range := by
    rw [discreteTopology_iff_isOpen_singleton_zero]
    have heq : ({(0 : (Int.castAddHom ℝ).range)} : Set (Int.castAddHom ℝ).range) =
        (Subtype.val : (Int.castAddHom ℝ).range → ℝ) ⁻¹' Metric.ball 0 1 := by
      ext ⟨x, n, rfl⟩
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, Subtype.ext_iff, ZeroMemClass.coe_zero, Int.coe_castAddHom]
      constructor
      · intro h; rw [h]; norm_num
      · intro hn
        have hn_int : |n| < 1 := by exact_mod_cast hn
        rw [Int.abs_lt_one_iff.mp hn_int, Int.cast_zero]
    rw [heq]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  let _ := hdisc
  exact inferInstance

/-- Separating witness: the dense subgroup `ℚ ≤ ℝ` is locally finite-dimensional. -/
theorem isLocallyFiniteDim_rat_range :
    IsLocallyFiniteDim (Rat.castHom ℝ).toAddMonoidHom.range :=
  ⟨⊤, inferInstance, by simp⟩

/-- Separating witness: the dense subgroup `ℚ ≤ ℝ` is locally precompact despite not being
locally compact or closed in `ℝ`. -/
theorem isLocallyPrecompact_rat_range :
    IsLocallyPrecompact (Rat.castHom ℝ).toAddMonoidHom.range :=
  ((isLocallyFiniteDim_tfae (Rat.castHom ℝ).toAddMonoidHom.range).out 1 3).mp
    isLocallyFiniteDim_rat_range

/-- Negative witness: `ℚ ≤ ℝ` is not closed in `ℝ`. -/
theorem not_isClosed_rat_range :
    ¬ IsClosed ((Rat.castHom ℝ).toAddMonoidHom.range : Set ℝ) := by
  intro hcl
  have hrng : ((Rat.castHom ℝ).toAddMonoidHom.range : Set ℝ) = Set.range ((↑) : ℚ → ℝ) := by
    ext x; simp
  rw [hrng] at hcl
  have huniv : Set.range ((↑) : ℚ → ℝ) = Set.univ := by
    rw [← Rat.isDenseEmbedding_coe_real.dense.closure_eq, hcl.closure_eq]
  rcases huniv.symm ▸ Set.mem_univ (Real.sqrt 2) with ⟨q, hq⟩
  exact irrational_sqrt_two ⟨q, hq⟩

/-- Negative witness: `ℚ ≤ ℝ` is not locally compact in the subspace topology. -/
theorem not_locallyCompactSpace_rat_range :
    ¬ LocallyCompactSpace (Rat.castHom ℝ).toAddMonoidHom.range :=
  fun _ ↦ not_isClosed_rat_range
    (isClosed_of_locallyCompactSpace (Rat.castHom ℝ).toAddMonoidHom.range)

/-- Negative witness: `ℕ → ℝ` is not locally precompact. -/
theorem not_isLocallyPrecompact_nat_arrow_real : ¬ IsLocallyPrecompact (ℕ → ℝ) := by
  intro hLP
  have htop_LP : IsLocallyPrecompact (⊤ : AddSubgroup (ℕ → ℝ)) := hLP.subgroup ⊤
  have htop_LFD : IsLocallyFiniteDim (⊤ : AddSubgroup (ℕ → ℝ)) :=
    ((isLocallyFiniteDim_tfae (⊤ : AddSubgroup (ℕ → ℝ))).out 3 1).mp htop_LP
  have hfd : FiniteDimensional ℝ (⊤ : Submodule ℝ (ℕ → ℝ)) :=
    (Submodule.isLocallyFiniteDim_iff_finiteDimensional (⊤ : Submodule ℝ (ℕ → ℝ))).mp htop_LFD
  let _ : FiniteDimensional ℝ (ℕ → ℝ) :=
    (Submodule.topEquiv : (⊤ : Submodule ℝ (ℕ → ℝ)) ≃ₗ[ℝ] (ℕ → ℝ)).finiteDimensional
  let _ : LocallyCompactSpace (ℕ → ℝ) :=
    LocallyCompactSpace.of_finiteDimensional_of_complete ℝ (ℕ → ℝ)
  exact not_locallyCompactSpace_nat_arrow_real inferInstance

/-- Negative witness: `(⊤ : AddSubgroup (ℕ → ℝ))` is not locally finite-dimensional. -/
theorem not_isLocallyFiniteDim_top_nat_arrow_real :
    ¬ IsLocallyFiniteDim (⊤ : AddSubgroup (ℕ → ℝ)) := fun h ↦ by
  have htop_LP : IsLocallyPrecompact (⊤ : AddSubgroup (ℕ → ℝ)) :=
    ((isLocallyFiniteDim_tfae (⊤ : AddSubgroup (ℕ → ℝ))).out 1 3).mp h
  let f : (ℕ → ℝ) →+ (⊤ : AddSubgroup (ℕ → ℝ)) :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hind : IsInducing f :=
    ⟨((induced_compose (g := Subtype.val) (f := f)).trans induced_id).symm⟩
  exact not_isLocallyPrecompact_nat_arrow_real (htop_LP.of_isInducing f hind)

/-- Negative witness: `Set.univ : Set ℝ` is not a precompact subset of `ℝ`. -/
theorem not_isPrecompactSet_univ_real : ¬ IsPrecompactSet ℝ (Set.univ : Set ℝ) := by
  rw [isPrecompactSet_univ_iff]
  exact not_isPrecompact_real

end TopologicalAddGroup

end

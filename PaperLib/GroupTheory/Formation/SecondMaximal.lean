module

public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import PaperLib.GroupTheory.Finite.OreTheorem
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Atoms.Finite
import TauCeti.Algebra.Group.Subgroup.Cover
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Second Maximal Subgroups, Normal-Core Solvability Criteria, and Prime-Power Index Reductions

This module develops the general theory of second maximal and strictly second maximal subgroups,
powerset lattices of subgroup families, Dedekind modularity and the product identity $X = HN$,
normal-core solvability criteria (Wang; Miao–Zhou–Gao–Liu), the minimal-counterexample Frattini
reduction, and prime-power-index reductions in minimal normal subgroups leading to the Guralnick
dichotomy.

## Main declarations

- **Covering and coatoms**: `Subgroup.isCoatom_subgroupOf_iff_covBy`,
  `Subgroup.covBy_iff_le_and_isCoatom_subgroupOf`, `Subgroup.covBy_map_subtype_iff`,
  `Subgroup.isCoatom_comap_iff_of_surjective`, `Subgroup.isCoatom_map_equiv`,
  `Subgroup.covBy_comap_iff_of_surjective`, `Subgroup.covBy_map_equiv`,
  `Subgroup.covBy_comap_equiv`.
- **Second maximal and strictly second maximal subgroups**: `Subgroup.maximalSubgroups`,
  `Subgroup.IsSecondMaximal`, `Subgroup.secondMaximalSubgroups`, `Subgroup.maximalSubgroupSets`,
  `Subgroup.secondMaximalSubgroupSets`, `Subgroup.maximalOvergroups`,
  `Subgroup.maximalCoveringOvergroups`, `Subgroup.IsStrictlySecondMaximal`,
  `Subgroup.strictlySecondMaximalSubgroups`,
  `Subgroup.IsSecondMaximal.exists_le_isStrictlySecondMaximal`,
  `Lattice.exists_isLUB_and_isGLB_pair`, `exists_lattice_iff_forall_exists_isLUB_and_isGLB`,
  `Subgroup.instLatticeMaximalSubgroupSets`, `Subgroup.instLatticeSecondMaximalSubgroupSets`.
- **Normal modularity, normal core, and Frattini helpers**:
  `Subgroup.covBy_sup_eq_of_le_of_not_le`, `Subgroup.sup_inf_assoc_of_normal_of_le`,
  `Subgroup.sup_inf_assoc_of_le_of_normal`, `Subgroup.IsSecondMaximal.isCoatom_sup_of_normal`,
  `Subgroup.IsSecondMaximal.eq_sup_of_mem_maximalOvergroups`,
  `Subgroup.IsSecondMaximal.coe_eq_mul_of_mem_maximalOvergroups`,
  `Subgroup.isCoatom_sup_of_covBy_of_inf_le`, `Subgroup.not_le_of_covBy_of_inf_le_of_lt_lt_top`,
  `Subgroup.normalCore_comap_of_surjective`,
  `Subgroup.normalCore_comap_lt_normalCore_comap_iff_of_surjective`,
  `Subgroup.normalCore_map_mk'_normalCore_eq_bot`,
  `Subgroup.subgroupOf_le_frattini_of_forall_covBy`,
  `Subgroup.isSolvable_subgroupOf_of_forall_covBy`,
  `Group.isSolvable_of_isSolvable_quotient_inf_eq_bot`,
  `Subgroup.isPrimePow_index_of_isCoatom_of_isSolvable`,
  `Subgroup.isPrimePow_index_of_isCoatom_of_le_of_isSolvable_quotient`,
  `Subgroup.exists_isMinimalNormal_le_of_normal_ne_bot`,
  `Subgroup.eq_of_isMinimalNormal_of_isSolvable_quotient`.
- **Normal-core solvability criteria**: `Subgroup.HasSecondMaximalCoreIncrease`,
  `Subgroup.HasStrictlySecondMaximalCoreIncrease`,
  `Subgroup.HasSecondMaximalCoreIncrease.of_isSolvable`,
  `Subgroup.HasStrictlySecondMaximalCoreIncrease.of_isSolvable`,
  `IsSimpleGroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease`,
  `Subgroup.exists_unique_isMinimalNormal_not_isSolvable_of_forall_isSolvable_quotient`,
  `Subgroup.subgroupOf_le_frattini_of_hasStrictlySecondMaximalCoreIncrease`,
  `Subgroup.isNilpotent_inf_of_hasStrictlySecondMaximalCoreIncrease`,
  `Subgroup.isSolvable_inf_of_hasStrictlySecondMaximalCoreIncrease`,
  `Subgroup.SecondMaximalCoreSolvableConverse`,
  `Subgroup.StrictlySecondMaximalCoreSolvableConverse`,
  `Subgroup.isSolvable_iff_hasSecondMaximalCoreIncrease_of_converse`,
  `Subgroup.isSolvable_iff_hasStrictlySecondMaximalCoreIncrease_of_converse`.
- **Prime-power index and Guralnick bridge**: `Subgroup.relIndex_sup_of_normal_right`,
  `Subgroup.relIndex_eq_index_of_sup_eq_top`, `Subgroup.relIndex_eq_index_of_isCoatom_of_not_le`,
  `Subgroup.IsSecondMaximal.relIndex_eq_relIndex_of_mem_maximalOvergroups`,
  `Subgroup.IsSecondMaximal.isPrimePow_relIndex_iff_of_mem_maximalOvergroups`,
  `Subgroup.exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow`,
  `Subgroup.exists_isCoatom_index_eq_prime_pow_of_mulEquiv_pi`,
  `Group.GuralnickTwoPrimePowerIndex`,
  `Subgroup.isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal`.
- **Concrete witnesses**: `Subgroup.bot_isStrictlySecondMaximal_dihedralGroup_two`,
  `Subgroup.hasSecondMaximalCoreIncrease_dihedralGroup_two`,
  `Subgroup.not_hasStrictlySecondMaximalCoreIncrease_alternatingGroup_fin_five`,
  `Subgroup.not_hasSecondMaximalCoreIncrease_alternatingGroup_fin_five`.
-/

@[expose] public section

/-! ### Covering and coatoms -/

section SubgroupCovering

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- For subgroups `H ≤ M` of `G`, `H.subgroupOf M` is maximal in `M` iff `H ⋖ M` in `Subgroup G`.
-/
theorem isCoatom_subgroupOf_iff_covBy {H M : Subgroup G} (hHM : H ≤ M) :
    IsCoatom (H.subgroupOf M) ↔ H ⋖ M :=
  (covBy_iff_isCoatom_subgroupOf hHM).symm

/-- `H ⋖ M` in `Subgroup G` iff `H ≤ M` and `H.subgroupOf M` is a maximal subgroup of `M`. -/
theorem covBy_iff_le_and_isCoatom_subgroupOf {H M : Subgroup G} :
    H ⋖ M ↔ H ≤ M ∧ IsCoatom (H.subgroupOf M) :=
  ⟨fun h ↦ ⟨h.le, h.isCoatom_subgroupOf⟩,
    fun ⟨hHM, hmax⟩ ↦ (covBy_iff_isCoatom_subgroupOf hHM).mpr hmax⟩

/-- For `M : Subgroup G` and `K : Subgroup M`, `K.map M.subtype ⋖ M` iff `K` is maximal in `M`. -/
@[simp]
theorem covBy_map_subtype_iff (M : Subgroup G) (K : Subgroup M) :
    K.map M.subtype ⋖ M ↔ IsCoatom K := by
  rw [covBy_iff_le_and_isCoatom_subgroupOf, subgroupOf,
    comap_map_eq_self_of_injective M.subtype_injective, and_iff_right (map_subtype_le K)]

/-- Under a surjective homomorphism `φ : G →* Q`, `M.comap φ` is maximal in `G` iff `M` is maximal
in `Q`. -/
theorem isCoatom_comap_iff_of_surjective {φ : G →* Q} (hφ : Function.Surjective φ)
    {M : Subgroup Q} : IsCoatom (M.comap φ) ↔ IsCoatom M := by
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨?_, fun K hMK ↦ ?_⟩, isCoatom_comap_of_surjective hφ⟩
  · rintro rfl
    exact hne (comap_top φ)
  · apply comap_injective hφ
    rw [comap_top]
    exact hmax (K.comap φ) ((comap_lt_comap_of_surjective hφ).mpr hMK)

/-- Group isomorphisms preserve and reflect maximal subgroups under `map`. -/
@[simp]
theorem isCoatom_map_equiv (e : G ≃* Q) {M : Subgroup G} :
    IsCoatom (M.map (e : G →* Q)) ↔ IsCoatom M := by
  rw [← isCoatom_comap_iff_of_surjective (φ := (e : G →* Q)) e.surjective,
    comap_map_eq_self_of_injective e.injective]

/-- Under a surjective homomorphism `φ : G →* Q`, `H.comap φ ⋖ M.comap φ` iff `H ⋖ M`. -/
theorem covBy_comap_iff_of_surjective {φ : G →* Q} (hφ : Function.Surjective φ)
    {H M : Subgroup Q} : H.comap φ ⋖ M.comap φ ↔ H ⋖ M := by
  rw [CovBy, CovBy, comap_lt_comap_of_surjective hφ]
  refine and_congr_right fun _ ↦ ⟨fun h K hHK hKM ↦ ?_, fun h K hHK hKM ↦ ?_⟩
  · exact h ((comap_lt_comap_of_surjective hφ).mpr hHK)
      ((comap_lt_comap_of_surjective hφ).mpr hKM)
  · have hker : φ.ker ≤ K := (H.ker_le_comap φ).trans hHK.le
    have hHK' : H < K.map φ := by
      rwa [← comap_lt_comap_of_surjective hφ, comap_map_eq_self hker]
    have hKM' : K.map φ < M := by
      rwa [← comap_lt_comap_of_surjective hφ, comap_map_eq_self hker]
    exact h hHK' hKM'

/-- Group isomorphisms preserve and reflect covering relations under `map`. -/
@[simp]
theorem covBy_map_equiv (e : G ≃* Q) {H M : Subgroup G} :
    H.map (e : G →* Q) ⋖ M.map (e : G →* Q) ↔ H ⋖ M := by
  rw [← covBy_comap_iff_of_surjective (φ := (e : G →* Q)) e.surjective,
    comap_map_eq_self_of_injective e.injective, comap_map_eq_self_of_injective e.injective]

/-- Group isomorphisms preserve and reflect covering relations under `comap`. -/
@[simp]
theorem covBy_comap_equiv (e : G ≃* Q) {H M : Subgroup Q} :
    H.comap (e : G →* Q) ⋖ M.comap (e : G →* Q) ↔ H ⋖ M :=
  covBy_comap_iff_of_surjective (φ := (e : G →* Q)) e.surjective

end Subgroup

end SubgroupCovering

/-! ### Second maximal and strictly second maximal subgroups -/

section SecondMaximalSubgroups

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

variable (G) in
/-- The set of all maximal subgroups of `G`. -/
def maximalSubgroups : Set (Subgroup G) :=
  {M : Subgroup G | IsCoatom M}

variable (G) in
/-- Definitional unfolding of `Subgroup.maximalSubgroups`. -/
theorem maximalSubgroups_def :
    maximalSubgroups G = {M : Subgroup G | IsCoatom M} :=
  rfl

@[simp, grind =]
theorem mem_maximalSubgroups_iff {M : Subgroup G} :
    M ∈ maximalSubgroups G ↔ IsCoatom M :=
  Iff.rfl

/-- A subgroup `H` of `G` is *second maximal* if there exists a maximal subgroup `M` of `G`
covering `H` (`H ⋖ M`). -/
def IsSecondMaximal (H : Subgroup G) : Prop :=
  ∃ M : Subgroup G, IsCoatom M ∧ H ⋖ M

/-- Definitional unfolding of `Subgroup.IsSecondMaximal`. -/
theorem isSecondMaximal_def (H : Subgroup G) :
    H.IsSecondMaximal = ∃ M : Subgroup G, IsCoatom M ∧ H ⋖ M :=
  rfl

@[simp, grind =]
theorem isSecondMaximal_iff {H : Subgroup G} :
    H.IsSecondMaximal ↔ ∃ M : Subgroup G, IsCoatom M ∧ H ⋖ M :=
  Iff.rfl

/-- `H` is second maximal in `G` iff there exists a maximal `M ≥ H` with `H.subgroupOf M` maximal
in `M`. -/
theorem isSecondMaximal_iff_subgroupOf {H : Subgroup G} :
    H.IsSecondMaximal ↔ ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M ∧ IsCoatom (H.subgroupOf M) := by
  simp_rw [isSecondMaximal_iff, covBy_iff_le_and_isCoatom_subgroupOf]

/-- Every second maximal subgroup is strictly smaller than `⊤`. -/
theorem IsSecondMaximal.lt_top {H : Subgroup G} (hH : H.IsSecondMaximal) : H < ⊤ :=
  let ⟨_, _, hHM⟩ := hH; hHM.lt.trans_le le_top

/-- Every second maximal subgroup is proper (`H ≠ ⊤`). -/
theorem IsSecondMaximal.ne_top {H : Subgroup G} (hH : H.IsSecondMaximal) : H ≠ ⊤ :=
  hH.lt_top.ne

/-- No second maximal subgroup of `G` is itself maximal in `G`. -/
theorem IsSecondMaximal.not_isCoatom {H : Subgroup G} (hH : H.IsSecondMaximal) : ¬ IsCoatom H := by
  rcases hH with ⟨M, hM, hHM⟩
  exact fun hHmax ↦ hM.1 (hHmax.2 M hHM.lt)

/-- The improper subgroup `⊤` is never second maximal. -/
theorem not_isSecondMaximal_top : ¬ (⊤ : Subgroup G).IsSecondMaximal :=
  fun h ↦ h.ne_top rfl

/-- Group isomorphisms preserve and reflect second maximal subgroups. -/
theorem isSecondMaximal_map_equiv (e : G ≃* Q) {H : Subgroup G} :
    (H.map (e : G →* Q)).IsSecondMaximal ↔ H.IsSecondMaximal := by
  refine ⟨fun ⟨M, hM, hHM⟩ ↦ ⟨M.comap (e : G →* Q), (isCoatom_comap e).mpr hM, ?_⟩,
    fun ⟨M, hM, hHM⟩ ↦ ⟨M.map (e : G →* Q), (isCoatom_map_equiv e).mpr hM,
      (covBy_map_equiv e).mpr hHM⟩⟩
  have h := (covBy_comap_equiv e).mpr hHM
  rwa [comap_map_eq_self_of_injective e.injective] at h

/-- Under a surjective homomorphism `φ : G →* Q`, `H.comap φ` is second maximal in `G` iff `H` is
second maximal in `Q`. -/
theorem isSecondMaximal_comap_iff_of_surjective {φ : G →* Q} (hφ : Function.Surjective φ)
    {H : Subgroup Q} : (H.comap φ).IsSecondMaximal ↔ H.IsSecondMaximal := by
  refine ⟨fun ⟨M, hM, hHM⟩ ↦ ?_, fun ⟨M, hM, hHM⟩ ↦ ?_⟩
  · have hker : φ.ker ≤ M := (H.ker_le_comap φ).trans hHM.le
    refine ⟨M.map φ, ?_, ?_⟩
    · rwa [← isCoatom_comap_iff_of_surjective hφ, comap_map_eq_self hker]
    · rwa [← covBy_comap_iff_of_surjective hφ, comap_map_eq_self hker]
  · exact ⟨M.comap φ, isCoatom_comap_of_surjective hφ hM,
      (covBy_comap_iff_of_surjective hφ).mpr hHM⟩

variable (G) in
/-- The set of all second maximal subgroups of `G`. -/
def secondMaximalSubgroups : Set (Subgroup G) :=
  {H : Subgroup G | H.IsSecondMaximal}

variable (G) in
/-- Definitional unfolding of `Subgroup.secondMaximalSubgroups`. -/
theorem secondMaximalSubgroups_def :
    secondMaximalSubgroups G = {H : Subgroup G | H.IsSecondMaximal} :=
  rfl

@[simp, grind =]
theorem mem_secondMaximalSubgroups_iff {H : Subgroup G} :
    H ∈ secondMaximalSubgroups G ↔ H.IsSecondMaximal :=
  Iff.rfl

variable (G) in
/-- The power set of `maximalSubgroups G`, consisting of all families of maximal subgroups of `G`.
-/
def maximalSubgroupSets : Set (Set (Subgroup G)) :=
  𝒫 (maximalSubgroups G)

variable (G) in
/-- Definitional unfolding of `Subgroup.maximalSubgroupSets`. -/
theorem maximalSubgroupSets_def :
    maximalSubgroupSets G = 𝒫 (maximalSubgroups G) :=
  rfl

@[simp, grind =]
theorem mem_maximalSubgroupSets_iff {S : Set (Subgroup G)} :
    S ∈ maximalSubgroupSets G ↔ S ⊆ maximalSubgroups G :=
  Iff.rfl

variable (G) in
/-- The power set of `secondMaximalSubgroups G`, consisting of all families of second maximal
subgroups of `G`. -/
def secondMaximalSubgroupSets : Set (Set (Subgroup G)) :=
  𝒫 (secondMaximalSubgroups G)

variable (G) in
/-- Definitional unfolding of `Subgroup.secondMaximalSubgroupSets`. -/
theorem secondMaximalSubgroupSets_def :
    secondMaximalSubgroupSets G = 𝒫 (secondMaximalSubgroups G) :=
  rfl

@[simp, grind =]
theorem mem_secondMaximalSubgroupSets_iff {S : Set (Subgroup G)} :
    S ∈ secondMaximalSubgroupSets G ↔ S ⊆ secondMaximalSubgroups G :=
  Iff.rfl

variable (G) in
/-- The set of all maximal subgroups `M` of `G` containing `H`. -/
def maximalOvergroups (H : Subgroup G) : Set (Subgroup G) :=
  {M : Subgroup G | IsCoatom M ∧ H ≤ M}

variable (G) in
/-- Definitional unfolding of `Subgroup.maximalOvergroups`. -/
theorem maximalOvergroups_def (H : Subgroup G) :
    maximalOvergroups G H = {M : Subgroup G | IsCoatom M ∧ H ≤ M} :=
  rfl

@[simp, grind =]
theorem mem_maximalOvergroups_iff {H M : Subgroup G} :
    M ∈ maximalOvergroups G H ↔ IsCoatom M ∧ H ≤ M :=
  Iff.rfl

/-- Every maximal overgroup of `H` is a maximal subgroup of `G`. -/
theorem maximalOvergroups_subset_maximalSubgroups (H : Subgroup G) :
    maximalOvergroups G H ⊆ maximalSubgroups G :=
  fun _ hM ↦ hM.1

variable (G) in
/-- The set of all maximal subgroups `M` of `G` covering `H` (`H ⋖ M`). -/
def maximalCoveringOvergroups (H : Subgroup G) : Set (Subgroup G) :=
  {M : Subgroup G | IsCoatom M ∧ H ⋖ M}

variable (G) in
/-- Definitional unfolding of `Subgroup.maximalCoveringOvergroups`. -/
theorem maximalCoveringOvergroups_def (H : Subgroup G) :
    maximalCoveringOvergroups G H = {M : Subgroup G | IsCoatom M ∧ H ⋖ M} :=
  rfl

@[simp, grind =]
theorem mem_maximalCoveringOvergroups_iff {H M : Subgroup G} :
    M ∈ maximalCoveringOvergroups G H ↔ IsCoatom M ∧ H ⋖ M :=
  Iff.rfl

/-- Every maximal subgroup covering `H` is a maximal overgroup of `H`. -/
theorem maximalCoveringOvergroups_subset_maximalOvergroups (H : Subgroup G) :
    maximalCoveringOvergroups G H ⊆ maximalOvergroups G H :=
  fun _ ⟨hM, hcov⟩ ↦ ⟨hM, hcov.le⟩

/-- `H` is second maximal in `G` iff `maximalCoveringOvergroups G H` is nonempty. -/
theorem isSecondMaximal_iff_maximalCoveringOvergroups_nonempty {H : Subgroup G} :
    H.IsSecondMaximal ↔ (maximalCoveringOvergroups G H).Nonempty :=
  Iff.rfl

/-- Every second maximal subgroup `H` of `G` has a nonempty set of maximal overgroups. -/
theorem IsSecondMaximal.maximalOvergroups_nonempty {H : Subgroup G} (hH : H.IsSecondMaximal) :
    (maximalOvergroups G H).Nonempty :=
  hH.imp fun _ hM ↦ maximalCoveringOvergroups_subset_maximalOvergroups H hM

/-- A subgroup `H` of `G` is *strictly second maximal* if it is second maximal and is covered by
every maximal subgroup `M` of `G` containing `H`. -/
def IsStrictlySecondMaximal (H : Subgroup G) : Prop :=
  H.IsSecondMaximal ∧ ∀ ⦃M : Subgroup G⦄, IsCoatom M → H ≤ M → H ⋖ M

/-- Definitional unfolding of `Subgroup.IsStrictlySecondMaximal`. -/
theorem isStrictlySecondMaximal_def (H : Subgroup G) :
    H.IsStrictlySecondMaximal =
      (H.IsSecondMaximal ∧ ∀ ⦃M : Subgroup G⦄, IsCoatom M → H ≤ M → H ⋖ M) :=
  rfl

@[simp, grind =]
theorem isStrictlySecondMaximal_iff {H : Subgroup G} :
    H.IsStrictlySecondMaximal ↔
      H.IsSecondMaximal ∧ ∀ ⦃M : Subgroup G⦄, IsCoatom M → H ≤ M → H ⋖ M :=
  Iff.rfl

/-- Every strictly second maximal subgroup is second maximal. -/
theorem IsStrictlySecondMaximal.isSecondMaximal {H : Subgroup G}
    (hH : H.IsStrictlySecondMaximal) : H.IsSecondMaximal :=
  hH.1

/-- If `H` is strictly second maximal and `M` is maximal containing `H`, then `H ⋖ M`. -/
theorem IsStrictlySecondMaximal.covBy_of_isCoatom {H M : Subgroup G}
    (hH : H.IsStrictlySecondMaximal) (hM : IsCoatom M) (hHM : H ≤ M) : H ⋖ M :=
  hH.2 hM hHM

/-- If `H` is strictly second maximal and `M ∈ maximalOvergroups G H`, then `H ⋖ M`. -/
theorem IsStrictlySecondMaximal.covBy_of_mem_maximalOvergroups {H M : Subgroup G}
    (hH : H.IsStrictlySecondMaximal) (hM : M ∈ maximalOvergroups G H) : H ⋖ M :=
  hH.2 hM.1 hM.2

/-- For a strictly second maximal subgroup `H`, the maximal covering overgroups coincide with all
maximal overgroups of `H`. -/
theorem IsStrictlySecondMaximal.maximalCoveringOvergroups_eq_maximalOvergroups {H : Subgroup G}
    (hH : H.IsStrictlySecondMaximal) :
    maximalCoveringOvergroups G H = maximalOvergroups G H :=
  Set.Subset.antisymm (maximalCoveringOvergroups_subset_maximalOvergroups H)
    fun _ ⟨hM, hHM⟩ ↦ ⟨hM, hH.covBy_of_isCoatom hM hHM⟩

/-- The improper subgroup `⊤` is never strictly second maximal. -/
theorem not_isStrictlySecondMaximal_top : ¬ (⊤ : Subgroup G).IsStrictlySecondMaximal :=
  fun h ↦ not_isSecondMaximal_top h.isSecondMaximal

/-- Group isomorphisms preserve and reflect strictly second maximal subgroups. -/
theorem isStrictlySecondMaximal_map_equiv (e : G ≃* Q) {H : Subgroup G} :
    (H.map (e : G →* Q)).IsStrictlySecondMaximal ↔ H.IsStrictlySecondMaximal := by
  rw [isStrictlySecondMaximal_iff, isStrictlySecondMaximal_iff, isSecondMaximal_map_equiv e]
  refine and_congr_right fun _ ↦ ⟨fun h M hM hHM ↦ ?_, fun h M hM hHM ↦ ?_⟩
  · exact (covBy_map_equiv e).mp (h ((isCoatom_map_equiv e).mpr hM) (map_mono hHM))
  · have hcov := (covBy_map_equiv e).mpr
      (h ((isCoatom_comap e).mpr hM) (map_le_iff_le_comap.mp hHM))
    rwa [map_comap_eq_self_of_surjective e.surjective] at hcov

/-- Under a surjective homomorphism `φ : G →* Q`, `H.comap φ` is strictly second maximal in `G` iff
`H` is strictly second maximal in `Q`. -/
theorem isStrictlySecondMaximal_comap_iff_of_surjective {φ : G →* Q}
    (hφ : Function.Surjective φ) {H : Subgroup Q} :
    (H.comap φ).IsStrictlySecondMaximal ↔ H.IsStrictlySecondMaximal := by
  rw [isStrictlySecondMaximal_iff, isStrictlySecondMaximal_iff,
    isSecondMaximal_comap_iff_of_surjective hφ]
  refine and_congr_right fun _ ↦ ⟨fun h M hM hHM ↦ ?_, fun h M hM hHM ↦ ?_⟩
  · rw [← covBy_comap_iff_of_surjective hφ]
    exact h (isCoatom_comap_of_surjective hφ hM) (comap_mono hHM)
  · have hker : φ.ker ≤ M := (H.ker_le_comap φ).trans hHM
    have hM' : IsCoatom (M.map φ) := by
      rwa [← isCoatom_comap_iff_of_surjective hφ, comap_map_eq_self hker]
    have hHM' : H ≤ M.map φ := by
      rwa [← comap_le_comap_of_surjective hφ, comap_map_eq_self hker]
    have hcov := (covBy_comap_iff_of_surjective hφ).mpr (h hM' hHM')
    rwa [comap_map_eq_self hker] at hcov

variable (G) in
/-- The set of all strictly second maximal subgroups of `G`. -/
def strictlySecondMaximalSubgroups : Set (Subgroup G) :=
  {H : Subgroup G | H.IsStrictlySecondMaximal}

variable (G) in
/-- Definitional unfolding of `Subgroup.strictlySecondMaximalSubgroups`. -/
theorem strictlySecondMaximalSubgroups_def :
    strictlySecondMaximalSubgroups G = {H : Subgroup G | H.IsStrictlySecondMaximal} :=
  rfl

@[simp, grind =]
theorem mem_strictlySecondMaximalSubgroups_iff {H : Subgroup G} :
    H ∈ strictlySecondMaximalSubgroups G ↔ H.IsStrictlySecondMaximal :=
  Iff.rfl

/-- Every strictly second maximal subgroup belongs to `secondMaximalSubgroups G`. -/
theorem strictlySecondMaximalSubgroups_subset_secondMaximalSubgroups :
    strictlySecondMaximalSubgroups G ⊆ secondMaximalSubgroups G :=
  fun _ hH ↦ hH.isSecondMaximal

/-- `strictlySecondMaximalSubgroups G` belongs to `secondMaximalSubgroupSets G`. -/
theorem strictlySecondMaximalSubgroups_mem_secondMaximalSubgroupSets :
    strictlySecondMaximalSubgroups G ∈ secondMaximalSubgroupSets G :=
  strictlySecondMaximalSubgroups_subset_secondMaximalSubgroups

/-- In a finite group `G`, every second maximal subgroup is contained in a strictly second maximal
subgroup. -/
theorem IsSecondMaximal.exists_le_isStrictlySecondMaximal [Finite G] {H : Subgroup G}
    (hH : H.IsSecondMaximal) :
    ∃ K : Subgroup G, H ≤ K ∧ K.IsStrictlySecondMaximal := by
  let S : Set (Subgroup G) := {K : Subgroup G | H ≤ K ∧ K.IsSecondMaximal}
  obtain ⟨K, ⟨hHK, hK2⟩, hKmax⟩ := WellFounded.has_min
    (wellFounded_gt : WellFounded ((· > ·) : Subgroup G → Subgroup G → Prop)) S ⟨H, le_rfl, hH⟩
  refine ⟨K, hHK, hK2, fun M hM hKM ↦ ?_⟩
  have hne : K.subgroupOf M ≠ ⊤ := fun htop ↦
    hK2.not_isCoatom (le_antisymm hKM (subgroupOf_eq_top.mp htop) ▸ hM)
  obtain ⟨L, hLmax, hKL⟩ := (eq_top_or_exists_le_coatom (K.subgroupOf M)).resolve_left hne
  have hLcov : L.map M.subtype ⋖ M := (covBy_map_subtype_iff M L).mpr hLmax
  have hKL' : K ≤ L.map M.subtype := by
    simpa only [map_subgroupOf_eq_of_le hKM] using map_mono (f := M.subtype) hKL
  have hKL_eq : K = L.map M.subtype :=
    (eq_or_lt_of_le hKL').resolve_right (hKmax (L.map M.subtype) ⟨hHK.trans hKL', ⟨M, hM, hLcov⟩⟩)
  rwa [hKL_eq]

/-- In a finite group `G`, every second maximal subgroup that is not strictly second maximal is
strictly contained in a strictly second maximal subgroup. -/
theorem IsSecondMaximal.exists_lt_isStrictlySecondMaximal_of_not_isStrictlySecondMaximal
    [Finite G] {H : Subgroup G} (hH : H.IsSecondMaximal) (hns : ¬ H.IsStrictlySecondMaximal) :
    ∃ K : Subgroup G, H < K ∧ K.IsStrictlySecondMaximal := by
  obtain ⟨K, hHK, hKs⟩ := hH.exists_le_isStrictlySecondMaximal
  exact ⟨K, lt_of_le_of_ne hHK fun h ↦ hns (h ▸ hKs), hKs⟩

end Subgroup

end SecondMaximalSubgroups

/-! ### Powerset lattices and binary extrema characterization -/

section PowersetLattices

/-- In any lattice `L`, every pair `{a, b}` has both a least upper bound and a greatest lower bound.
-/
theorem Lattice.exists_isLUB_and_isGLB_pair {L : Type*} [Lattice L] (a b : L) :
    (∃ s : L, IsLUB {a, b} s) ∧ (∃ i : L, IsGLB {a, b} i) :=
  ⟨⟨a ⊔ b, isLUB_pair⟩, ⟨a ⊓ b, isGLB_pair⟩⟩

/-- Construct a `Lattice` structure on a partial order in which every pair has a least upper bound
and a greatest lower bound. -/
@[instance_reducible]
noncomputable def Lattice.ofExistsIsLUBAndIsGLB {L : Type*} [PartialOrder L]
    (h : ∀ a b : L, (∃ s : L, IsLUB {a, b} s) ∧ (∃ i : L, IsGLB {a, b} i)) : Lattice L where
  sup a b := (h a b).1.choose
  le_sup_left a b := (h a b).1.choose_spec.1 (Set.mem_insert a {b})
  le_sup_right a b := (h a b).1.choose_spec.1 (Set.mem_insert_of_mem a (Set.mem_singleton b))
  sup_le a b _ hac hbc := (h a b).1.choose_spec.2 (by rintro x (rfl | rfl) <;> assumption)
  inf a b := (h a b).2.choose
  inf_le_left a b := (h a b).2.choose_spec.1 (Set.mem_insert a {b})
  inf_le_right a b := (h a b).2.choose_spec.1 (Set.mem_insert_of_mem a (Set.mem_singleton b))
  le_inf _ b c hab hac := (h b c).2.choose_spec.2 (by rintro x (rfl | rfl) <;> assumption)

/-- A partial order admits a compatible `Lattice` structure iff every pair has both a least upper
bound and a greatest lower bound. -/
theorem exists_lattice_iff_forall_exists_isLUB_and_isGLB {L : Type*} [instPO : PartialOrder L] :
    (∃ inst : Lattice L, inst.toPartialOrder = instPO) ↔
      ∀ a b : L, (∃ s : L, IsLUB {a, b} s) ∧ (∃ i : L, IsGLB {a, b} i) :=
  ⟨fun ⟨inst, hinst⟩ a b ↦ hinst ▸ @Lattice.exists_isLUB_and_isGLB_pair L inst a b,
    fun h ↦ ⟨Lattice.ofExistsIsLUBAndIsGLB h, rfl⟩⟩

namespace Set

variable {α : Type*} (A : Set α)

/-- The power set `𝒫 A` ordered by inclusion is a lattice under union and intersection. -/
instance instLatticePowersetSubtype : Lattice ↥(𝒫 A) where
  sup S T := ⟨S.1 ∪ T.1, union_subset S.2 T.2⟩
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ h1 h2 := union_subset h1 h2
  inf S T := ⟨S.1 ∩ T.1, inter_subset_left.trans S.2⟩
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ h1 h2 := subset_inter h1 h2

@[simp]
theorem coe_sup_powersetSubtype (S T : ↥(𝒫 A)) :
    ((S ⊔ T : ↥(𝒫 A)) : Set α) = S.1 ∪ T.1 :=
  rfl

@[simp]
theorem coe_inf_powersetSubtype (S T : ↥(𝒫 A)) :
    ((S ⊓ T : ↥(𝒫 A)) : Set α) = S.1 ∩ T.1 :=
  rfl

end Set

namespace Subgroup

variable (G : Type*) [Group G]

/-- The power set `maximalSubgroupSets G` is a lattice under set union and intersection. -/
@[instance_reducible]
def instLatticeMaximalSubgroupSets : Lattice ↥(maximalSubgroupSets G) :=
  Set.instLatticePowersetSubtype (maximalSubgroups G)

/-- The power set `secondMaximalSubgroupSets G` is a lattice under set union and intersection. -/
@[instance_reducible]
def instLatticeSecondMaximalSubgroupSets : Lattice ↥(secondMaximalSubgroupSets G) :=
  Set.instLatticePowersetSubtype (secondMaximalSubgroups G)

end Subgroup

end PowersetLattices

/-! ### Normal modularity, the product identity `X = HN`, normal cores, and Frattini helpers -/

section NormalModularityAndFrattini

open scoped Pointwise

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

/-- If `H ⋖ X`, `N ≤ X`, and `¬ N ≤ H`, then `H ⊔ N = X`. -/
theorem covBy_sup_eq_of_le_of_not_le {H X N : Subgroup G} (hHX : H ⋖ X) (hNX : N ≤ X)
    (hNH : ¬ N ≤ H) : H ⊔ N = X := by
  have hlt : H < H ⊔ N := lt_of_le_of_ne le_sup_left fun heq ↦ hNH (le_sup_right.trans heq.symm.le)
  exact (hHX.eq_or_eq hlt.le (sup_le hHX.le hNX)).resolve_left hlt.ne'

/-- Dedekind's modular law: for normal `N ≤ Y`, `(M ⊔ N) ⊓ Y = (M ⊓ Y) ⊔ N`. -/
theorem sup_inf_assoc_of_normal_of_le (M : Subgroup G) {N Y : Subgroup G} [N.Normal]
    (hNY : N ≤ Y) : (M ⊔ N) ⊓ Y = (M ⊓ Y) ⊔ N := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (inf_le_inf_right Y le_sup_left) (le_inf le_sup_right hNY))
  rcases mem_inf.mp hx with ⟨hxMN, hxY⟩
  rw [← SetLike.mem_coe, mul_normal M N] at hxMN
  rcases hxMN with ⟨m, hm, n, hn, rfl⟩
  have hmY : m ∈ Y := by simpa using Y.mul_mem hxY (Y.inv_mem (hNY hn))
  exact mul_mem_sup (mem_inf.mpr ⟨hm, hmY⟩) hn

/-- Dedekind's modular law: for normal `N` and `M ≤ Y`, `(M ⊔ N) ⊓ Y = M ⊔ (N ⊓ Y)`. -/
theorem sup_inf_assoc_of_le_of_normal {M Y : Subgroup G} (N : Subgroup G) [N.Normal]
    (hMY : M ≤ Y) : (M ⊔ N) ⊓ Y = M ⊔ (N ⊓ Y) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (sup_le (le_inf le_sup_left hMY) (inf_le_inf_right Y le_sup_right))
  rcases mem_inf.mp hx with ⟨hxMN, hxY⟩
  rw [← SetLike.mem_coe, mul_normal M N] at hxMN
  rcases hxMN with ⟨m, hm, n, hn, rfl⟩
  have hnY : n ∈ Y := by simpa using Y.mul_mem (Y.inv_mem (hMY hm)) hxY
  exact mul_mem_sup hm (mem_inf.mpr ⟨hn, hnY⟩)

/-- If `H` is second maximal, `N` is normal with `¬ N ≤ H`, and `H ⊔ N ≠ ⊤`, then `H ⊔ N` is
maximal in `G`. -/
theorem IsSecondMaximal.isCoatom_sup_of_normal {H N : Subgroup G} [N.Normal]
    (hH : H.IsSecondMaximal) (hNH : ¬ N ≤ H) (hne : H ⊔ N ≠ ⊤) :
    IsCoatom (H ⊔ N) := by
  rcases hH with ⟨M₀, hM₀, hHM₀⟩
  refine ⟨hne, fun Y hY ↦ ?_⟩
  have hHY : H ≤ Y := le_sup_left.trans hY.le
  have hNY : N ≤ Y := le_sup_right.trans hY.le
  rcases hHM₀.eq_or_eq (le_inf hHM₀.le hHY) inf_le_left with hinf_eq_H | hinf_eq_M₀
  · have hNM₀ : ¬ N ≤ M₀ := fun hNM₀ ↦ hne <| by
      have hYtop : Y = ⊤ := hM₀.2 Y (covBy_sup_eq_of_le_of_not_le hHM₀ hNM₀ hNH ▸ hY)
      rw [hYtop, inf_top_eq] at hinf_eq_H
      exact absurd hinf_eq_H hHM₀.ne'
    have hM₀N : M₀ ⊔ N = ⊤ := hM₀.2 (M₀ ⊔ N)
      (lt_of_le_of_ne le_sup_left fun heq ↦ hNM₀ (le_sup_right.trans heq.symm.le))
    have hmod := sup_inf_assoc_of_normal_of_le M₀ hNY
    rw [hM₀N, top_inf_eq, hinf_eq_H] at hmod
    exact absurd hmod.symm hY.ne
  · rcases eq_or_lt_of_le (hinf_eq_M₀ ▸ inf_le_right : M₀ ≤ Y) with rfl | hlt
    · exact absurd (covBy_sup_eq_of_le_of_not_le hHM₀ hNY hNH) hY.ne
    · exact hM₀.2 Y hlt

/-- **Product identity `X = H ⊔ N`**: if `H` is second maximal, `X ∈ maximalOvergroups G H`,
`N` is normal with `N ≤ X`, and `¬ N ≤ H`, then `X = H ⊔ N`. -/
theorem IsSecondMaximal.eq_sup_of_mem_maximalOvergroups {H X N : Subgroup G} [N.Normal]
    (hH : H.IsSecondMaximal) (hX : X ∈ maximalOvergroups G H) (hNX : N ≤ X) (hNH : ¬ N ≤ H) :
    X = H ⊔ N := by
  have hle : H ⊔ N ≤ X := sup_le hX.2 hNX
  have hne : H ⊔ N ≠ ⊤ := fun htop ↦ hX.1.1 (top_unique (htop ▸ hle))
  have hmax : IsCoatom (H ⊔ N) := hH.isCoatom_sup_of_normal hNH hne
  exact (eq_or_lt_of_le hle).elim Eq.symm fun hlt ↦ absurd (hmax.2 X hlt) hX.1.1

/-- Pointwise form of `IsSecondMaximal.eq_sup_of_mem_maximalOvergroups`: `(X : Set G) = H * N`. -/
theorem IsSecondMaximal.coe_eq_mul_of_mem_maximalOvergroups {H X N : Subgroup G} [N.Normal]
    (hH : H.IsSecondMaximal) (hX : X ∈ maximalOvergroups G H) (hNX : N ≤ X) (hNH : ¬ N ≤ H) :
    (X : Set G) = (H : Set G) * (N : Set G) := by
  rw [hH.eq_sup_of_mem_maximalOvergroups hX hNX hNH, mul_normal H N]

/-- Modular-law maximality criterion: if `L` is normal, `M` is maximal with `¬ L ≤ M`, `H ⋖ M`,
and `L ⊓ M ≤ H`, then `H ⊔ L` is maximal in `G`. -/
theorem isCoatom_sup_of_covBy_of_inf_le {L M H : Subgroup G} [L.Normal]
    (hM : IsCoatom M) (hLM : ¬ L ≤ M) (hHM : H ⋖ M) (hinf : L ⊓ M ≤ H) :
    IsCoatom (H ⊔ L) := by
  have hLH : ¬ L ≤ H := fun h ↦ hLM (h.trans hHM.le)
  have hne : H ⊔ L ≠ ⊤ := fun htop ↦ by
    have hmod := sup_inf_assoc_of_le_of_normal L hHM.le
    rw [htop, top_inf_eq, sup_eq_left.mpr hinf] at hmod
    exact hHM.ne hmod.symm
  exact IsSecondMaximal.isCoatom_sup_of_normal ⟨M, hM, hHM⟩ hLH hne

/-- Under the hypotheses of `isCoatom_sup_of_covBy_of_inf_le`, no subgroup `K` sitting strictly
below a proper subgroup `M' < ⊤` with `H ≤ K` can contain `L`. -/
theorem not_le_of_covBy_of_inf_le_of_lt_lt_top {L M H K M' : Subgroup G} [L.Normal]
    (hM : IsCoatom M) (hLM : ¬ L ≤ M) (hHM : H ⋖ M) (hinf : L ⊓ M ≤ H)
    (hHK : H ≤ K) (hKM' : K < M') (hM'top : M' < ⊤) : ¬ L ≤ K := by
  intro hLK
  have hcoat : IsCoatom (H ⊔ L) := isCoatom_sup_of_covBy_of_inf_le hM hLM hHM hinf
  have hlt : H ⊔ L < M' := (sup_le hHK hLK).trans_lt hKM'
  exact hM'top.ne (hcoat.2 M' hlt)

/-- Under a surjective homomorphism `φ : G →* Q`, the normal core commutes with `comap`. -/
theorem normalCore_comap_of_surjective {φ : G →* Q} (hφ : Function.Surjective φ)
    (K : Subgroup Q) : (K.comap φ).normalCore = K.normalCore.comap φ :=
  normalCore_comap_of_forall_exists_mul_eq φ fun g ↦
    let ⟨x, hx⟩ := hφ g; ⟨x, 1, one_mem _, by rw [hx, mul_one]⟩

/-- Under a surjective homomorphism `φ : G →* Q`, strict inclusion of normal cores is preserved and
reflected by `comap`. -/
theorem normalCore_comap_lt_normalCore_comap_iff_of_surjective {φ : G →* Q}
    (hφ : Function.Surjective φ) {H M : Subgroup Q} :
    (H.comap φ).normalCore < (M.comap φ).normalCore ↔ H.normalCore < M.normalCore := by
  rw [normalCore_comap_of_surjective hφ, normalCore_comap_of_surjective hφ,
    comap_lt_comap_of_surjective hφ]

/-- The image of `H` in `G ⧸ H.normalCore` has trivial normal core. -/
theorem normalCore_map_mk'_normalCore_eq_bot (H : Subgroup G) :
    (H.map (QuotientGroup.mk' H.normalCore)).normalCore = ⊥ :=
  normalCore_map_mk'_eq_bot H

private theorem inf_le_of_covBy_of_isCoatom_of_not_le {L M H M' : Subgroup G}
    (hM : IsCoatom M) (hLM : ¬ L ≤ M) (hHM : H ⋖ M) (hM' : IsCoatom M')
    (hHM' : H ≤ M') (hLM' : L ≤ M') : L ⊓ M ≤ H := by
  by_contra hnot
  have hsup : H ⊔ (L ⊓ M) = M := covBy_sup_eq_of_le_of_not_le hHM inf_le_right hnot
  have hMM' : M ≤ M' := hsup ▸ sup_le hHM' (inf_le_left.trans hLM')
  rcases eq_or_lt_of_le hMM' with rfl | hlt
  · exact hLM hLM'
  · exact hM'.1 (hM.2 M' hlt)

/-- If `M` is maximal, `¬ L ≤ M`, and every `H ⋖ M` is contained in a maximal subgroup `M'`
containing `L`, then `L.subgroupOf M ≤ frattini M`. -/
theorem subgroupOf_le_frattini_of_forall_covBy {L M : Subgroup G} (hM : IsCoatom M)
    (hLM : ¬ L ≤ M) (h : ∀ ⦃H : Subgroup G⦄, H ⋖ M → ∃ M' ∈ maximalOvergroups G H, L ≤ M') :
    L.subgroupOf M ≤ frattini M := by
  rw [frattini, Order.radical, le_iInf₂_iff]
  intro K hK
  have hcov : K.map M.subtype ⋖ M := (covBy_map_subtype_iff M K).mpr hK
  obtain ⟨M', ⟨hM', hKM'⟩, hLM'⟩ := h hcov
  have hinf := inf_le_of_covBy_of_isCoatom_of_not_le hM hLM hcov hM' hKM' hLM'
  intro x hx
  have hx' : (x : G) ∈ K.map M.subtype := hinf ⟨hx, x.2⟩
  simpa using hx'

/-- Under the hypotheses of `subgroupOf_le_frattini_of_forall_covBy` in a finite group `G`,
`L.subgroupOf M` is solvable. -/
theorem isSolvable_subgroupOf_of_forall_covBy [Finite G] {L M : Subgroup G} (hM : IsCoatom M)
    (hLM : ¬ L ≤ M) (h : ∀ ⦃H : Subgroup G⦄, H ⋖ M → ∃ M' ∈ maximalOvergroups G H, L ≤ M') :
    Group.IsSolvable (L.subgroupOf M) := by
  have _ : Group.IsNilpotent (frattini M) := frattini_nilpotent
  exact Group.isSolvable_of_isSolvable_injective
    (inclusion_injective (subgroupOf_le_frattini_of_forall_covBy hM hLM h))

/-- In a finite solvable group `G`, every maximal subgroup has prime-power index. -/
theorem isPrimePow_index_of_isCoatom_of_isSolvable [Finite G] [Group.IsSolvable G]
    {M : Subgroup G} (hM : IsCoatom M) : IsPrimePow M.index := by
  let φ := QuotientGroup.mk' M.normalCore
  have hM' : IsCoatom (M.map φ) := isCoatom_map_mk'_of_le M.normalCore_le hM
  obtain ⟨p, d, hp, hd, _, _, hind⟩ :=
    exists_elementaryAbelian_socle_of_isCoatom_of_normalCore_eq_bot
      hM' (normalCore_map_mk'_eq_bot M)
  have hidx : M.index = (M.map φ).index := by
    have hcomap : (M.map φ).comap φ = M := by
      rw [comap_map_eq_self]; simpa [φ] using M.normalCore_le
    rw [← index_comap_of_surjective (M.map φ) (QuotientGroup.mk'_surjective M.normalCore),
      hcomap]
  rw [hidx, hind]
  exact hp.isPrimePow.pow (by omega)

/-- If `N` is normal with `G ⧸ N` finite solvable and `M` is maximal with `N ≤ M`, then `M` has
prime-power index in `G`. -/
theorem isPrimePow_index_of_isCoatom_of_le_of_isSolvable_quotient {N M : Subgroup G} [N.Normal]
    [Finite (G ⧸ N)] [Group.IsSolvable (G ⧸ N)] (hM : IsCoatom M) (hNM : N ≤ M) :
    IsPrimePow M.index := by
  let φ := QuotientGroup.mk' N
  have hidx : M.index = (M.map φ).index := by
    have hcomap : (M.map φ).comap φ = M := by
      rw [comap_map_eq_self]; simpa [φ] using hNM
    rw [← index_comap_of_surjective (M.map φ) (QuotientGroup.mk'_surjective N), hcomap]
  rw [hidx]
  exact isPrimePow_index_of_isCoatom_of_isSolvable (isCoatom_map_mk'_of_le hNM hM)

/-- In a finite group `G`, every nontrivial normal subgroup contains a minimal normal subgroup. -/
theorem exists_isMinimalNormal_le_of_normal_ne_bot [Finite G] {N : Subgroup G}
    (hN : N.Normal) (hne : N ≠ ⊥) :
    ∃ L : Subgroup G, PaperLib.Subgroup.IsMinimalNormal L ∧ L ≤ N :=
  exists_isMinimalNormal_le_of_normal_of_ne_bot hne

end Subgroup

namespace Group

/-- If `L₁` and `L₂` are normal subgroups with `L₁ ⊓ L₂ = ⊥` and both quotients `G ⧸ L₁` and
`G ⧸ L₂` are solvable, then `G` is solvable. -/
theorem isSolvable_of_isSolvable_quotient_inf_eq_bot {G : Type*} [Group G]
    (L₁ L₂ : Subgroup G) [L₁.Normal] [L₂.Normal] (hinf : L₁ ⊓ L₂ = ⊥)
    [IsSolvable (G ⧸ L₁)] [IsSolvable (G ⧸ L₂)] : IsSolvable G := by
  let φ : G →* (G ⧸ L₁) × (G ⧸ L₂) :=
    MonoidHom.prod (QuotientGroup.mk' L₁) (QuotientGroup.mk' L₂)
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod, QuotientGroup.ker_mk',
      QuotientGroup.ker_mk', hinf]
  exact isSolvable_of_isSolvable_injective hφ_inj

end Group

namespace Subgroup

/-- In a non-solvable group `G`, any two minimal normal subgroups with solvable quotients coincide.
-/
theorem eq_of_isMinimalNormal_of_isSolvable_quotient {G : Type*} [Group G] {L₁ L₂ : Subgroup G}
    [L₁.Normal] [L₂.Normal] (hL₁ : PaperLib.Subgroup.IsMinimalNormal L₁)
    (hL₂ : PaperLib.Subgroup.IsMinimalNormal L₂)
    (hns : ¬ Group.IsSolvable G) [Group.IsSolvable (G ⧸ L₁)] [Group.IsSolvable (G ⧸ L₂)] :
    L₁ = L₂ := by
  by_contra hne
  exact hns <|
    Group.isSolvable_of_isSolvable_quotient_inf_eq_bot L₁ L₂ (hL₁.inf_eq_bot_of_ne hL₂ hne)

end Subgroup

end NormalModularityAndFrattini

/-! ### Normal-core solvability criteria and minimal-counterexample Frattini reduction -/

section CoreSolvabilityCriteria

namespace Subgroup

variable {G Q : Type*} [Group G] [Group Q]

variable (G) in
/-- Every second maximal subgroup `H` of `G` admits a maximal overgroup `M` with strictly larger
normal core (`H.normalCore < M.normalCore`). -/
def HasSecondMaximalCoreIncrease : Prop :=
  ∀ ⦃H : Subgroup G⦄, H.IsSecondMaximal →
    ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore

variable (G) in
/-- Definitional unfolding of `Subgroup.HasSecondMaximalCoreIncrease`. -/
theorem hasSecondMaximalCoreIncrease_def :
    HasSecondMaximalCoreIncrease G =
      ∀ ⦃H : Subgroup G⦄, H.IsSecondMaximal →
        ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore :=
  rfl

@[simp, grind =]
theorem hasSecondMaximalCoreIncrease_iff :
    HasSecondMaximalCoreIncrease G ↔
      ∀ ⦃H : Subgroup G⦄, H.IsSecondMaximal →
        ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore :=
  Iff.rfl

variable (G) in
/-- Every strictly second maximal subgroup `H` of `G` admits a maximal overgroup `M` with strictly
larger normal core (`H.normalCore < M.normalCore`). -/
def HasStrictlySecondMaximalCoreIncrease : Prop :=
  ∀ ⦃H : Subgroup G⦄, H.IsStrictlySecondMaximal →
    ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore

variable (G) in
/-- Definitional unfolding of `Subgroup.HasStrictlySecondMaximalCoreIncrease`. -/
theorem hasStrictlySecondMaximalCoreIncrease_def :
    HasStrictlySecondMaximalCoreIncrease G =
      ∀ ⦃H : Subgroup G⦄, H.IsStrictlySecondMaximal →
        ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore :=
  rfl

@[simp, grind =]
theorem hasStrictlySecondMaximalCoreIncrease_iff :
    HasStrictlySecondMaximalCoreIncrease G ↔
      ∀ ⦃H : Subgroup G⦄, H.IsStrictlySecondMaximal →
        ∃ M ∈ maximalOvergroups G H, H.normalCore < M.normalCore :=
  Iff.rfl

/-- `HasSecondMaximalCoreIncrease G` implies `HasStrictlySecondMaximalCoreIncrease G`. -/
theorem HasSecondMaximalCoreIncrease.hasStrictlySecondMaximalCoreIncrease
    (h : HasSecondMaximalCoreIncrease G) : HasStrictlySecondMaximalCoreIncrease G :=
  fun _ hH ↦ h hH.isSecondMaximal

private theorem map_overgroup_core_increase {φ : G →* Q} (hφ : Function.Surjective φ)
    {H : Subgroup Q} {M : Subgroup G} (hM : M ∈ maximalOvergroups G (H.comap φ))
    (hlt : (H.comap φ).normalCore < M.normalCore) :
    M.map φ ∈ maximalOvergroups Q H ∧ H.normalCore < (M.map φ).normalCore := by
  have hker : φ.ker ≤ M := (H.ker_le_comap φ).trans hM.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hcoat := hM.1
    rwa [← comap_map_eq_self hker, isCoatom_comap_iff_of_surjective hφ] at hcoat
  · have hle := hM.2
    rwa [← comap_map_eq_self hker, comap_le_comap_of_surjective hφ] at hle
  · rwa [← normalCore_comap_lt_normalCore_comap_iff_of_surjective hφ, comap_map_eq_self hker]

/-- `HasSecondMaximalCoreIncrease` passes to homomorphic images. -/
theorem HasSecondMaximalCoreIncrease.of_surjective {φ : G →* Q} (hφ : Function.Surjective φ)
    (hG : HasSecondMaximalCoreIncrease G) : HasSecondMaximalCoreIncrease Q := fun H hH ↦ by
  obtain ⟨M, hM, hlt⟩ := hG ((isSecondMaximal_comap_iff_of_surjective hφ).mpr hH)
  exact ⟨M.map φ, map_overgroup_core_increase hφ hM hlt⟩

/-- `HasSecondMaximalCoreIncrease` passes to quotients. -/
theorem HasSecondMaximalCoreIncrease.quotient (N : Subgroup G) [N.Normal]
    (hG : HasSecondMaximalCoreIncrease G) : HasSecondMaximalCoreIncrease (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

/-- `HasStrictlySecondMaximalCoreIncrease` passes to homomorphic images. -/
theorem HasStrictlySecondMaximalCoreIncrease.of_surjective {φ : G →* Q}
    (hφ : Function.Surjective φ) (hG : HasStrictlySecondMaximalCoreIncrease G) :
    HasStrictlySecondMaximalCoreIncrease Q := fun H hH ↦ by
  obtain ⟨M, hM, hlt⟩ := hG ((isStrictlySecondMaximal_comap_iff_of_surjective hφ).mpr hH)
  exact ⟨M.map φ, map_overgroup_core_increase hφ hM hlt⟩

/-- `HasStrictlySecondMaximalCoreIncrease` passes to quotients. -/
theorem HasStrictlySecondMaximalCoreIncrease.quotient (N : Subgroup G) [N.Normal]
    (hG : HasStrictlySecondMaximalCoreIncrease G) :
    HasStrictlySecondMaximalCoreIncrease (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

private theorem exists_mem_maximalOvergroups_bot_lt_normalCore_of_isSolvable
    [Finite G] [Group.IsSolvable G] {H : Subgroup G} (hH : H.IsSecondMaximal) :
    ∃ M ∈ maximalOvergroups G H, ⊥ < M.normalCore := by
  rcases hH with ⟨M₀, hM₀, hHM₀⟩
  by_cases hM₀core : M₀.normalCore = ⊥
  · have hLmin := isMinimalNormal_socle_of_isCoatom_of_normalCore_eq_bot hM₀ hM₀core
    have hcomp := isComplement'_socle_of_isCoatom_of_normalCore_eq_bot hM₀ hM₀core
    have hinf : socle G ⊓ M₀ = ⊥ := disjoint_iff.mp hcomp.disjoint
    have hLM₀ : ¬ socle G ≤ M₀ := fun hle ↦ hLmin.ne_bot (by rwa [inf_eq_left.mpr hle] at hinf)
    have hHLmax : IsCoatom (H ⊔ socle G) :=
      isCoatom_sup_of_covBy_of_inf_le hM₀ hLM₀ hHM₀ (hinf ▸ bot_le)
    exact ⟨H ⊔ socle G, ⟨hHLmax, le_sup_left⟩,
      (bot_lt_iff_ne_bot.mpr hLmin.ne_bot).trans_le (normal_le_normalCore.mpr le_sup_right)⟩
  · exact ⟨M₀, ⟨hM₀, hHM₀.le⟩, bot_lt_iff_ne_bot.mpr hM₀core⟩

/-- Every finite solvable group unconditionally satisfies `HasSecondMaximalCoreIncrease`. -/
theorem HasSecondMaximalCoreIncrease.of_isSolvable [Finite G] [Group.IsSolvable G] :
    HasSecondMaximalCoreIncrease G := by
  intro H hH
  let φ := QuotientGroup.mk' H.normalCore
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective H.normalCore
  have hcomapH : (H.map φ).comap φ = H := by
    rw [comap_map_eq_self]; simpa [φ] using H.normalCore_le
  have hH_map : (H.map φ).IsSecondMaximal := by
    rwa [← isSecondMaximal_comap_iff_of_surjective hφ, hcomapH]
  have hcore_bot : (H.map φ).normalCore = ⊥ := normalCore_map_mk'_eq_bot H
  obtain ⟨M', ⟨hM', hHM'⟩, hlt⟩ :=
    exists_mem_maximalOvergroups_bot_lt_normalCore_of_isSolvable hH_map
  refine ⟨M'.comap φ, ⟨isCoatom_comap_of_surjective hφ hM', map_le_iff_le_comap.mp hHM'⟩, ?_⟩
  have hlt' : ((H.map φ).comap φ).normalCore < (M'.comap φ).normalCore := by
    rwa [normalCore_comap_lt_normalCore_comap_iff_of_surjective hφ, hcore_bot]
  rwa [hcomapH] at hlt'

/-- Every finite solvable group unconditionally satisfies `HasStrictlySecondMaximalCoreIncrease`. -/
theorem HasStrictlySecondMaximalCoreIncrease.of_isSolvable [Finite G] [Group.IsSolvable G] :
    HasStrictlySecondMaximalCoreIncrease G :=
  HasSecondMaximalCoreIncrease.of_isSolvable.hasStrictlySecondMaximalCoreIncrease

private theorem isCoatom_bot_iff_card_prime :
    IsCoatom (⊥ : Subgroup G) ↔ (Nat.card G).Prime := by
  refine ⟨fun hbot ↦ ?_, fun hp ↦ ?_⟩
  · have _ : Nontrivial (Subgroup G) := ⟨⟨⊥, ⊤, hbot.1⟩⟩
    have _ : Nontrivial G := Subgroup.nontrivial_iff.mp inferInstance
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hzg_top : zpowers g = ⊤ :=
      hbot.2 (zpowers g) (bot_lt_iff_ne_bot.mpr (by rwa [Ne, zpowers_eq_bot]))
    have _ : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hzg_top⟩
    have _ : IsMulCommutative G := IsCyclic.isMulCommutative
    have hsimple : IsSimpleGroup G :=
      { eq_bot_or_eq_top_of_normal := fun H _ ↦ by
          by_cases hH : H = ⊥
          · exact Or.inl hH
          · exact Or.inr (hbot.2 H (bot_lt_iff_ne_bot.mpr hH)) }
    exact Group.is_simple_iff_prime_card.mp hsimple
  · have _ : Fact (Nat.card G).Prime := ⟨hp⟩
    have _ : Finite G := Nat.finite_of_card_ne_zero hp.ne_zero
    have _ : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
    exact ⟨bot_ne_top, fun K hK ↦ K.eq_bot_or_eq_top_of_prime_card.resolve_left hK.ne'⟩

/-- Every finite simple group satisfying `HasStrictlySecondMaximalCoreIncrease` is solvable (of
prime order). -/
theorem _root_.IsSimpleGroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease
    [Finite G] [IsSimpleGroup G] (h : HasStrictlySecondMaximalCoreIncrease G) :
    Group.IsSolvable G := by
  obtain ⟨M, hM, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup G)).resolve_left bot_ne_top
  by_cases hMbot : M = ⊥
  · have hprime : (Nat.card G).Prime := isCoatom_bot_iff_card_prime.mp (hMbot ▸ hM)
    have _ : Fact (Nat.card G).Prime := ⟨hprime⟩
    have _ : IsCyclic G := isCyclic_of_prime_card rfl
    have _ : IsMulCommutative G := IsCyclic.isMulCommutative
    infer_instance
  · have hbot_ne_top : (⊥ : Subgroup M) ≠ ⊤ := fun htop ↦ hMbot <| by
      have h1 := congrArg (map M.subtype) htop
      rw [map_bot, map_top, range_subtype] at h1
      exact h1.symm
    obtain ⟨K, hK, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup M)).resolve_left hbot_ne_top
    have h2 : (K.map M.subtype).IsSecondMaximal := ⟨M, hM, (covBy_map_subtype_iff M K).mpr hK⟩
    obtain ⟨H, _, hHs⟩ := h2.exists_le_isStrictlySecondMaximal
    obtain ⟨M', ⟨hM', _⟩, hlt⟩ := h hHs
    have hne : M'.normalCore ≠ ⊥ := (bot_le.trans_lt hlt).ne'
    have htop : M'.normalCore = ⊤ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal M'.normalCore).resolve_left hne
    exact absurd (top_unique (htop ▸ M'.normalCore_le)) hM'.1

/-- **Unique minimal normal subgroup of a minimal non-solvable group**: if `G` is a finite
non-solvable group whose every proper quotient is solvable, then `G` has a unique minimal normal
subgroup `L`, `L` is non-solvable, and `L` is contained in every nontrivial normal subgroup of `G`.
-/
theorem exists_unique_isMinimalNormal_not_isSolvable_of_forall_isSolvable_quotient
    [Finite G] (hns : ¬ Group.IsSolvable G)
    (hquot : ∀ (N : Subgroup G) [N.Normal], N ≠ ⊥ → Group.IsSolvable (G ⧸ N)) :
    ∃ L : Subgroup G, PaperLib.Subgroup.IsMinimalNormal L ∧ ¬ Group.IsSolvable L ∧
      (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N) ∧
      (∀ L' : Subgroup G, PaperLib.Subgroup.IsMinimalNormal L' → L' = L) := by
  have _ : Nontrivial G := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hns inferInstance
  obtain ⟨L, hL, _⟩ := exists_isMinimalNormal_le_of_normal_of_ne_bot (K := (⊤ : Subgroup G))
    top_ne_bot
  have _ : L.Normal := hL.normal
  have _ : Group.IsSolvable (G ⧸ L) := hquot L hL.ne_bot
  have hLns : ¬ Group.IsSolvable L := fun _ ↦
    hns (Group.isSolvable_of_ker_le_range L.subtype (QuotientGroup.mk' L)
      (by rw [QuotientGroup.ker_mk', range_subtype]))
  have hle_all : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N := by
    intro N hN hNne
    obtain ⟨L', hL', hL'N⟩ := exists_isMinimalNormal_le_of_normal_ne_bot hN hNne
    have _ : L'.Normal := hL'.normal
    have _ : Group.IsSolvable (G ⧸ L') := hquot L' hL'.ne_bot
    exact (eq_of_isMinimalNormal_of_isSolvable_quotient hL' hL hns) ▸ hL'N
  refine ⟨L, hL, hLns, hle_all, fun L' hL' ↦ ?_⟩
  have _ : L'.Normal := hL'.normal
  have _ : Group.IsSolvable (G ⧸ L') := hquot L' hL'.ne_bot
  exact eq_of_isMinimalNormal_of_isSolvable_quotient hL' hL hns

/-- **Minimal-counterexample Frattini reduction**: in a finite group `G` satisfying
`HasStrictlySecondMaximalCoreIncrease G`, if `L` is contained in every nontrivial normal subgroup
of `G` and `M` is a maximal subgroup with `¬ L ≤ M`, then `L.subgroupOf M ≤ frattini M`. -/
theorem subgroupOf_le_frattini_of_hasStrictlySecondMaximalCoreIncrease [Finite G]
    (hcore : HasStrictlySecondMaximalCoreIncrease G) {L M : Subgroup G}
    (huniq : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N) (hM : IsCoatom M) (hLM : ¬ L ≤ M) :
    L.subgroupOf M ≤ frattini M := by
  refine subgroupOf_le_frattini_of_forall_covBy hM hLM fun H hHM ↦ ?_
  have hH2 : H.IsSecondMaximal := ⟨M, hM, hHM⟩
  obtain ⟨K, hHK, hKs⟩ := hH2.exists_le_isStrictlySecondMaximal
  obtain ⟨M', ⟨hM', hKM'⟩, hlt⟩ := hcore hKs
  have hne : M'.normalCore ≠ ⊥ := (bot_le.trans_lt hlt).ne'
  exact ⟨M', ⟨hM', hHK.trans hKM'⟩, (huniq M'.normalCore M'.normalCore_normal hne).trans
    M'.normalCore_le⟩

private def infMulEquivSubgroupOf (L M : Subgroup G) : ↥(L ⊓ M) ≃* L.subgroupOf M where
  toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
  invFun y := ⟨y.1.1, y.2, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def subgroupOfMulEquivMapSubtype (L M : Subgroup G) (hle : L.subgroupOf M ≤ frattini M) :
    L.subgroupOf M ≃* (L.subgroupOf M).subgroupOf (frattini M) where
  toFun x := ⟨⟨x.1, hle x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Under the hypotheses of `subgroupOf_le_frattini_of_hasStrictlySecondMaximalCoreIncrease`, the
intersection `L ⊓ M` is nilpotent. -/
theorem isNilpotent_inf_of_hasStrictlySecondMaximalCoreIncrease [Finite G]
    (hcore : HasStrictlySecondMaximalCoreIncrease G) {L M : Subgroup G}
    (huniq : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N) (hM : IsCoatom M) (hLM : ¬ L ≤ M) :
    Group.IsNilpotent ↥(L ⊓ M) := by
  have _ : Group.IsNilpotent (frattini M) := frattini_nilpotent
  have hle := subgroupOf_le_frattini_of_hasStrictlySecondMaximalCoreIncrease hcore huniq hM hLM
  have _ : Group.IsNilpotent (L.subgroupOf M) :=
    Group.nilpotent_of_mulEquiv (subgroupOfMulEquivMapSubtype L M hle).symm
  exact Group.nilpotent_of_mulEquiv (infMulEquivSubgroupOf L M).symm

/-- Under the hypotheses of `subgroupOf_le_frattini_of_hasStrictlySecondMaximalCoreIncrease`, the
intersection `L ⊓ M` is solvable. -/
theorem isSolvable_inf_of_hasStrictlySecondMaximalCoreIncrease [Finite G]
    (hcore : HasStrictlySecondMaximalCoreIncrease G) {L M : Subgroup G}
    (huniq : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → L ≤ N) (hM : IsCoatom M) (hLM : ¬ L ≤ M) :
    Group.IsSolvable ↥(L ⊓ M) := by
  have _ : Group.IsNilpotent ↥(L ⊓ M) :=
    isNilpotent_inf_of_hasStrictlySecondMaximalCoreIncrease hcore huniq hM hLM
  infer_instance

variable (G) in
/-- Converse normal-core solvability hypothesis for second maximal subgroups of `G`:
`HasSecondMaximalCoreIncrease G → Group.IsSolvable G`. -/
def SecondMaximalCoreSolvableConverse : Prop :=
  HasSecondMaximalCoreIncrease G → Group.IsSolvable G

variable (G) in
/-- Definitional unfolding of `Subgroup.SecondMaximalCoreSolvableConverse`. -/
theorem secondMaximalCoreSolvableConverse_def :
    SecondMaximalCoreSolvableConverse G = (HasSecondMaximalCoreIncrease G → Group.IsSolvable G) :=
  rfl

@[simp, grind =]
theorem secondMaximalCoreSolvableConverse_iff :
    SecondMaximalCoreSolvableConverse G ↔
      (HasSecondMaximalCoreIncrease G → Group.IsSolvable G) :=
  Iff.rfl

variable (G) in
/-- Converse normal-core solvability hypothesis for strictly second maximal subgroups of `G`:
`HasStrictlySecondMaximalCoreIncrease G → Group.IsSolvable G`. -/
def StrictlySecondMaximalCoreSolvableConverse : Prop :=
  HasStrictlySecondMaximalCoreIncrease G → Group.IsSolvable G

variable (G) in
/-- Definitional unfolding of `Subgroup.StrictlySecondMaximalCoreSolvableConverse`. -/
theorem strictlySecondMaximalCoreSolvableConverse_def :
    StrictlySecondMaximalCoreSolvableConverse G =
      (HasStrictlySecondMaximalCoreIncrease G → Group.IsSolvable G) :=
  rfl

@[simp, grind =]
theorem strictlySecondMaximalCoreSolvableConverse_iff :
    StrictlySecondMaximalCoreSolvableConverse G ↔
      (HasStrictlySecondMaximalCoreIncrease G → Group.IsSolvable G) :=
  Iff.rfl

/-- `StrictlySecondMaximalCoreSolvableConverse G` implies `SecondMaximalCoreSolvableConverse G`. -/
theorem StrictlySecondMaximalCoreSolvableConverse.secondMaximalCoreSolvableConverse
    (h : StrictlySecondMaximalCoreSolvableConverse G) :
    SecondMaximalCoreSolvableConverse G :=
  fun h2 ↦ h h2.hasStrictlySecondMaximalCoreIncrease

/-- Every solvable group unconditionally satisfies `StrictlySecondMaximalCoreSolvableConverse`. -/
theorem strictlySecondMaximalCoreSolvableConverse_of_isSolvable [Group.IsSolvable G] :
    StrictlySecondMaximalCoreSolvableConverse G :=
  fun _ ↦ inferInstance

/-- Every finite simple group unconditionally satisfies `StrictlySecondMaximalCoreSolvableConverse`.
-/
theorem strictlySecondMaximalCoreSolvableConverse_of_isSimpleGroup [Finite G] [IsSimpleGroup G] :
    StrictlySecondMaximalCoreSolvableConverse G :=
  IsSimpleGroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease

/-- Equivalence between solvability and `HasSecondMaximalCoreIncrease` for finite `G` given the
converse hypothesis. -/
theorem isSolvable_iff_hasSecondMaximalCoreIncrease_of_converse [Finite G]
    (hconv : SecondMaximalCoreSolvableConverse G) :
    Group.IsSolvable G ↔ HasSecondMaximalCoreIncrease G :=
  ⟨fun _ ↦ HasSecondMaximalCoreIncrease.of_isSolvable, hconv⟩

/-- Equivalence between solvability and `HasStrictlySecondMaximalCoreIncrease` for finite `G` given
the converse hypothesis. -/
theorem isSolvable_iff_hasStrictlySecondMaximalCoreIncrease_of_converse [Finite G]
    (hconv : StrictlySecondMaximalCoreSolvableConverse G) :
    Group.IsSolvable G ↔ HasStrictlySecondMaximalCoreIncrease G :=
  ⟨fun _ ↦ HasStrictlySecondMaximalCoreIncrease.of_isSolvable, hconv⟩

end Subgroup

end CoreSolvabilityCriteria

/-! ### Prime-power indices and the Guralnick minimal-normal reduction -/

section PrimePowerIndexAndGuralnick

namespace Subgroup

variable {G : Type*} [Group G]

/-- For any subgroup `H` and normal subgroup `L` of `G`, `H.relIndex (H ⊔ L) = H.relIndex L`. -/
theorem relIndex_sup_of_normal_right (H L : Subgroup G) [L.Normal] :
    H.relIndex (H ⊔ L) = H.relIndex L := by
  let ι : L →* ↥(H ⊔ L) := inclusion le_sup_right
  have key : ∀ x y : L,
      QuotientGroup.leftRel (H.subgroupOf L) x y ↔
        QuotientGroup.leftRel (H.subgroupOf (H ⊔ L)) (ι x) (ι y) := fun x y ↦ by
    simp only [QuotientGroup.leftRel_apply, mem_subgroupOf]
    rfl
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.map' ι fun x y ↦ (key x y).mp)
    ⟨?_, ?_⟩)).symm
  · simp_rw [← Quotient.eq''] at key
    exact Quotient.ind' fun x ↦ Quotient.ind' fun y ↦ (key x y).mpr
  · refine Quotient.ind' fun ⟨z, hz⟩ ↦ ?_
    rw [sup_comm, ← SetLike.mem_coe, normal_mul L H] at hz
    rcases hz with ⟨l, hl, h, hh, rfl⟩
    refine ⟨Quotient.mk'' ⟨l, hl⟩, ?_⟩
    rw [Quotient.map'_mk'', Quotient.eq'', QuotientGroup.leftRel_apply]
    change l⁻¹ * (l * h) ∈ H
    simpa using hh

/-- If `L` is normal and `H ⊔ L = ⊤`, then `H.relIndex L = H.index`. -/
theorem relIndex_eq_index_of_sup_eq_top {H L : Subgroup G} [L.Normal] (h : H ⊔ L = ⊤) :
    H.relIndex L = H.index := by
  rw [← relIndex_sup_of_normal_right H L, h, relIndex_top_right]

/-- If `M` is maximal and `L` is normal with `¬ L ≤ M`, then `M.relIndex L = M.index`. -/
theorem relIndex_eq_index_of_isCoatom_of_not_le {M L : Subgroup G} [L.Normal] (hM : IsCoatom M)
    (hLM : ¬ L ≤ M) : M.relIndex L = M.index :=
  relIndex_eq_index_of_sup_eq_top <|
    hM.2 (M ⊔ L) (lt_of_le_of_ne le_sup_left fun heq ↦ hLM (le_sup_right.trans heq.symm.le))

/-- If `H` is second maximal, `X ∈ maximalOvergroups G H`, and `N` is normal with `N ≤ X` and
`¬ N ≤ H`, then `H.relIndex X = H.relIndex N`. -/
theorem IsSecondMaximal.relIndex_eq_relIndex_of_mem_maximalOvergroups {H X N : Subgroup G}
    [N.Normal] (hH : H.IsSecondMaximal) (hX : X ∈ maximalOvergroups G H) (hNX : N ≤ X)
    (hNH : ¬ N ≤ H) : H.relIndex X = H.relIndex N := by
  rw [hH.eq_sup_of_mem_maximalOvergroups hX hNX hNH, relIndex_sup_of_normal_right]

/-- Under the hypotheses of `IsSecondMaximal.relIndex_eq_relIndex_of_mem_maximalOvergroups`,
`H.relIndex X` is a prime power iff `H.relIndex N` is a prime power. -/
theorem IsSecondMaximal.isPrimePow_relIndex_iff_of_mem_maximalOvergroups {H X N : Subgroup G}
    [N.Normal] (hH : H.IsSecondMaximal) (hX : X ∈ maximalOvergroups G H) (hNX : N ≤ X)
    (hNH : ¬ N ≤ H) : IsPrimePow (H.relIndex X) ↔ IsPrimePow (H.relIndex N) := by
  rw [hH.relIndex_eq_relIndex_of_mem_maximalOvergroups hX hNX hNH]

/-- Every proper subgroup `K` of a finite group `L` of prime-power index `p ^ a` is contained in a
maximal subgroup `L₁` of `L` of index `p ^ a₁` with `1 ≤ a₁ ≤ a`. -/
theorem exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow
    {L : Type*} [Group L] [Finite L] {K : Subgroup L} (hK : K ≠ ⊤)
    {p a : ℕ} (hp : p.Prime) (hind : K.index = p ^ a) :
    ∃ (L₁ : Subgroup L) (a₁ : ℕ), IsCoatom L₁ ∧ K ≤ L₁ ∧ 1 ≤ a₁ ∧ a₁ ≤ a ∧ L₁.index = p ^ a₁ := by
  obtain ⟨L₁, hL₁, hKL₁⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK
  obtain ⟨a₁, ha₁_le, hL₁_ind⟩ := (Nat.dvd_prime_pow hp).mp (hind ▸ index_dvd_of_le hKL₁)
  have hgt : 1 < L₁.index := one_lt_index_of_ne_top hL₁.1
  have ha₁_pos : 1 ≤ a₁ := by
    by_contra h0
    have ha₁0 : a₁ = 0 := by omega
    rw [ha₁0, pow_zero] at hL₁_ind
    omega
  exact ⟨L₁, a₁, hL₁, hKL₁, ha₁_pos, ha₁_le, hL₁_ind⟩

private lemma normal_range_mulSingle {ι A : Type*} [DecidableEq ι] [Group A] (i : ι) :
    (MonoidHom.mulSingle (fun _ : ι ↦ A) i).range.Normal where
  conj_mem _ := by
    rintro ⟨a, rfl⟩ g
    refine ⟨g i * a * (g i)⁻¹, funext fun j ↦ ?_⟩
    simp only [MonoidHom.mulSingle_apply, Pi.mul_apply, Pi.inv_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.mulSingle_eq_of_ne hji]

private lemma iSup_range_mulSingle_eq_top (ι A : Type*) [Finite ι] [DecidableEq ι] [Group A] :
    (⨆ i : ι, (MonoidHom.mulSingle (fun _ : ι ↦ A) i).range) = ⊤ := by
  cases nonempty_fintype ι
  rw [eq_top_iff]
  intro f _
  let S : Subgroup (ι → A) := ⨆ i : ι, (MonoidHom.mulSingle (fun _ : ι ↦ A) i).range
  suffices ∀ (s : Finset ι) (g : ι → A), (∀ j ∉ s, g j = 1) → g ∈ S from
    this Finset.univ f fun j hj ↦ absurd (Finset.mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    exact (funext fun j ↦ hg j (by simp) : g = 1) ▸ S.one_mem
  | @insert a s _ ih =>
    intro g hg
    let u : ι → A := MonoidHom.mulSingle (fun _ : ι ↦ A) a (g a)
    have hu : u ∈ S :=
      le_iSup (fun i : ι ↦ (MonoidHom.mulSingle (fun _ : ι ↦ A) i).range) a ⟨g a, rfl⟩
    have hinv : u⁻¹ * g ∈ S := by
      refine ih _ fun j hj ↦ ?_
      simp only [u, Pi.mul_apply, Pi.inv_apply, MonoidHom.mulSingle_apply]
      by_cases hja : j = a
      · subst hja; simp
      · rw [Pi.mulSingle_eq_of_ne hja, hg j (by simp [hja, hj]), inv_one, mul_one]
    simpa [u] using S.mul_mem hu hinv

/-- If `L ≃* (ι → A)` for finite `ι` and `A`, and `L` has a maximal subgroup `L₁` of prime-power
index `p ^ a₁`, then `A` has a maximal subgroup `B₁` of index `p ^ a₂` with `1 ≤ a₂ ≤ a₁`. -/
theorem exists_isCoatom_index_eq_prime_pow_of_mulEquiv_pi
    {L ι A : Type*} [Group L] [Finite ι] [Group A] [Finite A]
    (e : L ≃* (ι → A)) {L₁ : Subgroup L} (hL₁ : IsCoatom L₁)
    {p a₁ : ℕ} (hp : p.Prime) (hind : L₁.index = p ^ a₁) :
    ∃ (B₁ : Subgroup A) (a₂ : ℕ), IsCoatom B₁ ∧ 1 ≤ a₂ ∧ a₂ ≤ a₁ ∧ B₁.index = p ^ a₂ := by
  classical
  let L₁' : Subgroup (ι → A) := L₁.map (e : L →* (ι → A))
  have hL₁' : IsCoatom L₁' := (isCoatom_map_equiv e).mpr hL₁
  have hind' : L₁'.index = p ^ a₁ := by rw [index_map_equiv, hind]
  have hnot_top : ¬ (⨆ i : ι, (MonoidHom.mulSingle (fun _ : ι ↦ A) i).range) ≤ L₁' := by
    rw [iSup_range_mulSingle_eq_top]
    exact fun hle ↦ hL₁'.1 (top_unique hle)
  rw [iSup_le_iff, not_forall] at hnot_top
  obtain ⟨i, hi⟩ := hnot_top
  let φ : A →* (ι → A) := MonoidHom.mulSingle (fun _ : ι ↦ A) i
  have _ : φ.range.Normal := normal_range_mulSingle i
  have hrel : L₁'.relIndex φ.range = p ^ a₁ := by
    rw [relIndex_eq_index_of_isCoatom_of_not_le hL₁' hi, hind']
  let K₁ : Subgroup A := L₁'.comap φ
  have hK₁_ind : K₁.index = p ^ a₁ := by rw [index_comap, hrel]
  have hK₁_ne : K₁ ≠ ⊤ := fun htop ↦ hi fun _ ⟨a, ha⟩ ↦ ha ▸ (htop ▸ mem_top a : a ∈ K₁)
  obtain ⟨B₁, a₂, hB₁, _, ha₂_pos, ha₂_le, hB₁_ind⟩ :=
    exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow hK₁_ne hp hK₁_ind
  exact ⟨B₁, a₂, hB₁, ha₂_pos, ha₂_le, hB₁_ind⟩

end Subgroup

namespace Group

/-- Textbook hypothesis predicate for Guralnick's classification (1983): if a finite simple group
`A` admits maximal subgroups of two distinct prime-power indices `q₁ ^ a₁` and `q₂ ^ a₂`
(`q₁ ≠ q₂`, `a₁, a₂ ≥ 1`), then `A` is abelian or isomorphic to `PSL(2, 7)`. -/
def GuralnickTwoPrimePowerIndex (A : Type*) [Group A] : Prop :=
  Finite A → IsSimpleGroup A →
    ∀ ⦃q₁ q₂ a₁ a₂ : ℕ⦄, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ a₁ → 1 ≤ a₂ →
      (∃ B₁ : Subgroup A, IsCoatom B₁ ∧ B₁.index = q₁ ^ a₁) →
      (∃ B₂ : Subgroup A, IsCoatom B₂ ∧ B₂.index = q₂ ^ a₂) →
      IsMulCommutative A ∨ Nonempty (A ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))

/-- Definitional unfolding of `Group.GuralnickTwoPrimePowerIndex`. -/
theorem guralnickTwoPrimePowerIndex_def (A : Type*) [Group A] :
    GuralnickTwoPrimePowerIndex A =
      (Finite A → IsSimpleGroup A →
        ∀ ⦃q₁ q₂ a₁ a₂ : ℕ⦄, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ a₁ → 1 ≤ a₂ →
          (∃ B₁ : Subgroup A, IsCoatom B₁ ∧ B₁.index = q₁ ^ a₁) →
          (∃ B₂ : Subgroup A, IsCoatom B₂ ∧ B₂.index = q₂ ^ a₂) →
          IsMulCommutative A ∨
            Nonempty (A ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) :=
  rfl

@[simp, grind =]
theorem guralnickTwoPrimePowerIndex_iff {A : Type*} [Group A] :
    GuralnickTwoPrimePowerIndex A ↔
      (Finite A → IsSimpleGroup A →
        ∀ ⦃q₁ q₂ a₁ a₂ : ℕ⦄, q₁.Prime → q₂.Prime → q₁ ≠ q₂ → 1 ≤ a₁ → 1 ≤ a₂ →
          (∃ B₁ : Subgroup A, IsCoatom B₁ ∧ B₁.index = q₁ ^ a₁) →
          (∃ B₂ : Subgroup A, IsCoatom B₂ ∧ B₂.index = q₂ ^ a₂) →
          IsMulCommutative A ∨
            Nonempty (A ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) :=
  Iff.rfl

/-- Every commutative group unconditionally satisfies `Group.GuralnickTwoPrimePowerIndex`. -/
theorem guralnickTwoPrimePowerIndex_of_isMulCommutative {A : Type*} [Group A]
    [IsMulCommutative A] : GuralnickTwoPrimePowerIndex A :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ Or.inl inferInstance

/-- `Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)` unconditionally satisfies
`Group.GuralnickTwoPrimePowerIndex`. -/
theorem guralnickTwoPrimePowerIndex_psl2_seven :
    GuralnickTwoPrimePowerIndex (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ Or.inr ⟨MulEquiv.refl _⟩

end Group

namespace Subgroup

/-- **Minimal-normal Guralnick bridge**: if a minimal normal subgroup `L` of a finite group `G`
admits two proper subgroups `H₁, H₂ < L` of prime-power indices `q₁ ^ a₁` and `q₂ ^ a₂` for
distinct primes `q₁ ≠ q₂`, then conditional on `Group.GuralnickTwoPrimePowerIndex`, either `L` is
commutative or `L ≃* (Fin n → PSL(2, 7))` for some `n > 0`. -/
theorem isMulCommutative_or_exists_finPi_psl2_seven_of_isMinimalNormal.{u}
    {G : Type u} [Group G] [Finite G] {L H₁ H₂ : Subgroup G}
    (hL : PaperLib.Subgroup.IsMinimalNormal L) (hH₁ : H₁ < L) (hH₂ : H₂ < L)
    {q₁ q₂ a₁ a₂ : ℕ} (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂)
    (hidx₁ : H₁.relIndex L = q₁ ^ a₁) (hidx₂ : H₂.relIndex L = q₂ ^ a₂)
    (hGuralnick : ∀ (A : Type u) [Group A], Group.GuralnickTwoPrimePowerIndex A) :
    IsMulCommutative L ∨
      ∃ n : ℕ, 0 < n ∧
        Nonempty (L ≃* (Fin n → Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7))) := by
  by_cases hcomm : IsMulCommutative L
  · exact Or.inl hcomm
  · obtain ⟨n, T, hn, hTsimple, ⟨e⟩⟩ :=
      exists_isNonabelianSimple_finPi_of_isMinimalNormal hL hcomm
    have hK₁ne : H₁.subgroupOf L ≠ ⊤ := fun htop ↦
      hH₁.ne (le_antisymm hH₁.le (subgroupOf_eq_top.mp htop))
    have hK₂ne : H₂.subgroupOf L ≠ ⊤ := fun htop ↦
      hH₂.ne (le_antisymm hH₂.le (subgroupOf_eq_top.mp htop))
    obtain ⟨L₁, b₁, hL₁, _, _, _, hL₁_ind⟩ :=
      exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow hK₁ne hq₁ hidx₁
    obtain ⟨L₂, b₂, hL₂, _, _, _, hL₂_ind⟩ :=
      exists_isCoatom_le_and_index_eq_prime_pow_of_index_eq_prime_pow hK₂ne hq₂ hidx₂
    obtain ⟨B₁, c₁, hB₁, hc₁_pos, _, hB₁_ind⟩ :=
      exists_isCoatom_index_eq_prime_pow_of_mulEquiv_pi e hL₁ hq₁ hL₁_ind
    obtain ⟨B₂, c₂, hB₂, hc₂_pos, _, hB₂_ind⟩ :=
      exists_isCoatom_index_eq_prime_pow_of_mulEquiv_pi e hL₂ hq₂ hL₂_ind
    have hres := hGuralnick ↥T inferInstance hTsimple.toIsSimpleGroup
      hq₁ hq₂ hne hc₁_pos hc₂_pos ⟨B₁, hB₁, hB₁_ind⟩ ⟨B₂, hB₂, hB₂_ind⟩
    rcases hres with hTcomm | ⟨⟨eT⟩⟩
    · exact absurd hTcomm hTsimple.not_isMulCommutative
    · exact Or.inr ⟨n, by omega, ⟨e.trans (MulEquiv.piCongrRight fun _ ↦ eT)⟩⟩

end Subgroup

end PrimePowerIndexAndGuralnick

/-! ### Concrete `[Nontrivial]` witnesses -/

section ConcreteWitnesses

namespace Subgroup

private theorem bot_covBy_of_isCoatom_dihedralGroup_two {N : Subgroup (DihedralGroup 2)}
    (hN : IsCoatom N) : (⊥ : Subgroup (DihedralGroup 2)) ⋖ N := by
  have hcardG : Nat.card (DihedralGroup 2) = 4 := by simp
  have hdvd : Nat.card N ∣ 4 := hcardG ▸ card_subgroup_dvd_card N
  have hlt : Nat.card N < 4 := by
    have hlt' := card_lt_of_lt (lt_top_iff_ne_top.mpr hN.1)
    rwa [card_top, hcardG] at hlt'
  have hgt : 1 < Nat.card N := by
    by_contra hle
    push Not at hle
    have hprime : (Nat.card (DihedralGroup 2)).Prime :=
      isCoatom_bot_iff_card_prime.mp (eq_bot_of_card_le N hle ▸ hN)
    rw [hcardG] at hprime
    exact absurd hprime (by decide)
  have hN_card : Nat.card N = 2 := by interval_cases Nat.card N <;> simp_all
  rw [covBy_iff_le_and_isCoatom_subgroupOf]
  refine ⟨bot_le, ?_⟩
  rw [bot_subgroupOf, isCoatom_bot_iff_card_prime, hN_card]
  exact Nat.prime_two

/-- Authentic `[Nontrivial]` positive witness: in `DihedralGroup 2`, `⊥` is strictly second maximal.
-/
theorem bot_isStrictlySecondMaximal_dihedralGroup_two :
    (⊥ : Subgroup (DihedralGroup 2)).IsStrictlySecondMaximal := by
  obtain ⟨M, hM, _⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Subgroup (DihedralGroup 2))).resolve_left bot_ne_top
  exact ⟨⟨M, hM, bot_covBy_of_isCoatom_dihedralGroup_two hM⟩,
    fun _ hN _ ↦ bot_covBy_of_isCoatom_dihedralGroup_two hN⟩

/-- Authentic `[Nontrivial]` positive witness: in `DihedralGroup 2`, `⊥` is second maximal. -/
theorem bot_isSecondMaximal_dihedralGroup_two :
    (⊥ : Subgroup (DihedralGroup 2)).IsSecondMaximal :=
  bot_isStrictlySecondMaximal_dihedralGroup_two.isSecondMaximal

/-- Authentic `[Nontrivial]` positive witness: `DihedralGroup 2` satisfies
`HasSecondMaximalCoreIncrease`. -/
theorem hasSecondMaximalCoreIncrease_dihedralGroup_two :
    HasSecondMaximalCoreIncrease (DihedralGroup 2) := by
  have _ : IsMulCommutative (DihedralGroup 2) := .of_comm fun a b ↦ by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;> decide
  exact HasSecondMaximalCoreIncrease.of_isSolvable

/-- Authentic `[Nontrivial]` negative witness: `alternatingGroup (Fin 5)` does not satisfy
`HasStrictlySecondMaximalCoreIncrease`. -/
theorem not_hasStrictlySecondMaximalCoreIncrease_alternatingGroup_fin_five :
    ¬ HasStrictlySecondMaximalCoreIncrease (alternatingGroup (Fin 5)) := by
  intro h
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have hsolv : Group.IsSolvable (alternatingGroup (Fin 5)) :=
    IsSimpleGroup.isSolvable_of_hasStrictlySecondMaximalCoreIncrease h
  have hquot : Group.IsSolvable (Equiv.Perm (Fin 5) ⧸ alternatingGroup (Fin 5)) :=
    Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective Equiv.Perm.sign)
  exact Equiv.Perm.not_isSolvable_fin_5 <|
    Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype
      (QuotientGroup.mk' (alternatingGroup (Fin 5)))
      (by rw [QuotientGroup.ker_mk', range_subtype])

/-- Authentic `[Nontrivial]` negative witness: `alternatingGroup (Fin 5)` does not satisfy
`HasSecondMaximalCoreIncrease`. -/
theorem not_hasSecondMaximalCoreIncrease_alternatingGroup_fin_five :
    ¬ HasSecondMaximalCoreIncrease (alternatingGroup (Fin 5)) :=
  fun h ↦ not_hasStrictlySecondMaximalCoreIncrease_alternatingGroup_fin_five
    h.hasStrictlySecondMaximalCoreIncrease

end Subgroup

end ConcreteWitnesses

module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.FilterBasis

/-!
# Filtered Finite-Index Subgroup Families and Subgroup-Basis Topologies

This module develops the foundational theory of filtered-from-below families of finite-index
subgroups on abelian groups, cofinality of subgroup families, and subgroup-basis group topologies
(following Bourbaki, *General Topology*, Chapter III, §1, and Ribes–Zalesskii, *Profinite Groups*,
2nd ed., Springer, 2010, §§1.1 and 3.1):

1. **Filtered finite-index subgroup families and cofinality (`AddSubgroup`)**:
   `AddSubgroup.IsFilteredFiniteIndex` (nonempty downward-directed families of finite-index
   subgroups, with finite-subset lower bounds `exists_le_finset` and `exists_le_biInf`) and
   `AddSubgroup.IsCofinalIn` (reflexivity, transitivity, preservation of `IsFilteredFiniteIndex`,
   and preservation of intersections `iInf_eq`).
2. **Subgroup-basis topologies (`AddSubgroup.profiniteTopology`)**:
   Defined unconditionally for any `𝒩 : Set (AddSubgroup G)` via `AddGroupFilterBasis` on finite
   intersections (`AddSubgroup.profiniteFilterBasis`), so `isTopologicalAddGroup_profiniteTopology`
   and the Hausdorff criterion `t2Space_profiniteTopology_iff` hold without side conditions. Under
   `IsFilteredFiniteIndex 𝒩`, `𝒩` itself forms a neighborhood basis of `0`
   (`nhds_zero_hasBasis_profiniteTopology`), yielding the coset open-set criteria
   (`isOpen_profiniteTopology_iff`, `isOpen_profiniteTopology_iff_vadd`), the open-subgroup
   criterion (`isOpen_addSubgroup_profiniteTopology_iff`), clopenness of members of `𝒩`, cofinality
   invariance (`profiniteTopology_eq_of_isCofinalIn`), and the indiscrete and discrete boundary
   specializations (`profiniteTopology_singleton_top`, `profiniteTopology_singleton_bot`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `AddSubgroup.IsFilteredFiniteIndex`, `AddSubgroup.IsFilteredFiniteIndex.exists_le_finset`,
  `AddSubgroup.IsFilteredFiniteIndex.exists_le_biInf`,
  `AddSubgroup.isFilteredFiniteIndex_singleton_top`
* `AddSubgroup.IsCofinalIn`, `AddSubgroup.IsCofinalIn.refl`, `AddSubgroup.IsCofinalIn.trans`,
  `AddSubgroup.IsCofinalIn.isFilteredFiniteIndex`, `AddSubgroup.IsCofinalIn.iInf_eq`
* `AddSubgroup.profiniteFilterBasis`, `AddSubgroup.profiniteTopology`,
  `AddSubgroup.isTopologicalAddGroup_profiniteTopology`,
  `AddSubgroup.nhds_zero_hasBasis_profiniteTopology`, `AddSubgroup.nhds_hasBasis_profiniteTopology`,
  `AddSubgroup.isOpen_profiniteTopology_iff`, `AddSubgroup.isOpen_profiniteTopology_iff_vadd`,
  `AddSubgroup.isOpen_addSubgroup_profiniteTopology_iff`,
  `AddSubgroup.isOpen_of_mem_profiniteTopology`, `AddSubgroup.isClosed_of_mem_profiniteTopology`,
  `AddSubgroup.t2Space_profiniteTopology_iff`,
  `AddSubgroup.profiniteTopology_eq_of_isCofinalIn`,
  `AddSubgroup.profiniteTopology_singleton_top`, `AddSubgroup.profiniteTopology_singleton_bot`
-/

public section

open scoped Pointwise

namespace AddSubgroup

section FilteredAndCofinal

variable {G : Type*} [AddCommGroup G]

/-- A family `𝒩` of additive subgroups of an abelian group `G` is a *filtered-from-below family of
finite-index subgroups* if `𝒩` is nonempty, every member of `𝒩` has finite index in `G`, and any
two members of `𝒩` contain a common member of `𝒩` in their intersection. -/
def IsFilteredFiniteIndex (𝒩 : Set (AddSubgroup G)) : Prop :=
  𝒩.Nonempty ∧ (∀ N ∈ 𝒩, N.FiniteIndex) ∧
    ∀ ⦃N₁⦄, N₁ ∈ 𝒩 → ∀ ⦃N₂⦄, N₂ ∈ 𝒩 → ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂

/-- Definitional unfolding of `AddSubgroup.IsFilteredFiniteIndex`. -/
theorem isFilteredFiniteIndex_def (𝒩 : Set (AddSubgroup G)) :
    IsFilteredFiniteIndex 𝒩 =
      (𝒩.Nonempty ∧ (∀ N ∈ 𝒩, N.FiniteIndex) ∧
        ∀ ⦃N₁⦄, N₁ ∈ 𝒩 → ∀ ⦃N₂⦄, N₂ ∈ 𝒩 → ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂) := by rfl

@[simp, grind =]
theorem isFilteredFiniteIndex_iff {𝒩 : Set (AddSubgroup G)} :
    IsFilteredFiniteIndex 𝒩 ↔
      𝒩.Nonempty ∧ (∀ N ∈ 𝒩, N.FiniteIndex) ∧
        ∀ ⦃N₁⦄, N₁ ∈ 𝒩 → ∀ ⦃N₂⦄, N₂ ∈ 𝒩 → ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂ := Iff.rfl

/-- A filtered finite-index family of additive subgroups is nonempty. -/
theorem IsFilteredFiniteIndex.nonempty {𝒩 : Set (AddSubgroup G)}
    (h : IsFilteredFiniteIndex 𝒩) : 𝒩.Nonempty := h.1

/-- Every member of a filtered finite-index family has finite index in `G`. -/
theorem IsFilteredFiniteIndex.finiteIndex {𝒩 : Set (AddSubgroup G)}
    (h : IsFilteredFiniteIndex 𝒩) {N : AddSubgroup G} (hN : N ∈ 𝒩) : N.FiniteIndex :=
  h.2.1 N hN

/-- Any two members of a filtered finite-index family admit a common lower bound in the family. -/
theorem IsFilteredFiniteIndex.directed {𝒩 : Set (AddSubgroup G)}
    (h : IsFilteredFiniteIndex 𝒩) {N₁ N₂ : AddSubgroup G} (h₁ : N₁ ∈ 𝒩) (h₂ : N₂ ∈ 𝒩) :
    ∃ N₃ ∈ 𝒩, N₃ ≤ N₁ ⊓ N₂ :=
  h.2.2 h₁ h₂

/-- Every finite subset `s` of a filtered finite-index family `𝒩` admits a member `M ∈ 𝒩`
contained in every subgroup belonging to `s`. -/
theorem IsFilteredFiniteIndex.exists_le_finset {𝒩 : Set (AddSubgroup G)}
    (h : IsFilteredFiniteIndex 𝒩) (s : Finset (AddSubgroup G))
    (hs : (↑s : Set (AddSubgroup G)) ⊆ 𝒩) :
    ∃ M ∈ 𝒩, ∀ N ∈ s, M ≤ N := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨M, hM⟩ := h.nonempty
    exact ⟨M, hM, by simp⟩
  | insert N₀ s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    obtain ⟨M₁, hM₁, hle₁⟩ := ih hs.2
    obtain ⟨M₂, hM₂, hle₂⟩ := h.directed hs.1 hM₁
    refine ⟨M₂, hM₂, ?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨hle₂.trans inf_le_left, fun N hN ↦ (hle₂.trans inf_le_right).trans (hle₁ N hN)⟩

/-- Every finite subset `s` of a filtered finite-index family `𝒩` has its intersection bounded
below by some member `M ∈ 𝒩`. -/
theorem IsFilteredFiniteIndex.exists_le_biInf {𝒩 : Set (AddSubgroup G)}
    (h : IsFilteredFiniteIndex 𝒩) (s : Finset (AddSubgroup G))
    (hs : (↑s : Set (AddSubgroup G)) ⊆ 𝒩) :
    ∃ M ∈ 𝒩, M ≤ ⨅ N ∈ s, N := by
  obtain ⟨M, hM, hle⟩ := h.exists_le_finset s hs
  exact ⟨M, hM, le_iInf₂ hle⟩

/-- The singleton `{⊤}` is a filtered finite-index subgroup family on any abelian group `G`. -/
theorem isFilteredFiniteIndex_singleton_top :
    IsFilteredFiniteIndex ({⊤} : Set (AddSubgroup G)) :=
  ⟨⟨⊤, rfl⟩, by rintro _ rfl; infer_instance, by rintro _ rfl _ rfl; exact ⟨⊤, rfl, by simp⟩⟩

/-- A family `ℳ` of additive subgroups of `G` is *cofinal in* `𝒩` if `ℳ ⊆ 𝒩` and every `N ∈ 𝒩`
contains some `M ∈ ℳ` (so `N` precedes `M` in the reverse-inclusion order). -/
def IsCofinalIn (ℳ 𝒩 : Set (AddSubgroup G)) : Prop :=
  ℳ ⊆ 𝒩 ∧ ∀ ⦃N⦄, N ∈ 𝒩 → ∃ M ∈ ℳ, M ≤ N

/-- Definitional unfolding of `AddSubgroup.IsCofinalIn`. -/
theorem isCofinalIn_def (ℳ 𝒩 : Set (AddSubgroup G)) :
    IsCofinalIn ℳ 𝒩 = (ℳ ⊆ 𝒩 ∧ ∀ ⦃N⦄, N ∈ 𝒩 → ∃ M ∈ ℳ, M ≤ N) := by rfl

@[simp, grind =]
theorem isCofinalIn_iff {ℳ 𝒩 : Set (AddSubgroup G)} :
    IsCofinalIn ℳ 𝒩 ↔ ℳ ⊆ 𝒩 ∧ ∀ ⦃N⦄, N ∈ 𝒩 → ∃ M ∈ ℳ, M ≤ N := Iff.rfl

/-- If `ℳ` is cofinal in `𝒩`, then `ℳ ⊆ 𝒩`. -/
theorem IsCofinalIn.subset {ℳ 𝒩 : Set (AddSubgroup G)} (h : IsCofinalIn ℳ 𝒩) : ℳ ⊆ 𝒩 := h.1

/-- If `ℳ` is cofinal in `𝒩`, then every `N ∈ 𝒩` contains some `M ∈ ℳ`. -/
theorem IsCofinalIn.exists_le {ℳ 𝒩 : Set (AddSubgroup G)} (h : IsCofinalIn ℳ 𝒩)
    {N : AddSubgroup G} (hN : N ∈ 𝒩) : ∃ M ∈ ℳ, M ≤ N :=
  h.2 hN

/-- Cofinality of additive subgroup families is reflexive. -/
@[refl]
theorem IsCofinalIn.refl (𝒩 : Set (AddSubgroup G)) : IsCofinalIn 𝒩 𝒩 :=
  ⟨Set.Subset.rfl, fun N hN ↦ ⟨N, hN, le_rfl⟩⟩

/-- Cofinality of additive subgroup families is transitive. -/
theorem IsCofinalIn.trans {ℒ ℳ 𝒩 : Set (AddSubgroup G)}
    (h₁ : IsCofinalIn ℒ ℳ) (h₂ : IsCofinalIn ℳ 𝒩) : IsCofinalIn ℒ 𝒩 := by
  refine ⟨h₁.subset.trans h₂.subset, fun N hN ↦ ?_⟩
  obtain ⟨M, hM, hMN⟩ := h₂.exists_le hN
  obtain ⟨L, hL, hLM⟩ := h₁.exists_le hM
  exact ⟨L, hL, hLM.trans hMN⟩

/-- Any subfamily `ℳ` cofinal in a filtered finite-index family `𝒩` is itself a filtered
finite-index family. -/
theorem IsCofinalIn.isFilteredFiniteIndex {ℳ 𝒩 : Set (AddSubgroup G)}
    (hcof : IsCofinalIn ℳ 𝒩) (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    IsFilteredFiniteIndex ℳ := by
  refine ⟨?_, fun M hM ↦ h𝒩.finiteIndex (hcof.subset hM), fun M₁ h₁ M₂ h₂ ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := h𝒩.nonempty
    obtain ⟨M₀, hM₀, _⟩ := hcof.exists_le hN₀
    exact ⟨M₀, hM₀⟩
  · obtain ⟨N₃, hN₃, hle₃⟩ := h𝒩.directed (hcof.subset h₁) (hcof.subset h₂)
    obtain ⟨M₃, hM₃, hMN₃⟩ := hcof.exists_le hN₃
    exact ⟨M₃, hM₃, hMN₃.trans hle₃⟩

/-- Cofinal subgroup families have identical intersections in `AddSubgroup G`. -/
theorem IsCofinalIn.iInf_eq {ℳ 𝒩 : Set (AddSubgroup G)} (hcof : IsCofinalIn ℳ 𝒩) :
    (⨅ M ∈ ℳ, M : AddSubgroup G) = ⨅ N ∈ 𝒩, N := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun N hN ↦ ?_
    obtain ⟨M, hM, hMN⟩ := hcof.exists_le hN
    exact (biInf_le (fun K ↦ K) hM).trans hMN
  · exact le_iInf₂ fun M hM ↦ biInf_le (fun K ↦ K) (hcof.subset hM)

end FilteredAndCofinal

section ProfiniteTopology

variable {G : Type*} [AddCommGroup G]

/-- The additive group filter basis of finite intersections of subgroups from a collection
`𝒩 : Set (AddSubgroup G)`, with the empty intersection equal to `⊤ : AddSubgroup G`. -/
@[instance_reducible]
def profiniteFilterBasis (𝒩 : Set (AddSubgroup G)) : AddGroupFilterBasis G :=
  addGroupFilterBasisOfComm
    { ((⨅ N ∈ s, N : AddSubgroup G) : Set G) |
        (s : Finset (AddSubgroup G)) (_ : (↑s : Set (AddSubgroup G)) ⊆ 𝒩) }
    ⟨((⨅ N ∈ (∅ : Finset (AddSubgroup G)), N : AddSubgroup G) : Set G), ∅, by simp, rfl⟩
    (by
      classical
      rintro _ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, rfl⟩
      refine ⟨((⨅ N ∈ s₁ ∪ s₂, N : AddSubgroup G) : Set G),
        ⟨s₁ ∪ s₂, by rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂, rfl⟩, ?_⟩
      intro x hx
      rw [SetLike.mem_coe, AddSubgroup.mem_iInf] at hx
      refine ⟨?_, ?_⟩ <;> rw [SetLike.mem_coe, AddSubgroup.mem_iInf] <;> intro N <;>
        rw [AddSubgroup.mem_iInf] <;> intro hN
      · exact (AddSubgroup.mem_iInf.mp (hx N)) (Finset.mem_union_left s₂ hN)
      · exact (AddSubgroup.mem_iInf.mp (hx N)) (Finset.mem_union_right s₁ hN))
    (by rintro _ ⟨s, _, rfl⟩; exact zero_mem _)
    (by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨((⨅ N ∈ s, N : AddSubgroup G) : Set G), ⟨s, hs, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact add_mem hx hy)
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨((⨅ N ∈ s, N : AddSubgroup G) : Set G), ⟨s, hs, rfl⟩, fun _ hx ↦ neg_mem hx⟩)

/-- Definition of the underlying set family of `AddSubgroup.profiniteFilterBasis`. -/
theorem profiniteFilterBasis_sets_def (𝒩 : Set (AddSubgroup G)) :
    (profiniteFilterBasis 𝒩).sets =
      { ((⨅ N ∈ s, N : AddSubgroup G) : Set G) |
          (s : Finset (AddSubgroup G)) (_ : (↑s : Set (AddSubgroup G)) ⊆ 𝒩) } := by rfl

@[simp, grind =]
theorem mem_profiniteFilterBasis_iff {𝒩 : Set (AddSubgroup G)} {U : Set G} :
    U ∈ profiniteFilterBasis 𝒩 ↔
      ∃ (s : Finset (AddSubgroup G)) (_ : (↑s : Set (AddSubgroup G)) ⊆ 𝒩),
        ((⨅ N ∈ s, N : AddSubgroup G) : Set G) = U := Iff.rfl

/-- The subgroup-basis topology `τ_𝒩` on an abelian group `G` determined by a family
`𝒩 : Set (AddSubgroup G)`, constructed unconditionally via `AddSubgroup.profiniteFilterBasis`.
Kept as an explicit `def` so multiple subgroup families on the same carrier do not collide. -/
@[instance_reducible]
def profiniteTopology (𝒩 : Set (AddSubgroup G)) : TopologicalSpace G :=
  (profiniteFilterBasis 𝒩).topology

/-- Definitional unfolding of `AddSubgroup.profiniteTopology`. -/
theorem profiniteTopology_def (𝒩 : Set (AddSubgroup G)) :
    profiniteTopology 𝒩 = (profiniteFilterBasis 𝒩).topology := by rfl

/-- Equipped with `AddSubgroup.profiniteTopology 𝒩`, any abelian group `G` is unconditionally a
topological additive group. -/
theorem isTopologicalAddGroup_profiniteTopology (𝒩 : Set (AddSubgroup G)) :
    @IsTopologicalAddGroup G (profiniteTopology 𝒩) _ :=
  (profiniteFilterBasis 𝒩).isTopologicalAddGroup

/-- Every subgroup `N ∈ 𝒩` is open in `AddSubgroup.profiniteTopology 𝒩`. -/
theorem isOpen_of_mem_profiniteTopology {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G}
    (hN : N ∈ 𝒩) : @IsOpen G (profiniteTopology 𝒩) (N : Set G) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  have : IsTopologicalAddGroup G := isTopologicalAddGroup_profiniteTopology 𝒩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [← map_add_left_nhds_zero x]
  have h0 : (N : Set G) ∈ nhds (0 : G) :=
    (profiniteFilterBasis 𝒩).mem_nhds_zero ⟨{N}, by simpa using hN, by simp⟩
  exact Filter.mem_of_superset (Filter.image_mem_map h0)
    (by rintro _ ⟨y, hy, rfl⟩; exact add_mem hx hy)

/-- Every open additive subgroup of `(G, profiniteTopology 𝒩)` is also closed. -/
theorem isClosed_of_isOpen_addSubgroup_profiniteTopology {𝒩 : Set (AddSubgroup G)}
    {H : AddSubgroup G} (hH : @IsOpen G (profiniteTopology 𝒩) (H : Set G)) :
    @IsClosed G (profiniteTopology 𝒩) (H : Set G) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  have : IsTopologicalAddGroup G := isTopologicalAddGroup_profiniteTopology 𝒩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hpre : IsOpen ((fun z : G ↦ z - x) ⁻¹' (H : Set G)) :=
    hH.preimage (continuous_id.sub continuous_const)
  refine Filter.mem_of_superset
    (hpre.mem_nhds (by change x - x ∈ H; rw [sub_self]; exact zero_mem H))
    fun z hz hzH ↦ hx (by have hsub := sub_mem hzH hz; rwa [sub_sub_cancel] at hsub)

/-- Every subgroup `N ∈ 𝒩` is closed in `AddSubgroup.profiniteTopology 𝒩`. -/
theorem isClosed_of_mem_profiniteTopology {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G}
    (hN : N ∈ 𝒩) : @IsClosed G (profiniteTopology 𝒩) (N : Set G) :=
  isClosed_of_isOpen_addSubgroup_profiniteTopology (isOpen_of_mem_profiniteTopology hN)

/-- For every `N ∈ 𝒩`, the quotient homomorphism `G →+ G ⧸ N` onto the discrete quotient `G ⧸ N` is
continuous with respect to `AddSubgroup.profiniteTopology 𝒩`. -/
theorem continuous_quotientAddGroup_mk_of_mem_profiniteTopology {𝒩 : Set (AddSubgroup G)}
    {N : AddSubgroup G} (hN : N ∈ 𝒩) [TopologicalSpace (G ⧸ N)] [DiscreteTopology (G ⧸ N)] :
    @Continuous G (G ⧸ N) (profiniteTopology 𝒩) _ (QuotientAddGroup.mk' N) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  have : IsTopologicalAddGroup G := isTopologicalAddGroup_profiniteTopology 𝒩
  rw [continuous_discrete_rng]
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective N y
  have hpre : QuotientAddGroup.mk' N ⁻¹' {QuotientAddGroup.mk' N x} =
      (fun z : G ↦ z - x) ⁻¹' (N : Set G) := by
    ext z; simp [QuotientAddGroup.eq, neg_add_eq_sub, eq_comm]
  rw [hpre]
  exact (isOpen_of_mem_profiniteTopology hN).preimage (continuous_id.sub continuous_const)

/-- The subgroup-basis topology `profiniteTopology 𝒩` is Hausdorff if and only if the intersection
of all subgroups in `𝒩` is trivial. -/
@[simp]
theorem t2Space_profiniteTopology_iff {𝒩 : Set (AddSubgroup G)} :
    @T2Space G (profiniteTopology 𝒩) ↔ (⨅ N ∈ 𝒩, N : AddSubgroup G) = ⊥ := by
  rw [@AddGroupFilterBasis.t2Space_iff G _ (profiniteTopology 𝒩) (profiniteFilterBasis 𝒩)
      (profiniteTopology_def 𝒩)]
  have hsInter : ⋂₀ (profiniteFilterBasis 𝒩).sets = ((⨅ N ∈ 𝒩, N : AddSubgroup G) : Set G) := by
    ext x
    simp only [Set.mem_sInter, profiniteFilterBasis_sets_def, Set.mem_ofPred_eq,
      forall_exists_index, SetLike.mem_coe, AddSubgroup.mem_iInf]
    refine ⟨fun hx N hN ↦ SetLike.mem_coe.mp (hx (N : Set G) {N} (by simpa using hN) (by simp)),
      ?_⟩
    rintro hx U s hs rfl
    rw [SetLike.mem_coe, AddSubgroup.mem_iInf]
    intro N; rw [AddSubgroup.mem_iInf]; exact fun hNs ↦ hx N (hs hNs)
  rw [hsInter]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  ext x; rw [AddSubgroup.mem_bot, ← Set.mem_singleton_iff, ← h, SetLike.mem_coe]

/-- When `𝒩` is a filtered finite-index family of additive subgroups of `G`, the neighborhood
filter of `0` in `profiniteTopology 𝒩` has `𝒩` itself as a basis. -/
theorem nhds_zero_hasBasis_profiniteTopology {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    Filter.HasBasis (@nhds G (profiniteTopology 𝒩) 0) (· ∈ 𝒩) (fun N ↦ (N : Set G)) := by
  refine Filter.HasBasis.to_hasBasis (profiniteFilterBasis 𝒩).nhds_zero_hasBasis ?_ ?_
  · rintro U ⟨s, hs, rfl⟩
    obtain ⟨M, hM, hle⟩ := h𝒩.exists_le_biInf s hs
    exact ⟨M, hM, hle⟩
  · intro N hN
    exact ⟨(N : Set G), ⟨{N}, by simpa using hN, by simp⟩, Set.Subset.rfl⟩

/-- When `𝒩` is a filtered finite-index family of additive subgroups of `G`, the neighborhood
filter of `x : G` in `profiniteTopology 𝒩` has the cosets `(x + ·) '' N` (`N ∈ 𝒩`) as a basis. -/
theorem nhds_hasBasis_profiniteTopology {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (x : G) :
    Filter.HasBasis (@nhds G (profiniteTopology 𝒩) x) (· ∈ 𝒩)
      (fun N ↦ (x + ·) '' (N : Set G)) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  have : IsTopologicalAddGroup G := isTopologicalAddGroup_profiniteTopology 𝒩
  rw [← map_add_left_nhds_zero x]
  exact (nhds_zero_hasBasis_profiniteTopology h𝒩).map (x + ·)

/-- Open-set criterion for `profiniteTopology 𝒩`: under `IsFilteredFiniteIndex 𝒩`, a subset
`U ⊆ G` is open if and only if every `x ∈ U` admits `N ∈ 𝒩` with `(x + ·) '' N ⊆ U`. -/
theorem isOpen_profiniteTopology_iff {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {U : Set G} :
    @IsOpen G (profiniteTopology 𝒩) U ↔
      ∀ x ∈ U, ∃ N ∈ 𝒩, (x + ·) '' (N : Set G) ⊆ U := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun x _ ↦ (nhds_hasBasis_profiniteTopology h𝒩 x).mem_iff

/-- Coset (`+ᵥ`) open-set criterion for `profiniteTopology 𝒩` under `IsFilteredFiniteIndex 𝒩`. -/
theorem isOpen_profiniteTopology_iff_vadd {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {U : Set G} :
    @IsOpen G (profiniteTopology 𝒩) U ↔
      ∀ x ∈ U, ∃ N ∈ 𝒩, x +ᵥ (N : Set G) ⊆ U := by
  rw [isOpen_profiniteTopology_iff h𝒩]
  rfl

/-- Open-subgroup criterion for `profiniteTopology 𝒩`: under `IsFilteredFiniteIndex 𝒩`, a subgroup
`H ≤ G` is open if and only if `H` contains some member `N ∈ 𝒩`. -/
theorem isOpen_addSubgroup_profiniteTopology_iff {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {H : AddSubgroup G} :
    @IsOpen G (profiniteTopology 𝒩) (H : Set G) ↔ ∃ N ∈ 𝒩, N ≤ H := by
  rw [isOpen_profiniteTopology_iff h𝒩]
  constructor
  · intro h
    obtain ⟨N, hN, hsub⟩ := h 0 (zero_mem H)
    refine ⟨N, hN, fun y hy ↦ ?_⟩
    exact hsub ⟨y, hy, zero_add y⟩
  · rintro ⟨N, hN, hNH⟩ x hx
    refine ⟨N, hN, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact add_mem hx (hNH hy)

/-- Every open subgroup of `(G, profiniteTopology 𝒩)` for a filtered finite-index family `𝒩` has
finite index in `G`. -/
theorem finiteIndex_of_isOpen_addSubgroup_profiniteTopology {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {H : AddSubgroup G}
    (hH : @IsOpen G (profiniteTopology 𝒩) (H : Set G)) : H.FiniteIndex := by
  obtain ⟨N, hN, hNH⟩ := (isOpen_addSubgroup_profiniteTopology_iff h𝒩).mp hH
  have : N.FiniteIndex := h𝒩.finiteIndex hN
  exact AddSubgroup.finiteIndex_of_le hNH

/-- Cofinality invariance of subgroup-basis topologies: if `ℳ` and `𝒩` are filtered finite-index
families of subgroups of `G` and `ℳ` is cofinal in `𝒩`, then `profiniteTopology ℳ` and
`profiniteTopology 𝒩` coincide. -/
theorem profiniteTopology_eq_of_isCofinalIn {ℳ 𝒩 : Set (AddSubgroup G)}
    (hℳ : IsFilteredFiniteIndex ℳ) (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (hcof : IsCofinalIn ℳ 𝒩) :
    profiniteTopology ℳ = profiniteTopology 𝒩 := by
  ext U
  rw [isOpen_profiniteTopology_iff hℳ, isOpen_profiniteTopology_iff h𝒩]
  constructor
  · intro h x hx
    obtain ⟨M, hM, hMU⟩ := h x hx
    exact ⟨M, hcof.subset hM, hMU⟩
  · intro h x hx
    obtain ⟨N, hN, hNU⟩ := h x hx
    obtain ⟨M, hM, hMN⟩ := hcof.exists_le hN
    exact ⟨M, hM, (Set.image_mono hMN).trans hNU⟩

/-- The subgroup-basis topology determined by the singleton `{⊤}` is the indiscrete topology `⊤`
on `G`. -/
theorem profiniteTopology_singleton_top :
    profiniteTopology ({⊤} : Set (AddSubgroup G)) = ⊤ := by
  ext U
  rw [isOpen_profiniteTopology_iff isFilteredFiniteIndex_singleton_top,
    TopologicalSpace.isOpen_top_iff]
  constructor
  · intro h
    rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Or.inl rfl
    · obtain ⟨N, hN, hNU⟩ := h x hx
      rw [Set.mem_singleton_iff] at hN
      subst hN
      refine Or.inr (Set.eq_univ_of_forall fun y ↦ hNU ⟨y - x, trivial, add_sub_cancel x y⟩)
  · rintro (rfl | rfl)
    · simp
    · intro x _
      exact ⟨⊤, rfl, Set.subset_univ _⟩

/-- The subgroup-basis topology determined by the singleton `{⊥}` is the discrete topology `⊥` on
`G`. -/
theorem profiniteTopology_singleton_bot :
    profiniteTopology ({⊥} : Set (AddSubgroup G)) = ⊥ := by
  let _ : TopologicalSpace G := profiniteTopology ({⊥} : Set (AddSubgroup G))
  have : IsTopologicalAddGroup G := isTopologicalAddGroup_profiniteTopology {⊥}
  have h0 : IsOpen ({(0 : G)} : Set G) := by
    simpa using isOpen_of_mem_profiniteTopology (Set.mem_singleton (⊥ : AddSubgroup G))
  refine eq_bot_of_singletons_open fun x ↦ ?_
  have hpre : ({x} : Set G) = (fun z : G ↦ z - x) ⁻¹' ({(0 : G)} : Set G) := by
    ext z; simp [sub_eq_zero]
  rw [hpre]
  exact h0.preimage (continuous_id.sub continuous_const)

end ProfiniteTopology

end AddSubgroup

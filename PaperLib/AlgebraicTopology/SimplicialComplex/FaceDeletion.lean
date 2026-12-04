module

public import PaperLib.AlgebraicTopology.SimplicialComplex.VertexDecomposable
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Facets, Face Deletions, and Provan--Billera Link--Deletion Identities

This module develops basic facet API (`PreAbstractSimplicialComplex.IsFacet`), face deletion
`PreAbstractSimplicialComplex.faceDeletion` (`K \ F`), the Provan--Billera link--deletion
commutation identities, the insertion characterization of shedding vertices, and link formulas
for simplices.

## Main declarations

- `PreAbstractSimplicialComplex.IsFacet`, `PreAbstractSimplicialComplex.isFacet_def`,
  `PreAbstractSimplicialComplex.isFacet_iff`, `PreAbstractSimplicialComplex.isFacet_iff_maximal`,
  `PreAbstractSimplicialComplex.IsFacet.mem`, `PreAbstractSimplicialComplex.IsFacet.nonempty`,
  `PreAbstractSimplicialComplex.IsFacet.eq_of_subset`,
  `PreAbstractSimplicialComplex.exists_isFacet_superset`,
  `PreAbstractSimplicialComplex.link_eq_bot_of_isFacet`,
  `PreAbstractSimplicialComplex.isFacet_simplex_iff`,
  `PreAbstractSimplicialComplex.not_isFacet_bot`.
- `PreAbstractSimplicialComplex.faceDeletion`, `PreAbstractSimplicialComplex.faceDeletion_def`,
  `PreAbstractSimplicialComplex.mem_faceDeletion`, `PreAbstractSimplicialComplex.faceDeletion_le`,
  `PreAbstractSimplicialComplex.faceDeletion_singleton_eq_deletion`,
  `PreAbstractSimplicialComplex.faceDeletion_link_comm`,
  `PreAbstractSimplicialComplex.deletion_singleton_link_comm`,
  `PreAbstractSimplicialComplex.link_link_comm`.
- `PreAbstractSimplicialComplex.isSheddingVertex_iff_isFacet`,
  `PreAbstractSimplicialComplex.isSheddingVertex_iff_insert_notMem`.
- `PreAbstractSimplicialComplex.isVertexDecomposable_simplex`,
  `PreAbstractSimplicialComplex.link_simplex_eq`.
-/

@[expose] public section

open Finset

namespace PreAbstractSimplicialComplex

/-! ### 1. Facets of simplicial precomplexes -/

section Facets

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {F F' σ V : Finset ι}

/-- A finite set `F` is a **facet** (maximal face) of `K` if `F ∈ K` and no face of `K` strictly
contains `F`. -/
def IsFacet (K : PreAbstractSimplicialComplex ι) (F : Finset ι) : Prop :=
  F ∈ K ∧ ∀ ⦃F' : Finset ι⦄, F' ∈ K → F ⊆ F' → F' = F

/-- Definitional characterization of `IsFacet K F`. -/
theorem isFacet_def (K : PreAbstractSimplicialComplex ι) (F : Finset ι) :
    IsFacet K F ↔ F ∈ K ∧ ∀ ⦃F' : Finset ι⦄, F' ∈ K → F ⊆ F' → F' = F :=
  Iff.rfl

/-- Explicit-quantifier characterization of `IsFacet K F`. -/
theorem isFacet_iff :
    IsFacet K F ↔ F ∈ K ∧ ∀ F' ∈ K, F ⊆ F' → F' = F :=
  Iff.rfl

/-- Equivalence between `IsFacet K F` and order-theoretic maximality `Maximal (· ∈ K) F`. -/
theorem isFacet_iff_maximal :
    IsFacet K F ↔ Maximal (· ∈ K) F := by
  refine ⟨fun ⟨hF, hmax⟩ => ⟨hF, fun F' hF' hFF' => (hmax hF' hFF').le⟩,
    fun ⟨hF, hmax⟩ => ⟨hF, fun F' hF' hFF' => Finset.Subset.antisymm (hmax hF' hFF') hFF'⟩⟩

/-- Every facet of `K` is a face of `K`. -/
theorem IsFacet.mem (h : IsFacet K F) : F ∈ K :=
  h.1

/-- Every facet of `K` is nonempty. -/
theorem IsFacet.nonempty (h : IsFacet K F) : F.Nonempty :=
  (K.isRelLowerSet_faces h.1).1

/-- Any face containing a facet `F` must equal `F`. -/
theorem IsFacet.eq_of_subset (h : IsFacet K F) (hF' : F' ∈ K) (hsub : F ⊆ F') : F' = F :=
  h.2 hF' hsub

/-- Every face of a finite simplicial precomplex is contained in some facet. -/
theorem exists_isFacet_superset (hfin : K.faces.Finite) (hσ : σ ∈ K) :
    ∃ F, IsFacet K F ∧ σ ⊆ F := by
  classical
  let S : Finset (Finset ι) := {F ∈ hfin.toFinset | σ ⊆ F}
  have hS : S.Nonempty := ⟨σ, Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hσ, Subset.rfl⟩⟩
  obtain ⟨F, hFS, hmax⟩ := Finset.exists_maximal hS
  obtain ⟨hFK_fin, hσF⟩ := Finset.mem_filter.mp hFS
  refine ⟨F, ⟨hfin.mem_toFinset.mp hFK_fin, fun F' hF' hFF' => ?_⟩, hσF⟩
  have hF'S : F' ∈ S := Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hF', hσF.trans hFF'⟩
  exact Finset.Subset.antisymm (hmax hF'S hFF') hFF'

/-- The link of a facet is the void complex `⊥`. -/
theorem link_eq_bot_of_isFacet [DecidableEq ι] (h : IsFacet K F) : link K F = ⊥ := by
  refine eq_bot_iff.mpr fun ρ hρ => ?_
  obtain ⟨hne, hdis, hρF⟩ := mem_link_nonempty.mp hρ
  have heq : ρ ∪ F = F := h.eq_of_subset hρF Finset.subset_union_right
  have hsub : ρ ⊆ F := heq ▸ Finset.subset_union_left
  exact False.elim (hne.ne_empty ((Finset.disjoint_self_iff_empty ρ).mp (hdis.mono_right hsub)))

/-- The facets of `simplex V` are precisely `V` itself when `V` is nonempty. -/
theorem isFacet_simplex_iff : IsFacet (simplex V) F ↔ V.Nonempty ∧ F = V := by
  constructor
  · rintro ⟨hF, hmax⟩
    obtain ⟨hFne, hFV⟩ := mem_simplex.mp hF
    have hVne : V.Nonempty := hFne.mono hFV
    exact ⟨hVne, (hmax (self_mem_simplex.mpr hVne) hFV).symm⟩
  · rintro ⟨hVne, rfl⟩
    exact ⟨self_mem_simplex.mpr hVne, fun F' hF' hsub =>
      Finset.Subset.antisymm (mem_simplex.mp hF').2 hsub⟩

/-- The void precomplex `⊥` has no facets. -/
@[simp]
theorem not_isFacet_bot (F : Finset ι) : ¬ IsFacet (⊥ : PreAbstractSimplicialComplex ι) F :=
  fun h => h.mem

end Facets

/-! ### 2. Face deletion and link-deletion commutation identities -/

section FaceDeletion

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι) (F : Finset ι)

/-- The **face deletion** `faceDeletion K F` (Provan--Billera `K \ F`) consists of all faces of
`K` disjoint from the vertex set `F`. -/
def faceDeletion : PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ ∈ K ∧ Disjoint ρ F}
  isRelLowerSet_faces := by
    rintro a ⟨haK, hdis⟩
    refine ⟨(K.isRelLowerSet_faces haK).1, fun {b} hba hbne => ?_⟩
    exact ⟨(K.isRelLowerSet_faces haK).2 hba hbne, hdis.mono_left hba⟩

/-- Definitional face-set formula for `faceDeletion K F`. -/
theorem faceDeletion_def :
    (faceDeletion K F).faces = {ρ | ρ ∈ K ∧ Disjoint ρ F} :=
  rfl

variable {K F}

/-- Membership characterization for `faceDeletion K F`. -/
@[simp, grind =]
theorem mem_faceDeletion {ρ : Finset ι} :
    ρ ∈ faceDeletion K F ↔ ρ ∈ K ∧ Disjoint ρ F :=
  Iff.rfl

/-- Face deletion produces a subcomplex of `K`. -/
theorem faceDeletion_le : faceDeletion K F ≤ K :=
  fun _ hρ => (mem_faceDeletion.mp hρ).1

/-- Deleting a singleton face `{v}` via `faceDeletion` coincides with anti-star deletion
`deletion K {v}`. -/
@[simp]
theorem faceDeletion_singleton_eq_deletion (v : ι) :
    faceDeletion K {v} = deletion K {v} := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_faceDeletion, mem_deletion, Finset.disjoint_singleton_right,
    Finset.singleton_subset_iff]

/-- Provan--Billera Lemma 1.1(a): face deletion by `F₂` commutes with taking the link of a
disjoint face `F₁`. -/
theorem faceDeletion_link_comm [DecidableEq ι] {F₁ F₂ : Finset ι} (hdis : Disjoint F₁ F₂) :
    faceDeletion (link K F₁) F₂ = link (faceDeletion K F₂) F₁ := by
  refine SetLike.ext fun ρ => ?_
  simp only [mem_faceDeletion, mem_link, Finset.disjoint_union_left]
  constructor
  · rintro ⟨⟨hρK, hρF₁, hρF₁K⟩, hρF₂⟩
    exact ⟨⟨hρK, hρF₂⟩, hρF₁, ⟨hρF₁K, hρF₂, hdis⟩⟩
  · rintro ⟨⟨hρK, hρF₂⟩, hρF₁, ⟨hρF₁K, -, -⟩⟩
    exact ⟨⟨hρK, hρF₁, hρF₁K⟩, hρF₂⟩

/-- Single-vertex deletion commutes with taking the link of a face not containing that vertex. -/
theorem deletion_singleton_link_comm [DecidableEq ι] {v : ι} {F : Finset ι} (hvF : v ∉ F) :
    deletion (link K F) {v} = link (deletion K {v}) F := by
  rw [← faceDeletion_singleton_eq_deletion, ← faceDeletion_singleton_eq_deletion]
  exact faceDeletion_link_comm (Finset.disjoint_singleton_right.mpr hvF)

/-- Provan--Billera Lemma 1.1(b): iterated links of disjoint faces equal the link of their
union. -/
theorem link_link_comm [DecidableEq ι] {F₁ F₂ : Finset ι} (hdis : Disjoint F₁ F₂) :
    link (link K F₁) F₂ = link K (F₁ ∪ F₂) :=
  link_link hdis

end FaceDeletion

/-! ### 3. Shedding insertion characterization and simplex utilities -/

section SheddingInsertion

variable {ι : Type*}

/-- Characterization of `K.IsSheddingVertex v` in terms of `IsFacet`. -/
theorem isSheddingVertex_iff_isFacet {K : PreAbstractSimplicialComplex ι} {v : ι} :
    K.IsSheddingVertex v ↔ v ∈ K.vertices ∧ deletion K {v} ≠ ⊥ ∧
      ∀ F : Finset ι, IsFacet (deletion K {v}) F → IsFacet K F := by
  simp only [isSheddingVertex_iff, isFacet_iff_maximal]

/-- A vertex `v` is a shedding vertex of `K` if and only if `v ∈ K.vertices`, `deletion K {v} ≠ ⊥`,
and no facet `F` of `deletion K {v}` extends to a face `insert v F` of `K`. -/
theorem isSheddingVertex_iff_insert_notMem [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} :
    K.IsSheddingVertex v ↔ v ∈ K.vertices ∧ deletion K {v} ≠ ⊥ ∧
      ∀ F : Finset ι, IsFacet (deletion K {v}) F → insert v F ∉ K := by
  rw [isSheddingVertex_iff_isFacet]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro hshed F hF hvF
    obtain ⟨-, hvF_not⟩ := mem_deletion.mp hF.1
    rw [Finset.singleton_subset_iff] at hvF_not
    have heq : insert v F = F := (hshed F hF).eq_of_subset hvF (Finset.subset_insert v F)
    exact hvF_not (heq ▸ Finset.mem_insert_self v F)
  · intro hno F hF
    obtain ⟨hFdel, hFmax⟩ := hF
    obtain ⟨hFK, hvF_not⟩ := mem_deletion.mp hFdel
    rw [Finset.singleton_subset_iff] at hvF_not
    refine ⟨hFK, fun F' hF' hFF' => ?_⟩
    have hvF' : v ∉ F' := by
      intro hvF'
      have hins : insert v F ⊆ F' := Finset.insert_subset_iff.mpr ⟨hvF', hFF'⟩
      exact hno F ⟨hFdel, hFmax⟩
        ((K.isRelLowerSet_faces hF').2 hins (Finset.insert_nonempty v F))
    exact hFmax (mem_deletion.mpr ⟨hF', by simp [hvF']⟩) hFF'

/-- Every simplex precomplex `simplex V` is vertex decomposable. -/
theorem isVertexDecomposable_simplex [DecidableEq ι] (V : Finset ι) :
    (simplex V).IsVertexDecomposable :=
  .simplex V

/-- The link of `σ` in `simplex V` is `simplex (V \ σ)` if `σ ⊆ V`, and `⊥` otherwise. -/
theorem link_simplex_eq [DecidableEq ι] (V σ : Finset ι) :
    link (simplex V) σ = if σ ⊆ V then simplex (V \ σ) else ⊥ := by
  split_ifs with hσV
  · refine SetLike.ext fun ρ => ?_
    simp only [mem_link, mem_simplex, Finset.union_subset_iff]
    constructor
    · rintro ⟨⟨hne, hρV⟩, hdis, -, -⟩
      exact ⟨hne, Finset.subset_sdiff.mpr ⟨hρV, hdis⟩⟩
    · rintro ⟨hne, hsub⟩
      obtain ⟨hρV, hdis⟩ := Finset.subset_sdiff.mp hsub
      exact ⟨⟨hne, hρV⟩, hdis, hne.mono Finset.subset_union_left, hρV, hσV⟩
  · refine eq_bot_iff.mpr fun ρ hρ => ?_
    obtain ⟨-, -, hρσV⟩ := mem_link.mp hρ
    exact hσV (Finset.subset_union_right.trans (mem_simplex.mp hρσV).2)

end SheddingInsertion

end PreAbstractSimplicialComplex

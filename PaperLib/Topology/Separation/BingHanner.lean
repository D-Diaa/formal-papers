module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import PaperLib.Topology.Dimension.TotallyNormal
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells

import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.MeasureTheory.Constructions.Polish.Perfect

/-!
# $G_\delta$-Closed Spaces, Collectionwise Normality, and the Bing–Hanner Modification

$G_\delta$-closed spaces (`GDeltaClosedSpace`, Engelking's "perfect spaces"), collectionwise and
hereditarily collectionwise normal spaces (`CollectionwiseNormalSpace`,
`HereditarilyCollectionwiseNormalSpace`), and the Bing–Hanner discrete modification
(`TopologicalSpace.bingHannerTopology`, `BingHanner`) isolating all points outside $A \subseteq X$:
1. **$G_\delta$-closed spaces**: open-$F_\sigma$ characterization
   (`PaperLib.Descriptive.IsBoldfaceSigma0`),
   `PerfectlyNormalSpace ↔ NormalSpace ∧ GDeltaClosedSpace`, and subspace/inducing permanence.
2. **Collectionwise normality**: discrete closed separation reusing
   `TopologicalSpace.IsDiscreteFamily`, implications to `NormalSpace` and `CompletelyNormalSpace`,
   and closed-embedding, embedding, subspace, and homeomorphism permanence.
3. **Bing–Hanner discrete modification**: `TopologicalSpace.bingHannerTopology A` and
   `BingHanner X A`, neighborhood openness criterion, separation inheritance, core homeomorphism on
   $A$, discrete open complement $X \setminus A$, and subspace compatibility.
4. **Pseudometric, metric, and descriptive properties**: hereditary collectionwise normality and
   paracompactness over `[PseudoMetricSpace X]`, total normality and covering-dimension `max`
   formulas over `[MetricSpace X]`, characterizations of `GDeltaClosedSpace`, `LindelofSpace`, and
   `SigmaCompactSpace` on `BingHanner X A`, and the Michael line
   `BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))`.

## Main declarations

- `GDeltaClosedSpace`, `gDeltaClosedSpace_iff`, `gDeltaClosedSpace_iff_forall_isOpen_fsigma`,
  `PerfectlyNormalSpace.toGDeltaClosedSpace`,
  `perfectlyNormalSpace_iff_normalSpace_and_gDeltaClosedSpace`,
  `Topology.IsInducing.gDeltaClosedSpace`, `Subtype.instGDeltaClosedSpace`,
  `Homeomorph.gDeltaClosedSpace_iff`.
- `CollectionwiseNormalSpace`, `collectionwiseNormalSpace_iff`,
  `CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen`,
  `CollectionwiseNormalSpace.toNormalSpace`, `HereditarilyCollectionwiseNormalSpace`,
  `hereditarilyCollectionwiseNormalSpace_iff`,
  `HereditarilyCollectionwiseNormalSpace.toCollectionwiseNormalSpace`,
  `HereditarilyCollectionwiseNormalSpace.toCompletelyNormalSpace`,
  `Subtype.instCollectionwiseNormalSpace`, `Subtype.instHereditarilyCollectionwiseNormalSpace`,
  `Homeomorph.collectionwiseNormalSpace_iff`,
  `Homeomorph.hereditarilyCollectionwiseNormalSpace_iff`.
- `TopologicalSpace.bingHannerTopology`, `isOpen_bingHannerTopology_iff`,
  `isOpen_bingHannerTopology_iff_nhds`, `BingHanner`, `instTopologicalSpaceBingHanner`,
  `continuous_val_bingHanner`, `isClosed_preimage_bingHanner`, `isOpen_compl_bingHanner`,
  `isDiscrete_compl_bingHanner`, `bingHannerCoreHomeomorph`, `bingHannerSubspaceHomeomorph`.
- `instCollectionwiseNormalSpaceBingHanner`, `instHereditarilyCollectionwiseNormalSpaceBingHanner`,
  `instParacompactSpaceBingHanner`, `instTotallyNormalSpaceBingHanner`, `coveringDim_bingHanner`,
  `coveringDim_bingHanner_eq_max_zero`, `coveringDim_bingHanner_of_nonempty`,
  `gDeltaClosedSpace_bingHanner_iff`, `lindelofSpace_bingHanner_iff`,
  `sigmaCompactSpace_bingHanner_iff`.
- `hereditarilyCollectionwiseNormalSpace_michaelLine`, `paracompactSpace_michaelLine`,
  `totallyNormalSpace_michaelLine`, `not_gDeltaClosedSpace_michaelLine`,
  `not_lindelofSpace_michaelLine`, `not_sigmaCompactSpace_michaelLine`.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace
universe u v

section GDeltaClosed
/-- A topological space $X$ is *$G_\delta$-closed* (Engelking's "perfect space") if every closed
subset of $X$ is a $G_\delta$-set in $X$. -/
class GDeltaClosedSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- Every closed subset of a $G_\delta$-closed space is a $G_\delta$-set. -/
  isGδ_of_isClosed : ∀ ⦃s : Set X⦄, IsClosed s → IsGδ s

section API
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
/-- Equivalence characterization of `GDeltaClosedSpace`. -/
theorem gDeltaClosedSpace_iff :
    GDeltaClosedSpace X ↔ ∀ ⦃s : Set X⦄, IsClosed s → IsGδ s :=
  ⟨fun h ↦ h.isGδ_of_isClosed, fun h ↦ ⟨h⟩⟩

/-- In a $G_\delta$-closed space, every closed subset is a $G_\delta$-set. -/
theorem IsClosed.isGδ_of_gDeltaClosedSpace [GDeltaClosedSpace X] {s : Set X} (hs : IsClosed s) :
    IsGδ s := GDeltaClosedSpace.isGδ_of_isClosed hs

/-- $X$ is $G_\delta$-closed iff every open subset of $X$ belongs to $\boldsymbol{\Sigma}^0_2$. -/
theorem gDeltaClosedSpace_iff_forall_isOpen_fsigma :
    GDeltaClosedSpace X ↔ ∀ ⦃u : Set X⦄, IsOpen u → PaperLib.Descriptive.IsBoldfaceSigma0 2 u := by
  rw [gDeltaClosedSpace_iff]; refine ⟨fun h u hu ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [← PaperLib.Descriptive.isBoldfacePi0_compl_iff,
      PaperLib.Descriptive.isBoldfacePi0_two_iff_isGδ]
    exact h hu.isClosed_compl
  · rw [← PaperLib.Descriptive.isBoldfacePi0_two_iff_isGδ, PaperLib.Descriptive.isBoldfacePi0_iff]
    exact h hs.isOpen_compl

/-- Every perfectly normal space is $G_\delta$-closed. -/
instance (priority := 100) PerfectlyNormalSpace.toGDeltaClosedSpace [PerfectlyNormalSpace X] :
    GDeltaClosedSpace X where isGδ_of_isClosed _ hs := hs.isGδ

/-- $X$ is perfectly normal if and only if $X$ is both normal and $G_\delta$-closed. -/
theorem perfectlyNormalSpace_iff_normalSpace_and_gDeltaClosedSpace :
    PerfectlyNormalSpace X ↔ NormalSpace X ∧ GDeltaClosedSpace X :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨hN, hG⟩ ↦ @PerfectlyNormalSpace.mk X _ hN hG.isGδ_of_isClosed⟩

/-- The $G_\delta$-closed property pulls back along topological inducing maps. -/
theorem Topology.IsInducing.gDeltaClosedSpace [GDeltaClosedSpace Y] {e : X → Y}
    (he : Topology.IsInducing e) : GDeltaClosedSpace X where
  isGδ_of_isClosed _ hs := let ⟨_, ht, hpre⟩ := he.isClosed_iff.mp hs
    hpre ▸ (GDeltaClosedSpace.isGδ_of_isClosed ht).preimage he.continuous

/-- Every subspace of a $G_\delta$-closed space is $G_\delta$-closed. -/
instance Subtype.instGDeltaClosedSpace [GDeltaClosedSpace X] {p : X → Prop} :
    GDeltaClosedSpace {x // p x} := Topology.IsEmbedding.subtypeVal.isInducing.gDeltaClosedSpace

/-- Homeomorphism invariance of `GDeltaClosedSpace`. -/
theorem Homeomorph.gDeltaClosedSpace_iff (e : X ≃ₜ Y) : GDeltaClosedSpace X ↔ GDeltaClosedSpace Y :=
  ⟨fun _ ↦ e.symm.isInducing.gDeltaClosedSpace, fun _ ↦ e.isInducing.gDeltaClosedSpace⟩
end API
end GDeltaClosed

section CollectionwiseNormal
/-- A topological space $X$ is *collectionwise normal* if every discrete indexed family of closed
subsets of $X$ can be separated by pairwise disjoint open neighborhoods. -/
class CollectionwiseNormalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every discrete family of closed subsets admits pairwise disjoint open supersets. -/
  exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily :
    ∀ {ι : Type u} {F : ι → Set X}, (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
      ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, F i ⊆ U i) ∧ Pairwise (Disjoint on U)

/-- Equivalence characterization of `CollectionwiseNormalSpace`. -/
theorem collectionwiseNormalSpace_iff {X : Type u} [TopologicalSpace X] :
    CollectionwiseNormalSpace X ↔
      ∀ {ι : Type u} {F : ι → Set X}, (∀ i, IsClosed (F i)) → IsDiscreteFamily F →
        ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, F i ⊆ U i) ∧ Pairwise (Disjoint on U) :=
  ⟨fun h ↦ h.exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily, fun h ↦ ⟨h⟩⟩

/-- Universe-polymorphic discrete closed separation in a `CollectionwiseNormalSpace`. -/
theorem CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen {X : Type u} {ι : Type v}
    [TopologicalSpace X] [CollectionwiseNormalSpace X] {F : ι → Set X}
    (hFc : ∀ i, IsClosed (F i)) (hFd : IsDiscreteFamily F) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, F i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  classical
  let SType : Type u := {S : Set X // S.Nonempty ∧ ∃ i : ι, F i = S}
  have hS_closed : ∀ s : SType, IsClosed s.1 := fun s ↦ let ⟨i, hi⟩ := s.2.2; hi ▸ hFc i
  have hS_disc : IsDiscreteFamily (fun s : SType ↦ s.1) := fun x ↦ by
    obtain ⟨V, hVo, hxV, hsub⟩ := hFd x
    refine ⟨V, hVo, hxV, fun s₁ hs₁ s₂ hs₂ ↦ Subtype.ext ?_⟩
    obtain ⟨i₁, hi₁⟩ := s₁.2.2; obtain ⟨i₂, hi₂⟩ := s₂.2.2; rw [← hi₁, ← hi₂]
    exact congrArg F (hsub (by simpa [hi₁] using hs₁) (by simpa [hi₂] using hs₂))
  obtain ⟨W, hWo, hSW, hWdisj⟩ :=
    CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily hS_closed hS_disc
  let U : ι → Set X := fun i ↦ if h : (F i).Nonempty then W ⟨F i, h, i, rfl⟩ else ∅
  refine ⟨U, fun i ↦ ?_, fun i x hx ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [U]; split_ifs <;> [exact hWo _; exact isOpen_empty]
  · dsimp only [U]; split_ifs with hne
    · exact hSW ⟨F i, hne, i, rfl⟩ hx
    · exact (hne ⟨x, hx⟩).elim
  · change Disjoint (U i) (U j); dsimp only [U]; split_ifs with hi hj
    · refine hWdisj fun heq ↦ ?_
      have hFi : F i = F j := congrArg Subtype.val heq
      obtain ⟨x, hx⟩ := hi
      exact Set.disjoint_left.mp (hFd.pairwise_disjoint hij) hx (hFi ▸ hx)
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left

/-- Every collectionwise normal space is normal. -/
instance (priority := 100) CollectionwiseNormalSpace.toNormalSpace {X : Type u}
    [TopologicalSpace X] [CollectionwiseNormalSpace X] : NormalSpace X where
  normal s t hs ht hst := by
    let F : ULift.{u} Bool → Set X := fun b ↦ cond b.down s t
    have hFc : ∀ b, IsClosed (F b) := fun ⟨b⟩ ↦ by cases b <;> [exact ht; exact hs]
    have hFd : IsDiscreteFamily F := fun x ↦ by
      by_cases hxs : x ∈ s
      · refine ⟨tᶜ, ht.isOpen_compl, Set.disjoint_left.mp hst hxs, fun ⟨b₁⟩ hb₁ ⟨b₂⟩ hb₂ ↦ ?_⟩
        cases b₁ <;> cases b₂ <;> first | rfl | exact (hb₁.some_mem.1 hb₁.some_mem.2).elim |
          exact (hb₂.some_mem.1 hb₂.some_mem.2).elim
      · refine ⟨sᶜ, hs.isOpen_compl, hxs, fun ⟨b₁⟩ hb₁ ⟨b₂⟩ hb₂ ↦ ?_⟩
        cases b₁ <;> cases b₂ <;> first | rfl | exact (hb₁.some_mem.1 hb₁.some_mem.2).elim |
          exact (hb₂.some_mem.1 hb₂.some_mem.2).elim
    obtain ⟨U, hUo, hFU, hUdisj⟩ :=
      CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily hFc hFd
    exact ⟨U ⟨true⟩, U ⟨false⟩, hUo ⟨true⟩, hUo ⟨false⟩, hFU ⟨true⟩, hFU ⟨false⟩,
      hUdisj (by decide)⟩

/-- Collectionwise normality pulls back along closed embeddings. -/
theorem Topology.IsClosedEmbedding.collectionwiseNormalSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [CollectionwiseNormalSpace Y] {e : X → Y}
    (he : Topology.IsClosedEmbedding e) : CollectionwiseNormalSpace X where
  exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily {_ F} hFc hFd := by
    have hImgC : ∀ i, IsClosed (e '' F i) := fun i ↦ he.isClosedMap _ (hFc i)
    have hImgD : IsDiscreteFamily (fun i ↦ e '' F i) := fun y ↦ by
      by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy; obtain ⟨V, hVo, hxV, hsub⟩ := hFd x
        obtain ⟨W, hWo, rfl⟩ := he.isOpen_iff.mp hVo
        refine ⟨W, hWo, hxV, hsub.anti fun i hi ↦ ?_⟩
        rcases hi with ⟨_, hwW, z, hzF, rfl⟩; exact ⟨z, hwW, hzF⟩
      · refine ⟨(range e)ᶜ, he.isClosed_range.isOpen_compl, hy, fun i hi ↦ ?_⟩
        rcases hi with ⟨_, hw, z, _, rfl⟩; exact (hw ⟨z, rfl⟩).elim
    obtain ⟨U, hUo, hFU, hUdisj⟩ :=
      CollectionwiseNormalSpace.exists_pairwiseDisjoint_isOpen hImgC hImgD
    exact ⟨fun i ↦ e ⁻¹' U i, fun i ↦ (hUo i).preimage he.continuous,
      fun i x hx ↦ hFU i (mem_image_of_mem e hx), fun i j hij ↦ (hUdisj hij).preimage e⟩

/-- Homeomorphism invariance of `CollectionwiseNormalSpace`. -/
theorem Homeomorph.collectionwiseNormalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    CollectionwiseNormalSpace X ↔ CollectionwiseNormalSpace Y :=
  ⟨fun _ ↦ e.symm.isClosedEmbedding.collectionwiseNormalSpace,
    fun _ ↦ e.isClosedEmbedding.collectionwiseNormalSpace⟩

/-- A topological space $X$ is *hereditarily collectionwise normal* if every subspace of $X$ is
collectionwise normal. -/
class HereditarilyCollectionwiseNormalSpace (X : Type u) [TopologicalSpace X] : Prop where
  /-- Every subspace `s : Set X` is collectionwise normal. -/
  collectionwiseNormalSpace_subtype : ∀ s : Set X, CollectionwiseNormalSpace s

/-- Equivalence characterization of `HereditarilyCollectionwiseNormalSpace`. -/
theorem hereditarilyCollectionwiseNormalSpace_iff {X : Type u} [TopologicalSpace X] :
    HereditarilyCollectionwiseNormalSpace X ↔ ∀ s : Set X, CollectionwiseNormalSpace s :=
  ⟨fun h ↦ h.collectionwiseNormalSpace_subtype, fun h ↦ ⟨h⟩⟩

/-- Every subtype of a hereditarily collectionwise normal space is collectionwise normal. -/
instance Subtype.instCollectionwiseNormalSpace {X : Type u} [TopologicalSpace X]
    [HereditarilyCollectionwiseNormalSpace X] {p : X → Prop} :
    CollectionwiseNormalSpace {x // p x} :=
  HereditarilyCollectionwiseNormalSpace.collectionwiseNormalSpace_subtype {x | p x}

/-- Topological embeddings into hereditarily collectionwise normal spaces pull back
`CollectionwiseNormalSpace`. -/
theorem Topology.IsEmbedding.collectionwiseNormalSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [HereditarilyCollectionwiseNormalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) : CollectionwiseNormalSpace X :=
  he.toHomeomorph.collectionwiseNormalSpace_iff.mpr inferInstance

/-- Topological embeddings into hereditarily collectionwise normal spaces pull back
`HereditarilyCollectionwiseNormalSpace`. -/
theorem Topology.IsEmbedding.hereditarilyCollectionwiseNormalSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [HereditarilyCollectionwiseNormalSpace Y]
    {e : X → Y} (he : Topology.IsEmbedding e) : HereditarilyCollectionwiseNormalSpace X where
  collectionwiseNormalSpace_subtype _ :=
    (he.comp Topology.IsEmbedding.subtypeVal).collectionwiseNormalSpace

/-- Every subtype of a hereditarily collectionwise normal space is hereditarily collectionwise
normal. -/
instance Subtype.instHereditarilyCollectionwiseNormalSpace {X : Type u} [TopologicalSpace X]
    [HereditarilyCollectionwiseNormalSpace X] {p : X → Prop} :
    HereditarilyCollectionwiseNormalSpace {x // p x} :=
  Topology.IsEmbedding.subtypeVal.hereditarilyCollectionwiseNormalSpace

/-- Every hereditarily collectionwise normal space is collectionwise normal. -/
instance (priority := 100) HereditarilyCollectionwiseNormalSpace.toCollectionwiseNormalSpace
    {X : Type u} [TopologicalSpace X] [HereditarilyCollectionwiseNormalSpace X] :
    CollectionwiseNormalSpace X :=
  (Homeomorph.Set.univ X).collectionwiseNormalSpace_iff.mp inferInstance

/-- Every hereditarily collectionwise normal space is completely normal (hereditarily normal). -/
instance (priority := 100) HereditarilyCollectionwiseNormalSpace.toCompletelyNormalSpace
    {X : Type u} [TopologicalSpace X] [HereditarilyCollectionwiseNormalSpace X] :
    CompletelyNormalSpace X :=
  CompletelyNormalSpace.of_forall_isOpen_normalSpace fun _ _ ↦ inferInstance

/-- Homeomorphism invariance of `HereditarilyCollectionwiseNormalSpace`. -/
theorem Homeomorph.hereditarilyCollectionwiseNormalSpace_iff {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    HereditarilyCollectionwiseNormalSpace X ↔ HereditarilyCollectionwiseNormalSpace Y :=
  ⟨fun _ ↦ e.symm.isEmbedding.hereditarilyCollectionwiseNormalSpace,
    fun _ ↦ e.isEmbedding.hereditarilyCollectionwiseNormalSpace⟩
end CollectionwiseNormal

section BingHannerBasic
/-- The *Bing–Hanner discrete modification* topology $\tau_A$ on $X$ relative to $A \subseteq X$,
whose open sets have the form $V \cup D$ with $V$ open in $X$ and $D \subseteq X \setminus A$. -/
@[instance_reducible]
def TopologicalSpace.bingHannerTopology {X : Type u} [t : TopologicalSpace X]
    (A : Set X) : TopologicalSpace X where
  IsOpen W := ∃ V : Set X, t.IsOpen V ∧ ∃ D ⊆ Aᶜ, W = V ∪ D
  isOpen_univ := ⟨univ, t.isOpen_univ, ∅, empty_subset _, (union_empty univ).symm⟩
  isOpen_inter := by
    rintro _ _ ⟨V₁, hV₁, D₁, hD₁, rfl⟩ ⟨V₂, hV₂, D₂, hD₂, rfl⟩
    refine ⟨V₁ ∩ V₂, t.isOpen_inter V₁ V₂ hV₁ hV₂, ((V₁ ∪ D₁) ∩ D₂) ∪ (D₁ ∩ V₂),
      union_subset (inter_subset_right.trans hD₂) (inter_subset_left.trans hD₁), ?_⟩
    ext x; simp only [mem_inter_iff, mem_union]; tauto
  isOpen_sUnion S hS := by
    choose V hVo D hDA hW using fun W (hW : W ∈ S) ↦ hS W hW
    refine ⟨⋃ W, ⋃ hW : W ∈ S, V W hW, isOpen_iUnion fun W ↦ isOpen_iUnion fun hW ↦ hVo W hW,
      ⋃ W, ⋃ hW : W ∈ S, D W hW, iUnion₂_subset fun W hW ↦ hDA W hW, ?_⟩
    ext x; simp only [mem_sUnion, mem_union, mem_iUnion]
    exact ⟨fun ⟨W, hWS, hxW⟩ ↦ (hW W hWS ▸ hxW).imp (⟨W, hWS, ·⟩) (⟨W, hWS, ·⟩),
      fun h ↦ h.elim (fun ⟨W, hWS, hxV⟩ ↦ ⟨W, hWS, hW W hWS ▸ Or.inl hxV⟩)
        (fun ⟨W, hWS, hxD⟩ ↦ ⟨W, hWS, hW W hWS ▸ Or.inr hxD⟩)⟩

/-- Definitional unfolding of openness in `TopologicalSpace.bingHannerTopology A`. -/
lemma TopologicalSpace.bingHannerTopology_def {X : Type u} [t : TopologicalSpace X]
    (A W : Set X) :
    (TopologicalSpace.bingHannerTopology A).IsOpen W =
      (∃ V : Set X, t.IsOpen V ∧ ∃ D ⊆ Aᶜ, W = V ∪ D) := rfl

/-- Openness characterization in `TopologicalSpace.bingHannerTopology A`. -/
theorem isOpen_bingHannerTopology_iff {X : Type u} [t : TopologicalSpace X] {A W : Set X} :
    (TopologicalSpace.bingHannerTopology A).IsOpen W ↔
      ∃ V : Set X, t.IsOpen V ∧ ∃ D ⊆ Aᶜ, W = V ∪ D := Iff.rfl

/-- Pointwise neighborhood characterization of openness in `TopologicalSpace.bingHannerTopology A`:
$W$ is $\tau_A$-open if and only if $W \in \mathcal{N}_\tau(x)$ for every $x \in W \cap A$. -/
theorem isOpen_bingHannerTopology_iff_nhds {X : Type u} [t : TopologicalSpace X] {A W : Set X} :
    (TopologicalSpace.bingHannerTopology A).IsOpen W ↔ ∀ x ∈ W ∩ A, W ∈ @nhds X t x := by
  rw [isOpen_bingHannerTopology_iff]
  refine ⟨?_, fun h ↦ ⟨interior W, isOpen_interior, W \ interior W,
    fun x hx hxA ↦ hx.2 (mem_interior_iff_mem_nhds.mpr (h x ⟨hx.1, hxA⟩)),
    (union_sdiff_cancel interior_subset).symm⟩⟩
  rintro ⟨V, hVo, D, hDA, rfl⟩ x ⟨hxVD, hxA⟩
  exact mem_of_superset ((show IsOpen V from hVo).mem_nhds
    (hxVD.resolve_right fun hxD ↦ hDA hxD hxA)) subset_union_left

/-- The Bing–Hanner topology $\tau_A$ is finer than the original topology $\tau$. -/
theorem bingHannerTopology_le {X : Type u} [t : TopologicalSpace X] (A : Set X) :
    TopologicalSpace.bingHannerTopology A ≤ t :=
  TopologicalSpace.le_def.mpr fun V hV ↦ ⟨V, hV, ∅, empty_subset _, (union_empty V).symm⟩

/-- Carrier wrapper for the *Bing–Hanner discrete modification* $X_A$ of $X$ relative to
$A \subseteq X$, isolating every point outside $A$. -/
@[ext]
structure BingHanner (X : Type u) (A : Set X) : Type u where
  /-- Wrap a point of `X` into `BingHanner X A`. -/
  of ::
  /-- Underlying point in `X`. -/
  val : X

namespace BingHanner
variable {X : Type u} {A : Set X}
/-- Rewrapping the underlying point of `x : BingHanner X A` recovers `x`. -/
@[simp, grind =] theorem of_val (x : BingHanner X A) : of x.val = x := rfl

/-- Extracting `val` after `BingHanner.of` is the identity on `X`. -/
@[simp] theorem val_of (x : X) : (of x : BingHanner X A).val = x := rfl

/-- Canonical underlying bijection `BingHanner X A ≃ X`. -/
def equiv (X : Type u) (A : Set X) : BingHanner X A ≃ X where
  toFun := val; invFun := of; left_inv _ := rfl; right_inv _ := rfl

/-- Forward evaluation of `BingHanner.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : BingHanner X A) : equiv X A x = x.val := rfl

/-- Inverse evaluation of `BingHanner.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X A).symm x = of x := rfl

/-- `BingHanner.val` is injective. -/
theorem val_injective : Injective (val : BingHanner X A → X) := (equiv X A).injective

/-- `BingHanner.val` is surjective. -/
theorem val_surjective : Surjective (val : BingHanner X A → X) := (equiv X A).surjective

/-- `BingHanner.val` is bijective. -/
theorem val_bijective : Bijective (val : BingHanner X A → X) := (equiv X A).bijective

/-- `BingHanner.of` is injective. -/
theorem of_injective : Injective (of : X → BingHanner X A) := (equiv X A).symm.injective

/-- `BingHanner.of` is surjective. -/
theorem of_surjective : Surjective (of : X → BingHanner X A) := (equiv X A).symm.surjective

/-- Preimage under `BingHanner.val` cancels image under `BingHanner.val`. -/
@[simp] theorem preimage_val_image (S : Set (BingHanner X A)) : val ⁻¹' (val '' S) = S :=
  preimage_image_eq S val_injective

/-- Image under `BingHanner.val` cancels preimage under `BingHanner.val`. -/
@[simp] theorem image_val_preimage (T : Set X) : (val : BingHanner X A → X) '' (val ⁻¹' T) = T :=
  val_surjective.image_preimage T

/-- Nonemptiness transfers from `X` to `BingHanner X A`. -/
instance instNonempty [h : Nonempty X] : Nonempty (BingHanner X A) := h.map of

/-- Emptiness transfers from `X` to `BingHanner X A`. -/
instance instIsEmpty [IsEmpty X] : IsEmpty (BingHanner X A) := (equiv X A).isEmpty

/-- Subsingleton transfers from `X` to `BingHanner X A`. -/
instance instSubsingleton [Subsingleton X] : Subsingleton (BingHanner X A) :=
  (equiv X A).subsingleton

/-- Nontriviality transfers from `X` to `BingHanner X A`. -/
instance instNontrivial [Nontrivial X] : Nontrivial (BingHanner X A) :=
  let ⟨x, y, h⟩ := exists_pair_ne X; ⟨⟨of x, of y, of_injective.ne h⟩⟩

/-- Inhabitedness transfers from `X` to `BingHanner X A`. -/
instance instInhabited [Inhabited X] : Inhabited (BingHanner X A) := ⟨of default⟩
end BingHanner

/-- Topological space instance on `BingHanner X A`, induced along `BingHanner.val` from
`TopologicalSpace.bingHannerTopology A`. -/
instance instTopologicalSpaceBingHanner {X : Type u} [TopologicalSpace X] (A : Set X) :
    TopologicalSpace (BingHanner X A) :=
  TopologicalSpace.induced BingHanner.val (TopologicalSpace.bingHannerTopology A)

section Structure
variable {X : Type u} [TopologicalSpace X] {A : Set X}
/-- Openness characterization for subsets of `BingHanner X A`. -/
theorem isOpen_bingHanner_iff {W : Set (BingHanner X A)} :
    IsOpen W ↔ ∃ V : Set X, IsOpen V ∧ ∃ D ⊆ Aᶜ, W = BingHanner.val ⁻¹' (V ∪ D) :=
  ⟨fun ⟨_, ⟨V, hVo, D, hDA, hU⟩, hpre⟩ ↦ ⟨V, hVo, D, hDA, (hU ▸ hpre).symm⟩,
    fun ⟨V, hVo, D, hDA, hW⟩ ↦ ⟨V ∪ D, ⟨V, hVo, D, hDA, rfl⟩, hW.symm⟩⟩

/-- Every singleton `{x}` with `x.val ∉ A` is open in `BingHanner X A`. -/
theorem isOpen_singleton_bingHanner {x : BingHanner X A} (hx : x.val ∉ A) :
    IsOpen ({x} : Set (BingHanner X A)) := by
  refine isOpen_bingHanner_iff.mpr ⟨∅, isOpen_empty, {x.val}, singleton_subset_iff.mpr hx, ?_⟩
  ext y; simp [BingHanner.ext_iff]

/-- Every subset contained in `BingHanner.val ⁻¹' Aᶜ` is open in `BingHanner X A`. -/
theorem isOpen_of_subset_compl_bingHanner {D : Set (BingHanner X A)}
    (hD : D ⊆ BingHanner.val ⁻¹' Aᶜ) : IsOpen D :=
  isOpen_bingHanner_iff.mpr ⟨∅, isOpen_empty, BingHanner.val '' D,
    by rintro _ ⟨z, hz, rfl⟩; exact hD hz, by rw [empty_union, BingHanner.preimage_val_image]⟩

/-- The canonical projection `BingHanner.val : BingHanner X A → X` is continuous. -/
theorem continuous_val_bingHanner : Continuous (BingHanner.val : BingHanner X A → X) :=
  continuous_def.mpr fun V hV ↦
    isOpen_bingHanner_iff.mpr ⟨V, hV, ∅, empty_subset _, by rw [union_empty]⟩

/-- The complement `BingHanner.val ⁻¹' Aᶜ` is open in `BingHanner X A`. -/
theorem isOpen_compl_bingHanner : IsOpen (BingHanner.val ⁻¹' Aᶜ : Set (BingHanner X A)) :=
  isOpen_of_subset_compl_bingHanner Subset.rfl

/-- The core `BingHanner.val ⁻¹' A` is closed in `BingHanner X A`. -/
theorem isClosed_preimage_bingHanner : IsClosed (BingHanner.val ⁻¹' A : Set (BingHanner X A)) :=
  isOpen_compl_iff.mp isOpen_compl_bingHanner

/-- The complement `BingHanner.val ⁻¹' Aᶜ` is discrete in `BingHanner X A`. -/
theorem isDiscrete_compl_bingHanner : IsDiscrete (BingHanner.val ⁻¹' Aᶜ : Set (BingHanner X A)) :=
  isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy ↦
    ⟨{y}, isOpen_singleton_bingHanner hy,
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩

/-- `T0Space` transfers from `X` to `BingHanner X A`. -/
instance instT0SpaceBingHanner [T0Space X] : T0Space (BingHanner X A) :=
  t0Space_of_injective_of_continuous BingHanner.val_injective continuous_val_bingHanner

/-- `T1Space` transfers from `X` to `BingHanner X A`. -/
instance instT1SpaceBingHanner [T1Space X] : T1Space (BingHanner X A) :=
  t1Space_of_injective_of_continuous BingHanner.val_injective continuous_val_bingHanner

/-- `T2Space` transfers from `X` to `BingHanner X A`. -/
instance instT2SpaceBingHanner [T2Space X] : T2Space (BingHanner X A) :=
  (t2Space_iff (BingHanner X A)).mpr fun x y hxy ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (BingHanner.val_injective.ne hxy)
    exact ⟨BingHanner.val ⁻¹' u, BingHanner.val ⁻¹' v, hu.preimage continuous_val_bingHanner,
      hv.preimage continuous_val_bingHanner, hxu, hyv, huv.preimage BingHanner.val⟩

/-- Over an `R1Space X`, `BingHanner X A` is $R_1$ if and only if $A$ is saturated under
topological inseparability in $X$. -/
theorem r1Space_bingHanner_iff [R1Space X] :
    R1Space (BingHanner X A) ↔ ∀ ⦃x y : X⦄, Inseparable x y → (x ∈ A ↔ y ∈ A) := by
  refine ⟨fun _ x y hxy ↦ ?_, fun hsat ↦ ⟨fun x y ↦ ?_⟩⟩
  · have hm : ∀ {a b : X}, Inseparable a b → a ∈ A → b ∈ A := fun {a b} hab ha ↦ by
      by_contra hb
      have hne : (BingHanner.of a : BingHanner X A) ≠ BingHanner.of b :=
        fun h ↦ hb (BingHanner.of_injective h ▸ ha)
      have hnspec : ¬ Specializes (BingHanner.of a : BingHanner X A) (BingHanner.of b) :=
        fun hsp ↦ hne (Set.mem_singleton_iff.mp (hsp.mem_open (isOpen_singleton_bingHanner hb) rfl))
      obtain ⟨W, hW, T, hT, hWT⟩ := Filter.disjoint_iff.mp
        ((specializes_or_disjoint_nhds (BingHanner.of a) (BingHanner.of b)).resolve_left hnspec)
      obtain ⟨U, hUW, hUo, haU⟩ := mem_nhds_iff.mp hW
      obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hUo
      exact Set.disjoint_left.mp hWT
        (hUW (Or.inl ((hab.mem_open_iff hVo).mp (haU.resolve_right fun haD ↦ hDA haD ha))))
        (mem_of_mem_nhds hT)
    exact ⟨hm hxy, hm hxy.symm⟩
  · by_cases hxy : Inseparable x.val y.val
    · by_cases hxeq : x = y
      · exact Or.inl (specializes_of_eq hxeq)
      · by_cases hxA : x.val ∈ A
        · refine Or.inl (specializes_iff_forall_open.mpr fun W hWo hyW ↦ ?_)
          obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo
          exact Or.inl ((hxy.mem_open_iff hVo).mpr
            (hyW.resolve_right fun hyD ↦ hDA hyD ((hsat hxy).mp hxA)))
        · exact Or.inr (disjoint_of_disjoint_of_mem (disjoint_singleton.mpr hxeq)
            ((isOpen_singleton_bingHanner hxA).mem_nhds rfl)
            ((isOpen_singleton_bingHanner (fun hyA ↦ hxA ((hsat hxy).mpr hyA))).mem_nhds rfl))
    · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := r1_separation hxy
      exact Or.inr (disjoint_of_disjoint_of_mem (huv.preimage BingHanner.val)
        ((hu.preimage continuous_val_bingHanner).mem_nhds hxu)
        ((hv.preimage continuous_val_bingHanner).mem_nhds hyv))

/-- `T3Space` transfers from `X` to `BingHanner X A`. -/
instance instT3SpaceBingHanner [T3Space X] : T3Space (BingHanner X A) := by
  refine @T3Space.mk _ _ inferInstance
    (RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_)
  obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.mp hs
  by_cases hxA : x.val ∈ A
  · obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo
    obtain ⟨C, hxC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset
      (hVo.mem_nhds (hxW.resolve_right fun hxD ↦ hDA hxD hxA))
    exact ⟨BingHanner.val ⁻¹' C, continuous_val_bingHanner.continuousAt hxC,
      hCc.preimage continuous_val_bingHanner,
      (preimage_mono (hCV.trans subset_union_left)).trans hWs⟩
  · exact ⟨{x}, (isOpen_singleton_bingHanner hxA).mem_nhds rfl, isClosed_singleton,
      singleton_subset_iff.mpr (hWs hxW)⟩

/-- `T35Space` (Tychonoff) transfers from `X` to `BingHanner X A`. -/
instance instT35SpaceBingHanner [T35Space X] : T35Space (BingHanner X A) := by
  classical
  refine @T35Space.mk _ _ inferInstance ⟨fun x K hKc hxK ↦ ?_⟩
  by_cases hxA : x.val ∈ A
  · obtain ⟨V, hVo, D, hDA, hW⟩ := isOpen_bingHanner_iff.mp hKc.isOpen_compl
    have hxV : x.val ∈ V :=
      (show x ∈ BingHanner.val ⁻¹' (V ∪ D) from hW ▸ hxK).resolve_right fun hxD ↦ hDA hxD hxA
    obtain ⟨f, hfc, hfx, hfVc⟩ :=
      CompletelyRegularSpace.completely_regular x.val Vᶜ hVo.isClosed_compl (fun h ↦ h hxV)
    exact ⟨f ∘ BingHanner.val, hfc.comp continuous_val_bingHanner, hfx,
      fun y hyK ↦ hfVc fun hyV ↦ (hW.symm ▸ Or.inl hyV : y ∈ Kᶜ) hyK⟩
  · have hclop : IsClopen ({x} : Set (BingHanner X A)) :=
      ⟨isClosed_singleton, isOpen_singleton_bingHanner hxA⟩
    refine ⟨fun y ↦ if y ∈ ({x} : Set (BingHanner X A)) then 0 else 1,
      continuous_if (by simp [hclop.frontier_eq]) continuousOn_const continuousOn_const,
      by simp, fun y hyK ↦ ?_⟩
    simp [show y ≠ x from fun h ↦ hxK (h ▸ hyK)]

/-- Canonical homeomorphism between `BingHanner.val ⁻¹' A` and `A` with the subspace topology. -/
def bingHannerCoreHomeomorph (A : Set X) :
    (BingHanner.val ⁻¹' A : Set (BingHanner X A)) ≃ₜ A where
  toFun x := ⟨x.1.val, x.2⟩
  invFun y := ⟨BingHanner.of y.1, y.2⟩
  left_inv x := Subtype.ext (BingHanner.of_val x.1)
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_val_bingHanner.comp continuous_subtype_val).subtype_mk fun x ↦ x.2
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo
    convert hVo.preimage (continuous_subtype_val : Continuous (Subtype.val : A → X)) using 1
    ext y; simp only [mem_preimage, mem_union]
    exact ⟨fun h ↦ h.resolve_right fun hyD ↦ hDA hyD y.2, Or.inl⟩

/-- Forward evaluation of `bingHannerCoreHomeomorph`. -/
@[simp, grind =]
theorem bingHannerCoreHomeomorph_apply (x : (BingHanner.val ⁻¹' A : Set (BingHanner X A))) :
    bingHannerCoreHomeomorph A x = ⟨x.1.val, x.2⟩ := rfl

/-- Inverse evaluation of `bingHannerCoreHomeomorph`. -/
@[simp, grind =]
theorem bingHannerCoreHomeomorph_symm_apply (y : A) :
    (bingHannerCoreHomeomorph A).symm y = ⟨BingHanner.of y.1, y.2⟩ := rfl

/-- Subspace compatibility: `S ≃ₜ BingHanner (BingHanner.val '' S) (Subtype.val ⁻¹' A)`. -/
def bingHannerSubspaceHomeomorph (S : Set (BingHanner X A)) :
    S ≃ₜ BingHanner (BingHanner.val '' S) ((Subtype.val : BingHanner.val '' S → X) ⁻¹' A) where
  toFun z := BingHanner.of ⟨z.1.val, z.1, z.2, rfl⟩
  invFun w := ⟨BingHanner.of w.val.1, by obtain ⟨z, hz, heq⟩ := w.val.2; simpa [← heq] using hz⟩
  left_inv z := Subtype.ext (BingHanner.of_val z.1)
  right_inv w := by ext; rfl
  continuous_toFun := continuous_def.mpr fun U hU ↦ by
    obtain ⟨V₀, hV₀o, D₀, hD₀, rfl⟩ := isOpen_bingHanner_iff.mp hU
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hV₀o
    let D : Set X := (Subtype.val : BingHanner.val '' S → X) '' D₀
    have hDA : D ⊆ Aᶜ := by rintro _ ⟨y, hyD₀, rfl⟩; exact hD₀ hyD₀
    have hWo : IsOpen (BingHanner.val ⁻¹' (V ∪ D) : Set (BingHanner X A)) :=
      isOpen_bingHanner_iff.mpr ⟨V, hVo, D, hDA, rfl⟩
    convert hWo.preimage (continuous_subtype_val : Continuous (Subtype.val : S → BingHanner X A))
      using 1
    ext z; exact or_congr_right ⟨fun hzD₀ ↦ ⟨⟨z.1.val, z.1, z.2, rfl⟩, hzD₀, rfl⟩,
      fun ⟨y, hyD₀, hyeq⟩ ↦ by
        have hy : y = ⟨z.1.val, z.1, z.2, rfl⟩ := Subtype.ext hyeq; simpa [← hy] using hyD₀⟩
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo
    exact isOpen_bingHanner_iff.mpr
      ⟨(Subtype.val : BingHanner.val '' S → X) ⁻¹' V, hVo.preimage continuous_subtype_val,
        (Subtype.val : BingHanner.val '' S → X) ⁻¹' D, preimage_mono hDA, rfl⟩

/-- Forward evaluation of `bingHannerSubspaceHomeomorph`. -/
@[simp, grind =]
theorem bingHannerSubspaceHomeomorph_apply (S : Set (BingHanner X A)) (z : S) :
    bingHannerSubspaceHomeomorph S z = BingHanner.of ⟨z.1.val, z.1, z.2, rfl⟩ := rfl

/-- Inverse evaluation of `bingHannerSubspaceHomeomorph`. -/
@[simp, grind =]
theorem bingHannerSubspaceHomeomorph_symm_apply (S : Set (BingHanner X A))
    (w : BingHanner (BingHanner.val '' S) ((Subtype.val : BingHanner.val '' S → X) ⁻¹' A)) :
    ((bingHannerSubspaceHomeomorph S).symm w : BingHanner X A) = BingHanner.of w.val.1 := rfl
end Structure
end BingHannerBasic

section PseudoMetricAndMetric
section PseudoMetric
variable {X : Type u} [PseudoMetricSpace X] {A : Set X}
/-- Over any pseudometric space `X`, `BingHanner X A` is collectionwise normal. -/
instance instCollectionwiseNormalSpaceBingHanner :
    CollectionwiseNormalSpace (BingHanner X A) where
  exists_pairwiseDisjoint_isOpen_of_isDiscreteFamily {ι F} _ hFd := by
    classical
    have hdisj : Pairwise (Disjoint on F) := hFd.pairwise_disjoint
    have hex : ∀ (i : ι) (x : X), BingHanner.of x ∈ F i → x ∈ A →
        ∃ r > (0 : ℝ), ∀ j ≠ i, Disjoint (BingHanner.val ⁻¹' Metric.ball x r) (F j) := by
      intro i x hxFi hxA; obtain ⟨W, hWo, hxW, hsub⟩ := hFd (BingHanner.of x)
      obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo x (hxW.resolve_right fun hxD ↦ hDA hxD hxA)
      exact ⟨r, hr, fun j hji ↦ Set.disjoint_left.mpr fun z hzB hzFj ↦
        hji (hsub ⟨z, Or.inl (hball hzB), hzFj⟩ ⟨BingHanner.of x, hxW, hxFi⟩)⟩
    choose r hr_pos hr_disj using fun (i : ι) (x : {x : X // BingHanner.of x ∈ F i ∧ x ∈ A}) ↦
      hex i x.1 x.2.1 x.2.2
    let U : ι → Set (BingHanner X A) := fun i ↦ BingHanner.val ⁻¹'
      ((⋃ x : {x : X // BingHanner.of x ∈ F i ∧ x ∈ A}, Metric.ball x.1 (r i x / 2)) ∪
        (BingHanner.val '' F i \ A))
    refine ⟨U, fun i ↦ isOpen_bingHanner_iff.mpr
      ⟨_, isOpen_iUnion fun _ ↦ Metric.isOpen_ball, BingHanner.val '' F i \ A,
        fun _ h ↦ h.2, rfl⟩,
      fun i z hzFi ↦ ?_, fun i j hij ↦ Set.disjoint_left.mpr fun z hzi hzj ↦ ?_⟩
    · by_cases hzA : z.val ∈ A
      · exact Or.inl (mem_iUnion.mpr
          ⟨⟨z.val, hzFi, hzA⟩, Metric.mem_ball_self (half_pos (hr_pos i ⟨z.val, hzFi, hzA⟩))⟩)
      · exact Or.inr ⟨⟨z, hzFi, rfl⟩, hzA⟩
    · rcases hzi with hbi | ⟨⟨zi, hziF, hzi_eq⟩, _⟩ <;>
        rcases hzj with hbj | ⟨⟨zj, hzjF, hzj_eq⟩, _⟩
      · obtain ⟨x, hzx⟩ := mem_iUnion.mp hbi; obtain ⟨y, hzy⟩ := mem_iUnion.mp hbj
        rcases le_total (r i x) (r j y) with hle | hle
        · have hxy : x.1 ∈ Metric.ball y.1 (r j y) := by
            rw [Metric.mem_ball] at hzx hzy ⊢
            calc dist x.1 y.1 ≤ dist x.1 z.val + dist z.val y.1 := dist_triangle _ _ _
              _ = dist z.val x.1 + dist z.val y.1 := by rw [dist_comm x.1 z.val]
              _ < r i x / 2 + r j y / 2 := add_lt_add hzx hzy
              _ ≤ r j y := by linarith
          exact Set.disjoint_left.mp (hr_disj j y i hij) hxy x.2.1
        · have hyx : y.1 ∈ Metric.ball x.1 (r i x) := by
            rw [Metric.mem_ball] at hzx hzy ⊢
            calc dist y.1 x.1 ≤ dist y.1 z.val + dist z.val x.1 := dist_triangle _ _ _
              _ = dist z.val y.1 + dist z.val x.1 := by rw [dist_comm y.1 z.val]
              _ < r j y / 2 + r i x / 2 := add_lt_add hzy hzx
              _ ≤ r i x := by linarith
          exact Set.disjoint_left.mp (hr_disj i x j hij.symm) hyx y.2.1
      · obtain ⟨x, hzx⟩ := mem_iUnion.mp hbi; rw [BingHanner.val_injective hzj_eq] at hzjF
        exact Set.disjoint_left.mp (hr_disj i x j hij.symm)
          (Metric.ball_subset_ball (by linarith [hr_pos i x]) hzx) hzjF
      · obtain ⟨y, hzy⟩ := mem_iUnion.mp hbj; rw [BingHanner.val_injective hzi_eq] at hziF
        exact Set.disjoint_left.mp (hr_disj j y i hij)
          (Metric.ball_subset_ball (by linarith [hr_pos j y]) hzy) hziF
      · rw [BingHanner.val_injective hzi_eq] at hziF; rw [BingHanner.val_injective hzj_eq] at hzjF
        exact Set.disjoint_left.mp (hdisj hij) hziF hzjF

/-- Over any pseudometric space `X`, `BingHanner X A` is hereditarily collectionwise normal. -/
instance instHereditarilyCollectionwiseNormalSpaceBingHanner :
    HereditarilyCollectionwiseNormalSpace (BingHanner X A) where
  collectionwiseNormalSpace_subtype S :=
    (bingHannerSubspaceHomeomorph S).collectionwiseNormalSpace_iff.mpr inferInstance

/-- Over any pseudometric space `X`, `BingHanner X A` is paracompact. -/
instance instParacompactSpaceBingHanner : ParacompactSpace (BingHanner X A) where
  locallyFinite_refinement α W hWo hWcov := by
    classical
    have hex_a : ∀ a : A, ∃ (k : α) (r : ℝ), 0 < r ∧
        BingHanner.val ⁻¹' Metric.ball a.1 r ⊆ W k := fun a ↦ by
      obtain ⟨k, hak⟩ := mem_iUnion.mp (hWcov ▸ mem_univ (BingHanner.of a.1))
      obtain ⟨Va, hVao, Da, hDaA, hWk⟩ := isOpen_bingHanner_iff.mp (hWo k)
      have haVa : a.1 ∈ Va := (show a.1 ∈ Va ∪ Da by simpa [hWk] using hak).resolve_right
        fun haD ↦ hDaA haD a.2
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVao a.1 haVa
      exact ⟨k, r, hr, fun z hz ↦ by rw [hWk]; exact Or.inl (hball hz)⟩
    choose k r hr_pos hballW using hex_a
    let V : Set X := ⋃ a : A, Metric.ball a.1 (r a)
    have hVo : IsOpen V := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
    have hAV : A ⊆ V := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
    let B : A → Set V := fun a ↦ (Subtype.val : V → X) ⁻¹' Metric.ball a.1 (r a)
    have hBcov : ⋃ a : A, B a = univ := eq_univ_of_forall fun y ↦
      let ⟨a, hya⟩ := mem_iUnion.mp y.2; mem_iUnion.mpr ⟨a, hya⟩
    obtain ⟨O, hOo, hOcov, hOlf, hOB⟩ :=
      precise_refinement B (fun _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val) hBcov
    choose k_out hk_out using fun y : (Vᶜ : Set X) ↦
      mem_iUnion.mp (hWcov ▸ mem_univ (BingHanner.of y.1))
    let T : A ⊕ (Vᶜ : Set X) → Set (BingHanner X A) := Sum.elim
      (fun a ↦ BingHanner.val ⁻¹' ((Subtype.val : V → X) '' O a)) (fun y ↦ {BingHanner.of y.1})
    refine ⟨A ⊕ (Vᶜ : Set X), T, ?_, eq_univ_of_forall fun z ↦ ?_, fun z ↦ ?_, ?_⟩
    · rintro (a | y)
      · exact (hVo.isOpenMap_subtype_val _ (hOo a)).preimage continuous_val_bingHanner
      · exact isOpen_singleton_bingHanner (compl_subset_compl.mpr hAV y.2)
    · by_cases hzV : z.val ∈ V
      · obtain ⟨a, hza⟩ := mem_iUnion.mp (hOcov ▸ mem_univ (⟨z.val, hzV⟩ : V))
        exact mem_iUnion.mpr ⟨Sum.inl a, ⟨⟨z.val, hzV⟩, hza, rfl⟩⟩
      · exact mem_iUnion.mpr ⟨Sum.inr ⟨z.val, hzV⟩, (BingHanner.of_val z).symm⟩
    · by_cases hzV : z.val ∈ V
      · obtain ⟨U_V, hU_V, hfin⟩ := hOlf ⟨z.val, hzV⟩
        obtain ⟨U₀, hU₀U, hU₀o, hzU₀⟩ := mem_nhds_iff.mp hU_V
        let N : Set (BingHanner X A) := BingHanner.val ⁻¹' ((Subtype.val : V → X) '' U₀)
        have hNo : IsOpen N :=
          (hVo.isOpenMap_subtype_val _ hU₀o).preimage continuous_val_bingHanner
        refine ⟨N, hNo.mem_nhds ⟨⟨z.val, hzV⟩, hzU₀, rfl⟩,
          (hfin.image Sum.inl).subset fun b hb ↦ ?_⟩
        rcases b with a | y
        · obtain ⟨_, ⟨⟨v₁, hv₁O, hv₁eq⟩, ⟨v₂, hv₂U₀, hv₂eq⟩⟩⟩ := hb
          exact mem_image_of_mem Sum.inl
            ⟨v₁, hv₁O, hU₀U (Subtype.ext (hv₁eq.trans hv₂eq.symm) ▸ hv₂U₀)⟩
        · obtain ⟨w, hwy, ⟨v, _, hveq⟩⟩ := hb; change w = BingHanner.of y.1 at hwy
          rw [hwy, BingHanner.val_of] at hveq; exact (y.2 (hveq ▸ v.2)).elim
      · refine ⟨{z}, (isOpen_singleton_bingHanner fun hzA ↦ hzV (hAV hzA)).mem_nhds rfl,
          (finite_singleton (Sum.inr ⟨z.val, hzV⟩)).subset fun b hb ↦ ?_⟩
        rcases b with a | y
        · obtain ⟨w, ⟨v, _, hveq⟩, hwz⟩ := hb; rw [mem_singleton_iff] at hwz
          exact (hzV (hwz ▸ hveq ▸ v.2)).elim
        · obtain ⟨w, hwy, hwz⟩ := hb; change w = BingHanner.of y.1 at hwy
          rw [mem_singleton_iff] at hwz
          have hyz : y.1 = z.val := by simpa [hwz] using (congrArg BingHanner.val hwy).symm
          exact mem_singleton_iff.mpr (congrArg Sum.inr (Subtype.ext hyz))
    · rintro (a | y)
      · exact ⟨k a, fun z ⟨v, hvO, hveq⟩ ↦ hballW a
          (show z.val ∈ Metric.ball a.1 (r a) by rw [← hveq]; exact hOB a hvO)⟩
      · exact ⟨k_out y, singleton_subset_iff.mpr (hk_out y)⟩
end PseudoMetric

section Metric
variable {X : Type u} [MetricSpace X] {A : Set X}
/-- Over any metric space `X`, `BingHanner X A` is totally normal. -/
instance instTotallyNormalSpaceBingHanner : TotallyNormalSpace (BingHanner X A) := by
  refine totallyNormalSpace_iff.mpr ⟨inferInstance, fun G hG ↦ ?_⟩
  obtain ⟨V, hVo, D₀, hD₀A, hGW⟩ := isOpen_bingHanner_iff.mp hG
  let W : Set X := V ∪ D₀; let D : Set X := W \ V
  have hDA : D ⊆ Aᶜ := fun x hx ↦ hD₀A (hx.1.resolve_left hx.2)
  have hWV : V ∪ D = W := union_sdiff_self.trans (union_eq_self_of_subset_left subset_union_left)
  obtain ⟨U, hUo, hVc⟩ := isGδ_iff_eq_iInter_nat.mp hVo.isClosed_compl.isGδ
  have hVF :
      ⋃ n : ℕ, BingHanner.val ⁻¹' (U n)ᶜ = (BingHanner.val ⁻¹' V : Set (BingHanner X A)) := by
    rw [← preimage_iUnion, ← compl_iInter, ← hVc, compl_compl]
  let H : Option D → Set (BingHanner X A) := fun i ↦ match i with
    | none => BingHanner.val ⁻¹' V
    | some d => {BingHanner.of d.1}
  refine ⟨Option D, H, ?_, ?_, ?_, fun z ↦ ?_⟩
  · rintro (_ | d)
    · exact hVo.preimage continuous_val_bingHanner
    · exact isOpen_singleton_bingHanner (hDA d.2)
  · rintro (_ | d)
    · exact ⟨fun n ↦ BingHanner.val ⁻¹' (U n)ᶜ,
        fun n ↦ (hUo n).isClosed_compl.preimage continuous_val_bingHanner, hVF⟩
    · exact ⟨fun _ ↦ {BingHanner.of d.1}, fun _ ↦ isClosed_singleton, iUnion_const _⟩
  · ext z; simp only [H, iUnion_option, mem_union, mem_preimage, mem_iUnion, mem_singleton_iff]
    have hGW' : G = BingHanner.val ⁻¹' W := hGW
    rw [hGW', ← hWV, preimage_union, mem_union, mem_preimage, mem_preimage]
    exact or_congr_right ⟨fun ⟨d, hd⟩ ↦ hd ▸ d.2,
      fun hzD ↦ ⟨⟨z.val, hzD⟩, (BingHanner.of_val z).symm⟩⟩
  · have hzW : z.1.val ∈ W := by simpa [W, hGW] using z.2
    by_cases hzV : z.1.val ∈ V
    · let N : Set G := (Subtype.val : G → BingHanner X A) ⁻¹' (BingHanner.val ⁻¹' V)
      have hNo : IsOpen N :=
        (hVo.preimage continuous_val_bingHanner).preimage continuous_subtype_val
      refine ⟨N, hNo.mem_nhds hzV, (finite_singleton none).subset fun i hi ↦ ?_⟩
      rcases i with _ | d
      · rfl
      · obtain ⟨w, hwd, hwV⟩ := hi; change w.1 = BingHanner.of d.1 at hwd
        change w.1.val ∈ V at hwV; rw [hwd, BingHanner.val_of] at hwV; exact (d.2.2 hwV).elim
    · have hzD : z.1.val ∈ D := ⟨hzW, hzV⟩; let d₀ : D := ⟨z.1.val, hzD⟩
      let N : Set G := (Subtype.val : G → BingHanner X A) ⁻¹' {BingHanner.of d₀.1}
      have hNo : IsOpen N :=
        (isOpen_singleton_bingHanner (hDA hzD)).preimage continuous_subtype_val
      refine ⟨N, hNo.mem_nhds (BingHanner.of_val z.1).symm,
        (finite_singleton (some d₀)).subset fun i hi ↦ ?_⟩
      rcases i with _ | d
      · obtain ⟨w, hwV, hwd₀⟩ := hi; change w.1.val ∈ V at hwV
        change w.1 = BingHanner.of z.1.val at hwd₀
        rw [hwd₀, BingHanner.val_of] at hwV; exact (hzV hwV).elim
      · obtain ⟨w, hwd, hwd₀⟩ := hi; change w.1 = BingHanner.of d.1 at hwd
        change w.1 = BingHanner.of d₀.1 at hwd₀
        exact mem_singleton_iff.mpr
          (congrArg some (Subtype.ext (BingHanner.of_injective (hwd.symm.trans hwd₀))))

/-- Over any metric space `X`, $\dim(X_A) = \max(\dim A, \dim(X \setminus A))$. -/
theorem coveringDim_bingHanner (A : Set X) :
    coveringDim (BingHanner X A) =
      max (coveringDim A) (coveringDim (BingHanner.val ⁻¹' Aᶜ : Set (BingHanner X A))) := by
  rw [coveringDim_eq_max_of_isClosed (isClosed_preimage_bingHanner (A := A)),
    (bingHannerCoreHomeomorph A).coveringDim_congr]
  rfl

/-- Over any nonempty metric space `X`, $\dim(X_A) = \max(0, \dim A)$. -/
theorem coveringDim_bingHanner_eq_max_zero [Nonempty X] (A : Set X) :
    coveringDim (BingHanner X A) = max 0 (coveringDim A) := by
  rw [coveringDim_bingHanner]; set C : Set (BingHanner X A) := BingHanner.val ⁻¹' Aᶜ
  have : DiscreteTopology C := isDiscrete_iff_discreteTopology.mp isDiscrete_compl_bingHanner
  rcases isEmpty_or_nonempty C with hC | hC
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀A : x₀ ∈ A := by by_contra hx₀; exact hC.false ⟨BingHanner.of x₀, hx₀⟩
    have : Nonempty A := ⟨⟨x₀, hx₀A⟩⟩
    rw [coveringDim_of_isEmpty C, max_bot_right, max_eq_right (coveringDim_nonneg_of_nonempty A)]
  · rw [coveringDim_eq_zero_of_discreteTopology C, max_comm]

/-- Over any metric space `X`, if $A$ is nonempty then $\dim(X_A) = \dim A$. -/
theorem coveringDim_bingHanner_of_nonempty {A : Set X} (hA : A.Nonempty) :
    coveringDim (BingHanner X A) = coveringDim A := by
  have : Nonempty X := hA.nonempty; have : Nonempty A := hA.to_subtype
  rw [coveringDim_bingHanner_eq_max_zero, max_eq_right (coveringDim_nonneg_of_nonempty A)]
end Metric
end PseudoMetricAndMetric

section DescriptiveAndCovering
private lemma isDiscrete_of_subset_compl_bingHanner {X : Type u} [TopologicalSpace X] {A : Set X}
    {S : Set (BingHanner X A)} (hS : S ⊆ BingHanner.val ⁻¹' Aᶜ) : IsDiscrete S :=
  isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy ↦
    ⟨{y}, isOpen_singleton_bingHanner (hS hy),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)⟩

private lemma isCompact_preimage_bingHanner_of_subset {X : Type u} [TopologicalSpace X]
    {A K : Set X} (hK : IsCompact K) (hKA : K ⊆ A) :
    IsCompact (BingHanner.val ⁻¹' K : Set (BingHanner X A)) := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} W hWo hKW ↦ ?_
  choose V hVo D hDA hW using fun i ↦ isOpen_bingHanner_iff.mp (hWo i)
  have hKV : K ⊆ ⋃ i, V i := fun x hxK ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hKW (show BingHanner.of x ∈ BingHanner.val ⁻¹' K from hxK))
    rw [hW i] at hxi; exact mem_iUnion.mpr ⟨i, hxi.resolve_right fun hxD ↦ hDA i hxD (hKA hxK)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVo hKV
  exact ⟨s, fun z hzK ↦ let ⟨i, hi, hzV⟩ := mem_iUnion₂.mp (hs hzK)
    mem_iUnion₂.mpr ⟨i, hi, by rw [hW i]; exact Or.inl hzV⟩⟩

private lemma not_countable_range_of_cantor_injective {X : Type u} {f : (ℕ → Bool) → X}
    (hfinj : Injective f) (hcnt : (range f).Countable) : False := by
  classical
  have : Countable (ℕ → Bool) := (Equiv.ofInjective f hfinj).countable_iff.mpr hcnt.to_subtype
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  exact cantor_surjective (fun n : ℕ ↦ {k : ℕ | g n k = true}) fun S ↦ by
    obtain ⟨n, hn⟩ := hg fun k ↦ decide (k ∈ S); exact ⟨n, Set.ext fun k ↦ by simp [hn]⟩

/-- On a perfectly normal space `X`, `BingHanner X A` is $G_\delta$-closed if and only if $A$ is a
$G_\delta$-set in `X`. -/
theorem gDeltaClosedSpace_bingHanner_iff {X : Type u} [TopologicalSpace X]
    [PerfectlyNormalSpace X] {A : Set X} :
    GDeltaClosedSpace (BingHanner X A) ↔ IsGδ A := by
  refine ⟨fun _ ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨W, hWo, hWA⟩ := isGδ_iff_eq_iInter_nat.mp
      (GDeltaClosedSpace.isGδ_of_isClosed (isClosed_preimage_bingHanner (A := A)))
    choose V hVo D hDA hW using fun n ↦ isOpen_bingHanner_iff.mp (hWo n)
    refine isGδ_iff_eq_iInter_nat.mpr ⟨V, hVo, Set.ext fun x ↦ ⟨fun hxA ↦ mem_iInter.mpr fun n ↦ ?_,
      fun hxV ↦ ?_⟩⟩
    · have hxW : BingHanner.of x ∈ W n :=
        mem_iInter.mp (hWA ▸ (hxA : BingHanner.of x ∈ BingHanner.val ⁻¹' A)) n
      rw [hW n] at hxW; exact hxW.resolve_right fun hxD ↦ hDA n hxD hxA
    · have hof : BingHanner.of x ∈ ⋂ n, W n := mem_iInter.mpr fun n ↦ by
        rw [hW n]; exact Or.inl (mem_iInter.mp hxV n)
      rwa [← hWA] at hof
  · obtain ⟨O, hOo, hAO⟩ := isGδ_iff_eq_iInter_nat.mp hA
    rw [gDeltaClosedSpace_iff_forall_isOpen_fsigma]; intro W hWo
    obtain ⟨V, hVo, D, hDA, rfl⟩ := isOpen_bingHanner_iff.mp hWo; rw [preimage_union]
    have hVF :
        PaperLib.Descriptive.IsBoldfaceSigma0 2 (BingHanner.val ⁻¹' V : Set (BingHanner X A)) :=
      ((gDeltaClosedSpace_iff_forall_isOpen_fsigma.mp
        (inferInstance : GDeltaClosedSpace X)) hVo).preimage continuous_val_bingHanner
    have hDF :
        PaperLib.Descriptive.IsBoldfaceSigma0 2 (BingHanner.val ⁻¹' D : Set (BingHanner X A)) := by
      refine PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
        ⟨fun n ↦ BingHanner.val ⁻¹' (D \ O n), fun n ↦ ?_, ?_⟩
      · rw [← isOpen_compl_iff, ← preimage_compl]
        refine isOpen_bingHanner_iff.mpr
          ⟨O n, hOo n, (O n)ᶜ \ D, fun x hx hxA ↦ hx.1 (mem_iInter.mp (hAO ▸ hxA) n), ?_⟩
        ext z; simp only [mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_union]; tauto
      · ext z; simp only [mem_preimage, mem_iUnion, Set.mem_sdiff]
        refine ⟨fun hzD ↦ ?_, fun ⟨_, hzD, _⟩ ↦ hzD⟩
        let x : X := z.val; have hxA : x ∉ A := hDA hzD
        rw [hAO, mem_iInter, not_forall] at hxA; obtain ⟨n, hxn⟩ := hxA; exact ⟨n, hzD, hxn⟩
    exact hVF.union hDF

/-- On a hereditarily Lindelöf space `X`, `BingHanner X A` is Lindelöf if and only if every closed
subset $F \subseteq X \setminus A$ of $X$ is countable. -/
theorem lindelofSpace_bingHanner_iff {X : Type u} [TopologicalSpace X]
    [HereditarilyLindelofSpace X] {A : Set X} :
    LindelofSpace (BingHanner X A) ↔ ∀ F : Set X, IsClosed F → F ⊆ Aᶜ → F.Countable := by
  refine ⟨fun _ F hFc hFA ↦ ?_, fun hF ↦ ?_⟩
  · have hcnt := ((hFc.preimage (continuous_val_bingHanner (A := A))).isLindelof
      ).countable_of_isDiscrete (isDiscrete_of_subset_compl_bingHanner (preimage_mono hFA))
    simpa [BingHanner.image_val_preimage] using hcnt.image BingHanner.val
  · rw [← isLindelof_univ_iff]
    refine isLindelof_of_countable_subcover fun {ι} W hWo hWcov ↦ ?_
    choose V hVo D hDA hW using fun i ↦ isOpen_bingHanner_iff.mp (hWo i)
    have hAV : A ⊆ ⋃ i, V i := fun x hxA ↦ by
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hWcov (mem_univ (BingHanner.of x))); rw [hW i] at hxi
      exact mem_iUnion.mpr ⟨i, hxi.resolve_right fun hxD ↦ hDA i hxD hxA⟩
    obtain ⟨t₁, ht₁c, hAt₁⟩ :=
      (HereditarilyLindelofSpace.isLindelof A).elim_countable_subcover V hVo hAV
    let F : Set X := (⋃ i ∈ t₁, V i)ᶜ
    have hFcnt : F.Countable :=
      hF F (isOpen_biUnion fun i _ ↦ hVo i).isClosed_compl (compl_subset_compl.mpr hAt₁)
    choose g hg using fun x : X ↦ mem_iUnion.mp (hWcov (mem_univ (BingHanner.of x)))
    refine ⟨t₁ ∪ g '' F, ht₁c.union (hFcnt.image g), fun z _ ↦ ?_⟩
    by_cases hz : z.val ∈ ⋃ i ∈ t₁, V i
    · obtain ⟨i, hit₁, hzVi⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨i, Or.inl hit₁, by rw [hW i]; exact Or.inl hzVi⟩
    · exact mem_iUnion₂.mpr ⟨g z.val, Or.inr (mem_image_of_mem g hz), by simpa using hg z.val⟩

/-- On a locally compact Polish space `X`, `BingHanner X A` is $\sigma$-compact if and only if
$A \in \boldsymbol{\Sigma}^0_2$ in `X` and $X \setminus A$ is countable. -/
theorem sigmaCompactSpace_bingHanner_iff {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [LocallyCompactSpace X] {A : Set X} :
    SigmaCompactSpace (BingHanner X A) ↔
      PaperLib.Descriptive.IsBoldfaceSigma0 2 A ∧ (Aᶜ : Set X).Countable := by
  have hT2 : T2Space X := by
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X; infer_instance
  refine ⟨fun _ ↦ ?_, fun ⟨hA, hAc⟩ ↦ ?_⟩
  · have hAsig : IsSigmaCompact A := by
      have hpre : IsSigmaCompact (BingHanner.val ⁻¹' A : Set (BingHanner X A)) :=
        isSigmaCompact_univ.of_isClosed_subset isClosed_preimage_bingHanner (subset_univ _)
      simpa [BingHanner.image_val_preimage] using hpre.image continuous_val_bingHanner
    obtain ⟨K, hKc, hKA⟩ := hAsig
    have hAF : PaperLib.Descriptive.IsBoldfaceSigma0 2 A :=
      PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr
        ⟨K, fun n ↦ (hKc n).isClosed, hKA.symm⟩
    refine ⟨hAF, ?_⟩; by_contra hunc
    let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩
    obtain ⟨f, hfr, hfc, hfinj⟩ := MeasurableSet.exists_nat_bool_injection_of_not_countable
      hAF.isBoldfacePi0_compl.measurableSet hunc
    have hrlind : IsLindelof (BingHanner.val ⁻¹' range f : Set (BingHanner X A)) :=
      ((isCompact_range hfc).isClosed.preimage continuous_val_bingHanner).isLindelof
    have hrcnt : (range f).Countable := by
      simpa [BingHanner.image_val_preimage] using (hrlind.countable_of_isDiscrete
        (isDiscrete_of_subset_compl_bingHanner (preimage_mono hfr))).image BingHanner.val
    exact not_countable_range_of_cantor_injective hfinj hrcnt
  · obtain ⟨F, hFc, hAF⟩ := PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hA
    have hAsig : IsSigmaCompact (BingHanner.val ⁻¹' A : Set (BingHanner X A)) := by
      let S : ℕ × ℕ → Set (BingHanner X A) :=
        fun p ↦ BingHanner.val ⁻¹' (F p.1 ∩ compactCovering X p.2)
      have hScomp : ∀ p, IsCompact (S p) := fun p ↦
        isCompact_preimage_bingHanner_of_subset
          ((isCompact_compactCovering X p.2).inter_left (hFc p.1))
          (inter_subset_left.trans (hAF.symm ▸ subset_iUnion F p.1))
      have hSeq : (⋃ p : ℕ × ℕ, S p) = BingHanner.val ⁻¹' A := by
        ext z; simp only [S, mem_iUnion, Prod.exists, mem_preimage, mem_inter_iff]
        let x : X := z.val; change (∃ n m, x ∈ F n ∧ x ∈ compactCovering X m) ↔ x ∈ A
        rw [hAF, mem_iUnion]; exact ⟨fun ⟨n, _, hxF, _⟩ ↦ ⟨n, hxF⟩,
          fun ⟨n, hxF⟩ ↦ ⟨n, _, hxF, (exists_mem_compactCovering x).choose_spec⟩⟩
      exact hSeq ▸ isSigmaCompact_iUnion_of_isCompact S hScomp
    have hAcsig : IsSigmaCompact (BingHanner.val ⁻¹' Aᶜ : Set (BingHanner X A)) := by
      have : Countable (Aᶜ : Set X) := hAc.to_subtype
      have hceq : (⋃ x : (Aᶜ : Set X), ({BingHanner.of x.1} : Set (BingHanner X A))) =
          BingHanner.val ⁻¹' Aᶜ := by
        ext z; simp only [mem_iUnion, mem_singleton_iff, mem_preimage]
        exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hz ↦ ⟨⟨z.val, hz⟩, (BingHanner.of_val z).symm⟩⟩
      exact hceq ▸ isSigmaCompact_iUnion_of_isCompact _ fun _ ↦ isCompact_singleton
    rw [← isSigmaCompact_univ_iff]
    have huniv : (⋃ b : Bool, cond b
        (BingHanner.val ⁻¹' A : Set (BingHanner X A)) (BingHanner.val ⁻¹' Aᶜ)) = univ := by
      ext z; simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_preimage,
        mem_compl_iff, mem_univ, iff_true]; exact (em (z.val ∈ A)).symm
    rw [← huniv]
    exact isSigmaCompact_iUnion _ fun b ↦ by cases b <;> [exact hAcsig; exact hAsig]

/-- The Michael line $\mathbb{R}_{\mathbb{Q}} := \mathrm{BingHanner}\,\mathbb{R}\,\mathbb{Q}$ is
hereditarily collectionwise normal. -/
theorem hereditarilyCollectionwiseNormalSpace_michaelLine :
    HereditarilyCollectionwiseNormalSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := inferInstance

/-- The Michael line $\mathbb{R}_{\mathbb{Q}} := \mathrm{BingHanner}\,\mathbb{R}\,\mathbb{Q}$ is
paracompact. -/
theorem paracompactSpace_michaelLine :
    ParacompactSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := inferInstance

/-- The Michael line $\mathbb{R}_{\mathbb{Q}} := \mathrm{BingHanner}\,\mathbb{R}\,\mathbb{Q}$ is
totally normal. -/
theorem totallyNormalSpace_michaelLine :
    TotallyNormalSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := inferInstance

/-- The Michael line $\mathbb{R}_{\mathbb{Q}}$ is not $G_\delta$-closed. -/
theorem not_gDeltaClosedSpace_michaelLine :
    ¬ GDeltaClosedSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := by
  rw [gDeltaClosedSpace_bingHanner_iff]; intro hG
  obtain ⟨U, hUo, hUQ⟩ := isGδ_iff_eq_iInter_nat.mp hG
  let F : ℕ ⊕ ℚ → Set ℝ := Sum.elim U fun q ↦ {(q : ℝ)}ᶜ
  have hFo : ∀ i, IsOpen (F i) := Sum.forall.mpr ⟨hUo, fun _ ↦ isOpen_compl_singleton⟩
  have hFd : ∀ i, Dense (F i) := Sum.forall.mpr
    ⟨fun n ↦ Rat.denseRange_cast.mono (hUQ ▸ iInter_subset U n),
      fun q ↦ dense_compl_singleton (q : ℝ)⟩
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hFo hFd).nonempty
  obtain ⟨q, rfl⟩ : x ∈ Set.range ((↑) : ℚ → ℝ) :=
    hUQ ▸ mem_iInter.mpr fun n ↦ mem_iInter.mp hx (Sum.inl n)
  exact mem_iInter.mp hx (Sum.inr q) rfl

/-- The Michael line $\mathbb{R}_{\mathbb{Q}}$ is not $\sigma$-compact. -/
theorem not_sigmaCompactSpace_michaelLine :
    ¬ SigmaCompactSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := by
  rw [sigmaCompactSpace_bingHanner_iff]; rintro ⟨-, hAc⟩
  have huniv : (univ : Set ℝ) = Set.range ((↑) : ℚ → ℝ) ∪ (Set.range ((↑) : ℚ → ℝ))ᶜ :=
    (union_compl_self _).symm
  exact not_countable_univ (huniv ▸ (countable_range ((↑) : ℚ → ℝ)).union hAc)

/-- The Michael line $\mathbb{R}_{\mathbb{Q}}$ is not Lindelöf. -/
theorem not_lindelofSpace_michaelLine :
    ¬ LindelofSpace (BingHanner ℝ (Set.range ((↑) : ℚ → ℝ))) := by
  rw [lindelofSpace_bingHanner_iff]; intro hF
  have hQ_fsigma : PaperLib.Descriptive.IsBoldfaceSigma0 2 (Set.range ((↑) : ℚ → ℝ)) := by
    have heq : Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, {(q : ℝ)} := by ext x; simp [eq_comm]
    rw [heq]; exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion fun _ ↦
      (PaperLib.Descriptive.isBoldfacePi0_one_iff.mpr isClosed_singleton).isBoldfaceSigma0_succ
  have hunc : ¬ ((Set.range ((↑) : ℚ → ℝ))ᶜ : Set ℝ).Countable := fun hAc ↦ by
    have huniv : (univ : Set ℝ) = Set.range ((↑) : ℚ → ℝ) ∪ (Set.range ((↑) : ℚ → ℝ))ᶜ :=
      (union_compl_self _).symm
    exact not_countable_univ (huniv ▸ (countable_range ((↑) : ℚ → ℝ)).union hAc)
  obtain ⟨f, hfr, hfc, hfinj⟩ := MeasurableSet.exists_nat_bool_injection_of_not_countable
    hQ_fsigma.isBoldfacePi0_compl.measurableSet hunc
  exact not_countable_range_of_cantor_injective hfinj
    (hF (range f) (isCompact_range hfc).isClosed hfr)
end DescriptiveAndCovering
end

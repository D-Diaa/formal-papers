module

public import PaperLib.Topology.CompactOpen.CoreCompact
public import PaperLib.Topology.DomainTopology.CoSober
public import PaperLib.Topology.DomainTopology.UpperVietoris
public import PaperLib.Topology.Order.SorgenfreyLine
public import PaperLib.Topology.Sets.LowerPowerspace
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Sober

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Consonance, Co-Consonance, Upper-Topology Sobriety, and Powerspace Bases

This module develops consonance (`TopologicalSpace.IsConsonant`) and co-consonance
(`TopologicalSpace.IsCoConsonant`) of topological spaces in non-Hausdorff and domain-theoretic
topology, together with upper-topology sobriety of complete lattices, strong compactness,
powerspace closed diamonds, finite diamond intersection bases, principal closed-singleton
embeddings, and `[Nontrivial]` separating witnesses.

## Main declarations

- `Topology.IsUpper.quasiSober`, `Topology.WithUpper.instQuasiSoberOfCompleteLattice`:
  unconditional quasi-sobriety of complete lattices equipped with the upper topology, with generic
  point `WithUpper.toUpper (sSup (WithUpper.ofUpper '' F))` for irreducible closed `F`.
- `TopologicalSpace.IsConsonant`, `TopologicalSpace.isConsonant_def`,
  `TopologicalSpace.isConsonant_iff`, `TopologicalSpace.isConsonant_iff_nonempty`,
  `TopologicalSpace.Opens.upperKuratowski`, `TopologicalSpace.Opens.upperKuratowski_def`,
  `TopologicalSpace.Opens.isOpen_upperKuratowski_openNhdsOfSet`,
  `TopologicalSpace.Opens.isTopologicalBasis_upperKuratowski`,
  `TopologicalSpace.Opens.scott_le_upperKuratowski`,
  `TopologicalSpace.isConsonant_iff_scott_eq_upperKuratowski`,
  `Homeomorph.isConsonant`, `Homeomorph.isConsonant_iff`: consonant spaces, coincidence of the
  Scott and upper Kuratowski topologies on `Opens X`, and homeomorphism invariance.
- `TopologicalSpace.IsConsonant.of_locallyCompactSpace`,
  `TopologicalSpace.locallyCompactSpace_iff_coreCompactSpace_and_isConsonant`: equivalence
  `LocallyCompactSpace X ↔ PaperLib.CoreCompactSpace X ∧ IsConsonant X`.
- `TopologicalSpace.SorgenfreyLine.not_exists_strictMono_of_isCompact`,
  `TopologicalSpace.SorgenfreyLine.exists_max_of_isCompact`,
  `TopologicalSpace.SorgenfreyLine.countable_of_isCompact`,
  `TopologicalSpace.SorgenfreyLine.instHereditarilyLindelofSpace`,
  `TopologicalSpace.SorgenfreyLine.countable_sdiff_interior_image`,
  `TopologicalSpace.not_isConsonant_sorgenfreyLine`: countability of compact subsets of the
  Sorgenfrey line, hereditary Lindelöfness, countability of non-interior boundary points of open
  images, and Bouziad–Costantini–Vitolo non-consonance of `SorgenfreyLine`.
- `TopologicalSpace.IsCoConsonant`, `TopologicalSpace.isCoConsonant_def`,
  `TopologicalSpace.isCoConsonant_iff`, `TopologicalSpace.Opens.scott_le_upper`,
  `TopologicalSpace.isCoConsonant_iff_scott_eq_upper`,
  `Homeomorph.isCoConsonant`, `Homeomorph.isCoConsonant_iff`: co-consonant spaces, coincidence of
  the Scott and upper topologies on `Opens X`, and homeomorphism invariance.
- `TopologicalSpace.IsStronglyCompact`, `TopologicalSpace.isStronglyCompact_def`,
  `TopologicalSpace.isStronglyCompact_iff`,
  `TopologicalSpace.IsCoConsonant.isStronglyCompact_of_isCompact`,
  `TopologicalSpace.IsStronglyCompact.finite_of_t1Space`: strong compactness of compact sets in
  co-consonant spaces and finiteness of strongly compact sets in $T_1$ spaces.
- `TopologicalSpace.UpperVietorisSpace.lowerDiamond`,
  `TopologicalSpace.UpperVietorisSpace.lowerDiamond_def`,
  `TopologicalSpace.UpperVietorisSpace.mem_lowerDiamond_iff`,
  `TopologicalSpace.UpperVietorisSpace.compl_upperBox_compl`,
  `TopologicalSpace.UpperVietorisSpace.isClosed_lowerDiamond`,
  `TopologicalSpace.LowerPowerspace.isTopologicalBasis_finset_iInter_diamond`,
  `TopologicalSpace.LowerPowerspace.isTopologicalBasis_finset_opens_iInter_diamond`,
  `TopologicalSpace.LowerPowerspace.principalClosed`,
  `TopologicalSpace.LowerPowerspace.principalClosed_def`,
  `TopologicalSpace.LowerPowerspace.coe_principalClosed`,
  `TopologicalSpace.LowerPowerspace.preimage_principalClosed_diamond`,
  `TopologicalSpace.LowerPowerspace.continuous_principalClosed`,
  `TopologicalSpace.LowerPowerspace.isInducing_principalClosed`,
  `TopologicalSpace.LowerPowerspace.injective_principalClosed_iff`,
  `TopologicalSpace.LowerPowerspace.isEmbedding_principalClosed`,
  `TopologicalSpace.LowerPowerspace.isEmbedding_principalClosed_iff`: powerspace closed diamonds,
  finite diamond intersection bases, and principal closed-singleton embedding.
- `TopologicalSpace.nontrivial_prop`, `TopologicalSpace.isConsonant_prop`,
  `TopologicalSpace.isCoConsonant_bool`, `TopologicalSpace.isConsonant_real`,
  `TopologicalSpace.not_isStronglyCompact_Icc_real`, `TopologicalSpace.not_isCoConsonant_real`,
  `TopologicalSpace.isConsonant_cofinite_nat`, `TopologicalSpace.not_isCoConsonant_cofinite_nat`,
  `TopologicalSpace.not_isCoConsonant_sorgenfreyLine`: `[Nontrivial]` positive and negative
  separating witnesses on `Prop`, `Bool`, `ℝ`, `CofiniteTopology ℕ`, and `SorgenfreyLine`.
-/

public section

open Filter Function Set TopologicalSpace Topology
open scoped ENNReal MeasureTheory

/-! ### 1. Upper Topology Sobriety -/

namespace Topology

private lemma exists_mem_inter_of_generateOpen_Iic_compl {α : Type*} [Preorder α]
    [TopologicalSpace α] [IsUpper α] {F : Set α} (hF : IsIrreducible F) (c : α)
    (hc : ∀ a : α, ¬ c ≤ a → ∃ x ∈ F, ¬ x ≤ a) :
    ∀ s : Set α, GenerateOpen {t : Set α | ∃ a : α, (Iic a)ᶜ = t} s →
      c ∈ s → (F ∩ s).Nonempty := by
  intro s hs
  induction hs with
  | basic _ ht =>
    rintro hmem
    rcases ht with ⟨a, rfl⟩
    exact hc a hmem
  | univ =>
    rintro _
    rw [inter_univ]
    exact hF.nonempty
  | inter u v hu hv ihu ihv =>
    rintro ⟨hcu, hcv⟩
    exact hF.isPreirreducible u v (IsUpper.isOpen_iff_generate_Iic_compl.mpr hu)
      (IsUpper.isOpen_iff_generate_Iic_compl.mpr hv) (ihu hcu) (ihv hcv)
  | sUnion 𝒮 _ ih =>
    rintro hmem
    obtain ⟨t, ht𝒮, hct⟩ := mem_sUnion.mp hmem
    obtain ⟨x, hxF, hxt⟩ := ih t ht𝒮 hct
    exact ⟨x, hxF, mem_sUnion_of_mem hxt ht𝒮⟩

namespace IsUpper

/-- Every complete lattice equipped with the upper topology `Topology.IsUpper` is quasi-sober,
with generic point `sSup F` for any nonempty irreducible closed subset `F`. -/
theorem quasiSober {L : Type*} [CompleteLattice L] [TopologicalSpace L] [IsUpper L] :
    QuasiSober L where
  sober {F} hFirr hFcl := by
    refine ⟨sSup F, ?_⟩
    rw [isGenericPoint_def, closure_singleton]
    have hsSup_mem : sSup F ∈ F := by
      by_contra hsSup
      have hc : ∀ a : L, ¬ sSup F ≤ a → ∃ x ∈ F, ¬ x ≤ a := fun a ha ↦ by
        rw [sSup_le_iff] at ha
        push Not at ha
        exact ha
      obtain ⟨x, hxF, hxFc⟩ := exists_mem_inter_of_generateOpen_Iic_compl hFirr (sSup F) hc Fᶜ
        (isOpen_iff_generate_Iic_compl.mp hFcl.isOpen_compl) hsSup
      exact hxFc hxF
    exact Subset.antisymm ((isLowerSet_of_isClosed hFcl).Iic_subset hsSup_mem)
      fun _ hx ↦ le_sSup hx

end IsUpper

namespace WithUpper

/-- Every complete lattice `L` equipped with the upper topology `Topology.WithUpper L` is
quasi-sober, with generic point `WithUpper.toUpper (sSup (WithUpper.ofUpper '' F))` for any
nonempty irreducible closed subset `F`. -/
instance instQuasiSoberOfCompleteLattice (L : Type*) [CompleteLattice L] :
    QuasiSober (Topology.WithUpper L) where
  sober {F} hFirr hFcl := by
    let c : WithUpper L := WithUpper.toUpper (sSup (WithUpper.ofUpper '' F))
    refine ⟨c, ?_⟩
    rw [isGenericPoint_def, IsUpper.closure_singleton]
    have hc_mem : c ∈ F := by
      by_contra hc
      have hcrit : ∀ a : WithUpper L, ¬ c ≤ a → ∃ x ∈ F, ¬ x ≤ a := fun a ha ↦ by
        have hnotle : ¬ (sSup (WithUpper.ofUpper '' F) ≤ WithUpper.ofUpper a) := fun hle ↦
          ha (WithUpper.ofUpper_le_ofUpper.mp hle)
        rw [sSup_le_iff] at hnotle
        push Not at hnotle
        obtain ⟨_, ⟨x, hxF, rfl⟩, hxa⟩ := hnotle
        exact ⟨x, hxF, fun hle ↦ hxa (WithUpper.ofUpper_le_ofUpper.mpr hle)⟩
      obtain ⟨x, hxF, hxFc⟩ := exists_mem_inter_of_generateOpen_Iic_compl hFirr c hcrit Fᶜ
        (IsUpper.isOpen_iff_generate_Iic_compl.mp hFcl.isOpen_compl) hc
      exact hxFc hxF
    refine Subset.antisymm ((IsUpper.isLowerSet_of_isClosed hFcl).Iic_subset hc_mem) fun x hx ↦ ?_
    exact WithUpper.ofUpper_le_ofUpper.mp (le_sSup (mem_image_of_mem WithUpper.ofUpper hx))

end WithUpper

end Topology

/-! ### 2. Consonance and Local Compactness Equivalence -/

namespace TopologicalSpace

section Consonance

/-- A topological space $X$ is *consonant* (Dolecki–Greco–Lechicki) if every Scott-open family
$\mathcal{F}$ of open subsets of $X$ is a union of compact-open filters $\{V \mid Q \subseteq V\}$
indexed by compact saturated subsets $Q \subseteq X$. -/
@[expose] def IsConsonant (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
    ∀ U ∈ ℱ, ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
      ∀ V : Opens X, Q ⊆ (V : Set X) → V ∈ ℱ

/-- Definitional formula for `TopologicalSpace.IsConsonant`. -/
theorem isConsonant_def (X : Type*) [TopologicalSpace X] :
    IsConsonant X =
      (∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
        ∀ U ∈ ℱ, ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
          ∀ V : Opens X, Q ⊆ (V : Set X) → V ∈ ℱ) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsConsonant`. -/
@[simp, grind =]
theorem isConsonant_iff {X : Type*} [TopologicalSpace X] :
    IsConsonant X ↔
      ∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
        ∀ U ∈ ℱ, ∃ Q : Set X, IsCompactSaturated Q ∧ Q ⊆ (U : Set X) ∧
          ∀ V : Opens X, Q ⊆ (V : Set X) → V ∈ ℱ :=
  Iff.rfl

/-- A topological space $X$ is consonant if and only if for every Scott-open family
$\mathcal{F}$ of open sets and every nonempty $U \in \mathcal{F}$, there exists a nonempty compact
saturated subset $Q \in \mathcal{Q}^*(X)$ with $Q \subseteq U$ and $\{V \mid Q \subseteq V\}
\subseteq \mathcal{F}$. -/
theorem isConsonant_iff_nonempty {X : Type*} [TopologicalSpace X] :
    IsConsonant X ↔
      ∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
        ∀ U ∈ ℱ, (U : Set X).Nonempty →
          ∃ Q ∈ nonemptyCompactSaturateds X, Q ⊆ (U : Set X) ∧
            ∀ V : Opens X, Q ⊆ (V : Set X) → V ∈ ℱ := by
  rw [isConsonant_iff]
  constructor
  · intro hX ℱ hℱ U hU hUne
    obtain ⟨Q, hQcs, hQU, hQℱ⟩ := hX hℱ U hU
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · obtain ⟨x, hxU⟩ := hUne
      exact ⟨nhdsKer ({x} : Set X), nhdsKer_singleton_mem_nonemptyCompactSaturateds x,
        U.isOpen.nhdsKer_subset.mpr (singleton_subset_iff.mpr hxU),
        fun V _ ↦ hQℱ V (empty_subset _)⟩
    · exact ⟨Q, ⟨hQne, hQcs⟩, hQU, hQℱ⟩
  · intro hX ℱ hℱ U hU
    rcases (U : Set X).eq_empty_or_nonempty with hUempty | hUne
    · refine ⟨∅, isCompactSaturated_empty, empty_subset _, fun V _ ↦ ?_⟩
      have hUV : U ≤ V := fun x hx ↦ False.elim (by
        have hx' : x ∈ (U : Set X) := hx
        rw [hUempty] at hx'
        exact hx')
      exact (PaperLib.Topology.isOpen_scott_univ_iff.mp hℱ).1 hUV hU
    · obtain ⟨Q, hQmem, hQU, hQℱ⟩ := hX hℱ U hU hUne
      exact ⟨Q, hQmem.2, hQU, hQℱ⟩

namespace Opens

/-- The *upper Kuratowski topology* on `TopologicalSpace.Opens X`, generated by the open
neighborhood families `PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q =
{U : Opens X | Q ⊆ (U : Set X)}` as `Q` ranges over compact subsets of `X`. -/
@[expose, instance_reducible]
def upperKuratowski (X : Type*) [TopologicalSpace X] : TopologicalSpace (Opens X) :=
  TopologicalSpace.generateFrom
    {ℬ : Set (Opens X) |
      ∃ Q : Set X, IsCompact Q ∧ ℬ = PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q}

/-- Definitional formula for `TopologicalSpace.Opens.upperKuratowski`. -/
theorem upperKuratowski_def (X : Type*) [TopologicalSpace X] :
    upperKuratowski X =
      TopologicalSpace.generateFrom
        {ℬ : Set (Opens X) |
          ∃ Q : Set X, IsCompact Q ∧ ℬ = PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q} :=
  rfl

/-- For every compact subset `Q ⊆ X`, `PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q` is open in
`Opens.upperKuratowski X`. -/
theorem isOpen_upperKuratowski_openNhdsOfSet {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) :
    IsOpen[upperKuratowski X] (PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q) :=
  isOpen_generateFrom_of_mem ⟨Q, hQ, rfl⟩

/-- The family `{PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q | IsCompact Q}` forms a
topological basis for `Opens.upperKuratowski X`. -/
theorem isTopologicalBasis_upperKuratowski (X : Type*) [TopologicalSpace X] :
    @IsTopologicalBasis (Opens X) (upperKuratowski X)
      {ℬ : Set (Opens X) |
        ∃ Q : Set X, IsCompact Q ∧ ℬ = PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q} := by
  let _ : TopologicalSpace (Opens X) := upperKuratowski X
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ U ⟨h₁, h₂⟩
    refine ⟨PaperLib.TopologicalSpace.Opens.openNhdsOfSet (Q₁ ∪ Q₂),
      ⟨Q₁ ∪ Q₂, hQ₁.union hQ₂, rfl⟩, union_subset h₁ h₂, ?_⟩
    exact fun _ hV ↦ ⟨subset_union_left.trans hV, subset_union_right.trans hV⟩
  · refine eq_univ_of_forall fun _ ↦ ?_
    refine mem_sUnion.mpr ⟨PaperLib.TopologicalSpace.Opens.openNhdsOfSet ∅,
      ⟨∅, isCompact_empty, rfl⟩, empty_subset _⟩

/-- The Scott topology on `Opens X` is always finer than `Opens.upperKuratowski X`. -/
theorem scott_le_upperKuratowski (X : Type*) [TopologicalSpace X] :
    Topology.scott (Opens X) Set.univ ≤ upperKuratowski X :=
  le_generateFrom fun _ ↦ by
    rintro ⟨Q, hQ, rfl⟩
    exact PaperLib.TopologicalSpace.Opens.isOpen_scott_openNhdsOfSet hQ

end Opens

/-- A topological space $X$ is consonant if and only if the Scott topology on `Opens X` coincides
with the upper Kuratowski topology `Opens.upperKuratowski X`. -/
theorem isConsonant_iff_scott_eq_upperKuratowski {X : Type*} [TopologicalSpace X] :
    IsConsonant X ↔ Topology.scott (Opens X) Set.univ = Opens.upperKuratowski X := by
  let _ : TopologicalSpace (Opens X) := Opens.upperKuratowski X
  constructor
  · intro hX
    refine le_antisymm (Opens.scott_le_upperKuratowski X) fun ℱ hℱ ↦ ?_
    rw [(Opens.isTopologicalBasis_upperKuratowski X).isOpen_iff]
    intro U hU
    obtain ⟨Q, hQcs, hQU, hQℱ⟩ := hX hℱ U hU
    exact ⟨PaperLib.TopologicalSpace.Opens.openNhdsOfSet Q, ⟨Q, hQcs.isCompact, rfl⟩, hQU, hQℱ⟩
  · intro heq ℱ hℱ U hU
    have hℱ_uk : IsOpen[Opens.upperKuratowski X] ℱ := heq ▸ hℱ
    obtain ⟨_, ⟨Q₀, hQ₀, rfl⟩, hQ₀U, hQ₀ℱ⟩ :=
      (Opens.isTopologicalBasis_upperKuratowski X).isOpen_iff.mp hℱ_uk U hU
    refine ⟨nhdsKer Q₀, hQ₀.isCompactSaturated_nhdsKer, U.isOpen.nhdsKer_subset.mpr hQ₀U,
      fun V hV ↦ hQ₀ℱ (subset_nhdsKer.trans hV)⟩

/-- Every locally compact space is consonant. -/
theorem IsConsonant.of_locallyCompactSpace (X : Type*) [TopologicalSpace X]
    [LocallyCompactSpace X] : IsConsonant X := by
  intro ℱ hℱ U hU
  choose K hK_nhds hKU hK_comp using fun x : U ↦
    local_compact_nhds (U.isOpen.mem_nhds x.2)
  classical
  let O : Finset U → Opens X := fun F ↦
    ⟨⋃ x ∈ F, interior (K x), isOpen_biUnion fun _ _ ↦ isOpen_interior⟩
  let D : Set (Opens X) := Set.range O
  have hDne : D.Nonempty := ⟨O ∅, ∅, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨F₁, rfl⟩ _ ⟨F₂, rfl⟩
    exact ⟨O (F₁ ∪ F₂), ⟨F₁ ∪ F₂, rfl⟩,
      biUnion_subset_biUnion_left Finset.subset_union_left,
      biUnion_subset_biUnion_left Finset.subset_union_right⟩
  have hDsup : sSup D = U := by
    refine le_antisymm (sSup_le ?_) fun y hyU ↦ ?_
    · rintro _ ⟨F, rfl⟩
      exact iUnion₂_subset fun x _ ↦ interior_subset.trans (hKU x)
    · exact Opens.mem_sSup.mpr ⟨O {⟨y, hyU⟩}, ⟨{⟨y, hyU⟩}, rfl⟩,
        mem_biUnion (Finset.mem_singleton_self (⟨y, hyU⟩ : U))
          (mem_interior_iff_mem_nhds.mpr (hK_nhds ⟨y, hyU⟩))⟩
  obtain ⟨_, ⟨F, rfl⟩, hOFℱ⟩ :=
    (PaperLib.Topology.isOpen_scott_univ_iff.mp hℱ).2 hDne hDdir (hDsup ▸ hU)
  let Q₀ : Set X := ⋃ x ∈ F, K x
  have hQ₀_comp : IsCompact Q₀ := F.isCompact_biUnion fun x _ ↦ hK_comp x
  refine ⟨nhdsKer Q₀, hQ₀_comp.isCompactSaturated_nhdsKer,
    U.isOpen.nhdsKer_subset.mpr (iUnion₂_subset fun x _ ↦ hKU x), fun V hV ↦ ?_⟩
  have hOV : O F ≤ V := fun y hy ↦
    let ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp hy
    hV (subset_nhdsKer (mem_biUnion hxF (interior_subset hyx)))
  exact (PaperLib.Topology.isOpen_scott_univ_iff.mp hℱ).1 hOV hOFℱ

/-- A topological space is locally compact if and only if it is both core-compact and consonant. -/
theorem locallyCompactSpace_iff_coreCompactSpace_and_isConsonant (X : Type*)
    [TopologicalSpace X] :
    LocallyCompactSpace X ↔ PaperLib.CoreCompactSpace X ∧ IsConsonant X := by
  refine ⟨fun _ ↦ ⟨inferInstance, IsConsonant.of_locallyCompactSpace X⟩, ?_⟩
  rintro ⟨_, hcons⟩
  refine ⟨fun x N hN ↦ ?_⟩
  obtain ⟨U₀, hU₀N, hU₀o, hxU₀⟩ := mem_nhds_iff.mp hN
  obtain ⟨U₁, hxU₁, hU₁U⟩ :=
    PaperLib.CoreCompactSpace.exists_wayBelow_mem (U := ⟨U₀, hU₀o⟩) hxU₀
  obtain ⟨Q, hQcs, hQU, hQwb⟩ :=
    hcons (PaperLib.TopologicalSpace.Opens.isOpen_scott_wayBelowIoi U₁) ⟨U₀, hU₀o⟩ hU₁U
  have hU₁Q : (U₁ : Set X) ⊆ Q := by
    rw [← PaperLib.TopologicalSpace.StableUnderGeneralization.nhdsKer_eq
      hQcs.stableUnderGeneralization]
    exact subset_nhdsKer_iff.mpr fun V hVo hQV ↦ (hQwb ⟨V, hVo⟩ hQV).le_of_preorder
  exact ⟨Q, mem_of_superset (U₁.isOpen.mem_nhds hxU₁) hU₁Q, hQU.trans hU₀N, hQcs.isCompact⟩

end Consonance

/-! ### 3. Non-Consonance of the Sorgenfrey Line -/

namespace SorgenfreyLine

/-- No compact subset of `SorgenfreyLine` contains a strictly increasing sequence. -/
theorem not_exists_strictMono_of_isCompact {Q : Set SorgenfreyLine} (hQ : IsCompact Q) :
    ¬ ∃ s : ℕ → SorgenfreyLine, StrictMono s ∧ ∀ n : ℕ, s n ∈ Q := by
  rintro ⟨s, hs_mono, hs_mem⟩
  by_cases hBdd : BddAbove (Set.range fun n : ℕ ↦ (s n).toReal)
  · let L : ℝ := ⨆ n : ℕ, (s n).toReal
    let x : SorgenfreyLine := ofReal L
    have hs_lt : ∀ n : ℕ, s n < x := fun n ↦
      lt_of_lt_of_le (hs_mono (Nat.lt_succ_self n)) (le_ciSup hBdd (n + 1))
    let U : ℕ → Set SorgenfreyLine := fun k ↦ match k with
      | 0 => Set.Ici x
      | n + 1 => Set.Iio (s n)
    have hUo : ∀ k : ℕ, IsOpen (U k) := fun k ↦ by
      cases k with
      | zero => exact isOpen_Ici x
      | succ n => exact isOpen_Iio (s n)
    have hcov : Q ⊆ ⋃ k : ℕ, U k := fun y _ ↦ by
      rcases le_or_gt x y with hxy | hyx
      · exact mem_iUnion.mpr ⟨0, hxy⟩
      · have hyx' : y.toReal < L := hyx
        obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hyx'
        exact mem_iUnion.mpr ⟨n + 1, hn⟩
    obtain ⟨F, hF⟩ := hQ.elim_finite_subcover U hUo hcov
    let N : ℕ := F.sup id + 1
    obtain ⟨k, hkF, hkN⟩ := mem_iUnion₂.mp (hF (hs_mem N))
    cases k with
    | zero => exact not_le_of_gt (hs_lt N) hkN
    | succ n =>
      have hnN : n < N :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_succ_of_le (Finset.le_sup (f := id) hkF))
      exact not_lt_of_gt (hs_mono hnN) hkN
  · have hcov : Q ⊆ ⋃ n : ℕ, Set.Iio (s n) := fun y _ ↦ by
      rw [not_bddAbove_iff] at hBdd
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hBdd y.toReal
      exact mem_iUnion.mpr ⟨n, hn⟩
    obtain ⟨F, hF⟩ :=
      hQ.elim_finite_subcover (fun n ↦ Set.Iio (s n)) (fun n ↦ isOpen_Iio _) hcov
    let N : ℕ := F.sup id + 1
    obtain ⟨n, hnF, hnN⟩ := mem_iUnion₂.mp (hF (hs_mem N))
    exact not_lt_of_gt (hs_mono (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnF))) hnN

/-- Every nonempty subset of a compact subset of `SorgenfreyLine` admits a maximum element. -/
theorem exists_max_of_isCompact {Q : Set SorgenfreyLine} (hQ : IsCompact Q)
    {S : Set SorgenfreyLine} (hSQ : S ⊆ Q) (hSne : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, y ≤ m := by
  by_contra! hno
  obtain ⟨x₀, hx₀⟩ := hSne
  let f : ℕ → S := Nat.rec ⟨x₀, hx₀⟩ fun _ p ↦
    ⟨(hno p.1 p.2).choose, (hno p.1 p.2).choose_spec.1⟩
  exact not_exists_strictMono_of_isCompact hQ
    ⟨fun n ↦ (f n).1, strictMono_nat_of_lt_succ fun n ↦ (hno (f n).1 (f n).2).choose_spec.2,
      fun n ↦ hSQ (f n).2⟩

/-- Every compact subset of `SorgenfreyLine` is countable. -/
theorem countable_of_isCompact {Q : Set SorgenfreyLine} (hQ : IsCompact Q) : Q.Countable := by
  let Q₀ : Set Q := {x : Q | ∃ y : Q, y < x}
  have hQ₀c_sub : Q₀ᶜ.Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦
    le_antisymm (not_lt.mp fun h ↦ hx₁ ⟨x₂, h⟩) (not_lt.mp fun h ↦ hx₂ ⟨x₁, h⟩)
  have hex_pred : ∀ x : Q₀, ∃ p ∈ Q, p < (x.1 : SorgenfreyLine) ∧
      ∀ y ∈ Q, y < (x.1 : SorgenfreyLine) → y ≤ p := by
    rintro ⟨⟨x, hxQ⟩, ⟨y, hyQ⟩, hyx⟩
    obtain ⟨p, ⟨hpQ, hpx⟩, hpmax⟩ := exists_max_of_isCompact hQ
      (S := {z : SorgenfreyLine | z ∈ Q ∧ z < x}) (fun _ hz ↦ hz.1) ⟨y, hyQ, hyx⟩
    exact ⟨p, hpQ, hpx, fun z hzQ hzx ↦ hpmax z ⟨hzQ, hzx⟩⟩
  choose p _ hpx hpmax using hex_pred
  choose q hqp hqx using fun x : Q₀ ↦ exists_rat_btwn (toReal_lt_toReal.mpr (hpx x))
  have hq_inj : Function.Injective q := fun x₁ x₂ hqeq ↦ by
    have hq_real : (q x₁ : ℝ) = (q x₂ : ℝ) := congrArg Rat.cast hqeq
    have h1 : ¬ (x₁.1 < x₂.1) := fun hlt ↦ by
      have hle : (x₁.1 : SorgenfreyLine).toReal ≤ (p x₂).toReal :=
        SorgenfreyLine.toReal_le_toReal.mpr (hpmax x₂ x₁.1.1 x₁.1.2 hlt)
      have hlt' : (p x₂).toReal < (q x₁ : ℝ) := by
        rw [hq_real]
        exact hqp x₂
      exact lt_irrefl (q x₁ : ℝ) (lt_trans (hqx x₁) (lt_of_le_of_lt hle hlt'))
    have h2 : ¬ (x₂.1 < x₁.1) := fun hlt ↦ by
      have hle : (x₂.1 : SorgenfreyLine).toReal ≤ (p x₁).toReal :=
        SorgenfreyLine.toReal_le_toReal.mpr (hpmax x₁ x₂.1.1 x₂.1.2 hlt)
      have hlt' : (p x₁).toReal < (q x₂ : ℝ) := by
        rw [← hq_real]
        exact hqp x₁
      exact lt_irrefl (q x₂ : ℝ) (lt_trans (hqx x₂) (lt_of_le_of_lt hle hlt'))
    exact Subtype.ext (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
  have hQ₀_cnt : Q₀.Countable := countable_coe_iff.mp hq_inj.countable
  exact countable_coe_iff.mpr
    (countable_univ_iff.mp ((union_compl_self Q₀) ▸ (hQ₀_cnt.union hQ₀c_sub.countable)))

/-- `SorgenfreyLine` is hereditarily Lindelöf. -/
instance instHereditarilyLindelofSpace : HereditarilyLindelofSpace SorgenfreyLine := by
  refine HereditarilyLindelofSpace.of_forall_isOpen fun S _ ↦
    isLindelof_of_countable_subcover fun {ι} U hUo hSU ↦ ?_
  have hex : ∀ x : S, ∃ (i : ι) (b : SorgenfreyLine),
      (x : SorgenfreyLine) < b ∧ Set.Ico (x : SorgenfreyLine) b ⊆ U i := fun x ↦ by
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hSU x.2)
    obtain ⟨b, hxb, hbU⟩ := isOpen_iff_forall_exists_Ico.mp (hUo i) x.1 hxi
    exact ⟨i, b, hxb, hbU⟩
  choose i b hxb hbU using hex
  let J : S → Set ℝ := fun x ↦ Set.Ioo (x : SorgenfreyLine).toReal (b x).toReal
  obtain ⟨C₀, hC₀_cnt, hC₀_eq⟩ := eq_open_union_countable J fun _ ↦ isOpen_Ioo
  let E : Set S := {x : S | (x : SorgenfreyLine) ∉ ⋃ y ∈ C₀, Set.Ico (y : SorgenfreyLine) (b y)}
  choose q hxq hqb using fun x : E ↦ exists_rat_btwn (toReal_lt_toReal.mpr (hxb x.1))
  have hq_inj : Function.Injective q := fun x₁ x₂ hqeq ↦ by
    have hq_real : (q x₁ : ℝ) = (q x₂ : ℝ) := congrArg Rat.cast hqeq
    have h1 : ¬ ((x₁.1 : SorgenfreyLine) < (x₂.1 : SorgenfreyLine)) := fun hlt ↦ by
      have hqb1 : (q x₂ : ℝ) < (b x₁.1).toReal := by
        rw [← hq_real]
        exact hqb x₁
      have hx₂W : (x₂.1 : SorgenfreyLine).toReal ∈ ⋃ y ∈ C₀, J y :=
        hC₀_eq ▸ mem_iUnion.mpr ⟨x₁.1, ⟨hlt, lt_trans (hxq x₂) hqb1⟩⟩
      obtain ⟨y, hyC₀, hyx₂, hx₂by⟩ := mem_iUnion₂.mp hx₂W
      exact x₂.2 (mem_biUnion hyC₀ ⟨le_of_lt hyx₂, hx₂by⟩)
    have h2 : ¬ ((x₂.1 : SorgenfreyLine) < (x₁.1 : SorgenfreyLine)) := fun hlt ↦ by
      have hqb2 : (q x₁ : ℝ) < (b x₂.1).toReal := by
        rw [hq_real]
        exact hqb x₂
      have hx₁W : (x₁.1 : SorgenfreyLine).toReal ∈ ⋃ y ∈ C₀, J y :=
        hC₀_eq ▸ mem_iUnion.mpr ⟨x₂.1, ⟨hlt, lt_trans (hxq x₁) hqb2⟩⟩
      obtain ⟨y, hyC₀, hyx₁, hx₁by⟩ := mem_iUnion₂.mp hx₁W
      exact x₁.2 (mem_biUnion hyC₀ ⟨le_of_lt hyx₁, hx₁by⟩)
    exact Subtype.ext (Subtype.ext (le_antisymm (not_lt.mp h2) (not_lt.mp h1)))
  have hE_cnt : E.Countable := countable_coe_iff.mp hq_inj.countable
  refine ⟨i '' (C₀ ∪ E), (hC₀_cnt.union hE_cnt).image i, fun z hzS ↦ ?_⟩
  by_cases hzC₀ : z ∈ ⋃ y ∈ C₀, Set.Ico (y : SorgenfreyLine) (b y)
  · obtain ⟨y, hyC₀, hzy⟩ := mem_iUnion₂.mp hzC₀
    exact mem_biUnion (mem_image_of_mem i (Or.inl hyC₀)) (hbU y hzy)
  · exact mem_biUnion (mem_image_of_mem i (Or.inr (hzC₀ : (⟨z, hzS⟩ : S) ∈ E)))
      (hbU ⟨z, hzS⟩ (left_mem_Ico.mpr (hxb ⟨z, hzS⟩)))

/-- For every open subset `V` of `SorgenfreyLine`, the set of points in `V` whose Euclidean image
lies outside the Euclidean interior of `toReal '' V` is countable. -/
theorem countable_sdiff_interior_image {V : Set SorgenfreyLine} (hV : IsOpen V) :
    (V \ (toReal ⁻¹' interior (toReal '' V))).Countable := by
  let S : Set SorgenfreyLine := V \ (toReal ⁻¹' interior (toReal '' V))
  have hex : ∀ x : S, ∃ q : ℚ, (x : SorgenfreyLine).toReal < (q : ℝ) ∧
      Set.Ioo (x : SorgenfreyLine).toReal (q : ℝ) ⊆ interior (toReal '' V) := fun x ↦ by
    obtain ⟨b, hxb, hbV⟩ := isOpen_iff_forall_exists_Ico.mp hV x.1 x.2.1
    obtain ⟨q, hxq, hqb⟩ := exists_rat_btwn (toReal_lt_toReal.mpr hxb)
    refine ⟨q, hxq, interior_maximal (fun r hr ↦ ?_) isOpen_Ioo⟩
    exact ⟨ofReal r, hbV ⟨le_of_lt hr.1, lt_trans hr.2 hqb⟩, rfl⟩
  choose q hxq hqint using hex
  have hq_inj : Function.Injective q := fun x₁ x₂ hqeq ↦ by
    have hq_real : (q x₁ : ℝ) = (q x₂ : ℝ) := congrArg Rat.cast hqeq
    have h1 : ¬ ((x₁ : SorgenfreyLine) < (x₂ : SorgenfreyLine)) := fun hlt ↦
      x₂.2.2 (hqint x₁ ⟨hlt, hq_real ▸ hxq x₂⟩)
    have h2 : ¬ ((x₂ : SorgenfreyLine) < (x₁ : SorgenfreyLine)) := fun hlt ↦
      x₁.2.2 (hqint x₂ ⟨hlt, hq_real.symm ▸ hxq x₁⟩)
    exact Subtype.ext (le_antisymm (not_lt.mp h2) (not_lt.mp h1))
  exact countable_coe_iff.mp hq_inj.countable

end SorgenfreyLine

/-- The Sorgenfrey line `TopologicalSpace.SorgenfreyLine` is not consonant
(Bouziad; Costantini–Vitolo). -/
theorem not_isConsonant_sorgenfreyLine : ¬ IsConsonant TopologicalSpace.SorgenfreyLine := by
  intro hcons
  let ℱ : Set (Opens SorgenfreyLine) :=
    {V : Opens SorgenfreyLine |
      (1 / 2 : ℝ≥0∞) <
        MeasureTheory.volume
          (Set.Icc (0 : ℝ) 1 ∩ SorgenfreyLine.toReal '' (V : Set SorgenfreyLine))}
  have hℱ_open : IsOpen[Topology.scott (Opens SorgenfreyLine) Set.univ] ℱ := by
    rw [PaperLib.Topology.isOpen_scott_univ_iff]
    refine ⟨fun V₁ V₂ h₁₂ hV₁ ↦
        lt_of_lt_of_le hV₁
          (MeasureTheory.measure_mono (inter_subset_inter_right _ (image_mono h₁₂))),
      fun D hDne hDdir hsup ↦ ?_⟩
    have : Nonempty D := hDne.to_subtype
    obtain ⟨k, hk⟩ := eq_open_union_nat
      (fun V : D ↦ (V.1 : Set SorgenfreyLine)) (fun V ↦ V.1.isOpen)
    let W : ℕ → D := Nat.rec (k 0) fun n w ↦
      ⟨(hDdir w.1 w.2 (k (n + 1)).1 (k (n + 1)).2).choose,
        (hDdir w.1 w.2 (k (n + 1)).1 (k (n + 1)).2).choose_spec.1⟩
    have hW_mono : Monotone (fun n ↦ (W n).1) := monotone_nat_of_le_succ fun n ↦
      (hDdir (W n).1 (W n).2 (k (n + 1)).1 (k (n + 1)).2).choose_spec.2.1
    have hk_le_W : ∀ n : ℕ, (k n).1 ≤ (W n).1 := fun n ↦ by
      cases n with
      | zero => exact le_rfl
      | succ m => exact (hDdir (W m).1 (W m).2 (k (m + 1)).1 (k (m + 1)).2).choose_spec.2.2
    have hsup_eq : ((sSup D : Opens SorgenfreyLine) : Set SorgenfreyLine) =
        ⋃ n : ℕ, ((W n).1 : Set SorgenfreyLine) := by
      refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n ↦ ?_)
      · have hx' : x ∈ ⋃ V : D, (V.1 : Set SorgenfreyLine) := by
          simpa [Opens.coe_sSup] using hx
        rw [← hk] at hx'
        obtain ⟨n, hxn⟩ := mem_iUnion.mp hx'
        exact mem_iUnion.mpr ⟨n, hk_le_W n hxn⟩
      · have hle : (W n).1 ≤ sSup D := le_sSup (W n).2
        exact hle
    let A : ℕ → Set ℝ := fun n ↦
      Set.Icc (0 : ℝ) 1 ∩ SorgenfreyLine.toReal '' ((W n).1 : Set SorgenfreyLine)
    have hA_mono : Monotone A := fun m n hmn ↦
      inter_subset_inter_right _ (image_mono (hW_mono hmn))
    have hA_union : (⋃ n : ℕ, A n) =
        Set.Icc (0 : ℝ) 1 ∩
          SorgenfreyLine.toReal '' ((sSup D : Opens SorgenfreyLine) : Set SorgenfreyLine) := by
      rw [hsup_eq, image_iUnion, inter_iUnion]
    have hmeas : MeasureTheory.volume
        (Set.Icc (0 : ℝ) 1 ∩
          SorgenfreyLine.toReal '' ((sSup D : Opens SorgenfreyLine) : Set SorgenfreyLine)) =
        ⨆ n : ℕ, MeasureTheory.volume (A n) := by
      rw [← hA_union]
      exact hA_mono.measure_iUnion
    change (1 / 2 : ℝ≥0∞) < _ at hsup
    rw [hmeas, lt_iSup_iff] at hsup
    obtain ⟨n, hn⟩ := hsup
    exact ⟨(W n).1, (W n).2, hn⟩
  have htop_mem : (⊤ : Opens SorgenfreyLine) ∈ ℱ := by
    change (1 / 2 : ℝ≥0∞) < _
    have himg : SorgenfreyLine.toReal '' ((⊤ : Opens SorgenfreyLine) : Set SorgenfreyLine) =
        Set.univ :=
      eq_univ_of_forall fun r ↦ ⟨SorgenfreyLine.ofReal r, trivial, rfl⟩
    rw [himg, inter_univ, Real.volume_Icc]
    norm_num
  obtain ⟨Q, hQcs, -, hQℱ⟩ := hcons hℱ_open ⊤ htop_mem
  have hQ_cnt : Q.Countable := SorgenfreyLine.countable_of_isCompact hQcs.isCompact
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · have hbot : (⊥ : Opens SorgenfreyLine) ∈ ℱ := hQℱ ⊥ (empty_subset _)
    change (1 / 2 : ℝ≥0∞) < _ at hbot
    simp at hbot
  · obtain ⟨f, hfrange⟩ := hQ_cnt.exists_eq_range hQne
    let U : ℕ → Set SorgenfreyLine := fun n ↦
      Set.Ico (f n) (f n + SorgenfreyLine.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n))
    let V : Opens SorgenfreyLine :=
      ⟨⋃ n : ℕ, U n, isOpen_iUnion fun n ↦ SorgenfreyLine.isOpen_Ico _ _⟩
    have hQV : Q ⊆ (V : Set SorgenfreyLine) := by
      rw [hfrange]
      rintro _ ⟨n, rfl⟩
      refine mem_iUnion.mpr ⟨n, left_mem_Ico.mpr ?_⟩
      rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add,
        SorgenfreyLine.toReal_ofReal]
      have hpos : (0 : ℝ) < (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
      linarith
    have hV_mem : V ∈ ℱ := hQℱ V hQV
    change (1 / 2 : ℝ≥0∞) < _ at hV_mem
    have hsub : Set.Icc (0 : ℝ) 1 ∩ SorgenfreyLine.toReal '' (V : Set SorgenfreyLine) ⊆
        ⋃ n : ℕ, Set.Ico (f n).toReal ((f n).toReal + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) := by
      rintro r ⟨-, x, hxV, rfl⟩
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hxV
      exact mem_iUnion.mpr ⟨n, hxn⟩
    have h14 : ENNReal.ofReal (1 / 4 : ℝ) = 4⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h12 : ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hvol_le : MeasureTheory.volume
        (Set.Icc (0 : ℝ) 1 ∩ SorgenfreyLine.toReal '' (V : Set SorgenfreyLine)) ≤
        (1 / 2 : ℝ≥0∞) := by
      calc
        MeasureTheory.volume
            (Set.Icc (0 : ℝ) 1 ∩ SorgenfreyLine.toReal '' (V : Set SorgenfreyLine))
          ≤ MeasureTheory.volume
              (⋃ n : ℕ, Set.Ico (f n).toReal ((f n).toReal + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)) :=
            MeasureTheory.measure_mono hsub
        _ ≤ ∑' n : ℕ, MeasureTheory.volume
              (Set.Ico (f n).toReal ((f n).toReal + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n)) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑' n : ℕ, (4⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
            refine tsum_congr fun n ↦ ?_
            rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_pow (by norm_num), h14, h12]
        _ = (1 / 2 : ℝ≥0∞) := by
            have h4 : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
              rw [← ENNReal.mul_inv (by norm_num) (by norm_num)]
              norm_num
            rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, h4, mul_assoc,
              ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]
    exact not_lt_of_ge hvol_le hV_mem

/-! ### 4. Co-Consonance and Strong Compactness -/

section CoConsonance

/-- A topological space $X$ is *co-consonant* if every Scott-open family $\mathcal{F}$ of open
subsets of $X$ is open in the upper topology on `Opens X`, i.e., for every $U \in \mathcal{F}$
there exists a finite family $\mathcal{E}$ of closed subsets of $X$ meeting $U$ such that every
open set $V$ meeting all members of $\mathcal{E}$ belongs to $\mathcal{F}$. -/
@[expose] def IsCoConsonant (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
    ∀ U ∈ ℱ, ∃ ℰ : Finset (Closeds X),
      (∀ A ∈ ℰ, ((U : Set X) ∩ (A : Set X)).Nonempty) ∧
        ∀ V : Opens X, (∀ A ∈ ℰ, ((V : Set X) ∩ (A : Set X)).Nonempty) → V ∈ ℱ

/-- Definitional formula for `TopologicalSpace.IsCoConsonant`. -/
theorem isCoConsonant_def (X : Type*) [TopologicalSpace X] :
    IsCoConsonant X =
      (∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
        ∀ U ∈ ℱ, ∃ ℰ : Finset (Closeds X),
          (∀ A ∈ ℰ, ((U : Set X) ∩ (A : Set X)).Nonempty) ∧
            ∀ V : Opens X, (∀ A ∈ ℰ, ((V : Set X) ∩ (A : Set X)).Nonempty) → V ∈ ℱ) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsCoConsonant`. -/
@[simp, grind =]
theorem isCoConsonant_iff {X : Type*} [TopologicalSpace X] :
    IsCoConsonant X ↔
      ∀ ⦃ℱ : Set (Opens X)⦄, IsOpen[Topology.scott (Opens X) Set.univ] ℱ →
        ∀ U ∈ ℱ, ∃ ℰ : Finset (Closeds X),
          (∀ A ∈ ℰ, ((U : Set X) ∩ (A : Set X)).Nonempty) ∧
            ∀ V : Opens X, (∀ A ∈ ℰ, ((V : Set X) ∩ (A : Set X)).Nonempty) → V ∈ ℱ :=
  Iff.rfl

namespace Opens

/-- The Scott topology on `Opens X` is always finer than the upper topology
`Topology.upper (Opens X)`. -/
theorem scott_le_upper (X : Type*) [TopologicalSpace X] :
    Topology.scott (Opens X) Set.univ ≤ Topology.upper (Opens X) := by
  rw [Topology.upper]
  refine le_generateFrom (t := Topology.scott (Opens X) Set.univ) ?_
  rintro _ ⟨A, rfl⟩
  rw [PaperLib.Topology.isOpen_scott_univ_iff]
  refine ⟨(IsLowerSet.Iic A).compl, fun D _ _ hsup ↦ ?_⟩
  rw [← not_disjoint_iff_nonempty_inter, disjoint_left]
  intro hdisj
  exact hsup (sSup_le fun U hUD ↦ not_not.mp (hdisj hUD))

end Opens

private lemma mem_compl_lowerClosure_iff_inter_nonempty {X : Type*} [TopologicalSpace X]
    (t : Set (Opens X)) (V : Opens X) :
    V ∈ (lowerClosure t : Set (Opens X))ᶜ ↔
      ∀ A ∈ t, ((V : Set X) ∩ (A : Set X)ᶜ).Nonempty := by
  change ¬ (∃ A ∈ t, V ≤ A) ↔ ∀ A ∈ t, ((V : Set X) ∩ (A : Set X)ᶜ).Nonempty
  push Not
  refine forall₂_congr fun A _ ↦ ?_
  change ¬ ((V : Set X) ⊆ (A : Set X)) ↔ ((V : Set X) ∩ (A : Set X)ᶜ).Nonempty
  rw [not_subset_iff_exists_mem_notMem]
  rfl

/-- A topological space $X$ is co-consonant if and only if the Scott topology on `Opens X`
coincides with the upper topology `Topology.upper (Opens X)`. -/
theorem isCoConsonant_iff_scott_eq_upper {X : Type*} [TopologicalSpace X] :
    IsCoConsonant X ↔ Topology.scott (Opens X) Set.univ = Topology.upper (Opens X) := by
  let _ : TopologicalSpace (Opens X) := Topology.upper (Opens X)
  have _ : Topology.IsUpper (Opens X) := ⟨rfl⟩
  constructor
  · intro hX
    refine le_antisymm (Opens.scott_le_upper X) fun ℱ hℱ ↦ ?_
    rw [(Topology.IsUpper.isTopologicalBasis (α := Opens X)).isOpen_iff]
    intro U hU
    obtain ⟨ℰ, hℰU, hℰℱ⟩ := hX hℱ U hU
    classical
    let toOpen : Closeds X → Opens X := fun A ↦ ⟨(A : Set X)ᶜ, A.isClosed.isOpen_compl⟩
    let t : Set (Opens X) := (ℰ.image toOpen : Finset (Opens X))
    refine ⟨(lowerClosure t : Set (Opens X))ᶜ, ⟨t, Finset.finite_toSet _, rfl⟩, ?_, ?_⟩
    · rw [mem_compl_lowerClosure_iff_inter_nonempty]
      rintro B hBt
      obtain ⟨A, hAℰ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hBt)
      simpa [toOpen] using hℰU A hAℰ
    · intro V hV
      rw [mem_compl_lowerClosure_iff_inter_nonempty] at hV
      refine hℰℱ V fun A hAℰ ↦ ?_
      have hmem : toOpen A ∈ t := Finset.mem_coe.mpr (Finset.mem_image_of_mem toOpen hAℰ)
      simpa [toOpen] using hV (toOpen A) hmem
  · intro heq ℱ hℱ U hU
    have hℱ_upper : IsOpen[Topology.upper (Opens X)] ℱ := heq ▸ hℱ
    obtain ⟨_, ⟨t, htfin, rfl⟩, hUt, htℱ⟩ :=
      (Topology.IsUpper.isTopologicalBasis (α := Opens X)).isOpen_iff.mp hℱ_upper U hU
    classical
    let toClosed : Opens X → Closeds X := fun A ↦ ⟨(A : Set X)ᶜ, A.isOpen.isClosed_compl⟩
    refine ⟨htfin.toFinset.image toClosed, fun C hC ↦ ?_, fun V hV ↦ htℱ ?_⟩
    · obtain ⟨A, hAt, rfl⟩ := Finset.mem_image.mp hC
      exact (mem_compl_lowerClosure_iff_inter_nonempty t U).mp hUt A (htfin.mem_toFinset.mp hAt)
    · rw [mem_compl_lowerClosure_iff_inter_nonempty]
      intro A hAt
      exact hV (toClosed A) (Finset.mem_image_of_mem toClosed (htfin.mem_toFinset.mpr hAt))

end CoConsonance

/-! ### 5. Strong Compactness -/

section StrongCompactness

/-- A subset $K \subseteq X$ of a topological space $X$ is *strongly compact* if every open
neighborhood $U$ of $K$ contains the upward saturation $\uparrow F = \mathrm{nhdsKer}(F)$ of some
finite subset $F \subseteq X$ with $K \subseteq \mathrm{nhdsKer}(F)$. -/
@[expose] def IsStronglyCompact {X : Type*} [TopologicalSpace X] (K : Set X) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U →
    ∃ F : Finset X, K ⊆ nhdsKer (F : Set X) ∧ nhdsKer (F : Set X) ⊆ U

/-- Definitional formula for `TopologicalSpace.IsStronglyCompact`. -/
theorem isStronglyCompact_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    IsStronglyCompact K =
      (∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U →
        ∃ F : Finset X, K ⊆ nhdsKer (F : Set X) ∧ nhdsKer (F : Set X) ⊆ U) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsStronglyCompact`. -/
@[simp, grind =]
theorem isStronglyCompact_iff {X : Type*} [TopologicalSpace X] {K : Set X} :
    IsStronglyCompact K ↔
      ∀ ⦃U : Set X⦄, IsOpen U → K ⊆ U →
        ∃ F : Finset X, K ⊆ nhdsKer (F : Set X) ∧ nhdsKer (F : Set X) ⊆ U :=
  Iff.rfl

/-- In a co-consonant space, every compact subset is strongly compact. -/
theorem IsCoConsonant.isStronglyCompact_of_isCompact {X : Type*} [TopologicalSpace X]
    (hX : IsCoConsonant X) {K : Set X} (hK : IsCompact K) : IsStronglyCompact K := by
  intro U hU hKU
  obtain ⟨ℰ, hℰU, hℰK⟩ :=
    hX (PaperLib.TopologicalSpace.Opens.isOpen_scott_openNhdsOfSet hK) ⟨U, hU⟩
      (PaperLib.TopologicalSpace.Opens.mem_openNhdsOfSet_iff.mpr hKU)
  choose x hxU hxA using fun A : ℰ ↦ hℰU A.1 A.2
  classical
  let F : Finset X := ℰ.attach.image x
  refine ⟨F, subset_nhdsKer_iff.mpr fun V hV hFV ↦ ?_, hU.nhdsKer_subset.mpr ?_⟩
  · exact hℰK ⟨V, hV⟩ fun A hAℰ ↦ ⟨x ⟨A, hAℰ⟩,
      hFV (Finset.mem_coe.mpr (Finset.mem_image_of_mem x (Finset.mem_attach _ _))), hxA ⟨A, hAℰ⟩⟩
  · rintro _ hmem
    obtain ⟨A, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
    exact hxU A

/-- In a $T_1$ space, every strongly compact subset is finite. -/
theorem IsStronglyCompact.finite_of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X]
    {K : Set X} (hK : IsStronglyCompact K) : K.Finite := by
  obtain ⟨F, hKF, _⟩ := hK isOpen_univ (subset_univ K)
  have hF : nhdsKer (F : Set X) = (F : Set X) := by
    ext x
    simp [mem_nhdsKer_iff_specializes]
  exact F.finite_toSet.subset (hF ▸ hKF)

end StrongCompactness

/-! ### 6. Powerspace Closed Diamonds and Bases -/

namespace UpperVietorisSpace

/-- The lower diamond $\{K \in \mathcal{G} \mid K \cap A \neq \emptyset\}$ in
`UpperVietorisSpace 𝒢`. -/
@[expose] def lowerDiamond {X : Type*} [TopologicalSpace X] {𝒢 : Set (Set X)} (A : Set X) :
    Set (UpperVietorisSpace 𝒢) :=
  {K | (K.carrier ∩ A).Nonempty}

/-- Definitional unfolding of `UpperVietorisSpace.lowerDiamond`. -/
lemma lowerDiamond_def {X : Type*} [TopologicalSpace X] {𝒢 : Set (Set X)} (A : Set X) :
    (lowerDiamond A : Set (UpperVietorisSpace 𝒢)) = {K | (K.carrier ∩ A).Nonempty} :=
  rfl

/-- Membership characterization of `UpperVietorisSpace.lowerDiamond`. -/
@[simp, grind =]
lemma mem_lowerDiamond_iff {X : Type*} [TopologicalSpace X] {𝒢 : Set (Set X)}
    {A : Set X} {K : UpperVietorisSpace 𝒢} :
    K ∈ lowerDiamond A ↔ (K.carrier ∩ A).Nonempty :=
  Iff.rfl

/-- The complement of `upperBox Aᶜ` in `UpperVietorisSpace 𝒢` is `lowerDiamond A`. -/
lemma compl_upperBox_compl {X : Type*} [TopologicalSpace X] {𝒢 : Set (Set X)} (A : Set X) :
    (upperBox Aᶜ : Set (UpperVietorisSpace 𝒢))ᶜ = lowerDiamond A := by
  ext K
  simp [subset_compl_iff_disjoint_right, not_disjoint_iff_nonempty_inter]

/-- For every closed subset `A ⊆ X`, `UpperVietorisSpace.lowerDiamond A` is closed in
`UpperVietorisSpace 𝒢`. -/
theorem isClosed_lowerDiamond {X : Type*} [TopologicalSpace X] {𝒢 : Set (Set X)}
    {A : Set X} (hA : IsClosed A) :
    IsClosed (lowerDiamond A : Set (UpperVietorisSpace 𝒢)) := by
  rw [← compl_upperBox_compl]
  exact (isOpen_upperBox hA.isOpen_compl).isClosed_compl

end UpperVietorisSpace

namespace LowerPowerspace

/-- Finite intersections `⋂ U ∈ 𝒰, diamond U` of open diamonds form a topological basis for
`LowerPowerspace X`. -/
theorem isTopologicalBasis_finset_iInter_diamond (X : Type*) [TopologicalSpace X] :
    IsTopologicalBasis
      {W : Set (LowerPowerspace X) |
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ W = ⋂ U ∈ 𝒰, diamond U} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun F W hFW hWo ↦ ?_
  · rintro _ ⟨𝒰, h𝒰, rfl⟩
    exact isOpen_biInter_finset fun U hU ↦ isOpen_diamond (h𝒰 U hU)
  · obtain ⟨_, ⟨f, ⟨hf_fin, hf_sub⟩, rfl⟩, hFf, hSW⟩ :=
      (isTopologicalBasis_of_subbasis rfl).exists_subset_of_mem_open hFW hWo
    classical
    have hf_sub' : ∀ s ∈ hf_fin.toFinset, ∃ U : Set X, IsOpen U ∧ diamond U = s := fun s hs ↦
      let ⟨U, hU, hUs⟩ := hf_sub (hf_fin.mem_toFinset.mp hs)
      ⟨U, hU, hUs.symm⟩
    choose U hUo hUeq using hf_sub'
    let 𝒰 : Finset (Set X) := hf_fin.toFinset.attach.image fun s ↦ U s.1 s.2
    refine ⟨⋂ V ∈ 𝒰, diamond V, ⟨𝒰, ?_, rfl⟩, ?_, ?_⟩
    · rintro V hV
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hV
      exact hUo s.1 s.2
    · refine mem_iInter₂.mpr fun V hV ↦ ?_
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hV
      rw [hUeq s.1 s.2]
      exact mem_sInter.mp hFf s.1 (hf_fin.mem_toFinset.mp s.2)
    · refine Subset.trans (fun G hG ↦ mem_sInter.mpr fun s hs ↦ ?_) hSW
      have hs' : s ∈ hf_fin.toFinset := hf_fin.mem_toFinset.mpr hs
      rw [← hUeq s hs']
      exact mem_iInter₂.mp hG (U s hs')
        (Finset.mem_image.mpr ⟨⟨s, hs'⟩, Finset.mem_attach _ _, rfl⟩)

/-- Finite intersections `⋂ U ∈ 𝒰, diamond (U : Set X)` indexed by `Finset (Opens X)` form a
topological basis for `LowerPowerspace X`. -/
theorem isTopologicalBasis_finset_opens_iInter_diamond (X : Type*) [TopologicalSpace X] :
    IsTopologicalBasis
      {W : Set (LowerPowerspace X) |
        ∃ 𝒰 : Finset (Opens X), W = ⋂ U ∈ 𝒰, diamond (U : Set X)} := by
  have heq :
      {W : Set (LowerPowerspace X) |
        ∃ 𝒰 : Finset (Opens X), W = ⋂ U ∈ 𝒰, diamond (U : Set X)} =
      {W : Set (LowerPowerspace X) |
        ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U) ∧ W = ⋂ U ∈ 𝒰, diamond U} := by
    classical
    ext W
    constructor
    · rintro ⟨𝒰, rfl⟩
      refine ⟨𝒰.image (fun U : Opens X ↦ (U : Set X)), ?_, ?_⟩
      · intro s hs
        obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hs
        exact U.isOpen
      · ext F
        simp
    · rintro ⟨𝒰, h𝒰, rfl⟩
      refine ⟨𝒰.attach.image (fun U : 𝒰 ↦ (⟨U.1, h𝒰 U.1 U.2⟩ : Opens X)), ?_⟩
      ext F
      simp only [mem_iInter, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun h V ⟨U, hU, hVU⟩ ↦ by subst hVU; exact h U hU,
        fun h U hU ↦ h ⟨U, h𝒰 U hU⟩ ⟨U, hU, rfl⟩⟩
  rw [heq]
  exact isTopologicalBasis_finset_iInter_diamond X

/-- The canonical principal closed-singleton map `x ↦ ⟨Closeds.closure {x}⟩` into
`LowerPowerspace X`. -/
@[expose] def principalClosed {X : Type*} [TopologicalSpace X] (x : X) : LowerPowerspace X :=
  ⟨Closeds.closure {x}⟩

/-- Definitional unfolding of `LowerPowerspace.principalClosed`. -/
lemma principalClosed_def {X : Type*} [TopologicalSpace X] (x : X) :
    principalClosed x = ⟨Closeds.closure {x}⟩ :=
  rfl

/-- Underlying closed set of `LowerPowerspace.principalClosed x`. -/
@[simp, grind =]
lemma coe_principalClosed {X : Type*} [TopologicalSpace X] (x : X) :
    ((principalClosed x : LowerPowerspace X) : Set X) = closure {x} :=
  rfl

/-- Preimage of `LowerPowerspace.diamond U` under `LowerPowerspace.principalClosed` for open `U`. -/
@[simp, grind =]
lemma preimage_principalClosed_diamond {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) :
    (principalClosed : X → LowerPowerspace X) ⁻¹' diamond U = U := by
  ext x
  simp [closure_inter_open_nonempty_iff hU]

/-- `LowerPowerspace.principalClosed` is continuous for every topological space `X`. -/
theorem continuous_principalClosed {X : Type*} [TopologicalSpace X] :
    Continuous (principalClosed : X → LowerPowerspace X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hU, rfl⟩
  rw [preimage_principalClosed_diamond hU]
  exact hU

/-- `LowerPowerspace.principalClosed` is a topological inducing map for every topological space
`X`. -/
theorem isInducing_principalClosed {X : Type*} [TopologicalSpace X] :
    IsInducing (principalClosed : X → LowerPowerspace X) := by
  refine ⟨?_⟩
  change _ = (generateFrom {W : Set (LowerPowerspace X) |
    ∃ U : Set X, IsOpen U ∧ W = diamond U}).induced (principalClosed : X → LowerPowerspace X)
  rw [induced_generateFrom_eq]
  have himg : ((principalClosed : X → LowerPowerspace X) ⁻¹' ·) ''
      {W : Set (LowerPowerspace X) | ∃ U : Set X, IsOpen U ∧ W = diamond U} =
      {U : Set X | IsOpen U} := by
    ext U
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      dsimp only
      rw [preimage_principalClosed_diamond hV]
      exact hV
    · intro hU
      exact ⟨diamond U, ⟨U, hU, rfl⟩, preimage_principalClosed_diamond hU⟩
  rw [himg, generateFrom_setOfPred_isOpen]

/-- `LowerPowerspace.principalClosed` is injective if and only if `X` is a $T_0$ space. -/
theorem injective_principalClosed_iff {X : Type*} [TopologicalSpace X] :
    Function.Injective (principalClosed : X → LowerPowerspace X) ↔ T0Space X := by
  rw [t0Space_iff_inseparable]
  constructor
  · intro hinj x y hxy
    exact hinj (SetLike.coe_injective (by
      simpa only [coe_principalClosed] using inseparable_iff_closure_eq.mp hxy))
  · intro ht0 x y hxy
    exact @ht0 x y (inseparable_iff_closure_eq.mpr
      (congrArg (fun F : LowerPowerspace X ↦ (F : Set X)) hxy))

/-- On a $T_0$ space `X`, `LowerPowerspace.principalClosed` is a topological embedding into
`LowerPowerspace X`. -/
theorem isEmbedding_principalClosed {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsEmbedding (principalClosed : X → LowerPowerspace X) :=
  ⟨isInducing_principalClosed, injective_principalClosed_iff.mpr inferInstance⟩

/-- `LowerPowerspace.principalClosed` is a topological embedding if and only if `X` is a $T_0$
space. -/
theorem isEmbedding_principalClosed_iff {X : Type*} [TopologicalSpace X] :
    IsEmbedding (principalClosed : X → LowerPowerspace X) ↔ T0Space X :=
  ⟨fun h ↦ injective_principalClosed_iff.mp h.injective,
    fun h ↦ @isEmbedding_principalClosed X _ h⟩

end LowerPowerspace

/-! ### 7. `[Nontrivial]` Positive and Negative Separating Witnesses -/

section Witnesses

/-- Sierpiński space `Prop` is nontrivial (`True ≠ False`). -/
theorem nontrivial_prop : Nontrivial Prop :=
  ⟨⟨True, False, true_ne_false⟩⟩

/-- Sierpiński space `Prop` is locally compact and hence consonant. -/
theorem isConsonant_prop : IsConsonant Prop := by
  have hloc : LocallyCompactSpace Prop := ⟨fun p N hpN ↦ by
    have hIci_open : IsOpen (Set.Ici p) := by
      by_cases hp : p
      · have heq : Set.Ici p = ({True} : Set Prop) := by
          ext q
          simp [hp]
        rw [heq]
        exact isOpen_singleton_true
      · have heq : Set.Ici p = Set.univ := by
          ext q
          simp [hp]
        rw [heq]
        exact isOpen_univ
    obtain ⟨U, hUN, hUo, hpU⟩ := mem_nhds_iff.mp hpN
    have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hUo
    exact ⟨Set.Ici p, hIci_open.mem_nhds self_mem_Ici, (hUup.Ici_subset hpU).trans hUN,
      (Set.toFinite _).isCompact⟩⟩
  exact IsConsonant.of_locallyCompactSpace Prop

/-- The discrete two-point space `Bool` is co-consonant. -/
theorem isCoConsonant_bool : IsCoConsonant Bool := by
  intro ℱ hℱ U hU
  have hfin : Finite (Closeds Bool) := Finite.of_injective _ SetLike.coe_injective
  classical
  let ℰ : Finset (Closeds Bool) :=
    {A : Closeds Bool | ((U : Set Bool) ∩ (A : Set Bool)).Nonempty}.toFinset
  refine ⟨ℰ, fun A hA ↦ (Set.mem_toFinset.mp hA), fun V hV ↦ ?_⟩
  have hUV : U ≤ V := by
    intro x hxU
    by_contra hxV
    let A : Closeds Bool := ⟨(V : Set Bool)ᶜ, V.isOpen.isClosed_compl⟩
    have hAℰ : A ∈ ℰ := Set.mem_toFinset.mpr ⟨x, hxU, hxV⟩
    obtain ⟨y, hyV, hyVc⟩ := hV A hAℰ
    exact hyVc hyV
  exact (PaperLib.Topology.isOpen_scott_univ_iff.mp hℱ).1 hUV hU

/-- The Euclidean real line `ℝ` is locally compact and hence consonant. -/
theorem isConsonant_real : IsConsonant ℝ :=
  IsConsonant.of_locallyCompactSpace ℝ

/-- The compact interval `Set.Icc (0 : ℝ) 1` is not strongly compact in `ℝ`. -/
theorem not_isStronglyCompact_Icc_real : ¬ IsStronglyCompact (Set.Icc (0 : ℝ) 1) :=
  fun h ↦ (Set.Icc_infinite zero_lt_one) h.finite_of_t1Space

/-- The Euclidean real line `ℝ` is not co-consonant (separating `IsConsonant` from
`IsCoConsonant`). -/
theorem not_isCoConsonant_real : ¬ IsCoConsonant ℝ :=
  fun h ↦ not_isStronglyCompact_Icc_real (h.isStronglyCompact_of_isCompact isCompact_Icc)

private lemma isCompact_cofinite_nat (S : Set (CofiniteTopology ℕ)) : IsCompact S := by
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hxS⟩
  · exact ⟨∅, by simp⟩
  · obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hcov hxS)
    have hcofin : (U i₀)ᶜ.Finite := (CofiniteTopology.isOpen_iff.mp (hUo i₀)) ⟨x, hxi₀⟩
    have hdiff_fin : (S \ U i₀).Finite := hcofin.subset fun _ hx ↦ hx.2
    choose f hf using fun y : ↥(S \ U i₀) ↦ mem_iUnion.mp (hcov y.2.1)
    let g : ↥hdiff_fin.toFinset → ι := fun y ↦ f ⟨y.1, hdiff_fin.mem_toFinset.mp y.2⟩
    classical
    refine ⟨insert i₀ (hdiff_fin.toFinset.attach.image g), fun z hzS ↦ ?_⟩
    by_cases hzi₀ : z ∈ U i₀
    · exact mem_biUnion (Finset.mem_insert_self _ _) hzi₀
    · have hz_diff : z ∈ S \ U i₀ := ⟨hzS, hzi₀⟩
      exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
        (Finset.mem_attach _ ⟨z, hdiff_fin.mem_toFinset.mpr hz_diff⟩))) (hf ⟨z, hz_diff⟩)

/-- The cofinite topology `CofiniteTopology ℕ` is consonant (every open set is compact and
saturated). -/
theorem isConsonant_cofinite_nat : IsConsonant (CofiniteTopology ℕ) := by
  intro ℱ hℱ U hU
  refine ⟨(U : Set (CofiniteTopology ℕ)),
    ⟨isCompact_cofinite_nat _, U.isOpen.stableUnderGeneralization⟩, Subset.rfl, fun V hUV ↦ ?_⟩
  exact (PaperLib.Topology.isOpen_scott_univ_iff.mp hℱ).1 hUV hU

/-- The cofinite topology `CofiniteTopology ℕ` is not co-consonant. -/
theorem not_isCoConsonant_cofinite_nat : ¬ IsCoConsonant (CofiniteTopology ℕ) := by
  intro h
  have hsc : IsStronglyCompact (Set.univ : Set (CofiniteTopology ℕ)) :=
    h.isStronglyCompact_of_isCompact (isCompact_cofinite_nat Set.univ)
  exact Set.infinite_univ hsc.finite_of_t1Space

/-- The Sorgenfrey line `TopologicalSpace.SorgenfreyLine` is not co-consonant. -/
theorem not_isCoConsonant_sorgenfreyLine :
    ¬ IsCoConsonant TopologicalSpace.SorgenfreyLine := by
  intro h
  let a : ℕ → SorgenfreyLine := fun n ↦ SorgenfreyLine.ofReal (1 / ((n : ℝ) + 1))
  let K : Set SorgenfreyLine := insert 0 (Set.range a)
  have hK_comp : IsCompact K := by
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
    obtain ⟨i₀, h0⟩ := mem_iUnion.mp (hcov (mem_insert 0 _))
    obtain ⟨b, hb0, hbU⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp (hUo i₀) 0 h0
    have hbpos : (0 : ℝ) < b.toReal := hb0
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hbpos
    choose f hf using fun n : Fin N ↦
      mem_iUnion.mp (hcov (mem_insert_of_mem 0 (mem_range_self n.1)))
    classical
    refine ⟨insert i₀ (Finset.univ.image f), fun z hzK ↦ ?_⟩
    change z ∈ insert 0 (Set.range a) at hzK
    rcases hzK with rfl | ⟨n, rfl⟩
    · exact mem_biUnion (Finset.mem_insert_self _ _) h0
    · by_cases hn : n < N
      · exact mem_biUnion (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem f (Finset.mem_univ ⟨n, hn⟩))) (hf ⟨n, hn⟩)
      · have hle : N ≤ n := le_of_not_gt hn
        have hlt_b : a n < b := by
          rw [← SorgenfreyLine.toReal_lt_toReal]
          have h1 : (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by gcongr
          exact lt_of_le_of_lt h1 hN
        have hnonneg : (0 : SorgenfreyLine) ≤ a n := by
          rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_zero,
            SorgenfreyLine.toReal_ofReal]
          positivity
        exact mem_biUnion (Finset.mem_insert_self _ _) (hbU ⟨hnonneg, hlt_b⟩)
  have ha_inj : Function.Injective a := fun m n hmn ↦ by
    have heq : (1 / ((m : ℝ) + 1)) = 1 / ((n : ℝ) + 1) :=
      congrArg SorgenfreyLine.toReal hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hm_pos.ne' hn_pos.ne', one_mul, one_mul] at heq
    exact Nat.cast_injective (add_right_cancel heq.symm)
  have hK_inf : K.Infinite := (Set.infinite_range_of_injective ha_inj).mono (subset_insert 0 _)
  exact hK_inf (h.isStronglyCompact_of_isCompact hK_comp).finite_of_t1Space

end Witnesses

end TopologicalSpace

/-! ### 8. Homeomorphism Invariance -/

namespace Homeomorph

private lemma isOpen_scott_comap_preimage {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) {ℱ : Set (Opens Y)}
    (hℱ : IsOpen[Topology.scott (Opens Y) _root_.Set.univ] ℱ) :
    IsOpen[Topology.scott (Opens X) _root_.Set.univ] (Opens.comap f ⁻¹' ℱ) := by
  rw [PaperLib.Topology.isOpen_scott_univ_iff] at hℱ ⊢
  refine ⟨fun W₁ W₂ h₁₂ hW₁ ↦ hℱ.1 (Opens.comap_mono f h₁₂) hW₁, fun D hDne hDdir hsup ↦ ?_⟩
  have hsup_eq : Opens.comap f (sSup D) = sSup (Opens.comap f '' D) := by
    ext y
    simp [Opens.coe_sSup]
  rw [mem_preimage, hsup_eq] at hsup
  have hdir' : DirectedOn (· ≤ ·) (Opens.comap f '' D) := by
    rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩
    obtain ⟨W₃, hW₃, h₁₃, h₂₃⟩ := hDdir W₁ hW₁ W₂ hW₂
    exact ⟨Opens.comap f W₃, ⟨W₃, hW₃, rfl⟩, Opens.comap_mono f h₁₃, Opens.comap_mono f h₂₃⟩
  obtain ⟨_, ⟨W, hWD, rfl⟩, hWℱ⟩ := hℱ.2 (hDne.image _) hdir' hsup
  exact ⟨W, hWD, hWℱ⟩

private lemma comap_symm_comp_self {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V : Opens Y) :
    Opens.comap ⟨e.symm, e.symm.continuous⟩ (Opens.comap ⟨e, e.continuous⟩ V) = V := by
  ext y
  exact Iff.of_eq (congrArg (· ∈ (V : Set Y)) (e.apply_symm_apply y))

/-- Homeomorphisms preserve consonance. -/
theorem isConsonant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IsConsonant X) : IsConsonant Y := by
  intro ℱ hℱ U hU
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have h𝒢 : IsOpen[Topology.scott (Opens X) _root_.Set.univ] (Opens.comap g ⁻¹' ℱ) :=
    isOpen_scott_comap_preimage g hℱ
  have hUe : Opens.comap f U ∈ Opens.comap g ⁻¹' ℱ := by
    rw [mem_preimage, comap_symm_comp_self]
    exact hU
  obtain ⟨Q_X, hQ_Xcs, hQ_XU, hQ_X𝒢⟩ := hX h𝒢 (Opens.comap f U) hUe
  refine ⟨e '' Q_X, e.isCompactSaturated_image.mpr hQ_Xcs, image_subset_iff.mpr hQ_XU,
    fun V hV ↦ ?_⟩
  have hW : Opens.comap f V ∈ Opens.comap g ⁻¹' ℱ :=
    hQ_X𝒢 (Opens.comap f V) (image_subset_iff.mp hV)
  rw [mem_preimage, comap_symm_comp_self] at hW
  exact hW

/-- Homeomorphic spaces are simultaneously consonant or non-consonant. -/
theorem isConsonant_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsConsonant X ↔ IsConsonant Y :=
  ⟨e.isConsonant, e.symm.isConsonant⟩

/-- Homeomorphisms preserve co-consonance. -/
theorem isCoConsonant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : IsCoConsonant X) : IsCoConsonant Y := by
  intro ℱ hℱ U hU
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have h𝒢 : IsOpen[Topology.scott (Opens X) _root_.Set.univ] (Opens.comap g ⁻¹' ℱ) :=
    isOpen_scott_comap_preimage g hℱ
  have hUe : Opens.comap f U ∈ Opens.comap g ⁻¹' ℱ := by
    rw [mem_preimage, comap_symm_comp_self]
    exact hU
  obtain ⟨ℰ, hℰU, hℰ𝒢⟩ := hX h𝒢 (Opens.comap f U) hUe
  classical
  let pushClosed : Closeds X → Closeds Y := fun A ↦
    ⟨e '' (A : Set X), e.isClosed_image.mpr A.isClosed⟩
  refine ⟨ℰ.image pushClosed, fun B hB ↦ ?_, fun V hV ↦ ?_⟩
  · obtain ⟨A, hAℰ, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨x, hxU, hxA⟩ := hℰU A hAℰ
    exact ⟨e x, hxU, mem_image_of_mem e hxA⟩
  · have hW : Opens.comap f V ∈ Opens.comap g ⁻¹' ℱ := by
      refine hℰ𝒢 (Opens.comap f V) fun A hAℰ ↦ ?_
      obtain ⟨y, hyV, x, hxA, rfl⟩ := hV (pushClosed A) (Finset.mem_image_of_mem pushClosed hAℰ)
      exact ⟨x, hyV, hxA⟩
    rw [mem_preimage, comap_symm_comp_self] at hW
    exact hW

/-- Homeomorphic spaces are simultaneously co-consonant or non-co-consonant. -/
theorem isCoConsonant_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsCoConsonant X ↔ IsCoConsonant Y :=
  ⟨e.isCoConsonant, e.symm.isCoConsonant⟩

end Homeomorph

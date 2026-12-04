module

public import PaperLib.Topology.Baire.DevelopabilityBaire
public import PaperLib.Topology.Baire.BanachCategory
public import PaperLib.Topology.Separation.Semiregular

import PaperLib.Topology.Baire.RegularOpen
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Semiregular Characterizations and Diagonal Section Properties of CDP Spaces

This module characterizes $\mathrm{CDP}$-nonmeager and $\mathrm{CDP}$-Baire spaces in the presence
of semiregularity and $\pi$-semiregularity, establishes lifting and metrizable-subspace criteria,
proves the diagonal section properties of $\mathrm{CDP}$-nonmeager and $\mathrm{CDP}$-Baire
spaces, and constructs separating witnesses on $\mathbb{R}$, $\mathbb{Q}$, and
$\mathbb{R} \oplus \mathbb{Q}$.

## Main declarations

- `TopologicalSpace.IsPiSemiregularSpace`, `TopologicalSpace.IsSemiregularAt`:
  $\pi$-semiregularity and pointwise semiregularity.
- `TopologicalSpace.IsCDPNonmeager.exists_isOpen_dense_isCDPZeroSpace`,
  `TopologicalSpace.isCDPNonmeager_of_isCDPZeroSpace_of_isSemiregularAt`,
  `TopologicalSpace.isCDPNonmeager_of_isCDPBaire_of_isSemiregularAt`,
  `TopologicalSpace.isCDPNonmeager_tfae`, `TopologicalSpace.isCDPBaire_tfae`,
  `TopologicalSpace.isCDPNonmeager_of_metrizableSpace_not_isMeagre_subspace`:
  semiregular characterizations and metrizable-subspace criterion.
- `TopologicalSpace.IsCDPNonmeager.exists_isOpen_dense_prod_subset`,
  `TopologicalSpace.IsCDPBaire.exists_isOpen_subset_dense_prod_subset`:
  diagonal section properties for almost-neighborhoods of the diagonal.
- `TopologicalSpace.isCDPBaire_real`, `TopologicalSpace.not_isCDPNonmeager_rat`,
  `TopologicalSpace.isCDPNonmeager_and_not_isCDPBaire_real_sum_rat`: concrete witnesses.

## Axioms

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Function Order Set Topology
open scoped Cardinal

universe u v

namespace TopologicalSpace
/-! ### 4. Semiregular and $\pi$-semiregular characterizations -/

section SemiregularCDP

/-- A topological space $X$ is *$\pi$-semiregular* (or *nearly regular*) if $X$ possesses a
$\pi$-base consisting of regular open subsets. -/
class IsPiSemiregularSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_isPiBase_isRegularOpen : ∃ ℬ : Set (Set X), IsPiBase ℬ ∧ ∀ U ∈ ℬ, IsRegularOpen U

theorem isPiSemiregularSpace_iff {X : Type*} [TopologicalSpace X] :
    IsPiSemiregularSpace X ↔ ∃ ℬ : Set (Set X), IsPiBase ℬ ∧ ∀ U ∈ ℬ, IsRegularOpen U :=
  ⟨fun h ↦ h.exists_isPiBase_isRegularOpen, fun h ↦ ⟨h⟩⟩

/-- Every semiregular space is $\pi$-semiregular. -/
instance instIsPiSemiregularSpaceOfIsSemiregularSpace (X : Type*) [TopologicalSpace X]
    [IsSemiregularSpace X] : IsPiSemiregularSpace X := by
  refine ⟨⟨{U : Set X | IsRegularOpen U} \ {∅}, ?_, fun U hU ↦ hU.1⟩⟩
  exact (isSemiregularSpace_iff_isTopologicalBasis_isRegularOpen.mp inferInstance
    ).isPiBase_sdiff_empty

/-- A topological space $X$ is *semiregular at $x \in X$* if the regular open neighborhoods of $x$
form a neighborhood basis of $\mathcal{N}(x)$. -/
def IsSemiregularAt (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  (𝓝 x).HasBasis (fun U : Set X ↦ x ∈ U ∧ IsRegularOpen U) id

theorem isSemiregularAt_def (X : Type*) [TopologicalSpace X] (x : X) :
    IsSemiregularAt X x = (𝓝 x).HasBasis (fun U : Set X ↦ x ∈ U ∧ IsRegularOpen U) id := by rfl

@[simp, grind =]
theorem isSemiregularAt_iff {X : Type*} [TopologicalSpace X] {x : X} :
    IsSemiregularAt X x ↔ (𝓝 x).HasBasis (fun U : Set X ↦ x ∈ U ∧ IsRegularOpen U) id := by rfl

/-- Explicit neighborhood characterization of `IsSemiregularAt X x`. -/
theorem isSemiregularAt_iff_exists_isRegularOpen {X : Type*} [TopologicalSpace X] {x : X} :
    IsSemiregularAt X x ↔ ∀ O ∈ 𝓝 x, ∃ U : Set X, IsRegularOpen U ∧ x ∈ U ∧ U ⊆ O := by
  rw [isSemiregularAt_iff, Filter.hasBasis_iff]
  refine ⟨fun h O hO ↦ ?_, fun h O ↦ ⟨fun hO ↦ ?_, ?_⟩⟩
  · rcases (h O).mp hO with ⟨U, ⟨hxU, hU⟩, hsub⟩
    exact ⟨U, hU, hxU, hsub⟩
  · rcases h O hO with ⟨U, hU, hxU, hsub⟩
    exact ⟨U, ⟨hxU, hU⟩, hsub⟩
  · rintro ⟨U, ⟨hxU, hU⟩, hsub⟩
    exact mem_of_superset (hU.isOpen.mem_nhds hxU) hsub

/-- A space $X$ is semiregular if and only if it is semiregular at every point $x \in X$. -/
theorem isSemiregularSpace_iff_forall_isSemiregularAt {X : Type*} [TopologicalSpace X] :
    IsSemiregularSpace X ↔ ∀ x : X, IsSemiregularAt X x := by
  simp only [isSemiregularSpace_iff_hasBasis_isRegularOpen, isSemiregularAt_iff]

private noncomputable def subtypeImageHomeomorph {X : Type*} [TopologicalSpace X]
    (W : Set X) (S : Set W) : S ≃ₜ ((Subtype.val : W → X) '' S) :=
  let j : S → X := fun s ↦ s.1.1
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hr : Set.range j = (Subtype.val : W → X) '' S := by
    ext x
    simp only [j, mem_range, Subtype.exists, exists_prop, mem_image]
  hj.toHomeomorph.trans (Homeomorph.setCongr hr)

private lemma homeomorph_novakNumberOn_image_le {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (e : X₁ ≃ₜ X₂) (S : Set X₁) :
    novakNumberOn (e '' S) ≤ novakNumberOn S := by
  rw [novakNumberOn_def, novakNumberOn_def]
  refine le_iInf₂ fun ℒ hℒ ↦ ?_
  let ℒ' : Set (Set X₂) := (fun L : Set X₁ ↦ e '' L) '' ℒ
  have hnd : ∀ M ∈ ℒ', IsNowhereDense M := by
    rintro _ ⟨L, hL, rfl⟩
    rw [IsNowhereDense, ← e.image_closure, ← e.image_interior, hℒ.1 L hL, image_empty]
  have hcov : e '' S ⊆ ⋃₀ ℒ' := by
    rintro _ ⟨x, hxS, rfl⟩
    rcases mem_sUnion.mp (hℒ.2 hxS) with ⟨L, hL, hxL⟩
    exact mem_sUnion.mpr ⟨_, ⟨L, hL, rfl⟩, ⟨x, hxL, rfl⟩⟩
  exact (biInf_le (f := fun ℳ : Set (Set X₂) ↦ (#ℳ : WithTop Cardinal.{u}))
    (show ℒ' ∈ {ℳ | (∀ M ∈ ℳ, IsNowhereDense M) ∧ e '' S ⊆ ⋃₀ ℳ}
      from ⟨hnd, hcov⟩)).trans (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)

private lemma homeomorph_isCDPZeroSpace_of {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (e : X₁ ≃ₜ X₂) (h : IsCDPZeroSpace X₁) : IsCDPZeroSpace X₂ := by
  rcases isCDPZeroSpace_iff.mp h with ⟨𝒢, hpart, hlt, hloc⟩
  let tr : Set (Set X₁) → Set (Set X₂) := fun γ ↦ (fun M : Set X₁ ↦ e '' M) '' γ
  let 𝒢' : Set (Set (Set X₂)) := tr '' 𝒢
  have hpart' : ∀ μ ∈ 𝒢', IsOpenPartition μ := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine isOpenPartition_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact e.isOpenMap M ((hpart γ hγ).isOpenCover.isOpen hM)
    · ext z
      simp only [mem_sUnion, mem_univ, iff_true]
      rcases mem_sUnion.mp ((hpart γ hγ).isOpenCover.sUnion_eq_univ ▸ mem_univ (e.symm z))
        with ⟨M, hM, hzM⟩
      exact ⟨e '' M, ⟨M, hM, rfl⟩, ⟨e.symm z, hzM, e.apply_symm_apply z⟩⟩
    · rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩ hne
      have hM12 : M₁ ≠ M₂ := fun h ↦ hne (congrArg _ h)
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
      have hx12 : x₁ = x₂ := e.injective heq.symm
      subst hx12
      exact Set.disjoint_left.mp ((hpart γ hγ).pairwiseDisjoint hM₁ hM₂ hM12) hx₁ hx₂
  have hnov_le : novakNumber X₁ ≤ novakNumber X₂ := by
    rw [novakNumber_def, novakNumber_def, ← image_univ_of_surjective e.symm.surjective]
    exact homeomorph_novakNumberOn_image_le e.symm Set.univ
  have hloc' : devBaseLocus X₂ 𝒢' = Set.univ := by
    ext z
    simp only [mem_univ, iff_true]
    rw [mem_devBaseLocus_iff_forall_nhds (fun μ hμ L hL ↦ (hpart' μ hμ).isOpenCover.isOpen hL)]
    intro O hO
    have hz_loc : e.symm z ∈ devBaseLocus X₁ 𝒢 := hloc.symm ▸ mem_univ _
    rw [mem_devBaseLocus_iff_forall_nhds (fun γ hγ M hM ↦ (hpart γ hγ).isOpenCover.isOpen hM)]
      at hz_loc
    obtain ⟨γ, hγ, hzγ, hst⟩ := hz_loc (e ⁻¹' O)
      (e.continuous.continuousAt.preimage_mem_nhds (by simpa [e.apply_symm_apply] using hO))
    refine ⟨tr γ, ⟨γ, hγ, rfl⟩, ?_, ?_⟩
    · rcases mem_sUnion.mp hzγ with ⟨M, hM, hzM⟩
      exact mem_sUnion.mpr ⟨_, ⟨M, hM, rfl⟩, ⟨e.symm z, hzM, e.apply_symm_apply z⟩⟩
    · intro w hw
      rcases mem_coverStarUnion_iff.mp hw with ⟨_, ⟨M, hM, rfl⟩, ⟨u₁, hu₁, hu₁_eq⟩,
        ⟨u₂, hu₂, rfl⟩⟩
      have hu₁_s : u₁ = e.symm z := e.injective (hu₁_eq.trans (e.apply_symm_apply z).symm)
      subst hu₁_s
      exact hst (mem_coverStarUnion_iff.mpr ⟨M, hM, hu₁, hu₂⟩)
  exact isCDPZeroSpace_iff.mpr ⟨𝒢', hpart',
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le).trans_lt (hlt.trans_le hnov_le), hloc'⟩

private lemma homeomorph_isCDPSpace_of {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (e : X₁ ≃ₜ X₂) (h : IsCDPSpace X₁) : IsCDPSpace X₂ := by
  rcases isCDPSpace_iff_exists_openCover.mp h with ⟨𝒢, hcov, hlt, hloc⟩
  let tr : Set (Set X₁) → Set (Set X₂) := fun γ ↦ (fun M : Set X₁ ↦ e '' M) '' γ
  let 𝒢' : Set (Set (Set X₂)) := tr '' 𝒢
  have hcov' : ∀ μ ∈ 𝒢', μ.IsOpenCover := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact e.isOpenMap M ((hcov γ hγ).isOpen hM)
    · ext z
      simp only [mem_sUnion, mem_univ, iff_true]
      rcases mem_sUnion.mp ((hcov γ hγ).sUnion_eq_univ ▸ mem_univ (e.symm z)) with ⟨M, hM, hzM⟩
      exact ⟨e '' M, ⟨M, hM, rfl⟩, ⟨e.symm z, hzM, e.apply_symm_apply z⟩⟩
  have hnov_le : novakNumber X₁ ≤ novakNumber X₂ := by
    rw [novakNumber_def, novakNumber_def, ← image_univ_of_surjective e.symm.surjective]
    exact homeomorph_novakNumberOn_image_le e.symm Set.univ
  have hloc' : devBaseLocus X₂ 𝒢' = Set.univ := by
    ext z
    simp only [mem_univ, iff_true]
    rw [mem_devBaseLocus_iff_forall_nhds (fun μ hμ L hL ↦ (hcov' μ hμ).isOpen hL)]
    intro O hO
    have hz_loc : e.symm z ∈ devBaseLocus X₁ 𝒢 := hloc.symm ▸ mem_univ _
    rw [mem_devBaseLocus_iff_forall_nhds (fun γ hγ M hM ↦ (hcov γ hγ).isOpen hM)] at hz_loc
    obtain ⟨γ, hγ, hzγ, hst⟩ := hz_loc (e ⁻¹' O)
      (e.continuous.continuousAt.preimage_mem_nhds (by simpa [e.apply_symm_apply] using hO))
    refine ⟨tr γ, ⟨γ, hγ, rfl⟩, ?_, ?_⟩
    · rcases mem_sUnion.mp hzγ with ⟨M, hM, hzM⟩
      exact mem_sUnion.mpr ⟨_, ⟨M, hM, rfl⟩, ⟨e.symm z, hzM, e.apply_symm_apply z⟩⟩
    · intro w hw
      rcases mem_coverStarUnion_iff.mp hw with ⟨_, ⟨M, hM, rfl⟩, ⟨u₁, hu₁, hu₁_eq⟩,
        ⟨u₂, hu₂, rfl⟩⟩
      have hu₁_s : u₁ = e.symm z := e.injective (hu₁_eq.trans (e.apply_symm_apply z).symm)
      subst hu₁_s
      exact hst (mem_coverStarUnion_iff.mpr ⟨M, hM, hu₁, hu₂⟩)
  exact isCDPSpace_iff_exists_openCover.mpr ⟨𝒢', hcov',
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le).trans_lt (hlt.trans_le hnov_le), hloc'⟩

private lemma homeomorph_isCDPNonmeager_of {X₁ X₂ : Type u} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (e : X₁ ≃ₜ X₂) (h : IsCDPNonmeager X₁) : IsCDPNonmeager X₂ := by
  rcases isCDPNonmeager_iff.mp h with ⟨𝒢, hopen, hlt⟩
  let tr : Set (Set X₁) → Set (Set X₂) := fun γ ↦ (fun M : Set X₁ ↦ e '' M) '' γ
  let 𝒢' : Set (Set (Set X₂)) := tr '' 𝒢
  have hopen' : ∀ μ ∈ 𝒢', ∀ V ∈ μ, IsOpen V := by
    rintro _ ⟨γ, hγ, rfl⟩ _ ⟨M, hM, rfl⟩
    exact e.isOpenMap M (hopen γ hγ M hM)
  have hsub_loc : e '' devBaseLocus X₁ 𝒢 ⊆ devBaseLocus X₂ 𝒢' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_devBaseLocus_iff_forall_nhds hopen']
    rw [mem_devBaseLocus_iff_forall_nhds hopen] at hx
    intro O hO
    obtain ⟨γ, hγ, hxγ, hst⟩ := hx (e ⁻¹' O) (e.continuous.continuousAt.preimage_mem_nhds hO)
    refine ⟨tr γ, ⟨γ, hγ, rfl⟩, ?_, ?_⟩
    · rcases mem_sUnion.mp hxγ with ⟨M, hM, hxM⟩
      exact mem_sUnion.mpr ⟨_, ⟨M, hM, rfl⟩, ⟨x, hxM, rfl⟩⟩
    · intro w hw
      rcases mem_coverStarUnion_iff.mp hw with ⟨_, ⟨M, hM, rfl⟩, ⟨u₁, hu₁, hu₁_eq⟩,
        ⟨u₂, hu₂, rfl⟩⟩
      have hu₁_eq' : u₁ = x := e.injective hu₁_eq
      subst hu₁_eq'
      exact hst (mem_coverStarUnion_iff.mpr ⟨M, hM, hu₁, hu₂⟩)
  have hnov_le : novakNumberOn (devBaseLocus X₁ 𝒢) ≤ novakNumberOn (devBaseLocus X₂ 𝒢') := by
    rw [novakNumberOn_def, novakNumberOn_def]
    refine le_iInf₂ fun ℒ hℒ ↦ ?_
    let ℒ₀ : Set (Set X₁) := (fun L : Set X₂ ↦ e ⁻¹' L) '' ℒ
    have hnd₀ : ∀ M ∈ ℒ₀, IsNowhereDense M := by
      rintro _ ⟨L, hL, rfl⟩
      rw [IsNowhereDense, ← e.preimage_closure, ← e.preimage_interior, hℒ.1 L hL, preimage_empty]
    have hcov₀ : devBaseLocus X₁ 𝒢 ⊆ ⋃₀ ℒ₀ := by
      intro x hx
      rcases mem_sUnion.mp (hℒ.2 (hsub_loc (mem_image_of_mem e hx))) with ⟨L, hL, hxL⟩
      exact mem_sUnion.mpr ⟨_, ⟨L, hL, rfl⟩, hxL⟩
    exact (biInf_le (f := fun ℳ : Set (Set X₁) ↦ (#ℳ : WithTop Cardinal.{u}))
      (show ℒ₀ ∈ {ℳ | (∀ M ∈ ℳ, IsNowhereDense M) ∧ devBaseLocus X₁ 𝒢 ⊆ ⋃₀ ℳ}
        from ⟨hnd₀, hcov₀⟩)).trans (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  exact isCDPNonmeager_iff.mpr ⟨𝒢', hopen',
    (WithTop.coe_le_coe.mpr Cardinal.mk_image_le).trans_lt (hlt.trans_le hnov_le)⟩

private lemma isNowhereDense_preimage_val_of_locallyDense {X : Type u} [TopologicalSpace X]
    {Y U L : Set X} (hU : IsOpen U) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y)
    (hnd : IsNowhereDense L) : IsNowhereDense ((Subtype.val : Y → X) ⁻¹' L) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨W_Y, hW_Y_sub, hW_Y_open, hyW_Y⟩ := mem_interior.mp hy
  rcases isOpen_induced_iff.mp hW_Y_open with ⟨W, hW_open, rfl⟩
  let V : Set X := W ∩ U
  have hV_open : IsOpen V := hW_open.inter hU
  have hyV : y.1 ∈ V := ⟨hyW_Y, hYU y.2⟩
  have hV_sub_cl : V ⊆ closure L := by
    intro z hz
    rw [mem_closure_iff]
    intro O hO hzO
    obtain ⟨w, ⟨hwO, hwW, hwU⟩, hwY⟩ :=
      mem_closure_iff.mp (hUY hz.2) (O ∩ V) (hO.inter hV_open) ⟨hzO, hz⟩
    have hw_cl_sub : (⟨w, hwY⟩ : Y) ∈ closure ((Subtype.val : Y → X) ⁻¹' L) := hW_Y_sub hwW
    obtain ⟨u, ⟨huO, _⟩, huL⟩ :=
      mem_closure_iff.mp hw_cl_sub _ (isOpen_induced (hO.inter hW_open)) ⟨hwO, hwW⟩
    exact ⟨u.1, huO, huL⟩
  have hy_int : y.1 ∈ interior (closure L) := interior_maximal hV_sub_cl hV_open hyV
  rw [hnd] at hy_int
  exact hy_int

private lemma novakNumberOn_preimage_val_eq_of_locallyDense {X : Type u} [TopologicalSpace X]
    {Y U S : Set X} (hU : IsOpen U) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y) (hSY : S ⊆ Y) :
    novakNumberOn ((Subtype.val : Y → X) ⁻¹' S) = novakNumberOn S := by
  apply le_antisymm
  · rw [novakNumberOn_def, novakNumberOn_def]
    refine le_iInf₂ fun ℒ hℒ ↦ ?_
    let ℒ_Y : Set (Set Y) := (fun L : Set X ↦ (Subtype.val : Y → X) ⁻¹' L) '' ℒ
    have hnd_Y : ∀ M ∈ ℒ_Y, IsNowhereDense M := by
      rintro _ ⟨L, hL, rfl⟩
      exact isNowhereDense_preimage_val_of_locallyDense hU hYU hUY (hℒ.1 L hL)
    have hcov_Y : (Subtype.val : Y → X) ⁻¹' S ⊆ ⋃₀ ℒ_Y := by
      intro y hy
      rcases mem_sUnion.mp (hℒ.2 hy) with ⟨L, hL, hyL⟩
      exact mem_sUnion.mpr ⟨_, ⟨L, hL, rfl⟩, hyL⟩
    exact (biInf_le (f := fun ℳ : Set (Set Y) ↦ (#ℳ : WithTop Cardinal.{u}))
      (show ℒ_Y ∈ {ℳ : Set (Set Y) | (∀ M ∈ ℳ, IsNowhereDense M) ∧ _ ⊆ ⋃₀ ℳ}
        from ⟨hnd_Y, hcov_Y⟩)).trans (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)
  · rw [novakNumberOn_def, novakNumberOn_def]
    refine le_iInf₂ fun ℳ hℳ ↦ ?_
    let ℒ : Set (Set X) := (fun M : Set Y ↦ (Subtype.val : Y → X) '' M) '' ℳ
    have hnd_X : ∀ L ∈ ℒ, IsNowhereDense L := by
      rintro _ ⟨M, hM, rfl⟩
      exact (hℳ.1 M hM).image_val
    have hcov_X : S ⊆ ⋃₀ ℒ := by
      intro x hxS
      have hxY : x ∈ Y := hSY hxS
      rcases mem_sUnion.mp (hℳ.2 (show (⟨x, hxY⟩ : Y) ∈ _ from hxS)) with ⟨M, hM, hxM⟩
      exact mem_sUnion.mpr ⟨_, ⟨M, hM, rfl⟩, ⟨⟨x, hxY⟩, hxM, rfl⟩⟩
    exact (biInf_le (f := fun ℒ' : Set (Set X) ↦ (#ℒ' : WithTop Cardinal.{u}))
      (show ℒ ∈ {ℒ' : Set (Set X) | (∀ L ∈ ℒ', IsNowhereDense L) ∧ S ⊆ ⋃₀ ℒ'}
        from ⟨hnd_X, hcov_X⟩)).trans (WithTop.coe_le_coe.mpr Cardinal.mk_image_le)

private lemma exists_dense_disjoint_refinement {X : Type u} [TopologicalSpace X]
    {γ : Set (Set X)} (hγ : ∀ U ∈ γ, IsOpen U) {P : Set X → Prop}
    (hP_open : ∀ W, P W → IsOpen W ∧ W.Nonempty)
    (hP_pi : ∀ O : Set X, IsOpen O → O.Nonempty → ∃ W, P W ∧ W ⊆ O) :
    ∃ ν : Set (Set X), (∀ W ∈ ν, P W) ∧ ν.Pairwise Disjoint ∧
      (∀ W ∈ ν, (W ∩ ⋃₀ γ).Nonempty → ∃ V ∈ γ, W ⊆ V) ∧ closure (⋃₀ ν) = Set.univ := by
  let S : Set (Set (Set X)) :=
    {ν : Set (Set X) | (∀ W ∈ ν, P W) ∧ ν.Pairwise Disjoint ∧
      ∀ W ∈ ν, (W ∩ ⋃₀ γ).Nonempty → ∃ V ∈ γ, W ⊆ V}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    · rintro W ⟨s, hs, hWs⟩
      exact (hc hs).1 W hWs
    · rintro W₁ ⟨s₁, hs₁, hW₁⟩ W₂ ⟨s₂, hs₂, hW₂⟩ hne
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2.1 (h12 hW₁) hW₂ hne
      · exact (hc hs₁).2.1 hW₁ (h21 hW₂) hne
    · rintro W ⟨s, hs, hWs⟩ hWγ
      exact (hc hs).2.2 W hWs hWγ
  obtain ⟨ν, hmax⟩ := zorn_subset S hchain
  refine ⟨ν, hmax.prop.1, hmax.prop.2.1, hmax.prop.2.2, ?_⟩
  rw [eq_univ_iff_forall]
  intro x
  by_contra hx_not
  let O : Set X := (closure (⋃₀ ν))ᶜ
  have hO_open : IsOpen O := isClosed_closure.isOpen_compl
  have hO_ne : O.Nonempty := ⟨x, hx_not⟩
  have hex_cand : ∃ W, P W ∧ W ⊆ O ∧ ((W ∩ ⋃₀ γ).Nonempty → ∃ V ∈ γ, W ⊆ V) := by
    by_cases h_inter : (O ∩ ⋃₀ γ).Nonempty
    · rcases h_inter with ⟨z, hzO, V, hVγ, hzV⟩
      obtain ⟨W, hPW, hW_sub⟩ := hP_pi (O ∩ V) (hO_open.inter (hγ V hVγ)) ⟨z, hzO, hzV⟩
      exact ⟨W, hPW, hW_sub.trans inter_subset_left,
        fun _ ↦ ⟨V, hVγ, hW_sub.trans inter_subset_right⟩⟩
    · have hO_disj : O ∩ ⋃₀ γ = ∅ := Set.not_nonempty_iff_eq_empty.mp h_inter
      obtain ⟨W, hPW, hW_sub⟩ := hP_pi O hO_open hO_ne
      refine ⟨W, hPW, hW_sub, fun ⟨z, hzW, hzγ⟩ ↦ False.elim ?_⟩
      have : z ∈ O ∩ ⋃₀ γ := ⟨hW_sub hzW, hzγ⟩
      rw [hO_disj] at this
      exact this
  rcases hex_cand with ⟨W₀, hPW₀, hW₀O, hW₀_ref⟩
  have hW₀_disj : ∀ W ∈ ν, Disjoint W₀ W := by
    intro W hW
    rw [Set.disjoint_left]
    intro z hz₀ hzW
    exact hW₀O hz₀ (subset_closure (mem_sUnion.mpr ⟨W, hW, hzW⟩))
  have hW₀_notMem : W₀ ∉ ν := by
    intro hmem
    obtain ⟨z, hz⟩ := (hP_open W₀ hPW₀).2
    exact Set.disjoint_left.mp (hW₀_disj W₀ hmem) hz hz
  have hmem_insert : insert W₀ ν ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · intro W hW
      rcases mem_insert_iff.mp hW with rfl | hW'
      · exact hPW₀
      · exact hmax.prop.1 W hW'
    · exact hmax.prop.2.1.insert fun W hW _ ↦ ⟨hW₀_disj W hW, (hW₀_disj W hW).symm⟩
    · intro W hW
      rcases mem_insert_iff.mp hW with rfl | hW'
      · exact hW₀_ref
      · exact hmax.prop.2.2 W hW'
  have hsub_back : insert W₀ ν ⊆ ν := hmax.le_of_ge hmem_insert (subset_insert W₀ ν)
  exact hW₀_notMem (hsub_back (mem_insert W₀ ν))

private lemma exists_dense_cdpZero_with_pred {X : Type u} [TopologicalSpace X]
    (hX : IsCDPNonmeager X) {P : Set X → Prop}
    (hP_open : ∀ W, P W → IsOpen W ∧ W.Nonempty)
    (hP_pi : ∀ O : Set X, IsOpen O → O.Nonempty → ∃ W, P W ∧ W ⊆ O) :
    ∃ (U Y : Set X) (𝒱 : Set (Set (Set X))),
      IsOpen U ∧ U.Nonempty ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPZeroSpace Y ∧
      (∀ ν ∈ 𝒱, (∀ W ∈ ν, P W) ∧ ν.Pairwise Disjoint) ∧
      Y ⊆ (⋂ ν ∈ 𝒱, ⋃₀ ν) ∩ devBaseLocus X 𝒱 := by
  rcases isCDPNonmeager_iff.mp hX with ⟨𝒢, h𝒢_open, h𝒢_lt⟩
  let S : Set X := devBaseLocus X 𝒢
  have h_ref : ∀ γ : 𝒢, ∃ ν : Set (Set X), (∀ W ∈ ν, P W) ∧ ν.Pairwise Disjoint ∧
      (∀ W ∈ ν, (W ∩ ⋃₀ γ.1).Nonempty → ∃ V ∈ γ.1, W ⊆ V) ∧ closure (⋃₀ ν) = Set.univ :=
    fun γ ↦ exists_dense_disjoint_refinement (h𝒢_open γ.1 γ.2) hP_open hP_pi
  choose ν hν_P hν_pd hν_ref hν_cl using h_ref
  let 𝒱 : Set (Set (Set X)) := Set.range ν
  have h𝒱_open : ∀ μ ∈ 𝒱, ∀ W ∈ μ, IsOpen W := by
    rintro _ ⟨γ, rfl⟩ W hW
    exact (hP_open W (hν_P γ W hW)).1
  let F : 𝒢 → Set X := fun γ ↦ (⋃₀ ν γ)ᶜ
  have hF_nd : ∀ γ : 𝒢, IsNowhereDense (F γ) := by
    intro γ
    have hF_cl : IsClosed (F γ) :=
      (isOpen_sUnion fun W hW ↦ (hP_open W (hν_P γ W hW)).1).isClosed_compl
    rw [IsNowhereDense, hF_cl.closure_eq]
    change interior (⋃₀ ν γ)ᶜ = ∅
    rw [interior_compl, hν_cl γ, compl_univ]
  let G : Set X := ⋂ γ : 𝒢, ⋃₀ ν γ
  let Z : Set X := G ∩ devBaseLocus X 𝒱
  have hsub_Z : S \ (⋃ γ : 𝒢, F γ) ⊆ Z := by
    rintro x ⟨hxS, hx_notF⟩
    have hxG : x ∈ G := by
      rw [mem_iInter]
      intro γ
      by_contra hx_not
      exact hx_notF (mem_iUnion.mpr ⟨γ, hx_not⟩)
    refine ⟨hxG, ?_⟩
    rw [mem_devBaseLocus_iff_forall_nhds h𝒱_open]
    rw [mem_devBaseLocus_iff_forall_nhds h𝒢_open] at hxS
    intro O hO
    obtain ⟨γ, hγ𝒢, hxγ, hst_sub⟩ := hxS O hO
    let γ' : 𝒢 := ⟨γ, hγ𝒢⟩
    have hx_ν : x ∈ ⋃₀ ν γ' := mem_iInter.mp hxG γ'
    refine ⟨ν γ', mem_range_self γ', hx_ν, ?_⟩
    rcases mem_sUnion.mp hx_ν with ⟨W, hWν, hxW⟩
    rw [coverStarUnion_eq_of_pairwiseDisjoint (hν_pd γ') hWν hxW]
    obtain ⟨V, hVγ, hWV⟩ := hν_ref γ' W hWν ⟨x, hxW, hxγ⟩
    exact hWV.trans ((subset_coverStarUnion_of_mem hVγ (hWV hxW)).trans hst_sub)
  have hlt_Z : (#𝒢 : WithTop Cardinal.{u}) < novakNumberOn Z :=
    (novakNumberOn_sdiff_of_lt hF_nd h𝒢_lt).trans_le (novakNumberOn_mono hsub_Z)
  have hZ_not_nd : ¬ IsNowhereDense Z := by
    intro hnd_Z
    by_cases h𝒢_emp : 𝒢 = ∅
    · subst h𝒢_emp
      have hS_emp : S = ∅ := by
        ext x
        rw [mem_empty_iff_false, iff_false, mem_devBaseLocus_iff_forall_nhds (by simp)]
        intro h
        rcases h Set.univ univ_mem with ⟨_, hmem, _⟩
        exact hmem
      have h0 : novakNumberOn S ≤ ((0 : Cardinal.{u}) : WithTop Cardinal.{u}) :=
        novakNumberOn_le_coe_iff.mpr ⟨∅, by simp, by simp, by simp [hS_emp]⟩
      exact not_lt_of_ge h0 (by simpa using h𝒢_lt)
    · obtain ⟨γ₀, hγ₀⟩ := Set.nonempty_iff_ne_empty.mpr h𝒢_emp
      have h1_le : (1 : Cardinal.{u}) ≤ #𝒢 :=
        Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨γ₀, hγ₀⟩⟩)
      have hle1 : novakNumberOn Z ≤ (1 : WithTop Cardinal.{u}) := by
        change novakNumberOn Z ≤ ((1 : Cardinal.{u}) : WithTop Cardinal.{u})
        exact novakNumberOn_le_coe_iff.mpr ⟨{Z}, fun L hL ↦ (mem_singleton_iff.mp hL) ▸ hnd_Z,
          by simp, by simp⟩
      exact not_lt_of_ge (hle1.trans (WithTop.coe_le_coe.mpr h1_le)) hlt_Z
  let U : Set X := interior (closure Z)
  have hU_open : IsOpen U := isOpen_interior
  have hU_ne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hZ_not_nd
  let Y : Set X := Z ∩ U
  have hYU : Y ⊆ U := inter_subset_right
  have hUY : U ⊆ closure Y := by
    intro x hxU
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨z, ⟨hzO, hzU⟩, hzZ⟩ :=
      mem_closure_iff.mp (interior_subset hxU) (O ∩ U) (hO.inter hU_open) ⟨hxO, hxU⟩
    exact ⟨z, hzO, hzZ, hzU⟩
  have hZU_nd : IsNowhereDense (Z \ Y) := by
    rw [IsNowhereDense, eq_empty_iff_forall_notMem]
    intro z hz
    have hcl_sub : closure (Z \ Y) ⊆ closure Z \ U :=
      subset_sdiff.mpr ⟨closure_mono sdiff_subset, by
        rw [Set.disjoint_left]
        intro w hw_cl hwU
        obtain ⟨u, huU, hu_diff⟩ := mem_closure_iff.mp hw_cl U hU_open hwU
        exact hu_diff.2 ⟨hu_diff.1, huU⟩⟩
    exact (hcl_sub (interior_subset hz)).2 (interior_mono (closure_mono sdiff_subset) hz)
  have h1_lt_Z : (1 : WithTop Cardinal.{u}) < novakNumberOn Z := by
    by_contra! hle1
    have hle1' : novakNumberOn Z ≤ ((1 : Cardinal.{u}) : WithTop Cardinal.{u}) := hle1
    rcases novakNumberOn_le_coe_iff.mp hle1' with ⟨ℒ, hnd, hcard, hcov⟩
    have hfin : ℒ.Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (hcard.trans_lt Cardinal.one_lt_aleph0)
    have hℒ_nd : IsNowhereDense (⋃₀ ℒ) := by
      revert hnd
      refine hfin.induction_on ℒ
        (motive := fun s _ ↦ (∀ L ∈ s, IsNowhereDense L) → IsNowhereDense (⋃₀ s))
        (fun _ ↦ by simp only [sUnion_empty, isNowhereDense_empty]) fun {L s} _ _ ih hnd ↦ ?_
      rw [sUnion_insert]
      exact (hnd _ (mem_insert _ _)).union (ih fun M hM ↦ hnd M (mem_insert_of_mem _ hM))
    exact hZ_not_nd (hℒ_nd.mono hcov)
  have haleph0_le_Z : (Cardinal.aleph0 : WithTop Cardinal.{u}) ≤ novakNumberOn Z :=
    aleph0_le_novakNumberOn_of_one_lt h1_lt_Z
  have hlt_Y : (#𝒢 : WithTop Cardinal.{u}) < novakNumberOn Y := by
    have h_eq : Z \ (Z \ Y) = Y := by
      ext z; simp only [Y, Set.mem_sdiff, mem_inter_iff]; tauto
    rw [← h_eq]
    by_cases hinf : Cardinal.aleph0 ≤ #𝒢
    · exact coe_lt_novakNumberOn_sdiff_of_infinite hinf
        ⟨({Z \ Y} : Set (Set X)), fun L hL ↦ (mem_singleton_iff.mp hL) ▸ hZU_nd,
          (by simp : #({Z \ Y} : Set (Set X)) ≤ (1 : Cardinal.{u})).trans
            (Cardinal.one_le_aleph0.trans hinf), by simp⟩ hlt_Z
    · have hlt_a0 : (#𝒢 : WithTop Cardinal.{u}) < (Cardinal.aleph0 : WithTop Cardinal.{u}) :=
        WithTop.coe_lt_coe.mpr (lt_of_not_ge hinf)
      have h1_lt_Z' : (#(ULift.{u} Unit) : WithTop Cardinal.{u}) < novakNumberOn Z := by
        have h_u1 : (#(ULift.{u} Unit) : Cardinal.{u}) = 1 := by simp
        rw [h_u1]
        exact h1_lt_Z
      have h1_lt_Y : (1 : WithTop Cardinal.{u}) < novakNumberOn (Z \ (Z \ Y)) := by
        have h_u1 : (1 : WithTop Cardinal.{u}) = (#(ULift.{u} Unit) : WithTop Cardinal.{u}) := by
          have h1 : (#(ULift.{u} Unit) : Cardinal.{u}) = 1 := by simp
          rw [h1]; rfl
        rw [h_u1]
        have hstep := novakNumberOn_sdiff_of_lt (fun _ : ULift.{u} Unit ↦ hZU_nd) h1_lt_Z'
        rw [iUnion_const] at hstep
        exact hstep
      exact hlt_a0.trans_le (aleph0_le_novakNumberOn_of_one_lt h1_lt_Y)
  have hnov_Y : novakNumber Y = novakNumberOn Y := by
    rw [novakNumber_def]
    have hpre : (Subtype.val : Y → X) ⁻¹' Y = Set.univ := by ext y; simp
    rw [← hpre]
    exact novakNumberOn_preimage_val_eq_of_locallyDense hU_open hYU hUY Subset.rfl
  let restrictFam : Set (Set X) → Set (Set Y) :=
    fun μ ↦ (fun W : Set X ↦ (Subtype.val : Y → X) ⁻¹' W) '' μ
  let 𝒫_Y : Set (Set (Set Y)) := restrictFam '' 𝒱
  have h𝒫_part : ∀ π ∈ 𝒫_Y, IsOpenPartition π := by
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    refine isOpenPartition_iff.mpr ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨W, hW, rfl⟩
      exact isOpen_induced (h𝒱_open (ν γ) (mem_range_self γ) W hW)
    · ext y
      simp only [mem_sUnion, mem_univ, iff_true]
      have hyG : y.1 ∈ G := y.2.1.1
      rcases mem_sUnion.mp (mem_iInter.mp hyG γ) with ⟨W, hW, hyW⟩
      exact ⟨(Subtype.val : Y → X) ⁻¹' W, ⟨W, hW, rfl⟩, hyW⟩
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ hne
      have hW12 : W₁ ≠ W₂ := fun h ↦ hne (congrArg _ h)
      exact (hν_pd γ hW₁ hW₂ hW12).preimage Subtype.val
  have h𝒫_card : (#𝒫_Y : WithTop Cardinal.{u}) < novakNumber Y := by
    rw [hnov_Y]
    have hle : #𝒫_Y ≤ #𝒢 := Cardinal.mk_image_le.trans Cardinal.mk_range_le
    exact (WithTop.coe_le_coe.mpr hle).trans_lt hlt_Y
  have h𝒫_loc : devBaseLocus Y 𝒫_Y = Set.univ := by
    ext y
    simp only [mem_univ, iff_true]
    rw [mem_devBaseLocus_iff_forall_nhds (fun π hπ M hM ↦ (h𝒫_part π hπ).isOpenCover.isOpen hM)]
    intro O_Y hO_Y
    rw [nhds_induced, Filter.mem_comap] at hO_Y
    rcases hO_Y with ⟨O, hO, hO_sub⟩
    have hy_loc : y.1 ∈ devBaseLocus X 𝒱 := y.2.1.2
    rw [mem_devBaseLocus_iff_forall_nhds h𝒱_open] at hy_loc
    obtain ⟨μ, hμ𝒱, hyμ, hst_sub⟩ := hy_loc O hO
    refine ⟨restrictFam μ, ⟨μ, hμ𝒱, rfl⟩, ?_, ?_⟩
    · rcases mem_sUnion.mp hyμ with ⟨W, hW, hyW⟩
      exact mem_sUnion.mpr ⟨_, ⟨W, hW, rfl⟩, hyW⟩
    · intro z hz
      rcases mem_coverStarUnion_iff.mp hz with ⟨_, ⟨W, hW, rfl⟩, hyW, hzW⟩
      exact hO_sub (hst_sub (mem_coverStarUnion_iff.mpr ⟨W, hW, hyW, hzW⟩))
  have hY_cdp0 : IsCDPZeroSpace Y := isCDPZeroSpace_iff.mpr ⟨𝒫_Y, h𝒫_part, h𝒫_card, h𝒫_loc⟩
  refine ⟨U, Y, 𝒱, hU_open, hU_ne, hYU, hUY, hY_cdp0, ?_, ?_⟩
  · rintro _ ⟨γ, rfl⟩
    exact ⟨hν_P γ, hν_pd γ⟩
  · intro y hy
    refine ⟨?_, hy.1.2⟩
    rw [mem_iInter₂]
    rintro _ ⟨γ, rfl⟩
    exact mem_iInter.mp hy.1.1 γ

/-- Every $\mathrm{CDP}$-nonmeager space $X$ contains a nonempty open subset $U \subseteq X$ and a
dense $\mathrm{CDP}_0$-subspace $Y \subseteq U$ ($U \subseteq \overline{Y}$). -/
theorem IsCDPNonmeager.exists_isOpen_dense_isCDPZeroSpace {X : Type u} [TopologicalSpace X]
    (hX : IsCDPNonmeager X) :
    ∃ U Y : Set X, IsOpen U ∧ U.Nonempty ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPZeroSpace Y := by
  obtain ⟨U, Y, _, hU, hUne, hYU, hUY, hY, -, -⟩ :=
    exists_dense_cdpZero_with_pred hX (P := fun W : Set X ↦ IsOpen W ∧ W.Nonempty)
      (fun _ h ↦ h) (fun O hO hOne ↦ ⟨O, ⟨hO, hOne⟩, Subset.rfl⟩)
  exact ⟨U, Y, hU, hUne, hYU, hUY, hY⟩

/-- If $X$ is a $\pi$-semiregular $\mathrm{CDP}$-nonmeager space, then some nonempty open subset
$U \subseteq X$ contains a dense $\mathrm{CDP}_0$-subspace $Y \subseteq U$ ($U \subseteq
\overline{Y}$) such that $X$ is semiregular at every point of $Y$. -/
theorem IsCDPNonmeager.exists_isOpen_dense_isCDPZeroSpace_isSemiregularAt {X : Type u}
    [TopologicalSpace X] [IsPiSemiregularSpace X] (hX : IsCDPNonmeager X) :
    ∃ U Y : Set X, IsOpen U ∧ U.Nonempty ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPZeroSpace Y ∧
      ∀ y ∈ Y, IsSemiregularAt X y := by
  rcases isPiSemiregularSpace_iff.mp (inferInstance : IsPiSemiregularSpace X) with ⟨ℬ, hℬ_pi, hℬ_ro⟩
  obtain ⟨U, Y, 𝒱, hU, hUne, hYU, hUY, hY, h𝒱_ro, hY_sub⟩ :=
    exists_dense_cdpZero_with_pred hX (P := fun W : Set X ↦ IsRegularOpen W ∧ W.Nonempty)
      (fun _ h ↦ ⟨h.1.isOpen, h.2⟩)
      (fun O hO hOne ↦ by
        obtain ⟨B, hBℬ, hBO⟩ := hℬ_pi.exists_subset hO hOne
        exact ⟨B, ⟨hℬ_ro B hBℬ, hℬ_pi.nonempty hBℬ⟩, hBO⟩)
  refine ⟨U, Y, hU, hUne, hYU, hUY, hY, fun y hyY ↦ ?_⟩
  rw [isSemiregularAt_iff_exists_isRegularOpen]
  intro O hO
  have hy_inter := hY_sub hyY
  have h𝒱_open : ∀ μ ∈ 𝒱, ∀ W ∈ μ, IsOpen W :=
    fun μ hμ W hW ↦ ((h𝒱_ro μ hμ).1 W hW).1.isOpen
  obtain ⟨μ, hμ𝒱, hyμ, hst_sub⟩ :=
    (mem_devBaseLocus_iff_forall_nhds h𝒱_open).mp hy_inter.2 O hO
  rcases mem_sUnion.mp hyμ with ⟨W, hWμ, hyW⟩
  have hst_eq : coverStarUnion y μ = W :=
    coverStarUnion_eq_of_pairwiseDisjoint (h𝒱_ro μ hμ𝒱).2 hWμ hyW
  exact ⟨W, ((h𝒱_ro μ hμ𝒱).1 W hWμ).1, hyW, hst_eq ▸ hst_sub⟩

/-- Lifting $\mathrm{CDP}_0$ along a locally dense subspace at semiregular points: if
$U \subseteq X$
is open, $Y \subseteq U \subseteq \overline{Y}$, $Y$ is a $\mathrm{CDP}_0$-space, and $X$ is
semiregular at every point of $Y$, then $X$ is $\mathrm{CDP}$-nonmeager. -/
theorem isCDPNonmeager_of_isCDPZeroSpace_of_isSemiregularAt {X : Type u} [TopologicalSpace X]
    {U Y : Set X} (hU : IsOpen U) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y)
    (hY : IsCDPZeroSpace Y) (hsemi : ∀ y ∈ Y, IsSemiregularAt X y) :
    IsCDPNonmeager X := by
  rcases isCDPZeroSpace_iff.mp hY with ⟨𝒫₀, h𝒫_part, h𝒫_lt, h𝒫_loc⟩
  let liftSet : Set Y → Set X := fun V ↦ interior (closure ((Subtype.val : Y → X) '' V))
  let liftFam : Set (Set Y) → Set (Set X) := fun γ ↦ liftSet '' γ
  let 𝒫' : Set (Set (Set X)) := liftFam '' 𝒫₀
  have h𝒫'_open : ∀ μ ∈ 𝒫', ∀ W ∈ μ, IsOpen W := by
    rintro _ ⟨γ, -, rfl⟩ _ ⟨V, -, rfl⟩
    exact isOpen_interior
  have hY_sub_loc : Y ⊆ devBaseLocus X 𝒫' := by
    intro y hyY
    rw [mem_devBaseLocus_iff_forall_nhds h𝒫'_open]
    intro O hO
    obtain ⟨R, hR_ro, hyR, hRO⟩ :=
      (isSemiregularAt_iff_exists_isRegularOpen.mp (hsemi y hyY)) O hO
    let y' : Y := ⟨y, hyY⟩
    have hy'_loc : y' ∈ devBaseLocus Y 𝒫₀ := h𝒫_loc.symm ▸ mem_univ y'
    rw [mem_devBaseLocus_iff_forall_nhds
      (fun γ hγ V hV ↦ (h𝒫_part γ hγ).isOpenCover.isOpen hV)] at hy'_loc
    have hRY_nhds : (Subtype.val : Y → X) ⁻¹' R ∈ 𝓝 y' :=
      (isOpen_induced hR_ro.isOpen).mem_nhds hyR
    obtain ⟨γ, hγ𝒫, _, hst_sub⟩ := hy'_loc _ hRY_nhds
    have hγ_cov := (h𝒫_part γ hγ𝒫).isOpenCover
    have hγ_pd := (h𝒫_part γ hγ𝒫).pairwiseDisjoint
    rcases mem_sUnion.mp (hγ_cov.sUnion_eq_univ ▸ mem_univ y') with ⟨V₀, hV₀, hy'V₀⟩
    have hy_liftV₀ : y ∈ liftSet V₀ := by
      rcases isOpen_induced_iff.mp (hγ_cov.isOpen hV₀) with ⟨W₀, hW₀_open, hW₀_eq⟩
      let W₀' : Set X := W₀ ∩ U
      have hW₀'_open : IsOpen W₀' := hW₀_open.inter hU
      have hyW₀' : y ∈ W₀' := ⟨by simpa [← hW₀_eq] using hy'V₀, hYU hyY⟩
      have hW₀'_sub : W₀' ⊆ closure ((Subtype.val : Y → X) '' V₀) := by
        intro z hz
        rw [mem_closure_iff]
        intro G hG hzG
        obtain ⟨w, ⟨hwG, hwW₀, _⟩, hwY⟩ :=
          mem_closure_iff.mp (hUY hz.2) (G ∩ W₀') (hG.inter hW₀'_open) ⟨hzG, hz⟩
        have hwV₀ : (⟨w, hwY⟩ : Y) ∈ V₀ := by rw [← hW₀_eq]; exact hwW₀
        exact ⟨w, hwG, ⟨⟨w, hwY⟩, hwV₀, rfl⟩⟩
      exact interior_maximal hW₀'_sub hW₀'_open hyW₀'
    refine ⟨liftFam γ, ⟨γ, hγ𝒫, rfl⟩, mem_sUnion.mpr ⟨liftSet V₀, ⟨V₀, hV₀, rfl⟩, hy_liftV₀⟩, ?_⟩
    intro z hz
    rcases mem_coverStarUnion_iff.mp hz with ⟨_, ⟨V, hVγ, rfl⟩, hy_liftV, hz_liftV⟩
    have hVV₀ : V = V₀ := by
      by_contra hne
      have hdisj : Disjoint V₀ V := hγ_pd hV₀ hVγ (Ne.symm hne)
      rcases isOpen_induced_iff.mp (hγ_cov.isOpen hV₀) with ⟨W₀, hW₀_open, hW₀_eq⟩
      have hyW₀ : y ∈ W₀ := by simpa [← hW₀_eq] using hy'V₀
      have hW₀_disj : Disjoint W₀ ((Subtype.val : Y → X) '' V) := by
        rw [Set.disjoint_left]
        rintro u huW₀ ⟨v, hvV, rfl⟩
        have hvV₀ : v ∈ V₀ := by rw [← hW₀_eq]; exact huW₀
        exact Set.disjoint_left.mp hdisj hvV₀ hvV
      have hy_not_cl : y ∉ closure ((Subtype.val : Y → X) '' V) := by
        intro hy_cl
        obtain ⟨u, huW₀, hu_im⟩ := mem_closure_iff.mp hy_cl W₀ hW₀_open hyW₀
        exact Set.disjoint_left.mp hW₀_disj huW₀ hu_im
      exact hy_not_cl (interior_subset hy_liftV)
    rw [hVV₀] at hz_liftV
    have hV₀_sub_R : (Subtype.val : Y → X) '' V₀ ⊆ R := by
      rintro _ ⟨v, hv, rfl⟩
      exact hst_sub (subset_coverStarUnion_of_mem hV₀ hy'V₀ hv)
    have hlift_sub_R : liftSet V₀ ⊆ R := by
      calc interior (closure ((Subtype.val : Y → X) '' V₀))
          ⊆ interior (closure R) := interior_mono (closure_mono hV₀_sub_R)
        _ = R := hR_ro.interior_closure
    exact hRO (hlift_sub_R hz_liftV)
  have hnov_Y : novakNumber Y = novakNumberOn Y := by
    rw [novakNumber_def]
    have hpre : (Subtype.val : Y → X) ⁻¹' Y = Set.univ := by ext y; simp
    rw [← hpre]
    exact novakNumberOn_preimage_val_eq_of_locallyDense hU hYU hUY Subset.rfl
  refine isCDPNonmeager_iff.mpr ⟨𝒫', h𝒫'_open, ?_⟩
  have hcard_le : (#𝒫' : WithTop Cardinal.{u}) ≤ (#𝒫₀ : WithTop Cardinal.{u}) :=
    WithTop.coe_le_coe.mpr Cardinal.mk_image_le
  exact hcard_le.trans_lt ((h𝒫_lt.trans_eq hnov_Y).trans_le (novakNumberOn_mono hY_sub_loc))

/-- Lifting `IsCDPNonmeager` along a locally dense subspace at semiregular points. -/
theorem isCDPNonmeager_of_isCDPNonmeager_of_isSemiregularAt {X : Type u} [TopologicalSpace X]
    {U Y : Set X} (hU : IsOpen U) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y)
    (hY : IsCDPNonmeager Y) (hsemi : ∀ y ∈ Y, IsSemiregularAt X y) :
    IsCDPNonmeager X := by
  obtain ⟨V_Y, Z_Y, hV_Y_open, _, hZV_Y, hV_YZ, hZ_cdp0⟩ :=
    hY.exists_isOpen_dense_isCDPZeroSpace
  rcases isOpen_induced_iff.mp hV_Y_open with ⟨W, hW_open, rfl⟩
  let U' : Set X := U ∩ W
  let Z : Set X := (Subtype.val : Y → X) '' Z_Y
  have hU'_open : IsOpen U' := hU.inter hW_open
  have hZU' : Z ⊆ U' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hYU z.2, hZV_Y hz⟩
  have hU'Z : U' ⊆ closure Z := by
    rintro x ⟨hxU, hxW⟩
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, ⟨hyO, _, hyW⟩, hyY⟩ :=
      mem_closure_iff.mp (hUY hxU) (O ∩ U') (hO.inter hU'_open) ⟨hxO, hxU, hxW⟩
    have hyV : (⟨y, hyY⟩ : Y) ∈ (Subtype.val : Y → X) ⁻¹' W := hyW
    obtain ⟨z, hzO, hzZ⟩ :=
      mem_closure_iff.mp (hV_YZ hyV) ((Subtype.val : Y → X) ⁻¹' O) (isOpen_induced hO) hyO
    exact ⟨z.1, hzO, ⟨z, hzZ, rfl⟩⟩
  have hZ_cdp0' : IsCDPZeroSpace Z :=
    homeomorph_isCDPZeroSpace_of (subtypeImageHomeomorph Y Z_Y) hZ_cdp0
  refine isCDPNonmeager_of_isCDPZeroSpace_of_isSemiregularAt hU'_open hZU' hU'Z hZ_cdp0' ?_
  rintro _ ⟨z, -, rfl⟩
  exact hsemi z.1 z.2

/-- Lifting `IsCDPSpace` along a locally dense subspace at semiregular points. -/
theorem isCDPNonmeager_of_isCDPSpace_of_isSemiregularAt {X : Type u} [TopologicalSpace X]
    {U Y : Set X} (hU : IsOpen U) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y)
    (hY : IsCDPSpace Y) (hsemi : ∀ y ∈ Y, IsSemiregularAt X y) :
    IsCDPNonmeager X :=
  isCDPNonmeager_of_isCDPNonmeager_of_isSemiregularAt hU hYU hUY hY.isCDPNonmeager hsemi

/-- If $U \subseteq X$ is a nonempty open subset containing a dense $\mathrm{CDP}$-Baire subspace
$Y \subseteq U \subseteq \overline{Y}$ and $X$ is semiregular at every point of $Y$, then $X$ is
$\mathrm{CDP}$-nonmeager. -/
theorem isCDPNonmeager_of_isCDPBaire_of_isSemiregularAt {X : Type u} [TopologicalSpace X]
    {U Y : Set X} (hU : IsOpen U) (hUne : U.Nonempty) (hYU : Y ⊆ U) (hUY : U ⊆ closure Y)
    (hY : IsCDPBaire Y) (hsemi : ∀ y ∈ Y, IsSemiregularAt X y) :
    IsCDPNonmeager X := by
  rcases hUne with ⟨x₀, hx₀⟩
  obtain ⟨y₀, _, hy₀Y⟩ := mem_closure_iff.mp (hUY hx₀) U hU hx₀
  have hY_univ_ne : (Set.univ : Set Y).Nonempty := ⟨⟨y₀, hy₀Y⟩, mem_univ _⟩
  have hY_nm : IsCDPNonmeager (Set.univ : Set Y) :=
    isCDPBaire_iff.mp hY Set.univ isOpen_univ hY_univ_ne
  exact isCDPNonmeager_of_isCDPNonmeager_of_isSemiregularAt hU hYU hUY
    (homeomorph_isCDPNonmeager_of (Homeomorph.Set.univ Y) hY_nm) hsemi

/-- **Characterization of $\mathrm{CDP}$-nonmeager semiregular spaces**: for a semiregular space
$X$, being $\mathrm{CDP}$-nonmeager is equivalent to having a nonempty open subset $U \subseteq X$
with a dense $\mathrm{CDP}$-subspace $Y \subseteq U$, and to having a nonempty open subset
$U \subseteq X$ with a dense $\mathrm{CDP}_0$-subspace $Y \subseteq U$. -/
theorem isCDPNonmeager_tfae (X : Type u) [TopologicalSpace X] [IsSemiregularSpace X] :
    List.TFAE
      [ IsCDPNonmeager X,
        ∃ U Y : Set X, IsOpen U ∧ U.Nonempty ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPSpace Y,
        ∃ U Y : Set X, IsOpen U ∧ U.Nonempty ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPZeroSpace Y ] := by
  tfae_have 1 → 3 := fun h ↦ h.exists_isOpen_dense_isCDPZeroSpace
  tfae_have 3 → 2 := fun ⟨U, Y, hU, hUne, hYU, hUY, hY⟩ ↦
    ⟨U, Y, hU, hUne, hYU, hUY, hY.isCDPSpace⟩
  tfae_have 2 → 1 := fun ⟨U, Y, hU, hUne, hYU, hUY, hY⟩ ↦
    isCDPNonmeager_of_isCDPSpace_of_isSemiregularAt hU hYU hUY hY fun y _ ↦
      isSemiregularSpace_iff_forall_isSemiregularAt.mp inferInstance y
  tfae_finish

/-- **Characterization of $\mathrm{CDP}$-Baire semiregular spaces**: for a semiregular space $X$,
being $\mathrm{CDP}$-Baire is equivalent to every nonempty open subset $W \subseteq X$ containing a
nonempty open subset $U \subseteq W$ with a dense $\mathrm{CDP}$-subspace (respectively, dense
$\mathrm{CDP}_0$-subspace) $Y \subseteq U \subseteq \overline{Y}$. -/
theorem isCDPBaire_tfae (X : Type u) [TopologicalSpace X] [IsSemiregularSpace X] :
    List.TFAE
      [ IsCDPBaire X,
        ∀ W : Set X, IsOpen W → W.Nonempty → ∃ U Y : Set X,
          IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPSpace Y,
        ∀ W : Set X, IsOpen W → W.Nonempty → ∃ U Y : Set X,
          IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ Y ⊆ U ∧ U ⊆ closure Y ∧ IsCDPZeroSpace Y ] := by
  tfae_have 1 → 3 := by
    intro hB W hW hWne
    obtain ⟨U_W, Y_W, hU_W_open, hU_W_ne, hYU_W, hU_WY, hY_W⟩ :=
      (isCDPBaire_iff.mp hB W hW hWne).exists_isOpen_dense_isCDPZeroSpace
    let U : Set X := (Subtype.val : W → X) '' U_W
    let Y : Set X := (Subtype.val : W → X) '' Y_W
    have hU_open : IsOpen U := hW.isOpenEmbedding_subtypeVal.isOpenMap U_W hU_W_open
    have hU_ne : U.Nonempty := hU_W_ne.image _
    have hUW : U ⊆ W := Subtype.coe_image_subset W U_W
    have hYU : Y ⊆ U := image_mono hYU_W
    have hUY : U ⊆ closure Y := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_closure_iff]
      intro O hO huO
      obtain ⟨y, hyO, hyY⟩ :=
        mem_closure_iff.mp (hU_WY hu) ((Subtype.val : W → X) ⁻¹' O) (isOpen_induced hO) huO
      exact ⟨y.1, hyO, ⟨y, hyY, rfl⟩⟩
    exact ⟨U, Y, hU_open, hU_ne, hUW, hYU, hUY,
      homeomorph_isCDPZeroSpace_of (subtypeImageHomeomorph W Y_W) hY_W⟩
  tfae_have 3 → 2 := fun h W hW hWne ↦ by
    obtain ⟨U, Y, hU, hUne, hUW, hYU, hUY, hY⟩ := h W hW hWne
    exact ⟨U, Y, hU, hUne, hUW, hYU, hUY, hY.isCDPSpace⟩
  tfae_have 2 → 1 := by
    intro h
    rw [isCDPBaire_iff]
    intro W hW hWne
    have _ : IsSemiregularSpace W := hW.isOpenEmbedding_subtypeVal.isSemiregularSpace
    obtain ⟨U, Y, hU, hUne, hUW, hYU, hUY, hY⟩ := h W hW hWne
    let U_W : Set W := (Subtype.val : W → X) ⁻¹' U
    let Y_W : Set W := (Subtype.val : W → X) ⁻¹' Y
    have hU_W_open : IsOpen U_W := isOpen_induced hU
    have hU_W_ne : U_W.Nonempty := by
      rcases hUne with ⟨x, hxU⟩
      exact ⟨⟨x, hUW hxU⟩, hxU⟩
    have hYU_W : Y_W ⊆ U_W := preimage_mono hYU
    have hU_WY : U_W ⊆ closure Y_W := by
      intro w hwU
      rw [mem_closure_iff]
      intro O_W hO_W hwO
      rcases isOpen_induced_iff.mp hO_W with ⟨O, hO, rfl⟩
      obtain ⟨y, ⟨hyO, hyU⟩, hyY⟩ :=
        mem_closure_iff.mp (hUY hwU) (O ∩ U) (hO.inter hU) ⟨hwO, hwU⟩
      exact ⟨⟨y, hUW hyU⟩, hyO, hyY⟩
    have himg : (Subtype.val : W → X) '' Y_W = Y := by
      ext x
      simp only [Y_W, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hxY⟩ ↦ hxY, fun hxY ↦ ⟨hUW (hYU hxY), hxY⟩⟩
    have hY_W_cdp : IsCDPSpace Y_W :=
      homeomorph_isCDPSpace_of
        ((subtypeImageHomeomorph W Y_W).trans (Homeomorph.setCongr himg)).symm hY
    exact isCDPNonmeager_of_isCDPSpace_of_isSemiregularAt hU_W_open hYU_W hU_WY hY_W_cdp fun y _ ↦
      isSemiregularSpace_iff_forall_isSemiregularAt.mp inferInstance y
  tfae_finish

/-- If a semiregular space $X$ has a pseudometrizable nonmeager subset $M \subseteq X$, then $X$ is
a $\mathrm{CDP}$-nonmeager space. -/
theorem isCDPNonmeager_of_pseudoMetrizableSpace_not_isMeagre_subspace {X : Type u}
    [TopologicalSpace X] [IsSemiregularSpace X] (M : Set X) [PseudoMetrizableSpace M]
    (hM : ¬ IsMeagre M) : IsCDPNonmeager X := by
  have hsupp_ne : (meagreSupport M).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hM (meagreSupport_eq_empty_iff.mp h)
  let U : Set X := interior (meagreSupport M)
  have hU_open : IsOpen U := isOpen_interior
  have hU_ne : U.Nonempty := by
    by_contra h_emp
    have h_eq : U = ∅ := Set.not_nonempty_iff_eq_empty.mp h_emp
    have hsupp_emp : meagreSupport M = ∅ := by
      have hcl : closure U = meagreSupport M := closure_interior_meagreSupport_eq M
      rw [h_eq, closure_empty] at hcl
      exact hcl.symm
    exact Set.nonempty_iff_ne_empty.mp hsupp_ne hsupp_emp
  let Y : Set X := U ∩ M
  have hYU : Y ⊆ U := inter_subset_left
  have hUY : U ⊆ closure Y := by
    intro x hxU
    rw [mem_closure_iff]
    intro O hO hxO
    have hx_supp : x ∈ meagreSupport M := interior_subset hxU
    have hnm_OU : ¬ IsMeagre ((O ∩ U) ∩ M) :=
      (mem_meagreSupport_iff.mp hx_supp) (O ∩ U) ((hO.inter hU_open).mem_nhds ⟨hxO, hxU⟩)
    have hne_OU : ((O ∩ U) ∩ M).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hnm_OU (h ▸ IsMeagre.empty)
    rcases hne_OU with ⟨y, ⟨hyO, hyU⟩, hyM⟩
    exact ⟨y, hyO, hyU, hyM⟩
  let incl : Y → M := fun y ↦ ⟨y.1, y.2.2⟩
  have hincl : Topology.IsInducing incl := by
    refine ⟨?_⟩
    ext s
    simp only [isOpen_induced_iff]
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨(Subtype.val : M → X) ⁻¹' G, isOpen_induced hG, rfl⟩
    · rintro ⟨V, ⟨G, hG, rfl⟩, rfl⟩
      exact ⟨G, hG, rfl⟩
  have _ : PseudoMetrizableSpace Y := hincl.pseudoMetrizableSpace
  have hY_nm : ¬ IsMeagre (Set.univ : Set Y) := by
    intro hm
    have hm_X : IsMeagre (U ∩ M) := by
      have himg : (Subtype.val : Y → X) '' Set.univ = U ∩ M := by
        ext x; simp [Y]
      rw [← himg]
      exact hm.image_val
    rcases hU_ne with ⟨x₀, hx₀⟩
    exact (mem_meagreSupport_iff.mp (interior_subset hx₀)) U (hU_open.mem_nhds hx₀) hm_X
  have hY_cdp : IsCDPSpace Y := isCDPSpace_of_pseudoMetrizableSpace_of_not_isMeagre hY_nm
  exact isCDPNonmeager_of_isCDPSpace_of_isSemiregularAt hU_open hYU hUY hY_cdp fun y _ ↦
    isSemiregularSpace_iff_forall_isSemiregularAt.mp inferInstance y

/-- If a semiregular space $X$ has a metrizable nonmeager subset $M \subseteq X$, then $X$ is a
$\mathrm{CDP}$-nonmeager space. -/
theorem isCDPNonmeager_of_metrizableSpace_not_isMeagre_subspace {X : Type u}
    [TopologicalSpace X] [IsSemiregularSpace X] (M : Set X) [MetrizableSpace M]
    (hM : ¬ IsMeagre M) : IsCDPNonmeager X :=
  isCDPNonmeager_of_pseudoMetrizableSpace_not_isMeagre_subspace M hM

end SemiregularCDP

/-! ### 5. Diagonal section consequences and concrete witnesses -/

section DiagonalAndWitnesses

/-- **Diagonal section property of $\mathrm{CDP}$-nonmeager spaces**: if $X$ is
$\mathrm{CDP}$-nonmeager and $P \subseteq X \times X$ is an almost-neighborhood of the diagonal
($x \in \mathrm{int}\{y \in X \mid (x, y) \in P\}$ for every $x \in X$), then there exist a
nonempty open subset $U \subseteq X$ and a subset $M \subseteq U$ dense in $U$ ($U \subseteq
\overline{M}$) such that $M \times U \subseteq P$. -/
theorem IsCDPNonmeager.exists_isOpen_dense_prod_subset {X : Type u} [TopologicalSpace X]
    (hX : IsCDPNonmeager X) {P : Set (X × X)}
    (hP : ∀ x : X, x ∈ interior {y : X | (x, y) ∈ P}) :
    ∃ U M : Set X, IsOpen U ∧ U.Nonempty ∧ M ⊆ U ∧ U ⊆ closure M ∧ M ×ˢ U ⊆ P := by
  rcases isCDPNonmeager_iff.mp hX with ⟨𝒢, h𝒢_open, h𝒢_lt⟩
  let Y : Set X := devBaseLocus X 𝒢
  have hex_γ : ∀ y : Y, ∃ γ ∈ 𝒢, y.1 ∈ ⋃₀ γ ∧ coverStarUnion y.1 γ ⊆ {z : X | (y.1, z) ∈ P} :=
    fun y ↦ (mem_devBaseLocus_iff_forall_nhds h𝒢_open).mp y.2 _
      (mem_interior_iff_mem_nhds.mp (hP y.1))
  choose γ_of hγ_mem hγ_in hγ_sub using hex_γ
  let Y_of : Set (Set X) → Set X := fun γ ↦ {x : X | ∃ hx : x ∈ Y, γ_of ⟨x, hx⟩ = γ}
  have hex_not_nd : ∃ γ ∈ 𝒢, ¬ IsNowhereDense (Y_of γ) := by
    by_contra! hall_nd
    have hcov : Y ⊆ ⋃₀ (Y_of '' 𝒢) := by
      intro y hy
      exact mem_sUnion.mpr ⟨Y_of (γ_of ⟨y, hy⟩), ⟨γ_of ⟨y, hy⟩, hγ_mem ⟨y, hy⟩, rfl⟩, ⟨hy, rfl⟩⟩
    have hle : novakNumberOn Y ≤ (#𝒢 : WithTop Cardinal.{u}) :=
      novakNumberOn_le_coe_iff.mpr
        ⟨Y_of '' 𝒢, by rintro _ ⟨γ, hγ, rfl⟩; exact hall_nd γ hγ, Cardinal.mk_image_le, hcov⟩
    exact not_lt_of_ge hle h𝒢_lt
  rcases hex_not_nd with ⟨γ', hγ'𝒢, hnot_nd⟩
  let V : Set X := interior (closure (Y_of γ'))
  have hV_open : IsOpen V := isOpen_interior
  have hV_ne : V.Nonempty := Set.nonempty_iff_ne_empty.mpr hnot_nd
  rcases hV_ne with ⟨v₀, hv₀⟩
  obtain ⟨y', hy'V, hy'Y_of⟩ := mem_closure_iff.mp (interior_subset hv₀) V hV_open hv₀
  rcases hy'Y_of with ⟨hy'Y, hγ_y'⟩
  have hy'_in : y' ∈ ⋃₀ γ' := hγ_y' ▸ hγ_in ⟨y', hy'Y⟩
  rcases mem_sUnion.mp hy'_in with ⟨W, hWγ', hy'W⟩
  let U : Set X := W ∩ V
  let M : Set X := U ∩ Y_of γ'
  have hU_open : IsOpen U := (h𝒢_open γ' hγ'𝒢 W hWγ').inter hV_open
  have hU_ne : U.Nonempty := ⟨y', hy'W, hy'V⟩
  have hMU : M ⊆ U := inter_subset_left
  have hUM : U ⊆ closure M := by
    intro x hxU
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨z, ⟨hzO, hzU⟩, hzY⟩ :=
      mem_closure_iff.mp (interior_subset hxU.2) (O ∩ U) (hO.inter hU_open) ⟨hxO, hxU⟩
    exact ⟨z, hzO, hzU, hzY⟩
  refine ⟨U, M, hU_open, hU_ne, hMU, hUM, ?_⟩
  rintro ⟨m, u⟩ ⟨⟨⟨hmW, _⟩, hmY, hγ_m⟩, huW, _⟩
  have hu_st : u ∈ coverStarUnion m γ' := mem_coverStarUnion_iff.mpr ⟨W, hWγ', hmW, huW⟩
  have hst_P : coverStarUnion m γ' ⊆ {z : X | (m, z) ∈ P} := hγ_m ▸ hγ_sub ⟨m, hmY⟩
  exact hst_P hu_st

/-- **Diagonal section property of $\mathrm{CDP}$-Baire spaces**: if $X$ is $\mathrm{CDP}$-Baire,
$P \subseteq X \times X$ satisfies $x \in \mathrm{int}\{y \in X \mid (x, y) \in P\}$ for all
$x \in X$, and $O \subseteq X$ is nonempty and open, then there exist a nonempty open subset
$U \subseteq O$ and a subset $M \subseteq U$ dense in $U$ such that $M \times U \subseteq P$. -/
theorem IsCDPBaire.exists_isOpen_subset_dense_prod_subset {X : Type u} [TopologicalSpace X]
    (hX : IsCDPBaire X) {P : Set (X × X)}
    (hP : ∀ x : X, x ∈ interior {y : X | (x, y) ∈ P})
    {O : Set X} (hO : IsOpen O) (hOne : O.Nonempty) :
    ∃ U M : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ O ∧ M ⊆ U ∧ U ⊆ closure M ∧ M ×ˢ U ⊆ P := by
  let P_O : Set (O × O) := {q : O × O | (q.1.1, q.2.1) ∈ P}
  have hP_O : ∀ x : O, x ∈ interior {y : O | (x, y) ∈ P_O} := by
    intro x
    rw [mem_interior_iff_mem_nhds]
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (hP x.1))
  obtain ⟨U_O, M_O, hU_O, hU_O_ne, hMU_O, hU_OM, hprod⟩ :=
    (isCDPBaire_iff.mp hX O hO hOne).exists_isOpen_dense_prod_subset hP_O
  let U : Set X := (Subtype.val : O → X) '' U_O
  let M : Set X := (Subtype.val : O → X) '' M_O
  refine ⟨U, M, hO.isOpenEmbedding_subtypeVal.isOpenMap U_O hU_O, hU_O_ne.image _,
    Subtype.coe_image_subset O U_O, image_mono hMU_O, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [mem_closure_iff]
    intro G hG huG
    obtain ⟨m, hmG, hmM⟩ :=
      mem_closure_iff.mp (hU_OM hu) ((Subtype.val : O → X) ⁻¹' G) (isOpen_induced hG) huG
    exact ⟨m.1, hmG, ⟨m, hmM, rfl⟩⟩
  · rintro ⟨_, _⟩ ⟨⟨m, hm, rfl⟩, ⟨u, hu, rfl⟩⟩
    exact hprod (Set.mk_mem_prod hm hu)

/-- The real line $\mathbb{R}$ is a $\mathrm{CDP}$-Baire space. -/
theorem isCDPBaire_real : IsCDPBaire ℝ := by
  have hbaire : BaireSpace ℝ := baireSpace_iff_meagreSupport_univ.mpr meagreSupport_univ_real
  rw [isCDPBaire_iff]
  intro U hU hUne
  have _ : BaireSpace U := hU.baireSpace
  obtain ⟨x₀, hx₀⟩ := hUne
  have hU_nm : ¬ IsMeagre (Set.univ : Set U) :=
    (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mp inferInstance)
      Set.univ isOpen_univ ⟨⟨x₀, hx₀⟩, mem_univ _⟩
  exact (isCDPSpace_of_metrizableSpace_of_not_isMeagre hU_nm).isCDPNonmeager

/-- The rational line $\mathbb{Q}$ is not $\mathrm{CDP}$-nonmeager. -/
theorem not_isCDPNonmeager_rat : ¬ IsCDPNonmeager ℚ := by
  intro hQ
  rcases isCDPNonmeager_iff.mp hQ with ⟨𝒢, h𝒢_open, h𝒢_lt⟩
  let S : Set ℚ := devBaseLocus ℚ 𝒢
  have h1_lt : (1 : WithTop Cardinal.{0}) < novakNumberOn S := by
    by_cases h𝒢_emp : 𝒢 = ∅
    · subst h𝒢_emp
      have hS_emp : S = ∅ := by
        ext q
        rw [mem_empty_iff_false, iff_false, mem_devBaseLocus_iff_forall_nhds (by simp)]
        intro h
        rcases h Set.univ univ_mem with ⟨_, hmem, _⟩
        exact hmem
      have h0 : novakNumberOn S ≤ ((0 : Cardinal.{0}) : WithTop Cardinal.{0}) :=
        novakNumberOn_le_coe_iff.mpr ⟨∅, by simp, by simp, by simp [hS_emp]⟩
      exact absurd h𝒢_lt (not_lt_of_ge (by simpa using h0))
    · obtain ⟨γ₀, hγ₀⟩ := Set.nonempty_iff_ne_empty.mpr h𝒢_emp
      have h1_le : (1 : WithTop Cardinal.{0}) ≤ (#𝒢 : WithTop Cardinal.{0}) := by
        change ((1 : Cardinal.{0}) : WithTop Cardinal.{0}) ≤ (#𝒢 : WithTop Cardinal.{0})
        exact WithTop.coe_le_coe.mpr
          (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨γ₀, hγ₀⟩⟩))
      exact h1_le.trans_lt h𝒢_lt
  by_cases h𝒢_inf : Cardinal.aleph0 ≤ #𝒢
  · have hnm : ¬ IsMeagre S := aleph0_lt_novakNumberOn_iff_not_isMeagre.mp
      ((WithTop.coe_le_coe.mpr h𝒢_inf).trans_lt h𝒢_lt)
    exact hnm (isMeagre_univ_rat.mono (subset_univ S))
  · have h𝒢_fin : 𝒢.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_not_ge h𝒢_inf)
    have hS_ne : S.Nonempty := by
      by_contra h_emp
      have hS_eq : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h_emp
      have h0 : novakNumberOn S ≤ ((0 : Cardinal.{0}) : WithTop Cardinal.{0}) :=
        novakNumberOn_le_coe_iff.mpr ⟨∅, by simp, by simp, by simp [hS_eq]⟩
      exact not_lt_of_ge (h0.trans (by simp)) h1_lt
    rcases hS_ne with ⟨q₀, hq₀⟩
    let 𝒢₀ : Set (Set (Set ℚ)) := {γ ∈ 𝒢 | q₀ ∈ ⋃₀ γ}
    have h𝒢₀_fin : 𝒢₀.Finite := h𝒢_fin.subset fun _ h ↦ h.1
    let N : Set ℚ := ⋂ γ ∈ 𝒢₀, coverStarUnion q₀ γ
    have hN_open : IsOpen N :=
      h𝒢₀_fin.isOpen_biInter fun γ hγ ↦ isOpen_coverStarUnion (h𝒢_open γ hγ.1) q₀
    have hq₀N : q₀ ∈ N := mem_iInter₂.mpr fun γ hγ ↦ mem_coverStarUnion_self hγ.2
    have hne_bot : (𝓝[≠] q₀).NeBot := inferInstance
    obtain ⟨q₁, hq₁_mem⟩ :=
      hne_bot.nonempty_of_mem (inter_mem_nhdsWithin ({q₀}ᶜ) (hN_open.mem_nhds hq₀N))
    have hq₁N : q₁ ∈ N := hq₁_mem.2
    have hq₁_ne : q₁ ≠ q₀ := hq₁_mem.1
    have hcompl_nhds : ({q₁}ᶜ : Set ℚ) ∈ 𝓝 q₀ :=
      isClosed_singleton.isOpen_compl.mem_nhds fun h ↦ hq₁_ne (Eq.symm h)
    obtain ⟨γ, hγ𝒢, hq₀γ, hst_sub⟩ :=
      (mem_devBaseLocus_iff_forall_nhds h𝒢_open).mp hq₀ ({q₁}ᶜ) hcompl_nhds
    have hq₁_st : q₁ ∈ coverStarUnion q₀ γ :=
      mem_iInter₂.mp hq₁N γ (show γ ∈ 𝒢₀ from ⟨hγ𝒢, hq₀γ⟩)
    exact hst_sub hq₁_st rfl

/-- The disjoint union $\mathbb{R} \oplus \mathbb{Q}$ is semiregular and $\mathrm{CDP}$-nonmeager,
but is *not* $\mathrm{CDP}$-Baire (separating `IsCDPNonmeager` from `IsCDPBaire` on metrizable
semiregular spaces). -/
theorem isCDPNonmeager_and_not_isCDPBaire_real_sum_rat :
    IsSemiregularSpace (ℝ ⊕ ℚ) ∧ IsCDPNonmeager (ℝ ⊕ ℚ) ∧ ¬ IsCDPBaire (ℝ ⊕ ℚ) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · let U : Set (ℝ ⊕ ℚ) := Set.range Sum.inl
    have hU_open : IsOpen U := Topology.IsOpenEmbedding.inl.isOpen_range
    have hU_ne : U.Nonempty := ⟨Sum.inl 0, 0, rfl⟩
    have he : ℝ ≃ₜ U := Topology.IsOpenEmbedding.inl.toIsEmbedding.toHomeomorph
    have hbaire_R : BaireSpace ℝ := baireSpace_iff_meagreSupport_univ.mpr meagreSupport_univ_real
    have _ : BaireSpace U := he.baireSpace
    have hU_nm : ¬ IsMeagre (Set.univ : Set U) :=
      (baireSpace_iff_forall_isOpen_nonempty_not_isMeagre.mp inferInstance)
        Set.univ isOpen_univ ⟨⟨Sum.inl 0, 0, rfl⟩, mem_univ _⟩
    have hU_cdp : IsCDPSpace U := isCDPSpace_of_metrizableSpace_of_not_isMeagre hU_nm
    exact isCDPNonmeager_of_isCDPSpace_of_isSemiregularAt hU_open Subset.rfl subset_closure hU_cdp
      fun y _ ↦ isSemiregularSpace_iff_forall_isSemiregularAt.mp inferInstance y
  · intro hB
    let W : Set (ℝ ⊕ ℚ) := Set.range Sum.inr
    have hW_open : IsOpen W := Topology.IsOpenEmbedding.inr.isOpen_range
    have hW_ne : W.Nonempty := ⟨Sum.inr 0, 0, rfl⟩
    have hW_nm : IsCDPNonmeager W := isCDPBaire_iff.mp hB W hW_open hW_ne
    have he : ℚ ≃ₜ W := Topology.IsOpenEmbedding.inr.toIsEmbedding.toHomeomorph
    exact not_isCDPNonmeager_rat (homeomorph_isCDPNonmeager_of he.symm hW_nm)

end DiagonalAndWitnesses

end TopologicalSpace

end

module

public import PaperLib.Topology.SelectionPrinciples.StarCovering

import Mathlib.SetTheory.Cardinal.Regular

/-!
# Star-Lindelöf Spaces under Dense Lindelöf Subspaces, Meta-Lindelöfness, and Para-Lindelöfness

Criteria and equivalences relating star-Lindelöf and strongly star-Lindelöf topological spaces to
Lindelöfness under density and covering-refinement hypotheses, together with sharpness witnesses on
the first uncountable ordinal $\Omega_0 = [0, \omega_1)$ under standard Lean axioms:

- **Song's dense Lindelöf subspace lemma** (Song 2013): every topological space containing a
  dense Lindelöf subspace is star-Lindelöf.
- **Xuan--Shi meta-Lindelöf equivalence** (Xuan and Shi 2016): a meta-Lindelöf topological space
  is Lindelöf if and only if it is strongly star-Lindelöf.
- **Song--Xuan regular para-Lindelöf theorem** (Song and Xuan 2019): a $\mathrm{T}_3$ (regular
  Hausdorff) para-Lindelöf topological space is Lindelöf if and only if it is star-Lindelöf.
- **Sharpness on $\Omega_0$**: `TopologicalSpace.FirstUncountableOrdinal` is $\mathrm{T}_3$ (hence
  regular) and strongly star-Lindelöf (hence star-Lindelöf), yet neither Lindelöf,
  meta-Lindelöf, nor para-Lindelöf, showing that neither `ParaLindelofSpace` nor
  `MetaLindelofSpace` can be omitted.

## Main declarations

- `Topology.isStarLindelofSpace_of_exists_dense_isLindelof`,
  `Topology.isStarLindelofSpace_of_dense_lindelofSpace`: Song's dense Lindelöf subspace criteria
  for star-Lindelöfness.
- `Topology.lindelofSpace_of_metaLindelofSpace_isStronglyStarLindelofSpace`,
  `Topology.lindelofSpace_iff_isStronglyStarLindelofSpace_of_metaLindelofSpace`: Xuan--Shi
  equivalence of Lindelöfness and strong star-Lindelöfness in meta-Lindelöf spaces.
- `Topology.lindelofSpace_of_t3Space_paraLindelofSpace_isStarLindelofSpace`,
  `Topology.lindelofSpace_iff_isStarLindelofSpace_of_t3Space_paraLindelofSpace`: Song--Xuan
  equivalence of Lindelöfness and star-Lindelöfness in $\mathrm{T}_3$ para-Lindelöf spaces.
- `Topology.not_metaLindelofSpace_firstUncountableOrdinal`,
  `Topology.not_paraLindelofSpace_firstUncountableOrdinal`,
  `Topology.isStronglyStarLindelofSpace_firstUncountableOrdinal`,
  `Topology.exists_t3Space_isStronglyStarLindelofSpace_not_lindelofSpace`: sharpness witnesses on
  `TopologicalSpace.FirstUncountableOrdinal`.
-/

public section

open Filter Function Set Topology

namespace Topology

/-! ### Song's dense Lindelöf subspace lemma -/

section DenseLindelof

variable {X : Type*} [TopologicalSpace X]

/-- **Song's dense Lindelöf subspace lemma**: if a topological space $X$ admits a dense Lindelöf
subset $D \subseteq X$, then $X$ is star-Lindelöf. -/
theorem isStarLindelofSpace_of_exists_dense_isLindelof
    (h : ∃ D : Set X, Dense D ∧ IsLindelof D) : IsStarLindelofSpace X where
  exists_countable_subset_coverStar 𝒰 h𝒰 := by
    obtain ⟨D, hD_dense, hD_lin⟩ := h
    obtain ⟨r, hrcnt, hrcov⟩ := hD_lin.elim_countable_subcover (fun U : 𝒰 ↦ U.1)
      (fun U ↦ h𝒰.isOpen U.2) (by rw [← sUnion_eq_iUnion, h𝒰.sUnion_eq_univ]; exact subset_univ D)
    refine ⟨Subtype.val '' r, by rintro _ ⟨U, _, rfl⟩; exact U.2, hrcnt.image Subtype.val,
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    obtain ⟨U, hU, hxU⟩ := h𝒰.exists_mem x
    obtain ⟨y, hyU, hyD⟩ := hD_dense.inter_open_nonempty U (h𝒰.isOpen hU) ⟨x, hxU⟩
    obtain ⟨V, hVr, hyV⟩ := mem_iUnion₂.mp (hrcov hyD)
    exact mem_coverStar_iff.mpr
      ⟨U, hU, hxU, y, hyU, mem_sUnion.mpr ⟨V.1, ⟨V, hVr, rfl⟩, hyV⟩⟩

/-- Subtype form of **Song's dense Lindelöf subspace lemma**: if $D \subseteq X$ is dense in $X$
and Lindelöf as a subspace, then $X$ is star-Lindelöf. -/
theorem isStarLindelofSpace_of_dense_lindelofSpace {D : Set X} (hD : Dense D) [LindelofSpace D] :
    IsStarLindelofSpace X :=
  isStarLindelofSpace_of_exists_dense_isLindelof
    ⟨D, hD, Subtype.coe_image_univ D ▸ isLindelof_univ.image continuous_subtype_val⟩

end DenseLindelof

/-! ### Xuan--Shi meta-Lindelöf equivalence -/

section MetaLindelofEquivalence

variable {X : Type*} [TopologicalSpace X]

/-- **Xuan--Shi meta-Lindelöf theorem**: every meta-Lindelöf strongly star-Lindelöf topological
space is Lindelöf. -/
theorem lindelofSpace_of_metaLindelofSpace_isStronglyStarLindelofSpace
    [MetaLindelofSpace X] [IsStronglyStarLindelofSpace X] : LindelofSpace X := by
  refine isNStarLindelofSpace_zero_iff_lindelofSpace.mp ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨𝒢, h𝒢, h𝒢_pc, href⟩ := MetaLindelofSpace.exists_open_pointCountable_refinement h𝒰
  obtain ⟨F, hF_cnt, hF_univ⟩ := IsStronglyStarLindelofSpace.exists_countable_set_coverStar 𝒢 h𝒢
  let 𝒢' : Set (Set X) := {G ∈ 𝒢 | (G ∩ F).Nonempty}
  have h𝒢'_cnt : 𝒢'.Countable :=
    (hF_cnt.biUnion fun x _ ↦ h𝒢_pc x).mono fun G ⟨hG, x, hxG, hxF⟩ ↦
      mem_iUnion₂.mpr ⟨x, hxF, (⟨hG, hxG⟩ : G ∈ 𝒢 ∧ x ∈ G)⟩
  have h𝒢'_univ : ⋃₀ 𝒢' = Set.univ := by
    ext x
    simp only [mem_univ, iff_true, mem_sUnion, 𝒢', mem_ofPred_eq]
    obtain ⟨G, hG, hxG, y, hyG, hyF⟩ := mem_coverStar_iff.mp (hF_univ.symm ▸ mem_univ x)
    exact ⟨G, ⟨hG, y, hyG, hyF⟩, hxG⟩
  have : Countable 𝒢' := h𝒢'_cnt.to_subtype
  choose U hU𝒰 hGU using fun G : 𝒢' ↦ isRefinement_iff.mp href G.1 G.2.1
  refine ⟨range U, by rintro _ ⟨G, rfl⟩; exact hU𝒰 G, countable_range U,
    eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  rw [iteratedCoverStar_zero]
  obtain ⟨G, hG, hxG⟩ := mem_sUnion.mp (h𝒢'_univ.symm ▸ mem_univ x)
  exact mem_sUnion.mpr ⟨U ⟨G, hG⟩, ⟨⟨G, hG⟩, rfl⟩, hGU ⟨G, hG⟩ hxG⟩

/-- **Xuan--Shi characterization**: in a meta-Lindelöf topological space $X$, Lindelöfness is
equivalent to strong star-Lindelöfness. -/
theorem lindelofSpace_iff_isStronglyStarLindelofSpace_of_metaLindelofSpace [MetaLindelofSpace X] :
    LindelofSpace X ↔ IsStronglyStarLindelofSpace X :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ lindelofSpace_of_metaLindelofSpace_isStronglyStarLindelofSpace⟩

end MetaLindelofEquivalence

/-! ### Song--Xuan regular para-Lindelöf theorem -/

section RegularParaLindelofEquivalence

private lemma countable_Iio_firstUncountableOrdinal
    (α : TopologicalSpace.FirstUncountableOrdinal) :
    Countable {β : TopologicalSpace.FirstUncountableOrdinal // β < α} := by
  have hcard : α.1.card ≤ Cardinal.aleph0 := by
    have hlt : α.1.card < Cardinal.aleph 1 := Cardinal.lt_ord.mp α.2
    exact Order.lt_succ_iff.mp (lt_of_lt_of_eq hlt Cardinal.succ_aleph0.symm)
  have hmk : Cardinal.mk ↥(Set.Iio α.1) ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le]
    exact hcard
  have hcnt_Iio : Countable ↥(Set.Iio α.1) := by
    refine Cardinal.mk_le_aleph0_iff.mp ?_
    calc Cardinal.mk ↥(Set.Iio α.1)
        ≤ Cardinal.lift.{1, 0} Cardinal.aleph0 := hmk
      _ = Cardinal.aleph0 := Cardinal.lift_aleph0
  exact Function.Injective.countable
    (f := fun p : {β : TopologicalSpace.FirstUncountableOrdinal // β < α} ↦
      (⟨p.1.1, p.2⟩ : Set.Iio α.1))
    fun p q hpq ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj hpq))

private lemma not_countable_firstUncountableOrdinal :
    ¬ Countable TopologicalSpace.FirstUncountableOrdinal := by
  intro hcnt
  let b : Ordinal.{0} := ⨆ i : TopologicalSpace.FirstUncountableOrdinal, i.1
  have hb_lt : b < (Cardinal.aleph 1 : Cardinal.{0}).ord := by
    rw [Cardinal.ord_aleph]
    refine Ordinal.iSup_lt_omega_one fun i ↦ ?_
    rw [← Cardinal.ord_aleph]
    exact i.2
  have hsucc : Order.succ b < (Cardinal.aleph 1 : Cardinal.{0}).ord :=
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt hb_lt
  have hle : Order.succ b ≤ b :=
    le_ciSup Ordinal.bddAbove_of_small (⟨Order.succ b, hsucc⟩ :
      TopologicalSpace.FirstUncountableOrdinal)
  exact not_lt_of_ge hle (Order.lt_succ b)

variable {X : Type*} [TopologicalSpace X]

/-- **Song--Xuan regular para-Lindelöf theorem**: every $\mathrm{T}_3$ (regular Hausdorff)
para-Lindelöf star-Lindelöf topological space is Lindelöf. -/
theorem lindelofSpace_of_t3Space_paraLindelofSpace_isStarLindelofSpace
    [T3Space X] [ParaLindelofSpace X] [IsStarLindelofSpace X] : LindelofSpace X := by
  refine isNStarLindelofSpace_zero_iff_lindelofSpace.mp ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  by_contra hno
  obtain ⟨𝒢, h𝒢, h𝒢_lc, href_𝒢⟩ := ParaLindelofSpace.exists_open_locallyCountable_refinement h𝒰
  have h𝒢_pc : ∀ x : X, {G ∈ 𝒢 | x ∈ G}.Countable := fun x ↦
    let ⟨W, _, hxW, hcnt⟩ := h𝒢_lc x
    hcnt.mono fun G ⟨hG, hxG⟩ ↦ (⟨hG, ⟨x, hxG, hxW⟩⟩ : G ∈ 𝒢 ∧ (G ∩ W).Nonempty)
  have hno_star : ∀ C : Set X, C.Countable → coverStar C 𝒢 ≠ Set.univ := by
    intro C hC_cnt hC_univ
    let 𝒢_C : Set (Set X) := {G ∈ 𝒢 | (G ∩ C).Nonempty}
    have h𝒢_C_cnt : 𝒢_C.Countable :=
      (hC_cnt.biUnion fun x _ ↦ h𝒢_pc x).mono fun G ⟨hG, x, hxG, hxC⟩ ↦
        mem_iUnion₂.mpr ⟨x, hxC, (⟨hG, hxG⟩ : G ∈ 𝒢 ∧ x ∈ G)⟩
    have : Countable 𝒢_C := h𝒢_C_cnt.to_subtype
    choose U hU𝒰 hGU using fun G : 𝒢_C ↦ isRefinement_iff.mp href_𝒢 G.1 G.2.1
    refine hno ⟨range U, by rintro _ ⟨G, rfl⟩; exact hU𝒰 G, countable_range U,
      eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    rw [iteratedCoverStar_zero]
    obtain ⟨G, hG, hxG, y, hyG, hyC⟩ := mem_coverStar_iff.mp (hC_univ.symm ▸ mem_univ x)
    exact mem_sUnion.mpr ⟨U ⟨G, hG, y, hyG, hyC⟩, ⟨⟨G, hG, y, hyG, hyC⟩, rfl⟩,
      hGU ⟨G, hG, y, hyG, hyC⟩ hxG⟩
  have hex_next : ∀ C : {C : Set X // C.Countable}, ∃ x : X, x ∉ coverStar C.1 𝒢 := by
    intro C
    by_contra hall
    push Not at hall
    exact hno_star C.1 C.2 (eq_univ_iff_forall.mpr hall)
  choose next hnext using hex_next
  let x : TopologicalSpace.FirstUncountableOrdinal → X :=
    WellFounded.fix wellFounded_lt fun α f ↦
      next ⟨range fun p : {β : TopologicalSpace.FirstUncountableOrdinal // β < α} ↦ f p.1 p.2,
        have := countable_Iio_firstUncountableOrdinal α; countable_range _⟩
  have hx_not_star : ∀ {α β : TopologicalSpace.FirstUncountableOrdinal},
      β < α → x α ∉ coverStar {x β} 𝒢 := by
    intro α β hβα
    have hfix : x α = next ⟨range fun p : {γ : TopologicalSpace.FirstUncountableOrdinal // γ < α} ↦
        x p.1, have := countable_Iio_firstUncountableOrdinal α; countable_range _⟩ :=
      WellFounded.fix_eq wellFounded_lt _ α
    intro hmem
    refine (hfix ▸ hnext ⟨range fun p : {γ : TopologicalSpace.FirstUncountableOrdinal // γ < α} ↦
        x p.1, have := countable_Iio_firstUncountableOrdinal α; countable_range _⟩) ?_
    exact coverStar_mono_left (singleton_subset_iff.mpr (⟨⟨β, hβα⟩, rfl⟩ : x β ∈ range _)) hmem
  let E : Set X := range x
  have hG_inter_E : ∀ G ∈ 𝒢, (G ∩ E).Subsingleton := by
    rintro G hG _ ⟨haG, α, rfl⟩ _ ⟨hbG, β, rfl⟩
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (hx_not_star hlt (mem_coverStar_iff.mpr ⟨G, hG, hbG, x α, haG, rfl⟩))
    · rfl
    · exact False.elim (hx_not_star hgt (mem_coverStar_iff.mpr ⟨G, hG, haG, x β, hbG, rfl⟩))
  have hx_inj : Injective x := by
    intro α β heq
    obtain ⟨G, hG, hxG⟩ := h𝒢.exists_mem (x α)
    have hxbG : x β ∈ G := heq ▸ hxG
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exact False.elim (hx_not_star hlt (mem_coverStar_iff.mpr ⟨G, hG, hxbG, x α, hxG, rfl⟩))
    · rfl
    · exact False.elim (hx_not_star hgt (mem_coverStar_iff.mpr ⟨G, hG, hxG, x β, hxbG, rfl⟩))
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨G, hG, hzG⟩ := h𝒢.exists_mem z
    refine ⟨G \ (G ∩ E), fun _ h ↦ h.2 ∘ fun hyE ↦ ⟨h.1, hyE⟩,
      (h𝒢.isOpen hG).sdiff (hG_inter_E G hG).finite.isClosed, ⟨hzG, fun h ↦ hz h.2⟩⟩
  have hO₀ : ∀ y : X, ∃ O₀, IsOpen O₀ ∧ y ∈ O₀ ∧ O₀ ∩ E ⊆ {y} := by
    intro y
    by_cases hyE : y ∈ E
    · obtain ⟨G, hG, hyG⟩ := h𝒢.exists_mem y
      exact ⟨G, h𝒢.isOpen hG, hyG, fun z hz ↦ hG_inter_E G hG hz ⟨hyG, hyE⟩⟩
    · exact ⟨Eᶜ, hE_closed.isOpen_compl, hyE, by simp⟩
  choose O₀ hO₀_open hyO₀ hO₀_sub using hO₀
  have hW_ex : ∀ y : X, ∃ W, IsOpen W ∧ y ∈ W ∧ closure W ⊆ O₀ y := by
    intro y
    obtain ⟨F, hF_nhds, hF_closed, hF_sub⟩ :=
      exists_mem_nhds_isClosed_subset ((hO₀_open y).mem_nhds (hyO₀ y))
    refine ⟨interior F, isOpen_interior, mem_interior_iff_mem_nhds.mpr hF_nhds,
      (closure_mono interior_subset).trans ?_⟩
    rw [hF_closed.closure_eq]
    exact hF_sub
  choose W hW_open hyW hW_cl using hW_ex
  let 𝒲 : Set (Set X) := range W
  have h𝒲 : Set.IsOpenCover 𝒲 := ⟨by rintro _ ⟨y, rfl⟩; exact hW_open y,
    eq_univ_iff_forall.mpr fun y ↦ mem_sUnion.mpr ⟨W y, ⟨y, rfl⟩, hyW y⟩⟩
  obtain ⟨ℋ, hℋ, hℋ_lc, href_ℋ⟩ := ParaLindelofSpace.exists_open_locallyCountable_refinement h𝒲
  have hH_inter_E : ∀ H ∈ ℋ, (H ∩ E).Subsingleton := by
    intro H hH
    obtain ⟨_, ⟨y, rfl⟩, hHW⟩ := isRefinement_iff.mp href_ℋ H hH
    exact Set.subsingleton_singleton.anti
      ((inter_subset_inter_left E (hHW.trans (subset_closure.trans (hW_cl y)))).trans (hO₀_sub y))
  choose H_α hH_α hxH_α using fun α : TopologicalSpace.FirstUncountableOrdinal ↦
    hℋ.exists_mem (x α)
  have hxH_inj : Injective H_α := by
    intro α β heq
    have hmem₁ : x α ∈ H_α α ∩ E := ⟨hxH_α α, α, rfl⟩
    have hmem₂ : x β ∈ H_α α ∩ E := ⟨heq ▸ hxH_α β, β, rfl⟩
    exact hx_inj (hH_inter_E (H_α α) (hH_α α) hmem₁ hmem₂)
  choose U_lc hU_lc_open hyU_lc hU_lc_cnt using hℋ_lc
  let O : X → Set X := fun y ↦ U_lc y ∩ O₀ y
  have hO_open : ∀ y : X, IsOpen (O y) := fun y ↦ (hU_lc_open y).inter (hO₀_open y)
  have hyO : ∀ y : X, y ∈ O y := fun y ↦ ⟨hyU_lc y, hyO₀ y⟩
  have hO_sub : ∀ y : X, O y ∩ E ⊆ {y} := fun y ↦
    (inter_subset_inter_left E inter_subset_right).trans (hO₀_sub y)
  have hO_cnt : ∀ y : X, {H ∈ ℋ | (H ∩ O y).Nonempty}.Countable := fun y ↦
    (hU_lc_cnt y).mono fun H ⟨hH, hne⟩ ↦
      (⟨hH, hne.mono (inter_subset_inter_right H inter_subset_left)⟩ :
        H ∈ ℋ ∧ (H ∩ U_lc y).Nonempty)
  let G_set : TopologicalSpace.FirstUncountableOrdinal → Set X := fun α ↦ H_α α ∩ O (x α)
  have hG_set_open : ∀ α, IsOpen (G_set α) := fun α ↦ (hℋ.isOpen (hH_α α)).inter (hO_open (x α))
  have hxG_set : ∀ α, x α ∈ G_set α := fun α ↦ ⟨hxH_α α, hyO (x α)⟩
  have hG_set_mem_iff : ∀ α β, x α ∈ G_set β ↔ α = β := by
    intro α β
    refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ hxG_set α⟩
    exact hx_inj (mem_singleton_iff.mp (hO_sub (x β) ⟨hmem.2, α, rfl⟩))
  let ℳ : Set (Set X) := range G_set ∪ {O y | y ∈ Eᶜ}
  have hℳ : Set.IsOpenCover ℳ := by
    refine ⟨?_, eq_univ_iff_forall.mpr fun z ↦ ?_⟩
    · rintro M (⟨α, rfl⟩ | ⟨y, _, rfl⟩)
      exacts [hG_set_open α, hO_open y]
    · by_cases hzE : z ∈ E
      · obtain ⟨α, rfl⟩ := hzE
        exact mem_sUnion.mpr ⟨G_set α, Or.inl ⟨α, rfl⟩, hxG_set α⟩
      · exact mem_sUnion.mpr ⟨O z, Or.inr ⟨z, hzE, rfl⟩, hyO z⟩
  have hℳ_unique : ∀ β M, M ∈ ℳ → x β ∈ M → M = G_set β := by
    rintro β M (⟨α, rfl⟩ | ⟨y, hyE, rfl⟩) hxM
    · exact congrArg G_set ((hG_set_mem_iff β α).mp hxM).symm
    · exact False.elim (hyE ((mem_singleton_iff.mp (hO_sub y ⟨hxM, β, rfl⟩)) ▸ ⟨β, rfl⟩))
  obtain ⟨ℳ', hℳ'_sub, hℳ'_cnt, hℳ'_univ⟩ :=
    IsStarLindelofSpace.exists_countable_subset_coverStar ℳ hℳ
  have hM_cnt : ∀ M ∈ ℳ', {H ∈ ℋ | (H ∩ M).Nonempty}.Countable := by
    intro M hM'
    rcases hℳ'_sub hM' with ⟨α, rfl⟩ | ⟨y, _, rfl⟩
    · exact (hO_cnt (x α)).mono fun H ⟨hH, hne⟩ ↦
        (⟨hH, hne.mono (inter_subset_inter_right H inter_subset_right)⟩ :
          H ∈ ℋ ∧ (H ∩ O (x α)).Nonempty)
    · exact hO_cnt y
  let I : Set TopologicalSpace.FirstUncountableOrdinal := {α | (G_set α ∩ ⋃₀ ℳ').Nonempty}
  have hI_cnt : I.Countable := by
    have hI_eq : I = ⋃ M ∈ ℳ', {α | (G_set α ∩ M).Nonempty} := by
      ext α
      simp only [I, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨x, hxG, M, hM', hxM⟩
        exact ⟨M, hM', x, hxG, hxM⟩
      · rintro ⟨M, hM', x, hxG, hxM⟩
        exact ⟨x, hxG, M, hM', hxM⟩
    rw [hI_eq]
    refine hℳ'_cnt.biUnion fun M hM' ↦ ?_
    refine ((hM_cnt M hM').preimage hxH_inj).mono fun α hne ↦ ?_
    exact (⟨hH_α α, hne.mono (inter_subset_inter_left M inter_subset_left)⟩ :
      H_α α ∈ ℋ ∧ (H_α α ∩ M).Nonempty)
  have hI_ne_univ : I ≠ Set.univ := fun hI_univ ↦
    not_countable_firstUncountableOrdinal
      (@Countable.of_equiv _ _ (hI_univ ▸ hI_cnt).to_subtype (Equiv.Set.univ _))
  obtain ⟨β, hβI⟩ := nonempty_compl.mpr hI_ne_univ
  obtain ⟨M, hM, hxβM, hM_inter⟩ := mem_coverStar_iff.mp (hℳ'_univ.symm ▸ mem_univ (x β))
  obtain rfl := hℳ_unique β M hM hxβM
  exact hβI hM_inter

/-- **Song--Xuan characterization**: in a $\mathrm{T}_3$ (regular Hausdorff) para-Lindelöf
topological space $X$, Lindelöfness is equivalent to star-Lindelöfness. -/
theorem lindelofSpace_iff_isStarLindelofSpace_of_t3Space_paraLindelofSpace
    [T3Space X] [ParaLindelofSpace X] : LindelofSpace X ↔ IsStarLindelofSpace X :=
  ⟨fun _ ↦ inferInstance,
    fun _ ↦ lindelofSpace_of_t3Space_paraLindelofSpace_isStarLindelofSpace⟩

end RegularParaLindelofEquivalence

/-! ### Sharpness witnesses on the first uncountable ordinal -/

section SharpnessWitnesses

/-- `TopologicalSpace.FirstUncountableOrdinal` ($\Omega_0 = [0, \omega_1)$) is not meta-Lindelöf,
showing that `MetaLindelofSpace` cannot be omitted from the Xuan--Shi characterization even on
$\mathrm{T}_5$ strongly star-compact spaces. -/
theorem not_metaLindelofSpace_firstUncountableOrdinal :
    ¬ MetaLindelofSpace TopologicalSpace.FirstUncountableOrdinal := by
  intro hM
  have := hM
  have : CountablyCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  exact TopologicalSpace.not_lindelofSpace_firstUncountableOrdinal
    lindelofSpace_of_metaLindelofSpace_isStronglyStarLindelofSpace

/-- `TopologicalSpace.FirstUncountableOrdinal` ($\Omega_0 = [0, \omega_1)$) is not para-Lindelöf,
showing that `ParaLindelofSpace` cannot be omitted from the Song--Xuan theorem even on
$\mathrm{T}_5$ strongly star-Lindelöf spaces. -/
theorem not_paraLindelofSpace_firstUncountableOrdinal :
    ¬ ParaLindelofSpace TopologicalSpace.FirstUncountableOrdinal :=
  fun hP ↦ not_metaLindelofSpace_firstUncountableOrdinal (have := hP; inferInstance)

/-- `TopologicalSpace.FirstUncountableOrdinal` ($\Omega_0 = [0, \omega_1)$) is $\mathrm{T}_3$
(hence regular) and strongly star-Lindelöf (hence star-Lindelöf), yet neither Lindelöf,
meta-Lindelöf, nor para-Lindelöf. -/
theorem isStronglyStarLindelofSpace_firstUncountableOrdinal :
    T3Space TopologicalSpace.FirstUncountableOrdinal ∧
      RegularSpace TopologicalSpace.FirstUncountableOrdinal ∧
      IsStronglyStarLindelofSpace TopologicalSpace.FirstUncountableOrdinal ∧
      IsStarLindelofSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ LindelofSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ MetaLindelofSpace TopologicalSpace.FirstUncountableOrdinal ∧
      ¬ ParaLindelofSpace TopologicalSpace.FirstUncountableOrdinal := by
  have : T5Space TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.t5Space_firstUncountableOrdinal
  have : CountablyCompactSpace TopologicalSpace.FirstUncountableOrdinal :=
    TopologicalSpace.countablyCompactSpace_firstUncountableOrdinal
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    TopologicalSpace.not_lindelofSpace_firstUncountableOrdinal,
    not_metaLindelofSpace_firstUncountableOrdinal,
    not_paraLindelofSpace_firstUncountableOrdinal⟩

/-- Existential sharpness witness for the Xuan--Shi and Song--Xuan theorems: there exists a
$\mathrm{T}_3$ (hence regular) strongly star-Lindelöf (hence star-Lindelöf) topological space that
is neither Lindelöf, meta-Lindelöf, nor para-Lindelöf. -/
theorem exists_t3Space_isStronglyStarLindelofSpace_not_lindelofSpace :
    ∃ (X : Type 1) (t : TopologicalSpace X),
      @T3Space X t ∧ @RegularSpace X t ∧
        @IsStronglyStarLindelofSpace X t ∧ @IsStarLindelofSpace X t ∧
        ¬ @LindelofSpace X t ∧ ¬ @MetaLindelofSpace X t ∧ ¬ @ParaLindelofSpace X t := by
  obtain ⟨hT3, hReg, hSSL, hSL, hNotL, hNotML, hNotPL⟩ :=
    isStronglyStarLindelofSpace_firstUncountableOrdinal
  exact ⟨TopologicalSpace.FirstUncountableOrdinal, inferInstance,
    hT3, hReg, hSSL, hSL, hNotL, hNotML, hNotPL⟩

end SharpnessWitnesses

end Topology

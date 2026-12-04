/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.Matroid.RotaBasis

import PaperLib.Combinatorics.Graph.TreePacking
import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection

/-!
# Rado's Matroid Transversal Theorem and Graphic Transversal Trees

This module develops Rado's matroid transversal theorem in full generality (without finiteness,
finite-rank, or ground-inclusion assumptions), together with its finite-rank `Matroid.rk` and
`Matroid.IsRainbowIndep` forms and the graphic specialization characterizing rainbow spanning
trees via `Graph.activeVertexSet` and `Graph.IsActiveConnected`.

## Main declarations

* `Matroid.exists_inj_indep_iff_eRk`, `Matroid.exists_inj_indep_iff_eRk'`,
  `Matroid.exists_rainbowIndep_ncard_eq_iff_eRk`,
  `Matroid.exists_rainbowIndep_ncard_eq_iff_eRk'`: full-generality `ℕ∞`-rank formulations of
  Rado's matroid transversal theorem via injective transversals and `Matroid.IsRainbowIndep`.
* `Matroid.exists_inj_indep_iff_rk`, `Matroid.exists_inj_indep_iff_rk'`,
  `Matroid.exists_rainbowIndep_ncard_eq_iff_rk`,
  `Matroid.exists_rainbowIndep_ncard_eq_iff_rk'`: `[M.RankFinite]`-guarded natural-number rank
  versions of Rado's theorem.
* `Graph.mem_activeVertexSet_restrict_iff`, `Graph.activeVertexSet_restrict_biUnion`,
  `Graph.nonempty_activeVertexSet_restrict_of_nonempty`,
  `Graph.ConnectedComponent.vertexSet_subset_activeVertexSet_or_eq_singleton`,
  `Graph.cycleMatroid_rk_add_one_le_ncard_activeVertexSet`,
  `Graph.cycleMatroid_rk_eq_finsum_activeComponent`: active-vertex and active-component rank bridge
  lemmas for `G.cycleMatroid`.
* `Graph.exists_rainbow_isSpanningTree_iff`, `Graph.exists_rainbow_isSpanningTree_iff'`: graphic
  Rado theorem characterizing rainbow spanning trees of connected finite-vertex multigraphs for
  nonempty active-connected edge families.
* Positive and sharpness witnesses: `Matroid.exists_rainbowIndep_unif_two_three_witness`,
  `Matroid.exists_infinite_rank_rk_rado_failure`, `Graph.exists_rainbow_isSpanningTree_k3_witness`,
  `Graph.exists_rainbow_isSpanningTree_empty_subset_counterexample`.
-/

public section

open Set Function
open scoped Graph

private lemma ncard_biUnion_finset_eq_sum {α ι : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) (hdisj : (s : Set ι).PairwiseDisjoint f) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have ha_fin : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hs_fin : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hs_disj : (s : Set ι).PairwiseDisjoint f :=
      hdisj.subset (by simp [Finset.coe_insert])
    have hU_fin : (⋃ i ∈ s, f i).Finite := s.finite_toSet.biUnion hs_fin
    have hdisj_a : Disjoint (f a) (⋃ i ∈ s, f i) := by
      refine disjoint_iUnion₂_right.mpr fun i hi ↦ ?_
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [ncard_union_eq hdisj_a ha_fin hU_fin, ih hs_fin hs_disj]

private lemma ncard_iUnion_fintype_eq_sum {α ι : Type*} [Fintype ι] (f : ι → Set α)
    (hfin : ∀ i, (f i).Finite) (hdisj : Pairwise (Disjoint on f)) :
    (⋃ i, f i).ncard = ∑ i, (f i).ncard := by
  have hbi : (⋃ i ∈ (Finset.univ : Finset ι), f i) = ⋃ i, f i := by ext x; simp
  rw [← hbi]
  exact ncard_biUnion_finset_eq_sum Finset.univ f (fun i _ ↦ hfin i)
    (fun i _ j _ hij ↦ hdisj hij)

namespace Matroid

/-! ### 1. Rado's Matroid Transversal Theorem -/

section Rado

private lemma exists_inj_indep_of_rainbow {α ι : Type*} {M : Matroid α} {S : Finset ι}
    {E : ι → Set α} {T : Set (α × ι)} (hT : M.IsRainbowIndep E T)
    (hsnd : Prod.snd '' T ⊆ (S : Set ι)) (hcard : T.ncard = S.card) :
    ∃ f : S → α, Function.Injective f ∧ (∀ i : S, f i ∈ E i.1) ∧
      Set.range f = Prod.fst '' T ∧ M.Indep (Set.range f) := by
  have hTfin : T.Finite := (S.finite_toSet.subset hsnd).of_finite_image hT.injOn_snd
  have hsnd_eq : Prod.snd '' T = (S : Set ι) := by
    refine eq_of_subset_of_ncard_le hsnd ?_ S.finite_toSet
    rw [hT.ncard_snd_image, hcard, ncard_coe_finset]
  have hex : ∀ i : S, ∃ x : α, (x, i.1) ∈ T := fun i ↦ by
    obtain ⟨p, hpT, hpi⟩ := hsnd_eq.symm.subset i.2
    exact ⟨p.1, (Prod.ext rfl hpi.symm : (p.1, i.1) = p) ▸ hpT⟩
  choose f hfT using hex
  have hfst_eq : Set.range f = Prod.fst '' T := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; exact ⟨(f i, i.1), hfT i, rfl⟩
    · rintro ⟨⟨y, j⟩, hyT, rfl⟩
      have hjS : j ∈ S := hsnd ⟨(y, j), hyT, rfl⟩
      have hp : (f ⟨j, hjS⟩, j) = (y, j) := hT.injOn_snd (hfT ⟨j, hjS⟩) hyT rfl
      exact ⟨⟨j, hjS⟩, (Prod.mk.inj hp).1⟩
  refine ⟨f, fun i₁ i₂ heq ↦ ?_, fun i ↦ mem_colouredUniv_iff.mp (hT.subset_colouredUniv (hfT i)),
    hfst_eq, by rw [hfst_eq]; exact hT.indep_fst⟩
  have hp := hT.injOn_fst (hfT i₁) (hfT i₂) heq
  exact Subtype.ext (Prod.mk.inj hp).2

private lemma exists_rainbow_of_inj_indep {α ι : Type*} {M : Matroid α} {S : Finset ι}
    {E : ι → Set α} {f : S → α} (hf_inj : Function.Injective f) (hf_mem : ∀ i : S, f i ∈ E i.1)
    (hf_ind : M.Indep (Set.range f)) :
    ∃ T : Set (α × ι),
      M.IsRainbowIndep E T ∧ Prod.snd '' T ⊆ (S : Set ι) ∧ T.ncard = S.card := by
  let g : S → α × ι := fun i ↦ (f i, i.1)
  have hg_inj : Function.Injective g := fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2
  let T : Set (α × ι) := Set.range g
  have hfst : Prod.fst '' T = Set.range f := by
    ext x; simp [T, g]
  have hsnd : Prod.snd '' T ⊆ (S : Set ι) := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact i.2
  refine ⟨T, ?_, hsnd, ?_⟩
  · rw [isRainbowIndep_iff]
    refine ⟨?_, ?_, ?_, by rw [hfst]; exact hf_ind⟩
    · rintro _ ⟨i, rfl⟩; exact mem_colouredUniv_iff.mpr (hf_mem i)
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ heq; exact congrArg g (hf_inj heq)
    · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ heq; exact congrArg g (Subtype.ext heq)
  · rw [ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Rado's Matroid Transversal Theorem (`eRk` form, arbitrary matroids)**: for any matroid
`M : Matroid α`, finite index subset `S : Finset ι`, and family `E : ι → Set α` (with no
finiteness, finite-rank, or `E i ⊆ M.E` assumption), `E` admits an injective `M`-independent
transversal on `S` if and only if `(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I ⊆ S`. -/
theorem exists_inj_indep_iff_eRk {α ι : Type*} (M : Matroid α) (S : Finset ι)
    (E : ι → Set α) :
    (∃ f : S → α, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
      M.Indep (Set.range f)) ↔
      ∀ I ⊆ S, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  classical
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩ I hIS
    let J : Set α := f '' {i : S | i.1 ∈ I}
    have hJ_sub_rng : J ⊆ Set.range f := image_subset_range _ _
    have hJ_ind : M.Indep J := hf_ind.subset hJ_sub_rng
    have hJ_sub_U : J ⊆ ⋃ i ∈ I, E i := by
      rintro _ ⟨i, hiI, rfl⟩
      exact mem_biUnion hiI (hf_mem i)
    have hJ_card : J.encard = (I.card : ℕ∞) := by
      rw [hf_inj.injOn.encard_image]
      have himg : Subtype.val '' ({i : S | i.1 ∈ I} : Set S) = (I : Set ι) := by
        ext j
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
          Finset.mem_coe]
        exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hIS hj, hj⟩⟩
      rw [← Subtype.val_injective.injOn.encard_image, himg, encard_coe_eq_coe_finsetCard]
    rw [← hJ_card, ← hJ_ind.eRk_eq_encard]
    exact M.eRk_mono hJ_sub_U
  · intro hRado
    have hexJ : ∀ I : S.powerset,
        ∃ J : Set α, J ⊆ (⋃ i ∈ I.1, E i) ∧ M.Indep J ∧ J.encard = I.1.card := fun I ↦
      le_eRk_iff.mp (hRado I.1 (Finset.mem_powerset.mp I.2))
    choose J hJ_sub hJ_ind hJ_card using hexJ
    have hJ_fin : ∀ I : S.powerset, (J I).Finite :=
      fun I ↦ finite_of_encard_eq_coe (hJ_card I)
    have hJ_ncard : ∀ I : S.powerset, (J I).ncard = I.1.card := fun I ↦ by
      rw [← Nat.cast_inj (R := ℕ∞), (hJ_fin I).cast_ncard_eq, hJ_card I]
    let F : S → Set α := fun i ↦
      ⋃ (I : S.powerset) (_ : i.1 ∈ I.1), J I ∩ E i.1
    have hF_fin : ∀ i : S, (F i).Finite := fun i ↦
      finite_iUnion fun I ↦ finite_iUnion fun _ ↦ (hJ_fin I).inter_of_left _
    have hF_sub : ∀ i : S, F i ⊆ E i.1 := fun i x hx ↦ by
      simp only [F, mem_iUnion] at hx
      obtain ⟨_, _, _, hxE⟩ := hx
      exact hxE
    let D : Set (α × S) := colouredUniv F
    have hD_fin : D.Finite := finite_colouredUniv hF_fin
    let M₁ : Matroid (α × S) := M.comapOn D Prod.fst
    have hM₁_fin : M₁.Finite := ⟨hD_fin⟩
    let M₂ : Matroid (α × S) :=
      partitionMatroid D (colouredSlice F) (fun _ ↦ 1) (pairwise_disjoint_colouredSlice F)
    have hM₂_fin : M₂.Finite := ⟨hD_fin⟩
    have hcov : D ⊆ ⋃ i : S, colouredSlice F i := by
      rw [iUnion_colouredSlice]
    have hinter : ∀ X ⊆ M₁.E, S.card ≤ M₁.rk X + M₂.rk (M₁.E \ X) := by
      intro X hXD
      rw [comapOn_ground_eq] at hXD
      let IS : Finset S := Finset.univ.filter fun i : S ↦ ∀ x ∈ F i, (x, i) ∈ X
      let I : Finset ι := IS.image Subtype.val
      have hIS_card : I.card = IS.card :=
        Finset.card_image_of_injective IS Subtype.val_injective
      have hI_mem : I ∈ S.powerset := Finset.mem_powerset.mpr fun j hj ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
        exact i.2
      let Ip : S.powerset := ⟨I, hI_mem⟩
      have hJ_col : ∀ x : J Ip, ∃ i ∈ IS, x.1 ∈ E i.1 := fun x ↦ by
        have hmem := hJ_sub Ip x.2
        simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨j, hjI, hxj⟩ := hmem
        obtain ⟨i, hiIS, rfl⟩ := Finset.mem_image.mp hjI
        exact ⟨i, hiIS, hxj⟩
      choose g hgIS hgE using hJ_col
      let K : Set (α × S) := Set.range fun x : J Ip ↦ (x.1, g x)
      have hK_X : K ⊆ X := by
        rintro _ ⟨x, rfl⟩
        refine (Finset.mem_filter.mp (hgIS x)).2 x.1 ?_
        simp only [F, mem_iUnion]
        exact ⟨Ip, Finset.mem_image_of_mem _ (hgIS x), x.2, hgE x⟩
      have hK_fst : Prod.fst '' K = J Ip := by
        ext z
        refine ⟨?_, ?_⟩
        · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
        · intro hz; exact ⟨(z, g ⟨z, hz⟩), ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      have hK_inj : K.InjOn Prod.fst := by
        rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ heq
        dsimp only at heq
        have : x₁ = x₂ := Subtype.ext heq
        subst this; rfl
      have hK_ind : M₁.Indep K :=
        comapOn_indep_iff.mpr ⟨by rw [hK_fst]; exact hJ_ind Ip, hK_inj, hK_X.trans hXD⟩
      have hK_ncard : K.ncard = IS.card := by
        have hinj : Function.Injective (fun x : J Ip ↦ (x.1, g x)) :=
          fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).1
        have hJ_card_eq : (J Ip).ncard = IS.card := (hJ_ncard Ip).trans hIS_card
        rw [ncard_range_of_injective hinj, Nat.card_coe_set_eq, hJ_card_eq]
      have hrk₁ : IS.card ≤ M₁.rk X := by
        rw [← hK_ncard, ← hK_ind.rk_eq_ncard]
        exact M₁.rk_mono_of_isRkFinite (M₁.isRkFinite_set X) hK_X
      let ISc : Finset S := Finset.univ \ IS
      have hexY : ∀ i : ISc, ∃ y ∈ F i.1, (y, i.1) ∉ X := fun i ↦ by
        have hnot : ¬ ∀ x ∈ F i.1, (x, i.1) ∈ X := fun hall ↦
          (Finset.mem_sdiff.mp i.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
        push Not at hnot
        exact hnot
      choose y hyF hyX using hexY
      let L : Set (α × S) := Set.range fun i : ISc ↦ (y i, i.1)
      have hL_compl : L ⊆ D \ X := by
        rintro _ ⟨i, rfl⟩
        exact ⟨mem_colouredUniv_iff.mpr (hyF i), hyX i⟩
      have hL_ind : M₂.Indep L := by
        rw [partitionMatroid_indep_iff_of_subset hcov]
        refine ⟨hL_compl.trans sdiff_subset, fun j ↦ ?_⟩
        rw [Nat.cast_one, encard_le_one_iff]
        rintro _ _ ⟨⟨i₁, rfl⟩, hp₁⟩ ⟨⟨i₂, rfl⟩, hp₂⟩
        have h₁ := (mem_colouredSlice_iff.mp hp₁).2
        have h₂ := (mem_colouredSlice_iff.mp hp₂).2
        have hi : i₁ = i₂ := Subtype.ext (h₁.trans h₂.symm)
        subst hi; rfl
      have hL_ncard : L.ncard = S.card - IS.card := by
        have hinj : Function.Injective (fun i : ISc ↦ (y i, i.1)) :=
          fun _ _ h ↦ Subtype.ext (Prod.mk.inj h).2
        rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_coe]
      have hrk₂ : S.card - IS.card ≤ M₂.rk (M₁.E \ X) := by
        rw [comapOn_ground_eq, ← hL_ncard, ← hL_ind.rk_eq_ncard]
        exact M₂.rk_mono_of_isRkFinite (M₂.isRkFinite_set _) hL_compl
      omega
    obtain ⟨T, hT₁, hT₂, hTcard⟩ := (exists_common_indep_ncard_eq_iff M₁ M₂ S.card).mpr hinter
    obtain ⟨hT_fst_ind, hT_fst_inj, hT_D⟩ := comapOn_indep_iff.mp hT₁
    obtain ⟨-, hT_cov, hT_cap⟩ := partitionMatroid_indep_iff.mp hT₂
    have hT_fin : T.Finite := hD_fin.subset hT_D
    have hT_slices_eq : ∀ i : S, (T ∩ colouredSlice F i).ncard = 1 := by
      have hdisj : Pairwise (Disjoint on fun i : S ↦ T ∩ colouredSlice F i) :=
        fun _ _ hne ↦ (pairwise_disjoint_colouredSlice F hne).mono inter_subset_right
          inter_subset_right
      have hunion : (⋃ i : S, T ∩ colouredSlice F i) = T := by
        ext p
        simp only [mem_iUnion, mem_inter_iff]
        exact ⟨fun ⟨_, hpT, _⟩ ↦ hpT, fun hpT ↦
          let ⟨i, hi⟩ := mem_iUnion.mp (hT_cov hpT); ⟨i, hpT, hi⟩⟩
      have hsum : (∑ i : S, (T ∩ colouredSlice F i).ncard) = S.card := by
        rw [← ncard_iUnion_fintype_eq_sum _ (fun i ↦ hT_fin.inter_of_left _) hdisj, hunion,
          hTcard]
      have hle1 : ∀ i : S, (T ∩ colouredSlice F i).ncard ≤ 1 := fun i ↦ by
        rw [← Nat.cast_le (α := ℕ∞), (hT_fin.inter_of_left _).cast_ncard_eq]
        simpa using hT_cap i
      by_contra! hex
      obtain ⟨i₀, hi₀⟩ := hex
      have hlt : (T ∩ colouredSlice F i₀).ncard = 0 := by have := hle1 i₀; omega
      have hle_sum : ∑ i : S, (T ∩ colouredSlice F i).ncard ≤
          ∑ i ∈ Finset.univ.erase i₀, 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlt, zero_add]
        exact Finset.sum_le_sum fun i _ ↦ hle1 i
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_coe] at hle_sum
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀.1, i₀.2⟩
      omega
    have hex_f : ∀ i : S, ∃ x : α, (x, i) ∈ T ∧ x ∈ F i := fun i ↦ by
      have hne : (T ∩ colouredSlice F i).Nonempty :=
        (ncard_pos (hT_fin.inter_of_left _)).mp (by rw [hT_slices_eq i]; omega)
      obtain ⟨⟨x, j⟩, hpT, hpS⟩ := hne
      obtain ⟨hxF, hj⟩ := mem_colouredSlice_iff.mp hpS
      dsimp only at hj; subst hj
      exact ⟨x, hpT, hxF⟩
    choose f hfT hfF using hex_f
    have hT_range : Set.range (fun i : S ↦ (f i, i)) = T := by
      ext p
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩; exact hfT i
      · intro hpT
        obtain ⟨i, hiS⟩ := mem_iUnion.mp (hT_cov hpT)
        have hsub : (T ∩ colouredSlice F i).Subsingleton :=
          encard_le_one_iff_subsingleton.mp (by simpa using hT_cap i)
        have hp_eq : p = (f i, i) :=
          hsub ⟨hpT, hiS⟩ ⟨hfT i, mem_colouredSlice_iff.mpr ⟨hfF i, rfl⟩⟩
        exact ⟨i, hp_eq.symm⟩
    have hf_rng : Set.range f = Prod.fst '' T := by
      rw [← hT_range]
      ext x; simp
    refine ⟨f, fun i₁ i₂ heq ↦ ?_, fun i ↦ hF_sub i (hfF i), by rw [hf_rng]; exact hT_fst_ind⟩
    exact (Prod.mk.inj (hT_fst_inj (hfT i₁) (hfT i₂) heq)).2

/-- **Rado's Matroid Transversal Theorem (`[Finite ι]`, `eRk` form)**: a finite-indexed family
`E : ι → Set α` admits an injective `M`-independent transversal on `ι` if and only if
`(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I : Finset ι`. -/
theorem exists_inj_indep_iff_eRk' {α ι : Type*} [Finite ι] (M : Matroid α) (E : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧ M.Indep (Set.range f)) ↔
      ∀ I : Finset ι, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hrhs : (∀ I : Finset ι, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)) ↔
      ∀ I : Finset ι, I ⊆ (Finset.univ : Finset ι) →
        (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) :=
    ⟨fun h I _ ↦ h I, fun h I ↦ h I (Finset.subset_univ I)⟩
  rw [hrhs, ← exists_inj_indep_iff_eRk M Finset.univ E]
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩
    let f' : ↥(Finset.univ : Finset ι) → α := fun i ↦ f i.1
    have hf'_rng : Set.range f' = Set.range f := by
      ext x; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ Subtype.ext (hf_inj h), fun i ↦ hf_mem i.1,
      by rw [hf'_rng]; exact hf_ind⟩
  · rintro ⟨f, hf_inj, hf_mem, hf_ind⟩
    let f' : ι → α := fun i ↦ f ⟨i, Finset.mem_univ i⟩
    have hf'_rng : Set.range f' = Set.range f := by
      ext x; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ congrArg Subtype.val (hf_inj h),
      fun i ↦ hf_mem ⟨i, Finset.mem_univ i⟩, by rw [hf'_rng]; exact hf_ind⟩

/-- **Rado's Matroid Transversal Theorem (`IsRainbowIndep`, `Finset ι`, `eRk` form)**: `M` admits
a rainbow independent set `T` using `S.card` colours inside `S` iff
`(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I ⊆ S`. -/
theorem exists_rainbowIndep_ncard_eq_iff_eRk {α ι : Type*} (M : Matroid α) (S : Finset ι)
    (E : ι → Set α) :
    (∃ T : Set (α × ι), M.IsRainbowIndep E T ∧ Prod.snd '' T ⊆ (S : Set ι) ∧
      T.ncard = S.card) ↔
      ∀ I ⊆ S, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  rw [← exists_inj_indep_iff_eRk M S E]
  refine ⟨fun ⟨_, hT, hsnd, hcard⟩ ↦ ?_,
    fun ⟨_, hf_inj, hf_mem, hf_ind⟩ ↦ exists_rainbow_of_inj_indep hf_inj hf_mem hf_ind⟩
  obtain ⟨f, hf_inj, hf_mem, -, hf_ind⟩ := exists_inj_indep_of_rainbow hT hsnd hcard
  exact ⟨f, hf_inj, hf_mem, hf_ind⟩

/-- **Rado's Matroid Transversal Theorem (`IsRainbowIndep`, `[Fintype ι]`, `eRk` form)**: `M`
admits a rainbow independent set `T` of size `Fintype.card ι` iff
`(I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i)` for every `I : Finset ι`. -/
theorem exists_rainbowIndep_ncard_eq_iff_eRk' {α ι : Type*} [Fintype ι] (M : Matroid α)
    (E : ι → Set α) :
    (∃ T : Set (α × ι), M.IsRainbowIndep E T ∧ T.ncard = Fintype.card ι) ↔
      ∀ I : Finset ι, (I.card : ℕ∞) ≤ M.eRk (⋃ i ∈ I, E i) := by
  have hiff := exists_rainbowIndep_ncard_eq_iff_eRk M Finset.univ E
  simp only [Finset.coe_univ, subset_univ, true_and, Finset.card_univ, Finset.subset_univ,
    forall_true_left] at hiff
  exact hiff

/-- **Rado's Matroid Transversal Theorem (`rk` form for finite-rank matroids)**: when
`M.RankFinite`, `E` admits an injective `M`-independent transversal on `S` iff
`I.card ≤ M.rk (⋃ i ∈ I, E i)` for every `I ⊆ S`. -/
theorem exists_inj_indep_iff_rk {α ι : Type*} (M : Matroid α) [M.RankFinite] (S : Finset ι)
    (E : ι → Set α) :
    (∃ f : S → α, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
      M.Indep (Set.range f)) ↔
      ∀ I ⊆ S, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_inj_indep_iff_eRk]
  refine forall_congr' fun I ↦ forall_congr' fun _ ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

/-- **Rado's Matroid Transversal Theorem (`[Finite ι]`, `rk` form for finite-rank matroids)**. -/
theorem exists_inj_indep_iff_rk' {α ι : Type*} [Finite ι] (M : Matroid α) [M.RankFinite]
    (E : ι → Set α) :
    (∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧ M.Indep (Set.range f)) ↔
      ∀ I : Finset ι, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_inj_indep_iff_eRk']
  refine forall_congr' fun I ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

/-- **Rado's Matroid Transversal Theorem (`IsRainbowIndep`, `Finset ι`, `rk` form)**. -/
theorem exists_rainbowIndep_ncard_eq_iff_rk {α ι : Type*} (M : Matroid α) [M.RankFinite]
    (S : Finset ι) (E : ι → Set α) :
    (∃ T : Set (α × ι), M.IsRainbowIndep E T ∧ Prod.snd '' T ⊆ (S : Set ι) ∧
      T.ncard = S.card) ↔
      ∀ I ⊆ S, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_rainbowIndep_ncard_eq_iff_eRk]
  refine forall_congr' fun I ↦ forall_congr' fun _ ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

/-- **Rado's Matroid Transversal Theorem (`IsRainbowIndep`, `[Fintype ι]`, `rk` form)**. -/
theorem exists_rainbowIndep_ncard_eq_iff_rk' {α ι : Type*} [Fintype ι] (M : Matroid α)
    [M.RankFinite] (E : ι → Set α) :
    (∃ T : Set (α × ι), M.IsRainbowIndep E T ∧ T.ncard = Fintype.card ι) ↔
      ∀ I : Finset ι, I.card ≤ M.rk (⋃ i ∈ I, E i) := by
  rw [exists_rainbowIndep_ncard_eq_iff_eRk']
  refine forall_congr' fun I ↦ ?_
  rw [← M.cast_rk_eq (M.isRkFinite_set (⋃ i ∈ I, E i)), Nat.cast_le]

end Rado

end Matroid

/-! ### 2. Graphic Rado Specialization and Active-Component Rank Bridges -/

namespace Graph

section ActiveComponents

/-- A vertex `x` is active in `G.restrict F` iff `x` is incident in `G` with some edge `e ∈ F`. -/
theorem mem_activeVertexSet_restrict_iff {α β : Type*} (G : Graph α β) (F : Set β) {x : α} :
    x ∈ (G.restrict F).activeVertexSet ↔ ∃ e ∈ F, G.Inc e x := by
  rw [mem_activeVertexSet_iff]
  simp only [Set.Nonempty, mem_incidenceSet, Inc, restrict_isLink]
  exact ⟨fun ⟨e, y, he⟩ ↦ ⟨e, he.1, y, he.2⟩, fun ⟨e, heF, y, he⟩ ↦ ⟨e, y, heF, he⟩⟩

/-- Active vertices of a restricted union equal the union of the active vertex sets. -/
theorem activeVertexSet_restrict_biUnion {α β ι : Type*} (G : Graph α β) (s : Set ι)
    (E : ι → Set β) :
    (G.restrict (⋃ i ∈ s, E i)).activeVertexSet =
      ⋃ i ∈ s, (G.restrict (E i)).activeVertexSet := by
  ext x
  simp only [mem_activeVertexSet_restrict_iff, mem_iUnion, exists_prop]
  exact ⟨fun ⟨e, ⟨i, hi, heE⟩, hinc⟩ ↦ ⟨i, hi, e, heE, hinc⟩,
    fun ⟨i, hi, e, heE, hinc⟩ ↦ ⟨e, ⟨i, hi, heE⟩, hinc⟩⟩

/-- If `F` meets `E(G)`, then `G.restrict F` has at least one active vertex. -/
theorem nonempty_activeVertexSet_restrict_of_nonempty {α β : Type*} (G : Graph α β) {F : Set β}
    (hF : (F ∩ E(G)).Nonempty) : (G.restrict F).activeVertexSet.Nonempty := by
  obtain ⟨e, heF, heE⟩ := hF
  obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
  exact ⟨x, (G.mem_activeVertexSet_restrict_iff F).mpr ⟨e, heF, hxy.inc_left⟩⟩

/-- Every connected component of a multigraph `H` either has all its vertices inside
`H.activeVertexSet` or consists of a single isolated vertex in `V(H) \ H.activeVertexSet`. -/
theorem ConnectedComponent.vertexSet_subset_activeVertexSet_or_eq_singleton
    {α β : Type*} {H : Graph α β} (C : H.ConnectedComponent) :
    V(C.1) ⊆ H.activeVertexSet ∨ ∃ x ∈ V(H) \ H.activeVertexSet, V(C.1) = {x} := by
  by_cases hact : (V(C.1) ∩ H.activeVertexSet).Nonempty
  · left
    obtain ⟨u, huC, huAct⟩ := hact
    intro y hyC
    by_cases huy : u = y
    · exact huy ▸ huAct
    · rw [C.eq_connectedComponentOf huC] at hyC
      have hreach : H.Reachable u y :=
        (mem_vertexSet_connectedComponentOf_iff (C.property.le.vertexSet_mono huC)).mp hyC
      obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hreach.symm
      cases p with
      | nil => exact (huy rfl).elim
      | cons e he _ => exact mem_activeVertexSet_iff.mpr ⟨e, he.inc_left⟩
  · right
    obtain ⟨x, hxC⟩ := C.property.nonempty
    have hxV : x ∈ V(H) := C.property.le.vertexSet_mono hxC
    have hxAct : x ∉ H.activeVertexSet := fun h ↦ hact ⟨x, hxC, h⟩
    refine ⟨x, ⟨hxV, hxAct⟩, Set.ext fun y ↦ ⟨fun hyC ↦ ?_, fun hy ↦ hy ▸ hxC⟩⟩
    rw [mem_singleton_iff]
    by_contra hyx
    rw [C.eq_connectedComponentOf hxC] at hyC
    have hreach : H.Reachable x y := (mem_vertexSet_connectedComponentOf_iff hxV).mp hyC
    obtain ⟨_, ⟨p⟩⟩ := reachable_def.mp hreach
    cases p with
    | nil => exact hyx rfl
    | cons e he _ => exact hxAct (mem_activeVertexSet_iff.mpr ⟨e, he.inc_left⟩)

private lemma ncard_activeVertexSet_eq_sub_add_card {α β : Type*} (H : Graph α β) [Finite V(H)] :
    H.activeVertexSet.ncard =
      (V(H).ncard - H.componentCount) +
        Nat.card {C : H.ConnectedComponent // V(C.1) ⊆ H.activeVertexSet} ∧
      V(H).ncard - H.componentCount =
        ∑ᶠ C : {C : H.ConnectedComponent // V(C.1) ⊆ H.activeVertexSet},
          (V(C.1.1).ncard - 1) := by
  classical
  let Act := {C : H.ConnectedComponent // V(C.1) ⊆ H.activeVertexSet}
  let IsoC := {C : H.ConnectedComponent // ¬ V(C.1) ⊆ H.activeVertexSet}
  have _ : Finite H.ConnectedComponent := inferInstance
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype Act := Fintype.ofFinite _
  let _ : Fintype IsoC := Fintype.ofFinite _
  let _ : Fintype V(H) := Fintype.ofFinite _
  have hIso_equiv : (V(H) \ H.activeVertexSet : Set α) ≃ IsoC :=
    { toFun := fun x ↦ ⟨H.connectedComponentOf x.1 x.2.1, fun hsub ↦
        x.2.2 (hsub (mem_vertexSet_connectedComponentOf_self x.2.1))⟩
      invFun := fun C ↦
        let hex : ∃ x ∈ V(H) \ H.activeVertexSet, V(C.1.1) = {x} :=
          C.1.vertexSet_subset_activeVertexSet_or_eq_singleton.resolve_left C.2
        ⟨hex.choose, hex.choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        let C0 := H.connectedComponentOf x.1 x.2.1
        have hnot : ¬ V(C0.1) ⊆ H.activeVertexSet :=
          fun hsub ↦ x.2.2 (hsub (mem_vertexSet_connectedComponentOf_self x.2.1))
        let hex : ∃ y ∈ V(H) \ H.activeVertexSet, V(C0.1) = {y} :=
          C0.vertexSet_subset_activeVertexSet_or_eq_singleton.resolve_left hnot
        have hx_mem : x.1 ∈ V(C0.1) := mem_vertexSet_connectedComponentOf_self x.2.1
        rw [hex.choose_spec.2, mem_singleton_iff] at hx_mem
        exact hx_mem.symm
      right_inv := fun C ↦ by
        apply Subtype.ext
        let hex : ∃ x ∈ V(H) \ H.activeVertexSet, V(C.1.1) = {x} :=
          C.1.vertexSet_subset_activeVertexSet_or_eq_singleton.resolve_left C.2
        exact (C.1.eq_connectedComponentOf (hex.choose_spec.2 ▸ mem_singleton hex.choose)).symm }
  have hcomp_split : H.componentCount = Nat.card Act + (V(H) \ H.activeVertexSet).ncard := by
    rw [componentCount_def, Nat.card_congr (Equiv.sumCompl (fun C : H.ConnectedComponent ↦
        V(C.1) ⊆ H.activeVertexSet)).symm, Nat.card_sum, Nat.card_congr hIso_equiv.symm,
      Nat.card_coe_set_eq]
  have hV_split : V(H).ncard = H.activeVertexSet.ncard + (V(H) \ H.activeVertexSet).ncard := by
    rw [← ncard_inter_add_ncard_sdiff_eq_ncard V(H) H.activeVertexSet (Set.toFinite V(H)),
      inter_eq_right.mpr H.activeVertexSet_subset_vertexSet]
  have hAct_union : (⋃ C : Act, V(C.1.1)) = H.activeVertexSet := by
    ext x
    rw [mem_iUnion]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨⟨C, hC⟩, hx⟩; exact hC hx
    · have hxV := H.activeVertexSet_subset_vertexSet hx
      let C := H.connectedComponentOf x hxV
      have hCsub : V(C.1) ⊆ H.activeVertexSet := by
        rcases C.vertexSet_subset_activeVertexSet_or_eq_singleton with hsub | ⟨y, hy, hCeq⟩
        · exact hsub
        · have hxy : x = y :=
            mem_singleton_iff.mp (hCeq ▸ mem_vertexSet_connectedComponentOf_self hxV)
          exact False.elim (hy.2 (hxy ▸ hx))
      exact ⟨⟨C, hCsub⟩, mem_vertexSet_connectedComponentOf_self hxV⟩
  have hAct_disj : Pairwise (Disjoint on fun C : Act ↦ V(C.1.1)) := fun C₁ C₂ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne (Subtype.ext (ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂))
  have hAct_fin : ∀ C : Act, V(C.1.1).Finite := fun C ↦
    (Set.toFinite V(H)).subset C.1.property.le.vertexSet_mono
  have hAct_sum : H.activeVertexSet.ncard = ∑ C : Act, V(C.1.1).ncard := by
    have hnc : H.activeVertexSet.ncard = (⋃ C : Act, V(C.1.1)).ncard :=
      congrArg Set.ncard hAct_union.symm
    rw [hnc, ncard_iUnion_fintype_eq_sum _ hAct_fin hAct_disj]
  have hAct_pos : ∀ C : Act, 1 ≤ V(C.1.1).ncard := fun C ↦
    (ncard_pos (hAct_fin C)).mpr C.1.property.nonempty
  have hcard_one : Fintype.card Act = ∑ _ : Act, 1 := by simp
  have hsum_add : (∑ C : Act, (V(C.1.1).ncard - 1)) + Nat.card Act =
      ∑ C : Act, V(C.1.1).ncard := by
    rw [Nat.card_eq_fintype_card, hcard_one, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have := hAct_pos C; omega
  have hle_comp : H.componentCount ≤ V(H).ncard := H.componentCount_le_ncard_vertexSet
  have hfin_eq : ∑ᶠ C : Act, (V(C.1.1).ncard - 1) = ∑ C : Act, (V(C.1.1).ncard - 1) :=
    finsum_eq_sum_of_fintype _
  refine ⟨?_, ?_⟩
  · change H.activeVertexSet.ncard = (V(H).ncard - H.componentCount) + Nat.card Act
    omega
  · change V(H).ncard - H.componentCount = ∑ᶠ C : Act, (V(C.1.1).ncard - 1)
    rw [hfin_eq]
    have hsub1 : H.activeVertexSet.ncard = V(H).ncard - (V(H) \ H.activeVertexSet).ncard := by
      omega
    have hsub2 : Nat.card Act = H.componentCount - (V(H) \ H.activeVertexSet).ncard := by
      omega
    change H.activeVertexSet.ncard = _ at hAct_sum
    omega

/-- Active-component rank formula for `G.cycleMatroid` on a finite-vertex multigraph `G`:
`G.cycleMatroid.rk F` equals the sum of `V(C.1).ncard - 1` over all active connected components
`C` of `G.restrict F`. -/
theorem cycleMatroid_rk_eq_finsum_activeComponent {α β : Type*} {G : Graph α β} [Finite V(G)]
    (F : Set β) :
    G.cycleMatroid.rk F =
      ∑ᶠ C : {C : (G.restrict F).ConnectedComponent //
          V(C.1) ⊆ (G.restrict F).activeVertexSet},
        (V(C.1.1).ncard - 1) := by
  have _ : Finite V(G.restrict F) := by rw [vertexSet_restrict]; infer_instance
  rw [G.cycleMatroid_rk_eq F, ← vertexSet_restrict G F]
  exact (ncard_activeVertexSet_eq_sub_add_card (G.restrict F)).2

/-- When `G.restrict F` has at least one active vertex and `V(G)` is finite,
`G.cycleMatroid.rk F + 1 ≤ (G.restrict F).activeVertexSet.ncard`. -/
theorem cycleMatroid_rk_add_one_le_ncard_activeVertexSet {α β : Type*} {G : Graph α β}
    [Finite V(G)] {F : Set β} (hne : (G.restrict F).activeVertexSet.Nonempty) :
    G.cycleMatroid.rk F + 1 ≤ (G.restrict F).activeVertexSet.ncard := by
  have _ : Finite V(G.restrict F) := by rw [vertexSet_restrict]; infer_instance
  obtain ⟨x, hx⟩ := hne
  have hxV : x ∈ V(G.restrict F) := (G.restrict F).activeVertexSet_subset_vertexSet hx
  let C := (G.restrict F).connectedComponentOf x hxV
  have hCsub : V(C.1) ⊆ (G.restrict F).activeVertexSet := by
    rcases C.vertexSet_subset_activeVertexSet_or_eq_singleton with hsub | ⟨y, hy, hCeq⟩
    · exact hsub
    · have hxy : x = y :=
        mem_singleton_iff.mp (hCeq ▸ mem_vertexSet_connectedComponentOf_self hxV)
      exact False.elim (hy.2 (hxy ▸ hx))
  have _ : Nonempty {C : (G.restrict F).ConnectedComponent //
      V(C.1) ⊆ (G.restrict F).activeVertexSet} := ⟨⟨C, hCsub⟩⟩
  have hpos : 1 ≤ Nat.card {C : (G.restrict F).ConnectedComponent //
      V(C.1) ⊆ (G.restrict F).activeVertexSet} := Nat.card_pos
  have heq := (ncard_activeVertexSet_eq_sub_add_card (G.restrict F)).1
  rw [G.cycleMatroid_rk_eq F, ← vertexSet_restrict G F]
  omega

end ActiveComponents

section GraphicRado

/-- **Graphic Rado / Rainbow Spanning Tree Theorem**: let `G` be a finite-vertex connected
multigraph, `S : Finset ι` with `S.card + 1 = V(G).ncard`, and `E : ι → Set β` a family of
nonempty active-connected edge subsets of `E(G)`. Then `G` has a rainbow spanning tree choosing one
edge `f i ∈ E i` for each `i ∈ S` if and only if every nonempty `I ⊆ S` spans at least `I.card + 1`
active vertices (`I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard`). -/
theorem exists_rainbow_isSpanningTree_iff {α β ι : Type*} {G : Graph α β} [Finite V(G)]
    (hG : G.Connected) {S : Finset ι} (hcard : S.card + 1 = V(G).ncard) (E : ι → Set β)
    (hE_sub : ∀ i ∈ S, E i ⊆ E(G)) (hE_ne : ∀ i ∈ S, (E i).Nonempty)
    (hE_conn : ∀ i ∈ S, (G.restrict (E i)).IsActiveConnected) :
    (∃ f : S → β, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
        (G.restrict (Set.range f)).IsSpanningTree G) ↔
      ∀ I ⊆ S, I.Nonempty →
        I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard := by
  classical
  have hrk_iff :
      (∃ f : S → β, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
        (G.restrict (Set.range f)).IsSpanningTree G) ↔
        ∀ I ⊆ S, I.card ≤ G.cycleMatroid.rk (⋃ i ∈ I, E i) := by
    rw [← Matroid.exists_inj_indep_iff_rk G.cycleMatroid S E]
    refine exists_congr fun f ↦ and_congr_right fun hf_inj ↦
      and_congr_right fun hf_mem ↦ ?_
    have hf_sub : Set.range f ⊆ E(G) := by
      rintro _ ⟨i, rfl⟩
      exact hE_sub i.1 i.2 (hf_mem i)
    constructor
    · intro hST
      exact (hG.cycleMatroid_isBase_iff.mpr ⟨hf_sub, hST⟩).indep
    · intro hInd
      have hRank : G.cycleMatroid.rank = S.card := by
        rw [G.cycleMatroid_rank_eq, componentCount_eq_one_iff.mpr hG]
        omega
      have hcard_rng : (Set.range f).ncard = S.card := by
        rw [ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
      have hBase : G.cycleMatroid.IsBase (Set.range f) := by
        refine hInd.isBase_of_eRk_ge hInd.finite ?_
        rw [hInd.eRk_eq_encard, ← G.cycleMatroid.cast_rank_eq, hRank, ← hcard_rng,
          hInd.finite.cast_ncard_eq]
      exact (hG.cycleMatroid_isBase_iff.mp hBase).2
  rw [hrk_iff]
  constructor
  · intro hRk I hIS hIne
    obtain ⟨i₀, hi₀⟩ := hIne
    have hFne : ((⋃ i ∈ I, E i) ∩ E(G)).Nonempty := by
      obtain ⟨e, he⟩ := hE_ne i₀ (hIS hi₀)
      exact ⟨e, mem_biUnion hi₀ he, hE_sub i₀ (hIS hi₀) he⟩
    have hAct_ne := G.nonempty_activeVertexSet_restrict_of_nonempty hFne
    exact (Nat.add_le_add_right (hRk I hIS) 1).trans
      (G.cycleMatroid_rk_add_one_le_ncard_activeVertexSet hAct_ne)
  · intro hAct I hIS
    rcases I.eq_empty_or_nonempty with rfl | hIne
    · simp
    · let F : Set β := ⋃ i ∈ I, E i
      let H := G.restrict F
      let Act := {C : H.ConnectedComponent // V(C.1) ⊆ H.activeVertexSet}
      have _ : Finite V(H) := by rw [vertexSet_restrict]; infer_instance
      have _ : Finite H.ConnectedComponent := inferInstance
      let _ : Fintype Act := Fintype.ofFinite _
      let cls : I → Act := fun i ↦
        let hEne : (E i.1 ∩ E(G)).Nonempty := by
          obtain ⟨e, he⟩ := hE_ne i.1 (hIS i.2)
          exact ⟨e, he, hE_sub i.1 (hIS i.2) he⟩
        let x := (G.nonempty_activeVertexSet_restrict_of_nonempty hEne).some
        have hxEi : x ∈ (G.restrict (E i.1)).activeVertexSet :=
          (G.nonempty_activeVertexSet_restrict_of_nonempty hEne).some_mem
        have hxF : x ∈ H.activeVertexSet := by
          have hle : G.restrict (E i.1) ≤ H :=
            G.restrict_mono_right (subset_biUnion_of_mem i.2)
          exact activeVertexSet_mono hle hxEi
        have hxV : x ∈ V(H) := H.activeVertexSet_subset_vertexSet hxF
        let C := H.connectedComponentOf x hxV
        have hCsub : V(C.1) ⊆ H.activeVertexSet := by
          rcases C.vertexSet_subset_activeVertexSet_or_eq_singleton with hsub | ⟨y, hy, hCeq⟩
          · exact hsub
          · have hxy : x = y :=
              mem_singleton_iff.mp (hCeq ▸ mem_vertexSet_connectedComponentOf_self hxV)
            exact False.elim (hy.2 (hxy ▸ hxF))
        ⟨C, hCsub⟩
      have hcls_mem : ∀ (i : I) (y : α),
          y ∈ (G.restrict (E i.1)).activeVertexSet → y ∈ V((cls i).1.1) := fun i y hy ↦ by
        let hEne : (E i.1 ∩ E(G)).Nonempty := by
          obtain ⟨e, he⟩ := hE_ne i.1 (hIS i.2)
          exact ⟨e, he, hE_sub i.1 (hIS i.2) he⟩
        let x := (G.nonempty_activeVertexSet_restrict_of_nonempty hEne).some
        have hxEi : x ∈ (G.restrict (E i.1)).activeVertexSet :=
          (G.nonempty_activeVertexSet_restrict_of_nonempty hEne).some_mem
        have hreach_i : (G.restrict (E i.1)).Reachable x y :=
          (isActiveConnected_def _).mp (hE_conn i.1 (hIS i.2)) hxEi hy
        have hle : G.restrict (E i.1) ≤ H :=
          G.restrict_mono_right (subset_biUnion_of_mem i.2)
        exact (mem_vertexSet_connectedComponentOf_iff _).mpr (hreach_i.mono hle)
      let part : Act → Finset ι := fun C ↦ I.filter fun i ↦
        ∃ hi : i ∈ I, cls ⟨i, hi⟩ = C
      have hpart_sub : ∀ C : Act, part C ⊆ S := fun C i hi ↦
        hIS (Finset.mem_filter.mp hi).1
      have hI_card : I.card = ∑ C : Act, (part C).card := by
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Act) part := by
          intro C₁ _ C₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          obtain ⟨_, hi₁⟩ := Finset.mem_filter.mp hi₁
          obtain ⟨_, hi₂⟩ := Finset.mem_filter.mp hi₂
          obtain ⟨_, rfl⟩ := hi₁
          obtain ⟨_, hC⟩ := hi₂
          exact hne (by rw [← hC])
        rw [← Finset.card_biUnion hdisj]
        congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, part, Finset.mem_filter]
        exact ⟨fun hi ↦ ⟨cls ⟨i, hi⟩, hi, hi, rfl⟩, fun ⟨_, hi, _⟩ ↦ hi⟩
      have hpart_bound : ∀ C : Act, (part C).card ≤ V(C.1.1).ncard - 1 := by
        intro C
        by_cases hCne : (part C).Nonempty
        · have hsub_act : (G.restrict (⋃ i ∈ part C, E i)).activeVertexSet ⊆ V(C.1.1) := by
            intro y hy
            rw [show (⋃ i ∈ part C, E i) = ⋃ i ∈ (part C : Set ι), E i from rfl,
              G.activeVertexSet_restrict_biUnion] at hy
            simp only [mem_iUnion, exists_prop, Finset.mem_coe] at hy
            obtain ⟨i, hiC, hyi⟩ := hy
            obtain ⟨_, hiI, hcls_eq⟩ := Finset.mem_filter.mp hiC
            rw [← hcls_eq]
            exact hcls_mem ⟨i, hiI⟩ y hyi
          have hCfin : V(C.1.1).Finite := (Set.toFinite V(G)).subset
            (by rw [← vertexSet_restrict G F]; exact C.1.property.le.vertexSet_mono)
          have hle_ncard : (G.restrict (⋃ i ∈ part C, E i)).activeVertexSet.ncard ≤
              V(C.1.1).ncard := ncard_le_ncard hsub_act hCfin
          have hAct_C := hAct (part C) (hpart_sub C) hCne
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hCne, Finset.card_empty]
          exact Nat.zero_le _
      calc I.card = ∑ C : Act, (part C).card := hI_card
        _ ≤ ∑ C : Act, (V(C.1.1).ncard - 1) := Finset.sum_le_sum fun C _ ↦ hpart_bound C
        _ = ∑ᶠ C : Act, (V(C.1.1).ncard - 1) := (finsum_eq_sum_of_fintype _).symm
        _ = G.cycleMatroid.rk F := (G.cycleMatroid_rk_eq_finsum_activeComponent F).symm

/-- **Graphic Rado / Rainbow Spanning Tree Theorem (`[Fintype ι]` form)**: when
`Fintype.card ι + 1 = V(G).ncard`, `G` admits an injective rainbow spanning tree choosing one edge
`f i ∈ E i` for each `i : ι` iff every nonempty `I : Finset ι` satisfies
`I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard`. -/
theorem exists_rainbow_isSpanningTree_iff' {α β ι : Type*} [Fintype ι] {G : Graph α β}
    [Finite V(G)] (hG : G.Connected) (hcard : Fintype.card ι + 1 = V(G).ncard) (E : ι → Set β)
    (hE_sub : ∀ i, E i ⊆ E(G)) (hE_ne : ∀ i, (E i).Nonempty)
    (hE_conn : ∀ i, (G.restrict (E i)).IsActiveConnected) :
    (∃ f : ι → β, Function.Injective f ∧ (∀ i, f i ∈ E i) ∧
        (G.restrict (Set.range f)).IsSpanningTree G) ↔
      ∀ I : Finset ι, I.Nonempty →
        I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard := by
  have hiff := exists_rainbow_isSpanningTree_iff hG
    (by rw [Finset.card_univ]; exact hcard) E (fun i _ ↦ hE_sub i) (fun i _ ↦ hE_ne i)
    (fun i _ ↦ hE_conn i)
  have hrhs : (∀ I : Finset ι, I ⊆ (Finset.univ : Finset ι) → I.Nonempty →
        I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard) ↔
      ∀ I : Finset ι, I.Nonempty →
        I.card + 1 ≤ (G.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard :=
    ⟨fun h I ↦ h I (Finset.subset_univ I), fun h I _ ↦ h I⟩
  rw [← hrhs, ← hiff]
  constructor
  · rintro ⟨f, hf_inj, hf_mem, hf_st⟩
    let f' : ↥(Finset.univ : Finset ι) → β := fun i ↦ f i.1
    have hf'_rng : Set.range f' = Set.range f := by
      ext e; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩, fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ Subtype.ext (hf_inj h), fun i ↦ hf_mem i.1,
      by rwa [hf'_rng]⟩
  · rintro ⟨f, hf_inj, hf_mem, hf_st⟩
    let f' : ι → β := fun i ↦ f ⟨i, Finset.mem_univ i⟩
    have hf'_rng : Set.range f' = Set.range f := by
      ext e; exact ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i, Finset.mem_univ i⟩, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.1, hi⟩⟩
    exact ⟨f', fun _ _ h ↦ congrArg Subtype.val (hf_inj h),
      fun i ↦ hf_mem ⟨i, Finset.mem_univ i⟩, by rwa [hf'_rng]⟩

end GraphicRado

end Graph

/-! ### 3. Positive and Sharpness Witnesses -/

namespace Matroid

section Witnesses

/-- Positive and failed-Hall witnesses for Rado's theorem on `unif 2 3`: `![{0, 1}, {1, 2}]`
satisfies Rado's rank condition and admits a size-`2` rainbow independent set, whereas
`![{0}, {0}]` violates Rado's condition at `Finset.univ` (`2 > 1`) and admits no size-`2` rainbow
independent set. -/
theorem exists_rainbowIndep_unif_two_three_witness :
    let M := unif 2 3
    let E₁ : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]
    let E₂ : Fin 2 → Set (Fin 3) := ![{0}, {0}]
    (∃ T : Set (Fin 3 × Fin 2), M.IsRainbowIndep E₁ T ∧ T.ncard = 2) ∧
      (∀ I : Finset (Fin 2), I.card ≤ M.rk (⋃ i ∈ I, E₁ i)) ∧
      (¬ ∃ T : Set (Fin 3 × Fin 2), M.IsRainbowIndep E₂ T ∧ T.ncard = 2) ∧
      (¬ ∀ I : Finset (Fin 2), I.card ≤ M.rk (⋃ i ∈ I, E₂ i)) := by
  dsimp only
  let M := unif 2 3
  let E₁ : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]
  let E₂ : Fin 2 → Set (Fin 3) := ![{0}, {0}]
  let f₁ : Fin 2 → Fin 3 := ![0, 2]
  have hf₁_inj : Function.Injective f₁ := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [f₁]
  have hf₁_mem : ∀ i : Fin 2, f₁ i ∈ E₁ i := by
    intro i; fin_cases i <;> simp [f₁, E₁]
  have hf₁_ind : M.Indep (Set.range f₁) := by
    rw [unif_indep_iff]
    have hle : (Set.range f₁).encard ≤ (Set.univ : Set (Fin 2)).encard := by
      rw [← image_univ]; exact encard_image_le f₁ univ
    simpa [encard_univ] using hle
  have hpos : ∃ T : Set (Fin 3 × Fin 2), M.IsRainbowIndep E₁ T ∧ T.ncard = 2 := by
    simpa using (exists_rainbowIndep_ncard_eq_iff_rk' M E₁).mpr
      ((exists_inj_indep_iff_rk' M E₁).mp ⟨f₁, hf₁_inj, hf₁_mem, hf₁_ind⟩)
  have hpos_hall : ∀ I : Finset (Fin 2), I.card ≤ M.rk (⋃ i ∈ I, E₁ i) :=
    (exists_inj_indep_iff_rk' M E₁).mp ⟨f₁, hf₁_inj, hf₁_mem, hf₁_ind⟩
  have hfail_hall : ¬ ∀ I : Finset (Fin 2), I.card ≤ M.rk (⋃ i ∈ I, E₂ i) := by
    intro h
    have h2 := h Finset.univ
    have hU : (⋃ i ∈ (Finset.univ : Finset (Fin 2)), E₂ i) = {0} := by
      ext x; simp [E₂]
    rw [hU, unif_rk_eq, ncard_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hneg : ¬ ∃ T : Set (Fin 3 × Fin 2), M.IsRainbowIndep E₂ T ∧ T.ncard = 2 := by
    intro hT
    exact hfail_hall ((exists_rainbowIndep_ncard_eq_iff_rk' M E₂).mp (by simpa using hT))
  exact ⟨hpos, hpos_hall, hneg, hfail_hall⟩

/-- Infinite-rank counterexample showing `[M.RankFinite]` cannot be dropped from the `Matroid.rk`
form of Rado's theorem: for `M = freeOn Set.univ : Matroid ℕ`, an injective independent
transversal exists on `Fin 1`, yet `M.rk Set.univ = ⊤.toNat = 0 < 1`. -/
theorem exists_infinite_rank_rk_rado_failure :
    let M : Matroid ℕ := freeOn Set.univ
    let S : Finset (Fin 1) := Finset.univ
    let E : Fin 1 → Set ℕ := fun _ ↦ Set.univ
    (∃ f : S → ℕ, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧ M.Indep (Set.range f)) ∧
      M.rk (⋃ i ∈ S, E i) = 0 ∧
      ¬ ((∃ f : S → ℕ, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧ M.Indep (Set.range f)) ↔
        ∀ I ⊆ S, I.card ≤ M.rk (⋃ i ∈ I, E i)) := by
  dsimp only
  let M : Matroid ℕ := freeOn Set.univ
  let S : Finset (Fin 1) := Finset.univ
  let E : Fin 1 → Set ℕ := fun _ ↦ Set.univ
  have hex : ∃ f : S → ℕ, Function.Injective f ∧ (∀ i : S, f i ∈ E i) ∧
      M.Indep (Set.range f) :=
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ mem_univ _,
      freeOn_indep (subset_univ _)⟩
  have hU : (⋃ i ∈ S, E i) = Set.univ := by
    ext x; simp [S, E]
  have hrk : M.rk (⋃ i ∈ S, E i) = 0 := by
    rw [hU, rk_def, eRk_freeOn (subset_refl _), encard_univ, ENat.card_eq_top_of_infinite,
      ENat.toNat_top]
  refine ⟨hex, hrk, fun hiff ↦ ?_⟩
  have hle := hiff.mp hex S Subset.rfl
  rw [hrk, Finset.card_univ, Fintype.card_fin] at hle
  omega

end Witnesses

end Matroid

namespace Graph

section Witnesses

private lemma connected_ofSimpleGraph_top {V : Type*} [Nonempty V] :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph V)).Connected := by
  rw [connected_iff_forall_reachable]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨⟨v₀, by simp⟩, fun x y _ _ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact Reachable.refl (by simp)
  · exact IsLink.reachable (e := s(x, y)) (by simp [hxy])

/-- Positive and negative witnesses for `Graph.exists_rainbow_isSpanningTree_iff'` on `K₃`:
`E₁ = ![{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}]` admits the rainbow spanning tree
`![s(0, 1), s(1, 2)]`, whereas `E₂ = ![{s(0, 1)}, {s(0, 1)}]` fails the active-vertex condition at
`Finset.univ` (`3 > 2`) and admits no rainbow spanning tree. -/
theorem exists_rainbow_isSpanningTree_k3_witness :
    let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let E₁ : Fin 2 → Set (Sym2 (Fin 3)) := ![{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}]
    let E₂ : Fin 2 → Set (Sym2 (Fin 3)) := ![{s(0, 1)}, {s(0, 1)}]
    K3.Connected ∧ Fintype.card (Fin 2) + 1 = V(K3).ncard ∧
      (∀ i, E₁ i ⊆ E(K3)) ∧ (∀ i, (E₁ i).Nonempty) ∧
      (∀ i, (K3.restrict (E₁ i)).IsActiveConnected) ∧
      (∃ f : Fin 2 → Sym2 (Fin 3), Function.Injective f ∧ (∀ i, f i ∈ E₁ i) ∧
        (K3.restrict (Set.range f)).IsSpanningTree K3) ∧
      (∀ i, E₂ i ⊆ E(K3)) ∧ (∀ i, (E₂ i).Nonempty) ∧
      (∀ i, (K3.restrict (E₂ i)).IsActiveConnected) ∧
      (¬ ∃ f : Fin 2 → Sym2 (Fin 3), Function.Injective f ∧ (∀ i, f i ∈ E₂ i) ∧
        (K3.restrict (Set.range f)).IsSpanningTree K3) ∧
      (¬ ∀ I : Finset (Fin 2), I.Nonempty →
        I.card + 1 ≤ (K3.restrict (⋃ i ∈ I, E₂ i)).activeVertexSet.ncard) := by
  dsimp only
  let K3 : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
  let E₁ : Fin 2 → Set (Sym2 (Fin 3)) := ![{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}]
  let E₂ : Fin 2 → Set (Sym2 (Fin 3)) := ![{s(0, 1)}, {s(0, 1)}]
  have hK3_conn : K3.Connected := connected_ofSimpleGraph_top
  have hcard : Fintype.card (Fin 2) + 1 = V(K3).ncard := by
    simp [K3, ncard_univ, Nat.card_eq_fintype_card]
  have hE₁_sub : ∀ i, E₁ i ⊆ E(K3) := fun i e he ↦ by
    fin_cases i <;> rcases he with rfl | rfl <;> simp [K3]
  have hE₁_ne : ∀ i, (E₁ i).Nonempty := fun i ↦ by
    fin_cases i <;> exact ⟨_, mem_insert _ _⟩
  have hE₁_conn : ∀ i, (K3.restrict (E₁ i)).IsActiveConnected := fun i ↦ by
    rw [isActiveConnected_def]
    intro x hx y hy
    fin_cases i
    · have r0 : ∀ z : Fin 3, (K3.restrict (E₁ 0)).Reachable 0 z := fun z ↦ by
        fin_cases z
        · exact Reachable.refl (by simp [K3])
        · exact IsLink.reachable (e := s(0, 1)) (by simp [K3, E₁])
        · exact IsLink.reachable (e := s(0, 2)) (by simp [K3, E₁])
      exact (r0 x).symm.trans (r0 y)
    · have r1 : ∀ z : Fin 3, (K3.restrict (E₁ 1)).Reachable 1 z := fun z ↦ by
        fin_cases z
        · exact IsLink.reachable (e := s(0, 1)) (by simp [K3, E₁, Sym2.eq_swap])
        · exact Reachable.refl (by simp [K3])
        · exact IsLink.reachable (e := s(1, 2)) (by simp [K3, E₁])
      exact (r1 x).symm.trans (r1 y)
  have hE₂_sub : ∀ i, E₂ i ⊆ E(K3) := fun i e he ↦ by
    have he' : e = s(0, 1) := by fin_cases i <;> exact mem_singleton_iff.mp he
    subst he'; simp [K3]
  have hE₂_ne : ∀ i, (E₂ i).Nonempty := fun i ↦ by
    fin_cases i <;> exact singleton_nonempty _
  have hE₂_conn : ∀ i, (K3.restrict (E₂ i)).IsActiveConnected := fun i ↦ by
    rw [isActiveConnected_def]
    intro x hx y hy
    have hsub : ∀ z ∈ (K3.restrict (E₂ i)).activeVertexSet, z = 0 ∨ z = 1 := fun z hz ↦ by
      rw [K3.mem_activeVertexSet_restrict_iff] at hz
      obtain ⟨e, he, _, hlink⟩ := hz
      have he' : e = s(0, 1) := by fin_cases i <;> exact mem_singleton_iff.mp he
      subst he'
      simp only [K3, ofSimpleGraph_isLink, Sym2.eq_iff] at hlink
      rcases hlink.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have h01 : (K3.restrict (E₂ i)).Reachable 0 1 := by
      refine IsLink.reachable (e := s(0, 1)) ⟨?_, by simp [K3]⟩
      fin_cases i <;> simp [E₂]
    rcases hsub x hx with rfl | rfl <;> rcases hsub y hy with rfl | rfl
    · exact Reachable.refl (by simp [K3])
    · exact h01
    · exact h01.symm
    · exact Reachable.refl (by simp [K3])
  have hpos : ∃ f : Fin 2 → Sym2 (Fin 3), Function.Injective f ∧ (∀ i, f i ∈ E₁ i) ∧
      (K3.restrict (Set.range f)).IsSpanningTree K3 := by
    refine ⟨![s(0, 1), s(1, 2)], ?_, fun i ↦ by fin_cases i <;> simp [E₁], ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · rw [isSpanningTree_def]
      refine ⟨K3.restrict_isSpanningSubgraph _, ?_⟩
      let H := K3.restrict (Set.range (![s(0, 1), s(1, 2)] : Fin 2 → Sym2 (Fin 3)))
      have hH_conn : H.Connected := by
        rw [connected_iff_forall_reachable]
        refine ⟨⟨0, by simp [H, K3]⟩, fun x y _ _ ↦ ?_⟩
        have r1 : ∀ z : Fin 3, H.Reachable 1 z := fun z ↦ by
          fin_cases z
          · exact IsLink.reachable (e := s(0, 1))
              ⟨⟨0, rfl⟩, by simp [K3, Sym2.eq_swap]⟩
          · exact Reachable.refl (by simp [H, K3])
          · exact IsLink.reachable (e := s(1, 2)) ⟨⟨1, rfl⟩, by simp [K3]⟩
        exact (r1 x).symm.trans (r1 y)
      have _ : Finite V(H) := by
        rw [vertexSet_restrict]
        exact Set.finite_univ.to_subtype
      have _ : Finite E(H) := Set.toFinite _
      refine (isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hH_conn, ?_⟩
      have hEH : E(H) = {s(0, 1), s(1, 2)} := by
        ext e
        simp only [H, edgeSet_restrict, K3, edgeSet_ofSimpleGraph, mem_inter_iff, mem_range,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm),
          fun h ↦ ⟨?_, h.elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)⟩⟩
        rcases h with rfl | rfl <;> simp
      rw [hEH, vertexSet_restrict, show V(K3) = Set.univ from rfl, ncard_univ,
        Nat.card_eq_fintype_card, Fintype.card_fin, ncard_pair (by decide)]
  have hneg : ¬ ∃ f : Fin 2 → Sym2 (Fin 3), Function.Injective f ∧ (∀ i, f i ∈ E₂ i) ∧
      (K3.restrict (Set.range f)).IsSpanningTree K3 := by
    rintro ⟨f, hf_inj, hf_mem, -⟩
    have h0 : f 0 = s(0, 1) := mem_singleton_iff.mp (hf_mem 0)
    have h1 : f 1 = s(0, 1) := mem_singleton_iff.mp (hf_mem 1)
    exact absurd (hf_inj (h0.trans h1.symm)) (by decide)
  have hneg_hall : ¬ ∀ I : Finset (Fin 2), I.Nonempty →
      I.card + 1 ≤ (K3.restrict (⋃ i ∈ I, E₂ i)).activeVertexSet.ncard := by
    intro h
    have h2 := h Finset.univ Finset.univ_nonempty
    have hsub : (K3.restrict (⋃ i ∈ (Finset.univ : Finset (Fin 2)), E₂ i)).activeVertexSet ⊆
        ({0, 1} : Set (Fin 3)) := by
      intro z hz
      rw [K3.mem_activeVertexSet_restrict_iff] at hz
      obtain ⟨e, heF, _, hlink⟩ := hz
      simp only [mem_iUnion, exists_prop] at heF
      obtain ⟨i, -, he⟩ := heF
      have he' : e = s(0, 1) := by fin_cases i <;> exact mem_singleton_iff.mp he
      subst he'
      simp only [K3, ofSimpleGraph_isLink, Sym2.eq_iff] at hlink
      rcases hlink.1 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1 ▸ mem_insert 0 {1}
      · exact h2 ▸ mem_insert_of_mem 0 (mem_singleton 1)
    have hle := ncard_le_ncard hsub (Set.toFinite _)
    rw [ncard_pair (by decide)] at hle
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega
  exact ⟨hK3_conn, hcard, hE₁_sub, hE₁_ne, hE₁_conn, hpos, hE₂_sub, hE₂_ne, hE₂_conn, hneg,
    hneg_hall⟩

/-- Counterexample on `K₂` (`m = 1`) showing `I.Nonempty` cannot be omitted in
`Graph.exists_rainbow_isSpanningTree_iff`: a rainbow spanning tree exists, yet at `I = ∅` the
active vertex set is empty so `I.card + 1 = 1 > 0`. -/
theorem exists_rainbow_isSpanningTree_empty_subset_counterexample :
    let K2 : Graph (Fin 2) (Sym2 (Fin 2)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let E : Fin 1 → Set (Sym2 (Fin 2)) := fun _ ↦ {s(0, 1)}
    K2.Connected ∧ Fintype.card (Fin 1) + 1 = V(K2).ncard ∧
      (∀ i, E i ⊆ E(K2)) ∧ (∀ i, (E i).Nonempty) ∧
      (∀ i, (K2.restrict (E i)).IsActiveConnected) ∧
      (∃ f : Fin 1 → Sym2 (Fin 2), Function.Injective f ∧ (∀ i, f i ∈ E i) ∧
        (K2.restrict (Set.range f)).IsSpanningTree K2) ∧
      ¬ ∀ I : Finset (Fin 1),
        I.card + 1 ≤ (K2.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard := by
  dsimp only
  let K2 : Graph (Fin 2) (Sym2 (Fin 2)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  let E : Fin 1 → Set (Sym2 (Fin 2)) := fun _ ↦ {s(0, 1)}
  have hK2_conn : K2.Connected := connected_ofSimpleGraph_top
  have hcard : Fintype.card (Fin 1) + 1 = V(K2).ncard := by
    simp [K2, ncard_univ, Nat.card_eq_fintype_card]
  have hE_sub : ∀ i, E i ⊆ E(K2) := fun _ e he ↦ by
    rw [mem_singleton_iff.mp he]; simp [K2]
  have hE_ne : ∀ i, (E i).Nonempty := fun _ ↦ singleton_nonempty _
  have hE_conn : ∀ i, (K2.restrict (E i)).IsActiveConnected := fun i ↦ by
    rw [isActiveConnected_def]
    intro x _ y _
    have h01 : (K2.restrict (E i)).Reachable 0 1 :=
      IsLink.reachable (e := s(0, 1)) ⟨mem_singleton _, by simp [K2]⟩
    fin_cases x <;> fin_cases y
    · exact Reachable.refl (by simp [K2])
    · exact h01
    · exact h01.symm
    · exact Reachable.refl (by simp [K2])
  have hpos : ∃ f : Fin 1 → Sym2 (Fin 2), Function.Injective f ∧ (∀ i, f i ∈ E i) ∧
      (K2.restrict (Set.range f)).IsSpanningTree K2 := by
    refine ⟨fun _ ↦ s(0, 1), fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ mem_singleton _, ?_⟩
    rw [isSpanningTree_def]
    refine ⟨K2.restrict_isSpanningSubgraph _, ?_⟩
    let H := K2.restrict (Set.range (fun _ : Fin 1 ↦ s(0, 1)))
    have hH_conn : H.Connected := by
      rw [connected_iff_forall_reachable]
      refine ⟨⟨0, by simp [H, K2]⟩, fun x y _ _ ↦ ?_⟩
      have h01 : H.Reachable 0 1 :=
        IsLink.reachable (e := s(0, 1)) ⟨⟨0, rfl⟩, by simp [K2]⟩
      fin_cases x <;> fin_cases y
      · exact Reachable.refl (by simp [H, K2])
      · exact h01
      · exact h01.symm
      · exact Reachable.refl (by simp [H, K2])
    have _ : Finite V(H) := by
      rw [vertexSet_restrict]
      exact Set.finite_univ.to_subtype
    have _ : Finite E(H) := Set.toFinite _
    refine (isTree_iff_connected_and_ncard_vertexSet_eq).mpr ⟨hH_conn, ?_⟩
    have hEH : E(H) = {s(0, 1)} := by
      ext e
      simp only [H, edgeSet_restrict, K2, edgeSet_ofSimpleGraph, mem_inter_iff, mem_range,
        exists_const, mem_singleton_iff]
      refine ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨?_, h.symm⟩⟩
      rw [h]; simp
    rw [hEH, vertexSet_restrict, show V(K2) = Set.univ from rfl, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin, ncard_singleton]
  have hfail : ¬ ∀ I : Finset (Fin 1),
      I.card + 1 ≤ (K2.restrict (⋃ i ∈ I, E i)).activeVertexSet.ncard := by
    intro h
    have h0 := h ∅
    have hemp : (K2.restrict (⋃ i ∈ (∅ : Finset (Fin 1)), E i)).activeVertexSet = ∅ := by
      ext x
      simp [K2.mem_activeVertexSet_restrict_iff]
    rw [hemp, ncard_empty, Finset.card_empty] at h0
    omega
  exact ⟨hK2_conn, hcard, hE_sub, hE_ne, hE_conn, hpos, hfail⟩

end Witnesses

end Graph

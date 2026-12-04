module

public import PaperLib.Combinatorics.SimpleGraph.WellCovered

import PaperLib.RingTheory.StanleyReisner.EdgeRingDepth

/-!
# Favaron's Perfect-Matching Theorem for Very Well-Covered Graphs

This module proves Favaron's perfect-matching theorem for finite very well-covered graphs: every
finite graph `G : SimpleGraph V` that is well-covered, has no isolated vertices, and satisfies
`2 * G.indepNum = Fintype.card V` admits a perfect matching (`Subgraph.IsPerfectMatching`).

The proof proceeds by strong induction on `Nat.card V`, deleting a minimum-degree vertex `u`
together with its neighbors and any newly created isolated vertices `W₀`, verifying that the
remaining induced subgraph inherits very well-coveredness and comparing degrees with a maximal
independent set inside `G.neighborSet u` to establish `|N(u)| = |W₀| + 1`.

## Main declarations

- `SimpleGraph.exists_perfectMatching_of_isVeryWellCovered`: every finite very well-covered graph
  admits a perfect matching.
- `SimpleGraph.exists_perfectMatching_pathGraph_four`: positive witness on `pathGraph 4`.
- `SimpleGraph.not_exists_perfectMatching_bot_fin_two`: sharpness witness on
  `⊥ : SimpleGraph (Fin 2)` (well-covered with `2 * indepNum = card`, but isolated vertices
  prevent any perfect matching).
-/

public section

namespace SimpleGraph

section FavaronMatching

universe u
variable {V : Type u}

private lemma exists_subset_maximal_isIndepSet {W : Type*} [Finite W] {G : SimpleGraph W}
    {S : Set W} (hS : G.IsIndepSet S) :
    ∃ I : Set W, S ⊆ I ∧ Maximal G.IsIndepSet I := by
  obtain ⟨I, hSI, hIfacet⟩ := LowerSet.exists_subset_isFacet (mem_indepLowerSet_iff.mpr hS)
  obtain ⟨h1, h2⟩ := LowerSet.isFacet_iff.mp hIfacet
  exact ⟨I, hSI, ⟨mem_indepLowerSet_iff.mp h1, fun T hT ↦ h2 (mem_indepLowerSet_iff.mpr hT)⟩⟩

private lemma indepNum_eq_of_forall_maximal_ncard_eq {W : Type u} [Finite W] {H : SimpleGraph W}
    {m : ℕ} (h : ∀ ⦃J : Set W⦄, Maximal H.IsIndepSet J → J.ncard = m) :
    H.indepNum = m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := H.exists_isNIndepSet_indepNum
    obtain ⟨J, hsJ, hJ⟩ := exists_subset_maximal_isIndepSet hs.isIndepSet
    rw [← hs.card_eq, ← Set.ncard_coe_finset, ← h hJ]
    exact Set.ncard_le_ncard hsJ (Set.toFinite J)
  · obtain ⟨J, -, hJ⟩ := exists_subset_maximal_isIndepSet
      (mem_indepLowerSet_iff.mp H.empty_mem_indepLowerSet)
    rw [← h hJ]
    let t : Finset W := J.toFinite.toFinset
    have ht : (t : Set W) = J := Set.Finite.coe_toFinset _
    rw [← ht, Set.ncard_coe_finset]
    exact (ht.symm ▸ hJ.1).card_le_indepNum

private lemma maximal_insert_closedNbhd_compl {W : Type u} (G : SimpleGraph W) (u : W)
    {J : Set ↥{x : W | x ≠ u ∧ ¬ G.Adj u x}}
    (hJ : Maximal (G.induce {x : W | x ≠ u ∧ ¬ G.Adj u x}).IsIndepSet J) :
    Maximal G.IsIndepSet (insert u (Subtype.val '' J)) := by
  let U : Set W := {x : W | x ≠ u ∧ ¬ G.Adj u x}
  have hJ'_ind : G.IsIndepSet (insert u (Subtype.val '' J)) := by
    intro x hx y hy hxy hadj
    rcases hx with rfl | ⟨a, ha, rfl⟩ <;> rcases hy with rfl | ⟨b, hb, rfl⟩
    · exact hxy rfl
    · exact b.2.2 hadj
    · exact a.2.2 hadj.symm
    · exact hJ.1 ha hb (fun h ↦ hxy (congrArg Subtype.val h)) hadj
  refine ⟨hJ'_ind, fun K hK hJK z hzK ↦ ?_⟩
  by_cases hzu : z = u
  · exact Or.inl hzu
  · have hzU : z ∈ U := ⟨hzu, fun hadj ↦ hK (hJK (Set.mem_insert u _)) hzK (Ne.symm hzu) hadj⟩
    let K_U : Set ↥U := {x : ↥U | x.1 ∈ K}
    have hKU_ind : (G.induce U).IsIndepSet K_U := fun a ha b hb hab hadj ↦
      hK ha hb (fun h ↦ hab (Subtype.ext h)) hadj
    exact Or.inr ⟨⟨z, hzU⟩, hJ.2 hKU_ind (fun a ha ↦ hJK (Or.inr ⟨a, ha, rfl⟩)) hzK, rfl⟩

private lemma maximal_union_isolated_induce {W : Type u} [Finite W] (G : SimpleGraph W)
    (U : Set W) :
    let W₀ : Set W := {z : W | z ∈ U ∧ ∀ y ∈ U, ¬ G.Adj z y}
    let U₁ : Set W := U \ W₀
    ∀ ⦃K : Set ↥U₁⦄, Maximal (G.induce U₁).IsIndepSet K →
      ∃ J : Set ↥U, Maximal (G.induce U).IsIndepSet J ∧ J.ncard = W₀.ncard + K.ncard := by
  intro W₀ U₁ K hK
  let J : Set ↥U := {x : ↥U | x.1 ∈ W₀ ∨ ∃ a ∈ K, a.1 = x.1}
  have hJ_ind : (G.induce U).IsIndepSet J := by
    intro x hx y hy hxy hadj
    rcases hx with hx0 | ⟨a, ha, hax⟩
    · exact hx0.2 y.1 y.2 hadj
    · rcases hy with hy0 | ⟨b, hb, hby⟩
      · exact hy0.2 x.1 x.2 hadj.symm
      · have hab : a ≠ b := fun h ↦ hxy (Subtype.ext (hax.symm.trans (h ▸ hby)))
        exact hK.1 ha hb hab (by change G.Adj a.1 b.1; rwa [hax, hby])
  have hJ_max : Maximal (G.induce U).IsIndepSet J := by
    refine ⟨hJ_ind, fun L hL hJL x hxL ↦ ?_⟩
    by_cases hx0 : x.1 ∈ W₀
    · exact Or.inl hx0
    · have hx1 : x.1 ∈ U₁ := ⟨x.2, hx0⟩
      let L₁ : Set ↥U₁ := {b : ↥U₁ | (⟨b.1, b.2.1⟩ : ↥U) ∈ L}
      have hL₁_ind : (G.induce U₁).IsIndepSet L₁ := fun a ha b hb hab hadj ↦
        hL ha hb (fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : ↥U → W) h))) hadj
      exact Or.inr ⟨⟨x.1, hx1⟩, hK.2 hL₁_ind (fun b hb ↦ hJL (Or.inr ⟨b, hb, rfl⟩)) hxL, rfl⟩
  have himg : Subtype.val '' J = W₀ ∪ Subtype.val '' K := by
    ext z; constructor
    · rintro ⟨x, hx0 | ⟨a, ha, hax⟩, rfl⟩
      · exact Or.inl hx0
      · exact Or.inr ⟨a, ha, hax⟩
    · rintro (hz0 | ⟨a, ha, rfl⟩)
      · exact ⟨⟨z, hz0.1⟩, Or.inl hz0, rfl⟩
      · exact ⟨⟨a.1, a.2.1⟩, Or.inr ⟨a, ha, rfl⟩, rfl⟩
  have hdisj : Disjoint W₀ (Subtype.val '' K) :=
    Set.disjoint_left.mpr fun z hz0 ⟨a, _, haz⟩ ↦ a.2.2 (haz ▸ hz0)
  refine ⟨J, hJ_max, ?_⟩
  rw [← Set.ncard_image_of_injective J Subtype.val_injective, himg,
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective K Subtype.val_injective]

private lemma exists_involution_adj_of_wellCovered_eq (n : ℕ) :
    ∀ {W : Type u} [Finite W] (G : SimpleGraph W),
      Nat.card W = n →
      (∀ ⦃I : Set W⦄, Maximal G.IsIndepSet I → I.ncard = G.indepNum) →
      (∀ v : W, ∃ w : W, G.Adj v w) →
      2 * G.indepNum = Nat.card W →
      ∃ f : W → W, (∀ v : W, G.Adj v (f v)) ∧ (∀ v : W, f (f v) = v) := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hcard hwell hiso heq
    rcases isEmpty_or_nonempty W with hW | hneW
    · exact ⟨isEmptyElim, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩
    · have hset_ne : ((fun v : W ↦ (G.neighborSet v).ncard) '' Set.univ).Nonempty :=
        Set.image_nonempty.mpr Set.univ_nonempty
      obtain ⟨u, -, hu_eq⟩ := Nat.sInf_mem hset_ne
      have hu_min : ∀ v : W, (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard := fun v ↦ by
        rw [show (G.neighborSet u).ncard = sInf _ from hu_eq]
        exact Nat.sInf_le ⟨v, Set.mem_univ v, rfl⟩
      let δ := (G.neighborSet u).ncard
      have hδ_pos : 1 ≤ δ := by
        obtain ⟨w, hwu⟩ := hiso u
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨w, hwu⟩
      let U : Set W := {x : W | x ≠ u ∧ ¬ G.Adj u x}
      let H : SimpleGraph ↥U := G.induce U
      have hH_max : ∀ ⦃J : Set ↥U⦄, Maximal H.IsIndepSet J → J.ncard + 1 = G.indepNum := by
        intro J hJ
        have hu_notMem : u ∉ Subtype.val '' J := by rintro ⟨a, -, hau⟩; exact a.2.1 hau
        have hncard : (insert u (Subtype.val '' J)).ncard = J.ncard + 1 := by
          rw [Set.ncard_insert_of_notMem hu_notMem (Set.toFinite _),
            Set.ncard_image_of_injective J Subtype.val_injective]
        rw [← hncard, hwell (maximal_insert_closedNbhd_compl G u hJ)]
      let W₀ : Set W := {z : W | z ∈ U ∧ ∀ y ∈ U, ¬ G.Adj z y}
      let c := W₀.ncard
      let U₁ : Set W := U \ W₀
      let H' : SimpleGraph ↥U₁ := G.induce U₁
      have hH'_no_iso : ∀ x : ↥U₁, ∃ y : ↥U₁, H'.Adj x y := by
        rintro ⟨x, hxU, hxW₀⟩
        have hnot : ¬ ∀ y ∈ U, ¬ G.Adj x y := fun hall ↦ hxW₀ ⟨hxU, hall⟩
        push Not at hnot
        obtain ⟨y, hyU, hadj⟩ := hnot
        exact ⟨⟨y, hyU, fun ⟨_, hyall⟩ ↦ hyall x hxU hadj.symm⟩, hadj⟩
      have hH'_max : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K →
          c + 1 + K.ncard = G.indepNum := fun K hK ↦ by
        obtain ⟨J, hJ_max, hJcard⟩ := maximal_union_isolated_induce G U hK
        rw [← hH_max hJ_max, hJcard]
        change W₀.ncard + 1 + K.ncard = W₀.ncard + K.ncard + 1
        ring
      obtain ⟨K₀, -, hK₀⟩ := exists_subset_maximal_isIndepSet
        (mem_indepLowerSet_iff.mp H'.empty_mem_indepLowerSet)
      have hc1_le : c + 1 ≤ G.indepNum := by have := hH'_max hK₀; omega
      have hH'_well : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K → K.ncard = H'.indepNum := by
        have hm : ∀ ⦃K : Set ↥U₁⦄, Maximal H'.IsIndepSet K → K.ncard = G.indepNum - (c + 1) :=
          fun K hK ↦ by have := hH'_max hK; omega
        rw [indepNum_eq_of_forall_maximal_ncard_eq hm]
        exact hm
      have hH'_indep : c + 1 + H'.indepNum = G.indepNum := by
        rw [← hH'_well hK₀]
        exact hH'_max hK₀
      let A : Set W := {u} ∪ G.neighborSet u
      have huN : u ∉ G.neighborSet u := G.loopless.irrefl u
      have hA : A.ncard = 1 + δ := by
        change ({u} ∪ G.neighborSet u).ncard = 1 + δ
        rw [Set.singleton_union, Set.ncard_insert_of_notMem huN (Set.toFinite _), add_comm]
      have hAU : Disjoint A U :=
        Set.disjoint_left.mpr fun x hx hxU ↦ hx.elim
          (fun hxu ↦ hxU.1 (Set.mem_singleton_iff.mp hxu)) (fun hxn ↦ hxU.2 hxn)
      have hAW₀ : Disjoint A W₀ := hAU.mono_right fun _ hz ↦ hz.1
      have hAU₁ : Disjoint (A ∪ W₀) U₁ :=
        Set.disjoint_left.mpr fun x hx ⟨hxU, hxW₀⟩ ↦ hx.elim
          (fun hxA ↦ Set.disjoint_left.mp hAU hxA hxU) (fun h ↦ hxW₀ h)
      have huniv : (A ∪ W₀) ∪ U₁ = Set.univ := by
        ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
        by_cases hxu : x = u
        · exact Or.inl (Or.inl (Or.inl (Set.mem_singleton_iff.mpr hxu)))
        · by_cases hxn : G.Adj u x
          · exact Or.inl (Or.inl (Or.inr hxn))
          · by_cases hx0 : x ∈ W₀
            · exact Or.inl (Or.inr hx0)
            · exact Or.inr ⟨⟨hxu, hxn⟩, hx0⟩
      have hpart : 1 + δ + c + Nat.card ↥U₁ = Nat.card W := by
        have htot : ((A ∪ W₀) ∪ U₁).ncard = Nat.card W := by rw [huniv, Set.ncard_univ]
        rwa [Set.ncard_union_eq hAU₁ (Set.toFinite _) (Set.toFinite _),
          Set.ncard_union_eq hAW₀ (Set.toFinite _) (Set.toFinite _), hA,
          ← Nat.card_coe_set_eq U₁] at htot
      have hH'_le : 2 * H'.indepNum ≤ Nat.card ↥U₁ :=
        two_mul_indepNum_le_natCard_of_maximal_indepSet_ncard_eq hH'_well hH'_no_iso
      have hδ_le : δ ≤ c + 1 := by omega
      have hW₀_nbhd : ∀ z ∈ W₀, G.neighborSet z = G.neighborSet u := by
        intro z hz
        have hsub : G.neighborSet z ⊆ G.neighborSet u := by
          intro v hv
          by_cases hvu : v = u
          · subst hvu; exact (hz.1.2 hv.symm).elim
          · by_contra hnu; exact hz.2 v ⟨hvu, hnu⟩ hv
        exact Set.eq_of_subset_of_ncard_le hsub (hu_min z) (Set.toFinite _)
      have h_eqs : δ = c + 1 ∧ 2 * H'.indepNum = Nat.card ↥U₁ := by
        by_cases hc0 : c = 0
        · omega
        · let Nu := G.neighborSet u
          obtain ⟨J₀, -, hJ₀⟩ := exists_subset_maximal_isIndepSet
            (mem_indepLowerSet_iff.mp (G.induce Nu).empty_mem_indepLowerSet)
          let J : Set W := Subtype.val '' J₀
          have hJ_sub : J ⊆ Nu := by rintro _ ⟨a, -, rfl⟩; exact a.2
          have hJ_le_δ : J.ncard ≤ δ := Set.ncard_le_ncard hJ_sub (Set.toFinite _)
          have hJ_ind : G.IsIndepSet J := by
            rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne hadj
            exact hJ₀.1 ha hb (fun h ↦ hne (congrArg Subtype.val h)) hadj
          have hJ_ne : J.Nonempty := by
            obtain ⟨w, hw⟩ := hiso u
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have hwJ₀ : (⟨w, hw⟩ : ↥Nu) ∈ J₀ :=
              hJ₀.2
                (mem_indepLowerSet_iff.mp ((G.induce Nu).singleton_mem_indepLowerSet ⟨w, hw⟩))
                (fun a ha ↦ (Set.eq_empty_iff_forall_notMem.mp hempty a.1 ⟨a, ha, rfl⟩).elim)
                (Set.mem_singleton _)
            exact Set.eq_empty_iff_forall_notMem.mp hempty w ⟨⟨w, hw⟩, hwJ₀, rfl⟩
          obtain ⟨Istar, hJI, hIstar⟩ := exists_subset_maximal_isIndepSet hJ_ind
          have hIstar_card : Istar.ncard = G.indepNum := hwell hIstar
          obtain ⟨w₀, hw₀J⟩ := hJ_ne
          have hw₀Nu : w₀ ∈ Nu := hJ_sub hw₀J
          have hw₀I : w₀ ∈ Istar := hJI hw₀J
          have hu_not_I : u ∉ Istar := fun huI ↦ hIstar.1 huI hw₀I hw₀Nu.ne hw₀Nu
          have hW₀_disj : Disjoint Istar W₀ := by
            refine Set.disjoint_left.mpr fun z hzI hz0 ↦ ?_
            have hzw₀ : G.Adj z w₀ := by change w₀ ∈ G.neighborSet z; rwa [hW₀_nbhd z hz0]
            exact hIstar.1 hzI hw₀I hzw₀.ne hzw₀
          have hINu_eq : Istar ∩ Nu = J := by
            refine Set.Subset.antisymm (fun x ⟨hxI, hxNu⟩ ↦ ?_) (Set.subset_inter hJI hJ_sub)
            let L : Set ↥Nu := {a : ↥Nu | a.1 ∈ Istar}
            have hL_ind : (G.induce Nu).IsIndepSet L := fun a ha b hb hab hadj ↦
              hIstar.1 ha hb (fun h ↦ hab (Subtype.ext h)) hadj
            exact ⟨⟨x, hxNu⟩, hJ₀.2 hL_ind (fun a ha ↦ hJI ⟨a, ha, rfl⟩) hxI, rfl⟩
          have hdiff_sub : Istar \ J ⊆ U₁ := by
            intro x ⟨hxI, hxJ⟩
            have hxNu : x ∉ Nu := fun h ↦ hxJ (hINu_eq ▸ ⟨hxI, h⟩)
            have hxu : x ≠ u := fun h ↦ hu_not_I (h ▸ hxI)
            exact ⟨⟨hxu, hxNu⟩, fun hx0 ↦ Set.disjoint_left.mp hW₀_disj hxI hx0⟩
          let Kstar : Set ↥U₁ := {a : ↥U₁ | a.1 ∈ Istar \ J}
          have hKstar_ind : H'.IsIndepSet Kstar := fun a ha b hb hab hadj ↦
            hIstar.1 ha.1 hb.1 (fun h ↦ hab (Subtype.ext h)) hadj
          have hKstar_img : Subtype.val '' Kstar = Istar \ J := by
            ext x; exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hdiff_sub hx⟩, hx, rfl⟩⟩
          have hdiff_le : (Istar \ J).ncard ≤ H'.indepNum := by
            rw [← hKstar_img, Set.ncard_image_of_injective Kstar Subtype.val_injective]
            let t : Finset ↥U₁ := Kstar.toFinite.toFinset
            have ht : (t : Set ↥U₁) = Kstar := Set.Finite.coe_toFinset _
            rw [← ht, Set.ncard_coe_finset]
            exact (ht.symm ▸ hKstar_ind).card_le_indepNum
          have hsplit : (Istar \ J).ncard + J.ncard = G.indepNum := by
            rw [← hIstar_card, ← Set.ncard_union_eq disjoint_sdiff_self_left
              (Set.toFinite _) (Set.toFinite _), Set.sdiff_union_of_subset hJI]
          omega
      have hlt : Nat.card ↥U₁ < n := by omega
      obtain ⟨f₁, hf₁_adj, hf₁_inv⟩ :=
        ih (Nat.card ↥U₁) hlt H' rfl hH'_well hH'_no_iso h_eqs.2
      let A₀ : Set W := insert u W₀
      let Nu : Set W := G.neighborSet u
      have hu_not_W₀ : u ∉ W₀ := fun h ↦ h.1.1 rfl
      have hcard_eq : Nat.card ↥A₀ = Nat.card ↥Nu := by
        rw [Nat.card_coe_set_eq A₀, Nat.card_coe_set_eq Nu]
        change (insert u W₀).ncard = δ
        rw [Set.ncard_insert_of_notMem hu_not_W₀ (Set.toFinite _), h_eqs.1]
      let _ : Fintype ↥A₀ := Fintype.ofFinite ↥A₀
      let _ : Fintype ↥Nu := Fintype.ofFinite ↥Nu
      have hcard_fin : Fintype.card ↥A₀ = Fintype.card ↥Nu := by
        simpa only [← Nat.card_eq_fintype_card] using hcard_eq
      let g : ↥A₀ ≃ ↥Nu := Fintype.equivOfCardEq hcard_fin
      have hA₀_nbhd : ∀ z ∈ A₀, G.neighborSet z = Nu := by
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hzW₀
        · rfl
        · exact hW₀_nbhd z hzW₀
      have hdisj_AN : Disjoint A₀ Nu := by
        refine Set.disjoint_left.mpr fun x hxA hxN ↦ ?_
        rcases Set.mem_insert_iff.mp hxA with rfl | hxW₀
        · exact huN hxN
        · exact hxW₀.1.2 hxN
      have hdisj_AU₁ : Disjoint A₀ U₁ := by
        refine Set.disjoint_left.mpr fun x hxA ⟨hxU, hxW₀⟩ ↦ ?_
        rcases Set.mem_insert_iff.mp hxA with rfl | hxW₀'
        · exact hxU.1 rfl
        · exact hxW₀ hxW₀'
      have hdisj_NU₁ : Disjoint Nu U₁ := by
        refine Set.disjoint_left.mpr fun x hxN ⟨hxU, _⟩ ↦ hxU.2 hxN
      let f : W → W := fun x ↦
        if hxA : x ∈ A₀ then (g ⟨x, hxA⟩).1
        else if hxN : x ∈ Nu then (g.symm ⟨x, hxN⟩).1
        else if hxU : x ∈ U₁ then (f₁ ⟨x, hxU⟩).1
        else x
      refine ⟨f, fun x ↦ ?_, fun x ↦ ?_⟩
      · by_cases hxA : x ∈ A₀
        · simp only [f, hxA, ↓reduceDIte]
          change (g ⟨x, hxA⟩).1 ∈ G.neighborSet x
          rw [hA₀_nbhd x hxA]
          exact (g ⟨x, hxA⟩).2
        · by_cases hxN : x ∈ Nu
          · simp only [f, hxA, ↓reduceDIte, hxN]
            have hfx_A : (g.symm ⟨x, hxN⟩).1 ∈ A₀ := (g.symm ⟨x, hxN⟩).2
            have hmem : x ∈ G.neighborSet (g.symm ⟨x, hxN⟩).1 := by
              rw [hA₀_nbhd _ hfx_A]
              exact hxN
            exact hmem.symm
          · have hxU : x ∈ U₁ := by
              have hxuniv : x ∈ (A ∪ W₀) ∪ U₁ := huniv ▸ Set.mem_univ x
              rcases hxuniv with ((hx_u | hx_n) | hx_w0) | hx_u1
              · exact (hxA (Or.inl (Set.mem_singleton_iff.mp hx_u))).elim
              · exact (hxN hx_n).elim
              · exact (hxA (Or.inr hx_w0)).elim
              · exact hx_u1
            simp only [f, hxA, ↓reduceDIte, hxN, hxU]
            exact hf₁_adj ⟨x, hxU⟩
      · by_cases hxA : x ∈ A₀
        · have hyN : (g ⟨x, hxA⟩).1 ∈ Nu := (g ⟨x, hxA⟩).2
          have hy_not_A : (g ⟨x, hxA⟩).1 ∉ A₀ :=
            Set.disjoint_right.mp hdisj_AN hyN
          simp only [f, hxA, ↓reduceDIte, hy_not_A, hyN]
          exact congrArg Subtype.val (g.symm_apply_apply ⟨x, hxA⟩)
        · by_cases hxN : x ∈ Nu
          · have hyA : (g.symm ⟨x, hxN⟩).1 ∈ A₀ := (g.symm ⟨x, hxN⟩).2
            simp only [f, hxA, ↓reduceDIte, hxN, hyA]
            exact congrArg Subtype.val (g.apply_symm_apply ⟨x, hxN⟩)
          · have hxU : x ∈ U₁ := by
              have hxuniv : x ∈ (A ∪ W₀) ∪ U₁ := huniv ▸ Set.mem_univ x
              rcases hxuniv with ((hx_u | hx_n) | hx_w0) | hx_u1
              · exact (hxA (Or.inl (Set.mem_singleton_iff.mp hx_u))).elim
              · exact (hxN hx_n).elim
              · exact (hxA (Or.inr hx_w0)).elim
              · exact hx_u1
            have hyU : (f₁ ⟨x, hxU⟩).1 ∈ U₁ := (f₁ ⟨x, hxU⟩).2
            have hy_not_A : (f₁ ⟨x, hxU⟩).1 ∉ A₀ :=
              Set.disjoint_right.mp hdisj_AU₁ hyU
            have hy_not_N : (f₁ ⟨x, hxU⟩).1 ∉ Nu :=
              Set.disjoint_right.mp hdisj_NU₁ hyU
            simp only [f, hxA, ↓reduceDIte, hxN, hxU, hy_not_A, hy_not_N, hyU]
            exact congrArg Subtype.val (hf₁_inv ⟨x, hxU⟩)

/-- **Favaron's perfect-matching theorem for very well-covered graphs**: every finite very
well-covered graph admits a perfect matching. -/
theorem exists_perfectMatching_of_isVeryWellCovered [Fintype V] {G : SimpleGraph V}
    (hG : G.IsVeryWellCovered) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  rw [isVeryWellCovered_iff] at hG
  obtain ⟨hwell_wc, hiso, hcard⟩ := hG
  have hwell : ∀ ⦃I : Set V⦄, Maximal G.IsIndepSet I → I.ncard = G.indepNum := by
    intro I hI
    let t : Finset V := I.toFinite.toFinset
    have ht : (t : Set V) = I := Set.Finite.coe_toFinset _
    have ht_mem : t ∈ G.maximalIndepFinsets := (G.mem_maximalIndepFinsets_iff t).mpr (ht ▸ hI)
    rw [← ht, Set.ncard_coe_finset]
    exact (isWellCovered_iff_forall_card_eq_indepNum.mp hwell_wc) t ht_mem
  have hcard' : 2 * G.indepNum = Nat.card V := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨f, hf_adj, hf_inv⟩ :=
    exists_involution_adj_of_wellCovered_eq (Nat.card V) G rfl hwell hiso hcard'
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := fun u v ↦ v = f u
      adj_sub := fun h ↦ h ▸ hf_adj _
      edge_vert := fun _ ↦ Set.mem_univ _
      symm := ⟨fun {u v} h ↦ by rw [h, hf_inv u]⟩ }
  refine ⟨M, Subgraph.isPerfectMatching_iff.mpr fun v ↦ ⟨f v, rfl, fun w hw ↦ hw⟩⟩

end FavaronMatching

section ConcreteWitnesses

/-- Positive witness: the `4`-vertex path `pathGraph 4` admits a perfect matching. -/
theorem exists_perfectMatching_pathGraph_four :
    ∃ M : (pathGraph 4).Subgraph, M.IsPerfectMatching :=
  exists_perfectMatching_of_isVeryWellCovered isVeryWellCovered_pathGraph_four

/-- Sharpness witness: `⊥ : SimpleGraph (Fin 2)` has `2 * indepNum = Fintype.card (Fin 2)` and is
well-covered, yet admits no perfect matching because it has isolated vertices. -/
theorem not_exists_perfectMatching_bot_fin_two :
    ¬ ∃ M : (⊥ : SimpleGraph (Fin 2)).Subgraph, M.IsPerfectMatching := by
  rintro ⟨M, hM⟩
  obtain ⟨w, hw, -⟩ := (Subgraph.isPerfectMatching_iff.mp hM) 0
  exact M.adj_sub hw

end ConcreteWitnesses

end SimpleGraph

end

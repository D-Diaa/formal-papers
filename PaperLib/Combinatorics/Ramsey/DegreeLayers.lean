module

public import PaperLib.Combinatorics.Ramsey.FriendshipGraph
public import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Degree Layers, Sub-Layer Cliques, and Independent Extensions for $F_\ell$-Free Graphs

General degree-layer decomposition and neighborhood-matching toolkit for finite $F_\ell$-free
simple graphs whose complements avoid $K_{m+1}$, parameterized by an arbitrary independent set $U$
of order $m$: degree/clique-number bounds, degree layers `SimpleGraph.degreeLayer` ($X_i$) and
sub-layers `SimpleGraph.degreeSublayer` ($X_{i, u}$), partition/double-counting identities,
first-layer cliques and antitone ordering, flower and remainder $t$-matching lemmas, sub-layer
independent extensions `SimpleGraph.IsSublayerIndepExt`, bridge obstructions, and a witness.

## Main declarations

- Degree & clique bounds: `SimpleGraph.two_mul_le_degree_of_not_friendshipGraph`,
  `SimpleGraph.two_mul_le_minDegree_of_not_friendshipGraph`,
  `SimpleGraph.degree_le_two_mul_add_sub_two_of_not_friendshipGraph`,
  `SimpleGraph.maxDegree_le_two_mul_add_sub_two_of_not_friendshipGraph`,
  `SimpleGraph.card_le_two_mul_sub_one_of_isClique`,
  `SimpleGraph.cliqueNum_le_two_mul_sub_one_of_not_friendshipGraph`,
  `SimpleGraph.card_le_two_mul_sub_two_of_isClique`,
  `SimpleGraph.cliqueNum_le_two_mul_sub_two_of_not_friendshipGraph`.
- Degree layers & sub-layers: `SimpleGraph.degreeLayer`, `SimpleGraph.degreeSublayer`,
  `SimpleGraph.exists_embedding_antitone_card_degreeSublayer_one`,
  `SimpleGraph.union_biUnion_Icc_degreeLayer`, `SimpleGraph.sum_Icc_card_degreeLayer`,
  `SimpleGraph.sum_Icc_mul_card_degreeLayer_eq_sum_degree`,
  `SimpleGraph.sum_card_degreeSublayer_one`, `SimpleGraph.isClique_degreeSublayer_one`,
  `SimpleGraph.card_degreeSublayer_one_le_cliqueNum_sub_one`.
- Flower & $t$-matching bounds: `SimpleGraph.card_neighborFinset_inter_union_degreeSublayer_one_le`,
  `SimpleGraph.card_neighborFinset_inter_degreeSublayer_one_le`,
  `SimpleGraph.card_neighborFinset_inter_degreeSublayer_one_le_sub_three`,
  `SimpleGraph.exists_mem_card_neighborFinset_inter_degreeSublayer_one_lt`.
- Extensions, bridges & witness: `SimpleGraph.IsSublayerIndepExt`,
  `SimpleGraph.exists_isSublayerIndepExt_of_degree_eq`, `SimpleGraph.not_isIndepSet_triple_bridge`,
  `SimpleGraph.not_isIndepSet_quadruple_bridge`,
  `SimpleGraph.inter_degreeLayer_two_eq_empty_of_isSublayerIndepExt`,
  `SimpleGraph.exists_nontrivial_degreeLayer_witness`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Private Auxiliary Helpers -/

section Helpers

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_isNIndepSet_subset_of_not_friendshipGraph {S : Finset V} {l m : ℕ}
    (hF : ¬ friendshipGraph l ⊑ G)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤ S.card) :
    ∃ U : Finset V, U ⊆ S ∧ G.IsNIndepSet m U := by
  rcases isContained_or_exists_isNIndepSet_of_edgeRamseyNumber₂_le (G := G.induce (S : Set V))
      (by simpa only [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hR) with hF' | ⟨I, hI⟩
  · exact absurd (hF'.trans (Copy.induce G (S : Set V)).isContained) hF
  · refine ⟨I.map ⟨Subtype.val, Subtype.val_injective⟩,
      fun _ hx ↦ by rcases mem_map.mp hx with ⟨y, -, rfl⟩; exact y.2,
      fun _ hx _ hy hne ↦ ?_, by rw [card_map, hI.card_eq]⟩
    rcases mem_map.mp hx with ⟨x', hx', rfl⟩; rcases mem_map.mp hy with ⟨y', hy', rfl⟩
    exact hI.isIndepSet hx' hy' fun h ↦ hne (congrArg Subtype.val h)

private lemma exists_adj_of_isNIndepSet_not_top_compl {U : Finset V} {w : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hw : w ∉ U) : ∃ u ∈ U, G.Adj w u := by
  classical
  by_contra! hno
  refine hK ((top_isContained_compl_iff_exists_isNIndepSet G _).mpr
    ⟨insert w U, fun x hx y hy hne hadj ↦ ?_, by rw [card_insert_of_notMem hw]⟩)
  rcases mem_insert.mp hx with rfl | hxU <;> rcases mem_insert.mp hy with rfl | hyU <;>
    first | exact hne rfl | exact hno y hyU hadj | exact hno x hxU hadj.symm
          | exact hU hxU hyU hne hadj

private lemma cliqueUnion_two_add_edge [DecidableEq V] {S : Finset V} {a b : V} {k : ℕ}
    (ha : a ∉ S) (hb : b ∉ S) (hab : G.Adj a b)
    (hM : cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (S : Set V)) :
    cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑
      G.induce ((insert a (insert b S) : Finset V) : Set V) := by
  rw [← show (S : Set V) ∪ (({a, b} : Finset V) : Set V) = (insert a (insert b S) : Finset V) from
    by ext x; simp]
  exact cliqueUnion_two_isContained_induce_union
    (disjoint_coe.mpr (disjoint_insert_right.mpr ⟨ha, disjoint_singleton_right.mpr hb⟩)) hM
    (cliqueUnion_two_isContained_one_iff.mpr ⟨⟨a, by simp⟩, ⟨b, by simp⟩, hab⟩)

private lemma two_mul_mul_sub_one_add {l m : ℕ} (hm : 1 ≤ m) :
    2 * l * (m - 1) + 2 * l = 2 * l * m := by
  cases m with | zero => omega | succ _ => simp [Nat.mul_add]

private lemma contradict_not_friendshipGraph_one [Fintype V] [DecidableRel G.Adj]
    {v : V} {A : Finset V} {k l : ℕ} (hF : ¬ friendshipGraph l ⊑ G) (hA : A ⊆ G.neighborFinset v)
    (hM : cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G.induce (A : Set V)) (hle : l ≤ k) : False :=
  hF <| friendshipGraph_isContained_iff_neighborFinset.mpr ⟨v,
    cliqueUnion_two_isContained_of_le hle
      (cliqueUnion_two_isContained_induce_mono (coe_subset.mpr hA) hM)⟩

private lemma contradict_not_friendshipGraph_two [Fintype V] [DecidableRel G.Adj]
    {v : V} {A B : Finset V} {k₁ k₂ l : ℕ} (hF : ¬ friendshipGraph l ⊑ G)
    (hA : A ⊆ G.neighborFinset v) (hB : B ⊆ G.neighborFinset v) (hdisj : Disjoint A B)
    (hM₁ : cliqueUnion (fun _ : Fin k₁ ↦ 2) ⊑ G.induce (A : Set V))
    (hM₂ : cliqueUnion (fun _ : Fin k₂ ↦ 2) ⊑ G.induce (B : Set V))
    (hle : l ≤ k₁ + k₂) : False := by
  classical
  exact contradict_not_friendshipGraph_one hF (union_subset hA hB) (by
    rw [coe_union]
    exact cliqueUnion_two_isContained_induce_union (disjoint_coe.mpr hdisj) hM₁ hM₂) hle

private lemma not_isIndepSet_of_disjoint_subset_card [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {U T S : Finset V} (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) (hSU : S ⊆ U) (hdisj : Disjoint T U)
    (hcard : T.card = S.card + 1) (hnb : ∀ x ∈ T, G.neighborFinset x ∩ U ⊆ S) :
    ¬ G.IsIndepSet (T : Set V) := fun hT ↦ by
  have := card_le_card hSU
  have hcross : ∀ x ∈ T, ∀ y ∈ U \ S, ¬ G.Adj x y := fun x hxT y hy hadj ↦ (mem_sdiff.mp hy).2 <|
    hnb x hxT (mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hadj, (mem_sdiff.mp hy).1⟩)
  refine hK ((top_isContained_compl_iff_exists_isNIndepSet G _).mpr ⟨T ∪ (U \ S), fun x hx y hy hne
    hadj ↦ ?_, by rw [card_union_of_disjoint (hdisj.mono_right sdiff_subset),
      card_sdiff_of_subset hSU]; omega⟩)
  rcases mem_union.mp hx with hxT | hxU <;> rcases mem_union.mp hy with hyT | hyU <;>
    first | exact hT hxT hyT hne hadj | exact hcross x hxT y hyU hadj
          | exact hcross y hyT x hxU hadj.symm
          | exact hU (mem_sdiff.mp hxU).1 (mem_sdiff.mp hyU).1 hne hadj

end Helpers

/-! ### 1. General Degree Bounds and Large-Clique Bounds for $F_\ell$-Free Graphs -/

section DegreeAndCliqueBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Minimum degree bound `2 * l ≤ G.degree v` under `R(F_l, K_m) ≤ 2 * l * (m - 1) + 1`. -/
theorem two_mul_le_degree_of_not_friendshipGraph [DecidableRel G.Adj] {l m : ℕ}
    (hm : 1 ≤ m) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) (v : V) : 2 * l ≤ G.degree v := by
  classical
  let S : Finset V := (univ.erase v) \ G.neighborFinset v
  have hsub : G.neighborFinset v ⊆ univ.erase v := fun x hx ↦
    mem_erase.mpr ⟨((mem_neighborFinset ..).mp hx).ne.symm, mem_univ x⟩
  have hScard : S.card + 1 + G.degree v = Fintype.card V := by
    have h1 := card_sdiff_of_subset hsub; have h3 := card_le_card hsub
    have h2 : (univ.erase v).card + 1 = Fintype.card V := by
      simpa using card_erase_add_one (mem_univ v)
    rw [card_neighborFinset_eq_degree] at h1 h3; change S.card = _ at h1; omega
  have hSlt : S.card < edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) := by
    by_contra! hge; obtain ⟨U, hUS, hU⟩ := exists_isNIndepSet_subset_of_not_friendshipGraph hF hge
    obtain ⟨u, huU, hvu⟩ := exists_adj_of_isNIndepSet_not_top_compl hU.isIndepSet
      (show ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ by rwa [hU.card_eq])
      (fun hv ↦ (mem_erase.mp (mem_sdiff.mp (hUS hv)).1).1 rfl)
    exact (mem_sdiff.mp (hUS huU)).2 ((mem_neighborFinset ..).mpr hvu)
  have := two_mul_mul_sub_one_add (l := l) hm; omega

/-- Minimum-degree form of `SimpleGraph.two_mul_le_degree_of_not_friendshipGraph`. -/
theorem two_mul_le_minDegree_of_not_friendshipGraph [Nonempty V] [DecidableRel G.Adj] {l m : ℕ}
    (hm : 1 ≤ m) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) : 2 * l ≤ G.minDegree :=
  le_minDegree_of_forall_le_degree G (2 * l)
    (two_mul_le_degree_of_not_friendshipGraph hm hcard hF hK hR)

/-- Maximum degree bound `G.degree v ≤ 2 * l + m - 2` (`1 ≤ l`, `1 ≤ m`). -/
theorem degree_le_two_mul_add_sub_two_of_not_friendshipGraph [DecidableRel G.Adj] {l m : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hF : ¬ friendshipGraph l ⊑ G)
    (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ) (v : V) : G.degree v ≤ 2 * l + m - 2 := by
  by_contra! hgt
  exact hF <| friendshipGraph_isContained_iff_neighborFinset.mpr ⟨v,
    cliqueUnion_two_isContained_induce_of_not_top_compl hl (by omega) hK
      (by rw [card_neighborFinset_eq_degree]; omega)⟩

/-- Maximum-degree form of `SimpleGraph.degree_le_two_mul_add_sub_two_of_not_friendshipGraph`. -/
theorem maxDegree_le_two_mul_add_sub_two_of_not_friendshipGraph [DecidableRel G.Adj] {l m : ℕ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hF : ¬ friendshipGraph l ⊑ G)
    (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ) : G.maxDegree ≤ 2 * l + m - 2 :=
  maxDegree_le_of_forall_degree_le G (2 * l + m - 2)
    (degree_le_two_mul_add_sub_two_of_not_friendshipGraph hl hm hF hK)

/-- First clique-size reduction: every clique `H` in `G` has `H.card ≤ 2 * l - 1`. -/
theorem card_le_two_mul_sub_one_of_isClique {l m : ℕ} {H : Finset V}
    (hm : 1 ≤ m) (hml : m < 2 * l) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) (hH : G.IsClique (H : Set V)) : H.card ≤ 2 * l - 1 := by
  classical
  by_contra! hgt
  have hH_le : H.card ≤ 2 * l :=
    by_contra fun h ↦ hF (friendshipGraph_isContained_of_isClique hH (by omega))
  have hnb_le : ∀ x ∉ H, (G.neighborFinset x ∩ H).card ≤ 1 := fun x hx ↦ by
    by_contra! h2; obtain ⟨w, hw, w', hw', hne⟩ := one_lt_card.mp h2
    rcases mem_inter.mp hw with ⟨hw_adj, hw_H⟩; rcases mem_inter.mp hw' with ⟨hw'_adj, hw'_H⟩
    exact contradict_not_friendshipGraph_one (v := w) hF
      (by simp only [insert_subset_iff, mem_neighborFinset]
          exact ⟨((mem_neighborFinset ..).mp hw_adj).symm, hH hw_H hw'_H hne, fun z hz ↦
            (mem_neighborFinset ..).mpr (hH hw_H (mem_sdiff.mp hz).1 fun h ↦
              (mem_sdiff.mp hz).2 (by simp [h]))⟩)
      (cliqueUnion_two_add_edge (S := H \ {w, w'}) (a := x) (b := w')
        (fun h ↦ hx (mem_sdiff.mp h).1) (fun h ↦ (mem_sdiff.mp h).2 (by simp))
        ((mem_neighborFinset ..).mp hw'_adj) (cliqueUnion_two_isContained_induce_of_isClique
          (hH.subset (coe_subset.mpr sdiff_subset))
          (by rw [card_sdiff_of_subset (by simp [insert_subset_iff, hw_H, hw'_H]), card_pair hne]
              omega : 2 * (l - 1) ≤ _))) (by omega)
  have := two_mul_mul_sub_one_add (l := l) hm
  obtain ⟨U, hUS, hU⟩ := exists_isNIndepSet_subset_of_not_friendshipGraph hF
    (show edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤ (univ \ H).card by
      rw [card_sdiff_of_subset (subset_univ H), card_univ]; omega)
  obtain ⟨h, hhH, hh_not⟩ := exists_mem_notMem_of_card_lt_card <| lt_of_le_of_lt
    (card_biUnion_le.trans <| sum_le_sum fun u hu ↦ hnb_le u (mem_sdiff.mp (hUS hu)).2)
    (by simp [hU.card_eq]; omega : (∑ _ ∈ U, 1) < H.card)
  obtain ⟨u, huU, hhu⟩ := exists_adj_of_isNIndepSet_not_top_compl hU.isIndepSet
    (show ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ by rwa [hU.card_eq])
    (fun hh ↦ (mem_sdiff.mp (hUS hh)).2 hhH)
  exact hh_not (mem_biUnion.mpr ⟨u, huU, mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hhu.symm, hhH⟩⟩)

/-- Clique-number form of `SimpleGraph.card_le_two_mul_sub_one_of_isClique`. -/
theorem cliqueNum_le_two_mul_sub_one_of_not_friendshipGraph {l m : ℕ}
    (hm : 1 ≤ m) (hml : m < 2 * l) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) : G.cliqueNum ≤ 2 * l - 1 := by
  obtain ⟨H, hH⟩ := G.exists_isNClique_cliqueNum
  exact hH.card_eq ▸ card_le_two_mul_sub_one_of_isClique hm hml hcard hF hK hR hH.isClique

private lemma neighborFinset_inter_clique_eq_singleton [DecidableEq V] [DecidableRel G.Adj]
    {H : Finset V} {v₀ v w : V} {l : ℕ} (hl : 2 ≤ l) (hF : ¬ friendshipGraph l ⊑ G)
    (hH : G.IsClique (H : Set V)) (hH_eq : H.card = 2 * l - 1) (hv₀H : v₀ ∉ H) (hvH : v ∉ H)
    (hvv₀ : v ≠ v₀) (ht3 : 3 ≤ (G.neighborFinset v₀ ∩ H).card)
    (hwS₁ : w ∈ G.neighborFinset v₀ ∩ H) (hvw : G.Adj v w) :
    G.neighborFinset v ∩ H = {w} := by
  have hwH := (mem_inter.mp hwS₁).2; have hv₀w := (mem_neighborFinset ..).mp (mem_inter.mp hwS₁).1
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hvw, hwH⟩,
    fun w' hw' ↦ by_contra fun hne ↦ ?_⟩
  rcases mem_inter.mp hw' with ⟨hvw'_mem, hw'H⟩
  obtain ⟨w'', hw''_mem⟩ : ((G.neighborFinset v₀ ∩ H) \ {w, w'}).Nonempty := card_pos.mp <| by
    have := le_card_sdiff ({w, w'} : Finset V) (G.neighborFinset v₀ ∩ H)
    have : ({w, w'} : Finset V).card ≤ 2 := card_le_two; omega
  rcases mem_sdiff.mp hw''_mem with ⟨hw''S₁, hw''_not⟩
  have hw''H := (mem_inter.mp hw''S₁).2
  have ⟨hw''_ne_w, hw''_ne_w'⟩ : w'' ≠ w ∧ w'' ≠ w' :=
    ⟨fun h ↦ hw''_not (by simp [h]), fun h ↦ hw''_not (by simp [h])⟩
  exact contradict_not_friendshipGraph_one (v := w) hF
    (by simp only [insert_subset_iff, mem_neighborFinset]
        exact ⟨hv₀w.symm, hH hwH hw''H hw''_ne_w.symm, hvw.symm, hH hwH hw'H (Ne.symm hne),
          fun x hx ↦ (mem_neighborFinset ..).mpr (hH hwH (mem_sdiff.mp hx).1
            fun h ↦ (mem_sdiff.mp hx).2 (by simp [h]))⟩)
    (cliqueUnion_two_add_edge (a := v₀) (b := w'')
      (by simp only [mem_insert, mem_sdiff, not_or]
          exact ⟨hvv₀.symm, fun h ↦ hv₀H (h ▸ hw'H), fun h ↦ hv₀H h.1⟩)
      (by simp only [mem_insert, mem_sdiff, not_or]
          exact ⟨fun h ↦ hvH (h ▸ hw''H), hw''_ne_w', fun h ↦ h.2.2.2 (mem_singleton_self _)⟩)
      ((mem_neighborFinset ..).mp (mem_inter.mp hw''S₁).1)
      (cliqueUnion_two_add_edge (S := H \ {w, w', w''}) (a := v) (b := w')
        (fun h ↦ hvH (mem_sdiff.mp h).1) (fun h ↦ (mem_sdiff.mp h).2 (by simp))
        ((mem_neighborFinset ..).mp hvw'_mem) (cliqueUnion_two_isContained_induce_of_isClique
          (hH.subset (coe_subset.mpr sdiff_subset))
          (by rw [card_sdiff_of_subset (by simp [insert_subset_iff, hwH, hw'H, hw''H]),
                card_insert_of_notMem (by simp [Ne.symm hne, hw''_ne_w.symm]),
                card_pair hw''_ne_w'.symm, hH_eq]; omega : 2 * (l - 2) ≤ _)))) (by omega)

/-- Second clique-size reduction: every clique `H` in `G` has `H.card ≤ 2 * l - 2`. -/
theorem card_le_two_mul_sub_two_of_isClique {l m : ℕ} {H : Finset V}
    (hm : 3 ≤ m) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) (h2m : 2 * m < 2 * l - 1)
    (ht_bound : ∀ t : ℕ, 3 ≤ t → t < m → t * (m - t + 1) < 2 * l - 1)
    (hH : G.IsClique (H : Set V)) : H.card ≤ 2 * l - 2 := by
  classical
  by_contra! hgt
  have hH_eq : H.card = 2 * l - 1 := by
    have := card_le_two_mul_sub_one_of_isClique (by omega) (by omega) hcard hF hK hR hH; omega
  have := two_mul_mul_sub_one_add (l := l) (show 1 ≤ m by omega)
  obtain ⟨v₀, hv₀R₀, hv₀_max⟩ := exists_max_image (univ \ H) (fun x ↦ (G.neighborFinset x ∩ H).card)
    (card_pos.mp <| by rw [card_sdiff_of_subset (subset_univ H), card_univ]; omega)
  have hv₀H := (mem_sdiff.mp hv₀R₀).2; set S₁ := G.neighborFinset v₀ ∩ H; set t := S₁.card
  obtain ⟨U, hUR, hU⟩ := exists_isNIndepSet_subset_of_not_friendshipGraph hF
    (show edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
        (univ \ insert v₀ H).card by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hv₀H]; omega)
  have hU_notH : ∀ u ∈ U, u ∉ H := fun _ hu h ↦ (mem_sdiff.mp (hUR hu)).2 (mem_insert_of_mem h)
  have hU_le_t : ∀ u ∈ U, (G.neighborFinset u ∩ H).card ≤ t := fun u hu ↦
    hv₀_max u (mem_sdiff.mpr ⟨mem_univ u, hU_notH u hu⟩)
  have hH_cov : ∀ w ∈ H, ∃ u ∈ U, G.Adj w u := fun w hw ↦
    exists_adj_of_isNIndepSet_not_top_compl hU.isIndepSet
      (show ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ by rwa [hU.card_eq]) (hU_notH w · hw)
  obtain ⟨u₀, hu₀U, hu₀_ge3⟩ : ∃ u₀ ∈ U, 3 ≤ (G.neighborFinset u₀ ∩ H).card := by
    by_contra! hle2
    have hle : H.card ≤ ∑ _ ∈ U, 2 := (card_le_card fun w hw ↦ by
      obtain ⟨u, huU, hwu⟩ := hH_cov w hw
      exact mem_biUnion.mpr ⟨u, huU,
        mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hwu.symm, hw⟩⟩).trans
      (card_biUnion_le.trans <| sum_le_sum fun u hu ↦ by have := hle2 u hu; omega)
    simp only [sum_const, smul_eq_mul, hU.card_eq] at hle; omega
  have ht_ge3 : 3 ≤ t := hu₀_ge3.trans (hU_le_t u₀ hu₀U)
  let f : V → V := fun w ↦ if h : w ∈ H then (hH_cov w h).choose else w
  have hf_mem : ∀ w ∈ S₁, f w ∈ U ∧ G.Adj w (f w) := fun w hw ↦ by
    have hwH := (mem_inter.mp hw).2; simpa [f, hwH] using (hH_cov w hwH).choose_spec
  have hf_nb : ∀ w ∈ S₁, G.neighborFinset (f w) ∩ H = {w} := fun w hw ↦
    neighborFinset_inter_clique_eq_singleton (by omega) hF hH hH_eq hv₀H
      (hU_notH _ (hf_mem w hw).1) (fun h ↦ (mem_sdiff.mp (hUR (hf_mem w hw).1)).2
        (h ▸ mem_insert_self v₀ H)) ht_ge3 hw (hf_mem w hw).2.symm
  let U₁ := S₁.image f
  have hU₁_sub : U₁ ⊆ U.erase u₀ := fun _ hu ↦ by
    rcases mem_image.mp hu with ⟨w, hwS₁, rfl⟩
    refine mem_erase.mpr ⟨fun hEq ↦ ?_, (hf_mem w hwS₁).1⟩
    have : (G.neighborFinset u₀ ∩ H).card = 1 := by rw [← hEq, hf_nb w hwS₁, card_singleton]
    omega
  have hU₁_card : U₁.card = t := card_image_of_injOn fun w₁ hw₁ w₂ hw₂ hEq ↦
    singleton_injective ((hf_nb w₁ hw₁).symm.trans (hEq ▸ hf_nb w₂ hw₂))
  have ht_lt_m : t < m := by
    have := card_le_card hU₁_sub; have := card_erase_add_one hu₀U; rw [hU.card_eq] at *; omega
  have hrem_le : (H \ S₁).card ≤ ∑ _ ∈ U \ U₁, t := (card_le_card fun w hw ↦ by
    rcases mem_sdiff.mp hw with ⟨hwH, hwS₁⟩; obtain ⟨u, huU, hwu⟩ := hH_cov w hwH
    refine mem_biUnion.mpr ⟨u, mem_sdiff.mpr ⟨huU, fun hu₁ ↦ ?_⟩,
      mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hwu.symm, hwH⟩⟩
    rcases mem_image.mp hu₁ with ⟨w₁, hw₁S₁, rfl⟩
    have hmem : w ∈ G.neighborFinset (f w₁) ∩ H :=
      mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hwu.symm, hwH⟩
    rw [hf_nb w₁ hw₁S₁, mem_singleton] at hmem; exact hwS₁ (hmem ▸ hw₁S₁)).trans
    (card_biUnion_le.trans <| sum_le_sum fun u hu ↦ hU_le_t u (mem_sdiff.mp hu).1)
  rw [card_sdiff_of_subset inter_subset_right, hH_eq, sum_const, smul_eq_mul,
    card_sdiff_of_subset (hU₁_sub.trans (erase_subset u₀ U)), hU.card_eq, hU₁_card] at hrem_le
  have : t * (m - t + 1) = (m - t) * t + t := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  have := ht_bound t ht_ge3 ht_lt_m; change 2 * l - 1 - t ≤ _ at hrem_le; omega

/-- Clique-number form of `SimpleGraph.card_le_two_mul_sub_two_of_isClique`. -/
theorem cliqueNum_le_two_mul_sub_two_of_not_friendshipGraph {l m : ℕ}
    (hm : 3 ≤ m) (hcard : 2 * l * m + 1 ≤ Fintype.card V)
    (hF : ¬ friendshipGraph l ⊑ G) (hK : ¬ (⊤ : SimpleGraph (Fin (m + 1))) ⊑ Gᶜ)
    (hR : edgeRamseyNumber₂ (friendshipGraph l) (⊤ : SimpleGraph (Fin m)) ≤
      2 * l * (m - 1) + 1) (h2m : 2 * m < 2 * l - 1)
    (ht_bound : ∀ t : ℕ, 3 ≤ t → t < m → t * (m - t + 1) < 2 * l - 1) :
    G.cliqueNum ≤ 2 * l - 2 := by
  obtain ⟨H, hH⟩ := G.exists_isNClique_cliqueNum
  exact hH.card_eq ▸ card_le_two_mul_sub_two_of_isClique hm hcard hF hK hR h2m ht_bound hH.isClique

end DegreeAndCliqueBounds

/-! ### 2. Degree Layers and Sub-Layers -/

section DegreeLayers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `i`-th degree layer $X_i(U)$ of `G`: vertices `v ∉ U` with `i` neighbors in `U`. -/
@[expose]
def degreeLayer (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) : Finset V :=
  (Finset.univ \ U).filter fun v ↦ (G.neighborFinset v ∩ U).card = i

/-- Definitional unfolding of `SimpleGraph.degreeLayer`. -/
theorem degreeLayer_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) :
    G.degreeLayer U i = (Finset.univ \ U).filter fun v ↦ (G.neighborFinset v ∩ U).card = i := rfl

/-- The `i`-th degree sub-layer $X_{i, u}(U)$: vertices in `G.degreeLayer U i` adjacent to `u`. -/
@[expose]
def degreeSublayer (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) (u : V) :
    Finset V := G.degreeLayer U i ∩ G.neighborFinset u

/-- Definitional unfolding of `SimpleGraph.degreeSublayer`. -/
theorem degreeSublayer_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (i : ℕ) (u : V) :
    G.degreeSublayer U i u = G.degreeLayer U i ∩ G.neighborFinset u := rfl

/-- Antitone enumeration of `U` by `i ↦ (G.degreeSublayer U 1 (u i)).card`. -/
theorem exists_embedding_antitone_card_degreeSublayer_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {m : ℕ} (hcard : U.card = m) :
    ∃ u : Fin m ↪ V, Finset.univ.map u = U ∧
      Antitone fun i ↦ (G.degreeSublayer U 1 (u i)).card := by
  let f : V → ℕ := fun a ↦ (G.degreeSublayer U 1 a).card
  let r : V → V → Bool := fun a b ↦ decide (f b ≤ f a)
  let L := U.toList.mergeSort r; have hperm := List.mergeSort_perm U.toList r
  have hlen : L.length = m := by rw [hperm.length_eq, length_toList, hcard]
  have hpair := List.pairwise_mergeSort (le := r)
    (fun _ _ _ hab hbc ↦ decide_eq_true_eq.mpr ((decide_eq_true_eq.mp hbc).trans
      (decide_eq_true_eq.mp hab)))
    (fun a b ↦ Bool.or_eq_true_iff.mpr <|
      (le_total (f b) (f a)).imp decide_eq_true_eq.mpr decide_eq_true_eq.mpr) U.toList
  refine ⟨⟨fun i ↦ L[i.val]'(hlen.symm ▸ i.isLt), fun _ _ hij ↦ Fin.ext
    ((List.Nodup.getElem_inj_iff (hperm.nodup_iff.mpr U.nodup_toList)).mp hij)⟩,
    Finset.ext fun x ↦ by
      simp only [mem_map, mem_univ, true_and]
      refine ⟨fun ⟨_, hi⟩ ↦ hi ▸ mem_toList.mp (hperm.subset (List.getElem_mem _)), fun hx ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hperm.symm.subset (mem_toList.mpr hx))
      exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩,
    fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      decide_eq_true_eq.mp <| (List.pairwise_iff_getElem.mp hpair) i.val j.val
        (hlen.symm ▸ i.isLt) (hlen.symm ▸ j.isLt) hlt⟩

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}

/-- Membership characterization for `SimpleGraph.degreeLayer`. -/
@[simp, grind =]
theorem mem_degreeLayer {i : ℕ} {v : V} :
    v ∈ G.degreeLayer U i ↔ v ∉ U ∧ (G.neighborFinset v ∩ U).card = i := by simp [degreeLayer]

/-- Membership characterization for `SimpleGraph.degreeSublayer` in simp normal form. -/
@[simp, grind =]
theorem mem_degreeSublayer {i : ℕ} {u v : V} :
    v ∈ G.degreeSublayer U i u ↔ v ∉ U ∧ (G.neighborFinset v ∩ U).card = i ∧ G.Adj u v := by
  simp [degreeSublayer, and_assoc]

/-- For an independent set `U` and `1 ≤ i`, `G.degreeLayer U i` equals the filter over `univ`. -/
theorem degreeLayer_eq_filter_univ_of_isIndepSet {i : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hi : 1 ≤ i) :
    G.degreeLayer U i = Finset.univ.filter fun v ↦ (G.neighborFinset v ∩ U).card = i := by
  ext v; simp only [mem_degreeLayer, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro hcard hvU; obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
  rcases mem_inter.mp hu with ⟨hvu, huU⟩; have hadj := (mem_neighborFinset ..).mp hvu
  exact hU hvU huU hadj.ne hadj

/-- Every degree layer `G.degreeLayer U i` is disjoint from `U`. -/
theorem disjoint_degreeLayer_self {i : ℕ} : Disjoint U (G.degreeLayer U i) :=
  Finset.disjoint_left.mpr fun _ hvU hvL ↦ (mem_degreeLayer.mp hvL).1 hvU

/-- No vertex of `U` belongs to any degree layer `G.degreeLayer U i`. -/
theorem notMem_degreeLayer_of_mem {i : ℕ} {v : V} (hv : v ∈ U) : v ∉ G.degreeLayer U i :=
  Finset.disjoint_left.mp disjoint_degreeLayer_self hv

/-- Distinct degree layers `G.degreeLayer U i` and `G.degreeLayer U j` (`i ≠ j`) are disjoint. -/
theorem disjoint_degreeLayer_of_ne {i j : ℕ} (hij : i ≠ j) :
    Disjoint (G.degreeLayer U i) (G.degreeLayer U j) :=
  Finset.disjoint_left.mpr fun _ hvi hvj ↦
    hij ((mem_degreeLayer.mp hvi).2.symm.trans (mem_degreeLayer.mp hvj).2)

/-- Every degree layer above `U.card` is empty. -/
theorem degreeLayer_eq_empty_of_card_lt {i : ℕ} (hi : U.card < i) : G.degreeLayer U i = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    have := card_le_card (inter_subset_right (s₁ := G.neighborFinset v) (s₂ := U))
    have := (mem_degreeLayer.mp hv).2; omega

/-- If `U` is independent and `Gᶜ` avoids `K_{U.card + 1}`, then `G.degreeLayer U 0 = ∅`. -/
theorem degreeLayer_zero_eq_empty_of_not_top_compl (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) : G.degreeLayer U 0 = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    rcases mem_degreeLayer.mp hv with ⟨hvU, h0⟩
    obtain ⟨u, huU, hvu⟩ := exists_adj_of_isNIndepSet_not_top_compl hU hK hvU
    exact notMem_empty u
      ((card_eq_zero.mp h0) ▸ mem_inter.mpr ⟨(mem_neighborFinset ..).mpr hvu, huU⟩)

/-- Vertex partition into `U` and the degree layers `1, …, U.card`. -/
theorem union_biUnion_Icc_degreeLayer (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) :
    U ∪ (Finset.Icc 1 U.card).biUnion (G.degreeLayer U) = Finset.univ := by
  ext v; simp only [mem_union, mem_biUnion, mem_Icc, mem_degreeLayer, mem_univ, iff_true]
  by_cases hv : v ∈ U
  · exact Or.inl hv
  · refine Or.inr ⟨(G.neighborFinset v ∩ U).card, ⟨?_, card_le_card inter_subset_right⟩, hv, rfl⟩
    by_contra! h0; have hv0 : v ∈ G.degreeLayer U 0 := mem_degreeLayer.mpr ⟨hv, by omega⟩
    rw [degreeLayer_zero_eq_empty_of_not_top_compl hU hK] at hv0; exact notMem_empty v hv0

/-- Cardinality sum of the degree layers `1, …, U.card` plus `U.card` equals `Fintype.card V`. -/
theorem sum_Icc_card_degreeLayer_add_card (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) :
    (∑ i ∈ Finset.Icc 1 U.card, (G.degreeLayer U i).card) + U.card = Fintype.card V := by
  have hcard := congrArg Finset.card (union_biUnion_Icc_degreeLayer hU hK)
  rw [card_union_of_disjoint (disjoint_right.mpr fun _ hv hvU ↦ by
        rcases mem_biUnion.mp hv with ⟨_, -, hvL⟩; exact notMem_degreeLayer_of_mem hvU hvL),
    card_biUnion (fun _ _ _ _ hij ↦ disjoint_degreeLayer_of_ne hij), card_univ] at hcard; omega

/-- Cardinality sum of the degree layers `1, …, U.card` equals `Fintype.card V - U.card`. -/
theorem sum_Icc_card_degreeLayer (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) :
    ∑ i ∈ Finset.Icc 1 U.card, (G.degreeLayer U i).card = Fintype.card V - U.card := by
  have := sum_Icc_card_degreeLayer_add_card hU hK; omega

/-- Double-counting edges incident to an independent set `U`. -/
theorem sum_Icc_mul_card_degreeLayer_eq_sum_degree (hU : G.IsIndepSet (U : Set V)) :
    ∑ i ∈ Finset.Icc 1 U.card, i * (G.degreeLayer U i).card = ∑ u ∈ U, G.degree u := by
  rw [show ∑ i ∈ Icc 1 U.card, i * (G.degreeLayer U i).card =
        ∑ i ∈ Icc 1 U.card, ∑ v ∈ G.degreeLayer U i, (G.neighborFinset v ∩ U).card from
      sum_congr rfl fun _ _ ↦ by
        rw [sum_congr rfl fun _ hv ↦ (mem_degreeLayer.mp hv).2, sum_const, smul_eq_mul, mul_comm],
    ← sum_biUnion (fun _ _ _ _ hij ↦ disjoint_degreeLayer_of_ne hij),
    sum_subset (subset_univ _) fun v _ hv_not ↦ by
      by_cases hvU : v ∈ U
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro u hu
        rcases mem_inter.mp hu with ⟨hvu, huU⟩; have hadj := (mem_neighborFinset ..).mp hvu
        exact hU hvU huU hadj.ne hadj
      · by_contra! hne0
        exact hv_not (mem_biUnion.mpr ⟨(G.neighborFinset v ∩ U).card,
          mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne0, card_le_card inter_subset_right⟩,
          mem_degreeLayer.mpr ⟨hvU, rfl⟩⟩)]
  simp only [show ∀ v : V, (G.neighborFinset v ∩ U).card = ∑ u ∈ U, if G.Adj v u then 1 else 0
    from fun v ↦ by rw [← card_filter, inter_comm]; congr 1; ext; simp [mem_neighborFinset]]
  rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, ← card_filter]; congr 1; ext; simp [G.adj_comm]

/-- Every degree sub-layer `G.degreeSublayer U i u` is contained in `G.degreeLayer U i`. -/
theorem degreeSublayer_subset_degreeLayer {i : ℕ} {u : V} :
    G.degreeSublayer U i u ⊆ G.degreeLayer U i := inter_subset_left

/-- Every degree sub-layer `G.degreeSublayer U i u` is contained in `G.neighborFinset u`. -/
theorem degreeSublayer_subset_neighborFinset {i : ℕ} {u : V} :
    G.degreeSublayer U i u ⊆ G.neighborFinset u := inter_subset_right

private lemma neighborFinset_inter_eq_of_degreeSublayer {S : Finset V} {v : V}
    (hSU : S ⊆ U) (hcard : (G.neighborFinset v ∩ U).card = S.card)
    (hadj : ∀ u ∈ S, G.Adj u v) : G.neighborFinset v ∩ U = S :=
  (eq_of_subset_of_card_le
    (fun u hu ↦ mem_inter.mpr ⟨(mem_neighborFinset ..).mpr (hadj u hu).symm, hSU hu⟩) hcard.le).symm

private lemma neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one {u v : V}
    (hu : u ∈ U) (hv : v ∈ G.degreeSublayer U 1 u) : G.neighborFinset v ∩ U = {u} :=
  neighborFinset_inter_eq_of_degreeSublayer (singleton_subset_iff.mpr hu)
    (by simp [(mem_degreeSublayer.mp hv).2.1])
    (fun _ hx ↦ mem_singleton.mp hx ▸ (mem_degreeSublayer.mp hv).2.2)

/-- First-layer sub-layers for distinct vertices `u₁, u₂ ∈ U` are disjoint. -/
theorem disjoint_degreeSublayer_one {u₁ u₂ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hne : u₁ ≠ u₂) :
    Disjoint (G.degreeSublayer U 1 u₁) (G.degreeSublayer U 1 u₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ hne <| singleton_injective <|
    (neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one hu₁ hv₁).symm.trans
      (neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one hu₂ hv₂)

/-- The first degree layer `G.degreeLayer U 1` is the union of `X_{1, u}` over `u ∈ U`. -/
theorem biUnion_degreeSublayer_one : U.biUnion (G.degreeSublayer U 1) = G.degreeLayer U 1 := by
  ext v; simp only [mem_biUnion, mem_degreeSublayer, mem_degreeLayer]
  refine ⟨fun ⟨_, _, hvU, h1, _⟩ ↦ ⟨hvU, h1⟩, fun ⟨hvU, h1⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset v ∩ U).card)
  rcases mem_inter.mp hu with ⟨hvu, huU⟩
  exact ⟨u, huU, hvU, h1, ((mem_neighborFinset ..).mp hvu).symm⟩

/-- The cardinality of `G.degreeLayer U 1` equals `∑ u ∈ U, |X_{1, u}|`. -/
theorem sum_card_degreeSublayer_one :
    ∑ u ∈ U, (G.degreeSublayer U 1 u).card = (G.degreeLayer U 1).card := by
  rw [← biUnion_degreeSublayer_one, card_biUnion]
  exact fun _ hu₁ _ hu₂ hne ↦ disjoint_degreeSublayer_one hu₁ hu₂ hne

/-- If `U` is independent and `Gᶜ` avoids `K_{U.card + 1}`, then `X_{1, u}` is a clique. -/
theorem isClique_degreeSublayer_one {u : V} (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) (hu : u ∈ U) :
    G.IsClique (G.degreeSublayer U 1 u : Set V) := fun x hx y hy hne ↦ by
  by_contra hxy
  refine not_isIndepSet_of_disjoint_subset_card (T := {x, y}) (S := {u}) hU hK
    (singleton_subset_iff.mpr hu) (by simp [disjoint_insert_left, (mem_degreeSublayer.mp hx).1,
      (mem_degreeSublayer.mp hy).1]) (by rw [card_pair hne, card_singleton])
    (fun _ hz ↦ (mem_insert.mp hz).elim
      (fun h ↦ h ▸ (neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one hu hx).subset)
      (fun h ↦ mem_singleton.mp h ▸
        (neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one hu hy).subset))
    fun _ ha _ hb hab hadj ↦ by
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hab rfl | exact hxy hadj | exact hxy hadj.symm

/-- Under the hypotheses of `SimpleGraph.isClique_degreeSublayer_one`, `insert u X_{1, u}` is a
clique in `G`. -/
theorem isClique_insert_degreeSublayer_one {u : V} (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) (hu : u ∈ U) :
    G.IsClique ((insert u (G.degreeSublayer U 1 u) : Finset V) : Set V) := fun x hx y hy hne ↦ by
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy' <;>
    first | exact (hne rfl).elim | exact (mem_degreeSublayer.mp hy').2.2
          | exact (mem_degreeSublayer.mp hx').2.2.symm
          | exact isClique_degreeSublayer_one hU hK hu hx' hy' hne

/-- Upper bound `(G.degreeSublayer U 1 u).card + 1 ≤ G.cliqueNum`. -/
theorem card_degreeSublayer_one_le_cliqueNum_sub_one {u : V} (hU : G.IsIndepSet (U : Set V))
    (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ) (hu : u ∈ U) :
    (G.degreeSublayer U 1 u).card + 1 ≤ G.cliqueNum := by
  have hle := (isClique_insert_degreeSublayer_one hU hK hu).card_le_cliqueNum
  rwa [card_insert_of_notMem (fun h ↦ (mem_degreeSublayer.mp h).1 hu)] at hle

/-! ### 3. General Flower Lemma and Remainder $t$-Matching Lemma -/

private lemma exists_sublayer_matching_for_flower {u₁ v : V} {l t : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hu₁ : u₁ ∈ U) (hv : v ∈ G.degreeSublayer U 1 u₁)
    (hX1 : 2 * l - 2 * t ≤ (G.degreeSublayer U 1 u₁).card) :
    let A : Finset V := insert u₁ ((G.degreeSublayer U 1 u₁).erase v)
    A ⊆ G.neighborFinset v ∧ cliqueUnion (fun _ : Fin (l - t) ↦ 2) ⊑ G.induce (A : Set V) ∧
      ∀ {u}, u ∈ U → u₁ ≠ u → Disjoint A (G.neighborFinset v ∩ G.degreeSublayer U 1 u) := by
  intro A
  have hA_card : A.card = (G.degreeSublayer U 1 u₁).card := by
    rw [card_insert_of_notMem (fun h ↦ (mem_degreeSublayer.mp (mem_of_mem_erase h)).1 hu₁),
      card_erase_add_one hv]
  refine ⟨fun x hx ↦ (mem_neighborFinset ..).mpr <| (mem_insert.mp hx).elim
      (fun h ↦ h ▸ (mem_degreeSublayer.mp hv).2.2.symm)
      (fun hx' ↦ isClique_degreeSublayer_one hU hK hu₁ hv (mem_of_mem_erase hx')
        (ne_of_mem_erase hx').symm),
    cliqueUnion_two_isContained_induce_of_isClique
      ((isClique_insert_degreeSublayer_one hU hK hu₁).subset <| coe_subset.mpr <|
        insert_subset_insert u₁ (erase_subset v _)) (by omega),
    fun hu hne ↦ (disjoint_insert_left.mpr ⟨fun h ↦ (mem_degreeSublayer.mp h).1 hu₁,
      (disjoint_degreeSublayer_one hu₁ hu hne).mono_left (erase_subset v _)⟩).mono_right
      inter_subset_right⟩

private lemma flower_two_sublayers_false {u₁ u₂ u₃ v : V} {l t k₂ k₃ : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (hv : v ∈ G.degreeSublayer U 1 u₁)
    (htl : t ≤ l) (hX1 : 2 * l - 2 * t ≤ (G.degreeSublayer U 1 u₁).card)
    (hk₂ : 2 * k₂ ≤ (G.neighborFinset v ∩ G.degreeSublayer U 1 u₂).card)
    (hk₃ : 2 * k₃ ≤ (G.neighborFinset v ∩ G.degreeSublayer U 1 u₃).card) (ht : t ≤ k₂ + k₃) :
    False := by
  obtain ⟨hA_sub, hM_A, hdisj⟩ := exists_sublayer_matching_for_flower hU hK hu₁ hv hX1
  exact contradict_not_friendshipGraph_two hF hA_sub
    (union_subset inter_subset_left inter_subset_left)
    (disjoint_union_right.mpr ⟨hdisj hu₂ h12, hdisj hu₃ h13⟩) hM_A (by
      rw [coe_union]
      exact cliqueUnion_two_isContained_induce_union (disjoint_coe.mpr <|
        (disjoint_degreeSublayer_one hu₂ hu₃ h23).mono inter_subset_right inter_subset_right)
        (cliqueUnion_two_isContained_induce_of_isClique
          ((isClique_degreeSublayer_one hU hK hu₂).subset (coe_subset.mpr inter_subset_right)) hk₂)
        (cliqueUnion_two_isContained_induce_of_isClique
          ((isClique_degreeSublayer_one hU hK hu₃).subset (coe_subset.mpr inter_subset_right)) hk₃))
    (by omega)

/-- **General Flower Lemma (two-sublayer union bound)**:
`|N(v) ∩ (X_{1, u₂} ∪ X_{1, u₃})| ≤ 2 * t`. -/
theorem card_neighborFinset_inter_union_degreeSublayer_one_le {u₁ u₂ u₃ v : V} {l t : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (hv : v ∈ G.degreeSublayer U 1 u₁)
    (htl : t ≤ l) (hX1 : 2 * l - 2 * t ≤ (G.degreeSublayer U 1 u₁).card) :
    (G.neighborFinset v ∩ (G.degreeSublayer U 1 u₂ ∪ G.degreeSublayer U 1 u₃)).card ≤ 2 * t := by
  rw [inter_union_distrib_left, card_union_of_disjoint
    ((disjoint_degreeSublayer_one hu₂ hu₃ h23).mono inter_subset_right inter_subset_right)]
  by_contra! hgt
  exact flower_two_sublayers_false hU hK hF hu₁ hu₂ hu₃ h12 h13 h23 hv htl hX1
    (Nat.mul_div_le _ 2) (Nat.mul_div_le _ 2) (by omega)

/-- **General Flower Lemma (single-sublayer bound)**: `|N(v) ∩ X_{1, u₂}| ≤ 2 * t - 1`. -/
theorem card_neighborFinset_inter_degreeSublayer_one_le {u₁ u₂ v : V} {l t : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (h12 : u₁ ≠ u₂)
    (hv : v ∈ G.degreeSublayer U 1 u₁) (ht1 : 1 ≤ t) (htl : t ≤ l)
    (hX1 : 2 * l - 2 * t ≤ (G.degreeSublayer U 1 u₁).card) :
    (G.neighborFinset v ∩ G.degreeSublayer U 1 u₂).card ≤ 2 * t - 1 := by
  by_contra! hgt
  obtain ⟨hA_sub, hM_A, hdisj⟩ := exists_sublayer_matching_for_flower hU hK hu₁ hv hX1
  exact contradict_not_friendshipGraph_two hF hA_sub inter_subset_left (hdisj hu₂ h12) hM_A
    (cliqueUnion_two_isContained_induce_of_isClique
      ((isClique_degreeSublayer_one hU hK hu₂).subset (coe_subset.mpr inter_subset_right))
      (by omega : 2 * t ≤ _)) (by omega)

/-- **General Flower Lemma (strengthened third-sublayer bound)**: `|N(v) ∩ X_{1, u₃}| ≤ 2 * t - 3`
whenever `2 ≤ |N(v) ∩ X_{1, u₂}|`. -/
theorem card_neighborFinset_inter_degreeSublayer_one_le_sub_three {u₁ u₂ u₃ v : V} {l t : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) (hv : v ∈ G.degreeSublayer U 1 u₁)
    (ht2 : 2 ≤ t) (htl : t ≤ l) (hX1 : 2 * l - 2 * t ≤ (G.degreeSublayer U 1 u₁).card)
    (hB2 : 2 ≤ (G.neighborFinset v ∩ G.degreeSublayer U 1 u₂).card) :
    (G.neighborFinset v ∩ G.degreeSublayer U 1 u₃).card ≤ 2 * t - 3 := by
  by_contra! hgt
  exact flower_two_sublayers_false (k₂ := 1) (k₃ := t - 1) hU hK hF hu₁ hu₂ hu₃ h12 h13 h23 hv
    htl hX1 (by omega) (by omega) (by omega)

private lemma card_degreeSublayer_one_lt_two_mul {u : V} {l : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu : u ∈ U) : (G.degreeSublayer U 1 u).card < 2 * l := by
  by_contra! hge
  exact contradict_not_friendshipGraph_one hF degreeSublayer_subset_neighborFinset
    (cliqueUnion_two_isContained_induce_of_isClique (isClique_degreeSublayer_one hU hK hu) hge)
    le_rfl

/-- **Remainder $t$-Matching Lemma**: if `S ⊆ N(u) \ X_{1, u}` has size `≥ 2 * l - |X_{1, u}|`,
some `v ∈ S` has fewer than `2 * l - |X_{1, u}|` neighbors in `X_{1, u}`. -/
theorem exists_mem_card_neighborFinset_inter_degreeSublayer_one_lt {S : Finset V} {u : V} {l : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu : u ∈ U)
    (hS_sub : S ⊆ G.neighborFinset u \ G.degreeSublayer U 1 u)
    (hS_card : 2 * l - (G.degreeSublayer U 1 u).card ≤ S.card) :
    ∃ v ∈ S, (G.neighborFinset v ∩ G.degreeSublayer U 1 u).card <
      2 * l - (G.degreeSublayer U 1 u).card := by
  set X₁ := G.degreeSublayer U 1 u; set t := 2 * l - X₁.card
  have hX1_lt : X₁.card < 2 * l := card_degreeSublayer_one_lt_two_mul hU hK hF hu
  by_contra! hall; obtain ⟨A, hAS, hA_card⟩ := exists_subset_card_eq hS_card
  obtain ⟨f, hf_inj, hf_prop⟩ := exists_injOn_mem_adj_of_forall_card_le
    (fun a ha ↦ by rw [hA_card]; exact hall a (hAS ha))
  let B := A.image f; let e : Fin t ≃ A := (equivFinOfCardEq hA_card).symm
  have hB_sub : B ⊆ X₁ := fun _ hb ↦ by
    rcases mem_image.mp hb with ⟨a, ha, rfl⟩; exact (hf_prop a ha).1
  have hB_card : B.card = t := by rw [card_image_of_injOn hf_inj, hA_card]
  have ht_le_X1 : t ≤ X₁.card := hB_card ▸ card_le_card hB_sub
  exact contradict_not_friendshipGraph_two (v := u) hF
    (union_subset (fun _ hx ↦ (mem_sdiff.mp (hS_sub (hAS hx))).1)
      (hB_sub.trans degreeSublayer_subset_neighborFinset))
    (sdiff_subset.trans degreeSublayer_subset_neighborFinset)
    (disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun _ hxA hxX ↦
      (mem_sdiff.mp (hS_sub (hAS hxA))).2 (mem_sdiff.mp hxX).1, disjoint_sdiff⟩)
    (cliqueUnion_two_isContained_iff.mpr ⟨fun i ↦ ⟨(e i).1, mem_union_left B (e i).2⟩,
      fun i ↦ ⟨f (e i).1, mem_union_right A (mem_image_of_mem f (e i).2)⟩,
      fun _ _ h ↦ e.injective (Subtype.ext (Subtype.mk.inj h)),
      fun i j h ↦ e.injective (Subtype.ext (hf_inj (e i).2 (e j).2 (Subtype.mk.inj h))),
      fun i j h ↦ (mem_sdiff.mp (hS_sub (hAS (e i).2))).2
        (hB_sub ((Subtype.mk.inj h) ▸ mem_image_of_mem f (e j).2)),
      fun i ↦ (hf_prop (e i).1 (e i).2).2⟩)
    (cliqueUnion_two_isContained_induce_of_isClique
      ((isClique_degreeSublayer_one hU hK hu).subset (coe_subset.mpr sdiff_subset))
      (by rw [card_sdiff_of_subset hB_sub, hB_card]; omega : 2 * (X₁.card - l) ≤ _)) (by omega)

end DegreeLayers

/-! ### 4. Sub-Layer Independent Extensions and Bridge Lemmas -/

section SublayerIndepExt

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sub-layer independent extension `Q ⊆ N(u) \ X_{1, u}` of size `U.card - 1` such that
`insert w Q` is independent for every `w ∈ X_{1, u}`. -/
@[expose]
def IsSublayerIndepExt (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V)
    (Q : Finset V) : Prop :=
  Q ⊆ G.neighborFinset u \ G.degreeSublayer U 1 u ∧ Q.card = U.card - 1 ∧
    ∀ w ∈ G.degreeSublayer U 1 u, G.IsIndepSet (insert w Q : Set V)

/-- Definitional unfolding of `SimpleGraph.IsSublayerIndepExt`. -/
theorem isSublayerIndepExt_def (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V)
    (Q : Finset V) :
    G.IsSublayerIndepExt U u Q =
      (Q ⊆ G.neighborFinset u \ G.degreeSublayer U 1 u ∧ Q.card = U.card - 1 ∧
        ∀ w ∈ G.degreeSublayer U 1 u, G.IsIndepSet (insert w Q : Set V)) := rfl

variable {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V}

/-- Characterization of `SimpleGraph.IsSublayerIndepExt`. -/
theorem isSublayerIndepExt_iff {u : V} {Q : Finset V} :
    G.IsSublayerIndepExt U u Q ↔
      Q ⊆ G.neighborFinset u \ G.degreeSublayer U 1 u ∧ Q.card = U.card - 1 ∧
        ∀ w ∈ G.degreeSublayer U 1 u, G.IsIndepSet (insert w Q : Set V) := Iff.rfl

/-- If `G.IsSublayerIndepExt U u Q` and `X_{1, u}` is nonempty, then `Q` is independent. -/
theorem IsSublayerIndepExt.isIndepSet {u : V} {Q : Finset V}
    (hQ : G.IsSublayerIndepExt U u Q) (hne : (G.degreeSublayer U 1 u).Nonempty) :
    G.IsIndepSet (Q : Set V) := by
  obtain ⟨w, hw⟩ := hne; exact (hQ.2.2 w hw).mono (Set.subset_insert w (Q : Set V))

/-- Every vertex of `Q` is non-adjacent to every vertex of `G.degreeSublayer U 1 u`. -/
theorem IsSublayerIndepExt.not_adj_of_mem {u q w : V} {Q : Finset V}
    (hQ : G.IsSublayerIndepExt U u Q) (hq : q ∈ Q) (hw : w ∈ G.degreeSublayer U 1 u) :
    ¬ G.Adj q w :=
  hQ.2.2 w hw (Set.mem_insert_of_mem w hq) (Set.mem_insert w (Q : Set V))
    (fun h ↦ (mem_sdiff.mp (hQ.1 hq)).2 (h ▸ hw))

/-- Inserting any `w ∈ X_{1, u}` into `Q` produces a `U.card`-element independent set. -/
theorem IsSublayerIndepExt.isNIndepSet_insert {u w : V} {Q : Finset V}
    (hQ : G.IsSublayerIndepExt U u Q) (hU : 1 ≤ U.card) (hw : w ∈ G.degreeSublayer U 1 u) :
    G.IsNIndepSet U.card (insert w Q) := by
  refine ⟨by rw [coe_insert]; exact hQ.2.2 w hw, ?_⟩
  rw [card_insert_of_notMem (fun h ↦ (mem_sdiff.mp (hQ.1 h)).2 hw), hQ.2.1]; omega

/-- Existence of a sub-layer independent extension at `G.degree u = 2 * l + U.card - 2`. -/
theorem exists_isSublayerIndepExt_of_degree_eq {u : V} {l : ℕ}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hF : ¬ friendshipGraph l ⊑ G) (hu : u ∈ U) (hdeg : G.degree u = 2 * l + U.card - 2) :
    ∃ Q : Finset V, G.IsSublayerIndepExt U u Q := by
  have hU_pos : 1 ≤ U.card := card_pos.mpr ⟨u, hu⟩
  by_cases hU1 : U.card = 1
  · exact ⟨∅, empty_subset _, by simp [hU1], fun _ _ ↦ by simp [IsIndepSet]⟩
  set X₁ := G.degreeSublayer U 1 u; set Y := G.neighborFinset u \ X₁
  have hX1_sub : X₁ ⊆ G.neighborFinset u := degreeSublayer_subset_neighborFinset
  have hX1_lt : X₁.card < 2 * l := card_degreeSublayer_one_lt_two_mul hU hK hF hu
  have hX1_cl := isClique_degreeSublayer_one hU hK hu
  have hY_card : Y.card = 2 * l + U.card - 2 - X₁.card := by
    rw [card_sdiff_of_subset hX1_sub, card_neighborFinset_eq_degree, hdeg]
  by_cases hX0 : X₁.card = 0
  · obtain ⟨Q, hQY, hQcard⟩ := exists_subset_card_eq (s := Y) (n := U.card - 1) (by omega)
    exact ⟨Q, hQY, hQcard, fun w hw ↦ False.elim (notMem_empty w ((card_eq_zero.mp hX0) ▸ hw))⟩
  set r := X₁.card / 2
  obtain ⟨M, R, hMR_disj, hMR_eq, _, hR_card, hM_match⟩ :=
    exists_matching_and_remainder_of_not_top_compl (S := Y) (k := l - 1 - r) (n := U.card + 1)
      (by omega) hK (Or.inl (by omega))
  have hR_sub : R ⊆ Y := hMR_eq ▸ subset_union_right
  have hM_sub : M ⊆ Y := hMR_eq ▸ subset_union_left
  have hR_nb : ∀ z ∈ R, z ∈ G.neighborFinset u := fun _ hz ↦ (mem_sdiff.mp (hR_sub hz)).1
  have hR_not : ∀ z ∈ R, z ∉ X₁ := fun _ hz ↦ (mem_sdiff.mp (hR_sub hz)).2
  have hM_not : ∀ z ∈ M, z ∉ X₁ := fun _ hz ↦ (mem_sdiff.mp (hM_sub hz)).2
  have hR_notM : ∀ z ∈ R, z ∉ M := fun _ hz hM ↦ Finset.disjoint_left.mp hMR_disj hM hz
  by_cases hpar : X₁.card % 2 = 1
  · refine ⟨R, hR_sub, by omega, fun w hw a ha b hb _ hadj ↦ ?_⟩; change w ∈ X₁ at hw
    have hmem : ∀ z ∈ insert w (R : Set V), z ∈ G.neighborFinset u ∧ z ∉ X₁.erase w ∧ z ∉ M :=
      fun z hz ↦ hz.elim (fun h ↦ by subst h; exact ⟨hX1_sub hw, notMem_erase _ _, fun hM ↦
          hM_not _ hM hw⟩) fun hzR ↦ ⟨hR_nb z hzR, fun h ↦ hR_not z hzR (mem_of_mem_erase h),
          hR_notM z hzR⟩
    exact contradict_not_friendshipGraph_two (v := u) hF
      (by simp [insert_subset_iff, (hmem a ha).1, (hmem b hb).1, (erase_subset w X₁).trans hX1_sub])
      (hM_sub.trans sdiff_subset)
      (by simp only [disjoint_insert_left]
          exact ⟨(hmem a ha).2.2, (hmem b hb).2.2, disjoint_right.mpr fun _ hm hx ↦
            hM_not _ hm (mem_of_mem_erase hx)⟩)
      (cliqueUnion_two_add_edge (hmem a ha).2.1 (hmem b hb).2.1 hadj
        (cliqueUnion_two_isContained_induce_of_isClique
          (hX1_cl.subset (coe_subset.mpr (erase_subset w X₁)))
          (by have := card_erase_add_one hw; omega : 2 * r ≤ _))) hM_match (by omega)
  · have hR_indep : G.IsIndepSet (R : Set V) := fun a ha b hb _ hadj ↦
      contradict_not_friendshipGraph_two (v := u) hF
        (by simp [insert_subset_iff, hR_nb a ha, hR_nb b hb, hX1_sub]) (hM_sub.trans sdiff_subset)
        (by simp only [disjoint_insert_left]
            exact ⟨hR_notM a ha, hR_notM b hb, disjoint_right.mpr fun _ hm hx ↦ hM_not _ hm hx⟩)
        (cliqueUnion_two_add_edge (hR_not a ha) (hR_not b hb) hadj
          (cliqueUnion_two_isContained_induce_of_isClique hX1_cl (by omega : 2 * r ≤ X₁.card)))
        hM_match (by omega)
    have hno2 : ∀ w₁ ∈ X₁, ∀ w₂ ∈ X₁, w₁ ≠ w₂ → ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ →
        G.Adj w₁ r₁ → ¬ G.Adj w₂ r₂ := fun w₁ hw₁ w₂ hw₂ hw12 r₁ hr₁ r₂ hr₂ hr12 hwr1 hwr2 ↦
      contradict_not_friendshipGraph_two (v := u) hF
        (by simp only [insert_subset_iff]
            exact ⟨hX1_sub hw₂, hR_nb r₂ hr₂, hX1_sub hw₁, hR_nb r₁ hr₁,
              sdiff_subset.trans hX1_sub⟩) (hM_sub.trans sdiff_subset)
        (by simp only [disjoint_insert_left]
            exact ⟨fun h ↦ hM_not _ h hw₂, hR_notM r₂ hr₂, fun h ↦ hM_not _ h hw₁, hR_notM r₁ hr₁,
              disjoint_right.mpr fun _ hm hx ↦ hM_not _ hm (mem_sdiff.mp hx).1⟩)
        (cliqueUnion_two_add_edge (a := w₂) (b := r₂)
          (by simp only [mem_insert, mem_sdiff, not_or]
              exact ⟨hw12.symm, fun h ↦ hR_not r₁ hr₁ (h ▸ hw₂),
                fun h ↦ h.2.2 (mem_singleton_self _)⟩)
          (by simp only [mem_insert, mem_sdiff, not_or]
              exact ⟨fun h ↦ hR_not r₂ hr₂ (h ▸ hw₁), hr12.symm, fun h ↦ hR_not r₂ hr₂ h.1⟩) hwr2
          (cliqueUnion_two_add_edge (S := X₁ \ {w₁, w₂}) (a := w₁) (b := r₁)
            (fun h ↦ (mem_sdiff.mp h).2 (by simp)) (fun h ↦ hR_not r₁ hr₁ (mem_sdiff.mp h).1) hwr1
            (cliqueUnion_two_isContained_induce_of_isClique
              (hX1_cl.subset (coe_subset.mpr sdiff_subset))
              (by rw [card_sdiff_of_subset (by simp [insert_subset_iff, hw₁, hw₂]), card_pair hw12]
                  omega : 2 * (r - 1) ≤ _)))) hM_match (by omega)
    have hX1_nbR : ∀ w ∈ X₁, ∃ r₀ ∈ R, G.Adj w r₀ := fun w hw ↦
      exists_adj_of_isNIndepSet_not_top_compl hR_indep
        (show ¬ (⊤ : SimpleGraph (Fin (R.card + 1))) ⊑ Gᶜ by
          have : R.card = U.card := by omega
          rwa [this]) (fun hwR ↦ hR_not w hwR hw)
    obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := one_lt_card.mp (by omega : 1 < X₁.card)
    obtain ⟨r₀, hr₀R, hw₁r₀⟩ := hX1_nbR w₁ hw₁
    refine ⟨R.erase r₀, (erase_subset r₀ R).trans hR_sub,
      by have := card_erase_add_one hr₀R; omega, fun w hw a ha b hb hab hadj ↦ ?_⟩
    have hno_adj : ∀ z ∈ R.erase r₀, ¬ G.Adj w z := fun z hzQ hwz ↦ by
      rcases mem_erase.mp hzQ with ⟨hz_ne, hzR⟩
      by_cases hww₁ : w = w₁
      · subst hww₁; obtain ⟨r₂, hr₂R, hw₂r₂⟩ := hX1_nbR w₂ hw₂
        exact if hr₂z : r₂ = z
          then hno2 w hw₁ w₂ hw₂ hw12 r₀ hr₀R r₂ hr₂R (hr₂z ▸ hz_ne.symm) hw₁r₀ hw₂r₂
          else hno2 w hw₁ w₂ hw₂ hw12 z hzR r₂ hr₂R (Ne.symm hr₂z) hwz hw₂r₂
      · exact hno2 w₁ hw₁ w hw (Ne.symm hww₁) r₀ hr₀R z hzR hz_ne.symm hw₁r₀ hwz
    rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbQ <;>
      first | exact hab rfl | exact hno_adj b hbQ hadj | exact hno_adj a haQ hadj.symm
            | exact hR_indep (mem_of_mem_erase haQ) (mem_of_mem_erase hbQ) hab hadj

private lemma not_isIndepSet_bridge_image {S : Finset V} {f : V → V} {d : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hSU : S ⊆ U) (hS2 : 2 ≤ S.card) (hf : ∀ u ∈ S, f u ∈ G.degreeSublayer U 1 u)
    (hd : ∀ u ∈ S, d ∈ G.degreeSublayer U S.card u) :
    ¬ G.IsIndepSet ((insert d (S.image f) : Finset V) : Set V) := by
  obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < S.card)
  have hf_inj : Set.InjOn f S := fun u₁ hu₁ u₂ hu₂ hEq ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (disjoint_degreeSublayer_one (hSU hu₁) (hSU hu₂) hne)
      (hf u₁ hu₁) (hEq ▸ hf u₂ hu₂)
  have hdT : d ∉ S.image f := fun h ↦ by
    rcases mem_image.mp h with ⟨u, huS, hEq⟩
    exact Finset.disjoint_left.mp (disjoint_degreeLayer_of_ne (by omega : 1 ≠ S.card))
      (degreeSublayer_subset_degreeLayer (hf u huS))
      (hEq.symm ▸ degreeSublayer_subset_degreeLayer (hd u₀ hu₀))
  refine not_isIndepSet_of_disjoint_subset_card (T := insert d (S.image f)) (S := S) hU hK hSU
    (disjoint_insert_left.mpr ⟨(mem_degreeSublayer.mp (hd u₀ hu₀)).1,
      Finset.disjoint_left.mpr fun _ hx ↦ by
        rcases mem_image.mp hx with ⟨u, huS, rfl⟩; exact (mem_degreeSublayer.mp (hf u huS)).1⟩)
    (by rw [card_insert_of_notMem hdT, card_image_of_injOn hf_inj]) fun _ hx ↦
    (mem_insert.mp hx).elim (fun h ↦ h ▸ (neighborFinset_inter_eq_of_degreeSublayer hSU
      (mem_degreeSublayer.mp (hd u₀ hu₀)).2.1
      fun u hu ↦ (mem_degreeSublayer.mp (hd u hu)).2.2).subset) fun hxT ↦ by
        rcases mem_image.mp hxT with ⟨u, huS, rfl⟩
        rw [neighborFinset_inter_eq_singleton_of_mem_degreeSublayer_one (hSU huS) (hf u huS)]
        exact singleton_subset_iff.mpr huS

/-- **Triple Bridge Lemma**: `a ∈ X_{1, u₁}`, `b ∈ X_{1, u₂}`, and `c ∈ X_{2, u₁} ∩ X_{2, u₂}`
cannot form an independent triple in `G`. -/
theorem not_isIndepSet_triple_bridge {u₁ u₂ a b c : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (h12 : u₁ ≠ u₂)
    (ha : a ∈ G.degreeSublayer U 1 u₁) (hb : b ∈ G.degreeSublayer U 1 u₂)
    (hc₁ : c ∈ G.degreeSublayer U 2 u₁) (hc₂ : c ∈ G.degreeSublayer U 2 u₂) :
    ¬ G.IsIndepSet ({a, b, c} : Set V) := fun hind ↦
  not_isIndepSet_bridge_image (S := {u₁, u₂}) (f := fun u ↦ if u = u₁ then a else b) (d := c)
    hU hK (by simp [insert_subset_iff, hu₁, hu₂]) (by rw [card_pair h12])
    (fun _ hu ↦ by rcases (by simpa using hu : _ = u₁ ∨ _ = u₂) with rfl | rfl <;>
                    simp [h12.symm, ha, hb])
    (fun _ hu ↦ by rw [card_pair h12]
                   rcases (by simpa using hu : _ = u₁ ∨ _ = u₂) with rfl | rfl <;> assumption) <|
    hind.mono fun _ hx ↦ by simp [h12.symm] at hx ⊢; tauto

/-- **Quadruple Bridge Lemma**: `a ∈ X_{1, u₁}`, `b ∈ X_{1, u₂}`, `c ∈ X_{1, u₃}`, and
`d ∈ X_{3, u₁} ∩ X_{3, u₂} ∩ X_{3, u₃}` cannot form an independent quadruple in `G`. -/
theorem not_isIndepSet_quadruple_bridge {u₁ u₂ u₃ a b c d : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (ha : a ∈ G.degreeSublayer U 1 u₁) (hb : b ∈ G.degreeSublayer U 1 u₂)
    (hc : c ∈ G.degreeSublayer U 1 u₃) (hd₁ : d ∈ G.degreeSublayer U 3 u₁)
    (hd₂ : d ∈ G.degreeSublayer U 3 u₂) (hd₃ : d ∈ G.degreeSublayer U 3 u₃) :
    ¬ G.IsIndepSet ({a, b, c, d} : Set V) := fun hind ↦ by
  have hS3 : ({u₁, u₂, u₃} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  refine not_isIndepSet_bridge_image (S := {u₁, u₂, u₃})
    (f := fun u ↦ if u = u₁ then a else if u = u₂ then b else c) (d := d) hU hK
    (by simp [insert_subset_iff, hu₁, hu₂, hu₃]) (by omega)
    (fun _ hu ↦ by rcases (by simpa using hu : _ = u₁ ∨ _ = u₂ ∨ _ = u₃) with rfl | rfl | rfl <;>
                    simp [h12.symm, h13.symm, h23.symm, ha, hb, hc])
    (fun _ hu ↦ by rw [hS3]
                   rcases (by simpa using hu : _ = u₁ ∨ _ = u₂ ∨ _ = u₃) with rfl | rfl | rfl <;>
                    assumption) <|
    hind.mono fun _ hx ↦ by simp [h12.symm, h13.symm, h23.symm] at hx ⊢; tauto

/-- **Layer-2 Bridge Disjointness**: if `Q₁` and `Q₂` are sub-layer independent extensions for
distinct `u₁, u₂ ∈ U` and `G.cliqueNum < |X_{1, u₁}| + |X_{1, u₂}|`, then
`Q₁ ∩ Q₂ ∩ G.degreeLayer U 2 = ∅`. -/
theorem inter_degreeLayer_two_eq_empty_of_isSublayerIndepExt {Q₁ Q₂ : Finset V} {u₁ u₂ : V}
    (hU : G.IsIndepSet (U : Set V)) (hK : ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ)
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (h12 : u₁ ≠ u₂)
    (hQ₁ : G.IsSublayerIndepExt U u₁ Q₁) (hQ₂ : G.IsSublayerIndepExt U u₂ Q₂)
    (hclique : G.cliqueNum <
      (G.degreeSublayer U 1 u₁).card + (G.degreeSublayer U 1 u₂).card) :
    Q₁ ∩ Q₂ ∩ G.degreeLayer U 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
  rcases mem_inter.mp hc with ⟨hcQ, hcL2⟩; rcases mem_inter.mp hcQ with ⟨hcQ₁, hcQ₂⟩
  have hcross : ∀ a ∈ G.degreeSublayer U 1 u₁, ∀ b ∈ G.degreeSublayer U 1 u₂, G.Adj a b :=
    fun a ha b hb ↦ by_contra fun hab ↦
      not_isIndepSet_triple_bridge hU hK hu₁ hu₂ h12 ha hb
        (mem_inter.mpr ⟨hcL2, (mem_sdiff.mp (hQ₁.1 hcQ₁)).1⟩)
        (mem_inter.mpr ⟨hcL2, (mem_sdiff.mp (hQ₂.1 hcQ₂)).1⟩) fun _ hx _ hy hne hadj ↦ by
          have h1 := hQ₁.not_adj_of_mem hcQ₁ ha; have h2 := hQ₂.not_adj_of_mem hcQ₂ hb
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            first | exact hne rfl | exact hab hadj | exact hab hadj.symm
                  | exact h1 hadj | exact h1 hadj.symm | exact h2 hadj | exact h2 hadj.symm
  let K := G.degreeSublayer U 1 u₁ ∪ G.degreeSublayer U 1 u₂
  have hK_cl : G.IsClique (K : Set V) := fun x hx y hy hne ↦ by
    rcases mem_union.mp hx with hx₁ | hx₂ <;> rcases mem_union.mp hy with hy₁ | hy₂ <;>
      first | exact isClique_degreeSublayer_one hU hK hu₁ hx₁ hy₁ hne | exact hcross x hx₁ y hy₂
            | exact (hcross y hy₁ x hx₂).symm
            | exact isClique_degreeSublayer_one hU hK hu₂ hx₂ hy₂ hne
  have := hK_cl.card_le_cliqueNum
  rw [card_union_of_disjoint (disjoint_degreeSublayer_one hu₁ hu₂ h12)] at this; omega

end SublayerIndepExt

/-! ### 5. Concrete `[Nontrivial]` Witness -/

section Witnesses

/-- Active `[Nontrivial]` witness on the `4`-vertex path graph `2 - 0 - 3 - 1`
(`U = {0, 1}`, `degreeLayer U 1 = {2}`, `Q = {3}`). -/
theorem exists_nontrivial_degreeLayer_witness :
    Nontrivial (Fin 4) ∧
      ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (U Q : Finset (Fin 4)),
        G.IsIndepSet (U : Set (Fin 4)) ∧ ¬ (⊤ : SimpleGraph (Fin (U.card + 1))) ⊑ Gᶜ ∧
          (G.degreeLayer U 1).Nonempty ∧ G.IsSublayerIndepExt U 0 Q ∧
          ¬ G.IsSublayerIndepExt U 0 ∅ := by
  let G : SimpleGraph (Fin 4) :=
    SimpleGraph.fromRel fun a b : Fin 4 ↦ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 3)
  let U : Finset (Fin 4) := {0, 1}; let Q : Finset (Fin 4) := {3}
  refine ⟨inferInstance, G, inferInstance, U, Q,
    fun x hx y hy _ ↦ (by decide : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y) x hx y hy, fun hK ↦ ?_,
    ⟨2, by decide⟩, ⟨by decide, by decide, fun w hw x hx y hy _ ↦ by
      rw [← coe_insert] at hx hy
      exact (by decide : ∀ w ∈ G.degreeSublayer U 1 0, ∀ x ∈ insert w Q, ∀ y ∈ insert w Q,
        ¬ G.Adj x y) w hw x hx y hy⟩, fun h ↦ by have hc := h.2.1; simp [U] at hc⟩
  obtain ⟨I, hI⟩ := (top_isContained_compl_iff_exists_isNIndepSet G _).mp hK
  obtain ⟨x, hx, y, hy, hadj⟩ :=
    (by decide : ∀ s : Finset (Fin 4), s.card = U.card + 1 → ∃ x ∈ s, ∃ y ∈ s, G.Adj x y)
      I hI.card_eq
  exact hI.isIndepSet hx hy hadj.ne hadj

end Witnesses

end SimpleGraph

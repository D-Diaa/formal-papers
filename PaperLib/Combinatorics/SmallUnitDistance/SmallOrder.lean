module

public import PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle
public import PaperLib.Combinatorics.SmallUnitDistance.PlanarObstruction

/-!
# Small-Order Combinatorial Bounds and Exact Planar Unit-Distance Counts ($n \le 7$)

This module establishes the sharp combinatorial edge bounds for $\{K_4, K_{2,3}, W_5\}$-free finite
simple graphs on at most `7` vertices, constructs the centered-hexagonal planar configuration
(`SimpleGraph.hexUnitPoint`, `SimpleGraph.wheelSixGraph`, `SimpleGraph.hexPrefixFinset`) and the
non-isomorphic $3$-regular planar triangular prism realization
(`SimpleGraph.prismThreeEmbeddingPlane`), and determines the exact extremal unit-distance numbers
`u_E(n)` for `0 ≤ n ≤ 7` in `ℝ²` and in every two-dimensional real inner product space
(`Module.rank ℝ E = 2`).

## Main declarations

- `SimpleGraph.wheelFiveGraph_free_moserSpindle`
- `SimpleGraph.card_edgeFinset_induce_neighborFinset_le_three`,
  `SimpleGraph.card_edgeFinset_induce_neighborFinset_le_four`,
  `SimpleGraph.card_edgeFinset_le_five_of_card_eq_four`,
  `SimpleGraph.card_edgeFinset_le_seven_of_card_eq_five`,
  `SimpleGraph.card_edgeFinset_le_nine_of_card_eq_six`,
  `SimpleGraph.card_edgeFinset_le_twelve_of_card_eq_seven`
- `SimpleGraph.hexUnitPoint`, `SimpleGraph.hexUnitPoint_injective`, `SimpleGraph.wheelSixGraph`,
  `SimpleGraph.card_edgeFinset_wheelSixGraph`,
  `SimpleGraph.wheelSixGraph_adj_iff_dist_hexUnitPoint`,
  `SimpleGraph.wheelSixStrictEmbeddingPlane`, `SimpleGraph.chromaticNumber_wheelSixGraph`
- `SimpleGraph.hexPrefixFinset`, `SimpleGraph.card_hexPrefixFinset`
- `SimpleGraph.prismThreeEmbeddingPlane`, `SimpleGraph.isUnitDistRealizable_prism_three_plane`,
  `SimpleGraph.isRegularOfDegree_three_prism_three`, `SimpleGraph.natCard_edgeSet_prism_three`,
  `SimpleGraph.isEmpty_iso_prism_three_wheelSix_prefix_six`
- `SimpleGraph.maxUnitDistances_eq_planarMaxUnitDistances`,
  `SimpleGraph.maxUnitDistances_of_rank_eq_two`,
  `SimpleGraph.planarMaxUnitDistances_four_lt_euclideanMaxUnitDistances_three_four`,
  `SimpleGraph.planarMaxUnitDistances_five_lt_euclideanMaxUnitDistances_three_five`

## Source correspondence

- `subsec:sud-small-order`: small-order combinatorial upper bounds, centered-hexagonal and prism
  realizations, and exact planar extremal unit-distance counts for `0 ≤ n ≤ 7`.
- `lem:sud-small-combinatorial-upper`:
  `SimpleGraph.card_edgeFinset_induce_neighborFinset_le_three`,
  `SimpleGraph.card_edgeFinset_induce_neighborFinset_le_four`,
  `SimpleGraph.card_edgeFinset_le_five_of_card_eq_four`,
  `SimpleGraph.card_edgeFinset_le_seven_of_card_eq_five`,
  `SimpleGraph.card_edgeFinset_le_nine_of_card_eq_six`,
  `SimpleGraph.card_edgeFinset_le_twelve_of_card_eq_seven`.
- `thm:sud-exact-planar-counts`: `SimpleGraph.hexUnitPoint`, `SimpleGraph.hexUnitPoint_def`,
  `SimpleGraph.hexUnitPoint_zero`, `SimpleGraph.hexUnitPoint_one`, `SimpleGraph.hexUnitPoint_two`,
  `SimpleGraph.hexUnitPoint_three`, `SimpleGraph.hexUnitPoint_four`,
  `SimpleGraph.hexUnitPoint_five`, `SimpleGraph.hexUnitPoint_six`,
  `SimpleGraph.hexUnitPoint_injective`, `SimpleGraph.wheelSixGraph`,
  `SimpleGraph.wheelSixGraph_def`, `SimpleGraph.wheelSixGraph_adj`,
  `SimpleGraph.instDecidableRelWheelSixGraphAdj`, `SimpleGraph.card_edgeFinset_wheelSixGraph`,
  `SimpleGraph.natCard_edgeSet_wheelSixGraph`,
  `SimpleGraph.wheelSixGraph_adj_iff_dist_hexUnitPoint`,
  `SimpleGraph.wheelSixStrictEmbeddingPlane`, `SimpleGraph.wheelSixStrictEmbeddingPlane_def`,
  `SimpleGraph.wheelSixStrictEmbeddingPlane_p_apply`,
  `SimpleGraph.isStrictUnitDistRealizable_wheelSixGraph_plane`,
  `SimpleGraph.isUnitDistRealizable_wheelSixGraph_plane`, `SimpleGraph.wheelSixColoringThree`,
  `SimpleGraph.wheelSixColoringThree_def`, `SimpleGraph.wheelSixColoringThree_apply`,
  `SimpleGraph.colorable_three_wheelSixGraph`, `SimpleGraph.chromaticNumber_wheelSixGraph`,
  `SimpleGraph.hexPrefixFinset`, `SimpleGraph.hexPrefixFinset_def`,
  `SimpleGraph.card_hexPrefixFinset`, `SimpleGraph.unitDistCount_hexPrefixFinset_zero`,
  `SimpleGraph.unitDistCount_hexPrefixFinset_one`, `SimpleGraph.unitDistCount_hexPrefixFinset_two`,
  `SimpleGraph.unitDistCount_hexPrefixFinset_three`,
  `SimpleGraph.unitDistCount_hexPrefixFinset_four`,
  `SimpleGraph.unitDistCount_hexPrefixFinset_five`, `SimpleGraph.unitDistCount_hexPrefixFinset_six`,
  `SimpleGraph.unitDistCount_hexPrefixFinset_seven`, `SimpleGraph.prismThreeEmbeddingPlane`,
  `SimpleGraph.isUnitDistRealizable_prism_three_plane`,
  `SimpleGraph.isRegularOfDegree_three_prism_three`, `SimpleGraph.natCard_edgeSet_prism_three`,
  `SimpleGraph.isEmpty_iso_prism_three_wheelSix_prefix_six`,
  `SimpleGraph.maxUnitDistances_eq_planarMaxUnitDistances`,
  `SimpleGraph.planarMaxUnitDistances_zero`, `SimpleGraph.planarMaxUnitDistances_one`,
  `SimpleGraph.planarMaxUnitDistances_two`, `SimpleGraph.planarMaxUnitDistances_three`,
  `SimpleGraph.planarMaxUnitDistances_four`, `SimpleGraph.planarMaxUnitDistances_five`,
  `SimpleGraph.planarMaxUnitDistances_six`, `SimpleGraph.planarMaxUnitDistances_seven`,
  `SimpleGraph.maxUnitDistances_of_rank_eq_two`,
  `SimpleGraph.planarMaxUnitDistances_four_lt_euclideanMaxUnitDistances_three_four`,
  `SimpleGraph.planarMaxUnitDistances_five_lt_euclideanMaxUnitDistances_three_five`.
- `thm:sud-moser-spindle-properties`: `SimpleGraph.wheelFiveGraph_free_moserSpindle`. -/

@[expose] public section

namespace SimpleGraph

/-! ### Explicit $W_5$-freeness of Moser's spindle -/

/-- Moser's spindle contains no copy of the $5$-spoked wheel graph `wheelFiveGraph` ($W_5$),
since the hub `0` of `wheelFiveGraph` has degree `5` whereas every vertex of `moserSpindle` has
degree at most `4`. -/
theorem wheelFiveGraph_free_moserSpindle : wheelFiveGraph.Free moserSpindle := by
  rintro ⟨f⟩
  have hsub : (wheelFiveGraph.neighborFinset 0).map f.toEmbedding ⊆
      moserSpindle.neighborFinset (f 0) := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact (moserSpindle.mem_neighborFinset (f 0) (f u)).mpr
      (f.toHom.map_adj ((wheelFiveGraph.mem_neighborFinset 0 u).mp hu))
  have hdeg : 5 ≤ moserSpindle.degree (f 0) := by
    calc 5 = ((wheelFiveGraph.neighborFinset 0).map f.toEmbedding).card := by
          rw [Finset.card_map, wheelFiveGraph.card_neighborFinset_eq_degree,
            degree_wheelFiveGraph_zero]
      _ ≤ moserSpindle.degree (f 0) :=
          (Finset.card_le_card hsub).trans (moserSpindle.card_neighborFinset_eq_degree (f 0)).le
  exact absurd (hdeg.trans (degree_moserSpindle_le_four (f 0))) (by decide)

/-! ### Induced neighborhood bounds and small-order combinatorial upper bounds -/

section CombinatorialUpperBounds

private lemma card_edgeFinset_erase {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.edgeFinset.card =
      G.degree v + (G.induce (Finset.univ.erase v : Set V)).edgeFinset.card := by
  have hpart : G.edgeFinset = G.incidenceFinset v ∪
      {e ∈ G.edgeFinset | e.toFinset ⊆ Finset.univ.erase v} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_union, incidenceFinset_eq_filter, Finset.mem_filter, Sym2.mem_iff,
      Finset.subset_iff, Sym2.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hv : v = a ∨ v = b
    · exact ⟨fun h ↦ Or.inl ⟨h, hv⟩, fun h ↦ h.elim And.left And.left⟩
    · refine ⟨fun h ↦ Or.inr ⟨h, fun x hx hxv ↦ hv ?_⟩, fun h ↦ h.elim And.left And.left⟩
      rcases hx with rfl | rfl <;> [exact Or.inl hxv.symm; exact Or.inr hxv.symm]
  have hdisj : Disjoint (G.incidenceFinset v)
      {e ∈ G.edgeFinset | e.toFinset ⊆ Finset.univ.erase v} := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [incidenceFinset_eq_filter, Finset.mem_filter] at he1; rw [Finset.mem_filter] at he2
    exact (Finset.mem_erase.mp (he2.2 (Sym2.mem_toFinset.mpr he1.2))).1 rfl
  rw [hpart, Finset.card_union_of_disjoint hdisj, G.card_incidenceFinset_eq_degree,
    G.card_filter_edgeFinset_toFinset_subset]

private lemma degree_induce_neighborFinset_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G) (v : V)
    (u : (G.neighborFinset v : Set V)) :
    (G.induce (G.neighborFinset v : Set V)).degree u ≤ 2 := by
  classical
  have hu_mem : (u : V) ∈ G.neighborFinset v := u.2
  have hv_ne : v ≠ u.1 := ((G.mem_neighborFinset v u.1).mp hu_mem).ne
  have hbij : ((G.induce (G.neighborFinset v : Set V)).neighborFinset u).card =
      (G.neighborFinset v ∩ G.neighborFinset u.1).card :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ Finset.mem_inter.mpr ⟨x.2, (G.mem_neighborFinset u.1 x.1).mpr
        (((G.induce (G.neighborFinset v : Set V)).mem_neighborFinset u x).mp hx)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_inter.mp hy).1⟩,
        ((G.induce (G.neighborFinset v : Set V)).mem_neighborFinset u _).mpr
          ((G.mem_neighborFinset u.1 y).mp (Finset.mem_inter.mp hy).2), rfl⟩)
  rw [← card_neighborFinset_eq_degree, hbij]
  exact (completeBipartiteGraph_two_free_iff (by norm_num : 1 ≤ 3)).mp hk23 hv_ne

private lemma card_inter_neighborFinset_induce_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G) (v : V)
    {u w : (G.neighborFinset v : Set V)} (huw : u ≠ w) :
    ((G.induce (G.neighborFinset v : Set V)).neighborFinset u ∩
      (G.induce (G.neighborFinset v : Set V)).neighborFinset w).card ≤ 1 := by
  have hcn := (completeBipartiteGraph_two_free_iff (by norm_num : 1 ≤ 3)).mp hk23
    (Subtype.coe_ne_coe.mpr huw)
  let emb : (G.neighborFinset v : Set V) ↪ V := Function.Embedding.subtype _
  let S := ((G.induce (G.neighborFinset v : Set V)).neighborFinset u ∩
    (G.induce (G.neighborFinset v : Set V)).neighborFinset w).map emb
  have hv_not : v ∉ S := fun hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨z, _, hzv⟩
    have hz_mem : (z : V) ∈ G.neighborFinset v := z.2
    rw [show (z : V) = v from hzv] at hz_mem
    exact G.notMem_neighborFinset_self v hz_mem
  have hsub : insert v S ⊆ G.neighborFinset u.1 ∩ G.neighborFinset w.1 := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with hxv | hxS
    · rw [hxv, Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
      have hu_mem : (u : V) ∈ G.neighborFinset v := u.2
      have hw_mem : (w : V) ∈ G.neighborFinset v := w.2
      exact ⟨((G.mem_neighborFinset v u.1).mp hu_mem).symm,
        ((G.mem_neighborFinset v w.1).mp hw_mem).symm⟩
    · rcases Finset.mem_map.mp hxS with ⟨z, hz, rfl⟩
      rcases Finset.mem_inter.mp hz with ⟨hzu, hzw⟩
      rw [Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset]
      exact ⟨((G.induce (G.neighborFinset v : Set V)).mem_neighborFinset u z).mp hzu,
        ((G.induce (G.neighborFinset v : Set V)).mem_neighborFinset w z).mp hzw⟩
  have hle := (Finset.card_le_card hsub).trans hcn
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_map] at hle; omega

private lemma cliqueFree_three_induce_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hk4 : G.CliqueFree 4) (v : V) :
    (G.induce (G.neighborFinset v : Set V)).CliqueFree 3 := by
  classical
  intro s hs
  let emb : (G.neighborFinset v : Set V) ↪ V := Function.Embedding.subtype _
  have hv_not : v ∉ s.map emb := fun hv ↦ by
    rcases Finset.mem_map.mp hv with ⟨z, _, hzv⟩
    have hz_mem : (z : V) ∈ G.neighborFinset v := z.2
    rw [show (z : V) = v from hzv] at hz_mem
    exact G.notMem_neighborFinset_self v hz_mem
  refine hk4 (insert v (s.map emb)) ⟨?_, ?_⟩
  · rw [Finset.coe_insert, isClique_insert_of_notMem (by simpa using hv_not)]
    refine ⟨fun a ha b hb hab ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp ha) with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hb) with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun h ↦ hab (congrArg emb h))
    · rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨z, _, rfl⟩
      have hz_mem : (z : V) ∈ G.neighborFinset v := z.2
      exact (G.mem_neighborFinset v z.1).mp hz_mem
  · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hs.2]

private lemma not_five_cycle_induce_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hw5 : wheelFiveGraph.Free G) (v : V)
    (σ : Fin 5 ↪ (G.neighborFinset v : Set V)) :
    ¬ ((G.induce (G.neighborFinset v : Set V)).Adj (σ 0) (σ 1) ∧
       (G.induce (G.neighborFinset v : Set V)).Adj (σ 1) (σ 2) ∧
       (G.induce (G.neighborFinset v : Set V)).Adj (σ 2) (σ 3) ∧
       (G.induce (G.neighborFinset v : Set V)).Adj (σ 3) (σ 4) ∧
       (G.induce (G.neighborFinset v : Set V)).Adj (σ 4) (σ 0)) := fun h ↦ by
  rcases h with ⟨h01, h12, h23, h34, h40⟩
  let f_fun : Fin 6 → V := ![v, (σ 0).1, (σ 1).1, (σ 2).1, (σ 3).1, (σ 4).1]
  have hv_adj : ∀ i : Fin 5, G.Adj v (σ i).1 := fun i ↦ by
    have hi : ((σ i) : V) ∈ G.neighborFinset v := (σ i).2
    exact (G.mem_neighborFinset v (σ i).1).mp hi
  have hv_ne : ∀ i : Fin 5, v ≠ (σ i).1 := fun i ↦ (hv_adj i).ne
  have hσ_ne : ∀ {i j : Fin 5}, i ≠ j → (σ i).1 ≠ (σ j).1 := fun hij h ↦
    hij (σ.injective (Subtype.ext h))
  have hf_inj : Function.Injective f_fun := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    all_goals try rfl
    all_goals dsimp [f_fun] at hab
    all_goals first
      | exact absurd hab (hv_ne _)
      | exact absurd hab.symm (hv_ne _)
      | exact absurd hab (hσ_ne (by decide))
  refine hw5 ⟨{
    toHom := {
      toFun := f_fun
      map_rel' := fun {a b} hadj ↦ by
        rw [wheelFiveGraph_adj] at hadj
        fin_cases a <;> fin_cases b
        all_goals first
          | exact absurd hadj (by decide)
          | exact hv_adj _ | exact (hv_adj _).symm | exact h01 | exact h01.symm
          | exact h12 | exact h12.symm | exact h23 | exact h23.symm
          | exact h34 | exact h34.symm | exact h40 | exact h40.symm }
    injective' := hf_inj }⟩

private lemma fin_four_card_edgeFinset_le_three (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin 4, H.degree u ≤ 2)
    (hcn : ∀ u w : Fin 4, u ≠ w → (H.neighborFinset u ∩ H.neighborFinset w).card ≤ 1) :
    H.edgeFinset.card ≤ 3 := by
  by_contra! h4
  have hsum : ∑ u : Fin 4, H.degree u = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hreg : ∀ u : Fin 4, H.degree u = 2 := fun u ↦ by
    by_contra hne
    have hlt_sum : ∑ v : Fin 4, H.degree v < ∑ _v : Fin 4, 2 :=
      Finset.sum_lt_sum (fun v _ ↦ hdeg v) ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hdeg u) hne⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum; omega
  obtain ⟨a, b, hab, hN0⟩ := Finset.card_eq_two.mp
    ((H.card_neighborFinset_eq_degree 0).trans (hreg 0))
  have h0a : H.Adj 0 a := (H.mem_neighborFinset 0 a).mp (hN0 ▸ Finset.mem_insert_self a {b})
  have h0b : H.Adj 0 b := (H.mem_neighborFinset 0 b).mp
    (hN0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have h3_eq : ({0, a, b} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hab]; simp [h0a.ne, h0b.ne]
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, a, b} : Finset (Fin 4)).card < Finset.univ.card by simp [h3_eq])
  have hc0 : c ≠ 0 := fun h ↦ hc_not (by simp [h])
  have huniv : insert c ({0, a, b} : Finset (Fin 4)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_insert_of_notMem hc_not, h3_eq]; rfl)
  have hNc_sub : H.neighborFinset c ⊆ {a, b} := fun x hx ↦ by
    have hcx : H.Adj c x := (H.mem_neighborFinset c x).mp hx
    have hx_mem : x ∈ insert c ({0, a, b} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem ⊢
    rcases hx_mem with rfl | rfl | rfl | rfl
    · exact absurd rfl hcx.ne
    · have hcN0 : c ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 c).mpr hcx.symm
      rw [hN0] at hcN0; simp only [Finset.mem_insert, Finset.mem_singleton] at hcN0
      exact absurd (Finset.mem_insert_of_mem (by simpa using hcN0)) hc_not
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hNc : H.neighborFinset c = {a, b} := Finset.eq_of_subset_of_card_le hNc_sub
    (by rw [H.card_neighborFinset_eq_degree, hreg c, Finset.card_pair hab])
  have hinter : (H.neighborFinset 0 ∩ H.neighborFinset c).card = 2 := by
    rw [hN0, hNc, Finset.inter_self, Finset.card_pair hab]
  have hle1 := hcn 0 c hc0.symm; omega

private lemma fin_five_card_edgeFinset_le_four (H : SimpleGraph (Fin 5)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin 5, H.degree u ≤ 2) (hk3 : H.CliqueFree 3)
    (hcn : ∀ u w : Fin 5, u ≠ w → (H.neighborFinset u ∩ H.neighborFinset w).card ≤ 1)
    (hc5 : ∀ σ : Fin 5 ↪ Fin 5, ¬ (H.Adj (σ 0) (σ 1) ∧ H.Adj (σ 1) (σ 2) ∧
      H.Adj (σ 2) (σ 3) ∧ H.Adj (σ 3) (σ 4) ∧ H.Adj (σ 4) (σ 0))) :
    H.edgeFinset.card ≤ 4 := by
  by_contra! h5
  have hsum : ∑ u : Fin 5, H.degree u = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hreg : ∀ u : Fin 5, H.degree u = 2 := fun u ↦ by
    by_contra hne
    have hlt_sum : ∑ v : Fin 5, H.degree v < ∑ _v : Fin 5, 2 :=
      Finset.sum_lt_sum (fun v _ ↦ hdeg v) ⟨u, Finset.mem_univ u, lt_of_le_of_ne (hdeg u) hne⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum; omega
  obtain ⟨a, d, had, hN0⟩ := Finset.card_eq_two.mp
    ((H.card_neighborFinset_eq_degree 0).trans (hreg 0))
  have h0a : H.Adj 0 a := (H.mem_neighborFinset 0 a).mp (hN0 ▸ Finset.mem_insert_self a {d})
  have h0d : H.Adj 0 d := (H.mem_neighborFinset 0 d).mp
    (hN0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
  have ha0 : a ≠ 0 := h0a.ne.symm
  have hd0 : d ≠ 0 := h0d.ne.symm
  have had_nadj : ¬ H.Adj a d := fun hadj ↦ hk3 {0, a, d} ⟨by
    simp only [Finset.coe_insert, Finset.coe_singleton, isClique_insert, isClique_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
    exact ⟨fun x hx _ ↦ hx ▸ hadj, fun x hx _ ↦ by rcases hx with rfl | rfl; exacts [h0a, h0d]⟩,
    by rw [Finset.card_insert_of_notMem, Finset.card_pair had]; simp [ha0.symm, hd0.symm]⟩
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset a 0).mpr h0a.symm),
      H.card_neighborFinset_eq_degree, hreg a])
  have hb_mem : b ∈ (H.neighborFinset a).erase 0 := hb_eq ▸ Finset.mem_singleton_self b
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb_mem).1
  have hab : H.Adj a b := (H.mem_neighborFinset a b).mp (Finset.mem_erase.mp hb_mem).2
  have hba_ne : b ≠ a := hab.ne.symm
  have hbd_ne : b ≠ d := fun h ↦ had_nadj (h ▸ hab)
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset d 0).mpr h0d.symm),
      H.card_neighborFinset_eq_degree, hreg d])
  have hc_mem : c ∈ (H.neighborFinset d).erase 0 := hc_eq ▸ Finset.mem_singleton_self c
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc_mem).1
  have hdc : H.Adj d c := (H.mem_neighborFinset d c).mp (Finset.mem_erase.mp hc_mem).2
  have hcd_ne : c ≠ d := hdc.ne.symm
  have hca_ne : c ≠ a := fun h ↦ had_nadj (h ▸ hdc).symm
  have hbc : b ≠ c := fun heq ↦ by
    have hsub_cn : ({a, d} : Finset (Fin 5)) ⊆ H.neighborFinset 0 ∩ H.neighborFinset b := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_inter, H.mem_neighborFinset, H.mem_neighborFinset]
      rcases hx with rfl | rfl; exacts [⟨h0a, hab.symm⟩, ⟨h0d, heq ▸ hdc.symm⟩]
    have hle1 := (Finset.card_le_card hsub_cn).trans (hcn 0 b hb0.symm)
    rw [Finset.card_pair had] at hle1; omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm),
      H.card_neighborFinset_eq_degree, hreg b])
  have hy_mem : y ∈ (H.neighborFinset b).erase a := hy_eq ▸ Finset.mem_singleton_self y
  have hya : y ≠ a := (Finset.mem_erase.mp hy_mem).1
  have hby : H.Adj b y := (H.mem_neighborFinset b y).mp (Finset.mem_erase.mp hy_mem).2
  have h5_eq : ({0, a, b, c, d} : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
    · simp [hbc, hbd_ne]
    · simp [hba_ne.symm, hca_ne.symm, had]
    · simp [ha0.symm, hb0.symm, hc0.symm, hd0.symm]
  have hy5 : y ∈ ({0, a, b, c, d} : Finset (Fin 5)) :=
    (Finset.eq_univ_of_card _ h5_eq) ▸ Finset.mem_univ y
  have hyc : y = c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy5
    rcases hy5 with hy0 | hya' | hyb' | hyc' | hyd'
    · have : b ∈ H.neighborFinset 0 := (H.mem_neighborFinset 0 b).mpr (hy0 ▸ hby).symm
      rw [hN0] at this; simp [hba_ne, hbd_ne] at this
    · exact absurd hya' hya
    · exact absurd hyb' hby.ne.symm
    · exact hyc'
    · have : b ∈ (H.neighborFinset d).erase 0 :=
        Finset.mem_erase.mpr ⟨hb0, (H.mem_neighborFinset d b).mpr (hyd' ▸ hby).symm⟩
      rw [hc_eq, Finset.mem_singleton] at this; exact absurd this hbc
  let σ : Fin 5 ↪ Fin 5 := ⟨![0, a, b, c, d], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [ha0.symm, hb0.symm, hc0.symm, hd0.symm,
        hba_ne.symm, hca_ne.symm, had.symm, Ne.symm hbc, hbd_ne.symm, hcd_ne.symm]⟩
  have hbc_adj : H.Adj b c := hyc ▸ hby
  exact hc5 σ ⟨h0a, hab, hbc_adj, hdc.symm, h0d.symm⟩

private lemma comap_card_inter_neighborFinset_le_one {V W : Type*} [Fintype V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G) (v : V)
    (eqv : W ≃ (G.neighborFinset v : Set V)) {u w : W} (huw : u ≠ w) :
    (((G.induce (G.neighborFinset v : Set V)).comap eqv).neighborFinset u ∩
      ((G.induce (G.neighborFinset v : Set V)).comap eqv).neighborFinset w).card ≤ 1 := by
  classical
  let H := (G.induce (G.neighborFinset v : Set V)).comap eqv
  have hsub : (H.neighborFinset u ∩ H.neighborFinset w).map eqv.toEmbedding ⊆
      (G.induce (G.neighborFinset v : Set V)).neighborFinset (eqv u) ∩
        (G.induce (G.neighborFinset v : Set V)).neighborFinset (eqv w) := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨z, hz, rfl⟩
    rcases Finset.mem_inter.mp hz with ⟨hzu, hzw⟩
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact ⟨(H.mem_neighborFinset u z).mp hzu, (H.mem_neighborFinset w z).mp hzw⟩
  rw [← Finset.card_map eqv.toEmbedding]
  exact (Finset.card_le_card hsub).trans
    (card_inter_neighborFinset_induce_le_one hk23 v (eqv.injective.ne huw))

/-- In any $K_{2,3}$-free finite simple graph `G`, the subgraph induced on the neighborhood of a
vertex `v` of degree `4` has at most `3` edges. -/
theorem card_edgeFinset_induce_neighborFinset_le_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G) {v : V} (hv : G.degree v = 4) :
    (G.induce (G.neighborFinset v : Set V)).edgeFinset.card ≤ 3 := by
  have hcard : Fintype.card (G.neighborFinset v : Set V) = 4 :=
    (Fintype.card_coe _).trans ((G.card_neighborFinset_eq_degree v).trans hv)
  let eqv : Fin 4 ≃ (G.neighborFinset v : Set V) := (Fintype.equivFinOfCardEq hcard).symm
  let iso : (G.induce (G.neighborFinset v : Set V)).comap eqv ≃g
    G.induce (G.neighborFinset v : Set V) := ⟨eqv, Iff.rfl⟩
  rw [← iso.card_edgeFinset_eq]
  exact fin_four_card_edgeFinset_le_three _
    (fun u ↦ (iso.degree_eq u).symm.trans_le (degree_induce_neighborFinset_le_two hk23 v (iso u)))
    (fun _ _ ↦ comap_card_inter_neighborFinset_le_one hk23 v eqv)

/-- In any $\{K_4, K_{2,3}, W_5\}$-free finite simple graph `G`, the subgraph induced on the
neighborhood of a vertex `v` of degree `5` has at most `4` edges. -/
theorem card_edgeFinset_induce_neighborFinset_le_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hk4 : G.CliqueFree 4) (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G)
    (hw5 : wheelFiveGraph.Free G) {v : V} (hv : G.degree v = 5) :
    (G.induce (G.neighborFinset v : Set V)).edgeFinset.card ≤ 4 := by
  have hcard : Fintype.card (G.neighborFinset v : Set V) = 5 :=
    (Fintype.card_coe _).trans ((G.card_neighborFinset_eq_degree v).trans hv)
  let eqv : Fin 5 ≃ (G.neighborFinset v : Set V) := (Fintype.equivFinOfCardEq hcard).symm
  let iso : (G.induce (G.neighborFinset v : Set V)).comap eqv ≃g
    G.induce (G.neighborFinset v : Set V) := ⟨eqv, Iff.rfl⟩
  rw [← iso.card_edgeFinset_eq]
  exact fin_five_card_edgeFinset_le_four _
    (fun u ↦ (iso.degree_eq u).symm.trans_le (degree_induce_neighborFinset_le_two hk23 v (iso u)))
    ((cliqueFree_three_induce_neighborFinset hk4 v).comap ⟨iso.toEmbedding.toCopy⟩)
    (fun _ _ ↦ comap_card_inter_neighborFinset_le_one hk23 v eqv)
    (fun σ ↦ not_five_cycle_induce_neighborFinset hw5 v (σ.trans eqv.toEmbedding))

/-- Every $K_4$-free simple graph on `4` vertices has at most `5` edges. -/
theorem card_edgeFinset_le_five_of_card_eq_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 4)
    (hk4 : G.CliqueFree 4) : G.edgeFinset.card ≤ 5 := by
  classical
  by_contra! hlt
  have htop : (⊤ : SimpleGraph V).edgeFinset.card = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two, hV]; decide
  have heq : G = ⊤ := edgeFinset_inj.mp
    (Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) (by omega))
  subst heq
  exact hk4 Finset.univ ⟨by simp, by simpa using hV⟩

/-- Every $K_{2,3}$-free simple graph on `5` vertices has at most `7` edges (sharpening the
$\{K_4, K_{2,3}\}$-free hypothesis on `5` vertices). -/
theorem card_edgeFinset_le_seven_of_card_eq_five {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 5)
    (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G) :
    G.edgeFinset.card ≤ 7 := by
  classical
  by_contra! hlt
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hex4 : ∃ v₀ : V, 4 ≤ G.degree v₀ := by
    by_contra! hlt4
    have hsum_le : ∑ v : V, G.degree v ≤ ∑ _v : V, 3 :=
      Finset.sum_le_sum fun v _ ↦ Nat.le_of_lt_succ (hlt4 v)
    simp only [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at hsum_le; omega
  obtain ⟨v₀, hv₀_ge⟩ := hex4
  have hv₀_lt : G.degree v₀ < 5 := hV ▸ G.degree_lt_card_verts v₀
  have hv₀ : G.degree v₀ = 4 := by omega
  have hN_eq : G.neighborFinset v₀ = Finset.univ.erase v₀ :=
    (G.neighborFinset_eq_erase_univ v₀).mpr ((G.degree_eq_card_sub_one v₀).mp (by omega))
  have hpart := card_edgeFinset_erase G v₀
  rw [← hN_eq, hv₀] at hpart
  have hnhd := card_edgeFinset_induce_neighborFinset_le_three hk23 hv₀; omega

/-- Every $\{K_4, K_{2,3}, W_5\}$-free simple graph on `6` vertices has at most `9` edges. -/
theorem card_edgeFinset_le_nine_of_card_eq_six {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 6)
    (hk4 : G.CliqueFree 4) (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G)
    (hw5 : wheelFiveGraph.Free G) : G.edgeFinset.card ≤ 9 := by
  classical
  by_contra! hlt
  by_cases hex3 : ∃ w : V, G.degree w ≤ 2
  · obtain ⟨w, hw2⟩ := hex3
    have hS : Fintype.card (Finset.univ.erase w : Set V) = 5 :=
      (Fintype.card_coe (Finset.univ.erase w)).trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hV])
    let emb : G.induce (Finset.univ.erase w : Set V) ↪g G :=
      Embedding.induce (Finset.univ.erase w : Set V)
    have h5 := card_edgeFinset_le_seven_of_card_eq_five hS (fun ⟨f⟩ ↦ hk23 ⟨emb.toCopy.comp f⟩)
    have hpart := card_edgeFinset_erase G w; omega
  · push Not at hex3
    by_cases hex5 : ∃ v₀ : V, G.degree v₀ = 5
    · obtain ⟨v₀, hv₀⟩ := hex5
      have hN_eq : G.neighborFinset v₀ = Finset.univ.erase v₀ :=
        (G.neighborFinset_eq_erase_univ v₀).mpr ((G.degree_eq_card_sub_one v₀).mp (by omega))
      have hpart := card_edgeFinset_erase G v₀; rw [← hN_eq, hv₀] at hpart
      have hnhd := card_edgeFinset_induce_neighborFinset_le_four hk4 hk23 hw5 hv₀; omega
    · push Not at hex5
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hex4 : ∃ v₀ : V, G.degree v₀ = 4 := by
        by_contra! hne4
        have hsum_le : ∑ v : V, G.degree v ≤ ∑ _v : V, 3 := Finset.sum_le_sum fun v _ ↦ by
          have := hV ▸ G.degree_lt_card_verts v; have := hex5 v; have := hne4 v; omega
        simp only [Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at hsum_le; omega
      obtain ⟨v₀, hv₀⟩ := hex4
      have hcard5 : (insert v₀ (G.neighborFinset v₀)).card = 5 := by
        rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
          G.card_neighborFinset_eq_degree, hv₀]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ (insert v₀ (G.neighborFinset v₀))),
          Finset.card_univ, hV, hcard5])
      rcases Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w) with ⟨_, hw_not⟩
      have hw_ne : w ≠ v₀ := fun h ↦ hw_not (h.symm ▸ Finset.mem_insert_self v₀ _)
      have hw_nadj : w ∉ G.neighborFinset v₀ := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
      have hw_sub : G.neighborFinset w ⊆ G.neighborFinset v₀ := fun x hx ↦ by
        have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
        by_contra hx_not
        have hx_sdiff : x ∈ Finset.univ \ insert v₀ (G.neighborFinset v₀) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hins ↦ by
            rcases Finset.mem_insert.mp hins with hxv₀ | hxN
            · exact hw_nadj ((G.mem_neighborFinset v₀ w).mpr (hxv₀ ▸ hwx).symm)
            · exact hx_not hxN⟩
        rw [hw_eq, Finset.mem_singleton] at hx_sdiff; exact hwx.ne hx_sdiff.symm
      have hcn := (completeBipartiteGraph_two_free_iff (by norm_num : 1 ≤ 3)).mp hk23 hw_ne
      rw [Finset.inter_eq_left.mpr hw_sub, G.card_neighborFinset_eq_degree] at hcn
      have hw3 := hex3 w; omega

/-- Every $\{K_4, K_{2,3}, W_5\}$-free simple graph on `7` vertices has at most `12` edges. -/
theorem card_edgeFinset_le_twelve_of_card_eq_seven {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hV : Fintype.card V = 7)
    (hk4 : G.CliqueFree 4) (hk23 : (completeBipartiteGraph (Fin 2) (Fin 3)).Free G)
    (hw5 : wheelFiveGraph.Free G) : G.edgeFinset.card ≤ 12 := by
  classical
  by_contra! hlt
  have hdeg_ge4 : ∀ v : V, 4 ≤ G.degree v := fun v ↦ by
    by_contra! hlt4
    have hS : Fintype.card (Finset.univ.erase v : Set V) = 6 :=
      (Fintype.card_coe (Finset.univ.erase v)).trans
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hV])
    let emb : G.induce (Finset.univ.erase v : Set V) ↪g G :=
      Embedding.induce (Finset.univ.erase v : Set V)
    have hG'_le := card_edgeFinset_le_nine_of_card_eq_six hS (hk4.comap ⟨emb.toCopy⟩)
      (fun ⟨f⟩ ↦ hk23 ⟨emb.toCopy.comp f⟩) (fun ⟨f⟩ ↦ hw5 ⟨emb.toCopy.comp f⟩)
    have hpart := card_edgeFinset_erase G v; omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcn := (completeBipartiteGraph_two_free_iff (by norm_num : 1 ≤ 3)).mp hk23
  by_cases huniv : G.degree v₀ = 6
  · have hN_eq : G.neighborFinset v₀ = Finset.univ.erase v₀ :=
      (G.neighborFinset_eq_erase_univ v₀).mpr ((G.degree_eq_card_sub_one v₀).mp (by omega))
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by
      rw [G.card_neighborFinset_eq_degree, huniv]; positivity)
    have huv₀ : u ≠ v₀ := (Finset.mem_erase.mp (hN_eq ▸ hu_mem)).1
    have hsub_u : (G.neighborFinset u).erase v₀ ⊆
        G.neighborFinset v₀ ∩ G.neighborFinset u := fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxv₀, hxu⟩
      exact Finset.mem_inter.mpr ⟨hN_eq ▸ Finset.mem_erase.mpr ⟨hxv₀, Finset.mem_univ x⟩, hxu⟩
    have hv₀_mem_u : v₀ ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v₀).mpr ((G.mem_neighborFinset v₀ u).mp hu_mem).symm
    have hle := (Finset.card_le_card hsub_u).trans (hcn huv₀.symm)
    rw [Finset.card_erase_of_mem hv₀_mem_u, G.card_neighborFinset_eq_degree] at hle
    have := hdeg_ge4 u; omega
  · have hv₀_le5 : G.degree v₀ ≤ 5 := by have := hV ▸ G.degree_lt_card_verts v₀; omega
    have hcard_ins : (insert v₀ (G.neighborFinset v₀)).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        G.card_neighborFinset_eq_degree, Finset.card_univ, hV]; omega
    obtain ⟨w, _, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ins
    have hw_ne : w ≠ v₀ := fun h ↦ hw_not (h.symm ▸ Finset.mem_insert_self v₀ _)
    have hw_nadj : w ∉ G.neighborFinset v₀ := fun h ↦ hw_not (Finset.mem_insert_of_mem h)
    let R : Finset V := Finset.univ \ insert w (insert v₀ (G.neighborFinset v₀))
    have hR_le1 : R.card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hV,
        Finset.card_insert_of_notMem hw_not,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
        G.card_neighborFinset_eq_degree]
      have := hdeg_ge4 v₀; omega
    have hw_sub : G.neighborFinset w ⊆
        (G.neighborFinset v₀ ∩ G.neighborFinset w) ∪ R := fun x hx ↦ by
      have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp hx
      by_cases hx_ins : x ∈ insert w (insert v₀ (G.neighborFinset v₀))
      · rcases Finset.mem_insert.mp hx_ins with hxw | hx_ins2
        · exact absurd hxw.symm hwx.ne
        · rcases Finset.mem_insert.mp hx_ins2 with hxv₀ | hxN
          · exact absurd ((G.mem_neighborFinset v₀ w).mpr (hxv₀ ▸ hwx).symm) hw_nadj
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxN, hx⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_ins⟩)
    have hw_card : G.degree w ≤ (G.neighborFinset v₀ ∩ G.neighborFinset w).card + R.card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hw_sub).trans (Finset.card_union_le _ _)
    have := hcn hw_ne.symm; have := hdeg_ge4 w; omega

end CombinatorialUpperBounds

/-! ### Centered-hexagonal planar configuration, $W_6$, and the planar $3$-prism -/

section CenteredHexagonAndPrism

/-- Seven-point centered regular hexagonal configuration in `EuclideanSpace ℝ (Fin 2)`:
`0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1/2, √3/2)`, `3 ↦ (-1/2, √3/2)`, `4 ↦ (-1, 0)`,
`5 ↦ (-1/2, -√3/2)`, and `6 ↦ (1/2, -√3/2)`. -/
noncomputable def hexUnitPoint : Fin 7 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2],
    WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2], WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]]

/-- Definitional expansion of `SimpleGraph.hexUnitPoint`. -/
theorem hexUnitPoint_def :
    hexUnitPoint = ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2], WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2],
      WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2],
      WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2]] := rfl

/-- Center vertex `0` of the planar centered hexagon lies at `(0, 0)`. -/
@[simp, grind =] theorem hexUnitPoint_zero : hexUnitPoint 0 = WithLp.toLp 2 ![0, 0] := rfl

/-- Rim vertex `1` of the planar centered hexagon lies at `(1, 0)`. -/
@[simp, grind =] theorem hexUnitPoint_one : hexUnitPoint 1 = WithLp.toLp 2 ![1, 0] := rfl

/-- Rim vertex `2` of the planar centered hexagon lies at `(1 / 2, √3 / 2)`. -/
@[simp, grind =] theorem hexUnitPoint_two :
    hexUnitPoint 2 = WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2] := rfl

/-- Rim vertex `3` of the planar centered hexagon lies at `(-1 / 2, √3 / 2)`. -/
@[simp, grind =] theorem hexUnitPoint_three :
    hexUnitPoint 3 = WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2] := rfl

/-- Rim vertex `4` of the planar centered hexagon lies at `(-1, 0)`. -/
@[simp, grind =] theorem hexUnitPoint_four : hexUnitPoint 4 = WithLp.toLp 2 ![-1, 0] := rfl

/-- Rim vertex `5` of the planar centered hexagon lies at `(-1 / 2, -√3 / 2)`. -/
@[simp, grind =] theorem hexUnitPoint_five :
    hexUnitPoint 5 = WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2] := rfl

/-- Rim vertex `6` of the planar centered hexagon lies at `(1 / 2, -√3 / 2)`. -/
@[simp, grind =] theorem hexUnitPoint_six :
    hexUnitPoint 6 = WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 2] := rfl

/-- The $6$-spoked wheel graph $W_6 = K_1 + C_6$ on `Fin 7`, with hub `0` adjacent to all six rim
vertices `1..6` and rim $6$-cycle `1 - 2 - 3 - 4 - 5 - 6 - 1`. -/
def wheelSixGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(6, 1)
  symm.symm u v h := by revert u v h; decide
  loopless.irrefl u h := by revert u h; decide

/-- Definitional expansion of `SimpleGraph.wheelSixGraph`. -/
theorem wheelSixGraph_def :
    wheelSixGraph = SimpleGraph.mk
      (fun u v : Fin 7 ↦
        (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
          s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
          s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(6, 1))
      ⟨fun u v h ↦ by revert u v h; decide⟩
      ⟨fun u h ↦ by revert u h; decide⟩ := rfl

/-- Adjacency characterization in the $6$-spoked wheel graph `SimpleGraph.wheelSixGraph`. -/
@[simp, grind =] theorem wheelSixGraph_adj {u v : Fin 7} :
    wheelSixGraph.Adj u v ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
        s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
        s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(6, 1) := Iff.rfl

/-- Canonical decidable adjacency instance on `SimpleGraph.wheelSixGraph`. -/
instance instDecidableRelWheelSixGraphAdj : DecidableRel wheelSixGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) ∨
      s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) ∨ s(u, v) = s(3, 4) ∨
      s(u, v) = s(4, 5) ∨ s(u, v) = s(5, 6) ∨ s(u, v) = s(6, 1)))

/-- The $6$-spoked wheel graph `wheelSixGraph` has `12` edges. -/
@[simp, grind =] theorem card_edgeFinset_wheelSixGraph :
    wheelSixGraph.edgeFinset.card = 12 := by decide

/-- `Nat.card` of the edge set of `wheelSixGraph` equals `12`. -/
theorem natCard_edgeSet_wheelSixGraph : Nat.card wheelSixGraph.edgeSet = 12 := by
  rw [Nat.card_eq_fintype_card, wheelSixGraph.card_edgeSet, card_edgeFinset_wheelSixGraph]

private lemma dist_sq_hexUnitPoint {i j : Fin 7} (hij : i ≠ j) :
    Dist.dist (hexUnitPoint i) (hexUnitPoint j) ^ 2 =
      if wheelSixGraph.Adj i j then 1
      else if s(i, j) = s(1, 4) ∨ s(i, j) = s(2, 5) ∨ s(i, j) = s(3, 6) then 4
      else 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hdist_sq : ∀ a₁ b₁ a₂ b₂ : ℝ,
      Dist.dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![a₂, b₂]) ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := fun _ _ _ _ ↦ by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals
    simp only [Fin.reduceFinMk, Fin.isValue, hexUnitPoint_zero, hexUnitPoint_one,
      hexUnitPoint_two, hexUnitPoint_three, hexUnitPoint_four, hexUnitPoint_five,
      hexUnitPoint_six, hdist_sq]
    first
    | (rw [ite_eq_left (by decide)]; nlinarith [h3])
    | (rw [ite_eq_right (by decide), ite_eq_left (by decide)]; nlinarith [h3])
    | (rw [ite_eq_right (by decide), ite_eq_right (by decide)]; nlinarith [h3])

/-- The seven centered-hexagonal points `hexUnitPoint 0, ..., hexUnitPoint 6` are pairwise
distinct. -/
theorem hexUnitPoint_injective : Function.Injective hexUnitPoint := fun i j hij ↦ by
  by_contra hne
  have hsq := dist_sq_hexUnitPoint hne
  rw [hij, _root_.dist_self, zero_pow (by positivity)] at hsq
  split_ifs at hsq <;> norm_num at hsq

/-- Exact unit-distance characterization of `hexUnitPoint`: two vertices `i, j : Fin 7` are
adjacent in `wheelSixGraph` iff `hexUnitPoint i` and `hexUnitPoint j` lie at Euclidean distance
`1`. -/
theorem wheelSixGraph_adj_iff_dist_hexUnitPoint (i j : Fin 7) :
    wheelSixGraph.Adj i j ↔ Dist.dist (hexUnitPoint i) (hexUnitPoint j) = 1 := by
  by_cases hij : i = j
  · subst hij; simp [_root_.dist_self]
  · have hd : Dist.dist (hexUnitPoint i) (hexUnitPoint j) = 1 ↔
        Dist.dist (hexUnitPoint i) (hexUnitPoint j) ^ 2 = 1 :=
      ⟨fun h ↦ by rw [h, one_pow],
       fun h ↦ by nlinarith [_root_.dist_nonneg (x := hexUnitPoint i) (y := hexUnitPoint j)]⟩
    rw [hd, dist_sq_hexUnitPoint hij]
    split_ifs with hadj
    · exact iff_of_true hadj rfl
    · exact iff_of_false hadj (by norm_num)
    · exact iff_of_false hadj (by norm_num)

/-- Bundled strict planar unit-distance embedding of `wheelSixGraph` into
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def wheelSixStrictEmbeddingPlane :
    wheelSixGraph.StrictUnitDistEmbedding (EuclideanSpace ℝ (Fin 2)) where
  p := ⟨hexUnitPoint, hexUnitPoint_injective⟩
  adj_iff {u v} := wheelSixGraph_adj_iff_dist_hexUnitPoint u v

/-- Definitional expansion of `SimpleGraph.wheelSixStrictEmbeddingPlane`. -/
theorem wheelSixStrictEmbeddingPlane_def :
    wheelSixStrictEmbeddingPlane =
      { p := ⟨hexUnitPoint, hexUnitPoint_injective⟩
        adj_iff := fun {u v} ↦ wheelSixGraph_adj_iff_dist_hexUnitPoint u v } := rfl

/-- Vertex placement of `SimpleGraph.wheelSixStrictEmbeddingPlane` at vertex `i : Fin 7`. -/
@[simp, grind =] theorem wheelSixStrictEmbeddingPlane_p_apply (i : Fin 7) :
    wheelSixStrictEmbeddingPlane.p i = hexUnitPoint i := rfl

/-- The centered hexagon wheel `wheelSixGraph` is strictly unit-distance realizable in `ℝ²`. -/
theorem isStrictUnitDistRealizable_wheelSixGraph_plane :
    wheelSixGraph.IsStrictUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isStrictUnitDistRealizable_iff.mpr ⟨wheelSixStrictEmbeddingPlane⟩

/-- The centered hexagon wheel `wheelSixGraph` is unit-distance realizable in `ℝ²`. -/
theorem isUnitDistRealizable_wheelSixGraph_plane :
    wheelSixGraph.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) :=
  isStrictUnitDistRealizable_wheelSixGraph_plane.isUnitDistRealizable

/-- Explicit proper `3`-coloring `![0, 1, 2, 1, 2, 1, 2]` of `wheelSixGraph` (hub color `0` and
alternating colors `1, 2` around the even rim `C_6`). -/
def wheelSixColoringThree : wheelSixGraph.Coloring (Fin 3) :=
  Coloring.mk ![0, 1, 2, 1, 2, 1, 2] (by intro u v h; revert u v h; decide)

/-- Definitional expansion of `SimpleGraph.wheelSixColoringThree`. -/
theorem wheelSixColoringThree_def :
    wheelSixColoringThree =
      Coloring.mk ![0, 1, 2, 1, 2, 1, 2] (by intro u v h; revert u v h; decide) := rfl

/-- Vertex evaluation of the explicit `3`-coloring `SimpleGraph.wheelSixColoringThree`. -/
@[simp, grind =] theorem wheelSixColoringThree_apply (v : Fin 7) :
    wheelSixColoringThree v = (![0, 1, 2, 1, 2, 1, 2] : Fin 7 → Fin 3) v := rfl

/-- `wheelSixGraph` is `3`-colorable. -/
theorem colorable_three_wheelSixGraph : wheelSixGraph.Colorable 3 := ⟨wheelSixColoringThree⟩

/-- The chromatic number of `wheelSixGraph` is `3` (contrasting with `moserSpindle`, which has `11`
edges and chromatic number `4`). -/
theorem chromaticNumber_wheelSixGraph : wheelSixGraph.chromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = (2 : ℕ) + 1 from rfl, chromaticNumber_eq_iff_colorable_not_colorable]
  refine ⟨colorable_three_wheelSixGraph, fun ⟨c⟩ ↦ ?_⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : wheelSixGraph.Adj 0 1)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : wheelSixGraph.Adj 0 2)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : wheelSixGraph.Adj 1 2)
  let g : Fin 3 ↪ Fin 2 := ⟨![c 0, c 1, c 2], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hle : 3 ≤ Fintype.card (Fin 2) := by simpa using Fintype.card_le_of_embedding g
  simp at hle

/-- Prefix subset `S_n = {p_0, ..., p_{n-1}} ⊆ ℝ²` of the centered-hexagonal configuration for
`n : ℕ`. -/
noncomputable def hexPrefixFinset (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ.filter (fun i : Fin 7 ↦ i.val < n)).map ⟨hexUnitPoint, hexUnitPoint_injective⟩

/-- Definitional expansion of `SimpleGraph.hexPrefixFinset`. -/
theorem hexPrefixFinset_def (n : ℕ) :
    hexPrefixFinset n =
      (Finset.univ.filter (fun i : Fin 7 ↦ i.val < n)).map
        ⟨hexUnitPoint, hexUnitPoint_injective⟩ := rfl

/-- For every `n ≤ 7`, the prefix subset `hexPrefixFinset n` has cardinality `n`. -/
theorem card_hexPrefixFinset {n : ℕ} (hn : n ≤ 7) : (hexPrefixFinset n).card = n := by
  rw [hexPrefixFinset_def, Finset.card_map]
  have heq : (Finset.univ.filter (fun i : Fin 7 ↦ i.val < n)) =
      Finset.univ.map (Fin.castLEEmb hn) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply,
      Fin.ext_iff, Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem unitDistCount_hexPrefixFinset_eq_card_filter (n : ℕ) :
    unitDistCount (hexPrefixFinset n) =
      ({e ∈ wheelSixGraph.edgeFinset |
        e.toFinset ⊆ Finset.univ.filter (fun i : Fin 7 ↦ i.val < n)}).card := by
  classical
  let F : Finset (Fin 7) := Finset.univ.filter (fun i : Fin 7 ↦ i.val < n)
  let H := (unitDistGraph (EuclideanSpace ℝ (Fin 2))).induce (hexPrefixFinset n : Set _)
  let W := wheelSixGraph.induce (F : Set (Fin 7))
  have eiso : W ≃g H :=
    { toFun := fun x ↦ ⟨hexUnitPoint x.1,
        Finset.mem_coe.mpr (Finset.mem_map_of_mem ⟨hexUnitPoint, hexUnitPoint_injective⟩ x.2)⟩
      invFun := fun y ↦
        ⟨Classical.choose (Finset.mem_map.mp (Finset.mem_coe.mp y.2)),
          (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp y.2))).1⟩
      left_inv := fun x ↦ Subtype.ext (hexUnitPoint_injective
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_map_of_mem
          ⟨hexUnitPoint, hexUnitPoint_injective⟩ x.2))).2)
      right_inv := fun y ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_map.mp (Finset.mem_coe.mp y.2))).2
      map_rel_iff' := fun {x₁ x₂} ↦
        ((wheelSixGraph_adj_iff_dist_hexUnitPoint x₁.1 x₂.1).trans unitDistGraph_adj.symm).symm }
  rw [unitDistCount_eq_card_edgeFinset, ← eiso.card_edgeFinset_eq,
    ← wheelSixGraph.card_filter_edgeFinset_toFinset_subset F]

/-- `hexPrefixFinset 0` determines `0` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_zero :
    unitDistCount (hexPrefixFinset 0) = 0 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 1` determines `0` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_one :
    unitDistCount (hexPrefixFinset 1) = 0 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 2` (unit segment) determines `1` unit distance. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_two :
    unitDistCount (hexPrefixFinset 2) = 1 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 3` (unit equilateral triangle) determines `3` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_three :
    unitDistCount (hexPrefixFinset 3) = 3 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 4` (unit diamond) determines `5` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_four :
    unitDistCount (hexPrefixFinset 4) = 5 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 5` (three-triangle trapezoid) determines `7` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_five :
    unitDistCount (hexPrefixFinset 5) = 7 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 6` (fan $K_1 + P_5$) determines `9` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_six :
    unitDistCount (hexPrefixFinset 6) = 9 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- `hexPrefixFinset 7` (centered hexagon $W_6 = K_1 + C_6$) determines `12` unit distances. -/
@[simp, grind =] theorem unitDistCount_hexPrefixFinset_seven :
    unitDistCount (hexPrefixFinset 7) = 12 := by
  rw [unitDistCount_hexPrefixFinset_eq_card_filter]; decide

/-- Explicit unit-distance embedding of the $3$-prism `K_3 □ K_2` into `EuclideanSpace ℝ (Fin 2)`,
translating the equilateral triangle `{hexUnitPoint 0, hexUnitPoint 1, hexUnitPoint 2}` along the
unit vector `(0, 1)`. -/
noncomputable def prismThreeEmbeddingPlane :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).UnitDistEmbedding
      (EuclideanSpace ℝ (Fin 2)) :=
  ({ p := (Fin.castLEEmb (by decide : 3 ≤ 7)).trans ⟨hexUnitPoint, hexUnitPoint_injective⟩
     unit_dist := fun {u v} huv ↦ by
       have hadj : wheelSixGraph.Adj (Fin.castLE (by decide) u) (Fin.castLE (by decide) v) := by
         revert u v huv; decide
       exact (wheelSixGraph_adj_iff_dist_hexUnitPoint _ _).mp hadj } :
    (⊤ : SimpleGraph (Fin 3)).UnitDistEmbedding (EuclideanSpace ℝ (Fin 2))).prism
    (w := WithLp.toLp 2 ![0, 1])
    (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp)
    (fun u₁ u₂ heq ↦ by
      have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      have hy1 : ∀ u : Fin 3, (hexUnitPoint (Fin.castLE (by decide) u)) 1 =
          if u = 2 then Real.sqrt 3 / 2 else 0 := fun u ↦ by fin_cases u <;> rfl
      change (hexUnitPoint (Fin.castLE (by decide) u₁) -
        hexUnitPoint (Fin.castLE (by decide) u₂)) 1 =
          (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) 1 at hy
      simp only [PiLp.sub_apply, hy1] at hy
      change (if u₁ = 2 then Real.sqrt 3 / 2 else 0) -
        (if u₂ = 2 then Real.sqrt 3 / 2 else 0) = 1 at hy
      split_ifs at hy <;> nlinarith [h3])

/-- The $3$-prism `K_3 □ K_2` is unit-distance realizable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isUnitDistRealizable_prism_three_plane :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).IsUnitDistRealizable
      (EuclideanSpace ℝ (Fin 2)) :=
  isUnitDistRealizable_iff.mpr ⟨prismThreeEmbeddingPlane⟩

/-- The $3$-prism `K_3 □ K_2` is regular of degree `3`. -/
theorem isRegularOfDegree_three_prism_three :
    ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).IsRegularOfDegree 3 := by
  intro x; rw [degree_boxProd]; simp

/-- The $3$-prism `K_3 □ K_2` has `9` edges. -/
theorem natCard_edgeSet_prism_three :
    Nat.card ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).edgeSet = 9 := by
  have hreg := isRegularOfDegree_three_prism_three
  classical
  let P : SimpleGraph (Fin 3 × Fin 2) := (⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))
  change Nat.card P.edgeSet = 9
  rw [Nat.card_eq_fintype_card, P.card_edgeSet]
  have hsum := P.sum_degrees_eq_twice_card_edges
  have h18 : (∑ _v : Fin 3 × Fin 2, 3) = 2 * P.edgeFinset.card :=
    (Finset.sum_congr rfl fun x _ ↦ by
      rw [← P.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      have hx := hreg x
      rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at hx
      exact hx.symm).trans hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h18
  omega

/-- The $3$-regular $9$-edge $3$-prism `K_3 □ K_2` is not isomorphic to the $6$-vertex fan
`wheelSixGraph.induce {i : Fin 7 | i.val < 6}` (whose hub vertex `0` has degree `5`). -/
theorem isEmpty_iso_prism_three_wheelSix_prefix_six :
    IsEmpty (((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))) ≃g
      wheelSixGraph.induce {i : Fin 7 | i.val < 6}) := by
  refine ⟨fun e ↦ ?_⟩
  let u₀ : {i : Fin 7 | i.val < 6} := ⟨0, by decide⟩
  have hdeg3 : ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 2))).degree (e.symm u₀) = 3 :=
    isRegularOfDegree_three_prism_three (e.symm u₀)
  have hdeg_iso := e.symm.degree_eq u₀
  rw [hdeg3] at hdeg_iso
  have hdeg5 : (wheelSixGraph.induce {i : Fin 7 | i.val < 6}).degree u₀ = 5 := by decide
  omega

end CenteredHexagonAndPrism

/-! ### Exact planar extremal unit-distance counts for $0 \le n \le 7$ and dimensional separation -/

section ExactPlanarCounts

/-- Every two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`) has the same
extremal unit-distance function as `EuclideanSpace ℝ (Fin 2)`:
`maxUnitDistances E n = planarMaxUnitDistances n` for all `n : ℕ`. -/
theorem maxUnitDistances_eq_planarMaxUnitDistances {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) (n : ℕ) :
    maxUnitDistances E n = planarMaxUnitDistances n := by
  have hfin : Module.Finite ℝ E := Module.finite_of_rank_eq_nat (n := 2) hdim
  have hfr : Module.finrank ℝ E = 2 := Module.finrank_eq_of_rank_eq (n := 2) hdim
  let φ : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hfr)).repr
  rw [planarMaxUnitDistances_def]
  exact φ.toIsometryEquiv.maxUnitDistances_eq n

private lemma planarMaxUnitDistances_eq_of_le {n k : ℕ} (hn : n ≤ 7)
    (hcnt : unitDistCount (hexPrefixFinset n) = k)
    (hub : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsUnitDistRealizable (EuclideanSpace ℝ (Fin 2)) → G.edgeFinset.card ≤ k) :
    planarMaxUnitDistances n = k := by
  apply le_antisymm
  · rw [planarMaxUnitDistances_def, maxUnitDistances_le_iff]; intro G hG; classical
    rw [Nat.card_eq_fintype_card, G.card_edgeSet]; exact hub G hG
  · rw [← hcnt, planarMaxUnitDistances_def]
    exact unitDistCount_le_maxUnitDistances_of_card_eq (card_hexPrefixFinset hn)

/-- `planarMaxUnitDistances 0 = 0`. -/
@[simp, grind =] theorem planarMaxUnitDistances_zero : planarMaxUnitDistances 0 = 0 := by
  rw [planarMaxUnitDistances_def, maxUnitDistances_zero]

/-- `planarMaxUnitDistances 1 = 0`. -/
@[simp, grind =] theorem planarMaxUnitDistances_one : planarMaxUnitDistances 1 = 0 := by
  rw [planarMaxUnitDistances_def, maxUnitDistances_one]

/-- `planarMaxUnitDistances 2 = 1`. -/
@[simp, grind =] theorem planarMaxUnitDistances_two : planarMaxUnitDistances 2 = 1 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_two
    fun G _ _ ↦ G.card_edgeFinset_le_card_choose_two.trans (by decide)

/-- `planarMaxUnitDistances 3 = 3`. -/
@[simp, grind =] theorem planarMaxUnitDistances_three : planarMaxUnitDistances 3 = 3 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_three
    fun G _ _ ↦ G.card_edgeFinset_le_card_choose_two.trans (by decide)

/-- `planarMaxUnitDistances 4 = 5`. -/
@[simp, grind =] theorem planarMaxUnitDistances_four : planarMaxUnitDistances 4 = 5 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_four fun _ _ hG ↦
    card_edgeFinset_le_five_of_card_eq_four (Fintype.card_fin 4) hG.cliqueFree_four_plane

/-- `planarMaxUnitDistances 5 = 7`. -/
@[simp, grind =] theorem planarMaxUnitDistances_five : planarMaxUnitDistances 5 = 7 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_five
    fun _ _ hG ↦ card_edgeFinset_le_seven_of_card_eq_five (Fintype.card_fin 5)
      hG.completeBipartiteGraph_two_three_free_plane

/-- `planarMaxUnitDistances 6 = 9`. -/
@[simp, grind =] theorem planarMaxUnitDistances_six : planarMaxUnitDistances 6 = 9 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_six
    fun _ _ hG ↦ card_edgeFinset_le_nine_of_card_eq_six (Fintype.card_fin 6)
      hG.cliqueFree_four_plane hG.completeBipartiteGraph_two_three_free_plane
      hG.wheelFiveGraph_free_plane

/-- `planarMaxUnitDistances 7 = 12`. -/
@[simp, grind =] theorem planarMaxUnitDistances_seven : planarMaxUnitDistances 7 = 12 :=
  planarMaxUnitDistances_eq_of_le (by decide) unitDistCount_hexPrefixFinset_seven
    fun _ _ hG ↦ card_edgeFinset_le_twelve_of_card_eq_seven (Fintype.card_fin 7)
      hG.cliqueFree_four_plane hG.completeBipartiteGraph_two_three_free_plane
      hG.wheelFiveGraph_free_plane

/-- Complete table of exact extremal unit-distance counts `u_E(n)` for `0 ≤ n ≤ 7` in any
two-dimensional real inner product space `E` (`Module.rank ℝ E = 2`):
`(0, 0, 1, 3, 5, 7, 9, 12)`. -/
theorem maxUnitDistances_of_rank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hdim : Module.rank ℝ E = 2) :
    maxUnitDistances E 0 = 0 ∧ maxUnitDistances E 1 = 0 ∧ maxUnitDistances E 2 = 1 ∧
      maxUnitDistances E 3 = 3 ∧ maxUnitDistances E 4 = 5 ∧ maxUnitDistances E 5 = 7 ∧
      maxUnitDistances E 6 = 9 ∧ maxUnitDistances E 7 = 12 := by
  simp [maxUnitDistances_eq_planarMaxUnitDistances hdim]

/-- Strict dimensional jump at `n = 4`: `planarMaxUnitDistances 4 < euclideanMaxUnitDistances 3 4`
(`5 < 6`). -/
theorem planarMaxUnitDistances_four_lt_euclideanMaxUnitDistances_three_four :
    planarMaxUnitDistances 4 < euclideanMaxUnitDistances 3 4 := by
  rw [planarMaxUnitDistances_four, euclideanMaxUnitDistances_three_four]; decide

/-- Strict dimensional jump at `n = 5`: `planarMaxUnitDistances 5 < euclideanMaxUnitDistances 3 5`
(`7 < 9 ≤ u_3(5)`). -/
theorem planarMaxUnitDistances_five_lt_euclideanMaxUnitDistances_three_five :
    planarMaxUnitDistances 5 < euclideanMaxUnitDistances 3 5 := by
  rw [planarMaxUnitDistances_five]
  exact Nat.lt_of_lt_of_le (by decide : 7 < 9) nine_le_euclideanMaxUnitDistances_three_five

end ExactPlanarCounts

end SimpleGraph

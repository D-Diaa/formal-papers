module

public import PaperLib.Combinatorics.GraphFactor.FractionalMatching.Basic
public import PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing
public import PaperLib.Combinatorics.Domination.SuperDominationGallai
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import TauCeti.Combinatorics.Hall.Deficiency

/-!
# Half-Integrality of Fractional Matchings and the Fractional Berge–Tutte Formula

Half-integrality, bipartite double-cover duality, and the fractional Berge–Tutte theorem for finite
simple graphs `G : SimpleGraph V`. All public definitions and theorems require at most `[Fintype V]`
without `[DecidableEq V]` or `[DecidableRel G.Adj]`.

Reusing `SimpleGraph.isolatedVertsCard` (`PaperLib.Combinatorics.GraphFactor.FractionalMatching`,
bridged to `SimpleGraph.isolatedCount` in `PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing`
and `SimpleGraph.isolatedFinset` in `PaperLib.Combinatorics.Domination.SuperDominationGallai`),
and `SimpleGraph.matchingNumber` (`PaperLib.Combinatorics.SimpleGraph.MatchingNumber`), and using
Hall deficiency padding (`Finset.hallDeficiency`), we establish König's min-max theorem for finite
bipartite simple graphs (`ν(H) = α_f(H) = τ(H) = |A| - d`), transfer it across the canonical
bipartite double cover `SimpleGraph.bipartiteDoubleCover` (`G × K₂`) to construct a
`{0, 1/2, 1}`-valued fractional matching attaining `G.fractionalMatchingNumber`, deduce that
`2 * G.fractionalMatchingNumber = ν(G × K₂) = τ(G × K₂)` is a nonnegative integer, and prove the
fractional Berge–Tutte formula
`G.fractionalMatchingNumber = (|V| - max_{S ⊆ V} (i(G - S) - |S|)) / 2` together with the
fractional Tutte criterion for `PaperLib.SimpleGraph.IsFractionalPerfectMatching` and
`HasFractionalPerfectMatching`.

## Main declarations

- **Isolated-vertex counting**: `SimpleGraph.Iso.isolatedVertsCard_eq`,
  `SimpleGraph.mem_isolatedFinset_iff`, `SimpleGraph.isolatedVertsCard_eq_isolatedCount`,
  `SimpleGraph.isolatedVertsCard_eq_card_isolatedFinset`, `SimpleGraph.isolatedVertsCard_le_card`,
  `SimpleGraph.isolatedVertsCard_top_of_two_le`,
  `SimpleGraph.isolatedVertsCard_top_of_card_le_one`,
  `SimpleGraph.isolatedVertsCard_ne_card_sub_one`,
  `SimpleGraph.isolatedVertsCard_induce_compl_eq_card`,
  `SimpleGraph.isolatedVertsCard_induce_compl_le`,
  `SimpleGraph.isolatedVertsCard_induce_compl_empty`.
- **Integral matchings, vertex-cover duality, and König's min-max theorem**:
  `SimpleGraph.Subgraph.IsMatching.card_edgeSet_le_matchingNumber`,
  `SimpleGraph.exists_isMatching_card_edgeSet_eq_matchingNumber`,
  `SimpleGraph.matchingNumber_le_iff_forall_isMatching`,
  `SimpleGraph.matchingNumber_le_fractionalMatchingNumber`,
  `SimpleGraph.IsFractionalMatching.totalEdgeWeight_le_card_of_isVertexCover`,
  `SimpleGraph.fractionalMatchingNumber_le_card_of_isVertexCover`,
  `SimpleGraph.IsBipartiteWith.matchingNumber_eq_card_sub_deficiency`,
  `SimpleGraph.IsBipartiteWith.fractionalMatchingNumber_eq_matchingNumber`,
  `SimpleGraph.IsBipartiteWith.vertexCoverNum_eq_matchingNumber`,
  `SimpleGraph.IsBipartite.fractionalMatchingNumber_eq_matchingNumber`,
  `SimpleGraph.IsBipartite.vertexCoverNum_eq_matchingNumber`.
- **Half-integrality, double-cover duality, and the fractional Berge–Tutte theorem**:
  `SimpleGraph.IsHalfIntegralFractionalMatching`,
  `SimpleGraph.isHalfIntegralFractionalMatching_iff`,
  `SimpleGraph.isHalfIntegralFractionalMatching_restrictPairWeight_iff`,
  `SimpleGraph.Subgraph.IsMatching.isHalfIntegralFractionalMatching_edgeIndicator`,
  `SimpleGraph.two_mul_totalEdgeWeight_le_card_sub_isolatedVertsCard_add_card`,
  `SimpleGraph.fractionalMatchingNumber_le_of_set`,
  `SimpleGraph.exists_isHalfIntegralFractionalMatching_totalEdgeWeight_eq`,
  `SimpleGraph.exists_isFractionalMatching_totalEdgeWeight_eq`,
  `SimpleGraph.exists_isPerfectFractionalMatching_iff_fractionalMatchingNumber_eq`,
  `SimpleGraph.exists_isPerfectFractionalMatching_iff_hasFractionalPerfectMatching`,
  `SimpleGraph.hasFractionalPerfectMatching_iff_fractionalMatchingNumber_eq`,
  `SimpleGraph.two_mul_fractionalMatchingNumber_eq_matchingNumber_bipartiteDoubleCover`,
  `SimpleGraph.vertexCoverNum_bipartiteDoubleCover_eq_matchingNumber`,
  `SimpleGraph.exists_nat_two_mul_fractionalMatchingNumber`,
  `SimpleGraph.exists_int_two_mul_fractionalMatchingNumber`,
  `SimpleGraph.exists_finset_two_mul_fractionalMatchingNumber_eq`,
  `SimpleGraph.fractionalMatchingNumber_eq_berge`,
  `SimpleGraph.exists_isPerfectFractionalMatching_iff_forall_isolatedVertsCard_le`.
- **Concrete benchmark witnesses**:
  `SimpleGraph.isolatedVertsCard_induce_compl_starGraph_fin_four_singleton`,
  `SimpleGraph.matchingNumber_lt_fractionalMatchingNumber_top_fin_three`,
  `SimpleGraph.exists_isPerfectFractionalMatching_not_isHalfIntegral_top_fin_four`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph hiding IsFractionalPerfectMatching isFractionalPerfectMatching_iff
  exists_isFractionalMatching_totalEdgeWeight_eq

/-! ### 1. Isolated-Vertex Counting API -/

section IsolatedCount
variable {V W : Type*}

/-- Graph isomorphisms preserve `SimpleGraph.isolatedVertsCard`. -/
theorem Iso.isolatedVertsCard_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.isolatedVertsCard = H.isolatedVertsCard := by
  rw [isolatedVertsCard_def, isolatedVertsCard_def]
  have himg : e '' G.isolatedVerts = H.isolatedVerts := by
    ext w
    simp only [Set.mem_image, mem_isolatedVerts_iff]
    constructor
    · rintro ⟨v, hiso, rfl⟩ u hadj
      exact hiso (e.symm u) (by simpa using e.symm.map_adj_iff.mpr hadj)
    · intro hiso
      refine ⟨e.symm w, fun u hadj ↦ ?_, e.apply_symm_apply w⟩
      exact hiso (e u) (by simpa using e.map_adj_iff.mpr hadj)
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

@[simp]
theorem isolatedVertsCard_induce_compl_empty (G : SimpleGraph V) :
    (G.induce (((∅ : Finset V) : Set V)ᶜ)).isolatedVertsCard = G.isolatedVertsCard :=
  Iso.isolatedVertsCard_eq
    ⟨⟨Subtype.val, fun v ↦ ⟨v, by simp⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Explicit cardinality representation for the number of isolated vertices of `G - S`
(`G.induce ((S : Set V)ᶜ)`): vertices outside `S` having all `G`-neighbors inside `S`. -/
theorem isolatedVertsCard_induce_compl_eq_card [Finite V] (G : SimpleGraph V) (S : Finset V) :
    (G.induce ((S : Set V)ᶜ)).isolatedVertsCard =
      (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset.card := by
  classical
  rw [isolatedVertsCard_def, ← Set.ncard_coe_finset
    (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset]
  let emb : ↥((S : Set V)ᶜ) → V := Subtype.val
  have himg : emb '' (G.induce ((S : Set V)ᶜ)).isolatedVerts =
      ((Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset : Set V) := by
    ext v
    simp only [Set.mem_image, mem_isolatedVerts_iff, comap_adj, Function.Embedding.coe_subtype,
      Subtype.exists, Subtype.forall, Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, emb]
    exact ⟨fun ⟨x, hx, hiso, hxv⟩ ↦ hxv ▸ ⟨hx, fun w hw hadj ↦ hiso w hw hadj⟩,
      fun ⟨hv, h⟩ ↦ ⟨v, hv, fun w hw hadj ↦ h w hw hadj, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

section FintypeIsolatedCount
variable [Fintype V]

/-- Membership in `G.isolatedFinset` characterizes isolated vertices of `G`. -/
theorem mem_isolatedFinset_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.isolatedFinset ↔ G.IsIsolated v := by
  rw [mem_isolatedFinset, Set.ext_iff]
  simp [IsIsolated]

/-- Bridge between `SimpleGraph.isolatedVertsCard` and `SimpleGraph.isolatedCount`
(`PaperLib.Combinatorics.SimpleGraph.DegreeTwoSmoothing`). -/
theorem isolatedVertsCard_eq_isolatedCount (G : SimpleGraph V) :
    G.isolatedVertsCard = G.isolatedCount := by
  classical
  rw [isolatedVertsCard_def, isolatedCount_def, ← Set.ncard_coe_finset]
  congr 1; ext v
  simp [isolatedVerts_def, Set.ext_iff]

/-- Bridge between `SimpleGraph.isolatedVertsCard` and `G.isolatedFinset.card`
(`PaperLib.Combinatorics.Domination.SuperDominationGallai`). -/
theorem isolatedVertsCard_eq_card_isolatedFinset (G : SimpleGraph V) :
    G.isolatedVertsCard = G.isolatedFinset.card := by
  rw [isolatedVertsCard_def, ← Set.ncard_coe_finset G.isolatedFinset,
    coe_isolatedFinset, isolatedVerts_def]

/-- The number of isolated vertices of `G` is at most `|V|`. -/
theorem isolatedVertsCard_le_card (G : SimpleGraph V) :
    G.isolatedVertsCard ≤ Fintype.card V := by
  rw [isolatedVertsCard_eq_card_isolatedFinset]; exact G.isolatedFinset.card_le_univ

/-- On `|V| ≥ 2` vertices, the complete graph `⊤ : SimpleGraph V` has no isolated vertices. -/
theorem isolatedVertsCard_top_of_two_le (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).isolatedVertsCard = 0 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  rw [isolatedVertsCard_eq_card_isolatedFinset, isolatedFinset_card_eq_zero_iff]
  exact isIsolateFree_top

/-- On `|V| ≤ 1` vertices, every vertex of `⊤ : SimpleGraph V` is isolated. -/
theorem isolatedVertsCard_top_of_card_le_one (hn : Fintype.card V ≤ 1) :
    (⊤ : SimpleGraph V).isolatedVertsCard = Fintype.card V := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn
  have hbot : (⊤ : SimpleGraph V) = ⊥ := by ext u v; simp [Subsingleton.elim u v]
  rw [hbot, isolatedVertsCard_def]
  have huniv : (⊥ : SimpleGraph V).isolatedVerts = Set.univ := by
    ext v; simp [mem_isolatedVerts_iff]
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- In any finite simple graph on `|V| ≥ 1` vertices, the number of isolated vertices cannot equal
`|V| - 1`: if `|V| - 1` vertices are isolated, the sole remaining vertex has no neighbor in `G`
either, forcing all `|V|` vertices to be isolated. -/
theorem isolatedVertsCard_ne_card_sub_one (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) :
    G.isolatedVertsCard ≠ Fintype.card V - 1 := by
  classical
  intro hEq
  rw [isolatedVertsCard_eq_card_isolatedFinset] at hEq
  have hcard : (Finset.univ \ G.isolatedFinset).card = 1 := by
    have hle := G.isolatedFinset.card_le_univ
    rw [Finset.card_sdiff_of_subset G.isolatedFinset.subset_univ, Finset.card_univ, hEq]; omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
  have hu_not : u ∉ G.isolatedFinset :=
    (Finset.mem_sdiff.mp (hu ▸ Finset.mem_singleton_self u)).2
  rw [mem_isolatedFinset_iff, ← exists_adj_iff_not_isIsolated] at hu_not
  obtain ⟨w, huw⟩ := hu_not
  have hw_mem : w ∈ Finset.univ \ G.isolatedFinset :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by rw [mem_isolatedFinset_iff]; exact (· u huw.symm)⟩
  rw [hu, Finset.mem_singleton] at hw_mem
  exact G.ne_of_adj huw hw_mem.symm

/-- The number of isolated vertices of `G - S` is at most `|V| - |S|`. -/
theorem isolatedVertsCard_induce_compl_le (G : SimpleGraph V) (S : Finset V) :
    (G.induce ((S : Set V)ᶜ)).isolatedVertsCard ≤ Fintype.card V - S.card := by
  classical
  rw [isolatedVertsCard_induce_compl_eq_card]
  have hsub : (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset ⊆
      Finset.univ \ S := fun v hv ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ((Set.Finite.mem_toFinset _).mp hv).1⟩
  exact (Finset.card_le_card hsub).trans_eq <| by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]

end FintypeIsolatedCount
end IsolatedCount

/-! ### 2. Integral Matchings, Vertex-Cover Weak Duality, and Bipartite König Min-Max -/

section KonigDuality
/-- Combinatorial König min-max decomposition for a binary relation `r : α → β → Prop` between
finite types, deduced from Hall deficiency padding (`TauCeti.Combinatorics.Hall.Deficiency`). -/
private lemma exists_konig_rel {α β : Type*} [Fintype α] [Finite β] (r : α → β → Prop) :
    ∃ (M : Finset (α × β)) (C₀ : Finset α) (C₁ : Finset β),
      (∀ p ∈ M, r p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
      (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧
      (∀ a b, r a b → a ∈ C₀ ∨ b ∈ C₁) ∧
      M.card = C₀.card + C₁.card ∧
      M.card = Fintype.card α -
        (Finset.univ.powerset.sup fun X : Finset α ↦
          X.card - (Set.toFinite {b : β | ∃ a ∈ X, r a b}).toFinset.card) := by
  cases nonempty_fintype β; classical
  let t : α → Finset β := fun a ↦ (Set.toFinite {b : β | r a b}).toFinset
  obtain ⟨D, S, f, hf_inj, hft, hDS, hD_def⟩ :=
    Finset.exists_partialInjective_card_add_card_eq_card_add_card_biUnion t
  let emb : {a : α // a ∈ D} ↪ α × β :=
    ⟨fun i ↦ (i.1, f i), fun _ _ hij ↦ Subtype.ext (Prod.mk.inj hij).1⟩
  let M : Finset (α × β) := D.attach.map emb
  let C₀ : Finset α := Finset.univ \ S
  let C₁ : Finset β := S.biUnion t
  have hM_card : M.card = D.card := by simp [M]
  have hC₀_card : C₀.card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have hS_le : S.card ≤ Fintype.card α := S.card_le_univ
  have hDS' : D.card + S.card = Fintype.card α + C₁.card := hDS
  have hdef_eq : Finset.hallDeficiency t =
      Finset.univ.powerset.sup fun X : Finset α ↦
        X.card - (Set.toFinite {b : β | ∃ a ∈ X, r a b}).toFinset.card := by
    rw [Finset.hallDeficiency_def]
    refine Finset.sup_congr rfl fun X _ ↦ ?_
    have hEq : X.biUnion t = (Set.toFinite {b : β | ∃ a ∈ X, r a b}).toFinset := by ext b; simp [t]
    rw [hEq]
  refine ⟨M, C₀, C₁, ?_, ?_, ?_, ?_, by rw [hM_card, hC₀_card]; omega,
    by rw [hM_card, hD_def, hdef_eq]⟩
  · intro p hp; rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩
    exact (Set.Finite.mem_toFinset _).mp (hft i)
  · intro p hp q hq hij
    rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp hq with ⟨j, _, rfl⟩
    simp [emb, Subtype.ext hij]
  · intro p hp q hq hij
    rcases Finset.mem_map.mp hp with ⟨i, _, rfl⟩; rcases Finset.mem_map.mp hq with ⟨j, _, rfl⟩
    simp [emb, hf_inj hij]
  · intro a b hab
    by_cases ha : a ∈ S
    · exact Or.inr (Finset.mem_biUnion.mpr ⟨a, ha, (Set.Finite.mem_toFinset _).mpr hab⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)

section FiniteHelpers
variable {V : Type*} [Finite V]

private lemma exists_isMatching_of_bipartite_pairs {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) (M : Finset (A × B))
    (hM_adj : ∀ p ∈ M, G.Adj p.1.1 p.2.1)
    (hM_left : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q)
    (hM_right : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) :
    ∃ H : G.Subgraph, H.IsMatching ∧ (Set.toFinite H.edgeSet).toFinset.card = M.card := by
  let H : G.Subgraph :=
    { verts := {v : V | (∃ p ∈ M, p.1.1 = v) ∨ (∃ p ∈ M, p.2.1 = v)}
      Adj := fun u w ↦ (∃ p ∈ M, p.1.1 = u ∧ p.2.1 = w) ∨ (∃ p ∈ M, p.2.1 = u ∧ p.1.1 = w)
      adj_sub := by rintro _ _ (⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
                    · exact hM_adj p hp
                    · exact (hM_adj p hp).symm
      edge_vert := by rintro _ _ (⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩)
                      · exact Or.inl ⟨p, hp, rfl⟩
                      · exact Or.inr ⟨p, hp, rfl⟩
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨p, hp, h1, h2⟩ ↦ Or.inr ⟨p, hp, h2, h1⟩)
        (fun ⟨p, hp, h1, h2⟩ ↦ Or.inl ⟨p, hp, h2, h1⟩)⟩ }
  have hAB_ne : ∀ (a : A) (b : B), (a : V) ≠ (b : V) :=
    fun a b h ↦ Set.disjoint_left.mp hdisj a.2 (h ▸ b.2)
  have hH_match : H.IsMatching := by
    rintro v (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · refine ⟨p.2.1, Or.inl ⟨p, hp, rfl, rfl⟩, ?_⟩
      rintro y (⟨q, hq, hq1, rfl⟩ | ⟨q, _, hq2, _⟩)
      · exact congrArg (fun x : A × B ↦ x.2.1) (hM_left q hq p hp (Subtype.ext hq1))
      · exact False.elim (hAB_ne p.1 q.2 hq2.symm)
    · refine ⟨p.1.1, Or.inr ⟨p, hp, rfl, rfl⟩, ?_⟩
      rintro y (⟨q, _, hq1, _⟩ | ⟨q, hq, hq2, rfl⟩)
      · exact False.elim (hAB_ne q.1 p.2 hq1)
      · exact congrArg (fun x : A × B ↦ x.1.1) (hM_right q hq p hp (Subtype.ext hq2))
  have hcard : (Set.toFinite H.edgeSet).toFinset.card = M.card := by
    symm; refine Finset.card_bij (fun p _ ↦ s(p.1.1, p.2.1))
      (fun p hp ↦ (Set.Finite.mem_toFinset _).mpr (Or.inl ⟨p, hp, rfl, rfl⟩))
      (fun p _ q _ heq ↦ ?_) (fun e he ↦ ?_)
    · exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext (Subtype.ext h1) (Subtype.ext h2))
        (fun ⟨h1, _⟩ ↦ False.elim (hAB_ne p.1 q.2 h1))
    · rw [Set.Finite.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ _ _ =>
        rcases he with ⟨p, hp, rfl, rfl⟩ | ⟨p, hp, rfl, rfl⟩
        · exact ⟨p, hp, rfl⟩
        · exact ⟨p, hp, Sym2.eq_swap⟩
  exact ⟨H, hH_match, hcard⟩

private lemma IsBipartiteWith.exists_matching_and_vertexCover_eq {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) :
    ∃ (H : G.Subgraph) (C : Finset V),
      H.IsMatching ∧
      G.IsVertexCover (C : Set V) ∧
      (Set.toFinite H.edgeSet).toFinset.card = C.card ∧
      C.card = Nat.card A -
        ((Set.toFinite A).toFinset.powerset.sup fun X ↦
          X.card - (Set.toFinite {w : V | ∃ a ∈ X, G.Adj a w}).toFinset.card) := by
  cases nonempty_fintype V; classical
  obtain ⟨M, C₀, C₁, hM_adj, hM_left, hM_right, hcov, hMC, hM_def⟩ :=
    exists_konig_rel (α := A) (β := B) (fun a b ↦ G.Adj a.1 b.1)
  obtain ⟨H, hH_match, hH_card⟩ :=
    exists_isMatching_of_bipartite_pairs hAB.disjoint M hM_adj hM_left hM_right
  let embA : A ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let embB : B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let C : Finset V := C₀.map embA ∪ C₁.map embB
  have hC_disj : Disjoint (C₀.map embA) (C₁.map embB) := by
    rw [Finset.disjoint_left]; rintro _ hv₀ hv₁
    rcases Finset.mem_map.mp hv₀ with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp hv₁ with ⟨b, _, hb⟩
    have hba : (b : V) = (a : V) := hb
    exact Set.disjoint_left.mp hAB.disjoint a.2 (hba ▸ b.2)
  have hC_card : C.card = M.card := by
    rw [Finset.card_union_of_disjoint hC_disj, Finset.card_map, Finset.card_map, hMC]
  have hC_cov : G.IsVertexCover (C : Set V) := by
    intro u w hadj
    rcases hAB.mem_of_adj hadj with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact (hcov ⟨u, hu⟩ ⟨w, hw⟩ hadj).imp
        (fun h ↦ Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
        (fun h ↦ Finset.mem_coe.mpr (Finset.subset_union_right (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
    · exact ((hcov ⟨w, hw⟩ ⟨u, hu⟩ hadj.symm).symm).imp
        (fun h ↦ Finset.mem_coe.mpr (Finset.subset_union_right (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
        (fun h ↦ Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_map.mpr ⟨_, h, rfl⟩)))
  have hsup_eq : (Finset.univ.powerset.sup fun X : Finset A ↦
      X.card - (Set.toFinite {b : B | ∃ a ∈ X, G.Adj a.1 b.1}).toFinset.card) =
      (Set.toFinite A).toFinset.powerset.sup fun X ↦
        X.card - (Set.toFinite {w : V | ∃ a ∈ X, G.Adj a w}).toFinset.card := by
    have hnb_eq : ∀ X : Finset A,
        (Set.toFinite {b : B | ∃ a ∈ X, G.Adj a.1 b.1}).toFinset.card =
          (Set.toFinite {w : V | ∃ a ∈ X.map embA, G.Adj a w}).toFinset.card := fun X ↦ by
      symm
      refine Finset.card_bij (fun w hw ↦ ⟨w, ?_⟩)
        (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun b hb ↦ ?_)
      · rcases (Set.Finite.mem_toFinset _).mp hw with ⟨a, haX, hadj⟩
        rcases Finset.mem_map.mp haX with ⟨a', _, rfl⟩; exact hAB.mem_of_mem_adj a'.2 hadj
      · rcases (Set.Finite.mem_toFinset _).mp hw with ⟨a, haX, hadj⟩
        rcases Finset.mem_map.mp haX with ⟨a', ha'X, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr ⟨a', ha'X, hadj⟩
      · rcases (Set.Finite.mem_toFinset _).mp hb with ⟨a', ha'X, hadj⟩
        exact ⟨b.1, (Set.Finite.mem_toFinset _).mpr ⟨a'.1, Finset.mem_map.mpr ⟨a', ha'X, rfl⟩,
          hadj⟩, rfl⟩
    refine le_antisymm (Finset.sup_le fun X _ ↦ ?_) (Finset.sup_le fun Y hY ↦ ?_)
    · rw [hnb_eq X]
      have hmem : X.map embA ∈ (Set.toFinite A).toFinset.powerset := Finset.mem_powerset.mpr
        fun _ hx ↦ by
          rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact (Set.Finite.mem_toFinset _).mpr a.2
      simpa [Finset.card_map embA] using Finset.le_sup (f := fun Z ↦
        Z.card - (Set.toFinite {w : V | ∃ a ∈ Z, G.Adj a w}).toFinset.card) hmem
    · let X : Finset A := Finset.univ.filter (fun a : A ↦ a.1 ∈ Y)
      have hmap : X.map embA = Y := by
        ext y; simp only [X, embA, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ha, hy⟩ ↦ hy ▸ ha,
          fun hy ↦ ⟨⟨y, (Set.Finite.mem_toFinset _).mp (Finset.mem_powerset.mp hY hy)⟩, hy, rfl⟩⟩
      have hle := Finset.le_sup (s := (Finset.univ : Finset A).powerset) (f := fun Z : Finset A ↦
        Z.card - (Set.toFinite {b : B | ∃ a ∈ Z, G.Adj a.1 b.1}).toFinset.card)
        (Finset.mem_powerset.mpr (Finset.subset_univ X))
      have hcardX : X.card = Y.card := by rw [← hmap, Finset.card_map]
      rwa [hnb_eq X, hmap, hcardX] at hle
  exact ⟨H, C, hH_match, hC_cov, hH_card.trans hC_card.symm,
    by rw [hC_card, hM_def, ← Nat.card_eq_fintype_card, hsup_eq]⟩

private lemma ncard_coe_edgeSet_eq_card {G : SimpleGraph V} (M : G.Subgraph) :
    M.coe.edgeSet.ncard = (Set.toFinite M.edgeSet).toFinset.card := by
  classical
  have _ : Fintype M.coe.edgeSet := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e.1) (fun e _ ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext ((Sym2.map.injective Subtype.val_injective) h))
    (fun e he ↦ ?_)
  · obtain ⟨e', he'⟩ := e
    induction e' using Sym2.ind with | _ a b => exact (Set.Finite.mem_toFinset _).mpr he'
  · induction e using Sym2.ind with
    | _ u v =>
      have huv : M.Adj u v := (Set.Finite.mem_toFinset _).mp he
      exact ⟨⟨s(⟨u, M.edge_vert huv⟩, ⟨v, M.edge_vert huv.symm⟩), huv⟩,
        Finset.mem_univ _, rfl⟩
end FiniteHelpers

section KonigFinite
variable {V : Type*} [Finite V]

/-- Every subgraph matching `M` of `G` has edge count at most `G.matchingNumber`. -/
theorem Subgraph.IsMatching.card_edgeSet_le_matchingNumber {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    (Set.toFinite M.edgeSet).toFinset.card ≤ G.matchingNumber := by
  rw [← ncard_coe_edgeSet_eq_card M]
  exact hM.ncard_coe_edgeSet_le_matchingNumber

/-- Every finite simple graph `G` admits an integral matching `M` attaining `G.matchingNumber`. -/
theorem exists_isMatching_card_edgeSet_eq_matchingNumber (G : SimpleGraph V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (Set.toFinite M.edgeSet).toFinset.card = G.matchingNumber := by
  obtain ⟨M, hM, _, hcard⟩ :=
    cliqueUnion_two_isContained_iff_exists_isMatching.mp
      (cliqueUnion_two_isContained_matchingNumber G)
  exact ⟨M, hM, (ncard_coe_edgeSet_eq_card M).symm.trans hcard⟩

/-- Upper-bound characterization of `G.matchingNumber` via integral subgraph matchings. -/
theorem matchingNumber_le_iff_forall_isMatching {G : SimpleGraph V} {k : ℕ} :
    G.matchingNumber ≤ k ↔
      ∀ M : G.Subgraph, M.IsMatching → (Set.toFinite M.edgeSet).toFinset.card ≤ k :=
  ⟨fun hk _ hM ↦ hM.card_edgeSet_le_matchingNumber.trans hk,
   fun hk ↦ by
     obtain ⟨M, hM, hcard⟩ := G.exists_isMatching_card_edgeSet_eq_matchingNumber
     exact hcard ▸ hk M hM⟩

/-- **König's min-max theorem.** If `G` is bipartite between `A` and `B`, its vertex cover number
equals its integral matching number. -/
theorem IsBipartiteWith.vertexCoverNum_eq_matchingNumber {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) :
    G.vertexCoverNum = (G.matchingNumber : ℕ∞) :=
  hAB.isBipartite.matchingNumber_eq_vertexCoverNum.symm

/-- On any finite bipartite graph `G`, the vertex cover number equals the integral matching
number. -/
theorem IsBipartite.vertexCoverNum_eq_matchingNumber {G : SimpleGraph V}
    (hG : G.IsBipartite) : G.vertexCoverNum = (G.matchingNumber : ℕ∞) :=
  hG.matchingNumber_eq_vertexCoverNum.symm

end KonigFinite

variable {V : Type*} [Fintype V]

/-- Weak relaxation bound $\nu(G) \le \alpha_f(G)$: the integral matching number of `G` is at most
its fractional matching number. -/
theorem matchingNumber_le_fractionalMatchingNumber (G : SimpleGraph V) :
    (G.matchingNumber : ℝ) ≤ fractionalMatchingNumber G := by
  obtain ⟨M, hM, hcard⟩ := G.exists_isMatching_card_edgeSet_eq_matchingNumber
  exact hcard ▸ PaperLib.SimpleGraph.Subgraph.IsMatching.card_edgeSet_le_fractionalMatchingNumber hM

/-- Weak LP duality: for every fractional matching `f` and vertex cover `C` of `G`, the total edge
weight `G.totalEdgeWeight f` is at most `|C|`. -/
theorem IsFractionalMatching.totalEdgeWeight_le_card_of_isVertexCover {G : SimpleGraph V}
    {f : Sym2 V → ℝ} (hf : IsFractionalMatching G f) {C : Set V} (hC : G.IsVertexCover C) :
    G.totalEdgeWeight f ≤ ((Set.toFinite C).toFinset.card : ℝ) := by
  classical
  let Cf := (Set.toFinite C).toFinset
  calc G.totalEdgeWeight f
      = ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, f e := G.totalEdgeWeight_def f
    _ ≤ ∑ e ∈ (Set.toFinite G.edgeSet).toFinset, ∑ _v ∈ Cf.filter (fun v ↦ v ∈ e), f e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heG : e ∈ G.edgeSet := (Set.Finite.mem_toFinset _).mp he
        have hne : (Cf.filter (fun v ↦ v ∈ e)).Nonempty := by
          induction e using Sym2.ind with
          | _ u w =>
            rcases hC heG with hu | hw
            · exact ⟨u, Finset.mem_filter.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr hu, Sym2.mem_mk_left u w⟩⟩
            · exact ⟨w, Finset.mem_filter.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr hw, Sym2.mem_mk_right u w⟩⟩
        rw [Finset.sum_const, nsmul_eq_mul]
        exact le_mul_of_one_le_left (hf.nonneg heG)
          (Nat.one_le_cast.mpr (Finset.card_pos.mpr hne))
    _ = ∑ v ∈ Cf, incidentEdgeWeight G f v := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [incidentEdgeWeight_def, ← Finset.sum_filter]; congr 1; ext e; simp [incidenceSet]
    _ ≤ ∑ _v ∈ Cf, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ hf.incidentEdgeWeight_le_one v
    _ = (Cf.card : ℝ) := by simp

/-- Every vertex cover `C` of `G` bounds `G.fractionalMatchingNumber` above by `|C|`. -/
theorem fractionalMatchingNumber_le_card_of_isVertexCover {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) :
    fractionalMatchingNumber G ≤ ((Set.toFinite C).toFinset.card : ℝ) :=
  fractionalMatchingNumber_le_of_forall fun _ hf ↦
    _root_.SimpleGraph.IsFractionalMatching.totalEdgeWeight_le_card_of_isVertexCover hf hC

/-- **König's min-max deficiency formula.** On a finite simple graph `G` bipartite between `A` and
`B`, the integral matching number equals `|A| - max_{X ⊆ A} (|X| - |N_G(X)|)`. -/
theorem IsBipartiteWith.matchingNumber_eq_card_sub_deficiency {W : Type*} [Finite W]
    {G : SimpleGraph W} {A B : Finset W} (hAB : G.IsBipartiteWith (A : Set W) (B : Set W)) :
    G.matchingNumber = A.card -
      (A.powerset.sup fun X ↦
        X.card - (Set.toFinite {w : W | ∃ a ∈ X, G.Adj a w}).toFinset.card) := by
  have := Fintype.ofFinite W
  obtain ⟨H, C, hH_match, hC_cov, hHC, hC_def⟩ := hAB.exists_matching_and_vertexCover_eq
  have hle_match : C.card ≤ G.matchingNumber := hHC ▸ hH_match.card_edgeSet_le_matchingNumber
  have hmatch_le : G.matchingNumber ≤ C.card := by
    have hreal := G.matchingNumber_le_fractionalMatchingNumber.trans
      (G.fractionalMatchingNumber_le_card_of_isVertexCover hC_cov)
    have htoFin : (Set.toFinite (C : Set W)).toFinset = C := by ext x; simp
    rw [htoFin] at hreal; exact_mod_cast hreal
  have htoFinA : (Set.toFinite (A : Set W)).toFinset = A := by ext x; simp
  have hcardA : Nat.card (A : Set W) = A.card := by
    classical
    have heq : {x : W // x ∈ (A : Set W)} ≃ {x : W // x ∈ A} := Equiv.refl _
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.le_antisymm hmatch_le hle_match, hC_def, hcardA, htoFinA]

/-- **König's fractional matching theorem on bipartite graphs.** If `G` is bipartite between `A`
and `B`, its fractional matching number equals its integral matching number. -/
theorem IsBipartiteWith.fractionalMatchingNumber_eq_matchingNumber {G : SimpleGraph V}
    {A B : Set V} (hAB : G.IsBipartiteWith A B) :
    fractionalMatchingNumber G = (G.matchingNumber : ℝ) := by
  obtain ⟨H, C, hH_match, hC_cov, hHC, _⟩ := hAB.exists_matching_and_vertexCover_eq
  have h1 : (C.card : ℝ) ≤ (G.matchingNumber : ℝ) := by
    exact_mod_cast (hHC ▸ hH_match.card_edgeSet_le_matchingNumber)
  have h3 := G.fractionalMatchingNumber_le_card_of_isVertexCover hC_cov
  have htoFin : (Set.toFinite (C : Set V)).toFinset = C := by ext x; simp
  rw [htoFin] at h3
  linarith [G.matchingNumber_le_fractionalMatchingNumber]

/-- On any finite bipartite graph `G`, the fractional matching number equals the integral matching
number. -/
theorem IsBipartite.fractionalMatchingNumber_eq_matchingNumber {G : SimpleGraph V}
    (hG : G.IsBipartite) : fractionalMatchingNumber G = (G.matchingNumber : ℝ) := by
  obtain ⟨_, _, hAB⟩ := hG.exists_isBipartiteWith
  exact hAB.fractionalMatchingNumber_eq_matchingNumber
end KonigDuality

/-! ### 3. Half-Integrality, Double-Cover Duality, and the Fractional Berge–Tutte Theorem -/

section BergeAndHalfIntegrality
variable {V : Type*} [Fintype V]

/-- An edge-weight function `f : Sym2 V → ℝ` is a half-integral fractional matching of `G` if `f`
is a fractional matching of `G` taking values in `{0, 1/2, 1}` on `G.edgeSet`. -/
def IsHalfIntegralFractionalMatching (G : SimpleGraph V) (f : Sym2 V → ℝ) : Prop :=
  IsFractionalMatching G f ∧ ∀ e ∈ G.edgeSet, f e = 0 ∨ f e = 1 / 2 ∨ f e = 1

theorem isHalfIntegralFractionalMatching_def (G : SimpleGraph V) (f : Sym2 V → ℝ) :
    G.IsHalfIntegralFractionalMatching f ↔
      IsFractionalMatching G f ∧ ∀ e ∈ G.edgeSet, f e = 0 ∨ f e = 1 / 2 ∨ f e = 1 := Iff.rfl

@[simp, grind =]
theorem isHalfIntegralFractionalMatching_iff {G : SimpleGraph V} {f : Sym2 V → ℝ} :
    G.IsHalfIntegralFractionalMatching f ↔
      IsFractionalMatching G f ∧ ∀ e ∈ G.edgeSet, f e = 0 ∨ f e = 1 / 2 ∨ f e = 1 := Iff.rfl

/-- Every half-integral fractional matching is a fractional matching. -/
theorem IsHalfIntegralFractionalMatching.isFractionalMatching {G : SimpleGraph V} {f : Sym2 V → ℝ}
    (hf : G.IsHalfIntegralFractionalMatching f) : IsFractionalMatching G f := hf.1

/-- On `G.edgeSet`, a half-integral fractional matching takes values in `{0, 1/2, 1}`. -/
theorem IsHalfIntegralFractionalMatching.eq_zero_or_half_or_one {G : SimpleGraph V}
    {f : Sym2 V → ℝ} (hf : G.IsHalfIntegralFractionalMatching f) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : f e = 0 ∨ f e = 1 / 2 ∨ f e = 1 := hf.2 e he

/-- The zero edge-weight function is a half-integral fractional matching on any graph `G`. -/
theorem isHalfIntegralFractionalMatching_zero (G : SimpleGraph V) :
    G.IsHalfIntegralFractionalMatching 0 :=
  ⟨isFractionalMatching_zero G, fun _ _ ↦ Or.inl rfl⟩

/-- Support restriction to `G.edgeSet` preserves `SimpleGraph.IsHalfIntegralFractionalMatching`. -/
theorem isHalfIntegralFractionalMatching_restrictPairWeight_iff (G : SimpleGraph V)
    (f : Sym2 V → ℝ) :
    G.IsHalfIntegralFractionalMatching (restrictPairWeight G f) ↔
      G.IsHalfIntegralFractionalMatching f := by
  simp only [isHalfIntegralFractionalMatching_iff, isFractionalMatching_restrictPairWeight_iff]
  exact and_congr_right' (forall₂_congr fun _ he ↦ by simp [he])

/-- The `{0, 1}`-valued edge indicator of any integral matching `M` of `G` is a half-integral
fractional matching of `G`. -/
theorem Subgraph.IsMatching.isHalfIntegralFractionalMatching_edgeIndicator {G : SimpleGraph V}
    {M : G.Subgraph} (hM : M.IsMatching) :
    G.IsHalfIntegralFractionalMatching (PaperLib.SimpleGraph.Subgraph.edgeIndicator M) := by
  refine ⟨PaperLib.SimpleGraph.Subgraph.IsMatching.isFractionalMatching_edgeIndicator hM,
    fun e _ ↦ ?_⟩
  by_cases he : e ∈ M.edgeSet
  · exact Or.inr (Or.inr (PaperLib.SimpleGraph.Subgraph.edgeIndicator_of_mem he))
  · exact Or.inl (PaperLib.SimpleGraph.Subgraph.edgeIndicator_of_notMem he)

/-- **Fractional Berge–Tutte upper bound.** For every fractional matching `f` of `G` and every
subset `S : Finset V`, `2 * G.totalEdgeWeight f ≤ |V| - (i(G - S) - |S|)`. -/
theorem two_mul_totalEdgeWeight_le_card_sub_isolatedVertsCard_add_card {G : SimpleGraph V}
    {f : Sym2 V → ℝ} (hf : IsFractionalMatching G f) (S : Finset V) :
    2 * G.totalEdgeWeight f ≤
      (Fintype.card V : ℝ) -
        (((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) - (S.card : ℝ)) := by
  classical
  let I : Finset V := (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset
  let R : Finset V := Finset.univ \ (S ∪ I)
  have hSI_disj : Disjoint S I :=
    Finset.disjoint_left.mpr fun _ hvS hvI ↦ ((Set.Finite.mem_toFinset _).mp hvI).1 hvS
  have hSIR_disj : Disjoint (S ∪ I) R := Finset.disjoint_sdiff
  have hunion : S ∪ I ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hcard_part : S.card + I.card + R.card = Fintype.card V := by
    have h1 := Finset.card_union_of_disjoint hSIR_disj
    rw [hunion, Finset.card_univ, Finset.card_union_of_disjoint hSI_disj] at h1; omega
  have hI_card : I.card = (G.induce ((S : Set V)ᶜ)).isolatedVertsCard :=
    (G.isolatedVertsCard_induce_compl_eq_card S).symm
  have hsum_part : 2 * G.totalEdgeWeight f =
      (∑ s ∈ S, incidentEdgeWeight G f s) + (∑ x ∈ I, incidentEdgeWeight G f x) +
      (∑ r ∈ R, incidentEdgeWeight G f r) := by
    rw [← sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G f, ← hunion,
      Finset.sum_union hSIR_disj, Finset.sum_union hSI_disj]
  have hI_le : ∑ x ∈ I, incidentEdgeWeight G f x ≤ (S.card : ℝ) := by
    have hx_eq : ∀ x ∈ I, incidentEdgeWeight G f x =
        ∑ s ∈ S, (if G.Adj s x then f s(s, x) else 0) := fun x hx ↦ by
      have hx' := (Set.Finite.mem_toFinset _).mp hx
      rw [incidentEdgeWeight_eq_sum_neighborSet]
      have hnb : (Set.toFinite (G.neighborSet x)).toFinset = S.filter (fun s ↦ G.Adj s x) := by
        ext s; simp only [Set.Finite.mem_toFinset, mem_neighborSet, Finset.mem_filter]
        exact ⟨fun hadj ↦ ⟨by by_contra hs; exact hx'.2 s hs hadj, hadj.symm⟩, (·.2.symm)⟩
      rw [hnb, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by by_cases h : G.Adj s x <;> simp [h, Sym2.eq_swap]
    rw [Finset.sum_congr rfl hx_eq, Finset.sum_comm]
    have hs_le : ∀ s ∈ S,
        ∑ x ∈ I, (if G.Adj s x then f s(s, x) else 0) ≤ incidentEdgeWeight G f s := fun s _ ↦ by
      rw [← Finset.sum_filter, incidentEdgeWeight_eq_sum_neighborSet]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hx ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hx).2) fun w hw _ ↦ ?_
      have hsw : G.Adj s w := (Set.Finite.mem_toFinset _).mp hw
      exact hf.nonneg hsw
    exact (Finset.sum_le_sum hs_le).trans <|
      (Finset.sum_le_sum fun s _ ↦ hf.incidentEdgeWeight_le_one s).trans_eq (by simp)
  have hS_le : ∑ s ∈ S, incidentEdgeWeight G f s ≤ (S.card : ℝ) :=
    (Finset.sum_le_sum fun s _ ↦ hf.incidentEdgeWeight_le_one s).trans_eq (by simp)
  have hR_le : ∑ r ∈ R, incidentEdgeWeight G f r ≤ (R.card : ℝ) :=
    (Finset.sum_le_sum fun r _ ↦ hf.incidentEdgeWeight_le_one r).trans_eq (by simp)
  have hcard_real : (S.card : ℝ) + (I.card : ℝ) + (R.card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hcard_part
  rw [hI_card] at hcard_real; linarith

/-- Every subset `S : Finset V` gives the fractional Berge–Tutte upper bound
`G.fractionalMatchingNumber ≤ (|V| - (i(G - S) - |S|)) / 2`. -/
theorem fractionalMatchingNumber_le_of_set (G : SimpleGraph V) (S : Finset V) :
    fractionalMatchingNumber G ≤
      ((Fintype.card V : ℝ) -
        (((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) - (S.card : ℝ))) / 2 :=
  fractionalMatchingNumber_le_of_forall fun _ hf ↦ by
    linarith [two_mul_totalEdgeWeight_le_card_sub_isolatedVertsCard_add_card hf S]

/-- Averages an oriented partial matching `M ⊆ V × V` supported on `G.Adj` across both orientations
of each undirected edge to obtain a `{0, 1/2, 1}`-valued fractional matching of `G`. -/
private lemma exists_halfIntegral_of_oriented_matching (G : SimpleGraph V) (M : Finset (V × V))
    (hM_adj : ∀ p ∈ M, G.Adj p.1 p.2)
    (hM_left : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q)
    (hM_right : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) :
    ∃ f : Sym2 V → ℝ,
      G.IsHalfIntegralFractionalMatching f ∧
      (∀ e ∉ G.edgeSet, f e = 0) ∧
      2 * G.totalEdgeWeight f = (M.card : ℝ) := by
  classical
  let pairFn : V → V → ℝ := fun u v ↦
    ((if (u, v) ∈ M then (1 : ℝ) else 0) + (if (v, u) ∈ M then (1 : ℝ) else 0)) / 2
  let f : Sym2 V → ℝ := Sym2.lift ⟨pairFn, fun u v ↦ by dsimp [pairFn]; ring⟩
  have hsupp : ∀ e ∉ G.edgeSet, f e = 0 := by
    intro e he; induction e using Sym2.ind with
    | _ u v =>
      simp [f, pairFn, show (u, v) ∉ M from fun hm ↦ he (hM_adj _ hm),
        show (v, u) ∉ M from fun hm ↦ he (hM_adj _ hm).symm]
  have hvals : ∀ e : Sym2 V,
      (f e = 0 ∨ f e = 1 / 2 ∨ f e = 1) ∧ (0 ≤ f e ∧ f e ≤ 1) := by
    intro e; induction e using Sym2.ind with
    | _ u v =>
      change (pairFn u v = 0 ∨ pairFn u v = 1 / 2 ∨ pairFn u v = 1) ∧
        (0 ≤ pairFn u v ∧ pairFn u v ≤ 1)
      dsimp only [pairFn]; split_ifs <;> norm_num
  have hcap : ∀ u : V, incidentEdgeWeight G f u ≤ 1 := fun u ↦ by
    rw [incidentEdgeWeight_eq_sum_neighborSet]
    let Nu := (Set.toFinite (G.neighborSet u)).toFinset
    have hsplit : ∑ v ∈ Nu, f s(u, v) =
        ((∑ v ∈ Nu, if (u, v) ∈ M then (1 : ℝ) else 0) +
         (∑ v ∈ Nu, if (v, u) ∈ M then (1 : ℝ) else 0)) / 2 := by
      simp_rw [show ∀ v, f s(u, v) = pairFn u v from fun _ ↦ rfl]
      dsimp only [pairFn]; rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h1 : ∑ v ∈ Nu, (if (u, v) ∈ M then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
        (Prod.mk.inj (hM_left (u, v₁) (Finset.mem_filter.mp hv₁).2
          (u, v₂) (Finset.mem_filter.mp hv₂).2 rfl)).2
    have h2 : ∑ v ∈ Nu, (if (v, u) ∈ M then (1 : ℝ) else 0) ≤ 1 := by
      rw [Finset.sum_boole]
      exact_mod_cast Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦
        (Prod.mk.inj (hM_right (v₁, u) (Finset.mem_filter.mp hv₁).2
          (v₂, u) (Finset.mem_filter.mp hv₂).2 rfl)).1
    linarith
  have htot : 2 * G.totalEdgeWeight f = (M.card : ℝ) := by
    rw [← sum_incidentEdgeWeight_eq_two_mul_totalEdgeWeight G f]
    have hinc_univ : ∀ u : V, incidentEdgeWeight G f u = ∑ v : V, pairFn u v := fun u ↦ by
      rw [incidentEdgeWeight_eq_sum_neighborSet, ← Finset.sum_subset (Finset.subset_univ _)]
      · rfl
      · exact fun v _ hv ↦ hsupp s(u, v) fun h ↦ hv ((Set.Finite.mem_toFinset _).mpr h)
    simp_rw [hinc_univ]
    have hsum1 : ∑ u : V, ∑ v : V, (if (u, v) ∈ M then (1 : ℝ) else 0) = (M.card : ℝ) := by
      rw [← Fintype.sum_prod_type', Finset.sum_boole]
      have hfilt : (Finset.univ.filter fun p : V × V ↦ p ∈ M) = M := by ext p; simp
      rw [hfilt]
    have hcomb : ∑ u : V, ∑ v : V, pairFn u v =
        ((∑ u : V, ∑ v : V, if (u, v) ∈ M then (1 : ℝ) else 0) +
         (∑ u : V, ∑ v : V, if (v, u) ∈ M then (1 : ℝ) else 0)) / 2 := by
      dsimp only [pairFn]; simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hcomb, hsum1, Finset.sum_comm (f := fun u v ↦ if (v, u) ∈ M then (1 : ℝ) else 0), hsum1]
    ring
  exact ⟨f, ⟨⟨fun e _ ↦ (hvals e).2, hcap⟩, fun e _ ↦ (hvals e).1⟩, hsupp, htot⟩

/-- Unified König–Berge attainment package: simultaneously produces an attaining half-integral
fractional matching `f`, an attaining Berge–Tutte barrier `S = C₀ ∩ C₁`, and the bipartite
double-cover identity `2 * G.fractionalMatchingNumber = G.bipartiteDoubleCover.matchingNumber`. -/
private lemma exists_konig_berge_attainment (G : SimpleGraph V) :
    ∃ (f : Sym2 V → ℝ) (S : Finset V),
      G.IsHalfIntegralFractionalMatching f ∧
      (∀ e ∉ G.edgeSet, f e = 0) ∧
      G.totalEdgeWeight f = fractionalMatchingNumber G ∧
      2 * fractionalMatchingNumber G = (G.bipartiteDoubleCover.matchingNumber : ℝ) ∧
      2 * fractionalMatchingNumber G =
        (Fintype.card V : ℝ) -
          (((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) - (S.card : ℝ)) := by
  classical
  obtain ⟨M, C₀, C₁, hM_adj, hM_left, hM_right, hcov, hMC, _⟩ := exists_konig_rel G.Adj
  obtain ⟨f, hf, hsupp, htot⟩ :=
    exists_halfIntegral_of_oriented_matching G M hM_adj hM_left hM_right
  let S : Finset V := C₀ ∩ C₁
  let U : Finset V := Finset.univ \ (C₀ ∪ C₁)
  have hU_sub : U ⊆ (Set.toFinite {v : V | v ∉ S ∧ ∀ w, w ∉ S → ¬ G.Adj v w}).toFinset := by
    intro x hx
    have hxU : x ∉ C₀ ∪ C₁ := (Finset.mem_sdiff.mp hx).2
    have hx0 : x ∉ C₀ := fun h ↦ hxU (Finset.mem_union_left _ h)
    have hx1 : x ∉ C₁ := fun h ↦ hxU (Finset.mem_union_right _ h)
    refine (Set.Finite.mem_toFinset _).mpr ⟨fun hS ↦ hx0 (Finset.mem_inter.mp hS).1, fun w hw ha ↦
      hw (Finset.mem_inter.mpr
        ⟨(hcov w x ha.symm).resolve_right hx1, (hcov x w ha).resolve_left hx0⟩)⟩
  have hU_le_iso : U.card ≤ (G.induce ((S : Set V)ᶜ)).isolatedVertsCard :=
    (G.isolatedVertsCard_induce_compl_eq_card S).symm ▸ Finset.card_le_card hU_sub
  have hU_card : U.card + (C₀ ∪ C₁).card = Fintype.card V := by
    simpa [U] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C₀ ∪ C₁))
  have hmod : (C₀ ∪ C₁).card + S.card = M.card := by
    simpa [S, hMC] using Finset.card_union_add_card_inter C₀ C₁
  have hlow_real : (Fintype.card V : ℝ) -
      (((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) - (S.card : ℝ)) ≤ (M.card : ℝ) := by
    have hlow_nat :
        Fintype.card V + S.card ≤ M.card + (G.induce ((S : Set V)ᶜ)).isolatedVertsCard := by
      omega
    have hcast : (Fintype.card V : ℝ) + (S.card : ℝ) ≤
        (M.card : ℝ) + ((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) := by
      exact_mod_cast hlow_nat
    linarith
  have hup := G.fractionalMatchingNumber_le_of_set S
  have hf_le := hf.1.totalEdgeWeight_le_fractionalMatchingNumber
  have hf_opt : G.totalEdgeWeight f = fractionalMatchingNumber G := by linarith
  have h2_eq_M : 2 * fractionalMatchingNumber G = (M.card : ℝ) := by linarith
  let emb : V × V ↪ {x : V ⊕ V | x.isLeft} × {y : V ⊕ V | y.isRight} :=
    ⟨fun p ↦ (⟨.inl p.1, Sum.isLeft_inl⟩, ⟨.inr p.2, Sum.isRight_inr⟩),
     fun _ _ h ↦ Prod.ext (Sum.inl.inj (Subtype.mk.inj (Prod.mk.inj h).1))
       (Sum.inr.inj (Subtype.mk.inj (Prod.mk.inj h).2))⟩
  obtain ⟨H, hH_match, hH_card⟩ := exists_isMatching_of_bipartite_pairs
    (G := G.bipartiteDoubleCover) (isBipartiteWith_bipartiteDoubleCover (G := G)).disjoint
    (M.map emb)
    (fun _ hx ↦ by rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hM_adj p hp)
    (fun _ hx _ hy hij ↦ by
      rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
      simp [emb, hM_left p hp q hq (Sum.inl.inj (Subtype.mk.inj hij))])
    (fun _ hx _ hy hij ↦ by
      rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
      simp [emb, hM_right p hp q hq (Sum.inr.inj (Subtype.mk.inj hij))])
  have hM_le_dc : M.card ≤ G.bipartiteDoubleCover.matchingNumber :=
    (Finset.card_map emb) ▸ hH_card ▸ hH_match.card_edgeSet_le_matchingNumber
  let C : Finset (V ⊕ V) := C₀.map .inl ∪ C₁.map .inr
  have hC_disj : Disjoint (C₀.map (.inl : V ↪ V ⊕ V)) (C₁.map (.inr : V ↪ V ⊕ V)) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  have hC_cov : G.bipartiteDoubleCover.IsVertexCover (C : Set (V ⊕ V)) := by
    rintro (u | u) (v | v) hadj
    · simp at hadj
    · exact (hcov u v hadj).imp
        (fun hu ↦ Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_map.mpr ⟨u, hu, rfl⟩)))
        (fun hv ↦ Finset.mem_coe.mpr (Finset.subset_union_right (Finset.mem_map.mpr ⟨v, hv, rfl⟩)))
    · exact ((hcov v u hadj.symm).symm).imp
        (fun hu ↦ Finset.mem_coe.mpr (Finset.subset_union_right (Finset.mem_map.mpr ⟨u, hu, rfl⟩)))
        (fun hv ↦ Finset.mem_coe.mpr (Finset.subset_union_left (Finset.mem_map.mpr ⟨v, hv, rfl⟩)))
    · simp at hadj
  have hdc_le_M : G.bipartiteDoubleCover.matchingNumber ≤ M.card := by
    have hreal := G.bipartiteDoubleCover.matchingNumber_le_fractionalMatchingNumber.trans
      (G.bipartiteDoubleCover.fractionalMatchingNumber_le_card_of_isVertexCover hC_cov)
    have htoFin : (Set.toFinite (C : Set (V ⊕ V))).toFinset = C := by ext x; simp
    rw [htoFin, Finset.card_union_of_disjoint hC_disj, Finset.card_map, Finset.card_map,
      ← hMC] at hreal
    exact_mod_cast hreal
  exact ⟨f, S, hf, hsupp, hf_opt, by rw [h2_eq_M, Nat.le_antisymm hdc_le_M hM_le_dc], by linarith⟩

/-- **Half-integrality and attainment of the fractional matching number.** Every finite simple graph
`G` admits a `{0, 1/2, 1}`-valued fractional matching `f` vanishing outside `G.edgeSet` and
attaining `G.totalEdgeWeight f = G.fractionalMatchingNumber`. -/
theorem exists_isHalfIntegralFractionalMatching_totalEdgeWeight_eq (G : SimpleGraph V) :
    ∃ f : Sym2 V → ℝ,
      G.IsHalfIntegralFractionalMatching f ∧
      (∀ e ∉ G.edgeSet, f e = 0) ∧
      G.totalEdgeWeight f = fractionalMatchingNumber G := by
  obtain ⟨f, _, hf, hsupp, htot, _, _⟩ := G.exists_konig_berge_attainment
  exact ⟨f, hf, hsupp, htot⟩

/-- Every finite simple graph `G` admits a fractional matching attaining
`G.fractionalMatchingNumber`. -/
theorem exists_isFractionalMatching_totalEdgeWeight_eq (G : SimpleGraph V) :
    ∃ f : Sym2 V → ℝ,
      IsFractionalMatching G f ∧ G.totalEdgeWeight f = fractionalMatchingNumber G := by
  obtain ⟨f, hf, _, htot⟩ := G.exists_isHalfIntegralFractionalMatching_totalEdgeWeight_eq
  exact ⟨f, hf.1, htot⟩

/-- `G` admits a fractional perfect matching (`PaperLib.SimpleGraph.IsFractionalPerfectMatching`)
if and only if `fractionalMatchingNumber G = |V| / 2`. -/
theorem exists_isPerfectFractionalMatching_iff_fractionalMatchingNumber_eq (G : SimpleGraph V) :
    (∃ f : Sym2 V → ℝ, PaperLib.SimpleGraph.IsFractionalPerfectMatching G f) ↔
      fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 := by
  refine ⟨fun ⟨_, hf⟩ ↦ hf.fractionalMatchingNumber_eq, fun hEq ↦ ?_⟩
  obtain ⟨f, hf, htot⟩ := G.exists_isFractionalMatching_totalEdgeWeight_eq
  exact ⟨f, hf, htot.trans hEq⟩

/-- Bridge between ambient `PaperLib.SimpleGraph.IsFractionalPerfectMatching` (`Sym2 V → ℝ`)
and `SimpleGraph.HasFractionalPerfectMatching` (`G.edgeSet → ℝ`,
`PaperLib.Combinatorics.GraphFactor.FractionalMatching`). -/
theorem exists_isPerfectFractionalMatching_iff_hasFractionalPerfectMatching
    (G : SimpleGraph V) :
    (∃ f : Sym2 V → ℝ, PaperLib.SimpleGraph.IsFractionalPerfectMatching G f) ↔
      G.HasFractionalPerfectMatching := by
  classical
  rw [hasFractionalPerfectMatching_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨restrictEdgeWeight G f,
      (isFractionalPerfectMatching_iff_restrictEdgeWeight G f).mp hf⟩
  · rintro ⟨h, hh⟩
    refine ⟨extendEdgeWeight G h,
      (isFractionalPerfectMatching_iff_restrictEdgeWeight G (extendEdgeWeight G h)).mpr ?_⟩
    simpa only [restrictEdgeWeight_extendEdgeWeight] using hh

/-- `G.HasFractionalPerfectMatching` holds if and only if `G.fractionalMatchingNumber = |V| / 2`. -/
theorem hasFractionalPerfectMatching_iff_fractionalMatchingNumber_eq (G : SimpleGraph V) :
    G.HasFractionalPerfectMatching ↔ fractionalMatchingNumber G = (Fintype.card V : ℝ) / 2 :=
  (G.exists_isPerfectFractionalMatching_iff_hasFractionalPerfectMatching).symm.trans
    G.exists_isPerfectFractionalMatching_iff_fractionalMatchingNumber_eq

/-- Twice the fractional matching number of `G` equals the integral matching number of its canonical
bipartite double cover `G.bipartiteDoubleCover` (`G × K₂`). -/
theorem two_mul_fractionalMatchingNumber_eq_matchingNumber_bipartiteDoubleCover
    (G : SimpleGraph V) :
    2 * fractionalMatchingNumber G = (G.bipartiteDoubleCover.matchingNumber : ℝ) :=
  (G.exists_konig_berge_attainment).choose_spec.choose_spec.2.2.2.1

/-- On the canonical bipartite double cover `G.bipartiteDoubleCover`, the vertex cover number equals
the integral matching number. -/
theorem vertexCoverNum_bipartiteDoubleCover_eq_matchingNumber {W : Type*} [Finite W]
    (G : SimpleGraph W) :
    G.bipartiteDoubleCover.vertexCoverNum = (G.bipartiteDoubleCover.matchingNumber : ℕ∞) :=
  isBipartite_bipartiteDoubleCover.vertexCoverNum_eq_matchingNumber

/-- Twice the fractional matching number of any finite simple graph `G` is a natural number. -/
theorem exists_nat_two_mul_fractionalMatchingNumber (G : SimpleGraph V) :
    ∃ k : ℕ, 2 * fractionalMatchingNumber G = (k : ℝ) :=
  ⟨G.bipartiteDoubleCover.matchingNumber,
    G.two_mul_fractionalMatchingNumber_eq_matchingNumber_bipartiteDoubleCover⟩

/-- Twice the fractional matching number of any finite simple graph `G` is an integer. -/
theorem exists_int_two_mul_fractionalMatchingNumber (G : SimpleGraph V) :
    ∃ k : ℤ, 2 * fractionalMatchingNumber G = (k : ℝ) :=
  ⟨(G.bipartiteDoubleCover.matchingNumber : ℤ), by
    exact_mod_cast G.two_mul_fractionalMatchingNumber_eq_matchingNumber_bipartiteDoubleCover⟩

/-- Attainment of the fractional Berge–Tutte bound: there exists `S : Finset V` such that
`2 * G.fractionalMatchingNumber = |V| - (i(G - S) - |S|)`. -/
theorem exists_finset_two_mul_fractionalMatchingNumber_eq (G : SimpleGraph V) :
    ∃ S : Finset V,
      2 * fractionalMatchingNumber G =
        (Fintype.card V : ℝ) -
          (((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℝ) - (S.card : ℝ)) := by
  obtain ⟨_, S, _, _, _, _, hS⟩ := G.exists_konig_berge_attainment
  exact ⟨S, hS⟩

/-- **Fractional Berge–Tutte theorem.** For every finite simple graph `G`,
`G.fractionalMatchingNumber = (|V| - max_{S ⊆ V} (i(G - S) - |S|)) / 2`. -/
theorem fractionalMatchingNumber_eq_berge (G : SimpleGraph V) :
    fractionalMatchingNumber G =
      ((Fintype.card V : ℝ) -
        (((Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty fun S ↦
          ((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℤ) - (S.card : ℤ) : ℤ) : ℝ)) / 2 := by
  obtain ⟨S₀, hS₀⟩ := G.exists_finset_two_mul_fractionalMatchingNumber_eq
  let φ : Finset V → ℤ := fun S ↦
    ((G.induce ((S : Set V)ᶜ)).isolatedVertsCard : ℤ) - (S.card : ℤ)
  have hsup_eq : (Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty φ = φ S₀ := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty φ fun S _ ↦ ?_)
      (Finset.le_sup' φ (Finset.mem_univ S₀))
    have hle := G.fractionalMatchingNumber_le_of_set S
    have hreal : (φ S : ℝ) ≤ (φ S₀ : ℝ) := by dsimp only [φ]; push_cast; linarith
    exact_mod_cast hreal
  rw [hsup_eq]; dsimp only [φ]; push_cast; linarith

/-- **Fractional Tutte criterion.** A finite simple graph `G` admits a fractional perfect matching
if and only if `(G.induce ((S : Set V)ᶜ)).isolatedVertsCard ≤ S.card` for every `S : Finset V`. -/
theorem exists_isPerfectFractionalMatching_iff_forall_isolatedVertsCard_le (G : SimpleGraph V) :
    (∃ f, PaperLib.SimpleGraph.IsFractionalPerfectMatching G f) ↔
      ∀ S : Finset V, (G.induce ((S : Set V)ᶜ)).isolatedVertsCard ≤ S.card :=
  G.exists_isPerfectFractionalMatching_iff_hasFractionalPerfectMatching.trans
    G.hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le
end BergeAndHalfIntegrality

/-! ### 4. Concrete Benchmark Witnesses -/

section Witnesses
/-- On the claw graph $K_{1, 3}$ (`starGraph (0 : Fin 4)`), removing the center `S = {0}` leaves
`3` isolated leaves, giving `i(G - S) - |S| = 3 - 1 = 2`, `(starGraph 0).fractionalMatchingNumber =
1`, and refuting the existence of a fractional perfect matching via the fractional Tutte
criterion. -/
theorem isolatedVertsCard_induce_compl_starGraph_fin_four_singleton :
    ((starGraph (0 : Fin 4)).induce
      ((({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ)).isolatedVertsCard = 3 ∧
    fractionalMatchingNumber (starGraph (0 : Fin 4)) = 1 ∧
    ¬ ∃ f : Sym2 (Fin 4) → ℝ,
      PaperLib.SimpleGraph.IsFractionalPerfectMatching (starGraph (0 : Fin 4)) f := by
  have hiso :
      ((starGraph (0 : Fin 4)).induce
        ((({0} : Finset (Fin 4)) : Set (Fin 4))ᶜ)).isolatedVertsCard = 3 := by
    rw [isolatedVertsCard_induce_compl_eq_card]
    have hset : (Set.toFinite {v : Fin 4 | v ∉ ({0} : Finset (Fin 4)) ∧
        ∀ w, w ∉ ({0} : Finset (Fin 4)) → ¬ (starGraph (0 : Fin 4)).Adj v w}).toFinset =
        {1, 2, 3} := by
      ext v; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; fin_cases v <;> decide
    rw [hset]; decide
  refine ⟨hiso, fractionalMatchingNumber_starGraph 0 (by decide), ?_⟩
  rw [exists_isPerfectFractionalMatching_iff_forall_isolatedVertsCard_le]
  intro hall; have h0 := hall {0}; rw [hiso] at h0; simp at h0

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))`, `k3HalfMatching` is a half-integral fractional perfect
matching, `2 * α_f(K₃) = 3 = ν(K₃ × K₂)` is odd, and `ν(K₃) = 1 < 3 / 2 = α_f(K₃)` strictly
separates `matchingNumber` from `fractionalMatchingNumber` on non-bipartite graphs. -/
theorem matchingNumber_lt_fractionalMatchingNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsHalfIntegralFractionalMatching k3HalfMatching ∧
    (⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 ∧
    fractionalMatchingNumber (⊤ : SimpleGraph (Fin 3)) = 3 / 2 ∧
    (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover.matchingNumber = 3 := by
  have hhalf : (⊤ : SimpleGraph (Fin 3)).IsHalfIntegralFractionalMatching k3HalfMatching := by
    refine ⟨isFractionalPerfectMatching_k3HalfMatching.isFractionalMatching, fun e he ↦ ?_⟩
    have hnd := (⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet he
    exact Or.inr (Or.inl (by simp [k3HalfMatching_apply, hnd]))
  have hfrac : fractionalMatchingNumber (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
    rw [fractionalMatchingNumber_top_of_two_le (by decide)]; norm_num
  have hmatch : (⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 := by
    refine le_antisymm (matchingNumber_le_iff_forall_isMatching.mpr fun M hM ↦ ?_) ?_
    · have h2 := PaperLib.SimpleGraph.Subgraph.IsMatching.two_mul_card_edgeSet_eq_card_verts hM
      have hle : (Set.toFinite M.verts).toFinset.card ≤ Fintype.card (Fin 3) :=
        Finset.card_le_univ _
      rw [Fintype.card_fin] at hle; omega
    · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
      have hsub := (Subgraph.IsMatching.subgraphOfAdj hadj).card_edgeSet_le_matchingNumber
      have hcard : (Set.toFinite ((⊤ : SimpleGraph (Fin 3)).subgraphOfAdj hadj).edgeSet).toFinset =
          {s(0, 1)} := by ext e; simp [edgeSet_subgraphOfAdj]
      rwa [hcard, Finset.card_singleton] at hsub
  have hdc : (⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover.matchingNumber = 3 := by
    have h2 := two_mul_fractionalMatchingNumber_eq_matchingNumber_bipartiteDoubleCover
      (⊤ : SimpleGraph (Fin 3))
    rw [hfrac] at h2
    have hreal : ((⊤ : SimpleGraph (Fin 3)).bipartiteDoubleCover.matchingNumber : ℝ) = 3 := by
      linarith
    exact_mod_cast hreal
  exact ⟨hhalf, hmatch, hfrac, hdc⟩

/-- On `K₄ = (⊤ : SimpleGraph (Fin 4))`, the uniform `1 / 3` edge weighting is a fractional perfect
matching that is not half-integral (`¬ IsHalfIntegralFractionalMatching`), separating arbitrary
optimal fractional matchings from `{0, 1/2, 1}`-valued fractional matchings. -/
theorem exists_isPerfectFractionalMatching_not_isHalfIntegral_top_fin_four :
    ∃ f : Sym2 (Fin 4) → ℝ,
      PaperLib.SimpleGraph.IsFractionalPerfectMatching (⊤ : SimpleGraph (Fin 4)) f ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsHalfIntegralFractionalMatching f := by
  let f : Sym2 (Fin 4) → ℝ := fun _ ↦ 1 / 3
  have hinc : ∀ v : Fin 4, incidentEdgeWeight (⊤ : SimpleGraph (Fin 4)) f v = 1 := fun v ↦ by
    rw [incidentEdgeWeight_eq_sum_neighborSet]
    have hnb : (Set.toFinite ((⊤ : SimpleGraph (Fin 4)).neighborSet v)).toFinset =
        (⊤ : SimpleGraph (Fin 4)).neighborFinset v := by ext w; simp
    rw [hnb, Finset.sum_const, card_neighborFinset_eq_degree, complete_graph_degree]; norm_num
  have hperf : PaperLib.SimpleGraph.IsFractionalPerfectMatching (⊤ : SimpleGraph (Fin 4)) f :=
    isFractionalPerfectMatching_iff_forall_incidentEdgeWeight_eq_one.mpr
      ⟨⟨fun _ _ ↦ by dsimp [f]; norm_num, fun v ↦ (hinc v).le⟩, hinc⟩
  refine ⟨f, hperf, fun hhalf ↦ ?_⟩
  have hadj : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := by decide
  rcases hhalf.eq_zero_or_half_or_one hadj with h | h | h <;> norm_num [f] at h
end Witnesses
end SimpleGraph

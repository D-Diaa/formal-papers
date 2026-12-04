module

public import PaperLib.Combinatorics.Domination.Locating
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Tactic.FinCases

/-!
# Neighborhood Complexity and Locating-Dominating Sets

Reusable foundations for closed-neighborhood traces, neighborhood complexity, and
locating-dominating bounds on canonical Mathlib `SimpleGraph` carriers:

- **Closed-neighborhood traces and neighborhood complexity**:
  `SimpleGraph.closedNeighborhoodTrace`, `SimpleGraph.closedNeighborhoodTrace_def`,
  `SimpleGraph.mem_closedNeighborhoodTrace`, `SimpleGraph.closedNeighborhoodTrace_subset_powerset`,
  `SimpleGraph.neighborhoodComplexityOn`, `SimpleGraph.neighborhoodComplexityOn_def`,
  `SimpleGraph.neighborhoodComplexityOn_le_card`,
  `SimpleGraph.neighborhoodComplexityOn_le_two_pow`, `SimpleGraph.neighborhoodComplexityOn_empty`,
  `SimpleGraph.neighborhoodComplexityOn_eq_card_iff_injective`,
  `SimpleGraph.Iso.neighborhoodComplexityOn_eq`, `SimpleGraph.neighborhoodComplexity`,
  `SimpleGraph.neighborhoodComplexity_def`, `SimpleGraph.neighborhoodComplexity_le_card`,
  `SimpleGraph.neighborhoodComplexity_le_two_pow`,
  `SimpleGraph.neighborhoodComplexityOn_le_neighborhoodComplexity`,
  `SimpleGraph.exists_finset_card_eq_neighborhoodComplexity`,
  `SimpleGraph.neighborhoodComplexity_eq_zero_of_card_lt`,
  `SimpleGraph.neighborhoodComplexity_zero_of_nonempty`,
  `SimpleGraph.Iso.neighborhoodComplexity_eq`.
- **Graph-surgery invariance on neighborhood complexity**:
  `SimpleGraph.filter_closedNeighborSet_deleteEdges_of_disjoint`,
  `SimpleGraph.closedNeighborhoodTrace_deleteEdges_of_disjoint`,
  `SimpleGraph.neighborhoodComplexityOn_deleteEdges_of_disjoint`,
  `SimpleGraph.neighborhoodComplexityOn_induce_compl_singleton_of_eq`,
  `SimpleGraph.neighborhoodComplexityOn_sum_bot_unit`,
  `SimpleGraph.neighborhoodComplexityOn_sum_bot_unit_of_mem`.
- **Locating-dominating bounds and characterizations**:
  `SimpleGraph.isLocatingDominatingSet_iff_closedNeighborSet`,
  `SimpleGraph.IsLocatingDominatingSet.locating`,
  `SimpleGraph.Iso.isLocatingDominatingSet_preimage_iff`,
  `SimpleGraph.one_le_locatingDominationNumber_of_nonempty`,
  `SimpleGraph.IsLocatingDominatingSet.card_le_neighborhoodComplexityOn_add`,
  `SimpleGraph.IsLocatingDominatingSet.card_le_neighborhoodComplexity_add`.
- **Concrete benchmarks**: `SimpleGraph.neighborhoodComplexity_pathGraph_three_one`,
  `SimpleGraph.locatingDominationNumber_pathGraph_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood Traces and Neighborhood Complexity -/

section NeighborhoodComplexity

variable {V W : Type*}

/-- Decidability of membership in the closed neighborhood `G.closedNeighborSet u`. -/
scoped instance instDecidableMemClosedNeighborSet (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u : V) : DecidablePred (· ∈ G.closedNeighborSet u) :=
  fun w ↦ decidable_of_iff' (w = u ∨ G.Adj u w) (G.mem_closedNeighborSet u w)

/-- The **closed-neighborhood trace** of `G` on a vertex finset `S`: the finset of all
intersections `N[u] ∩ S` as `u` varies over `V`. -/
noncomputable def closedNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical exact Finset.univ.image fun u ↦ S.filter (· ∈ G.closedNeighborSet u)

lemma closedNeighborhoodTrace_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [∀ u, DecidablePred (· ∈ G.closedNeighborSet u)] (S : Finset V) :
    G.closedNeighborhoodTrace S =
      Finset.univ.image fun u ↦ S.filter (· ∈ G.closedNeighborSet u) := by
  classical
  ext T
  simp [closedNeighborhoodTrace]

lemma mem_closedNeighborhoodTrace [Fintype V] (G : SimpleGraph V) (S T : Finset V) :
    T ∈ G.closedNeighborhoodTrace S ↔
      ∃ u : V, G.closedNeighborSet u ∩ (S : Set V) = (T : Set V) := by
  classical
  simp only [closedNeighborhoodTrace, Finset.mem_image, Finset.mem_univ, true_and]
  refine exists_congr fun u ↦ ?_
  rw [← Finset.coe_inj, Finset.coe_filter, Set.inter_comm]
  rfl

lemma closedNeighborhoodTrace_subset_powerset [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.closedNeighborhoodTrace S ⊆ S.powerset := by
  intro T hT
  rw [Finset.mem_powerset, ← Finset.coe_subset]
  obtain ⟨u, hu⟩ := (G.mem_closedNeighborhoodTrace S T).mp hT
  rw [← hu]
  exact Set.inter_subset_right

/-- The **neighborhood complexity** of `G` on a vertex finset `S`, defined as the cardinality of
`G.closedNeighborhoodTrace S`. -/
noncomputable def neighborhoodComplexityOn [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ℕ :=
  (G.closedNeighborhoodTrace S).card

lemma neighborhoodComplexityOn_def [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.neighborhoodComplexityOn S = (G.closedNeighborhoodTrace S).card := by
  rw [neighborhoodComplexityOn]

/-- The neighborhood complexity of `G` on `S` is at most `|V|`. -/
theorem neighborhoodComplexityOn_le_card [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.neighborhoodComplexityOn S ≤ Fintype.card V := by
  classical
  rw [neighborhoodComplexityOn_def, G.closedNeighborhoodTrace_def S]
  exact Finset.card_image_le.trans_eq Finset.card_univ

/-- The neighborhood complexity of `G` on `S` is at most `2 ^ |S|`. -/
theorem neighborhoodComplexityOn_le_two_pow [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    G.neighborhoodComplexityOn S ≤ 2 ^ S.card :=
  (Finset.card_le_card (G.closedNeighborhoodTrace_subset_powerset S)).trans_eq
    (Finset.card_powerset S)

/-- On a nonempty finite graph, the empty set has neighborhood complexity `1`. -/
@[simp]
lemma neighborhoodComplexityOn_empty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.neighborhoodComplexityOn ∅ = 1 := by
  rw [neighborhoodComplexityOn_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun T ↦ ?_⟩
  simp only [mem_closedNeighborhoodTrace, Finset.coe_empty, Set.inter_empty,
    Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ ↦ Finset.coe_injective (h.symm.trans Finset.coe_empty.symm),
    fun h ↦ ⟨Classical.arbitrary V, h ▸ Finset.coe_empty.symm⟩⟩

private lemma filter_mem_closedNeighborSet_eq_iff (G : SimpleGraph V) (S : Finset V) (u v : V)
    [DecidablePred (· ∈ G.closedNeighborSet u)] [DecidablePred (· ∈ G.closedNeighborSet v)] :
    S.filter (· ∈ G.closedNeighborSet u) = S.filter (· ∈ G.closedNeighborSet v) ↔
      G.closedNeighborSet u ∩ (S : Set V) = G.closedNeighborSet v ∩ (S : Set V) := by
  refine ⟨fun hEq ↦ Set.ext fun w ↦ ?_, fun hEq ↦ Finset.ext fun w ↦ ?_⟩
  · have hw := Finset.ext_iff.mp hEq w
    simp only [Finset.mem_filter] at hw
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hw.mp ⟨h2, h1⟩).2, (hw.mp ⟨h2, h1⟩).1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(hw.mpr ⟨h2, h1⟩).2, (hw.mpr ⟨h2, h1⟩).1⟩⟩
  · have hw := Set.ext_iff.mp hEq w
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hw.mp ⟨h2, h1⟩).1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (hw.mpr ⟨h2, h1⟩).1⟩⟩

/-- The neighborhood complexity of `G` on `S` equals `|V|` iff `u ↦ N[u] ∩ S` is injective. -/
theorem neighborhoodComplexityOn_eq_card_iff_injective [Fintype V] (G : SimpleGraph V)
    (S : Finset V) :
    G.neighborhoodComplexityOn S = Fintype.card V ↔
      Function.Injective fun u : V ↦ G.closedNeighborSet u ∩ (S : Set V) := by
  classical
  rw [neighborhoodComplexityOn_def, G.closedNeighborhoodTrace_def S, ← Finset.card_univ,
    Finset.card_image_iff]
  refine ⟨fun h u v hEq ↦ h (Finset.mem_univ u) (Finset.mem_univ v)
      ((filter_mem_closedNeighborSet_eq_iff G S u v).mpr hEq),
    fun h u _ v _ hEq ↦ h ((filter_mem_closedNeighborSet_eq_iff G S u v).mp hEq)⟩

private lemma coe_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (S : Set V) := by
  ext y
  simp

/-- Graph isomorphism preserves neighborhood complexity on any vertex finset. -/
theorem Iso.neighborhoodComplexityOn_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    G.neighborhoodComplexityOn S = H.neighborhoodComplexityOn (S.map e.toEquiv.toEmbedding) := by
  classical
  rw [neighborhoodComplexityOn_def, neighborhoodComplexityOn_def]
  refine Finset.card_bij (fun T _ ↦ T.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro T hT
    obtain ⟨u, hu⟩ := (G.mem_closedNeighborhoodTrace S T).mp hT
    refine (H.mem_closedNeighborhoodTrace _ _).mpr ⟨e u, ?_⟩
    rw [coe_map_iso, coe_map_iso, ← hu, Set.image_inter e.injective, e.image_closedNeighborSet]
  · intro T₁ _ T₂ _ hEq
    exact Finset.map_injective e.toEquiv.toEmbedding hEq
  · intro T' hT'
    obtain ⟨w, hw⟩ := (H.mem_closedNeighborhoodTrace _ T').mp hT'
    refine ⟨T'.map e.symm.toEquiv.toEmbedding,
      (G.mem_closedNeighborhoodTrace S _).mpr ⟨e.symm w, ?_⟩, ?_⟩
    · have hS : (S : Set V) = e.symm '' ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
        rw [coe_map_iso, Set.image_image]
        simp
      rw [coe_map_iso, hS, ← e.symm.image_closedNeighborSet w,
        ← Set.image_inter e.symm.injective, hw]
    · ext y
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨z, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
        fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

/-- The **$k$-neighborhood complexity** $\nu_k(G)$ of a finite graph `G`: the maximum of
`G.neighborhoodComplexityOn S` over all `k`-element vertex finsets `S` (`0` when `|V| < k`). -/
noncomputable def neighborhoodComplexity [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (Finset.univ.powersetCard k).sup G.neighborhoodComplexityOn

lemma neighborhoodComplexity_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.neighborhoodComplexity k = (Finset.univ.powersetCard k).sup G.neighborhoodComplexityOn := by
  rw [neighborhoodComplexity]

/-- The `k`-neighborhood complexity of `G` is at most `|V|`. -/
theorem neighborhoodComplexity_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.neighborhoodComplexity k ≤ Fintype.card V :=
  Finset.sup_le fun S _ ↦ G.neighborhoodComplexityOn_le_card S

/-- The `k`-neighborhood complexity of `G` is at most `2 ^ k`. -/
theorem neighborhoodComplexity_le_two_pow [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.neighborhoodComplexity k ≤ 2 ^ k :=
  Finset.sup_le fun S hS ↦
    (G.neighborhoodComplexityOn_le_two_pow S).trans_eq
      (by rw [(Finset.mem_powersetCard.mp hS).2])

/-- The neighborhood complexity of `G` on `S` is at most `G.neighborhoodComplexity S.card`. -/
lemma neighborhoodComplexityOn_le_neighborhoodComplexity [Fintype V] (G : SimpleGraph V)
    (S : Finset V) : G.neighborhoodComplexityOn S ≤ G.neighborhoodComplexity S.card :=
  Finset.le_sup (f := G.neighborhoodComplexityOn)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)

/-- For every `k ≤ |V|`, some `k`-element vertex finset achieves `G.neighborhoodComplexity k`. -/
theorem exists_finset_card_eq_neighborhoodComplexity [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ G.neighborhoodComplexityOn S = G.neighborhoodComplexity k := by
  obtain ⟨S₀, _, hS₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (hk.trans_eq Finset.card_univ.symm)
  have hne : (Finset.univ.powersetCard k : Finset (Finset V)).Nonempty :=
    ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S₀, hS₀⟩⟩
  obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup _ hne G.neighborhoodComplexityOn
  exact ⟨S, (Finset.mem_powersetCard.mp hS).2, hsup.symm⟩

/-- When `|V| < k`, there are no `k`-element vertex subsets, so `G.neighborhoodComplexity k = 0`. -/
@[simp]
lemma neighborhoodComplexity_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.neighborhoodComplexity k = 0 := by
  rw [neighborhoodComplexity_def,
    Finset.powersetCard_eq_empty.mpr (by simpa using hk), Finset.sup_empty]
  rfl

/-- On a nonempty finite graph, the `0`-neighborhood complexity equals `1`. -/
@[simp]
lemma neighborhoodComplexity_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.neighborhoodComplexity 0 = 1 := by
  simp [neighborhoodComplexity_def]

/-- Graph isomorphism preserves `k`-neighborhood complexity for every `k`. -/
theorem Iso.neighborhoodComplexity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.neighborhoodComplexity k = H.neighborhoodComplexity k := by
  by_cases hk : k ≤ Fintype.card V
  · refine le_antisymm ?_ ?_
    · obtain ⟨S, hcard, hval⟩ := G.exists_finset_card_eq_neighborhoodComplexity hk
      rw [← hval, e.neighborhoodComplexityOn_eq S]
      simpa [hcard] using
        H.neighborhoodComplexityOn_le_neighborhoodComplexity (S.map e.toEquiv.toEmbedding)
    · obtain ⟨T, hcard, hval⟩ :=
        H.exists_finset_card_eq_neighborhoodComplexity (hk.trans_eq e.card_eq)
      rw [← hval, e.symm.neighborhoodComplexityOn_eq T]
      simpa [hcard] using
        G.neighborhoodComplexityOn_le_neighborhoodComplexity (T.map e.symm.toEquiv.toEmbedding)
  · have hltV : Fintype.card V < k := Nat.lt_of_not_ge hk
    have hltW : Fintype.card W < k := e.card_eq ▸ hltV
    rw [G.neighborhoodComplexity_eq_zero_of_card_lt hltV,
      H.neighborhoodComplexity_eq_zero_of_card_lt hltW]

private lemma closedNeighborSet_inter_deleteEdges_eq {G : SimpleGraph V} {S : Set V}
    {E' : Set (Sym2 V)} (hE : ∀ e ∈ E', Disjoint (e : Set V) S) (u : V) :
    (G.deleteEdges E').closedNeighborSet u ∩ S = G.closedNeighborSet u ∩ S := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, deleteEdges_adj]
  refine and_congr_left fun hwS ↦ or_congr_right ?_
  refine ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, fun hmem ↦ ?_⟩⟩
  exact Set.disjoint_left.mp (hE s(u, w) hmem) (by simp) hwS

/-- Deleting edges with both endpoints outside `S` preserves `S.filter (· ∈ G.closedNeighborSet u)`
for every vertex `u`. -/
lemma filter_closedNeighborSet_deleteEdges_of_disjoint (G : SimpleGraph V)
    (S : Finset V) (E' : Set (Sym2 V))
    (hE : ∀ e ∈ E', Disjoint (e : Set V) (S : Set V)) (u : V)
    [DecidablePred (· ∈ (G.deleteEdges E').closedNeighborSet u)]
    [DecidablePred (· ∈ G.closedNeighborSet u)] :
    S.filter (· ∈ (G.deleteEdges E').closedNeighborSet u) =
      S.filter (· ∈ G.closedNeighborSet u) := by
  ext w
  have hw := Set.ext_iff.mp (closedNeighborSet_inter_deleteEdges_eq (G := G) hE u) w
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (hw.mp ⟨h2, h1⟩).1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (hw.mpr ⟨h2, h1⟩).1⟩⟩

/-- Deleting edges with both endpoints outside `S` preserves the closed-neighborhood trace on
`S`. -/
theorem closedNeighborhoodTrace_deleteEdges_of_disjoint [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (E' : Set (Sym2 V))
    (hE : ∀ e ∈ E', Disjoint (e : Set V) (S : Set V)) :
    (G.deleteEdges E').closedNeighborhoodTrace S = G.closedNeighborhoodTrace S := by
  ext T
  simp only [mem_closedNeighborhoodTrace, closedNeighborSet_inter_deleteEdges_eq hE]

/-- Deleting edges with both endpoints outside `S` preserves `G.neighborhoodComplexityOn S`. -/
theorem neighborhoodComplexityOn_deleteEdges_of_disjoint [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (E' : Set (Sym2 V))
    (hE : ∀ e ∈ E', Disjoint (e : Set V) (S : Set V)) :
    (G.deleteEdges E').neighborhoodComplexityOn S = G.neighborhoodComplexityOn S := by
  rw [neighborhoodComplexityOn_def, neighborhoodComplexityOn_def,
    G.closedNeighborhoodTrace_deleteEdges_of_disjoint S E' hE]

private lemma image_val_closedNeighborSet_induce_compl {G : SimpleGraph V} {S : Finset V}
    {u : V} (hu : u ∉ S) (x : ({u}ᶜ : Set V)) :
    Subtype.val ''
        ((G.induce ({u}ᶜ : Set V)).closedNeighborSet x ∩
          ((S.preimage Subtype.val Subtype.val_injective.injOn : Finset ({u}ᶜ : Set V)) :
            Set ({u}ᶜ : Set V))) =
      G.closedNeighborSet x.1 ∩ (S : Set V) := by
  ext w
  rw [Set.mem_image]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    rw [Finset.mem_coe, Finset.mem_preimage] at hy2
    rw [mem_closedNeighborSet, induce_adj] at hy1
    rcases hy1 with rfl | hadj
    · exact ⟨G.self_mem_closedNeighborSet y.1, hy2⟩
    · exact ⟨(G.mem_closedNeighborSet x.1 y.1).mpr (Or.inr hadj), hy2⟩
  · rcases hw with ⟨hw, hwS⟩
    have hwu : w ≠ u := fun hEq ↦ hu (hEq ▸ hwS)
    refine ⟨⟨w, hwu⟩, ⟨?_, Finset.mem_preimage.mpr hwS⟩, rfl⟩
    rw [mem_closedNeighborSet, induce_adj]
    rw [mem_closedNeighborSet] at hw
    exact hw.imp (fun hEq ↦ Subtype.ext hEq) id

/-- Deleting a vertex `u ∉ S` that shares its `S`-neighborhood trace with some `v ≠ u` preserves
neighborhood complexity on the preimage of `S` in `{u}ᶜ`. -/
theorem neighborhoodComplexityOn_induce_compl_singleton_of_eq [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (u : V) [Fintype ({u}ᶜ : Set V)] (hu : u ∉ S)
    (hv : ∃ v ≠ u, G.closedNeighborSet u ∩ (S : Set V) = G.closedNeighborSet v ∩ (S : Set V)) :
    (G.induce ({u}ᶜ : Set V)).neighborhoodComplexityOn
        (S.preimage Subtype.val Subtype.val_injective.injOn) =
      G.neighborhoodComplexityOn S := by
  classical
  let H := G.induce ({u}ᶜ : Set V)
  let S' : Finset ({u}ᶜ : Set V) := S.preimage Subtype.val Subtype.val_injective.injOn
  let emb : ({u}ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [neighborhoodComplexityOn_def, neighborhoodComplexityOn_def]
  refine Finset.card_bij (fun T' _ ↦ T'.map emb) ?_ ?_ ?_
  · intro T' hT'
    obtain ⟨x, hx⟩ := (H.mem_closedNeighborhoodTrace S' T').mp hT'
    refine (G.mem_closedNeighborhoodTrace S (T'.map emb)).mpr ⟨x.1, ?_⟩
    simp only [Finset.coe_map, emb, Function.Embedding.coeFn_mk]
    rw [← hx]
    exact (image_val_closedNeighborSet_induce_compl hu x).symm
  · intro T₁ _ T₂ _ hEq
    exact Finset.map_injective emb hEq
  · intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp (G.closedNeighborhoodTrace_subset_powerset S hT)
    obtain ⟨w, hw⟩ := (G.mem_closedNeighborhoodTrace S T).mp hT
    obtain ⟨x, hx⟩ : ∃ x : ({u}ᶜ : Set V), G.closedNeighborSet x.1 ∩ (S : Set V) = T := by
      by_cases hwu : w = u
      · obtain ⟨v, hvu, hEq⟩ := hv
        exact ⟨⟨v, hvu⟩, hEq.symm.trans (hwu ▸ hw)⟩
      · exact ⟨⟨w, hwu⟩, hw⟩
    have hmap : (T.preimage Subtype.val Subtype.val_injective.injOn).map emb = T := by
      ext z
      refine ⟨?_, fun hzT ↦ Finset.mem_map.mpr
        ⟨⟨z, fun hzu ↦ hu (hTS (hzu ▸ hzT))⟩, Finset.mem_preimage.mpr hzT, rfl⟩⟩
      intro hmem
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hmem
      exact Finset.mem_preimage.mp hy
    refine ⟨T.preimage Subtype.val Subtype.val_injective.injOn,
      (H.mem_closedNeighborhoodTrace S' _).mpr ⟨x, ?_⟩, hmap⟩
    apply Subtype.val_injective.image_injective
    rw [image_val_closedNeighborSet_induce_compl hu x, hx]
    have hcoe : Subtype.val ''
        ((T.preimage Subtype.val Subtype.val_injective.injOn : Finset ({u}ᶜ : Set V)) :
          Set ({u}ᶜ : Set V)) =
        (((T.preimage Subtype.val Subtype.val_injective.injOn).map emb : Finset V) : Set V) := by
      ext z
      simp [emb]
    rw [hcoe, hmap]

private lemma closedNeighborhoodTrace_sum_bot_unit [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) :
    (G ⊕g (⊥ : SimpleGraph Unit)).closedNeighborhoodTrace (S.map Function.Embedding.inl) =
      insert ∅ ((G.closedNeighborhoodTrace S).map
        (Finset.mapEmbedding Function.Embedding.inl).toEmbedding) := by
  ext T'
  rw [Finset.mem_insert, Finset.mem_map, mem_closedNeighborhoodTrace]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    rcases x with u | ⟨⟨⟩⟩
    · right
      let T : Finset V := T'.preimage Sum.inl Sum.inl_injective.injOn
      have hT_sub : (T' : Set (V ⊕ Unit)) ⊆ Set.range Sum.inl := by
        rw [← hx]
        intro z hz
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz.2)
        exact ⟨w, rfl⟩
      have hT_map : T.map Function.Embedding.inl = T' := by
        ext z
        simp only [T, Finset.mem_map, Finset.mem_preimage, Function.Embedding.inl_apply]
        refine ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz ↦ ?_⟩
        obtain ⟨w, rfl⟩ := hT_sub (Finset.mem_coe.mpr hz)
        exact ⟨w, hz, rfl⟩
      refine ⟨T, (G.mem_closedNeighborhoodTrace S T).mpr ⟨u, ?_⟩, hT_map⟩
      ext w
      have hmem := Set.ext_iff.mp hx (Sum.inl w)
      simp only [T, Set.mem_inter_iff, mem_closedNeighborSet, Finset.mem_coe, Finset.mem_map,
        Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, Finset.mem_preimage] at hmem ⊢
      simpa using hmem
    · left
      rw [← Finset.coe_inj, Finset.coe_empty, ← hx, Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz2)
      rw [mem_closedNeighborSet] at hz1
      rcases hz1 with hEq | hadj
      · simp at hEq
      · simp at hadj
  · rintro (rfl | ⟨T, hT, rfl⟩)
    · refine ⟨Sum.inr (), ?_⟩
      rw [Finset.coe_empty, Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz2)
      rw [mem_closedNeighborSet] at hz1
      rcases hz1 with hEq | hadj
      · simp at hEq
      · simp at hadj
    · obtain ⟨u, hu⟩ := (G.mem_closedNeighborhoodTrace S T).mp hT
      refine ⟨Sum.inl u, ?_⟩
      ext z
      rcases z with w | ⟨⟨⟩⟩
      · have hmem := Set.ext_iff.mp hu w
        simp only [Set.mem_inter_iff, mem_closedNeighborSet, Finset.mem_coe,
          RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
          Function.Embedding.inl_apply, Sum.inl.injEq, exists_eq_right, sum_adj_inl] at hmem ⊢
        exact hmem
      · simp [mem_closedNeighborSet]

/-- Adding an isolated vertex increases neighborhood complexity on `S` by `1` when `∅` is not
already a closed-neighborhood trace on `S`. -/
theorem neighborhoodComplexityOn_sum_bot_unit [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (h : ∅ ∉ G.closedNeighborhoodTrace S) :
    (G ⊕g (⊥ : SimpleGraph Unit)).neighborhoodComplexityOn (S.map Function.Embedding.inl) =
      G.neighborhoodComplexityOn S + 1 := by
  classical
  rw [neighborhoodComplexityOn_def, neighborhoodComplexityOn_def,
    G.closedNeighborhoodTrace_sum_bot_unit S]
  have hnot : (∅ : Finset (V ⊕ Unit)) ∉ (G.closedNeighborhoodTrace S).map
      (Finset.mapEmbedding (Function.Embedding.inl : V ↪ V ⊕ Unit)).toEmbedding := by
    rw [Finset.mem_map]
    rintro ⟨T, hT, hTeq⟩
    have hTempty : T = ∅ := by
      rw [← Finset.map_eq_empty (f := (Function.Embedding.inl : V ↪ V ⊕ Unit))]
      exact hTeq
    exact h (hTempty ▸ hT)
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map]

/-- Adding an isolated vertex preserves neighborhood complexity on `S` when `∅` already appears as
a closed-neighborhood trace on `S`. -/
theorem neighborhoodComplexityOn_sum_bot_unit_of_mem [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (h : ∅ ∈ G.closedNeighborhoodTrace S) :
    (G ⊕g (⊥ : SimpleGraph Unit)).neighborhoodComplexityOn (S.map Function.Embedding.inl) =
      G.neighborhoodComplexityOn S := by
  classical
  rw [neighborhoodComplexityOn_def, neighborhoodComplexityOn_def,
    G.closedNeighborhoodTrace_sum_bot_unit S]
  have hmem : (∅ : Finset (V ⊕ Unit)) ∈ (G.closedNeighborhoodTrace S).map
      (Finset.mapEmbedding (Function.Embedding.inl : V ↪ V ⊕ Unit)).toEmbedding :=
    Finset.mem_map.mpr ⟨∅, h, Finset.map_empty (Function.Embedding.inl : V ↪ V ⊕ Unit)⟩
  rw [Finset.insert_eq_of_mem hmem, Finset.card_map]

end NeighborhoodComplexity

/-! ### 2. Locating-Dominating Sets and Locating-Domination Number -/

section LocatingDominating

variable {V W : Type*}

private lemma closedNeighborSet_inter_eq_neighborSet_inter_of_notMem {G : SimpleGraph V}
    {S : Set V} {u : V} (hu : u ∉ S) : G.closedNeighborSet u ∩ S = G.neighborSet u ∩ S := by
  ext w
  simp only [Set.mem_inter_iff, mem_closedNeighborSet, mem_neighborSet]
  exact ⟨fun ⟨hw, hwS⟩ ↦ ⟨hw.resolve_left fun hwu ↦ hu (hwu ▸ hwS), hwS⟩,
    fun ⟨hadj, hwS⟩ ↦ ⟨Or.inr hadj, hwS⟩⟩

/-- Closed-neighborhood characterization of locating-dominating sets: `S` is locating-dominating
iff `S` dominates `G` and `u ↦ N[u] ∩ S` is injective on `Sᶜ`. -/
theorem isLocatingDominatingSet_iff_closedNeighborSet (G : SimpleGraph V) (S : Set V) :
    G.IsLocatingDominatingSet S ↔
      G.IsDominatingSet S ∧ Set.InjOn (fun u ↦ G.closedNeighborSet u ∩ S) Sᶜ := by
  rw [isLocatingDominatingSet_iff, isLocatingSet_iff, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv hEq ↦ ?_, fun h u hu v hv hEq ↦ ?_⟩
  · refine h hu hv ?_
    dsimp only at hEq
    rwa [← closedNeighborSet_inter_eq_neighborSet_inter_of_notMem hu,
      ← closedNeighborSet_inter_eq_neighborSet_inter_of_notMem hv]
  · refine h hu hv ?_
    dsimp only
    rwa [closedNeighborSet_inter_eq_neighborSet_inter_of_notMem hu,
      closedNeighborSet_inter_eq_neighborSet_inter_of_notMem hv]

/-- Distinction form of a locating-dominating set: distinct vertices outside `S` have distinct
open-neighborhood intersections with `S`. -/
lemma IsLocatingDominatingSet.locating {G : SimpleGraph V} {S : Set V}
    (h : G.IsLocatingDominatingSet S) ⦃u v : V⦄ (hu : u ∉ S) (hv : v ∉ S) (hne : u ≠ v) :
    G.neighborSet u ∩ S ≠ G.neighborSet v ∩ S :=
  fun hEq ↦ hne (isLocatingSet_iff.mp h.isLocatingSet hu hv hEq)

/-- Graph isomorphism preserves locating-dominating sets under preimages. -/
theorem Iso.isLocatingDominatingSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (T : Set W) :
    G.IsLocatingDominatingSet (e ⁻¹' T) ↔ H.IsLocatingDominatingSet T := by
  have hpre : e ⁻¹' T = e.symm '' T := Set.ext fun v ↦
    ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  rw [hpre, e.symm.isLocatingDominatingSet_image_iff]

/-- Every finite nonempty graph has locating-domination number at least `1`. -/
lemma one_le_locatingDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.locatingDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_locatingDominationNumber

/-- Order bound for locating-dominating sets: `|V| ≤ ν_G(S) + |S|`. -/
theorem IsLocatingDominatingSet.card_le_neighborhoodComplexityOn_add [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsLocatingDominatingSet (S : Set V)) :
    Fintype.card V ≤ G.neighborhoodComplexityOn S + S.card := by
  classical
  have hinj : Set.InjOn (fun u ↦ G.closedNeighborSet u ∩ (S : Set V)) (S : Set V)ᶜ :=
    ((G.isLocatingDominatingSet_iff_closedNeighborSet (S : Set V)).mp hS).2
  let f : V → Finset V := fun u ↦ S.filter (· ∈ G.closedNeighborSet u)
  have hmaps : ∀ u ∈ Finset.univ \ S, f u ∈ G.closedNeighborhoodTrace S := by
    intro u _
    rw [G.closedNeighborhoodTrace_def S]
    exact Finset.mem_image_of_mem f (Finset.mem_univ u)
  have hinjf : Set.InjOn f ↑(Finset.univ \ S) := by
    intro u hu v hv hEq
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    exact hinj hu hv ((filter_mem_closedNeighborSet_eq_iff G S u v).mp hEq)
  have hle : (Finset.univ \ S).card ≤ G.neighborhoodComplexityOn S :=
    Finset.card_le_card_of_injOn f hmaps hinjf
  have hsum : (Finset.univ \ S).card + S.card = Fintype.card V := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]
  omega

/-- Order bound via `|S|`-neighborhood complexity: `|V| ≤ ν_{|S|}(G) + |S|`. -/
theorem IsLocatingDominatingSet.card_le_neighborhoodComplexity_add [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsLocatingDominatingSet (S : Set V)) :
    Fintype.card V ≤ G.neighborhoodComplexity S.card + S.card :=
  hS.card_le_neighborhoodComplexityOn_add.trans
    (Nat.add_le_add_right (G.neighborhoodComplexityOn_le_neighborhoodComplexity S) S.card)

end LocatingDominating

/-! ### 3. Concrete Benchmarks -/

section Benchmarks

/-- Concrete neighborhood-complexity benchmark: `ν_1(P_3) = 2`. -/
theorem neighborhoodComplexity_pathGraph_three_one :
    (pathGraph 3).neighborhoodComplexity 1 = 2 := by
  refine le_antisymm (((pathGraph 3).neighborhoodComplexity_le_two_pow 1).trans_eq (by norm_num)) ?_
  have htrace : (pathGraph 3).closedNeighborhoodTrace ({0} : Finset (Fin 3)) = {{0}, ∅} := by
    ext T
    rw [mem_closedNeighborhoodTrace, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu⟩
      fin_cases u
      · left; rw [← Finset.coe_inj, Finset.coe_singleton, ← hu]
        ext x; simp [mem_closedNeighborSet]
      · left; rw [← Finset.coe_inj, Finset.coe_singleton, ← hu]
        ext x; simp [mem_closedNeighborSet, pathGraph_adj]
      · right; rw [← Finset.coe_inj, Finset.coe_empty, ← hu]
        ext x; simp [mem_closedNeighborSet, pathGraph_adj]
    · rintro (rfl | rfl)
      · exact ⟨0, by ext x; simp [mem_closedNeighborSet]⟩
      · exact ⟨2, by ext x; simp [mem_closedNeighborSet, pathGraph_adj]⟩
  have hcard : (pathGraph 3).neighborhoodComplexityOn ({0} : Finset (Fin 3)) = 2 := by
    rw [neighborhoodComplexityOn_def, htrace, Finset.card_pair (Finset.singleton_ne_empty 0)]
  exact hcard ▸ (pathGraph 3).neighborhoodComplexityOn_le_neighborhoodComplexity {0}

private lemma isLocatingDominatingSet_pathGraph_three_pair :
    (pathGraph 3).IsLocatingDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  rw [isLocatingDominatingSet_iff, isLocatingSet_iff]
  refine ⟨fun u hu v hv hEq ↦ ?_, fun u hu ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all
  · fin_cases u
    · simp at hu
    · exact ⟨0, by simp, by simp [pathGraph_adj]⟩
    · simp at hu

/-- Concrete locating-domination benchmark: `γ^LD(P_3) = 2`. -/
theorem locatingDominationNumber_pathGraph_three :
    (pathGraph 3).locatingDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · exact ((pathGraph 3).locatingDominationNumber_le_of_isLocatingDominatingSet
      isLocatingDominatingSet_pathGraph_three_pair).trans_eq (Finset.card_pair (by decide))
  · obtain ⟨S, hS, hcard⟩ :=
      (pathGraph 3).exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
    rw [← hcard]
    by_contra! hlt
    have hcases : S.card = 0 ∨ S.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty] at hS
      simpa using hS.isDominatingSet
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp h1
      fin_cases c
      · obtain ⟨w, hw, hadj⟩ := hS.isDominatingSet 2 (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw
        simp [pathGraph_adj] at hadj
      · apply hS.locating (u := 0) (v := 2) (by simp) (by simp) (by decide)
        ext x
        simp [pathGraph_adj]
      · obtain ⟨w, hw, hadj⟩ := hS.isDominatingSet 0 (by simp)
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hw
        subst hw
        simp [pathGraph_adj] at hadj

end Benchmarks

end SimpleGraph

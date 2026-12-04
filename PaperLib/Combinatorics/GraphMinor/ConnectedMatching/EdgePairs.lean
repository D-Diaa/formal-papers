module

public import PaperLib.Combinatorics.GraphMinor.ConnectedMatching.Basic

/-!
# Subset Adjacency and Non-Adjacent Edge Pairs in Matchings

This module extends `PaperLib.Combinatorics.GraphMinor.ConnectedMatching.Basic` with subset
adjacency and the partition of edge pairs of a finite edge set into adjacent and non-adjacent
pairs:

1. **Subset adjacency (`PaperLib.SimpleGraph.AreAdjSubsets`)**: adjacency between two vertex subsets
   `A, B : Set V`, symmetry, monotonicity in subsets and spanning supergraphs, preservation and
   reflection under graph embeddings and isomorphisms, empty-set simplification, and the bridge
   `PaperLib.SimpleGraph.isConnectedMatching_iff_areAdjSubsets` characterizing
   `PaperLib.SimpleGraph.IsConnectedMatching`.
2. **Non-adjacent and adjacent edge pairs (`PaperLib.SimpleGraph.nonAdjEdgePairs`,
   `PaperLib.SimpleGraph.adjEdgePairs`)**: complementary partition of `M.powersetCard 2`,
   cardinality sum `|nonAdjEdgePairs| + |adjEdgePairs| = M.card.choose 2`, characterization of
   connected matchings via `nonAdjEdgePairs G M = ∅`, monotonicity/antitonicity in the graph and
   edge set, and preservation under graph embeddings
   (`PaperLib.SimpleGraph.Embedding.card_nonAdjEdgePairs_map`).
3. **Concrete witnesses**: exact evaluations on $K_4$
   (`PaperLib.SimpleGraph.nonAdjEdgePairs_completeGraph_fin_four`) and $K_2 \oplus_g K_2$
   (`PaperLib.SimpleGraph.nonAdjEdgePairs_sum_completeGraph_fin_two`).

## Main declarations

- `PaperLib.SimpleGraph.AreAdjSubsets`, `PaperLib.SimpleGraph.areAdjSubsets_def`,
  `PaperLib.SimpleGraph.areAdjSubsets_iff`, `PaperLib.SimpleGraph.AreAdjSubsets.symm`,
  `PaperLib.SimpleGraph.areAdjSubsets_comm`, `PaperLib.SimpleGraph.AreAdjSubsets.mono_left`,
  `PaperLib.SimpleGraph.AreAdjSubsets.mono_right`, `PaperLib.SimpleGraph.AreAdjSubsets.of_le`,
  `PaperLib.SimpleGraph.Embedding.areAdjSubsets_image_iff`,
  `PaperLib.SimpleGraph.Iso.areAdjSubsets_image_iff`,
  `PaperLib.SimpleGraph.areAdjSubsets_empty_left`,
  `PaperLib.SimpleGraph.areAdjSubsets_empty_right`,
  `PaperLib.SimpleGraph.isConnectedMatching_iff_areAdjSubsets`.
- `PaperLib.SimpleGraph.nonAdjEdgePairs`, `PaperLib.SimpleGraph.adjEdgePairs`,
  `PaperLib.SimpleGraph.mem_nonAdjEdgePairs`, `PaperLib.SimpleGraph.mem_adjEdgePairs`,
  `PaperLib.SimpleGraph.pair_mem_nonAdjEdgePairs`, `PaperLib.SimpleGraph.pair_mem_adjEdgePairs`,
  `PaperLib.SimpleGraph.disjoint_nonAdjEdgePairs_adjEdgePairs`,
  `PaperLib.SimpleGraph.nonAdjEdgePairs_union_adjEdgePairs`,
  `PaperLib.SimpleGraph.card_nonAdjEdgePairs_add_card_adjEdgePairs`,
  `PaperLib.SimpleGraph.card_nonAdjEdgePairs_le_choose_two`,
  `PaperLib.SimpleGraph.card_adjEdgePairs_le_choose_two`,
  `PaperLib.SimpleGraph.IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty`,
  `PaperLib.SimpleGraph.isConnectedMatching_coe_iff_nonAdjEdgePairs_eq_empty`,
  `PaperLib.SimpleGraph.nonAdjEdgePairs_anti_graph`,
  `PaperLib.SimpleGraph.adjEdgePairs_mono_graph`,
  `PaperLib.SimpleGraph.nonAdjEdgePairs_mono_edge`,
  `PaperLib.SimpleGraph.adjEdgePairs_mono_edge`,
  `PaperLib.SimpleGraph.Embedding.card_nonAdjEdgePairs_map`.
- `PaperLib.SimpleGraph.nonAdjEdgePairs_completeGraph_fin_four`,
  `PaperLib.SimpleGraph.nonAdjEdgePairs_sum_completeGraph_fin_two`.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* M. D. Plummer, M. Stiebitz, and B. Toft, *On a special case of Hadwiger's conjecture*,
  Discussiones Mathematicae Graph Theory (2003), `doi:10.7151/dmgt.1206`.
* K. Kawarabayashi, M. D. Plummer, and B. Toft, *Improvements of the theorem of Duchet and
  Meyniel on Hadwiger's conjecture*, Journal of Combinatorial Theory, Series B (2005),
  `doi:10.1016/j.jctb.2005.04.001`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Subset Adjacency -/

section SubsetAdjacency

variable {V W : Type*}

/-- Two vertex subsets `A, B : Set V` are **adjacent** in `G` if there exist `u ∈ A` and `v ∈ B`
such that `G.Adj u v`. -/
@[expose] def AreAdjSubsets (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, G.Adj u v

/-- Definitional expansion of `PaperLib.SimpleGraph.AreAdjSubsets`. -/
lemma areAdjSubsets_def (G : SimpleGraph V) (A B : Set V) :
    AreAdjSubsets G A B = ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := rfl

/-- Characterization of `PaperLib.SimpleGraph.AreAdjSubsets`. -/
@[grind =]
lemma areAdjSubsets_iff (G : SimpleGraph V) (A B : Set V) :
    AreAdjSubsets G A B ↔ ∃ u ∈ A, ∃ v ∈ B, G.Adj u v := Iff.rfl

/-- Subset adjacency is symmetric. -/
lemma AreAdjSubsets.symm {G : SimpleGraph V} {A B : Set V} (h : AreAdjSubsets G A B) :
    AreAdjSubsets G B A :=
  let ⟨u, hu, v, hv, huv⟩ := h; ⟨v, hv, u, hu, huv.symm⟩

/-- Subset adjacency is commutative in its two subset arguments. -/
lemma areAdjSubsets_comm (G : SimpleGraph V) (A B : Set V) :
    AreAdjSubsets G A B ↔ AreAdjSubsets G B A :=
  ⟨AreAdjSubsets.symm, AreAdjSubsets.symm⟩

/-- Subset adjacency is monotone in the left subset argument. -/
lemma AreAdjSubsets.mono_left {G : SimpleGraph V} {A A' B : Set V} (h : AreAdjSubsets G A B)
    (hAA' : A ⊆ A') : AreAdjSubsets G A' B :=
  let ⟨u, hu, v, hv, huv⟩ := h; ⟨u, hAA' hu, v, hv, huv⟩

/-- Subset adjacency is monotone in the right subset argument. -/
lemma AreAdjSubsets.mono_right {G : SimpleGraph V} {A B B' : Set V} (h : AreAdjSubsets G A B)
    (hBB' : B ⊆ B') : AreAdjSubsets G A B' :=
  let ⟨u, hu, v, hv, huv⟩ := h; ⟨u, hu, v, hBB' hv, huv⟩

/-- Subset adjacency is monotone in the spanning subgraph order. -/
lemma AreAdjSubsets.of_le {G H : SimpleGraph V} {A B : Set V} (h : AreAdjSubsets G A B)
    (hGH : G ≤ H) : AreAdjSubsets H A B :=
  let ⟨u, hu, v, hv, huv⟩ := h; ⟨u, hu, v, hv, hGH huv⟩

/-- Graph embeddings preserve and reflect subset adjacency on vertex images. -/
lemma Embedding.areAdjSubsets_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H)
    (A B : Set V) : AreAdjSubsets H (f '' A) (f '' B) ↔ AreAdjSubsets G A B := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv⟩
    exact ⟨u, hu, v, hv, f.map_rel_iff.mp huv⟩
  · rintro ⟨u, hu, v, hv, huv⟩
    exact ⟨f u, Set.mem_image_of_mem f hu, f v, Set.mem_image_of_mem f hv, f.map_rel_iff.mpr huv⟩

/-- Graph isomorphisms preserve and reflect subset adjacency. -/
lemma Iso.areAdjSubsets_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : AreAdjSubsets H (e '' A) (e '' B) ↔ AreAdjSubsets G A B :=
  Embedding.areAdjSubsets_image_iff e.toEmbedding A B

/-- No vertex subset is adjacent to the empty set on the left. -/
lemma areAdjSubsets_empty_left (G : SimpleGraph V) (B : Set V) : ¬ AreAdjSubsets G ∅ B := by
  rintro ⟨_, hu, _⟩; exact Set.notMem_empty _ hu

/-- No vertex subset is adjacent to the empty set on the right. -/
lemma areAdjSubsets_empty_right (G : SimpleGraph V) (A : Set V) : ¬ AreAdjSubsets G A ∅ := by
  rintro ⟨_, _, _, hv, _⟩; exact Set.notMem_empty _ hv

/-- Characterization of `PaperLib.SimpleGraph.IsConnectedMatching` in terms of
`PaperLib.SimpleGraph.AreAdjSubsets`. -/
theorem isConnectedMatching_iff_areAdjSubsets (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsConnectedMatching G M ↔
      G.IsMatchingSet M ∧ M.Pairwise fun e f ↦ AreAdjSubsets G (e : Set V) (f : Set V) := by
  rw [isConnectedMatching_iff]
  rfl

end SubsetAdjacency

/-! ### 2. Non-Adjacent and Adjacent Edge Pairs -/

section EdgePairs

variable {V W : Type*}

/-- The finset of unordered pairs `{e, f}` of distinct vertex pairs in `M` whose vertex sets are
not adjacent in `G`. -/
noncomputable def nonAdjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (M.powersetCard 2).filter fun p ↦
    ∃ e ∈ p, ∃ f ∈ p, e ≠ f ∧ ¬ AreAdjSubsets G (e : Set V) (f : Set V)

/-- The finset of unordered pairs `{e, f}` of distinct vertex pairs in `M` whose vertex sets are
adjacent in `G`. -/
noncomputable def adjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (M.powersetCard 2).filter fun p ↦
    ∀ e ∈ p, ∀ f ∈ p, e ≠ f → AreAdjSubsets G (e : Set V) (f : Set V)

/-- Membership characterization for `PaperLib.SimpleGraph.nonAdjEdgePairs`. -/
@[simp, grind =]
lemma mem_nonAdjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M p : Finset (Sym2 V)) :
    p ∈ nonAdjEdgePairs G M ↔
      p ⊆ M ∧ p.card = 2 ∧
        ∃ e ∈ p, ∃ f ∈ p, e ≠ f ∧ ¬ AreAdjSubsets G (e : Set V) (f : Set V) := by
  classical simp [nonAdjEdgePairs, Finset.mem_powersetCard, and_assoc]

/-- Membership characterization for `PaperLib.SimpleGraph.adjEdgePairs`. -/
@[simp, grind =]
lemma mem_adjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M p : Finset (Sym2 V)) :
    p ∈ adjEdgePairs G M ↔
      p ⊆ M ∧ p.card = 2 ∧
        ∀ e ∈ p, ∀ f ∈ p, e ≠ f → AreAdjSubsets G (e : Set V) (f : Set V) := by
  classical simp [adjEdgePairs, Finset.mem_powersetCard, and_assoc]

/-- Characterization of two-element sets `{e, f}` belonging to
`PaperLib.SimpleGraph.nonAdjEdgePairs`. -/
lemma pair_mem_nonAdjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (e f : Sym2 V) :
    {e, f} ∈ nonAdjEdgePairs G M ↔
      e ∈ M ∧ f ∈ M ∧ e ≠ f ∧ ¬ AreAdjSubsets G (e : Set V) (f : Set V) := by
  rw [mem_nonAdjEdgePairs]
  refine ⟨fun ⟨hsub, hcard, a, ha, b, hb, hab, hna⟩ ↦ ?_, fun ⟨he, hf, hef, hna⟩ ↦ ?_⟩
  · have hef : e ≠ f := fun h ↦ by subst h; simp at hcard
    refine ⟨hsub (by simp), hsub (by simp), hef, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hna
    · exact fun h ↦ hna h.symm
    · exact (hab rfl).elim
  · refine ⟨Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩,
      Finset.card_pair hef, e, by simp, f, by simp, hef, hna⟩

/-- Characterization of two-element sets `{e, f}` belonging to
`PaperLib.SimpleGraph.adjEdgePairs`. -/
lemma pair_mem_adjEdgePairs [DecidableEq V] (G : SimpleGraph V) (M : Finset (Sym2 V))
    (e f : Sym2 V) :
    {e, f} ∈ adjEdgePairs G M ↔
      e ∈ M ∧ f ∈ M ∧ e ≠ f ∧ AreAdjSubsets G (e : Set V) (f : Set V) := by
  rw [mem_adjEdgePairs]
  refine ⟨fun ⟨hsub, hcard, hadj⟩ ↦ ?_, fun ⟨he, hf, hef, hadj⟩ ↦ ?_⟩
  · have hef : e ≠ f := fun h ↦ by subst h; simp at hcard
    exact ⟨hsub (by simp), hsub (by simp), hef, hadj e (by simp) f (by simp) hef⟩
  · refine ⟨Finset.insert_subset_iff.mpr ⟨he, Finset.singleton_subset_iff.mpr hf⟩,
      Finset.card_pair hef, fun a ha b hb hab ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hadj
    · exact hadj.symm
    · exact (hab rfl).elim

/-- The non-adjacent and adjacent edge pairs of `M` are disjoint. -/
lemma disjoint_nonAdjEdgePairs_adjEdgePairs [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : Disjoint (nonAdjEdgePairs G M) (adjEdgePairs G M) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨_, _, e, he, f, hf, hef, hna⟩ := (mem_nonAdjEdgePairs G M p).mp hp₁
  obtain ⟨_, _, hadj⟩ := (mem_adjEdgePairs G M p).mp hp₂
  exact hna (hadj e he f hf hef)

/-- The non-adjacent and adjacent edge pairs partition `M.powersetCard 2`. -/
lemma nonAdjEdgePairs_union_adjEdgePairs [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) : nonAdjEdgePairs G M ∪ adjEdgePairs G M = M.powersetCard 2 := by
  ext p
  simp only [Finset.mem_union, mem_nonAdjEdgePairs, mem_adjEdgePairs, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩), fun ⟨hsub, hcard⟩ ↦ ?_⟩
  by_cases h : ∃ e ∈ p, ∃ f ∈ p, e ≠ f ∧ ¬ AreAdjSubsets G (e : Set V) (f : Set V)
  · exact Or.inl ⟨hsub, hcard, h⟩
  · push Not at h
    exact Or.inr ⟨hsub, hcard, h⟩

/-- The cardinalities of non-adjacent and adjacent edge pairs sum to `M.card.choose 2`. -/
theorem card_nonAdjEdgePairs_add_card_adjEdgePairs [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    (nonAdjEdgePairs G M).card + (adjEdgePairs G M).card = M.card.choose 2 := by
  rw [← Finset.card_union_of_disjoint (disjoint_nonAdjEdgePairs_adjEdgePairs G M),
    nonAdjEdgePairs_union_adjEdgePairs, Finset.card_powersetCard]

/-- The number of non-adjacent edge pairs in `M` is at most `M.card.choose 2`. -/
theorem card_nonAdjEdgePairs_le_choose_two [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    (nonAdjEdgePairs G M).card ≤ M.card.choose 2 := by
  have h := card_nonAdjEdgePairs_add_card_adjEdgePairs G M
  omega

/-- The number of adjacent edge pairs in `M` is at most `M.card.choose 2`. -/
theorem card_adjEdgePairs_le_choose_two [DecidableEq V] (G : SimpleGraph V)
    (M : Finset (Sym2 V)) :
    (adjEdgePairs G M).card ≤ M.card.choose 2 := by
  have h := card_nonAdjEdgePairs_add_card_adjEdgePairs G M
  omega

/-- A finite matching `M` is a connected matching iff `PaperLib.SimpleGraph.nonAdjEdgePairs G M`
is empty. -/
theorem IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsMatchingSet (M : Set (Sym2 V))) :
    IsConnectedMatching G (M : Set (Sym2 V)) ↔ nonAdjEdgePairs G M = ∅ := by
  rw [isConnectedMatching_iff_areAdjSubsets, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun ⟨_, hpair⟩ p hp ↦ ?_, fun hemp ↦ ⟨hM, fun e he f hf hef ↦ ?_⟩⟩
  · obtain ⟨hsub, _, e, he, f, hf, hef, hna⟩ := (mem_nonAdjEdgePairs G M p).mp hp
    exact hna (hpair (hsub he) (hsub hf) hef)
  · by_contra hna
    exact hemp {e, f} ((pair_mem_nonAdjEdgePairs G M e f).mpr ⟨he, hf, hef, hna⟩)

/-- A finite edge set `M` is a connected matching iff it is a matching set with no non-adjacent
edge pairs in `G`. -/
theorem isConnectedMatching_coe_iff_nonAdjEdgePairs_eq_empty [DecidableEq V]
    (G : SimpleGraph V) (M : Finset (Sym2 V)) :
    IsConnectedMatching G (M : Set (Sym2 V)) ↔
      G.IsMatchingSet (M : Set (Sym2 V)) ∧ nonAdjEdgePairs G M = ∅ :=
  ⟨fun h ↦ ⟨h.isMatchingSet,
      (IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty h.isMatchingSet).mp h⟩,
    fun ⟨hM, hemp⟩ ↦ (IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty hM).mpr hemp⟩

/-- Non-adjacent edge pairs are antitone in the spanning subgraph order. -/
lemma nonAdjEdgePairs_anti_graph [DecidableEq V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (M : Finset (Sym2 V)) : nonAdjEdgePairs H M ⊆ nonAdjEdgePairs G M := by
  intro p hp
  obtain ⟨hsub, hcard, e, he, f, hf, hef, hna⟩ := (mem_nonAdjEdgePairs H M p).mp hp
  exact (mem_nonAdjEdgePairs G M p).mpr ⟨hsub, hcard, e, he, f, hf, hef, fun h ↦ hna (h.of_le hGH)⟩

/-- Adjacent edge pairs are monotone in the spanning subgraph order. -/
lemma adjEdgePairs_mono_graph [DecidableEq V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (M : Finset (Sym2 V)) : adjEdgePairs G M ⊆ adjEdgePairs H M := by
  intro p hp
  obtain ⟨hsub, hcard, hadj⟩ := (mem_adjEdgePairs G M p).mp hp
  exact (mem_adjEdgePairs H M p).mpr
    ⟨hsub, hcard, fun e he f hf hef ↦ (hadj e he f hf hef).of_le hGH⟩

/-- Non-adjacent edge pairs are monotone in the edge finset `M`. -/
lemma nonAdjEdgePairs_mono_edge [DecidableEq V] (G : SimpleGraph V) {M N : Finset (Sym2 V)}
    (hMN : M ⊆ N) : nonAdjEdgePairs G M ⊆ nonAdjEdgePairs G N := by
  intro p hp
  obtain ⟨hsub, hcard, hna⟩ := (mem_nonAdjEdgePairs G M p).mp hp
  exact (mem_nonAdjEdgePairs G N p).mpr ⟨hsub.trans hMN, hcard, hna⟩

/-- Adjacent edge pairs are monotone in the edge finset `M`. -/
lemma adjEdgePairs_mono_edge [DecidableEq V] (G : SimpleGraph V) {M N : Finset (Sym2 V)}
    (hMN : M ⊆ N) : adjEdgePairs G M ⊆ adjEdgePairs G N := by
  intro p hp
  obtain ⟨hsub, hcard, hadj⟩ := (mem_adjEdgePairs G M p).mp hp
  exact (mem_adjEdgePairs G N p).mpr ⟨hsub.trans hMN, hcard, hadj⟩

private lemma coe_sym2_map_eq_image (f : V → W) (e : Sym2 V) :
    ((Sym2.map f e : Sym2 W) : Set W) = f '' (e : Set V) := by
  ext w; simp [Sym2.mem_map]

/-- Graph embeddings preserve the number of non-adjacent edge pairs in any finset `M`. -/
theorem Embedding.card_nonAdjEdgePairs_map [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) (M : Finset (Sym2 V)) :
    (nonAdjEdgePairs H (M.map f.toEmbedding.sym2Map)).card = (nonAdjEdgePairs G M).card := by
  let g := f.toEmbedding.sym2Map
  refine Eq.symm (Finset.card_bij (fun p _ ↦ p.map g) ?_ ?_ ?_)
  · intro p hp
    obtain ⟨hsub, hcard, e, he, e', he', hee', hna⟩ := (mem_nonAdjEdgePairs G M p).mp hp
    refine (mem_nonAdjEdgePairs H _ _).mpr ⟨Finset.map_subset_map.mpr hsub, by simp [hcard],
      g e, Finset.mem_map_of_mem g he, g e', Finset.mem_map_of_mem g he',
      fun heq ↦ hee' (g.injective heq), ?_⟩
    change ¬ AreAdjSubsets H ((Sym2.map f e : Sym2 W) : Set W)
      ((Sym2.map f e' : Sym2 W) : Set W)
    rw [coe_sym2_map_eq_image, coe_sym2_map_eq_image, Embedding.areAdjSubsets_image_iff f]
    exact hna
  · intro p₁ _ p₂ _ h
    exact Finset.map_injective g h
  · intro q hq
    obtain ⟨hsub, hcard, e', he', e'', he'', hee'', hna⟩ := (mem_nonAdjEdgePairs H _ q).mp hq
    have hq_rng : ∀ x ∈ q, x ∈ Set.range g := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (hsub hx)
      exact ⟨y, rfl⟩
    let p : Finset (Sym2 V) := q.preimage g (g.injective.injOn)
    have hpmap : p.map g = q := by
      ext x
      simp only [p, Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ by
        obtain ⟨y, hy⟩ := hq_rng x hx
        exact ⟨y, hy.symm ▸ hx, hy⟩⟩
    have hp_sub : p ⊆ M := by
      intro x hx
      have hx' : g x ∈ q := Finset.mem_preimage.mp hx
      obtain ⟨y, hyM, hy⟩ := Finset.mem_map.mp (hsub hx')
      exact (g.injective hy) ▸ hyM
    have hp_card : p.card = 2 := by
      simpa [hpmap, hcard] using (Finset.card_map g (s := p)).symm
    obtain ⟨e, he⟩ := hq_rng e' he'
    obtain ⟨f₀, hf₀⟩ := hq_rng e'' he''
    have he_p : e ∈ p := Finset.mem_preimage.mpr (he ▸ he')
    have hf_p : f₀ ∈ p := Finset.mem_preimage.mpr (hf₀ ▸ he'')
    have hef_ne : e ≠ f₀ := fun h ↦ hee'' (by rw [← he, ← hf₀, h])
    have hna_G : ¬ AreAdjSubsets G (e : Set V) (f₀ : Set V) := by
      intro hadj
      apply hna
      rw [← he, ← hf₀]
      change AreAdjSubsets H ((Sym2.map f e : Sym2 W) : Set W)
        ((Sym2.map f f₀ : Sym2 W) : Set W)
      rw [coe_sym2_map_eq_image, coe_sym2_map_eq_image, Embedding.areAdjSubsets_image_iff f]
      exact hadj
    exact ⟨p,
      (mem_nonAdjEdgePairs G M p).mpr ⟨hp_sub, hp_card, e, he_p, f₀, hf_p, hef_ne, hna_G⟩,
      hpmap⟩

end EdgePairs

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Positive witness in $K_4$: `{s(0, 1), s(2, 3)}` is a connected matching with zero non-adjacent
edge pairs and one adjacent edge pair. -/
theorem nonAdjEdgePairs_completeGraph_fin_four :
    let G : SimpleGraph (Fin 4) := ⊤
    let M : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    IsConnectedMatching G (M : Set (Sym2 (Fin 4))) ∧
      nonAdjEdgePairs G M = ∅ ∧ (adjEdgePairs G M).card = 1 := by
  classical
  intro G M
  have hM_match : G.IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp [G]
    · intro a ha b hb hab
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rw [Set.disjoint_left]; intro x hxa hxb
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> exact absurd h (by decide)
      · rw [Set.disjoint_left]; intro x hxa hxb
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> exact absurd h (by decide)
      · exact (hab rfl).elim
  have hM_cm : IsConnectedMatching G (M : Set (Sym2 (Fin 4))) := by
    rw [isConnectedMatching_iff]
    refine ⟨hM_match, ?_⟩
    intro a ha b hb hab
    simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨0, by simp, 2, by simp, by decide⟩
    · exact ⟨2, by simp, 0, by simp, by decide⟩
    · exact (hab rfl).elim
  have hemp : nonAdjEdgePairs G M = ∅ :=
    (IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty hM_match).mp hM_cm
  have hsum := card_nonAdjEdgePairs_add_card_adjEdgePairs G M
  have hMcard : M.card = 2 := by decide
  rw [hemp, Finset.card_empty, zero_add, hMcard] at hsum
  exact ⟨hM_cm, hemp, hsum⟩

/-- Negative sharpness witness in $K_2 \oplus_g K_2$: the pair of component edges forms a matching
set with `1` non-adjacent edge pair and `0` adjacent edge pairs, hence is not a connected
matching. -/
theorem nonAdjEdgePairs_sum_completeGraph_fin_two :
    let G := completeGraph (Fin 2) ⊕g completeGraph (Fin 2)
    let M : Finset (Sym2 (Fin 2 ⊕ Fin 2)) := {s(Sum.inl 0, Sum.inl 1), s(Sum.inr 0, Sum.inr 1)}
    G.IsMatchingSet (M : Set (Sym2 (Fin 2 ⊕ Fin 2))) ∧
      ¬ IsConnectedMatching G (M : Set (Sym2 (Fin 2 ⊕ Fin 2))) ∧
      (nonAdjEdgePairs G M).card = 1 ∧ adjEdgePairs G M = ∅ := by
  classical
  intro G M
  have hne : s(Sum.inl (0 : Fin 2), Sum.inl 1) ≠ s(Sum.inr (0 : Fin 2), Sum.inr 1) := by decide
  have hM_match : G.IsMatchingSet (M : Set (Sym2 (Fin 2 ⊕ Fin 2))) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at he
      rcases he with rfl | rfl <;> simp [G]
    · intro a ha b hb hab
      simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rw [Set.disjoint_left]; intro x hxa hxb
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> simp at h
      · rw [Set.disjoint_left]; intro x hxa hxb
        simp only [SetLike.mem_coe, Sym2.mem_iff] at hxa hxb
        rcases hxa with rfl | rfl <;> rcases hxb with h | h <;> simp at h
      · exact (hab rfl).elim
  have hna : ¬ AreAdjSubsets G
      ((s(Sum.inl (0 : Fin 2), Sum.inl 1) : Sym2 (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2))
      ((s(Sum.inr (0 : Fin 2), Sum.inr 1) : Sym2 (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2)) := by
    rintro ⟨x, hx, y, hy, hxy⟩
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [G] at hxy
  have hpair_mem : {s(Sum.inl (0 : Fin 2), Sum.inl 1), s(Sum.inr (0 : Fin 2), Sum.inr 1)} ∈
      nonAdjEdgePairs G M :=
    (pair_mem_nonAdjEdgePairs G M _ _).mpr ⟨by simp [M], by simp [M], hne, hna⟩
  have hcard1 : (nonAdjEdgePairs G M).card = 1 := by
    have hle := card_nonAdjEdgePairs_le_choose_two G M
    have hMcard : M.card = 2 := Finset.card_pair hne
    have hpos : 0 < (nonAdjEdgePairs G M).card := Finset.card_pos.mpr ⟨_, hpair_mem⟩
    rw [hMcard] at hle
    change (nonAdjEdgePairs G M).card ≤ 1 at hle
    omega
  have hadj_empty : adjEdgePairs G M = ∅ := by
    have hsum := card_nonAdjEdgePairs_add_card_adjEdgePairs G M
    have hMcard : M.card = 2 := Finset.card_pair hne
    rw [hcard1, hMcard] at hsum
    change 1 + (adjEdgePairs G M).card = 1 at hsum
    exact Finset.card_eq_zero.mp (by omega)
  have hnot_cm : ¬ IsConnectedMatching G (M : Set (Sym2 (Fin 2 ⊕ Fin 2))) := by
    rw [IsMatchingSet.isConnectedMatching_iff_nonAdjEdgePairs_eq_empty hM_match]
    intro hemp
    rw [hemp] at hcard1
    simp at hcard1
  exact ⟨hM_match, hnot_cm, hcard1, hadj_empty⟩

end Witnesses

end PaperLib.SimpleGraph

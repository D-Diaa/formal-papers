module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Order.Lattice.Nat

/-!
# Matching Kneser Graphs and the Generalized Turán Upper Bound

This module develops matching Kneser graphs `(G, rK_2)` and the matching generalized Turán number
`ex(G, rK_2)` on canonical Mathlib `SimpleGraph` carriers:

1. **Matching Kneser graphs**: `SimpleGraph.matchingKneserGraph G r` defined as
   `kneserFinsetFamilyGraph (G.edgeMatchings r)`, together with `_def`/`@[simp, grind =]` APIs,
   monotonicity (`matchingKneserGraphMono`), isomorphism functoriality (`matchingKneserGraphIso`),
   and boundary identifications at `r = 0` and `r = 1`.
2. **Spanning matching extremal number and edge-deletion duality**:
   `SimpleGraph.spanningMatchingExtremalNumber G r` (`ex(G, rK_2)`), attainment for `1 ≤ r`,
   monotonicity, isomorphism invariance, and Proposition 1 of Alishahi–Hajiabolhassan:
   `|E(G)| - ex(G, rK_2)` equals the minimum number of edges whose removal yields an `(rK_2)`-free
   spanning subgraph (`card_edgeFinset_sub_spanningMatchingExtremalNumber_eq_sInf`).
3. **Alishahi–Hajiabolhassan chromatic bound**: for `1 ≤ r`,
   `χ(G, rK_2) ≤ |E(G)| - ex(G, rK_2)` (`chromaticNumber_matchingKneserGraph_le`).
4. **Disjoint matchings `lK_2`**: canonical isomorphism
   `matchingKneserGraph (cliqueUnion (fun _ : Fin l ↦ 2)) r ≃g kneserGraph (Fin l) r` and exact
   evaluation of both `χ(lK_2, rK_2) = l + 2 - 2 * r` (via Lovász's theorem) and
   `|E(lK_2)| - ex(lK_2, rK_2) = l - r + 1` for `1 ≤ r` and `2 * r - 1 ≤ l`.
5. **Conjecture predicate and witnesses**: the canonical `Prop` definition
   `SimpleGraph.AlishahiHajiabolhassanMatchingKneserConjecture`, `r = 0` guard witnesses, and the
   disconnected strictness witness `3K_2` at `r = 2`.

## Main declarations

- `SimpleGraph.matchingKneserGraph`, `SimpleGraph.matchingKneserGraph_def`,
  `SimpleGraph.matchingKneserGraph_adj`, `SimpleGraph.matchingKneserGraph_adj_iff_disjoint`,
  `SimpleGraph.matchingKneserGraphMono`, `SimpleGraph.matchingKneserGraphIso`,
  `SimpleGraph.matchingKneserGraph_zero`, `SimpleGraph.chromaticNumber_matchingKneserGraph_zero`,
  `SimpleGraph.matchingKneserGraphOneIsoTop`, `SimpleGraph.chromaticNumber_matchingKneserGraph_one`.
- `SimpleGraph.spanningMatchingExtremalNumber`,
  `SimpleGraph.spanningMatchingExtremalNumber_le_card_edgeFinset`,
  `SimpleGraph.card_edgeSet_le_spanningMatchingExtremalNumber`,
  `SimpleGraph.card_edgeFinset_le_spanningMatchingExtremalNumber`,
  `SimpleGraph.exists_le_not_hasMatchingOfSize_card_edgeSet_eq`,
  `SimpleGraph.spanningMatchingExtremalNumber_mono`,
  `SimpleGraph.spanningMatchingExtremalNumber_congr`,
  `SimpleGraph.card_edgeFinset_sub_spanningMatchingExtremalNumber_eq_sInf`,
  `SimpleGraph.exists_deleteEdges_not_hasMatchingOfSize_card_eq`,
  `SimpleGraph.card_edgeFinset_sub_spanningMatchingExtremalNumber_le`,
  `SimpleGraph.add_one_le_card_edgeFinset_sub_spanningMatchingExtremalNumber_of_forall`,
  `SimpleGraph.add_one_le_card_edgeFinset_sub_spanningMatchingExtremalNumber_of_forall_le`.
- `SimpleGraph.colorable_matchingKneserGraph_of_deleteEdges`,
  `SimpleGraph.chromaticNumber_matchingKneserGraph_le`.
- `SimpleGraph.matchingKneserGraphCliqueUnionTwoIsoKneserGraph`,
  `SimpleGraph.chromaticNumber_matchingKneserGraph_cliqueUnion_two`,
  `SimpleGraph.card_edgeFinset_cliqueUnion_two`,
  `SimpleGraph.spanningMatchingExtremalNumber_cliqueUnion_two`,
  `SimpleGraph.card_edgeFinset_sub_spanningMatchingExtremalNumber_cliqueUnion_two`.
- `SimpleGraph.AlishahiHajiabolhassanMatchingKneserConjecture`,
  `SimpleGraph.alishahiHajiabolhassanMatchingKneserConjecture_def`,
  `SimpleGraph.alishahiHajiabolhassanMatchingKneserConjecture_iff_fin`,
  `SimpleGraph.chromaticNumber_matchingKneserGraph_zero_guard`,
  `SimpleGraph.matchingKneserGraph_disconnected_strict_witness`.
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Matching Kneser Graphs -/

section MatchingKneserGraph

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- The **matching Kneser graph** `(G, rK_2)` on the finite family `G.edgeMatchings r` of
`r`-edge matchings of `G`: two `r`-matchings are adjacent iff they are distinct and edge-disjoint.
-/
noncomputable def matchingKneserGraph (G : SimpleGraph V) (r : ℕ) :
    SimpleGraph (G.edgeMatchings r) :=
  kneserFinsetFamilyGraph (G.edgeMatchings r)

/-- Definitional unfolding of `SimpleGraph.matchingKneserGraph`. -/
theorem matchingKneserGraph_def (G : SimpleGraph V) (r : ℕ) :
    matchingKneserGraph G r = kneserFinsetFamilyGraph (G.edgeMatchings r) := rfl

@[simp, grind =]
theorem matchingKneserGraph_adj (G : SimpleGraph V) (r : ℕ) (M N : G.edgeMatchings r) :
    (matchingKneserGraph G r).Adj M N ↔ M ≠ N ∧ Disjoint M.1 N.1 := Iff.rfl

/-- For `1 ≤ r`, adjacency in `matchingKneserGraph G r` reduces to edge-disjointness. -/
theorem matchingKneserGraph_adj_iff_disjoint {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    (M N : G.edgeMatchings r) : (matchingKneserGraph G r).Adj M N ↔ Disjoint M.1 N.1 := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ ?_, h⟩⟩
  subst heq
  have hcard : #M.1 = r :=
    ((isEdgeMatching_iff_isMatchingSet G r M.1).mp (mem_edgeMatchings_iff.mp M.2)).2
  rw [Disjoint.eq_bot_of_self h] at hcard
  simp at hcard
  omega

/-- Decidable adjacency for `SimpleGraph.matchingKneserGraph`. -/
noncomputable instance instDecidableRelMatchingKneserGraphAdj (G : SimpleGraph V) (r : ℕ) :
    DecidableRel (matchingKneserGraph G r).Adj :=
  inferInstanceAs (DecidableRel (kneserFinsetFamilyGraph (G.edgeMatchings r)).Adj)

/-- A subgraph relation `G ≤ H` induces an induced-subgraph embedding
`matchingKneserGraph G r ↪g matchingKneserGraph H r`. -/
noncomputable def matchingKneserGraphMono {G H : SimpleGraph V} (h : G ≤ H) (r : ℕ) :
    matchingKneserGraph G r ↪g matchingKneserGraph H r :=
  kneserFinsetFamilyGraphMono fun _ hM ↦
    mem_edgeMatchings_iff.mpr ((mem_edgeMatchings_iff.mp hM).of_le h)

@[simp, grind =]
theorem matchingKneserGraphMono_apply_val {G H : SimpleGraph V} (h : G ≤ H) (r : ℕ)
    (M : G.edgeMatchings r) : (matchingKneserGraphMono h r M).1 = M.1 := rfl

/-- A graph isomorphism `e : G ≃g H` induces an isomorphism
`matchingKneserGraph G r ≃g matchingKneserGraph H r`. -/
noncomputable def matchingKneserGraphIso [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    matchingKneserGraph G r ≃g matchingKneserGraph H r where
  toFun M := ⟨M.1.map e.toEquiv.toEmbedding.sym2Map, mem_edgeMatchings_iff.mpr
    ((e.isEdgeMatching_map_iff M.1).mpr (mem_edgeMatchings_iff.mp M.2))⟩
  invFun N := ⟨N.1.map e.symm.toEquiv.toEmbedding.sym2Map, mem_edgeMatchings_iff.mpr
    ((e.symm.isEdgeMatching_map_iff N.1).mpr (mem_edgeMatchings_iff.mp N.2))⟩
  left_inv M := Subtype.ext <| by
    dsimp only; rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  right_inv N := Subtype.ext <| by
    dsimp only; rw [Finset.map_map]; ext x; simp [Sym2.map_map]
  map_rel_iff' {M N} := by
    let f : Sym2 V ↪ Sym2 W := e.toEquiv.toEmbedding.sym2Map
    have hM : (⟨M.1.map f, mem_edgeMatchings_iff.mpr
        ((e.isEdgeMatching_map_iff M.1).mpr (mem_edgeMatchings_iff.mp M.2))⟩ : H.edgeMatchings r) ≠
        ⟨N.1.map f, mem_edgeMatchings_iff.mpr
          ((e.isEdgeMatching_map_iff N.1).mpr (mem_edgeMatchings_iff.mp N.2))⟩ ↔ M ≠ N :=
      not_iff_not.mpr
        ⟨fun h ↦ Subtype.ext (Finset.map_injective f (congrArg Subtype.val h)),
         fun h ↦ by subst h; rfl⟩
    change (_ ≠ _ ∧ Disjoint (M.1.map f) (N.1.map f)) ↔ M ≠ N ∧ Disjoint M.1 N.1
    exact and_congr hM (Finset.disjoint_map f)

@[simp, grind =]
theorem matchingKneserGraphIso_apply_val [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (M : G.edgeMatchings r) :
    (matchingKneserGraphIso e r M).1 = M.1.map e.toEquiv.toEmbedding.sym2Map := rfl

@[simp, grind =]
theorem matchingKneserGraphIso_symm_apply_val [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) (N : H.edgeMatchings r) :
    ((matchingKneserGraphIso e r).symm N).1 = N.1.map e.symm.toEquiv.toEmbedding.sym2Map := rfl

/-- The matching Kneser graph `(G, 0K_2)` is edgeless (`{∅}` is a singleton). -/
@[simp, grind =]
theorem matchingKneserGraph_zero (G : SimpleGraph V) : matchingKneserGraph G 0 = ⊥ := by
  ext M N
  simp only [matchingKneserGraph_adj, bot_adj, iff_false, not_and]
  intro hne _
  have hM : M.1 = ∅ := isEdgeMatching_zero_iff.mp (mem_edgeMatchings_iff.mp M.2)
  have hN : N.1 = ∅ := isEdgeMatching_zero_iff.mp (mem_edgeMatchings_iff.mp N.2)
  exact hne (Subtype.ext (hM.trans hN.symm))

/-- For every finite simple graph `G`, `(matchingKneserGraph G 0).chromaticNumber = 1`. -/
theorem chromaticNumber_matchingKneserGraph_zero (G : SimpleGraph V) :
    (matchingKneserGraph G 0).chromaticNumber = 1 := by
  have hne : Nonempty (G.edgeMatchings 0) :=
    ⟨⟨∅, mem_edgeMatchings_iff.mpr (isEdgeMatching_zero_iff.mpr rfl)⟩⟩
  rw [matchingKneserGraph_zero, chromaticNumber_bot]

/-- For any finite simple graph `G`, `matchingKneserGraph G 1` is isomorphic to the complete graph
on `G.edgeFinset`. -/
noncomputable def matchingKneserGraphOneIsoTop (G : SimpleGraph V) [DecidableRel G.Adj] :
    matchingKneserGraph G 1 ≃g (⊤ : SimpleGraph G.edgeFinset) where
  toFun M :=
    let hM := (isEdgeMatching_iff_isMatchingSet G 1 M.1).mp (mem_edgeMatchings_iff.mp M.2)
    let h1 := Finset.card_eq_one.mp hM.2
    ⟨h1.choose, G.mem_edgeFinset.mpr
      (hM.1.1 (Finset.subset_of_eq h1.choose_spec.symm (Finset.mem_singleton_self _)))⟩
  invFun e := ⟨{e.1}, mem_edgeMatchings_iff.mpr
    (isEdgeMatching_one_singleton_iff.mpr (G.mem_edgeFinset.mp e.2))⟩
  left_inv M := Subtype.ext <|
    (Finset.card_eq_one.mp
      ((isEdgeMatching_iff_isMatchingSet G 1 M.1).mp
        (mem_edgeMatchings_iff.mp M.2)).2).choose_spec.symm
  right_inv e := Subtype.ext (Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton e.1)).choose_spec.symm)
  map_rel_iff' {M N} := by
    have hM := (Finset.card_eq_one.mp
      ((isEdgeMatching_iff_isMatchingSet G 1 M.1).mp (mem_edgeMatchings_iff.mp M.2)).2).choose_spec
    have hN := (Finset.card_eq_one.mp
      ((isEdgeMatching_iff_isMatchingSet G 1 N.1).mp (mem_edgeMatchings_iff.mp N.2)).2).choose_spec
    let eM := (Finset.card_eq_one.mp
      ((isEdgeMatching_iff_isMatchingSet G 1 M.1).mp (mem_edgeMatchings_iff.mp M.2)).2).choose
    let eN := (Finset.card_eq_one.mp
      ((isEdgeMatching_iff_isMatchingSet G 1 N.1).mp (mem_edgeMatchings_iff.mp N.2)).2).choose
    change (⟨eM, _⟩ : G.edgeFinset) ≠ ⟨eN, _⟩ ↔ M ≠ N ∧ Disjoint M.1 N.1
    refine ⟨fun hne ↦ ⟨fun heq ↦ hne (Subtype.ext (by
      have h1 : ({eM} : Finset (Sym2 V)) = {eN} := by rw [← hM, ← hN, heq]
      exact Finset.singleton_injective h1)), ?_⟩, fun ⟨_, hdisj⟩ heq ↦ ?_⟩
    · rw [hM, hN]
      exact Finset.disjoint_singleton.mpr fun h ↦ hne (Subtype.ext h)
    · have h1 : eM = eN := Subtype.mk.inj heq
      have hdisj' : Disjoint ({eM} : Finset (Sym2 V)) {eN} := by
        rw [← hM, ← hN]; exact hdisj
      rw [h1] at hdisj'
      exact Finset.disjoint_singleton.mp hdisj' rfl

@[simp]
theorem matchingKneserGraphOneIsoTop_symm_apply_val (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeFinset) : ((matchingKneserGraphOneIsoTop G).symm e).1 = {e.1} := rfl

/-- For any finite simple graph `G`, `(matchingKneserGraph G 1).chromaticNumber = #G.edgeFinset`. -/
theorem chromaticNumber_matchingKneserGraph_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (matchingKneserGraph G 1).chromaticNumber = #G.edgeFinset := by
  rw [chromaticNumber_congr (matchingKneserGraphOneIsoTop G), chromaticNumber_top, Fintype.card_coe]

end MatchingKneserGraph

/-! ### 2. Generalized Turán Number for Matchings and Edge-Deletion Duality -/

section SpanningMatchingExtremal

variable {V W : Type*}

private lemma card_edgeSet_eq_card_edgeFinset {H : SimpleGraph V} [Fintype H.edgeSet] :
    Nat.card H.edgeSet = #H.edgeFinset := by
  rw [← H.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma not_hasMatchingOfSize_bot {r : ℕ} (hr : 1 ≤ r) :
    ¬ (⊥ : SimpleGraph V).HasMatchingOfSize r := by
  rintro ⟨M, hM, hcard⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  exact absurd (hM.1 he) (by simp)

private lemma iso_hasMatchingOfSize_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) : G.HasMatchingOfSize r ↔ H.HasMatchingOfSize r := by
  constructor
  · rintro ⟨M, hM, hcard⟩
    refine ⟨M.map e.toEquiv.toEmbedding.sym2Map, ?_, by simp [hcard]⟩
    simpa [Function.Embedding.sym2Map_apply] using
      (e.isMatchingSet_image_iff (M : Set (Sym2 V))).mpr hM
  · rintro ⟨N, hN, hcard⟩
    refine ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map, ?_, by simp [hcard]⟩
    simpa [Function.Embedding.sym2Map_apply] using
      (e.symm.isMatchingSet_image_iff (N : Set (Sym2 W))).mpr hN

private lemma iso_edgeSet_card_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Nat.card G.edgeSet = Nat.card H.edgeSet := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [card_edgeSet_eq_card_edgeFinset, card_edgeSet_eq_card_edgeFinset]
  exact e.card_edgeFinset_eq

private lemma card_edgeFinset_deleteEdges (G : SimpleGraph V)
    [Fintype G.edgeSet] (A : Finset (Sym2 V)) [Fintype (G.deleteEdges (A : Set (Sym2 V))).edgeSet]
    (hAG : A ⊆ G.edgeFinset) :
    #(G.deleteEdges (A : Set (Sym2 V))).edgeFinset = #G.edgeFinset - #A := by
  classical
  have heq : (G.deleteEdges (A : Set (Sym2 V))).edgeFinset = G.edgeFinset \ A := by
    simp
  rw [heq, Finset.card_sdiff_of_subset hAG]

variable [Fintype V]

/-- The **spanning matching extremal number** `ex(G, rK_2)`: the maximum number of edges of an
`(rK_2)`-free spanning subgraph `H ≤ G`. -/
noncomputable def spanningMatchingExtremalNumber (G : SimpleGraph V) (r : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (SimpleGraph V)).filter
    fun H ↦ H ≤ G ∧ ¬ H.HasMatchingOfSize r).sup fun H ↦ #H.edgeFinset

/-- Definitional unfolding of `SimpleGraph.spanningMatchingExtremalNumber`. -/
theorem spanningMatchingExtremalNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.spanningMatchingExtremalNumber r = by
      classical
      exact ((Finset.univ : Finset (SimpleGraph V)).filter
        fun H ↦ H ≤ G ∧ ¬ H.HasMatchingOfSize r).sup fun H ↦ #H.edgeFinset := rfl

/-- Any `(rK_2)`-free spanning subgraph `H ≤ G` satisfies
`Nat.card H.edgeSet ≤ G.spanningMatchingExtremalNumber r`. -/
theorem card_edgeSet_le_spanningMatchingExtremalNumber {G H : SimpleGraph V} {r : ℕ}
    (hHG : H ≤ G) (hno : ¬ H.HasMatchingOfSize r) :
    Nat.card H.edgeSet ≤ G.spanningMatchingExtremalNumber r := by
  classical
  dsimp only [spanningMatchingExtremalNumber]
  have hmem : H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
      (fun K ↦ K ≤ G ∧ ¬ K.HasMatchingOfSize r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHG, hno⟩
  rw [card_edgeSet_eq_card_edgeFinset]
  exact Finset.le_sup (f := fun K : SimpleGraph V ↦ #K.edgeFinset) hmem

/-- Any `(rK_2)`-free spanning subgraph `H ≤ G` satisfies
`#H.edgeFinset ≤ G.spanningMatchingExtremalNumber r`. -/
theorem card_edgeFinset_le_spanningMatchingExtremalNumber {G H : SimpleGraph V}
    [Fintype H.edgeSet] {r : ℕ} (hHG : H ≤ G) (hno : ¬ H.HasMatchingOfSize r) :
    #H.edgeFinset ≤ G.spanningMatchingExtremalNumber r := by
  rw [← card_edgeSet_eq_card_edgeFinset]
  exact card_edgeSet_le_spanningMatchingExtremalNumber hHG hno

/-- For all `r : ℕ`, `G.spanningMatchingExtremalNumber r ≤ #G.edgeFinset`. -/
theorem spanningMatchingExtremalNumber_le_card_edgeFinset (G : SimpleGraph V)
    [Fintype G.edgeSet] (r : ℕ) :
    G.spanningMatchingExtremalNumber r ≤ #G.edgeFinset := by
  classical
  dsimp only [spanningMatchingExtremalNumber]
  refine Finset.sup_le fun H hH ↦ ?_
  have hHG : H ≤ G := (Finset.mem_filter.mp hH).2.1
  have hsub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp he))
  exact Finset.card_le_card hsub

/-- At `r = 0`, no graph is `(0K_2)`-free, so `G.spanningMatchingExtremalNumber 0 = 0`. -/
@[simp]
theorem spanningMatchingExtremalNumber_zero (G : SimpleGraph V) :
    G.spanningMatchingExtremalNumber 0 = 0 := by
  classical
  dsimp only [spanningMatchingExtremalNumber]
  have hemp : (Finset.univ : Finset (SimpleGraph V)).filter
      (fun H ↦ H ≤ G ∧ ¬ H.HasMatchingOfSize 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro H hH
    exact (Finset.mem_filter.mp hH).2.2 (hasMatchingOfSize_zero H)
  rw [hemp, Finset.sup_empty, bot_eq_zero]

/-- For `1 ≤ r`, there exists an `(rK_2)`-free spanning subgraph `H ≤ G` with
`Nat.card H.edgeSet = G.spanningMatchingExtremalNumber r`. -/
theorem exists_le_not_hasMatchingOfSize_card_edgeSet_eq (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ H : SimpleGraph V, H ≤ G ∧ ¬ H.HasMatchingOfSize r ∧
      Nat.card H.edgeSet = G.spanningMatchingExtremalNumber r := by
  classical
  let F := (Finset.univ : Finset (SimpleGraph V)).filter
    fun H ↦ H ≤ G ∧ ¬ H.HasMatchingOfSize r
  have hbot : (⊥ : SimpleGraph V) ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le, not_hasMatchingOfSize_bot hr⟩
  obtain ⟨H, hH, hsup⟩ := Finset.exists_mem_eq_sup F ⟨⊥, hbot⟩ fun K ↦ #K.edgeFinset
  have hHF := Finset.mem_filter.mp hH
  refine ⟨H, hHF.2.1, hHF.2.2, ?_⟩
  rw [card_edgeSet_eq_card_edgeFinset]
  exact hsup.symm

/-- Monotonicity of `spanningMatchingExtremalNumber`: if `G ≤ H`, then
`G.spanningMatchingExtremalNumber r ≤ H.spanningMatchingExtremalNumber r`. -/
theorem spanningMatchingExtremalNumber_mono {G H : SimpleGraph V} (hGH : G ≤ H) (r : ℕ) :
    G.spanningMatchingExtremalNumber r ≤ H.spanningMatchingExtremalNumber r := by
  by_cases hr : r = 0
  · subst hr; simp
  · obtain ⟨K, hKG, hno, hcard⟩ :=
      exists_le_not_hasMatchingOfSize_card_edgeSet_eq G (r := r) (by omega)
    rw [← hcard]
    exact card_edgeSet_le_spanningMatchingExtremalNumber (hKG.trans hGH) hno

/-- Isomorphic finite graphs have equal `spanningMatchingExtremalNumber`. -/
theorem spanningMatchingExtremalNumber_congr [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (r : ℕ) :
    G.spanningMatchingExtremalNumber r = H.spanningMatchingExtremalNumber r := by
  by_cases hr : r = 0
  · subst hr; simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨K, hKG, hno, hcard⟩ :=
        exists_le_not_hasMatchingOfSize_card_edgeSet_eq G (r := r) (by omega)
      let K' : SimpleGraph W := K.comap e.symm
      have hK'H : K' ≤ H := fun u v huv ↦ by
        rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, e.map_adj_iff]
        exact hKG huv
      have heK : K ≃g K' :=
        { toEquiv := e.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            change K.Adj (e.symm (e a)) (e.symm (e b)) ↔ K.Adj a b; simp }
      have hno' : ¬ K'.HasMatchingOfSize r := fun h ↦ hno ((iso_hasMatchingOfSize_iff heK r).mpr h)
      rw [← hcard, iso_edgeSet_card_eq heK]
      exact card_edgeSet_le_spanningMatchingExtremalNumber hK'H hno'
    · obtain ⟨K, hKH, hno, hcard⟩ :=
        exists_le_not_hasMatchingOfSize_card_edgeSet_eq H (r := r) (by omega)
      let K' : SimpleGraph V := K.comap e
      have hK'G : K' ≤ G := fun u v huv ↦ e.map_adj_iff.mp (hKH huv)
      have heK : K ≃g K' :=
        { toEquiv := e.symm.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            change K.Adj (e (e.symm a)) (e (e.symm b)) ↔ K.Adj a b; simp }
      have hno' : ¬ K'.HasMatchingOfSize r := fun h ↦ hno ((iso_hasMatchingOfSize_iff heK r).mpr h)
      rw [← hcard, iso_edgeSet_card_eq heK]
      exact card_edgeSet_le_spanningMatchingExtremalNumber hK'G hno'

/-- Removing any edge subset `A ⊆ G.edgeFinset` that destroys all `r`-matchings satisfies
`#G.edgeFinset - G.spanningMatchingExtremalNumber r ≤ #A`. -/
theorem card_edgeFinset_sub_spanningMatchingExtremalNumber_le
    {G : SimpleGraph V} [Fintype G.edgeSet] {r : ℕ} {A : Finset (Sym2 V)}
    (hAG : A ⊆ G.edgeFinset) (hno : ¬ (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r) :
    #G.edgeFinset - G.spanningMatchingExtremalNumber r ≤ #A := by
  classical
  have hle : #(G.deleteEdges (A : Set (Sym2 V))).edgeFinset ≤ G.spanningMatchingExtremalNumber r :=
    card_edgeFinset_le_spanningMatchingExtremalNumber (G.deleteEdges_le _) hno
  rw [card_edgeFinset_deleteEdges G A hAG] at hle
  omega

/-- For `1 ≤ r`, there exists `A ⊆ G.edgeFinset` of cardinality
`#G.edgeFinset - G.spanningMatchingExtremalNumber r` whose removal leaves an `(rK_2)`-free
spanning subgraph of `G`. -/
theorem exists_deleteEdges_not_hasMatchingOfSize_card_eq
    (G : SimpleGraph V) [Fintype G.edgeSet] {r : ℕ} (hr : 1 ≤ r) :
    ∃ A : Finset (Sym2 V), A ⊆ G.edgeFinset ∧
      ¬ (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r ∧
      #A = #G.edgeFinset - G.spanningMatchingExtremalNumber r := by
  classical
  obtain ⟨H, hHG, hno, hcard⟩ := exists_le_not_hasMatchingOfSize_card_edgeSet_eq G hr
  let A : Finset (Sym2 V) := G.edgeFinset \ H.edgeFinset
  have hAG : A ⊆ G.edgeFinset := Finset.sdiff_subset
  have hH_sub : H.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact G.mem_edgeFinset.mpr (edgeSet_mono hHG (H.mem_edgeFinset.mp he))
  have hdel : G.deleteEdges (A : Set (Sym2 V)) = H := by
    have hset : (A : Set (Sym2 V)) = G.edgeSet \ H.edgeSet := by
      ext e
      simp [A]
    rw [hset, deleteEdges_sdiff_eq_of_le hHG]
  refine ⟨A, hAG, ?_, ?_⟩
  · rwa [hdel]
  · rw [Finset.card_sdiff_of_subset hH_sub, ← hcard, card_edgeSet_eq_card_edgeFinset]

/-- **Edge-deletion duality for `ex(G, rK_2)`** (Alishahi–Hajiabolhassan): for `1 ≤ r`,
`|E(G)| - ex(G, rK_2)` equals the minimum number of edges that must be removed from `G` to obtain
an `(rK_2)`-free spanning subgraph. -/
theorem card_edgeFinset_sub_spanningMatchingExtremalNumber_eq_sInf
    (G : SimpleGraph V) [Fintype G.edgeSet] {r : ℕ} (hr : 1 ≤ r) :
    #G.edgeFinset - G.spanningMatchingExtremalNumber r =
      sInf {k : ℕ | ∃ A ⊆ G.edgeFinset,
        ¬ (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r ∧ #A = k} := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hAG, hno, hcard⟩ := exists_deleteEdges_not_hasMatchingOfSize_card_eq G hr
    have hmem : #G.edgeFinset - G.spanningMatchingExtremalNumber r ∈
        {k : ℕ | ∃ A ⊆ G.edgeFinset,
          ¬ (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r ∧ #A = k} :=
      ⟨A, hAG, hno, hcard⟩
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro k ⟨B, hBG, hBno, rfl⟩
    exact card_edgeFinset_sub_spanningMatchingExtremalNumber_le hBG hBno
  · obtain ⟨A, hAG, hno, hcard⟩ := exists_deleteEdges_not_hasMatchingOfSize_card_eq G hr
    exact Nat.sInf_le ⟨A, hAG, hno, hcard⟩

/-- If `k ≤ #G.edgeFinset` and removing any `k` edges from `G` leaves an `r`-matching, then
`k + 1 ≤ #G.edgeFinset - G.spanningMatchingExtremalNumber r`. -/
theorem add_one_le_card_edgeFinset_sub_spanningMatchingExtremalNumber_of_forall
    (G : SimpleGraph V) [Fintype G.edgeSet] {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ #G.edgeFinset)
    (h : ∀ A ⊆ G.edgeFinset, #A = k → (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r) :
    k + 1 ≤ #G.edgeFinset - G.spanningMatchingExtremalNumber r := by
  classical
  obtain ⟨A, hAG, hno, hcard⟩ := exists_deleteEdges_not_hasMatchingOfSize_card_eq G hr
  by_contra! hlt
  have hle : #A ≤ k := by omega
  have hrem : k - #A ≤ #(G.edgeFinset \ A) := by
    rw [Finset.card_sdiff_of_subset hAG]
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hrem
  have hCA : Disjoint C A := Finset.disjoint_left.mpr fun x hxC hxA ↦
    (Finset.mem_sdiff.mp (hCsub hxC)).2 hxA
  have hBG : A ∪ C ⊆ G.edgeFinset :=
    Finset.union_subset hAG (hCsub.trans Finset.sdiff_subset)
  have hBcard : #(A ∪ C) = k := by
    rw [Finset.card_union_of_disjoint hCA.symm, hCcard]
    omega
  have hBno : ¬ (G.deleteEdges ((A ∪ C : Finset (Sym2 V)) : Set (Sym2 V))).HasMatchingOfSize r := by
    intro hB
    exact hno (hB.mono_graph (deleteEdges_anti (Finset.coe_subset.mpr Finset.subset_union_left)))
  exact hBno (h (A ∪ C) hBG hBcard)

/-- If removing at most `k` edges from `G` always leaves an `r`-matching, then
`k + 1 ≤ #G.edgeFinset - G.spanningMatchingExtremalNumber r`. -/
theorem add_one_le_card_edgeFinset_sub_spanningMatchingExtremalNumber_of_forall_le
    (G : SimpleGraph V) [Fintype G.edgeSet] {r k : ℕ} (hr : 1 ≤ r)
    (h : ∀ A ⊆ G.edgeFinset, #A ≤ k → (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r) :
    k + 1 ≤ #G.edgeFinset - G.spanningMatchingExtremalNumber r := by
  obtain ⟨A, hAG, hno, hcard⟩ := exists_deleteEdges_not_hasMatchingOfSize_card_eq G hr
  by_contra! hlt
  exact hno (h A hAG (by omega))

end SpanningMatchingExtremal

/-! ### 3. Alishahi–Hajiabolhassan Chromatic Bound -/

section ChromaticUpperBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any edge set `A : Finset (Sym2 V)` whose deletion destroys all `r`-matchings of `G` provides
an `#A`-coloring of `matchingKneserGraph G r`. -/
theorem colorable_matchingKneserGraph_of_deleteEdges (G : SimpleGraph V) {r : ℕ}
    {A : Finset (Sym2 V)} (hno : ¬ (G.deleteEdges (A : Set (Sym2 V))).HasMatchingOfSize r) :
    (matchingKneserGraph G r).Colorable #A := by
  classical
  have hinter : ∀ M : G.edgeMatchings r, (M.1 ∩ A).Nonempty := by
    intro M
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hemp
    have hM := mem_edgeMatchings_iff.mp M.2
    have hsub : (G.deleteEdges (A : Set (Sym2 V))).IsMatchingSet (M.1 : Set (Sym2 V)) := by
      refine ⟨fun e he ↦ ?_, hM.1.2⟩
      have heG := hM.1.1 he
      have heA : e ∉ (A : Set (Sym2 V)) := Finset.disjoint_left.mp hemp he
      induction e using Sym2.ind with | _ u v =>
      exact deleteEdges_adj.mpr ⟨heG, heA⟩
    exact hno ⟨M.1, hsub, hM.2⟩
  let eqA : A ≃ Fin #A := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  let col : G.edgeMatchings r → Fin #A := fun M ↦ eqA ⟨(hinter M).choose, (Finset.mem_inter.mp
    (hinter M).choose_spec).2⟩
  exact ⟨Coloring.mk col fun {M N} hadj heq ↦ by
    have hM : (hinter M).choose ∈ M.1 := (Finset.mem_inter.mp (hinter M).choose_spec).1
    have hN : (hinter N).choose ∈ N.1 := (Finset.mem_inter.mp (hinter N).choose_spec).1
    have hsame : (hinter M).choose = (hinter N).choose := Subtype.mk.inj (eqA.injective heq)
    exact Finset.disjoint_left.mp hadj.2 hM (hsame ▸ hN)⟩

/-- **Alishahi–Hajiabolhassan matching Kneser upper bound**: for every finite graph `G` and
`1 ≤ r`, `(matchingKneserGraph G r).chromaticNumber ≤
(#G.edgeFinset - G.spanningMatchingExtremalNumber r : ℕ)`. -/
theorem chromaticNumber_matchingKneserGraph_le (G : SimpleGraph V) [Fintype G.edgeSet] {r : ℕ}
    (hr : 1 ≤ r) :
    (matchingKneserGraph G r).chromaticNumber ≤
      (#G.edgeFinset - G.spanningMatchingExtremalNumber r : ℕ) := by
  obtain ⟨A, _, hno, hcard⟩ := exists_deleteEdges_not_hasMatchingOfSize_card_eq G hr
  simpa [hcard] using (colorable_matchingKneserGraph_of_deleteEdges G hno).chromaticNumber_le

end ChromaticUpperBound

/-! ### 4. Disjoint Edge Matchings `lK_2` and Lovász's Formula -/

section DisjointMatchings

/-- The `i`-th isolated edge `s(⟨i, 0⟩, ⟨i, 1⟩)` of `cliqueUnion (fun _ : Fin l ↦ 2)`. -/
def cliqueUnionTwoEdge (l : ℕ) : Fin l ↪ Sym2 (Σ _ : Fin l, Fin 2) where
  toFun i := s(⟨i, 0⟩, ⟨i, 1⟩)
  inj' i j h := by
    rcases Sym2.eq_iff.mp h with ⟨h0, _⟩ | ⟨h0, _⟩
    · exact congrArg Sigma.fst h0
    · exact congrArg Sigma.fst h0

@[simp]
theorem cliqueUnionTwoEdge_apply (l : ℕ) (i : Fin l) :
    cliqueUnionTwoEdge l i = s(⟨i, 0⟩, ⟨i, 1⟩) := rfl

/-- Membership in the edge set of `cliqueUnion (fun _ : Fin l ↦ 2)` characterizes the edges
`cliqueUnionTwoEdge l i`. -/
theorem mem_edgeSet_cliqueUnion_two_iff {l : ℕ} {e : Sym2 (Σ _ : Fin l, Fin 2)} :
    e ∈ (cliqueUnion (fun _ : Fin l ↦ 2)).edgeSet ↔ ∃ i : Fin l, e = cliqueUnionTwoEdge l i := by
  induction e using Sym2.ind with | _ u v =>
  rcases u with ⟨i, a⟩; rcases v with ⟨j, b⟩
  constructor
  · intro hadj
    obtain ⟨hne, hij⟩ := hadj
    dsimp only at hij; subst hij
    refine ⟨i, ?_⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne
  · rintro ⟨k, hk⟩
    rcases Sym2.eq_iff.mp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : i = k := congrArg Sigma.fst h1
      have hj : j = k := congrArg Sigma.fst h2
      subst hi hj
      have ha : a = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have hb : b = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      subst ha hb
      exact ⟨by simp, rfl⟩
    · have hi : i = k := congrArg Sigma.fst h1
      have hj : j = k := congrArg Sigma.fst h2
      subst hi hj
      have ha : a = 1 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have hb : b = 0 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
      subst ha hb
      exact ⟨by simp, rfl⟩

/-- Distinct edges of `cliqueUnion (fun _ : Fin l ↦ 2)` are vertex-disjoint. -/
theorem disjoint_cliqueUnionTwoEdge {l : ℕ} {i j : Fin l} (hij : i ≠ j) :
    Disjoint ((cliqueUnionTwoEdge l i : Set (Σ _ : Fin l, Fin 2)))
      (cliqueUnionTwoEdge l j : Set (Σ _ : Fin l, Fin 2)) := by
  rw [Set.disjoint_left]
  rintro ⟨k, c⟩ h₁ h₂
  rcases Sym2.mem_iff.mp h₁ with h1 | h1 <;> rcases Sym2.mem_iff.mp h₂ with h2 | h2
  · exact hij ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
  · exact hij ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
  · exact hij ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))
  · exact hij ((congrArg Sigma.fst h1).symm.trans (congrArg Sigma.fst h2))

/-- Any `r`-element subset of edges of `cliqueUnion (fun _ : Fin l ↦ 2)` is an `r`-matching. -/
theorem isEdgeMatching_cliqueUnion_two_iff {l r : ℕ}
    {M : Finset (Sym2 (Σ _ : Fin l, Fin 2))} :
    (cliqueUnion (fun _ : Fin l ↦ 2)).IsEdgeMatching r M ↔
      (∀ e ∈ M, e ∈ (cliqueUnion (fun _ : Fin l ↦ 2)).edgeSet) ∧ #M = r := by
  refine ⟨fun h ↦ ⟨fun _ he ↦ h.1.1 he, h.2⟩, fun ⟨hsub, hcard⟩ ↦ ⟨⟨hsub, ?_⟩, hcard⟩⟩
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hsub e₁ he₁)
  obtain ⟨j, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hsub e₂ he₂)
  exact disjoint_cliqueUnionTwoEdge fun hij ↦ hne (congrArg (cliqueUnionTwoEdge l) hij)

/-- Canonical graph isomorphism between the matching Kneser graph `(lK_2, rK_2)` on
`cliqueUnion (fun _ : Fin l ↦ 2)` and the classical Kneser graph `KG(Fin l, r)`. -/
noncomputable def matchingKneserGraphCliqueUnionTwoIsoKneserGraph (l r : ℕ) :
    matchingKneserGraph (cliqueUnion (fun _ : Fin l ↦ 2)) r ≃g kneserGraph (Fin l) r where
  toFun M := ⟨M.1.preimage (cliqueUnionTwoEdge l) (cliqueUnionTwoEdge l).injective.injOn, by
    have hM := isEdgeMatching_cliqueUnion_two_iff.mp (mem_edgeMatchings_iff.mp M.2)
    rw [Finset.card_preimage, Finset.filter_true_of_mem fun e he ↦ by
      obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hM.1 e he)
      exact ⟨i, rfl⟩]
    exact hM.2⟩
  invFun s := ⟨s.1.map (cliqueUnionTwoEdge l), mem_edgeMatchings_iff.mpr
    (isEdgeMatching_cliqueUnion_two_iff.mpr ⟨fun e he ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
      exact mem_edgeSet_cliqueUnion_two_iff.mpr ⟨i, rfl⟩, by simp [s.2]⟩)⟩
  left_inv M := Subtype.ext <| by
    dsimp only
    have hM := isEdgeMatching_cliqueUnion_two_iff.mp (mem_edgeMatchings_iff.mp M.2)
    ext e
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun he ↦ ?_⟩
    obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hM.1 e he)
    exact ⟨i, he, rfl⟩
  right_inv s := Subtype.ext <| by dsimp only; ext i; simp
  map_rel_iff' {M N} := by
    have hM := isEdgeMatching_cliqueUnion_two_iff.mp (mem_edgeMatchings_iff.mp M.2)
    have hN := isEdgeMatching_cliqueUnion_two_iff.mp (mem_edgeMatchings_iff.mp N.2)
    let f := cliqueUnionTwoEdge l
    have hMmap : M.1 = (M.1.preimage f f.injective.injOn).map f := by
      ext e
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun he ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
      obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hM.1 e he)
      exact ⟨i, he, rfl⟩
    have hNmap : N.1 = (N.1.preimage f f.injective.injOn).map f := by
      ext e
      simp only [Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun he ↦ ?_, fun ⟨i, hi, heq⟩ ↦ heq ▸ hi⟩
      obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hN.1 e he)
      exact ⟨i, he, rfl⟩
    have hmap_ne : (⟨M.1.preimage f f.injective.injOn, by
          rw [Finset.card_preimage, Finset.filter_true_of_mem fun e he ↦ by
            obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hM.1 e he)
            exact ⟨i, rfl⟩]
          exact hM.2⟩ : {s : Finset (Fin l) // s.card = r}) ≠
        ⟨N.1.preimage f f.injective.injOn, by
          rw [Finset.card_preimage, Finset.filter_true_of_mem fun e he ↦ by
            obtain ⟨i, rfl⟩ := mem_edgeSet_cliqueUnion_two_iff.mp (hN.1 e he)
            exact ⟨i, rfl⟩]
          exact hN.2⟩ ↔ M ≠ N := by
      simp only [ne_eq, Subtype.ext_iff]
      constructor
      · intro hne heq; exact hne (by rw [heq])
      · intro hne heq; apply hne; rw [hMmap, hNmap, heq]
    have hmap_disj : Disjoint (M.1.preimage f f.injective.injOn)
        (N.1.preimage f f.injective.injOn) ↔ Disjoint M.1 N.1 := by
      have hd := Finset.disjoint_map f (s := M.1.preimage f f.injective.injOn)
        (t := N.1.preimage f f.injective.injOn)
      rw [← hMmap, ← hNmap] at hd
      exact hd.symm
    change (_ ≠ _ ∧ Disjoint _ _) ↔ M ≠ N ∧ Disjoint M.1 N.1
    exact and_congr hmap_ne hmap_disj

@[simp, grind =]
theorem matchingKneserGraphCliqueUnionTwoIsoKneserGraph_apply_val (l r : ℕ)
    (M : (cliqueUnion (fun _ : Fin l ↦ 2)).edgeMatchings r) :
    (matchingKneserGraphCliqueUnionTwoIsoKneserGraph l r M).1 =
      M.1.preimage (cliqueUnionTwoEdge l) (cliqueUnionTwoEdge l).injective.injOn := rfl

@[simp, grind =]
theorem matchingKneserGraphCliqueUnionTwoIsoKneserGraph_symm_apply_val (l r : ℕ)
    (s : {s : Finset (Fin l) // s.card = r}) :
    ((matchingKneserGraphCliqueUnionTwoIsoKneserGraph l r).symm s).1 =
      s.1.map (cliqueUnionTwoEdge l) := rfl

/-- **Lovász's formula for matching Kneser graphs `(lK_2, rK_2)`**: for `1 ≤ r` and
`2 * r - 1 ≤ l`, `(matchingKneserGraph (cliqueUnion (fun _ : Fin l ↦ 2)) r).chromaticNumber =
(l + 2 - 2 * r : ℕ)`. -/
theorem chromaticNumber_matchingKneserGraph_cliqueUnion_two {l r : ℕ} (hr : 1 ≤ r)
    (hl : 2 * r - 1 ≤ l) :
    (matchingKneserGraph (cliqueUnion (fun _ : Fin l ↦ 2)) r).chromaticNumber =
      (l + 2 - 2 * r : ℕ) := by
  rw [chromaticNumber_congr (matchingKneserGraphCliqueUnionTwoIsoKneserGraph l r)]
  by_cases h2r : 2 * r ≤ l
  · rw [chromaticNumber_kneserGraph_fin hr h2r]
    congr 1
    omega
  · have hlt : l < 2 * r := by omega
    have hrl : r ≤ l := by omega
    have hsub : l + 2 - 2 * r = 1 := by omega
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin l)))
      (by simpa using hrl)
    have hne : Nonempty {s : Finset (Fin l) // s.card = r} := ⟨⟨s, hs⟩⟩
    rw [kneserGraph_eq_bot_of_card_lt_two_mul (by simpa using hlt), chromaticNumber_bot, hsub]
    rfl

/-- The disjoint matching graph `lK_2` (`cliqueUnion (fun _ : Fin l ↦ 2)`) has `l` edges. -/
@[simp]
theorem card_edgeFinset_cliqueUnion_two (l : ℕ) :
    #(cliqueUnion (fun _ : Fin l ↦ 2)).edgeFinset = l := by
  rw [card_edgeFinset_cliqueUnion]
  simp

/-- For `1 ≤ r` and `r - 1 ≤ l`, `ex(lK_2, rK_2) = r - 1`. -/
theorem spanningMatchingExtremalNumber_cliqueUnion_two {l r : ℕ} (hr : 1 ≤ r) (hl : r - 1 ≤ l) :
    (cliqueUnion (fun _ : Fin l ↦ 2)).spanningMatchingExtremalNumber r = r - 1 := by
  classical
  let L := cliqueUnion (fun _ : Fin l ↦ 2)
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hHL, hno, hcard⟩ := exists_le_not_hasMatchingOfSize_card_edgeSet_eq L hr
    rw [← hcard, card_edgeSet_eq_card_edgeFinset]
    by_contra! hlt
    obtain ⟨M, hMH, hMcard⟩ :=
      Finset.exists_subset_card_eq (s := H.edgeFinset) (by omega : r ≤ #H.edgeFinset)
    have hM_match : H.IsMatchingSet (M : Set (Sym2 (Σ _ : Fin l, Fin 2))) := by
      refine ⟨fun e he ↦ H.mem_edgeFinset.mp (hMH he), fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      obtain ⟨i, rfl⟩ :=
        mem_edgeSet_cliqueUnion_two_iff.mp (edgeSet_mono hHL (H.mem_edgeFinset.mp (hMH he₁)))
      obtain ⟨j, rfl⟩ :=
        mem_edgeSet_cliqueUnion_two_iff.mp (edgeSet_mono hHL (H.mem_edgeFinset.mp (hMH he₂)))
      exact disjoint_cliqueUnionTwoEdge fun hij ↦ hne (congrArg (cliqueUnionTwoEdge l) hij)
    exact hno ⟨M, hM_match, hMcard⟩
  · let A : Finset (Fin l) := Finset.univ.filter (fun i : Fin l ↦ i.1 < r - 1)
    have hAcard : #A = r - 1 := by
      let emb : Fin (r - 1) ↪ Fin l :=
        ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have heq : A = Finset.univ.map emb := by
        ext i
        simp only [A, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    let H : SimpleGraph (Σ _ : Fin l, Fin 2) :=
      fromEdgeSet ((A.map (cliqueUnionTwoEdge l) : Finset _) : Set _)
    have hHL : H ≤ L := by
      intro u v huv
      rw [fromEdgeSet_adj] at huv
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp huv.1
      exact mem_edgeSet_cliqueUnion_two_iff.mpr ⟨i, hi.symm⟩
    have hHedge : H.edgeSet = ((A.map (cliqueUnionTwoEdge l) : Finset _) : Set _) := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [H, mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map]
      refine ⟨fun h ↦ h.1, fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi, h⟩, fun huv ↦ ?_⟩⟩
      subst huv
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h01 : (0 : Fin 2) = 1 :=
          eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2
        exact absurd h01 (by decide)
      · have h01 : (0 : Fin 2) = 1 :=
          eq_of_heq (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2
        exact absurd h01 (by decide)
    have hHcard : Nat.card H.edgeSet = r - 1 := by
      rw [hHedge, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_map, hAcard]
    have hHno : ¬ H.HasMatchingOfSize r := by
      rintro ⟨M, hM, hMcard⟩
      have hsub : M ⊆ A.map (cliqueUnionTwoEdge l) := fun e he ↦ by
        have := hM.1 he
        rwa [hHedge] at this
      have hle := (Finset.card_le_card hsub).trans (by rw [Finset.card_map, hAcard])
      omega
    rw [← hHcard]
    exact card_edgeSet_le_spanningMatchingExtremalNumber hHL hHno

/-- For `1 ≤ r` and `2 * r - 1 ≤ l`, `|E(lK_2)| - ex(lK_2, rK_2) = l - r + 1`. -/
theorem card_edgeFinset_sub_spanningMatchingExtremalNumber_cliqueUnion_two {l r : ℕ}
    (hr : 1 ≤ r) (hl : 2 * r - 1 ≤ l) :
    #(cliqueUnion (fun _ : Fin l ↦ 2)).edgeFinset -
        (cliqueUnion (fun _ : Fin l ↦ 2)).spanningMatchingExtremalNumber r = l - r + 1 := by
  have hrl : r - 1 ≤ l := by omega
  rw [card_edgeFinset_cliqueUnion_two, spanningMatchingExtremalNumber_cliqueUnion_two hr hrl]
  omega

end DisjointMatchings

/-! ### 5. The Alishahi–Hajiabolhassan Conjecture Predicate and Witnesses -/

section ConjectureAndWitnesses

/-- **The Alishahi–Hajiabolhassan Matching Kneser Graph Conjecture** (2020): every connected
finite simple graph `G` and positive integer `r ≥ 1` satisfy
`χ(G, rK_2) = |E(G)| - ex(G, rK_2)`. (Disproved in general by Iradmusa 2023 and Shaebani 2023.) -/
def AlishahiHajiabolhassanMatchingKneserConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ), 1 ≤ r → G.Connected →
      (matchingKneserGraph G r).chromaticNumber =
        (#G.edgeFinset - G.spanningMatchingExtremalNumber r : ℕ)

/-- Definitional unfolding of `SimpleGraph.AlishahiHajiabolhassanMatchingKneserConjecture`. -/
theorem alishahiHajiabolhassanMatchingKneserConjecture_def :
    AlishahiHajiabolhassanMatchingKneserConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (r : ℕ), 1 ≤ r → G.Connected →
          (matchingKneserGraph G r).chromaticNumber =
            (#G.edgeFinset - G.spanningMatchingExtremalNumber r : ℕ) :=
  Iff.rfl

/-- Equivalence between `AlishahiHajiabolhassanMatchingKneserConjecture` and its specialization to
`Fin n`. -/
theorem alishahiHajiabolhassanMatchingKneserConjecture_iff_fin :
    AlishahiHajiabolhassanMatchingKneserConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ), 1 ≤ r → G.Connected →
        (matchingKneserGraph G r).chromaticNumber =
          (#G.edgeFinset - G.spanningMatchingExtremalNumber r : ℕ) := by
  classical
  refine ⟨fun h n G _ r hr hconn ↦ h (Fin n) G r hr hconn, fun h V _ _ G _ r hr hconn ↦ ?_⟩
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  have iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
  have hconn' : G'.Connected := iso.connected_iff.mp hconn
  have hspec := h (Fintype.card V) G' r hr hconn'
  rw [chromaticNumber_congr (matchingKneserGraphIso iso r), hspec,
    ← iso.card_edgeFinset_eq, spanningMatchingExtremalNumber_congr iso r]

/-- Guard witness for `1 ≤ r` in `chromaticNumber_matchingKneserGraph_le`: at `r = 0` on
`⊥ : SimpleGraph (Fin 2)`, `χ(⊥, 0K_2) = 1` while `|E(⊥)| - ex(⊥, 0K_2) = 0`. -/
theorem chromaticNumber_matchingKneserGraph_zero_guard :
    (matchingKneserGraph (⊥ : SimpleGraph (Fin 2)) 0).chromaticNumber = 1 ∧
      (#(⊥ : SimpleGraph (Fin 2)).edgeFinset -
        (⊥ : SimpleGraph (Fin 2)).spanningMatchingExtremalNumber 0 : ℕ) = 0 :=
  ⟨chromaticNumber_matchingKneserGraph_zero (⊥ : SimpleGraph (Fin 2)), by simp⟩

/-- Disconnected strictness witness: for `3K_2` at `r = 2`, `χ(3K_2, 2K_2) = 1` whereas
`|E(3K_2)| - ex(3K_2, 2K_2) = 2`. -/
theorem matchingKneserGraph_disconnected_strict_witness :
    (matchingKneserGraph (cliqueUnion (fun _ : Fin 3 ↦ 2)) 2).chromaticNumber = 1 ∧
      #(cliqueUnion (fun _ : Fin 3 ↦ 2)).edgeFinset -
        (cliqueUnion (fun _ : Fin 3 ↦ 2)).spanningMatchingExtremalNumber 2 = 2 := by
  refine ⟨?_, ?_⟩
  · simpa using chromaticNumber_matchingKneserGraph_cliqueUnion_two (l := 3) (r := 2)
      (by omega) (by omega)
  · simpa using card_edgeFinset_sub_spanningMatchingExtremalNumber_cliqueUnion_two
      (l := 3) (r := 2) (by omega) (by omega)

end ConjectureAndWitnesses

end SimpleGraph

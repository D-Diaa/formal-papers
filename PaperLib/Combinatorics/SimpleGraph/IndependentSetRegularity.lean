module

public import PaperLib.Combinatorics.SimpleGraph.IndepHitting

import Mathlib.Tactic.FinCases

/-!
# Independent-Set Regularity and Two-Uniform Graphs

This module develops independent-set-regular graphs (`SimpleGraph.HasRegularIndepSets`), their
uniform neighborhood counting function `SimpleGraph.indepSetNeighborCount`, and two-uniform
graphs (`SimpleGraph.IsTwoUniform`) on canonical `SimpleGraph` carriers:

1. **Independent-set regularity (`SimpleGraph.HasRegularIndepSets`)**: graphs in which every pair
   of independent finsets of equal cardinality has open neighborhoods of equal cardinality, together
   with finite-set, closed-neighborhood complement, and graph-isomorphism characterizations and
   exact regularity of `⊥` and `⊤`.
2. **Independent-set neighborhood count (`SimpleGraph.indepSetNeighborCount`)**: the common
   cardinality of open neighborhoods of independent `k`-sets, its evaluation on
   `SimpleGraph.HasRegularIndepSets` graphs, zero-size evaluation, regular-degree specialization
   (`G.IsRegularOfDegree`), and isomorphism invariance.
3. **Two-uniform graphs (`SimpleGraph.IsTwoUniform`)**: non-edgeless independent-set-regular graphs
   in which every vertex outside any maximum independent set `S` has exactly two neighbors in `S`,
   together with accessors, isomorphism transport, and non-vacuity and separation witnesses on
   `cycleGraph 4`, `⊤ : SimpleGraph (Fin 3)`, and `⊥ : SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.Iso.image_setNeighborSet`, `SimpleGraph.Iso.isIndepSet_image_iff`.
* `SimpleGraph.HasRegularIndepSets`, `SimpleGraph.hasRegularIndepSets_def`,
  `SimpleGraph.hasRegularIndepSets_iff`,
  `SimpleGraph.hasRegularIndepSets_iff_finsetNeighborFinset`,
  `SimpleGraph.card_finsetClosedNeighborFinset_of_isIndepSet`,
  `SimpleGraph.hasRegularIndepSets_iff_finsetClosedNeighborFinset`,
  `SimpleGraph.card_compl_finsetClosedNeighborFinset_of_isIndepSet`,
  `SimpleGraph.hasRegularIndepSets_iff_compl_finsetClosedNeighborFinset`,
  `SimpleGraph.Iso.hasRegularIndepSets_iff`, `SimpleGraph.hasRegularIndepSets_bot`,
  `SimpleGraph.hasRegularIndepSets_top`.
* `SimpleGraph.indepSetNeighborCount`, `SimpleGraph.indepSetNeighborCount_def`,
  `SimpleGraph.indepSetNeighborCount_eq_zero_of_not_exists`,
  `SimpleGraph.indepSetNeighborCount_eq_zero_of_indepNum_lt`,
  `SimpleGraph.HasRegularIndepSets.indepSetNeighborCount_eq_ncard`,
  `SimpleGraph.HasRegularIndepSets.indepSetNeighborCount_eq_card_finsetNeighborFinset`,
  `SimpleGraph.indepSetNeighborCount_zero`,
  `SimpleGraph.HasRegularIndepSets.isRegularOfDegree`,
  `SimpleGraph.HasRegularIndepSets.degree_eq`,
  `SimpleGraph.Iso.indepSetNeighborCount_eq`.
* `SimpleGraph.IsTwoUniform`, `SimpleGraph.isTwoUniform_def`, `SimpleGraph.isTwoUniform_iff`,
  `SimpleGraph.IsTwoUniform.ne_bot`, `SimpleGraph.IsTwoUniform.hasRegularIndepSets`,
  `SimpleGraph.IsTwoUniform.ncard_neighborSet_inter_eq_two`,
  `SimpleGraph.IsTwoUniform.card_neighborFinset_inter_eq_two`, `SimpleGraph.Iso.isTwoUniform_iff`,
  `SimpleGraph.IsTwoUniform.indepSetNeighborCount_one_pos`,
  `SimpleGraph.IsTwoUniform.degree_pos`, `SimpleGraph.cycleGraph_four_isTwoUniform`,
  `SimpleGraph.top_fin_three_hasRegularIndepSets`, `SimpleGraph.top_fin_three_not_isTwoUniform`,
  `SimpleGraph.bot_fin_two_not_isTwoUniform`.
-/

public section

namespace SimpleGraph

/-! ### 1. Independent-Set Regularity -/

section RegularIndepSets

variable {V W : Type*}

/-- Graph isomorphisms map open neighborhoods of vertex sets to open neighborhoods of image
sets. -/
theorem Iso.image_setNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : e '' G.setNeighborSet S = H.setNeighborSet (e '' S) := by
  ext w
  simp only [Set.mem_image, mem_setNeighborSet]
  constructor
  · rintro ⟨u, ⟨v, hv, hvu⟩, rfl⟩
    exact ⟨e v, ⟨v, hv, rfl⟩, e.map_adj_iff.mpr hvu⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, hvw⟩
    exact ⟨e.symm w, ⟨v, hv, e.map_adj_iff.mp (by simpa using hvw)⟩, e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve and reflect independent vertex sets. -/
theorem Iso.isIndepSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h a ha b hb hab hadj ↦ ?_, fun h x hx y hy hxy hadj ↦ ?_⟩
  · exact h (Set.mem_image_of_mem e ha) (Set.mem_image_of_mem e hb) (e.injective.ne hab)
      (e.map_adj_iff.mpr hadj)
  · rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact h ha hb (fun h' ↦ hxy (congrArg e h')) (e.map_adj_iff.mp hadj)

/-- A finite simple graph `G` has **regular independent sets** if any two independent vertex
finsets of the same cardinality have open neighborhoods of the same cardinality. -/
def HasRegularIndepSets [Finite V] (G : SimpleGraph V) : Prop := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact ∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
    S.card = T.card →
      (G.finsetNeighborFinset S).card = (G.finsetNeighborFinset T).card

/-- Definitional expansion of `SimpleGraph.HasRegularIndepSets`. -/
theorem hasRegularIndepSets_def [Finite V] (G : SimpleGraph V) :
    G.HasRegularIndepSets =
      (∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
        S.card = T.card →
          (G.setNeighborSet (S : Set V)).ncard = (G.setNeighborSet (T : Set V)).ncard) := by
  rw [HasRegularIndepSets]
  simp only [show ∀ (inst1 : Fintype V) (inst2 : DecidableEq V) (S : Finset V),
      (@finsetNeighborFinset V inst1 inst2 G S).card = (G.setNeighborSet (S : Set V)).ncard
    from fun _ _ S ↦ by rw [← Set.ncard_coe_finset, G.coe_finsetNeighborFinset]]

/-- Logical characterization of `SimpleGraph.HasRegularIndepSets`. -/
@[simp, grind =]
theorem hasRegularIndepSets_iff [Finite V] (G : SimpleGraph V) :
    G.HasRegularIndepSets ↔
      ∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
        S.card = T.card →
          (G.setNeighborSet (S : Set V)).ncard = (G.setNeighborSet (T : Set V)).ncard := by
  rw [hasRegularIndepSets_def]

/-- Finset-neighborhood characterization of `SimpleGraph.HasRegularIndepSets`. -/
theorem hasRegularIndepSets_iff_finsetNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.HasRegularIndepSets ↔
      ∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
        S.card = T.card →
          (G.finsetNeighborFinset S).card = (G.finsetNeighborFinset T).card := by
  simp only [hasRegularIndepSets_iff, ← G.coe_finsetNeighborFinset, Set.ncard_coe_finset]

private lemma disjoint_finsetNeighborFinset_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    Disjoint (G.finsetNeighborFinset S) S := by
  rw [Finset.disjoint_left]
  intro u huN huS
  obtain ⟨v, hvS, hvu⟩ := (G.mem_finsetNeighborFinset S u).mp huN
  exact hS hvS huS (G.ne_of_adj hvu) hvu

/-- For an independent finset `S`, its closed neighborhood has cardinality `|N(S)| + |S|`. -/
theorem card_finsetClosedNeighborFinset_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (G.finsetClosedNeighborFinset S).card = (G.finsetNeighborFinset S).card + S.card := by
  rw [G.finsetClosedNeighborFinset_def S,
    Finset.card_union_of_disjoint (disjoint_finsetNeighborFinset_of_isIndepSet hS)]

/-- Closed-neighborhood characterization of `SimpleGraph.HasRegularIndepSets`: `G` has regular
independent sets if and only if independent sets of equal cardinality have closed neighborhoods of
equal cardinality. -/
theorem hasRegularIndepSets_iff_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.HasRegularIndepSets ↔
      ∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
        S.card = T.card →
          (G.finsetClosedNeighborFinset S).card = (G.finsetClosedNeighborFinset T).card := by
  rw [hasRegularIndepSets_iff_finsetNeighborFinset]
  refine forall₅_congr fun S T hS hT hcard ↦ ?_
  rw [card_finsetClosedNeighborFinset_of_isIndepSet hS,
    card_finsetClosedNeighborFinset_of_isIndepSet hT, hcard]
  omega

/-- For an independent finset `S`, the complement of its closed neighborhood has cardinality
`|V| - |N(S)| - |S|`. -/
theorem card_compl_finsetClosedNeighborFinset_of_isIndepSet [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (G.finsetClosedNeighborFinset S)ᶜ.card =
      Fintype.card V - (G.finsetNeighborFinset S).card - S.card := by
  rw [Finset.card_compl, card_finsetClosedNeighborFinset_of_isIndepSet hS, Nat.sub_add_eq]

/-- Closed-neighborhood-complement characterization of `SimpleGraph.HasRegularIndepSets`:
`G` has regular independent sets if and only if independent sets of equal cardinality have
closed-neighborhood complements of equal cardinality. -/
theorem hasRegularIndepSets_iff_compl_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    G.HasRegularIndepSets ↔
      ∀ S T : Finset V, G.IsIndepSet (S : Set V) → G.IsIndepSet (T : Set V) →
        S.card = T.card →
          (G.finsetClosedNeighborFinset S)ᶜ.card = (G.finsetClosedNeighborFinset T)ᶜ.card := by
  rw [hasRegularIndepSets_iff_finsetNeighborFinset]
  refine forall₅_congr fun S T hS hT hcard ↦ ?_
  have hSle : (G.finsetNeighborFinset S).card + S.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (disjoint_finsetNeighborFinset_of_isIndepSet hS)]
    exact Finset.card_le_univ _
  have hTle : (G.finsetNeighborFinset T).card + T.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (disjoint_finsetNeighborFinset_of_isIndepSet hT)]
    exact Finset.card_le_univ _
  rw [card_compl_finsetClosedNeighborFinset_of_isIndepSet hS,
    card_compl_finsetClosedNeighborFinset_of_isIndepSet hT, ← Nat.sub_add_eq, ← Nat.sub_add_eq]
  omega

private lemma hasRegularIndepSets_of_iso [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : G.HasRegularIndepSets) : H.HasRegularIndepSets := by
  classical
  rw [hasRegularIndepSets_iff]
  intro S T hS hT hcard
  let S' : Finset V := S.map e.symm.toEquiv.toEmbedding
  let T' : Finset V := T.map e.symm.toEquiv.toEmbedding
  have hS' : G.IsIndepSet (S' : Set V) := by
    rw [Finset.coe_map]
    exact (e.symm.isIndepSet_image_iff (S : Set W)).mpr hS
  have hT' : G.IsIndepSet (T' : Set V) := by
    rw [Finset.coe_map]
    exact (e.symm.isIndepSet_image_iff (T : Set W)).mpr hT
  have hcard' : S'.card = T'.card := by
    simp only [S', T', Finset.card_map, hcard]
  have hNS : (H.setNeighborSet (S : Set W)).ncard = (G.setNeighborSet (S' : Set V)).ncard := by
    rw [← Set.ncard_image_of_injective (H.setNeighborSet (S : Set W)) e.symm.injective,
      e.symm.image_setNeighborSet (S : Set W)]
    congr 1
    ext v
    simp [S']
  have hNT : (H.setNeighborSet (T : Set W)).ncard = (G.setNeighborSet (T' : Set V)).ncard := by
    rw [← Set.ncard_image_of_injective (H.setNeighborSet (T : Set W)) e.symm.injective,
      e.symm.image_setNeighborSet (T : Set W)]
    congr 1
    ext v
    simp [T']
  rw [hNS, hNT]
  exact (hasRegularIndepSets_iff G).mp hG S' T' hS' hT' hcard'

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasRegularIndepSets`. -/
theorem Iso.hasRegularIndepSets_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasRegularIndepSets ↔ H.HasRegularIndepSets :=
  ⟨hasRegularIndepSets_of_iso e, hasRegularIndepSets_of_iso e.symm⟩

/-- Every finite edgeless graph has regular independent sets. -/
theorem hasRegularIndepSets_bot [Finite V] : (⊥ : SimpleGraph V).HasRegularIndepSets := by
  rw [hasRegularIndepSets_iff]
  intro S T _ _ _
  have hbot : ∀ U : Set V, (⊥ : SimpleGraph V).setNeighborSet U = ∅ := fun U ↦ by
    ext x; simp
  simp [hbot]

/-- Every finite complete graph has regular independent sets. -/
theorem hasRegularIndepSets_top [Finite V] : (⊤ : SimpleGraph V).HasRegularIndepSets := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [hasRegularIndepSets_iff_finsetNeighborFinset]
  intro S T hS hT hcard
  have hle : ∀ U : Finset V, (⊤ : SimpleGraph V).IsIndepSet (U : Set V) → U.card ≤ 1 := by
    intro U hU
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact hU ha hb hab hab
  have hScard := hle S hS
  have hTcard := hle T hT
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hScard with h0 | h1
  · have hT0 : T.card = 0 := hcard.symm.trans h0
    rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp hT0]
  · have hT1 : T.card = 1 := hcard.symm.trans h1
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hT1
    have hcard_top : ∀ v : V,
        ((⊤ : SimpleGraph V).finsetNeighborFinset {v}).card = Fintype.card V - 1 := by
      intro v
      rw [finsetNeighborFinset_singleton, neighborFinset_top, Finset.card_compl,
        Finset.card_singleton]
    rw [hcard_top a, hcard_top b]

end RegularIndepSets

/-! ### 2. Independent-Set Neighborhood Count -/

section IndepSetNeighborCount

variable {V W : Type*}

/-- For an independent-set cardinality `k`, the open-neighborhood cardinality of a chosen
`k`-element independent set of `G` (taking the value `0` if `G` has no independent set of
cardinality `k`). When `G.HasRegularIndepSets` holds, this equals `(G.setNeighborSet S).ncard`
for every `k`-element independent set `S`. -/
noncomputable def indepSetNeighborCount [Finite V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact if h : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k then
    (G.finsetNeighborFinset h.choose).card
  else 0

/-- Definitional expansion of `SimpleGraph.indepSetNeighborCount`. -/
theorem indepSetNeighborCount_def [Finite V] (G : SimpleGraph V) (k : ℕ)
    [Decidable (∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k)] :
    G.indepSetNeighborCount k =
      if h : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k then
        (G.setNeighborSet (h.choose : Set V)).ncard
      else 0 := by
  classical
  simp only [indepSetNeighborCount, show ∀ (inst1 : Fintype V) (inst2 : DecidableEq V)
      (S : Finset V), (@finsetNeighborFinset V inst1 inst2 G S).card =
        (G.setNeighborSet (S : Set V)).ncard
    from fun _ _ S ↦ by rw [← Set.ncard_coe_finset, G.coe_finsetNeighborFinset]]

/-- If `G` contains no `k`-element independent set, then `G.indepSetNeighborCount k = 0`. -/
theorem indepSetNeighborCount_eq_zero_of_not_exists [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : ¬ ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k) :
    G.indepSetNeighborCount k = 0 := by
  classical
  rw [indepSetNeighborCount_def, dite_eq_right hk]

/-- For an independent-set-regular graph `G`, `G.indepSetNeighborCount S.card` equals
`(G.setNeighborSet (S : Set V)).ncard` for every independent finset `S`. -/
theorem HasRegularIndepSets.indepSetNeighborCount_eq_ncard [Finite V] {G : SimpleGraph V}
    (hreg : G.HasRegularIndepSets) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.indepSetNeighborCount S.card = (G.setNeighborSet (S : Set V)).ncard := by
  classical
  have hex : ∃ T : Finset V, G.IsIndepSet (T : Set V) ∧ T.card = S.card := ⟨S, hS, rfl⟩
  rw [indepSetNeighborCount_def, dite_eq_left hex]
  exact (hasRegularIndepSets_iff G).mp hreg hex.choose S hex.choose_spec.1 hS hex.choose_spec.2

/-- Finset-cardinality form of `HasRegularIndepSets.indepSetNeighborCount_eq_ncard`. -/
theorem HasRegularIndepSets.indepSetNeighborCount_eq_card_finsetNeighborFinset
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} (hreg : G.HasRegularIndepSets)
    {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.indepSetNeighborCount S.card = (G.finsetNeighborFinset S).card := by
  rw [hreg.indepSetNeighborCount_eq_ncard hS, ← G.coe_finsetNeighborFinset S, Set.ncard_coe_finset]

/-- The open neighborhood of the empty independent set has cardinality `0`. -/
@[simp, grind =]
theorem indepSetNeighborCount_zero [Finite V] (G : SimpleGraph V) :
    G.indepSetNeighborCount 0 = 0 := by
  classical
  have hex : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = 0 :=
    ⟨∅, by simp [IsIndepSet], rfl⟩
  rw [indepSetNeighborCount_def, dite_eq_left hex]
  have hemp : hex.choose = ∅ := Finset.card_eq_zero.mp hex.choose_spec.2
  rw [hemp, Finset.coe_empty, G.setNeighborSet_empty, Set.ncard_empty]

/-- If `G.indepNum < k`, then `G` has no `k`-element independent set and
`G.indepSetNeighborCount k = 0`. -/
theorem indepSetNeighborCount_eq_zero_of_indepNum_lt [Finite V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.indepNum < k) : G.indepSetNeighborCount k = 0 := by
  refine indepSetNeighborCount_eq_zero_of_not_exists G ?_
  rintro ⟨S, hS, rfl⟩
  exact Nat.not_lt_of_ge hS.card_le_indepNum hk

/-- Every finite independent-set-regular graph is regular of degree `G.indepSetNeighborCount 1`. -/
theorem HasRegularIndepSets.isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.HasRegularIndepSets) :
    G.IsRegularOfDegree (G.indepSetNeighborCount 1) := by
  classical
  intro v
  have hv : G.IsIndepSet (({v} : Finset V) : Set V) := by simp [IsIndepSet]
  have h1 := hreg.indepSetNeighborCount_eq_card_finsetNeighborFinset hv
  rw [Finset.card_singleton, G.finsetNeighborFinset_singleton v,
    G.card_neighborFinset_eq_degree v] at h1
  exact h1.symm

/-- In a finite independent-set-regular graph, every vertex has degree
`G.indepSetNeighborCount 1`. -/
theorem HasRegularIndepSets.degree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.HasRegularIndepSets) (v : V) : G.degree v = G.indepSetNeighborCount 1 :=
  hreg.isRegularOfDegree v

/-- Graph isomorphisms preserve `indepSetNeighborCount` for independent-set-regular graphs. -/
theorem Iso.indepSetNeighborCount_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hreg : G.HasRegularIndepSets) (k : ℕ) :
    G.indepSetNeighborCount k = H.indepSetNeighborCount k := by
  classical
  by_cases h : ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ S.card = k
  · obtain ⟨S, hS, rfl⟩ := h
    have hregH : H.HasRegularIndepSets := e.hasRegularIndepSets_iff.mp hreg
    have hT : H.IsIndepSet ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
      rw [Finset.coe_map]
      exact (e.isIndepSet_image_iff (S : Set V)).mpr hS
    rw [hreg.indepSetNeighborCount_eq_ncard hS, ← Finset.card_map e.toEquiv.toEmbedding,
      hregH.indepSetNeighborCount_eq_ncard hT]
    have himg : ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) = e '' (S : Set V) := by
      ext w
      simp
    rw [himg, ← e.image_setNeighborSet (S : Set V),
      Set.ncard_image_of_injective (G.setNeighborSet (S : Set V)) e.injective]
  · have hH : ¬ ∃ T : Finset W, H.IsIndepSet (T : Set W) ∧ T.card = k := by
      rintro ⟨T, hT, rfl⟩
      refine h ⟨T.map e.symm.toEquiv.toEmbedding, ?_, Finset.card_map _⟩
      rw [Finset.coe_map]
      exact (e.symm.isIndepSet_image_iff (T : Set W)).mpr hT
    rw [indepSetNeighborCount_eq_zero_of_not_exists G h,
      indepSetNeighborCount_eq_zero_of_not_exists H hH]

end IndepSetNeighborCount

/-! ### 3. Two-Uniform Graphs -/

section TwoUniform

variable {V W : Type*}

/-- A finite simple graph `G` is **two-uniform** if it has at least one edge, has regular
independent sets, and every vertex outside any maximum independent set `S` of `G` has exactly
two neighbors in `S`. -/
def IsTwoUniform [Finite V] (G : SimpleGraph V) : Prop :=
  G ≠ ⊥ ∧ G.HasRegularIndepSets ∧
    ∀ S : Finset V, G.IsMaximumIndepSet S → ∀ v : V, v ∉ S →
      (G.neighborSet v ∩ (S : Set V)).ncard = 2

/-- Definitional expansion of `SimpleGraph.IsTwoUniform`. -/
theorem isTwoUniform_def [Finite V] (G : SimpleGraph V) :
    G.IsTwoUniform =
      (G ≠ ⊥ ∧ G.HasRegularIndepSets ∧
        ∀ S : Finset V, G.IsMaximumIndepSet S → ∀ v : V, v ∉ S →
          (G.neighborSet v ∩ (S : Set V)).ncard = 2) := by
  rw [IsTwoUniform]

/-- Logical characterization of `SimpleGraph.IsTwoUniform`. -/
@[simp, grind =]
theorem isTwoUniform_iff [Finite V] (G : SimpleGraph V) :
    G.IsTwoUniform ↔
      G ≠ ⊥ ∧ G.HasRegularIndepSets ∧
        ∀ S : Finset V, G.IsMaximumIndepSet S → ∀ v : V, v ∉ S →
          (G.neighborSet v ∩ (S : Set V)).ncard = 2 := by
  rw [isTwoUniform_def]

/-- A two-uniform graph is not edgeless. -/
theorem IsTwoUniform.ne_bot [Finite V] {G : SimpleGraph V} (h : G.IsTwoUniform) : G ≠ ⊥ :=
  ((isTwoUniform_iff G).mp h).1

/-- A two-uniform graph has regular independent sets. -/
theorem IsTwoUniform.hasRegularIndepSets [Finite V] {G : SimpleGraph V} (h : G.IsTwoUniform) :
    G.HasRegularIndepSets :=
  ((isTwoUniform_iff G).mp h).2.1

/-- Every vertex outside a maximum independent set `S` of a two-uniform graph has `ncard` two
neighbors in `S`. -/
theorem IsTwoUniform.ncard_neighborSet_inter_eq_two [Finite V] {G : SimpleGraph V}
    (h : G.IsTwoUniform) {S : Finset V} (hS : G.IsMaximumIndepSet S) {v : V} (hv : v ∉ S) :
    (G.neighborSet v ∩ (S : Set V)).ncard = 2 :=
  ((isTwoUniform_iff G).mp h).2.2 S hS v hv

/-- Finset-cardinality form of `SimpleGraph.IsTwoUniform.ncard_neighborSet_inter_eq_two`. -/
theorem IsTwoUniform.card_neighborFinset_inter_eq_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsTwoUniform) {S : Finset V}
    (hS : G.IsMaximumIndepSet S) {v : V} (hv : v ∉ S) :
    (G.neighborFinset v ∩ S).card = 2 := by
  have hnc := h.ncard_neighborSet_inter_eq_two hS hv
  rwa [← G.coe_neighborFinset v, ← Finset.coe_inter, Set.ncard_coe_finset] at hnc

private lemma isTwoUniform_of_iso [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTwoUniform) : H.IsTwoUniform := by
  rw [isTwoUniform_iff]
  refine ⟨?_, e.hasRegularIndepSets_iff.mp hG.hasRegularIndepSets, ?_⟩
  · intro hHbot
    apply hG.ne_bot
    have hfalse : ∀ x y : W, ¬ H.Adj x y := fun x y ↦ by
      rw [hHbot]
      exact (bot_adj x y).mp
    ext u v
    exact ⟨fun hadj ↦ hfalse (e u) (e v) (e.map_adj_iff.mpr hadj),
      fun hadj ↦ ((bot_adj u v).mp hadj).elim⟩
  · intro S hS w hw
    let S' : Finset V := S.map e.symm.toEquiv.toEmbedding
    have hS' : G.IsMaximumIndepSet S' := (e.symm.isMaximumIndepSet_map_iff S).mpr hS
    have hv : e.symm w ∉ S' := by
      simp only [S', Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, not_exists,
        not_and]
      intro u hu huw
      exact hw (e.symm.injective huw ▸ hu)
    have himg : e.symm '' (H.neighborSet w ∩ (S : Set W)) =
        G.neighborSet (e.symm w) ∩ (S' : Set V) := by
      ext x
      simp only [S', Set.mem_image, Set.mem_inter_iff, mem_neighborSet, Finset.mem_coe,
        Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · rintro ⟨y, ⟨hwy, hyS⟩, rfl⟩
        exact ⟨e.symm.map_adj_iff.mpr hwy, y, hyS, rfl⟩
      · rintro ⟨hx, u, huS, hux⟩
        have heq : u = e x := e.symm.injective (hux.trans (e.symm_apply_apply x).symm)
        refine ⟨e x, ⟨?_, ?_⟩, e.symm_apply_apply x⟩
        · simpa [e.apply_symm_apply] using e.map_adj_iff.mpr hx
        · exact heq ▸ huS
    rw [← Set.ncard_image_of_injective (H.neighborSet w ∩ (S : Set W)) e.symm.injective, himg]
    exact hG.ncard_neighborSet_inter_eq_two hS' hv

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsTwoUniform`. -/
theorem Iso.isTwoUniform_iff [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTwoUniform ↔ H.IsTwoUniform :=
  ⟨isTwoUniform_of_iso e, isTwoUniform_of_iso e.symm⟩

/-- Every two-uniform graph has positive `indepSetNeighborCount 1`. -/
theorem IsTwoUniform.indepSetNeighborCount_one_pos [Finite V] {G : SimpleGraph V}
    (h : G.IsTwoUniform) : 0 < G.indepSetNeighborCount 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hadj : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    apply h.ne_bot
    ext u v
    exact ⟨fun huv ↦ hno u v huv, fun huv ↦ ((bot_adj u v).mp huv).elim⟩
  obtain ⟨u, v, huv⟩ := hadj
  rw [← h.hasRegularIndepSets.degree_eq u, ← G.card_neighborFinset_eq_degree u]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩

/-- Every vertex in a finite two-uniform graph has positive degree. -/
theorem IsTwoUniform.degree_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsTwoUniform) (v : V) : 0 < G.degree v := by
  rw [h.hasRegularIndepSets.degree_eq v]
  exact h.indepSetNeighborCount_one_pos

/-- Non-vacuity witness: the `4`-cycle `cycleGraph 4` is two-uniform. -/
theorem cycleGraph_four_isTwoUniform : (cycleGraph 4).IsTwoUniform := by
  rw [isTwoUniform_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro hbot
    have hadj : (cycleGraph 4).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  · rw [hasRegularIndepSets_iff_finsetNeighborFinset]
    have hcard : ∀ S : Finset (Fin 4),
        (cycleGraph 4).IsIndepSet (S : Set (Fin 4)) →
          (S.biUnion fun v ↦ (cycleGraph 4).neighborFinset v).card =
            if S.card = 0 then 0 else 2 := by
      decide
    intro S T hS hT hST
    rw [finsetNeighborFinset_def, finsetNeighborFinset_def, hcard S hS, hcard T hT, hST]
  · intro S hS v hv
    have hmem : S ∈ (cycleGraph 4).maxIndepFinsets :=
      ((cycleGraph 4).mem_maxIndepFinsets_iff S).mpr hS
    rw [maxIndepFinsets_cycleGraph_four, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [← (cycleGraph 4).coe_neighborFinset v, ← Finset.coe_inter, Set.ncard_coe_finset]
    rcases hmem with rfl | rfl <;> fin_cases v <;>
      first
      | exact absurd (by decide) hv
      | decide

/-- Positive witness for independent-set regularity: `⊤ : SimpleGraph (Fin 3)` has regular
independent sets. -/
theorem top_fin_three_hasRegularIndepSets : (⊤ : SimpleGraph (Fin 3)).HasRegularIndepSets :=
  hasRegularIndepSets_top

/-- Separation witness: `⊤ : SimpleGraph (Fin 3)` has regular independent sets but is not
two-uniform. -/
theorem top_fin_three_not_isTwoUniform : ¬ (⊤ : SimpleGraph (Fin 3)).IsTwoUniform := by
  intro h
  have hmax : (⊤ : SimpleGraph (Fin 3)).IsMaximumIndepSet {0} := by
    rw [← mem_maxIndepFinsets_iff, maxIndepFinsets_top]
    simp
  have hcard : ((⊤ : SimpleGraph (Fin 3)).neighborFinset 1 ∩ {0}).card = 2 :=
    h.card_neighborFinset_inter_eq_two hmax (by decide : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)))
  have h1 : ((⊤ : SimpleGraph (Fin 3)).neighborFinset 1 ∩ {0}).card = 1 := by decide
  omega

/-- Separation witness: `⊥ : SimpleGraph (Fin 2)` has regular independent sets but is not
two-uniform because it is edgeless. -/
theorem bot_fin_two_not_isTwoUniform : ¬ (⊥ : SimpleGraph (Fin 2)).IsTwoUniform := by
  intro h
  exact h.ne_bot rfl

end TwoUniform

end SimpleGraph

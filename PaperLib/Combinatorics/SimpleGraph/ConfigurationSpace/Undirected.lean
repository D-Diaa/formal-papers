module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Combinatorics.SimpleGraph.FeasibleIndepSet
public import PaperLib.Combinatorics.SimpleGraph.IndependentSetRegularity
public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SimpleGraph.ConfigurationSpace.Basic
import Mathlib.Tactic.FinCases

/-!
# Undirected Configuration Space

This module develops the undirected configuration space `PaperLib.SimpleGraph.configSpace` of a
degree sequence `d : V → ℕ`, realized as the line graph of the complete graph `⊤` on the stub
space `ProbabilityTheory.ConfigurationModel.Stub d`, together with its independence regularity,
two-uniformity, and simple-graph realization fiber theory.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.configSpace`: the undirected configuration space `G_d` of a degree
  sequence `d : V → ℕ`, defined as `(⊤ : SimpleGraph (Stub d)).lineGraph`.
* `PaperLib.SimpleGraph.configSpaceIndepEquivEdgeMatching`,
  `PaperLib.SimpleGraph.configSpaceIndepFinsetsEquivMatchingFinsets`,
  `PaperLib.SimpleGraph.configSpaceIndepSetFinsetEquivEdgeMatchings`: bijections between
  independent sets of `configSpace d` and matchings of `⊤` on `Stub d`.
* `PaperLib.SimpleGraph.configSpaceForbidden`: forbidden vertex set `F_d` of self-loop stub pairs.
* `PaperLib.SimpleGraph.configSpaceEquivRel`: equivalence relation `R_d` identifying stub pairs
  projecting to the same unordered pair of base vertices.
* `PaperLib.SimpleGraph.configSpaceInducedGraph`: simple graph on `V` induced by a finset of
  vertices of `configSpace d`.
* `PaperLib.SimpleGraph.configSpaceRealizationFiber`: finset of feasible maximum independent sets
  of `(configSpace d, F_d, R_d)` inducing a given simple graph `G` on `V`.

## Main results

* `PaperLib.SimpleGraph.card_configSpace_vertex`, `PaperLib.SimpleGraph.configSpace_ne_bot_iff`,
  `PaperLib.SimpleGraph.configSpace_indepNum_eq`,
  `PaperLib.SimpleGraph.configSpace_maximal_isIndepSet_iff_isMaximumIndepSet`: vertex count
  `(degreeSequenceSum d).choose 2`, non-edgelessness criterion `3 ≤ degreeSequenceSum d`,
  independence number `degreeSequenceSum d / 2`, and maximal-equals-maximum independence.
* `PaperLib.SimpleGraph.card_compl_closedNeighborFinset_configSpace`,
  `PaperLib.SimpleGraph.configSpace_hasRegularIndepSets`,
  `PaperLib.SimpleGraph.configSpace_indepSetNeighborCount_eq`,
  `PaperLib.SimpleGraph.configSpace_isTwoUniform_iff`,
  `PaperLib.SimpleGraph.card_neighborFinset_inter_of_nonadj_configSpace`: independent-set
  neighborhood formulas, `HasRegularIndepSets`, `IsTwoUniform` for even degree sums `≥ 4`, and
  exact common-neighbor count `4` for distinct non-adjacent vertices.
* `PaperLib.SimpleGraph.mem_configSpaceRealizationFiber_iff_feasible`,
  `PaperLib.SimpleGraph.degree_configSpaceInducedGraph_eq_of_feasible`,
  `PaperLib.SimpleGraph.card_configSpaceRealizationFiber`,
  `PaperLib.SimpleGraph.natCard_configSpaceRealizationFiber`: feasible maximum independent set
  bridge, degree preservation, and exact realization fiber count `∏ v, (d v)!`.

## References

* [B. Bollobás, *A probabilistic proof of an asymptotic formula for the number of labelled regular
  graphs*][bollobas_1980] (1980), *European Journal of Combinatorics*, 1(4), 311–316, Section 2
  (Configuration model and simple-graph realization fiber count),
  doi:10.1016/S0195-6698(80)80030-8.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Springer, Ch. 1 (The Basics) & Ch. 2
  (Matching, Covering and Packing), doi:10.1007/978-3-662-70107-2.
* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, Ch. 1–2 (Set Systems and Graph
  Matchings), ISBN 0521330599.

## Tags

configuration space, configuration model, line graph, matching, independent set regularity,
two-uniform graph, degree sequence realization
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph ProbabilityTheory.ConfigurationModel

section UndirectedConfigSpace

variable {V : Type*}

/-- Configuration space `G_d` of a degree sequence `d : V → ℕ`: line graph of `⊤` on `Stub d`. -/
def configSpace (d : V → ℕ) : SimpleGraph ↥((⊤ : SimpleGraph (Stub d)).edgeSet) :=
  (⊤ : SimpleGraph (Stub d)).lineGraph

/-- `configSpace d` is equal to the line graph of the complete graph `⊤` on `Stub d`. -/
theorem configSpace_def (d : V → ℕ) :
    configSpace d = (⊤ : SimpleGraph (Stub d)).lineGraph := by
  rw [configSpace]

/-- Adjacency characterization in `configSpace d`: distinct stub pairs sharing a stub. -/
theorem configSpace_adj_iff (d : V → ℕ) (u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    (configSpace d).Adj u v ↔
      u ≠ v ∧ ∃ x : Stub d, x ∈ (u : Sym2 (Stub d)) ∧ x ∈ (v : Sym2 (Stub d)) := by
  rw [configSpace_def, lineGraph_adj_iff_exists]

/-- Two distinct vertices of `configSpace d` sharing a stub are adjacent. -/
theorem configSpace_adj_of_mem {d : V → ℕ} {u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hne : u ≠ v) {x : Stub d} (hu : x ∈ (u : Sym2 (Stub d))) (hv : x ∈ (v : Sym2 (Stub d))) :
    (configSpace d).Adj u v :=
  (configSpace_adj_iff d u v).mpr ⟨hne, x, hu, hv⟩

/-- Adjacency characterization in `configSpace d` via non-disjointness of stub finsets. -/
theorem configSpace_adj_iff_not_disjoint [DecidableEq V] (d : V → ℕ)
    (u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    (configSpace d).Adj u v ↔ u ≠ v ∧ ¬ Disjoint u.1.toFinset v.1.toFinset := by
  rw [configSpace_adj_iff, Finset.not_disjoint_iff]
  simp only [Sym2.mem_toFinset]

/-- Distinct non-adjacent vertices of `configSpace d` have disjoint underlying stub finsets. -/
theorem disjoint_toFinset_of_not_configSpace_adj [DecidableEq V] {d : V → ℕ}
    {u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hne : u ≠ v)
    (hnadj : ¬ (configSpace d).Adj u v) :
    Disjoint u.1.toFinset v.1.toFinset := by
  by_contra h
  exact hnadj ((configSpace_adj_iff_not_disjoint d u v).mpr ⟨hne, h⟩)

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.configSpace`. -/
instance instDecidableRelConfigSpaceAdj [DecidableEq V] (d : V → ℕ) :
    DecidableRel (configSpace d).Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ¬ Disjoint u.1.toFinset v.1.toFinset)
    (configSpace_adj_iff_not_disjoint d u v).symm

/-- Number of vertices of `configSpace d`: `(degreeSequenceSum d).choose 2`. -/
theorem card_configSpace_vertex [Fintype V] (d : V → ℕ)
    [Fintype ↥((⊤ : SimpleGraph (Stub d)).edgeSet)] :
    Fintype.card ↥((⊤ : SimpleGraph (Stub d)).edgeSet) = (degreeSequenceSum d).choose 2 := by
  classical
  have h1 : Fintype.card ↥((⊤ : SimpleGraph (Stub d)).edgeSet) =
      (⊤ : SimpleGraph (Stub d)).edgeFinset.card := by
    convert card_edgeSet (G := ⊤)
  have h2 : (⊤ : SimpleGraph (Stub d)).edgeFinset.card = (Fintype.card (Stub d)).choose 2 := by
    convert card_edgeFinset_top_eq_card_choose_two (V := Stub d)
  rw [h1, h2, card_stub]

private lemma mk_top_stub_edgeSet {d : V → ℕ} {x y : Stub d} (hxy : x ≠ y) :
    s(x, y) ∈ (⊤ : SimpleGraph (Stub d)).edgeSet := by
  simpa using hxy

private lemma ne_of_mem_top_stub_edgeSet {d : V → ℕ} {x y : Stub d}
    (h : s(x, y) ∈ (⊤ : SimpleGraph (Stub d)).edgeSet) : x ≠ y := by
  simpa using h

/-- `configSpace d` is non-edgeless iff `3 ≤ degreeSequenceSum d`. -/
theorem configSpace_ne_bot_iff [Fintype V] (d : V → ℕ) :
    configSpace d ≠ ⊥ ↔ 3 ≤ degreeSequenceSum d := by
  classical
  rw [ne_bot_iff_exists_adj]
  refine ⟨?_, fun h3 ↦ ?_⟩
  · -- Forward: two adjacent stub pairs expose three pairwise distinct stubs.
    rintro ⟨⟨eu, heu⟩, ⟨ev, hev⟩, huv⟩
    obtain ⟨hne, z, hzu, hzv⟩ := (configSpace_adj_iff d _ _).mp huv
    induction eu using Sym2.ind with | _ a b =>
    induction ev using Sym2.ind with | _ c e =>
    have hab := ne_of_mem_top_stub_edgeSet heu
    have hce := ne_of_mem_top_stub_edgeSet hev
    have h3 : ∃ x y w : Stub d, x ≠ y ∧ x ≠ w ∧ y ≠ w := by
      rcases Sym2.mem_iff.mp hzu with rfl | rfl <;> rcases Sym2.mem_iff.mp hzv with rfl | rfl
      · exact ⟨z, b, e, hab, hce, fun h ↦ hne (Subtype.ext (h ▸ rfl))⟩
      · exact ⟨z, b, c, hab, hce.symm, fun h ↦ hne (Subtype.ext (by subst h; exact Sym2.eq_swap))⟩
      · exact ⟨z, a, e, hab.symm, hce, fun h ↦ hne (Subtype.ext (by subst h; exact Sym2.eq_swap))⟩
      · exact ⟨z, a, c, hab.symm, hce.symm, fun h ↦ hne (Subtype.ext (h ▸ rfl))⟩
    obtain ⟨x, y, w, hxy, hxw, hyw⟩ := h3
    rw [← card_stub]
    have hcard : ({x, y, w} : Finset (Stub d)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxw]), Finset.card_pair hyw]
    simpa [hcard] using Finset.card_le_univ ({x, y, w} : Finset (Stub d))
  · -- Backward: three distinct stubs form two adjacent vertices `{x, y}` and `{x, w}`.
    rw [← card_stub] at h3
    obtain ⟨s, -, hsc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Stub d))) h3
    obtain ⟨x, t, hx, -, htc⟩ := Finset.card_eq_succ.mp hsc
    obtain ⟨y, w, hyw, rfl⟩ := Finset.card_eq_two.mp htc
    have hxy : x ≠ y := fun h ↦ hx (by simp [h])
    have hxw : x ≠ w := fun h ↦ hx (by simp [h])
    refine ⟨⟨s(x, y), mk_top_stub_edgeSet hxy⟩, ⟨s(x, w), mk_top_stub_edgeSet hxw⟩,
      configSpace_adj_of_mem (fun h ↦ hyw ?_) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩
    rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (hxw h1).elim

/-- For an even degree sequence sum, `configSpace d` is non-edgeless iff
`4 ≤ degreeSequenceSum d`. -/
theorem configSpace_ne_bot_iff_of_even [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) : configSpace d ≠ ⊥ ↔ 4 ≤ degreeSequenceSum d := by
  rw [configSpace_ne_bot_iff]
  obtain ⟨m, hm⟩ := hd
  omega

/-- Independent sets in `configSpace d` correspond to matching sets in `⊤` on `Stub d`. -/
theorem isIndepSet_configSpace_iff_isMatchingSet (d : V → ℕ)
    (S : Set ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    (configSpace d).IsIndepSet S ↔ (⊤ : SimpleGraph (Stub d)).IsMatchingSet (Subtype.val '' S) :=
  configSpace_def d ▸ isIndepSet_lineGraph_iff_isMatchingSet _ S

/-- Independent finsets in `configSpace d` correspond to edge matchings of `⊤` on `Stub d`. -/
theorem isIndepSet_configSpace_iff_isEdgeMatching (d : V → ℕ)
    (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    (configSpace d).IsIndepSet (S : Set _) ↔
      (⊤ : SimpleGraph (Stub d)).IsEdgeMatching S.card (S.map (Function.Embedding.subtype _)) :=
  configSpace_def d ▸ isIndepSet_lineGraph_iff_isEdgeMatching _ S

/-- Equivalence between independent finsets of `configSpace d` and edge matchings of `⊤`. -/
noncomputable def configSpaceIndepEquivEdgeMatching (d : V → ℕ) :
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet) // (configSpace d).IsIndepSet (S : Set _)} ≃
      {M : Finset (Sym2 (Stub d)) // (⊤ : SimpleGraph (Stub d)).IsEdgeMatching M.card M} :=
  lineGraphIndepEquivEdgeMatching (⊤ : SimpleGraph (Stub d)) (configSpace d) (configSpace_def d)

/-- Forward action of `configSpaceIndepEquivEdgeMatching` on underlying finsets. -/
@[simp, grind =]
theorem configSpaceIndepEquivEdgeMatching_apply_coe (d : V → ℕ)
    (S : {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet) //
      (configSpace d).IsIndepSet (S : Set _)}) :
    ((configSpaceIndepEquivEdgeMatching d S).1 : Finset (Sym2 (Stub d))) =
      S.1.map (Function.Embedding.subtype _) := by
  rw [configSpaceIndepEquivEdgeMatching]
  exact lineGraphIndepEquivEdgeMatching_apply_coe _ _ _ S

/-- Membership characterization for the inverse of `configSpaceIndepEquivEdgeMatching`. -/
@[simp, grind =]
theorem mem_configSpaceIndepEquivEdgeMatching_symm_iff (d : V → ℕ)
    (M : {M : Finset (Sym2 (Stub d)) // (⊤ : SimpleGraph (Stub d)).IsEdgeMatching M.card M})
    (u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    u ∈ ((configSpaceIndepEquivEdgeMatching d).symm M).1 ↔ u.1 ∈ M.1 := by
  rw [configSpaceIndepEquivEdgeMatching]
  exact mem_lineGraphIndepEquivEdgeMatching_symm_iff _ _ _ M u

/-- Equivalence between `(configSpace d).indepFinsets` and `⊤.matchingFinsets`. -/
noncomputable def configSpaceIndepFinsetsEquivMatchingFinsets [Fintype V] [DecidableEq V]
    (d : V → ℕ) : (configSpace d).indepFinsets ≃ (⊤ : SimpleGraph (Stub d)).matchingFinsets :=
  lineGraphIndepFinsetsEquivMatchingFinsets (⊤ : SimpleGraph (Stub d)) (configSpace d)
    (configSpace_def d)

/-- Forward action of `configSpaceIndepFinsetsEquivMatchingFinsets` on underlying finsets. -/
@[simp, grind =]
theorem configSpaceIndepFinsetsEquivMatchingFinsets_apply_coe [Fintype V] [DecidableEq V]
    (d : V → ℕ) (S : (configSpace d).indepFinsets) :
    ((configSpaceIndepFinsetsEquivMatchingFinsets d S).1 : Finset (Sym2 (Stub d))) =
      S.1.map (Function.Embedding.subtype _) := by
  rw [configSpaceIndepFinsetsEquivMatchingFinsets]
  exact lineGraphIndepFinsetsEquivMatchingFinsets_apply_coe _ _ _ S

/-- Membership characterization for the inverse of
`configSpaceIndepFinsetsEquivMatchingFinsets`. -/
@[simp, grind =]
theorem mem_configSpaceIndepFinsetsEquivMatchingFinsets_symm_iff [Fintype V] [DecidableEq V]
    (d : V → ℕ) (M : (⊤ : SimpleGraph (Stub d)).matchingFinsets)
    (u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    u ∈ ((configSpaceIndepFinsetsEquivMatchingFinsets d).symm M).1 ↔ u.1 ∈ M.1 := by
  rw [configSpaceIndepFinsetsEquivMatchingFinsets]
  exact mem_lineGraphIndepFinsetsEquivMatchingFinsets_symm_iff _ _ _ M u

/-- Equivalence between `(configSpace d).indepSetFinset r` and `⊤.edgeMatchings r`. -/
noncomputable def configSpaceIndepSetFinsetEquivEdgeMatchings [Fintype V] [DecidableEq V]
    (d : V → ℕ) (r : ℕ) :
    (configSpace d).indepSetFinset r ≃ (⊤ : SimpleGraph (Stub d)).edgeMatchings r :=
  lineGraphIndepSetFinsetEquivEdgeMatchings (⊤ : SimpleGraph (Stub d)) (configSpace d)
    (configSpace_def d) r

/-- Forward action of `configSpaceIndepSetFinsetEquivEdgeMatchings` on underlying finsets. -/
@[simp, grind =]
theorem configSpaceIndepSetFinsetEquivEdgeMatchings_apply_coe [Fintype V] [DecidableEq V]
    (d : V → ℕ) (r : ℕ) (S : (configSpace d).indepSetFinset r) :
    ((configSpaceIndepSetFinsetEquivEdgeMatchings d r S).1 : Finset (Sym2 (Stub d))) =
      S.1.map (Function.Embedding.subtype _) := by
  rw [configSpaceIndepSetFinsetEquivEdgeMatchings]
  exact lineGraphIndepSetFinsetEquivEdgeMatchings_apply_coe _ _ _ r S

/-- Membership characterization for the inverse of
`configSpaceIndepSetFinsetEquivEdgeMatchings`. -/
@[simp, grind =]
theorem mem_configSpaceIndepSetFinsetEquivEdgeMatchings_symm_iff [Fintype V] [DecidableEq V]
    (d : V → ℕ) (r : ℕ) (M : (⊤ : SimpleGraph (Stub d)).edgeMatchings r)
    (u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    u ∈ ((configSpaceIndepSetFinsetEquivEdgeMatchings d r).symm M).1 ↔ u.1 ∈ M.1 := by
  rw [configSpaceIndepSetFinsetEquivEdgeMatchings]
  exact mem_lineGraphIndepSetFinsetEquivEdgeMatchings_symm_iff _ _ _ r M u

private def coveredStubs [DecidableEq V] {d : V → ℕ}
    (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) : Finset (Stub d) :=
  S.biUnion fun u ↦ u.1.toFinset

private lemma mem_coveredStubs_iff [DecidableEq V] {d : V → ℕ}
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} {x : Stub d} :
    x ∈ coveredStubs S ↔ ∃ u ∈ S, x ∈ (u : Sym2 (Stub d)) := by
  simp [coveredStubs, Sym2.mem_toFinset]

private lemma card_coveredStubs_of_isIndepSet [DecidableEq V] {d : V → ℕ}
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet (S : Set _)) : (coveredStubs S).card = 2 * S.card := by
  have hpw : (S : Set ↥((⊤ : SimpleGraph (Stub d)).edgeSet)).PairwiseDisjoint
      fun u ↦ u.1.toFinset := fun u hu v hv hne ↦
    disjoint_toFinset_of_not_configSpace_adj hne (hS hu hv hne)
  rw [coveredStubs, Finset.card_biUnion hpw,
    Finset.sum_congr rfl fun u _ ↦ Sym2.card_toFinset_of_not_isDiag u.1
      ((⊤ : SimpleGraph _).not_isDiag_of_mem_edgeSet u.2),
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- Twice the cardinality of any independent finset in `configSpace d` is at most
`degreeSequenceSum d`. -/
theorem two_mul_card_le_degreeSequenceSum_of_isIndepSet_configSpace [Fintype V] {d : V → ℕ}
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet (S : Set _)) : 2 * S.card ≤ degreeSequenceSum d := by
  classical
  rw [← card_stub, ← card_coveredStubs_of_isIndepSet hS]
  exact Finset.card_le_univ _

private lemma exists_extend_isIndepSet_configSpace [Fintype V] {d : V → ℕ}
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet (S : Set _)) :
    ∃ T, S ⊆ T ∧ (configSpace d).IsIndepSet (T : Set _) ∧ T.card = degreeSequenceSum d / 2 := by
  classical
  have hle := two_mul_card_le_degreeSequenceSum_of_isIndepSet_configSpace hS
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : S.card ≤ degreeSequenceSum d / 2)
  clear hle
  induction k generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hS, by omega⟩
  | succ k ih =>
    have hcov : 2 ≤ (Finset.univ \ coveredStubs S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
        card_coveredStubs_of_isIndepSet hS]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ coveredStubs S).card)
    have hx' := (Finset.mem_sdiff.mp hx).2
    have hy' := (Finset.mem_sdiff.mp hy).2
    let u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet) := ⟨s(x, y), mk_top_stub_edgeSet hxy⟩
    have huS : u ∉ S := fun hu ↦ hx' (mem_coveredStubs_iff.mpr ⟨u, hu, Sym2.mem_mk_left x y⟩)
    have hins : (configSpace d).IsIndepSet ((insert u S : Finset _) : Set _) := by
      rintro a ha b hb hne hadj
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      obtain ⟨-, z, hza, hzb⟩ := (configSpace_adj_iff d a b).mp hadj
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact hne rfl
      · rcases Sym2.mem_iff.mp hza with rfl | rfl <;>
          [exact hx' (mem_coveredStubs_iff.mpr ⟨b, hb, hzb⟩);
           exact hy' (mem_coveredStubs_iff.mpr ⟨b, hb, hzb⟩)]
      · rcases Sym2.mem_iff.mp hzb with rfl | rfl <;>
          [exact hx' (mem_coveredStubs_iff.mpr ⟨a, ha, hza⟩);
           exact hy' (mem_coveredStubs_iff.mpr ⟨a, ha, hza⟩)]
      · exact hS ha hb hne hadj
    obtain ⟨T, hST, hT, hTc⟩ := ih hins (by rw [Finset.card_insert_of_notMem huS]; omega)
    exact ⟨T, (Finset.subset_insert u S).trans hST, hT, hTc⟩

/-- Independence number of `configSpace d` equals `degreeSequenceSum d / 2`. -/
theorem configSpace_indepNum_eq [Fintype V] (d : V → ℕ) :
    (configSpace d).indepNum = degreeSequenceSum d / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (configSpace d).exists_isNIndepSet_indepNum
    have h2 := two_mul_card_le_degreeSequenceSum_of_isIndepSet_configSpace hS.isIndepSet
    rw [hS.card_eq] at h2
    omega
  · obtain ⟨T, -, hT, hTc⟩ := exists_extend_isIndepSet_configSpace (d := d) (S := ∅) (by simp)
    exact hTc ▸ hT.card_le_indepNum

/-- When `degreeSequenceSum d = 2 * m`, the independence number of `configSpace d` equals `m`. -/
theorem configSpace_indepNum_eq_of_even [Fintype V] {d : V → ℕ} {m : ℕ}
    (hd : degreeSequenceSum d = 2 * m) : (configSpace d).indepNum = m := by
  rw [configSpace_indepNum_eq, hd, Nat.mul_div_right _ (by decide)]

/-- When `degreeSequenceSum d = 2 * m`, a finset `S` is a maximum independent set of
`configSpace d` iff it is independent and has cardinality `m`. -/
theorem configSpace_isMaximumIndepSet_iff_card [Fintype V] {d : V → ℕ} {m : ℕ}
    (hd : degreeSequenceSum d = 2 * m) (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    (configSpace d).IsMaximumIndepSet S ↔ (configSpace d).IsIndepSet (S : Set _) ∧ S.card = m := by
  rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, isNIndepSet_iff,
    configSpace_indepNum_eq_of_even hd]

/-- Every inclusion-maximal independent set of `configSpace d` is maximum independent. -/
theorem configSpace_maximal_isIndepSet_iff_isMaximumIndepSet [Finite V] (d : V → ℕ)
    (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    Maximal (configSpace d).IsIndepSet (S : Set _) ↔ (configSpace d).IsMaximumIndepSet S := by
  classical
  have := Fintype.ofFinite V
  refine ⟨fun hmax ↦ ?_, fun hmis ↦ hmis.isMaximalIndepSet S⟩
  obtain ⟨T, hST, hT, hTc⟩ := exists_extend_isIndepSet_configSpace hmax.prop
  have hTS : T ⊆ S := fun x hx ↦ hmax.2 hT (Finset.coe_subset.mpr hST) hx
  rw [isMaximumIndepSet_iff_isNIndepSet_indepNum, configSpace_indepNum_eq, ← hTc]
  exact ⟨hmax.prop, le_antisymm (Finset.card_le_card hST) (Finset.card_le_card hTS)⟩

private lemma coveredStubs_eq_univ_of_isMaximumIndepSet [Fintype V] [DecidableEq V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) : coveredStubs S = Finset.univ := by
  obtain ⟨m, hm⟩ := hd
  have hm' : degreeSequenceSum d = 2 * m := by omega
  obtain ⟨hSind, hScard⟩ := (configSpace_isMaximumIndepSet_iff_card hm' S).mp hS
  exact Finset.eq_univ_of_card _ (by
    rw [card_coveredStubs_of_isIndepSet hSind, hScard, card_stub, hm'])

private lemma exists_unique_cover_of_isMaximumIndepSet [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (x : Stub d) :
    ∃! u ∈ S, x ∈ (u : Sym2 (Stub d)) := by
  classical
  have hcov := coveredStubs_eq_univ_of_isMaximumIndepSet hd hS
  obtain ⟨u, huS, hxu⟩ := mem_coveredStubs_iff.mp (hcov.symm ▸ Finset.mem_univ x)
  exact ⟨u, ⟨huS, hxu⟩, fun v ⟨hvS, hxv⟩ ↦
    unique_mem_of_lineGraph_indep (configSpace_def d ▸ hS.isIndepSet) hvS huS hxv hxu⟩

private lemma notMem_finsetClosedNeighborFinset_configSpace_iff [Fintype V] [DecidableEq V]
    {d : V → ℕ} {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    {v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} :
    v ∉ (configSpace d).finsetClosedNeighborFinset S ↔
      v.1.toFinset ⊆ Finset.univ \ coveredStubs S := by
  rw [mem_finsetClosedNeighborFinset, not_or, not_exists]
  simp_rw [not_and]
  refine ⟨fun ⟨hvS, hnadj⟩ x hx ↦ ?_, fun hsub ↦ ⟨fun hvS ↦ ?_, fun u huS hadj ↦ ?_⟩⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_coveredStubs_iff]
    rintro ⟨u, huS, hxu⟩
    exact hnadj u huS
      (configSpace_adj_of_mem (fun heq ↦ hvS (heq ▸ huS)) hxu (Sym2.mem_toFinset.mp hx))
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by
      rw [Sym2.card_toFinset_of_not_isDiag v.1 ((⊤ : SimpleGraph _).not_isDiag_of_mem_edgeSet v.2)]
      decide)
    exact (Finset.mem_sdiff.mp (hsub hx)).2
      (mem_coveredStubs_iff.mpr ⟨v, hvS, Sym2.mem_toFinset.mp hx⟩)
  · obtain ⟨_, x, hxu, hxv⟩ := (configSpace_adj_iff d u v).mp hadj
    exact (Finset.mem_sdiff.mp (hsub (Sym2.mem_toFinset.mpr hxv))).2
      (mem_coveredStubs_iff.mpr ⟨u, huS, hxu⟩)

/-- Complement of closed neighborhood cardinality for independent sets in `configSpace d`. -/
theorem card_compl_closedNeighborFinset_configSpace [Fintype V] [DecidableEq V] (d : V → ℕ)
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet (S : Set _)) :
    (Finset.univ \ (configSpace d).finsetClosedNeighborFinset S).card =
      (degreeSequenceSum d - 2 * S.card).choose 2 := by
  have huc : (Finset.univ \ coveredStubs S).card = degreeSequenceSum d - 2 * S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_stub,
      card_coveredStubs_of_isIndepSet hS]
  rw [← huc, ← Finset.card_powersetCard 2 (Finset.univ \ coveredStubs S)]
  refine Finset.card_bij (fun v _ ↦ v.1.toFinset)
    (fun v hv ↦ Finset.mem_powersetCard.mpr
      ⟨notMem_finsetClosedNeighborFinset_configSpace_iff.mp (Finset.mem_sdiff.mp hv).2,
       Sym2.card_toFinset_of_not_isDiag v.1 ((⊤ : SimpleGraph _).not_isDiag_of_mem_edgeSet v.2)⟩)
    (by
      rintro ⟨eu, heu⟩ _ ⟨ev, hev⟩ _ huv
      induction eu using Sym2.ind with | _ a b =>
      induction ev using Sym2.ind with | _ c e =>
      dsimp only at huv
      have ha := Sym2.mem_toFinset.mp (huv ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
      have hb := Sym2.mem_toFinset.mp (huv ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
      exact Subtype.ext ((Sym2.mem_and_mem_iff (ne_of_mem_top_stub_edgeSet heu)).mp ⟨ha, hb⟩).symm)
    (by
      intro P hP
      obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hPcard
      refine ⟨⟨s(x, y), mk_top_stub_edgeSet hxy⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        notMem_finsetClosedNeighborFinset_configSpace_iff.mpr fun z hz ↦
          hPsub (by simpa [Sym2.mem_toFinset, Sym2.mem_iff] using hz)⟩,
        by ext z; simp [Sym2.mem_toFinset, Sym2.mem_iff]⟩)

/-- Open-neighborhood cardinality of an independent finset `S` in `configSpace d`. -/
theorem card_finsetNeighborFinset_configSpace [Fintype V] [DecidableEq V] (d : V → ℕ)
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet (S : Set _)) :
    ((configSpace d).finsetNeighborFinset S).card =
      (degreeSequenceSum d).choose 2 - (degreeSequenceSum d - 2 * S.card).choose 2 - S.card := by
  rw [card_finsetNeighborFinset_of_compl (configSpace d) hS, card_configSpace_vertex d,
    card_compl_closedNeighborFinset_configSpace d hS]

/-- Open-neighborhood cardinality of an independent set `S` in `configSpace d`. -/
theorem ncard_setNeighborSet_configSpace [Fintype V] (d : V → ℕ)
    {S : Set ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hS : (configSpace d).IsIndepSet S) :
    ((configSpace d).setNeighborSet S).ncard =
      (degreeSequenceSum d).choose 2 -
        (degreeSequenceSum d - 2 * S.ncard).choose 2 - S.ncard := by
  classical
  exact ncard_setNeighborSet_of_finset (configSpace d)
    (f := fun k ↦ (degreeSequenceSum d).choose 2 - (degreeSequenceSum d - 2 * k).choose 2 - k)
    (fun T h ↦ card_finsetNeighborFinset_configSpace d h) hS

/-- Regularity of independent sets in `configSpace d`. -/
theorem ncard_setNeighborSet_eq_of_ncard_eq_configSpace [Finite V] (d : V → ℕ)
    {S T : Set ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsIndepSet S) (hT : (configSpace d).IsIndepSet T)
    (hcard : S.ncard = T.ncard) :
    ((configSpace d).setNeighborSet S).ncard = ((configSpace d).setNeighborSet T).ncard := by
  have := Fintype.ofFinite V
  rw [ncard_setNeighborSet_configSpace d hS, ncard_setNeighborSet_configSpace d hT, hcard]

/-- `configSpace d` has regular independent sets for every finite degree sequence `d`. -/
theorem configSpace_hasRegularIndepSets [Finite V] (d : V → ℕ) :
    (configSpace d).HasRegularIndepSets := by
  rw [hasRegularIndepSets_iff]
  intro S T hS hT hcard
  exact ncard_setNeighborSet_eq_of_ncard_eq_configSpace d hS hT
    (by simpa [Set.ncard_coe_finset] using hcard)

/-- Exact independent-set neighborhood count in `configSpace d` for `k ≤ (configSpace d).indepNum`.
-/
theorem configSpace_indepSetNeighborCount_eq [Fintype V] (d : V → ℕ) {k : ℕ}
    (hk : k ≤ (configSpace d).indepNum) :
    (configSpace d).indepSetNeighborCount k =
      (degreeSequenceSum d).choose 2 - (degreeSequenceSum d - 2 * k).choose 2 - k := by
  classical
  obtain ⟨T, hT⟩ := (configSpace d).exists_isNIndepSet_indepNum
  rw [← hT.card_eq] at hk
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hk
  have hSind : (configSpace d).IsIndepSet (S : Set _) :=
    hT.isIndepSet.mono (Finset.coe_subset.mpr hST)
  rw [← hScard, (configSpace_hasRegularIndepSets d).indepSetNeighborCount_eq_ncard hSind,
    ncard_setNeighborSet_configSpace d hSind, Set.ncard_coe_finset]

/-- When `degreeSequenceSum d` is even, every vertex outside a maximum independent set `S` has
exactly `2` neighbors in `S`. -/
theorem card_neighborFinset_inter_isMaximumIndepSet_configSpace [Fintype V] [DecidableEq V]
    {d : V → ℕ} (hd : Even (degreeSequenceSum d))
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S)
    {v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hv : v ∉ S) :
    ((configSpace d).neighborFinset v ∩ S).card = 2 := by
  rcases v with ⟨ev, hev⟩
  induction ev using Sym2.ind with | _ x y =>
  have hxy : x ≠ y := ne_of_mem_top_stub_edgeSet hev
  obtain ⟨u₁, ⟨hu₁S, hxu₁⟩, hu₁_uniq⟩ := exists_unique_cover_of_isMaximumIndepSet hd hS x
  obtain ⟨u₂, ⟨hu₂S, hyu₂⟩, hu₂_uniq⟩ := exists_unique_cover_of_isMaximumIndepSet hd hS y
  have hu₁₂ : u₁ ≠ u₂ := by
    rintro rfl
    exact hv ((Subtype.ext ((Sym2.mem_and_mem_iff hxy).mp ⟨hxu₁, hyu₂⟩) :
      u₁ = ⟨s(x, y), hev⟩) ▸ hu₁S)
  have hinter : (configSpace d).neighborFinset ⟨s(x, y), hev⟩ ∩ S = {u₁, u₂} := by
    ext w
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hadj, hwS⟩ ↦ ?_, ?_⟩
    · obtain ⟨-, z, hzv, hzw⟩ := (configSpace_adj_iff d _ w).mp hadj
      rcases Sym2.mem_iff.mp hzv with rfl | rfl
      · exact Or.inl (hu₁_uniq w ⟨hwS, hzw⟩)
      · exact Or.inr (hu₂_uniq w ⟨hwS, hzw⟩)
    · rintro (rfl | rfl)
      · exact ⟨configSpace_adj_of_mem (fun h ↦ hv (h ▸ hu₁S)) (Sym2.mem_mk_left x y) hxu₁, hu₁S⟩
      · exact ⟨configSpace_adj_of_mem (fun h ↦ hv (h ▸ hu₂S)) (Sym2.mem_mk_right x y) hyu₂, hu₂S⟩
  rw [hinter, Finset.card_pair hu₁₂]

/-- Set-cardinality form of `card_neighborFinset_inter_isMaximumIndepSet_configSpace`: for even
`degreeSequenceSum d`, every vertex outside a maximum independent set `S` has `2` neighbors in
`S`. -/
theorem ncard_neighborSet_inter_isMaximumIndepSet_configSpace [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S)
    {v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hv : v ∉ S) :
    ((configSpace d).neighborSet v ∩ (S : Set _)).ncard = 2 := by
  classical
  rw [← coe_neighborFinset, ← Finset.coe_inter, Set.ncard_coe_finset]
  exact card_neighborFinset_inter_isMaximumIndepSet_configSpace hd hS hv

/-- When `degreeSequenceSum d` is even, `configSpace d` is two-uniform iff
`4 ≤ degreeSequenceSum d`. -/
theorem configSpace_isTwoUniform_iff [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) :
    (configSpace d).IsTwoUniform ↔ 4 ≤ degreeSequenceSum d := by
  rw [isTwoUniform_iff]
  refine ⟨fun ⟨hne, _⟩ ↦ (configSpace_ne_bot_iff_of_even hd).mp hne, fun h4 ↦ ?_⟩
  exact ⟨(configSpace_ne_bot_iff_of_even hd).mpr h4, configSpace_hasRegularIndepSets d,
    fun _ hS _ hv ↦ ncard_neighborSet_inter_isMaximumIndepSet_configSpace hd hS hv⟩

/-- Any two distinct non-adjacent vertices in `configSpace d` have exactly `4` common neighbors. -/
theorem card_neighborFinset_inter_of_nonadj_configSpace [Fintype V] [DecidableEq V] (d : V → ℕ)
    {v w : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hne : v ≠ w) (hnadj : ¬ (configSpace d).Adj v w) :
    ((configSpace d).neighborFinset v ∩ (configSpace d).neighborFinset w).card = 4 := by
  have hdisj : Disjoint v.1.toFinset w.1.toFinset :=
    disjoint_toFinset_of_not_configSpace_adj hne hnadj
  have hprod : (v.1.toFinset ×ˢ w.1.toFinset).card = 4 := by
    rw [Finset.card_product,
      Sym2.card_toFinset_of_not_isDiag v.1 ((⊤ : SimpleGraph _).not_isDiag_of_mem_edgeSet v.2),
      Sym2.card_toFinset_of_not_isDiag w.1 ((⊤ : SimpleGraph _).not_isDiag_of_mem_edgeSet w.2)]
  rw [← hprod]
  refine (Finset.card_bij (fun p hp ↦ (⟨s(p.1, p.2), mk_top_stub_edgeSet (fun h ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp).1
        (h ▸ (Finset.mem_product.mp hp).2))⟩ : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)))
    (by
      rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
      simp only [Finset.mem_inter, mem_neighborFinset]
      refine ⟨configSpace_adj_of_mem
          (fun h ↦ Finset.disjoint_right.mp hdisj hb (by rw [h]; simp [Sym2.mem_toFinset]))
          (Sym2.mem_toFinset.mp ha) (Sym2.mem_mk_left a b),
        configSpace_adj_of_mem
          (fun h ↦ Finset.disjoint_left.mp hdisj ha (by rw [h]; simp [Sym2.mem_toFinset]))
          (Sym2.mem_toFinset.mp hb) (Sym2.mem_mk_right a b)⟩)
    (by
      rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rcases Sym2.eq_iff.mp (Subtype.mk.inj heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact (Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).1
          (h1 ▸ (Finset.mem_product.mp hp₂).2)).elim)
    (by
      intro u hu
      simp only [Finset.mem_inter, mem_neighborFinset] at hu
      obtain ⟨_, a, hav, hau⟩ := (configSpace_adj_iff d v u).mp hu.1
      obtain ⟨_, b, hbw, hbu⟩ := (configSpace_adj_iff d w u).mp hu.2
      have ha' := Sym2.mem_toFinset.mpr hav
      have hb' := Sym2.mem_toFinset.mpr hbw
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha', hb'⟩, Subtype.ext ((Sym2.mem_and_mem_iff
        (fun h : a = b ↦ Finset.disjoint_left.mp hdisj ha' (h ▸ hb'))).mp ⟨hau, hbu⟩).symm⟩)).symm

/-- Set-cardinality form of `card_neighborFinset_inter_of_nonadj_configSpace`: any two distinct
non-adjacent vertices in `configSpace d` have exactly `4` common neighbors. -/
theorem ncard_neighborSet_inter_of_nonadj_configSpace [Finite V] (d : V → ℕ)
    {v w : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hne : v ≠ w) (hnadj : ¬ (configSpace d).Adj v w) :
    ((configSpace d).neighborSet v ∩ (configSpace d).neighborSet w).ncard = 4 := by
  classical
  have := Fintype.ofFinite V
  simp_rw [← coe_neighborFinset]
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  exact card_neighborFinset_inter_of_nonadj_configSpace d hne hnadj

/-- Forbidden vertex set `F_d` of stub pairs on the same base vertex (self-loops). -/
def configSpaceForbidden (d : V → ℕ) : Set ↥((⊤ : SimpleGraph (Stub d)).edgeSet) :=
  {u | (u.1.map Sigma.fst).IsDiag}

/-- Membership characterization for `configSpaceForbidden d`. -/
@[simp, grind =]
theorem mem_configSpaceForbidden_iff (d : V → ℕ) (u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    u ∈ configSpaceForbidden d ↔ (u.1.map Sigma.fst).IsDiag :=
  Iff.rfl

/-- Explicit stub-pair characterization of membership in `configSpaceForbidden d`. -/
theorem mem_configSpaceForbidden_iff_exists (d : V → ℕ)
    (u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    u ∈ configSpaceForbidden d ↔ ∃ x y : Stub d, u.1 = s(x, y) ∧ x.1 = y.1 := by
  rcases u with ⟨e, he⟩
  induction e using Sym2.ind with | _ x y =>
  simp only [mem_configSpaceForbidden_iff, Sym2.map_mk, Sym2.mk_isDiag_iff]
  refine ⟨fun h ↦ ⟨x, y, rfl, h⟩, fun ⟨a, b, hab, h1⟩ ↦ ?_⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h1]

/-- Equivalence relation `R_d` on `configSpace d` identifying stub pairs on the same `Sym2 V`. -/
def configSpaceEquivRel (d : V → ℕ) (u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) : Prop :=
  u.1.map Sigma.fst = v.1.map Sigma.fst

/-- Characterization of the multi-edge equivalence relation `configSpaceEquivRel d`. -/
@[simp, grind =]
theorem configSpaceEquivRel_iff (d : V → ℕ) (u v : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    configSpaceEquivRel d u v ↔ u.1.map Sigma.fst = v.1.map Sigma.fst :=
  Iff.rfl

/-- `configSpaceEquivRel d` is an equivalence relation. -/
theorem equivalence_configSpaceEquivRel (d : V → ℕ) : Equivalence (configSpaceEquivRel d) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Simple graph on `V` induced by a subset `S` of vertices of `configSpace d`. -/
def configSpaceInducedGraph (d : V → ℕ)
    (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ u ∈ S, u.1.map Sigma.fst = s(a, b)
  symm := ⟨fun _ _ ⟨hab, u, hu, h⟩ ↦ ⟨hab.symm, u, hu, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization of `configSpaceInducedGraph d S`. -/
theorem configSpaceInducedGraph_adj_iff (d : V → ℕ)
    (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) (a b : V) :
    (configSpaceInducedGraph d S).Adj a b ↔ a ≠ b ∧ ∃ u ∈ S, u.1.map Sigma.fst = s(a, b) :=
  Iff.rfl

/-- Introduction lemma for adjacency in `configSpaceInducedGraph d S`. -/
theorem configSpaceInducedGraph_adj_of_mem {d : V → ℕ}
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} {a b : V} (hab : a ≠ b)
    {u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hu : u ∈ S) (hmap : u.1.map Sigma.fst = s(a, b)) :
    (configSpaceInducedGraph d S).Adj a b :=
  ⟨hab, u, hu, hmap⟩

/-- The empty finset induces the edgeless graph `⊥`. -/
@[simp]
theorem configSpaceInducedGraph_empty (d : V → ℕ) :
    configSpaceInducedGraph d ∅ = ⊥ := by
  ext a b
  simp [configSpaceInducedGraph_adj_iff]

/-- `configSpaceInducedGraph d` is monotone in the finset of stub pairs. -/
@[gcongr]
theorem configSpaceInducedGraph_mono (d : V → ℕ)
    {S T : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)} (hST : S ⊆ T) :
    configSpaceInducedGraph d S ≤ configSpaceInducedGraph d T := by
  intro a b h
  rw [configSpaceInducedGraph_adj_iff] at h ⊢
  rcases h with ⟨hab, u, hu, hmap⟩
  exact ⟨hab, u, hST hu, hmap⟩

/-- Feasible maximum independent sets of `(configSpace d, F_d, R_d)` inducing `G`. -/
noncomputable def configSpaceRealizationFiber [Fintype V] [DecidableEq V] (d : V → ℕ)
    (G : SimpleGraph V) : Finset (Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) := by
  classical
  exact Finset.univ.filter fun S ↦
    (configSpace d).IsMaximumIndepSet S ∧ (∀ u ∈ S, u ∉ configSpaceForbidden d) ∧
    ((S : Set _).Pairwise fun u v ↦ ¬ configSpaceEquivRel d u v) ∧
    configSpaceInducedGraph d S = G

/-- Membership characterization for `configSpaceRealizationFiber d G`. -/
theorem mem_configSpaceRealizationFiber_iff [Fintype V] [DecidableEq V] (d : V → ℕ)
    (G : SimpleGraph V) (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    S ∈ configSpaceRealizationFiber d G ↔
      (configSpace d).IsMaximumIndepSet S ∧ (∀ u ∈ S, u ∉ configSpaceForbidden d) ∧
      ((S : Set _).Pairwise fun u v ↦ ¬ configSpaceEquivRel d u v) ∧
      configSpaceInducedGraph d S = G := by
  classical
  simp [configSpaceRealizationFiber]

/-- Membership in `configSpaceRealizationFiber d G` expressed via
`SimpleGraph.IsFeasibleMaxIndepSet`. -/
theorem mem_configSpaceRealizationFiber_iff_feasible [Fintype V] [DecidableEq V] (d : V → ℕ)
    (G : SimpleGraph V) (S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) :
    S ∈ configSpaceRealizationFiber d G ↔
      (configSpace d).IsFeasibleMaxIndepSet (configSpaceForbidden d)
          (configSpaceEquivRel d) S ∧
        configSpaceInducedGraph d S = G := by
  rw [mem_configSpaceRealizationFiber_iff, isFeasibleMaxIndepSet_iff, isFeasibleIndepSet_iff,
    Set.disjoint_left]
  constructor
  · rintro ⟨hmax, hF, hR, hG⟩
    exact ⟨⟨hmax, hmax.isIndepSet, fun _ hu ↦ hF _ hu, fun u hu v hv hne ↦ hR hu hv hne⟩, hG⟩
  · rintro ⟨⟨hmax, _, hF, hR⟩, hG⟩
    exact ⟨hmax, fun _ hu ↦ hF hu, fun u hu v hv hne ↦ hR u hu v hv hne, hG⟩

/-- Every finset in `configSpaceRealizationFiber d G` is a maximum independent set of
`configSpace d`. -/
theorem isMaximumIndepSet_of_mem_configSpaceRealizationFiber [Fintype V] [DecidableEq V]
    {d : V → ℕ} {G : SimpleGraph V} {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : S ∈ configSpaceRealizationFiber d G) : (configSpace d).IsMaximumIndepSet S :=
  ((mem_configSpaceRealizationFiber_iff d G S).mp hS).1

/-- Every finset in `configSpaceRealizationFiber d G` is a feasible maximum independent set of
`(configSpace d, configSpaceForbidden d, configSpaceEquivRel d)`. -/
theorem isFeasibleMaxIndepSet_of_mem_configSpaceRealizationFiber [Fintype V] [DecidableEq V]
    {d : V → ℕ} {G : SimpleGraph V} {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : S ∈ configSpaceRealizationFiber d G) :
    (configSpace d).IsFeasibleMaxIndepSet (configSpaceForbidden d) (configSpaceEquivRel d) S :=
  ((mem_configSpaceRealizationFiber_iff_feasible d G S).mp hS).1

/-- Every finset in `configSpaceRealizationFiber d G` induces `G`. -/
theorem configSpaceInducedGraph_eq_of_mem_configSpaceRealizationFiber [Fintype V] [DecidableEq V]
    {d : V → ℕ} {G : SimpleGraph V} {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : S ∈ configSpaceRealizationFiber d G) : configSpaceInducedGraph d S = G :=
  ((mem_configSpaceRealizationFiber_iff_feasible d G S).mp hS).2

private lemma other_stub_of_mem_edgeSet {d : V → ℕ} {u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    {x : Stub d} (hx : x ∈ (u : Sym2 (Stub d))) : ∃ y : Stub d, y ≠ x ∧ u.1 = s(x, y) := by
  rcases u with ⟨e, he⟩
  induction e using Sym2.ind with | _ a b =>
  have hab := ne_of_mem_top_stub_edgeSet he
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
    [exact ⟨b, hab.symm, rfl⟩; exact ⟨a, hab, Sym2.eq_swap⟩]

private noncomputable def misPartner [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (x : Stub d) : Stub d :=
  (other_stub_of_mem_edgeSet
    (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose_spec.1.2).choose

private lemma misPartner_ne [Fintype V] {d : V → ℕ} (hd : Even (degreeSequenceSum d))
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (x : Stub d) : misPartner hd hS x ≠ x :=
  (other_stub_of_mem_edgeSet
    (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose_spec.1.2).choose_spec.1

private lemma misPartner_edge [Fintype V] {d : V → ℕ} (hd : Even (degreeSequenceSum d))
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (x : Stub d) :
    ⟨s(x, misPartner hd hS x), mk_top_stub_edgeSet (misPartner_ne hd hS x).symm⟩ ∈ S := by
  have hu := (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose_spec.1
  exact (Subtype.ext (other_stub_of_mem_edgeSet hu.2).choose_spec.2.symm :
    (⟨s(x, misPartner hd hS x), _⟩ : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) =
      (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose) ▸ hu.1

private lemma misPartner_eq_of_mem [Fintype V] {d : V → ℕ} (hd : Even (degreeSequenceSum d))
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) {u : ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (huS : u ∈ S) {x y : Stub d} (hu : u.1 = s(x, y)) : misPartner hd hS x = y := by
  have huniq := (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose_spec.2 u
    ⟨huS, hu ▸ Sym2.mem_mk_left x y⟩
  have hy := (other_stub_of_mem_edgeSet
    (exists_unique_cover_of_isMaximumIndepSet hd hS x).choose_spec.1.2).choose_spec
  have hpair : s(x, misPartner hd hS x) = s(x, y) := by
    dsimp [misPartner]
    rw [← hy.2, ← huniq, hu]
  rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2
  · exact absurd h2 (misPartner_ne hd hS x)

private lemma misPartner_invol [Fintype V] {d : V → ℕ} (hd : Even (degreeSequenceSum d))
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (x : Stub d) :
    misPartner hd hS (misPartner hd hS x) = x :=
  misPartner_eq_of_mem hd hS (misPartner_edge hd hS x) Sym2.eq_swap

private noncomputable def misInducedEquiv [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (hF : ∀ u ∈ S, u ∉ configSpaceForbidden d)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ configSpaceEquivRel d u v)
    [(configSpaceInducedGraph d S).LocallyFinite] (v : V) :
    Fin (d v) ≃ (configSpaceInducedGraph d S).neighborFinset v :=
  have hne_v : ∀ i : Fin (d v), v ≠ (misPartner hd hS ⟨v, i⟩).1 := fun i heq ↦
    hF _ (misPartner_edge hd hS ⟨v, i⟩)
      (by rw [mem_configSpaceForbidden_iff, Sym2.map_mk, Sym2.mk_isDiag_iff]; exact heq)
  let ψ : Fin (d v) → (configSpaceInducedGraph d S).neighborFinset v := fun i ↦
    ⟨(misPartner hd hS ⟨v, i⟩).1, (mem_neighborFinset _ _ _).mpr
      ⟨hne_v i, _, misPartner_edge hd hS ⟨v, i⟩, by simp⟩⟩
  Equiv.ofBijective ψ ⟨fun i₁ i₂ heq ↦ by
    -- Step 1: Injectivity from absence of `R_d`-related pairs in `S`.
    have hval : (misPartner hd hS ⟨v, i₁⟩).1 = (misPartner hd hS ⟨v, i₂⟩).1 :=
      congrArg Subtype.val heq
    have hueq : (⟨s(⟨v, i₁⟩, misPartner hd hS ⟨v, i₁⟩),
        mk_top_stub_edgeSet (misPartner_ne hd hS ⟨v, i₁⟩).symm⟩ :
          ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) =
        ⟨s(⟨v, i₂⟩, misPartner hd hS ⟨v, i₂⟩),
          mk_top_stub_edgeSet (misPartner_ne hd hS ⟨v, i₂⟩).symm⟩ := by_contra fun hne ↦
      hR (misPartner_edge hd hS ⟨v, i₁⟩) (misPartner_edge hd hS ⟨v, i₂⟩) hne
        (by rw [configSpaceEquivRel_iff, Sym2.map_mk, Sym2.map_mk, hval])
    rcases Sym2.eq_iff.mp (Subtype.mk.inj hueq) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact eq_of_heq (Sigma.mk.inj h1).2
    · exact absurd ((congrArg Sigma.fst h1).trans hval.symm) (hne_v i₁),
  fun ⟨w, hw⟩ ↦ by
    -- Step 2: Surjectivity by lifting an induced edge `{v, w}` back to its stub at `v`.
    obtain ⟨hvw, u, huS, huw⟩ := (mem_neighborFinset _ _ _).mp hw
    obtain ⟨x, hxu, hxv⟩ := Sym2.mem_map.mp (huw ▸ Sym2.mem_mk_left v w)
    obtain ⟨y, _, huy⟩ := other_stub_of_mem_edgeSet hxu
    let i : Fin (d v) := cast (by rw [hxv]) x.2
    have hy_eq : misPartner hd hS ⟨v, i⟩ = y :=
      misPartner_eq_of_mem hd hS huS ((Sigma.ext hxv (by simp [i]) : x = ⟨v, i⟩) ▸ huy)
    have hmap : s(x.1, y.1) = s(v, w) := by rw [← Sym2.map_mk Sigma.fst x y, ← huy, huw]
    rw [hxv] at hmap
    refine ⟨i, Subtype.ext ?_⟩
    dsimp only [ψ]
    rw [hy_eq]
    rcases Sym2.eq_iff.mp hmap with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact h2; exact absurd h1 hvw]⟩

/-- Every feasible maximum independent set of `configSpace d` induces a graph of degree `d`. -/
theorem degree_configSpaceInducedGraph_eq_of_feasible [Fintype V] {d : V → ℕ}
    (hd : Even (degreeSequenceSum d)) {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : (configSpace d).IsMaximumIndepSet S) (hF : ∀ u ∈ S, u ∉ configSpaceForbidden d)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ configSpaceEquivRel d u v)
    [(configSpaceInducedGraph d S).LocallyFinite] (v : V) :
    (configSpaceInducedGraph d S).degree v = d v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
  convert (Fintype.card_congr (misInducedEquiv hd hS hF hR v)).symm.trans (Fintype.card_fin (d v))

private lemma sum_eq_twice_edges [Fintype V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = d v) :
    degreeSequenceSum d = 2 * G.edgeFinset.card := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges, degreeSequenceSum_def]
  exact Finset.sum_congr rfl fun v _ ↦ (hdeg v).symm

private noncomputable def configOfLabelings [Fintype V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : ∀ v : V, G.neighborFinset v ≃ Fin (d v)) : Configuration d :=
  FixedPointFreeInvolution.ofFun
    (fun ⟨v, i⟩ ↦ let w := (φ v).symm i
      ⟨w.1, φ w.1 ⟨v, (G.mem_neighborFinset w.1 v).mpr
        ((G.mem_neighborFinset v w.1).mp w.2).symm⟩⟩)
    (fun ⟨v, i⟩ ↦ by
      dsimp only
      let w := (φ v).symm i
      have hvw : G.Adj w.1 v := ((G.mem_neighborFinset v w.1).mp w.2).symm
      have hsymm := (φ w.1).symm_apply_apply ⟨v, (G.mem_neighborFinset w.1 v).mpr hvw⟩
      refine Sigma.ext (congrArg Subtype.val hsymm) ?_
      rw [hsymm]
      exact heq_of_eq ((φ v).apply_symm_apply i))
    (fun ⟨v, i⟩ h ↦
      ((G.mem_neighborFinset v ((φ v).symm i).1).mp ((φ v).symm i).2).ne
        (congrArg Sigma.fst h).symm)

private noncomputable def misOfLabelings [Fintype V] [DecidableEq V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (φ : ∀ v : V, G.neighborFinset v ≃ Fin (d v)) :
    Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet) :=
  Finset.univ.image fun x : Stub d ↦
    ⟨s(x, configOfLabelings φ x), mk_top_stub_edgeSet ((configOfLabelings φ).apply_ne_self x).symm⟩

private lemma misOfLabelings_mem_fiber [Fintype V] [DecidableEq V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = d v)
    (φ : ∀ v : V, G.neighborFinset v ≃ Fin (d v)) :
    misOfLabelings φ ∈ configSpaceRealizationFiber d G := by
  let C := configOfLabelings φ
  let S := misOfLabelings φ
  have hsum := sum_eq_twice_edges hdeg
  -- Step 1: Independence and maximum cardinality of `S`.
  have hSind : (configSpace d).IsIndepSet (S : Set _) := fun u hu v hv hne hadj ↦ by
    obtain ⟨_, z, hzu, hzv⟩ := (configSpace_adj_iff d u v).mp hadj
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hzx : ∀ a, z ∈ s(a, C a) → s(a, C a) = s(z, C z) := fun a hza ↦ by
      rcases Sym2.mem_iff.mp hza with rfl | rfl <;> [rfl; rw [C.apply_apply, Sym2.eq_swap]]
    exact hne (Subtype.ext ((hzx x₁ hzu).trans (hzx x₂ hzv).symm))
  have hcov : coveredStubs S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦
    mem_coveredStubs_iff.mpr ⟨⟨s(x, C x), mk_top_stub_edgeSet (C.apply_ne_self x).symm⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ x), Sym2.mem_mk_left x (C x)⟩
  have hScard : S.card = G.edgeFinset.card := by
    have h2 : 2 * S.card = 2 * G.edgeFinset.card := by
      rw [← card_coveredStubs_of_isIndepSet hSind, hcov, Finset.card_univ, card_stub, hsum]
    omega
  rw [mem_configSpaceRealizationFiber_iff]
  refine ⟨(configSpace_isMaximumIndepSet_iff_card hsum S).mpr ⟨hSind, hScard⟩, ?_, ?_, ?_⟩
  · -- Step 2: Avoidance of self-loops (`configSpaceForbidden d`).
    intro u hu
    obtain ⟨⟨v, i⟩, -, rfl⟩ := Finset.mem_image.mp hu
    rw [mem_configSpaceForbidden_iff, Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact ((G.mem_neighborFinset v ((φ v).symm i).1).mp ((φ v).symm i).2).ne
  · -- Step 3: Avoidance of multi-edges (`configSpaceEquivRel d`).
    intro u hu v hv hne hrel
    obtain ⟨⟨a, ia⟩, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨⟨b, ib⟩, -, rfl⟩ := Finset.mem_image.mp hv
    rw [configSpaceEquivRel_iff, Sym2.map_mk, Sym2.map_mk] at hrel
    rcases Sym2.eq_iff.mp hrel with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact hne ((φ a).symm.injective (Subtype.ext h2) ▸ rfl)
    · have hCa : C ⟨a, ia⟩ = ⟨b, ib⟩ := by
        dsimp [C, configOfLabelings]
        let w := (φ a).symm ia
        have hwb : w.1 = b := h2
        refine Sigma.ext hwb ?_
        rcases hwb with rfl
        exact heq_of_eq ((congrArg (φ w.1) (Subtype.ext h1)).trans ((φ w.1).apply_symm_apply ib))
      have hCb : C ⟨b, ib⟩ = ⟨a, ia⟩ := by rw [← hCa, C.apply_apply]
      exact hne (Subtype.ext (by dsimp only; rw [hCa, hCb, Sym2.eq_swap]))
  · -- Step 4: The induced simple graph recovers `G`.
    ext a b
    rw [configSpaceInducedGraph_adj_iff]
    refine ⟨?_, fun hab ↦ ?_⟩
    · rintro ⟨_, u, hu, hmap⟩
      obtain ⟨⟨v, i⟩, -, rfl⟩ := Finset.mem_image.mp hu
      rw [Sym2.map_mk] at hmap
      exact (G.adj_congr_of_sym2 hmap).mp ((G.mem_neighborFinset v _).mp ((φ v).symm i).2)
    · refine ⟨hab.ne, ⟨s(⟨a, φ a ⟨b, (G.mem_neighborFinset a b).mpr hab⟩⟩,
        C ⟨a, φ a ⟨b, (G.mem_neighborFinset a b).mpr hab⟩⟩),
        mk_top_stub_edgeSet (C.apply_ne_self _).symm⟩,
        Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      rw [Sym2.map_mk]
      simp [C, configOfLabelings]

private lemma misOfLabelings_injective [Fintype V] [DecidableEq V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {φ₁ φ₂ : ∀ v : V, G.neighborFinset v ≃ Fin (d v)}
    (heq : misOfLabelings φ₁ = misOfLabelings φ₂) : φ₁ = φ₂ := by
  funext v
  apply Equiv.ext
  intro w
  have hmem₁ : ⟨s(⟨v, φ₁ v w⟩, configOfLabelings φ₁ ⟨v, φ₁ v w⟩),
      mk_top_stub_edgeSet ((configOfLabelings φ₁).apply_ne_self _).symm⟩ ∈
      misOfLabelings φ₁ := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [heq] at hmem₁
  obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hmem₁
  have hmap : s(v, w.1) = s(y.1, (configOfLabelings φ₂ y).1) := by
    have hy' := congrArg (Sym2.map Sigma.fst) (Subtype.mk.inj hy)
    simp only [Sym2.map_mk, configOfLabelings, FixedPointFreeInvolution.ofFun_apply,
      Equiv.symm_apply_apply] at hy'
    exact hy'.symm
  have hvw : v ≠ w.1 := ((G.mem_neighborFinset v w.1).mp w.2).ne
  have hy_eq : y = ⟨v, φ₁ v w⟩ ∨ configOfLabelings φ₂ y = ⟨v, φ₁ v w⟩ := by
    rcases Sym2.eq_iff.mp (Subtype.mk.inj hy) with ⟨h1, _⟩ | ⟨_, h2⟩ <;>
      [exact Or.inl h1; exact Or.inr h2]
  rcases Sym2.eq_iff.mp hmap with ⟨_, hw1⟩ | ⟨_, hw1⟩
  · have hy_val : y = ⟨v, φ₁ v w⟩ := hy_eq.elim id fun h ↦
      absurd (hw1.trans (congrArg Sigma.fst h)) hvw.symm
    rw [hy_val] at hw1
    exact ((φ₂ v).symm_apply_eq).mp (Subtype.ext hw1.symm)
  · have hC_val : configOfLabelings φ₂ y = ⟨v, φ₁ v w⟩ :=
      hy_eq.elim (fun h ↦ absurd (hw1.trans (congrArg Sigma.fst h)) hvw.symm) id
    have hCy := congrArg (configOfLabelings φ₂) hC_val
    rw [(configOfLabelings φ₂).apply_apply] at hCy
    exact ((φ₂ v).symm_apply_eq).mp (Subtype.ext ((congrArg Sigma.fst hCy).symm.trans hw1.symm))

private lemma misOfLabelings_surjective [Fintype V] [DecidableEq V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = d v)
    {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet)}
    (hS : S ∈ configSpaceRealizationFiber d G) :
    ∃ φ : ∀ v : V, G.neighborFinset v ≃ Fin (d v), misOfLabelings φ = S := by
  classical
  obtain ⟨hSmis, hSF, hSR, hSG⟩ := (mem_configSpaceRealizationFiber_iff d G S).mp hS
  have hd_even : Even (degreeSequenceSum d) := ⟨G.edgeFinset.card, by
    rw [sum_eq_twice_edges hdeg, two_mul]⟩
  let ψ : ∀ v : V, Fin (d v) ≃ G.neighborFinset v := fun v ↦
    (misInducedEquiv hd_even hSmis hSF hSR v).trans (neighborFinsetEquivOfEq hSG v)
  let φ : ∀ v : V, G.neighborFinset v ≃ Fin (d v) := fun v ↦ (ψ v).symm
  refine ⟨φ, ?_⟩
  have hC_eq : ∀ x : Stub d, configOfLabelings φ x = misPartner hd_even hSmis x := by
    rintro ⟨v, i⟩
    let y := misPartner hd_even hSmis ⟨v, i⟩
    have hψ_vi : (ψ v i).1 = y.1 := by
      dsimp only [ψ]
      rw [Equiv.trans_apply, neighborFinsetEquivOfEq_apply_coe]
      rfl
    have hψ_y : (ψ y.1 y.2).1 = v := by
      dsimp only [ψ]
      rw [Equiv.trans_apply, neighborFinsetEquivOfEq_apply_coe]
      exact congrArg Sigma.fst (misPartner_invol hd_even hSmis ⟨v, i⟩)
    have hphi_y : φ y.1 ⟨v, (G.mem_neighborFinset y.1 v).mpr
        ((G.mem_neighborFinset v y.1).mp (hψ_vi ▸ (ψ v i).2)).symm⟩ = y.2 :=
      ((ψ y.1).symm_apply_eq).mpr (Subtype.ext hψ_y.symm)
    have hmk : ∀ z : V, z = y.1 → ∀ hm : v ∈ G.neighborFinset z,
        (⟨z, φ z ⟨v, hm⟩⟩ : Stub d) = y := by
      rintro _ rfl _
      exact Sigma.ext rfl (heq_of_eq hphi_y)
    dsimp only [configOfLabelings, FixedPointFreeInvolution.ofFun_apply]
    exact hmk _ hψ_vi _
  ext u
  simp only [misOfLabelings, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun huS ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    have he : (⟨s(x, configOfLabelings φ x),
        mk_top_stub_edgeSet ((configOfLabelings φ).apply_ne_self x).symm⟩ :
          ↥((⊤ : SimpleGraph (Stub d)).edgeSet)) =
        ⟨s(x, misPartner hd_even hSmis x),
          mk_top_stub_edgeSet (misPartner_ne hd_even hSmis x).symm⟩ :=
      Subtype.ext (by dsimp only; rw [hC_eq x])
    exact he ▸ misPartner_edge hd_even hSmis x
  · rcases u with ⟨e, he⟩
    induction e using Sym2.ind with | _ x y =>
    refine ⟨x, Subtype.ext ?_⟩
    dsimp only
    rw [hC_eq x, misPartner_eq_of_mem hd_even hSmis huS rfl]

/-- Exact undirected simple graph realization fiber count: `∏ v : V, (d v)!`. -/
theorem card_configSpaceRealizationFiber [Fintype V] [DecidableEq V] {d : V → ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v = d v) :
    (configSpaceRealizationFiber d G).card = ∏ v : V, (d v).factorial := by
  have hprod := card_pi_equiv_fin (fun v : V ↦ by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdeg v])
  rw [← hprod, ← Fintype.card_coe (configSpaceRealizationFiber d G)]
  refine (Fintype.card_of_bijective (f := fun φ ↦
    ⟨misOfLabelings φ, misOfLabelings_mem_fiber hdeg φ⟩)
    ⟨fun _ _ heq ↦ misOfLabelings_injective (Subtype.mk.inj heq), fun ⟨S, hS⟩ ↦ by
      obtain ⟨φ, hφ⟩ := misOfLabelings_surjective hdeg hS
      exact ⟨φ, Subtype.ext hφ⟩⟩).symm

/-- `Nat.card` form of `card_configSpaceRealizationFiber`, avoiding `[DecidableEq V]` and
`[DecidableRel G.Adj]` binders. -/
theorem natCard_configSpaceRealizationFiber [Fintype V] {d : V → ℕ} {G : SimpleGraph V}
    [G.LocallyFinite] (hdeg : ∀ v : V, G.degree v = d v) :
    Nat.card {S : Finset ↥((⊤ : SimpleGraph (Stub d)).edgeSet) //
      (configSpace d).IsMaximumIndepSet S ∧ (∀ u ∈ S, u ∉ configSpaceForbidden d) ∧
      ((S : Set _).Pairwise fun u v ↦ ¬ configSpaceEquivRel d u v) ∧
      configSpaceInducedGraph d S = G} = ∏ v : V, (d v).factorial := by
  classical
  rw [natCard_filter_eq_card (mem_configSpaceRealizationFiber_iff d G)]
  convert @card_configSpaceRealizationFiber V _ (Classical.decEq V) d G (Classical.decRel G.Adj)
    (fun v ↦ by convert hdeg v)

end UndirectedConfigSpace

section UndirectedExamples

/-- The undirected configuration space for the constant degree sequence `1` on `Fin 4` is
two-uniform. -/
theorem configSpace_fin_four_one_isTwoUniform :
    (configSpace (fun _ : Fin 4 ↦ (1 : ℕ))).IsTwoUniform :=
  (configSpace_isTwoUniform_iff (by decide)).mpr (by decide)

/-- The undirected configuration space for the constant degree sequence `2` on `Fin 3` is
two-uniform. -/
theorem configSpace_fin_three_two_isTwoUniform :
    (configSpace (fun _ : Fin 3 ↦ (2 : ℕ))).IsTwoUniform :=
  (configSpace_isTwoUniform_iff (by decide)).mpr (by decide)

-- Sanity check on `Fin 4 → 1` over the perfect matching `0 ~ 1, 2 ~ 3`:
-- vertex count `6`, independence number `2`, and realization fiber cardinality `1`.
example :
    let d : Fin 4 → ℕ := fun _ ↦ 1
    let G : SimpleGraph (Fin 4) := SimpleGraph.mk
      (fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
      ⟨by intro a b h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      ⟨by intro a h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩
    Fintype.card ↥((⊤ : SimpleGraph (Stub d)).edgeSet) = 6 ∧
      (configSpace d).indepNum = 2 ∧ (configSpaceRealizationFiber d G).card = 1 := by
  intro d G
  let _ : DecidableRel G.Adj := fun a b ↦ inferInstanceAs (Decidable
    ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))
  have hdeg : ∀ v : Fin 4, G.degree v = d v := by intro v; fin_cases v <;> decide
  refine ⟨by rw [card_configSpace_vertex d]; decide,
    by rw [configSpace_indepNum_eq d]; decide,
    by rw [card_configSpaceRealizationFiber hdeg]; decide⟩

-- Sanity check on `Fin 3 → 2` over `⊤ : SimpleGraph (Fin 3)`:
-- vertex count `15`, independence number `3`, and realization fiber cardinality `8`.
example :
    let d : Fin 3 → ℕ := fun _ ↦ 2
    Fintype.card ↥((⊤ : SimpleGraph (Stub d)).edgeSet) = 15 ∧
      (configSpace d).indepNum = 3 ∧
      (configSpaceRealizationFiber d (⊤ : SimpleGraph (Fin 3))).card = 8 := by
  intro d
  have hdeg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = d v := by
    intro v; fin_cases v <;> decide
  refine ⟨by rw [card_configSpace_vertex d]; decide,
    by rw [configSpace_indepNum_eq d]; decide,
    by rw [card_configSpaceRealizationFiber hdeg]; decide⟩

end UndirectedExamples

end PaperLib.SimpleGraph

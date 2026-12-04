module

public import PaperLib.InformationTheory.Coding.BinaryHamming
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Bipartite Simple-Graph Embedding, Progressive Edge-Growth, and Hamming Witnesses

This module develops the bipartite `SimpleGraph` embedding of Tanner graphs, cycle-girth
optimality of Progressive Edge-Growth (PEG) candidate selection, cycle-hitting sets through
candidate edges, and concrete `[8, 4, 4]` extended binary Hamming witnesses:

1. **Bipartite simple-graph embedding (`CodingTheory.TannerGraph.toSimpleGraph`)**:
   symmetric bipartite simple graph on `V ⊕ C`, bipartiteness witness
   `toSimpleGraph_isBipartiteWith`, even/odd walk-length parity laws, and minimum cycle length
   `four_le_length_of_isCycle`.
2. **PEG candidate selection and cycle-girth optimality (`pegCandidates`)**:
   unreachable check nodes `unreachedChecks`, minimum check-degree selection
   `minCheckDegreeSubset`, stage-1 pool `pegCandidatePool`, `pegCandidates`, bridge placement
   `pegCandidates_top_no_cycle`, and exact shortest-cycle and girth optimality
   `pegCandidates_coe_cycle_and_min_girth`.
3. **Cycles through an edge (`cyclesThroughEdge`)**:
   variable-node supports of `g`-cycles containing `(v, c)` and greedy hitting-set coverage
   avoiding `v` (`isHittingSet_greedyHittingSet_cyclesThroughEdge`).
4. **Extended `[8, 4, 4]` binary Hamming witnesses (`extendedHammingTannerGraph`)**:
   permutation equivalence to `extendedBinaryHammingCode 3`, stopping set `{0, 1, 2}` (`emd = 0`),
   non-stopping singleton `{0}` (`emd = 3`), exact minimum stopping set size `3` (`< 4`),
   successful peeling of `{0, 4}`, and stalled peeling on `{2, 3, 6, 7}`.

## Main declarations

* `CodingTheory.TannerGraph.toSimpleGraph`,
  `CodingTheory.TannerGraph.toSimpleGraph_isBipartiteWith`,
  `CodingTheory.TannerGraph.even_length_of_walk_inl_inl`,
  `CodingTheory.TannerGraph.even_length_of_walk_inr_inr`,
  `CodingTheory.TannerGraph.odd_length_of_walk_inl_inr`,
  `CodingTheory.TannerGraph.four_le_length_of_isCycle`.
* `CodingTheory.TannerGraph.unreachedChecks`,
  `CodingTheory.TannerGraph.minCheckDegreeSubset`,
  `CodingTheory.TannerGraph.pegCandidatePool`, `CodingTheory.TannerGraph.pegCandidates`,
  `CodingTheory.TannerGraph.pegCandidates_nonempty`,
  `CodingTheory.TannerGraph.pegCandidates_not_adj`,
  `CodingTheory.TannerGraph.pegCandidates_min_checkDegree`,
  `CodingTheory.TannerGraph.pegCandidates_top_no_cycle`,
  `CodingTheory.TannerGraph.pegCandidates_coe_cycle_and_min_girth`.
* `CodingTheory.TannerGraph.cyclesThroughEdge`,
  `CodingTheory.TannerGraph.mem_cyclesThroughEdge_of_walk`,
  `CodingTheory.TannerGraph.mem_self_of_mem_cyclesThroughEdge`,
  `CodingTheory.TannerGraph.two_le_card_of_mem_cyclesThroughEdge`,
  `CodingTheory.TannerGraph.isHittingSet_greedyHittingSet_cyclesThroughEdge`.
* `CodingTheory.extendedHammingParityCheckMatrix`,
  `CodingTheory.extendedHammingTannerGraph`,
  `CodingTheory.minStoppingSetSize_extendedHamming`, `CodingTheory.peel_extendedHamming_04`,
  `CodingTheory.peel_extendedHamming_2367`,
  `CodingTheory.isPermutationEquivalent_checkedBy_extendedHamming`,
  `CodingTheory.hammingMinDist_checkedBy_extendedHamming`.
-/

@[expose] public section

open Finset Function Matrix

namespace CodingTheory


/-! ### 5. Bipartite SimpleGraph Embedding, Cycles, Girth, and PEG Candidate Selection -/

namespace TannerGraph

section SimpleGraphAndPEG

variable {V C : Type*} [Fintype V] [Fintype C]

/-- The symmetric bipartite simple graph on `V ⊕ C` associated to a Tanner graph `G`. -/
def toSimpleGraph (G : TannerGraph V C) : SimpleGraph (V ⊕ C) where
  Adj
    | Sum.inl v, Sum.inr c => G.adj v c
    | Sum.inr c, Sum.inl v => G.adj v c
    | Sum.inl _v₁, Sum.inl _v₂ => False
    | Sum.inr _c₁, Sum.inr _c₂ => False
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp_all⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp_all⟩

/-- Decidability of adjacency in `G.toSimpleGraph`. -/
instance instDecidableRelToSimpleGraphAdj (G : TannerGraph V C) :
    DecidableRel G.toSimpleGraph.Adj := fun x y ↦
  match x, y with
  | Sum.inl v, Sum.inr c => inferInstanceAs (Decidable (G.adj v c))
  | Sum.inr c, Sum.inl v => inferInstanceAs (Decidable (G.adj v c))
  | Sum.inl _v₁, Sum.inl _v₂ => inferInstanceAs (Decidable False)
  | Sum.inr _c₁, Sum.inr _c₂ => inferInstanceAs (Decidable False)

/-- Adjacency in `G.toSimpleGraph` between `Sum.inl v` and `Sum.inr c` is `G.adj v c`. -/
@[simp, grind =]
theorem toSimpleGraph_adj_inl_inr (G : TannerGraph V C) (v : V) (c : C) :
    G.toSimpleGraph.Adj (Sum.inl v) (Sum.inr c) ↔ G.adj v c := Iff.rfl

/-- Adjacency in `G.toSimpleGraph` between `Sum.inr c` and `Sum.inl v` is `G.adj v c`. -/
@[simp, grind =]
theorem toSimpleGraph_adj_inr_inl (G : TannerGraph V C) (c : C) (v : V) :
    G.toSimpleGraph.Adj (Sum.inr c) (Sum.inl v) ↔ G.adj v c := Iff.rfl

/-- Variable nodes are never adjacent to each other in `G.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_adj_inl_inl (G : TannerGraph V C) (v₁ v₂ : V) :
    G.toSimpleGraph.Adj (Sum.inl v₁) (Sum.inl v₂) ↔ False := Iff.rfl

/-- Check nodes are never adjacent to each other in `G.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_adj_inr_inr (G : TannerGraph V C) (c₁ c₂ : C) :
    G.toSimpleGraph.Adj (Sum.inr c₁) (Sum.inr c₂) ↔ False := Iff.rfl

/-- `G.toSimpleGraph` is bipartite with bipartition `(Set.range Sum.inl, Set.range Sum.inr)`. -/
theorem toSimpleGraph_isBipartiteWith (G : TannerGraph V C) :
    G.toSimpleGraph.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint :=
    Set.disjoint_iff.mpr fun _ ⟨⟨v, hv⟩, ⟨c, hc⟩⟩ ↦ Sum.inl_ne_inr (hv.trans hc.symm)
  mem_of_adj := by
    rintro (v | c) (v' | c') h
    · simp at h
    · exact Or.inl ⟨⟨v, rfl⟩, ⟨c', rfl⟩⟩
    · exact Or.inr ⟨⟨c, rfl⟩, ⟨v', rfl⟩⟩
    · simp at h

private def sumParity : V ⊕ C → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

private lemma walk_parity (G : TannerGraph V C) {x y : V ⊕ C} (p : G.toSimpleGraph.Walk x y) :
    (Even p.length ↔ sumParity x = sumParity y) ∧
      (Odd p.length ↔ sumParity x ≠ sumParity y) := by
  induction p with
  | nil =>
    simp
  | @cons a b d hadj q ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, Nat.odd_add_one, ih.1, ih.2]
    cases a <;> cases b <;> cases d <;> simp_all [sumParity]

/-- Any walk in `G.toSimpleGraph` between two variable nodes has even length. -/
theorem even_length_of_walk_inl_inl (G : TannerGraph V C) {v₁ v₂ : V}
    (p : G.toSimpleGraph.Walk (Sum.inl v₁) (Sum.inl v₂)) : Even p.length :=
  (walk_parity G p).1.mpr rfl

/-- Any walk in `G.toSimpleGraph` between two check nodes has even length. -/
theorem even_length_of_walk_inr_inr (G : TannerGraph V C) {c₁ c₂ : C}
    (p : G.toSimpleGraph.Walk (Sum.inr c₁) (Sum.inr c₂)) : Even p.length :=
  (walk_parity G p).1.mpr rfl

/-- Any walk in `G.toSimpleGraph` between a variable node and a check node has odd length. -/
theorem odd_length_of_walk_inl_inr (G : TannerGraph V C) {v : V} {c : C}
    (p : G.toSimpleGraph.Walk (Sum.inl v) (Sum.inr c)) : Odd p.length :=
  (walk_parity G p).2.mpr (by simp [sumParity])

/-- Every cycle in the bipartite simple graph `G.toSimpleGraph` has even length at least `4`. -/
theorem four_le_length_of_isCycle (G : TannerGraph V C) {x : V ⊕ C}
    {p : G.toSimpleGraph.Walk x x} (hp : p.IsCycle) :
    4 ≤ p.length ∧ Even p.length := by
  have hEven : Even p.length := (walk_parity G p).1.mpr rfl
  have hThree : 3 ≤ p.length := hp.three_le_length
  obtain ⟨k, hk⟩ := hEven
  exact ⟨by omega, ⟨k, hk⟩⟩

private lemma walk_getVert_inl_of_even (G : TannerGraph V C) (v : V) :
    ∀ k : ℕ, ∀ {y : V ⊕ C} (p : G.toSimpleGraph.Walk (Sum.inl v) y),
      k ≤ p.length → Even k → ∃ u : V, p.getVert k = Sum.inl u := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y p hk hEven
    rcases k with _ | _ | r
    · exact ⟨v, by simp⟩
    · simp at hEven
    · have hrEven : Even r := by simpa [Nat.even_add] using hEven
      obtain ⟨u, hu⟩ := ih r (by omega) p (by omega) hrEven
      have hadj1 : G.toSimpleGraph.Adj (p.getVert r) (p.getVert (r + 1)) :=
        p.adj_getVert_succ (by omega)
      have hadj2 : G.toSimpleGraph.Adj (p.getVert (r + 1)) (p.getVert (r + 2)) :=
        p.adj_getVert_succ (by omega)
      cases hmid : p.getVert (r + 1) with
      | inl u' =>
        rw [hu, hmid] at hadj1
        simp at hadj1
      | inr c' =>
        rw [hmid] at hadj2
        cases hend : p.getVert (r + 2) with
        | inl u'' => exact ⟨u'', rfl⟩
        | inr c'' =>
          rw [hend] at hadj2
          simp at hadj2

private lemma deleteEdges_toSimpleGraph_addEdge (G : TannerGraph V C)
    [DecidableEq V] [DecidableEq C] {v : V} {c : C} (hNotAdj : ¬ G.adj v c) :
    (G.addEdge v c).toSimpleGraph.deleteEdges {s(Sum.inl v, Sum.inr c)} = G.toSimpleGraph := by
  ext x y
  rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
  cases x <;> cases y
  · simp
  · rename_i v' c'
    simp only [toSimpleGraph_adj_inl_inr, addEdge_adj, Sym2.eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, and_false, or_false]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    exact hNotAdj h
  · rename_i c' v'
    simp only [toSimpleGraph_adj_inr_inl, addEdge_adj, Sym2.eq_iff, Sum.inr.injEq,
      Sum.inl.injEq, reduceCtorEq, and_false, false_or]
    refine ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (fun ⟨hvc, hcv⟩ ↦ h2 ⟨hcv, hvc⟩),
      fun h ↦ ⟨Or.inl h, ?_⟩⟩
    rintro ⟨rfl, rfl⟩
    exact hNotAdj h
  · simp

/-- The finset of check nodes unreachable from `Sum.inl v` in `G.toSimpleGraph`. -/
noncomputable def unreachedChecks (G : TannerGraph V C) (v : V) : Finset C := by
  classical
  exact Finset.univ.filter fun c ↦ ¬ G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c)

/-- Membership in `G.unreachedChecks v` means `Sum.inr c` is unreachable from `Sum.inl v`. -/
@[simp, grind =]
theorem mem_unreachedChecks (G : TannerGraph V C) (v : V) (c : C) :
    c ∈ G.unreachedChecks v ↔ ¬ G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c) := by
  classical
  simp [unreachedChecks]

/-- Set-level unfolding of `TannerGraph.unreachedChecks`. -/
theorem coe_unreachedChecks (G : TannerGraph V C) (v : V) :
    (G.unreachedChecks v : Set C) =
      {c : C | ¬ G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c)} := by
  ext c
  simp

/-- Subset of `S : Finset C` attaining the minimum check-node degree in `G`
(or `∅` when `S = ∅`). -/
def minCheckDegreeSubset (G : TannerGraph V C) (S : Finset C) : Finset C :=
  if hS : S.Nonempty then
    let minDeg := (S.image G.checkDegree).min' (hS.image G.checkDegree)
    S.filter fun c ↦ G.checkDegree c = minDeg
  else ∅

/-- `G.minCheckDegreeSubset S` is always a subset of `S`. -/
theorem minCheckDegreeSubset_subset (G : TannerGraph V C) (S : Finset C) :
    G.minCheckDegreeSubset S ⊆ S := by
  dsimp only [minCheckDegreeSubset]
  split_ifs with hS
  · exact Finset.filter_subset _ S
  · exact Finset.empty_subset _

/-- When `S` is nonempty, `G.minCheckDegreeSubset S` is nonempty. -/
theorem minCheckDegreeSubset_nonempty (G : TannerGraph V C) {S : Finset C} (hS : S.Nonempty) :
    (G.minCheckDegreeSubset S).Nonempty := by
  dsimp only [minCheckDegreeSubset]
  split_ifs
  have hMinMem := Finset.min'_mem (S.image G.checkDegree) (hS.image G.checkDegree)
  obtain ⟨c, hcS, hDeg⟩ := Finset.mem_image.mp hMinMem
  exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hDeg⟩⟩

/-- Every check node in `G.minCheckDegreeSubset S` has minimum `checkDegree` among all
elements of `S`. -/
theorem minCheckDegreeSubset_le (G : TannerGraph V C) {S : Finset C} {c c' : C}
    (hc : c ∈ G.minCheckDegreeSubset S) (hc' : c' ∈ S) :
    G.checkDegree c ≤ G.checkDegree c' := by
  dsimp only [minCheckDegreeSubset] at hc
  split_ifs at hc with hS
  · rw [Finset.mem_filter] at hc
    rw [hc.2]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem G.checkDegree hc')
  · exact absurd hc (Finset.notMem_empty c)

/-- Stage-1 PEG candidate pool for variable node `v`: unreachable check nodes if any exist,
otherwise non-neighbor check nodes at maximum bipartite distance from `v`. -/
noncomputable def pegCandidatePool (G : TannerGraph V C) (v : V) : Finset C := by
  classical
  exact if (G.unreachedChecks v).Nonempty then G.unreachedChecks v
  else
    let nonNbrs := Finset.univ.filter fun c ↦ ¬ G.adj v c
    if hNonNbrs : nonNbrs.Nonempty then
      let dMax := (nonNbrs.image fun c ↦
        G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c)).max' (hNonNbrs.image _)
      nonNbrs.filter fun c ↦ G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c) = dMax
    else ∅

/-- Progressive Edge-Growth (PEG) candidate selection at variable node `v`: returns `(cands, len)`
where `cands` is the set of optimal check nodes (unreachable checks of minimum degree if any
exist, else non-neighbor checks at maximum distance `dMax` of minimum degree) and `len` is `⊤`
when no cycle is created or `↑(dMax + 1)` giving the shortest newly created cycle length. -/
noncomputable def pegCandidates (G : TannerGraph V C) (v : V) :
    Finset C × WithTop ℕ := by
  classical
  exact if (G.unreachedChecks v).Nonempty then
    (G.minCheckDegreeSubset (G.unreachedChecks v), ⊤)
  else
    let nonNbrs := Finset.univ.filter fun c ↦ ¬ G.adj v c
    if hNonNbrs : nonNbrs.Nonempty then
      let dMax := (nonNbrs.image fun c ↦
        G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c)).max' (hNonNbrs.image _)
      let farthest := nonNbrs.filter fun c ↦
        G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c) = dMax
      (G.minCheckDegreeSubset farthest, ↑(dMax + 1))
    else (∅, ⊤)

/-- The first component of `G.pegCandidates v` equals
`G.minCheckDegreeSubset (G.pegCandidatePool v)`. -/
theorem pegCandidates_fst_eq (G : TannerGraph V C) (v : V) :
    (G.pegCandidates v).1 = G.minCheckDegreeSubset (G.pegCandidatePool v) := by
  classical
  dsimp only [pegCandidates, pegCandidatePool]
  split_ifs with hUnreach hNonNbrs
  · rfl
  · rfl
  · simp [minCheckDegreeSubset]

/-- Whenever `v` is not already adjacent to every check node (`G.vnDegree v < Fintype.card C`),
`G.pegCandidates v` produces at least one candidate check node. -/
theorem pegCandidates_nonempty (G : TannerGraph V C)
    {v : V} (hv : G.vnDegree v < Fintype.card C) :
    (G.pegCandidates v).1.Nonempty := by
  classical
  rw [pegCandidates_fst_eq]
  refine G.minCheckDegreeSubset_nonempty ?_
  dsimp only [pegCandidatePool]
  split_ifs with hUnreach hNonNbrs
  · exact hUnreach
  · have hMaxMem := Finset.max'_mem _ (hNonNbrs.image fun c ↦
      G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c))
    obtain ⟨c, hcMem, hcDist⟩ := Finset.mem_image.mp hMaxMem
    exact ⟨c, Finset.mem_filter.mpr ⟨hcMem, hcDist⟩⟩
  · have hAllAdj : ∀ c : C, G.adj v c := by
      intro c
      by_contra hNot
      exact hNonNbrs ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hNot⟩⟩
    have hFull : G.checkNeighbors v = Finset.univ := by
      ext c
      simp [hAllAdj c]
    have hEq : G.vnDegree v = Fintype.card C := by
      rw [vnDegree_def, hFull, Finset.card_univ]
    omega

/-- Every candidate check node in `(G.pegCandidates v).1` is not currently adjacent to `v`. -/
theorem pegCandidates_not_adj (G : TannerGraph V C)
    {v : V} {c : C} (hc : c ∈ (G.pegCandidates v).1) : ¬ G.adj v c := by
  classical
  rw [pegCandidates_fst_eq] at hc
  have hcPool := G.minCheckDegreeSubset_subset _ hc
  dsimp only [pegCandidatePool] at hcPool
  split_ifs at hcPool with hUnreach hNonNbrs
  · rw [mem_unreachedChecks] at hcPool
    intro hadj
    exact hcPool (SimpleGraph.Adj.reachable ((G.toSimpleGraph_adj_inl_inr v c).mpr hadj))
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hcPool).1).2
  · exact absurd hcPool (Finset.notMem_empty c)

/-- Every selected candidate `c ∈ (G.pegCandidates v).1` has minimum check degree among all
check nodes in the stage-1 candidate pool `G.pegCandidatePool v`. -/
theorem pegCandidates_min_checkDegree (G : TannerGraph V C)
    {v : V} {c c' : C} (hc : c ∈ (G.pegCandidates v).1) (hc' : c' ∈ G.pegCandidatePool v) :
    G.checkDegree c ≤ G.checkDegree c' := by
  rw [pegCandidates_fst_eq] at hc
  exact G.minCheckDegreeSubset_le hc hc'

/-- When `(G.pegCandidates v).2 = ⊤`, adding `(v, c)` for any candidate `c ∈ (G.pegCandidates v).1`
makes `s(Sum.inl v, Sum.inr c)` a bridge in `(G.addEdge v c).toSimpleGraph` (creating no cycles). -/
theorem pegCandidates_top_no_cycle (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} (hTop : (G.pegCandidates v).2 = ⊤) (hc : c ∈ (G.pegCandidates v).1) :
    (G.addEdge v c).toSimpleGraph.IsBridge s(Sum.inl v, Sum.inr c) := by
  classical
  have hNotAdj : ¬ G.adj v c := G.pegCandidates_not_adj hc
  dsimp only [pegCandidates] at hTop hc
  split_ifs at hTop hc with hUnreach hNonNbrs
  · have hNotReach : ¬ G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c) :=
      (G.mem_unreachedChecks v c).mp (G.minCheckDegreeSubset_subset _ hc)
    rw [SimpleGraph.isBridge_iff, deleteEdges_toSimpleGraph_addEdge G hNotAdj]
    exact hNotReach
  · simp at hTop
  · exact absurd hc (Finset.notMem_empty c)

private lemma dist_le_pred_length_of_isCycle_snd (G : TannerGraph V C)
    [DecidableEq V] [DecidableEq C] {v : V} {c' : C} (hc' : ¬ G.adj v c')
    (p : (G.addEdge v c').toSimpleGraph.Walk (Sum.inl v) (Sum.inl v))
    (hp : p.IsCycle) (hsnd : p.snd = Sum.inr c') :
    G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c') + 1 ≤ p.length := by
  cases p with
  | nil =>
    exact absurd rfl hp.ne_nil
  | @cons _ w _ hadj q =>
    simp only [SimpleGraph.Walk.snd_cons] at hsnd
    subst hsnd
    have hNotMem : s(Sum.inl v, Sum.inr c') ∉ q.edges :=
      (SimpleGraph.Walk.isTrail_cons hadj q).mp hp.isTrail |>.2
    let qG : G.toSimpleGraph.Walk (Sum.inl v) (Sum.inr c') :=
      (q.transfer G.toSimpleGraph fun e he ↦ by
        have heAdd : e ∈ (G.addEdge v c').toSimpleGraph.edgeSet :=
          q.edges_subset_edgeSet he
        have heNe : e ≠ s(Sum.inl v, Sum.inr c') := fun hEq ↦ hNotMem (hEq ▸ he)
        induction e using Sym2.ind with
        | _ x y =>
          cases x <;> cases y
          · simp at heAdd
          · simp only [SimpleGraph.mem_edgeSet, toSimpleGraph_adj_inl_inr,
              addEdge_adj] at heAdd ⊢
            refine heAdd.resolve_right fun ⟨hv, hc⟩ ↦ heNe ?_
            subst hv hc
            rfl
          · simp only [SimpleGraph.mem_edgeSet, toSimpleGraph_adj_inr_inl,
              addEdge_adj] at heAdd ⊢
            refine heAdd.resolve_right fun ⟨hv, hc⟩ ↦ heNe ?_
            subst hv hc
            rw [Sym2.eq_swap]
          · simp at heAdd).reverse
    have hDist : G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c') ≤ q.length := by
      simpa [qG] using G.toSimpleGraph.dist_le qG
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma exists_cycle_addEdge_le_dist_succ (G : TannerGraph V C)
    [DecidableEq V] [DecidableEq C] {v : V} {c' : C} (hc' : ¬ G.adj v c')
    (hReach : G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c')) :
    ∃ p : (G.addEdge v c').toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
      p.IsCycle ∧ s(Sum.inl v, Sum.inr c') ∈ p.edges ∧
      p.length ≤ G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c') + 1 := by
  obtain ⟨q, hqLen⟩ := hReach.exists_walk_length_eq_dist
  let qPath : G.toSimpleGraph.Path (Sum.inl v) (Sum.inr c') := q.toPath
  have hqPathLen : (qPath : G.toSimpleGraph.Walk (Sum.inl v) (Sum.inr c')).length ≤
      G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c') :=
    q.length_bypass_le_length.trans hqLen.le
  let f : G.toSimpleGraph →g (G.addEdge v c').toSimpleGraph :=
    SimpleGraph.Hom.ofLE (fun x y hxy ↦ by
      cases x <;> cases y
      · simp at hxy
      · simp only [toSimpleGraph_adj_inl_inr, addEdge_adj] at hxy ⊢
        exact Or.inl hxy
      · simp only [toSimpleGraph_adj_inr_inl, addEdge_adj] at hxy ⊢
        exact Or.inl hxy
      · simp at hxy)
  let qMap : (G.addEdge v c').toSimpleGraph.Walk (Sum.inl v) (Sum.inr c') :=
    (qPath : G.toSimpleGraph.Walk (Sum.inl v) (Sum.inr c')).map f
  have hqMapPath : qMap.IsPath := qPath.isPath.map Function.injective_id
  have hEdgeAdj : (G.addEdge v c').toSimpleGraph.Adj (Sum.inl v) (Sum.inr c') := by
    simp
  have hNotEdge : s(Sum.inl v, Sum.inr c') ∉ qMap.reverse.edges := by
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, SimpleGraph.Walk.edges_map,
      List.mem_map]
    rintro ⟨e, hePath, heEq⟩
    have heG : e ∈ G.toSimpleGraph.edgeSet :=
      (qPath : G.toSimpleGraph.Walk (Sum.inl v) (Sum.inr c')).edges_subset_edgeSet hePath
    have heId : Sym2.map f e = e := by
      induction e using Sym2.ind
      rfl
    rw [heId] at heEq
    rw [heEq] at heG
    exact hc' heG
  refine ⟨SimpleGraph.Walk.cons hEdgeAdj qMap.reverse,
    (SimpleGraph.Walk.cons_isCycle_iff qMap.reverse hEdgeAdj).mpr
      ⟨hqMapPath.reverse, hNotEdge⟩,
    List.mem_cons_self, ?_⟩
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse,
    SimpleGraph.Walk.length_map]
  omega

/-- When `(G.pegCandidates v).2 = ↑g`, `g` is an even integer `≥ 4`, `g` is the exact minimum
length of a cycle through `s(Sum.inl v, Sum.inr c)` in `(G.addEdge v c).toSimpleGraph` for every
candidate `c ∈ (G.pegCandidates v).1`, and every non-neighbor check node `c'` admits a cycle
through `s(Sum.inl v, Sum.inr c')` in `(G.addEdge v c').toSimpleGraph` of length `≤ g`. -/
theorem pegCandidates_coe_cycle_and_min_girth (G : TannerGraph V C)
    [DecidableEq V] [DecidableEq C] {v : V} {c : C} {g : ℕ}
    (hCoe : (G.pegCandidates v).2 = ↑g) (hc : c ∈ (G.pegCandidates v).1) :
    4 ≤ g ∧ Even g ∧
      (∃ p : (G.addEdge v c).toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
        p.IsCycle ∧ s(Sum.inl v, Sum.inr c) ∈ p.edges ∧ p.length = g) ∧
      (∀ p : (G.addEdge v c).toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
        p.IsCycle → s(Sum.inl v, Sum.inr c) ∈ p.edges → g ≤ p.length) ∧
      (∀ c' : C, ¬ G.adj v c' →
        ∃ p : (G.addEdge v c').toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
          p.IsCycle ∧ s(Sum.inl v, Sum.inr c') ∈ p.edges ∧ p.length ≤ g) := by
  classical
  have hNotAdj : ¬ G.adj v c := G.pegCandidates_not_adj hc
  dsimp only [pegCandidates] at hCoe hc
  split_ifs at hCoe hc with hUnreach hNonNbrs
  · simp at hCoe
  · set nonNbrs := Finset.univ.filter fun c' : C ↦ ¬ G.adj v c'
    set dMax := (nonNbrs.image fun c' : C ↦
      G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c')).max' (hNonNbrs.image _)
    have hgEq : dMax + 1 = g := Nat.cast_injective hCoe
    have hcFarthest := Finset.mem_filter.mp (G.minCheckDegreeSubset_subset _ hc)
    have hcDist : G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c) = dMax := hcFarthest.2
    have hReach : G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c) := by
      by_contra hNotReach
      exact hUnreach ⟨c, (G.mem_unreachedChecks v c).mpr hNotReach⟩
    obtain ⟨q, hqLen⟩ := hReach.exists_walk_length_eq_dist
    have hOdd : Odd dMax := by
      rw [← hcDist, ← hqLen]
      exact G.odd_length_of_walk_inl_inr q
    have hdNeOne : dMax ≠ 1 := by
      intro hd1
      have hed1 : G.toSimpleGraph.edist (Sum.inl v) (Sum.inr c) = 1 := by
        rw [← hReach.coe_dist_eq_edist, hcDist, hd1]
        rfl
      have hadj : G.toSimpleGraph.Adj (Sum.inl v) (Sum.inr c) :=
        SimpleGraph.edist_eq_one_iff_adj.mp hed1
      exact hNotAdj ((G.toSimpleGraph_adj_inl_inr v c).mp hadj)
    obtain ⟨k, hk⟩ := hOdd
    have hFour : 4 ≤ g := by omega
    have hEven : Even g := ⟨k + 1, by omega⟩
    have hMinC : ∀ p : (G.addEdge v c).toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
        p.IsCycle → s(Sum.inl v, Sum.inr c) ∈ p.edges → g ≤ p.length := by
      intro p hp heMem
      have hStepLe : G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c) + 1 ≤ p.length := by
        rcases SimpleGraph.Walk.IsPath.eq_snd_or_eq_penultimate_of_start_mem_edges
          hp.isPath_dropLast heMem with hSnd | hPen
        · exact dist_le_pred_length_of_isCycle_snd G hNotAdj p hp hSnd.symm
        · have hRevSnd : p.reverse.snd = Sum.inr c := by
            rw [SimpleGraph.Walk.snd_reverse]
            exact hPen.symm
          simpa using dist_le_pred_length_of_isCycle_snd G hNotAdj p.reverse hp.reverse hRevSnd
      rw [hcDist] at hStepLe
      omega
    refine ⟨hFour, hEven, ?_, hMinC, ?_⟩
    · obtain ⟨p, hpCyc, hpEdge, hpLen⟩ := exists_cycle_addEdge_le_dist_succ G hNotAdj hReach
      rw [hcDist] at hpLen
      have hGe : g ≤ p.length := hMinC p hpCyc hpEdge
      exact ⟨p, hpCyc, hpEdge, by omega⟩
    · intro c' hc'
      have hc'NonNbr : c' ∈ nonNbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩
      have hc'Reach : G.toSimpleGraph.Reachable (Sum.inl v) (Sum.inr c') := by
        by_contra hNotReach
        exact hUnreach ⟨c', (G.mem_unreachedChecks v c').mpr hNotReach⟩
      have hDistLe : G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c') ≤ dMax :=
        Finset.le_max'
          (nonNbrs.image fun c'' : C ↦ G.toSimpleGraph.dist (Sum.inl v) (Sum.inr c''))
          _ (Finset.mem_image_of_mem _ hc'NonNbr)
      obtain ⟨p, hpCyc, hpEdge, hpLen⟩ := exists_cycle_addEdge_le_dist_succ G hc' hc'Reach
      exact ⟨p, hpCyc, hpEdge, by omega⟩
  · simp at hCoe

/-- The finset of variable-node supports of `g`-cycles in `(G.addEdge v c).toSimpleGraph`
containing the edge `s(Sum.inl v, Sum.inr c)`. -/
noncomputable def cyclesThroughEdge (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) (g : ℕ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    ∃ p : (G.addEdge v c).toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
      p.IsCycle ∧ p.length = g ∧ s(Sum.inl v, Sum.inr c) ∈ p.edges ∧
      (Finset.univ.filter fun u : V ↦ Sum.inl u ∈ p.support) = S

/-- Membership characterization of `TannerGraph.cyclesThroughEdge`. -/
theorem mem_cyclesThroughEdge_iff (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (v : V) (c : C) (g : ℕ) (S : Finset V) :
    S ∈ G.cyclesThroughEdge v c g ↔
      ∃ p : (G.addEdge v c).toSimpleGraph.Walk (Sum.inl v) (Sum.inl v),
        p.IsCycle ∧ p.length = g ∧ s(Sum.inl v, Sum.inr c) ∈ p.edges ∧
        (Finset.univ.filter fun u : V ↦ Sum.inl u ∈ p.support) = S := by
  classical
  simp [cyclesThroughEdge]

/-- Any `g`-cycle `p` in `(G.addEdge v c).toSimpleGraph` (based at any vertex `x`) containing
`s(Sum.inl v, Sum.inr c)` contributes its variable-node support to `G.cyclesThroughEdge v c g`. -/
theorem mem_cyclesThroughEdge_of_walk (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} {g : ℕ} {x : V ⊕ C}
    (p : (G.addEdge v c).toSimpleGraph.Walk x x)
    (hp : p.IsCycle) (hlen : p.length = g) (he : s(Sum.inl v, Sum.inr c) ∈ p.edges) :
    (Finset.univ.filter fun u : V ↦ Sum.inl u ∈ p.support) ∈ G.cyclesThroughEdge v c g := by
  classical
  rw [mem_cyclesThroughEdge_iff]
  have hvMem : Sum.inl v ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he
  refine ⟨p.rotate (Sum.inl v) hvMem, hp.rotate hvMem,
    (SimpleGraph.Walk.length_rotate p (Sum.inl v) hvMem).trans hlen,
    (SimpleGraph.Walk.rotate_edges p (Sum.inl v) hvMem).mem_iff.mpr he, ?_⟩
  ext u
  simp [SimpleGraph.Walk.mem_support_rotate_iff]

/-- The endpoint variable node `v` belongs to every cycle support in `G.cyclesThroughEdge v c g`. -/
theorem mem_self_of_mem_cyclesThroughEdge (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} {g : ℕ} {S : Finset V} (hS : S ∈ G.cyclesThroughEdge v c g) :
    v ∈ S := by
  classical
  obtain ⟨p, hp, hlen, he, rfl⟩ := (G.mem_cyclesThroughEdge_iff v c g S).mp hS
  simp

/-- When `4 ≤ g`, every cycle support in `G.cyclesThroughEdge v c g` contains at least `2`
distinct variable nodes. -/
theorem two_le_card_of_mem_cyclesThroughEdge (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} {g : ℕ} (hg : 4 ≤ g) {S : Finset V}
    (hS : S ∈ G.cyclesThroughEdge v c g) :
    2 ≤ S.card := by
  classical
  obtain ⟨p, hp, hlen, he, rfl⟩ := (G.mem_cyclesThroughEdge_iff v c g S).mp hS
  have h2Le : 2 ≤ p.length := by omega
  obtain ⟨v₂, hv₂⟩ := walk_getVert_inl_of_even (G.addEdge v c) v 2 p h2Le ⟨1, rfl⟩
  have hv₂Mem : v₂ ∈ Finset.univ.filter fun u : V ↦ Sum.inl u ∈ p.support := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v₂, ?_⟩
    rw [← hv₂]
    exact SimpleGraph.Walk.getVert_mem_support p 2
  have hvMem : v ∈ Finset.univ.filter fun u : V ↦ Sum.inl u ∈ p.support := by
    simp
  have hvNe : v ≠ v₂ := by
    rintro rfl
    have hEnd := (hp.getVert_endpoint_iff h2Le).mp hv₂
    omega
  exact Finset.one_lt_card.mpr ⟨v, hvMem, v₂, hv₂Mem, hvNe⟩

/-- For `4 ≤ g`, `greedyHittingSet (G.cyclesThroughEdge v c g) (Finset.univ.erase v)` hits
every `g`-cycle through `(v, c)` using variable nodes distinct from `v`. -/
theorem isHittingSet_greedyHittingSet_cyclesThroughEdge
    (G : TannerGraph V C) [DecidableEq V] [DecidableEq C]
    {v : V} {c : C} {g : ℕ} (hg : 4 ≤ g) :
    ∀ S ∈ G.cyclesThroughEdge v c g,
      ∃ u ∈ greedyHittingSet (G.cyclesThroughEdge v c g) (Finset.univ.erase v), u ∈ S := by
  refine isHittingSet_greedyHittingSet fun S hS ↦ ?_
  have hCard := G.two_le_card_of_mem_cyclesThroughEdge hg hS
  have hErasePos : 0 < (S.erase v).card := by
    have hLe := Finset.pred_card_le_card_erase (s := S) (a := v)
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hErasePos
  rw [Finset.mem_erase] at hu
  exact ⟨u, Finset.mem_inter.mpr ⟨hu.2, Finset.mem_erase.mpr ⟨hu.1, Finset.mem_univ u⟩⟩⟩

end SimpleGraphAndPEG

end TannerGraph

/-! ### 6. Extended `[8, 4, 4]` Binary Hamming Tanner Graph Witnesses -/

section ExtendedHammingWitness

/-- Standard $4 \times 8$ binary parity-check matrix whose columns are the eight odd-weight
vectors in $\mathbb{F}_2^4$, presenting the `[8, 4, 4]` extended binary Hamming code. -/
def extendedHammingParityCheckMatrix : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 1
    | 0, 4 => 0 | 0, 5 => 0 | 0, 6 => 0 | 0, 7 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 0
    | 1, 4 => 1 | 1, 5 => 1 | 1, 6 => 0 | 1, 7 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 1 | 2, 3 => 0
    | 2, 4 => 1 | 2, 5 => 0 | 2, 6 => 1 | 2, 7 => 0
    | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0
    | 3, 4 => 1 | 3, 5 => 0 | 3, 6 => 0 | 3, 7 => 1
    | _, _ => 0

/-- Tanner graph of the `[8, 4, 4]` extended binary Hamming code induced by
`extendedHammingParityCheckMatrix`. -/
def extendedHammingTannerGraph : TannerGraph (Fin 8) (Fin 4) :=
  TannerGraph.ofMatrix extendedHammingParityCheckMatrix

/-- `{0, 1, 2}` is a stopping set of size `3` in `extendedHammingTannerGraph`. -/
theorem isStoppingSet_extendedHamming_012 :
    extendedHammingTannerGraph.IsStoppingSet {0, 1, 2} := by
  decide

/-- The extrinsic message degree of `{0, 1, 2}` in `extendedHammingTannerGraph` is `0`. -/
theorem emd_extendedHamming_012 :
    extendedHammingTannerGraph.emd {0, 1, 2} = 0 := by
  rw [TannerGraph.emd_def]
  decide

/-- The singleton `{0}` is not a stopping set in `extendedHammingTannerGraph`. -/
theorem not_isStoppingSet_extendedHamming_0 :
    ¬ extendedHammingTannerGraph.IsStoppingSet {0} := by
  decide

/-- The extrinsic message degree of `{0}` in `extendedHammingTannerGraph` is `3`. -/
theorem emd_extendedHamming_0 :
    extendedHammingTannerGraph.emd {0} = 3 := by
  rw [TannerGraph.emd_def]
  decide

/-- The minimum stopping set size of `extendedHammingTannerGraph` is `3` (strictly smaller
than the code minimum distance `4`). -/
theorem minStoppingSetSize_extendedHamming :
    extendedHammingTannerGraph.minStoppingSetSize = 3 := by
  refine le_antisymm ?_ ?_
  · exact extendedHammingTannerGraph.minStoppingSetSize_le_of_isStoppingSet
      (by decide) isStoppingSet_extendedHamming_012
  · by_contra hlt
    have hHas : extendedHammingTannerGraph.HasNonemptyStoppingSet :=
      ⟨{0, 1, 2}, by decide, isStoppingSet_extendedHamming_012⟩
    obtain ⟨S, hne, hStop, hCard⟩ :=
      extendedHammingTannerGraph.exists_isStoppingSet_card_eq_minStoppingSetSize hHas
    have hOne : ∀ v : Fin 8, ¬ extendedHammingTannerGraph.IsStoppingSet {v} := by decide
    have hTwo : ∀ u v : Fin 8, ¬ extendedHammingTannerGraph.IsStoppingSet {u, v} := by decide
    have hPos : 0 < S.card := hne.card_pos
    have hCases : S.card = 1 ∨ S.card = 2 := by omega
    rcases hCases with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact hOne v hStop
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      exact hTwo u v hStop

/-- Peeling recovery succeeds completely on the erasure pattern `{0, 4}` in
`extendedHammingTannerGraph`. -/
theorem peel_extendedHamming_04 :
    extendedHammingTannerGraph.peel {0, 4} = ∅ :=
  extendedHammingTannerGraph.peel_eq_empty_of_card_lt_minStoppingSetSize
    (fun hHas ↦ by rw [minStoppingSetSize_extendedHamming]; decide)

/-- Peeling stalls completely on the weight-`4` codeword support `{2, 3, 6, 7}` in
`extendedHammingTannerGraph`. -/
theorem peel_extendedHamming_2367 :
    extendedHammingTannerGraph.peel {2, 3, 6, 7} = {2, 3, 6, 7} :=
  extendedHammingTannerGraph.peel_eq_self_of_isStoppingSet (by decide)

private def extHammingCoordEquiv : (Fin 3 → ZMod 2) ≃ Fin 8 where
  toFun v :=
    if v 0 = 1 then
      if v 1 = 1 then
        if v 2 = 0 then 0 else 4
      else
        if v 2 = 1 then 1 else 5
    else
      if v 1 = 1 then
        if v 2 = 1 then 2 else 6
      else
        if v 2 = 0 then 3 else 7
  invFun j k := extendedHammingParityCheckMatrix ⟨k.val + 1, by omega⟩ j
  left_inv v := by
    ext k
    fin_cases k <;> revert v <;> decide
  right_inv j := by
    fin_cases j <;> decide

/-- The linear code checked by `extendedHammingTannerGraph.toBinaryMatrix` is permutation
equivalent to `TauCeti.extendedBinaryHammingCode 3`. -/
theorem isPermutationEquivalent_checkedBy_extendedHamming :
    TauCeti.IsPermutationEquivalent
      extendedHammingTannerGraph.toBinaryMatrix.checkedBy
      (TauCeti.extendedBinaryHammingCode 3) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  refine ⟨extHammingCoordEquiv.symm, ?_⟩
  ext y
  rw [Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm,
    Matrix.mem_checkedBy_iff, TauCeti.mem_extendedBinaryHammingCode_iff]
  change extendedHammingTannerGraph.toBinaryMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm) = 0 ↔ _
  have hMat : extendedHammingTannerGraph.toBinaryMatrix = extendedHammingParityCheckMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hMat, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_one]
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hVec : (∑ v : Fin 3 → ZMod 2, y v • v = 0) ↔
      ∀ k : Fin 3, (∑ v : Fin 3 → ZMod 2, y v • v) k = 0 := funext_iff
  rw [hVec, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have hSum0 : (∑ v : Fin 3 → ZMod 2, y v) =
      ∑ j : Fin 8, y (extHammingCoordEquiv.symm j) := by
    rw [← Equiv.sum_comp extHammingCoordEquiv.symm]
  have hSumK : ∀ k : Fin 3,
      (∑ v : Fin 3 → ZMod 2, y v • v) k =
        ∑ j : Fin 8, extendedHammingParityCheckMatrix ⟨k.val + 1, by omega⟩ j *
          y (extHammingCoordEquiv.symm j) := by
    intro k
    rw [Finset.sum_apply, ← Equiv.sum_comp extHammingCoordEquiv.symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hRow0 : ∑ j : Fin 8, y (extHammingCoordEquiv.symm j) =
      (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 0 +
      (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 1 +
      (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 2 +
      (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 3 := by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hCol : ∀ j' : Fin 8,
        extendedHammingParityCheckMatrix 0 j' + extendedHammingParityCheckMatrix 1 j' +
        extendedHammingParityCheckMatrix 2 j' + extendedHammingParityCheckMatrix 3 j' = 1 := by
      decide
    calc y (extHammingCoordEquiv.symm j)
        = (extendedHammingParityCheckMatrix 0 j + extendedHammingParityCheckMatrix 1 j +
            extendedHammingParityCheckMatrix 2 j + extendedHammingParityCheckMatrix 3 j) *
            y (extHammingCoordEquiv.symm j) := by rw [hCol j, one_mul]
      _ = _ := by ring
  rw [hSum0, hSumK 0, hSumK 1, hSumK 2]
  simp only [Pi.zero_apply]
  have h3 : (Fin.succ 2 : Fin 4) = 3 := rfl
  rw [h3]
  refine ⟨fun ⟨h0, h1, h2, h3'⟩ ↦ ⟨⟨h1, h2, h3'⟩, ?_⟩, fun ⟨⟨h1, h2, h3'⟩, hS⟩ ↦ ⟨?_, h1, h2, h3'⟩⟩
  · have h1' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 1 = 0 := h1
    have h2' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 2 = 0 := h2
    have h3'' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 3 = 0 := h3'
    rw [hRow0, h0, h1', h2', h3'']
    simp
  · have h1' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 1 = 0 := h1
    have h2' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 2 = 0 := h2
    have h3'' : (extendedHammingParityCheckMatrix *ᵥ (y ∘ extHammingCoordEquiv.symm)) 3 = 0 := h3'
    rw [hRow0, h1', h2', h3''] at hS
    simpa using hS

/-- The linear code checked by `extendedHammingTannerGraph.toBinaryMatrix` has minimum
Hamming distance `4` (witnessing `minStoppingSetSize = 3 < 4 = hammingMinDist`). -/
theorem hammingMinDist_checkedBy_extendedHamming :
    (extendedHammingTannerGraph.toBinaryMatrix.checkedBy : Set (Fin 8 → ZMod 2)).hammingMinDist =
      4 := by
  rw [isPermutationEquivalent_checkedBy_extendedHamming.hammingMinDist_eq]
  exact TauCeti.hammingMinDist_extendedBinaryHammingCode (by decide)

end ExtendedHammingWitness

end CodingTheory

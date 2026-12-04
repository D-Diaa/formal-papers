module

public import PaperLib.Optimization.GameTheory.ShapleyValue
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Shapley Value of the Graph Neighborhood Coverage Game

This module defines the closed-neighborhood coverage cooperative game
`SimpleGraph.neighborhoodCoverageGame` on a finite simple graph `G : SimpleGraph V`
(`v_G(S) = |S ∪ N_G(S)|`) and proves the closed-form formula of Michalak, Aadithya, Szczepanski,
Ravindran, and Jennings (2013) expressing its Shapley value (`CooperativeGame.shapleyValue`) as
the sum of reciprocal closed-neighborhood degrees `∑_{j ∈ N_G[i]} (deg_G(j) + 1)⁻¹`.

## Main declarations

* `SimpleGraph.neighborhoodCoverageGame`, `SimpleGraph.neighborhoodCoverageGame_def`,
  `SimpleGraph.neighborhoodCoverageGame_apply`, `SimpleGraph.neighborhoodCoverageGame_empty`,
  `SimpleGraph.neighborhoodCoverageGame_univ`, `SimpleGraph.monotone_neighborhoodCoverageGame`:
  the closed-neighborhood coverage cooperative game and its basic properties.
* `SimpleGraph.shapleyValue_neighborhoodCoverageGame_eq_sum_closed_nhd`,
  `SimpleGraph.shapleyValue_neighborhoodCoverageGame`,
  `SimpleGraph.shapleyValue_neighborhoodCoverageGame_bot`,
  `SimpleGraph.shapleyValue_neighborhoodCoverageGame_top`:
  closed-form Shapley value formula via unanimity/hitting-set decomposition and evaluations on
  `⊥` and `⊤`.

## References

* T. P. Michalak, K. V. Aadithya, P. L. Szczepanski, B. Ravindran, and N. R. Jennings,
  *Efficient computation of the Shapley value for game-theoretic network centrality*, J. Artif.
  Intell. Res. 46 (2013), 607–650.
* L. S. Shapley, *A value for n-person games*, Contributions to the Theory of Games II (1953),
  307–317.

This formalization relies only on standard Lean axioms.
-/

public section

namespace SimpleGraph

section NeighborhoodCoverage

/-- The **closed-neighborhood coverage cooperative game** `v_G(S) = |S ∪ N_G(S)|` on a simple
graph `G : SimpleGraph V`.

This `Set.ncard`-based definition is intended for finite (or locally finite) graphs, as
`Set.ncard` returns `0` for infinite sets. -/
noncomputable def neighborhoodCoverageGame {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℝ :=
  (((S : Set V) ∪ ⋃ i ∈ (S : Set V), G.neighborSet i).ncard : ℝ)

/-- Definitional expansion of `SimpleGraph.neighborhoodCoverageGame`. -/
theorem neighborhoodCoverageGame_def {V : Type*} (G : SimpleGraph V) :
    G.neighborhoodCoverageGame =
      fun S : Finset V ↦ (((S : Set V) ∪ ⋃ i ∈ (S : Set V), G.neighborSet i).ncard : ℝ) := by
  rfl

/-- Evaluation of `SimpleGraph.neighborhoodCoverageGame` on a coalition `S`. -/
@[simp, grind =]
theorem neighborhoodCoverageGame_apply {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    G.neighborhoodCoverageGame S =
      (((S : Set V) ∪ ⋃ i ∈ (S : Set V), G.neighborSet i).ncard : ℝ) := by
  rfl

/-- Groundedness of `SimpleGraph.neighborhoodCoverageGame`: `v_G(∅) = 0`. -/
@[grind =]
theorem neighborhoodCoverageGame_empty {V : Type*} (G : SimpleGraph V) :
    G.neighborhoodCoverageGame ∅ = 0 := by
  simp

/-- Grand-coalition value of `SimpleGraph.neighborhoodCoverageGame`: `v_G(V) = |V|`. -/
@[grind =]
theorem neighborhoodCoverageGame_univ {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.neighborhoodCoverageGame Finset.univ = (Fintype.card V : ℝ) := by
  rw [neighborhoodCoverageGame_apply]
  have huniv : ((Finset.univ : Finset V) : Set V) ∪
      ⋃ i ∈ ((Finset.univ : Finset V) : Set V), G.neighborSet i = Set.univ := by
    ext x
    simp
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Monotonicity of `SimpleGraph.neighborhoodCoverageGame` on finite graphs. -/
theorem monotone_neighborhoodCoverageGame {V : Type*} [Finite V] (G : SimpleGraph V) :
    Monotone G.neighborhoodCoverageGame := by
  intro S T hST
  rw [neighborhoodCoverageGame_apply, neighborhoodCoverageGame_apply]
  refine Nat.cast_le.mpr (Set.ncard_le_ncard (Set.union_subset_union hST ?_) (Set.toFinite _))
  intro x hx
  simp only [Set.mem_iUnion, Finset.mem_coe] at hx ⊢
  rcases hx with ⟨i, hi, hix⟩
  exact ⟨i, hST hi, hix⟩

private noncomputable def hitGame {V : Type*} [DecidableEq V] (B S : Finset V) : ℝ :=
  if (S ∩ B).Nonempty then 1 else 0

private lemma shapleyValue_hitGame {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset V} (hB : B.Nonempty) (i : V) :
    CooperativeGame.shapleyValue (hitGame B) i = if i ∈ B then (B.card : ℝ)⁻¹ else 0 := by
  have h0 : hitGame B ∅ = 0 := by simp [hitGame]
  have huniv : hitGame B Finset.univ = 1 := by
    simp [hitGame, hB]
  have hout : ∀ k ∉ B, CooperativeGame.shapleyValue (hitGame B) k = 0 := by
    intro k hkB
    refine CooperativeGame.shapleyValue_eq_zero_of_nullPlayer fun S _ ↦ ?_
    have hinter : insert k S ∩ B = S ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hxk, hxB⟩ ↦ ⟨hxk.resolve_left (fun h ↦ hkB (h ▸ hxB)), hxB⟩,
        fun ⟨hxS, hxB⟩ ↦ ⟨Or.inr hxS, hxB⟩⟩
    simp [hitGame, hinter]
  have hin_eq : ∀ a ∈ B, ∀ b ∈ B,
      CooperativeGame.shapleyValue (hitGame B) a =
        CooperativeGame.shapleyValue (hitGame B) b :=
    fun a ha b hb ↦
      CooperativeGame.shapleyValue_eq_of_symmetric fun S _ _ ↦ by
        have ha_ne : (insert a S ∩ B).Nonempty :=
          ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_insert_self a S, ha⟩⟩
        have hb_ne : (insert b S ∩ B).Nonempty :=
          ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_insert_self b S, hb⟩⟩
        simp [hitGame, ha_ne, hb_ne]
  by_cases hiB : i ∈ B
  · simp only [hiB, ↓reduceIte]
    have hsum := CooperativeGame.sum_shapleyValue_eq (hitGame B)
    rw [huniv, h0, sub_zero] at hsum
    have hsplit : ∑ k : V, CooperativeGame.shapleyValue (hitGame B) k =
        ∑ k ∈ Finset.univ \ B, CooperativeGame.shapleyValue (hitGame B) k +
          ∑ k ∈ B, CooperativeGame.shapleyValue (hitGame B) k :=
      (Finset.sum_sdiff (Finset.subset_univ B)).symm
    have hrest : ∑ k ∈ Finset.univ \ B, CooperativeGame.shapleyValue (hitGame B) k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hout k (Finset.mem_sdiff.mp hk).2
    have hconst : ∑ k ∈ B, CooperativeGame.shapleyValue (hitGame B) k =
        (B.card : ℝ) * CooperativeGame.shapleyValue (hitGame B) i := by
      have hc : ∑ k ∈ B, CooperativeGame.shapleyValue (hitGame B) k =
          ∑ _k ∈ B, CooperativeGame.shapleyValue (hitGame B) i :=
        Finset.sum_congr rfl fun k hk ↦ hin_eq k hk i hiB
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, hrest, zero_add, hconst] at hsum
    exact eq_inv_of_mul_eq_one_right hsum
  · simp only [hiB, ↓reduceIte]
    exact hout i hiB

private lemma neighborhoodCoverageGame_eq_sum_hitGame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.neighborhoodCoverageGame S =
      ∑ j : V, hitGame (insert j (G.neighborFinset j)) S := by
  rw [neighborhoodCoverageGame_apply]
  have hset : ((S : Set V) ∪ ⋃ k ∈ (S : Set V), G.neighborSet k) =
      ((Finset.univ.filter fun j : V ↦
        (S ∩ insert j (G.neighborFinset j)).Nonempty : Finset V) : Set V) := by
    ext j
    simp only [Set.mem_union, Finset.mem_coe, Set.mem_iUnion, mem_neighborSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter,
      Finset.mem_insert, mem_neighborFinset]
    constructor
    · rintro (hjS | ⟨k, hkS, hkj⟩)
      · exact ⟨j, hjS, Or.inl rfl⟩
      · exact ⟨k, hkS, Or.inr hkj.symm⟩
    · rintro ⟨k, hkS, rfl | hjk⟩
      · exact Or.inl hkS
      · exact Or.inr ⟨k, hkS, hjk.symm⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  simp [hitGame]

/-- **Closed-form Shapley value of the graph neighborhood coverage game** (closed-neighborhood
finset version): for every finite simple graph `G : SimpleGraph V` and vertex `i : V`,
`CooperativeGame.shapleyValue G.neighborhoodCoverageGame i` equals
`∑ j ∈ insert i (G.neighborFinset i), ((G.degree j : ℝ) + 1)⁻¹`. -/
theorem shapleyValue_neighborhoodCoverageGame_eq_sum_closed_nhd {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    CooperativeGame.shapleyValue G.neighborhoodCoverageGame i =
      ∑ j ∈ insert i (G.neighborFinset i), ((G.degree j : ℝ) + 1)⁻¹ := by
  have hfun : G.neighborhoodCoverageGame =
      ∑ j : V, fun S ↦ hitGame (insert j (G.neighborFinset j)) S := by
    ext S
    rw [Finset.sum_apply]
    exact neighborhoodCoverageGame_eq_sum_hitGame G S
  have hlin := congrFun (CooperativeGame.shapleyValue_sum (Finset.univ : Finset V)
    (fun j S ↦ hitGame (insert j (G.neighborFinset j)) S)) i
  rw [hfun, hlin, Finset.sum_apply]
  have hterm : ∀ j ∈ (Finset.univ : Finset V),
      CooperativeGame.shapleyValue (hitGame (insert j (G.neighborFinset j))) i =
        if j ∈ insert i (G.neighborFinset i) then ((G.degree j : ℝ) + 1)⁻¹ else 0 := by
    intro j _
    have hne : (insert j (G.neighborFinset j)).Nonempty :=
      ⟨j, Finset.mem_insert_self j _⟩
    rw [shapleyValue_hitGame hne]
    have hmem_iff : i ∈ insert j (G.neighborFinset j) ↔ j ∈ insert i (G.neighborFinset i) := by
      simp only [Finset.mem_insert, mem_neighborFinset]
      exact ⟨fun h ↦ h.elim (fun hij ↦ Or.inl hij.symm) (fun hji ↦ Or.inr hji.symm),
        fun h ↦ h.elim (fun hji ↦ Or.inl hji.symm) (fun hij ↦ Or.inr hij.symm)⟩
    have hj_notMem : j ∉ G.neighborFinset j := by simp
    have hcard : ((insert j (G.neighborFinset j)).card : ℝ) = (G.degree j : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem hj_notMem, card_neighborFinset_eq_degree, Nat.cast_add,
        Nat.cast_one]
    by_cases hj : j ∈ insert i (G.neighborFinset i)
    · have hi_mem : i ∈ insert j (G.neighborFinset j) := hmem_iff.mpr hj
      simp only [hi_mem, hj, ↓reduceIte, hcard]
    · have hi_notMem : i ∉ insert j (G.neighborFinset j) := mt hmem_iff.mp hj
      simp [hi_notMem, hj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Closed-form Shapley value of the graph neighborhood coverage game** (graph-adjacency
version): `CooperativeGame.shapleyValue G.neighborhoodCoverageGame i` equals the sum of
`(((G.neighborSet j).ncard : ℝ) + 1)⁻¹` over all vertices `j` with `j = i ∨ G.Adj i j`. -/
theorem shapleyValue_neighborhoodCoverageGame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (i : V) :
    CooperativeGame.shapleyValue G.neighborhoodCoverageGame i =
      ∑ j : V, @ite ℝ (j = i ∨ G.Adj i j) (Classical.propDecidable _)
        (((G.neighborSet j).ncard : ℝ) + 1)⁻¹ 0 := by
  classical
  rw [shapleyValue_neighborhoodCoverageGame_eq_sum_closed_nhd G i,
    ← Finset.univ_inter (insert i (G.neighborFinset i)), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoe : G.neighborSet j = ((G.neighborFinset j : Finset V) : Set V) := by
    ext x; simp
  have hncard : (G.neighborSet j).ncard = (G.neighborFinset j).card :=
    (congrArg Set.ncard hcoe).trans (Set.ncard_coe_finset _)
  have hdeg : ((G.neighborSet j).ncard : ℝ) = (G.degree j : ℝ) := by
    rw [hncard, card_neighborFinset_eq_degree]
  have hmem : j ∈ insert i (G.neighborFinset i) ↔ j = i ∨ G.Adj i j := by
    simp [mem_neighborFinset]
  by_cases hj : j = i ∨ G.Adj i j
  · have hj' : j ∈ insert i (G.neighborFinset i) := hmem.mpr hj
    simp only [hj, hj', ↓reduceIte, hdeg]
  · have hj' : j ∉ insert i (G.neighborFinset i) := mt hmem.mp hj
    simp [hj, hj']

/-- On the edgeless graph `⊥ : SimpleGraph V`, every vertex receives Shapley value `1` in the
neighborhood coverage game. -/
@[simp, grind =]
theorem shapleyValue_neighborhoodCoverageGame_bot {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) :
    CooperativeGame.shapleyValue (⊥ : SimpleGraph V).neighborhoodCoverageGame i = 1 := by
  classical
  rw [shapleyValue_neighborhoodCoverageGame_eq_sum_closed_nhd]
  simp

/-- On the complete graph `⊤ : SimpleGraph V`, every vertex receives Shapley value `1` in the
neighborhood coverage game. -/
@[simp, grind =]
theorem shapleyValue_neighborhoodCoverageGame_top {V : Type*} [Fintype V] [DecidableEq V]
    (i : V) :
    CooperativeGame.shapleyValue (⊤ : SimpleGraph V).neighborhoodCoverageGame i = 1 := by
  classical
  rw [shapleyValue_neighborhoodCoverageGame_eq_sum_closed_nhd]
  have hins : insert i ((⊤ : SimpleGraph V).neighborFinset i) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, mem_neighborFinset, top_adj, Finset.mem_univ, iff_true]
    exact eq_or_ne j i |>.imp id Ne.symm
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  have hdeg : ∀ j ∈ (Finset.univ : Finset V),
      (((⊤ : SimpleGraph V).degree j : ℝ) + 1)⁻¹ = (Fintype.card V : ℝ)⁻¹ := by
    intro j _
    have hnhd : (⊤ : SimpleGraph V).neighborFinset j = Finset.univ.erase j := by
      ext x
      simp [ne_comm]
    have hd : (⊤ : SimpleGraph V).degree j = Fintype.card V - 1 := by
      rw [← card_neighborFinset_eq_degree, hnhd, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ]
    rw [hd]
    have hcard : ((Fintype.card V - 1 : ℕ) : ℝ) + 1 = (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hpos
    rw [hcard]
  rw [hins, Finset.sum_congr rfl hdeg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

end NeighborhoodCoverage

end SimpleGraph

end

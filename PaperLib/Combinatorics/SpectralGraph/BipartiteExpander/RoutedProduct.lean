module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExpander.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Routed Product of Bipartite Graphs

Formalization of the routed product $G \circ_{\pi} G'$ of an outer bipartite graph
$G = (L, R, \mathcal{E})$ equipped with local right-incident neighbor orderings
$\pi_v \colon \mathrm{Fin}\,d_2 \simeq \{u \in L \mid G.\mathrm{Adj}(u, v)\}$ and an inner
bipartite graph $G' = (\mathrm{Fin}\,d_2, R', \mathcal{E}')$, preserving left-regularity and
biregularity, scaling unbalancedness by the outer left degree, characterizing unique neighbors
fiberwise via active port sets, amplifying combinatorial expansion to unique-neighbor expansion,
and analyzing concrete routed products ($K_{2, 2} \circ_{\pi} 2 K_2$,
$K_{2, 2} \circ_{\pi} K_{2, 1}$, and $I(K_4) \circ_{\pi} K_{3, 1}$).

## Main declarations

- **Routed product and adjacency API**: `BipartiteGraph.routedProduct`,
  `BipartiteGraph.routedProduct_def`, `BipartiteGraph.routedProduct_adj`,
  `BipartiteGraph.routedProduct_adj_iff`, `BipartiteGraph.routedProduct_adj_apply`,
  `BipartiteGraph.exists_rightOrdering_of_rightDegree_eq`,
  `BipartiteGraph.exists_rightOrdering_of_isBiregular`.
- **Degrees, regularity, and unbalancedness**: `BipartiteGraph.topNeighborFinset_routedProduct`,
  `BipartiteGraph.leftDegree_routedProduct_eq_sum`, `BipartiteGraph.leftDegree_routedProduct`,
  `BipartiteGraph.IsLeftRegular.routedProduct`, `BipartiteGraph.botNeighborFinset_routedProduct`,
  `BipartiteGraph.rightDegree_routedProduct`, `BipartiteGraph.IsBiregular.routedProduct`,
  `BipartiteGraph.IsUnbalanced.routedProduct`.
- **Active port subsets and unique-neighbor fibers**: `BipartiteGraph.routedIndexSet`,
  `BipartiteGraph.mem_routedIndexSet`, `BipartiteGraph.routedIndexSet_empty`,
  `BipartiteGraph.card_routedIndexSet`, `BipartiteGraph.routedIndexSet_nonempty_iff`,
  `BipartiteGraph.routedIndexSet_eq_empty_of_notMem_rightNeighbors`,
  `BipartiteGraph.card_botNeighborFinset_inter_routedProduct`,
  `BipartiteGraph.mem_rightNeighbors_routedProduct`,
  `BipartiteGraph.card_rightNeighbors_routedProduct`,
  `BipartiteGraph.mem_uniqueNeighbors_routedProduct`,
  `BipartiteGraph.card_uniqueNeighbors_routedProduct_univ`,
  `BipartiteGraph.card_uniqueNeighbors_routedProduct`,
  `BipartiteGraph.card_uniqueNeighbors_routedProduct_subset_le`,
  `BipartiteGraph.card_uniqueNeighbors_routedProduct_filter_le`,
  `BipartiteGraph.IsCombinatorialExpander.routedProduct_isStrongUniqueNeighborExpander`,
  `BipartiteGraph.IsCombinatorialExpander.routedProduct_isWeakUniqueNeighborExpander`.
- **Concrete examples**: `BipartiteGraph.completeGraphTwoRouting`,
  `BipartiteGraph.routedProduct_completeGraph_two_matching_two_isLeftRegular`,
  `BipartiteGraph.routedProduct_completeGraph_two_matching_two_isBiregular`,
  `BipartiteGraph.routedProduct_completeGraph_two_matching_two_isUnbalanced`,
  `BipartiteGraph.routedProduct_completeGraph_two_matching_two_isStrongUniqueNeighborExpander`,
  `BipartiteGraph.routedProduct_completeGraph_two_one_isBiregular`,
  `BipartiteGraph.routedProduct_completeGraph_two_one_isUnbalanced`,
  `BipartiteGraph.routedProduct_completeGraph_two_one_not_isWeakUniqueNeighborExpander`,
  `BipartiteGraph.routedProduct_incidence_fin_four_isBiregular`,
  `BipartiteGraph.routedProduct_incidence_fin_four_isUnbalanced`,
  `BipartiteGraph.routedProduct_incidence_fin_four_isStrongUniqueNeighborExpander`,
  `BipartiteGraph.routedProduct_incidence_fin_four_not_isWeakUniqueNeighborExpander`.
-/

public section

open Finset
open scoped BigOperators

namespace BipartiteGraph

/-! ### 1. Routed Product Definition and Adjacency API -/

section DefinitionAndAdjacency

variable {L R R' : Type*} {d₂ : ℕ}

/-- The routed product $G \circ_{\pi} G' = (L, R \times R', \mathcal{E}_{\pi})$ of an outer
bipartite graph $G = (L, R, \mathcal{E})$ equipped with local right-neighbor orderings
$\pi_v \colon \mathrm{Fin}\,d_2 \simeq \{u \in L \mid G.\mathrm{Adj}(u, v)\}$ and an inner
bipartite graph $G' = (\mathrm{Fin}\,d_2, R', \mathcal{E}')$. -/
@[expose] def routedProduct (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (G' : BipartiteGraph (Fin d₂) R') :
    BipartiteGraph L (R × R') :=
  BipartiteGraph.ofAdj (fun u p ↦ ∃ (i : Fin d₂) (hu : G.Adj u p.1),
    ord p.1 i = ⟨u, hu⟩ ∧ G'.Adj i p.2)

/-- Definitional expansion of `BipartiteGraph.routedProduct`. -/
theorem routedProduct_def (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (G' : BipartiteGraph (Fin d₂) R') :
    G.routedProduct ord G' =
      BipartiteGraph.ofAdj (fun u p ↦ ∃ (i : Fin d₂) (hu : G.Adj u p.1),
        ord p.1 i = ⟨u, hu⟩ ∧ G'.Adj i p.2) := rfl

/-- Logical characterization of adjacency in `BipartiteGraph.routedProduct`. -/
theorem routedProduct_adj (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (G' : BipartiteGraph (Fin d₂) R')
    (u : L) (p : R × R') :
    (G.routedProduct ord G').Adj u p ↔
      ∃ (i : Fin d₂) (hu : G.Adj u p.1), ord p.1 i = ⟨u, hu⟩ ∧ G'.Adj i p.2 := Iff.rfl

/-- Inverse-routing characterization of adjacency in `BipartiteGraph.routedProduct` on pairs
$(v, v') \in R \times R'$. -/
theorem routedProduct_adj_iff (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (G' : BipartiteGraph (Fin d₂) R')
    (u : L) (v : R) (v' : R') :
    (G.routedProduct ord G').Adj u (v, v') ↔
      ∃ (hu : G.Adj u v), G'.Adj ((ord v).symm ⟨u, hu⟩) v' := by
  rw [routedProduct_adj]
  refine ⟨fun ⟨i, hu, hord, hadj'⟩ ↦ ⟨hu, ?_⟩, fun ⟨hu, hadj'⟩ ↦ ?_⟩
  · have hi : (ord v).symm ⟨u, hu⟩ = i := by
      rw [← hord, Equiv.symm_apply_apply]
    rwa [hi]
  · exact ⟨(ord v).symm ⟨u, hu⟩, hu, Equiv.apply_symm_apply _ _, hadj'⟩

/-- Adjacency of the $i$-th routed neighbor $(G.\mathrm{ord}\ v\ i)_1$ to $(v, v')$ in
`BipartiteGraph.routedProduct`. -/
theorem routedProduct_adj_apply (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (G' : BipartiteGraph (Fin d₂) R')
    (v : R) (v' : R') (i : Fin d₂) :
    (G.routedProduct ord G').Adj (ord v i).1 (v, v') ↔ G'.Adj i v' := by
  rw [routedProduct_adj_iff]
  refine ⟨fun ⟨hu, hadj'⟩ ↦ ?_, fun hadj' ↦ ⟨(ord v i).2, ?_⟩⟩
  · have heq : (⟨(ord v i).1, hu⟩ : {u : L // G.Adj u v}) = ord v i :=
      Subtype.eta (ord v i) hu
    rwa [heq, Equiv.symm_apply_apply] at hadj'
  · have heq : (⟨(ord v i).1, (ord v i).2⟩ : {u : L // G.Adj u v}) = ord v i :=
      Subtype.eta (ord v i) (ord v i).2
    rwa [heq, Equiv.symm_apply_apply]

/-- Any right-part vertex $v \in R$ of right degree $d_2$ admits a bijection
$\mathrm{Fin}\,d_2 \simeq \{u \in L \mid G.\mathrm{Adj}(u, v)\}$. -/
theorem exists_rightOrdering_of_rightDegree_eq [Fintype L]
    {G : BipartiteGraph L R} {v : R} (hv : G.rightDegree v = d₂) :
    Nonempty (Fin d₂ ≃ {u : L // G.Adj u v}) := by
  have hcard : Fintype.card {u : L // u ∈ G.botNeighborFinset v} = d₂ := by
    rw [Fintype.card_coe, ← rightDegree_def, hv]
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_botNeighborFinset)⟩

/-- Every $(d_1, d_2)$-biregular bipartite graph admits a family of local right-neighbor
orderings $\pi_v \colon \mathrm{Fin}\,d_2 \simeq \{u \in L \mid G.\mathrm{Adj}(u, v)\}$. -/
theorem exists_rightOrdering_of_isBiregular [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d₁ : ℕ} (h : G.IsBiregular d₁ d₂) :
    Nonempty (∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) :=
  ⟨fun v ↦ Classical.choice (exists_rightOrdering_of_rightDegree_eq (h.rightDegree_eq v))⟩

end DefinitionAndAdjacency

/-! ### 2. Degrees, Regularity, and Unbalancedness -/

section DegreeAndUnbalanced

variable {L R R' : Type*} {d₂ : ℕ}

private lemma card_biUnion_prod_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (F : α → Finset β) :
    #(B.biUnion (fun v ↦ (F v).map ⟨fun v' ↦ (v, v'), Prod.mk_right_injective v⟩)) =
      ∑ v ∈ B, #(F v) := by
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map]
  · intro v₁ _ v₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨v, v'⟩ hv₁ hv₂
    rw [Finset.mem_map] at hv₁ hv₂
    obtain ⟨_, _, h₁⟩ := hv₁
    obtain ⟨_, _, h₂⟩ := hv₂
    exact hne ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm)

/-- Fiberwise decomposition of the left neighborhood of $u \in L$ in
`BipartiteGraph.routedProduct`. -/
theorem topNeighborFinset_routedProduct [Fintype R] [Fintype R'] [DecidableEq R] [DecidableEq R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (u : L) :
    (G.routedProduct ord G').topNeighborFinset u =
      (G.topNeighborFinset u).attach.biUnion (fun v ↦
        (G'.topNeighborFinset ((ord v.1).symm ⟨u, mem_topNeighborFinset.mp v.2⟩)).map
          ⟨fun v' ↦ (v.1, v'), Prod.mk_right_injective v.1⟩) := by
  ext ⟨v, v'⟩
  simp only [mem_topNeighborFinset, routedProduct_adj_iff, Finset.mem_biUnion, Finset.mem_attach,
    true_and, Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq, Subtype.exists]
  refine ⟨fun ⟨hu, hadj'⟩ ↦ ⟨v, hu, v', hadj', rfl, rfl⟩, ?_⟩
  rintro ⟨w, hw, y, hadj', hwv, hyv'⟩
  subst hwv; subst hyv'
  exact ⟨hw, hadj'⟩

/-- Degree formula for a left-part vertex $u \in L$ in `BipartiteGraph.routedProduct` as a sum of
inner left degrees over outer neighbors $v \in N_G(u)$. -/
theorem leftDegree_routedProduct_eq_sum [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (u : L) :
    (G.routedProduct ord G').leftDegree u =
      ∑ v ∈ (G.topNeighborFinset u).attach,
        G'.leftDegree ((ord v.1).symm ⟨u, mem_topNeighborFinset.mp v.2⟩) := by
  classical
  rw [leftDegree_def, topNeighborFinset_routedProduct, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.card_map, leftDegree_def]
  · intro v₁ _ v₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    rintro ⟨v, v'⟩ hv₁ hv₂
    rw [Finset.mem_map] at hv₁ hv₂
    obtain ⟨_, _, h₁⟩ := hv₁
    obtain ⟨_, _, h₂⟩ := hv₂
    exact hne (Subtype.ext ((Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm))

/-- Left degree in `BipartiteGraph.routedProduct` when the inner graph is $d'$-left-regular. -/
theorem leftDegree_routedProduct [Fintype R] [Fintype R'] {d' : ℕ}
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'} (h' : G'.IsLeftRegular d') (u : L) :
    (G.routedProduct ord G').leftDegree u = G.leftDegree u * d' := by
  rw [leftDegree_routedProduct_eq_sum]
  simp_rw [h'.leftDegree_eq]
  rw [Finset.sum_const, Finset.card_attach, smul_eq_mul, leftDegree_def]

/-- The routed product of a $d_1$-left-regular bipartite graph with a $d'$-left-regular inner
bipartite graph is $(d_1 d')$-left-regular. -/
theorem IsLeftRegular.routedProduct [Fintype R] [Fintype R'] {d₁ d' : ℕ}
    {G : BipartiteGraph L R} (h : G.IsLeftRegular d₁)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'} (h' : G'.IsLeftRegular d') :
    (G.routedProduct ord G').IsLeftRegular (d₁ * d') := by
  rw [isLeftRegular_iff_leftDegree]
  exact fun u ↦ (leftDegree_routedProduct G ord h' u).trans (by rw [h.leftDegree_eq u])

/-- Right neighborhood of $(v, v') \in R \times R'$ in `BipartiteGraph.routedProduct`. -/
theorem botNeighborFinset_routedProduct [Fintype L]
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (v : R) (v' : R') :
    (G.routedProduct ord G').botNeighborFinset (v, v') =
      (G'.botNeighborFinset v').map
        ⟨fun i ↦ (ord v i).1, fun _ _ h ↦ (ord v).injective (Subtype.ext h)⟩ := by
  ext u
  simp only [mem_botNeighborFinset, routedProduct_adj_iff, Finset.mem_map]
  refine ⟨fun ⟨hu, hadj'⟩ ↦ ⟨(ord v).symm ⟨u, hu⟩, hadj', ?_⟩, ?_⟩
  · exact congrArg Subtype.val ((ord v).apply_symm_apply ⟨u, hu⟩)
  · rintro ⟨i, hadj', hu⟩
    change (ord v i).1 = u at hu
    subst hu
    exact ⟨(ord v i).2, by rw [Equiv.symm_apply_apply]; exact hadj'⟩

/-- Right degree of $(v, v') \in R \times R'$ in `BipartiteGraph.routedProduct`. -/
theorem rightDegree_routedProduct [Fintype L]
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (v : R) (v' : R') :
    (G.routedProduct ord G').rightDegree (v, v') = G'.rightDegree v' := by
  rw [rightDegree_def, botNeighborFinset_routedProduct, Finset.card_map, rightDegree_def]

/-- The routed product of a $(d_1, d_2)$-biregular bipartite graph with a $(d', d'_2)$-biregular
inner bipartite graph is $(d_1 d', d'_2)$-biregular. -/
theorem IsBiregular.routedProduct [Fintype L] [Fintype R] [Fintype R'] {d₁ d' d₂' : ℕ}
    {G : BipartiteGraph L R} (h : G.IsBiregular d₁ d₂)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'} (h' : G'.IsBiregular d' d₂') :
    (G.routedProduct ord G').IsBiregular (d₁ * d') d₂' := by
  rw [isBiregular_iff]
  refine ⟨h.isLeftRegular.routedProduct ord h'.isLeftRegular, ?_⟩
  rw [isRightRegular_iff_rightDegree]
  exact fun ⟨v, v'⟩ ↦ (rightDegree_routedProduct G ord G' v v').trans (h'.rightDegree_eq v')

/-- If $G$ is $(d_1, d_2)$-biregular and $G'$ is $\beta'$-unbalanced, then $G \circ_{\pi} G'$ is
$(d_1 \beta')$-unbalanced. -/
theorem IsUnbalanced.routedProduct [Fintype L] [Fintype R] [Fintype R'] {d₁ : ℕ} {β' : ℝ}
    {G : BipartiteGraph L R} (h : G.IsBiregular d₁ d₂)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'} (h' : G'.IsUnbalanced β') :
    (G.routedProduct ord G').IsUnbalanced ((d₁ : ℝ) * β') := by
  rw [isUnbalanced_iff]
  have hcard : (d₁ : ℝ) * (Fintype.card L : ℝ) = (d₂ : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast h.mul_card_left_eq_mul_card_right
  have hR' : (Fintype.card R' : ℝ) ≤ β' * (d₂ : ℝ) := by
    simpa [isUnbalanced_iff] using h'
  calc
    (Fintype.card (R × R') : ℝ)
        = (Fintype.card R : ℝ) * (Fintype.card R' : ℝ) := by simp
    _ ≤ (Fintype.card R : ℝ) * (β' * (d₂ : ℝ)) :=
        mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg _)
    _ = β' * ((d₂ : ℝ) * (Fintype.card R : ℝ)) := by ring
    _ = β' * ((d₁ : ℝ) * (Fintype.card L : ℝ)) := by rw [← hcard]
    _ = (d₁ : ℝ) * β' * (Fintype.card L : ℝ) := by ring

end DegreeAndUnbalanced

/-! ### 3. Active Port Subset and Unique-Neighbor Fiber Characterization -/

section UniqueNeighborFibers

variable {L R R' : Type*} {d₂ : ℕ}

/-- The active port subset $I_v(S) = \{i \in \mathrm{Fin}\,d_2 \mid (\mathrm{ord}\ v\ i)_1 \in S\}$
of a left-part subset $S \subseteq L$ at an outer right vertex $v \in R$. -/
noncomputable def routedIndexSet (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (S : Finset L) (v : R) :
    Finset (Fin d₂) := by
  classical
  exact Finset.univ.filter (fun i ↦ (ord v i).1 ∈ S)

/-- Membership characterization for `BipartiteGraph.routedIndexSet`. -/
@[simp, grind =]
theorem mem_routedIndexSet {G : BipartiteGraph L R}
    {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}} {S : Finset L} {v : R} {i : Fin d₂} :
    i ∈ routedIndexSet G ord S v ↔ (ord v i).1 ∈ S := by
  classical
  simp [routedIndexSet]

/-- The active port subset of the empty set is empty. -/
@[simp]
theorem routedIndexSet_empty (G : BipartiteGraph L R)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}) (v : R) :
    routedIndexSet G ord ∅ v = ∅ := by
  ext i
  simp

/-- The number of active ports at $v \in R$ equals $|N_G(v) \cap S|$. -/
theorem card_routedIndexSet [Fintype L] [DecidableEq L]
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (S : Finset L) (v : R) :
    #(routedIndexSet G ord S v) = #(G.botNeighborFinset v ∩ S) := by
  refine Finset.card_bij (fun i _ ↦ (ord v i).1) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (ord v).injective (Subtype.ext h)) (fun u hu ↦ ?_)
  · rw [Finset.mem_inter, mem_botNeighborFinset]
    exact ⟨(ord v i).2, mem_routedIndexSet.mp hi⟩
  · rw [Finset.mem_inter, mem_botNeighborFinset] at hu
    refine ⟨(ord v).symm ⟨u, hu.1⟩, ?_, ?_⟩
    · rw [mem_routedIndexSet]
      simpa using hu.2
    · exact congrArg Subtype.val ((ord v).apply_symm_apply ⟨u, hu.1⟩)

/-- The active port subset $I_v(S)$ is nonempty if and only if $v \in N_G(S)$. -/
theorem routedIndexSet_nonempty_iff [Fintype R]
    {G : BipartiteGraph L R} {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}}
    {S : Finset L} {v : R} :
    (routedIndexSet G ord S v).Nonempty ↔ v ∈ G.rightNeighbors S := by
  rw [Finset.Nonempty, G.mem_rightNeighbors_iff S v]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨(ord v i).1, mem_routedIndexSet.mp hi, (ord v i).2⟩, ?_⟩
  rintro ⟨u, huS, hu⟩
  refine ⟨(ord v).symm ⟨u, hu⟩, ?_⟩
  rw [mem_routedIndexSet]
  simpa using huS

/-- If $v \notin N_G(S)$, then the active port subset $I_v(S)$ is empty. -/
theorem routedIndexSet_eq_empty_of_notMem_rightNeighbors [Fintype R]
    {G : BipartiteGraph L R} {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}}
    {S : Finset L} {v : R} (hv : v ∉ G.rightNeighbors S) :
    routedIndexSet G ord S v = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp (mt routedIndexSet_nonempty_iff.mp hv)

/-- For every $(v, v') \in R \times R'$, the local routing bijection restricts to a bijection
between $N_{G'}(v') \cap I_v(S)$ and $N_{G \circ_{\pi} G'}(v, v') \cap S$. -/
theorem card_botNeighborFinset_inter_routedProduct [Fintype L] [DecidableEq L]
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) (v : R) (v' : R') :
    #((G.routedProduct ord G').botNeighborFinset (v, v') ∩ S) =
      #(G'.botNeighborFinset v' ∩ routedIndexSet G ord S v) := by
  symm
  refine Finset.card_bij (fun i _ ↦ (ord v i).1) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (ord v).injective (Subtype.ext h)) (fun u hu ↦ ?_)
  · rw [Finset.mem_inter, mem_botNeighborFinset, mem_routedIndexSet] at hi
    rw [Finset.mem_inter, mem_botNeighborFinset, routedProduct_adj_apply]
    exact ⟨hi.1, hi.2⟩
  · rw [Finset.mem_inter, mem_botNeighborFinset, routedProduct_adj_iff] at hu
    obtain ⟨⟨hu_adj, hadj'⟩, huS⟩ := hu
    refine ⟨(ord v).symm ⟨u, hu_adj⟩, ?_, ?_⟩
    · rw [Finset.mem_inter, mem_botNeighborFinset, mem_routedIndexSet]
      refine ⟨hadj', ?_⟩
      simpa using huS
    · exact congrArg Subtype.val ((ord v).apply_symm_apply ⟨u, hu_adj⟩)

/-- Fiberwise characterization of set neighborhoods in `BipartiteGraph.routedProduct`. -/
theorem mem_rightNeighbors_routedProduct [Fintype R] [Fintype R']
    {G : BipartiteGraph L R} {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}}
    {G' : BipartiteGraph (Fin d₂) R'} {S : Finset L} {v : R} {v' : R'} :
    (v, v') ∈ (G.routedProduct ord G').rightNeighbors S ↔
      v' ∈ G'.rightNeighbors (routedIndexSet G ord S v) := by
  rw [(G.routedProduct ord G').mem_rightNeighbors_iff S (v, v'),
    G'.mem_rightNeighbors_iff (routedIndexSet G ord S v) v']
  refine ⟨?_, ?_⟩
  · rintro ⟨u, huS, hadj⟩
    obtain ⟨hu, hadj'⟩ := (routedProduct_adj_iff G ord G' u v v').mp hadj
    refine ⟨(ord v).symm ⟨u, hu⟩, ?_, hadj'⟩
    rw [mem_routedIndexSet]
    simpa using huS
  · rintro ⟨i, hiS, hadj'⟩
    exact ⟨(ord v i).1, mem_routedIndexSet.mp hiS,
      (routedProduct_adj_apply G ord G' v v' i).mpr hadj'⟩

/-- Fiberwise sum formula for the neighborhood size of $S \subseteq L$ in
`BipartiteGraph.routedProduct`. -/
theorem card_rightNeighbors_routedProduct [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) :
    #((G.routedProduct ord G').rightNeighbors S) =
      ∑ v ∈ G.rightNeighbors S, #(G'.rightNeighbors (routedIndexSet G ord S v)) := by
  classical
  have hset :
      (G.routedProduct ord G').rightNeighbors S =
        (G.rightNeighbors S).biUnion (fun v ↦
          (G'.rightNeighbors (routedIndexSet G ord S v)).map
            ⟨fun v' ↦ (v, v'), Prod.mk_right_injective v⟩) := by
    ext ⟨v, v'⟩
    simp only [mem_rightNeighbors_routedProduct, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    refine ⟨fun hv' ↦ ⟨v, ?_, v', hv', rfl, rfl⟩, ?_⟩
    · refine (routedIndexSet_nonempty_iff (ord := ord)).mp ?_
      obtain ⟨i, hiS, _⟩ := (G'.mem_rightNeighbors_iff _ v').mp hv'
      exact ⟨i, hiS⟩
    · rintro ⟨w, _, y, hy, rfl, rfl⟩
      exact hy
  rw [hset, card_biUnion_prod_fibers]

/-- Fiberwise characterization of unique neighbors in `BipartiteGraph.routedProduct`:
$(v, v') \in N_{\mathrm{uniq}}(S)$ in $G \circ_{\pi} G'$ if and only if
$v' \in N_{\mathrm{uniq}}(I_v(S))$ in $G'$. -/
theorem mem_uniqueNeighbors_routedProduct [Fintype R] [Fintype R']
    {G : BipartiteGraph L R} {ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v}}
    {G' : BipartiteGraph (Fin d₂) R'} {S : Finset L} {v : R} {v' : R'} :
    (v, v') ∈ (G.routedProduct ord G').uniqueNeighbors S ↔
      v' ∈ G'.uniqueNeighbors (routedIndexSet G ord S v) := by
  rw [(G.routedProduct ord G').mem_uniqueNeighbors_iff S (v, v'),
    G'.mem_uniqueNeighbors_iff (routedIndexSet G ord S v) v']
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huS, hadj⟩, huniq⟩
    obtain ⟨hu, hadj'⟩ := (routedProduct_adj_iff G ord G' u v v').mp hadj
    refine ⟨(ord v).symm ⟨u, hu⟩, ⟨?_, hadj'⟩, ?_⟩
    · rw [mem_routedIndexSet]
      simpa using huS
    · rintro j ⟨hjS, hadj_j'⟩
      have hu'_adj : (G.routedProduct ord G').Adj (ord v j).1 (v, v') :=
        (routedProduct_adj_apply G ord G' v v' j).mpr hadj_j'
      have hu'_eq : (ord v j).1 = u := huniq (ord v j).1 ⟨mem_routedIndexSet.mp hjS, hu'_adj⟩
      exact (ord v).injective ((Subtype.ext hu'_eq).trans ((ord v).apply_symm_apply ⟨u, hu⟩).symm)
  · rintro ⟨i, ⟨hiS, hadj'⟩, huniq⟩
    refine ⟨(ord v i).1, ⟨mem_routedIndexSet.mp hiS, ?_⟩, ?_⟩
    · exact (routedProduct_adj_apply G ord G' v v' i).mpr hadj'
    · rintro u' ⟨hu'S, hadj_u'⟩
      obtain ⟨hu', hadj_u''⟩ := (routedProduct_adj_iff G ord G' u' v v').mp hadj_u'
      have hjS : (ord v).symm ⟨u', hu'⟩ ∈ routedIndexSet G ord S v := by
        rw [mem_routedIndexSet]
        simpa using hu'S
      have hj_eq : (ord v).symm ⟨u', hu'⟩ = i := huniq _ ⟨hjS, hadj_u''⟩
      have hsub : (⟨u', hu'⟩ : {u : L // G.Adj u v}) = ord v i := by
        rw [← hj_eq, Equiv.apply_symm_apply]
      exact congrArg Subtype.val hsub

/-- Fiberwise sum formula for the unique-neighbor count of $S \subseteq L$ in
`BipartiteGraph.routedProduct` over $v \in N_G(S)$. -/
theorem card_uniqueNeighbors_routedProduct [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) :
    #((G.routedProduct ord G').uniqueNeighbors S) =
      ∑ v ∈ G.rightNeighbors S, #(G'.uniqueNeighbors (routedIndexSet G ord S v)) := by
  classical
  have hset :
      (G.routedProduct ord G').uniqueNeighbors S =
        (G.rightNeighbors S).biUnion (fun v ↦
          (G'.uniqueNeighbors (routedIndexSet G ord S v)).map
            ⟨fun v' ↦ (v, v'), Prod.mk_right_injective v⟩) := by
    ext ⟨v, v'⟩
    simp only [mem_uniqueNeighbors_routedProduct, Finset.mem_biUnion, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.mk.injEq]
    refine ⟨fun hv' ↦ ⟨v, ?_, v', hv', rfl, rfl⟩, ?_⟩
    · refine (routedIndexSet_nonempty_iff (ord := ord)).mp ?_
      obtain ⟨i, ⟨hiS, _⟩, _⟩ := (G'.mem_uniqueNeighbors_iff _ v').mp hv'
      exact ⟨i, hiS⟩
    · rintro ⟨w, _, y, hy, rfl, rfl⟩
      exact hy
  rw [hset, card_biUnion_prod_fibers]

/-- Fiberwise sum formula for the unique-neighbor count of $S \subseteq L$ in
`BipartiteGraph.routedProduct` over all outer right vertices $v \in R$. -/
theorem card_uniqueNeighbors_routedProduct_univ [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) :
    #((G.routedProduct ord G').uniqueNeighbors S) =
      ∑ v : R, #(G'.uniqueNeighbors (routedIndexSet G ord S v)) := by
  rw [card_uniqueNeighbors_routedProduct]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [routedIndexSet_eq_empty_of_notMem_rightNeighbors hv, uniqueNeighbors_empty,
    Finset.card_empty]

/-- Lower bound on the unique-neighbor count in `BipartiteGraph.routedProduct` by restricting the
fiber sum to any subset $B \subseteq N_G(S)$. -/
theorem card_uniqueNeighbors_routedProduct_subset_le [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) {B : Finset R}
    (hB : B ⊆ G.rightNeighbors S) :
    ∑ v ∈ B, #(G'.uniqueNeighbors (routedIndexSet G ord S v)) ≤
      #((G.routedProduct ord G').uniqueNeighbors S) := by
  rw [card_uniqueNeighbors_routedProduct]
  exact Finset.sum_le_sum_of_subset hB

/-- Lower bound on the unique-neighbor count in `BipartiteGraph.routedProduct` by restricting the
fiber sum to outer neighbors satisfying a predicate $P$. -/
theorem card_uniqueNeighbors_routedProduct_filter_le [Fintype R] [Fintype R']
    (G : BipartiteGraph L R) (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    (G' : BipartiteGraph (Fin d₂) R') (S : Finset L) (P : R → Prop) [DecidablePred P] :
    ∑ v ∈ (G.rightNeighbors S).filter P,
        #(G'.uniqueNeighbors (routedIndexSet G ord S v)) ≤
      #((G.routedProduct ord G').uniqueNeighbors S) :=
  card_uniqueNeighbors_routedProduct_subset_le G ord G' S (Finset.filter_subset P _)

/-- Markov-averaging amplification of combinatorial expansion to strong unique-neighbor expansion
via `BipartiteGraph.routedProduct`: routing a $(d_1, \delta, \alpha)$-combinatorial expander $G$
with local orderings $\mathrm{ord}$ into a $(d', \delta', \alpha')$-strong unique-neighbor expander
$G'$ ($\alpha' \ge 0$, $\delta' > 0$, $d_2 > 0$) yields a
$(d_1 d', \delta, \alpha' (\alpha - 1 / (\delta' d_2)))$-strong unique-neighbor expander. -/
theorem IsCombinatorialExpander.routedProduct_isStrongUniqueNeighborExpander
    [Fintype L] [Fintype R] [Fintype R'] {d₁ d' : ℕ} {δ α δ' α' : ℝ}
    {G : BipartiteGraph L R} (hcomb : G.IsCombinatorialExpander d₁ δ α)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'}
    (hG' : G'.IsStrongUniqueNeighborExpander d' δ' α') (hα' : 0 ≤ α')
    (hδ' : 0 < δ') (hd₂ : 0 < d₂) :
    (G.routedProduct ord G').IsStrongUniqueNeighborExpander
      (d₁ * d') δ (α' * (α - 1 / (δ' * (d₂ : ℝ)))) := by
  classical
  refine ⟨hcomb.isLeftRegular.routedProduct ord hG'.isLeftRegular, fun S hSne hSlt ↦ ?_⟩
  let bad : Finset R :=
    (G.rightNeighbors S).filter (fun v ↦ δ' * (d₂ : ℝ) ≤ (#(routedIndexSet G ord S v) : ℝ))
  let good : Finset R :=
    (G.rightNeighbors S).filter (fun v ↦ (#(routedIndexSet G ord S v) : ℝ) < δ' * (d₂ : ℝ))
  have hdisj : Disjoint bad good := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    linarith
  have hunion : bad ∪ good = G.rightNeighbors S := by
    ext v
    simp only [bad, good, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases lt_or_ge (#(routedIndexSet G ord S v) : ℝ) (δ' * (d₂ : ℝ)) with hlt | hge
      · exact Or.inr ⟨hv, hlt⟩
      · exact Or.inl ⟨hv, hge⟩
  have hcard_sum : (#bad : ℝ) + (#good : ℝ) = (#(G.rightNeighbors S) : ℝ) := by
    have hnat : #bad + #good = #(G.rightNeighbors S) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hnat
  have hδd₂_pos : 0 < δ' * (d₂ : ℝ) := mul_pos hδ' (Nat.cast_pos.mpr hd₂)
  have hbad_sum :
      (#bad : ℝ) * (δ' * (d₂ : ℝ)) ≤
        ∑ v ∈ G.rightNeighbors S, (#(routedIndexSet G ord S v) : ℝ) := by
    calc
      (#bad : ℝ) * (δ' * (d₂ : ℝ))
          = ∑ _v ∈ bad, (δ' * (d₂ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ bad, (#(routedIndexSet G ord S v) : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ ≤ ∑ v ∈ G.rightNeighbors S, (#(routedIndexSet G ord S v) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Nat.cast_nonneg _)
  have htotal_sum :
      ∑ v ∈ G.rightNeighbors S, (#(routedIndexSet G ord S v) : ℝ) = (d₁ : ℝ) * (#S : ℝ) := by
    have h1 :
        ∑ v ∈ G.rightNeighbors S, #(routedIndexSet G ord S v) =
          ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) :=
      Finset.sum_congr rfl fun v _ ↦ card_routedIndexSet G ord S v
    have h2 := h1.trans (hcomb.isLeftRegular.sum_card_botNeighborFinset_inter_eq S)
    exact_mod_cast h2
  have hbad_le : (#bad : ℝ) ≤ (d₁ : ℝ) * (#S : ℝ) / (δ' * (d₂ : ℝ)) := by
    rw [le_div_iff₀ hδd₂_pos]
    exact hbad_sum.trans_eq htotal_sum
  have hgood_ge :
      (α - 1 / (δ' * (d₂ : ℝ))) * (d₁ : ℝ) * (#S : ℝ) ≤ (#good : ℝ) := by
    have hnb : α * (d₁ : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) :=
      hcomb.le_card_rightNeighbors hSne hSlt
    have halg :
        (α - 1 / (δ' * (d₂ : ℝ))) * (d₁ : ℝ) * (#S : ℝ) =
          α * (d₁ : ℝ) * (#S : ℝ) - (d₁ : ℝ) * (#S : ℝ) / (δ' * (d₂ : ℝ)) := by
      ring
    linarith
  have hfib :
      ∀ v ∈ good,
        α' * (d' : ℝ) ≤ (#(G'.uniqueNeighbors (routedIndexSet G ord S v)) : ℝ) := by
    intro v hv
    have hvN : v ∈ G.rightNeighbors S := (Finset.mem_filter.mp hv).1
    have hv_lt : (#(routedIndexSet G ord S v) : ℝ) < δ' * (d₂ : ℝ) :=
      (Finset.mem_filter.mp hv).2
    let I := routedIndexSet G ord S v
    have hIne : I.Nonempty := (routedIndexSet_nonempty_iff (ord := ord)).mpr hvN
    have hIlt : (#I : ℝ) < δ' * (Fintype.card (Fin d₂) : ℝ) := by
      simpa [Fintype.card_fin] using hv_lt
    have hIone : (1 : ℝ) ≤ (#I : ℝ) := Nat.one_le_cast.mpr hIne.card_pos
    have hα'd'_nn : 0 ≤ α' * (d' : ℝ) := by positivity
    calc
      α' * (d' : ℝ) = (α' * (d' : ℝ)) * 1 := by ring
      _ ≤ (α' * (d' : ℝ)) * (#I : ℝ) := mul_le_mul_of_nonneg_left hIone hα'd'_nn
      _ = α' * (d' : ℝ) * (#I : ℝ) := by ring
      _ ≤ (#(G'.uniqueNeighbors I) : ℝ) := hG'.le_card_uniqueNeighbors hIne hIlt
  have hsum_good :
      (#good : ℝ) * (α' * (d' : ℝ)) ≤
        (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
    have hsub :
        ((∑ v ∈ good, #(G'.uniqueNeighbors (routedIndexSet G ord S v)) : ℕ) : ℝ) ≤
          (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := by
      exact_mod_cast card_uniqueNeighbors_routedProduct_filter_le G ord G' S
        (fun v ↦ (#(routedIndexSet G ord S v) : ℝ) < δ' * (d₂ : ℝ))
    have hcast :
        (∑ v ∈ good, (#(G'.uniqueNeighbors (routedIndexSet G ord S v)) : ℝ)) =
          ((∑ v ∈ good, #(G'.uniqueNeighbors (routedIndexSet G ord S v)) : ℕ) : ℝ) := by
      push_cast
      rfl
    calc
      (#good : ℝ) * (α' * (d' : ℝ))
          = ∑ _v ∈ good, (α' * (d' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ good, (#(G'.uniqueNeighbors (routedIndexSet G ord S v)) : ℝ) :=
            Finset.sum_le_sum hfib
      _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := hcast ▸ hsub
  have hα'd'_nn : 0 ≤ α' * (d' : ℝ) := by positivity
  calc
    α' * (α - 1 / (δ' * (d₂ : ℝ))) * ((d₁ * d' : ℕ) : ℝ) * (#S : ℝ)
        = ((α - 1 / (δ' * (d₂ : ℝ))) * (d₁ : ℝ) * (#S : ℝ)) * (α' * (d' : ℝ)) := by
          rw [Nat.cast_mul]
          ring
    _ ≤ (#good : ℝ) * (α' * (d' : ℝ)) := mul_le_mul_of_nonneg_right hgood_ge hα'd'_nn
    _ ≤ (#((G.routedProduct ord G').uniqueNeighbors S) : ℝ) := hsum_good

/-- Amplification corollary: when $\alpha \delta' d_2 > 1$, $\alpha' > 0$, $d_1 > 0$, and
$d' > 0$, the routed product in
`IsCombinatorialExpander.routedProduct_isStrongUniqueNeighborExpander`
is a $(d_1 d', \delta)$-weak unique-neighbor expander. -/
theorem IsCombinatorialExpander.routedProduct_isWeakUniqueNeighborExpander
    [Fintype L] [Fintype R] [Fintype R'] {d₁ d' : ℕ} {δ α δ' α' : ℝ}
    {G : BipartiteGraph L R} (hcomb : G.IsCombinatorialExpander d₁ δ α)
    (ord : ∀ v : R, Fin d₂ ≃ {u : L // G.Adj u v})
    {G' : BipartiteGraph (Fin d₂) R'}
    (hG' : G'.IsStrongUniqueNeighborExpander d' δ' α')
    (hd₁ : 0 < d₁) (hd' : 0 < d') (hα' : 0 < α') (hδ' : 0 < δ') (hd₂ : 0 < d₂)
    (hamp : 1 < α * δ' * (d₂ : ℝ)) :
    (G.routedProduct ord G').IsWeakUniqueNeighborExpander (d₁ * d') δ := by
  have hstrong :=
    hcomb.routedProduct_isStrongUniqueNeighborExpander ord hG' hα'.le hδ' hd₂
  have hδd₂_pos : 0 < δ' * (d₂ : ℝ) := mul_pos hδ' (Nat.cast_pos.mpr hd₂)
  have hpos_coeff : 0 < α' * (α - 1 / (δ' * (d₂ : ℝ))) := by
    have hlt : 1 / (δ' * (d₂ : ℝ)) < α := by
      rw [div_lt_iff₀ hδd₂_pos]
      simpa [mul_assoc] using hamp
    exact mul_pos hα' (sub_pos.mpr hlt)
  exact hstrong.isWeakUniqueNeighborExpander hpos_coeff (Nat.mul_pos hd₁ hd')

end UniqueNeighborFibers

/-! ### 4. Concrete Examples -/

section Examples

/-- Canonical local right-neighbor ordering on $K_{2, 2}$ (`completeGraph (Fin 2) (Fin 2)`). -/
@[expose] def completeGraphTwoRouting :
    ∀ v : Fin 2, Fin 2 ≃ {u : Fin 2 // (completeGraph (Fin 2) (Fin 2)).Adj u v} :=
  fun _ ↦
    { toFun := fun i ↦ ⟨i, trivial⟩
      invFun := fun u ↦ u.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

@[simp]
theorem completeGraphTwoRouting_apply_val (v i : Fin 2) :
    (completeGraphTwoRouting v i).1 = i := rfl

private lemma completeGraph_two_two_isBiregular :
    (completeGraph (Fin 2) (Fin 2)).IsBiregular 2 2 := by
  rw [isBiregular_iff_degrees]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [leftDegree_def, show (completeGraph (Fin 2) (Fin 2)).topNeighborFinset u = Finset.univ by
      ext; simp, Finset.card_univ, Fintype.card_fin]
  · rw [rightDegree_def, show (completeGraph (Fin 2) (Fin 2)).botNeighborFinset v = Finset.univ by
      ext; simp, Finset.card_univ, Fintype.card_fin]

private lemma matching_two_isBiregular : (matching 2).IsBiregular 1 1 := by
  rw [isBiregular_iff]
  refine ⟨matching_two_isStrongUniqueNeighborExpander.isLeftRegular, ?_⟩
  rw [isRightRegular_iff_rightDegree]
  intro v
  rw [rightDegree_def, show (matching 2).botNeighborFinset v = {v} by ext; simp,
    Finset.card_singleton]

private lemma completeGraph_three_one_isBiregular :
    (completeGraph (Fin 3) (Fin 1)).IsBiregular 1 3 := by
  rw [isBiregular_iff_degrees]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · rw [leftDegree_def, show (completeGraph (Fin 3) (Fin 1)).topNeighborFinset u = Finset.univ by
      ext w; fin_cases w; simp, Finset.card_univ, Fintype.card_fin]
  · rw [rightDegree_def, show (completeGraph (Fin 3) (Fin 1)).botNeighborFinset v = Finset.univ by
      ext; simp, Finset.card_univ, Fintype.card_fin]

private lemma top_fin_four_isRegularOfDegree :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 4))

private lemma top_fin_four_card_edgeSet :
    Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet = 6 := by
  have h := top_fin_four_isRegularOfDegree.two_mul_card_edgeSet
  simp only [Fintype.card_fin] at h
  omega

/-- The routed product $K_{2, 2} \circ_{\pi} 2 K_2$ is $2$-left-regular. -/
theorem routedProduct_completeGraph_two_matching_two_isLeftRegular :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (matching 2)).IsLeftRegular 2 := by
  simpa using completeGraph_two_two_isBiregular.isLeftRegular.routedProduct
    completeGraphTwoRouting matching_two_isStrongUniqueNeighborExpander.isLeftRegular

/-- The routed product $K_{2, 2} \circ_{\pi} 2 K_2$ is $(2, 1)$-biregular. -/
theorem routedProduct_completeGraph_two_matching_two_isBiregular :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (matching 2)).IsBiregular 2 1 := by
  simpa using completeGraph_two_two_isBiregular.routedProduct
    completeGraphTwoRouting matching_two_isBiregular

/-- The routed product $K_{2, 2} \circ_{\pi} 2 K_2$ is $2$-unbalanced. -/
theorem routedProduct_completeGraph_two_matching_two_isUnbalanced :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (matching 2)).IsUnbalanced 2 := by
  have hm : (matching 2).IsUnbalanced 1 := by rw [isUnbalanced_iff]; simp
  simpa using IsUnbalanced.routedProduct completeGraph_two_two_isBiregular
    completeGraphTwoRouting hm

/-- For every $\delta \in \mathbb{R}$ (in particular $\delta = 1$), the routed product
$K_{2, 2} \circ_{\pi} 2 K_2$ is a $(2, \delta, 1)$-strong unique-neighbor expander. -/
theorem routedProduct_completeGraph_two_matching_two_isStrongUniqueNeighborExpander (δ : ℝ) :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (matching 2)).IsStrongUniqueNeighborExpander 2 δ 1 := by
  refine ⟨routedProduct_completeGraph_two_matching_two_isLeftRegular, fun S hSne _ ↦ ?_⟩
  have hnb : (completeGraph (Fin 2) (Fin 2)).rightNeighbors S = Finset.univ := by
    ext v
    simp only [mem_rightNeighbors_iff, completeGraph_adj, and_true, Finset.mem_univ, iff_true]
    exact hSne
  have hidx : ∀ v : Fin 2,
      routedIndexSet (completeGraph (Fin 2) (Fin 2)) completeGraphTwoRouting S v = S := by
    intro v; ext i; simp
  have hm_uniq : (matching 2).uniqueNeighbors S = S := by
    ext v; simp only [mem_uniqueNeighbors_iff, matching_adj]
    exact ⟨fun ⟨u, ⟨huS, huv⟩, _⟩ ↦ huv ▸ huS, fun hvS ↦ ⟨v, ⟨hvS, rfl⟩, fun _ ⟨_, huv⟩ ↦ huv⟩⟩
  rw [card_uniqueNeighbors_routedProduct, hnb]
  simp_rw [hidx, hm_uniq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  push_cast
  linarith

/-- The routed product $K_{2, 2} \circ_{\pi} K_{2, 1}$ is $(2, 2)$-biregular. -/
theorem routedProduct_completeGraph_two_one_isBiregular :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (completeGraph (Fin 2) (Fin 1))).IsBiregular 2 2 := by
  simpa using completeGraph_two_two_isBiregular.routedProduct
    completeGraphTwoRouting completeGraph_two_one_isBiregular

/-- The routed product $K_{2, 2} \circ_{\pi} K_{2, 1}$ is $1$-unbalanced. -/
theorem routedProduct_completeGraph_two_one_isUnbalanced :
    ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (completeGraph (Fin 2) (Fin 1))).IsUnbalanced 1 := by
  have h := IsUnbalanced.routedProduct completeGraph_two_two_isBiregular
    completeGraphTwoRouting completeGraph_two_one_isUnbalanced
  rwa [show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num] at h

/-- When the inner graph $K_{2, 1}$ fails weak unique-neighbor expansion, the routed product
$K_{2, 2} \circ_{\pi} K_{2, 1}$ is $(2, 2)$-biregular and $1$-unbalanced yet fails to be a
$(2, 2)$-weak unique-neighbor expander. -/
theorem routedProduct_completeGraph_two_one_not_isWeakUniqueNeighborExpander :
    ¬ ((completeGraph (Fin 2) (Fin 2)).routedProduct completeGraphTwoRouting
      (completeGraph (Fin 2) (Fin 1))).IsWeakUniqueNeighborExpander 2 2 := by
  intro h
  obtain ⟨⟨v, v'⟩, hv⟩ := h.nonempty_uniqueNeighbors Finset.univ_nonempty (by simp)
  have hv' := mem_uniqueNeighbors_routedProduct.mp hv
  have hidx :
      routedIndexSet (completeGraph (Fin 2) (Fin 2)) completeGraphTwoRouting Finset.univ v =
        Finset.univ := by ext i; simp
  rw [hidx] at hv'
  obtain ⟨u, _, huniq⟩ := ((completeGraph (Fin 2) (Fin 1)).mem_uniqueNeighbors_iff _ v').mp hv'
  exact absurd ((huniq 0 ⟨Finset.mem_univ 0, completeGraph_adj 0 v'⟩).trans
    (huniq 1 ⟨Finset.mem_univ 1, completeGraph_adj 1 v'⟩).symm) (by decide)

/-- For any local right-neighbor ordering $\pi$ on $I(K_4)$, the routed product
$I(K_4) \circ_{\pi} K_{3, 1}$ is $(2, 3)$-biregular. -/
theorem routedProduct_incidence_fin_four_isBiregular
    (ord : ∀ v : Fin 4,
      Fin 3 ≃ {e : (⊤ : SimpleGraph (Fin 4)).edgeSet //
        (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.Adj e v}) :
    ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
      (completeGraph (Fin 3) (Fin 1))).IsBiregular 2 3 := by
  simpa using top_fin_four_isRegularOfDegree.edgeVertexIncidenceGraph_isBiregular.routedProduct
    ord completeGraph_three_one_isBiregular

/-- For any local right-neighbor ordering $\pi$ on $I(K_4)$, the routed product
$I(K_4) \circ_{\pi} K_{3, 1}$ is $(2 / 3)$-unbalanced. -/
theorem routedProduct_incidence_fin_four_isUnbalanced
    (ord : ∀ v : Fin 4,
      Fin 3 ≃ {e : (⊤ : SimpleGraph (Fin 4)).edgeSet //
        (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.Adj e v}) :
    ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
      (completeGraph (Fin 3) (Fin 1))).IsUnbalanced (2 / 3) := by
  have hK31 : (completeGraph (Fin 3) (Fin 1)).IsUnbalanced (1 / 3) :=
    completeGraph_three_one_isBiregular.isUnbalanced_of_mul_le (by omega) (by norm_num)
  have h := IsUnbalanced.routedProduct
    top_fin_four_isRegularOfDegree.edgeVertexIncidenceGraph_isBiregular ord hK31
  rwa [show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] at h

/-- For any local right-neighbor ordering $\pi$ on $I(K_4)$, the routed product
$I(K_4) \circ_{\pi} K_{3, 1}$ is a $(2, 1/3, 1)$-strong unique-neighbor expander. -/
theorem routedProduct_incidence_fin_four_isStrongUniqueNeighborExpander
    (ord : ∀ v : Fin 4,
      Fin 3 ≃ {e : (⊤ : SimpleGraph (Fin 4)).edgeSet //
        (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.Adj e v}) :
    ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
      (completeGraph (Fin 3) (Fin 1))).IsStrongUniqueNeighborExpander 2 (1 / 3) 1 := by
  classical
  refine ⟨(routedProduct_incidence_fin_four_isBiregular ord).isLeftRegular, fun S hSne hS ↦ ?_⟩
  have hS1 : #S = 1 := by
    rw [top_fin_four_card_edgeSet] at hS
    norm_num at hS
    have hpos : 0 < #S := hSne.card_pos
    omega
  obtain ⟨⟨e', he'⟩, rfl⟩ := Finset.card_eq_one.mp hS1
  induction e' using Sym2.inductionOn with
  | _ x y =>
    let G₀ := (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph
    let e₀ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(x, y), he'⟩
    have hxy : x ≠ y := (⊤ : SimpleGraph (Fin 4)).ne_of_adj he'
    have hmem_v : ∀ v ∈ ({x, y} : Finset (Fin 4)), G₀.Adj e₀ v := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [G₀, e₀, Sym2.mem_iff]
    have hsub : ({x, y} : Finset (Fin 4)) ⊆ G₀.rightNeighbors {e₀} := fun v hv ↦
      (G₀.mem_rightNeighbors_iff {e₀} v).mpr ⟨e₀, Finset.mem_singleton_self e₀, hmem_v v hv⟩
    have hfib : ∀ v ∈ ({x, y} : Finset (Fin 4)),
        #((completeGraph (Fin 3) (Fin 1)).uniqueNeighbors (routedIndexSet G₀ ord {e₀} v)) = 1 := by
      intro v hv
      have hcard_idx : #(routedIndexSet G₀ ord {e₀} v) = 1 := by
        rw [card_routedIndexSet]
        have hinter : G₀.botNeighborFinset v ∩ {e₀} = {e₀} := by
          ext e
          simp only [Finset.mem_inter, mem_botNeighborFinset, Finset.mem_singleton,
            and_iff_right_iff_imp]
          rintro rfl
          exact hmem_v v hv
        rw [hinter, Finset.card_singleton]
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard_idx
      have hset : (completeGraph (Fin 3) (Fin 1)).uniqueNeighbors {i₀} = Finset.univ := by
        ext w
        simp only [mem_uniqueNeighbors_iff, Finset.mem_singleton, completeGraph_adj, and_true,
          Finset.mem_univ, iff_true]
        exact ⟨i₀, rfl, fun _ h ↦ h⟩
      rw [hi₀, hset, Finset.card_univ, Fintype.card_fin]
    have hle : 2 ≤ #((G₀.routedProduct ord (completeGraph (Fin 3) (Fin 1))).uniqueNeighbors
        {e₀}) := by
      calc
        2 = ∑ _ ∈ ({x, y} : Finset (Fin 4)), 1 := by
          rw [Finset.sum_const, Finset.card_pair hxy, smul_eq_mul, mul_one]
        _ = ∑ v ∈ ({x, y} : Finset (Fin 4)),
            #((completeGraph (Fin 3) (Fin 1)).uniqueNeighbors
              (routedIndexSet G₀ ord {e₀} v)) := (Finset.sum_congr rfl hfib).symm
        _ ≤ #((G₀.routedProduct ord (completeGraph (Fin 3) (Fin 1))).uniqueNeighbors
            {e₀}) := card_uniqueNeighbors_routedProduct_subset_le G₀ ord _ {e₀} hsub
    simpa using (Nat.cast_le (α := ℝ)).mpr hle

/-- For any local right-neighbor ordering $\pi$ on $I(K_4)$, a triangle in $K_4$ shows that
the routed product $I(K_4) \circ_{\pi} K_{3, 1}$ fails to be a $(2, 2/3)$-weak unique-neighbor
expander. -/
theorem routedProduct_incidence_fin_four_not_isWeakUniqueNeighborExpander
    (ord : ∀ v : Fin 4,
      Fin 3 ≃ {e : (⊤ : SimpleGraph (Fin 4)).edgeSet //
        (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.Adj e v}) :
    ¬ ((⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph.routedProduct ord
      (completeGraph (Fin 3) (Fin 1))).IsWeakUniqueNeighborExpander 2 (2 / 3) := by
  classical
  intro h
  let G₀ := (⊤ : SimpleGraph (Fin 4)).edgeVertexIncidenceGraph
  let e₀₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 1), by decide⟩
  let e₁₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(1, 2), by decide⟩
  let e₀₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(0, 2), by decide⟩
  have h01_12 : e₀₁ ≠ e₁₂ := by decide
  have h01_02 : e₀₁ ≠ e₀₂ := by decide
  have h12_02 : e₁₂ ≠ e₀₂ := by decide
  let S : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet := {e₀₁, e₁₂, e₀₂}
  have hS_card : #S = 3 := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, h01_12, h01_02, h12_02, or_self,
      not_false_eq_true, Finset.card_insert_of_notMem, Finset.card_singleton]
  have hSlt : (#S : ℝ) < (2 / 3) * (Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeSet : ℝ) := by
    rw [hS_card, top_fin_four_card_edgeSet]; norm_num
  obtain ⟨⟨v, v'⟩, hv⟩ := h.nonempty_uniqueNeighbors (Finset.card_pos.mp (by omega)) hSlt
  have hcard_idx : #(G₀.botNeighborFinset v ∩ S) = 1 := by
    rw [← card_routedIndexSet G₀ ord]
    have h1 := mem_uniqueNeighbors_iff_card.mp (mem_uniqueNeighbors_routedProduct.mp hv)
    have hinter :
        (completeGraph (Fin 3) (Fin 1)).botNeighborFinset v' ∩ routedIndexSet G₀ ord S v =
          routedIndexSet G₀ ord S v := by ext i; simp
    rwa [hinter] at h1
  have hpair_le : ∀ {a b : (⊤ : SimpleGraph (Fin 4)).edgeSet}, a ≠ b →
      a ∈ G₀.botNeighborFinset v ∩ S → b ∈ G₀.botNeighborFinset v ∩ S → False := by
    intro a b hab ha hb
    have hsub : ({a, b} : Finset _) ⊆ G₀.botNeighborFinset v ∩ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ #(G₀.botNeighborFinset v ∩ S) := by
      simpa [Finset.card_pair hab] using Finset.card_le_card hsub
    omega
  fin_cases v
  · exact hpair_le h01_02 (by simp [G₀, S, e₀₁, Sym2.mem_iff]) (by simp [G₀, S, e₀₂, Sym2.mem_iff])
  · exact hpair_le h01_12 (by simp [G₀, S, e₀₁, Sym2.mem_iff]) (by simp [G₀, S, e₁₂, Sym2.mem_iff])
  · exact hpair_le h12_02 (by simp [G₀, S, e₁₂, Sym2.mem_iff]) (by simp [G₀, S, e₀₂, Sym2.mem_iff])
  · dsimp only at hcard_idx
    have hemp : G₀.botNeighborFinset ⟨3, by decide⟩ ∩ S = ∅ := by
      ext e
      simp only [G₀, Finset.mem_inter, mem_botNeighborFinset,
        SimpleGraph.edgeVertexIncidenceGraph_adj, S, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hmem (rfl | rfl | rfl) <;> simp [e₀₁, e₁₂, e₀₂, Sym2.mem_iff] at hmem
    rw [hemp, Finset.card_empty] at hcard_idx
    omega

end Examples

end BipartiteGraph

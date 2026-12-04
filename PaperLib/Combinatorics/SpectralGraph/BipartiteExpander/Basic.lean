module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Combinatorial and Unique-Neighbor Expanders

Foundational theory of finite bipartite vertex neighborhoods, degrees, left-regularity,
right-regularity, biregularity, unbalancedness, set and unique neighborhoods, double-counting
inequalities, combinatorial and unique-neighbor expanders, and the edge-vertex incidence bipartite
graph of a simple graph, developed under standard Lean axioms on `BipartiteGraph` (extending
`BipartiteGraph.rightNeighbors`, `BipartiteGraph.uniqueNeighbors`, `BipartiteGraph.IsLeftRegular`,
`BipartiteGraph.IsRightRegular`, `BipartiteGraph.IsVertexExpander`, and
`BipartiteGraph.IsUniqueNeighborExpander`).

## Main declarations

- **Finite neighborhoods and degrees**: `BipartiteGraph.topNeighborFinset`,
  `BipartiteGraph.botNeighborFinset`, `BipartiteGraph.mem_topNeighborFinset`,
  `BipartiteGraph.mem_botNeighborFinset`, `BipartiteGraph.leftDegree`,
  `BipartiteGraph.rightDegree`, `BipartiteGraph.leftDegree_def`,
  `BipartiteGraph.rightDegree_def`, `BipartiteGraph.sum_leftDegree_eq_sum_rightDegree`,
  `BipartiteGraph.Iso.leftDegree_eq`, `BipartiteGraph.Iso.rightDegree_eq`.
- **Regularity and unbalancedness**: `BipartiteGraph.isLeftRegular_iff_leftDegree`,
  `BipartiteGraph.IsLeftRegular.leftDegree_eq`, `BipartiteGraph.Iso.isLeftRegular_iff`,
  `BipartiteGraph.isRightRegular_iff_rightDegree`, `BipartiteGraph.IsRightRegular.rightDegree_eq`,
  `BipartiteGraph.Iso.isRightRegular_iff`, `BipartiteGraph.IsBiregular`,
  `BipartiteGraph.isBiregular_def`, `BipartiteGraph.isBiregular_iff`,
  `BipartiteGraph.isBiregular_iff_degrees`, `BipartiteGraph.IsBiregular.isLeftRegular`,
  `BipartiteGraph.IsBiregular.isRightRegular`, `BipartiteGraph.IsBiregular.leftDegree_eq`,
  `BipartiteGraph.IsBiregular.rightDegree_eq`,
  `BipartiteGraph.IsBiregular.mul_card_left_eq_mul_card_right`,
  `BipartiteGraph.Iso.isBiregular_iff`, `BipartiteGraph.IsUnbalanced`,
  `BipartiteGraph.isUnbalanced_def`, `BipartiteGraph.isUnbalanced_iff`,
  `BipartiteGraph.IsUnbalanced.mono`, `BipartiteGraph.IsBiregular.isUnbalanced_of_mul_le`,
  `BipartiteGraph.Iso.isUnbalanced_iff`.
- **Set neighborhoods, unique neighborhoods, and double counting**:
  `BipartiteGraph.rightNeighbors_empty`, `BipartiteGraph.rightNeighbors_singleton`,
  `BipartiteGraph.rightNeighbors_mono`, `BipartiteGraph.rightNeighbors_subset_of_forall`,
  `BipartiteGraph.botNeighborFinset_inter_nonempty_iff`,
  `BipartiteGraph.one_le_card_botNeighborFinset_inter`,
  `BipartiteGraph.sum_card_botNeighborFinset_inter`,
  `BipartiteGraph.IsLeftRegular.sum_card_botNeighborFinset_inter_eq`,
  `BipartiteGraph.IsBiregular.mul_card_le_mul_card_rightNeighbors`,
  `BipartiteGraph.mem_uniqueNeighbors_iff_card`, `BipartiteGraph.uniqueNeighbors_empty`,
  `BipartiteGraph.two_mul_card_rightNeighbors_le`,
  `BipartiteGraph.IsLeftRegular.two_mul_card_rightNeighbors_le`,
  `BipartiteGraph.Iso.card_rightNeighbors_map`,
  `BipartiteGraph.Iso.card_uniqueNeighbors_map`.
- **Combinatorial and unique-neighbor expanders**: `BipartiteGraph.IsCombinatorialExpander`,
  `BipartiteGraph.isCombinatorialExpander_def`, `BipartiteGraph.isCombinatorialExpander_iff`,
  `BipartiteGraph.IsCombinatorialExpander.isLeftRegular`,
  `BipartiteGraph.IsCombinatorialExpander.le_card_rightNeighbors`,
  `BipartiteGraph.IsCombinatorialExpander.le_card_rightNeighbors_of_lt`,
  `BipartiteGraph.IsCombinatorialExpander.mono_delta`,
  `BipartiteGraph.IsCombinatorialExpander.mono_alpha`,
  `BipartiteGraph.Iso.isCombinatorialExpander_iff`,
  `BipartiteGraph.IsVertexExpander.isCombinatorialExpander`,
  `BipartiteGraph.IsCombinatorialExpander.isVertexExpander`,
  `BipartiteGraph.IsWeakUniqueNeighborExpander`,
  `BipartiteGraph.isWeakUniqueNeighborExpander_def`,
  `BipartiteGraph.isWeakUniqueNeighborExpander_iff`,
  `BipartiteGraph.IsWeakUniqueNeighborExpander.isLeftRegular`,
  `BipartiteGraph.IsWeakUniqueNeighborExpander.nonempty_uniqueNeighbors`,
  `BipartiteGraph.IsWeakUniqueNeighborExpander.card_uniqueNeighbors_pos`,
  `BipartiteGraph.IsWeakUniqueNeighborExpander.mono`,
  `BipartiteGraph.Iso.isWeakUniqueNeighborExpander_iff`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander`,
  `BipartiteGraph.isStrongUniqueNeighborExpander_def`,
  `BipartiteGraph.isStrongUniqueNeighborExpander_iff`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.isLeftRegular`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.le_card_uniqueNeighbors`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.le_card_uniqueNeighbors_of_lt`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.isCombinatorialExpander`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.isWeakUniqueNeighborExpander`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.isUniqueNeighborExpander_of_lt`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.mono_delta`,
  `BipartiteGraph.IsStrongUniqueNeighborExpander.mono_alpha`,
  `BipartiteGraph.Iso.isStrongUniqueNeighborExpander_iff`,
  `BipartiteGraph.IsCombinatorialExpander.isStrongUniqueNeighborExpander_of_one_sub`.
- **Edge-vertex incidence graph**: `SimpleGraph.edgeVertexIncidenceGraph`,
  `SimpleGraph.edgeVertexIncidenceGraph_adj`, `SimpleGraph.edgeVertexIncidenceGraph_leftDegree`,
  `SimpleGraph.edgeVertexIncidenceGraph_isLeftRegular`,
  `SimpleGraph.edgeVertexIncidenceGraph_rightDegree`,
  `SimpleGraph.IsRegularOfDegree.edgeVertexIncidenceGraph_isBiregular`,
  `SimpleGraph.IsRegularOfDegree.two_mul_card_edgeSet`,
  `SimpleGraph.edgeVertexIncidenceGraph_sum_card_botNeighborFinset_inter`,
  `SimpleGraph.edgeVertexIncidenceGraph_card_botNeighborFinset_inter_le_interedges`,
  `SimpleGraph.two_mul_card_le_card_interedges_rightNeighbors`,
  `SimpleGraph.IsRegularOfDegree.isEmpty_edgeSet_of_zero`.
- **Concrete `[Nontrivial]` witnesses**:
  `BipartiteGraph.matching_two_isStrongUniqueNeighborExpander`,
  `BipartiteGraph.completeGraph_two_one_isBiregular`,
  `BipartiteGraph.completeGraph_two_one_isUnbalanced`,
  `BipartiteGraph.completeGraph_two_one_not_isWeakUniqueNeighborExpander`,
  `SimpleGraph.edgeVertexIncidenceGraph_top_fin_three_isBiregular`.
-/

public section

open Finset
open scoped BigOperators

namespace BipartiteGraph

/-! ### 1. Finite Vertex Neighborhoods and Degrees -/

section NeighborhoodsAndDegrees

variable {L R L₁ R₁ L₂ R₂ : Type*}

/-- The finite neighborhood $N_G(u) = \{v \in R \mid G.\mathrm{Adj}(u, v)\}$ of a left-part
vertex $u \in L$ in a bipartite graph $G = (L, R, \mathcal{E})$ with finite right part $R$. -/
noncomputable def topNeighborFinset [Fintype R] (G : BipartiteGraph L R) (u : L) :
    Finset R := by
  classical
  exact Finset.univ.filter (fun v ↦ G.Adj u v)

/-- The finite neighborhood $N_G(v) = \{u \in L \mid G.\mathrm{Adj}(u, v)\}$ of a right-part
vertex $v \in R$ in a bipartite graph $G = (L, R, \mathcal{E})$ with finite left part $L$. -/
noncomputable def botNeighborFinset [Fintype L] (G : BipartiteGraph L R) (v : R) :
    Finset L := by
  classical
  exact Finset.univ.filter (fun u ↦ G.Adj u v)

@[simp, grind =]
theorem mem_topNeighborFinset [Fintype R] {G : BipartiteGraph L R} {u : L} {v : R} :
    v ∈ G.topNeighborFinset u ↔ G.Adj u v := by
  classical
  simp [topNeighborFinset]

@[simp, grind =]
theorem mem_botNeighborFinset [Fintype L] {G : BipartiteGraph L R} {u : L} {v : R} :
    u ∈ G.botNeighborFinset v ↔ G.Adj u v := by
  classical
  simp [botNeighborFinset]

/-- The degree $\deg_G(u) = |N_G(u)|$ of a left-part vertex $u \in L$ in a bipartite graph
$G = (L, R, \mathcal{E})$ with finite right part $R$. -/
@[expose] noncomputable def leftDegree [Fintype R] (G : BipartiteGraph L R) (u : L) : ℕ :=
  #(G.topNeighborFinset u)

/-- The degree $\deg_G(v) = |N_G(v)|$ of a right-part vertex $v \in R$ in a bipartite graph
$G = (L, R, \mathcal{E})$ with finite left part $L$. -/
@[expose] noncomputable def rightDegree [Fintype L] (G : BipartiteGraph L R) (v : R) : ℕ :=
  #(G.botNeighborFinset v)

/-- Definitional expansion of `BipartiteGraph.leftDegree`. -/
theorem leftDegree_def [Fintype R] (G : BipartiteGraph L R) (u : L) :
    G.leftDegree u = #(G.topNeighborFinset u) := rfl

/-- Definitional expansion of `BipartiteGraph.rightDegree`. -/
theorem rightDegree_def [Fintype L] (G : BipartiteGraph L R) (v : R) :
    G.rightDegree v = #(G.botNeighborFinset v) := rfl

/-- Handshaking identity for bipartite graphs: the sum of the degrees of all left-part vertices
equals the sum of the degrees of all right-part vertices. -/
theorem sum_leftDegree_eq_sum_rightDegree [Fintype L] [Fintype R] (G : BipartiteGraph L R) :
    ∑ u : L, G.leftDegree u = ∑ v : R, G.rightDegree v := by
  classical
  have hL : ∀ u : L, G.leftDegree u = ∑ v : R, if G.Adj u v then 1 else 0 := fun u ↦ by
    rw [leftDegree_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
  have hR : ∀ v : R, G.rightDegree v = ∑ u : L, if G.Adj u v then 1 else 0 := fun v ↦ by
    rw [rightDegree_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- Bipartite graph isomorphisms preserve left vertex degrees. -/
theorem Iso.leftDegree_eq [Fintype R₁] [Fintype R₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (u : L₁) :
    G.leftDegree (e.topEquiv u) = H.leftDegree u := by
  rw [leftDegree_def, leftDegree_def]
  refine Finset.card_bij (fun v _ ↦ e.botEquiv.symm v) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ e.botEquiv.symm.injective h) (fun v₁ hv₁ ↦ ?_)
  · simp only [mem_topNeighborFinset] at hv ⊢
    rwa [← e.botEquiv.apply_symm_apply v, e.map_rel_iff] at hv
  · refine ⟨e.botEquiv v₁, ?_, e.botEquiv.symm_apply_apply v₁⟩
    simp only [mem_topNeighborFinset] at hv₁ ⊢
    exact e.map_rel_iff.mpr hv₁

/-- Bipartite graph isomorphisms preserve right vertex degrees. -/
theorem Iso.rightDegree_eq [Fintype L₁] [Fintype L₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (v : R₁) :
    G.rightDegree (e.botEquiv v) = H.rightDegree v := by
  rw [rightDegree_def, rightDegree_def]
  refine Finset.card_bij (fun u _ ↦ e.topEquiv.symm u) (fun u hu ↦ ?_)
    (fun u₁ _ u₂ _ h ↦ e.topEquiv.symm.injective h) (fun u₁ hu₁ ↦ ?_)
  · simp only [mem_botNeighborFinset] at hu ⊢
    rwa [← e.topEquiv.apply_symm_apply u, e.map_rel_iff] at hu
  · refine ⟨e.topEquiv u₁, ?_, e.topEquiv.symm_apply_apply u₁⟩
    simp only [mem_botNeighborFinset] at hu₁ ⊢
    exact e.map_rel_iff.mpr hu₁

end NeighborhoodsAndDegrees

/-! ### 2. Regularity and Unbalancedness -/

section RegularityAndUnbalancedness

variable {L R L₁ R₁ L₂ R₂ : Type*}

/-- Characterization of `BipartiteGraph.IsLeftRegular` in terms of `BipartiteGraph.leftDegree`. -/
theorem isLeftRegular_iff_leftDegree [Fintype R] {G : BipartiteGraph L R} {d : ℕ} :
    G.IsLeftRegular d ↔ ∀ u : L, G.leftDegree u = d := by
  classical
  rw [BipartiteGraph.isLeftRegular_iff G d]
  refine forall_congr' fun u ↦ ?_
  have hcard : #(Finset.univ.filter fun v : R ↦ G.Adj u v) = G.leftDegree u := by
    rw [leftDegree_def]
    congr 1
  rw [hcard]

/-- Every left-part vertex in a $d$-left-regular bipartite graph has degree $d$. -/
theorem IsLeftRegular.leftDegree_eq [Fintype R] {G : BipartiteGraph L R} {d : ℕ}
    (h : G.IsLeftRegular d) (u : L) : G.leftDegree u = d :=
  (isLeftRegular_iff_leftDegree.mp h) u

/-- Bipartite graph isomorphisms preserve and reflect $d$-left-regularity. -/
theorem Iso.isLeftRegular_iff [Fintype R₁] [Fintype R₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (d : ℕ) :
    H.IsLeftRegular d ↔ G.IsLeftRegular d := by
  rw [isLeftRegular_iff_leftDegree, isLeftRegular_iff_leftDegree]
  refine ⟨fun h u₂ ↦ ?_, fun h u₁ ↦ ?_⟩
  · rw [← e.topEquiv.apply_symm_apply u₂, e.leftDegree_eq]
    exact h (e.topEquiv.symm u₂)
  · rw [← e.leftDegree_eq u₁]
    exact h (e.topEquiv u₁)

/-- Characterization of `BipartiteGraph.IsRightRegular` in terms of
`BipartiteGraph.rightDegree`. -/
theorem isRightRegular_iff_rightDegree [Fintype L] {G : BipartiteGraph L R} {d : ℕ} :
    G.IsRightRegular d ↔ ∀ v : R, G.rightDegree v = d := by
  classical
  rw [BipartiteGraph.isRightRegular_iff G d]
  refine forall_congr' fun v ↦ ?_
  have hcard : #(Finset.univ.filter fun u : L ↦ G.Adj u v) = G.rightDegree v := by
    rw [rightDegree_def]
    congr 1
  rw [hcard]

/-- Every right-part vertex in a $d$-right-regular bipartite graph has degree $d$. -/
theorem IsRightRegular.rightDegree_eq [Fintype L] {G : BipartiteGraph L R} {d : ℕ}
    (h : G.IsRightRegular d) (v : R) : G.rightDegree v = d :=
  (isRightRegular_iff_rightDegree.mp h) v

/-- Bipartite graph isomorphisms preserve and reflect $d$-right-regularity. -/
theorem Iso.isRightRegular_iff [Fintype L₁] [Fintype L₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (d : ℕ) :
    H.IsRightRegular d ↔ G.IsRightRegular d := by
  rw [isRightRegular_iff_rightDegree, isRightRegular_iff_rightDegree]
  refine ⟨fun h v₂ ↦ ?_, fun h v₁ ↦ ?_⟩
  · rw [← e.botEquiv.apply_symm_apply v₂, e.rightDegree_eq]
    exact h (e.botEquiv.symm v₂)
  · rw [← e.rightDegree_eq v₁]
    exact h (e.botEquiv v₁)

/-- A finite bipartite graph $G = (L, R, \mathcal{E})$ is *$(d_1, d_2)$-biregular* if it is both
$d_1$-left-regular and $d_2$-right-regular. -/
@[expose] def IsBiregular [Fintype L] [Fintype R] (G : BipartiteGraph L R) (d₁ d₂ : ℕ) : Prop :=
  G.IsLeftRegular d₁ ∧ G.IsRightRegular d₂

/-- Definitional expansion of `BipartiteGraph.IsBiregular`. -/
theorem isBiregular_def [Fintype L] [Fintype R] (G : BipartiteGraph L R) (d₁ d₂ : ℕ) :
    G.IsBiregular d₁ d₂ = (G.IsLeftRegular d₁ ∧ G.IsRightRegular d₂) := rfl

/-- Logical characterization of `BipartiteGraph.IsBiregular`. -/
@[simp, grind =]
theorem isBiregular_iff [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ} :
    G.IsBiregular d₁ d₂ ↔ G.IsLeftRegular d₁ ∧ G.IsRightRegular d₂ := Iff.rfl

/-- Degree characterization of `BipartiteGraph.IsBiregular`. -/
theorem isBiregular_iff_degrees [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ} :
    G.IsBiregular d₁ d₂ ↔
      (∀ u : L, G.leftDegree u = d₁) ∧ ∀ v : R, G.rightDegree v = d₂ :=
  and_congr isLeftRegular_iff_leftDegree isRightRegular_iff_rightDegree

/-- A $(d_1, d_2)$-biregular bipartite graph is $d_1$-left-regular. -/
theorem IsBiregular.isLeftRegular [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ}
    (h : G.IsBiregular d₁ d₂) : G.IsLeftRegular d₁ := h.1

/-- A $(d_1, d_2)$-biregular bipartite graph is $d_2$-right-regular. -/
theorem IsBiregular.isRightRegular [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ}
    (h : G.IsBiregular d₁ d₂) : G.IsRightRegular d₂ := h.2

/-- Every left-part vertex in a $(d_1, d_2)$-biregular bipartite graph has degree $d_1$. -/
theorem IsBiregular.leftDegree_eq [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ}
    (h : G.IsBiregular d₁ d₂) (u : L) : G.leftDegree u = d₁ := h.1.leftDegree_eq u

/-- Every right-part vertex in a $(d_1, d_2)$-biregular bipartite graph has degree $d_2$. -/
theorem IsBiregular.rightDegree_eq [Fintype L] [Fintype R] {G : BipartiteGraph L R} {d₁ d₂ : ℕ}
    (h : G.IsBiregular d₁ d₂) (v : R) : G.rightDegree v = d₂ := h.2.rightDegree_eq v

/-- Double-counting identity for $(d_1, d_2)$-biregular bipartite graphs:
$d_1 |L| = d_2 |R|$. -/
theorem IsBiregular.mul_card_left_eq_mul_card_right [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} (h : G.IsBiregular d₁ d₂) :
    d₁ * Fintype.card L = d₂ * Fintype.card R := by
  have hsum := G.sum_leftDegree_eq_sum_rightDegree
  have hL : ∑ u : L, G.leftDegree u = d₁ * Fintype.card L := by
    simp [h.leftDegree_eq, mul_comm]
  have hR : ∑ v : R, G.rightDegree v = d₂ * Fintype.card R := by
    simp [h.rightDegree_eq, mul_comm]
  omega

/-- Bipartite graph isomorphisms preserve and reflect $(d_1, d_2)$-biregularity. -/
theorem Iso.isBiregular_iff [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
    {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (d₁ d₂ : ℕ) :
    H.IsBiregular d₁ d₂ ↔ G.IsBiregular d₁ d₂ :=
  and_congr (e.isLeftRegular_iff d₁) (e.isRightRegular_iff d₂)

/-- A finite bipartite graph $G = (L, R, \mathcal{E})$ is *$\gamma$-unbalanced* if
$|R| \le \gamma |L|$. -/
@[expose] def IsUnbalanced [Fintype L] [Fintype R] (_G : BipartiteGraph L R) (γ : ℝ) : Prop :=
  (Fintype.card R : ℝ) ≤ γ * (Fintype.card L : ℝ)

/-- Definitional expansion of `BipartiteGraph.IsUnbalanced`. -/
theorem isUnbalanced_def [Fintype L] [Fintype R] (G : BipartiteGraph L R) (γ : ℝ) :
    G.IsUnbalanced γ = ((Fintype.card R : ℝ) ≤ γ * (Fintype.card L : ℝ)) := rfl

/-- Logical characterization of `BipartiteGraph.IsUnbalanced`. -/
@[simp, grind =]
theorem isUnbalanced_iff [Fintype L] [Fintype R] {G : BipartiteGraph L R} {γ : ℝ} :
    G.IsUnbalanced γ ↔ (Fintype.card R : ℝ) ≤ γ * (Fintype.card L : ℝ) := Iff.rfl

/-- Unbalancedness is monotone in the ratio parameter $\gamma$: if $\gamma_1 \le \gamma_2$ and
$G$ is $\gamma_1$-unbalanced, then $G$ is $\gamma_2$-unbalanced. -/
theorem IsUnbalanced.mono [Fintype L] [Fintype R] {G : BipartiteGraph L R} {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) (h : G.IsUnbalanced γ₁) : G.IsUnbalanced γ₂ := by
  rw [isUnbalanced_iff] at h ⊢
  exact h.trans (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))

/-- A $(d_1, d_2)$-biregular bipartite graph with $0 < d_2$ and $d_1 \le \gamma d_2$ is
$\gamma$-unbalanced. -/
theorem IsBiregular.isUnbalanced_of_mul_le [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d₁ d₂ : ℕ} {γ : ℝ} (h : G.IsBiregular d₁ d₂) (hd₂ : 0 < d₂)
    (hγ : (d₁ : ℝ) ≤ γ * (d₂ : ℝ)) :
    G.IsUnbalanced γ := by
  rw [BipartiteGraph.isUnbalanced_iff]
  have hcard : (d₁ : ℝ) * (Fintype.card L : ℝ) = (d₂ : ℝ) * (Fintype.card R : ℝ) := by
    exact_mod_cast h.mul_card_left_eq_mul_card_right
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := Nat.cast_pos.mpr hd₂
  have hmul : (d₂ : ℝ) * (Fintype.card R : ℝ) ≤ (d₂ : ℝ) * (γ * (Fintype.card L : ℝ)) := by
    calc
      (d₂ : ℝ) * (Fintype.card R : ℝ) = (d₁ : ℝ) * (Fintype.card L : ℝ) := hcard.symm
      _ ≤ (γ * (d₂ : ℝ)) * (Fintype.card L : ℝ) :=
        mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _)
      _ = (d₂ : ℝ) * (γ * (Fintype.card L : ℝ)) := by ring
  exact le_of_mul_le_mul_left hmul hd₂_pos

/-- Bipartite graph isomorphisms preserve and reflect $\gamma$-unbalancedness. -/
theorem Iso.isUnbalanced_iff [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
    {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (γ : ℝ) :
    H.IsUnbalanced γ ↔ G.IsUnbalanced γ := by
  rw [BipartiteGraph.isUnbalanced_iff, BipartiteGraph.isUnbalanced_iff,
    Fintype.card_congr e.topEquiv, Fintype.card_congr e.botEquiv]

end RegularityAndUnbalancedness

/-! ### 3. Set Neighborhoods, Unique Neighborhoods, and Double Counting -/

section SetAndUniqueNeighborhoods

variable {L R L₁ R₁ L₂ R₂ : Type*}

@[simp]
theorem rightNeighbors_empty [Fintype R] (G : BipartiteGraph L R) :
    G.rightNeighbors ∅ = ∅ := by
  ext v; simp

@[simp]
theorem rightNeighbors_singleton [Fintype R] (G : BipartiteGraph L R) (u : L) :
    G.rightNeighbors {u} = G.topNeighborFinset u := by
  ext v; simp

/-- Set neighborhoods in a bipartite graph are monotone with respect to subset inclusion. -/
@[gcongr]
theorem rightNeighbors_mono [Fintype R] (G : BipartiteGraph L R) {S T : Finset L} (hST : S ⊆ T) :
    G.rightNeighbors S ⊆ G.rightNeighbors T := by
  intro v hv
  obtain ⟨u, hu, hadj⟩ := (G.mem_rightNeighbors_iff S v).mp hv
  exact (G.mem_rightNeighbors_iff T v).mpr ⟨u, hST hu, hadj⟩

/-- If every neighbor of every vertex in `S` lies in `T`, then `G.rightNeighbors S ⊆ T`. -/
theorem rightNeighbors_subset_of_forall [Fintype R] {G : BipartiteGraph L R} {S : Finset L}
    {T : Finset R} (h : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ T) :
    G.rightNeighbors S ⊆ T := by
  intro v hv
  obtain ⟨u, hu, hadj⟩ := (G.mem_rightNeighbors_iff S v).mp hv
  exact h u hu v hadj

/-- A right-part vertex $v \in R$ lies in $N_G(S)$ if and only if $N_G(v) \cap S$ is nonempty. -/
theorem botNeighborFinset_inter_nonempty_iff [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {S : Finset L} {v : R} :
    (G.botNeighborFinset v ∩ S).Nonempty ↔ v ∈ G.rightNeighbors S := by
  simp [Finset.Nonempty, and_comm]

/-- Every vertex $v \in N_G(S)$ has at least one neighbor in $S$. -/
theorem one_le_card_botNeighborFinset_inter [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {S : Finset L} {v : R} (hv : v ∈ G.rightNeighbors S) :
    1 ≤ #(G.botNeighborFinset v ∩ S) :=
  Finset.card_pos.mpr (botNeighborFinset_inter_nonempty_iff.mpr hv)

/-- Double-counting identity for edges leaving a left-part vertex subset $S \subseteq L$:
$\sum_{v \in N_G(S)} |N_G(v) \cap S| = \sum_{u \in S} \deg_G(u)$. -/
theorem sum_card_botNeighborFinset_inter [Fintype L] [Fintype R] [DecidableEq L]
    (G : BipartiteGraph L R) (S : Finset L) :
    ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) = ∑ u ∈ S, G.leftDegree u := by
  classical
  have hsum_univ :
      ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) =
        ∑ v : R, #(G.botNeighborFinset v ∩ S) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    exact hv (botNeighborFinset_inter_nonempty_iff.mp ⟨u, hu⟩)
  have hcard : ∀ v : R, #(G.botNeighborFinset v ∩ S) = ∑ u ∈ S, if G.Adj u v then 1 else 0 := by
    intro v
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1; ext u; simp [and_comm]
  have hdeg : ∀ u : L, ∑ v : R, (if G.Adj u v then 1 else 0) = G.leftDegree u := fun u ↦ by
    rw [leftDegree_def, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    congr 1
  rw [hsum_univ]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  simp_rw [hdeg]

/-- In a $d$-left-regular bipartite graph, the number of edges incident to $S \subseteq L$ equals
$d |S|$. -/
theorem IsLeftRegular.sum_card_botNeighborFinset_inter_eq [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {d : ℕ} (h : G.IsLeftRegular d) (S : Finset L) :
    ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) = d * #S := by
  rw [sum_card_botNeighborFinset_inter]
  simp [h.leftDegree_eq, mul_comm]

/-- Vertex-expansion inequality in a $(d_1, d_2)$-biregular bipartite graph:
$d_1 |S| \le d_2 |N_G(S)|$ for every $S \subseteq L$. -/
theorem IsBiregular.mul_card_le_mul_card_rightNeighbors [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d₁ d₂ : ℕ} (h : G.IsBiregular d₁ d₂) (S : Finset L) :
    d₁ * #S ≤ d₂ * #(G.rightNeighbors S) := by
  classical
  calc
    d₁ * #S = ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) :=
      (h.isLeftRegular.sum_card_botNeighborFinset_inter_eq S).symm
    _ ≤ ∑ _ ∈ G.rightNeighbors S, d₂ := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      exact (Finset.card_le_card Finset.inter_subset_left).trans_eq (h.rightDegree_eq v)
    _ = d₂ * #(G.rightNeighbors S) := by simp [mul_comm]

/-- A right-part vertex $v \in R$ is a unique neighbor of $S \subseteq L$ if and only if
$|N_G(v) \cap S| = 1$. -/
theorem mem_uniqueNeighbors_iff_card [Fintype L] [Fintype R] [DecidableEq L]
    {G : BipartiteGraph L R} {S : Finset L} {v : R} :
    v ∈ G.uniqueNeighbors S ↔ #(G.botNeighborFinset v ∩ S) = 1 := by
  rw [G.mem_uniqueNeighbors_iff S v, Finset.card_eq_one]
  refine ⟨fun ⟨u, ⟨hu, hadj⟩, huniq⟩ ↦ ⟨u, ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  · ext x
    simp only [Finset.mem_inter, mem_botNeighborFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hxadj, hxS⟩ ↦ huniq x ⟨hxS, hxadj⟩, fun h ↦ h ▸ ⟨hadj, hu⟩⟩
  · have hmem : ∀ x, x ∈ G.botNeighborFinset v ∩ S ↔ x = u := fun x ↦ by
      rw [hu, Finset.mem_singleton]
    refine ⟨u, ?_, fun y ⟨hyS, hyadj⟩ ↦ ?_⟩
    · have hu' := (hmem u).mpr rfl
      simp only [Finset.mem_inter, mem_botNeighborFinset] at hu'
      exact ⟨hu'.2, hu'.1⟩
    · exact (hmem y).mp (Finset.mem_inter.mpr ⟨mem_botNeighborFinset.mpr hyadj, hyS⟩)

@[simp]
theorem uniqueNeighbors_empty [Fintype R] (G : BipartiteGraph L R) :
    G.uniqueNeighbors ∅ = ∅ := by
  ext v; simp [mem_uniqueNeighbors_iff]

/-- Double-counting lower bound on unique neighbors:
$2 |N_G(S)| \le |N_{\mathrm{uniq}}(S)| + \sum_{v \in N_G(S)} |N_G(v) \cap S|$. -/
theorem two_mul_card_rightNeighbors_le [Fintype L] [Fintype R] [DecidableEq L]
    (G : BipartiteGraph L R) (S : Finset L) :
    2 * #(G.rightNeighbors S) ≤
      #(G.uniqueNeighbors S) + ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) := by
  classical
  have hpt : ∀ v ∈ G.rightNeighbors S,
      2 ≤ (if v ∈ G.uniqueNeighbors S then 1 else 0) + #(G.botNeighborFinset v ∩ S) := by
    intro v hv
    have hpos : 1 ≤ #(G.botNeighborFinset v ∩ S) := one_le_card_botNeighborFinset_inter hv
    by_cases huniq : v ∈ G.uniqueNeighbors S
    · have h1 : #(G.botNeighborFinset v ∩ S) = 1 := mem_uniqueNeighbors_iff_card.mp huniq
      simp [huniq, h1]
    · have h2 : 2 ≤ #(G.botNeighborFinset v ∩ S) := by
        have hne : #(G.botNeighborFinset v ∩ S) ≠ 1 := fun h1 ↦
          huniq (mem_uniqueNeighbors_iff_card.mpr h1)
        omega
      simp [huniq, h2]
  have hsum :
      2 * #(G.rightNeighbors S) ≤
        (∑ v ∈ G.rightNeighbors S, if v ∈ G.uniqueNeighbors S then 1 else 0) +
          ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) := by
    calc
      2 * #(G.rightNeighbors S) = ∑ _ ∈ G.rightNeighbors S, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ G.rightNeighbors S,
          ((if v ∈ G.uniqueNeighbors S then 1 else 0) + #(G.botNeighborFinset v ∩ S)) :=
        Finset.sum_le_sum hpt
      _ = (∑ v ∈ G.rightNeighbors S, if v ∈ G.uniqueNeighbors S then 1 else 0) +
          ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) := Finset.sum_add_distrib
  have huniq_sum :
      (∑ v ∈ G.rightNeighbors S, if v ∈ G.uniqueNeighbors S then 1 else 0) =
        #(G.uniqueNeighbors S) := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (G.uniqueNeighbors_subset_rightNeighbors S)]
  rwa [huniq_sum] at hsum

/-- In a $d$-left-regular bipartite graph, $2 |N_G(S)| \le |N_{\mathrm{uniq}}(S)| + d |S|$ for
every subset $S \subseteq L$. -/
theorem IsLeftRegular.two_mul_card_rightNeighbors_le [Finite L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} (h : G.IsLeftRegular d) (S : Finset L) :
    2 * #(G.rightNeighbors S) ≤ #(G.uniqueNeighbors S) + d * #S := by
  classical
  have : Fintype L := Fintype.ofFinite L
  calc
    2 * #(G.rightNeighbors S) ≤
        #(G.uniqueNeighbors S) + ∑ v ∈ G.rightNeighbors S, #(G.botNeighborFinset v ∩ S) :=
      G.two_mul_card_rightNeighbors_le S
    _ = #(G.uniqueNeighbors S) + d * #S := by
      rw [h.sum_card_botNeighborFinset_inter_eq S]

/-- Bipartite graph isomorphisms preserve the cardinality of `BipartiteGraph.rightNeighbors`. -/
theorem Iso.card_rightNeighbors_map [Fintype R₁] [Fintype R₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (S : Finset L₁) :
    #(G.rightNeighbors (S.map e.topEquiv.toEmbedding)) = #(H.rightNeighbors S) := by
  refine Finset.card_bij (fun v _ ↦ e.botEquiv.symm v) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ e.botEquiv.symm.injective h) (fun v₁ hv₁ ↦ ?_)
  · obtain ⟨u₂, hu₂, hadj⟩ := (G.mem_rightNeighbors_iff _ v).mp hv
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hu₂
    refine (H.mem_rightNeighbors_iff S _).mpr ⟨u₁, hu₁, e.map_rel_iff.mp ?_⟩
    simpa using hadj
  · obtain ⟨u₁, hu₁, hadj⟩ := (H.mem_rightNeighbors_iff S v₁).mp hv₁
    refine ⟨e.botEquiv v₁, (G.mem_rightNeighbors_iff _ _).mpr ⟨e.topEquiv u₁, ?_,
      e.map_rel_iff.mpr hadj⟩, e.botEquiv.symm_apply_apply v₁⟩
    exact Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩

/-- Bipartite graph isomorphisms preserve the cardinality of `BipartiteGraph.uniqueNeighbors`. -/
theorem Iso.card_uniqueNeighbors_map [Fintype R₁] [Fintype R₂]
    {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (S : Finset L₁) :
    #(G.uniqueNeighbors (S.map e.topEquiv.toEmbedding)) = #(H.uniqueNeighbors S) := by
  have hmem : ∀ v₁ : R₁,
      e.botEquiv v₁ ∈ G.uniqueNeighbors (S.map e.topEquiv.toEmbedding) ↔
        v₁ ∈ H.uniqueNeighbors S := fun v₁ ↦ by
    simp only [mem_uniqueNeighbors_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨⟨u₁, hu₁, rfl⟩, hadj⟩, huniq⟩
      refine ⟨u₁, ⟨hu₁, e.map_rel_iff.mp hadj⟩, fun u₁' ⟨hu₁', hadj'⟩ ↦ ?_⟩
      exact e.topEquiv.injective
        (huniq (e.topEquiv u₁') ⟨⟨u₁', hu₁', rfl⟩, e.map_rel_iff.mpr hadj'⟩)
    · rintro ⟨u₁, ⟨hu₁, hadj⟩, huniq⟩
      refine ⟨e.topEquiv u₁, ⟨⟨u₁, hu₁, rfl⟩, e.map_rel_iff.mpr hadj⟩, ?_⟩
      rintro _ ⟨⟨u₁', hu₁', rfl⟩, hadj'⟩
      exact congrArg e.topEquiv (huniq u₁' ⟨hu₁', e.map_rel_iff.mp hadj'⟩)
  refine Finset.card_bij (fun v _ ↦ e.botEquiv.symm v) (fun v hv ↦ ?_)
    (fun v₁ _ v₂ _ h ↦ e.botEquiv.symm.injective h)
    (fun v₁ hv₁ ↦ ⟨e.botEquiv v₁, (hmem v₁).mpr hv₁, e.botEquiv.symm_apply_apply v₁⟩)
  rw [← hmem (e.botEquiv.symm v), e.botEquiv.apply_symm_apply]
  exact hv

end SetAndUniqueNeighborhoods

/-! ### 4. Combinatorial and Unique-Neighbor Expanders -/

section Expanders

variable {L R L₁ R₁ L₂ R₂ : Type*}

private lemma iso_forall_subset_iff [Fintype L₁] [Fintype L₂] {H : BipartiteGraph L₁ R₁}
    {G : BipartiteGraph L₂ R₂} (e : H.Iso G) {P₁ : Finset L₁ → Prop} {P₂ : Finset L₂ → Prop}
    (hP : ∀ S : Finset L₁, P₂ (S.map e.topEquiv.toEmbedding) ↔ P₁ S) {δ : ℝ} :
    (∀ S₁ : Finset L₁, S₁.Nonempty → (#S₁ : ℝ) < δ * (Fintype.card L₁ : ℝ) → P₁ S₁) ↔
      (∀ S₂ : Finset L₂, S₂.Nonempty → (#S₂ : ℝ) < δ * (Fintype.card L₂ : ℝ) → P₂ S₂) := by
  have hcard : Fintype.card L₁ = Fintype.card L₂ := Fintype.card_congr e.topEquiv
  refine ⟨fun h S₂ hS₂ne hS₂ ↦ ?_, fun h S₁ hS₁ne hS₁ ↦ ?_⟩
  · let S₁ := S₂.map e.topEquiv.symm.toEmbedding
    have hmap : S₁.map e.topEquiv.toEmbedding = S₂ := by
      ext x
      simp only [S₁, Finset.mem_map, Equiv.coe_toEmbedding, exists_exists_and_eq_and,
        Equiv.apply_symm_apply, exists_eq_right]
    have hS₁ne : S₁.Nonempty := hS₂ne.map
    have hS₁ : (#S₁ : ℝ) < δ * (Fintype.card L₁ : ℝ) := by
      simpa [S₁, hcard] using hS₂
    exact hmap ▸ (hP S₁).mpr (h S₁ hS₁ne hS₁)
  · have hS₂ne : (S₁.map e.topEquiv.toEmbedding).Nonempty := hS₁ne.map
    have hS₂ : (#(S₁.map e.topEquiv.toEmbedding) : ℝ) < δ * (Fintype.card L₂ : ℝ) := by
      simpa [hcard] using hS₁
    exact (hP S₁).mp (h (S₁.map e.topEquiv.toEmbedding) hS₂ne hS₂)

/-- A finite bipartite graph $G = (L, R, \mathcal{E})$ is a *$(d, \delta, \alpha)$-combinatorial
expander* if $G$ is $d$-left-regular and every nonempty subset $S \subseteq L$ of cardinality
$|S| < \delta |L|$ satisfies $|N_G(S)| \ge \alpha d |S|$. -/
@[expose] def IsCombinatorialExpander [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ α : ℝ) : Prop :=
  G.IsLeftRegular d ∧
    ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
      α * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ)

/-- Definitional expansion of `BipartiteGraph.IsCombinatorialExpander`. -/
theorem isCombinatorialExpander_def [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ α : ℝ) :
    G.IsCombinatorialExpander d δ α =
      (G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          α * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ)) := rfl

/-- Logical characterization of `BipartiteGraph.IsCombinatorialExpander`. -/
@[simp, grind =]
theorem isCombinatorialExpander_iff [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ α : ℝ} :
    G.IsCombinatorialExpander d δ α ↔
      G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          α * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) := Iff.rfl

/-- A $(d, \delta, \alpha)$-combinatorial expander is $d$-left-regular. -/
theorem IsCombinatorialExpander.isLeftRegular [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ α : ℝ} (h : G.IsCombinatorialExpander d δ α) : G.IsLeftRegular d := h.1

/-- Neighborhood-size lower bound in a $(d, \delta, \alpha)$-combinatorial expander. -/
theorem IsCombinatorialExpander.le_card_rightNeighbors [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsCombinatorialExpander d δ α)
    {S : Finset L} (hSne : S.Nonempty) (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    α * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) := h.2 S hSne hS

/-- Neighborhood-size lower bound in a $(d, \delta, \alpha)$-combinatorial expander, including
the empty set $S = \emptyset$. -/
theorem IsCombinatorialExpander.le_card_rightNeighbors_of_lt [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsCombinatorialExpander d δ α)
    {S : Finset L} (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    α * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · exact h.2 S hSne hS

/-- Monotonicity of `BipartiteGraph.IsCombinatorialExpander` in the subset-size threshold
$\delta$. -/
theorem IsCombinatorialExpander.mono_delta [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ₁ δ₂ α : ℝ} (hδ : δ₁ ≤ δ₂) (h : G.IsCombinatorialExpander d δ₂ α) :
    G.IsCombinatorialExpander d δ₁ α := by
  rw [isCombinatorialExpander_iff] at h ⊢
  exact ⟨h.1, fun S hSne hS ↦
    h.2 S hSne (hS.trans_le (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))⟩

/-- Monotonicity of `BipartiteGraph.IsCombinatorialExpander` in the expansion factor $\alpha$. -/
theorem IsCombinatorialExpander.mono_alpha [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (h : G.IsCombinatorialExpander d δ α₂) :
    G.IsCombinatorialExpander d δ α₁ := by
  rw [isCombinatorialExpander_iff] at h ⊢
  refine ⟨h.1, fun S hSne hS ↦ ?_⟩
  have hnonneg : 0 ≤ (d : ℝ) * (#S : ℝ) := by positivity
  calc
    α₁ * (d : ℝ) * (#S : ℝ) = α₁ * ((d : ℝ) * (#S : ℝ)) := mul_assoc _ _ _
    _ ≤ α₂ * ((d : ℝ) * (#S : ℝ)) := mul_le_mul_of_nonneg_right hα hnonneg
    _ = α₂ * (d : ℝ) * (#S : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ (#(G.rightNeighbors S) : ℝ) := h.2 S hSne hS

/-- Bipartite graph isomorphisms preserve and reflect $(d, \delta, \alpha)$-combinatorial
expansion. -/
theorem Iso.isCombinatorialExpander_iff [Fintype L₁] [Fintype R₁] [Fintype L₂] [Fintype R₂]
    {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G) (d : ℕ) (δ α : ℝ) :
    H.IsCombinatorialExpander d δ α ↔ G.IsCombinatorialExpander d δ α := by
  rw [BipartiteGraph.isCombinatorialExpander_iff, BipartiteGraph.isCombinatorialExpander_iff]
  refine and_congr (e.isLeftRegular_iff d) (iso_forall_subset_iff e fun S ↦ ?_)
  simp [e.card_rightNeighbors_map S]

/-- Every $d$-left-regular $(\delta, \alpha d)$-vertex expander is a
$(d, \delta, \alpha)$-combinatorial expander. -/
theorem IsVertexExpander.isCombinatorialExpander [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (hreg : G.IsLeftRegular d)
    (hve : G.IsVertexExpander δ (α * (d : ℝ))) :
    G.IsCombinatorialExpander d δ α :=
  ⟨hreg, fun _ _ hS ↦ hve.bound hS.le⟩

/-- For $0 < \delta' < \delta$, $\alpha > 0$, and $d > 0$, every
$(d, \delta, \alpha)$-combinatorial expander is a $(\delta', \alpha d)$-vertex expander. -/
theorem IsCombinatorialExpander.isVertexExpander [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α δ' : ℝ} (h : G.IsCombinatorialExpander d δ α)
    (hδ' : 0 < δ') (hδ'lt : δ' < δ) (hα : 0 < α) (hd : 0 < d) :
    G.IsVertexExpander δ' (α * (d : ℝ)) := by
  have hγ : 0 < α * (d : ℝ) := mul_pos hα (Nat.cast_pos.mpr hd)
  refine ⟨hδ', hγ, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hSne.choose⟩)
    have hSlt : (#S : ℝ) < δ * (Fintype.card L : ℝ) :=
      hS.trans_lt (mul_lt_mul_of_pos_right hδ'lt hL_pos)
    exact h.le_card_rightNeighbors hSne hSlt

/-- A finite bipartite graph $G = (L, R, \mathcal{E})$ is a *$(d, \delta)$-weak unique-neighbor
expander* if $G$ is $d$-left-regular and every nonempty subset $S \subseteq L$ of cardinality
$|S| < \delta |L|$ admits at least one unique neighbor ($N_{\mathrm{uniq}}(S) \ne \emptyset$). -/
@[expose] def IsWeakUniqueNeighborExpander [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ : ℝ) : Prop :=
  G.IsLeftRegular d ∧
    ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
      (G.uniqueNeighbors S).Nonempty

/-- Definitional expansion of `BipartiteGraph.IsWeakUniqueNeighborExpander`. -/
theorem isWeakUniqueNeighborExpander_def [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ : ℝ) :
    G.IsWeakUniqueNeighborExpander d δ =
      (G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          (G.uniqueNeighbors S).Nonempty) := rfl

/-- Logical characterization of `BipartiteGraph.IsWeakUniqueNeighborExpander`. -/
@[simp, grind =]
theorem isWeakUniqueNeighborExpander_iff [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ : ℝ} :
    G.IsWeakUniqueNeighborExpander d δ ↔
      G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          (G.uniqueNeighbors S).Nonempty := Iff.rfl

/-- A $(d, \delta)$-weak unique-neighbor expander is $d$-left-regular. -/
theorem IsWeakUniqueNeighborExpander.isLeftRegular [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ : ℝ} (h : G.IsWeakUniqueNeighborExpander d δ) :
    G.IsLeftRegular d := h.1

/-- Every nonempty subset $S \subseteq L$ of size $|S| < \delta |L|$ in a
$(d, \delta)$-weak unique-neighbor expander has a nonempty unique-neighbor set. -/
theorem IsWeakUniqueNeighborExpander.nonempty_uniqueNeighbors [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ : ℝ} (h : G.IsWeakUniqueNeighborExpander d δ)
    {S : Finset L} (hSne : S.Nonempty) (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    (G.uniqueNeighbors S).Nonempty := h.2 S hSne hS

/-- Every nonempty subset $S \subseteq L$ of size $|S| < \delta |L|$ in a
$(d, \delta)$-weak unique-neighbor expander has strictly positive unique-neighbor count. -/
theorem IsWeakUniqueNeighborExpander.card_uniqueNeighbors_pos [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ : ℝ} (h : G.IsWeakUniqueNeighborExpander d δ)
    {S : Finset L} (hSne : S.Nonempty) (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    0 < #(G.uniqueNeighbors S) :=
  Finset.card_pos.mpr (h.nonempty_uniqueNeighbors hSne hS)

/-- Monotonicity of `BipartiteGraph.IsWeakUniqueNeighborExpander` in the subset-size threshold
$\delta$. -/
theorem IsWeakUniqueNeighborExpander.mono [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) (h : G.IsWeakUniqueNeighborExpander d δ₂) :
    G.IsWeakUniqueNeighborExpander d δ₁ := by
  rw [isWeakUniqueNeighborExpander_iff] at h ⊢
  exact ⟨h.1, fun S hSne hS ↦
    h.2 S hSne (hS.trans_le (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))⟩

/-- Bipartite graph isomorphisms preserve and reflect $(d, \delta)$-weak unique-neighbor
expansion. -/
theorem Iso.isWeakUniqueNeighborExpander_iff [Fintype L₁] [Fintype R₁] [Fintype L₂]
    [Fintype R₂] {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G)
    (d : ℕ) (δ : ℝ) :
    H.IsWeakUniqueNeighborExpander d δ ↔ G.IsWeakUniqueNeighborExpander d δ := by
  rw [BipartiteGraph.isWeakUniqueNeighborExpander_iff,
    BipartiteGraph.isWeakUniqueNeighborExpander_iff]
  refine and_congr (e.isLeftRegular_iff d) ?_
  refine iso_forall_subset_iff e
    (P₁ := fun S ↦ (H.uniqueNeighbors S).Nonempty)
    (P₂ := fun S ↦ (G.uniqueNeighbors S).Nonempty) fun S ↦ ?_
  simp [← Finset.card_pos, e.card_uniqueNeighbors_map S]

/-- A finite bipartite graph $G = (L, R, \mathcal{E})$ is a *$(d, \delta, \alpha)$-strong
unique-neighbor expander* if $G$ is $d$-left-regular and every nonempty subset $S \subseteq L$ of
cardinality $|S| < \delta |L|$ satisfies $|N_{\mathrm{uniq}}(S)| \ge \alpha d |S|$. -/
@[expose] def IsStrongUniqueNeighborExpander [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ α : ℝ) : Prop :=
  G.IsLeftRegular d ∧
    ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
      α * (d : ℝ) * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ)

/-- Definitional expansion of `BipartiteGraph.IsStrongUniqueNeighborExpander`. -/
theorem isStrongUniqueNeighborExpander_def [Fintype L] [Fintype R] (G : BipartiteGraph L R)
    (d : ℕ) (δ α : ℝ) :
    G.IsStrongUniqueNeighborExpander d δ α =
      (G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          α * (d : ℝ) * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ)) := rfl

/-- Logical characterization of `BipartiteGraph.IsStrongUniqueNeighborExpander`. -/
@[simp, grind =]
theorem isStrongUniqueNeighborExpander_iff [Fintype L] [Fintype R] {G : BipartiteGraph L R}
    {d : ℕ} {δ α : ℝ} :
    G.IsStrongUniqueNeighborExpander d δ α ↔
      G.IsLeftRegular d ∧
        ∀ S : Finset L, S.Nonempty → (#S : ℝ) < δ * (Fintype.card L : ℝ) →
          α * (d : ℝ) * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) := Iff.rfl

/-- A $(d, \delta, \alpha)$-strong unique-neighbor expander is $d$-left-regular. -/
theorem IsStrongUniqueNeighborExpander.isLeftRegular [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α) :
    G.IsLeftRegular d := h.1

/-- Unique-neighbor count lower bound in a $(d, \delta, \alpha)$-strong unique-neighbor
expander. -/
theorem IsStrongUniqueNeighborExpander.le_card_uniqueNeighbors [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α)
    {S : Finset L} (hSne : S.Nonempty) (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    α * (d : ℝ) * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) := h.2 S hSne hS

/-- Unique-neighbor count lower bound in a $(d, \delta, \alpha)$-strong unique-neighbor
expander, including the empty set $S = \emptyset$. -/
theorem IsStrongUniqueNeighborExpander.le_card_uniqueNeighbors_of_lt [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α)
    {S : Finset L} (hS : (#S : ℝ) < δ * (Fintype.card L : ℝ)) :
    α * (d : ℝ) * (#S : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · exact h.2 S hSne hS

/-- Every $(d, \delta, \alpha)$-strong unique-neighbor expander is a
$(d, \delta, \alpha)$-combinatorial expander. -/
theorem IsStrongUniqueNeighborExpander.isCombinatorialExpander [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α) :
    G.IsCombinatorialExpander d δ α := by
  refine ⟨h.1, fun S hSne hS ↦ (h.2 S hSne hS).trans ?_⟩
  exact Nat.cast_le.mpr (Finset.card_le_card (G.uniqueNeighbors_subset_rightNeighbors S))

/-- For $0 < \alpha$ and $0 < d$, every $(d, \delta, \alpha)$-strong unique-neighbor expander is
a $(d, \delta)$-weak unique-neighbor expander. -/
theorem IsStrongUniqueNeighborExpander.isWeakUniqueNeighborExpander [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α)
    (hα : 0 < α) (hd : 0 < d) :
    G.IsWeakUniqueNeighborExpander d δ := by
  refine ⟨h.1, fun S hSne hS ↦ ?_⟩
  have hSpos : 0 < #S := hSne.card_pos
  have hmul : 0 < α * (d : ℝ) * (#S : ℝ) := by positivity
  have hcard : (0 : ℝ) < (#(G.uniqueNeighbors S) : ℝ) := hmul.trans_le (h.2 S hSne hS)
  exact Finset.card_pos.mp (Nat.cast_pos.mp hcard)

/-- For $0 < \delta' < \delta$, $\alpha > 0$, and $d > 0$, every
$(d, \delta, \alpha)$-strong unique-neighbor expander is a $(\delta', \alpha d)$-unique-neighbor
expander in the sense of `BipartiteGraph.IsUniqueNeighborExpander`. -/
theorem IsStrongUniqueNeighborExpander.isUniqueNeighborExpander_of_lt [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α δ' : ℝ} (h : G.IsStrongUniqueNeighborExpander d δ α)
    (hδ' : 0 < δ') (hδ'lt : δ' < δ) (hα : 0 < α) (hd : 0 < d) :
    G.IsUniqueNeighborExpander δ' (α * (d : ℝ)) := by
  have hγ : 0 < α * (d : ℝ) := mul_pos hα (Nat.cast_pos.mpr hd)
  refine ⟨hδ', hγ, fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hL_pos : (0 : ℝ) < (Fintype.card L : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hSne.choose⟩)
    have hSlt : (#S : ℝ) < δ * (Fintype.card L : ℝ) :=
      hS.trans_lt (mul_lt_mul_of_pos_right hδ'lt hL_pos)
    exact h.le_card_uniqueNeighbors hSne hSlt

/-- Monotonicity of `BipartiteGraph.IsStrongUniqueNeighborExpander` in the subset-size threshold
$\delta$. -/
theorem IsStrongUniqueNeighborExpander.mono_delta [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ₁ δ₂ α : ℝ} (hδ : δ₁ ≤ δ₂)
    (h : G.IsStrongUniqueNeighborExpander d δ₂ α) :
    G.IsStrongUniqueNeighborExpander d δ₁ α := by
  rw [isStrongUniqueNeighborExpander_iff] at h ⊢
  exact ⟨h.1, fun S hSne hS ↦
    h.2 S hSne (hS.trans_le (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)))⟩

/-- Monotonicity of `BipartiteGraph.IsStrongUniqueNeighborExpander` in the expansion factor
$\alpha$. -/
theorem IsStrongUniqueNeighborExpander.mono_alpha [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (h : G.IsStrongUniqueNeighborExpander d δ α₂) :
    G.IsStrongUniqueNeighborExpander d δ α₁ := by
  rw [isStrongUniqueNeighborExpander_iff] at h ⊢
  refine ⟨h.1, fun S hSne hS ↦ ?_⟩
  have hnonneg : 0 ≤ (d : ℝ) * (#S : ℝ) := by positivity
  calc
    α₁ * (d : ℝ) * (#S : ℝ) = α₁ * ((d : ℝ) * (#S : ℝ)) := mul_assoc _ _ _
    _ ≤ α₂ * ((d : ℝ) * (#S : ℝ)) := mul_le_mul_of_nonneg_right hα hnonneg
    _ = α₂ * (d : ℝ) * (#S : ℝ) := (mul_assoc _ _ _).symm
    _ ≤ (#(G.uniqueNeighbors S) : ℝ) := h.2 S hSne hS

/-- Bipartite graph isomorphisms preserve and reflect $(d, \delta, \alpha)$-strong
unique-neighbor expansion. -/
theorem Iso.isStrongUniqueNeighborExpander_iff [Fintype L₁] [Fintype R₁] [Fintype L₂]
    [Fintype R₂] {H : BipartiteGraph L₁ R₁} {G : BipartiteGraph L₂ R₂} (e : H.Iso G)
    (d : ℕ) (δ α : ℝ) :
    H.IsStrongUniqueNeighborExpander d δ α ↔ G.IsStrongUniqueNeighborExpander d δ α := by
  rw [BipartiteGraph.isStrongUniqueNeighborExpander_iff,
    BipartiteGraph.isStrongUniqueNeighborExpander_iff]
  refine and_congr (e.isLeftRegular_iff d) (iso_forall_subset_iff e fun S ↦ ?_)
  simp [e.card_uniqueNeighbors_map S]

/-- Every $(d, \delta, 1 - \varepsilon)$-combinatorial expander is a
$(d, \delta, 1 - 2\varepsilon)$-strong unique-neighbor expander. -/
theorem IsCombinatorialExpander.isStrongUniqueNeighborExpander_of_one_sub [Fintype L] [Fintype R]
    {G : BipartiteGraph L R} {d : ℕ} {δ ε : ℝ} (h : G.IsCombinatorialExpander d δ (1 - ε)) :
    G.IsStrongUniqueNeighborExpander d δ (1 - 2 * ε) := by
  refine ⟨h.isLeftRegular, fun S hSne hS ↦ ?_⟩
  have hcomb : (1 - ε) * (d : ℝ) * (#S : ℝ) ≤ (#(G.rightNeighbors S) : ℝ) :=
    h.le_card_rightNeighbors hSne hS
  have hdc_nat : 2 * #(G.rightNeighbors S) ≤ #(G.uniqueNeighbors S) + d * #S :=
    h.isLeftRegular.two_mul_card_rightNeighbors_le S
  have hdc :
      2 * (#(G.rightNeighbors S) : ℝ) ≤ (#(G.uniqueNeighbors S) : ℝ) + (d : ℝ) * (#S : ℝ) := by
    exact_mod_cast hdc_nat
  have halg :
      (1 - 2 * ε) * (d : ℝ) * (#S : ℝ) =
        2 * ((1 - ε) * (d : ℝ) * (#S : ℝ)) - (d : ℝ) * (#S : ℝ) := by ring
  linarith

end Expanders

end BipartiteGraph

/-! ### 5. Edge-Vertex Incidence Graph of a Simple Graph -/

namespace SimpleGraph

section EdgeVertexIncidence

variable {V : Type*}

/-- The edge-vertex incidence bipartite graph $I(G) = (E(G), V, \mathcal{I})$ of a simple graph
$G = (V, E)$, in which an edge $e \in E(G)$ is adjacent to a vertex $v \in V$ if and only if
$v \in e$. -/
def edgeVertexIncidenceGraph (G : SimpleGraph V) : BipartiteGraph G.edgeSet V :=
  BipartiteGraph.ofAdj (fun e v ↦ v ∈ e.1)

@[simp, grind =]
theorem edgeVertexIncidenceGraph_adj (G : SimpleGraph V) (e : G.edgeSet) (v : V) :
    G.edgeVertexIncidenceGraph.Adj e v ↔ v ∈ e.1 := Iff.rfl

/-- Every edge $e \in E(G)$ has degree $2$ in the edge-vertex incidence graph $I(G)$. -/
theorem edgeVertexIncidenceGraph_leftDegree [Fintype V] (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeVertexIncidenceGraph.leftDegree e = 2 := by
  classical
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.inductionOn with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj he'
    have hset : G.edgeVertexIncidenceGraph.topNeighborFinset ⟨s(u, v), he'⟩ = {u, v} := by
      ext w
      simp [Sym2.mem_iff]
    rw [BipartiteGraph.leftDegree_def, hset, Finset.card_pair huv]

/-- The edge-vertex incidence graph of any finite simple graph is $2$-left-regular. -/
theorem edgeVertexIncidenceGraph_isLeftRegular [Fintype V] (G : SimpleGraph V) :
    G.edgeVertexIncidenceGraph.IsLeftRegular 2 :=
  BipartiteGraph.isLeftRegular_iff_leftDegree.mpr fun e ↦ G.edgeVertexIncidenceGraph_leftDegree e

/-- Every vertex $v \in V$ has right degree $\deg_G(v)$ in the edge-vertex incidence graph
$I(G)$. -/
theorem edgeVertexIncidenceGraph_rightDegree (G : SimpleGraph V) [Fintype G.edgeSet] (v : V)
    [Fintype (G.neighborSet v)] :
    G.edgeVertexIncidenceGraph.rightDegree v = G.degree v := by
  rw [BipartiteGraph.rightDegree_def, ← G.card_neighborFinset_eq_degree]
  symm
  refine Finset.card_bij
    (fun w hw ↦ ⟨s(v, w), G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)⟩)
    (fun w _ ↦ ?_) (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun e he ↦ ?_)
  · simp
  · have hsym : s(v, w₁) = s(v, w₂) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset v w₂).mp hw₂) h1)
  · rcases e with ⟨e', he'⟩
    induction e' using Sym2.inductionOn with
    | _ x y =>
      have hv : v ∈ s(x, y) := by
        simpa using (BipartiteGraph.mem_botNeighborFinset.mp he)
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · refine ⟨y, (G.mem_neighborFinset v y).mpr he', rfl⟩
      · refine ⟨x, (G.mem_neighborFinset v x).mpr he'.symm, Subtype.ext (Sym2.eq_swap)⟩

/-- The edge-vertex incidence graph of a $d$-regular finite simple graph is $(2, d)$-biregular. -/
theorem IsRegularOfDegree.edgeVertexIncidenceGraph_isBiregular [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.edgeVertexIncidenceGraph.IsBiregular 2 d :=
  BipartiteGraph.isBiregular_iff_degrees.mpr
    ⟨fun e ↦ G.edgeVertexIncidenceGraph_leftDegree e,
      fun v ↦ (G.edgeVertexIncidenceGraph_rightDegree v).trans (h v)⟩

/-- Handshaking identity for $d$-regular finite simple graphs via the edge-vertex incidence
graph: $2 |E(G)| = d |V|$. -/
theorem IsRegularOfDegree.two_mul_card_edgeSet [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] [G.LocallyFinite] {d : ℕ} (h : G.IsRegularOfDegree d) :
    2 * Fintype.card G.edgeSet = d * Fintype.card V :=
  h.edgeVertexIncidenceGraph_isBiregular.mul_card_left_eq_mul_card_right

/-- For any edge subset $S \subseteq E(G)$, summing incident edge counts over all endpoint
vertices $v \in N_{I(G)}(S)$ yields $2 |S|$. -/
theorem edgeVertexIncidenceGraph_sum_card_botNeighborFinset_inter [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableEq G.edgeSet] (S : Finset G.edgeSet) :
    ∑ v ∈ G.edgeVertexIncidenceGraph.rightNeighbors S,
      #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) = 2 * #S :=
  G.edgeVertexIncidenceGraph_isLeftRegular.sum_card_botNeighborFinset_inter_eq S

/-- At any vertex $v \in V$, the number of edges in $S \subseteq E(G)$ incident to $v$ is at most
the number of directed pairs in
`Rel.interedges G.Adj {v} (G.edgeVertexIncidenceGraph.rightNeighbors S)`. -/
theorem edgeVertexIncidenceGraph_card_botNeighborFinset_inter_le_interedges [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] [DecidableRel G.Adj]
    (S : Finset G.edgeSet) (v : V) :
    #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) ≤
      (Rel.interedges G.Adj {v} (G.edgeVertexIncidenceGraph.rightNeighbors S)).card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun e ↦ if hv : v ∈ e.1 then (v, Sym2.Mem.other hv) else (v, v))
    (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
  · simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      BipartiteGraph.mem_botNeighborFinset, edgeVertexIncidenceGraph_adj] at he
    dsimp only
    split_ifs with hv'
    · rw [Finset.mem_coe, Rel.mk_mem_interedges_iff]
      refine ⟨Finset.mem_singleton_self v, ?_, ?_⟩
      · exact (G.edgeVertexIncidenceGraph.mem_rightNeighbors_iff S _).mpr
          ⟨e, he.2, Sym2.other_mem hv'⟩
      · have hadj : s(v, Sym2.Mem.other hv') ∈ G.edgeSet := by
          rw [Sym2.other_spec hv']
          exact e.2
        exact G.mem_edgeSet.mp hadj
    · exact False.elim (hv' he.1)
  · simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe,
      BipartiteGraph.mem_botNeighborFinset, edgeVertexIncidenceGraph_adj] at he₁ he₂
    dsimp only at heq
    split_ifs at heq with hv₁ hv₂
    · have hother : Sym2.Mem.other hv₁ = Sym2.Mem.other hv₂ := (Prod.mk.inj heq).2
      apply Subtype.ext
      rw [← Sym2.other_spec hv₁, ← Sym2.other_spec hv₂, hother]
    · exact False.elim (hv₂ he₂.1)
    · exact False.elim (hv₁ he₁.1)
    · exact False.elim (hv₁ he₁.1)

/-- For any edge subset $S \subseteq E(G)$ with endpoint set
$T = N_{I(G)}(S) \subseteq V$, $2 |S| \le |\mathrm{Rel.interedges}\ G.\mathrm{Adj}\ T\ T|$. -/
theorem two_mul_card_le_card_interedges_rightNeighbors [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset G.edgeSet) :
    2 * #S ≤
      (Rel.interedges G.Adj (G.edgeVertexIncidenceGraph.rightNeighbors S)
        (G.edgeVertexIncidenceGraph.rightNeighbors S)).card := by
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let T := G.edgeVertexIncidenceGraph.rightNeighbors S
  have hpart :
      Rel.interedges G.Adj T T = T.biUnion (fun v ↦ Rel.interedges G.Adj {v} T) := by
    have hT : T = T.biUnion (fun v ↦ {v}) := by ext x; simp
    nth_rw 1 [hT]
    exact Rel.interedges_biUnion_left G.Adj T T (fun v ↦ {v})
  have hdisj : (T : Set V).PairwiseDisjoint (fun v ↦ Rel.interedges G.Adj {v} T) := by
    intro v₁ _ v₂ _ hne
    exact Rel.interedges_disjoint_left G.Adj (Finset.disjoint_singleton.mpr hne) T
  calc
    2 * #S = ∑ v ∈ T, #(G.edgeVertexIncidenceGraph.botNeighborFinset v ∩ S) :=
      (G.edgeVertexIncidenceGraph_sum_card_botNeighborFinset_inter S).symm
    _ ≤ ∑ v ∈ T, (Rel.interedges G.Adj {v} T).card :=
      Finset.sum_le_sum fun v _ ↦
        G.edgeVertexIncidenceGraph_card_botNeighborFinset_inter_le_interedges S v
    _ = (T.biUnion (fun v ↦ Rel.interedges G.Adj {v} T)).card :=
      (Finset.card_biUnion hdisj).symm
    _ = (Rel.interedges G.Adj T T).card := by rw [← hpart]

/-- A $0$-regular locally finite simple graph has empty edge set. -/
theorem IsRegularOfDegree.isEmpty_edgeSet_of_zero {G : SimpleGraph V} [G.LocallyFinite]
    (h : G.IsRegularOfDegree 0) : IsEmpty G.edgeSet := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hpos : 0 < G.degree u := SimpleGraph.Adj.degree_pos_left he
    have hzero : G.degree u = 0 := h u
    omega

end EdgeVertexIncidence

end SimpleGraph

/-! ### 6. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

namespace BipartiteGraph

section Witnesses

/-- Positive witness on `[Nontrivial]` parts `Fin 2 × Fin 2`: the $2$-edge matching
`BipartiteGraph.matching 2` is a $(1, 1, 1)$-strong unique-neighbor expander (and hence also a
$(1, 1)$-weak unique-neighbor expander and $(1, 1, 1)$-combinatorial expander). -/
theorem matching_two_isStrongUniqueNeighborExpander :
    (matching 2).IsStrongUniqueNeighborExpander 1 1 1 := by
  rw [isStrongUniqueNeighborExpander_iff, isLeftRegular_iff_leftDegree]
  refine ⟨fun u ↦ ?_, fun S _ _ ↦ ?_⟩
  · have hset : (matching 2).topNeighborFinset u = {u} := by
      ext v
      simp [eq_comm]
    rw [leftDegree_def, hset, Finset.card_singleton]
  · have hsub : S ⊆ (matching 2).uniqueNeighbors S := by
      intro u hu
      rw [mem_uniqueNeighbors_iff]
      exact ⟨u, ⟨hu, rfl⟩, fun u' ⟨_, hadj⟩ ↦ hadj⟩
    have hle : #S ≤ #((matching 2).uniqueNeighbors S) := Finset.card_le_card hsub
    have hcast : (#S : ℝ) ≤ (#((matching 2).uniqueNeighbors S) : ℝ) :=
      Nat.cast_le.mpr hle
    simpa using hcast

/-- Positive witness on `[Nontrivial]` left part `Fin 2`: the complete bipartite graph $K_{2, 1}$
(`BipartiteGraph.completeGraph (Fin 2) (Fin 1)`) is $(1, 2)$-biregular. -/
theorem completeGraph_two_one_isBiregular :
    (completeGraph (Fin 2) (Fin 1)).IsBiregular 1 2 := by
  rw [isBiregular_iff_degrees]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hset : (completeGraph (Fin 2) (Fin 1)).topNeighborFinset u = Finset.univ := by
      ext v; fin_cases v; simp
    rw [leftDegree_def, hset, Finset.card_univ, Fintype.card_fin]
  · have hset : (completeGraph (Fin 2) (Fin 1)).botNeighborFinset v = Finset.univ := by
      ext u; simp
    rw [rightDegree_def, hset, Finset.card_univ, Fintype.card_fin]

/-- Positive witness on `[Nontrivial]` left part `Fin 2`: the complete bipartite graph $K_{2, 1}$
is $(1/2)$-unbalanced. -/
theorem completeGraph_two_one_isUnbalanced :
    (completeGraph (Fin 2) (Fin 1)).IsUnbalanced (1 / 2) :=
  completeGraph_two_one_isBiregular.isUnbalanced_of_mul_le (by omega) (by norm_num)

/-- Negative witness on `[Nontrivial]` left part `Fin 2`: the complete bipartite graph $K_{2, 1}$
(`BipartiteGraph.completeGraph (Fin 2) (Fin 1)`) is $1$-left-regular, $(1, 2)$-biregular, and
$(1/2)$-unbalanced, yet fails to be a $(1, 2)$-weak unique-neighbor expander because
$S = \mathrm{univ}$ satisfies $0 < |S| < 2 |L|$ and has no unique neighbor. -/
theorem completeGraph_two_one_not_isWeakUniqueNeighborExpander :
    ¬ (completeGraph (Fin 2) (Fin 1)).IsWeakUniqueNeighborExpander 1 2 := by
  intro h
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
  have hcard : (#(Finset.univ : Finset (Fin 2)) : ℝ) < 2 * (Fintype.card (Fin 2) : ℝ) := by
    simp
  obtain ⟨v, hv⟩ := h.nonempty_uniqueNeighbors hne hcard
  obtain ⟨u, ⟨_, _⟩, huniq⟩ := ((completeGraph (Fin 2) (Fin 1)).mem_uniqueNeighbors_iff _ v).mp hv
  have h0 : (0 : Fin 2) = u := huniq 0 ⟨Finset.mem_univ 0, completeGraph_adj 0 v⟩
  have h1 : (1 : Fin 2) = u := huniq 1 ⟨Finset.mem_univ 1, completeGraph_adj 1 v⟩
  exact absurd (h0.trans h1.symm) (by decide)

end Witnesses

end BipartiteGraph

namespace SimpleGraph

/-- Positive biregularity witness on `[Nontrivial]` `Fin 3`: the edge-vertex incidence graph of
$K_3$ (`⊤ : SimpleGraph (Fin 3)`) is $(2, 2)$-biregular. -/
theorem edgeVertexIncidenceGraph_top_fin_three_isBiregular :
    (⊤ : SimpleGraph (Fin 3)).edgeVertexIncidenceGraph.IsBiregular 2 2 := by
  have hreg : (⊤ : SimpleGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using (IsRegularOfDegree.top (V := Fin 3))
  exact hreg.edgeVertexIncidenceGraph_isBiregular

end SimpleGraph

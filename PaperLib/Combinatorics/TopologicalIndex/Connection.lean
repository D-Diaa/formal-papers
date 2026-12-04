/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Second Vertex Degrees and Zagreb Connection Indices

Unified (under standard Lean axioms) theory of the second vertex degree $\tau_G(v)$ (the number of
vertices at shortest-path distance `2` from `v`) and the first and second Zagreb connection indices
(leap Zagreb indices, Naji–Soner–First 2017) on finite simple graphs `G : SimpleGraph V`
(`[Fintype V]`, with `[DecidableRel G.Adj]` where edge sets or adjacency neighborhoods are used):

1. **Second vertex degree**: `SimpleGraph.secondDegree` ($\tau_G(v)$), definitional unfolding
   `secondDegree_def`, distance-`2` walk characterization `dist_eq_two_iff`, computable
   two-hop neighborhood difference formula `secondDegree_eq_card_biUnion_sdiff`, vanishing on `⊥`
   and `⊤` (`secondDegree_bot`, `secondDegree_top`), cardinality bounds
   `secondDegree_add_degree_add_one_le_card` and `secondDegree_le_card_sub_one`, isolated-vertex
   and subsingleton vanishing (`secondDegree_eq_zero_of_degree_eq_zero`,
   `secondDegree_eq_zero_of_subsingleton`), and graph-isomorphism invariance
   `Iso.secondDegree_eq`.
2. **Zagreb connection indices (natural and real)**: `SimpleGraph.firstZagrebConnectionIndexNat`,
   `SimpleGraph.firstZagrebConnectionIndex` ($ZC_1(G) = \sum_{v \in V} \tau_G(v)^2$),
   `SimpleGraph.secondZagrebConnectionIndexNat`, and `SimpleGraph.secondZagrebConnectionIndex`
   ($ZC_2(G) = \sum_{\{u, v\} \in E(G)} \tau_G(u)\,\tau_G(v)$), with `ℕ → ℝ` cast bridges
   (`natCast_firstZagrebConnectionIndexNat`, `natCast_secondZagrebConnectionIndexNat`),
   nonnegativity, `⊥`/`⊤`/subsingleton vanishing, global polynomial upper bounds
   (`firstZagrebConnectionIndex_le_card_cube`, `secondZagrebConnectionIndex_le_card_pow_four`),
   and graph-isomorphism invariance (`Iso.firstZagrebConnectionIndexNat_eq`,
   `Iso.firstZagrebConnectionIndex_eq`, `Iso.secondZagrebConnectionIndexNat_eq`,
   `Iso.secondZagrebConnectionIndex_eq`).
3. **Concrete non-degenerate witnesses on `Fin 4`**: explicit evaluations on the four-vertex path
   `pathGraph 4` ($P_4$, where $\tau_{P_4} \equiv 1$, $ZC_1(P_4) = 4$, and $ZC_2(P_4) = 3$) and the
   four-cycle `cycleGraph 4` ($C_4$, where $\tau_{C_4} \equiv 1$, $ZC_1(C_4) = 4$, and
   $ZC_2(C_4) = 4$), illustrating separation of $P_4$ and $C_4$ by $ZC_2$ and non-monotonicity of
   both indices under spanning-subgraph inclusion $P_4 \le C_4 \le K_4$.

## Main declarations

- `SimpleGraph.secondDegree`, `SimpleGraph.secondDegree_def`, `SimpleGraph.dist_eq_two_iff`,
  `SimpleGraph.secondDegree_eq_card_biUnion_sdiff`, `SimpleGraph.secondDegree_bot`,
  `SimpleGraph.secondDegree_top`, `SimpleGraph.secondDegree_add_degree_add_one_le_card`,
  `SimpleGraph.secondDegree_le_card_sub_one`,
  `SimpleGraph.secondDegree_eq_zero_of_degree_eq_zero`,
  `SimpleGraph.secondDegree_eq_zero_of_subsingleton`, `SimpleGraph.Iso.secondDegree_eq`.
- `SimpleGraph.firstZagrebConnectionIndexNat`, `SimpleGraph.firstZagrebConnectionIndexNat_def`,
  `SimpleGraph.firstZagrebConnectionIndex`, `SimpleGraph.firstZagrebConnectionIndex_def`,
  `SimpleGraph.natCast_firstZagrebConnectionIndexNat`,
  `SimpleGraph.firstZagrebConnectionIndex_nonneg`,
  `SimpleGraph.firstZagrebConnectionIndexNat_bot`, `SimpleGraph.firstZagrebConnectionIndex_bot`,
  `SimpleGraph.firstZagrebConnectionIndexNat_top`, `SimpleGraph.firstZagrebConnectionIndex_top`,
  `SimpleGraph.firstZagrebConnectionIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.firstZagrebConnectionIndex_le_card_cube`,
  `SimpleGraph.Iso.firstZagrebConnectionIndexNat_eq`,
  `SimpleGraph.Iso.firstZagrebConnectionIndex_eq`.
- `SimpleGraph.secondZagrebConnectionIndexNat`, `SimpleGraph.secondZagrebConnectionIndexNat_def`,
  `SimpleGraph.secondZagrebConnectionIndex`, `SimpleGraph.secondZagrebConnectionIndex_def`,
  `SimpleGraph.natCast_secondZagrebConnectionIndexNat`,
  `SimpleGraph.secondZagrebConnectionIndex_nonneg`,
  `SimpleGraph.secondZagrebConnectionIndexNat_bot`, `SimpleGraph.secondZagrebConnectionIndex_bot`,
  `SimpleGraph.secondZagrebConnectionIndexNat_top`, `SimpleGraph.secondZagrebConnectionIndex_top`,
  `SimpleGraph.secondZagrebConnectionIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.secondZagrebConnectionIndex_le_card_pow_four`,
  `SimpleGraph.Iso.secondZagrebConnectionIndexNat_eq`,
  `SimpleGraph.Iso.secondZagrebConnectionIndex_eq`.
- `SimpleGraph.secondDegree_pathGraph_four`,
  `SimpleGraph.firstZagrebConnectionIndexNat_pathGraph_four`,
  `SimpleGraph.firstZagrebConnectionIndex_pathGraph_four`,
  `SimpleGraph.secondZagrebConnectionIndexNat_pathGraph_four`,
  `SimpleGraph.secondZagrebConnectionIndex_pathGraph_four`,
  `SimpleGraph.secondDegree_cycleGraph_four`,
  `SimpleGraph.firstZagrebConnectionIndexNat_cycleGraph_four`,
  `SimpleGraph.firstZagrebConnectionIndex_cycleGraph_four`,
  `SimpleGraph.secondZagrebConnectionIndexNat_cycleGraph_four`,
  `SimpleGraph.secondZagrebConnectionIndex_cycleGraph_four`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Second Vertex Degree -/

section SecondDegree

variable {V W : Type*}

/-- Characterization of shortest-path distance `2` in a simple graph: `G.dist v w = 2` if and
only if `v ≠ w`, `v` and `w` are not adjacent, and `v` and `w` share a common neighbor. -/
theorem dist_eq_two_iff {G : SimpleGraph V} {v w : V} :
    G.dist v w = 2 ↔ v ≠ w ∧ ¬ G.Adj v w ∧ ∃ u : V, G.Adj v u ∧ G.Adj u w := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      simp at h
    · intro hadj
      rw [G.dist_eq_one_iff_adj.mpr hadj] at h
      omega
    · have hr : G.Reachable v w := Reachable.of_dist_ne_zero (by omega)
      obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
      rw [h] at hp
      cases p with
      | nil => simp at hp
      | @cons _ u _ hvu q =>
        cases q with
        | nil => simp at hp
        | @cons _ z _ huw r =>
          cases r with
          | nil => exact ⟨u, hvu, huw⟩
          | cons _ _ => simp at hp
  · rintro ⟨hne, hnadj, u, hvu, huw⟩
    let p : G.Walk v w := Walk.cons hvu (Walk.cons huw Walk.nil)
    have hr : G.Reachable v w := ⟨p⟩
    have hle : G.dist v w ≤ 2 := G.dist_le p
    have hgt : 1 < G.dist v w := hr.one_lt_dist_of_ne_of_not_adj hne hnadj
    omega

/-- The **second vertex degree** $\tau_G(v)$ of a vertex `v` in a finite simple graph `G`, defined
as the number of vertices at shortest-path distance `2` from `v`. -/
noncomputable def secondDegree (G : SimpleGraph V) [Fintype V] (v : V) : ℕ := by
  classical
  exact #{w ∈ Finset.univ | G.dist v w = 2}

/-- Definitional expansion of `SimpleGraph.secondDegree` as the cardinality of the set of vertices
at shortest-path distance `2` from `v`. -/
theorem secondDegree_def (G : SimpleGraph V) [Fintype V] (v : V) :
    G.secondDegree v = #{w ∈ Finset.univ | G.dist v w = 2} := by
  classical
  unfold secondDegree
  congr 1

/-- Computable two-hop neighborhood formula for `SimpleGraph.secondDegree`: when `[DecidableEq V]`
is available, $\tau_G(v) = |(N_G(N_G(v))) \setminus (\{v\} \cup N_G(v))|$. -/
theorem secondDegree_eq_card_biUnion_sdiff (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] (v : V) :
    G.secondDegree v =
      (((G.neighborFinset v).biUnion fun u ↦ G.neighborFinset u) \
        insert v (G.neighborFinset v)).card := by
  rw [secondDegree_def]
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_biUnion,
    mem_neighborFinset, Finset.mem_insert, not_or, dist_eq_two_iff]
  tauto

/-- In the edgeless graph `⊥`, every vertex has second degree `0`. -/
@[simp, grind =]
theorem secondDegree_bot [Fintype V] (v : V) : (⊥ : SimpleGraph V).secondDegree v = 0 := by
  rw [secondDegree_def]
  simp

/-- In the complete graph `⊤`, every vertex has second degree `0`. -/
@[simp, grind =]
theorem secondDegree_top [Fintype V] (v : V) : (⊤ : SimpleGraph V).secondDegree v = 0 := by
  classical
  rw [secondDegree_def]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ h ↦ ?_)
  by_cases hvw : v = w
  · subst hvw; simp at h
  · rw [dist_top_of_ne hvw] at h; omega

/-- Disjointness of `v`, its first neighborhood $N_G(v)$, and its distance-`2` neighborhood yields
$\tau_G(v) + d_G(v) + 1 \le |V|$. -/
theorem secondDegree_add_degree_add_one_le_card (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] (v : V) :
    G.secondDegree v + G.degree v + 1 ≤ Fintype.card V := by
  classical
  rw [secondDegree_def, ← G.card_neighborFinset_eq_degree]
  let S₂ : Finset V := {w ∈ Finset.univ | G.dist v w = 2}
  let N : Finset V := G.neighborFinset v
  have hdisj₁ : Disjoint S₂ N := by
    rw [Finset.disjoint_left]
    intro w hw₂ hwN
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
    rw [G.mem_neighborFinset, ← G.dist_eq_one_iff_adj] at hwN
    omega
  have hvS₂ : v ∉ S₂ := by
    simp [S₂]
  have hvN : v ∉ N := by
    simp [N]
  have hdisj₂ : Disjoint (S₂ ∪ N) {v} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union]
    exact not_or.mpr ⟨hvS₂, hvN⟩
  have hcard : (S₂ ∪ N ∪ {v}).card = S₂.card + N.card + 1 := by
    rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
      Finset.card_singleton]
  calc S₂.card + N.card + 1 = (S₂ ∪ N ∪ {v}).card := hcard.symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
    _ = Fintype.card V := Finset.card_univ

/-- Upper bound $\tau_G(v) \le |V| - 1$ on the second vertex degree. -/
theorem secondDegree_le_card_sub_one (G : SimpleGraph V) [Fintype V] (v : V) :
    G.secondDegree v ≤ Fintype.card V - 1 := by
  classical
  have h := G.secondDegree_add_degree_add_one_le_card v
  omega

/-- Every isolated vertex (`G.degree v = 0`) has second vertex degree `0`. -/
theorem secondDegree_eq_zero_of_degree_eq_zero {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = 0) : G.secondDegree v = 0 := by
  classical
  rw [secondDegree_def]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w _ hw ↦ ?_)
  obtain ⟨_, _, u, hvu, _⟩ := dist_eq_two_iff.mp hw
  have hpos : 0 < G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu⟩
  omega

/-- On any graph with at most one vertex (`[Subsingleton V]`), every vertex has second degree `0`.
-/
theorem secondDegree_eq_zero_of_subsingleton (G : SimpleGraph V) [Fintype V]
    [Subsingleton V] (v : V) : G.secondDegree v = 0 := by
  have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
  have hle := G.secondDegree_le_card_sub_one v
  omega

/-- Graph isomorphisms preserve second vertex degrees: `H.secondDegree (e v) = G.secondDegree v`.
-/
theorem Iso.secondDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : H.secondDegree (e v) = G.secondDegree v := by
  classical
  rw [secondDegree_def, secondDegree_def]
  refine Finset.card_bij (fun w _ ↦ e.symm w)
    (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun u hu ↦ ⟨e u, ?_, e.symm_apply_apply u⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hw' : H.dist (e v) (e (e.symm w)) = 2 := by simpa using hw
    exact (e.dist_eq v (e.symm w)).symm.trans hw'
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [e.dist_eq]
    exact hu

end SecondDegree

/-! ### 2. First and Second Zagreb Connection Indices -/

section FirstConnectionIndex

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The natural-valued **first Zagreb connection index**
$ZC_1^{\mathbb{N}}(G) = \sum_{v \in V} \tau_G(v)^2$. -/
noncomputable def firstZagrebConnectionIndexNat : ℕ :=
  ∑ v : V, G.secondDegree v ^ 2

/-- Definitional expansion of `SimpleGraph.firstZagrebConnectionIndexNat`. -/
theorem firstZagrebConnectionIndexNat_def :
    G.firstZagrebConnectionIndexNat = ∑ v : V, G.secondDegree v ^ 2 := by
  unfold firstZagrebConnectionIndexNat
  rfl

/-- The real-valued **first Zagreb connection index** (first leap Zagreb index)
$ZC_1(G) = \sum_{v \in V} \tau_G(v)^2$. -/
noncomputable def firstZagrebConnectionIndex : ℝ :=
  ∑ v : V, (G.secondDegree v : ℝ) ^ 2

/-- Definitional expansion of `SimpleGraph.firstZagrebConnectionIndex`. -/
theorem firstZagrebConnectionIndex_def :
    G.firstZagrebConnectionIndex = ∑ v : V, (G.secondDegree v : ℝ) ^ 2 := by
  unfold firstZagrebConnectionIndex
  rfl

/-- Natural-to-real cast bridge for `SimpleGraph.firstZagrebConnectionIndexNat`. -/
@[simp]
theorem natCast_firstZagrebConnectionIndexNat :
    (G.firstZagrebConnectionIndexNat : ℝ) = G.firstZagrebConnectionIndex := by
  simp [firstZagrebConnectionIndexNat_def, firstZagrebConnectionIndex_def]

/-- Nonnegativity of `SimpleGraph.firstZagrebConnectionIndex`. -/
theorem firstZagrebConnectionIndex_nonneg : 0 ≤ G.firstZagrebConnectionIndex := by
  rw [← G.natCast_firstZagrebConnectionIndexNat]
  exact Nat.cast_nonneg _

/-- Global polynomial upper bound $ZC_1(G) \le |V|^3$. -/
theorem firstZagrebConnectionIndex_le_card_cube :
    G.firstZagrebConnectionIndex ≤ (Fintype.card V : ℝ) ^ 3 := by
  rw [firstZagrebConnectionIndex_def]
  calc ∑ v : V, (G.secondDegree v : ℝ) ^ 2
      ≤ ∑ _v : V, (Fintype.card V : ℝ) ^ 2 :=
        Finset.sum_le_sum fun v _ ↦ pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr ((G.secondDegree_le_card_sub_one v).trans (Nat.sub_le _ _))) 2
    _ = (Fintype.card V : ℝ) ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end FirstConnectionIndex

section SecondConnectionIndex

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma card_edgeFinset_le_sq_conn : (#G.edgeFinset : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V * Fintype.card V := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  exact_mod_cast (G.card_edgeFinset_le_card_choose_two.trans h2).trans_eq (sq _).symm

/-- The natural-valued **second Zagreb connection index**
$ZC_2^{\mathbb{N}}(G) = \sum_{\{u, v\} \in E(G)} \tau_G(u)\,\tau_G(v)$. -/
noncomputable def secondZagrebConnectionIndexNat : ℕ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v, fun _ _ ↦ mul_comm _ _⟩ e

/-- Definitional expansion of `SimpleGraph.secondZagrebConnectionIndexNat`. -/
theorem secondZagrebConnectionIndexNat_def :
    G.secondZagrebConnectionIndexNat =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v, fun _ _ ↦ mul_comm _ _⟩ e := by
  unfold secondZagrebConnectionIndexNat
  rfl

/-- The real-valued **second Zagreb connection index** (second leap Zagreb index)
$ZC_2(G) = \sum_{\{u, v\} \in E(G)} \tau_G(u)\,\tau_G(v)$. -/
noncomputable def secondZagrebConnectionIndex : ℝ :=
  G.edgeWeightSum (fun u v ↦ (G.secondDegree u : ℝ) * (G.secondDegree v : ℝ))
    (fun _ _ ↦ mul_comm _ _)

/-- Definitional expansion of `SimpleGraph.secondZagrebConnectionIndex`. -/
theorem secondZagrebConnectionIndex_def :
    G.secondZagrebConnectionIndex =
      G.edgeWeightSum (fun u v ↦ (G.secondDegree u : ℝ) * (G.secondDegree v : ℝ))
        (fun _ _ ↦ mul_comm _ _) := by
  unfold secondZagrebConnectionIndex
  rfl

/-- Natural-to-real cast bridge for `SimpleGraph.secondZagrebConnectionIndexNat`. -/
@[simp]
theorem natCast_secondZagrebConnectionIndexNat :
    (G.secondZagrebConnectionIndexNat : ℝ) = G.secondZagrebConnectionIndex := by
  rw [secondZagrebConnectionIndexNat_def, secondZagrebConnectionIndex_def, edgeWeightSum_def,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp

/-- Nonnegativity of `SimpleGraph.secondZagrebConnectionIndex`. -/
theorem secondZagrebConnectionIndex_nonneg : 0 ≤ G.secondZagrebConnectionIndex := by
  rw [← G.natCast_secondZagrebConnectionIndexNat]
  exact Nat.cast_nonneg _

/-- Global polynomial upper bound $ZC_2(G) \le |V|^4$. -/
theorem secondZagrebConnectionIndex_le_card_pow_four :
    G.secondZagrebConnectionIndex ≤ (Fintype.card V : ℝ) ^ 4 := by
  have htau : ∀ v : V, (G.secondDegree v : ℝ) ≤ (Fintype.card V : ℝ) := fun v ↦
    Nat.cast_le.mpr ((G.secondDegree_le_card_sub_one v).trans (Nat.sub_le _ _))
  rw [secondZagrebConnectionIndex_def]
  calc G.edgeWeightSum (fun u v ↦ (G.secondDegree u : ℝ) * (G.secondDegree v : ℝ))
          (fun _ _ ↦ mul_comm _ _)
      ≤ (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        (G.edgeWeightSum_le_edgeWeightSum _ (fun _ _ ↦ rfl) (fun _ _ _ ↦
          mul_le_mul (htau _) (htau _) (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans_eq
          (G.edgeWeightSum_const _)
    _ ≤ (Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) :=
        mul_le_mul_of_nonneg_right G.card_edgeFinset_le_sq_conn (by positivity)
    _ = (Fintype.card V : ℝ) ^ 4 := by ring

end SecondConnectionIndex

section ConnectionSpecial

variable {V W : Type*} [Fintype V]

/-- On the edgeless graph `⊥`, `firstZagrebConnectionIndexNat` vanishes. -/
@[simp, grind =]
theorem firstZagrebConnectionIndexNat_bot :
    (⊥ : SimpleGraph V).firstZagrebConnectionIndexNat = 0 := by
  simp [firstZagrebConnectionIndexNat_def]

/-- On the edgeless graph `⊥`, `firstZagrebConnectionIndex` vanishes. -/
@[simp, grind =]
theorem firstZagrebConnectionIndex_bot :
    (⊥ : SimpleGraph V).firstZagrebConnectionIndex = 0 := by
  simp [firstZagrebConnectionIndex_def]

/-- On the edgeless graph `⊥`, `secondZagrebConnectionIndexNat` vanishes. -/
@[simp, grind =]
theorem secondZagrebConnectionIndexNat_bot :
    (⊥ : SimpleGraph V).secondZagrebConnectionIndexNat = 0 := by
  simp [secondZagrebConnectionIndexNat_def]

/-- On the edgeless graph `⊥`, `secondZagrebConnectionIndex` vanishes. -/
@[simp, grind =]
theorem secondZagrebConnectionIndex_bot :
    (⊥ : SimpleGraph V).secondZagrebConnectionIndex = 0 := by
  rw [secondZagrebConnectionIndex_def, edgeWeightSum_bot]

/-- On the complete graph `⊤`, `firstZagrebConnectionIndexNat` vanishes. -/
@[simp, grind =]
theorem firstZagrebConnectionIndexNat_top :
    (⊤ : SimpleGraph V).firstZagrebConnectionIndexNat = 0 := by
  simp [firstZagrebConnectionIndexNat_def]

/-- On the complete graph `⊤`, `firstZagrebConnectionIndex` vanishes. -/
@[simp, grind =]
theorem firstZagrebConnectionIndex_top :
    (⊤ : SimpleGraph V).firstZagrebConnectionIndex = 0 := by
  simp [firstZagrebConnectionIndex_def]

/-- On the complete graph `⊤`, `secondZagrebConnectionIndexNat` vanishes. -/
@[simp, grind =]
theorem secondZagrebConnectionIndexNat_top [DecidableEq V] :
    (⊤ : SimpleGraph V).secondZagrebConnectionIndexNat = 0 := by
  rw [secondZagrebConnectionIndexNat_def]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => simp

/-- On the complete graph `⊤`, `secondZagrebConnectionIndex` vanishes. -/
@[simp, grind =]
theorem secondZagrebConnectionIndex_top [DecidableEq V] :
    (⊤ : SimpleGraph V).secondZagrebConnectionIndex = 0 := by
  rw [← natCast_secondZagrebConnectionIndexNat, secondZagrebConnectionIndexNat_top, Nat.cast_zero]

/-- On any graph with `[Subsingleton V]`, `firstZagrebConnectionIndex` vanishes. -/
theorem firstZagrebConnectionIndex_eq_zero_of_subsingleton (G : SimpleGraph V) [Subsingleton V] :
    G.firstZagrebConnectionIndex = 0 := by
  simp [firstZagrebConnectionIndex_def, G.secondDegree_eq_zero_of_subsingleton]

/-- On any graph with `[Subsingleton V]`, `secondZagrebConnectionIndex` vanishes. -/
theorem secondZagrebConnectionIndex_eq_zero_of_subsingleton (G : SimpleGraph V)
    [DecidableRel G.Adj] [Subsingleton V] : G.secondZagrebConnectionIndex = 0 := by
  simp [secondZagrebConnectionIndex_def, G.secondDegree_eq_zero_of_subsingleton]

/-- Graph isomorphisms preserve `SimpleGraph.firstZagrebConnectionIndexNat`. -/
theorem Iso.firstZagrebConnectionIndexNat_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.firstZagrebConnectionIndexNat = H.firstZagrebConnectionIndexNat := by
  rw [firstZagrebConnectionIndexNat_def, firstZagrebConnectionIndexNat_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  simp [e.secondDegree_eq v]

/-- Graph isomorphisms preserve `SimpleGraph.firstZagrebConnectionIndex`. -/
theorem Iso.firstZagrebConnectionIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.firstZagrebConnectionIndex = H.firstZagrebConnectionIndex := by
  rw [← G.natCast_firstZagrebConnectionIndexNat, ← H.natCast_firstZagrebConnectionIndexNat,
    e.firstZagrebConnectionIndexNat_eq]

/-- Graph isomorphisms preserve `SimpleGraph.secondZagrebConnectionIndexNat`. -/
theorem Iso.secondZagrebConnectionIndexNat_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.secondZagrebConnectionIndexNat = H.secondZagrebConnectionIndexNat := by
  rw [secondZagrebConnectionIndexNat_def, secondZagrebConnectionIndexNat_def]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ H.mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with | _ u v => exact e.map_adj_iff.mpr (G.mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ (Sym2.map.injective e.injective) h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, G.mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff.mpr (H.mem_edgeFinset.mp hb), by
      induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by
      induction a using Sym2.ind with
      | _ u v => simp [e.secondDegree_eq])

/-- Graph isomorphisms preserve `SimpleGraph.secondZagrebConnectionIndex`. -/
theorem Iso.secondZagrebConnectionIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.secondZagrebConnectionIndex = H.secondZagrebConnectionIndex := by
  rw [← G.natCast_secondZagrebConnectionIndexNat, ← H.natCast_secondZagrebConnectionIndexNat,
    e.secondZagrebConnectionIndexNat_eq]

end ConnectionSpecial

/-! ### 3. Concrete Non-Degenerate Witnesses on `Fin 4` -/

section Witnesses

private lemma card_edgeFinset_pathGraph_four : #(pathGraph 4).edgeFinset = 3 := by
  have hsum := (pathGraph 4).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ i : Fin 4, (pathGraph 4).degree i = 6 := by decide
  omega

private lemma card_edgeFinset_cycleGraph_four : #(cycleGraph 4).edgeFinset = 4 := by
  have hsum := (cycleGraph 4).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ i : Fin 4, (cycleGraph 4).degree i = 8 := by decide
  omega

/-- Every vertex of the four-vertex path graph `pathGraph 4` has second degree `1`. -/
theorem secondDegree_pathGraph_four (i : Fin 4) : (pathGraph 4).secondDegree i = 1 := by
  rw [secondDegree_eq_card_biUnion_sdiff]
  revert i
  decide

/-- Natural-valued first Zagreb connection index on `P₄`:
`(pathGraph 4).firstZagrebConnectionIndexNat = 4`. -/
theorem firstZagrebConnectionIndexNat_pathGraph_four :
    (pathGraph 4).firstZagrebConnectionIndexNat = 4 := by
  simp [firstZagrebConnectionIndexNat_def, secondDegree_pathGraph_four]

/-- Real-valued first Zagreb connection index on `P₄`:
`(pathGraph 4).firstZagrebConnectionIndex = 4`. -/
theorem firstZagrebConnectionIndex_pathGraph_four :
    (pathGraph 4).firstZagrebConnectionIndex = 4 := by
  rw [← natCast_firstZagrebConnectionIndexNat, firstZagrebConnectionIndexNat_pathGraph_four]
  norm_num

/-- Natural-valued second Zagreb connection index on `P₄`:
`(pathGraph 4).secondZagrebConnectionIndexNat = 3`. -/
theorem secondZagrebConnectionIndexNat_pathGraph_four :
    (pathGraph 4).secondZagrebConnectionIndexNat = 3 := by
  rw [secondZagrebConnectionIndexNat_def,
    Finset.sum_congr rfl (g := fun _ ↦ 1) fun e _ ↦ by
      induction e using Sym2.ind with
      | _ u v => simp [secondDegree_pathGraph_four],
    Finset.sum_const, smul_eq_mul, mul_one, card_edgeFinset_pathGraph_four]

/-- Real-valued second Zagreb connection index on `P₄`:
`(pathGraph 4).secondZagrebConnectionIndex = 3`. -/
theorem secondZagrebConnectionIndex_pathGraph_four :
    (pathGraph 4).secondZagrebConnectionIndex = 3 := by
  rw [← natCast_secondZagrebConnectionIndexNat, secondZagrebConnectionIndexNat_pathGraph_four]
  norm_num

/-- Every vertex of the four-cycle graph `cycleGraph 4` has second degree `1`. -/
theorem secondDegree_cycleGraph_four (i : Fin 4) : (cycleGraph 4).secondDegree i = 1 := by
  rw [secondDegree_eq_card_biUnion_sdiff]
  revert i
  decide

/-- Natural-valued first Zagreb connection index on `C₄`:
`(cycleGraph 4).firstZagrebConnectionIndexNat = 4`. -/
theorem firstZagrebConnectionIndexNat_cycleGraph_four :
    (cycleGraph 4).firstZagrebConnectionIndexNat = 4 := by
  simp [firstZagrebConnectionIndexNat_def, secondDegree_cycleGraph_four]

/-- Real-valued first Zagreb connection index on `C₄`:
`(cycleGraph 4).firstZagrebConnectionIndex = 4`. -/
theorem firstZagrebConnectionIndex_cycleGraph_four :
    (cycleGraph 4).firstZagrebConnectionIndex = 4 := by
  rw [← natCast_firstZagrebConnectionIndexNat, firstZagrebConnectionIndexNat_cycleGraph_four]
  norm_num

/-- Natural-valued second Zagreb connection index on `C₄`:
`(cycleGraph 4).secondZagrebConnectionIndexNat = 4`. -/
theorem secondZagrebConnectionIndexNat_cycleGraph_four :
    (cycleGraph 4).secondZagrebConnectionIndexNat = 4 := by
  rw [secondZagrebConnectionIndexNat_def,
    Finset.sum_congr rfl (g := fun _ ↦ 1) fun e _ ↦ by
      induction e using Sym2.ind with
      | _ u v => simp [secondDegree_cycleGraph_four],
    Finset.sum_const, smul_eq_mul, mul_one, card_edgeFinset_cycleGraph_four]

/-- Real-valued second Zagreb connection index on `C₄`:
`(cycleGraph 4).secondZagrebConnectionIndex = 4`. -/
theorem secondZagrebConnectionIndex_cycleGraph_four :
    (cycleGraph 4).secondZagrebConnectionIndex = 4 := by
  rw [← natCast_secondZagrebConnectionIndexNat, secondZagrebConnectionIndexNat_cycleGraph_four]
  norm_num

end Witnesses

end SimpleGraph

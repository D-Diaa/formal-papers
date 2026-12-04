/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.DegreePair
public import PaperLib.Combinatorics.TopologicalIndex.Ratio
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb

/-!
# Sigma-Irregularity Index

Unified (under standard Lean axioms) theory of the **sigma-irregularity index**
$\sigma(G) = \sum_{\{u, v\} \in E(G)} (d_u - d_v)^2$ (Albertson-type quadratic irregularity,
Abdo–Dimitrov–Gutman 2019) on finite simple graphs `G : SimpleGraph V`
(`[Fintype V] [DecidableRel G.Adj]`):

1. **Definition, algebraic identities, and regularity characterization**: `SimpleGraph.sigmaIndex`
   with definitional unfolding `sigmaIndex_def`, edgeless vanishing `sigmaIndex_bot`,
   nonnegativity `sigmaIndex_nonneg`, Zagreb–forgotten decomposition
   `sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex` ($\sigma(G) = F(G) - 2 M_2(G)$),
   upper bound `sigmaIndex_le_forgottenIndex`, bridge to `SimpleGraph.degreeTopologicalIndex`
   (`sigmaIndex_eq_degreeTopologicalIndex`), grouped edge degree-pair reduction
   `sigmaIndex_eq_sum_edgeDegreePairCount`, zero/positivity characterizations
   (`sigmaIndex_eq_zero_iff_forall_adj_degree_eq`, `sigmaIndex_pos_iff_exists_adj_degree_ne`),
   connected regularity equivalence (`Connected.sigmaIndex_eq_zero_iff`,
   `sigmaIndex_pos_of_connected_not_isRegular`), regular/`⊤` vanishing
   (`IsRegularOfDegree.sigmaIndex_eq_zero`, `IsRegular.sigmaIndex_eq_zero`, `sigmaIndex_top`), and
   graph isomorphism invariance (`Iso.sigmaIndex_eq`).
2. **Exact family evaluations**: `(r, s)`-semiregular bipartite graphs
   (`IsSemiregularBipartite.sigmaIndex_eq`), cycle graphs `cycleGraph m` for `3 ≤ m`
   (`sigmaIndex_cycleGraph`), star graphs `starGraph r` (`sigmaIndex_starGraph`), and path graphs
   `pathGraph l` for `3 ≤ l` (`sigmaIndex_pathGraph`) with boundary cases `l = 2`
   (`sigmaIndex_pathGraph_two`) and `l ≤ 1` (`sigmaIndex_pathGraph_of_le_one`).
3. **Concrete `[Nontrivial]` witnesses on `Fin 3`**: explicit evaluations on `pathGraph 3` ($P_3$),
   `⊤ : SimpleGraph (Fin 3)` ($K_3$), and `⊥ : SimpleGraph (Fin 3)` ($\overline{K}_3$), together
   with the non-monotonicity witness `sigmaIndex_pathGraph_three_gt_top` showing `P₃ ≤ K₃` while
   `σ(K₃) = 0 < 2 = σ(P₃)`.

## Main declarations

- `SimpleGraph.sigmaIndex`, `SimpleGraph.sigmaIndex_def`, `SimpleGraph.sigmaIndex_bot`,
  `SimpleGraph.sigmaIndex_nonneg`,
  `SimpleGraph.sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex`,
  `SimpleGraph.sigmaIndex_le_forgottenIndex`, `SimpleGraph.sigmaIndex_eq_degreeTopologicalIndex`,
  `SimpleGraph.sigmaIndex_eq_sum_edgeDegreePairCount`,
  `SimpleGraph.sigmaIndex_eq_zero_iff_forall_adj_degree_eq`,
  `SimpleGraph.sigmaIndex_pos_iff_exists_adj_degree_ne`,
  `SimpleGraph.Connected.sigmaIndex_eq_zero_iff`,
  `SimpleGraph.sigmaIndex_pos_of_connected_not_isRegular`,
  `SimpleGraph.IsRegularOfDegree.sigmaIndex_eq_zero`, `SimpleGraph.IsRegular.sigmaIndex_eq_zero`,
  `SimpleGraph.sigmaIndex_top`, `SimpleGraph.Iso.sigmaIndex_eq`.
- `SimpleGraph.IsSemiregularBipartite.sigmaIndex_eq`, `SimpleGraph.sigmaIndex_cycleGraph`,
  `SimpleGraph.sigmaIndex_starGraph`, `SimpleGraph.sigmaIndex_pathGraph`,
  `SimpleGraph.sigmaIndex_pathGraph_two`, `SimpleGraph.sigmaIndex_pathGraph_of_le_one`.
- `SimpleGraph.sigmaIndex_pathGraph_three`, `SimpleGraph.sigmaIndex_top_fin_three`,
  `SimpleGraph.sigmaIndex_bot_fin_three`, `SimpleGraph.sigmaIndex_pathGraph_three_gt_top`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Definition, Algebraic Identities, and Regularity Characterization -/

section Basic

variable {V W : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- The **sigma-irregularity index**
$\sigma(G) = \sum_{\{u, v\} \in E(G)} (d_u - d_v)^2$ of a finite simple graph `G`. -/
def sigmaIndex : ℝ :=
  G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring)

/-- Definitional unfolding of `SimpleGraph.sigmaIndex` via `SimpleGraph.edgeDegreeSum`. -/
theorem sigmaIndex_def :
    G.sigmaIndex =
      G.edgeDegreeSum (fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2) (fun _ _ ↦ by ring) := rfl

/-- The sigma-irregularity index of the edgeless graph `⊥` is `0`. -/
@[simp, grind =]
theorem sigmaIndex_bot : (⊥ : SimpleGraph V).sigmaIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- The sigma-irregularity index of any finite simple graph is nonnegative. -/
theorem sigmaIndex_nonneg : 0 ≤ G.sigmaIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ sq_nonneg _

/-- Exact algebraic decomposition $\sigma(G) = F(G) - 2 M_2(G)$ expressing the sigma-irregularity
index in terms of the forgotten topological index and the second Zagreb index. -/
theorem sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex :
    G.sigmaIndex = G.forgottenIndex - 2 * G.secondZagrebIndex := by
  have h : G.sigmaIndex + 2 * G.secondZagrebIndex = G.forgottenIndex := by
    rw [sigmaIndex_def, forgottenIndex_def, secondZagrebIndex_def,
      ← G.edgeDegreeSum_mul_left 2, ← G.edgeDegreeSum_add]
    exact G.edgeDegreeSum_congr _ _ fun _ _ _ ↦ by ring
  linarith

/-- Upper comparison $\sigma(G) \le F(G)$. -/
theorem sigmaIndex_le_forgottenIndex : G.sigmaIndex ≤ G.forgottenIndex := by
  rw [G.sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex]
  linarith [G.secondZagrebIndex_nonneg]

/-- Bridge expressing `SimpleGraph.sigmaIndex` via `SimpleGraph.degreeTopologicalIndex`. -/
theorem sigmaIndex_eq_degreeTopologicalIndex :
    G.sigmaIndex = G.degreeTopologicalIndex (fun x y ↦ (x - y) ^ 2) := by
  rw [sigmaIndex_def,
    G.degreeTopologicalIndex_eq_edgeDegreeSum (fun x y ↦ (x - y) ^ 2) (fun _ _ ↦ by ring)]

/-- Grouped edge degree-pair formula for `SimpleGraph.sigmaIndex`: for any degree upper bound `B`
with `G.maxDegree ≤ B`,
$\sigma(G) = \sum_{i=1}^B \sum_{j=i}^B m_{i, j}(G) (i - j)^2$. -/
theorem sigmaIndex_eq_sum_edgeDegreePairCount {B : ℕ} (hB : G.maxDegree ≤ B) :
    G.sigmaIndex =
      ∑ i ∈ Finset.Icc 1 B, ∑ j ∈ Finset.Icc i B,
        (G.edgeDegreePairCount i j : ℝ) * ((i : ℝ) - (j : ℝ)) ^ 2 := by
  rw [sigmaIndex_def, G.edgeDegreeSum_eq_sum_edgeDegreePairCount hB]

/-- Vanishing characterization: `G.sigmaIndex = 0` if and only if every edge joins vertices of
equal degree. -/
theorem sigmaIndex_eq_zero_iff_forall_adj_degree_eq :
    G.sigmaIndex = 0 ↔ ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [sigmaIndex_def, edgeDegreeSum_def, edgeWeightSum_def,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with
      | _ u v => exact sq_nonneg ((G.degree u : ℝ) - (G.degree v : ℝ))]
  constructor
  · intro h u v huv
    have he := h s(u, v) (G.mem_edgeFinset.mpr huv)
    change ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0 at he
    exact Nat.cast_inj.mp (sub_eq_zero.mp (sq_eq_zero_iff.mp he))
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      change ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 = 0
      rw [h u v (G.mem_edgeFinset.mp he), sub_self, sq, mul_zero]

/-- Positivity characterization: `0 < G.sigmaIndex` if and only if some edge joins vertices of
distinct degrees. -/
theorem sigmaIndex_pos_iff_exists_adj_degree_ne :
    0 < G.sigmaIndex ↔ ∃ u v, G.Adj u v ∧ G.degree u ≠ G.degree v := by
  rw [lt_iff_le_and_ne, and_iff_right G.sigmaIndex_nonneg, ne_comm, ne_eq,
    G.sigmaIndex_eq_zero_iff_forall_adj_degree_eq]
  push Not
  rfl

/-- On a connected finite simple graph, `G.sigmaIndex = 0` if and only if `G` is regular. -/
theorem Connected.sigmaIndex_eq_zero_iff (hc : G.Connected) : G.sigmaIndex = 0 ↔ G.IsRegular := by
  rw [G.sigmaIndex_eq_zero_iff_forall_adj_degree_eq]
  exact ⟨fun h ↦ isRegular_of_forall_adj_degree_eq hc h, fun ⟨d, hd⟩ u v _ ↦ by rw [hd u, hd v]⟩

/-- Any connected non-regular finite simple graph has strictly positive sigma-irregularity index.
-/
theorem sigmaIndex_pos_of_connected_not_isRegular (hc : G.Connected) (hreg : ¬ G.IsRegular) :
    0 < G.sigmaIndex :=
  lt_of_le_of_ne G.sigmaIndex_nonneg (Ne.symm (mt hc.sigmaIndex_eq_zero_iff.mp hreg))

/-- On a `d`-regular finite simple graph, `G.sigmaIndex = 0`. -/
theorem IsRegularOfDegree.sigmaIndex_eq_zero {d : ℕ} (h : G.IsRegularOfDegree d) :
    G.sigmaIndex = 0 := by
  rw [sigmaIndex_def, h.edgeDegreeSum_eq]
  ring

/-- On any regular finite simple graph, `G.sigmaIndex = 0`. -/
theorem IsRegular.sigmaIndex_eq_zero (h : G.IsRegular) : G.sigmaIndex = 0 :=
  let ⟨_, hd⟩ := h
  hd.sigmaIndex_eq_zero

end Basic

section BasicSpecial

variable {V W : Type*} [Fintype V]

/-- The sigma-irregularity index of the complete graph `⊤` vanishes. -/
theorem sigmaIndex_top [DecidableEq V] : (⊤ : SimpleGraph V).sigmaIndex = 0 :=
  IsRegularOfDegree.top.sigmaIndex_eq_zero

/-- Graph isomorphisms preserve `SimpleGraph.sigmaIndex`. -/
theorem Iso.sigmaIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.sigmaIndex = H.sigmaIndex :=
  e.edgeDegreeSum_eq _ _

end BasicSpecial

/-! ### 2. Exact Family Evaluations -/

section Families

/-- Exact evaluation of `SimpleGraph.sigmaIndex` on `(r, s)`-semiregular bipartite graphs:
$\sigma(G) = |E(G)| (r - s)^2$. -/
theorem IsSemiregularBipartite.sigmaIndex_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r s : ℕ} (h : G.IsSemiregularBipartite r s) :
    G.sigmaIndex = (#G.edgeFinset : ℝ) * ((r : ℝ) - (s : ℝ)) ^ 2 := by
  rw [sigmaIndex_def, h.edgeDegreeSum_eq]

/-- For `3 ≤ m`, the sigma-irregularity index of `cycleGraph m` is `0`. -/
theorem sigmaIndex_cycleGraph {m : ℕ} (hm : 3 ≤ m) : (cycleGraph m).sigmaIndex = 0 := by
  rw [(cycleGraph m).sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex,
    forgottenIndex_cycleGraph hm, secondZagrebIndex_cycleGraph hm]
  ring

private lemma isSemiregularBipartite_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).IsSemiregularBipartite (Fintype.card V - 1) 1 := by
  refine ⟨{r}, {r}ᶜ, Set.union_compl_self {r}, IsBipartiteWith.starGraph r, ?_, ?_⟩
  · rintro u rfl
    exact degree_starGraph_center
  · intro w hw
    exact degree_starGraph_of_ne_center hw

private lemma card_edgeFinset_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    #(starGraph r).edgeFinset = Fintype.card V - 1 := by
  have hsum := (starGraph r).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (starGraph r).degree v) (Finset.mem_univ r),
    degree_starGraph_center,
    Finset.sum_congr rfl fun v hv ↦
      degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    smul_eq_mul, mul_one] at hsum
  omega

/-- Exact evaluation of `SimpleGraph.sigmaIndex` on the star graph `starGraph r`:
$\sigma(S_n) = (n - 1)(n - 2)^2$ (written uniformly via `Fintype.card V - 1`). -/
theorem sigmaIndex_starGraph {V : Type*} [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).sigmaIndex =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (((Fintype.card V - 1 : ℕ) : ℝ) - 1) ^ 2 := by
  rw [(isSemiregularBipartite_starGraph r).sigmaIndex_eq, card_edgeFinset_starGraph r,
    Nat.cast_one]

/-- For `3 ≤ l`, the sigma-irregularity index of `pathGraph l` is `2`. -/
theorem sigmaIndex_pathGraph {l : ℕ} (hl : 3 ≤ l) : (pathGraph l).sigmaIndex = 2 := by
  rw [(pathGraph l).sigmaIndex_eq_forgottenIndex_sub_two_mul_secondZagrebIndex,
    forgottenIndex_pathGraph (by omega), secondZagrebIndex_pathGraph hl]
  ring

/-- Boundary evaluation on `pathGraph 2` ($P_2 \cong K_2$): `(pathGraph 2).sigmaIndex = 0`. -/
theorem sigmaIndex_pathGraph_two : (pathGraph 2).sigmaIndex = 0 := by
  rw [sigmaIndex_eq_zero_iff_forall_adj_degree_eq]
  decide

/-- For `l ≤ 1`, the sigma-irregularity index of `pathGraph l` vanishes. -/
theorem sigmaIndex_pathGraph_of_le_one {l : ℕ} (hl : l ≤ 1) : (pathGraph l).sigmaIndex = 0 := by
  have : Subsingleton (Fin l) := Fin.subsingleton_iff_le_one.mpr hl
  rw [sigmaIndex_def, edgeDegreeSum_eq_zero_of_subsingleton]

end Families

/-! ### 3. Concrete `[Nontrivial]` Witnesses on `Fin 3` -/

section Witnesses

/-- Concrete positive witness on `P₃`: `(pathGraph 3).sigmaIndex = 2`. -/
theorem sigmaIndex_pathGraph_three : (pathGraph 3).sigmaIndex = 2 :=
  sigmaIndex_pathGraph (le_refl 3)

/-- Concrete regular vanishing witness on `K₃`: `(⊤ : SimpleGraph (Fin 3)).sigmaIndex = 0`. -/
theorem sigmaIndex_top_fin_three : (⊤ : SimpleGraph (Fin 3)).sigmaIndex = 0 :=
  sigmaIndex_top

/-- Concrete edgeless vanishing witness on `K̄₃`: `(⊥ : SimpleGraph (Fin 3)).sigmaIndex = 0`. -/
theorem sigmaIndex_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).sigmaIndex = 0 :=
  sigmaIndex_bot

/-- Non-monotonicity witness on `Fin 3`: `pathGraph 3 ≤ ⊤`, whereas
`(⊤ : SimpleGraph (Fin 3)).sigmaIndex = 0 < 2 = (pathGraph 3).sigmaIndex`. -/
theorem sigmaIndex_pathGraph_three_gt_top :
    (pathGraph 3 ≤ (⊤ : SimpleGraph (Fin 3))) ∧
      (⊤ : SimpleGraph (Fin 3)).sigmaIndex < (pathGraph 3).sigmaIndex := by
  refine ⟨le_top, ?_⟩
  rw [sigmaIndex_top_fin_three, sigmaIndex_pathGraph_three]
  norm_num

end Witnesses

end SimpleGraph

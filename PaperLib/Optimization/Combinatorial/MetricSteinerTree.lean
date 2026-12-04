/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.Interval.Set.ProjIcc

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Metric Steiner Tree Reductions and Non-Expansive Projections

Reusable optimization foundations for metric graph embedding length, classical Steiner tree degree
reductions, and non-expansiveness under Hilbert convex projections and coordinatewise $\ell^p$ box
clamping:

1. **Metric embedding length**: `PaperLib.Optimization.SteinerTree.graphEmbedLength` sums
   `dist (pos u) (pos v)` over `H.edgeFinset` via `Sym2.lift`, obeying nonnegativity, isomorphism
   invariance, edge-addition and vertex-deletion decompositions, and contraction under arbitrary
   `1`-Lipschitz maps.
2. **Steiner degree bound and tree reduction**:
   `PaperLib.Optimization.SteinerTree.card_steiner_le_card_terminals_sub_two` proves
   `S.card + 2 ≤ T.card` for any finite tree partitioned into terminals `T` (`2 ≤ T.card`) and
   degree-`≥ 3` Steiner vertices `S`;
   `PaperLib.Optimization.SteinerTree.exists_reduced_steiner_tree_le_length` constructs a reduced
   tree on `W' ⊇ T` whose Steiner vertices all have degree `≥ 3`, with
   `W'.card - T.card + 2 ≤ T.card` and total length bounded by the original tree.
3. **Hilbert convex projection and $\ell^p$ box clamping**:
   `PaperLib.Optimization.SteinerTree.graphEmbedLength_hilbertProjection_le` applies
   `GameTheory.hilbertProjection` onto any nonempty complete convex set `C`, and
   `PaperLib.Optimization.SteinerTree.boxClamp` defines coordinatewise `Set.projIcc` clamping on
   `PiLp p (fun _ : ι ↦ ℝ)`, proving box membership, fixed points on the box, `1`-Lipschitz
   non-expansiveness `PaperLib.Optimization.SteinerTree.dist_boxClamp_le`, identification with
   `GameTheory.hilbertProjection` when `p = 2`, and total edge-length reduction.
4. **Concrete witnesses**: nontrivial witnesses on `EuclideanSpace ℝ (Fin 2)` and
   `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` exhibiting strict length reduction under degree-2 Steiner
   elimination and box clamping onto `[0, 1]^2`, together with exact tightness of the Steiner
   vertex bound on a four-vertex star.

## Main declarations

- `PaperLib.Optimization.SteinerTree.graphEmbedLength`, `graphEmbedLength_def`,
  `graphEmbedLength_bot`, `graphEmbedLength_nonneg`, `graphEmbedLength_iso`,
  `graphEmbedLength_le_of_lipschitzOne`, `graphEmbedLength_sup_edge`.
- `PaperLib.Optimization.SteinerTree.card_steiner_le_card_terminals_sub_two_of_degree_pos`,
  `card_steiner_le_card_terminals_sub_two`, `exists_reduced_steiner_tree_le_length`.
- `PaperLib.Optimization.SteinerTree.graphEmbedLength_hilbertProjection_le`,
  `exists_reduced_steiner_tree_hilbertProjection_le_length`, `boxClamp`, `boxClamp_def`,
  `boxClamp_apply`, `boxClamp_mem_box`, `boxClamp_eq_self`, `boxClamp_idem`, `dist_boxClamp_le`,
  `boxClamp_eq_hilbertProjection`, `graphEmbedLength_boxClamp_le`,
  `exists_reduced_steiner_tree_boxClamp_le_length`.
- `PaperLib.Optimization.SteinerTree.pathThreeEuclideanPos`,
  `pathGraph_three_strict_reduction_euclidean`,
  `exists_reduced_steiner_tree_pathGraph_three_strict`, `unitBoxOutEuclideanPos`,
  `unitBoxOutL1Pos`, `boxClamp_unitBox_fin2_strict_euclidean`,
  `hilbertProjection_unitBox_fin2_strict_euclidean`, `boxClamp_unitBox_fin2_strict_l1`,
  `starFin4`, `starFin4L1Pos`, `star_fin4_steiner_bound_tight_l1`.
-/

public section

open scoped ENNReal

namespace PaperLib.Optimization.SteinerTree

open SimpleGraph

/-! ### Metric Graph Embedding Length -/

section GraphEmbedLength

/-- Total metric edge length of a finite simple graph `H` embedded into a pseudometric space `E`
via `pos : W → E`, obtained by summing `dist (pos u) (pos v)` over `H.edgeFinset` via
`Sym2.lift`. -/
def graphEmbedLength {W E : Type*} [Fintype W] [PseudoMetricSpace E]
    (H : SimpleGraph W) [DecidableRel H.Adj] (pos : W → E) : ℝ :=
  ∑ e ∈ H.edgeFinset,
    Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e

/-- Definitional unfolding of `PaperLib.Optimization.SteinerTree.graphEmbedLength`. -/
theorem graphEmbedLength_def {W E : Type*} [Fintype W] [PseudoMetricSpace E]
    (H : SimpleGraph W) [DecidableRel H.Adj] (pos : W → E) :
    graphEmbedLength H pos =
      ∑ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e := by
  rfl

/-- The embedding length of an edgeless graph is `0`. -/
@[simp, grind =]
theorem graphEmbedLength_bot {W E : Type*} [Fintype W] [PseudoMetricSpace E] (pos : W → E) :
    graphEmbedLength (⊥ : SimpleGraph W) pos = 0 := by
  rw [graphEmbedLength_def]
  convert Finset.sum_empty
  convert edgeFinset_bot

/-- Metric graph embedding length is always nonnegative. -/
theorem graphEmbedLength_nonneg {W E : Type*} [Fintype W] [PseudoMetricSpace E]
    (H : SimpleGraph W) [DecidableRel H.Adj] (pos : W → E) :
    0 ≤ graphEmbedLength H pos := by
  rw [graphEmbedLength_def]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => exact dist_nonneg

private lemma graphEmbedLength_congr_decidable {W E : Type*} [Fintype W] [PseudoMetricSpace E]
    (H : SimpleGraph W) (h₁ h₂ : DecidableRel H.Adj) (pos : W → E) :
    @graphEmbedLength W E _ _ H h₁ pos = @graphEmbedLength W E _ _ H h₂ pos := by
  have heq : h₁ = h₂ := by funext a b; exact Subsingleton.elim _ _
  subst heq; rfl

/-- Graph isomorphism invariance of `PaperLib.Optimization.SteinerTree.graphEmbedLength`. -/
theorem graphEmbedLength_iso {W₁ W₂ E : Type*} [Fintype W₁] [Fintype W₂] [PseudoMetricSpace E]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    (φ : H₁ ≃g H₂) (pos₂ : W₂ → E) :
    graphEmbedLength H₁ (fun x ↦ pos₂ (φ x)) = graphEmbedLength H₂ pos₂ := by
  rw [graphEmbedLength_def, graphEmbedLength_def]
  refine Finset.sum_bij (fun e _ ↦ Sym2.map φ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ ?_)
    (fun e he ↦ ?_) (fun e _ ↦ ?_)
  · rw [mem_edgeFinset] at he ⊢; exact φ.toHom.map_mem_edgeSet he
  · exact Sym2.map.injective φ.injective h
  · refine ⟨Sym2.map φ.symm e, ?_, ?_⟩
    · rw [mem_edgeFinset] at he ⊢; exact φ.symm.toHom.map_mem_edgeSet he
    · rw [Sym2.map_map]; simp
  · induction e using Sym2.ind with | _ u v => simp

/-- Any `1`-Lipschitz map `f : E → F` does not increase
`PaperLib.Optimization.SteinerTree.graphEmbedLength`. -/
theorem graphEmbedLength_le_of_lipschitzOne {W E F : Type*} [Fintype W] [PseudoMetricSpace E]
    [PseudoMetricSpace F] (H : SimpleGraph W) [DecidableRel H.Adj] (pos : W → E) (f : E → F)
    (hf : ∀ x y : E, dist (f x) (f y) ≤ dist x y) :
    graphEmbedLength H (fun w ↦ f (pos w)) ≤ graphEmbedLength H pos := by
  rw [graphEmbedLength_def, graphEmbedLength_def]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simpa only [Sym2.lift_mk] using hf (pos u) (pos v)

/-- Adjoining a single new edge `s(u, v)` (`u ≠ v`, `¬ H.Adj u v`) increases `graphEmbedLength` by
`dist (pos u) (pos v)`. -/
theorem graphEmbedLength_sup_edge {W E : Type*} [Fintype W] [DecidableEq W] [PseudoMetricSpace E]
    (H : SimpleGraph W) [DecidableRel H.Adj] {u v : W} (huv : u ≠ v) (hnot : ¬ H.Adj u v)
    (pos : W → E) :
    graphEmbedLength (H ⊔ SimpleGraph.edge u v) pos =
      graphEmbedLength H pos + dist (pos u) (pos v) := by
  have heq : (H ⊔ SimpleGraph.edge u v).edgeFinset =
      Finset.cons s(u, v) H.edgeFinset (by simp [hnot]) := by
    ext e
    rw [mem_edgeFinset, Finset.mem_cons, mem_edgeFinset]
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, sup_adj, edge_adj, Sym2.eq_iff]
      constructor
      · rintro (hab | ⟨hpair, _⟩); exacts [Or.inr hab, Or.inl hpair]
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hab)
        exacts [Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩, Or.inr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩, Or.inl hab]
  rw [graphEmbedLength_def, graphEmbedLength_def]
  convert (by rw [heq, Finset.sum_cons, Sym2.lift_mk, add_comm] :
    ∑ e ∈ (H ⊔ SimpleGraph.edge u v).edgeFinset,
      Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e =
    ∑ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e +
      dist (pos u) (pos v))

/-- Vertex-deletion edge decomposition: removing a vertex `v` from `H` decreases
`graphEmbedLength H pos` by the sum of lengths of edges incident to `v`. -/
theorem graphEmbedLength_induce_compl_singleton_add {W E : Type*} [Fintype W] [DecidableEq W]
    [PseudoMetricSpace E] (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) (pos : W → E) :
    graphEmbedLength (H.induce ({v}ᶜ : Set W)) (fun x ↦ pos x.1) +
        ∑ u ∈ H.neighborFinset v, dist (pos v) (pos u) =
      graphEmbedLength H pos := by
  let f : Sym2 W → ℝ :=
    Sym2.lift ⟨fun a b ↦ dist (pos a) (pos b), fun a b ↦ dist_comm (pos a) (pos b)⟩
  have hsplit : ∑ e ∈ (H.deleteIncidenceSet v).edgeFinset, f e +
      ∑ e ∈ H.incidenceFinset v, f e = ∑ e ∈ H.edgeFinset, f e := by
    rw [edgeFinset_deleteIncidenceSet_eq_sdiff]
    exact Finset.sum_sdiff (H.incidenceFinset_subset v)
  have hind : graphEmbedLength (H.induce ({v}ᶜ : Set W)) (fun x ↦ pos x.1) =
      ∑ e ∈ (H.deleteIncidenceSet v).edgeFinset, f e := by
    rw [graphEmbedLength_def]
    have hmap : (H.induce ({v}ᶜ : Set W)).edgeFinset.map
        (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set W))).sym2Map =
        (H.deleteIncidenceSet v).edgeFinset := by
      rw [map_edgeFinset_induce, edgeFinset_deleteIncidenceSet_eq_filter]
      ext e
      simp only [Finset.mem_inter, Finset.mem_sym2_iff, Set.mem_toFinset, Set.mem_compl_iff,
        Set.mem_singleton_iff, Finset.mem_filter]
      exact and_congr_right fun _ ↦ ⟨fun h hv ↦ h v hv rfl, fun h a ha hav ↦ h (hav ▸ ha)⟩
    rw [← hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ a b => simp [f]
  have hinc : ∑ e ∈ H.incidenceFinset v, f e =
      ∑ u ∈ H.neighborFinset v, dist (pos v) (pos u) := by
    symm
    refine Finset.sum_bij (fun u _ ↦ s(v, u)) (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ _ h ↦ ?_)
      (fun e he ↦ ?_) (fun u _ ↦ by simp [f])
    · rw [mem_incidenceFinset, mk'_mem_incidenceSet_iff]
      exact ⟨(H.mem_neighborFinset v u).mp hu, Or.inl rfl⟩
    · rw [mem_neighborFinset] at hu₁; rw [Sym2.eq_iff] at h
      rcases h with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (hu₁.ne h.symm).elim
    · rw [mem_incidenceFinset] at he; obtain ⟨he_edge, hv_mem⟩ := he
      refine ⟨hv_mem.other, ?_, Sym2.other_spec hv_mem⟩
      rw [mem_neighborFinset, ← mem_edgeSet, Sym2.other_spec hv_mem]; exact he_edge
  rw [hind, ← hinc, hsplit, graphEmbedLength_def]

/-- Passing to the complement of a single vertex does not increase `graphEmbedLength`. -/
theorem graphEmbedLength_induce_le {W E : Type*} [Fintype W] [DecidableEq W] [PseudoMetricSpace E]
    (H : SimpleGraph W) [DecidableRel H.Adj] (v : W) (pos : W → E) :
    graphEmbedLength (H.induce ({v}ᶜ : Set W)) (fun x ↦ pos x.1) ≤ graphEmbedLength H pos := by
  have hadd := graphEmbedLength_induce_compl_singleton_add H v pos
  have hsum : 0 ≤ ∑ u ∈ H.neighborFinset v, dist (pos v) (pos u) :=
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  linarith

end GraphEmbedLength

/-! ### Steiner Degree Bound and Tree Reduction -/

section SteinerReduction

/-- Degree-sum bound for finite trees partitioned into terminals `T` of degree at least `1` and
Steiner vertices `S` of degree at least `3`: `S.card + 2 ≤ T.card`. -/
theorem card_steiner_le_card_terminals_sub_two_of_degree_pos {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsTree) {T S : Finset W}
    (hdisj : Disjoint T S) (huniv : T ∪ S = Finset.univ)
    (hT : ∀ t ∈ T, 1 ≤ H.degree t) (hS : ∀ s ∈ S, 3 ≤ H.degree s) :
    S.card + 2 ≤ T.card := by
  have hdeg_sum : ∑ w : W, H.degree w = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ w : W, H.degree w = ∑ t ∈ T, H.degree t + ∑ s ∈ S, H.degree s := by
    rw [← Finset.sum_union hdisj, huniv]
  have hlowT : T.card ≤ ∑ t ∈ T, H.degree t :=
    calc T.card = ∑ _t ∈ T, 1 := by simp
      _ ≤ ∑ t ∈ T, H.degree t := Finset.sum_le_sum hT
  have hlowS : 3 * S.card ≤ ∑ s ∈ S, H.degree s :=
    calc 3 * S.card = ∑ _s ∈ S, 3 := by simp [mul_comm]
      _ ≤ ∑ s ∈ S, H.degree s := Finset.sum_le_sum hS
  have hedge : H.edgeFinset.card + 1 = Fintype.card W := hH.card_edgeFinset
  have hcard : Fintype.card W = T.card + S.card := by
    rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]
  omega

private lemma one_le_degree_of_isTree_nontrivial {W : Type*} [Fintype W] [Nontrivial W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) (v : W) :
    1 ≤ H.degree v := by
  obtain ⟨w, hne⟩ := exists_ne v
  obtain ⟨p⟩ := hH.connected v w
  exact (p.adj_snd (Walk.not_nil_of_ne hne.symm)).degree_pos_left

/-- Classical Steiner vertex bound: in any finite tree `H` partitioned into `T` (`2 ≤ T.card`) and
`S` (`∀ s ∈ S, 3 ≤ H.degree s`), `S.card + 2 ≤ T.card`. -/
theorem card_steiner_le_card_terminals_sub_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsTree) {T S : Finset W}
    (hdisj : Disjoint T S) (huniv : T ∪ S = Finset.univ)
    (hT : 2 ≤ T.card) (hS : ∀ s ∈ S, 3 ≤ H.degree s) :
    S.card + 2 ≤ T.card := by
  have hcard_ge : 2 ≤ Fintype.card W := hT.trans (Finset.card_le_univ T)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact card_steiner_le_card_terminals_sub_two_of_degree_pos H hH hdisj huniv
    (fun t _ ↦ one_le_degree_of_isTree_nontrivial hH t) hS

private lemma not_adj_neighbors_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {v u₁ u₂ : V} (hu₁₂ : u₁ ≠ u₂) (hv₁ : G.Adj v u₁) (hv₂ : G.Adj v u₂) :
    ¬ G.Adj u₁ u₂ := by
  intro hadj
  have hp1 : (Walk.cons hadj .nil : G.Walk u₁ u₂).IsPath := Walk.IsPath.of_adj hadj
  have hp2 : (Walk.cons hv₁.symm (.cons hv₂ .nil) : G.Walk u₁ u₂).IsPath := by
    refine Walk.IsPath.mk' ?_; simp [hv₁.ne.symm, hu₁₂, hv₂.ne]
  have heq := congrArg (fun p : G.Path u₁ u₂ ↦ p.val.length)
    ((hG.subsingleton_path u₁ u₂).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
  simp at heq

private lemma bypass_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) {v u₁ u₂ : V} (hu₁₂ : u₁ ≠ u₂)
    (hneigh : G.neighborFinset v = {u₁, u₂}) :
    let hv₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp (hneigh ▸ by simp)
    let hv₂ : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp (hneigh ▸ by simp)
    ((G.induce ({v}ᶜ : Set V)) ⊔
      SimpleGraph.edge ⟨u₁, hv₁.ne.symm⟩ ⟨u₂, hv₂.ne.symm⟩).IsTree ∧
    ∀ {E : Type*} [PseudoMetricSpace E] (pos : V → E),
      graphEmbedLength ((G.induce ({v}ᶜ : Set V)) ⊔
          SimpleGraph.edge ⟨u₁, hv₁.ne.symm⟩ ⟨u₂, hv₂.ne.symm⟩) (fun x ↦ pos x.1) ≤
        graphEmbedLength G pos := by
  intro hv₁ hv₂
  let V₀ : Set V := ({v}ᶜ : Set V)
  let G₀ : SimpleGraph V₀ := G.induce V₀
  let u₁' : V₀ := ⟨u₁, hv₁.ne.symm⟩
  let u₂' : V₀ := ⟨u₂, hv₂.ne.symm⟩
  have hu₁₂' : u₁' ≠ u₂' := fun h ↦ hu₁₂ (congrArg Subtype.val h)
  have hnot_adj : ¬ G₀.Adj u₁' u₂' := not_adj_neighbors_of_isAcyclic hG.isAcyclic hu₁₂ hv₁ hv₂
  have hnot_reach : ¬ G₀.Reachable u₁' u₂' := by
    rintro ⟨w⟩
    let p : G₀.Path u₁' u₂' := w.toPath
    let q : G.Path u₁ u₂ := p.map (Embedding.induce (G := G) V₀).toHom
      (Embedding.induce (G := G) V₀).injective
    have hv_notMem : v ∉ q.val.support := by
      intro hvq
      change v ∈ (p.val.map (Embedding.induce (G := G) V₀).toHom).support at hvq
      rw [Walk.support_map] at hvq
      obtain ⟨z, -, hz⟩ := List.mem_map.mp hvq
      exact z.2 (by simpa using hz)
    have hp2 : (Walk.cons hv₁.symm (.cons hv₂ .nil) : G.Walk u₁ u₂).IsPath := by
      refine Walk.IsPath.mk' ?_; simp [hv₁.ne.symm, hu₁₂, hv₂.ne]
    have heq := congrArg (fun x : G.Path u₁ u₂ ↦ x.val.support)
      ((hG.isAcyclic.subsingleton_path u₁ u₂).elim q ⟨_, hp2⟩)
    exact hv_notMem (by rw [heq]; simp)
  have htree : (G₀ ⊔ SimpleGraph.edge u₁' u₂').IsTree := by
    rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨(hG.isAcyclic.induce V₀).sup_edge_of_not_reachable hnot_reach, ?_⟩
    have hcard_sup : (G₀ ⊔ SimpleGraph.edge u₁' u₂').edgeFinset.card = G₀.edgeFinset.card + 1 :=
      card_edgeFinset_sup_edge G₀ hnot_adj hu₁₂'
    have hcard_ind : G₀.edgeFinset.card = (G.deleteIncidenceSet v).edgeFinset.card :=
      card_edgeFinset_induce_compl_singleton G v
    have hcard_del : (G.deleteIncidenceSet v).edgeFinset.card = G.edgeFinset.card - G.degree v :=
      card_edgeFinset_deleteIncidenceSet G v
    have hdeg2 : G.degree v = 2 := by
      rw [← card_neighborFinset_eq_degree, hneigh, Finset.card_pair hu₁₂]
    have hdeg_le : G.degree v ≤ G.edgeFinset.card := G.degree_le_card_edgeFinset v
    have htree_card : G.edgeFinset.card + 1 = Fintype.card V := hG.card_edgeFinset
    have hV₀_card : Fintype.card V₀ = Fintype.card V - 1 := by
      change Fintype.card {x : V // x ≠ v} = Fintype.card V - 1
      rw [Fintype.card_subtype_compl]; simp
    rw [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      hcard_sup, hcard_ind, hcard_del, hdeg2, hV₀_card]
    omega
  refine ⟨htree, fun {E} _ pos ↦ ?_⟩
  have hlen_sup := graphEmbedLength_sup_edge G₀ hu₁₂' hnot_adj (fun x ↦ pos x.1)
  have hlen_ind := graphEmbedLength_induce_compl_singleton_add G v pos
  have hsum_neigh : ∑ u ∈ G.neighborFinset v, dist (pos v) (pos u) =
      dist (pos u₁) (pos v) + dist (pos v) (pos u₂) := by
    rw [hneigh, Finset.sum_pair hu₁₂, dist_comm (pos v) (pos u₁)]
  linarith [dist_triangle (pos u₁) (pos v) (pos u₂)]

private lemma exists_reduced_steiner_tree_aux {W E : Type*} [DecidableEq W]
    {T : Finset W} (hT : 2 ≤ T.card) [PseudoMetricSpace E] (pos : W → E) :
    ∀ k : ℕ, ∀ W' : Finset W, T ⊆ W' → (W' \ T).card = k →
      ∀ (H' : SimpleGraph {x : W // x ∈ W'}) [DecidableRel H'.Adj], H'.IsTree →
        ∃ (W'' : Finset W) (H'' : SimpleGraph {x : W // x ∈ W''}),
          T ⊆ W'' ∧ H''.IsTree ∧
          (∀ [DecidableRel H''.Adj], ∀ s : {x : W // x ∈ W''}, s.1 ∉ T → 3 ≤ H''.degree s) ∧
          W''.card - T.card + 2 ≤ T.card ∧
          (∀ [DecidableRel H''.Adj],
            graphEmbedLength H'' (fun x ↦ pos x.1) ≤ graphEmbedLength H' (fun x ↦ pos x.1)) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W' hTW' hk H' decH' hH'
    by_cases hfull : ∀ s : {x : W // x ∈ W'}, s.1 ∉ T → 3 ≤ H'.degree s
    · let T' : Finset {x : W // x ∈ W'} := Finset.univ.filter (fun x ↦ x.1 ∈ T)
      let S' : Finset {x : W // x ∈ W'} := Finset.univ.filter (fun x ↦ x.1 ∉ T)
      have hdisj : Disjoint T' S' := Finset.disjoint_left.mpr fun x hxT hxS ↦ by
        simp only [T', S', Finset.mem_filter, Finset.mem_univ, true_and] at hxT hxS; exact hxS hxT
      have huniv : T' ∪ S' = Finset.univ := by
        ext x; simp only [T', S', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hT'_card : T'.card = T.card := Finset.card_bij (fun x _ ↦ x.1)
        (fun x hx ↦ by simpa [T'] using hx) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun t ht ↦ ⟨⟨t, hTW' ht⟩, by simpa [T'] using ht, rfl⟩)
      have hbound := card_steiner_le_card_terminals_sub_two H' hH' hdisj huniv (hT'_card ▸ hT)
        fun s hs ↦ hfull s (by simpa [S'] using hs)
      have hsum_card : T'.card + S'.card = W'.card := by
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_coe]
      refine ⟨W', H', hTW', hH', ?_, by omega, ?_⟩
      · intro dec2 s hs
        have hsub : dec2 = decH' := by funext a b; exact Subsingleton.elim _ _
        subst hsub; exact hfull s hs
      · exact (graphEmbedLength_congr_decidable H' _ decH' (fun x ↦ pos x.1)).le
    · push Not at hfull; obtain ⟨s, hsT, hs_lt⟩ := hfull
      have hcardW' : 2 ≤ Fintype.card {x : W // x ∈ W'} := by
        rw [Fintype.card_coe]; exact hT.trans (Finset.card_le_card hTW')
      have : Nontrivial {x : W // x ∈ W'} := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      have hdeg_pos : 1 ≤ H'.degree s := one_le_degree_of_isTree_nontrivial hH' s
      let W_next : Finset W := W'.erase s.1
      have hTW_next : T ⊆ W_next := fun t ht ↦ Finset.mem_erase.mpr ⟨fun h ↦ hsT (h ▸ ht), hTW' ht⟩
      have hs_sdiff : s.1 ∈ W' \ T := Finset.mem_sdiff.mpr ⟨s.2, hsT⟩
      have hsdiff_eq : W_next \ T = (W' \ T).erase s.1 := by
        ext x; simp only [W_next, Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hm_lt : (W_next \ T).card < k := by
        rw [hsdiff_eq, Finset.card_erase_of_mem hs_sdiff, ← hk]
        exact Nat.pred_lt (Finset.card_ne_zero_of_mem hs_sdiff)
      let e : {x : W // x ∈ W_next} ≃ ({s}ᶜ : Set {x : W // x ∈ W'}) :=
        { toFun := fun x ↦ ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩, fun h ↦
            (Finset.mem_erase.mp x.2).1 (congrArg Subtype.val h)⟩
          invFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hstep : ∃ (G_compl : SimpleGraph ({s}ᶜ : Set {x : W // x ∈ W'}))
          (_ : DecidableRel G_compl.Adj), G_compl.IsTree ∧
          graphEmbedLength G_compl (fun y ↦ pos y.1.1) ≤ graphEmbedLength H' (fun x ↦ pos x.1) := by
        have hdeg_cases : H'.degree s = 1 ∨ H'.degree s = 2 := by omega
        rcases hdeg_cases with hdeg1 | hdeg2
        · refine ⟨H'.induce ({s}ᶜ : Set _), inferInstance,
            ⟨hH'.connected.induce_compl_singleton_of_degree_eq_one hdeg1, hH'.isAcyclic.induce _⟩,
            graphEmbedLength_induce_le H' s (fun x ↦ pos x.1)⟩
        · have hcard2 : (H'.neighborFinset s).card = 2 := by
            rw [card_neighborFinset_eq_degree, hdeg2]
          obtain ⟨u₁, u₂, hu₁₂, hneigh⟩ := Finset.card_eq_two.mp hcard2
          obtain ⟨htree_bp, hlen_bp⟩ := bypass_spec hH' hu₁₂ hneigh
          exact ⟨_, inferInstance, htree_bp, hlen_bp (fun x ↦ pos x.1)⟩
      obtain ⟨G_compl, dec_compl, hG_compl_tree, hlen_compl⟩ := hstep
      let H_next : SimpleGraph {x : W // x ∈ W_next} := G_compl.comap e
      let φ : H_next ≃g G_compl := { toEquiv := e, map_rel_iff' := Iff.rfl }
      have hlen_next : graphEmbedLength H_next (fun x ↦ pos x.1) ≤
          graphEmbedLength H' (fun x ↦ pos x.1) :=
        (graphEmbedLength_iso φ (fun y ↦ pos y.1.1)).symm ▸ hlen_compl
      obtain ⟨W'', H'', hTW'', hH''_tree, hdeg'', hcard'', hlen''⟩ :=
        ih (W_next \ T).card hm_lt W_next hTW_next rfl H_next ((Iso.isTree_iff φ).mpr hG_compl_tree)
      exact ⟨W'', H'', hTW'', hH''_tree, hdeg'', hcard'', hlen''.trans hlen_next⟩

/-- **Metric Steiner Tree Reduction**: any finite tree `H` on `W` containing terminals `T`
(`2 ≤ T.card`) and embedded into a pseudometric space `E` via `pos` admits a reduced tree `H'` on a
subset `W'` (`T ⊆ W'`) whose Steiner vertices `W' \ T` all have degree at least `3`, satisfying
`W'.card - T.card + 2 ≤ T.card` and
`graphEmbedLength H' (fun x ↦ pos x.1) ≤ graphEmbedLength H pos`. -/
theorem exists_reduced_steiner_tree_le_length {W E : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) {T : Finset W}
    (hT : 2 ≤ T.card) [PseudoMetricSpace E] (pos : W → E) :
    ∃ (W' : Finset W) (H' : SimpleGraph {x : W // x ∈ W'}),
      T ⊆ W' ∧ H'.IsTree ∧
      (∀ [DecidableRel H'.Adj], ∀ s : {x : W // x ∈ W'}, s.1 ∉ T → 3 ≤ H'.degree s) ∧
      W'.card - T.card + 2 ≤ T.card ∧
      (∀ [DecidableRel H'.Adj],
        graphEmbedLength H' (fun x ↦ pos x.1) ≤ graphEmbedLength H pos) := by
  classical
  let e₀ : {x : W // x ∈ (Finset.univ : Finset W)} ≃ W := Equiv.subtypeUnivEquiv Finset.mem_univ
  let H₀ : SimpleGraph {x : W // x ∈ (Finset.univ : Finset W)} := H.comap e₀
  let φ₀ : H₀ ≃g H := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  have hlen₀ : graphEmbedLength H₀ (fun x ↦ pos x.1) = graphEmbedLength H pos :=
    graphEmbedLength_iso φ₀ pos
  obtain ⟨W', H', hTW', hH'_tree, hdeg', hcard', hlen'⟩ :=
    exists_reduced_steiner_tree_aux hT pos ((Finset.univ : Finset W) \ T).card Finset.univ
      (Finset.subset_univ T) rfl H₀ ((Iso.isTree_iff φ₀).mpr hH)
  exact ⟨W', H', hTW', hH'_tree, hdeg', hcard', hlen'.trans hlen₀.le⟩

end SteinerReduction

/-! ### Non-Expansive Hilbert and Box Projections -/

section Projections

/-- Projecting vertex positions onto a nonempty complete convex subset `C` of a real inner
product space `E` via `GameTheory.hilbertProjection` does not increase `graphEmbedLength`. -/
theorem graphEmbedLength_hilbertProjection_le {W E : Type*} [Fintype W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H : SimpleGraph W) [DecidableRel H.Adj] (C : Set E)
    (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C) (pos : W → E) :
    graphEmbedLength H (fun w ↦ GameTheory.hilbertProjection C hne hcomp hconv (pos w)) ≤
      graphEmbedLength H pos :=
  graphEmbedLength_le_of_lipschitzOne H pos (GameTheory.hilbertProjection C hne hcomp hconv)
    fun x y ↦ by
      simpa using (GameTheory.lipschitzWith_one_hilbertProjection C hne hcomp hconv).dist_le_mul x y

/-- Combined Steiner tree reduction and Hilbert convex projection: if `pos` maps every terminal in
`T` (`2 ≤ T.card`) into a nonempty complete convex subset `C` of a real inner product space `E`,
there exists a reduced tree `(W', H')` (`T ⊆ W'`, Steiner degrees `≥ 3`, `W'.card - T.card + 2 ≤
T.card`) whose projected embedding `pos' := GameTheory.hilbertProjection C ... ∘ pos` lies
entirely in `C`, agrees with `pos` on `T`, and has length at most `graphEmbedLength H pos`. -/
theorem exists_reduced_steiner_tree_hilbertProjection_le_length {W E : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hH : H.IsTree) {T : Finset W}
    (hT : 2 ≤ T.card) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (C : Set E)
    (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C) (pos : W → E)
    (hTC : ∀ t ∈ T, pos t ∈ C) :
    ∃ (W' : Finset W) (H' : SimpleGraph {x : W // x ∈ W'}),
      T ⊆ W' ∧ H'.IsTree ∧
      (∀ [DecidableRel H'.Adj], ∀ s : {x : W // x ∈ W'}, s.1 ∉ T → 3 ≤ H'.degree s) ∧
      W'.card - T.card + 2 ≤ T.card ∧
      (∀ x : {x : W // x ∈ W'}, GameTheory.hilbertProjection C hne hcomp hconv (pos x.1) ∈ C) ∧
      (∀ x : {x : W // x ∈ W'}, x.1 ∈ T →
        GameTheory.hilbertProjection C hne hcomp hconv (pos x.1) = pos x.1) ∧
      (∀ [DecidableRel H'.Adj],
        graphEmbedLength H' (fun x ↦ GameTheory.hilbertProjection C hne hcomp hconv (pos x.1)) ≤
          graphEmbedLength H pos) := by
  obtain ⟨W', H', hTW', hH'_tree, hdeg', hcard', hlen'⟩ :=
    exists_reduced_steiner_tree_le_length hH hT pos
  exact ⟨W', H', hTW', hH'_tree, hdeg', hcard',
    fun x ↦ GameTheory.hilbertProjection_mem C hne hcomp hconv (pos x.1),
    fun x hx ↦ GameTheory.hilbertProjection_eq_self hne hcomp hconv (hTC x.1 hx),
    (graphEmbedLength_hilbertProjection_le H' C hne hcomp hconv (fun x ↦ pos x.1)).trans hlen'⟩

/-- Coordinatewise interval clamping onto the closed box `∏ i, [lo i, hi i]` in
`PiLp p (fun _ ↦ ℝ : ι → Type)` via `Set.projIcc`. -/
noncomputable def boxClamp {ι : Type*} {p : ℝ≥0∞} (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (x : PiLp p (fun _ ↦ ℝ : ι → Type)) : PiLp p (fun _ ↦ ℝ : ι → Type) :=
  WithLp.toLp p (fun i ↦ (Set.projIcc (lo i) (hi i) (h i) (x i)).1)

/-- Definitional unfolding of `PaperLib.Optimization.SteinerTree.boxClamp`. -/
theorem boxClamp_def {ι : Type*} {p : ℝ≥0∞} (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (x : PiLp p (fun _ ↦ ℝ : ι → Type)) :
    boxClamp lo hi h x = WithLp.toLp p (fun i ↦ (Set.projIcc (lo i) (hi i) (h i) (x i)).1) := by
  rfl

/-- Coordinate evaluation of `PaperLib.Optimization.SteinerTree.boxClamp`. -/
@[simp, grind =]
theorem boxClamp_apply {ι : Type*} {p : ℝ≥0∞} (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (x : PiLp p (fun _ ↦ ℝ : ι → Type)) (i : ι) :
    boxClamp lo hi h x i = (Set.projIcc (lo i) (hi i) (h i) (x i)).1 := by
  rfl

/-- Every coordinate of `boxClamp lo hi h x` belongs to `Set.Icc (lo i) (hi i)`. -/
theorem boxClamp_mem_box {ι : Type*} {p : ℝ≥0∞} (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (x : PiLp p (fun _ ↦ ℝ : ι → Type)) (i : ι) :
    boxClamp lo hi h x i ∈ Set.Icc (lo i) (hi i) := by
  rw [boxClamp_apply]
  exact (Set.projIcc (lo i) (hi i) (h i) (x i)).2

/-- Any point already lying inside the coordinate box `∏ i, [lo i, hi i]` is fixed by
`PaperLib.Optimization.SteinerTree.boxClamp`. -/
@[simp]
theorem boxClamp_eq_self {ι : Type*} {p : ℝ≥0∞} {lo hi : ι → ℝ} (h : ∀ i, lo i ≤ hi i)
    {x : PiLp p (fun _ ↦ ℝ : ι → Type)} (hx : ∀ i, x i ∈ Set.Icc (lo i) (hi i)) :
    boxClamp lo hi h x = x := by
  ext i; exact congrArg Subtype.val (Set.projIcc_of_mem (h i) (hx i))

/-- Idempotence of `PaperLib.Optimization.SteinerTree.boxClamp`. -/
theorem boxClamp_idem {ι : Type*} {p : ℝ≥0∞} (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (x : PiLp p (fun _ ↦ ℝ : ι → Type)) :
    boxClamp lo hi h (boxClamp lo hi h x) = boxClamp lo hi h x :=
  boxClamp_eq_self h (boxClamp_mem_box lo hi h x)

private lemma dist_projIcc_le {a b : ℝ} (hab : a ≤ b) (t₁ t₂ : ℝ) :
    dist (Set.projIcc a b hab t₁ : ℝ) (Set.projIcc a b hab t₂ : ℝ) ≤ dist t₁ t₂ := by
  simp only [Real.dist_eq, Set.coe_projIcc]
  have h1 := (abs_max_sub_max_le_max a (min b t₁) a (min b t₂)).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  have h2 := (abs_min_sub_min_le_max b t₁ b t₂).trans_eq
    (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)])
  exact h1.trans h2

/-- Global `1`-Lipschitz non-expansiveness of `PaperLib.Optimization.SteinerTree.boxClamp` in
`PiLp p` for any `1 ≤ p ≤ ∞`. -/
theorem dist_boxClamp_le {ι : Type*} {p : ℝ≥0∞} [Fintype ι] [Fact (1 ≤ p)] (lo hi : ι → ℝ)
    (h : ∀ i, lo i ≤ hi i) (x y : PiLp p (fun _ ↦ ℝ : ι → Type)) :
    dist (boxClamp lo hi h x) (boxClamp lo hi h y) ≤ dist x y := by
  rcases p.dichotomy with rfl | hp
  · simp only [PiLp.dist_eq_iSup, boxClamp_apply]
    cases isEmpty_or_nonempty ι
    · simp
    · exact ciSup_mono (Finite.bddAbove_range _) fun i ↦ dist_projIcc_le (h i) (x i) (y i)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.dist_eq_sum hp_pos, PiLp.dist_eq_sum hp_pos]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) ?_
      (one_div_nonneg.mpr hp_pos.le)
    refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow dist_nonneg ?_ hp_pos.le
    simpa only [boxClamp_apply] using dist_projIcc_le (h i) (x i) (y i)

private lemma projIcc_vi {a b t y : ℝ} (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    (t - (Set.projIcc a b hab t : ℝ)) * (y - (Set.projIcc a b hab t : ℝ)) ≤ 0 := by
  rw [Set.coe_projIcc]
  rcases le_total t a with hta | hta
  · rw [min_eq_right (hta.trans hab), max_eq_left hta]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) (sub_nonneg.mpr hy.1)
  · rcases le_total t b with htb | htb
    · rw [min_eq_right htb, max_eq_right hta, sub_self, zero_mul]
    · rw [min_eq_left htb, max_eq_right hab]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr htb) (sub_nonpos.mpr hy.2)

/-- Identification of Euclidean `boxClamp` (`p = 2`) with `GameTheory.hilbertProjection` onto the
closed convex coordinate box `{x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}`. -/
theorem boxClamp_eq_hilbertProjection {ι : Type*} [Fintype ι] (lo hi : ι → ℝ)
    (h : ∀ i, lo i ≤ hi i)
    (hne : ({x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}).Nonempty)
    (hcomp : IsComplete {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i)})
    (hconv : Convex ℝ {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ Set.Icc (lo i) (hi i)})
    (x : EuclideanSpace ℝ ι) :
    boxClamp lo hi h x =
      GameTheory.hilbertProjection {y : EuclideanSpace ℝ ι | ∀ i, y i ∈ Set.Icc (lo i) (hi i)}
        hne hcomp hconv x := by
  refine (GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr
    ⟨boxClamp_mem_box lo hi h x, fun y hy ↦ ?_⟩
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [mul_comm]; exact projIcc_vi (h i) (hy i)

/-- Clamping vertex positions onto a coordinate box in `PiLp p (fun _ ↦ ℝ : ι → Type)` (`1 ≤ p ≤ ∞`)
does not increase `PaperLib.Optimization.SteinerTree.graphEmbedLength`. -/
theorem graphEmbedLength_boxClamp_le {W ι : Type*} {p : ℝ≥0∞} [Fintype W] [Fintype ι]
    [Fact (1 ≤ p)] (H : SimpleGraph W) [DecidableRel H.Adj] (lo hi : ι → ℝ)
    (h : ∀ i, lo i ≤ hi i) (pos : W → PiLp p (fun _ ↦ ℝ : ι → Type)) :
    graphEmbedLength H (fun w ↦ boxClamp lo hi h (pos w)) ≤ graphEmbedLength H pos :=
  graphEmbedLength_le_of_lipschitzOne H pos (boxClamp lo hi h)
    fun x y ↦ dist_boxClamp_le lo hi h x y

/-- Combined Steiner tree reduction and coordinate box clamping in `PiLp p (fun _ ↦ ℝ : ι → Type)`:
if `pos` maps every terminal in `T` (`2 ≤ T.card`) into `[lo, hi]`, there exists a reduced tree
`(W', H')` (`T ⊆ W'`, Steiner degrees `≥ 3`, `W'.card - T.card + 2 ≤ T.card`) whose box-clamped
embedding lies inside `[lo, hi]`, fixes `T`, and has length at most `graphEmbedLength H pos`. -/
theorem exists_reduced_steiner_tree_boxClamp_le_length {W ι : Type*} {p : ℝ≥0∞} [Fintype W]
    [Fintype ι] [Fact (1 ≤ p)] {H : SimpleGraph W} [DecidableRel H.Adj]
    (hH : H.IsTree) {T : Finset W} (hT : 2 ≤ T.card) (lo hi : ι → ℝ) (h : ∀ i, lo i ≤ hi i)
    (pos : W → PiLp p (fun _ ↦ ℝ : ι → Type))
    (hTbox : ∀ t ∈ T, ∀ i, pos t i ∈ Set.Icc (lo i) (hi i)) :
    ∃ (W' : Finset W) (H' : SimpleGraph {x : W // x ∈ W'}),
      T ⊆ W' ∧ H'.IsTree ∧
      (∀ [DecidableRel H'.Adj], ∀ s : {x : W // x ∈ W'}, s.1 ∉ T → 3 ≤ H'.degree s) ∧
      W'.card - T.card + 2 ≤ T.card ∧
      (∀ x : {x : W // x ∈ W'}, ∀ i, boxClamp lo hi h (pos x.1) i ∈ Set.Icc (lo i) (hi i)) ∧
      (∀ x : {x : W // x ∈ W'}, x.1 ∈ T → boxClamp lo hi h (pos x.1) = pos x.1) ∧
      (∀ [DecidableRel H'.Adj],
        graphEmbedLength H' (fun x ↦ boxClamp lo hi h (pos x.1)) ≤ graphEmbedLength H pos) := by
  obtain ⟨W', H', hTW', hH'_tree, hdeg', hcard', hlen'⟩ :=
    exists_reduced_steiner_tree_le_length hH hT pos
  exact ⟨W', H', hTW', hH'_tree, hdeg', hcard',
    fun x i ↦ boxClamp_mem_box lo hi h (pos x.1) i,
    fun x hx ↦ boxClamp_eq_self h (hTbox x.1 hx),
    (graphEmbedLength_boxClamp_le H' lo hi h (fun x ↦ pos x.1)).trans hlen'⟩

end Projections

/-! ### Concrete Euclidean and Rectilinear Reduction Witnesses -/

section Witnesses

/-- Three-vertex planar Euclidean configuration `(0, 0), (1, 1), (2, 0)` on `Fin 3`. -/
noncomputable def pathThreeEuclideanPos : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![1, 1]
  | 2 => WithLp.toLp 2 ![2, 0]

/-- Three-vertex planar Euclidean configuration `(0, 0), (0, 2), (1, 0)` with an out-of-box
Steiner vertex at `(0, 2)`. -/
noncomputable def unitBoxOutEuclideanPos : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0]
  | 1 => WithLp.toLp 2 ![0, 2]
  | 2 => WithLp.toLp 2 ![1, 0]

/-- Three-vertex planar `L¹` configuration `(0, 0), (0, 2), (1, 0)` with an out-of-box Steiner
vertex at `(0, 2)`. -/
noncomputable def unitBoxOutL1Pos : Fin 3 → PiLp 1 (fun _ ↦ ℝ : Fin 2 → Type)
  | 0 => WithLp.toLp 1 ![0, 0]
  | 1 => WithLp.toLp 1 ![0, 2]
  | 2 => WithLp.toLp 1 ![1, 0]

private lemma pathGraph_three_len {E : Type*} [PseudoMetricSpace E] (f : Fin 3 → E) :
    graphEmbedLength (SimpleGraph.pathGraph 3) f = dist (f 0) (f 1) + dist (f 1) (f 2) := by
  have he : (SimpleGraph.pathGraph 3).edgeFinset = {s(0, 1), s(1, 2)} := by decide
  have hne : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2) := by decide
  rw [graphEmbedLength_def, he, Finset.sum_pair hne]; simp only [Sym2.lift_mk]

private lemma edgeFinset_pathGraph_two :
    (SimpleGraph.pathGraph 2).edgeFinset = {s(0, 1)} := by decide

private lemma dist_l2_fin2 (a₀ a₁ b₀ b₁ : ℝ) :
    dist (WithLp.toLp 2 ![a₀, a₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![b₀, b₁]) =
      Real.sqrt ((a₀ - b₀) ^ 2 + (a₁ - b₁) ^ 2) := by
  rw [PiLp.dist_eq_of_L2, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_l1_fin2 (a₀ a₁ b₀ b₁ : ℝ) :
    dist (WithLp.toLp 1 ![a₀, a₁] : PiLp 1 (fun _ ↦ ℝ : Fin 2 → Type)) (WithLp.toLp 1 ![b₀, b₁]) =
      |a₀ - b₀| + |a₁ - b₁| := by
  rw [PiLp.dist_eq_of_L1, Fin.sum_univ_two]; simp [Real.dist_eq]

private lemma dist_pathThree_02 :
    dist (pathThreeEuclideanPos 0) (pathThreeEuclideanPos 2) = 2 := by
  rw [pathThreeEuclideanPos, pathThreeEuclideanPos, dist_l2_fin2]
  rw [show (0 - 2 : ℝ) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete Euclidean witness on `Fin 3` showing strict length reduction `2 < 2 * √2` when
eliminating the redundant degree-`2` Steiner vertex `1` at `(1, 1)` between terminals `(0, 0)` and
`(2, 0)`. -/
theorem pathGraph_three_strict_reduction_euclidean :
    (SimpleGraph.pathGraph 3).IsTree ∧ (SimpleGraph.pathGraph 3).degree 1 = 2 ∧
    graphEmbedLength (SimpleGraph.pathGraph 3) pathThreeEuclideanPos = 2 * Real.sqrt 2 ∧
    graphEmbedLength (SimpleGraph.pathGraph 2)
      (fun i : Fin 2 ↦ pathThreeEuclideanPos (if i = 0 then 0 else 2)) = 2 ∧
    graphEmbedLength (SimpleGraph.pathGraph 2)
      (fun i : Fin 2 ↦ pathThreeEuclideanPos (if i = 0 then 0 else 2)) <
      graphEmbedLength (SimpleGraph.pathGraph 3) pathThreeEuclideanPos := by
  have hlen3 :
      graphEmbedLength (SimpleGraph.pathGraph 3) pathThreeEuclideanPos = 2 * Real.sqrt 2 := by
    rw [pathGraph_three_len, pathThreeEuclideanPos, pathThreeEuclideanPos, pathThreeEuclideanPos,
      dist_l2_fin2, dist_l2_fin2]; norm_num [two_mul]
  have hlen2 : graphEmbedLength (SimpleGraph.pathGraph 2)
      (fun i : Fin 2 ↦ pathThreeEuclideanPos (if i = 0 then 0 else 2)) = 2 := by
    rw [graphEmbedLength_def, edgeFinset_pathGraph_two, Finset.sum_singleton]
    simp only [Sym2.lift_mk]; simpa using dist_pathThree_02
  exact ⟨SimpleGraph.isTree_pathGraph_add_one 2, by decide, hlen3, hlen2,
    by rw [hlen2, hlen3]; linarith [Real.one_lt_sqrt_two]⟩

/-- Any reduced tree on `T = {0, 2}` produced by `exists_reduced_steiner_tree_le_length` for the
`Fin 3` Euclidean witness collapses to `{0, 2}` and achieves strictly smaller length than
`graphEmbedLength (pathGraph 3) pathThreeEuclideanPos`. -/
theorem exists_reduced_steiner_tree_pathGraph_three_strict :
    ∃ (W' : Finset (Fin 3)) (H' : SimpleGraph {x : Fin 3 // x ∈ W'}),
      ({0, 2} : Finset (Fin 3)) ⊆ W' ∧ W' = {0, 2} ∧ H'.IsTree ∧
      (∀ [DecidableRel H'.Adj],
        graphEmbedLength H' (fun x ↦ pathThreeEuclideanPos x.1) <
          graphEmbedLength (SimpleGraph.pathGraph 3) pathThreeEuclideanPos) := by
  classical
  have hTcard : 2 ≤ ({0, 2} : Finset (Fin 3)).card := by decide
  obtain ⟨W', H', hTW', hH'_tree, _, hcard', _⟩ :=
    exists_reduced_steiner_tree_le_length (SimpleGraph.isTree_pathGraph_add_one 2) hTcard
      pathThreeEuclideanPos
  have hT2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hW'_eq : W' = {0, 2} := (Finset.eq_of_subset_of_card_le hTW' (by omega)).symm
  refine ⟨W', H', hTW', hW'_eq, hH'_tree, fun {dec} ↦ ?_⟩
  let u₀ : {x : Fin 3 // x ∈ W'} := ⟨0, hTW' (by simp)⟩
  let u₂ : {x : Fin 3 // x ∈ W'} := ⟨2, hTW' (by simp)⟩
  have hu02 : u₀ ≠ u₂ := fun h ↦ by simp [u₀, u₂] at h
  have hcard_V : Fintype.card {x : Fin 3 // x ∈ W'} = 2 := by rw [Fintype.card_coe, hW'_eq]; decide
  have hedge_card : H'.edgeFinset.card = 1 := by
    have hc : H'.edgeFinset.card + 1 = Fintype.card {x : Fin 3 // x ∈ W'} := by
      convert hH'_tree.card_edgeFinset
    rw [hcard_V] at hc; omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hedge_card
  have hadj : H'.Adj u₀ u₂ := by
    obtain ⟨p, _⟩ := hH'_tree.connected.exists_isPath u₀ u₂
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ∈ W'}) = {u₀, u₂} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_pair hu02, Finset.card_univ, hcard_V])).symm
    rcases eq_or_ne p.snd u₂ with hsnd | hsnd
    · exact hsnd ▸ p.adj_snd (Walk.not_nil_of_ne hu02)
    · have hsnd_mem : p.snd ∈ ({u₀, u₂} : Finset {x : Fin 3 // x ∈ W'}) := huniv ▸ Finset.mem_univ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hsnd_mem
      rcases hsnd_mem with h0 | h2
      · exact absurd h0 (p.adj_snd (Walk.not_nil_of_ne hu02)).ne'
      · exact absurd h2 hsnd
  have he_eq : e = s(u₀, u₂) := by
    have hmem : s(u₀, u₂) ∈ H'.edgeFinset := H'.mem_edgeFinset.mpr hadj
    rw [he, Finset.mem_singleton] at hmem; exact hmem.symm
  have hlenH' : @graphEmbedLength _ _ _ _ H' dec (fun x ↦ pathThreeEuclideanPos x.1) = 2 := by
    rw [graphEmbedLength_def]
    convert (by
      rw [he, he_eq, Finset.sum_singleton]; simp only [Sym2.lift_mk]; exact dist_pathThree_02 :
      ∑ e ∈ H'.edgeFinset, Sym2.lift ⟨fun u v ↦ dist (pathThreeEuclideanPos u.1)
        (pathThreeEuclideanPos v.1), fun u v ↦ dist_comm _ _⟩ e = 2)
  rw [hlenH', pathGraph_three_strict_reduction_euclidean.2.2.1]; linarith [Real.one_lt_sqrt_two]

private lemma boxClamp_unitBoxOut_eval {p : ℝ≥0∞} (f : Fin 3 → PiLp p (fun _ ↦ ℝ : Fin 2 → Type))
    (hf0 : f 0 = WithLp.toLp p ![0, 0]) (hf1 : f 1 = WithLp.toLp p ![0, 2])
    (hf2 : f 2 = WithLp.toLp p ![1, 0]) :
    let lo : Fin 2 → ℝ := fun _ ↦ 0
    let hi : Fin 2 → ℝ := fun _ ↦ 1
    let h : ∀ i, lo i ≤ hi i := fun _ ↦ zero_le_one
    boxClamp lo hi h (f 0) = f 0 ∧ boxClamp lo hi h (f 2) = f 2 ∧
    boxClamp lo hi h (f 1) = WithLp.toLp p ![0, 1] := by
  intro lo hi h
  refine ⟨boxClamp_eq_self h fun i ↦ ?_, boxClamp_eq_self h fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [lo, hi, hf0]
  · fin_cases i <;> simp [lo, hi, hf2]
  · ext i; fin_cases i
    · change (Set.projIcc (0 : ℝ) 1 zero_le_one (f 1 0)).1 = 0; rw [hf1]
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by norm_num))
    · change (Set.projIcc (0 : ℝ) 1 zero_le_one (f 1 1)).1 = 1; rw [hf1]
      exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by norm_num))

/-- Strict length reduction by box clamping onto `[0, 1]^2` in `EuclideanSpace ℝ (Fin 2)`:
for the path `0 — 1 — 2` with terminals `(0, 0)` and `(1, 0)` inside `[0, 1]^2` and Steiner vertex
`(0, 2)` outside, clamping moves `(0, 2)` to `(0, 1)` and strictly lowers total length from
`2 + √5` to `1 + √2`. -/
theorem boxClamp_unitBox_fin2_strict_euclidean :
    let lo : Fin 2 → ℝ := fun _ ↦ 0
    let hi : Fin 2 → ℝ := fun _ ↦ 1
    let h : ∀ i, lo i ≤ hi i := fun _ ↦ zero_le_one
    boxClamp lo hi h (unitBoxOutEuclideanPos 0) = unitBoxOutEuclideanPos 0 ∧
    boxClamp lo hi h (unitBoxOutEuclideanPos 2) = unitBoxOutEuclideanPos 2 ∧
    boxClamp lo hi h (unitBoxOutEuclideanPos 1) = WithLp.toLp 2 ![0, 1] ∧
    graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutEuclideanPos w)) = 1 + Real.sqrt 2 ∧
    graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutEuclideanPos = 2 + Real.sqrt 5 ∧
    graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutEuclideanPos w)) <
      graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutEuclideanPos := by
  intro lo hi h
  obtain ⟨h0, h2, h1⟩ := boxClamp_unitBoxOut_eval unitBoxOutEuclideanPos rfl rfl rfl
  have hlc : graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutEuclideanPos w)) = 1 + Real.sqrt 2 := by
    rw [pathGraph_three_len, h0, h1, h2, unitBoxOutEuclideanPos, unitBoxOutEuclideanPos,
      dist_l2_fin2, dist_l2_fin2]; norm_num
  have hlo :
      graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutEuclideanPos = 2 + Real.sqrt 5 := by
    rw [pathGraph_three_len, unitBoxOutEuclideanPos, unitBoxOutEuclideanPos, unitBoxOutEuclideanPos,
      dist_l2_fin2, dist_l2_fin2, show (0 - 0 : ℝ) ^ 2 + (0 - 2) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨h0, h2, h1, hlc, hlo, ?_⟩
  rw [hlc, hlo]; linarith [Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < 5)]

/-- Strict length reduction via `GameTheory.hilbertProjection` onto `[0, 1]^2` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem hilbertProjection_unitBox_fin2_strict_euclidean :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    ∃ (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C),
      graphEmbedLength (SimpleGraph.pathGraph 3)
        (fun w ↦ GameTheory.hilbertProjection C hne hcomp hconv (unitBoxOutEuclideanPos w)) <
      graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutEuclideanPos := by
  let lo : Fin 2 → ℝ := fun _ ↦ 0
  let hi : Fin 2 → ℝ := fun _ ↦ 1
  have h : ∀ i, lo i ≤ hi i := fun _ ↦ zero_le_one
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (lo i) (hi i)}
  have hne : C.Nonempty := ⟨WithLp.toLp 2 lo, fun i ↦ Set.left_mem_Icc.mpr (h i)⟩
  have hclosed : IsClosed C := by
    have heq : C = ⋂ i : Fin 2, {x : EuclideanSpace ℝ (Fin 2) | lo i ≤ x i} ∩
        {x : EuclideanSpace ℝ (Fin 2) | x i ≤ hi i} := by ext x; simp [C]
    rw [heq]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const)
  have hconv : Convex ℝ C := fun _ hx _ hy _ _ ha hb hab i ↦
    convex_Icc (lo i) (hi i) (hx i) (hy i) ha hb hab
  refine ⟨hne, hclosed.isComplete, hconv, ?_⟩
  have hfun : (fun w ↦ GameTheory.hilbertProjection C hne hclosed.isComplete hconv
      (unitBoxOutEuclideanPos w)) =
      (fun w ↦ boxClamp lo hi h (unitBoxOutEuclideanPos w)) := funext fun w ↦
    (boxClamp_eq_hilbertProjection lo hi h hne hclosed.isComplete hconv _).symm
  rw [hfun]; exact boxClamp_unitBox_fin2_strict_euclidean.2.2.2.2.2

/-- Strict length reduction by box clamping onto `[0, 1]^2` in the rectilinear `L¹` space
`PiLp 1 (fun _ ↦ ℝ : Fin 2 → Type)`: clamping `(0, 2)` to `(0, 1)` lowers length from `5` to `3`. -/
theorem boxClamp_unitBox_fin2_strict_l1 :
    let lo : Fin 2 → ℝ := fun _ ↦ 0
    let hi : Fin 2 → ℝ := fun _ ↦ 1
    let h : ∀ i, lo i ≤ hi i := fun _ ↦ zero_le_one
    graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutL1Pos w)) = 3 ∧
    graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutL1Pos = 5 ∧
    graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutL1Pos w)) <
      graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutL1Pos := by
  intro lo hi h
  obtain ⟨h0, h2, h1⟩ := boxClamp_unitBoxOut_eval unitBoxOutL1Pos rfl rfl rfl
  have hlc : graphEmbedLength (SimpleGraph.pathGraph 3)
      (fun w ↦ boxClamp lo hi h (unitBoxOutL1Pos w)) = 3 := by
    rw [pathGraph_three_len, h0, h1, h2, unitBoxOutL1Pos, unitBoxOutL1Pos, dist_l1_fin2,
      dist_l1_fin2]; norm_num
  have hlo : graphEmbedLength (SimpleGraph.pathGraph 3) unitBoxOutL1Pos = 5 := by
    rw [pathGraph_three_len, unitBoxOutL1Pos, unitBoxOutL1Pos, unitBoxOutL1Pos, dist_l1_fin2,
      dist_l1_fin2]; norm_num
  exact ⟨hlc, hlo, by linarith⟩

/-- Four-vertex star graph centered at vertex `3` on `Fin 4`. -/
@[expose] def starFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- Decidable adjacency instance for `PaperLib.Optimization.SteinerTree.starFin4`. -/
instance instDecidableRelStarFin4Adj : DecidableRel starFin4.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable ((u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3))

/-- Four-vertex planar `L¹` configuration `(0, 0), (2, 0), (1, 1), (1, 0)` on `Fin 4`. -/
noncomputable def starFin4L1Pos : Fin 4 → PiLp 1 (fun _ ↦ ℝ : Fin 2 → Type)
  | 0 => WithLp.toLp 1 ![0, 0]
  | 1 => WithLp.toLp 1 ![2, 0]
  | 2 => WithLp.toLp 1 ![1, 1]
  | 3 => WithLp.toLp 1 ![1, 0]

/-- Tightness witness for `card_steiner_le_card_terminals_sub_two`: a four-vertex star tree with
three terminals `{0, 1, 2}` and one degree-`3` Steiner vertex `{3}` achieves equality
`S.card + 2 = 3 = T.card` and rectilinear `L¹` embedding length `3`. -/
theorem star_fin4_steiner_bound_tight_l1 :
    let T : Finset (Fin 4) := {0, 1, 2}
    let S : Finset (Fin 4) := {3}
    starFin4.IsTree ∧ Disjoint T S ∧ T ∪ S = Finset.univ ∧ starFin4.degree 3 = 3 ∧
    S.card + 2 = T.card ∧ graphEmbedLength starFin4 starFin4L1Pos = 3 := by
  intro T S
  have hconn : starFin4.Connected := Connected.mk fun u v ↦ by
    rcases eq_or_ne u 3 with rfl | hu
    · rcases eq_or_ne v 3 with rfl | hv
      · rfl
      · exact Adj.reachable (Or.inl ⟨rfl, hv⟩)
    · rcases eq_or_ne v 3 with rfl | hv
      · exact Adj.reachable (Or.inr ⟨rfl, hu⟩)
      · exact (Adj.reachable (Or.inr ⟨rfl, hu⟩)).trans (Adj.reachable (Or.inl ⟨rfl, hv⟩))
  have he : starFin4.edgeFinset = {s(0, 3), s(1, 3), s(2, 3)} := by decide
  have hcard_edge : starFin4.edgeSet.ncard + 1 = Nat.card (Fin 4) := by
    rw [← SimpleGraph.coe_edgeFinset, he, Set.ncard_coe_finset, Nat.card_eq_fintype_card]; decide
  have hlen : graphEmbedLength starFin4 starFin4L1Pos = 3 := by
    rw [graphEmbedLength_def, he, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [Sym2.lift_mk]; rw [starFin4L1Pos, starFin4L1Pos, starFin4L1Pos, starFin4L1Pos,
      dist_l1_fin2, dist_l1_fin2, dist_l1_fin2]; norm_num
  exact ⟨isTree_iff_connected_and_card.mpr ⟨hconn, hcard_edge⟩,
    by decide, by decide, by decide, by decide, hlen⟩

end Witnesses

end PaperLib.Optimization.SteinerTree

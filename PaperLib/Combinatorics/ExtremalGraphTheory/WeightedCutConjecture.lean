module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleFreeCut
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Weighted Max-Cut Infrastructure and the Gutin–Yeo Open Conjectures

This module develops domain-agnostic weighted-cut infrastructure on `SimpleGraph V` and
formalizes the three canonical open conjectures on maximum weighted cuts and `5`-cycles in
triangle-free graphs posed by Gregory Gutin and Anders Yeo (*Lower Bounds for Maximum Weighted
Cut*, SIAM J. Discrete Math. 37 (2023), 1142–1161):

1. **Non-negative edge weights and total weight**: `SimpleGraph.IsNonnegEdgeWeight` and
   `SimpleGraph.sym2WeightSum`, including `Fintype` instance independence
   (`sym2WeightSum_congr_fintype`), subgraph monotonicity, isomorphism transport, and
   connected-component additivity.
2. **Weighted cuts and maximum weighted cut**: `SimpleGraph.sym2CutWeight` and
   `SimpleGraph.maxCutWeight`, characterized via `Finset.sup'` over bipartitions `(X, Xᶜ)` and
   `sSup` over all bipartitions, matching `SimpleGraph.maxCutSize` for unit weights and
   `sym2WeightSum` on bipartite graphs, with isomorphism invariance and connected-component
   additivity.
3. **Three canonical open conjectures**:
   - `SimpleGraph.TriangleFreeTreeCutConjecture`: every finite triangle-free graph `G` with a
     spanning tree `T ≤ G` and non-negative weight `w` satisfies
     `G.sym2WeightSum w / 2 + (3 / 8) * T.sym2WeightSum w ≤ G.maxCutWeight w`.
   - `SimpleGraph.SubcubicWeightedCutConjecture`: every finite triangle-free subcubic graph `G`
     with non-negative weight `w` satisfies `(4 / 5) * G.sym2WeightSum w ≤ G.maxCutWeight w`.
   - `SimpleGraph.SubcubicFiveCycleTransversalConjecture`: every finite triangle-free subcubic
     graph `G` admits an edge subset `E' ⊆ G.edgeFinset` intersecting every `5`-cycle in exactly
     one edge.
4. **Structural implications and base cases**:
   - `SubcubicWeightedCutConjecture` implies `TriangleFreeTreeCutConjecture` for subcubic graphs
     and implies `SubcubicFiveCycleTransversalConjecture`.
   - Unconditional verification on `cycleGraph 5` (including exact formula
     `maxCutWeight w = sym2WeightSum w - min_e w(e)`, the `4 / 5` bound, the `3 / 8` spanning-tree
     bound with equality at unit weights, and a 1-edge `5`-cycle transversal), constant sharpness,
     and `[Nontrivial]` hypothesis-sharpness witnesses.

## Main declarations

- `SimpleGraph.IsNonnegEdgeWeight`, `SimpleGraph.sym2WeightSum`, `SimpleGraph.sym2CutWeight`,
  `SimpleGraph.maxCutWeight`.
- `SimpleGraph.TriangleFreeTreeCutConjecture`,
  `SimpleGraph.TriangleFreeTreeCutConjecture.forall_fintype`,
  `SimpleGraph.triangleFreeTreeCutConjecture_iff_forall_fintype`.
- `SimpleGraph.SubcubicWeightedCutConjecture`,
  `SimpleGraph.SubcubicWeightedCutConjecture.forall_fintype`,
  `SimpleGraph.subcubicWeightedCutConjecture_iff_forall_fintype`,
  `SimpleGraph.subcubicWeightedCutConjecture_iff_connected`.
- `SimpleGraph.SubcubicFiveCycleTransversalConjecture`,
  `SimpleGraph.SubcubicFiveCycleTransversalConjecture.forall_fintype`,
  `SimpleGraph.subcubicFiveCycleTransversalConjecture_iff_forall_fintype`,
  `SimpleGraph.subcubicFiveCycleTransversalConjecture_iff_walk`.
- `SimpleGraph.SubcubicWeightedCutConjecture.triangleFreeTreeCut_of_subcubic`,
  `SimpleGraph.SubcubicWeightedCutConjecture.subcubicFiveCycleTransversalConjecture`.
- Base cases and sharpness witnesses on `cycleGraph 5`, `completeGraph (Fin 3)`, and
  `completeGraph (Fin 5)`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Non-Negative Edge Weights and Total Edge Weight -/

section EdgeWeight

variable {V W : Type*}

/-- A pair weight function `w : Sym2 V → ℝ` is *non-negative on `G`* if every edge of `G` has
non-negative weight. -/
def IsNonnegEdgeWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 ≤ w e

theorem isNonnegEdgeWeight_def (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    G.IsNonnegEdgeWeight w ↔ ∀ e ∈ G.edgeSet, 0 ≤ w e :=
  Iff.rfl

@[simp, grind =]
theorem isNonnegEdgeWeight_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} :
    G.IsNonnegEdgeWeight w ↔ ∀ e ∈ G.edgeSet, 0 ≤ w e :=
  Iff.rfl

theorem isNonnegEdgeWeight_bot (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).IsNonnegEdgeWeight w := by
  simp [isNonnegEdgeWeight_def]

/-- Non-negativity of edge weights passes to subgraphs. -/
theorem IsNonnegEdgeWeight.mono {H G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : G.IsNonnegEdgeWeight w) (hle : H ≤ G) : H.IsNonnegEdgeWeight w :=
  fun e he ↦ hw e (edgeSet_mono hle he)

/-- Every constant weight `c ≥ 0` is non-negative on any graph `G`. -/
theorem isNonnegEdgeWeight_const (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) :
    G.IsNonnegEdgeWeight (fun _ ↦ c) :=
  fun _ _ ↦ hc

/-- On an edge `G.Adj u v`, a non-negative edge weight satisfies `0 ≤ w s(u, v)`. -/
theorem IsNonnegEdgeWeight.adj {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : G.IsNonnegEdgeWeight w) {u v : V} (hadj : G.Adj u v) : 0 ≤ w s(u, v) :=
  hw s(u, v) (G.mem_edgeSet.mpr hadj)

/-- Graph isomorphisms preserve non-negativity of pulled-back edge weights. -/
theorem Iso.isNonnegEdgeWeight_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {w : Sym2 W → ℝ} :
    G.IsNonnegEdgeWeight (fun e ↦ w (e.map φ)) ↔ H.IsNonnegEdgeWeight w := by
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ h _ (φ.map_mem_edgeSet_iff.mpr he)⟩
  have hpre : e.map φ.symm ∈ G.edgeSet := φ.symm.map_mem_edgeSet_iff.mpr he
  have heq : (e.map φ.symm).map φ = e := by
    induction e using Sym2.ind with | _ a b => simp
  simpa only [heq] using h _ hpre

/-- The total edge weight `∑ e ∈ G.edgeFinset, w e` of a graph with finitely many edges. -/
noncomputable def sym2WeightSum (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e

theorem sym2WeightSum_def (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    G.sym2WeightSum w = ∑ e ∈ G.edgeFinset, w e :=
  rfl

/-- `SimpleGraph.sym2WeightSum` is independent of the `Fintype G.edgeSet` instance. -/
theorem sym2WeightSum_congr_fintype (G : SimpleGraph V) (h1 h2 : Fintype G.edgeSet)
    (w : Sym2 V → ℝ) :
    @sym2WeightSum V G h1 w = @sym2WeightSum V G h2 w := by
  rw [Subsingleton.elim h1 h2]

@[simp, grind =]
theorem sym2WeightSum_bot (w : Sym2 V → ℝ) : (⊥ : SimpleGraph V).sym2WeightSum w = 0 := by
  simp [sym2WeightSum_def]

/-- The total edge weight of a graph with non-negative edge weights is non-negative. -/
theorem sym2WeightSum_nonneg {G : SimpleGraph V} [Fintype G.edgeSet] {w : Sym2 V → ℝ}
    (hw : G.IsNonnegEdgeWeight w) : 0 ≤ G.sym2WeightSum w :=
  Finset.sum_nonneg fun e he ↦ hw e (mem_edgeFinset.mp he)

/-- Under non-negative weights on `G`, total edge weight is monotone under subgraphs `H ≤ G`. -/
theorem sym2WeightSum_mono {H G : SimpleGraph V} [Fintype H.edgeSet] [Fintype G.edgeSet]
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) (hle : H ≤ G) :
    H.sym2WeightSum w ≤ G.sym2WeightSum w :=
  Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hle)
    fun e he _ ↦ hw e (mem_edgeFinset.mp he)

@[simp]
theorem sym2WeightSum_const_one (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.sym2WeightSum (fun _ ↦ 1) = (G.edgeFinset.card : ℝ) := by
  simp [sym2WeightSum_def]

/-- Constant-weight edge sum equals `#G.edgeFinset * c`. -/
theorem sym2WeightSum_const (G : SimpleGraph V) [Fintype G.edgeSet] (c : ℝ) :
    G.sym2WeightSum (fun _ ↦ c) = (G.edgeFinset.card : ℝ) * c := by
  simp [sym2WeightSum_def]

/-- Total edge weight is preserved by graph isomorphisms. -/
theorem Iso.sym2WeightSum_map {G : SimpleGraph V} {H : SimpleGraph W}
    [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H) (w : Sym2 W → ℝ) :
    G.sym2WeightSum (fun e ↦ w (e.map φ)) = H.sym2WeightSum w := by
  rw [sym2WeightSum_def, sym2WeightSum_def]
  refine Finset.sum_bij (fun e _ ↦ e.map φ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e he; exact mem_edgeFinset.mpr (φ.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he))
  · intro _ _ _ _ h; exact Sym2.map.injective φ.injective h
  · intro e' he'
    refine ⟨e'.map φ.symm,
      mem_edgeFinset.mpr (φ.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he')), ?_⟩
    induction e' using Sym2.ind with | _ a b => simp

private lemma edgeFinset_eq_biUnion_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset =
      Finset.univ.biUnion fun c : G.ConnectedComponent ↦
        (G.induce c.supp).edgeFinset.map (Function.Embedding.subtype _).sym2Map := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_map, Function.Embedding.sym2Map_apply]
  constructor
  · intro hadj
    let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := rfl
    have hv : v ∈ c.supp := (c.mem_supp_congr_adj hadj).mp hu
    exact ⟨c, s((⟨u, hu⟩ : c.supp), (⟨v, hv⟩ : c.supp)), induce_adj.mpr hadj, rfl⟩
  · rintro ⟨c, e', he', heq⟩
    induction e' using Sym2.ind with | _ a b =>
    have hadj : G.Adj a.val b.val := (G.induce c.supp).mem_edgeSet.mp he'
    simp only [Sym2.map_mk, Function.Embedding.coe_subtype, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

private lemma disjoint_map_edgeFinset_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c₁ c₂ : G.ConnectedComponent} (hne : c₁ ≠ c₂) :
    Disjoint
      ((G.induce c₁.supp).edgeFinset.map (Function.Embedding.subtype _).sym2Map)
      ((G.induce c₂.supp).edgeFinset.map (Function.Embedding.subtype _).sym2Map) := by
  refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ hne ?_
  rcases Finset.mem_map.mp h₁ with ⟨e₁, _, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨e₂, _, heq⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ x y =>
  simp only [Function.Embedding.sym2Map_apply, Sym2.map_mk, Function.Embedding.coe_subtype,
    Sym2.eq_iff] at heq
  rcases heq with ⟨hax, _⟩ | ⟨_, hya⟩
  · have h1 := (ConnectedComponent.mem_supp_iff c₁ a.val).mp a.2
    have h2 := (ConnectedComponent.mem_supp_iff c₂ x.val).mp x.2
    rw [hax] at h2
    exact h1.symm.trans h2
  · have h1 := (ConnectedComponent.mem_supp_iff c₁ a.val).mp a.2
    have h2 := (ConnectedComponent.mem_supp_iff c₂ y.val).mp y.2
    rw [hya] at h2
    exact h1.symm.trans h2

/-- Total edge weight of a finite graph equals the sum of total edge weights over its connected
components. -/
theorem sum_connectedComponent_sym2WeightSum [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∑ c : G.ConnectedComponent,
        (G.induce c.supp).sym2WeightSum (fun e ↦ w (e.map Subtype.val)) =
      G.sym2WeightSum w := by
  rw [sym2WeightSum_def, G.edgeFinset_eq_biUnion_connectedComponent,
    Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦ G.disjoint_map_edgeFinset_connectedComponent hne)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sym2WeightSum_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [Function.Embedding.sym2Map_apply, Function.Embedding.coe_subtype]

end EdgeWeight

/-! ### 2. Weighted Cuts and Maximum Weighted Cut -/

section WeightedCut

variable {V W : Type*}

/-- The total weight of edges of `G` with one endpoint in `X` and the other in `Y`. -/
noncomputable def sym2CutWeight (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (w : Sym2 V → ℝ) (X Y : Finset V) : ℝ :=
  ∑ e ∈ G.edgeFinset,
    Sym2.lift
      ⟨fun u v ↦ if (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) then w s(u, v) else 0,
       fun u v ↦ by simp only [Sym2.eq_swap, or_comm, and_comm]⟩ e

theorem sym2CutWeight_def (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (w : Sym2 V → ℝ) (X Y : Finset V) :
    G.sym2CutWeight w X Y =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun u v ↦ if (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) then w s(u, v) else 0,
           fun u v ↦ by simp only [Sym2.eq_swap, or_comm, and_comm]⟩ e :=
  rfl

/-- `SimpleGraph.sym2CutWeight` is independent of the `Fintype G.edgeSet` instance. -/
theorem sym2CutWeight_congr_fintype (G : SimpleGraph V) (h1 h2 : Fintype G.edgeSet) [DecidableEq V]
    (w : Sym2 V → ℝ) (X Y : Finset V) :
    @sym2CutWeight V G h1 _ w X Y = @sym2CutWeight V G h2 _ w X Y := by
  rw [Subsingleton.elim h1 h2]

/-- Symmetry of `SimpleGraph.sym2CutWeight` in its two vertex sets. -/
theorem sym2CutWeight_comm (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (w : Sym2 V → ℝ) (X Y : Finset V) :
    G.sym2CutWeight w X Y = G.sym2CutWeight w Y X := by
  rw [sym2CutWeight_def, sym2CutWeight_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk, or_comm]

@[simp, grind =]
theorem sym2CutWeight_bot [DecidableEq V] (w : Sym2 V → ℝ) (X Y : Finset V) :
    (⊥ : SimpleGraph V).sym2CutWeight w X Y = 0 := by
  simp [sym2CutWeight_def]

/-- `G.sym2CutWeight w X Y` equals the total edge weight of `G.between (X : Set V) (Y : Set V)`. -/
theorem sym2CutWeight_eq_sym2WeightSum_between [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} [Fintype G.edgeSet] [Fintype (G.between (X : Set V) (Y : Set V)).edgeSet]
    (w : Sym2 V → ℝ) :
    G.sym2CutWeight w X Y = (G.between (X : Set V) (Y : Set V)).sym2WeightSum w := by
  rw [sym2CutWeight_def, sym2WeightSum_def]
  have hsub : (G.between (X : Set V) (Y : Set V)).edgeFinset ⊆ G.edgeFinset :=
    edgeFinset_mono between_le
  have hterm : ∀ e ∈ G.edgeFinset,
      Sym2.lift
        ⟨fun u v ↦ if (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) then w s(u, v) else 0,
         fun u v ↦ by simp only [Sym2.eq_swap, or_comm, and_comm]⟩ e =
        if e ∈ (G.between (X : Set V) (Y : Set V)).edgeFinset then w e else 0 := by
    intro e he
    induction e using Sym2.ind with | _ u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp (mem_edgeFinset.mp he)
    simp only [Sym2.lift_mk, mem_edgeFinset, mem_edgeSet, between_adj, SetLike.mem_coe, hadj,
      true_and]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- Under unit weights, `G.sym2CutWeight (fun _ ↦ 1) X Y` equals `(G.cutEdgeCount X Y : ℝ)` for
disjoint `X` and `Y`. -/
theorem sym2CutWeight_const_one [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (h : Disjoint X Y) :
    G.sym2CutWeight (fun _ ↦ 1) X Y = (G.cutEdgeCount X Y : ℝ) := by
  rw [sym2CutWeight_eq_sym2WeightSum_between, sym2WeightSum_const_one,
    G.cutEdgeCount_eq_card_edgeFinset_between h]

/-- Cut weight is non-negative when `w` is non-negative on `G`. -/
theorem sym2CutWeight_nonneg {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) (X Y : Finset V) :
    0 ≤ G.sym2CutWeight w X Y := by
  rw [sym2CutWeight_def]
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  split_ifs
  · exact hw s(u, v) (mem_edgeFinset.mp he)
  · exact le_rfl

/-- Cut weight never exceeds total edge weight under non-negative edge weights. -/
theorem sym2CutWeight_le_sym2WeightSum {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableEq V]
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) (X Y : Finset V) :
    G.sym2CutWeight w X Y ≤ G.sym2WeightSum w := by
  rw [sym2CutWeight_def, sym2WeightSum_def]
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  split_ifs
  · exact le_rfl
  · exact hw s(u, v) (mem_edgeFinset.mp he)

/-- Under non-negative weights on `G`, cut weight is monotone under subgraphs `H ≤ G`. -/
theorem sym2CutWeight_mono {H G : SimpleGraph V} [Fintype H.edgeSet] [Fintype G.edgeSet]
    [DecidableEq V] {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) (hle : H ≤ G)
    (X Y : Finset V) :
    H.sym2CutWeight w X Y ≤ G.sym2CutWeight w X Y := by
  rw [sym2CutWeight_def, sym2CutWeight_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hle) fun e he _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk]
  split_ifs
  · exact hw s(u, v) (mem_edgeFinset.mp he)
  · exact le_rfl

/-- If `G` is bipartite with respect to `(X, Y)`, then
`G.sym2CutWeight w X Y = G.sym2WeightSum w`. -/
theorem sym2CutWeight_eq_sym2WeightSum_of_isBipartiteWith {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableEq V] {X Y : Finset V} (h : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (w : Sym2 V → ℝ) :
    G.sym2CutWeight w X Y = G.sym2WeightSum w := by
  rw [sym2CutWeight_def, sym2WeightSum_def]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hmem := h.mem_of_adj (G.mem_edgeSet.mp (mem_edgeFinset.mp he))
  simp only [Sym2.lift_mk, SetLike.mem_coe] at hmem ⊢
  simp only [hmem, ↓reduceIte]

/-- Graph isomorphisms preserve weighted cut values. -/
theorem Iso.sym2CutWeight_map [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet] (φ : G ≃g H)
    (w : Sym2 W → ℝ) (X Y : Finset V) :
    G.sym2CutWeight (fun e ↦ w (e.map φ)) X Y =
      H.sym2CutWeight w (X.map φ.toEquiv.toEmbedding) (Y.map φ.toEquiv.toEmbedding) := by
  rw [sym2CutWeight_def, sym2CutWeight_def]
  refine Finset.sum_bij (fun e _ ↦ e.map φ) ?_ ?_ ?_ fun e _ ↦ ?_
  · intro e he; exact mem_edgeFinset.mpr (φ.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he))
  · intro _ _ _ _ h; exact Sym2.map.injective φ.injective h
  · intro e' he'
    refine ⟨e'.map φ.symm,
      mem_edgeFinset.mpr (φ.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp he')), ?_⟩
    induction e' using Sym2.ind with | _ a b => simp
  · induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk, Sym2.map_mk, Finset.mem_map, RelIso.coe_fn_toEquiv,
      Equiv.toEmbedding_apply, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]

private lemma sym2CutWeight_compl_eq_sum_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (X : Finset V) :
    G.sym2CutWeight w X Xᶜ =
      ∑ c : G.ConnectedComponent,
        (G.induce c.supp).sym2CutWeight (fun e ↦ w (e.map Subtype.val))
          (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X)
          (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X)ᶜ := by
  rw [sym2CutWeight_def, G.edgeFinset_eq_biUnion_connectedComponent,
    Finset.sum_biUnion (fun c₁ _ c₂ _ hne ↦ G.disjoint_map_edgeFinset_connectedComponent hne)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [sym2CutWeight_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  simp only [Sym2.lift_mk, Function.Embedding.sym2Map_apply, Sym2.map_mk,
    Function.Embedding.coe_subtype, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The *maximum weighted cut* $\mathrm{mac}(G, w)$ of a finite graph `G` with edge weights `w`,
defined as the maximum of `G.sym2CutWeight w X Xᶜ` over all `X : Finset V`. -/
noncomputable def maxCutWeight (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) : ℝ :=
  (Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty fun X ↦ G.sym2CutWeight w X Xᶜ

theorem maxCutWeight_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    G.maxCutWeight w =
      (Finset.univ : Finset (Finset V)).sup' Finset.univ_nonempty fun X ↦ G.sym2CutWeight w X Xᶜ :=
  rfl

/-- `SimpleGraph.maxCutWeight` is independent of the `Fintype G.edgeSet` instance. -/
theorem maxCutWeight_congr_fintype (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (h1 h2 : Fintype G.edgeSet) (w : Sym2 V → ℝ) :
    @maxCutWeight V G _ _ h1 w = @maxCutWeight V G _ _ h2 w := by
  rw [Subsingleton.elim h1 h2]

/-- The cut weight of `(X, Xᶜ)` is at most `G.maxCutWeight w`. -/
theorem sym2CutWeight_compl_le_maxCutWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) (X : Finset V) :
    G.sym2CutWeight w X Xᶜ ≤ G.maxCutWeight w :=
  Finset.le_sup' (fun S : Finset V ↦ G.sym2CutWeight w S Sᶜ) (Finset.mem_univ X)

/-- The cut weight of any bipartition `(X, Y)` is at most `G.maxCutWeight w`. -/
theorem sym2CutWeight_le_maxCutWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) {X Y : Finset V} (h : IsBipartition X Y) :
    G.sym2CutWeight w X Y ≤ G.maxCutWeight w :=
  h.compl_eq ▸ G.sym2CutWeight_compl_le_maxCutWeight w X

/-- Upper-bound characterization of `G.maxCutWeight w` across all bipartitions. -/
theorem maxCutWeight_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) {B : ℝ} :
    G.maxCutWeight w ≤ B ↔ ∀ X Y : Finset V, IsBipartition X Y → G.sym2CutWeight w X Y ≤ B :=
  ⟨fun h _ _ hXY ↦ (G.sym2CutWeight_le_maxCutWeight w hXY).trans h,
   fun h ↦ Finset.sup'_le _ _ fun X _ ↦ h X Xᶜ (isBipartition_compl X)⟩

/-- Every finite graph admits a bipartition `(X, Y)` achieving `G.maxCutWeight w`. -/
theorem exists_isBipartition_sym2CutWeight_eq_maxCutWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    ∃ X Y : Finset V, IsBipartition X Y ∧ G.sym2CutWeight w X Y = G.maxCutWeight w := by
  obtain ⟨X, _, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
    (Finset.univ : Finset (Finset V)).Nonempty) fun S ↦ G.sym2CutWeight w S Sᶜ
  exact ⟨X, Xᶜ, isBipartition_compl X, hsup.symm⟩

/-- `G.maxCutWeight w` equals `sSup` of `G.sym2CutWeight w X Y` over all bipartitions `(X, Y)`. -/
theorem maxCutWeight_eq_sSup [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w : Sym2 V → ℝ) :
    G.maxCutWeight w =
      sSup {r : ℝ | ∃ X Y : Finset V, IsBipartition X Y ∧ G.sym2CutWeight w X Y = r} := by
  let S : Set ℝ := {r : ℝ | ∃ X Y : Finset V, IsBipartition X Y ∧ G.sym2CutWeight w X Y = r}
  have hne : S.Nonempty := ⟨G.sym2CutWeight w ∅ ∅ᶜ, ∅, ∅ᶜ, isBipartition_compl ∅, rfl⟩
  have hbdd : BddAbove S := ⟨G.maxCutWeight w, fun _ ⟨_, _, hXY, hr⟩ ↦
    hr ▸ G.sym2CutWeight_le_maxCutWeight w hXY⟩
  obtain ⟨X, Y, hXY, hcut⟩ := G.exists_isBipartition_sym2CutWeight_eq_maxCutWeight w
  exact le_antisymm (le_csSup hbdd ⟨X, Y, hXY, hcut⟩)
    (csSup_le hne fun _ ⟨_, _, hAB, hr⟩ ↦ hr ▸ G.sym2CutWeight_le_maxCutWeight w hAB)

@[simp, grind =]
theorem maxCutWeight_bot [Fintype V] [DecidableEq V] (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).maxCutWeight w = 0 := by
  obtain ⟨X, Y, _, hcut⟩ := (⊥ : SimpleGraph V).exists_isBipartition_sym2CutWeight_eq_maxCutWeight w
  simpa [sym2CutWeight_bot] using hcut.symm

/-- Maximum weighted cut is non-negative when `w` is non-negative on `G`. -/
theorem maxCutWeight_nonneg [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) :
    0 ≤ G.maxCutWeight w :=
  (G.sym2CutWeight_nonneg hw ∅ ∅ᶜ).trans (G.sym2CutWeight_compl_le_maxCutWeight w ∅)

/-- Maximum weighted cut never exceeds total edge weight under non-negative weights. -/
theorem maxCutWeight_le_sym2WeightSum [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) :
    G.maxCutWeight w ≤ G.sym2WeightSum w :=
  (G.maxCutWeight_le_iff w).mpr fun X Y _ ↦ G.sym2CutWeight_le_sym2WeightSum hw X Y

/-- Under non-negative weights on `G`, `maxCutWeight` is monotone under subgraphs `H ≤ G`. -/
theorem maxCutWeight_mono [Fintype V] [DecidableEq V] {H G : SimpleGraph V}
    [Fintype H.edgeSet] [Fintype G.edgeSet] {w : Sym2 V → ℝ}
    (hw : G.IsNonnegEdgeWeight w) (hle : H ≤ G) :
    H.maxCutWeight w ≤ G.maxCutWeight w :=
  (H.maxCutWeight_le_iff w).mpr fun X Y hXY ↦
    (sym2CutWeight_mono hw hle X Y).trans (G.sym2CutWeight_le_maxCutWeight w hXY)

/-- Under unit weights, `G.maxCutWeight (fun _ ↦ 1)` equals `(G.maxCutSize : ℝ)`. -/
theorem maxCutWeight_const_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxCutWeight (fun _ ↦ 1) = (G.maxCutSize : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY, hcut⟩ := G.exists_isBipartition_sym2CutWeight_eq_maxCutWeight (fun _ ↦ 1)
    rw [← hcut, sym2CutWeight_const_one hXY.1]
    exact_mod_cast G.cutEdgeCount_le_maxCutSize hXY
  · obtain ⟨A, B, hAB⟩ := G.exists_isMaxCut
    have heq := (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hAB).2
    rw [← heq, ← sym2CutWeight_const_one hAB.1.1]
    exact G.sym2CutWeight_le_maxCutWeight (fun _ ↦ 1) hAB.1

/-- For any bipartite graph `G`, `G.sym2WeightSum w ≤ G.maxCutWeight w` (for arbitrary `w`). -/
theorem IsBipartite.sym2WeightSum_le_maxCutWeight [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hbip : G.IsBipartite) (w : Sym2 V → ℝ) :
    G.sym2WeightSum w ≤ G.maxCutWeight w := by
  classical
  obtain ⟨s, t, hst⟩ := isBipartite_iff_exists_isBipartiteWith.mp hbip
  let X : Finset V := s.toFinset
  have hXY : G.IsBipartiteWith (X : Set V) ((Xᶜ : Finset V) : Set V) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_compl_right, fun u v huv ↦ ?_⟩
    rcases hst.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr hu,
        Finset.mem_coe.mpr (Finset.mem_compl.mpr (Set.mem_toFinset.not.mpr
          (Set.disjoint_right.mp hst.disjoint hv)))⟩
    · exact Or.inr ⟨Finset.mem_coe.mpr (Finset.mem_compl.mpr (Set.mem_toFinset.not.mpr
          (Set.disjoint_right.mp hst.disjoint hu))),
        Set.mem_toFinset.mpr hv⟩
  rw [← sym2CutWeight_eq_sym2WeightSum_of_isBipartiteWith hXY w]
  exact G.sym2CutWeight_compl_le_maxCutWeight w X

/-- For a bipartite graph `G` with non-negative weights `w`,
`G.maxCutWeight w = G.sym2WeightSum w`. -/
theorem maxCutWeight_eq_sym2WeightSum_of_isBipartite [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hbip : G.IsBipartite) {w : Sym2 V → ℝ}
    (hw : G.IsNonnegEdgeWeight w) :
    G.maxCutWeight w = G.sym2WeightSum w :=
  le_antisymm (maxCutWeight_le_sym2WeightSum hw) (hbip.sym2WeightSum_le_maxCutWeight w)

private lemma isBipartition_map {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁]
    [Fintype U₂] [DecidableEq U₂] (e : U₁ ≃ U₂) {A B : Finset U₁}
    (hAB : IsBipartition A B) :
    IsBipartition (A.map e.toEmbedding) (B.map e.toEmbedding) := by
  refine ⟨Finset.disjoint_left.mpr fun y hyA hyB ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hyA with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hyB with ⟨b, hb, hab⟩
    exact Finset.disjoint_left.mp hAB.1 ha ((e.injective hab) ▸ hb)
  · rw [← Finset.map_union, hAB.2]
    ext y; simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and,
      iff_true]
    exact ⟨e.symm y, e.apply_symm_apply y⟩

/-- Maximum weighted cut is invariant under graph isomorphism. -/
theorem Iso.maxCutWeight_map [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (φ : G ≃g H) (w : Sym2 W → ℝ) :
    G.maxCutWeight (fun e ↦ w (e.map φ)) = H.maxCutWeight w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY, hcut⟩ := G.exists_isBipartition_sym2CutWeight_eq_maxCutWeight
      (fun e ↦ w (e.map φ))
    rw [← hcut, φ.sym2CutWeight_map w X Y]
    exact H.sym2CutWeight_le_maxCutWeight w (isBipartition_map φ.toEquiv hXY)
  · obtain ⟨X', Y', hXY', hcut'⟩ := H.exists_isBipartition_sym2CutWeight_eq_maxCutWeight w
    have hpre : G.sym2CutWeight (fun e ↦ w (e.map φ))
        (X'.map φ.symm.toEquiv.toEmbedding) (Y'.map φ.symm.toEquiv.toEmbedding) =
        H.sym2CutWeight w X' Y' := by
      rw [φ.sym2CutWeight_map w]
      congr 1 <;>
      · ext z
        simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
        exact ⟨fun ⟨a, ⟨b, hb, hba⟩, haz⟩ ↦ by simpa [← haz, ← hba] using hb,
          fun hz ↦ ⟨φ.symm z, ⟨z, hz, rfl⟩, φ.apply_symm_apply z⟩⟩
    rw [← hcut', ← hpre]
    exact G.sym2CutWeight_le_maxCutWeight _ (isBipartition_map φ.symm.toEquiv hXY')

/-- Maximum weighted cut is additive over the connected components of a finite graph. -/
theorem maxCutWeight_eq_sum_connectedComponent [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    G.maxCutWeight w =
      ∑ c : G.ConnectedComponent,
        (G.induce c.supp).maxCutWeight (fun e ↦ w (e.map Subtype.val)) := by
  refine le_antisymm ?_ ?_
  · rw [maxCutWeight_def]
    refine Finset.sup'_le _ _ fun X _ ↦ ?_
    rw [sym2CutWeight_compl_eq_sum_connectedComponent G w X]
    exact Finset.sum_le_sum fun c _ ↦ (G.induce c.supp).sym2CutWeight_compl_le_maxCutWeight _ _
  · have hmax : ∀ c : G.ConnectedComponent, ∃ Y : Finset c.supp,
        (G.induce c.supp).sym2CutWeight (fun e ↦ w (e.map Subtype.val)) Y Yᶜ =
          (G.induce c.supp).maxCutWeight (fun e ↦ w (e.map Subtype.val)) := fun c ↦ by
      obtain ⟨Y, Z, hYZ, hcut⟩ :=
        (G.induce c.supp).exists_isBipartition_sym2CutWeight_eq_maxCutWeight
          (fun e ↦ w (e.map Subtype.val))
      exact ⟨Y, hYZ.compl_eq ▸ hcut⟩
    choose Y hY using hmax
    let X : Finset V := Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      (Y c).map (Function.Embedding.subtype _)
    have hX_eq : ∀ c : G.ConnectedComponent,
        (Finset.univ.filter fun u : c.supp ↦ u.val ∈ X) = Y c := by
      intro c; ext u
      simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coe_subtype]
      refine ⟨fun ⟨c', v, hvY, hvEq⟩ ↦ ?_, fun huY ↦ ⟨c, u, huY, rfl⟩⟩
      have hc'c : c' = c :=
        ((ConnectedComponent.mem_supp_iff c' u.val).mp (hvEq ▸ v.2)).symm.trans
          ((ConnectedComponent.mem_supp_iff c u.val).mp u.2)
      subst hc'c; exact Subtype.ext hvEq ▸ hvY
    calc
      ∑ c : G.ConnectedComponent,
          (G.induce c.supp).maxCutWeight (fun e ↦ w (e.map Subtype.val))
        = ∑ c : G.ConnectedComponent,
            (G.induce c.supp).sym2CutWeight (fun e ↦ w (e.map Subtype.val)) (Y c) (Y c)ᶜ :=
          Finset.sum_congr rfl fun c _ ↦ (hY c).symm
      _ = G.sym2CutWeight w X Xᶜ := by
          rw [sym2CutWeight_compl_eq_sum_connectedComponent G w X]
          exact Finset.sum_congr rfl fun c _ ↦ by rw [hX_eq c]
      _ ≤ G.maxCutWeight w := G.sym2CutWeight_compl_le_maxCutWeight w X

end WeightedCut

/-! ### 3. Three Canonical Open Conjectures (Gutin–Yeo) -/

section Conjectures

variable {V : Type*}

/-- **Triangle-Free Spanning-Tree Weighted Max-Cut Conjecture** (Gregory Gutin and Anders Yeo,
*Lower Bounds for Maximum Weighted Cut*, SIAM J. Discrete Math. 37 (2023), 1142–1161): for every
finite triangle-free graph `G`, every spanning tree `T ≤ G` (which automatically entails
`G.Connected`), and every non-negative weight `w` on `G`,
$\mathrm{mac}(G, w) \ge w(G) / 2 + (3 / 8) w(T)$. -/
def TriangleFreeTreeCutConjecture : Prop :=
  ∀ (n : ℕ) (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj],
    G.CliqueFree 3 → T ≤ G → T.IsTree → ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
      G.sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤ G.maxCutWeight w

theorem triangleFreeTreeCutConjecture_def :
    TriangleFreeTreeCutConjecture ↔
      ∀ (n : ℕ) (G T : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel T.Adj],
        G.CliqueFree 3 → T ≤ G → T.IsTree → ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
          G.sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤ G.maxCutWeight w :=
  Iff.rfl

/-- Finite-type transfer for `TriangleFreeTreeCutConjecture`: under the conjecture, any
triangle-free graph `G` on an arbitrary finite vertex type `[Fintype V]` with spanning tree
`T ≤ G` and non-negative weight `w` satisfies the `3 / 8` tree-cut bound. -/
theorem TriangleFreeTreeCutConjecture.forall_fintype
    (hConj : TriangleFreeTreeCutConjecture) [Fintype V] [DecidableEq V]
    (G T : SimpleGraph V) [Fintype G.edgeSet] [Fintype T.edgeSet]
    (hcf : G.CliqueFree 3) (hle : T ≤ G) (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) :
    G.sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤ G.maxCutWeight w := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let T' : SimpleGraph (Fin (Fintype.card V)) := T.map e.toEmbedding
  let φ : G ≃g G' := Iso.map e G
  let ψ : T ≃g T' := Iso.map e T
  let w' : Sym2 (Fin (Fintype.card V)) → ℝ := fun x ↦ w (x.map e.symm)
  have hφ : ∀ a : V, φ a = e a := fun _ ↦ rfl
  have hw_eq : ∀ x : Sym2 V, w' (x.map φ) = w x := fun x ↦ by
    induction x using Sym2.ind with | _ a b => simp [w', hφ]
  have hcf' : G'.CliqueFree 3 := hcf.comap φ.symm.toEmbedding.isContained
  have hle' : T' ≤ G' := SimpleGraph.map_monotone e.toEmbedding hle
  have hT' : T'.IsTree := ψ.isTree_iff.mp hT
  have hw' : G'.IsNonnegEdgeWeight w' := by
    rw [← φ.isNonnegEdgeWeight_comp_iff]
    simpa only [hw_eq] using hw
  have hbound := hConj (Fintype.card V) G' T' hcf' hle' hT' w' hw'
  have hGsum : G.sym2WeightSum w = G'.sym2WeightSum w' := by
    rw [← φ.sym2WeightSum_map w']
    congr 1; funext x; exact (hw_eq x).symm
  have hTsum : T.sym2WeightSum w = T'.sym2WeightSum w' := by
    rw [← ψ.sym2WeightSum_map w']
    congr 1; funext x; exact (hw_eq x).symm
  have hGcut : G.maxCutWeight w = G'.maxCutWeight w' := by
    rw [← φ.maxCutWeight_map w']
    congr 1; funext x; exact (hw_eq x).symm
  rw [hGsum, hTsum, hGcut]
  exact hbound

/-- Equivalence of `TriangleFreeTreeCutConjecture` with its formulation over arbitrary finite
vertex types `V : Type`. -/
theorem triangleFreeTreeCutConjecture_iff_forall_fintype :
    TriangleFreeTreeCutConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
        [DecidableRel G.Adj] [DecidableRel T.Adj],
        G.CliqueFree 3 → T ≤ G → T.IsTree → ∀ w : Sym2 V → ℝ, G.IsNonnegEdgeWeight w →
          G.sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤ G.maxCutWeight w :=
  ⟨fun h _ _ _ G T _ _ hcf hle hT _ hw ↦ h.forall_fintype G T hcf hle hT hw,
   fun h n G T _ _ hcf hle hT w hw ↦ h (Fin n) G T hcf hle hT w hw⟩

/-- **Subcubic Triangle-Free Weighted Max-Cut Conjecture** (Gregory Gutin and Anders Yeo,
*Lower Bounds for Maximum Weighted Cut*, SIAM J. Discrete Math. 37 (2023), 1142–1161): every
finite triangle-free graph `G` of maximum degree at most `3` with non-negative edge weights `w`
satisfies $\mathrm{mac}(G, w) \ge (4 / 5) w(G)$. -/
def SubcubicWeightedCutConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) → ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
      (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w

theorem subcubicWeightedCutConjecture_def :
    SubcubicWeightedCutConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
        ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
          (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w :=
  Iff.rfl

/-- Equivalence of `SubcubicWeightedCutConjecture` with the `G.maxDegree ≤ 3` formulation. -/
theorem subcubicWeightedCutConjecture_iff_maxDegree_le_three :
    SubcubicWeightedCutConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.CliqueFree 3 → G.maxDegree ≤ 3 → ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
          (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w := by
  refine ⟨fun h n G _ hcf hmax w hw ↦
    h n G hcf (fun v ↦ (G.degree_le_maxDegree v).trans hmax) w hw,
    fun h n G _ hcf hdeg w hw ↦
    h n G hcf (G.maxDegree_le_of_forall_degree_le 3 hdeg) w hw⟩

/-- Finite-type transfer for `SubcubicWeightedCutConjecture`: under the conjecture, any
triangle-free subcubic graph `G` on `[Fintype V]` with non-negative weights `w` satisfies
`(4 / 5) * G.sym2WeightSum w ≤ G.maxCutWeight w`. -/
theorem SubcubicWeightedCutConjecture.forall_fintype
    (hConj : SubcubicWeightedCutConjecture) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 3)
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) :
    (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := Iso.map e G
  let w' : Sym2 (Fin (Fintype.card V)) → ℝ := fun x ↦ w (x.map e.symm)
  have hφ : ∀ a : V, φ a = e a := fun _ ↦ rfl
  have hw_eq : ∀ x : Sym2 V, w' (x.map φ) = w x := fun x ↦ by
    induction x using Sym2.ind with | _ a b => simp [w', hφ]
  have hcf' : G'.CliqueFree 3 := hcf.comap φ.symm.toEmbedding.isContained
  have hdeg' : ∀ u, G'.degree u ≤ 3 := fun u ↦ by
    rw [← φ.apply_symm_apply u, φ.degree_eq]
    exact hdeg (φ.symm u)
  have hw' : G'.IsNonnegEdgeWeight w' := by
    rw [← φ.isNonnegEdgeWeight_comp_iff]
    simpa only [hw_eq] using hw
  have hbound := hConj (Fintype.card V) G' hcf' hdeg' w' hw'
  have hGsum : G.sym2WeightSum w = G'.sym2WeightSum w' := by
    rw [← φ.sym2WeightSum_map w']
    congr 1; funext x; exact (hw_eq x).symm
  have hGcut : G.maxCutWeight w = G'.maxCutWeight w' := by
    rw [← φ.maxCutWeight_map w']
    congr 1; funext x; exact (hw_eq x).symm
  rw [hGsum, hGcut]
  exact hbound

/-- Equivalence of `SubcubicWeightedCutConjecture` with its formulation over arbitrary finite
vertex types `V : Type`. -/
theorem subcubicWeightedCutConjecture_iff_forall_fintype :
    SubcubicWeightedCutConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
        ∀ w : Sym2 V → ℝ, G.IsNonnegEdgeWeight w →
          (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w :=
  ⟨fun h _ _ _ G _ hcf hdeg _ hw ↦ h.forall_fintype G hcf hdeg hw,
   fun h n G _ hcf hdeg w hw ↦ h (Fin n) G hcf hdeg w hw⟩

/-- `SubcubicWeightedCutConjecture` is equivalent to its restriction to connected graphs. -/
theorem subcubicWeightedCutConjecture_iff_connected :
    SubcubicWeightedCutConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
        ∀ w : Sym2 (Fin n) → ℝ, G.IsNonnegEdgeWeight w →
          (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w := by
  refine ⟨fun h n G _ _ hcf hdeg w hw ↦ h n G hcf hdeg w hw, fun h n G _ hcf hdeg w hw ↦ ?_⟩
  classical
  have hcomp : ∀ c : G.ConnectedComponent,
      (4 / 5 : ℝ) * (G.induce c.supp).sym2WeightSum (fun e ↦ w (e.map Subtype.val)) ≤
        (G.induce c.supp).maxCutWeight (fun e ↦ w (e.map Subtype.val)) := by
    intro c
    let m : ℕ := Fintype.card c.supp
    let e : c.supp ≃ Fin m := Fintype.equivFin c.supp
    let Gc : SimpleGraph (Fin m) := (G.induce c.supp).map e.toEmbedding
    let φ : G.induce c.supp ≃g Gc := Iso.map e (G.induce c.supp)
    let wc : Sym2 (Fin m) → ℝ := fun x ↦ w ((x.map e.symm).map Subtype.val)
    have hφ : ∀ a : c.supp, φ a = e a := fun _ ↦ rfl
    have hwc_eq : ∀ x : Sym2 c.supp, wc (x.map φ) = w (x.map Subtype.val) := fun x ↦ by
      induction x using Sym2.ind with | _ a b => simp [wc, hφ]
    have hconn_c : Gc.Connected := φ.connected_iff.mp c.maximal_connected_induce_supp.prop
    have hcf_c : Gc.CliqueFree 3 :=
      (hcf.comap (Embedding.induce c.supp).isContained).comap φ.symm.toEmbedding.isContained
    have hdeg_c : ∀ u : Fin m, Gc.degree u ≤ 3 := fun u ↦ by
      rw [← φ.apply_symm_apply u, φ.degree_eq]
      have hsub : G.neighborSet (φ.symm u).val ⊆ c.supp := fun y hy ↦
        (c.mem_supp_congr_adj hy).mp (φ.symm u).2
      rw [G.degree_induce_of_neighborSet_subset hsub]
      exact hdeg (φ.symm u).val
    have hwc : Gc.IsNonnegEdgeWeight wc := by
      rw [← φ.isNonnegEdgeWeight_comp_iff]
      intro x hx
      dsimp only
      rw [hwc_eq]
      induction x using Sym2.ind with | _ a b => exact hw.adj hx
    have hbound := h m Gc hconn_c hcf_c hdeg_c wc hwc
    have hsum : (G.induce c.supp).sym2WeightSum (fun e ↦ w (e.map Subtype.val)) =
        Gc.sym2WeightSum wc := by
      rw [← φ.sym2WeightSum_map wc]
      congr 1; funext x; exact (hwc_eq x).symm
    have hcut : (G.induce c.supp).maxCutWeight (fun e ↦ w (e.map Subtype.val)) =
        Gc.maxCutWeight wc := by
      rw [← φ.maxCutWeight_map wc]
      congr 1; funext x; exact (hwc_eq x).symm
    rw [hsum, hcut]
    exact hbound
  rw [← G.sum_connectedComponent_sym2WeightSum w,
    G.maxCutWeight_eq_sum_connectedComponent w, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ hcomp c

/-- **Subcubic Triangle-Free 5-Cycle Transversal Conjecture** (Gregory Gutin and Anders Yeo,
*Lower Bounds for Maximum Weighted Cut*, SIAM J. Discrete Math. 37 (2023), 1142–1161): every
finite triangle-free graph `G` of maximum degree at most `3` admits an edge subset
`E' ⊆ G.edgeFinset` intersecting every unoriented `5`-cycle of `G` in exactly one edge. -/
def SubcubicFiveCycleTransversalConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
      ∃ E' ⊆ G.edgeFinset, ∀ γ : G.SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1

theorem subcubicFiveCycleTransversalConjecture_def :
    SubcubicFiveCycleTransversalConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
          ∃ E' ⊆ G.edgeFinset, ∀ γ : G.SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1 :=
  Iff.rfl

/-- Equivalence between `SimpleCycle` transversal and closed cycle-walk transversal for a fixed
cycle length `k`. -/
theorem forall_simpleCycle_card_inter_eq_one_iff_walk [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (E' : Finset (Sym2 V)) :
    (∀ γ : G.SimpleCycle, γ.length = k → (γ.edges ∩ E').card = 1) ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length = k →
        (c.edges.toFinset ∩ E').card = 1 := by
  refine ⟨fun h u c hc hlen ↦ ?_, fun h γ hlen ↦ ?_⟩
  · simpa [SimpleCycle.edges_ofWalk_eq_toFinset c hc] using
      h (SimpleCycle.ofWalk c hc) (by simp [hlen])
  · obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    simpa [SimpleCycle.edges_ofWalk_eq_toFinset c hc] using h u c hc (by simpa using hlen)

/-- Walk formulation of `SubcubicFiveCycleTransversalConjecture`. -/
theorem subcubicFiveCycleTransversalConjecture_iff_walk :
    SubcubicFiveCycleTransversalConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
          ∃ E' ⊆ G.edgeFinset, ∀ (u : Fin n) (c : G.Walk u u),
            c.IsCycle → c.length = 5 → (c.edges.toFinset ∩ E').card = 1 := by
  refine ⟨fun h n G _ hcf hdeg ↦ ?_, fun h n G _ hcf hdeg ↦ ?_⟩
  · obtain ⟨E', hsub, htrans⟩ := h n G hcf hdeg
    exact ⟨E', hsub, (forall_simpleCycle_card_inter_eq_one_iff_walk G 5 E').mp htrans⟩
  · obtain ⟨E', hsub, htrans⟩ := h n G hcf hdeg
    exact ⟨E', hsub, (forall_simpleCycle_card_inter_eq_one_iff_walk G 5 E').mpr htrans⟩

/-- Finite-type transfer for `SubcubicFiveCycleTransversalConjecture`: under the conjecture, any
triangle-free subcubic graph `G` on `[Fintype V]` admits a 1-edge `5`-cycle transversal. -/
theorem SubcubicFiveCycleTransversalConjecture.forall_fintype
    (hConj : SubcubicFiveCycleTransversalConjecture) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ E' ⊆ G.edgeFinset, ∀ γ : G.SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let φ : G ≃g G' := Iso.map e G
  have hcf' : G'.CliqueFree 3 := hcf.comap φ.symm.toEmbedding.isContained
  have hdeg' : ∀ u, G'.degree u ≤ 3 := fun u ↦ by
    rw [← φ.apply_symm_apply u, φ.degree_eq]
    exact hdeg (φ.symm u)
  obtain ⟨E', -, htrans'⟩ := hConj (Fintype.card V) G' hcf' hdeg'
  let E : Finset (Sym2 V) := G.edgeFinset.filter fun x ↦ x.map φ ∈ E'
  refine ⟨E, Finset.filter_subset _ _,
    (forall_simpleCycle_card_inter_eq_one_iff_walk G 5 E).mpr fun u c hc hlen ↦ ?_⟩
  have hc' := (forall_simpleCycle_card_inter_eq_one_iff_walk G' 5 E').mp htrans'
    (φ u) (c.map φ.toHom) (hc.map φ.injective) (by simpa using hlen)
  have hbij : ((c.edges.toFinset ∩ E).map φ.toEquiv.toEmbedding.sym2Map) =
      (c.map φ.toHom).edges.toFinset ∩ E' := by
    ext x
    simp only [Finset.mem_map, Finset.mem_inter, List.mem_toFinset, Walk.edges_map,
      List.mem_map, Function.Embedding.sym2Map_apply, RelIso.coe_fn_toEquiv,
      Equiv.toEmbedding_apply, E, Finset.mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨a, ⟨ha_c, ha_G, ha_E'⟩, rfl⟩
      exact ⟨⟨a, ha_c, rfl⟩, ha_E'⟩
    · rintro ⟨⟨a, ha_c, rfl⟩, ha_E'⟩
      exact ⟨a, ⟨ha_c, c.edges_subset_edgeSet ha_c, ha_E'⟩, rfl⟩
  rw [← Finset.card_map φ.toEquiv.toEmbedding.sym2Map, hbij, hc']

/-- Equivalence of `SubcubicFiveCycleTransversalConjecture` with its formulation over arbitrary
finite vertex types `V : Type`. -/
theorem subcubicFiveCycleTransversalConjecture_iff_forall_fintype :
    SubcubicFiveCycleTransversalConjecture ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (∀ v, G.degree v ≤ 3) →
          ∃ E' ⊆ G.edgeFinset, ∀ γ : G.SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1 :=
  ⟨fun h _ _ _ G _ hcf hdeg ↦ h.forall_fintype G hcf hdeg,
   fun h n G _ hcf hdeg ↦ h (Fin n) G hcf hdeg⟩

end Conjectures

/-! ### 4. Structural Implications Between the Conjectures -/

section Implications

/-- `SubcubicWeightedCutConjecture` implies the `3 / 8` spanning-tree weighted-cut bound for all
triangle-free subcubic graphs. -/
theorem SubcubicWeightedCutConjecture.triangleFreeTreeCut_of_subcubic
    (hConj : SubcubicWeightedCutConjecture) {V : Type*} [Fintype V] [DecidableEq V]
    (G T : SimpleGraph V) [DecidableRel G.Adj] [Fintype T.edgeSet]
    (hcf : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 3) (hle : T ≤ G) (hT : T.IsTree)
    {w : Sym2 V → ℝ} (hw : G.IsNonnegEdgeWeight w) :
    G.sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤ G.maxCutWeight w := by
  have hcut : (4 / 5 : ℝ) * G.sym2WeightSum w ≤ G.maxCutWeight w :=
    hConj.forall_fintype G hcf hdeg hw
  have htree_le : T.sym2WeightSum w ≤ G.maxCutWeight w := by
    classical
    calc
      T.sym2WeightSum w ≤ T.maxCutWeight w := hT.isBipartite.sym2WeightSum_le_maxCutWeight w
      _ ≤ G.maxCutWeight w := maxCutWeight_mono hw hle
  linarith

/-- `SubcubicWeightedCutConjecture` implies `SubcubicFiveCycleTransversalConjecture` via the
`5`-cycle multiplicity weight function. -/
theorem SubcubicWeightedCutConjecture.subcubicFiveCycleTransversalConjecture
    (hConj : SubcubicWeightedCutConjecture) :
    SubcubicFiveCycleTransversalConjecture := by
  intro n G _ hcf hdeg
  classical
  let C5 : Finset (SimpleCycle G) := G.allSimpleCycles.filter fun γ ↦ γ.length = 5
  let w : Sym2 (Fin n) → ℝ := fun e ↦ ((C5.filter fun γ ↦ e ∈ γ.edges).card : ℝ)
  have hw : G.IsNonnegEdgeWeight w := fun _ _ ↦ Nat.cast_nonneg _
  have hsum_w : G.sym2WeightSum w = 5 * (C5.card : ℝ) := by
    rw [sym2WeightSum_def]
    have hterm : ∀ e ∈ G.edgeFinset,
        w e = ∑ γ ∈ C5, if e ∈ γ.edges then (1 : ℝ) else 0 := fun e _ ↦ by
      dsimp only [w]
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    have hinner : ∀ γ ∈ C5,
        (∑ e ∈ G.edgeFinset, if e ∈ γ.edges then (1 : ℝ) else 0) = (5 : ℝ) := by
      intro γ hγ
      have hsub : γ.edges ⊆ G.edgeFinset := fun e he ↦
        mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
        Finset.sum_const, nsmul_eq_mul, mul_one, ← SimpleCycle.length_def,
        (Finset.mem_filter.mp hγ).2]
      norm_num
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcut_lb : 4 * (C5.card : ℝ) ≤ G.maxCutWeight w := by
    have h45 := hConj n G hcf hdeg w hw
    rw [hsum_w] at h45
    linarith
  obtain ⟨X, Y, hXY, hcut_eq⟩ := G.exists_isBipartition_sym2CutWeight_eq_maxCutWeight w
  let F : Finset (Sym2 (Fin n)) := (G.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeFinset
  let E' : Finset (Sym2 (Fin n)) := G.edgeFinset \ F
  have hF_sub : F ⊆ G.edgeFinset := edgeFinset_mono between_le
  have hF_sum : (∑ e ∈ F, w e) = G.maxCutWeight w := by
    rw [← hcut_eq, sym2CutWeight_eq_sym2WeightSum_between, sym2WeightSum_def]
  have hE'_sum : (∑ e ∈ E', w e) ≤ (C5.card : ℝ) := by
    have hadd : (∑ e ∈ F, w e) + (∑ e ∈ E', w e) = G.sym2WeightSum w := by
      rw [sym2WeightSum_def, add_comm]
      exact Finset.sum_sdiff hF_sub
    linarith
  have hhit : ∀ γ ∈ C5, 1 ≤ (γ.edges ∩ E').card := by
    intro γ hγ
    refine Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_)
    have hsubF : ∀ e ∈ γ.edges,
        e ∈ (G.between (X : Set (Fin n)) (Y : Set (Fin n))).edgeSet := by
      intro e he
      have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
      have he_notE' : e ∉ E' := fun he' ↦ by
        simpa [hempty] using Finset.mem_inter.mpr ⟨he, he'⟩
      have heF : e ∈ F := by
        by_contra hnotF
        exact he_notE' (Finset.mem_sdiff.mpr ⟨heG, hnotF⟩)
      exact mem_edgeFinset.mp heF
    obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have heven := isBipartite_iff_forall_walk_even_length.mp
      (between_isBipartite (Finset.disjoint_coe.mpr hXY.1)) u
      (c.transfer _ fun e he ↦ hsubF e ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mpr he))
    have hlen : c.length = 5 := by
      simpa using (Finset.mem_filter.mp hγ).2
    rw [Walk.length_transfer, hlen] at heven
    exact (by decide : ¬ Even 5) heven
  have hdbl :
      (∑ γ ∈ C5, (γ.edges ∩ E').card : ℕ) = ∑ e ∈ E', (C5.filter fun γ ↦ e ∈ γ.edges).card := by
    have h1 : ∀ γ ∈ C5, (γ.edges ∩ E').card = ∑ e ∈ E', if e ∈ γ.edges then 1 else 0 := by
      intro γ _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.inter_comm]
    have h2 : ∀ e ∈ E', (C5.filter fun γ ↦ e ∈ γ.edges).card =
        ∑ γ ∈ C5, if e ∈ γ.edges then 1 else 0 := fun e _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have hsum_le : (∑ γ ∈ C5, (γ.edges ∩ E').card) ≤ C5.card := by
    have hreal : ((∑ γ ∈ C5, (γ.edges ∩ E').card : ℕ) : ℝ) ≤ (C5.card : ℝ) := by
      rw [hdbl, Nat.cast_sum]
      exact hE'_sum
    exact_mod_cast hreal
  refine ⟨E', Finset.sdiff_subset, fun γ hlen ↦ ?_⟩
  have hγ : γ ∈ C5 := Finset.mem_filter.mpr ⟨G.mem_allSimpleCycles γ, hlen⟩
  have hge1 : 1 ≤ (γ.edges ∩ E').card := hhit γ hγ
  have hle1 : (γ.edges ∩ E').card ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ (γ.edges ∩ E').card := by omega
    have hsplit : (γ.edges ∩ E').card + ∑ δ ∈ C5.erase γ, (δ.edges ∩ E').card =
        ∑ δ ∈ C5, (δ.edges ∩ E').card :=
      Finset.add_sum_erase C5 (fun δ ↦ (δ.edges ∩ E').card) hγ
    have hrest : C5.card - 1 ≤ ∑ δ ∈ C5.erase γ, (δ.edges ∩ E').card := calc
      C5.card - 1 = (C5.erase γ).card := (Finset.card_erase_of_mem hγ).symm
      _ = ∑ _δ ∈ C5.erase γ, 1 := by simp
      _ ≤ ∑ δ ∈ C5.erase γ, (δ.edges ∩ E').card :=
        Finset.sum_le_sum fun δ hδ ↦ hhit δ (Finset.mem_of_mem_erase hδ)
    omega
  omega

end Implications

/-! ### 5. Base Cases on `cycleGraph 5`, Sharpness, and `[Nontrivial]` Witnesses -/

section BaseCasesAndWitnesses

/-- Every vertex of `cycleGraph 5` has degree `2 ≤ 3`. -/
theorem cycleGraph_five_degree_le_three (v : Fin 5) : (cycleGraph 5).degree v ≤ 3 := by
  rw [cycleGraph_degree_three_le]
  omega

private lemma cycleGraph_five_edgeFinset :
    (cycleGraph 5).edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} := by
  decide

private lemma cycleGraph_five_sym2WeightSum_eq (w : Sym2 (Fin 5) → ℝ) :
    (cycleGraph 5).sym2WeightSum w =
      w s(0, 1) + w s(1, 2) + w s(2, 3) + w s(3, 4) + w s(4, 0) := by
  rw [sym2WeightSum_def, cycleGraph_five_edgeFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sym2CutWeight_cycleGraph_five_eq (w : Sym2 (Fin 5) → ℝ) (X : Finset (Fin 5)) :
    (cycleGraph 5).sym2CutWeight w X Xᶜ =
      (if (0 ∈ X) ≠ (1 ∈ X) then w s(0, 1) else 0) +
      (if (1 ∈ X) ≠ (2 ∈ X) then w s(1, 2) else 0) +
      (if (2 ∈ X) ≠ (3 ∈ X) then w s(2, 3) else 0) +
      (if (3 ∈ X) ≠ (4 ∈ X) then w s(3, 4) else 0) +
      (if (4 ∈ X) ≠ (0 ∈ X) then w s(4, 0) else 0) := by
  rw [sym2CutWeight_def, cycleGraph_five_edgeFinset]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hterm : ∀ u v : Fin 5,
      Sym2.lift
        ⟨fun a b ↦ if (a ∈ X ∧ b ∈ Xᶜ) ∨ (a ∈ Xᶜ ∧ b ∈ X) then w s(a, b) else 0,
         fun a b ↦ by simp only [Sym2.eq_swap, or_comm, and_comm]⟩ s(u, v) =
        if (u ∈ X) ≠ (v ∈ X) then w s(u, v) else 0 := fun u v ↦ by
    simp only [Sym2.lift_mk, Finset.mem_compl]
    by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [hu, hv]
  simp only [hterm]
  ring

private lemma sym2CutWeight_cycleGraph_five_nonCrossing_le {w : Sym2 (Fin 5) → ℝ}
    (hw : (cycleGraph 5).IsNonnegEdgeWeight w) (X : Finset (Fin 5)) :
    (cycleGraph 5).sym2CutWeight w X Xᶜ ≤
      (cycleGraph 5).sym2WeightSum w - (cycleGraph 5).edgeFinset.inf' (by decide) w := by
  have h01 : 0 ≤ w s(0, 1) := hw.adj (by decide)
  have h12 : 0 ≤ w s(1, 2) := hw.adj (by decide)
  have h23 : 0 ≤ w s(2, 3) := hw.adj (by decide)
  have h34 : 0 ≤ w s(3, 4) := hw.adj (by decide)
  have h40 : 0 ≤ w s(4, 0) := hw.adj (by decide)
  have hm01 := Finset.inf'_le w (by decide : s(0, 1) ∈ (cycleGraph 5).edgeFinset)
  have hm12 := Finset.inf'_le w (by decide : s(1, 2) ∈ (cycleGraph 5).edgeFinset)
  have hm23 := Finset.inf'_le w (by decide : s(2, 3) ∈ (cycleGraph 5).edgeFinset)
  have hm34 := Finset.inf'_le w (by decide : s(3, 4) ∈ (cycleGraph 5).edgeFinset)
  have hm40 := Finset.inf'_le w (by decide : s(4, 0) ∈ (cycleGraph 5).edgeFinset)
  rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
  by_cases h01_eq : (0 : Fin 5) ∈ X ↔ (1 : Fin 5) ∈ X
  · have hfalse : ¬ ((0 ∈ X) ≠ (1 ∈ X)) := by simp [h01_eq]
    simp only [hfalse, ↓reduceIte]
    split_ifs <;> linarith
  · by_cases h12_eq : (1 : Fin 5) ∈ X ↔ (2 : Fin 5) ∈ X
    · have hfalse : ¬ ((1 ∈ X) ≠ (2 ∈ X)) := by simp [h12_eq]
      simp only [hfalse, ↓reduceIte]
      split_ifs <;> linarith
    · by_cases h23_eq : (2 : Fin 5) ∈ X ↔ (3 : Fin 5) ∈ X
      · have hfalse : ¬ ((2 ∈ X) ≠ (3 ∈ X)) := by simp [h23_eq]
        simp only [hfalse, ↓reduceIte]
        split_ifs <;> linarith
      · by_cases h34_eq : (3 : Fin 5) ∈ X ↔ (4 : Fin 5) ∈ X
        · have hfalse : ¬ ((3 ∈ X) ≠ (4 ∈ X)) := by simp [h34_eq]
          simp only [hfalse, ↓reduceIte]
          split_ifs <;> linarith
        · have h40_eq : (4 : Fin 5) ∈ X ↔ (0 : Fin 5) ∈ X := by tauto
          have hfalse : ¬ ((4 ∈ X) ≠ (0 ∈ X)) := by simp [h40_eq]
          simp only [hfalse, ↓reduceIte]
          split_ifs <;> linarith

/-- Exact maximum weighted cut formula on `cycleGraph 5`: for every non-negative weight function
`w`, `(cycleGraph 5).maxCutWeight w = (cycleGraph 5).sym2WeightSum w - min_{e ∈ E(C₅)} w(e)`. -/
theorem maxCutWeight_cycleGraph_five {w : Sym2 (Fin 5) → ℝ}
    (hw : (cycleGraph 5).IsNonnegEdgeWeight w) :
    (cycleGraph 5).maxCutWeight w =
      (cycleGraph 5).sym2WeightSum w - (cycleGraph 5).edgeFinset.inf' (by decide) w := by
  have hne : (cycleGraph 5).edgeFinset.Nonempty := by decide
  refine le_antisymm ?_ ?_
  · rw [maxCutWeight_le_iff]
    intro X Y hXY
    rw [← hXY.compl_eq]
    exact sym2CutWeight_cycleGraph_five_nonCrossing_le hw X
  · obtain ⟨e, he, hmin⟩ := Finset.exists_mem_eq_inf' hne w
    rw [hmin]
    have he_mem : e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 4) ∨ e = s(4, 0) := by
      rw [cycleGraph_five_edgeFinset] at he
      simpa using he
    rcases he_mem with rfl | rfl | rfl | rfl | rfl
    · refine le_trans (le_of_eq ?_) ((cycleGraph 5).sym2CutWeight_compl_le_maxCutWeight w {0, 1, 3})
      rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
      simp [Fin.ext_iff]; ring
    · refine le_trans (le_of_eq ?_) ((cycleGraph 5).sym2CutWeight_compl_le_maxCutWeight w {1, 2, 4})
      rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
      simp [Fin.ext_iff]; ring
    · refine le_trans (le_of_eq ?_) ((cycleGraph 5).sym2CutWeight_compl_le_maxCutWeight w {2, 3, 0})
      rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
      simp [Fin.ext_iff]; ring
    · refine le_trans (le_of_eq ?_) ((cycleGraph 5).sym2CutWeight_compl_le_maxCutWeight w {3, 4, 1})
      rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
      simp [Fin.ext_iff]; ring
    · refine le_trans (le_of_eq ?_) ((cycleGraph 5).sym2CutWeight_compl_le_maxCutWeight w {4, 0, 2})
      rw [sym2CutWeight_cycleGraph_five_eq, cycleGraph_five_sym2WeightSum_eq]
      simp [Fin.ext_iff]

/-- Base case for `SubcubicWeightedCutConjecture`: `cycleGraph 5` satisfies
`(4 / 5) * sym2WeightSum w ≤ maxCutWeight w` for every non-negative weight function `w`. -/
theorem four_fifths_sym2WeightSum_le_maxCutWeight_cycleGraph_five {w : Sym2 (Fin 5) → ℝ}
    (hw : (cycleGraph 5).IsNonnegEdgeWeight w) :
    (4 / 5 : ℝ) * (cycleGraph 5).sym2WeightSum w ≤ (cycleGraph 5).maxCutWeight w := by
  rw [maxCutWeight_cycleGraph_five hw]
  have hinf : 5 * (cycleGraph 5).edgeFinset.inf' (by decide) w ≤
      (cycleGraph 5).sym2WeightSum w := by
    rw [cycleGraph_five_sym2WeightSum_eq]
    have h01 := Finset.inf'_le w (by decide : s(0, 1) ∈ (cycleGraph 5).edgeFinset)
    have h12 := Finset.inf'_le w (by decide : s(1, 2) ∈ (cycleGraph 5).edgeFinset)
    have h23 := Finset.inf'_le w (by decide : s(2, 3) ∈ (cycleGraph 5).edgeFinset)
    have h34 := Finset.inf'_le w (by decide : s(3, 4) ∈ (cycleGraph 5).edgeFinset)
    have h40 := Finset.inf'_le w (by decide : s(4, 0) ∈ (cycleGraph 5).edgeFinset)
    linarith
  linarith

/-- Base case for `TriangleFreeTreeCutConjecture`: for every spanning tree `T ≤ cycleGraph 5`
and every non-negative weight `w`, the `3 / 8` tree-cut inequality holds on `cycleGraph 5`. -/
theorem treeCut_le_maxCutWeight_cycleGraph_five {T : SimpleGraph (Fin 5)} [Fintype T.edgeSet]
    (hle : T ≤ cycleGraph 5) (hT : T.IsTree) {w : Sym2 (Fin 5) → ℝ}
    (hw : (cycleGraph 5).IsNonnegEdgeWeight w) :
    (cycleGraph 5).sym2WeightSum w / 2 + (3 / 8 : ℝ) * T.sym2WeightSum w ≤
      (cycleGraph 5).maxCutWeight w := by
  have h45 := four_fifths_sym2WeightSum_le_maxCutWeight_cycleGraph_five hw
  have htree : T.sym2WeightSum w ≤ (cycleGraph 5).maxCutWeight w := by
    classical
    exact (hT.isBipartite.sym2WeightSum_le_maxCutWeight w).trans (maxCutWeight_mono hw hle)
  linarith

private lemma cycleGraph_five_sym2WeightSum_const_one :
    (cycleGraph 5).sym2WeightSum (fun _ ↦ 1) = 5 := by
  rw [sym2WeightSum_const_one, cycleGraph_five_edgeFinset]
  norm_num

private lemma cycleGraph_five_maxCutWeight_const_one :
    (cycleGraph 5).maxCutWeight (fun _ ↦ 1) = 4 := by
  rw [maxCutWeight_cycleGraph_five (isNonnegEdgeWeight_const _ zero_le_one),
    cycleGraph_five_sym2WeightSum_const_one]
  obtain ⟨_, _, he⟩ := Finset.exists_mem_eq_inf'
    (by decide : (cycleGraph 5).edgeFinset.Nonempty) (fun _ ↦ (1 : ℝ))
  rw [he]
  norm_num

/-- Exact equality in the `3 / 8` tree-cut inequality on `cycleGraph 5` for any tree `T` on
`Fin 5` under unit weights. -/
theorem treeCut_eq_maxCutWeight_cycleGraph_five_const_one {T : SimpleGraph (Fin 5)}
    [Fintype T.edgeSet] (hT : T.IsTree) :
    (cycleGraph 5).sym2WeightSum (fun _ ↦ 1) / 2 +
        (3 / 8 : ℝ) * T.sym2WeightSum (fun _ ↦ 1) =
      (cycleGraph 5).maxCutWeight (fun _ ↦ 1) := by
  have hT_card : T.edgeFinset.card = 4 := by
    have h := @IsTree.card_edgeFinset _ T _ _ hT
    rw [Fintype.card_fin] at h
    omega
  have hT_sum : T.sym2WeightSum (fun _ ↦ 1) = 4 := by
    rw [sym2WeightSum_const_one, hT_card]
    norm_num
  rw [cycleGraph_five_sym2WeightSum_const_one, hT_sum, cycleGraph_five_maxCutWeight_const_one]
  norm_num

/-- Concrete spanning tree of `cycleGraph 5`: `pathGraph 5 ≤ cycleGraph 5` and
`(pathGraph 5).IsTree`. -/
theorem pathGraph_five_isSpanningTree_cycleGraph_five :
    pathGraph 5 ≤ cycleGraph 5 ∧ (pathGraph 5).IsTree :=
  ⟨pathGraph_le_cycleGraph, isTree_pathGraph_add_one 4⟩

/-- Exact equality in the `3 / 8` tree-cut inequality on `cycleGraph 5` with spanning tree
`pathGraph 5` and unit weights. -/
theorem treeCut_eq_maxCutWeight_cycleGraph_five_pathGraph :
    (cycleGraph 5).sym2WeightSum (fun _ ↦ 1) / 2 +
        (3 / 8 : ℝ) * (pathGraph 5).sym2WeightSum (fun _ ↦ 1) =
      (cycleGraph 5).maxCutWeight (fun _ ↦ 1) :=
  treeCut_eq_maxCutWeight_cycleGraph_five_const_one
    pathGraph_five_isSpanningTree_cycleGraph_five.2

/-- `cycleGraph 5` contains a `5`-cycle, so the `5`-cycle transversal assertion on `cycleGraph 5`
is non-vacuous. -/
theorem cycleGraph_five_exists_simpleCycle :
    ∃ γ : (cycleGraph 5).SimpleCycle, γ.length = 5 :=
  ⟨SimpleCycle.ofWalk (cycleGraph.cycle 2) cycleGraph.isCycle_cycle, by simp⟩

/-- Base case for `SubcubicFiveCycleTransversalConjecture`: `cycleGraph 5` admits a 1-edge
`5`-cycle transversal `E' = {s(0, 4)}`. -/
theorem cycleGraph_five_fiveCycleTransversal :
    ∃ E' ⊆ (cycleGraph 5).edgeFinset,
      ∀ γ : (cycleGraph 5).SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1 := by
  refine ⟨{s(0, 4)}, by decide, fun γ hlen ↦ ?_⟩
  have hsub : γ.edges ⊆ (cycleGraph 5).edgeFinset := fun e he ↦
    mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
  have hcard : (cycleGraph 5).edgeFinset.card ≤ γ.edges.card := by
    rw [cycleGraph_five_edgeFinset, ← SimpleCycle.length_def, hlen]
    decide
  rw [Finset.eq_of_subset_of_card_le hsub hcard,
    Finset.inter_eq_right.mpr (by decide : ({s(0, 4)} : Finset (Sym2 (Fin 5))) ⊆
      (cycleGraph 5).edgeFinset),
    Finset.card_singleton]

/-- Sharpness of the constant `4 / 5` in `SubcubicWeightedCutConjecture` via `cycleGraph 5`. -/
theorem subcubicWeightedCut_constant_sharp {α : ℝ}
    (hα : α * (cycleGraph 5).sym2WeightSum (fun _ ↦ 1) ≤
      (cycleGraph 5).maxCutWeight (fun _ ↦ 1)) :
    α ≤ 4 / 5 := by
  rw [cycleGraph_five_sym2WeightSum_const_one, cycleGraph_five_maxCutWeight_const_one] at hα
  linarith

/-- Sharpness of the constant `3 / 8` in `TriangleFreeTreeCutConjecture` via `cycleGraph 5` and
`pathGraph 5`. -/
theorem triangleFreeTreeCut_constant_sharp {θ : ℝ}
    (hθ : (cycleGraph 5).sym2WeightSum (fun _ ↦ 1) / 2 +
        θ * (pathGraph 5).sym2WeightSum (fun _ ↦ 1) ≤
      (cycleGraph 5).maxCutWeight (fun _ ↦ 1)) :
    θ ≤ 3 / 8 := by
  have hP5 : (pathGraph 5).sym2WeightSum (fun _ ↦ 1) = 4 := by
    rw [sym2WeightSum_const_one, show (pathGraph 5).edgeFinset.card = 4 by decide]
    norm_num
  rw [cycleGraph_five_sym2WeightSum_const_one, cycleGraph_five_maxCutWeight_const_one, hP5] at hθ
  linarith

private lemma completeGraph_fin_three_maxCutWeight_const_one :
    (completeGraph (Fin 3)).maxCutWeight (fun _ ↦ 1) = 2 := by
  refine le_antisymm ?_ ?_
  · rw [maxCutWeight_le_iff]
    intro X Y hXY
    rw [sym2CutWeight_const_one hXY.1]
    have hmul : (completeGraph (Fin 3)).cutEdgeCount X Y ≤ X.card * Y.card :=
      (completeGraph (Fin 3)).card_interedges_le_mul X Y
    have hcard : X.card + Y.card = 3 := by simpa using hXY.card_add_card
    have hprod : X.card * Y.card ≤ 2 := by
      by_cases h1 : X.card ≤ 1 <;> nlinarith
    exact_mod_cast hmul.trans hprod
  · have hcnt : (completeGraph (Fin 3)).cutEdgeCount {0} {0}ᶜ = 2 := by decide
    have hcut0 : (completeGraph (Fin 3)).sym2CutWeight (fun _ ↦ 1) {0} {0}ᶜ = 2 := by
      rw [sym2CutWeight_const_one disjoint_compl_right, hcnt]
      norm_num
    exact hcut0 ▸ (completeGraph (Fin 3)).sym2CutWeight_compl_le_maxCutWeight _ {0}

/-- Negative witness showing triangle-freeness cannot be dropped from
`SubcubicWeightedCutConjecture`: `completeGraph (Fin 3)` has `degree ≤ 3` at every vertex, yet
violates `(4 / 5) * sym2WeightSum w ≤ maxCutWeight w` under unit weights. -/
theorem completeGraph_fin_three_violates_subcubicWeightedCut :
    Nontrivial (Fin 3) ∧
      (∀ v : Fin 3, (completeGraph (Fin 3)).degree v ≤ 3) ∧
      ¬ (completeGraph (Fin 3)).CliqueFree 3 ∧
      (completeGraph (Fin 3)).maxCutWeight (fun _ ↦ 1) <
        (4 / 5 : ℝ) * (completeGraph (Fin 3)).sym2WeightSum (fun _ ↦ 1) := by
  have hsum : (completeGraph (Fin 3)).sym2WeightSum (fun _ ↦ 1) = 3 := by
    rw [sym2WeightSum_const_one, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  refine ⟨inferInstance, fun v ↦ by simp, fun hcf ↦ ?_, ?_⟩
  · exact hcf Finset.univ ⟨fun _ _ _ _ h ↦ h, by simp⟩
  · rw [hsum, completeGraph_fin_three_maxCutWeight_const_one]
    norm_num

/-- Negative witness showing triangle-freeness cannot be dropped from
`TriangleFreeTreeCutConjecture`: `completeGraph (Fin 3)` with spanning tree `pathGraph 3`
violates `sym2WeightSum 1 / 2 + (3 / 8) * T.sym2WeightSum 1 ≤ maxCutWeight 1`. -/
theorem completeGraph_fin_three_violates_treeCut :
    pathGraph 3 ≤ completeGraph (Fin 3) ∧ (pathGraph 3).IsTree ∧
      (completeGraph (Fin 3)).maxCutWeight (fun _ ↦ 1) <
        (completeGraph (Fin 3)).sym2WeightSum (fun _ ↦ 1) / 2 +
          (3 / 8 : ℝ) * (pathGraph 3).sym2WeightSum (fun _ ↦ 1) := by
  have hsum : (completeGraph (Fin 3)).sym2WeightSum (fun _ ↦ 1) = 3 := by
    rw [sym2WeightSum_const_one, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    norm_num
  have hTsum : (pathGraph 3).sym2WeightSum (fun _ ↦ 1) = 2 := by
    rw [sym2WeightSum_const_one, show (pathGraph 3).edgeFinset.card = 2 by decide]
    norm_num
  refine ⟨le_top, isTree_pathGraph_add_one 2, ?_⟩
  rw [hsum, hTsum, completeGraph_fin_three_maxCutWeight_const_one]
  norm_num

/-- Negative witness showing the subcubic degree condition `∀ v, G.degree v ≤ 3` cannot be dropped
from `SubcubicWeightedCutConjecture`: there exist finite triangle-free graphs violating
`(4 / 5) * sym2WeightSum (fun _ ↦ 1) ≤ maxCutWeight (fun _ ↦ 1)`. -/
theorem exists_triangleFree_violates_four_fifths_weightedCut :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.CliqueFree 3 ∧ 0 < G.edgeFinset.card ∧
        G.maxCutWeight (fun _ ↦ 1) < (4 / 5 : ℝ) * G.sym2WeightSum (fun _ ↦ 1) := by
  obtain ⟨n, G, hdec, hcf, hpos, hlt⟩ :=
    exists_triangleFree_maxCutSize_lt (by norm_num : (0 : ℝ) < 1 / 5)
  refine ⟨n, G, hdec, hcf, hpos, ?_⟩
  rw [maxCutWeight_const_one, sym2WeightSum_const_one]
  have hnonneg : (0 : ℝ) ≤ (G.edgeFinset.card : ℝ) := Nat.cast_nonneg _
  linarith

private lemma isCycle_five_completeGraph {v₀ v₁ v₂ v₃ v₄ : Fin 5}
    (hnodup : ([v₀, v₁, v₂, v₃, v₄] : List (Fin 5)).Nodup) :
    ∃ c : (completeGraph (Fin 5)).Walk v₀ v₀,
      c.IsCycle ∧ c.length = 5 ∧
        c.edges.toFinset = {s(v₀, v₁), s(v₁, v₂), s(v₂, v₃), s(v₃, v₄), s(v₄, v₀)} := by
  have hne : ∀ {x y : Fin 5}, x ≠ y → (completeGraph (Fin 5)).Adj x y := fun h ↦
    (top_adj _ _).mpr h
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  let c₀ : (completeGraph (Fin 5)).Walk v₁ v₀ :=
    Walk.cons (hne hnd.2.1.1)
      (Walk.cons (hne hnd.2.2.1.1)
        (Walk.cons (hne hnd.2.2.2.1)
          (Walk.cons (hne (Ne.symm hnd.1.2.2.2)) Walk.nil)))
  let c : (completeGraph (Fin 5)).Walk v₀ v₀ := Walk.cons (hne hnd.1.1) c₀
  have hpath : c₀.IsPath := Walk.IsPath.mk' (by
    change ([v₁, v₂, v₃, v₄, v₀] : List (Fin 5)).Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    grind)
  have hnot : s(v₀, v₁) ∉ c₀.edges := by
    simp only [c₀, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    grind
  have hcyc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨hpath, hnot⟩
  refine ⟨c, hcyc, by simp [c, c₀], ?_⟩
  ext e
  simp [c, c₀, Finset.mem_insert, Finset.mem_singleton]

private lemma exists_cycle_five_of_shared_vertex {a b c : Fin 5}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ d : (completeGraph (Fin 5)).Walk a a,
      d.IsCycle ∧ d.length = 5 ∧ s(a, b) ∈ d.edges.toFinset ∧ s(b, c) ∈ d.edges.toFinset := by
  have hrem : (Finset.univ \ ({a, b, c} : Finset (Fin 5))).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hrem
  have hx : x ∉ ({a, b, c} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (hset ▸ (by simp : x ∈ ({x, y} : Finset (Fin 5))))).2
  have hy : y ∉ ({a, b, c} : Finset (Fin 5)) :=
    (Finset.mem_sdiff.mp (hset ▸ (by simp : y ∈ ({x, y} : Finset (Fin 5))))).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  have hnodup : ([a, b, c, x, y] : List (Fin 5)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
    grind
  obtain ⟨w, hw, hlen, hedges⟩ := isCycle_five_completeGraph hnodup
  exact ⟨w, hw, hlen, hedges ▸ by simp, hedges ▸ by simp⟩

/-- Negative witness showing the triangle-free and subcubic hypotheses cannot be dropped from
`SubcubicFiveCycleTransversalConjecture`: `completeGraph (Fin 5)` admits no 1-edge `5`-cycle
transversal. -/
theorem completeGraph_fin_five_no_fiveCycleTransversal :
    ¬ ∃ E' ⊆ (completeGraph (Fin 5)).edgeFinset,
      ∀ γ : (completeGraph (Fin 5)).SimpleCycle, γ.length = 5 → (γ.edges ∩ E').card = 1 := by
  rintro ⟨E', hsub, htrans⟩
  have hwalk := (forall_simpleCycle_card_inter_eq_one_iff_walk (completeGraph (Fin 5)) 5 E').mp
    htrans
  rcases Nat.lt_trichotomy E'.card 1 with h0 | h1 | hge2
  · have hE0 : E' = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨c, hc, hlen, -⟩ := isCycle_five_completeGraph
      (by decide : ([0, 1, 2, 3, 4] : List (Fin 5)).Nodup)
    have heq := hwalk 0 c hc hlen
    rw [hE0, Finset.inter_empty, Finset.card_empty] at heq
    omega
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have heG : e ∈ (completeGraph (Fin 5)).edgeSet :=
      mem_edgeFinset.mp (hsub (Finset.mem_singleton_self e))
    induction e using Sym2.ind with | _ u v =>
    have huv : u ≠ v := (top_adj u v).mp heG
    have hrem : (Finset.univ \ ({u, v} : Finset (Fin 5))).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair huv]
    obtain ⟨a, b, d, hab, had, hbd, hset⟩ := Finset.card_eq_three.mp hrem
    have ha : a ∉ ({u, v} : Finset (Fin 5)) :=
      (Finset.mem_sdiff.mp (hset ▸ (by simp : a ∈ ({a, b, d} : Finset (Fin 5))))).2
    have hb : b ∉ ({u, v} : Finset (Fin 5)) :=
      (Finset.mem_sdiff.mp (hset ▸ (by simp : b ∈ ({a, b, d} : Finset (Fin 5))))).2
    have hd : d ∉ ({u, v} : Finset (Fin 5)) :=
      (Finset.mem_sdiff.mp (hset ▸ (by simp : d ∈ ({a, b, d} : Finset (Fin 5))))).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hd
    have hnodup : ([u, a, v, b, d] : List (Fin 5)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      grind
    obtain ⟨c, hc, hlen, hedges⟩ := isCycle_five_completeGraph hnodup
    have hnot : s(u, v) ∉ c.edges.toFinset := by
      rw [hedges]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
      grind
    have hinter : c.edges.toFinset ∩ {s(u, v)} = ∅ :=
      Finset.eq_empty_of_forall_notMem fun z hz ↦
        hnot ((Finset.mem_singleton.mp (Finset.mem_inter.mp hz).2) ▸ (Finset.mem_inter.mp hz).1)
    have heq := hwalk u c hc hlen
    rw [hinter, Finset.card_empty] at heq
    omega
  · obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hge2
    have he₁G : e₁ ∈ (completeGraph (Fin 5)).edgeSet := mem_edgeFinset.mp (hsub he₁)
    have he₂G : e₂ ∈ (completeGraph (Fin 5)).edgeSet := mem_edgeFinset.mp (hsub he₂)
    induction e₁ using Sym2.ind with | _ u v =>
    induction e₂ using Sym2.ind with | _ x y =>
    have huv : u ≠ v := (top_adj u v).mp he₁G
    have hxy : x ≠ y := (top_adj x y).mp he₂G
    have hex_cycle : ∃ (v₀ : Fin 5) (c : (completeGraph (Fin 5)).Walk v₀ v₀),
        c.IsCycle ∧ c.length = 5 ∧ s(u, v) ∈ c.edges.toFinset ∧ s(x, y) ∈ c.edges.toFinset := by
      by_cases hux : u = x
      · subst hux
        obtain ⟨c, hc, hlen, hm1, hm2⟩ := exists_cycle_five_of_shared_vertex huv.symm hxy
          (fun h ↦ hne (congrArg (s(u, ·)) h))
        exact ⟨v, c, hc, hlen, by simpa [Sym2.eq_swap] using hm1, hm2⟩
      · by_cases huy : u = y
        · subst huy
          obtain ⟨c, hc, hlen, hm1, hm2⟩ := exists_cycle_five_of_shared_vertex huv.symm hxy.symm
            (fun h ↦ hne (by rw [h, Sym2.eq_swap]))
          exact ⟨v, c, hc, hlen, by simpa [Sym2.eq_swap] using hm1,
            by simpa [Sym2.eq_swap] using hm2⟩
        · by_cases hvx : v = x
          · subst hvx
            exact ⟨u, exists_cycle_five_of_shared_vertex huv hxy huy⟩
          · by_cases hvy : v = y
            · subst hvy
              obtain ⟨c, hc, hlen, hm1, hm2⟩ := exists_cycle_five_of_shared_vertex huv hxy.symm hux
              exact ⟨u, c, hc, hlen, hm1, by simpa [Sym2.eq_swap] using hm2⟩
            · have hrem : (Finset.univ \ ({u, v, x, y} : Finset (Fin 5))).card = 1 := by
                rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                  Fintype.card_fin, Finset.card_insert_of_notMem (by simp [huv, hux, huy]),
                  Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hxy]
              obtain ⟨a, hset⟩ := Finset.card_eq_one.mp hrem
              have ha : a ∉ ({u, v, x, y} : Finset (Fin 5)) :=
                (Finset.mem_sdiff.mp (hset ▸ (by simp : a ∈ ({a} : Finset (Fin 5))))).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
              have hnodup : ([u, v, a, x, y] : List (Fin 5)).Nodup := by
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil]
                grind
              obtain ⟨c, hc, hlen, hedges⟩ := isCycle_five_completeGraph hnodup
              exact ⟨u, c, hc, hlen, hedges ▸ by simp, hedges ▸ by simp⟩
    obtain ⟨v₀, c, hc, hlen, hmem₁, hmem₂⟩ := hex_cycle
    have hsub2 : {s(u, v), s(x, y)} ⊆ c.edges.toFinset ∩ E' := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact Finset.mem_inter.mpr ⟨hmem₁, he₁⟩
      · rw [Finset.mem_singleton.mp hz2]
        exact Finset.mem_inter.mpr ⟨hmem₂, he₂⟩
    have hcard2 : 2 ≤ (c.edges.toFinset ∩ E').card := by
      rw [← Finset.card_pair hne]
      exact Finset.card_le_card hsub2
    have heq := hwalk v₀ c hc hlen
    omega

end BaseCasesAndWitnesses

end SimpleGraph

module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SimpleGraph.GlobalImproperColoring
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Pseudoforest

import PaperLib.Combinatorics.BooleanFunction.FriedgutJunta
import PaperLib.Combinatorics.BooleanFunction.HypercontractiveBasis
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Neighborhood Exposure and List-to-Sprinkling Reduction for `k`-Colorability

Establishes the graph-to-hypercube bridge, independent neighborhood exposure with subset-to-tuple
coupling (`PaperLib.SimpleGraph.neighborhood_exposure_bound`), and the backward
list-coloring-to-sprinkling induction (`PaperLib.SimpleGraph.iter_spoils_sprinkle`) from Section 3
of Achlioptas–Friedgut (1999).

## References
- D. Achlioptas and E. Friedgut, Random Structures Algorithms **14**(1) (1999), 63–70.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology unitInterval

namespace PaperLib.SimpleGraph

section ListSprinkling

/-! ### 1. Pseudoforest 3-Colorability and `GraphEdge` Measure Bridge -/

/-- Every finite graph with pseudoforest density (`|E(G[S])| ≤ |S|` for all `S`) is `2`-degenerate
and hence `3`-colorable. -/
lemma HasPseudoforestDensity.colorable_three {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : G.HasPseudoforestDensity) : G.Colorable 3 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg2 : G.IsSubgraphDegenerate 2 := by
    rw [_root_.SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
    intro S hSne
    by_contra! hall
    have hsum : 3 * #S ≤ ∑ v : (S : Set V), (G.induce (S : Set V)).degree v :=
      (by simp [mul_comm] : 3 * #S = ∑ _v : (S : Set V), 3).trans_le
        (Finset.sum_le_sum fun v _ ↦ hall v)
    have hhand := (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges
    have hedge_le : #(G.induce (S : Set V)).edgeFinset ≤ #S := by
      rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset]; exact hG S
    have := hSne.card_pos; omega
  exact hdeg2.colorable_of_finite

/-- Simple graph on `V` spanned by a finite set of non-diagonal `Sym2 V` edges. -/
def graphOfEdges {V : Type*} (A : Finset (BooleanFunction.GraphEdge V)) :
    _root_.SimpleGraph V :=
  _root_.SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set (BooleanFunction.GraphEdge V)))

/-- Finite set of `GraphEdge V` elements belonging to a finite simple graph `G`. -/
noncomputable def edgesOfGraph {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    Finset (BooleanFunction.GraphEdge V) :=
  by classical exact Finset.univ.filter fun e ↦ e.1 ∈ G.edgeSet

/-- The edge set of `graphOfEdges A` is the image of `A` under `Subtype.val`. -/
lemma edgeSet_graphOfEdges {V : Type*} (A : Finset (BooleanFunction.GraphEdge V)) :
    (graphOfEdges A).edgeSet = Subtype.val '' (A : Set (BooleanFunction.GraphEdge V)) := by
  rw [graphOfEdges, _root_.SimpleGraph.edgeSet_fromEdgeSet]
  exact Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun _ ⟨e, _, heq⟩ hd ↦ e.2 (heq ▸ hd))

private lemma graphOfEdges_edgesOfGraph {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) :
    graphOfEdges (edgesOfGraph G) = G := by
  classical
  rw [← _root_.SimpleGraph.edgeSet_inj, edgeSet_graphOfEdges]
  ext z
  simp only [edgesOfGraph, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_ofPred_eq, Subtype.exists]
  exact ⟨fun ⟨w, _, hw, heq⟩ ↦ heq ▸ hw, fun hz ↦ ⟨z, G.not_isDiag_of_mem_edgeSet hz, hz, rfl⟩⟩

private lemma edgesOfGraph_graphOfEdges {V : Type*} [Fintype V]
    (A : Finset (BooleanFunction.GraphEdge V)) :
    edgesOfGraph (graphOfEdges A) = A := by
  classical
  ext e
  simp only [edgesOfGraph, Finset.mem_filter, Finset.mem_univ, true_and, edgeSet_graphOfEdges,
    Set.mem_image, Finset.mem_coe, Subtype.coe_inj, exists_eq_right]

/-- Monotonicity of `graphOfEdges` with respect to subset inclusion. -/
lemma graphOfEdges_mono {V : Type*} {A₁ A₂ : Finset (BooleanFunction.GraphEdge V)}
    (h : A₁ ⊆ A₂) : graphOfEdges A₁ ≤ graphOfEdges A₂ := by
  rw [← _root_.SimpleGraph.edgeSet_subset_edgeSet, edgeSet_graphOfEdges, edgeSet_graphOfEdges]
  exact Set.image_mono (Finset.coe_subset.mpr h)

private lemma ncard_edgeSet_graphOfEdges {V : Type*} (A : Finset (BooleanFunction.GraphEdge V)) :
    (graphOfEdges A).edgeSet.ncard = #A := by
  rw [edgeSet_graphOfEdges, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_coe_finset]

/-- Equivalence between `G(Fin n, p)`-probabilities and `pBiasedMeasure` on `GraphEdge (Fin n)`. -/
lemma binomialRandom_real_eq_pBiasedMeasure {n : ℕ} (p : unitInterval)
    (S : Set (_root_.SimpleGraph (Fin n))) :
    (G(Fin n, p)).real S =
      BooleanFunction.pBiasedMeasure (p : ℝ)
        {A : Finset (BooleanFunction.GraphEdge (Fin n)) | graphOfEdges A ∈ S} := by
  classical
  have hfS : S.Finite := Set.toFinite S
  have hsumL : (G(Fin n, p)).real S =
      ∑ G : _root_.SimpleGraph (Fin n), if G ∈ S then (G(Fin n, p)).real {G} else 0 := by
    conv_lhs => rw [← hfS.coe_toFinset]
    rw [measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    simp_rw [← measureReal_def]
    have hcongr : ∑ G ∈ hfS.toFinset, (G(Fin n, p)).real {G} =
        ∑ G ∈ hfS.toFinset, if G ∈ S then (G(Fin n, p)).real {G} else 0 :=
      Finset.sum_congr rfl fun G hG ↦ by simp [hfS.mem_toFinset.mp hG]
    rw [hcongr]
    exact Finset.sum_subset (Finset.subset_univ hfS.toFinset) fun G _ hnot ↦ by
      simp [hfS.mem_toFinset.not.mp hnot]
  let eqvG : Finset (BooleanFunction.GraphEdge (Fin n)) ≃ _root_.SimpleGraph (Fin n) :=
    { toFun := graphOfEdges
      invFun := edgesOfGraph
      left_inv := edgesOfGraph_graphOfEdges
      right_inv := graphOfEdges_edgesOfGraph }
  have hcard_E : Fintype.card (BooleanFunction.GraphEdge (Fin n)) = n.choose 2 := by
    simpa using (Sym2.card_subtype_not_diag (α := Fin n))
  rw [hsumL, ← eqvG.sum_comp, BooleanFunction.pBiasedMeasure_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  dsimp only [eqvG, Equiv.coe_fn_mk]
  by_cases hA : graphOfEdges A ∈ S
  · simp only [hA, Set.mem_ofPred_eq, ↓reduceIte,
      _root_.SimpleGraph.binomialRandom_real_singleton, Fintype.card_fin,
      ncard_edgeSet_graphOfEdges, BooleanFunction.pBiasedWeight_def, hcard_E]
  · simp [hA]

/-- Monotone hypercube family of edge subsets of `Fin n` whose graph is not `k`-colorable. -/
def rawNotCol (n k : ℕ) : Set (Finset (BooleanFunction.GraphEdge (Fin n))) :=
  {A | ¬ (graphOfEdges A).Colorable k}

/-- Membership characterization of `rawNotCol`. -/
lemma mem_rawNotCol_iff {n k : ℕ} {A : Finset (BooleanFunction.GraphEdge (Fin n))} :
    A ∈ rawNotCol n k ↔ ¬ (graphOfEdges A).Colorable k := by
  unfold rawNotCol; rfl

/-- `rawNotCol n k` is an upper set. -/
lemma isUpperSet_rawNotCol (n k : ℕ) : IsUpperSet (rawNotCol n k) :=
  fun _ _ hsub hnot ⟨C₂⟩ ↦
    hnot ⟨_root_.SimpleGraph.Coloring.mk C₂ fun hadj ↦ C₂.valid (graphOfEdges_mono hsub hadj)⟩

/-- For `1 ≤ k` and `k + 1 ≤ n`, `rawNotCol n k` is a nontrivial upper set. -/
lemma isNontrivialUpperSet_rawNotCol {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n) :
    BooleanFunction.IsNontrivialUpperSet (rawNotCol n k) := by
  refine ⟨isUpperSet_rawNotCol n k, ?_, ?_⟩
  · simp only [rawNotCol, Set.mem_ofPred_eq, not_not]
    have hbot : graphOfEdges (∅ : Finset (BooleanFunction.GraphEdge (Fin n))) = ⊥ := by
      rw [← _root_.SimpleGraph.edgeSet_inj, edgeSet_graphOfEdges]; simp
    rw [hbot]
    exact ⟨_root_.SimpleGraph.Coloring.mk (fun _ ↦ ⟨0, hk⟩) fun h ↦ False.elim h⟩
  · rintro ⟨C⟩
    have htop : graphOfEdges (Finset.univ : Finset (BooleanFunction.GraphEdge (Fin n))) = ⊤ := by
      ext u v
      constructor
      · intro hadj; exact (graphOfEdges Finset.univ).ne_of_adj hadj
      · intro hne
        change s(u, v) ∈ (graphOfEdges Finset.univ).edgeSet
        rw [edgeSet_graphOfEdges]
        exact ⟨⟨s(u, v), by rwa [Sym2.mk_isDiag_iff]⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    rw [htop] at C
    have hinj : Function.Injective C := fun u v heq ↦ by
      by_contra hne; exact C.valid hne heq
    have hle := Fintype.card_le_of_injective C hinj
    simp only [Fintype.card_fin] at hle; omega

/-! ### 2. Independent Sprinkling Identity, Incident Vertices, and Edge Pseudoforests -/

private lemma pBiasedMeasure_union_indep {X : Type*} [Fintype X] [DecidableEq X]
    (p₁ p₂ : ℝ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    (∑ A₁ : Finset X, BooleanFunction.pBiasedWeight p₁ A₁ *
      ∑ A₂ : Finset X, BooleanFunction.pBiasedWeight p₂ A₂ *
        if A₁ ∪ A₂ ∈ ℱ then (1 : ℝ) else 0) =
      BooleanFunction.pBiasedMeasure (1 - (1 - p₁) * (1 - p₂)) ℱ := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun A₁ A₂ ↦
    BooleanFunction.pBiasedWeight p₁ A₁ * BooleanFunction.pBiasedWeight p₂ A₂ *
      if A₁ ∪ A₂ ∈ ℱ then (1 : ℝ) else 0)]
  let toPair : (X → Bool × Bool) ≃ Finset X × Finset X :=
    { toFun := fun f ↦ (Finset.univ.filter fun x ↦ (f x).1 = true,
        Finset.univ.filter fun x ↦ (f x).2 = true)
      invFun := fun p x ↦ (decide (x ∈ p.1), decide (x ∈ p.2))
      left_inv := fun f ↦ funext fun x ↦ Prod.ext (by simp) (by simp)
      right_inv := fun p ↦ Prod.ext (by ext x; simp) (by ext x; simp) }
  rw [← toPair.sum_comp]
  let unionFn : (X → Bool × Bool) → Finset X := fun f ↦
    Finset.univ.filter fun x ↦ ((f x).1 || (f x).2) = true
  have hunion_eq : ∀ f : X → Bool × Bool, (toPair f).1 ∪ (toPair f).2 = unionFn f := fun f ↦ by
    ext x; simp [toPair, unionFn]
  simp_rw [hunion_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (g := unionFn) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), BooleanFunction.pBiasedMeasure_def]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hB : B ∈ ℱ
  · simp only [hB, ↓reduceIte]
    have hlhs : (∑ f ∈ Finset.univ.filter (fun f : X → Bool × Bool ↦ unionFn f = B),
        BooleanFunction.pBiasedWeight p₁ (toPair f).1 *
          BooleanFunction.pBiasedWeight p₂ (toPair f).2 *
          if unionFn f ∈ ℱ then (1 : ℝ) else 0) =
        ∑ f ∈ Finset.univ.filter (fun f : X → Bool × Bool ↦ unionFn f = B),
          BooleanFunction.pBiasedWeight p₁ (toPair f).1 *
            BooleanFunction.pBiasedWeight p₂ (toPair f).2 :=
      Finset.sum_congr rfl fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2, hB]
    rw [hlhs]
    let g : X → Bool × Bool → ℝ := fun x b ↦
      if (b.1 || b.2) = decide (x ∈ B) then
        (if b.1 = true then p₁ else 1 - p₁) * (if b.2 = true then p₂ else 1 - p₂)
      else 0
    have hfib_sum :
        (∑ f ∈ Finset.univ.filter (fun f : X → Bool × Bool ↦ unionFn f = B),
          BooleanFunction.pBiasedWeight p₁ (toPair f).1 *
            BooleanFunction.pBiasedWeight p₂ (toPair f).2) =
        ∑ f : X → Bool × Bool, ∏ x : X, g x (f x) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      by_cases hf : unionFn f = B
      · simp only [hf, ↓reduceIte,
          BooleanFunction.GlobalHypercontractivity.pBiasedWeight_eq_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        have hx : ((f x).1 || (f x).2) = decide (x ∈ B) := by
          rw [← hf]; simp [unionFn]
        simp [g, hx, toPair]
      · simp only [hf, ↓reduceIte]
        have hex : ∃ x : X, ((f x).1 || (f x).2) ≠ decide (x ∈ B) := by
          by_contra hall; push Not at hall
          apply hf; ext x
          dsimp only [unionFn]
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x), hall x]
          exact decide_eq_true_iff
        obtain ⟨x₀, hx₀⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [g, hx₀])).symm
    rw [hfib_sum, ← Fintype.prod_sum g,
      BooleanFunction.GlobalHypercontractivity.pBiasedWeight_eq_prod]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    by_cases hx : x ∈ B
    · simp [g, hx]; ring
    · simp [g, hx]
  · simp only [hB, ↓reduceIte]
    exact Finset.sum_eq_zero fun f hf ↦ by simp [(Finset.mem_filter.mp hf).2, hB]

/-- Set of vertices of `Fin n` incident to at least one edge of `J`. -/
def incVerts {n : ℕ} (J : Finset (BooleanFunction.GraphEdge (Fin n))) : Finset (Fin n) :=
  J.biUnion fun e ↦ Finset.univ.filter fun v : Fin n ↦ v ∈ e.1

/-- Definitional expansion of `incVerts`. -/
lemma incVerts_def {n : ℕ} (J : Finset (BooleanFunction.GraphEdge (Fin n))) :
    incVerts J = J.biUnion fun e ↦ Finset.univ.filter fun v : Fin n ↦ v ∈ e.1 := by
  unfold incVerts; rfl

/-- `J` touches at most `2 * #J` vertices. -/
lemma card_incVerts_le_two_mul {n : ℕ} (J : Finset (BooleanFunction.GraphEdge (Fin n))) :
    #(incVerts J) ≤ 2 * #J := by
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ e ∈ J, #(Finset.univ.filter fun v : Fin n ↦ v ∈ e.1)
      ≤ ∑ _e ∈ J, 2 := Finset.sum_le_sum fun e _ ↦ by
        rcases e with ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        have hsub : (Finset.univ.filter fun w : Fin n ↦ w ∈ s(u, v)) ⊆ {u, v} :=
          fun w hw ↦ by simpa using (Finset.mem_filter.mp hw).2
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u {v})
    _ = 2 * #J := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Any nonempty set of non-loop edges touches at least `2` vertices. -/
lemma two_le_card_incVerts_of_nonempty {n : ℕ}
    {J : Finset (BooleanFunction.GraphEdge (Fin n))} (hJ : J.Nonempty) :
    2 ≤ #(incVerts J) := by
  obtain ⟨⟨e, he⟩, heJ⟩ := hJ
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at he
  have hsub : ({u, v} : Finset (Fin n)) ⊆ incVerts J := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    exact Finset.mem_biUnion.mpr ⟨⟨s(u, v), he⟩, heJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [hw]⟩⟩
  simpa [Finset.card_pair huv] using Finset.card_le_card hsub

/-- An edge set `B₀` is an edge pseudoforest if `#J ≤ #(incVerts J)` for every nonempty `J ⊆ B₀`. -/
def IsEdgePseudoforest {n : ℕ} (B₀ : Finset (BooleanFunction.GraphEdge (Fin n))) : Prop :=
  ∀ J ⊆ B₀, J.Nonempty → #J ≤ #(incVerts J)

/-- Definitional expansion of `IsEdgePseudoforest`. -/
lemma isEdgePseudoforest_def {n : ℕ} (B₀ : Finset (BooleanFunction.GraphEdge (Fin n))) :
    IsEdgePseudoforest B₀ ↔ ∀ J ⊆ B₀, J.Nonempty → #J ≤ #(incVerts J) := by
  unfold IsEdgePseudoforest; rfl

private lemma hasPseudoforestDensity_of_isEdgePseudoforest {n : ℕ}
    {B₀ : Finset (BooleanFunction.GraphEdge (Fin n))} (hB₀ : IsEdgePseudoforest B₀) :
    (graphOfEdges B₀).HasPseudoforestDensity := by
  intro (S : Finset (Fin n))
  classical
  let J := B₀.filter fun e ↦ ∀ v ∈ e.1, v ∈ S
  have hle_J : ((graphOfEdges B₀).induce (S : Set (Fin n))).edgeSet.ncard ≤ #J := by
    rw [← _root_.SimpleGraph.coe_edgeFinset ((graphOfEdges B₀).induce (S : Set (Fin n))),
      Set.ncard_coe_finset]
    let toJ : Sym2 (S : Set (Fin n)) → Sym2 (Fin n) := Sym2.map Subtype.val
    have hinj : Function.Injective toJ := Sym2.map.injective Subtype.val_injective
    have hmaps : ∀ e' ∈ ((graphOfEdges B₀).induce (S : Set (Fin n))).edgeFinset,
        toJ e' ∈ J.image Subtype.val := by
      intro e' he'
      induction e' using Sym2.ind with | _ x y =>
      have hadj : (graphOfEdges B₀).Adj x.1 y.1 := _root_.SimpleGraph.mem_edgeFinset.mp he'
      have hmem : s(x.1, y.1) ∈ (graphOfEdges B₀).edgeSet := hadj
      rw [edgeSet_graphOfEdges] at hmem
      obtain ⟨e₀, he₀B, he₀_eq⟩ := hmem
      refine Finset.mem_image.mpr ⟨e₀, Finset.mem_filter.mpr ⟨he₀B, fun v hv ↦ ?_⟩, he₀_eq⟩
      rw [he₀_eq] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact x.2
      · exact y.2
    exact (Finset.card_le_card_of_injOn toJ hmaps fun _ _ _ _ h ↦ hinj h).trans
      Finset.card_image_le
  rcases J.eq_empty_or_nonempty with hJ0 | hJne
  · rw [hJ0] at hle_J; exact hle_J.trans (Nat.zero_le _)
  · have hinc_S : incVerts J ⊆ S := by
      intro v hv
      obtain ⟨e, heJ, hve⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_filter.mp heJ).2 v (Finset.mem_filter.mp hve).2
    exact hle_J.trans ((hB₀ J (Finset.filter_subset _ _) hJne).trans (Finset.card_le_card hinc_S))

/-! ### 3. Independent Neighborhood Exposure and Multi-Coordinate Tuple Coupling -/

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    push_cast
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    calc 1 - ((j : ℝ) + 1) * x
        ≤ (1 - (j : ℝ) * x) * (1 - x) := by nlinarith [sq_nonneg x]
      _ ≤ (1 - x) ^ j * (1 - x) := mul_le_mul_of_nonneg_right ih h1x

private lemma pBiasedWeight_sum_card {α : Type*} [Fintype α] (p : ℝ) :
    (∑ S : Finset α, BooleanFunction.pBiasedWeight p S * (#S : ℝ)) =
      (Fintype.card α : ℝ) * p := by
  classical
  have hcard : ∀ S : Finset α, (#S : ℝ) = ∑ x : α, if x ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    have hnat : #S = ∑ x : α, if x ∈ S then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    exact_mod_cast hnat
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ x : α,
      (∑ S : Finset α, BooleanFunction.pBiasedWeight p S * if x ∈ S then (1 : ℝ) else 0) = p :=
    fun x ↦ by
      have heq : (∑ S : Finset α,
          BooleanFunction.pBiasedWeight p S * if x ∈ S then (1 : ℝ) else 0) =
          BooleanFunction.pBiasedMeasure p (BooleanFunction.principalUpper ({x} : Finset α)) := by
        rw [BooleanFunction.pBiasedMeasure_def]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        by_cases hx : x ∈ S <;> simp [hx]
      rw [heq, BooleanFunction.pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one]
  simp_rw [hcoord]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma single_coord_subset_to_tuple {α : Type*} [Fintype α] [DecidableEq α]
    {D : ℕ} (hD1 : 1 ≤ D) (hDm : D ≤ Fintype.card α) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {Φ : Finset α → ℝ} (hΦ0 : ∀ S, 0 ≤ Φ S) (hΦ1 : ∀ S, Φ S ≤ 1)
    (hΦ_mono : ∀ ⦃S₁ S₂⦄, S₁ ⊆ S₂ → Φ S₁ ≤ Φ S₂) :
    (∑ S : Finset α, BooleanFunction.pBiasedWeight p S * Φ S) ≤
      ((Fintype.card α : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (Fintype.card α : ℝ) +
        (((Fintype.card α : ℝ) ^ D))⁻¹ * ∑ f : Fin D → α, Φ (Finset.univ.image f) := by
  set m₀ := Fintype.card α
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr (hD1.trans hDm)
  have hD_pos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Finset α))) (p := fun S : Finset α ↦ #S ≤ D)
    (f := fun S : Finset α ↦ BooleanFunction.pBiasedWeight p S * Φ S)
  rw [← hsplit]
  have htail : (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ ¬ #S ≤ D),
      BooleanFunction.pBiasedWeight p S * Φ S) ≤ ((m₀ : ℝ) * p) / (D : ℝ) := by
    rw [le_div_iff₀ hD_pos, ← pBiasedWeight_sum_card p]
    calc (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ ¬ #S ≤ D),
          BooleanFunction.pBiasedWeight p S * Φ S) * (D : ℝ)
        = ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ ¬ #S ≤ D),
            BooleanFunction.pBiasedWeight p S * (Φ S * (D : ℝ)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ ¬ #S ≤ D),
            BooleanFunction.pBiasedWeight p S * (#S : ℝ) := by
          refine Finset.sum_le_sum fun S hS ↦
            mul_le_mul_of_nonneg_left ?_ (BooleanFunction.pBiasedWeight_nonneg hp S)
          have hgt : D < #S := not_le.mp (Finset.mem_filter.mp hS).2
          have hSr : (D : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hgt.le
          nlinarith [hΦ1 S, hΦ0 S]
      _ ≤ ∑ S : Finset α, BooleanFunction.pBiasedWeight p S * (#S : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun S _ _ ↦ mul_nonneg (BooleanFunction.pBiasedWeight_nonneg hp S) (Nat.cast_nonneg _)
  let Inj : Finset (Fin D → α) := Finset.univ.filter Function.Injective
  have hinj_card : #Inj = m₀.descFactorial D := by
    rw [← Fintype.card_of_subtype Inj (p := Function.Injective) (fun _ ↦ by simp [Inj])]
    let eqv : {f : Fin D → α // Function.Injective f} ≃ (Fin D ↪ α) :=
      ⟨fun f ↦ ⟨f.1, f.2⟩, fun g ↦ ⟨g, g.injective⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_congr eqv, Fintype.card_embedding_eq, Fintype.card_fin]
  let pref : ℕ → (Fin D → α) → Finset α := fun d f ↦
    (Finset.univ.filter fun j : Fin D ↦ j.1 < d).image f
  have hmain_d : ∀ d ≤ D,
      (#Inj : ℝ) * (∑ S ∈ (Finset.univ : Finset α).powersetCard d, Φ S) ≤
        (m₀.choose d : ℝ) * ∑ f ∈ Inj, Φ (Finset.univ.image f) := by
    intro d hdD
    let Pd := (Finset.univ : Finset α).powersetCard d
    have hmaps_pref : ∀ f ∈ Inj, pref d f ∈ Pd := fun f hf ↦ by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2]
      have hcb : #(Finset.univ.filter fun j : Fin D ↦ j.1 < d) = #(Finset.univ : Finset (Fin d)) :=
        Finset.card_bij (fun j hj ↦ Fin.mk j.1 (Finset.mem_filter.mp hj).2)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (fun x : Fin d ↦ x.1) h))
          (fun i _ ↦ ⟨⟨i.1, i.2.trans_le hdD⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      simpa using hcb
    have hfib_eq : ∀ S₁ ∈ Pd, ∀ S₂ ∈ Pd,
        #(Inj.filter fun f ↦ pref d f = S₁) = #(Inj.filter fun f ↦ pref d f = S₂) := by
      intro S₁ hS₁ S₂ hS₂
      have hc1 : #S₁ = d := (Finset.mem_powersetCard.mp hS₁).2
      have hc2 : #S₂ = d := (Finset.mem_powersetCard.mp hS₂).2
      let φ₁ : S₁ ≃ S₂ := Fintype.equivOfCardEq (by simp [hc1, hc2])
      let φ₂ : (S₁ᶜ : Finset α) ≃ (S₂ᶜ : Finset α) :=
        Fintype.equivOfCardEq (by simp [Fintype.card_coe, hc1, hc2])
      let perm : α ≃ α :=
        { toFun := fun x ↦ if hx : x ∈ S₁ then (φ₁ ⟨x, hx⟩).1
            else (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1
          invFun := fun y ↦ if hy : y ∈ S₂ then (φ₁.symm ⟨y, hy⟩).1
            else (φ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
          left_inv := fun x ↦ by
            by_cases hx : x ∈ S₁
            · simp [hx, (φ₁ ⟨x, hx⟩).2]
            · have hn2 : ¬ (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).1 ∈ S₂ :=
                Finset.mem_compl.mp (φ₂ ⟨x, Finset.mem_compl.mpr hx⟩).2
              simp [hx, hn2]
          right_inv := fun y ↦ by
            by_cases hy : y ∈ S₂
            · simp [hy, (φ₁.symm ⟨y, hy⟩).2]
            · have hn1 : ¬ (φ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∈ S₁ :=
                Finset.mem_compl.mp (φ₂.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
              simp [hy, hn1] }
      have hperm_S₁ : S₁.image perm = S₂ := by
        ext y; simp only [Finset.mem_image]
        refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (by simp [perm, hx, (φ₁ ⟨x, hx⟩).2]), fun hy ↦ ?_⟩
        refine ⟨(φ₁.symm ⟨y, hy⟩).1, (φ₁.symm ⟨y, hy⟩).2, ?_⟩
        simp [perm, (φ₁.symm ⟨y, hy⟩).2]
      refine Finset.card_bij (fun f _ ↦ perm ∘ f)
        (fun f hf ↦ by
          obtain ⟨hfI, hfp⟩ := Finset.mem_filter.mp hf
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            perm.injective.comp (Finset.mem_filter.mp hfI).2⟩, ?_⟩
          dsimp only [pref] at hfp ⊢
          rw [← Finset.image_image, hfp, hperm_S₁])
        (fun _ _ _ _ h ↦ funext fun j ↦ perm.injective (congrFun h j))
        (fun g hg ↦ by
          obtain ⟨hgI, hgp⟩ := Finset.mem_filter.mp hg
          refine ⟨perm.symm ∘ g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, perm.symm.injective.comp (Finset.mem_filter.mp hgI).2⟩, ?_⟩,
            funext fun j ↦ perm.apply_symm_apply (g j)⟩
          apply Finset.image_injective perm.injective
          dsimp only [pref] at hgp ⊢
          rw [Finset.image_image, hperm_S₁, ← hgp]
          congr 1; ext j; simp)
    obtain ⟨S₀, hS₀⟩ : Pd.Nonempty := by
      rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos (hdD.trans hDm)
    set K_d := #(Inj.filter fun f ↦ pref d f = S₀)
    have hInj_K : #Inj = m₀.choose d * K_d := by
      have htot := Finset.card_eq_sum_card_fiberwise hmaps_pref
      rw [htot, Finset.sum_congr rfl fun S hS ↦ hfib_eq S hS S₀ hS₀, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    have hsum_pref : (∑ f ∈ Inj, Φ (pref d f)) = (K_d : ℝ) * ∑ S ∈ Pd, Φ S := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_pref, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Finset.sum_congr rfl (g := fun _ ↦ Φ S) fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2],
        Finset.sum_const, hfib_eq S hS S₀ hS₀, nsmul_eq_mul]
    have hle_img : ∑ f ∈ Inj, Φ (pref d f) ≤ ∑ f ∈ Inj, Φ (Finset.univ.image f) :=
      Finset.sum_le_sum fun f _ ↦ hΦ_mono (Finset.image_subset_image (Finset.subset_univ _))
    have hInj_r : (#Inj : ℝ) = (m₀.choose d : ℝ) * (K_d : ℝ) := by exact_mod_cast hInj_K
    rw [hInj_r, mul_assoc, ← hsum_pref]
    exact mul_le_mul_of_nonneg_left hle_img (Nat.cast_nonneg _)
  have hbody_mul : (#Inj : ℝ) * (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ #S ≤ D),
      BooleanFunction.pBiasedWeight p S * Φ S) ≤
      ∑ f : Fin D → α, Φ (Finset.univ.image f) := by
    have hfib_d : (∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ #S ≤ D),
        BooleanFunction.pBiasedWeight p S * Φ S) =
        ∑ d ∈ Finset.range (D + 1),
          (p ^ d * (1 - p) ^ (m₀ - d)) * ∑ S ∈ (Finset.univ : Finset α).powersetCard d, Φ S := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (D + 1))
        (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hset : ((Finset.univ.filter fun S : Finset α ↦ #S ≤ D).filter fun S ↦ #S = d) =
          (Finset.univ : Finset α).powersetCard d := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.subset_univ, true_and,
          Finset.mem_powersetCard]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hd_le, h⟩⟩
      rw [hset, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS ↦ by
        rw [BooleanFunction.pBiasedWeight_def, (Finset.mem_powersetCard.mp hS).2]
    rw [hfib_d, Finset.mul_sum]
    calc ∑ d ∈ Finset.range (D + 1),
          (#Inj : ℝ) * ((p ^ d * (1 - p) ^ (m₀ - d)) *
            ∑ S ∈ (Finset.univ : Finset α).powersetCard d, Φ S)
        = ∑ d ∈ Finset.range (D + 1),
            (p ^ d * (1 - p) ^ (m₀ - d)) *
              ((#Inj : ℝ) * ∑ S ∈ (Finset.univ : Finset α).powersetCard d, Φ S) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ d ∈ Finset.range (D + 1),
            (p ^ d * (1 - p) ^ (m₀ - d)) *
              ((m₀.choose d : ℝ) * ∑ f ∈ Inj, Φ (Finset.univ.image f)) := by
          refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left
            (hmain_d d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))
            (mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _))
      _ = (∑ d ∈ Finset.range (D + 1),
            (m₀.choose d : ℝ) * p ^ d * (1 - p) ^ (m₀ - d)) *
            ∑ f ∈ Inj, Φ (Finset.univ.image f) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 1 * ∑ f ∈ Inj, Φ (Finset.univ.image f) := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun f _ ↦ hΦ0 _)
          have hsub_all : (∑ d ∈ Finset.range (D + 1),
              (m₀.choose d : ℝ) * p ^ d * (1 - p) ^ (m₀ - d)) =
              ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ #S ≤ D),
                BooleanFunction.pBiasedWeight p S := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (D + 1))
              (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2))]
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd_le : d ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have hset : ((Finset.univ.filter fun S : Finset α ↦ #S ≤ D).filter fun S ↦ #S = d) =
                (Finset.univ : Finset α).powersetCard d := by
              ext S
              simp only [Finset.mem_filter, Finset.mem_univ, Finset.subset_univ, true_and,
                Finset.mem_powersetCard]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hd_le, h⟩⟩
            rw [hset, Finset.sum_congr rfl (g := fun _ ↦ p ^ d * (1 - p) ^ (m₀ - d))
              (fun S hS ↦ by rw [BooleanFunction.pBiasedWeight_def,
                (Finset.mem_powersetCard.mp hS).2]),
              Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
              mul_assoc]
          rw [hsub_all]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun S _ _ ↦ BooleanFunction.pBiasedWeight_nonneg hp S).trans_eq
            (BooleanFunction.sum_pBiasedWeight_eq_one p)
      _ ≤ ∑ f : Fin D → α, Φ (Finset.univ.image f) := by
          rw [one_mul]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun f _ _ ↦ hΦ0 _
  have hdesc_ge : 1 - ((D : ℝ) ^ 2) / (m₀ : ℝ) ≤ (#Inj : ℝ) / ((m₀ : ℝ) ^ D) := by
    rw [hinj_card]
    have hind : ∀ r ≤ m₀,
        1 - ((r : ℝ) ^ 2) / (m₀ : ℝ) ≤ (m₀.descFactorial r : ℝ) / ((m₀ : ℝ) ^ r) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ j ih =>
        intro hjm
        have hj_lt : j < m₀ := Nat.lt_of_succ_le hjm
        have hstep : (m₀.descFactorial (j + 1) : ℝ) / ((m₀ : ℝ) ^ (j + 1)) =
            ((m₀.descFactorial j : ℝ) / ((m₀ : ℝ) ^ j)) * (1 - (j : ℝ) / (m₀ : ℝ)) := by
          rw [Nat.descFactorial_succ, pow_succ]
          push_cast; rw [Nat.cast_sub hj_lt.le]
          field_simp [hm₀_pos.ne']
        rw [hstep]
        have h1j : 0 ≤ 1 - (j : ℝ) / (m₀ : ℝ) := by
          rw [sub_nonneg, div_le_one hm₀_pos]; exact_mod_cast hj_lt.le
        rcases le_or_gt 0 (1 - ((j : ℝ) ^ 2) / (m₀ : ℝ)) with hpos | hneg
        · calc 1 - (((j + 1 : ℕ) : ℝ) ^ 2) / (m₀ : ℝ)
              ≤ 1 - ((j : ℝ) ^ 2) / (m₀ : ℝ) - (j : ℝ) / (m₀ : ℝ) := by
                push_cast; rw [sub_sub, ← add_div]; gcongr; nlinarith
            _ ≤ (1 - ((j : ℝ) ^ 2) / (m₀ : ℝ)) * (1 - (j : ℝ) / (m₀ : ℝ)) := by
                nlinarith [mul_nonneg (div_nonneg (sq_nonneg (j : ℝ)) hm₀_pos.le)
                  (div_nonneg (Nat.cast_nonneg j) hm₀_pos.le)]
            _ ≤ ((m₀.descFactorial j : ℝ) / ((m₀ : ℝ) ^ j)) * (1 - (j : ℝ) / (m₀ : ℝ)) :=
                mul_le_mul_of_nonneg_right (ih hj_lt.le) h1j
        · calc 1 - (((j + 1 : ℕ) : ℝ) ^ 2) / (m₀ : ℝ)
              ≤ 1 - ((j : ℝ) ^ 2) / (m₀ : ℝ) := by
                push_cast; gcongr; nlinarith
            _ ≤ 0 := hneg.le
            _ ≤ ((m₀.descFactorial j : ℝ) / ((m₀ : ℝ) ^ j)) * (1 - (j : ℝ) / (m₀ : ℝ)) :=
                mul_nonneg (by positivity) h1j
    exact hind D hDm
  set A_le := ∑ S ∈ Finset.univ.filter (fun S : Finset α ↦ #S ≤ D),
    BooleanFunction.pBiasedWeight p S * Φ S
  have hA_le_one : A_le ≤ 1 := by
    calc A_le ≤ ∑ S : Finset α, BooleanFunction.pBiasedWeight p S * 1 :=
          (Finset.sum_le_sum fun S _ ↦
            mul_le_mul_of_nonneg_left (hΦ1 S) (BooleanFunction.pBiasedWeight_nonneg hp S)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun S _ _ ↦ by simpa using BooleanFunction.pBiasedWeight_nonneg hp S)
      _ = 1 := by simp [BooleanFunction.sum_pBiasedWeight_eq_one]
  have hA_le_nn : 0 ≤ A_le := Finset.sum_nonneg fun S _ ↦
    mul_nonneg (BooleanFunction.pBiasedWeight_nonneg hp S) (hΦ0 S)
  have hdiv_le : ((#Inj : ℝ) / ((m₀ : ℝ) ^ D)) * A_le ≤
      (((m₀ : ℝ) ^ D))⁻¹ * ∑ f : Fin D → α, Φ (Finset.univ.image f) := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbody_mul (by positivity)
  have h1 : (1 - ((D : ℝ) ^ 2) / (m₀ : ℝ)) * A_le ≤ ((#Inj : ℝ) / ((m₀ : ℝ) ^ D)) * A_le :=
    mul_le_mul_of_nonneg_right hdesc_ge hA_le_nn
  have h2 : A_le - ((D : ℝ) ^ 2) / (m₀ : ℝ) ≤ (1 - ((D : ℝ) ^ 2) / (m₀ : ℝ)) * A_le := by
    nlinarith [div_nonneg (sq_nonneg (D : ℝ)) hm₀_pos.le]
  linarith

private lemma multi_coord_subset_to_tuple {α : Type*} [Fintype α] [DecidableEq α]
    {D : ℕ} (hD1 : 1 ≤ D) (hDm : D ≤ Fintype.card α) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h : ℕ) {Ψ : (Fin h → Finset α) → ℝ}
    (hΨ0 : ∀ N, 0 ≤ Ψ N) (hΨ1 : ∀ N, Ψ N ≤ 1)
    (hΨ_mono : ∀ ⦃N₁ N₂⦄, (∀ r, N₁ r ⊆ N₂ r) → Ψ N₁ ≤ Ψ N₂) :
    (∑ N : Fin h → Finset α, (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) * Ψ N) ≤
      (h : ℝ) * (((Fintype.card α : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (Fintype.card α : ℝ)) +
        (((Fintype.card α : ℝ) ^ (h * D)))⁻¹ *
          ∑ W : Fin h → Fin D → α, Ψ (fun r ↦ Finset.univ.image (W r)) := by
  induction h with
  | zero =>
    have huniq1 : Unique (Fin 0 → Finset α) := inferInstance
    have huniq2 : Unique (Fin 0 → Fin D → α) := inferInstance
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, pow_zero, inv_one,
      CharP.cast_eq_zero, zero_mul, zero_add]
    exact hΨ_mono fun r ↦ r.elim0
  | succ j ih =>
    let consEqv1 : Finset α × (Fin j → Finset α) ≃ (Fin (j + 1) → Finset α) :=
      { toFun := fun q ↦ Fin.cons (α := fun _ ↦ Finset α) q.1 q.2
        invFun := fun N ↦ (N 0, Fin.tail N)
        left_inv := fun q ↦ Prod.ext
          (Fin.cons_zero (α := fun _ ↦ Finset α) q.1 q.2)
          (Fin.tail_cons (α := fun _ ↦ Finset α) q.1 q.2)
        right_inv := fun N ↦ Fin.cons_self_tail N }
    let consEqv2 : (Fin D → α) × (Fin j → Fin D → α) ≃ (Fin (j + 1) → Fin D → α) :=
      { toFun := fun q ↦ Fin.cons (α := fun _ ↦ Fin D → α) q.1 q.2
        invFun := fun W ↦ (W 0, Fin.tail W)
        left_inv := fun q ↦ Prod.ext
          (Fin.cons_zero (α := fun _ ↦ Fin D → α) q.1 q.2)
          (Fin.tail_cons (α := fun _ ↦ Fin D → α) q.1 q.2)
        right_inv := fun W ↦ Fin.cons_self_tail W }
    rw [← consEqv1.sum_comp, Fintype.sum_prod_type]
    have hprod_cons : ∀ (S₀ : Finset α) (Nt : Fin j → Finset α),
        (∏ r : Fin (j + 1),
            BooleanFunction.pBiasedWeight p (Fin.cons (α := fun _ ↦ Finset α) S₀ Nt r)) *
          Ψ (Fin.cons S₀ Nt) =
        BooleanFunction.pBiasedWeight p S₀ *
          ((∏ r : Fin j, BooleanFunction.pBiasedWeight p (Nt r)) * Ψ (Fin.cons S₀ Nt)) :=
      fun S₀ Nt ↦ by rw [Fin.prod_univ_succ]; simp [mul_assoc]
    simp_rw [consEqv1, Equiv.coe_fn_mk, hprod_cons, ← Finset.mul_sum]
    let Φ : Finset α → ℝ := fun S₀ ↦
      (((Fintype.card α : ℝ) ^ (j * D)))⁻¹ *
        ∑ Wt : Fin j → Fin D → α, Ψ (Fin.cons S₀ fun r ↦ Finset.univ.image (Wt r))
    have hcard_Wt : (Fintype.card (Fin j → Fin D → α) : ℝ) = (Fintype.card α : ℝ) ^ (j * D) := by
      simp [Fintype.card_pi, ← pow_mul, mul_comm]
    have hΦ0 : ∀ S₀, 0 ≤ Φ S₀ := fun S₀ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun Wt _ ↦ hΨ0 _)
    have hΦ1 : ∀ S₀, Φ S₀ ≤ 1 := fun S₀ ↦ by
      dsimp only [Φ]
      have hm_pos : 0 < (Fintype.card α : ℝ) ^ (j * D) := by
        have : 0 < Fintype.card α := hD1.trans hDm; positivity
      rw [inv_mul_le_iff₀ hm_pos, mul_one, ← hcard_Wt]
      calc ∑ Wt : Fin j → Fin D → α, Ψ (Fin.cons S₀ fun r ↦ Finset.univ.image (Wt r))
          ≤ ∑ _Wt : Fin j → Fin D → α, (1 : ℝ) := Finset.sum_le_sum fun Wt _ ↦ hΨ1 _
        _ = (Fintype.card (Fin j → Fin D → α) : ℝ) := by simp
    have hΦ_mono : ∀ ⦃S₁ S₂⦄, S₁ ⊆ S₂ → Φ S₁ ≤ Φ S₂ := fun S₁ S₂ hsub ↦
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun Wt _ ↦ hΨ_mono fun r ↦ by
          refine Fin.cases hsub (fun _ ↦ Finset.Subset.refl _) r)
        (by positivity)
    set err := ((Fintype.card α : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (Fintype.card α : ℝ)
    have hstep_in : ∀ S₀ : Finset α,
        (∑ Nt : Fin j → Finset α,
          (∏ r : Fin j, BooleanFunction.pBiasedWeight p (Nt r)) * Ψ (Fin.cons S₀ Nt)) ≤
        (j : ℝ) * err + Φ S₀ := fun S₀ ↦
      ih (fun Nt ↦ hΨ0 _) (fun Nt ↦ hΨ1 _)
        (fun N₁ N₂ hN ↦ hΨ_mono fun r ↦ Fin.cases (Finset.Subset.refl _) hN r)
    calc ∑ S₀ : Finset α, BooleanFunction.pBiasedWeight p S₀ *
          ∑ Nt : Fin j → Finset α,
            (∏ r : Fin j, BooleanFunction.pBiasedWeight p (Nt r)) * Ψ (Fin.cons S₀ Nt)
        ≤ ∑ S₀ : Finset α, BooleanFunction.pBiasedWeight p S₀ * ((j : ℝ) * err + Φ S₀) :=
          Finset.sum_le_sum fun S₀ _ ↦
            mul_le_mul_of_nonneg_left (hstep_in S₀) (BooleanFunction.pBiasedWeight_nonneg hp S₀)
      _ = (j : ℝ) * err + ∑ S₀ : Finset α, BooleanFunction.pBiasedWeight p S₀ * Φ S₀ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            BooleanFunction.sum_pBiasedWeight_eq_one, one_mul]
      _ ≤ (j : ℝ) * err + (err + (((Fintype.card α : ℝ) ^ D))⁻¹ *
            ∑ f : Fin D → α, Φ (Finset.univ.image f)) :=
          _root_.add_le_add le_rfl (single_coord_subset_to_tuple hD1 hDm hp hΦ0 hΦ1 hΦ_mono)
      _ = ((j + 1 : ℕ) : ℝ) * err +
            (((Fintype.card α : ℝ) ^ ((j + 1) * D)))⁻¹ *
              ∑ W : Fin (j + 1) → Fin D → α, Ψ (fun r ↦ Finset.univ.image (W r)) := by
          have htail_eq : (((Fintype.card α : ℝ) ^ D))⁻¹ *
              (∑ f : Fin D → α, Φ (Finset.univ.image f)) =
              (((Fintype.card α : ℝ) ^ ((j + 1) * D)))⁻¹ *
                ∑ W : Fin (j + 1) → Fin D → α, Ψ (fun r ↦ Finset.univ.image (W r)) := by
            dsimp only [Φ]
            rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add,
              show D + j * D = (j + 1) * D by ring, ← consEqv2.sum_comp, Fintype.sum_prod_type]
            congr 1; refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun Wt _ ↦ ?_
            congr 1; ext r; refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp [consEqv2]
          rw [htail_eq]; push_cast; ring

private lemma sum_powerset_disjoint_union {X : Type*} [DecidableEq X]
    {U₁ U₂ : Finset X} (hd : Disjoint U₁ U₂) (p : ℝ) (g : Finset X → ℝ) :
    ∑ A ∈ (U₁ ∪ U₂).powerset, BooleanFunction.pBiasedLocalWeight p (U₁ ∪ U₂) A * g A =
      ∑ A₁ ∈ U₁.powerset, BooleanFunction.pBiasedLocalWeight p U₁ A₁ *
        ∑ A₂ ∈ U₂.powerset, BooleanFunction.pBiasedLocalWeight p U₂ A₂ * g (A₁ ∪ A₂) := by
  simp_rw [Finset.mul_sum, ← mul_assoc, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun q _ ↦ q.1 ∪ q.2)
    (fun q hq ↦ Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp (Finset.mem_product.mp hq).1)
      (Finset.mem_powerset.mp (Finset.mem_product.mp hq).2)))
    (fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have h1L := Finset.mem_powerset.mp (Finset.mem_product.mp hq₁).1
      have h1R := Finset.mem_powerset.mp (Finset.mem_product.mp hq₁).2
      have h2L := Finset.mem_powerset.mp (Finset.mem_product.mp hq₂).1
      have h2R := Finset.mem_powerset.mp (Finset.mem_product.mp hq₂).2
      have hiL : ∀ A₁ ⊆ U₁, ∀ A₂ ⊆ U₂, (A₁ ∪ A₂) ∩ U₁ = A₁ := fun A₁ s₁ A₂ s₂ ↦ by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr s₁,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left s₂), Finset.union_empty]
      have hiR : ∀ A₁ ⊆ U₁, ∀ A₂ ⊆ U₂, (A₁ ∪ A₂) ∩ U₂ = A₂ := fun A₁ s₁ A₂ s₂ ↦ by
        rw [Finset.union_inter_distrib_right,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left s₁),
          Finset.inter_eq_left.mpr s₂, Finset.empty_union]
      exact Prod.ext (by rw [← hiL _ h1L _ h1R, ← hiL _ h2L _ h2R, heq])
        (by rw [← hiR _ h1L _ h1R, ← hiR _ h2L _ h2R, heq]))
    (fun A hA ↦ by
      have hsub := Finset.mem_powerset.mp hA
      refine ⟨(A ∩ U₁, A ∩ U₂), Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub])
    (fun q hq ↦ by
      have h1 := Finset.mem_powerset.mp (Finset.mem_product.mp hq).1
      have h2 := Finset.mem_powerset.mp (Finset.mem_product.mp hq).2
      congr 1
      simp only [BooleanFunction.pBiasedLocalWeight_def]
      rw [Finset.prod_union hd]
      congr 1
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx2 : x ∉ q.2 := fun h ↦ Finset.disjoint_left.mp hd hx (h2 h)
        simp [hx2]
      · refine Finset.prod_congr rfl fun x hx ↦ ?_
        have hx1 : x ∉ q.1 := fun h ↦ Finset.disjoint_left.mp hd (h1 h) hx
        simp [hx1])

/-- List-spoiling event on `V₀`: no proper `k`-coloring `χ` of `(graphOfEdges A)[V₀]` avoids the
single-color constraints `χ (w j) ≠ cList j` for `j < i`. -/
def Spoils {n k M : ℕ} (V₀ : Finset (Fin n)) (cList : Fin M → Fin k)
    (i : ℕ) (hi : i ≤ M) (A : Finset (BooleanFunction.GraphEdge (Fin n)))
    (w : Fin i → V₀) : Prop :=
  ¬ ∃ χ : V₀ → Fin k,
    (∀ x y : V₀, (graphOfEdges A).Adj x.1 y.1 → χ x ≠ χ y) ∧
      ∀ j : Fin i, χ (w j) ≠ cList ⟨j.1, j.2.trans_le hi⟩

/-- Exposes the cross-neighborhoods of an edge pseudoforest `B₀` into `V₀ = univ \ incVerts B₀`
and replaces them by uniform `D`-tuples in `V₀`. -/
lemma neighborhood_exposure_bound {n k D : ℕ} (hk : 3 ≤ k) (hD1 : 1 ≤ D)
    {B₀ : Finset (BooleanFunction.GraphEdge (Fin n))}
    (hB₀_ne : B₀.Nonempty) (hB₀_pf : IsEdgePseudoforest B₀)
    (hDm : D ≤ #(Finset.univ \ incVerts B₀)) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (h : ℕ) (cList : Fin (h * D) → Fin k),
      2 ≤ h ∧ h ≤ 2 * #B₀ ∧
      let V₀ := (Finset.univ : Finset (Fin n)) \ incVerts B₀
      let m₀ := #V₀
      BooleanFunction.pBiasedCondMeasure p (rawNotCol n k) B₀ -
          (h.choose 2 : ℝ) * p -
          (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (m₀ : ℝ)) ≤
        (((m₀ : ℝ) ^ (h * D)))⁻¹ *
          ∑ w : Fin (h * D) → V₀,
            BooleanFunction.pBiasedMeasure p {A | Spoils V₀ cList (h * D) le_rfl A w} := by
  classical
  have hcolB₀ : (graphOfEdges B₀).Colorable k :=
    (HasPseudoforestDensity.colorable_three
      (hasPseudoforestDensity_of_isEdgePseudoforest hB₀_pf)).mono hk
  obtain ⟨γc⟩ := hcolB₀
  let V_H := incVerts B₀
  let V₀ : Finset (Fin n) := Finset.univ \ V_H
  set h := #V_H
  set m₀ := #V₀
  have hh2 : 2 ≤ h := two_le_card_incVerts_of_nonempty hB₀_ne
  have hh_le : h ≤ 2 * #B₀ := card_incVerts_le_two_mul B₀
  have hm₀_card : Fintype.card V₀ = m₀ := Fintype.card_coe V₀
  let eH : Fin h ≃ V_H := (Fintype.equivFinOfCardEq (Fintype.card_coe V_H)).symm
  let cList : Fin (h * D) → Fin k := fun idx ↦ γc ((eH (finProdFinEquiv.symm idx).1).1)
  refine ⟨h, cList, hh2, hh_le, ?_⟩
  let E_in : Finset (BooleanFunction.GraphEdge (Fin n)) := BooleanFunction.cliqueEdges V_H
  let E_out : Finset (BooleanFunction.GraphEdge (Fin n)) := BooleanFunction.cliqueEdges V₀
  let crossEmb : Fin h → V₀ ↪ BooleanFunction.GraphEdge (Fin n) := fun r ↦
    { toFun := fun v ↦ ⟨s((eH r).1, v.1), by
        rw [Sym2.mk_isDiag_iff]
        intro heq
        exact (Finset.mem_sdiff.mp v.2).2 (heq ▸ (eH r).2)⟩
      inj' := fun v₁ v₂ heq ↦ by
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Subtype.ext h2
        · exfalso; exact (Finset.mem_sdiff.mp v₂.2).2 (h1 ▸ (eH r).2) }
  let E_star : Fin h → Finset (BooleanFunction.GraphEdge (Fin n)) := fun r ↦
    (Finset.univ : Finset V₀).map (crossEmb r)
  let E_cross : Finset (BooleanFunction.GraphEdge (Fin n)) := Finset.univ.biUnion E_star
  have hstar_disj : Pairwise fun r₁ r₂ : Fin h ↦ Disjoint (E_star r₁) (E_star r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨v₂, _, heq⟩ := Finset.mem_map.mp he2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hne (eH.injective (Subtype.ext h1.symm))
    · exact False.elim ((Finset.mem_sdiff.mp v₁.2).2 (h1 ▸ (eH r₂).2))
  have hdisj_in_cross : Disjoint E_in E_cross := by
    rw [Finset.disjoint_left]
    intro e hin hcr
    obtain ⟨r, _, her⟩ := Finset.mem_biUnion.mp hcr
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp her
    have hvH : v.1 ∈ V_H :=
      (BooleanFunction.mem_cliqueEdges_iff.mp hin) v.1 (Sym2.mem_mk_right _ _)
    exact (Finset.mem_sdiff.mp v.2).2 hvH
  have hdisj_in_out : Disjoint E_in E_out := by
    rw [Finset.disjoint_left]
    intro e hin hout
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ u w =>
    have huH := (BooleanFunction.mem_cliqueEdges_iff.mp hin) u (Sym2.mem_mk_left u w)
    have hu0 := (BooleanFunction.mem_cliqueEdges_iff.mp hout) u (Sym2.mem_mk_left u w)
    exact (Finset.mem_sdiff.mp hu0).2 huH
  have hdisj_cross_out : Disjoint E_cross E_out := by
    rw [Finset.disjoint_left]
    intro e hcr hout
    obtain ⟨r, _, her⟩ := Finset.mem_biUnion.mp hcr
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp her
    have hr0 := (BooleanFunction.mem_cliqueEdges_iff.mp hout) (eH r).1 (Sym2.mem_mk_left _ _)
    exact (Finset.mem_sdiff.mp hr0).2 (eH r).2
  have huniv_part : E_in ∪ (E_cross ∪ E_out) = Finset.univ := by
    ext e
    simp only [Finset.mem_univ, iff_true, Finset.mem_union]
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with | _ u w =>
    by_cases hu : u ∈ V_H <;> by_cases hw : w ∈ V_H
    · left; rw [BooleanFunction.mem_cliqueEdges_iff]
      intro x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
    · right; left; refine Finset.mem_biUnion.mpr ⟨eH.symm ⟨u, hu⟩, Finset.mem_univ _, ?_⟩
      refine Finset.mem_map.mpr ⟨⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩⟩,
        Finset.mem_univ _, ?_⟩
      ext1; simp [crossEmb]
    · right; left; refine Finset.mem_biUnion.mpr ⟨eH.symm ⟨w, hw⟩, Finset.mem_univ _, ?_⟩
      refine Finset.mem_map.mpr ⟨⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩⟩,
        Finset.mem_univ _, ?_⟩
      ext1; simp [crossEmb, Sym2.eq_swap]
    · right; right; rw [BooleanFunction.mem_cliqueEdges_iff]
      intro x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hw⟩
  have hpW_univ : ∀ A : Finset (BooleanFunction.GraphEdge (Fin n)),
      BooleanFunction.pBiasedWeight p A = BooleanFunction.pBiasedLocalWeight p Finset.univ A :=
    fun A ↦ BooleanFunction.GlobalHypercontractivity.pBiasedWeight_eq_prod p A
  have hB₀_in : B₀ ⊆ E_in := fun e he ↦
    BooleanFunction.mem_cliqueEdges_iff.mpr fun v hv ↦
      Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  let vecSpoils : Finset (BooleanFunction.GraphEdge (Fin n)) → (Fin h → Finset V₀) → ℝ :=
    fun A_out N ↦
      if ¬ ∃ χ : V₀ → Fin k,
          (∀ x y : V₀, (graphOfEdges A_out).Adj x.1 y.1 → χ x ≠ χ y) ∧
            ∀ r : Fin h, ∀ v ∈ N r, χ v ≠ γc (eH r).1
      then 1 else 0
  have hcross_sum : ∀ g : Finset (BooleanFunction.GraphEdge (Fin n)) → ℝ,
      ∑ Ac ∈ E_cross.powerset, BooleanFunction.pBiasedLocalWeight p E_cross Ac * g Ac =
        ∑ N : Fin h → Finset V₀, (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) *
          g (Finset.univ.biUnion fun r : Fin h ↦ (N r).map (crossEmb r)) := by
    intro g
    have hS : ∀ (S : Finset (Fin h)) (gS : Finset (BooleanFunction.GraphEdge (Fin n)) → ℝ),
        ∑ Ac ∈ (S.biUnion E_star).powerset,
          BooleanFunction.pBiasedLocalWeight p (S.biUnion E_star) Ac * gS Ac =
        ∑ N : S → Finset V₀, (∏ r : S, BooleanFunction.pBiasedWeight p (N r)) *
          gS (Finset.univ.biUnion fun r : S ↦ (N r).map (crossEmb r.1)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro gS
        have huniq : Unique ((∅ : Finset (Fin h)) → Finset V₀) := inferInstance
        rw [Fintype.sum_unique]; simp
      | insert a s ha ih =>
        intro gS
        have hd_as : Disjoint (E_star a) (s.biUnion E_star) :=
          (Finset.disjoint_biUnion_right _ _ _).mpr fun b hb ↦
            hstar_disj (fun heq ↦ ha (heq ▸ hb))
        rw [Finset.biUnion_insert, sum_powerset_disjoint_union hd_as]
        have h1star : ∀ hF : Finset (BooleanFunction.GraphEdge (Fin n)) → ℝ,
            ∑ A₁ ∈ (E_star a).powerset,
              BooleanFunction.pBiasedLocalWeight p (E_star a) A₁ * hF A₁ =
            ∑ S₀ : Finset V₀, BooleanFunction.pBiasedWeight p S₀ * hF (S₀.map (crossEmb a)) := by
          intro hF; symm
          refine Finset.sum_bij (fun S₀ _ ↦ S₀.map (crossEmb a))
            (fun S₀ _ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ _)))
            (fun _ _ _ _ h ↦ Finset.map_injective (crossEmb a) h)
            (fun A₁ hA₁ ↦ by
              let S₀ : Finset V₀ := Finset.univ.filter fun v ↦ crossEmb a v ∈ A₁
              refine ⟨S₀, Finset.mem_univ _, ?_⟩
              ext e; simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun he ↦ ?_⟩
              obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_powerset.mp hA₁ he)
              exact ⟨v, he, rfl⟩)
            (fun S₀ _ ↦ by
              congr 1
              rw [BooleanFunction.GlobalHypercontractivity.pBiasedWeight_eq_prod,
                BooleanFunction.pBiasedLocalWeight_def, Finset.prod_map]
              exact Finset.prod_congr rfl fun v _ ↦ by simp)
        rw [h1star]
        simp_rw [ih]
        let eqvIns : Finset V₀ × (s → Finset V₀) ≃ (↥(insert a s : Finset (Fin h)) → Finset V₀) :=
          { toFun := fun q r ↦ if hr : r.1 = a then q.1
              else q.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩
            invFun := fun N ↦ (N ⟨a, Finset.mem_insert_self a s⟩,
              fun r ↦ N ⟨r.1, Finset.mem_insert_of_mem r.2⟩)
            left_inv := fun q ↦ Prod.ext (by simp) (funext fun r ↦ by
              have hne : r.1 ≠ a := fun h ↦ ha (h ▸ r.2); simp [hne])
            right_inv := fun N ↦ funext fun r ↦ by
              by_cases hr : r.1 = a
              · simp only [hr, ↓reduceDIte]; congr 1; exact Subtype.ext hr.symm
              · simp [hr] }
        rw [Finset.sum_congr rfl fun S₀ _ ↦ Finset.mul_sum _ _ _,
          ← Fintype.sum_prod_type' (fun (S₀ : Finset V₀) (Nt : s → Finset V₀) ↦
            BooleanFunction.pBiasedWeight p S₀ *
              ((∏ r : s, BooleanFunction.pBiasedWeight p (Nt r)) *
                gS (S₀.map (crossEmb a) ∪ Finset.univ.biUnion fun r : s ↦
                  (Nt r).map (crossEmb r.1)))),
          ← eqvIns.sum_comp]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hprod_eq : BooleanFunction.pBiasedWeight p q.1 *
            (∏ r : s, BooleanFunction.pBiasedWeight p (q.2 r)) =
            ∏ r : (insert a s : Finset (Fin h)),
              BooleanFunction.pBiasedWeight p (eqvIns q r) := by
          let aSub : (insert a s : Finset (Fin h)) := ⟨a, Finset.mem_insert_self a s⟩
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ aSub)]
          congr 1
          · simp [eqvIns, aSub]
          · refine Finset.prod_bij
              (fun (r : s) _ ↦
                (⟨r.1, Finset.mem_insert_of_mem r.2⟩ : ↥(insert a s : Finset (Fin h))))
              (fun r _ ↦ Finset.mem_erase.mpr
                ⟨fun heq ↦ by
                  have hval : r.1 = a := Subtype.mk.inj heq
                  exact ha (hval ▸ r.2), Finset.mem_univ _⟩)
              (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun x hx ↦ ⟨⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
                (Subtype.ext_iff.not.mp (Finset.mem_erase.mp hx).1)⟩, Finset.mem_univ _,
                Subtype.ext rfl⟩)
              (fun r _ ↦ by
                have hne : r.1 ≠ a := fun h ↦ ha (h ▸ r.2)
                simp [eqvIns, hne])
        have hbiU_eq : q.1.map (crossEmb a) ∪
            (Finset.univ.biUnion fun r : s ↦ (q.2 r).map (crossEmb r.1)) =
            Finset.univ.biUnion fun r : (insert a s : Finset (Fin h)) ↦
              (eqvIns q r).map (crossEmb r.1) := by
          ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
          constructor
          · rintro (he1 | ⟨r, her⟩)
            · refine ⟨⟨a, Finset.mem_insert_self a s⟩, ?_⟩; simpa [eqvIns] using he1
            · refine ⟨⟨r.1, Finset.mem_insert_of_mem r.2⟩, ?_⟩
              have hne : r.1 ≠ a := fun h ↦ ha (h ▸ r.2)
              simpa [eqvIns, hne] using her
          · rintro ⟨r, her⟩
            by_cases hr : r.1 = a
            · left
              have hr_eq : r = ⟨a, Finset.mem_insert_self a s⟩ := Subtype.ext hr
              rw [hr_eq] at her
              simpa [eqvIns] using her
            · right; refine ⟨⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩, ?_⟩
              simpa [eqvIns, hr] using her
        rw [← mul_assoc, hprod_eq, hbiU_eq]
    have hU := hS Finset.univ g
    let eqvU : (Fin h → Finset V₀) ≃ (↥(Finset.univ : Finset (Fin h)) → Finset V₀) :=
      ⟨fun N r ↦ N r.1, fun N r ↦ N ⟨r, Finset.mem_univ r⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let idxEqv : ↥(Finset.univ : Finset (Fin h)) ≃ Fin h :=
      ⟨Subtype.val, fun r ↦ ⟨r, Finset.mem_univ r⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show E_cross = Finset.univ.biUnion E_star from rfl, hU, ← eqvU.sum_comp]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    congr 1
    · exact Fintype.prod_equiv idxEqv _ _ fun _ ↦ rfl
    · congr 1; ext e; simp [eqvU]
  have hcond_split : BooleanFunction.pBiasedCondMeasure p (rawNotCol n k) B₀ ≤
      (1 - (1 - p) ^ #E_in) +
        ∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao *
          ∑ N : Fin h → Finset V₀,
            (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) * vecSpoils Ao N := by
    rw [BooleanFunction.pBiasedCondMeasure_def, BooleanFunction.pBiasedMeasure_def]
    have huniv_sum : (∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
        if A ∈ {A | A ∪ B₀ ∈ rawNotCol n k} then BooleanFunction.pBiasedWeight p A else 0) =
        ∑ A ∈ (E_in ∪ (E_cross ∪ E_out)).powerset,
          BooleanFunction.pBiasedLocalWeight p (E_in ∪ (E_cross ∪ E_out)) A *
            (if A ∪ B₀ ∈ rawNotCol n k then 1 else 0) := by
      rw [huniv_part, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← hpW_univ]; by_cases hA : A ∪ B₀ ∈ rawNotCol n k <;> simp [hA]
    rw [huniv_sum,
      sum_powerset_disjoint_union (Finset.disjoint_union_right.mpr ⟨hdisj_in_cross, hdisj_in_out⟩)]
    have hsplit_in := (Finset.add_sum_erase E_in.powerset
      (fun Ai ↦ BooleanFunction.pBiasedLocalWeight p E_in Ai *
        ∑ Aco ∈ (E_cross ∪ E_out).powerset,
          BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco *
            if (Ai ∪ Aco) ∪ B₀ ∈ rawNotCol n k then (1 : ℝ) else 0)
      (Finset.empty_mem_powerset E_in)).symm
    rw [hsplit_in]
    have hrest_le : ∑ Ai ∈ E_in.powerset.erase ∅,
        BooleanFunction.pBiasedLocalWeight p E_in Ai *
          (∑ Aco ∈ (E_cross ∪ E_out).powerset,
            BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco *
              if (Ai ∪ Aco) ∪ B₀ ∈ rawNotCol n k then (1 : ℝ) else 0) ≤
        1 - (1 - p) ^ #E_in := by
      have hco_le1 : ∀ Ai : Finset (BooleanFunction.GraphEdge (Fin n)),
          ∑ Aco ∈ (E_cross ∪ E_out).powerset,
            BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco *
              (if (Ai ∪ Aco) ∪ B₀ ∈ rawNotCol n k then (1 : ℝ) else 0) ≤ 1 := fun Ai ↦ by
        calc _ ≤ ∑ Aco ∈ (E_cross ∪ E_out).powerset,
              BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco * 1 :=
            Finset.sum_le_sum fun Aco _ ↦ mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num)
              (BooleanFunction.pBiasedLocalWeight_nonneg hp _ _)
          _ = 1 := BooleanFunction.pBiasedLocalExpect_const p (E_cross ∪ E_out) 1
      have hw0 : BooleanFunction.pBiasedLocalWeight p E_in ∅ = (1 - p) ^ #E_in := by
        simp [BooleanFunction.pBiasedLocalWeight_def]
      have htot1 : BooleanFunction.pBiasedLocalWeight p E_in ∅ +
          ∑ Ai ∈ E_in.powerset.erase ∅, BooleanFunction.pBiasedLocalWeight p E_in Ai = 1 := by
        have h := BooleanFunction.pBiasedLocalExpect_const p E_in 1
        simp only [BooleanFunction.pBiasedLocalExpect_def, mul_one] at h
        rwa [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset E_in)] at h
      calc _ ≤ ∑ Ai ∈ E_in.powerset.erase ∅, BooleanFunction.pBiasedLocalWeight p E_in Ai * 1 :=
            Finset.sum_le_sum fun Ai _ ↦ mul_le_mul_of_nonneg_left (hco_le1 Ai)
              (BooleanFunction.pBiasedLocalWeight_nonneg hp _ _)
        _ = 1 - (1 - p) ^ #E_in := by simp only [mul_one]; linarith
    have hempty_le : BooleanFunction.pBiasedLocalWeight p E_in ∅ *
        (∑ Aco ∈ (E_cross ∪ E_out).powerset,
          BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco *
            if (∅ ∪ Aco) ∪ B₀ ∈ rawNotCol n k then (1 : ℝ) else 0) ≤
        ∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao *
          ∑ N : Fin h → Finset V₀,
            (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) * vecSpoils Ao N := by
      have hw0_le1 : BooleanFunction.pBiasedLocalWeight p E_in ∅ ≤ 1 := by
        rw [BooleanFunction.pBiasedLocalWeight_def]
        simpa using pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self 1 hp.1)
      have hnn_sum : 0 ≤ ∑ Aco ∈ (E_cross ∪ E_out).powerset,
          BooleanFunction.pBiasedLocalWeight p (E_cross ∪ E_out) Aco *
            if (∅ ∪ Aco) ∪ B₀ ∈ rawNotCol n k then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (BooleanFunction.pBiasedLocalWeight_nonneg hp _ _)
          (by split_ifs <;> norm_num)
      refine (mul_le_of_le_one_left hnn_sum hw0_le1).trans ?_
      rw [E_cross.union_comm E_out, sum_powerset_disjoint_union hdisj_cross_out.symm]
      refine Finset.sum_le_sum fun Ao hAo ↦ mul_le_mul_of_nonneg_left ?_
        (BooleanFunction.pBiasedLocalWeight_nonneg hp _ _)
      rw [hcross_sum]
      refine Finset.sum_le_sum fun N _ ↦ mul_le_mul_of_nonneg_left ?_
        (Finset.prod_nonneg fun r _ ↦ BooleanFunction.pBiasedWeight_nonneg hp _)
      dsimp only [vecSpoils]
      by_cases h1 : (∅ ∪ (Ao ∪ Finset.univ.biUnion fun r ↦ (N r).map (crossEmb r))) ∪ B₀ ∈
          rawNotCol n k
      · by_cases h2 : ∃ χ : V₀ → Fin k,
            (∀ u v, (graphOfEdges Ao).Adj u.1 v.1 → χ u ≠ χ v) ∧
              ∀ r : Fin h, ∀ v ∈ N r, χ v ≠ γc (eH r).1
        · exfalso
          obtain ⟨χ, hχ_adj, hχ_cr⟩ := h2
          apply h1
          let col : Fin n → Fin k := fun u ↦ if hu : u ∈ V₀ then χ ⟨u, hu⟩ else γc u
          refine ⟨_root_.SimpleGraph.Coloring.mk col ?_⟩
          intro u v hadj
          have hmem_e : s(u, v) ∈ (graphOfEdges
              ((∅ ∪ (Ao ∪ Finset.univ.biUnion fun r ↦ (N r).map (crossEmb r))) ∪ B₀)).edgeSet :=
            hadj
          rw [edgeSet_graphOfEdges] at hmem_e
          obtain ⟨e₀, he₀_mem, he₀_val⟩ := hmem_e
          rw [Finset.empty_union, Finset.mem_coe, Finset.mem_union, Finset.mem_union] at he₀_mem
          rcases he₀_mem with (heAo | heCr) | heB₀
          · have he_out : e₀ ∈ E_out := Finset.mem_powerset.mp hAo heAo
            have hu0 : u ∈ V₀ := (BooleanFunction.mem_cliqueEdges_iff.mp he_out) u
              (he₀_val ▸ Sym2.mem_mk_left u v)
            have hv0 : v ∈ V₀ := (BooleanFunction.mem_cliqueEdges_iff.mp he_out) v
              (he₀_val ▸ Sym2.mem_mk_right u v)
            simp only [col, hu0, hv0, ↓reduceDIte]
            exact hχ_adj ⟨u, hu0⟩ ⟨v, hv0⟩ (by
              change s(u, v) ∈ (graphOfEdges Ao).edgeSet
              rw [edgeSet_graphOfEdges]; exact ⟨e₀, heAo, he₀_val⟩)
          · obtain ⟨r, _, her⟩ := Finset.mem_biUnion.mp heCr
            obtain ⟨v₀, hv₀N, rfl⟩ := Finset.mem_map.mp her
            have hr_not0 : (eH r).1 ∉ V₀ := fun h0 ↦ (Finset.mem_sdiff.mp h0).2 (eH r).2
            rcases Sym2.eq_iff.mp he₀_val with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [col, hr_not0, v₀.2, ↓reduceDIte]
              exact (hχ_cr r v₀ hv₀N).symm
            · simp only [col, v₀.2, hr_not0, ↓reduceDIte]
              exact hχ_cr r v₀ hv₀N
          · have he_in : e₀ ∈ E_in := hB₀_in heB₀
            have hu_not0 : u ∉ V₀ := fun h0 ↦ (Finset.mem_sdiff.mp h0).2
              ((BooleanFunction.mem_cliqueEdges_iff.mp he_in) u (he₀_val ▸ Sym2.mem_mk_left u v))
            have hv_not0 : v ∉ V₀ := fun h0 ↦ (Finset.mem_sdiff.mp h0).2
              ((BooleanFunction.mem_cliqueEdges_iff.mp he_in) v (he₀_val ▸ Sym2.mem_mk_right u v))
            simp only [col, hu_not0, hv_not0, ↓reduceDIte]
            exact γc.valid (by
              change s(u, v) ∈ (graphOfEdges B₀).edgeSet
              rw [edgeSet_graphOfEdges]; exact ⟨e₀, heB₀, he₀_val⟩)
        · split_ifs; norm_num
      · split_ifs <;> norm_num
    linarith
  have h1_ein : 1 - (1 - p) ^ #E_in ≤ (h.choose 2 : ℝ) * p := by
    have hcard_in : #E_in = h.choose 2 := BooleanFunction.card_cliqueEdges V_H
    rw [hcard_in]
    linarith [one_sub_pow_ge_one_sub_mul hp.1 hp.2 (h.choose 2)]
  have hDm' : D ≤ Fintype.card V₀ := by rwa [hm₀_card]
  have hmulti_Ao : ∀ Ao ∈ E_out.powerset,
      (∑ N : Fin h → Finset V₀,
        (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) * vecSpoils Ao N) ≤
      (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (m₀ : ℝ)) +
        (((m₀ : ℝ) ^ (h * D)))⁻¹ *
          ∑ W : Fin h → Fin D → V₀, vecSpoils Ao (fun r ↦ Finset.univ.image (W r)) := by
    intro Ao _
    have hm := multi_coord_subset_to_tuple hD1 hDm' hp h (Ψ := vecSpoils Ao)
      (fun _ ↦ by dsimp [vecSpoils]; split_ifs <;> norm_num)
      (fun _ ↦ by dsimp [vecSpoils]; split_ifs <;> norm_num)
      (fun N₁ N₂ hN ↦ by
        dsimp only [vecSpoils]
        by_cases h2 : ∃ χ : V₀ → Fin k,
            (∀ u v, (graphOfEdges Ao).Adj u.1 v.1 → χ u ≠ χ v) ∧
              ∀ r : Fin h, ∀ v ∈ N₂ r, χ v ≠ γc (eH r).1
        · obtain ⟨χ, hχ1, hχ2⟩ := h2
          have h1 : ∃ χ' : V₀ → Fin k,
              (∀ u v, (graphOfEdges Ao).Adj u.1 v.1 → χ' u ≠ χ' v) ∧
                ∀ r : Fin h, ∀ v ∈ N₁ r, χ' v ≠ γc (eH r).1 :=
            ⟨χ, hχ1, fun r v hv ↦ hχ2 r v (hN r hv)⟩
          split_ifs <;> norm_num
        · split_ifs <;> norm_num)
    rwa [hm₀_card] at hm
  have hsum_Ao_1 : ∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao = 1 := by
    simpa [BooleanFunction.pBiasedLocalExpect_def] using
      BooleanFunction.pBiasedLocalExpect_const p E_out 1
  let wEquiv : (Fin h → Fin D → V₀) ≃ (Fin (h * D) → V₀) :=
    { toFun := fun W idx ↦ W (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun w r t ↦ w (finProdFinEquiv (r, t))
      left_inv := fun W ↦ funext fun r ↦ funext fun t ↦ by
        dsimp only; rw [finProdFinEquiv.symm_apply_apply]
      right_inv := fun w ↦ funext fun idx ↦ congrArg w (finProdFinEquiv.apply_symm_apply idx) }
  have hreassemble :
      (∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao *
        ∑ W : Fin h → Fin D → V₀, vecSpoils Ao (fun r ↦ Finset.univ.image (W r))) =
      ∑ w : Fin (h * D) → V₀,
        BooleanFunction.pBiasedMeasure p {A | Spoils V₀ cList (h * D) le_rfl A w} := by
    rw [Finset.sum_congr rfl fun Ao _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm, ← wEquiv.sum_comp]
    refine Finset.sum_congr rfl fun W _ ↦ ?_
    have hcompl_part : E_out ∪ E_outᶜ = Finset.univ := Finset.union_compl E_out
    have hsum_c1 : ∑ Ar ∈ E_outᶜ.powerset, BooleanFunction.pBiasedLocalWeight p E_outᶜ Ar = 1 := by
      simpa [BooleanFunction.pBiasedLocalExpect_def] using
        BooleanFunction.pBiasedLocalExpect_const p E_outᶜ 1
    rw [BooleanFunction.pBiasedMeasure_def]
    have hrhs : (∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
        if A ∈ {A | Spoils V₀ cList (h * D) le_rfl A (wEquiv W)} then
          BooleanFunction.pBiasedWeight p A else 0) =
        ∑ A ∈ (E_out ∪ E_outᶜ).powerset,
          BooleanFunction.pBiasedLocalWeight p (E_out ∪ E_outᶜ) A *
            if Spoils V₀ cList (h * D) le_rfl A (wEquiv W) then (1 : ℝ) else 0 := by
      rw [hcompl_part, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [← hpW_univ]
      by_cases hS : Spoils V₀ cList (h * D) le_rfl A (wEquiv W) <;> simp [hS]
    rw [hrhs, sum_powerset_disjoint_union disjoint_compl_right]
    refine Finset.sum_congr rfl fun Ao _ ↦ ?_
    have hiff : ∀ Ar ∈ E_outᶜ.powerset,
        (if Spoils V₀ cList (h * D) le_rfl (Ao ∪ Ar) (wEquiv W) then (1 : ℝ) else 0) =
          vecSpoils Ao (fun r ↦ Finset.univ.image (W r)) := by
      intro Ar hAr
      have hadj_eq : ∀ x y : V₀,
          (graphOfEdges (Ao ∪ Ar)).Adj x.1 y.1 ↔ (graphOfEdges Ao).Adj x.1 y.1 := fun x y ↦ by
        change s(x.1, y.1) ∈ (graphOfEdges (Ao ∪ Ar)).edgeSet ↔
          s(x.1, y.1) ∈ (graphOfEdges Ao).edgeSet
        rw [edgeSet_graphOfEdges, edgeSet_graphOfEdges]
        refine ⟨fun ⟨e, he, hval⟩ ↦ ⟨e, (Finset.mem_union.mp he).resolve_right fun heAr ↦ ?_,
          hval⟩, fun ⟨e, he, hval⟩ ↦ ⟨e, Finset.mem_union_left _ he, hval⟩⟩
        have he_out : e ∈ E_out := BooleanFunction.mem_cliqueEdges_iff.mpr fun z hz ↦ by
          rw [hval] at hz
          rcases Sym2.mem_iff.mp hz with rfl | rfl <;> [exact x.2; exact y.2]
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hAr heAr)) he_out
      have hsp_iff : Spoils V₀ cList (h * D) le_rfl (Ao ∪ Ar) (wEquiv W) ↔
          ¬ ∃ χ : V₀ → Fin k,
            (∀ x y : V₀, (graphOfEdges Ao).Adj x.1 y.1 → χ x ≠ χ y) ∧
              ∀ r : Fin h, ∀ v ∈ Finset.univ.image (W r), χ v ≠ γc (eH r).1 := by
        unfold Spoils
        refine not_congr (exists_congr fun χ ↦ and_congr
          (forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_left (hadj_eq x y)) ?_)
        constructor
        · intro hj r v hv
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
          have hj' := hj (finProdFinEquiv (r, t))
          have hw_rt : wEquiv W (finProdFinEquiv (r, t)) = W r t :=
            congrFun (congrFun (wEquiv.left_inv W) r) t
          have hc_rt : cList (finProdFinEquiv (r, t)) = γc (eH r).1 := by
            dsimp [cList]; rw [finProdFinEquiv.symm_apply_apply]
          rwa [hw_rt, hc_rt] at hj'
        · intro hr j
          exact hr (finProdFinEquiv.symm j).1 _
            (Finset.mem_image_of_mem _ (Finset.mem_univ (finProdFinEquiv.symm j).2))
      dsimp only [vecSpoils]
      exact ite_congr (propext hsp_iff) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Finset.sum_congr rfl fun Ar hAr ↦ by rw [hiff Ar hAr], ← Finset.sum_mul, hsum_c1, one_mul]
  have hsum_bound :
      (∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao *
        ∑ N : Fin h → Finset V₀,
          (∏ r : Fin h, BooleanFunction.pBiasedWeight p (N r)) * vecSpoils Ao N) ≤
      (h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (m₀ : ℝ)) +
        (((m₀ : ℝ) ^ (h * D)))⁻¹ *
          ∑ w : Fin (h * D) → V₀,
            BooleanFunction.pBiasedMeasure p {A | Spoils V₀ cList (h * D) le_rfl A w} := by
    calc _ ≤ ∑ Ao ∈ E_out.powerset, BooleanFunction.pBiasedLocalWeight p E_out Ao *
            ((h : ℝ) * (((m₀ : ℝ) * p) / (D : ℝ) + (D ^ 2 : ℝ) / (m₀ : ℝ)) +
              (((m₀ : ℝ) ^ (h * D)))⁻¹ *
                ∑ W : Fin h → Fin D → V₀, vecSpoils Ao (fun r ↦ Finset.univ.image (W r))) :=
          Finset.sum_le_sum fun Ao hAo ↦
            mul_le_mul_of_nonneg_left (hmulti_Ao Ao hAo)
              (BooleanFunction.pBiasedLocalWeight_nonneg hp _ _)
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_Ao_1, one_mul]
          congr 1
          simp_rw [← mul_assoc, mul_comm _ (((m₀ : ℝ) ^ (h * D)))⁻¹, mul_assoc, ← Finset.mul_sum]
          rw [hreassemble]
  linarith

/-! ### 4. Backward List-Coloring-to-Random-Edges Induction (AF99 Lemma 3.2) -/

/-- Edge density obtained after `r` independent sprinkling rounds of bias `q'` starting from `p`. -/
def iterProb (p q' : ℝ) : ℕ → ℝ
  | 0 => p
  | r + 1 => 1 - (1 - iterProb p q' r) * (1 - q')

/-- `iterProb p q' r` remains in `[0, 1]` and satisfies `p ≤ iterProb p q' r ≤ p + r * q'`. -/
lemma iterProb_bounds {p q' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq' : q' ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    iterProb p q' r ∈ Set.Icc (0 : ℝ) 1 ∧
      p ≤ iterProb p q' r ∧ iterProb p q' r ≤ p + (r : ℝ) * q' := by
  induction r with
  | zero => simp [iterProb, hp.1, hp.2]
  | succ j ih =>
    rcases ih with ⟨⟨hj0, hj1⟩, hple, hj_ub⟩
    have hprod_le1 : (1 - iterProb p q' j) * (1 - q') ≤ 1 :=
      (mul_le_of_le_one_right (sub_nonneg.mpr hj1) (sub_le_self 1 hq'.1)).trans
        (sub_le_self 1 hj0)
    have hprod_nn : 0 ≤ (1 - iterProb p q' j) * (1 - q') :=
      mul_nonneg (sub_nonneg.mpr hj1) (sub_nonneg.mpr hq'.2)
    refine ⟨⟨by dsimp [iterProb]; linarith, by dsimp [iterProb]; linarith⟩, ?_, ?_⟩
    · dsimp [iterProb]
      have : (1 - iterProb p q' j) * (1 - q') ≤ 1 - iterProb p q' j :=
        mul_le_of_le_one_right (sub_nonneg.mpr hj1) (sub_le_self 1 hq'.1)
      linarith
    · dsimp [iterProb]; push_cast
      nlinarith [hq'.1, hj0]

private lemma step_spoils_sprinkle {n k M : ℕ} {V₀ : Finset (Fin n)} (hV₀ : 1 ≤ #V₀)
    (cList : Fin M → Fin k) {η₁ q' : ℝ} (hη₁ : 0 < η₁) (hq' : q' ∈ Set.Icc (0 : ℝ) 1)
    (hpow_le : ∀ u : ℕ, η₁ * (#V₀ : ℝ) ≤ (u : ℝ) → (1 - q') ^ (u.choose 2) ≤ η₁)
    {i : ℕ} (hi : i + 1 ≤ M) (A : Finset (BooleanFunction.GraphEdge (Fin n)))
    (w : Fin i → V₀) [∀ x : V₀, Decidable (Spoils V₀ cList (i + 1) hi A (Fin.snoc w x))] :
    ((#V₀ : ℝ))⁻¹ *
          (∑ x : V₀, if Spoils V₀ cList (i + 1) hi A (Fin.snoc w x) then (1 : ℝ) else 0) -
        η₁ ≤
      BooleanFunction.pBiasedMeasure q'
        {A' | Spoils V₀ cList i (Nat.le_of_succ_le hi) (A ∪ A') w} := by
  classical
  set m₀ := #V₀
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr hV₀
  by_cases hsp : Spoils V₀ cList i (Nat.le_of_succ_le hi) A w
  · have huniv : {A' | Spoils V₀ cList i (Nat.le_of_succ_le hi) (A ∪ A') w} = Set.univ := by
      ext A'; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro ⟨χ, hχ1, hχ2⟩
      exact hsp ⟨χ, fun x y hadj ↦ hχ1 x y (graphOfEdges_mono Finset.subset_union_left hadj), hχ2⟩
    rw [huniv, BooleanFunction.pBiasedMeasure_univ]
    have hsum_le : (∑ x : V₀,
        if Spoils V₀ cList (i + 1) hi A (Fin.snoc w x) then (1 : ℝ) else 0) ≤ (m₀ : ℝ) := by
      calc _ ≤ ∑ _x : V₀, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (m₀ : ℝ) := by simp [m₀]
    have havg1 : (m₀ : ℝ)⁻¹ * (∑ x : V₀,
        if Spoils V₀ cList (i + 1) hi A (Fin.snoc w x) then (1 : ℝ) else 0) ≤ 1 := by
      rw [inv_mul_le_iff₀ hm₀_pos, mul_one]; exact hsum_le
    linarith
  · let U : Finset V₀ :=
      Finset.univ.filter fun x : V₀ ↦ Spoils V₀ cList (i + 1) hi A (Fin.snoc w x)
    have hsum_U : (∑ x : V₀,
        if Spoils V₀ cList (i + 1) hi A (Fin.snoc w x) then (1 : ℝ) else 0) = (#U : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_U]
    rcases lt_or_ge (#U : ℝ) (η₁ * (m₀ : ℝ)) with hsmall | hlarge
    · have hneg : (m₀ : ℝ)⁻¹ * (#U : ℝ) - η₁ < 0 := by
        have : (m₀ : ℝ)⁻¹ * (#U : ℝ) < η₁ := by
          rw [inv_mul_lt_iff₀ hm₀_pos, mul_comm]; exact hsmall
        linarith
      exact hneg.le.trans (BooleanFunction.pBiasedMeasure_nonneg hq' _)
    · let U_fin : Finset (Fin n) := U.map ⟨Subtype.val, Subtype.val_injective⟩
      have hhit_sub : BooleanFunction.hittingFamily (BooleanFunction.cliqueEdges U_fin) ⊆
          {A' | Spoils V₀ cList i (Nat.le_of_succ_le hi) (A ∪ A') w} := by
        intro A' ⟨e, he_cl, heA'⟩ ⟨χ, hχ_adj, hχ_w⟩
        have hforced : ∀ x ∈ U, χ x = cList ⟨i, hi⟩ := by
          intro x hxU
          by_contra hne_c
          apply (Finset.mem_filter.mp hxU).2
          refine ⟨χ, fun a b hadj ↦ hχ_adj a b (graphOfEdges_mono Finset.subset_union_left hadj),
            fun j ↦ ?_⟩
          refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simpa [Fin.snoc_last] using hne_c
          · simpa [Fin.snoc_castSucc] using hχ_w j₀
        rcases e with ⟨z, hz⟩
        induction z using Sym2.ind with | _ u v =>
        have hu_mem := (BooleanFunction.mem_cliqueEdges_iff.mp he_cl) u (Sym2.mem_mk_left u v)
        have hv_mem := (BooleanFunction.mem_cliqueEdges_iff.mp he_cl) v (Sym2.mem_mk_right u v)
        obtain ⟨x, hxU, rfl⟩ := Finset.mem_map.mp hu_mem
        obtain ⟨y, hyU, rfl⟩ := Finset.mem_map.mp hv_mem
        have hadj : (graphOfEdges (A ∪ A')).Adj x.1 y.1 := by
          change s(x.1, y.1) ∈ (graphOfEdges (A ∪ A')).edgeSet
          rw [edgeSet_graphOfEdges]
          exact ⟨⟨s(x.1, y.1), hz⟩, Finset.mem_union_right _ heA', rfl⟩
        exact hχ_adj x y hadj ((hforced x hxU).trans (hforced y hyU).symm)
      have hmeas_ge := (BooleanFunction.pBiasedMeasure_hittingFamily q'
        (BooleanFunction.cliqueEdges U_fin)).symm.trans_le
        (BooleanFunction.pBiasedMeasure_mono hq' hhit_sub)
      rw [BooleanFunction.card_cliqueEdges, Finset.card_map] at hmeas_ge
      have hU_le_m₀ : (#U : ℝ) ≤ (m₀ : ℝ) := by
        have hnat : #U ≤ m₀ := (Finset.card_le_univ U).trans_eq (Fintype.card_coe V₀)
        exact_mod_cast hnat
      have hfrac1 : (m₀ : ℝ)⁻¹ * (#U : ℝ) ≤ 1 := by
        rw [inv_mul_le_iff₀ hm₀_pos, mul_one]; exact hU_le_m₀
      linarith [hpow_le #U hlarge]

/-- Iterates the single-step list-to-sprinkling reduction `M` times, converting average list
spoiling on `V₀` into `pBiasedMeasure (iterProb p q' M) (rawNotCol n k)`. -/
lemma iter_spoils_sprinkle {n k M : ℕ} {V₀ : Finset (Fin n)} (hV₀ : 1 ≤ #V₀)
    (cList : Fin M → Fin k) {p η₁ q' : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hη₁ : 0 < η₁) (hq' : q' ∈ Set.Icc (0 : ℝ) 1)
    (hpow_le : ∀ u : ℕ, η₁ * (#V₀ : ℝ) ≤ (u : ℝ) → (1 - q') ^ (u.choose 2) ≤ η₁) :
    (((#V₀ : ℝ) ^ M))⁻¹ *
        (∑ w : Fin M → V₀, BooleanFunction.pBiasedMeasure p {A | Spoils V₀ cList M le_rfl A w}) -
      (M : ℝ) * η₁ ≤
      BooleanFunction.pBiasedMeasure (iterProb p q' M) (rawNotCol n k) := by
  classical
  set m₀ := #V₀
  have hm₀_pos : 0 < (m₀ : ℝ) := Nat.cast_pos.mpr hV₀
  have hm₀_card : Fintype.card V₀ = m₀ := Fintype.card_coe V₀
  have hind : ∀ r ≤ M,
      (((m₀ : ℝ) ^ M))⁻¹ *
          (∑ w : Fin M → V₀,
            BooleanFunction.pBiasedMeasure p {A | Spoils V₀ cList M le_rfl A w}) -
        (r : ℝ) * η₁ ≤
      (((m₀ : ℝ) ^ (M - r)))⁻¹ *
        ∑ w : Fin (M - r) → V₀,
          BooleanFunction.pBiasedMeasure (iterProb p q' r)
            {A | Spoils V₀ cList (M - r) (Nat.sub_le M r) A w} := by
    intro r
    induction r with
    | zero => intro _; dsimp only [iterProb]; simp
    | succ j ih =>
      intro hjM
      set i := M - (j + 1)
      have hMr : M - j = i + 1 := by omega
      have hi_succ : i + 1 ≤ M := by omega
      have hprev := ih (Nat.le_of_succ_le hjM)
      let snocEqv : V₀ × (Fin i → V₀) ≃ (Fin (i + 1) → V₀) :=
        { toFun := fun q ↦ Fin.snoc (α := fun _ ↦ V₀) q.2 q.1
          invFun := fun w' ↦ (w' (Fin.last i), Fin.init w')
          left_inv := fun q ↦ Prod.ext
            (Fin.snoc_last (α := fun _ ↦ V₀) q.1 q.2)
            (funext fun r ↦ Fin.snoc_castSucc (α := fun _ ↦ V₀) q.1 q.2 r)
          right_inv := fun w' ↦ Fin.snoc_init_self w' }
      have hrew_prev : (((m₀ : ℝ) ^ (M - j)))⁻¹ *
          (∑ w' : Fin (M - j) → V₀,
            BooleanFunction.pBiasedMeasure (iterProb p q' j)
              {A | Spoils V₀ cList (M - j) (Nat.sub_le M j) A w'}) =
          (((m₀ : ℝ) ^ i))⁻¹ * ∑ w : Fin i → V₀,
            ((m₀ : ℝ))⁻¹ * ∑ x : V₀,
              BooleanFunction.pBiasedMeasure (iterProb p q' j)
                {A | Spoils V₀ cList (i + 1) hi_succ A
                  (Fin.snoc (α := fun _ ↦ V₀) w x)} := by
        have hgen : ∀ (mj : ℕ) (hmj : mj ≤ M), mj = i + 1 →
            (((m₀ : ℝ) ^ mj))⁻¹ *
              (∑ w' : Fin mj → V₀,
                BooleanFunction.pBiasedMeasure (iterProb p q' j)
                  {A | Spoils V₀ cList mj hmj A w'}) =
            (((m₀ : ℝ) ^ i))⁻¹ * ∑ w : Fin i → V₀,
              ((m₀ : ℝ))⁻¹ * ∑ x : V₀,
                BooleanFunction.pBiasedMeasure (iterProb p q' j)
                  {A | Spoils V₀ cList (i + 1) hi_succ A
                    (Fin.snoc (α := fun _ ↦ V₀) w x)} := by
          rintro _ hmj rfl
          rw [← snocEqv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, pow_succ, mul_inv,
            mul_assoc, Finset.mul_sum (s := Finset.univ) (a := ((m₀ : ℝ))⁻¹)]
          rfl
        exact hgen (M - j) (Nat.sub_le M j) hMr
      have hpj_Icc : iterProb p q' j ∈ Set.Icc (0 : ℝ) 1 := (iterProb_bounds hp hq' j).1
      have hstep_w : ∀ w : Fin i → V₀,
          ((m₀ : ℝ))⁻¹ * (∑ x : V₀,
            BooleanFunction.pBiasedMeasure (iterProb p q' j)
              {A | Spoils V₀ cList (i + 1) hi_succ A
                (Fin.snoc (α := fun _ ↦ V₀) w x)}) - η₁ ≤
          BooleanFunction.pBiasedMeasure (iterProb p q' (j + 1))
            {A | Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) A w} := by
        intro w
        simp_rw [BooleanFunction.pBiasedMeasure_def (iterProb p q' j)]
        rw [Finset.sum_comm]
        have hite_mul : ∀ A : Finset (BooleanFunction.GraphEdge (Fin n)),
            (∑ x : V₀,
              if A ∈ {A | Spoils V₀ cList (i + 1) hi_succ A (Fin.snoc (α := fun _ ↦ V₀) w x)} then
                BooleanFunction.pBiasedWeight (iterProb p q' j) A else 0) =
            BooleanFunction.pBiasedWeight (iterProb p q' j) A *
              ∑ x : V₀,
                if Spoils V₀ cList (i + 1) hi_succ A (Fin.snoc (α := fun _ ↦ V₀) w x) then
                  (1 : ℝ) else 0 :=
          fun A ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ ↦ by
              by_cases h : Spoils V₀ cList (i + 1) hi_succ A (Fin.snoc (α := fun _ ↦ V₀) w x) <;>
                simp [h]
        simp_rw [hite_mul]
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc, mul_comm (m₀ : ℝ)⁻¹, mul_assoc]
        have hw1 : (∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
            BooleanFunction.pBiasedWeight (iterProb p q' j) A) = 1 :=
          BooleanFunction.sum_pBiasedWeight_eq_one _
        have hsub_sum :
            (∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
              BooleanFunction.pBiasedWeight (iterProb p q' j) A *
                ((m₀ : ℝ)⁻¹ * ∑ x : V₀,
                  if Spoils V₀ cList (i + 1) hi_succ A (Fin.snoc w x) then
                    (1 : ℝ) else 0)) - η₁ =
            ∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
              BooleanFunction.pBiasedWeight (iterProb p q' j) A *
                (((m₀ : ℝ)⁻¹ * ∑ x : V₀,
                  if Spoils V₀ cList (i + 1) hi_succ A (Fin.snoc w x) then
                    (1 : ℝ) else 0) - η₁) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
        rw [hsub_sum]
        calc _ ≤ ∑ A : Finset (BooleanFunction.GraphEdge (Fin n)),
              BooleanFunction.pBiasedWeight (iterProb p q' j) A *
                BooleanFunction.pBiasedMeasure q'
                  {A' | Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) (A ∪ A') w} :=
            Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
              (step_spoils_sprinkle hV₀ cList hη₁ hq' hpow_le hi_succ A w)
              (BooleanFunction.pBiasedWeight_nonneg hpj_Icc A)
          _ = BooleanFunction.pBiasedMeasure (iterProb p q' (j + 1))
                {A | Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) A w} := by
            have hid := pBiasedMeasure_union_indep (iterProb p q' j) q'
              {A | Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) A w}
            dsimp only [iterProb]
            rw [← hid]
            refine Finset.sum_congr rfl fun A _ ↦ congrArg _ ?_
            rw [BooleanFunction.pBiasedMeasure_def]
            exact Finset.sum_congr rfl fun A' _ ↦ by
              by_cases h : Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) (A ∪ A') w <;> simp [h]
      have hcard_wi : (Fintype.card (Fin i → V₀) : ℝ) = (m₀ : ℝ) ^ i := by
        simp [Fintype.card_pi, hm₀_card]
      have havg_step :
          (((m₀ : ℝ) ^ i))⁻¹ * (∑ w : Fin i → V₀,
            ((m₀ : ℝ))⁻¹ * ∑ x : V₀,
              BooleanFunction.pBiasedMeasure (iterProb p q' j)
                {A | Spoils V₀ cList (i + 1) hi_succ A
                  (Fin.snoc (α := fun _ ↦ V₀) w x)}) - η₁ ≤
          (((m₀ : ℝ) ^ i))⁻¹ * ∑ w : Fin i → V₀,
            BooleanFunction.pBiasedMeasure (iterProb p q' (j + 1))
              {A | Spoils V₀ cList i (Nat.le_of_succ_le hi_succ) A w} := by
        have h1 : (((m₀ : ℝ) ^ i))⁻¹ * (∑ w : Fin i → V₀,
            (((m₀ : ℝ))⁻¹ * ∑ x : V₀,
              BooleanFunction.pBiasedMeasure (iterProb p q' j)
                {A | Spoils V₀ cList (i + 1) hi_succ A
                  (Fin.snoc (α := fun _ ↦ V₀) w x)} - η₁)) =
            (((m₀ : ℝ) ^ i))⁻¹ * (∑ w : Fin i → V₀,
              ((m₀ : ℝ))⁻¹ * ∑ x : V₀,
                BooleanFunction.pBiasedMeasure (iterProb p q' j)
                  {A | Spoils V₀ cList (i + 1) hi_succ A
                    (Fin.snoc (α := fun _ ↦ V₀) w x)}) - η₁ := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_wi,
            mul_sub, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hm₀_pos.ne'), one_mul]
        rw [← h1]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ ↦ hstep_w w) (by positivity)
      rw [hrew_prev] at hprev
      push_cast
      linarith
  have hM := hind M le_rfl
  have hMM_empty : IsEmpty (Fin (M - M)) := ⟨fun j ↦ Nat.not_lt_zero j.1 (by have := j.2; omega)⟩
  have huniq : Unique (Fin (M - M) → V₀) := inferInstance
  have hsum0 : (∑ w : Fin (M - M) → V₀,
      BooleanFunction.pBiasedMeasure (iterProb p q' M)
        {A | Spoils V₀ cList (M - M) (Nat.sub_le M M) A w}) =
      BooleanFunction.pBiasedMeasure (iterProb p q' M)
        {A | Spoils V₀ cList (M - M) (Nat.sub_le M M) A default} :=
    Fintype.sum_unique _
  rw [hsum0] at hM
  simp only [Nat.sub_self, pow_zero, inv_one, one_mul] at hM
  refine hM.trans (BooleanFunction.pBiasedMeasure_mono (iterProb_bounds hp hq' M).1 ?_)
  intro A hsp ⟨C⟩
  exact hsp ⟨fun x ↦ C x.1, fun x y hadj ↦ C.valid hadj, fun j ↦ False.elim (hMM_empty.false j)⟩

end ListSprinkling

end PaperLib.SimpleGraph

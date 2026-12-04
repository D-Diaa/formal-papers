module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.NiceTreeDecomp
public import PaperLib.Combinatorics.GraphMinor.TTree
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Disjoint-Union and Partition Treewidth, 2/3-Balanced Separation Triples, and Isoperimetry

This module develops (under standard Lean axioms) treewidth bounds under disjoint sums and
component-respecting vertex partitions, three-way $\frac{2}{3}$-balanced separation triples from
treewidth, and vertex- and edge-isoperimetric upper bounds bridging `GraphMinor`,
`Digraph.Isoperimetry`, and `ExpanderRouting`:

1. **Disjoint-union and partition treewidth bounds**:
   - `SimpleGraph.IsTreeDecomposition.sum` and `SimpleGraph.IsTreeDecompositionOfWidthLe.sum` join
     tree decompositions of `G₁` and `G₂` via `SimpleGraph.attachTree` over arbitrary chosen
     roots, yielding `SimpleGraph.HasTreewidthLe.sum` and `SimpleGraph.treewidth_sum_le`
     (complementing `SimpleGraph.hasTreewidthLe_sum_iff` and `SimpleGraph.treewidth_sum` from
     `PaperLib.Combinatorics.GraphMinor.TTree`).
   - `SimpleGraph.HasTreewidthLe.of_partition`, `SimpleGraph.treewidth_le_sup_of_partition`, and
     `SimpleGraph.treewidth_eq_sup_of_partition` recover treewidth bounds on `G` from a finite
     edge-respecting vertex partition `c : V → ι` (including empty `ι` or `V`).
2. **Three-way $\frac{2}{3}$-balanced separation triples**:
   - `SimpleGraph.IsWeightedBalancedSeparator.exists_isSeparationTriple_two_thirds` and
     `SimpleGraph.exists_isSeparationTriple_two_thirds_le_treewidth_add_one` convert a
     $\frac{1}{2}$-weighted balanced vertex separator of size at most `G.treewidth + 1` into a
     separation triple `(A, X, B)` with `|A|, |B| ≤ 2|V|/3`.
3. **Vertex- and edge-isoperimetric bounds from treewidth and `ExpanderRouting` bridge**:
   - `SimpleGraph.ncard_extBoundarySet_le_outCutArcCount`,
     `SimpleGraph.vertexIsoperimetric_le_edgeIsoperimetric`,
     `SimpleGraph.card_edgeBoundaryFinset_eq_outCutArcCount`, and
     `SimpleGraph.isEdgeExpander_iff_le_edgeIsoperimetric`.
   - `SimpleGraph.IsWeightedBalancedSeparator.vertexIsoperimetric_le_four_mul_div`,
     `SimpleGraph.vertexIsoperimetric_le_four_mul_treewidth_add_one_div`,
     `SimpleGraph.edgeIsoperimetric_le_maxDegree_mul_four_treewidth_add_one_div`,
     `SimpleGraph.isoperimetric_treewidth_chain`, and the expander-treewidth lower bounds
     `SimpleGraph.IsEdgeExpander.le_maxDegree_mul_four_treewidth_add_one_div` and
     `SimpleGraph.IsEdgeExpander.card_mul_le_four_mul_maxDegree_mul_treewidth_add_one`.
4. **Concrete nontrivial witnesses**:
   - Positive and negative witnesses on `Fin 2 ⊕ Fin 3`, `pathGraph 4`, `completeGraph (Fin 3)`,
     and `completeGraph (Fin 4)`, including sharpness of the $\frac{2}{3}$-separation bound
     against literal $|V|/3$ lower bounds.

## Main declarations

* `SimpleGraph.IsTreeDecomposition.sum`, `SimpleGraph.IsTreeDecompositionOfWidthLe.sum`,
  `SimpleGraph.HasTreewidthLe.sum`, `SimpleGraph.treewidth_sum_le`
* `SimpleGraph.HasTreewidthLe.of_partition`, `SimpleGraph.treewidth_le_sup_of_partition`,
  `SimpleGraph.treewidth_eq_sup_of_partition`
* `SimpleGraph.IsWeightedBalancedSeparator.exists_isSeparationTriple_two_thirds`,
  `SimpleGraph.exists_isSeparationTriple_two_thirds_le_treewidth_add_one`
* `SimpleGraph.ncard_extBoundarySet_le_outCutArcCount`,
  `SimpleGraph.vertexIsoperimetric_le_edgeIsoperimetric`,
  `SimpleGraph.card_edgeBoundaryFinset_eq_outCutArcCount`,
  `SimpleGraph.isEdgeExpander_iff_le_edgeIsoperimetric`
* `SimpleGraph.IsWeightedBalancedSeparator.vertexIsoperimetric_le_four_mul_div`,
  `SimpleGraph.vertexIsoperimetric_le_four_mul_treewidth_add_one_div`,
  `SimpleGraph.edgeIsoperimetric_le_maxDegree_mul_four_treewidth_add_one_div`,
  `SimpleGraph.isoperimetric_treewidth_chain`,
  `SimpleGraph.IsEdgeExpander.le_maxDegree_mul_four_treewidth_add_one_div`,
  `SimpleGraph.IsEdgeExpander.card_mul_le_four_mul_maxDegree_mul_treewidth_add_one`
* Witnesses: `SimpleGraph.treewidth_sum_fin2_fin3_witness`,
  `SimpleGraph.exists_partition_treewidth_le_and_not_of_adj_crossing`,
  `SimpleGraph.pathGraph_four_isSeparationTriple_two_thirds`,
  `SimpleGraph.not_exists_isSeparationTriple_one_third_pathGraph_four`,
  `SimpleGraph.not_exists_isSeparationTriple_one_third_completeGraph_fin_three`,
  `SimpleGraph.completeGraph_fin4_isoperimetric_witness`,
  `SimpleGraph.pathGraph_four_isoperimetric_witness`
-/

@[expose] public section

open Finset

namespace SimpleGraph

open PaperLib.SimpleGraph.Bramble

/-! ### 1. Disjoint-Union and Partition Treewidth Bounds -/

section SumAndPartitionTreewidth

variable {V V₁ V₂ I₁ I₂ ι : Type*}

/-- Joining tree decompositions `(T₁, X₁)` of `G₁` and `(T₂, X₂)` of `G₂` by a single bridge edge
between `t₁ : I₁` and `t₂ : I₂` produces a tree decomposition of the disjoint sum `G₁.sum G₂`. -/
theorem IsTreeDecomposition.sum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {X₁ : I₁ → Set V₁} {X₂ : I₂ → Set V₂}
    (h₁ : G₁.IsTreeDecomposition T₁ X₁) (h₂ : G₂.IsTreeDecomposition T₂ X₂)
    (t₁ : I₁) (t₂ : I₂) :
    (G₁.sum G₂).IsTreeDecomposition (attachTree T₁ T₂ t₁ t₂)
      (Sum.elim (fun t ↦ Sum.inl '' X₁ t) (fun t ↦ Sum.inr '' X₂ t)) := by
  let X : I₁ ⊕ I₂ → Set (V₁ ⊕ V₂) :=
    Sum.elim (fun t ↦ Sum.inl '' X₁ t) (fun t ↦ Sum.inr '' X₂ t)
  refine ⟨isTree_attachTree h₁.isTree h₂.isTree t₁ t₂, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases v with
    | inl v₁ =>
      obtain ⟨t, ht⟩ := h₁.exists_mem_of_vertex v₁
      exact ⟨.inl t, v₁, ht, rfl⟩
    | inr v₂ =>
      obtain ⟨t, ht⟩ := h₂.exists_mem_of_vertex v₂
      exact ⟨.inr t, v₂, ht, rfl⟩
  · rintro (u₁ | u₂) (v₁ | v₂) hadj
    · obtain ⟨t, hu, hv⟩ := h₁.exists_bag_of_adj hadj
      exact ⟨.inl t, ⟨u₁, hu, rfl⟩, ⟨v₁, hv, rfl⟩⟩
    · simp at hadj
    · simp at hadj
    · obtain ⟨t, hu, hv⟩ := h₂.exists_bag_of_adj hadj
      exact ⟨.inr t, ⟨u₂, hu, rfl⟩, ⟨v₂, hv, rfl⟩⟩
  · intro v
    rw [preconnected_induce_attachTree_iff]
    cases v with
    | inl v₁ =>
      have hL : (Sum.inl ⁻¹' {t : I₁ ⊕ I₂ | Sum.inl v₁ ∈ X t}) = {t : I₁ | v₁ ∈ X₁ t} := by
        ext t; simp [X]
      have hR : (Sum.inr ⁻¹' {t : I₁ ⊕ I₂ | Sum.inl v₁ ∈ X t}) = ∅ := by
        ext t; simp [X]
      rw [hL, hR]
      exact ⟨h₁.preconnected_fiber v₁, Preconnected.of_subsingleton, fun _ ⟨_, h⟩ ↦ h.elim⟩
    | inr v₂ =>
      have hL : (Sum.inl ⁻¹' {t : I₁ ⊕ I₂ | Sum.inr v₂ ∈ X t}) = ∅ := by
        ext t; simp [X]
      have hR : (Sum.inr ⁻¹' {t : I₁ ⊕ I₂ | Sum.inr v₂ ∈ X t}) = {t : I₂ | v₂ ∈ X₂ t} := by
        ext t; simp [X]
      rw [hL, hR]
      exact ⟨Preconnected.of_subsingleton, h₂.preconnected_fiber v₂, fun ⟨_, h⟩ _ ↦ h.elim⟩

/-- Joining width-`≤ k₁` and width-`≤ k₂` tree decompositions of `G₁` and `G₂` along arbitrary roots
in `T₁` and `T₂` via `attachTree` produces a tree decomposition of `G₁.sum G₂` of width at most
`max k₁ k₂`. -/
theorem IsTreeDecompositionOfWidthLe.sum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {X₁ : I₁ → Set V₁} {X₂ : I₂ → Set V₂}
    {k₁ k₂ : ℕ} (h₁ : G₁.IsTreeDecompositionOfWidthLe T₁ X₁ k₁)
    (h₂ : G₂.IsTreeDecompositionOfWidthLe T₂ X₂ k₂) :
    (G₁.sum G₂).IsTreeDecompositionOfWidthLe
      (attachTree T₁ T₂ h₁.1.isTree.connected.nonempty.some
        h₂.1.isTree.connected.nonempty.some)
      (Sum.elim (fun t ↦ Sum.inl '' X₁ t) (fun t ↦ Sum.inr '' X₂ t)) (max k₁ k₂) := by
  refine ⟨h₁.1.sum h₂.1 _ _, ?_⟩
  rintro (t₁ | t₂)
  · refine ⟨(h₁.2 t₁).1.image Sum.inl, ?_⟩
    change (Sum.inl '' X₁ t₁).ncard ≤ max k₁ k₂ + 1
    rw [Set.ncard_image_of_injective _ Sum.inl_injective]
    exact (h₁.2 t₁).2.trans (by omega)
  · refine ⟨(h₂.2 t₂).1.image Sum.inr, ?_⟩
    change (Sum.inr '' X₂ t₂).ncard ≤ max k₁ k₂ + 1
    rw [Set.ncard_image_of_injective _ Sum.inr_injective]
    exact (h₂.2 t₂).2.trans (by omega)

/-- Disjoint sum preserves bounded treewidth: `(G₁.sum G₂).HasTreewidthLe (max k₁ k₂)`. -/
theorem HasTreewidthLe.sum {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    (h₁ : G₁.HasTreewidthLe k₁) (h₂ : G₂.HasTreewidthLe k₂) :
    (G₁.sum G₂).HasTreewidthLe (max k₁ k₂) := by
  obtain ⟨n₁, T₁, X₁, hTD₁⟩ := h₁
  obtain ⟨n₂, T₂, X₂, hTD₂⟩ := h₂
  exact HasTreewidthLe.of_finite (hTD₁.sum hTD₂)

/-- Upper bound for the treewidth of a disjoint sum:
`(G₁.sum G₂).treewidth ≤ max G₁.treewidth G₂.treewidth`. -/
theorem treewidth_sum_le [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.sum G₂).treewidth ≤ max G₁.treewidth G₂.treewidth :=
  treewidth_le_iff.mpr (G₁.hasTreewidthLe_treewidth.sum G₂.hasTreewidthLe_treewidth)

private lemma hasTreewidthLe_of_fin_partition :
    ∀ (n : ℕ) {V : Type*} {G : SimpleGraph V} (c : V → Fin n)
      (_ : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) {k : ℕ},
      (∀ i : Fin n, (G.induce (c ⁻¹' {i})).HasTreewidthLe k) → G.HasTreewidthLe k
  | 0, V, G, c, _, k, _ => by
    have hempty : IsEmpty V := ⟨fun v ↦ (c v).elim0⟩
    have huniv : (Set.univ : Set V) = ∅ := Set.eq_empty_of_isEmpty _
    refine ⟨1, ⊥, fun _ ↦ Set.univ, G.isTreeDecomposition_trivial, fun _ ↦ ?_⟩
    rw [huniv]; exact ⟨Set.finite_empty, by simp⟩
  | n + 1, V, G, c, hc, k, hparts => by
    let S₁ : Set V := {v : V | c v ≠ Fin.last n}
    let S₂ : Set V := {v : V | c v = Fin.last n}
    let toSum (v : V) : S₁ ⊕ S₂ :=
      if h : c v = Fin.last n then Sum.inr ⟨v, h⟩ else Sum.inl ⟨v, h⟩
    let φ : G ≃g (G.induce S₁).sum (G.induce S₂) :=
      { toFun := toSum
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun v ↦ by simp only [toSum]; split_ifs <;> rfl
        right_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp only [toSum] <;> split_ifs with h
          exacts [False.elim (hv h), rfl, rfl, False.elim (h hv)]
        map_rel_iff' := by
          intro u v
          change ((G.induce S₁).sum (G.induce S₂)).Adj (toSum u) (toSum v) ↔ G.Adj u v
          by_cases hu : c u = Fin.last n <;> by_cases hv : c v = Fin.last n
          · simp only [toSum, hu, hv, ↓reduceDIte, sum_adj_inr, induce_adj]
          · simp only [toSum, hu, hv, ↓reduceDIte, sum_adj, false_iff]
            exact fun hadj ↦ hv (hc hadj ▸ hu)
          · simp only [toSum, hu, hv, ↓reduceDIte, sum_adj, false_iff]
            exact fun hadj ↦ hu ((hc hadj).trans hv)
          · simp only [toSum, hu, hv, ↓reduceDIte, sum_adj_inl, induce_adj] }
    let c₁ : S₁ → Fin n := fun v ↦
      ⟨(c v.1).val, Nat.lt_of_le_of_ne (Fin.is_le _) fun h ↦ v.2 (Fin.ext h)⟩
    have hc₁ : ∀ ⦃u v : S₁⦄, (G.induce S₁).Adj u v → c₁ u = c₁ v := fun u v hadj ↦ by
      have h : c u.1 = c v.1 := hc (induce_adj.mp hadj)
      have hval : (c u.1).val = (c v.1).val := congrArg Fin.val h
      exact Fin.ext hval
    have h₁ : (G.induce S₁).HasTreewidthLe k := by
      refine hasTreewidthLe_of_fin_partition n c₁ hc₁ fun i ↦ ?_
      let ψ : (G.induce S₁).induce (c₁ ⁻¹' {i}) ≃g G.induce (c ⁻¹' {i.castSucc}) :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hx : c₁ x.1 = i := x.2
            have hval : (c₁ x.1).val = i.val := congrArg Fin.val hx
            change c x.1.1 = i.castSucc
            exact Fin.ext hval⟩
          invFun := fun y ↦ ⟨⟨y.1, by
              have hy : c y.1 = i.castSucc := y.2
              change c y.1 ≠ Fin.last n; rw [hy]; exact Fin.castSucc_ne_last i⟩,
            by
              have hy : c y.1 = i.castSucc := y.2
              have hval : (c y.1).val = i.castSucc.val := congrArg Fin.val hy
              change c₁ ⟨y.1, _⟩ = i
              exact Fin.ext hval⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact ψ.hasTreewidthLe_iff.mpr (hparts i.castSucc)
    have h₂ : (G.induce S₂).HasTreewidthLe k := by
      let ψ₂ : G.induce S₂ ≃g G.induce (c ⁻¹' {Fin.last n}) :=
        { toFun := fun x ↦ ⟨x.1, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr x.2)⟩
          invFun := fun y ↦ ⟨y.1, Set.mem_singleton_iff.mp (Set.mem_preimage.mp y.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      exact ψ₂.hasTreewidthLe_iff.mpr (hparts (Fin.last n))
    have hsum : ((G.induce S₁).sum (G.induce S₂)).HasTreewidthLe k := by
      simpa [max_self] using h₁.sum h₂
    exact φ.hasTreewidthLe_iff.mpr hsum

/-- Partition treewidth bound (`HasTreewidthLe` form): if `c : V → ι` assigns equal colors to
adjacent vertices of `G` and every induced fiber `G.induce (c ⁻¹' {i})` has treewidth at most `k`,
then `G` has treewidth at most `k`. -/
theorem HasTreewidthLe.of_partition [Finite ι] {G : SimpleGraph V} (c : V → ι)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) {k : ℕ}
    (hparts : ∀ i : ι, (G.induce (c ⁻¹' {i})).HasTreewidthLe k) : G.HasTreewidthLe k := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let c' : V → Fin (Fintype.card ι) := e ∘ c
  have hc' : ∀ ⦃u v : V⦄, G.Adj u v → c' u = c' v := fun u v hadj ↦ congrArg e (hc hadj)
  refine hasTreewidthLe_of_fin_partition (Fintype.card ι) c' hc' fun j ↦ ?_
  let ψ : G.induce (c' ⁻¹' {j}) ≃g G.induce (c ⁻¹' {e.symm j}) :=
    { toFun := fun x ↦ ⟨x.1, (e.eq_symm_apply).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1, by
        have hy : c y.1 = e.symm j := y.2
        change e (c y.1) = j; rw [hy, e.apply_symm_apply]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact ψ.hasTreewidthLe_iff.mpr (hparts (e.symm j))

/-- Partition treewidth upper bound: for any finite partition `c : V → ι` separating all edges of
`G`, `G.treewidth ≤ Finset.univ.sup fun i ↦ (G.induce (c ⁻¹' {i})).treewidth` (handling empty `ι`
and `V` cleanly with `treewidth = 0`). -/
theorem treewidth_le_sup_of_partition [Finite V] [Fintype ι] {G : SimpleGraph V} (c : V → ι)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) :
    G.treewidth ≤ Finset.univ.sup fun i ↦ (G.induce (c ⁻¹' {i})).treewidth := by
  refine treewidth_le_iff.mpr (HasTreewidthLe.of_partition c hc fun i ↦ ?_)
  exact treewidth_le_iff.mp
    (Finset.le_sup (f := fun j ↦ (G.induce (c ⁻¹' {j})).treewidth) (Finset.mem_univ i))

/-- Exact partition treewidth formula: for any finite partition `c : V → ι` with no cross-edges in
`G`, `G.treewidth = Finset.univ.sup fun i ↦ (G.induce (c ⁻¹' {i})).treewidth`. -/
theorem treewidth_eq_sup_of_partition [Finite V] [Fintype ι] {G : SimpleGraph V} (c : V → ι)
    (hc : ∀ ⦃u v : V⦄, G.Adj u v → c u = c v) :
    G.treewidth = Finset.univ.sup fun i ↦ (G.induce (c ⁻¹' {i})).treewidth :=
  le_antisymm (treewidth_le_sup_of_partition c hc)
    (Finset.sup_le fun i _ ↦ G.treewidth_induce_le (c ⁻¹' {i}))

end SumAndPartitionTreewidth

/-! ### 2. Three-Way 2/3-Balanced Separation Triples and Isoperimetric Helpers -/

section SeparatorHelpers

variable {V : Type*}

private lemma vertexWeightSum_ones [Finite V] (S : Set V) :
    vertexWeightSum (fun _ : V ↦ (1 : ℝ)) S = (S.ncard : ℝ) := by
  rw [vertexWeightSum_def, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private noncomputable def compSet (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

private noncomputable def unionComps (G : SimpleGraph V) (X : Set V)
    (𝒜 : Finset ((G.induce Xᶜ).ConnectedComponent)) : Set V :=
  ⋃ C ∈ 𝒜, compSet G X C

private lemma compSet_subset_compl (G : SimpleGraph V) (X : Set V)
    (C : (G.induce Xᶜ).ConnectedComponent) : compSet G X C ⊆ Xᶜ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

private lemma unionComps_subset_compl (G : SimpleGraph V) (X : Set V)
    (𝒜 : Finset ((G.induce Xᶜ).ConnectedComponent)) : unionComps G X 𝒜 ⊆ Xᶜ := by
  intro v hv
  simp only [unionComps, Set.mem_iUnion, exists_prop] at hv
  obtain ⟨C, -, hvC⟩ := hv
  exact compSet_subset_compl G X C hvC

private lemma unionComps_univ (G : SimpleGraph V) (X : Set V)
    [Fintype ((G.induce Xᶜ).ConnectedComponent)] :
    unionComps G X Finset.univ = Xᶜ := by
  ext v
  simp only [unionComps, compSet, Set.mem_iUnion, Finset.mem_univ, Set.mem_image, exists_prop,
    true_and, Set.mem_compl_iff]
  constructor
  · rintro ⟨_, x, -, rfl⟩; exact x.2
  · intro hv
    exact ⟨(G.induce Xᶜ).connectedComponentMk ⟨v, hv⟩, ⟨v, hv⟩,
      ConnectedComponent.mem_supp_iff _ _ |>.mpr rfl, rfl⟩

private lemma extBoundarySet_unionComps_subset (G : SimpleGraph V) (X : Set V)
    (𝒜 : Finset ((G.induce Xᶜ).ConnectedComponent)) :
    G.extBoundarySet (unionComps G X 𝒜) ⊆ X := by
  intro v hv
  rw [mem_extBoundarySet_iff] at hv
  obtain ⟨⟨u, hu, hadj⟩, hvnot⟩ := hv
  by_contra hvX
  simp only [unionComps, Set.mem_iUnion, exists_prop] at hu
  obtain ⟨C, hC𝒜, u', hu'C, rfl⟩ := hu
  have hadj_ind : (G.induce Xᶜ).Adj u' ⟨v, hvX⟩ := hadj
  have hvC : ⟨v, hvX⟩ ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hu'C ⊢
    exact (ConnectedComponent.eq.mpr hadj_ind.reachable).symm.trans hu'C
  exact hvnot (Set.mem_iUnion₂.mpr ⟨C, hC𝒜, ⟨⟨v, hvX⟩, hvC, rfl⟩⟩)

private lemma isSeparationTriple_unionComps [Finite V] {G : SimpleGraph V} {b : ℕ} {X : Set V}
    (hb : X.ncard ≤ b) (𝒜 : Finset ((G.induce Xᶜ).ConnectedComponent)) :
    G.IsSeparationTriple b (unionComps G X 𝒜) X (Xᶜ \ unionComps G X 𝒜) := by
  rw [isSeparationTriple_iff_of_finite]
  refine ⟨hb, disjoint_compl_left.mono_left (unionComps_subset_compl G X 𝒜),
    disjoint_sdiff_self_right, disjoint_compl_right.mono_right Set.sdiff_subset, ?_, ?_⟩
  · ext v; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    tauto
  · intro u v hu hv hadj
    exact hv.1 (extBoundarySet_unionComps_subset G X 𝒜 (mem_extBoundarySet_iff.mpr
      ⟨⟨u, hu, hadj⟩, hv.2⟩))

private lemma ncard_add_ncard_le_natCard [Finite V] {A B : Set V} (hdisj : Disjoint A B) :
    A.ncard + B.ncard ≤ Nat.card V := by
  rw [← Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B), ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ

private lemma ncard_compl_add_ncard [Finite V] (X : Set V) :
    X.ncard + (Xᶜ : Set V).ncard = Nat.card V := by
  rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite X) (Set.toFinite Xᶜ),
    Set.union_compl_self, Set.ncard_univ]

/-- Any $\frac{1}{2}$-weighted balanced separator `X` of cardinality at most `b` (for unit weights)
can be partitioned into a `b`-separation triple `(A, X, B)` with
`|A| ≤ 2 |V| / 3` and `|B| ≤ 2 |V| / 3`. -/
theorem IsWeightedBalancedSeparator.exists_isSeparationTriple_two_thirds [Finite V]
    {G : SimpleGraph V} {b : ℕ} {X : Set V}
    (hX : IsWeightedBalancedSeparator G (fun _ ↦ 1) b X) :
    ∃ A B : Set V, G.IsSeparationTriple b A X B ∧
      (A.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 ∧
      (B.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  classical
  have hcomp_le : ∀ C : (G.induce Xᶜ).ConnectedComponent,
      ((compSet G X C).ncard : ℝ) ≤ (Nat.card V : ℝ) / 2 := fun C ↦ by
    have hbal := hX.2 C
    have h_univ : vertexWeightSum (fun _ : V ↦ (1 : ℝ)) Set.univ = (Nat.card V : ℝ) := by
      rw [vertexWeightSum_ones, Set.ncard_univ]
    have hcomp_eq : compSet G X C = Subtype.val '' C.supp := rfl
    rw [vertexWeightSum_ones, h_univ, ← hcomp_eq] at hbal; linarith
  by_cases hheavy : ∃ C₀ : (G.induce Xᶜ).ConnectedComponent,
      (Nat.card V : ℝ) / 3 < ((compSet G X C₀).ncard : ℝ)
  · obtain ⟨C₀, hC₀⟩ := hheavy
    have heq : unionComps G X {C₀} = compSet G X C₀ := by simp [unionComps]
    refine ⟨unionComps G X {C₀}, Xᶜ \ unionComps G X {C₀},
      isSeparationTriple_unionComps hX.1 {C₀}, ?_, ?_⟩
    · rw [heq]; have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _; linarith [hcomp_le C₀]
    · have hsum : ((unionComps G X {C₀}).ncard : ℝ) +
          ((Xᶜ \ unionComps G X {C₀}).ncard : ℝ) ≤ (Nat.card V : ℝ) := by
        exact_mod_cast ncard_add_ncard_le_natCard disjoint_sdiff_self_right
      rw [heq] at hsum ⊢; linarith
  · push Not at hheavy
    let _ : Fintype ((G.induce Xᶜ).ConnectedComponent) := Fintype.ofFinite _
    let ℱ : Finset (Finset ((G.induce Xᶜ).ConnectedComponent)) :=
      Finset.univ.filter fun 𝒜 ↦ ((unionComps G X 𝒜).ncard : ℝ) ≤ (Nat.card V : ℝ) / 3
    have h0ℱ : ∅ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hempty : unionComps G X ∅ = ∅ := by simp [unionComps]
      rw [hempty, Set.ncard_empty, Nat.cast_zero]; positivity⟩
    obtain ⟨𝒜, h𝒜ℱ, h𝒜max⟩ := ℱ.exists_max_image Finset.card ⟨∅, h0ℱ⟩
    have h𝒜le : ((unionComps G X 𝒜).ncard : ℝ) ≤ (Nat.card V : ℝ) / 3 :=
      (Finset.mem_filter.mp h𝒜ℱ).2
    by_cases huniv : 𝒜 = Finset.univ
    · refine ⟨unionComps G X 𝒜, Xᶜ \ unionComps G X 𝒜,
        isSeparationTriple_unionComps hX.1 𝒜, ?_, ?_⟩
      · have hn : (0 : ℝ) ≤ (Nat.card V : ℝ) := Nat.cast_nonneg _; linarith
      · have hBempty : Xᶜ \ unionComps G X 𝒜 = ∅ := by
          rw [huniv, unionComps_univ, Set.sdiff_self]
        rw [hBempty, Set.ncard_empty, Nat.cast_zero]; positivity
    · obtain ⟨C₀, hC₀not⟩ : ∃ C₀ : (G.induce Xᶜ).ConnectedComponent, C₀ ∉ 𝒜 := by
        by_contra hnone; push Not at hnone; exact huniv (Finset.eq_univ_iff_forall.mpr hnone)
      let 𝒜' := insert C₀ 𝒜
      have hnotℱ : 𝒜' ∉ ℱ := fun hmem ↦ by
        have hle := h𝒜max 𝒜' hmem; rw [Finset.card_insert_of_notMem hC₀not] at hle; omega
      have hgt : (Nat.card V : ℝ) / 3 < ((unionComps G X 𝒜').ncard : ℝ) := by
        by_contra hle; exact hnotℱ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩)
      have h𝒜'union : unionComps G X 𝒜' = compSet G X C₀ ∪ unionComps G X 𝒜 := by
        ext v; simp [𝒜', unionComps]
      have hle_sum : ((unionComps G X 𝒜').ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
        have hnat : (unionComps G X 𝒜').ncard ≤
            (compSet G X C₀).ncard + (unionComps G X 𝒜).ncard := by
          rw [h𝒜'union]; exact Set.ncard_union_le _ _
        have hreal : ((unionComps G X 𝒜').ncard : ℝ) ≤
            ((compSet G X C₀).ncard : ℝ) + ((unionComps G X 𝒜).ncard : ℝ) := by
          exact_mod_cast hnat
        linarith [hheavy C₀]
      have hsum : ((unionComps G X 𝒜').ncard : ℝ) +
          ((Xᶜ \ unionComps G X 𝒜').ncard : ℝ) ≤ (Nat.card V : ℝ) := by
        exact_mod_cast ncard_add_ncard_le_natCard disjoint_sdiff_self_right
      exact ⟨unionComps G X 𝒜', Xᶜ \ unionComps G X 𝒜',
        isSeparationTriple_unionComps hX.1 𝒜', hle_sum, by linarith⟩

/-- **Two-Thirds Balanced Separation Triple from Treewidth**: every finite simple graph `G` admits
a `(G.treewidth + 1)`-separation triple `(A, X, B)` satisfying
`|A| ≤ 2 |V| / 3` and `|B| ≤ 2 |V| / 3`. -/
theorem exists_isSeparationTriple_two_thirds_le_treewidth_add_one [Finite V] (G : SimpleGraph V) :
    ∃ A X B : Set V, G.IsSeparationTriple (G.treewidth + 1) A X B ∧
      (A.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 ∧
      (B.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) / 3 := by
  obtain ⟨X, hX⟩ :=
    exists_isWeightedBalancedSeparator_le_treewidth_add_one G (μ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  obtain ⟨A, B, hsep, hA, hB⟩ :=
    IsWeightedBalancedSeparator.exists_isSeparationTriple_two_thirds hX
  exact ⟨A, X, B, hsep, hA, hB⟩

end SeparatorHelpers

/-! ### 3. Vertex- and Edge-Isoperimetric Upper Bounds and Expander Bridge -/

section SeparatorIsoperimetry

variable {V : Type*}

/-- Every vertex in `G.extBoundarySet A` admits an outgoing edge from `A`, giving
`(G.extBoundarySet (A : Set V)).ncard ≤ G.toDigraph.outCutArcCount A`. -/
theorem ncard_extBoundarySet_le_outCutArcCount [Fintype V] (G : SimpleGraph V) (A : Finset V) :
    (G.extBoundarySet (A : Set V)).ncard ≤ G.toDigraph.outCutArcCount A := by
  classical
  rw [Digraph.outCutArcCount_def]
  let pick : V → V × V := fun v ↦
    if hv : v ∈ G.extBoundarySet (A : Set V) then
      ((mem_extBoundarySet_iff.mp hv).1.choose, v)
    else (v, v)
  have hpick_eq {v : V} (hv : v ∈ G.extBoundarySet (A : Set V)) :
      pick v = ((mem_extBoundarySet_iff.mp hv).1.choose, v) := by
    simp only [pick, hv, ↓reduceDIte]
  have hmaps : ∀ v ∈ G.extBoundarySet (A : Set V),
      pick v ∈ {p : V × V | p.1 ∈ A ∧ p.2 ∉ A ∧ G.toDigraph.Adj p.1 p.2} := fun v hv ↦ by
    rw [hpick_eq hv]
    have hex := (mem_extBoundarySet_iff.mp hv).1
    have hvnot := (mem_extBoundarySet_iff.mp hv).2
    exact ⟨hex.choose_spec.1, hvnot, hex.choose_spec.2⟩
  have hinj : Set.InjOn pick (G.extBoundarySet (A : Set V)) := fun v₁ hv₁ v₂ hv₂ heq ↦ by
    rw [hpick_eq hv₁, hpick_eq hv₂] at heq
    exact congrArg Prod.snd heq
  exact Set.ncard_le_ncard_of_injOn pick hmaps hinj (Set.toFinite _)

/-- Vertex isoperimetry never exceeds edge isoperimetry:
`G.vertexIsoperimetric ≤ G.edgeIsoperimetric`. -/
theorem vertexIsoperimetric_le_edgeIsoperimetric [Fintype V] (G : SimpleGraph V) :
    G.vertexIsoperimetric ≤ G.edgeIsoperimetric := by
  by_cases hV : 2 ≤ Fintype.card V
  · obtain ⟨A, hApos, hAhalf, hAeq⟩ := G.exists_finset_edgeIsoperimetric_eq hV
    rw [hAeq]
    refine (G.vertexIsoperimetric_le_div hApos hAhalf).trans ?_
    gcongr
    exact_mod_cast G.ncard_extBoundarySet_le_outCutArcCount A
  · have hempty₁ : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = ((G.toDigraph.extBoundary (A : Set V)).ncard : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    have hempty₂ : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    rw [vertexIsoperimetric_def, Digraph.outVertexIsoperimetric_def, edgeIsoperimetric_def,
      hempty₁, hempty₂]

/-- Exact identification of the simple-graph edge boundary cardinality with the directed cut-arc
count of `G.toDigraph`. -/
theorem card_edgeBoundaryFinset_eq_outCutArcCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    #(G.edgeBoundaryFinset A) = G.toDigraph.outCutArcCount A := by
  rw [G.outCutArcCount_toDigraph_eq_card_crossingEdges A]
  congr 1
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [sym2_mem_edgeBoundaryFinset_iff, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
    constructor
    · rintro ⟨hxy, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩
      · exact ⟨hxy, x, hx, y, hy, rfl⟩
      · exact ⟨hxy, y, hy, x, hx, Sym2.eq_swap⟩
    · rintro ⟨hxy, u, hu, v, hv, heq⟩
      refine ⟨hxy, ?_⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨hu, hv⟩
      · exact .inr ⟨hu, hv⟩

/-- When `2 ≤ Fintype.card V`, `G` is a `β`-edge-expander if and only if
`β ≤ G.edgeIsoperimetric`. -/
theorem isEdgeExpander_iff_le_edgeIsoperimetric [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {β : ℝ} :
    G.IsEdgeExpander β ↔ β ≤ G.edgeIsoperimetric := by
  constructor
  · intro hexp
    obtain ⟨A, hApos, hAhalf, hAeq⟩ := G.exists_finset_edgeIsoperimetric_eq hV
    rw [hAeq, le_div_iff₀ (Nat.cast_pos.mpr hApos), ← card_edgeBoundaryFinset_eq_outCutArcCount]
    exact hexp A hApos hAhalf
  · intro hβ A hApos hAhalf
    have hdiv := hβ.trans (G.edgeIsoperimetric_le_div hApos hAhalf)
    rw [le_div_iff₀ (Nat.cast_pos.mpr hApos), ← card_edgeBoundaryFinset_eq_outCutArcCount] at hdiv
    exact hdiv

/-- Any $\frac{1}{2}$-weighted balanced separator `X` of size at most `b` (for unit weights) on a
graph with `2 ≤ Fintype.card V` bounds the vertex-isoperimetric number:
`G.vertexIsoperimetric ≤ 4 * b / |V|`. -/
theorem IsWeightedBalancedSeparator.vertexIsoperimetric_le_four_mul_div [Fintype V]
    {G : SimpleGraph V} {b : ℕ} {X : Set V}
    (hX : IsWeightedBalancedSeparator G (fun _ ↦ 1) b X) (hV : 2 ≤ Fintype.card V) :
    G.vertexIsoperimetric ≤ 4 * (b : ℝ) / (Fintype.card V : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp_le : ∀ C : (G.induce Xᶜ).ConnectedComponent,
      2 * (compSet G X C).ncard ≤ Fintype.card V := fun C ↦ by
    have hbal := hX.2 C
    have h_univ : vertexWeightSum (fun _ : V ↦ (1 : ℝ)) Set.univ = (Fintype.card V : ℝ) := by
      rw [vertexWeightSum_ones, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hcomp_eq : compSet G X C = Subtype.val '' C.supp := rfl
    rw [vertexWeightSum_ones, h_univ, ← hcomp_eq] at hbal
    exact_mod_cast (by linarith : (2 : ℝ) * ((compSet G X C).ncard : ℝ) ≤ (Fintype.card V : ℝ))
  have bound_from_𝒜 : ∀ 𝒜 : Finset ((G.induce Xᶜ).ConnectedComponent),
      0 < (unionComps G X 𝒜).ncard → 2 * (unionComps G X 𝒜).ncard ≤ Fintype.card V →
      Fintype.card V ≤ 4 * (unionComps G X 𝒜).ncard →
      G.vertexIsoperimetric ≤ 4 * (b : ℝ) / (Fintype.card V : ℝ) := by
    intro 𝒜 hpos hhalf hquarter
    let A : Finset V := (unionComps G X 𝒜).toFinset
    have hA_coe : (A : Set V) = unionComps G X 𝒜 := Set.coe_toFinset _
    have hA_card : A.card = (unionComps G X 𝒜).ncard := by rw [← Set.ncard_coe_finset, hA_coe]
    have hA_pos : 0 < A.card := hA_card ▸ hpos
    have hA_half : 2 * A.card ≤ Fintype.card V := hA_card ▸ hhalf
    have hbdry_le : (G.extBoundarySet (A : Set V)).ncard ≤ b := by
      rw [hA_coe]
      exact (Set.ncard_le_ncard (extBoundarySet_unionComps_subset G X 𝒜)
        (Set.toFinite X)).trans hX.1
    have hA_posR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
    have hqR : (Fintype.card V : ℝ) ≤ 4 * (A.card : ℝ) := by exact_mod_cast (hA_card ▸ hquarter)
    refine (G.vertexIsoperimetric_le_div hA_pos hA_half).trans ?_
    calc
      ((G.extBoundarySet (A : Set V)).ncard : ℝ) / (A.card : ℝ)
        ≤ (b : ℝ) / (A.card : ℝ) := by gcongr
      _ ≤ 4 * (b : ℝ) / (Fintype.card V : ℝ) := by
        rw [div_le_div_iff₀ hA_posR hN_pos]
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _; nlinarith
  by_cases hbig : ∃ C₀ : (G.induce Xᶜ).ConnectedComponent,
      Fintype.card V ≤ 4 * (compSet G X C₀).ncard
  · obtain ⟨C₀, hC₀⟩ := hbig
    have hcomp_eq : unionComps G X {C₀} = compSet G X C₀ := by simp [unionComps]
    exact bound_from_𝒜 {C₀} (by rw [hcomp_eq]; omega) (hcomp_eq ▸ hcomp_le C₀)
      (hcomp_eq ▸ hC₀)
  · push Not at hbig
    by_cases hcompl : 4 * (Xᶜ : Set V).ncard < Fintype.card V
    · have hsum : X.ncard + (Xᶜ : Set V).ncard = Fintype.card V := by
        simpa [Nat.card_eq_fintype_card] using ncard_compl_add_ncard X
      have hX_gt : 3 * Fintype.card V < 4 * b := by have := hX.1; omega
      have h3_lt : (3 : ℝ) < 4 * (b : ℝ) / (Fintype.card V : ℝ) := by
        rw [lt_div_iff₀ hN_pos]; exact_mod_cast hX_gt
      have hviso_le : G.vertexIsoperimetric ≤ 2 := by
        by_cases h3 : 3 ≤ Fintype.card V
        · exact G.toDigraph.outVertexIsoperimetric_le_two h3
        · exact G.toDigraph.outVertexIsoperimetric_le_one_of_even hV
            ⟨1, by omega⟩ |>.trans (by norm_num)
      linarith
    · push Not at hcompl
      let _ : Fintype ((G.induce Xᶜ).ConnectedComponent) := Fintype.ofFinite _
      let ℱ : Finset (Finset ((G.induce Xᶜ).ConnectedComponent)) :=
        Finset.univ.filter fun 𝒜 ↦ 4 * (unionComps G X 𝒜).ncard < Fintype.card V
      have h0ℱ : ∅ ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hempty : unionComps G X ∅ = ∅ := by simp [unionComps]
        rw [hempty, Set.ncard_empty]; omega⟩
      obtain ⟨𝒜, h𝒜ℱ, h𝒜max⟩ := ℱ.exists_max_image Finset.card ⟨∅, h0ℱ⟩
      have h𝒜lt : 4 * (unionComps G X 𝒜).ncard < Fintype.card V :=
        (Finset.mem_filter.mp h𝒜ℱ).2
      have huniv : 𝒜 ≠ Finset.univ := fun heq ↦ by rw [heq, unionComps_univ] at h𝒜lt; omega
      obtain ⟨C₀, hC₀not⟩ : ∃ C₀ : (G.induce Xᶜ).ConnectedComponent, C₀ ∉ 𝒜 := by
        by_contra hnone; push Not at hnone; exact huniv (Finset.eq_univ_iff_forall.mpr hnone)
      let 𝒜' := insert C₀ 𝒜
      have hnotℱ : 𝒜' ∉ ℱ := fun hmem ↦ by
        have hle := h𝒜max 𝒜' hmem; rw [Finset.card_insert_of_notMem hC₀not] at hle; omega
      have hquarter : Fintype.card V ≤ 4 * (unionComps G X 𝒜').ncard := by
        by_contra hlt; exact hnotℱ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_le hlt⟩)
      have h𝒜'union : unionComps G X 𝒜' = compSet G X C₀ ∪ unionComps G X 𝒜 := by
        ext v; simp [𝒜', unionComps]
      have hle_sum : (unionComps G X 𝒜').ncard ≤
          (compSet G X C₀).ncard + (unionComps G X 𝒜).ncard := by
        rw [h𝒜'union]; exact Set.ncard_union_le _ _
      have hhalf : 2 * (unionComps G X 𝒜').ncard ≤ Fintype.card V := by
        have hC₀lt := hbig C₀; omega
      exact bound_from_𝒜 𝒜' (by omega) hhalf hquarter

/-- **Treewidth-to-Vertex-Isoperimetry Upper Bound**: every finite simple graph `G` on at least
`2` vertices satisfies
`G.vertexIsoperimetric ≤ 4 * (G.treewidth + 1) / Fintype.card V`. -/
theorem vertexIsoperimetric_le_four_mul_treewidth_add_one_div [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) :
    G.vertexIsoperimetric ≤ 4 * ((G.treewidth : ℝ) + 1) / (Fintype.card V : ℝ) := by
  obtain ⟨X, hX⟩ :=
    exists_isWeightedBalancedSeparator_le_treewidth_add_one G (μ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simpa using IsWeightedBalancedSeparator.vertexIsoperimetric_le_four_mul_div hX hV

/-- **Treewidth-to-Edge-Isoperimetry Upper Bound**: every finite simple graph `G` on at least `2`
vertices satisfies
`G.edgeIsoperimetric ≤ G.maxDegree * (4 * (G.treewidth + 1) / Fintype.card V)`. -/
theorem edgeIsoperimetric_le_maxDegree_mul_four_treewidth_add_one_div [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤
      (G.maxDegree : ℝ) * (4 * ((G.treewidth : ℝ) + 1) / (Fintype.card V : ℝ)) :=
  (G.edgeIsoperimetric_le_maxDegree_mul_vertexIsoperimetric hV).trans
    (mul_le_mul_of_nonneg_left (G.vertexIsoperimetric_le_four_mul_treewidth_add_one_div hV)
      (Nat.cast_nonneg _))

/-- Four-term isoperimetry-treewidth comparison chain:
`h_v(G) ≤ h(G) ≤ Δ(G) * h_v(G) ≤ Δ(G) * (4 * (tw(G) + 1) / |V|)`. -/
theorem isoperimetric_treewidth_chain [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 2 ≤ Fintype.card V) :
    G.vertexIsoperimetric ≤ G.edgeIsoperimetric ∧
      G.edgeIsoperimetric ≤ (G.maxDegree : ℝ) * G.vertexIsoperimetric ∧
      (G.maxDegree : ℝ) * G.vertexIsoperimetric ≤
        (G.maxDegree : ℝ) * (4 * ((G.treewidth : ℝ) + 1) / (Fintype.card V : ℝ)) :=
  ⟨G.vertexIsoperimetric_le_edgeIsoperimetric,
    G.edgeIsoperimetric_le_maxDegree_mul_vertexIsoperimetric hV,
    mul_le_mul_of_nonneg_left (G.vertexIsoperimetric_le_four_mul_treewidth_add_one_div hV)
      (Nat.cast_nonneg _)⟩

/-- Every `β`-edge-expander on `n ≥ 2` vertices satisfies
`β ≤ G.maxDegree * (4 * (G.treewidth + 1) / n)`. -/
theorem IsEdgeExpander.le_maxDegree_mul_four_treewidth_add_one_div [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hV : 2 ≤ Fintype.card V) :
    β ≤ (G.maxDegree : ℝ) * (4 * ((G.treewidth : ℝ) + 1) / (Fintype.card V : ℝ)) :=
  ((G.isEdgeExpander_iff_le_edgeIsoperimetric hV).mp hexp).trans
    (G.edgeIsoperimetric_le_maxDegree_mul_four_treewidth_add_one_div hV)

/-- Treewidth lower bound for `β`-edge-expanders on `n ≥ 2` vertices:
`n * β ≤ 4 * G.maxDegree * (G.treewidth + 1)`. -/
theorem IsEdgeExpander.card_mul_le_four_mul_maxDegree_mul_treewidth_add_one [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {β : ℝ} (hexp : G.IsEdgeExpander β)
    (hV : 2 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * β ≤ 4 * (G.maxDegree : ℝ) * ((G.treewidth : ℝ) + 1) := by
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle := hexp.le_maxDegree_mul_four_treewidth_add_one_div hV
  rw [mul_div_assoc', le_div_iff₀ hN_pos] at hle
  linarith

end SeparatorIsoperimetry

/-! ### 4. Concrete Nontrivial Witnesses -/

section Witnesses

private def fiber_sum_left_iso (V₁ V₂ : Type*) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((G₁.sum G₂).induce ((Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ⁻¹' {0})) ≃g G₁ where
  toFun x := match h : x.1 with
    | .inl v₁ => v₁
    | .inr _ => False.elim (by have hx := x.2; simp [h] at hx)
  invFun v₁ := ⟨.inl v₁, rfl⟩
  left_inv := by rintro ⟨_ | _, h⟩; exacts [rfl, by simp at h]
  right_inv _ := rfl
  map_rel_iff' := by rintro ⟨_ | _, ha⟩ ⟨_ | _, hb⟩ <;> simp at ha hb ⊢

private def fiber_sum_right_iso (V₁ V₂ : Type*) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    ((G₁.sum G₂).induce ((Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) ⁻¹' {1})) ≃g G₂ where
  toFun x := match h : x.1 with
    | .inr v₂ => v₂
    | .inl _ => False.elim (by have hx := x.2; simp [h] at hx)
  invFun v₂ := ⟨.inr v₂, rfl⟩
  left_inv := by rintro ⟨_ | _, h⟩; exacts [by simp at h, rfl]
  right_inv _ := rfl
  map_rel_iff' := by rintro ⟨_ | _, ha⟩ ⟨_ | _, hb⟩ <;> simp at ha hb ⊢

/-- Positive witness on `Fin 2 ⊕ Fin 3`: the disjoint sum of `K_2` and `K_3` has treewidth `2`
(`HasTreewidthLe 2` and `¬ HasTreewidthLe 1`), realized both by `treewidth_sum` and by
`HasTreewidthLe.of_partition`. -/
theorem treewidth_sum_fin2_fin3_witness :
    let G := (completeGraph (Fin 2)).sum (completeGraph (Fin 3))
    G.treewidth = 2 ∧ G.HasTreewidthLe 2 ∧ ¬ G.HasTreewidthLe 1 := by
  intro G
  have htw : G.treewidth = 2 := by
    change ((completeGraph (Fin 2)).sum (completeGraph (Fin 3))).treewidth = 2
    rw [treewidth_sum, treewidth_completeGraph_fin, treewidth_completeGraph_fin]; decide
  refine ⟨htw, treewidth_le_iff.mp (by omega), fun h1 ↦ ?_⟩
  have hle := treewidth_le_iff.mpr h1; omega

/-- Partition-treewidth positive and sharpness witness on `Fin 2 ⊕ Fin 3`: under the same binary
partition `c = Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)` whose fibers induce `K_2` (`tw = 1`) and `K_3`
(`tw = 2`), the disjoint sum has treewidth `≤ 2`, whereas allowing crossing edges (`K_5` on
`Fin 2 ⊕ Fin 3`) raises treewidth to `4 > 2`. -/
theorem exists_partition_treewidth_le_and_not_of_adj_crossing :
    let c : Fin 2 ⊕ Fin 3 → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
    let G₁ := (completeGraph (Fin 2)).sum (completeGraph (Fin 3))
    let G₂ : SimpleGraph (Fin 2 ⊕ Fin 3) := ⊤
    (∀ i : Fin 2, (G₁.induce (c ⁻¹' {i})).HasTreewidthLe 2) ∧ G₁.HasTreewidthLe 2 ∧
      (∀ i : Fin 2, (G₂.induce (c ⁻¹' {i})).HasTreewidthLe 2) ∧ ¬ G₂.HasTreewidthLe 2 := by
  intro c G₁ G₂
  have hc₁ : ∀ ⦃u v : Fin 2 ⊕ Fin 3⦄, G₁.Adj u v → c u = c v := by
    rintro (u | u) (v | v) hadj
    exacts [rfl, by simp [G₁] at hadj, by simp [G₁] at hadj, rfl]
  have hparts₁ : ∀ i : Fin 2, (G₁.induce (c ⁻¹' {i})).HasTreewidthLe 2 := fun i ↦ by
    fin_cases i
    · refine (fiber_sum_left_iso (Fin 2) (Fin 3)
        (completeGraph (Fin 2)) (completeGraph (Fin 3))).hasTreewidthLe_iff.mpr ?_
      rw [← treewidth_le_iff, treewidth_completeGraph_fin]; omega
    · refine (fiber_sum_right_iso (Fin 2) (Fin 3)
        (completeGraph (Fin 2)) (completeGraph (Fin 3))).hasTreewidthLe_iff.mpr ?_
      rw [← treewidth_le_iff, treewidth_completeGraph_fin]
  have h0 : (G₂.induce (c ⁻¹' {0})).treewidth ≤ 2 := by
    have heq : (c ⁻¹' {0} : Set (Fin 2 ⊕ Fin 3)) = Set.range Sum.inl := by
      ext (x | y) <;> simp [c]
    rw [heq]
    have hle := (G₂.induce (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)))
      |>.treewidth_le_natCard_sub_one
    have hc2 : Nat.card (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin 3)) = 2 := by
      rw [Nat.card_congr (Equiv.ofInjective _ Sum.inl_injective).symm, Nat.card_fin]
    omega
  have h1 : (G₂.induce (c ⁻¹' {1})).treewidth ≤ 2 := by
    have heq : (c ⁻¹' {1} : Set (Fin 2 ⊕ Fin 3)) = Set.range Sum.inr := by
      ext (x | y) <;> simp [c]
    rw [heq]
    have hle := (G₂.induce (Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3)))
      |>.treewidth_le_natCard_sub_one
    have hc3 : Nat.card (Set.range (Sum.inr : Fin 3 → Fin 2 ⊕ Fin 3)) = 3 := by
      rw [Nat.card_congr (Equiv.ofInjective _ Sum.inr_injective).symm, Nat.card_fin]
    omega
  have hparts₂ : ∀ i : Fin 2, (G₂.induce (c ⁻¹' {i})).HasTreewidthLe 2 := fun i ↦ by
    fin_cases i; exacts [treewidth_le_iff.mp h0, treewidth_le_iff.mp h1]
  refine ⟨hparts₁, HasTreewidthLe.of_partition c hc₁ hparts₁, hparts₂, fun h2 ↦ ?_⟩
  have htw : G₂.treewidth = 4 := by
    change (⊤ : SimpleGraph (Fin 2 ⊕ Fin 3)).treewidth = 4
    rw [treewidth_top, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  have hle := treewidth_le_iff.mpr h2; omega

/-- Positive witness for `IsSeparationTriple` with $\frac{2}{3}$-balance on `pathGraph 4`:
`({0, 1}, {2}, {3})` is a `((pathGraph 4).treewidth + 1)`-separation triple satisfying
`|A| ≤ 8/3` and `|B| ≤ 8/3`. -/
theorem pathGraph_four_isSeparationTriple_two_thirds :
    (pathGraph 4).IsSeparationTriple ((pathGraph 4).treewidth + 1)
      ({0, 1} : Set (Fin 4)) ({2} : Set (Fin 4)) ({3} : Set (Fin 4)) ∧
      (({0, 1} : Set (Fin 4)).ncard : ℝ) ≤ 2 * (Nat.card (Fin 4) : ℝ) / 3 ∧
      (({3} : Set (Fin 4)).ncard : ℝ) ≤ 2 * (Nat.card (Fin 4) : ℝ) / 3 := by
  have htw : (pathGraph 4).treewidth = 1 := treewidth_eq_one_iff.mpr ⟨isAcyclic_pathGraph 4, by
    intro hbot; have hadj : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    rw [hbot] at hadj; exact hadj⟩
  have hsep : (pathGraph 4).IsSeparationTriple 2 ({0, 1} : Set (Fin 4)) {2} {3} := by
    rw [isSeparationTriple_iff_of_finite]
    refine ⟨by simp,
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp at h₁ h₂; omega,
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp at h₁ h₂; omega,
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by simp at h₁ h₂; omega,
      by ext x; fin_cases x <;> simp, ?_⟩
    intro u v hu hv; rcases hu with rfl | rfl <;> rcases hv with rfl | _ <;> decide
  have hA : (({0, 1} : Set (Fin 4)).ncard : ℝ) ≤ 2 * (Nat.card (Fin 4) : ℝ) / 3 := by
    rw [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1), Nat.card_fin]; norm_num
  have hB : (({3} : Set (Fin 4)).ncard : ℝ) ≤ 2 * (Nat.card (Fin 4) : ℝ) / 3 := by
    rw [Set.ncard_singleton, Nat.card_fin]; norm_num
  exact ⟨by rw [htw]; exact hsep, hA, hB⟩

/-- Sharpness witness on `pathGraph 4`: no separation triple `(A, X, B)` of any width `k` can
satisfy the literal lower bounds `|V| / 3 ≤ |A|` and `|V| / 3 ≤ |B|`. -/
theorem not_exists_isSeparationTriple_one_third_pathGraph_four (k : ℕ) :
    ¬ ∃ A X B : Set (Fin 4), (pathGraph 4).IsSeparationTriple k A X B ∧
      (Nat.card (Fin 4) : ℝ) / 3 ≤ (A.ncard : ℝ) ∧
      (Nat.card (Fin 4) : ℝ) / 3 ≤ (B.ncard : ℝ) := by
  classical
  rintro ⟨A, X, B, hsep, hA, hB⟩
  rw [Nat.card_fin] at hA hB
  have hA2 : 2 ≤ A.ncard := by
    have : (1 : ℝ) < (A.ncard : ℝ) := by linarith
    exact_mod_cast this
  have hB2 : 2 ≤ B.ncard := by
    have : (1 : ℝ) < (B.ncard : ℝ) := by linarith
    exact_mod_cast this
  have hAB : A.ncard + B.ncard ≤ 4 := by
    simpa [Nat.card_fin] using ncard_add_ncard_le_natCard hsep.disjoint_left_right
  have hXempty : X = ∅ := by
    have h1 : (A ∪ B).ncard = A.ncard + B.ncard :=
      Set.ncard_union_eq hsep.disjoint_left_right (Set.toFinite A) (Set.toFinite B)
    have h2 : ((A ∪ B) ∪ X).ncard = (A ∪ B).ncard + X.ncard :=
      Set.ncard_union_eq (Set.disjoint_union_left.mpr
        ⟨hsep.disjoint_left_sep, hsep.disjoint_sep_right.symm⟩)
        (Set.toFinite _) (Set.toFinite _)
    have huniv : (A ∪ B) ∪ X = Set.univ := by
      rw [← hsep.union_eq_univ]; ext x; simp only [Set.mem_union]; tauto
    rw [huniv, Set.ncard_univ, Nat.card_fin] at h2
    exact (Set.ncard_eq_zero (Set.toFinite X)).mp (by omega)
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have mem_AB : ∀ x : Fin 4, x ∈ A ∨ x ∈ B := fun x ↦ by
    have hx := congrArg (x ∈ ·) hsep.union_eq_univ
    simpa [Set.mem_union, hXempty] using hx
  have adj_same : ∀ {u v : Fin 4}, (pathGraph 4).Adj u v → (u ∈ A ↔ v ∈ A) := fun {u v} hadj ↦
    ⟨fun hu ↦ (mem_AB v).resolve_right fun hv ↦ hsep.not_adj hu hv hadj,
      fun hv ↦ (mem_AB u).resolve_right fun hu ↦ hsep.not_adj hv hu hadj.symm⟩
  have hsame : ∀ x : Fin 4, x ∈ A ↔ (0 : Fin 4) ∈ A := fun x ↦ by
    fin_cases x
    exacts [Iff.rfl, (adj_same h01).symm, ((adj_same h01).trans (adj_same h12)).symm,
      (((adj_same h01).trans (adj_same h12)).trans (adj_same h23)).symm]
  by_cases h0 : (0 : Fin 4) ∈ A
  · have hB0 : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      Set.disjoint_left.mp hsep.disjoint_left_right ((hsame x).mpr h0) hx
    rw [hB0, Set.ncard_empty] at hB2; omega
  · have hA0 : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ h0 ((hsame x).mp hx)
    rw [hA0, Set.ncard_empty] at hA2; omega

/-- Sharpness witness on `completeGraph (Fin 3)`: no separation triple `(A, X, B)` of any width
`k` can satisfy `|V| / 3 ≤ |A|` and `|V| / 3 ≤ |B|` simultaneously. -/
theorem not_exists_isSeparationTriple_one_third_completeGraph_fin_three (k : ℕ) :
    ¬ ∃ A X B : Set (Fin 3), (completeGraph (Fin 3)).IsSeparationTriple k A X B ∧
      (Nat.card (Fin 3) : ℝ) / 3 ≤ (A.ncard : ℝ) ∧
      (Nat.card (Fin 3) : ℝ) / 3 ≤ (B.ncard : ℝ) := by
  rintro ⟨A, X, B, hsep, hA, hB⟩
  rw [Nat.card_fin] at hA hB
  have hA1 : 1 ≤ A.ncard := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (A.ncard : ℝ))
  have hB1 : 1 ≤ B.ncard := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (B.ncard : ℝ))
  obtain ⟨a, ha⟩ := (Set.ncard_pos (Set.toFinite A)).mp (by omega)
  obtain ⟨b, hb⟩ := (Set.ncard_pos (Set.toFinite B)).mp (by omega)
  exact hsep.not_adj ha hb fun heq ↦ Set.disjoint_left.mp hsep.disjoint_left_right ha (heq ▸ hb)

/-- Concrete separation witness on `completeGraph (Fin 4)`: `vertexIsoperimetric = 1`,
`edgeIsoperimetric = 2` (strictly separating `h_v < h_E`), establishing both `IsEdgeExpander 2` and
`¬ IsEdgeExpander 3`. -/
theorem completeGraph_fin4_isoperimetric_witness :
    let K4 : SimpleGraph (Fin 4) := completeGraph (Fin 4)
    K4.vertexIsoperimetric = 1 ∧
      K4.edgeIsoperimetric = 2 ∧
      K4.IsEdgeExpander 2 ∧
      ¬ K4.IsEdgeExpander 3 ∧
      K4.vertexIsoperimetric < K4.edgeIsoperimetric := by
  intro K4
  have hbdry_v : ∀ A : Finset (Fin 4), 0 < A.card →
      (K4.extBoundarySet (A : Set (Fin 4))).ncard = 4 - A.card := fun A hpos ↦ by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hset : K4.extBoundarySet (A : Set (Fin 4)) = (A : Set (Fin 4))ᶜ := by
      ext v; simp only [mem_extBoundarySet_iff, Finset.mem_coe, Set.mem_compl_iff]
      exact ⟨fun h ↦ h.2, fun hv ↦ ⟨⟨u, hu, fun huv ↦ hv (huv ▸ hu)⟩, hv⟩⟩
    rw [hset]
    have hunion := Set.ncard_union_eq (disjoint_compl_right (a := (A : Set (Fin 4))))
      (Set.toFinite _) (Set.toFinite _)
    rw [Set.union_compl_self, Set.ncard_univ, Nat.card_fin, Set.ncard_coe_finset] at hunion
    omega
  have hbdry_e : ∀ A : Finset (Fin 4),
      #(K4.edgeBoundaryFinset A) = A.card * (4 - A.card) := fun A ↦ by
    rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
    have hterm : ∀ v ∈ A, #(K4.neighborFinset v \ A) = 4 - A.card := fun v hv ↦ by
      have hset : K4.neighborFinset v \ A = Aᶜ := by
        ext w; simp only [Finset.mem_sdiff, mem_neighborFinset, top_adj, Finset.mem_compl, K4]
        exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun hvw ↦ hw (hvw ▸ hv), hw⟩⟩
      rw [hset, Finset.card_compl, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hv_le : K4.vertexIsoperimetric ≤ 1 := by
    have h := K4.vertexIsoperimetric_le_div (A := {0, 1}) (by decide) (by decide)
    rw [hbdry_v {0, 1} (by decide)] at h; norm_num at h; exact h
  have hv_ge : 1 ≤ K4.vertexIsoperimetric := by
    rw [vertexIsoperimetric_def, K4.toDigraph.le_outVertexIsoperimetric_iff (by decide)]
    intro A hpos hhalf
    have h4 : Fintype.card (Fin 4) = 4 := rfl
    have hA2 : A.card ≤ 2 := by omega
    rw [← extBoundarySet_def, hbdry_v A hpos, le_div_iff₀ (Nat.cast_pos.mpr hpos)]
    exact_mod_cast (by omega : 1 * A.card ≤ 4 - A.card)
  have he_le : K4.edgeIsoperimetric ≤ 2 := by
    have h := K4.edgeIsoperimetric_le_div (A := {0, 1}) (by decide) (by decide)
    rw [← card_edgeBoundaryFinset_eq_outCutArcCount, hbdry_e {0, 1}] at h
    norm_num at h; exact h
  have he_ge : 2 ≤ K4.edgeIsoperimetric := by
    rw [← isEdgeExpander_iff_le_edgeIsoperimetric K4 (by decide)]
    intro A hpos hhalf
    have h4 : Fintype.card (Fin 4) = 4 := rfl
    have hA2 : A.card ≤ 2 := by omega
    rw [hbdry_e A, Nat.cast_mul]
    have hleR : (2 : ℝ) ≤ ((4 - A.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 4 - A.card)
    nlinarith [Nat.cast_nonneg (α := ℝ) A.card]
  have hv : K4.vertexIsoperimetric = 1 := le_antisymm hv_le hv_ge
  have he : K4.edgeIsoperimetric = 2 := le_antisymm he_le he_ge
  refine ⟨hv, he, ?_, ?_, by linarith⟩
  · rw [isEdgeExpander_iff_le_edgeIsoperimetric K4 (by decide), he]
  · rw [isEdgeExpander_iff_le_edgeIsoperimetric K4 (by decide), he]; norm_num

/-- Concrete witness on `pathGraph 4`: `tw(P_4) = 1`, `maxDegree(P_4) = 2`,
`vertexIsoperimetric = 1/2`, `edgeIsoperimetric = 1/2`, establishing `IsEdgeExpander (1/2)` and
`¬ IsEdgeExpander 1`. -/
theorem pathGraph_four_isoperimetric_witness :
    let P4 : SimpleGraph (Fin 4) := pathGraph 4
    P4.treewidth = 1 ∧
      P4.maxDegree = 2 ∧
      P4.vertexIsoperimetric = 1 / 2 ∧
      P4.edgeIsoperimetric = 1 / 2 ∧
      P4.IsEdgeExpander (1 / 2) ∧
      ¬ P4.IsEdgeExpander 1 := by
  intro P4
  have htw : P4.treewidth = 1 := treewidth_eq_one_iff.mpr ⟨isAcyclic_pathGraph 4, by
    intro hbot; have hadj : P4.Adj 0 1 := by simp [P4, pathGraph_adj]
    rw [hbot] at hadj; exact hadj⟩
  have hdeg : P4.maxDegree = 2 := le_antisymm
    (P4.maxDegree_le_of_forall_degree_le 2 fun v ↦ by fin_cases v <;> decide)
    ((by decide : P4.degree 1 = 2) ▸ P4.degree_le_maxDegree 1)
  have hconn : P4.Connected := (isTree_pathGraph_add_one 3).connected
  have hv_ge : (1 : ℝ) / 2 ≤ P4.vertexIsoperimetric := by
    rw [vertexIsoperimetric_def, P4.toDigraph.le_outVertexIsoperimetric_iff (by decide)]
    intro A hpos hhalf
    have h4 : Fintype.card (Fin 4) = 4 := rfl
    have hA2 : A.card ≤ 2 := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hAc_ne : (Aᶜ : Finset (Fin 4)).Nonempty := by
      by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hcard := congrArg Finset.card hnone
      rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at hcard; omega
    obtain ⟨v, hv⟩ := hAc_ne
    obtain ⟨p⟩ := hconn u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (A : Set (Fin 4)) hu
      (by simpa [Finset.mem_compl] using hv)
    have hbd_pos : 1 ≤ (P4.extBoundarySet (A : Set (Fin 4))).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr
        ⟨d.snd, mem_extBoundarySet_iff.mpr ⟨⟨d.fst, hd1, d.adj⟩, hd2⟩⟩
    rw [← extBoundarySet_def, div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr hpos)]
    have h1 : (1 : ℝ) * (A.card : ℝ) ≤ 2 := by exact_mod_cast (by omega : 1 * A.card ≤ 2)
    have h2 : (2 : ℝ) ≤ 2 * ((P4.extBoundarySet (A : Set (Fin 4))).ncard : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 2 * (P4.extBoundarySet (A : Set (Fin 4))).ncard)
    linarith
  have he_le : P4.edgeIsoperimetric ≤ 1 / 2 := by
    have h := P4.edgeIsoperimetric_le_div (A := {0, 1}) (by decide) (by decide)
    rw [← card_edgeBoundaryFinset_eq_outCutArcCount] at h
    have hcut : #(P4.edgeBoundaryFinset {0, 1}) = 1 := by decide
    have hA2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    rw [hcut, hA2] at h; simpa using h
  have hchain := P4.vertexIsoperimetric_le_edgeIsoperimetric
  have hv : P4.vertexIsoperimetric = 1 / 2 := le_antisymm (hchain.trans he_le) hv_ge
  have he : P4.edgeIsoperimetric = 1 / 2 := le_antisymm he_le (hv_ge.trans hchain)
  refine ⟨htw, hdeg, hv, he, ?_, ?_⟩
  · rw [isEdgeExpander_iff_le_edgeIsoperimetric P4 (by decide), he]
  · rw [isEdgeExpander_iff_le_edgeIsoperimetric P4 (by decide), he]; norm_num

end Witnesses

end SimpleGraph

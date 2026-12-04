module

public import PaperLib.Combinatorics.GraphFactor.TwoMatching
public import PaperLib.Combinatorics.Regularity.PathLifting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monochromatic Component Unions, Slot Tagging, and Single-Component Cycle Lifting

This module provides the structural bridge from monochromatic component unions in
regularity-reduced graphs to single-component cycle extraction for two-colour cycle lifting:

1. **Monochromatic component unions and spanning-coe Tutte–Berge bridge**:
   `PaperLib.SimpleGraph.unionComponents` takes the subgraph of `R₁ ⊔ R₂` spanned by families
   `c₁ : ι₁ → R₁.ConnectedComponent` and `c₂ : ι₂ → R₂.ConnectedComponent`, together with
   membership and adjacency characterizations (`mem_unionComponents_verts_iff`,
   `unionComponents_adj_iff`) and
   `PaperLib.SimpleGraph.exists_twoMatching_spanningCoe_of_not_isContractingWith`.
2. **Slot tagging and balanced cluster splitting**:
   `PaperLib.Combinatorics.Regularity.tagSlots` assigns distinct duplicate-free half-cluster slots
   in `ι × Fin 2` to every oriented edge copy of a `2`-matching
   (`PaperLib.Combinatorics.Regularity.tagSlots_spec`), and
   `PaperLib.Combinatorics.Regularity.splitClusters` carves each cluster `Vfam x` into a disjoint
   reservoir `Res x` and two subclusters `M (x, 0), M (x, 1)` plus connector blocks `Sub x` of
   common size `m'`.
3. **Single-component cycle lifting**:
   `PaperLib.SimpleGraph.connectComponentStep` extracts alternating paths (`>= 2 * (m' - 4 * k)`)
   in all matched slot pairs assigned to a single monochromatic component `c`, closes `1`-edge
   components directly, and glues `s >= 2` segments around a cycle through `Res` via
   `SimpleGraph.exists_path_via_reservoirs` and `SimpleGraph.walk_append_ring`.

## Main declarations

* `PaperLib.SimpleGraph.unionComponents`, `PaperLib.SimpleGraph.unionComponents_def`,
  `PaperLib.SimpleGraph.mem_unionComponents_verts_iff`,
  `PaperLib.SimpleGraph.unionComponents_adj_iff`:
  union subgraph of monochromatic components of `R₁` and `R₂` and its API.
* `PaperLib.SimpleGraph.exists_twoMatching_spanningCoe_of_not_isContractingWith`: Tutte–Berge lower
  bound for `2`-matchings on `H.spanningCoe`.
* `PaperLib.Combinatorics.Regularity.tagSlots`, `PaperLib.Combinatorics.Regularity.tagSlots_nil`,
  `PaperLib.Combinatorics.Regularity.tagSlots_cons`,
  `PaperLib.Combinatorics.Regularity.tagSlots_spec`: disjoint `ι × Fin 2` endpoint slot
  assignment for edge lists with vertex multiplicity at most `2`.
* `PaperLib.Combinatorics.Regularity.splitClusters`: balanced disjoint decomposition of clusters
  into reservoirs and paired subclusters.
* `PaperLib.SimpleGraph.connectComponentStep`: single-component generalized cycle extraction with
  arbitrary `(ε', d')`-regularity parameters and explicit reservoir usage budget `B`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Section 1: Monochromatic Component Unions and the Spanning-Coe Tutte–Berge Bridge -/

section UnionComponents

/-- The subgraph of `R₁ ⊔ R₂` formed by the union of indexed families `c₁` of connected components
of `R₁` and `c₂` of connected components of `R₂`. -/
@[expose] def unionComponents {V ι₁ ι₂ : Type*} (R₁ R₂ : SimpleGraph V)
    (c₁ : ι₁ → R₁.ConnectedComponent) (c₂ : ι₂ → R₂.ConnectedComponent) :
    (R₁ ⊔ R₂).Subgraph :=
  (⨆ i : ι₁, (c₁ i).toSubgraph.map (Hom.ofLE le_sup_left)) ⊔
    (⨆ j : ι₂, (c₂ j).toSubgraph.map (Hom.ofLE le_sup_right))

/-- Definitional unfolding of `PaperLib.SimpleGraph.unionComponents`. -/
theorem unionComponents_def {V ι₁ ι₂ : Type*} (R₁ R₂ : SimpleGraph V)
    (c₁ : ι₁ → R₁.ConnectedComponent) (c₂ : ι₂ → R₂.ConnectedComponent) :
    unionComponents R₁ R₂ c₁ c₂ =
      (⨆ i : ι₁, (c₁ i).toSubgraph.map (Hom.ofLE le_sup_left)) ⊔
        (⨆ j : ι₂, (c₂ j).toSubgraph.map (Hom.ofLE le_sup_right)) := rfl

/-- Membership characterization for vertices of `PaperLib.SimpleGraph.unionComponents`. -/
@[grind =]
theorem mem_unionComponents_verts_iff {V ι₁ ι₂ : Type*} {R₁ R₂ : SimpleGraph V}
    {c₁ : ι₁ → R₁.ConnectedComponent} {c₂ : ι₂ → R₂.ConnectedComponent} {v : V} :
    v ∈ (unionComponents R₁ R₂ c₁ c₂).verts ↔
      (∃ i : ι₁, v ∈ (c₁ i).supp) ∨ (∃ j : ι₂, v ∈ (c₂ j).supp) := by
  simp [unionComponents_def, Subgraph.verts_sup, Subgraph.verts_iSup, Subgraph.map_verts]

/-- Adjacency characterization for `PaperLib.SimpleGraph.unionComponents`. -/
@[grind =]
theorem unionComponents_adj_iff {V ι₁ ι₂ : Type*} {R₁ R₂ : SimpleGraph V}
    {c₁ : ι₁ → R₁.ConnectedComponent} {c₂ : ι₂ → R₂.ConnectedComponent} {u v : V} :
    (unionComponents R₁ R₂ c₁ c₂).Adj u v ↔
      (∃ i : ι₁, u ∈ (c₁ i).supp ∧ R₁.Adj u v) ∨
        (∃ j : ι₂, u ∈ (c₂ j).supp ∧ R₂.Adj u v) := by
  simp only [unionComponents_def, Subgraph.sup_adj, Subgraph.iSup_adj, Subgraph.map_adj]
  constructor
  · rintro (⟨i, x, y, hxy, rfl, rfl⟩ | ⟨j, x, y, hxy, rfl, rfl⟩)
    · exact Or.inl ⟨i, hxy.1, hxy.2.2⟩
    · exact Or.inr ⟨j, hxy.1, hxy.2.2⟩
  · rintro (⟨i, hu, hadj⟩ | ⟨j, hu, hadj⟩)
    · exact Or.inl ⟨i, u, v, ⟨hu, (c₁ i).mem_supp_of_adj_mem_supp hu hadj, hadj⟩, rfl, rfl⟩
    · exact Or.inr ⟨j, u, v, ⟨hu, (c₂ j).mem_supp_of_adj_mem_supp hu hadj, hadj⟩, rfl, rfl⟩

/-- Computable decidability of adjacency in `PaperLib.SimpleGraph.unionComponents`. -/
instance instDecidableRelUnionComponentsAdj {V ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (R₁ R₂ : SimpleGraph V)
    [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
    (c₁ : ι₁ → R₁.ConnectedComponent) (c₂ : ι₂ → R₂.ConnectedComponent)
    [∀ i u, Decidable (u ∈ (c₁ i).supp)] [∀ j u, Decidable (u ∈ (c₂ j).supp)] :
    DecidableRel (unionComponents R₁ R₂ c₁ c₂).Adj :=
  fun _ _ ↦ decidable_of_iff' _ unionComponents_adj_iff

/-- Computable decidability of adjacency in
`(PaperLib.SimpleGraph.unionComponents ...).spanningCoe`. -/
instance instDecidableRelUnionComponentsSpanningCoeAdj {V ι₁ ι₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] (R₁ R₂ : SimpleGraph V)
    [DecidableRel R₁.Adj] [DecidableRel R₂.Adj]
    (c₁ : ι₁ → R₁.ConnectedComponent) (c₂ : ι₂ → R₂.ConnectedComponent)
    [∀ i u, Decidable (u ∈ (c₁ i).supp)] [∀ j u, Decidable (u ∈ (c₂ j).supp)] :
    DecidableRel (unionComponents R₁ R₂ c₁ c₂).spanningCoe.Adj :=
  instDecidableRelUnionComponentsAdj R₁ R₂ c₁ c₂

/-- If no vertex subset `S ⊆ H.verts` is `c`-contracting in `H.spanningCoe`, then `H.spanningCoe`
admits a `2`-matching of size at least `H.verts.ncard - c`. -/
theorem exists_twoMatching_spanningCoe_of_not_isContractingWith {V : Type*} [Fintype V]
    {G : SimpleGraph V} (H : G.Subgraph) [DecidableRel H.spanningCoe.Adj] {c : ℝ}
    (hnot : ∀ S : Finset V, (S : Set V) ⊆ H.verts → ¬ H.spanningCoe.IsContractingWith c S) :
    ∃ w : Sym2 V → ℕ, H.spanningCoe.IsTwoMatching w ∧
      (H.verts.ncard : ℝ) - c ≤ (H.spanningCoe.twoMatchingSize w : ℝ) := by
  classical
  have : Fintype H.verts := Fintype.ofFinite H.verts
  have hnot_coe : ∀ S : Finset H.verts, ¬ H.coe.IsContractingWith c S := by
    intro S hS
    let S' : Finset V := S.image Subtype.val
    have hS'_sub : (S' : Set V) ⊆ H.verts := by
      intro x hx
      rw [Finset.coe_image, Set.mem_image] at hx
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := hx
      exact hy
    refine hnot S' hS'_sub ⟨?_, ?_⟩
    · intro x hx y hy hne hadj
      rw [Finset.coe_image, Set.mem_image] at hx hy
      obtain ⟨x₀, hx₀, rfl⟩ := hx
      obtain ⟨y₀, hy₀, rfl⟩ := hy
      exact hS.1 hx₀ hy₀ (fun h ↦ hne (congrArg Subtype.val h)) hadj
    · have hcardS : #S' = #S := Finset.card_image_of_injective S Subtype.val_injective
      have hcardN : #(H.spanningCoe.externalNeighbors S') = #(H.coe.externalNeighbors S) := by
        refine Finset.card_bij (fun x hx ↦ ⟨x, ?_⟩) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
        · obtain ⟨_, u, hu, hadj⟩ := mem_externalNeighbors_iff.mp hx
          exact hadj.snd_mem
        · obtain ⟨hxS', u, hu, hadj⟩ := mem_externalNeighbors_iff.mp hx
          rw [Finset.mem_image] at hu
          obtain ⟨u₀, hu₀, rfl⟩ := hu
          exact mem_externalNeighbors_iff.mpr
            ⟨fun h ↦ hxS' (Finset.mem_image_of_mem _ h), u₀, hu₀, hadj⟩
        · obtain ⟨hyS, u₀, hu₀, hadj⟩ := mem_externalNeighbors_iff.mp hy
          refine ⟨y.1, mem_externalNeighbors_iff.mpr ⟨fun h ↦ ?_, u₀.1,
            Finset.mem_image_of_mem _ hu₀, hadj⟩, Subtype.eta y _⟩
          rw [Finset.mem_image] at h
          obtain ⟨z, hz, hzx⟩ := h
          exact hyS (Subtype.ext hzx.symm ▸ hz)
      have hcon : H.coe.contraction S = H.spanningCoe.contraction S' := by
        rw [contraction_def, contraction_def, hcardS, hcardN]
      exact hcon ▸ hS.2
  obtain ⟨w_coe, hw_coe, hsz_coe⟩ := H.coe.exists_twoMatching_of_not_isContractingWith hnot_coe
  let w : Sym2 V → ℕ := fun e ↦
    ∑ e₀ ∈ H.coe.edgeFinset with Sym2.map Subtype.val e₀ = e, w_coe e₀
  have hinj : Function.Injective (Sym2.map (Subtype.val : H.verts → V)) := by
    intro e₁ e₂ h
    induction e₁ using Sym2.ind with
    | h x₁ y₁ =>
      induction e₂ using Sym2.ind with
      | h x₂ y₂ =>
        change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [Subtype.ext hx, Subtype.ext hy]
        · rw [Subtype.ext hx, Subtype.ext hy, Sym2.eq_swap]
  have hw_eval : ∀ e₀ : Sym2 H.verts, e₀ ∈ H.coe.edgeSet →
      w (Sym2.map Subtype.val e₀) = w_coe e₀ := by
    intro e₀ he₀
    have he₀f : e₀ ∈ H.coe.edgeFinset := H.coe.mem_edgeFinset.mpr he₀
    have hfilt : (H.coe.edgeFinset.filter fun e₁ ↦
        Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₀) = {e₀} := by
      ext e₁
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ hinj h.2, fun h ↦ ⟨h ▸ he₀f, h ▸ rfl⟩⟩
    simp [w, hfilt]
  have hw_edge : ∀ e, e ∉ H.spanningCoe.edgeSet → w e = 0 := fun e he ↦ by
    dsimp [w]
    refine Finset.sum_eq_zero fun e₀ he₀ ↦ ?_
    rw [Finset.mem_filter, H.coe.mem_edgeFinset] at he₀
    rcases he₀ with ⟨he₀, rfl⟩
    exfalso; apply he
    induction e₀ using Sym2.ind with
    | h x y =>
      rw [H.coe.mem_edgeSet] at he₀
      exact H.spanningCoe.mem_edgeSet.mpr he₀
  have hw_le : ∀ e, w e ≤ 2 := fun e ↦ by
    by_cases he : ∃ e₀ ∈ H.coe.edgeFinset, Sym2.map Subtype.val e₀ = e
    · obtain ⟨e₀, he₀, rfl⟩ := he
      rw [hw_eval e₀ (H.coe.mem_edgeFinset.mp he₀)]
      exact hw_coe.le_two e₀
    · push Not at he
      dsimp [w]
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le 2
      · intro e₀ he₀
        rw [Finset.mem_filter] at he₀
        exact (he e₀ he₀.1 he₀.2).elim
  have hw_deg : ∀ v, ∑ u ∈ H.spanningCoe.neighborFinset v, w s(v, u) ≤ 2 := by
    intro v
    by_cases hv : v ∈ H.verts
    · let v₀ : H.verts := ⟨v, hv⟩
      have hsub : ∑ u ∈ H.spanningCoe.neighborFinset v, w s(v, u) =
          ∑ u₀ ∈ @neighborFinset (↑H.verts) H.coe v₀
            (Subtype.fintype (Membership.mem (H.coe.neighborSet v₀))), w_coe s(v₀, u₀) := by
        refine Finset.sum_bij (fun u hu ↦ ⟨u, ?_⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          ?_ ?_
        · exact ((H.spanningCoe.mem_neighborFinset v u).mp hu).snd_mem
        · intro u hu
          rw [mem_neighborFinset]
          exact (H.spanningCoe.mem_neighborFinset v u).mp hu
        · intro u₀ hu₀
          rw [mem_neighborFinset] at hu₀
          exact ⟨u₀.1, (H.spanningCoe.mem_neighborFinset v u₀.1).mpr hu₀, Subtype.eta u₀ _⟩
        · intro u hu
          have hadj : H.Adj v u := (H.spanningCoe.mem_neighborFinset v u).mp hu
          exact hw_eval s(v₀, ⟨u, hadj.snd_mem⟩) hadj
      rw [hsub]
      exact hw_coe.sum_neighborFinset_le_two v₀
    · have hnb : H.spanningCoe.neighborFinset v = ∅ := by
        ext u
        simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
        intro hadj
        exact hv hadj.fst_mem
      simp [hnb]
  have hsize : H.spanningCoe.twoMatchingSize w = H.coe.twoMatchingSize w_coe := by
    rw [twoMatchingSize_def, twoMatchingSize_def]
    refine (Finset.sum_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_ ?_).symm
    · intro e₀ he₀
      induction e₀ using Sym2.ind with
      | h x y =>
        rw [H.coe.mem_edgeFinset, H.coe.mem_edgeSet] at he₀
        exact H.spanningCoe.mem_edgeFinset.mpr (H.spanningCoe.mem_edgeSet.mpr he₀)
    · intro e₁ _ e₂ _ h
      exact hinj h
    · intro e he
      rw [H.spanningCoe.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h x y =>
        rw [H.spanningCoe.mem_edgeSet] at he
        exact ⟨s(⟨x, he.fst_mem⟩, ⟨y, he.snd_mem⟩), H.coe.mem_edgeFinset.mpr he, rfl⟩
    · intro e₀ he₀
      exact (hw_eval e₀ (H.coe.mem_edgeFinset.mp he₀)).symm
  have hncard : H.verts.ncard = Fintype.card H.verts :=
    (Nat.card_coe_set_eq H.verts).symm.trans Nat.card_eq_fintype_card
  refine ⟨w, ⟨hw_edge, hw_le, hw_deg⟩, ?_⟩
  rw [hsize, hncard]
  exact hsz_coe

end UnionComponents

end PaperLib.SimpleGraph

/-! ### Section 2: Endpoint Slot Tagging and Cluster Splitting -/

namespace PaperLib.Combinatorics.Regularity

section SlotAndClusterSplit

/-- Assigns a `Fin 2` half-cluster slot to each endpoint in a tagged list of cluster pairs,
tracking endpoint usage counts in `used : ι → ℕ`. -/
@[expose] def tagSlots {α ι : Type*} [DecidableEq ι] (used : ι → ℕ) :
    List (α × (ι × ι)) → List (α × ((ι × Fin 2) × (ι × Fin 2)))
  | [] => []
  | (tag, (a, b)) :: rest =>
    let used' : ι → ℕ := fun z ↦ used z + (if z = a then 1 else 0) + (if z = b then 1 else 0)
    (tag, (⟨a, ⟨used a % 2, Nat.mod_lt _ (by decide)⟩⟩,
      ⟨b, ⟨used b % 2, Nat.mod_lt _ (by decide)⟩⟩)) :: tagSlots used' rest

/-- Evaluation of `PaperLib.Combinatorics.Regularity.tagSlots` on the empty list. -/
@[simp, grind =]
theorem tagSlots_nil {α ι : Type*} [DecidableEq ι] (used : ι → ℕ) :
    tagSlots (α := α) used [] = [] := rfl

/-- Evaluation of `PaperLib.Combinatorics.Regularity.tagSlots` on `cons`. -/
@[simp, grind =]
theorem tagSlots_cons {α ι : Type*} [DecidableEq ι] (used : ι → ℕ)
    (tag : α) (a b : ι) (rest : List (α × (ι × ι))) :
    tagSlots used ((tag, (a, b)) :: rest) =
      (tag, (⟨a, ⟨used a % 2, Nat.mod_lt _ (by decide)⟩⟩,
        ⟨b, ⟨used b % 2, Nat.mod_lt _ (by decide)⟩⟩)) ::
        tagSlots (fun z ↦ used z + (if z = a then 1 else 0) + (if z = b then 1 else 0)) rest :=
  rfl

/-- Length preservation for `PaperLib.Combinatorics.Regularity.tagSlots`. -/
@[simp, grind =]
theorem tagSlots_length {α ι : Type*} [DecidableEq ι] (used : ι → ℕ)
    (L : List (α × (ι × ι))) :
    (tagSlots used L).length = L.length := by
  induction L generalizing used with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨tag, a, b⟩
    simp [tagSlots_cons, ih]

private lemma tagSlots_rest_cnt {α ι : Type*} [DecidableEq ι] (tag : α) (a b : ι) (hab : a ≠ b)
    (rest : List (α × (ι × ι))) (used : ι → ℕ)
    (hcnt : ∀ v : ι,
      used v + ((tag, (a, b)) :: rest).countP (fun p ↦ decide (p.2.1 = v ∨ p.2.2 = v)) ≤ 2) :
    ∀ v : ι,
      (used v + (if v = a then 1 else 0) + (if v = b then 1 else 0)) +
        rest.countP (fun p ↦ decide (p.2.1 = v ∨ p.2.2 = v)) ≤ 2 := by
  intro v
  have hv := hcnt v
  rw [List.countP_cons] at hv
  by_cases hva : a = v <;> by_cases hvb : b = v
  · exact (hab (hva.trans hvb.symm)).elim
  · have hdec : decide (a = v ∨ b = v) = true := decide_eq_true (Or.inl hva)
    have h1 : (if v = a then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ (h hva.symm).elim
    have h2 : (if v = b then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hvb h.symm).elim
    rw [hdec] at hv; rw [h1, h2]
    simp only [↓reduceIte] at hv
    omega
  · have hdec : decide (a = v ∨ b = v) = true := decide_eq_true (Or.inr hvb)
    have h1 : (if v = a then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hva h.symm).elim
    have h2 : (if v = b then 1 else 0) = 1 := ite_eq_left_iff.mpr fun h ↦ (h hvb.symm).elim
    rw [hdec] at hv; rw [h1, h2]
    simp only [↓reduceIte] at hv
    omega
  · have hdec : decide (a = v ∨ b = v) = false := decide_eq_false (not_or.mpr ⟨hva, hvb⟩)
    have h1 : (if v = a then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hva h.symm).elim
    have h2 : (if v = b then 1 else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ (hvb h.symm).elim
    rw [hdec] at hv; rw [h1, h2]
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    omega

private lemma tagSlots_mem_le {α ι : Type*} [DecidableEq ι] :
    ∀ (L : List (α × (ι × ι))) (used : ι → ℕ),
      (∀ p ∈ L, p.2.1 ≠ p.2.2) →
      (∀ v : ι, used v + L.countP (fun p ↦ decide (p.2.1 = v ∨ p.2.2 = v)) ≤ 2) →
      ∀ x ∈ (tagSlots used L).flatMap (fun q ↦ [q.2.1, q.2.2]), used x.1 ≤ x.2.1 := by
  intro L
  induction L with
  | nil => simp
  | cons hd rest ih =>
    intro used hne hcnt x hx
    rcases hd with ⟨tag, a, b⟩
    have hab : a ≠ b := hne (tag, (a, b)) (by simp)
    have hrest_ne : ∀ p ∈ rest, p.2.1 ≠ p.2.2 := fun p hp ↦ hne p (by simp [hp])
    let used' : ι → ℕ := fun z ↦ used z + (if z = a then 1 else 0) + (if z = b then 1 else 0)
    have hrest := tagSlots_rest_cnt tag a b hab rest used hcnt
    simp only [tagSlots_cons, List.flatMap_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hmem
    · have ha := hcnt a
      rw [List.countP_cons] at ha
      simp only [decide_eq_true_eq, true_or, ↓reduceIte] at ha
      dsimp; omega
    · have hb := hcnt b
      rw [List.countP_cons] at hb
      simp only [decide_eq_true_eq, or_true, ↓reduceIte] at hb
      dsimp; omega
    · have hle := ih used' hrest_ne hrest x hmem
      have : used x.1 ≤ used' x.1 := by dsimp [used']; omega
      exact this.trans hle

/-- If every edge in `L` has distinct endpoints and each vertex appears at most `2 - used v`
times, then `PaperLib.Combinatorics.Regularity.tagSlots used L` preserves length and tags while
producing a duplicate-free list of slot endpoints `ι × Fin 2`. -/
theorem tagSlots_spec {α ι : Type*} [DecidableEq ι] (L : List (α × (ι × ι))) :
    ∀ (used : ι → ℕ),
      (∀ p ∈ L, p.2.1 ≠ p.2.2) →
      (∀ v : ι, used v + L.countP (fun p ↦ decide (p.2.1 = v ∨ p.2.2 = v)) ≤ 2) →
      let out := tagSlots used L
      out.length = L.length ∧
      (out.flatMap fun q ↦ [q.2.1, q.2.2]).Nodup ∧
      ∀ (j : Fin out.length),
        let q := out[j]
        let p := L[j.1]'(by rw [← tagSlots_length used L]; exact j.2)
        q.1 = p.1 ∧ q.2.1.1 = p.2.1 ∧ q.2.2.1 = p.2.2 := by
  induction L with
  | nil =>
    intro used _ _
    simp
  | cons hd rest ih =>
    intro used hne hcnt
    rcases hd with ⟨tag, a, b⟩
    have hab : a ≠ b := hne (tag, (a, b)) (by simp)
    let used' : ι → ℕ := fun z ↦ used z + (if z = a then 1 else 0) + (if z = b then 1 else 0)
    have hrest_ne : ∀ p ∈ rest, p.2.1 ≠ p.2.2 := fun p hp ↦ hne p (by simp [hp])
    have hrest_cnt := tagSlots_rest_cnt tag a b hab rest used hcnt
    obtain ⟨_, hnd, hj⟩ := ih used' hrest_ne hrest_cnt
    have ha_lt : used a < 2 := by
      have ha := hcnt a
      rw [List.countP_cons] at ha
      simp only [decide_eq_true_eq, true_or, ↓reduceIte] at ha
      omega
    have hb_lt : used b < 2 := by
      have hb := hcnt b
      rw [List.countP_cons] at hb
      simp only [decide_eq_true_eq, or_true, ↓reduceIte] at hb
      omega
    let pa : ι × Fin 2 := ⟨a, ⟨used a % 2, Nat.mod_lt _ (by decide)⟩⟩
    let pb : ι × Fin 2 := ⟨b, ⟨used b % 2, Nat.mod_lt _ (by decide)⟩⟩
    have hpa_not : pa ∉ (tagSlots used' rest).flatMap (fun q ↦ [q.2.1, q.2.2]) := fun hmem ↦ by
      have hge := tagSlots_mem_le rest used' hrest_ne hrest_cnt pa hmem
      dsimp [pa, used'] at hge
      have hne_ba : a ≠ b := hab
      simp only [↓reduceIte, hne_ba, add_zero] at hge
      have hmod : used a % 2 = used a := Nat.mod_eq_of_lt ha_lt
      omega
    have hpb_not : pb ∉ (tagSlots used' rest).flatMap (fun q ↦ [q.2.1, q.2.2]) := fun hmem ↦ by
      have hge := tagSlots_mem_le rest used' hrest_ne hrest_cnt pb hmem
      dsimp [pb, used'] at hge
      have hne_ba : b ≠ a := hab.symm
      simp only [hne_ba, ↓reduceIte, add_zero] at hge
      have hmod : used b % 2 = used b := Nat.mod_eq_of_lt hb_lt
      omega
    have hpab : pa ≠ pb := fun h ↦ hab (congrArg Prod.fst h)
    refine ⟨tagSlots_length _ _, ?_, ?_⟩
    · simp only [tagSlots_cons, List.flatMap_cons, List.cons_append, List.nil_append,
        List.nodup_cons, List.mem_cons]
      refine ⟨?_, hpb_not, hnd⟩
      rintro (h | hmem)
      · exact hpab h
      · exact hpa_not hmem
    · intro j
      cases j using Fin.cases with
      | zero => simp
      | succ j' => simpa using hj j'

/-- Decomposes pairwise disjoint clusters `Vfam : ι → Finset V` of size `m` into reservoirs
`Res x` of size `resSize`, paired disjoint subclusters `M (x, 0), M (x, 1)` of size `m'`, and
connector blocks `Sub x` containing `Res x` of size `m'`. -/
theorem splitClusters {V ι : Type*}
    (Vfam : ι → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (Vfam i) (Vfam j))
    (m resSize m' : ℕ) (hcard : ∀ i, #(Vfam i) = m) (hsplit : 2 * m' + resSize ≤ m)
    (hres : resSize ≤ m') :
    ∃ (Res : ι → Finset V) (M : ι × Fin 2 → Finset V) (Sub : ι → Finset V),
      (∀ x, Res x ⊆ Vfam x ∧ #(Res x) = resSize) ∧
      (∀ p, M p ⊆ Vfam p.1 ∧ #(M p) = m') ∧
      (∀ x, Res x ⊆ Sub x ∧ Sub x ⊆ Vfam x ∧ #(Sub x) = m') ∧
      (Pairwise fun p q ↦ Disjoint (M p) (M q)) ∧
      (∀ p x, Disjoint (M p) (Res x)) ∧
      (Pairwise fun x y ↦ Disjoint (Sub x) (Sub y)) := by
  classical
  have h1 : ∀ x : ι, ∃ R ⊆ Vfam x, #R = resSize :=
    fun x ↦ exists_subset_card_eq (by rw [hcard x]; omega)
  choose Res hRes_sub hRes_card using h1
  have h2 : ∀ x : ι, ∃ A ⊆ Vfam x \ Res x, #A = m' := fun x ↦ by
    refine exists_subset_card_eq ?_
    rw [card_sdiff_of_subset (hRes_sub x), hcard x, hRes_card x]
    omega
  choose M0 hM0_sub hM0_card using h2
  have h3 : ∀ x : ι, ∃ B ⊆ (Vfam x \ Res x) \ M0 x, #B = m' := fun x ↦ by
    refine exists_subset_card_eq ?_
    rw [card_sdiff_of_subset (hM0_sub x), card_sdiff_of_subset (hRes_sub x), hcard x, hRes_card x,
      hM0_card x]
    omega
  choose M1 hM1_sub hM1_card using h3
  have h4 : ∀ x : ι, ∃ E ⊆ Vfam x \ Res x, #E = m' - resSize := fun x ↦ by
    refine exists_subset_card_eq ?_
    rw [card_sdiff_of_subset (hRes_sub x), hcard x, hRes_card x]
    omega
  choose Extra hEx_sub hEx_card using h4
  let M : ι × Fin 2 → Finset V := fun p ↦ if p.2 = 0 then M0 p.1 else M1 p.1
  let Sub : ι → Finset V := fun x ↦ Res x ∪ Extra x
  refine ⟨Res, M, Sub, fun x ↦ ⟨hRes_sub x, hRes_card x⟩, fun ⟨x, s⟩ ↦ ?_,
    fun x ↦ ⟨subset_union_left, union_subset (hRes_sub x) ((hEx_sub x).trans sdiff_subset), ?_⟩,
    ?_, ?_, fun x y hxy ↦ (hdisj hxy).mono (union_subset (hRes_sub x) ((hEx_sub x).trans
      sdiff_subset)) (union_subset (hRes_sub y) ((hEx_sub y).trans sdiff_subset))⟩
  · fin_cases s
    · exact ⟨(hM0_sub x).trans sdiff_subset, hM0_card x⟩
    · exact ⟨(hM1_sub x).trans (sdiff_subset.trans sdiff_subset), hM1_card x⟩
  · have hd : Disjoint (Res x) (Extra x) :=
      Finset.disjoint_right.mpr fun z hz ↦ (mem_sdiff.mp (hEx_sub x hz)).2
    rw [card_union_of_disjoint hd, hRes_card x, hEx_card x]; omega
  · rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ hne
    by_cases hx : x₁ = x₂
    · subst hx
      have hs : s₁ ≠ s₂ := fun h ↦ hne (congrArg (Prod.mk x₁) h)
      fin_cases s₁ <;> fin_cases s₂
      · exact absurd rfl hs
      · exact Finset.disjoint_right.mpr fun z hz ↦ (mem_sdiff.mp (hM1_sub x₁ hz)).2
      · exact Finset.disjoint_left.mpr fun z hz ↦ (mem_sdiff.mp (hM1_sub x₁ hz)).2
      · exact absurd rfl hs
    · have hMsub : ∀ x s, M ⟨x, s⟩ ⊆ Vfam x := fun x s ↦ by
        fin_cases s
        · exact (hM0_sub x).trans sdiff_subset
        · exact (hM1_sub x).trans (sdiff_subset.trans sdiff_subset)
      exact (hdisj hx).mono (hMsub x₁ s₁) (hMsub x₂ s₂)
  · rintro ⟨x₁, s₁⟩ x₂
    by_cases hx : x₁ = x₂
    · subst hx
      fin_cases s₁
      · exact Finset.disjoint_left.mpr fun z hz ↦ (mem_sdiff.mp (hM0_sub x₁ hz)).2
      · exact Finset.disjoint_left.mpr fun z hz ↦
          (mem_sdiff.mp (sdiff_subset (hM1_sub x₁ hz))).2
    · have hMsub : M ⟨x₁, s₁⟩ ⊆ Vfam x₁ := by
        fin_cases s₁
        · exact (hM0_sub x₁).trans sdiff_subset
        · exact (hM1_sub x₁).trans (sdiff_subset.trans sdiff_subset)
      exact (hdisj hx).mono hMsub (hRes_sub x₂)

end SlotAndClusterSplit

end PaperLib.Combinatorics.Regularity

/-! ### Section 3: Single-Component Cycle Lifting -/

namespace PaperLib.SimpleGraph

section ComponentLifting

private lemma mem_support_tail_dropLast_ne_endpoints {V : Type*} {G : SimpleGraph V} {a b : V}
    (q : G.Walk a b) (hq_path : q.IsPath) (hq_len : 1 ≤ q.length)
    {x : V} (hx : x ∈ q.support.tail.dropLast) : x ≠ a ∧ x ≠ b := by
  have hx_tail : x ∈ q.support.tail := List.dropLast_subset _ hx
  have ha_not : x ≠ a := fun h ↦ by
    subst h
    cases q with
    | nil => simp at hq_len
    | cons _ q' =>
      rw [Walk.support_cons, List.tail_cons] at hx_tail
      exact ((Walk.cons_isPath_iff _ _).mp hq_path).2 hx_tail
  have hb_not : x ≠ b := by
    intro h; subst h
    have hnot_nil : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr hq_len
    have hne : q.support.tail ≠ [] := by
      cases q with
      | nil => exact (hnot_nil .nil).elim
      | cons _ _ => simp
    have hconcat : q.support.tail = q.support.tail.dropLast ++ [x] := by
      simpa using (List.dropLast_concat_getLast hne).symm.trans (by
        congr 1; simp [Walk.getLast_support])
    have hnd : q.support.tail.Nodup := hq_path.support_nodup.tail
    rw [hconcat, List.nodup_append] at hnd
    exact hnd.2.2 x hx x (List.mem_singleton_self x) rfl
  exact ⟨ha_not, hb_not⟩

private lemma pref_suff_subsets {V : Type*} [DecidableEq V]
    {A B : Finset V} {m' k l : ℕ} {L : List V} (hkm : 4 * k ≤ m') (hl : m' - 2 * k ≤ l)
    (hL_len : L.length = 2 * l) (hL_nd : L.Nodup)
    (hL_alt : ∀ (i : ℕ) (hi : i < L.length), L[i] ∈ if i % 2 = 0 then A else B) :
    let Pref : Finset V := (Finset.univ : Finset (Fin k)).image fun i ↦
      L[2 * i.1]'(by rw [hL_len]; have := i.isLt; omega)
    let Suff : Finset V := (Finset.univ : Finset (Fin k)).image fun j ↦
      L[2 * (l - k + j.1) + 1]'(by rw [hL_len]; have := j.isLt; omega)
    Pref ⊆ A ∧ Suff ⊆ B ∧ #Pref = k ∧ #Suff = k ∧
    (∀ u ∈ Pref, ∃ i < k, ∃ (hi : 2 * i < L.length), L[2 * i]'hi = u) ∧
    (∀ v ∈ Suff, ∃ j, l - k ≤ j ∧ j < l ∧ ∃ (hj : 2 * j + 1 < L.length),
      L[2 * j + 1]'hj = v) := by
  classical
  have hkl : 2 * k ≤ l := by omega
  intro Pref Suff
  have hPref_sub : Pref ⊆ A := by
    intro u hu
    rw [mem_image] at hu
    obtain ⟨i, -, rfl⟩ := hu
    simpa using hL_alt (2 * i.1) (by rw [hL_len]; have := i.isLt; omega)
  have hSuff_sub : Suff ⊆ B := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨j, -, rfl⟩ := hv
    have hmod : (2 * (l - k + j.1) + 1) % 2 ≠ 0 := by omega
    simpa [hmod] using hL_alt (2 * (l - k + j.1) + 1) (by rw [hL_len]; have := j.isLt; omega)
  have hPref_card : #Pref = k := by
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_image_of_injective Finset.univ fun i₁ i₂ heq ↦ ?_
    have hfun : (⟨2 * i₁.1, by rw [hL_len]; have := i₁.isLt; omega⟩ : Fin L.length) =
        ⟨2 * i₂.1, by rw [hL_len]; have := i₂.isLt; omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hL_nd) heq
    exact Fin.ext (by have := congrArg Fin.val hfun; dsimp at this; omega)
  have hSuff_card : #Suff = k := by
    rw [← Fintype.card_fin k, ← Finset.card_univ]
    refine Finset.card_image_of_injective Finset.univ fun j₁ j₂ heq ↦ ?_
    have hfun : (⟨2 * (l - k + j₁.1) + 1, by rw [hL_len]; have := j₁.isLt; omega⟩ :
          Fin L.length) =
        ⟨2 * (l - k + j₂.1) + 1, by rw [hL_len]; have := j₂.isLt; omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hL_nd) heq
    exact Fin.ext (by have := congrArg Fin.val hfun; dsimp at this; omega)
  refine ⟨hPref_sub, hSuff_sub, hPref_card, hSuff_card, ?_, ?_⟩
  · intro u hu
    rw [mem_image] at hu
    obtain ⟨i, -, rfl⟩ := hu
    exact ⟨i.1, i.isLt, by rw [hL_len]; have := i.isLt; omega, rfl⟩
  · intro v hv
    rw [mem_image] at hv
    obtain ⟨j, -, rfl⟩ := hv
    exact ⟨l - k + j.1, by omega, by have := j.isLt; omega,
      by rw [hL_len]; have := j.isLt; omega, rfl⟩

private lemma flatMap_pair_getElem {α : Type*} (L : List (α × α)) (j : Fin L.length)
    (h0 : 2 * j.1 < (L.flatMap fun q ↦ [q.1, q.2]).length)
    (h1 : 2 * j.1 + 1 < (L.flatMap fun q ↦ [q.1, q.2]).length) :
    (L.flatMap fun q ↦ [q.1, q.2])[2 * j.1]'h0 = L[j.1].1 ∧
    (L.flatMap fun q ↦ [q.1, q.2])[2 * j.1 + 1]'h1 = L[j.1].2 := by
  induction L with
  | nil => exact Fin.elim0 j
  | cons hd tl ih =>
    rcases j with ⟨_ | j', hj'⟩
    · simp
    · have h0' : 2 * j' < (tl.flatMap fun q ↦ [q.1, q.2]).length := by
        simp [List.length_flatMap] at h0 ⊢; omega
      have h1' : 2 * j' + 1 < (tl.flatMap fun q ↦ [q.1, q.2]).length := by
        simp [List.length_flatMap] at h1 ⊢; omega
      have ih' := ih ⟨j', by simp at hj'; omega⟩ h0' h1'
      refine ⟨?_, ?_⟩
      · simpa [List.flatMap_cons, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega] using ih'.1
      · simpa [List.flatMap_cons, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 1 + 1 by omega] using ih'.2

private lemma card_inter_res_le_one_of_uniq {V ι : Type*} [DecidableEq V]
    {G' : SimpleGraph V} {Res : ι → Finset V} {Vfam : ι → Finset V}
    {resSize : ℕ} {used_k : Finset V}
    (hVdisj : Pairwise fun i j ↦ Disjoint (Vfam i) (Vfam j))
    (hRes_sub : ∀ x, Res x ⊆ Vfam x ∧ #(Res x) = resSize)
    {a b : V} (q_new : G'.Walk a b) (hqp : q_new.IsPath) (hql : 1 ≤ q_new.length)
    {t_len : ℕ} (idx : Fin t_len → ι) (hidx_inj : Function.Injective idx)
    (hqS : ∀ i : Fin t_len, ∃ v ∈ Res (idx i) \ used_k, v ∈ q_new.support ∧
      ∀ w ∈ q_new.support, w ∈ Res (idx i) \ used_k → w = v)
    (hqm : ∀ x ∈ q_new.support, x = a ∨ x = b ∨ ∃ i : Fin t_len, x ∈ Res (idx i) \ used_k)
    (x : ι) : #(q_new.support.tail.dropLast.toFinset ∩ Res x) ≤ 1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Finset.mem_inter, List.mem_toFinset] at hw₁ hw₂
  obtain ⟨hwa1, hwb1⟩ := mem_support_tail_dropLast_ne_endpoints q_new hqp hql hw₁.1
  obtain ⟨hwa2, hwb2⟩ := mem_support_tail_dropLast_ne_endpoints q_new hqp hql hw₂.1
  rcases hqm w₁ (List.mem_of_mem_tail (List.dropLast_subset _ hw₁.1)) with
    rfl | rfl | ⟨i₁, hi₁⟩
  · exact (hwa1 rfl).elim
  · exact (hwb1 rfl).elim
  · rcases hqm w₂ (List.mem_of_mem_tail (List.dropLast_subset _ hw₂.1)) with
      rfl | rfl | ⟨i₂, hi₂⟩
    · exact (hwa2 rfl).elim
    · exact (hwb2 rfl).elim
    · have hidx1 : idx i₁ = x := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVdisj hne)
          ((hRes_sub _).1 (sdiff_subset hi₁)) ((hRes_sub x).1 hw₁.2)
      have hidx2 : idx i₂ = x := by
        by_contra hne
        exact Finset.disjoint_left.mp (hVdisj hne)
          ((hRes_sub _).1 (sdiff_subset hi₂)) ((hRes_sub x).1 hw₂.2)
      have heqi : i₁ = i₂ := hidx_inj (hidx1.trans hidx2.symm)
      subst heqi
      obtain ⟨_, _, _, hv_uniq⟩ := hqS i₁
      exact (hv_uniq w₁ (List.mem_of_mem_tail (List.dropLast_subset _ hw₁.1)) hi₁).trans
        (hv_uniq w₂ (List.mem_of_mem_tail (List.dropLast_subset _ hw₂.1)) hi₂).symm

private lemma connect_pair_reservoirs {V ι : Type*} [DecidableEq V] {m' resSize : ℕ}
    {ε' d' : ℝ} (G' : SimpleGraph V) [DecidableRel G'.Adj] (R : SimpleGraph ι)
    (c : R.ConnectedComponent) (Vfam Res : ι → Finset V) (M : ι × Fin 2 → Finset V)
    (Sub : ι → Finset V) (used_k : Finset V)
    (hVdisj : Pairwise fun i j ↦ Disjoint (Vfam i) (Vfam j))
    (hRes_sub : ∀ x, Res x ⊆ Vfam x ∧ #(Res x) = resSize)
    (hM_sub : ∀ p, M p ⊆ Vfam p.1 ∧ #(M p) = m')
    (hSub_spec : ∀ x, Res x ⊆ Sub x ∧ Sub x ⊆ Vfam x ∧ #(Sub x) = m')
    (hM_disj : Pairwise fun p q ↦ Disjoint (M p) (M q))
    (hreg_M : ∀ p q, R.Adj p.1 q.1 → G'.IsRegularPair' ε' d' (M p) (M q))
    (hreg_MS : ∀ p y, R.Adj p.1 y → G'.IsRegularPair' ε' d' (M p) (Sub y))
    (hreg_SM : ∀ x q, R.Adj x q.1 → G'.IsRegularPair' ε' d' (Sub x) (M q))
    (hreg_S : ∀ x y, R.Adj x y → G'.IsRegularPair' ε' d' (Sub x) (Sub y))
    (hdε : ε' < d')
    (hres_avail : ∀ x : ι, 2 * ε' * (m' : ℝ) ≤ (#(Res x \ used_k) : ℝ))
    {u_end v_start : ι × Fin 2} (hne_slot : u_end ≠ v_start)
    (hu_mem : u_end.1 ∈ c.supp) (hv_mem : v_start.1 ∈ c.supp)
    (nbr : ι) (hadj_nbr : R.Adj nbr u_end.1)
    {A₀ B_t : Finset V} (hA₀_sub : A₀ ⊆ M u_end) (hB_sub : B_t ⊆ M v_start)
    (hA₀_card : ε' * (m' : ℝ) ≤ (#A₀ : ℝ)) (hB_card : ε' * (m' : ℝ) ≤ (#B_t : ℝ)) :
    ∃ (a_new b_new : V) (q_new : G'.Walk a_new b_new),
      a_new ∈ A₀ ∧ b_new ∈ B_t ∧ q_new.IsPath ∧ 1 ≤ q_new.length ∧
      (∀ w ∈ q_new.support.tail.dropLast, ∃ x, w ∈ Res x \ used_k) ∧
      ∀ x : ι, #(q_new.support.tail.dropLast.toFinset ∩ Res x) ≤ 1 := by
  classical
  by_cases huv : u_end.1 ≠ v_start.1
  · have hreach : R.Reachable u_end.1 v_start.1 := c.reachable_of_mem_supp hu_mem hv_mem
    let p : R.Path u_end.1 v_start.1 := (Nonempty.some hreach).toPath
    have ht : 1 ≤ p.val.length := by
      by_contra h0
      exact huv (Walk.eq_of_length_eq_zero (by omega : p.val.length = 0))
    let t := p.val.length
    let idx : Fin (t + 1) → ι := fun i ↦ p.val.getVert i.1
    have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ Fin.ext
      (p.property.getVert_injOn (by simp; omega) (by simp; omega) h)
    let W : Fin (t + 1) → Finset V := fun i ↦
      if i.1 = 0 then M u_end else if i.1 = t then M v_start else Sub (idx i)
    have hW_zero : ∀ i : Fin (t + 1), i.1 = 0 → W i = M u_end := fun i hi ↦ by
      dsimp only [W]; split_ifs; rfl
    have hW_last : ∀ i : Fin (t + 1), i.1 = t → W i = M v_start := fun i hi ↦ by
      dsimp only [W]; split_ifs
      · omega
      · rfl
    have hW_mid : ∀ i : Fin (t + 1), i.1 ≠ 0 → i.1 ≠ t → W i = Sub (idx i) :=
      fun i h0 ht0 ↦ by
        dsimp only [W]; split_ifs <;> first | omega | rfl
    let idxMid : Fin (t - 1) → ι := fun i ↦ idx ⟨i.1 + 1, by omega⟩
    have hidxMid_inj : Function.Injective idxMid := fun i₁ i₂ h ↦ by
      have hfin := hidx_inj h
      exact Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega)
    let S : Fin (t - 1) → Finset V := fun i ↦ Res (idxMid i) \ used_k
    have hW_sub_V : ∀ i : Fin (t + 1), W i ⊆ Vfam (idx i) := fun i ↦ by
      dsimp only [W]
      split_ifs with h0 ht0
      · have hi : idx i = u_end.1 := by simp [idx, h0]
        rw [hi]; exact (hM_sub u_end).1
      · have hi : idx i = v_start.1 := by simp [idx, ht0, t]
        rw [hi]; exact (hM_sub v_start).1
      · exact (hSub_spec (idx i)).2.1
    have hW_disj : Pairwise fun i₁ i₂ ↦ Disjoint (W i₁) (W i₂) := fun i₁ i₂ hne ↦
      (hVdisj (hidx_inj.ne hne)).mono (hW_sub_V i₁) (hW_sub_V i₂)
    have hW_card : ∀ i, #(W i) = m' := fun i ↦ by
      dsimp [W]; split_ifs
      · exact (hM_sub u_end).2
      · exact (hM_sub v_start).2
      · exact (hSub_spec _).2.2
    have hW_reg : ∀ i : Fin t,
        G'.IsRegularPair' ε' d' (W i.castSucc) (W i.succ) := fun i ↦ by
      have hadj_R : R.Adj (idx i.castSucc) (idx i.succ) := by
        simpa [idx] using p.val.adj_getVert_succ i.isLt
      have hcast_ne_t : i.castSucc.1 ≠ t := by simp [Fin.val_castSucc]; omega
      have hsucc_ne_0 : i.succ.1 ≠ 0 := by simp [Fin.succ]
      by_cases h0 : i.1 = 0 <;> by_cases ht1 : i.1 + 1 = t
      · rw [hW_zero i.castSucc h0, hW_last i.succ ht1]
        have hidx1 : idx i.castSucc = u_end.1 := by simp [idx, h0]
        have hidx2 : idx i.succ = v_start.1 := by simp [idx, ht1, t]
        rw [hidx1, hidx2] at hadj_R; exact hreg_M _ _ hadj_R
      · rw [hW_zero i.castSucc h0, hW_mid i.succ hsucc_ne_0 ht1]
        have hidx1 : idx i.castSucc = u_end.1 := by simp [idx, h0]
        rw [hidx1] at hadj_R; exact hreg_MS _ _ hadj_R
      · rw [hW_mid i.castSucc h0 hcast_ne_t, hW_last i.succ ht1]
        have hidx2 : idx i.succ = v_start.1 := by simp [idx, ht1, t]
        rw [hidx2] at hadj_R; exact hreg_SM _ _ hadj_R
      · rw [hW_mid i.castSucc h0 hcast_ne_t, hW_mid i.succ hsucc_ne_0 ht1]
        exact hreg_S _ _ hadj_R
    have hW0_eq : W 0 = M u_end := hW_zero 0 rfl
    have hWt_eq : W (Fin.last t) = M v_start := hW_last (Fin.last t) rfl
    have hS_sub : ∀ i : Fin (t - 1), S i ⊆ W ⟨i.1 + 1, by omega⟩ := fun i ↦ by
      rw [hW_mid ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      exact sdiff_subset.trans (hSub_spec _).1
    obtain ⟨a_new, b_new, q_new, ha, hb, hqp, hql, hqS, hqm⟩ :=
      exists_path_via_reservoirs hdε m' t ht W hW_disj hW_card hW_reg
        (hW0_eq ▸ hA₀_sub) (hWt_eq ▸ hB_sub) hA₀_card hB_card S hS_sub
        (fun i ↦ hres_avail (idxMid i))
    have hql1 : 1 ≤ q_new.length := hql ▸ ht
    refine ⟨a_new, b_new, q_new, ha, hb, hqp, hql1, fun w hw ↦ ?_,
      card_inter_res_le_one_of_uniq hVdisj hRes_sub q_new hqp hql1 idxMid hidxMid_inj hqS hqm⟩
    obtain ⟨hwa, hwb⟩ := mem_support_tail_dropLast_ne_endpoints q_new hqp hql1 hw
    rcases hqm w (List.mem_of_mem_tail (List.dropLast_subset _ hw)) with rfl | rfl | ⟨i, hi⟩
    · exact (hwa rfl).elim
    · exact (hwb rfl).elim
    · exact ⟨idxMid i, hi⟩
  · push Not at huv
    have hadj_sym : R.Adj u_end.1 nbr := hadj_nbr.symm
    have hnbr_ne : nbr ≠ u_end.1 := R.ne_of_adj hadj_nbr
    have hnbr_ne_v : nbr ≠ v_start.1 := huv ▸ hnbr_ne
    let W : Fin 3 → Finset V := ![M u_end, Sub nbr, M v_start]
    let S : Fin 1 → Finset V := fun _ ↦ Res nbr \ used_k
    have hW_disj : Pairwise fun i₁ i₂ ↦ Disjoint (W i₁) (W i₂) := by
      intro i₁ i₂ hne
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl hne
      · exact (hVdisj hnbr_ne.symm).mono (hM_sub u_end).1 (hSub_spec nbr).2.1
      · exact hM_disj hne_slot
      · exact (hVdisj hnbr_ne).mono (hSub_spec nbr).2.1 (hM_sub u_end).1
      · exact absurd rfl hne
      · exact (hVdisj hnbr_ne_v).mono (hSub_spec nbr).2.1 (hM_sub v_start).1
      · exact (hM_disj hne_slot).symm
      · exact (hVdisj hnbr_ne_v.symm).mono (hM_sub v_start).1 (hSub_spec nbr).2.1
      · exact absurd rfl hne
    have hW_card : ∀ i, #(W i) = m' := fun i ↦ by
      fin_cases i
      · exact (hM_sub u_end).2
      · exact (hSub_spec nbr).2.2
      · exact (hM_sub v_start).2
    have hW_reg : ∀ i : Fin 2, G'.IsRegularPair' ε' d' (W i.castSucc) (W i.succ) := by
      intro i; fin_cases i
      · exact hreg_MS u_end nbr hadj_sym
      · exact hreg_SM nbr v_start (huv ▸ hadj_nbr)
    have hS_sub2 : ∀ i : Fin 1, S i ⊆ W ⟨i.1 + 1, by omega⟩ := fun i ↦ by
      have hi1 : (⟨i.1 + 1, by omega⟩ : Fin 3) = 1 :=
        Fin.ext (by have := i.isLt; dsimp; omega)
      rw [hi1]
      exact sdiff_subset.trans (hSub_spec nbr).1
    obtain ⟨a_new, b_new, q_new, ha, hb, hqp, hql, hqS, hqm⟩ :=
      exists_path_via_reservoirs hdε m' 2 (by decide) W hW_disj hW_card hW_reg
        hA₀_sub hB_sub hA₀_card hB_card S hS_sub2 (fun _ ↦ hres_avail nbr)
    have hql1 : 1 ≤ q_new.length := by omega
    refine ⟨a_new, b_new, q_new, ha, hb, hqp, hql1, fun w hw ↦ ?_,
      card_inter_res_le_one_of_uniq hVdisj hRes_sub q_new hqp hql1 (fun _ : Fin 1 ↦ nbr)
        (fun i₁ i₂ _ ↦ Fin.ext (by omega)) hqS hqm⟩
    obtain ⟨hwa, hwb⟩ := mem_support_tail_dropLast_ne_endpoints q_new hqp hql1 hw
    rcases hqm w (List.mem_of_mem_tail (List.dropLast_subset _ hw)) with rfl | rfl | ⟨_, hi⟩
    · exact (hwa rfl).elim
    · exact (hwb rfl).elim
    · exact ⟨nbr, hi⟩

/-- Lifts all matched subcluster pairs `edges` lying inside a single connected component `c` of
`R` to a generalized cycle `C` in `G'` of cardinality at least `edges.length * (2 * (m' - 4 * k))`,
consuming at most `edges.length` additional vertices from each reservoir `Res x`, with
reservoir budget `B` satisfying `2 * ε' * m' + B ≤ resSize` and `n₀ + edges.length ≤ B`. -/
theorem connectComponentStep {V ι : Type*} [DecidableEq V] {m' resSize k n₀ : ℕ}
    {ε' d' : ℝ} (G' : SimpleGraph V) [DecidableRel G'.Adj] (R : SimpleGraph ι)
    (c : R.ConnectedComponent)
    (Vfam : ι → Finset V) (Res : ι → Finset V) (M : ι × Fin 2 → Finset V)
    (Sub : ι → Finset V)
    (hVdisj : Pairwise fun i j ↦ Disjoint (Vfam i) (Vfam j))
    (hRes_sub : ∀ x, Res x ⊆ Vfam x ∧ #(Res x) = resSize)
    (hM_sub : ∀ p, M p ⊆ Vfam p.1 ∧ #(M p) = m')
    (hSub_spec : ∀ x, Res x ⊆ Sub x ∧ Sub x ⊆ Vfam x ∧ #(Sub x) = m')
    (hM_disj : Pairwise fun p q ↦ Disjoint (M p) (M q))
    (hMR_disj : ∀ p x, Disjoint (M p) (Res x))
    (hreg_M : ∀ p q, R.Adj p.1 q.1 → G'.IsRegularPair' ε' d' (M p) (M q))
    (hreg_MS : ∀ p y, R.Adj p.1 y → G'.IsRegularPair' ε' d' (M p) (Sub y))
    (hreg_SM : ∀ x q, R.Adj x q.1 → G'.IsRegularPair' ε' d' (Sub x) (M q))
    (hreg_S : ∀ x y, R.Adj x y → G'.IsRegularPair' ε' d' (Sub x) (Sub y))
    (hdε : ε' < d') (hk_pos : 1 ≤ k) (hk_low : ε' * (m' : ℝ) ≤ (k : ℝ))
    (h4k : 4 * k ≤ m') (B : ℕ) (hres_cap : 2 * ε' * (m' : ℝ) + (B : ℝ) ≤ (resSize : ℝ))
    (edges : List ((ι × Fin 2) × (ι × Fin 2)))
    (hedges_nd : (edges.flatMap fun q ↦ [q.1, q.2]).Nodup)
    (hedges_comp : ∀ q ∈ edges, q.1.1 ∈ c.supp ∧ q.2.1 ∈ c.supp ∧ R.Adj q.1.1 q.2.1)
    (used₀ : Finset V) (hused_res : ∀ x, #(used₀ ∩ Res x) ≤ n₀)
    (hn₀ : n₀ + edges.length ≤ B) :
    ∃ (C used₁ : Finset V),
      G'.IsGeneralizedCycle C ∧
      used₀ ⊆ used₁ ∧
      (∀ v ∈ used₁ \ used₀, ∃ x, v ∈ Res x) ∧
      (∀ x, #(used₁ ∩ Res x) ≤ n₀ + edges.length) ∧
      (∀ v ∈ C, (∃ q ∈ edges.flatMap (fun p ↦ [p.1, p.2]), v ∈ M q) ∨ v ∈ used₁ \ used₀) ∧
      edges.length * (2 * (m' - 4 * k)) ≤ #C := by
  classical
  set s := edges.length with hs_def
  rcases Nat.lt_trichotomy s 1 with hs0 | hs1 | hs2
  · have hs_eq : s = 0 := by omega
    refine ⟨∅, used₀, Or.inl rfl, Subset.rfl, fun _ h ↦ by simp at h,
      fun x ↦ (hused_res x).trans (by omega), fun _ h ↦ by simp at h, by simp [hs_eq]⟩
  · have hs_eq : s = 1 := hs1
    obtain ⟨e0, he0_tail⟩ : ∃ e0, edges = [e0] := by
      have hs_len : edges.length = 1 := hs_def.symm.trans hs_eq
      cases edges with
      | nil => simp at hs_len
      | cons hd tl =>
        simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hs_len
        exact ⟨hd, by rw [hs_len]⟩
    have hcomp := hedges_comp e0 (by simp [he0_tail])
    have he0_ne : e0.1 ≠ e0.2 := by
      have := hedges_nd
      simp only [he0_tail, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false] at this
      exact this.1
    obtain ⟨l, L, hl, hL_len, hL_nd, hL_ch, hL_alt⟩ := exists_bipartite_path_of_isRegularPair
      (hM_disj he0_ne) ((hM_sub e0.1).2.trans (hM_sub e0.2).2.symm) (hreg_M e0.1 e0.2 hcomp.2.2)
      hdε (by simpa [(hM_sub e0.1).2] using hk_low) (by rw [(hM_sub e0.1).2]; omega)
    have hl' : m' - 2 * k ≤ l := by simpa [(hM_sub e0.1).2] using hl
    obtain ⟨hPref_sub, hSuff_sub, hPref_card, hSuff_card, hPref_idx, hSuff_idx⟩ :=
      pref_suff_subsets h4k hl' hL_len hL_nd hL_alt
    let Pref : Finset V := (Finset.univ : Finset (Fin k)).image fun i ↦
      L[2 * i.1]'(by rw [hL_len]; have := i.isLt; omega)
    let Suff : Finset V := (Finset.univ : Finset (Fin k)).image fun j ↦
      L[2 * (l - k + j.1) + 1]'(by rw [hL_len]; have := j.isLt; omega)
    obtain ⟨u, huP, v, hvS, hadj⟩ := exists_adj_of_isRegularPair (hreg_M e0.1 e0.2 hcomp.2.2) hdε
      hPref_sub hSuff_sub (by rw [(hM_sub e0.1).2, hPref_card]; exact hk_low)
      (by rw [(hM_sub e0.2).2, hSuff_card]; exact hk_low)
    obtain ⟨i, hi, hi_lt, rfl⟩ := hPref_idx u huP
    obtain ⟨j, hj1, hj2, hj_lt, rfl⟩ := hSuff_idx v hvS
    have h2kl : 2 * k ≤ l := by omega
    have hspan : 3 ≤ (2 * j + 1) - (2 * i) := by omega
    obtain ⟨p, hp_path, hp_len, hp_mem⟩ := walk_of_list_slice G' L hL_ch hL_nd
      ((2 * j + 1) - (2 * i)) (2 * i) (2 * j + 1) rfl (by omega) hj_lt
    let cyc : G'.Walk (L[2 * j + 1]'hj_lt) (L[2 * j + 1]'hj_lt) := Walk.cons hadj.symm p
    have hcyc : cyc.IsCycle := isCycle_of_three_le_length_of_nodup_tail_support
      (by simp [cyc, hp_len]; omega) (by simpa [cyc] using hp_path.support_nodup)
    let C : Finset V := cyc.support.toFinset
    have hGC : G'.IsGeneralizedCycle C :=
      Or.inr (Or.inr (Or.inr ⟨_, cyc, hcyc, by rw [List.coe_toFinset]⟩))
    have hC_sub : ∀ x ∈ C, (∃ q ∈ edges.flatMap (fun p ↦ [p.1, p.2]), x ∈ M q) ∨
        x ∈ used₀ \ used₀ := by
      intro x hx
      rw [List.mem_toFinset, Walk.support_cons, List.mem_cons] at hx
      have hxp : x ∈ p.support := hx.elim (fun h ↦ h ▸ p.end_mem_support) id
      obtain ⟨idx, hidx_lt, _, _, rfl⟩ := hp_mem x hxp
      have hmem : L[idx] ∈ if idx % 2 = 0 then M e0.1 else M e0.2 := hL_alt idx hidx_lt
      by_cases heven : idx % 2 = 0
      · exact Or.inl ⟨e0.1, by simp [he0_tail], by simpa [heven] using hmem⟩
      · exact Or.inl ⟨e0.2, by simp [he0_tail], by simpa [heven] using hmem⟩
    have hC_card : s * (2 * (m' - 4 * k)) ≤ #C := by
      have hp_sub : p.support.toFinset ⊆ C := fun x hx ↦ by
        rw [List.mem_toFinset] at hx ⊢
        simp [cyc, Walk.support_cons, hx]
      have hp_card : #p.support.toFinset = p.support.length :=
        p.support.toFinset_card_of_nodup hp_path.support_nodup
      have hsup_len : p.support.length = p.length + 1 := Walk.length_support p
      have hcard_le := card_le_card hp_sub
      rw [hp_card, hsup_len, hp_len] at hcard_le
      rw [hs_eq, one_mul]; omega
    exact ⟨C, used₀, hGC, Subset.rfl, fun _ h ↦ by simp at h,
      fun x ↦ (hused_res x).trans (by omega), hC_sub, hC_card⟩
  · have hs_ge2 : 2 ≤ s := hs2
    have hs_pos : 0 < s := by omega
    have hflat_len : (edges.flatMap fun q ↦ [q.1, q.2]).length = 2 * s := by
      simp [s, List.length_flatMap, Nat.mul_comm]
    have hflat_get : ∀ j : Fin s,
        (edges.flatMap fun q ↦ [q.1, q.2])[2 * j.1]'(by omega) = (edges[j.1]).1 ∧
        (edges.flatMap fun q ↦ [q.1, q.2])[2 * j.1 + 1]'(by omega) = (edges[j.1]).2 :=
      fun j ↦ flatMap_pair_getElem edges j (by omega) (by omega)
    have hseg : ∀ j : Fin s, ∃ (l : ℕ) (L : List V) (Pref Suff : Finset V),
        m' - 2 * k ≤ l ∧ L.length = 2 * l ∧ L.Nodup ∧ L.IsChain G'.Adj ∧
        (∀ (i : ℕ) (hi : i < L.length),
          L[i] ∈ if i % 2 = 0 then M (edges[j.1]).1 else M (edges[j.1]).2) ∧
        Pref ⊆ M (edges[j.1]).1 ∧ Suff ⊆ M (edges[j.1]).2 ∧
        (#Pref : ℝ) ≥ ε' * (m' : ℝ) ∧ (#Suff : ℝ) ≥ ε' * (m' : ℝ) ∧
        (∀ u ∈ Pref, ∃ i < k, ∃ (hi : 2 * i < L.length), L[2 * i]'hi = u) ∧
        (∀ v ∈ Suff, ∃ i, l - k ≤ i ∧ i < l ∧ ∃ (hi : 2 * i + 1 < L.length),
          L[2 * i + 1]'hi = v) := by
      intro j
      let ej := edges[j.1]
      have hej_comp := hedges_comp ej (List.getElem_mem j.isLt)
      have hej_ne : ej.1 ≠ ej.2 := by
        have hinj := List.nodup_iff_injective_getElem.mp hedges_nd
        intro heq
        have hget_eq :
            (edges.flatMap fun q ↦ [q.1, q.2])[2 * j.1]'(by omega) =
              (edges.flatMap fun q ↦ [q.1, q.2])[2 * j.1 + 1]'(by omega) := by
          rw [(hflat_get j).1, (hflat_get j).2]
          exact heq
        have hfin := @hinj ⟨2 * j.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ hget_eq
        have : 2 * j.1 = 2 * j.1 + 1 := congrArg Fin.val hfin
        omega
      obtain ⟨l, L, hl, hL_len, hL_nd, hL_ch, hL_alt⟩ := exists_bipartite_path_of_isRegularPair
        (hM_disj hej_ne) ((hM_sub ej.1).2.trans (hM_sub ej.2).2.symm)
        (hreg_M ej.1 ej.2 hej_comp.2.2) hdε (by simpa [(hM_sub ej.1).2] using hk_low)
        (by rw [(hM_sub ej.1).2]; omega)
      have hl' : m' - 2 * k ≤ l := by simpa [(hM_sub ej.1).2] using hl
      obtain ⟨hPref_sub, hSuff_sub, hPref_card, hSuff_card, hPref_idx, hSuff_idx⟩ :=
        pref_suff_subsets h4k hl' hL_len hL_nd hL_alt
      let Pref : Finset V := (Finset.univ : Finset (Fin k)).image fun i ↦
        L[2 * i.1]'(by rw [hL_len]; have := i.isLt; have := h4k; have := hl'; omega)
      let Suff : Finset V := (Finset.univ : Finset (Fin k)).image fun i ↦
        L[2 * (l - k + i.1) + 1]'(by
          rw [hL_len]; have := i.isLt; have := h4k; have := hl'; omega)
      refine ⟨l, L, Pref, Suff, hl', hL_len, hL_nd, hL_ch, hL_alt, hPref_sub, hSuff_sub,
        by rw [hPref_card]; exact hk_low, by rw [hSuff_card]; exact hk_low,
        fun u hu ↦ hPref_idx u hu, fun v hv ↦ hSuff_idx v hv⟩
    choose seg_l seg_L seg_Pref seg_Suff hseg_l_ge hseg_L_len hseg_L_nd hseg_L_ch hseg_L_alt
      hseg_Psub hseg_Ssub hseg_Pcard hseg_Scard hseg_Pidx hseg_Sidx using hseg
    have hslot_ne : ∀ j₁ j₂ : Fin s, j₁ ≠ j₂ → (edges[j₁.1]).2 ≠ (edges[j₂.1]).1 := by
      intro j₁ j₂ _ heq
      have hinj := List.nodup_iff_injective_getElem.mp hedges_nd
      have hget_eq :
          (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₁.1 + 1]'(by omega) =
            (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₂.1]'(by omega) := by
        rw [(hflat_get j₁).2, (hflat_get j₂).1]
        exact heq
      have hfin := @hinj ⟨2 * j₁.1 + 1, by omega⟩ ⟨2 * j₂.1, by omega⟩ hget_eq
      have : 2 * j₁.1 + 1 = 2 * j₂.1 := congrArg Fin.val hfin
      omega
    have hconn : ∀ t_step ≤ s, ∃ (used : Finset V)
        (segQ : ∀ j : Fin s, j.1 < t_step → Σ' (a b : V), G'.Walk a b),
        used₀ ⊆ used ∧
        (∀ v ∈ used \ used₀, ∃ x, v ∈ Res x) ∧
        (∀ x, #(used ∩ Res x) ≤ n₀ + t_step) ∧
        (∀ j hj, (segQ j hj).1 ∈ seg_Suff j ∧
          (segQ j hj).2.1 ∈ seg_Pref ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ ∧
          (segQ j hj).2.2.IsPath ∧ 1 ≤ (segQ j hj).2.2.length ∧
          (segQ j hj).2.2.support.tail.dropLast.toFinset ⊆ used \ used₀) ∧
        (∀ j₁ hj₁ j₂ hj₂, j₁ ≠ j₂ →
          List.Disjoint (segQ j₁ hj₁).2.2.support.tail.dropLast
            (segQ j₂ hj₂).2.2.support.tail.dropLast) := by
      intro t_step
      induction t_step with
      | zero =>
        intro _
        exact ⟨used₀, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
          Subset.rfl, fun _ h ↦ by simp at h,
          fun x ↦ (hused_res x).trans (by omega), fun _ h ↦ (Nat.not_lt_zero _ h).elim,
          fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      | succ k_st ih =>
        intro hks
        obtain ⟨used_k, segQ_k, huk_sub, huk_res, huk_cnt, huk_Q, huk_disj⟩ :=
          ih (Nat.le_of_succ_le hks)
        let jk : Fin s := ⟨k_st, by omega⟩
        let jn : Fin s := ⟨(k_st + 1) % s, Nat.mod_lt _ hs_pos⟩
        have hjk_ne_jn : jk ≠ jn := by
          intro h
          have hv : k_st = (k_st + 1) % s := congrArg Fin.val h
          rcases eq_or_lt_of_le hks with heq | hlt
          · rw [heq, Nat.mod_self] at hv; omega
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        have hres_avail : ∀ x : ι, 2 * ε' * (m' : ℝ) ≤ (#(Res x \ used_k) : ℝ) := by
          intro x
          have h1 : #(Res x \ used_k) + #(used_k ∩ Res x) = #(Res x) := by
            rw [Finset.inter_comm]
            exact Finset.card_sdiff_add_card_inter (Res x) used_k
          have h2 : (#(Res x \ used_k) : ℝ) + (#(used_k ∩ Res x) : ℝ) = (resSize : ℝ) := by
            rw [← (hRes_sub x).2]; exact_mod_cast h1
          have h3 : #(used_k ∩ Res x) ≤ B := (huk_cnt x).trans (by omega)
          have h4 : (#(used_k ∩ Res x) : ℝ) ≤ (B : ℝ) := by exact_mod_cast h3
          linarith
        obtain ⟨a_new, b_new, q_new, ha_new, hb_new, hqp_new, hql_new, hq_int, hq_card⟩ :=
          connect_pair_reservoirs G' R c Vfam Res M Sub used_k hVdisj hRes_sub hM_sub hSub_spec
            hM_disj hreg_M hreg_MS hreg_SM hreg_S hdε hres_avail (hslot_ne jk jn hjk_ne_jn)
            (hedges_comp _ (List.getElem_mem jk.isLt)).2.1
            (hedges_comp _ (List.getElem_mem jn.isLt)).1
            (edges[jk.1]).1.1 (hedges_comp _ (List.getElem_mem jk.isLt)).2.2
            (hseg_Ssub jk) (hseg_Psub jn) (hseg_Scard jk) (hseg_Pcard jn)
        let q_int_set : Finset V := q_new.support.tail.dropLast.toFinset
        let used_next : Finset V := used_k ∪ q_int_set
        let segQ_next : ∀ j : Fin s, j.1 < k_st + 1 → Σ' (a b : V), G'.Walk a b :=
          fun j _ ↦ if hlt : j.1 < k_st then segQ_k j hlt else ⟨a_new, b_new, q_new⟩
        have hseg_lt : ∀ (j : Fin s) (hj : j.1 < k_st + 1) (hlt : j.1 < k_st),
            segQ_next j hj = segQ_k j hlt := fun j _ hlt ↦ by
          dsimp only [segQ_next]; split_ifs; rfl
        have hseg_ge : ∀ (j : Fin s) (hj : j.1 < k_st + 1), ¬ j.1 < k_st →
            segQ_next j hj = ⟨a_new, b_new, q_new⟩ := fun j _ hge ↦ by
          dsimp only [segQ_next]; split_ifs; rfl
        refine ⟨used_next, segQ_next,
          huk_sub.trans subset_union_left, fun v hv ↦ ?_, fun x ↦ ?_, fun j hj ↦ ?_,
          fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
        · rw [mem_sdiff, mem_union] at hv
          rcases hv with ⟨huk | hq, hnot⟩
          · exact huk_res v (mem_sdiff.mpr ⟨huk, hnot⟩)
          · obtain ⟨x, hx⟩ := hq_int v (List.mem_toFinset.mp hq)
            exact ⟨x, sdiff_subset hx⟩
        · have hsub : used_next ∩ Res x = (used_k ∩ Res x) ∪ (q_int_set ∩ Res x) :=
            Finset.union_inter_distrib_right _ _ _
          rw [hsub]
          calc #(used_k ∩ Res x ∪ q_int_set ∩ Res x)
              ≤ #(used_k ∩ Res x) + #(q_int_set ∩ Res x) := card_union_le _ _
            _ ≤ (n₀ + k_st) + 1 := Nat.add_le_add (huk_cnt x) (hq_card x)
            _ = n₀ + (k_st + 1) := by omega
        · by_cases hlt : j.1 < k_st
          · rw [hseg_lt j hj hlt]
            obtain ⟨ha', hb', hp', hl', hsub'⟩ := huk_Q j hlt
            refine ⟨ha', hb', hp', hl', fun v hv ↦ ?_⟩
            have hv' : v ∈ used_k \ used₀ := hsub' hv
            rw [mem_sdiff] at hv' ⊢
            exact ⟨mem_union_left _ hv'.1, hv'.2⟩
          · rw [hseg_ge j hj hlt]
            have hjeq : j = jk := Fin.ext (by dsimp [jk]; omega)
            subst hjeq
            refine ⟨ha_new, hb_new, hqp_new, hql_new, fun v hv ↦ ?_⟩
            rw [mem_sdiff]
            refine ⟨mem_union_right _ hv, fun hu0 ↦ ?_⟩
            obtain ⟨_, hx⟩ := hq_int v (List.mem_toFinset.mp hv)
            exact (mem_sdiff.mp hx).2 (huk_sub hu0)
        · by_cases h1 : j₁.1 < k_st <;> by_cases h2 : j₂.1 < k_st
          · rw [hseg_lt j₁ hj₁ h1, hseg_lt j₂ hj₂ h2]
            exact huk_disj j₁ h1 j₂ h2 hne
          · rw [hseg_lt j₁ hj₁ h1, hseg_ge j₂ hj₂ h2]
            intro v hv1 hv2
            have hv1_u : v ∈ used_k :=
              (mem_sdiff.mp ((huk_Q j₁ h1).2.2.2.2 (List.mem_toFinset.mpr hv1))).1
            exact (mem_sdiff.mp (hq_int v hv2).choose_spec).2 hv1_u
          · rw [hseg_ge j₁ hj₁ h1, hseg_lt j₂ hj₂ h2]
            intro v hv1 hv2
            have hv2_u : v ∈ used_k :=
              (mem_sdiff.mp ((huk_Q j₂ h2).2.2.2.2 (List.mem_toFinset.mpr hv2))).1
            exact (mem_sdiff.mp (hq_int v hv1).choose_spec).2 hv2_u
          · exfalso
            have hj1 : j₁ = jk := Fin.ext (by dsimp [jk]; omega)
            have hj2 : j₂ = jk := Fin.ext (by dsimp [jk]; omega)
            exact hne (hj1.trans hj2.symm)
    obtain ⟨used₁, segQ_c, hu1_sub, hu1_res, hu1_cnt, hu1_Q, hu1_disj⟩ := hconn s le_rfl
    let a_c : Fin s → V := fun j ↦ (segQ_c j j.isLt).1
    let b_c : Fin s → V := fun j ↦ (segQ_c j j.isLt).2.1
    let Q_c : ∀ j : Fin s, G'.Walk (a_c j) (b_c j) := fun j ↦ (segQ_c j j.isLt).2.2
    let prev : Fin s → Fin s := fun j ↦ ⟨(j.1 + s - 1) % s, Nat.mod_lt _ hs_pos⟩
    have hprev_succ : ∀ j : Fin s, (⟨((prev j).1 + 1) % s, Nat.mod_lt _ hs_pos⟩ : Fin s) = j := by
      intro j
      refine Fin.ext ?_
      have h1 : ((j.1 + s - 1) % s + 1) % s = ((j.1 + s - 1) + 1) % s := by simp [Nat.add_mod]
      change ((j.1 + s - 1) % s + 1) % s = j.1
      rw [h1, show j.1 + s - 1 + 1 = j.1 + s by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    let x_pt : Fin s → V := fun j ↦ b_c (prev j)
    let y_pt : Fin s → V := fun j ↦ a_c j
    have hx_mem : ∀ j : Fin s, x_pt j ∈ seg_Pref j := fun j ↦ by
      simpa [x_pt, b_c, hprev_succ j] using (hu1_Q (prev j) (prev j).isLt).2.1
    have hy_mem : ∀ j : Fin s, y_pt j ∈ seg_Suff j := fun j ↦ (hu1_Q j j.isLt).1
    have hslice : ∀ j : Fin s, ∃ (P : G'.Walk (x_pt j) (y_pt j)),
        P.IsPath ∧ 2 * (m' - 4 * k) + 3 ≤ P.length ∧
        ∀ z ∈ P.support, z ∈ M (edges[j.1]).1 ∨ z ∈ M (edges[j.1]).2 := by
      intro j
      obtain ⟨i₁, hi₁, h2i₁, hL₁⟩ := hseg_Pidx j (x_pt j) (hx_mem j)
      obtain ⟨i₂, hi₂a, hi₂b, h2i₂, hL₂⟩ := hseg_Sidx j (y_pt j) (hy_mem j)
      have h2kl : 2 * k ≤ seg_l j := by have := hseg_l_ge j; omega
      have hlen_ge : 2 * (m' - 4 * k) + 3 ≤ (2 * i₂ + 1) - 2 * i₁ := by
        have := hseg_l_ge j; omega
      obtain ⟨P, hP_path, hP_len, hP_mem⟩ := walk_of_list_slice G' (seg_L j) (hseg_L_ch j)
        (hseg_L_nd j) ((2 * i₂ + 1) - 2 * i₁) (2 * i₁) (2 * i₂ + 1) rfl (by omega) h2i₂
      let P' : G'.Walk (x_pt j) (y_pt j) := P.copy hL₁ hL₂
      refine ⟨P', by simpa [P'] using hP_path, by simpa [P', hP_len] using hlen_ge, fun z hz ↦ ?_⟩
      obtain ⟨idx, hidx_lt, _, _, rfl⟩ := hP_mem z (by simpa [P'] using hz)
      have hmem := hseg_L_alt j idx hidx_lt
      by_cases hev : idx % 2 = 0
      · exact Or.inl (by simpa [hev] using hmem)
      · exact Or.inr (by simpa [hev] using hmem)
    choose P_fin hP_path hP_len hP_supp using hslice
    have hsucc_prev : ∀ j : Fin s, prev ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩ = j := by
      intro j; ext; dsimp only [prev]
      rcases eq_or_lt_of_le (show j.1 + 1 ≤ s by omega) with heq | hlt
      · rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt hlt, show j.1 + 1 + s - 1 = j.1 + s by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
    let Q_fin : ∀ j : Fin s,
        G'.Walk (y_pt j) (x_pt ⟨(j.1 + 1) % s, Nat.mod_lt _ hs_pos⟩) := fun j ↦
      (Q_c j).copy rfl (by dsimp [x_pt]; rw [hsucc_prev j])
    have hP_disj : Pairwise fun j₁ j₂ ↦ List.Disjoint (P_fin j₁).support (P_fin j₂).support := by
      intro j₁ j₂ hne z hz₁ hz₂
      have hinj := List.nodup_iff_injective_getElem.mp hedges_nd
      have hdiff : ∀ p ∈ [edges[j₁.1].1, edges[j₁.1].2],
          ∀ q ∈ [edges[j₂.1].1, edges[j₂.1].2], p ≠ q := by
        intro p hp q hq heq
        have hidx1 := hflat_get j₁
        have hidx2 := hflat_get j₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · have hget :
              (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₁.1]'(by omega) =
                (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₂.1]'(by omega) := by
            rw [hidx1.1, hidx2.1]; exact heq
          have hfin := @hinj ⟨2 * j₁.1, by omega⟩ ⟨2 * j₂.1, by omega⟩ hget
          exact hne (Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))
        · have hget :
              (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₁.1]'(by omega) =
                (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₂.1 + 1]'(by omega) := by
            rw [hidx1.1, hidx2.2]; exact heq
          have hfin := @hinj ⟨2 * j₁.1, by omega⟩ ⟨2 * j₂.1 + 1, by omega⟩ hget
          have := congrArg Fin.val hfin; dsimp at this; omega
        · have hget :
              (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₁.1 + 1]'(by omega) =
                (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₂.1]'(by omega) := by
            rw [hidx1.2, hidx2.1]; exact heq
          have hfin := @hinj ⟨2 * j₁.1 + 1, by omega⟩ ⟨2 * j₂.1, by omega⟩ hget
          have := congrArg Fin.val hfin; dsimp at this; omega
        · have hget :
              (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₁.1 + 1]'(by omega) =
                (edges.flatMap fun q ↦ [q.1, q.2])[2 * j₂.1 + 1]'(by omega) := by
            rw [hidx1.2, hidx2.2]; exact heq
          have hfin := @hinj ⟨2 * j₁.1 + 1, by omega⟩ ⟨2 * j₂.1 + 1, by omega⟩ hget
          exact hne (Fin.ext (by have := congrArg Fin.val hfin; dsimp at this; omega))
      rcases hP_supp j₁ z hz₁ with hm1 | hm1 <;>
        rcases hP_supp j₂ z hz₂ with hm2 | hm2
      · exact Finset.disjoint_left.mp (hM_disj (hdiff _ (by simp) _ (by simp))) hm1 hm2
      · exact Finset.disjoint_left.mp (hM_disj (hdiff _ (by simp) _ (by simp))) hm1 hm2
      · exact Finset.disjoint_left.mp (hM_disj (hdiff _ (by simp) _ (by simp))) hm1 hm2
      · exact Finset.disjoint_left.mp (hM_disj (hdiff _ (by simp) _ (by simp))) hm1 hm2
    have hQ_disj : Pairwise fun j₁ j₂ ↦
        List.Disjoint (Q_fin j₁).support.tail.dropLast (Q_fin j₂).support.tail.dropLast := by
      intro j₁ j₂ hne z hz₁ hz₂
      exact hu1_disj j₁ j₁.isLt j₂ j₂.isLt hne
        (by simpa [Q_fin, Q_c] using hz₁) (by simpa [Q_fin, Q_c] using hz₂)
    have hPQ_disj : ∀ j k, List.Disjoint (Q_fin j).support.tail.dropLast (P_fin k).support := by
      intro j k z hzQ hzP
      have hz_res := (hu1_Q j j.isLt).2.2.2.2
        (List.mem_toFinset.mpr (by simpa [Q_fin, Q_c] using hzQ))
      obtain ⟨x, hx⟩ := hu1_res z hz_res
      rcases hP_supp k z hzP with hm | hm
      · exact Finset.disjoint_left.mp (hMR_disj _ x) hm hx
      · exact Finset.disjoint_left.mp (hMR_disj _ x) hm hx
    obtain ⟨cyc, hcyc, hcyc_mem, hcyc_decomp⟩ := walk_append_ring s hs_ge2 x_pt y_pt P_fin Q_fin
      hP_path (fun j ↦ by simpa [Q_fin, Q_c] using (hu1_Q j j.isLt).2.2.1)
      (fun j ↦ by have := hP_len j; omega)
      (fun j ↦ by simpa [Q_fin, Q_c] using (hu1_Q j j.isLt).2.2.2.1)
      hP_disj hQ_disj hPQ_disj
    let C : Finset V := cyc.support.toFinset
    have hGC : G'.IsGeneralizedCycle C :=
      Or.inr (Or.inr (Or.inr ⟨_, cyc, hcyc, by rw [List.coe_toFinset]⟩))
    have hC_sub : ∀ v ∈ C, (∃ q ∈ edges.flatMap (fun p ↦ [p.1, p.2]), v ∈ M q) ∨
        v ∈ used₁ \ used₀ := by
      intro v hv
      rw [List.mem_toFinset] at hv
      rcases hcyc_decomp v hv with ⟨j, hvP⟩ | ⟨j, hvQ⟩
      · rcases hP_supp j v hvP with hm | hm
        · exact Or.inl ⟨edges[j.1].1, List.mem_flatMap.mpr
            ⟨edges[j.1], List.getElem_mem j.isLt, by simp⟩, hm⟩
        · exact Or.inl ⟨edges[j.1].2, List.mem_flatMap.mpr
            ⟨edges[j.1], List.getElem_mem j.isLt, by simp⟩, hm⟩
      · exact Or.inr ((hu1_Q j j.isLt).2.2.2.2
          (List.mem_toFinset.mpr (by simpa [Q_fin, Q_c] using hvQ)))
    have hC_card : s * (2 * (m' - 4 * k)) ≤ #C := by
      have hbi_sub : Finset.univ.biUnion (fun j : Fin s ↦ (P_fin j).support.toFinset) ⊆ C := by
        intro v hv
        rw [mem_biUnion] at hv
        obtain ⟨j, -, hvj⟩ := hv
        exact List.mem_toFinset.mpr (hcyc_mem j v (List.mem_toFinset.mp hvj))
      have hbi_card :
          #(Finset.univ.biUnion (fun j : Fin s ↦ (P_fin j).support.toFinset)) =
            ∑ j : Fin s, #(P_fin j).support.toFinset := by
        refine Finset.card_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun v hv1 hv2 ↦
          hP_disj hne (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
      have hterm : ∀ j : Fin s, 2 * (m' - 4 * k) ≤ #(P_fin j).support.toFinset := fun j ↦ by
        rw [(P_fin j).support.toFinset_card_of_nodup (hP_path j).support_nodup,
          Walk.length_support]
        have := hP_len j
        omega
      calc s * (2 * (m' - 4 * k))
          = ∑ _j : Fin s, 2 * (m' - 4 * k) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j : Fin s, #(P_fin j).support.toFinset := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = #(Finset.univ.biUnion (fun j : Fin s ↦ (P_fin j).support.toFinset)) := hbi_card.symm
        _ ≤ #C := card_le_card hbi_sub
    exact ⟨C, used₁, hGC, hu1_sub, hu1_res, hu1_cnt, hC_sub, hC_card⟩

end ComponentLifting

end PaperLib.SimpleGraph

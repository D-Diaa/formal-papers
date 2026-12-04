/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Density

import Mathlib.Tactic.Linarith

/-!
# Bipartite Clique-Neighborhood Edge Bounds

This module formalizes the two-sided bipartite clique-neighborhood edge bound of Aharoni, DeVos,
González Hermosillo de la Maza, Montejano, and Šámal (*A rainbow version of Mantel's Theorem*,
Adv. Comb. 2020) under `namespace PaperLib` (`PaperLib.Rel` and `PaperLib.SimpleGraph`), together
with its general bipartite relation inequality, clique-neighborhood predicate API,
disjoint-edge-set bridges, and sharp finite witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General bipartite relation degree-maximum inequality**
   (`PaperLib.Rel.two_mul_card_interedges_le_sum_sup`): for any decidable relation
   `r : α → β → Prop` and finite sets `U : Finset α`, `W : Finset β`, twice the number of pairs
   in `Rel.interedges r U W` is at most the sum over `u ∈ U` of the maximum `U`-degree among
   `r`-neighbors of `u` in `W`, plus the symmetric sum over `w ∈ W`.
2. **Clique-neighborhood predicate** (`PaperLib.SimpleGraph.HasCliqueNeighborhood`): a graph `A`
   satisfies `PaperLib.SimpleGraph.HasCliqueNeighborhood A U W` when for every `u ∈ U`, the
   neighbors of `u` in `W` form a clique in `A`. We provide the definitional identity, pairwise
   characterization, subset antitonicity, base cases, and `comap`/`induce`/`map`/`Iso` transport.
3. **Two-sided bipartite clique-neighborhood edge bound**
   (`PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood`): if `A` satisfies
   both `HasCliqueNeighborhood A U W` and `HasCliqueNeighborhood A W U` for finite sets `U, W`,
   then `2 * #(A.interedges U W)` is at most
   `2 * #(A.induce ↑U).edgeFinset + 2 * #(A.induce ↑W).edgeFinset + #U + #W`, without requiring
   `Disjoint U W` or `[Fintype V]`. Under `Disjoint U W`, we also provide the edge-finset filter
   bridge (`PaperLib.SimpleGraph.card_interedges_eq_card_edgeFinset_filter`), the induced-union
   edge decomposition (`PaperLib.SimpleGraph.card_edgeFinset_induce_union_eq`), and the
   corresponding bound `PaperLib.SimpleGraph.four_mul_card_interedges_le_of_hasCliqueNeighborhood`.
4. **Sharpness and counterexamples on `Fin 4`**: `K_{2,2}` inside `⊤ : SimpleGraph (Fin 4)`
   realizes exact equality `2 * 4 = 2 * 1 + 2 * 1 + 2 + 2`
   (`PaperLib.SimpleGraph.hasCliqueNeighborhood_tightness_fin4`), while `K_{3,1}` on `Fin 4`
   satisfies one-sided `HasCliqueNeighborhood` and strictly exceeds the bound (`2 * 3 = 6 > 4`,
   `PaperLib.SimpleGraph.hasCliqueNeighborhood_one_sided_counterexample_fin4`).

## Main definitions

- `PaperLib.SimpleGraph.HasCliqueNeighborhood`: clique-neighborhood property from `U` to `W`.

## Main results

- `PaperLib.Rel.two_mul_card_interedges_le_sum_sup`: general bipartite relation degree-maximum
  inequality.
- `PaperLib.SimpleGraph.hasCliqueNeighborhood_def`,
  `PaperLib.SimpleGraph.hasCliqueNeighborhood_iff`,
  `PaperLib.SimpleGraph.hasCliqueNeighborhood_iff_forall`,
  `PaperLib.SimpleGraph.HasCliqueNeighborhood.anti`,
  `PaperLib.SimpleGraph.Iso.hasCliqueNeighborhood_iff`: clique-neighborhood predicate API.
- `PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood`: two-sided bipartite
  clique-neighborhood edge bound.
- `PaperLib.SimpleGraph.card_interedges_eq_card_edgeFinset_filter`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_filter_le_of_hasCliqueNeighborhood`,
  `PaperLib.SimpleGraph.card_edgeFinset_induce_union_eq`,
  `PaperLib.SimpleGraph.four_mul_card_interedges_le_of_hasCliqueNeighborhood`: disjoint-finset
  bridges and induced-union corollary.
- `PaperLib.SimpleGraph.hasCliqueNeighborhood_tightness_fin4`,
  `PaperLib.SimpleGraph.hasCliqueNeighborhood_one_sided_counterexample_fin4`: positive tightness
  and negative one-sided sharpness results on `Fin 4`.

## References

- Ron Aharoni, Matt DeVos, Sebastián González Hermosillo de la Maza, Amanda Montejano, and
  Robert Šámal, *A rainbow version of Mantel's Theorem*, Advances in Combinatorics (2020),
  `doi:10.19086/aic.12043`.
- Robert C. Brigham and Ronald D. Dutton, *On clique covers and independence numbers of graphs*,
  Discrete Mathematics **44** (1983), no. 2, 139–144, `doi:10.1016/0012-365x(83)90054-7`.
- Reinhard Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, 2017,
  `ISBN 978-3-662-53621-6`, `doi:10.1007/978-3-662-53622-3`.
- Béla Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `ISBN 978-0-387-98488-9`, `doi:10.1007/978-1-4612-0619-4`.

## Tags

simple graph, clique neighborhood, bipartite edge bound, rainbow Mantel, interedges
-/

public section

open Finset

/-! ### 1. General Bipartite Relation Degree-Maximum Inequality -/

namespace PaperLib.Rel

private lemma sum_interedges_div_degree_le {α β : Type*} (r : α → β → Prop) [DecidableRel r]
    (U : Finset α) (W : Finset β) (f : α → ℕ) :
    ∑ e ∈ _root_.Rel.interedges r U W, (f e.1 : ℚ) / (#(W.filter (r e.1)) : ℚ) ≤
      ∑ u ∈ U, (f u : ℚ) := by
  have hinter : _root_.Rel.interedges r U W = (U ×ˢ W).filter (fun e ↦ r e.1 e.2) := by
    ext ⟨u, w⟩
    simp [_root_.Rel.mem_interedges_iff, and_assoc]
  rw [hinter, Finset.sum_filter, Finset.sum_product]
  calc
    ∑ u ∈ U, ∑ w ∈ W, (if r u w then (f u : ℚ) / (#(W.filter (r u)) : ℚ) else 0)
        = ∑ u ∈ U, ∑ _w ∈ W.filter (r u), (f u : ℚ) / (#(W.filter (r u)) : ℚ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ u ∈ U, (#(W.filter (r u)) : ℚ) * ((f u : ℚ) / (#(W.filter (r u)) : ℚ)) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, (f u : ℚ) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          by_cases h0 : #(W.filter (r u)) = 0
          · simp [h0]
          · rw [mul_div_cancel₀ _ (by exact_mod_cast h0)]

/-- For any decidable relation `r : α → β → Prop` and finite sets `U : Finset α`, `W : Finset β`,
twice the number of pairs in `Rel.interedges r U W` is bounded above by the sum over `u ∈ U` of
the maximum `U`-degree among `r`-neighbors of `u` in `W`, plus the symmetric sum over `w ∈ W`. -/
theorem two_mul_card_interedges_le_sum_sup {α β : Type*} (r : α → β → Prop) [DecidableRel r]
    (U : Finset α) (W : Finset β) :
    2 * #(_root_.Rel.interedges r U W) ≤
      ∑ u ∈ U, (W.filter (r u)).sup (fun w ↦ #(U.filter (fun u' ↦ r u' w))) +
        ∑ w ∈ W, (U.filter (fun u ↦ r u w)).sup (fun u ↦ #(W.filter (r u))) := by
  let dU : α → ℕ := fun u ↦ #(W.filter (r u))
  let dW : β → ℕ := fun w ↦ #(U.filter (fun u' ↦ r u' w))
  let MU : α → ℕ := fun u ↦ (W.filter (r u)).sup dW
  let MW : β → ℕ := fun w ↦ (U.filter (fun u ↦ r u w)).sup dU
  -- Step 1: Pointwise AM-HM inequality `2 ≤ MU u / dU u + MW w / dW w` for each related pair.
  have hterm : ∀ e ∈ _root_.Rel.interedges r U W,
      (2 : ℚ) ≤ (MU e.1 : ℚ) / (dU e.1 : ℚ) + (MW e.2 : ℚ) / (dW e.2 : ℚ) := by
    intro ⟨u, w⟩ he
    obtain ⟨hu, hw, hr⟩ := _root_.Rel.mk_mem_interedges_iff.mp he
    have hmemU : w ∈ W.filter (r u) := mem_filter.mpr ⟨hw, hr⟩
    have hmemW : u ∈ U.filter (fun u' ↦ r u' w) := mem_filter.mpr ⟨hu, hr⟩
    have hdU_pos : (0 : ℚ) < dU u := by exact_mod_cast card_pos.mpr ⟨w, hmemU⟩
    have hdW_pos : (0 : ℚ) < dW w := by exact_mod_cast card_pos.mpr ⟨u, hmemW⟩
    have hdW_le : (dW w : ℚ) ≤ MU u := by exact_mod_cast Finset.le_sup hmemU
    have hdU_le : (dU u : ℚ) ≤ MW w := by exact_mod_cast Finset.le_sup hmemW
    have hsq : (2 : ℚ) ≤ (dW w : ℚ) / (dU u : ℚ) + (dU u : ℚ) / (dW w : ℚ) := by
      rw [div_add_div _ _ hdU_pos.ne' hdW_pos.ne', le_div_iff₀ (mul_pos hdU_pos hdW_pos)]
      nlinarith [sq_nonneg ((dW w : ℚ) - (dU u : ℚ))]
    exact hsq.trans (add_le_add (by gcongr) (by gcongr))
  -- Step 2: Group each fractional sum by endpoint in `U` and `W`.
  have hleft :
      ∑ e ∈ _root_.Rel.interedges r U W, (MU e.1 : ℚ) / (dU e.1 : ℚ) ≤ ∑ u ∈ U, (MU u : ℚ) :=
    sum_interedges_div_degree_le r U W MU
  have hright :
      ∑ e ∈ _root_.Rel.interedges r U W, (MW e.2 : ℚ) / (dW e.2 : ℚ) ≤ ∑ w ∈ W, (MW w : ℚ) := by
    have hswap :
        ∑ e ∈ _root_.Rel.interedges r U W, (MW e.2 : ℚ) / (dW e.2 : ℚ) =
          ∑ e ∈ _root_.Rel.interedges (fun w u ↦ r u w) W U,
            (MW e.1 : ℚ) / (#(U.filter (fun u ↦ r u e.1)) : ℚ) := by
      refine Finset.sum_bij (fun e _ ↦ (e.2, e.1)) (fun e he ↦ ?_)
        (fun e₁ _ e₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun e he ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨hu, hw, hr⟩ := _root_.Rel.mk_mem_interedges_iff.mp he
        exact _root_.Rel.mk_mem_interedges_iff.mpr ⟨hw, hu, hr⟩
      · obtain ⟨hw, hu, hr⟩ := _root_.Rel.mk_mem_interedges_iff.mp he
        exact ⟨(e.2, e.1), _root_.Rel.mk_mem_interedges_iff.mpr ⟨hu, hw, hr⟩, rfl⟩
    rw [hswap]
    exact sum_interedges_div_degree_le (fun w u ↦ r u w) W U MW
  -- Step 3: Sum over `Rel.interedges r U W` in `ℚ` and cast back to `ℕ`.
  have hq :
      ((2 * #(_root_.Rel.interedges r U W) : ℕ) : ℚ) ≤
        ((∑ u ∈ U, MU u + ∑ w ∈ W, MW w : ℕ) : ℚ) := by
    push_cast
    calc
      (2 : ℚ) * #(_root_.Rel.interedges r U W)
          = ∑ _e ∈ _root_.Rel.interedges r U W, (2 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ _root_.Rel.interedges r U W,
            ((MU e.1 : ℚ) / (dU e.1 : ℚ) + (MW e.2 : ℚ) / (dW e.2 : ℚ)) :=
            Finset.sum_le_sum hterm
      _ = ∑ e ∈ _root_.Rel.interedges r U W, (MU e.1 : ℚ) / (dU e.1 : ℚ) +
            ∑ e ∈ _root_.Rel.interedges r U W, (MW e.2 : ℚ) / (dW e.2 : ℚ) :=
            Finset.sum_add_distrib
      _ ≤ ∑ u ∈ U, (MU u : ℚ) + ∑ w ∈ W, (MW w : ℚ) := add_le_add hleft hright
  exact_mod_cast hq

end PaperLib.Rel

/-! ### 2. Clique-Neighborhood Predicate and Structural API -/

namespace PaperLib.SimpleGraph

section HasCliqueNeighborhood

variable {V W : Type*} {A : _root_.SimpleGraph V} {B : _root_.SimpleGraph W}

/-- A simple graph `A` satisfies `HasCliqueNeighborhood A U W` if for every vertex `u ∈ U`, the
set of neighbors of `u` in `W` forms a clique in `A`. -/
@[expose] def HasCliqueNeighborhood (A : _root_.SimpleGraph V) (U W : Set V) : Prop :=
  ∀ u ∈ U, A.IsClique {w ∈ W | A.Adj u w}

/-- Definitional expansion of `PaperLib.SimpleGraph.HasCliqueNeighborhood`. -/
lemma hasCliqueNeighborhood_def (A : _root_.SimpleGraph V) (U W : Set V) :
    HasCliqueNeighborhood A U W = ∀ u ∈ U, A.IsClique {w ∈ W | A.Adj u w} :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasCliqueNeighborhood`. -/
@[grind =]
theorem hasCliqueNeighborhood_iff {U W : Set V} :
    HasCliqueNeighborhood A U W ↔ ∀ u ∈ U, A.IsClique {w ∈ W | A.Adj u w} :=
  Iff.rfl

/-- Pairwise adjacency characterization of `PaperLib.SimpleGraph.HasCliqueNeighborhood`. -/
theorem hasCliqueNeighborhood_iff_forall {U W : Set V} :
    HasCliqueNeighborhood A U W ↔
      ∀ u ∈ U, ∀ w₁ ∈ W, ∀ w₂ ∈ W, A.Adj u w₁ → A.Adj u w₂ → w₁ ≠ w₂ → A.Adj w₁ w₂ := by
  refine ⟨fun h u hu w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ hne ↦ ?_, fun h u hu w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩
  · exact h u hu ⟨hw₁, hadj₁⟩ ⟨hw₂, hadj₂⟩ hne
  · exact h u hu w₁ hw₁.1 w₂ hw₂.1 hw₁.2 hw₂.2 hne

/-- Elimination rule for `PaperLib.SimpleGraph.HasCliqueNeighborhood`: distinct neighbors in `W`
of a vertex `u ∈ U` are adjacent in `A`. -/
theorem HasCliqueNeighborhood.adj {U W : Set V} (h : HasCliqueNeighborhood A U W) {u w₁ w₂ : V}
    (hu : u ∈ U) (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) (hadj₁ : A.Adj u w₁) (hadj₂ : A.Adj u w₂)
    (hne : w₁ ≠ w₂) : A.Adj w₁ w₂ :=
  (hasCliqueNeighborhood_iff_forall.mp h) u hu w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ hne

/-- `PaperLib.SimpleGraph.HasCliqueNeighborhood` is antitone in both set arguments. -/
theorem HasCliqueNeighborhood.anti {U U' W W' : Set V} (h : HasCliqueNeighborhood A U' W')
    (hU : U ⊆ U') (hW : W ⊆ W') : HasCliqueNeighborhood A U W :=
  fun u hu _ hw₁ _ hw₂ hne ↦ h u (hU hu) ⟨hW hw₁.1, hw₁.2⟩ ⟨hW hw₂.1, hw₂.2⟩ hne

/-- `PaperLib.SimpleGraph.HasCliqueNeighborhood` is antitone in its left vertex-set argument. -/
theorem HasCliqueNeighborhood.anti_left {U U' W : Set V} (h : HasCliqueNeighborhood A U' W)
    (hU : U ⊆ U') : HasCliqueNeighborhood A U W :=
  h.anti hU Set.Subset.rfl

/-- `PaperLib.SimpleGraph.HasCliqueNeighborhood` is antitone in its right vertex-set argument. -/
theorem HasCliqueNeighborhood.anti_right {U W W' : Set V} (h : HasCliqueNeighborhood A U W')
    (hW : W ⊆ W') : HasCliqueNeighborhood A U W :=
  h.anti Set.Subset.rfl hW

/-- Every simple graph satisfies `HasCliqueNeighborhood` on the empty left set. -/
@[simp]
theorem hasCliqueNeighborhood_empty_left (A : _root_.SimpleGraph V) (W : Set V) :
    HasCliqueNeighborhood A ∅ W :=
  fun _ hu ↦ False.elim hu

/-- Every simple graph satisfies `HasCliqueNeighborhood` on the empty right set. -/
@[simp]
theorem hasCliqueNeighborhood_empty_right (A : _root_.SimpleGraph V) (U : Set V) :
    HasCliqueNeighborhood A U ∅ :=
  fun _ _ _ hw ↦ False.elim hw.1

/-- Any subsingleton right set automatically satisfies `HasCliqueNeighborhood`. -/
theorem HasCliqueNeighborhood.of_subsingleton_right (A : _root_.SimpleGraph V) (U : Set V)
    {W : Set V} (hW : W.Subsingleton) : HasCliqueNeighborhood A U W := fun _ _ ↦
  _root_.SimpleGraph.IsClique.of_subsingleton (hW.anti fun _ hw ↦ hw.1)

/-- The edgeless graph `⊥` satisfies `HasCliqueNeighborhood` for every pair of vertex sets. -/
@[simp]
theorem hasCliqueNeighborhood_bot (U W : Set V) :
    HasCliqueNeighborhood (⊥ : _root_.SimpleGraph V) U W :=
  fun _ _ _ hw ↦ False.elim hw.2

/-- The complete graph `⊤` satisfies `HasCliqueNeighborhood` for every pair of vertex sets. -/
@[simp]
theorem hasCliqueNeighborhood_top (U W : Set V) :
    HasCliqueNeighborhood (⊤ : _root_.SimpleGraph V) U W :=
  fun _ _ ↦ _root_.SimpleGraph.IsClique.top _

/-- `HasCliqueNeighborhood` distributes across unions on the left. -/
theorem hasCliqueNeighborhood_union_left (A : _root_.SimpleGraph V) (U₁ U₂ W : Set V) :
    HasCliqueNeighborhood A (U₁ ∪ U₂) W ↔
      HasCliqueNeighborhood A U₁ W ∧ HasCliqueNeighborhood A U₂ W :=
  ⟨fun h ↦ ⟨h.anti_left Set.subset_union_left, h.anti_left Set.subset_union_right⟩,
    fun ⟨h₁, h₂⟩ _ hu ↦ hu.elim (h₁ _) (h₂ _)⟩

/-- Graph embeddings preserve and reflect `HasCliqueNeighborhood` under `SimpleGraph.comap`. -/
theorem hasCliqueNeighborhood_comap_iff (f : V ↪ W) (U₁ U₂ : Set V) :
    HasCliqueNeighborhood (B.comap f) U₁ U₂ ↔ HasCliqueNeighborhood B (f '' U₁) (f '' U₂) := by
  simp only [hasCliqueNeighborhood_iff_forall, _root_.SimpleGraph.comap_adj]
  refine ⟨fun h _ hu _ hw₁ _ hw₂ hadj₁ hadj₂ hne ↦ ?_,
    fun h u hu w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ hne ↦ ?_⟩
  · obtain ⟨u, huU, rfl⟩ := hu
    obtain ⟨w₁, hw₁U, rfl⟩ := hw₁
    obtain ⟨w₂, hw₂U, rfl⟩ := hw₂
    exact h u huU w₁ hw₁U w₂ hw₂U hadj₁ hadj₂ (fun heq ↦ hne (congrArg f heq))
  · exact h (f u) ⟨u, hu, rfl⟩ (f w₁) ⟨w₁, hw₁, rfl⟩ (f w₂) ⟨w₂, hw₂, rfl⟩ hadj₁ hadj₂
      (f.injective.ne hne)

/-- Induced subgraphs satisfy `HasCliqueNeighborhood` iff the image sets do in the ambient graph. -/
theorem hasCliqueNeighborhood_induce_iff (A : _root_.SimpleGraph V) (S : Set V) (U₁ U₂ : Set S) :
    HasCliqueNeighborhood (A.induce S) U₁ U₂ ↔
      HasCliqueNeighborhood A (Subtype.val '' U₁) (Subtype.val '' U₂) :=
  hasCliqueNeighborhood_comap_iff (Function.Embedding.subtype (· ∈ S)) U₁ U₂

/-- Graph embeddings preserve and reflect `HasCliqueNeighborhood` under `SimpleGraph.map`. -/
theorem hasCliqueNeighborhood_map_iff (f : V ↪ W) (U₁ U₂ : Set V) :
    HasCliqueNeighborhood (A.map f) (f '' U₁) (f '' U₂) ↔ HasCliqueNeighborhood A U₁ U₂ := by
  simp only [hasCliqueNeighborhood_iff_forall, _root_.SimpleGraph.map_adj]
  refine ⟨fun h u hu w₁ hw₁ w₂ hw₂ hadj₁ hadj₂ hne ↦ ?_,
    fun h _ hu _ hw₁ _ hw₂ hadj₁ hadj₂ hne ↦ ?_⟩
  · obtain ⟨u', w₁', hadj', hu', hw₁'⟩ :=
      h (f u) ⟨u, hu, rfl⟩ (f w₁) ⟨w₁, hw₁, rfl⟩ (f w₂) ⟨w₂, hw₂, rfl⟩
        ⟨u, w₁, hadj₁, rfl, rfl⟩ ⟨u, w₂, hadj₂, rfl, rfl⟩ (f.injective.ne hne)
    exact f.injective hu' ▸ f.injective hw₁' ▸ hadj'
  · obtain ⟨u, huU, rfl⟩ := hu
    obtain ⟨w₁, hw₁U, rfl⟩ := hw₁
    obtain ⟨w₂, hw₂U, rfl⟩ := hw₂
    obtain ⟨u', w₁', hadj₁', hu', hw₁'⟩ := hadj₁
    obtain ⟨u'', w₂', hadj₂', hu'', hw₂'⟩ := hadj₂
    have hadj₁'' : A.Adj u w₁ := f.injective hu' ▸ f.injective hw₁' ▸ hadj₁'
    have hadj₂'' : A.Adj u w₂ := f.injective hu'' ▸ f.injective hw₂' ▸ hadj₂'
    exact ⟨w₁, w₂, h u huU w₁ hw₁U w₂ hw₂U hadj₁'' hadj₂'' (fun heq ↦ hne (congrArg f heq)),
      rfl, rfl⟩

/-- Graph isomorphisms preserve and reflect `HasCliqueNeighborhood`. -/
theorem Iso.hasCliqueNeighborhood_iff (e : A ≃g B) (U₁ U₂ : Set V) :
    HasCliqueNeighborhood A U₁ U₂ ↔ HasCliqueNeighborhood B (e '' U₁) (e '' U₂) := by
  have hcomp : B.comap e.toEquiv.toEmbedding = A := by
    ext x y
    exact e.map_rel_iff
  have hU₁ : (e '' U₁) = (e.toEquiv.toEmbedding '' U₁) := rfl
  have hU₂ : (e '' U₂) = (e.toEquiv.toEmbedding '' U₂) := rfl
  rw [hU₁, hU₂, ← hasCliqueNeighborhood_comap_iff e.toEquiv.toEmbedding U₁ U₂, hcomp]

end HasCliqueNeighborhood

/-! ### 3. Two-Sided Bipartite Clique-Neighborhood Edge Bound -/

section NeighborhoodCliqueBound

variable {V : Type*}

private lemma sum_sup_filter_le_two_mul_card_edgeFinset_add_card
    (A : _root_.SimpleGraph V) [DecidableRel A.Adj] {X Y : Finset V}
    (hYX : HasCliqueNeighborhood A (Y : Set V) (X : Set V)) :
    ∑ x ∈ X, (Y.filter (A.Adj x)).sup (fun y ↦ #(X.filter (fun x' ↦ A.Adj x' y))) ≤
      2 * #(A.induce (X : Set V)).edgeFinset + #X := by
  classical
  have hpt : ∀ x (hx : x ∈ X),
      (Y.filter (A.Adj x)).sup (fun y ↦ #(X.filter (fun x' ↦ A.Adj x' y))) ≤
        (A.induce (X : Set V)).degree ⟨x, hx⟩ + 1 := by
    intro x hx
    refine Finset.sup_le fun y hy ↦ ?_
    obtain ⟨hyY, hxy⟩ := mem_filter.mp hy
    have hx_mem : x ∈ X.filter (fun x' ↦ A.Adj x' y) := mem_filter.mpr ⟨hx, hxy⟩
    have herase :
        #((X.filter (fun x' ↦ A.Adj x' y)).erase x) ≤ (A.induce (X : Set V)).degree ⟨x, hx⟩ := by
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree,
        ← Finset.card_map (⟨Subtype.val, Subtype.val_injective⟩ : (X : Set V) ↪ V)]
      refine Finset.card_le_card fun x' hx' ↦ ?_
      obtain ⟨hne, hx'f⟩ := mem_erase.mp hx'
      obtain ⟨hx'X, hx'y⟩ := mem_filter.mp hx'f
      refine mem_map.mpr ⟨⟨x', hx'X⟩, ?_, rfl⟩
      rw [_root_.SimpleGraph.mem_neighborFinset, _root_.SimpleGraph.induce_adj]
      exact hYX.adj hyY hx hx'X hxy.symm hx'y.symm hne.symm
    have hcard :
        #((X.filter (fun x' ↦ A.Adj x' y)).erase x) + 1 = #(X.filter (fun x' ↦ A.Adj x' y)) :=
      Finset.card_erase_add_one hx_mem
    omega
  have hsum :
      ∑ x : (X : Set V), (A.induce (X : Set V)).degree x =
        2 * #(A.induce (X : Set V)).edgeFinset :=
    (A.induce (X : Set V)).sum_degrees_eq_twice_card_edges
  have hsum' :
      ∑ x ∈ X.attach, (A.induce (X : Set V)).degree ⟨x.1, x.2⟩ =
        2 * #(A.induce (X : Set V)).edgeFinset := by
    simpa [Finset.sum_coe_sort_eq_attach] using hsum
  calc
    ∑ x ∈ X, (Y.filter (A.Adj x)).sup (fun y ↦ #(X.filter (fun x' ↦ A.Adj x' y)))
        = ∑ x ∈ X.attach,
            (Y.filter (A.Adj x.1)).sup (fun y ↦ #(X.filter (fun x' ↦ A.Adj x' y))) := by
          symm
          exact Finset.sum_attach X fun x ↦
            (Y.filter (A.Adj x)).sup (fun y ↦ #(X.filter (fun x' ↦ A.Adj x' y)))
    _ ≤ ∑ x ∈ X.attach, ((A.induce (X : Set V)).degree ⟨x.1, x.2⟩ + 1) :=
          Finset.sum_le_sum fun x _ ↦ hpt x.1 x.2
    _ = (∑ x ∈ X.attach, (A.induce (X : Set V)).degree ⟨x.1, x.2⟩) + #X := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, smul_eq_mul, mul_one]
    _ = 2 * #(A.induce (X : Set V)).edgeFinset + #X := by
          rw [hsum']

/-- **Two-sided bipartite clique-neighborhood edge bound**
(Aharoni–DeVos–González Hermosillo de la Maza–Montejano–Šámal):
if `A` is a simple graph and `U, W : Finset V` satisfy both `HasCliqueNeighborhood A U W` and
`HasCliqueNeighborhood A W U`, then
`2 * #(A.interedges U W) ≤ 2 * #(A.induce ↑U).edgeFinset + 2 * #(A.induce ↑W).edgeFinset + #U + #W`.
Neither `Disjoint U W` nor `[Fintype V]` is required. -/
theorem two_mul_card_interedges_le_of_hasCliqueNeighborhood
    (A : _root_.SimpleGraph V) [DecidableRel A.Adj] {U W : Finset V}
    (hUW : HasCliqueNeighborhood A (U : Set V) (W : Set V))
    (hWU : HasCliqueNeighborhood A (W : Set V) (U : Set V)) :
    2 * #(A.interedges U W) ≤
      2 * #(A.induce (U : Set V)).edgeFinset + 2 * #(A.induce (W : Set V)).edgeFinset +
        #U + #W := by
  have hrel : 2 * #(A.interedges U W) ≤
      ∑ u ∈ U, (W.filter (A.Adj u)).sup (fun w ↦ #(U.filter (fun u' ↦ A.Adj u' w))) +
        ∑ w ∈ W, (U.filter (fun u ↦ A.Adj u w)).sup (fun u ↦ #(W.filter (A.Adj u))) :=
    PaperLib.Rel.two_mul_card_interedges_le_sum_sup A.Adj U W
  have hU :
      ∑ u ∈ U, (W.filter (A.Adj u)).sup (fun w ↦ #(U.filter (fun u' ↦ A.Adj u' w))) ≤
        2 * #(A.induce (U : Set V)).edgeFinset + #U :=
    sum_sup_filter_le_two_mul_card_edgeFinset_add_card A hWU
  have hW_eq :
      ∑ w ∈ W, (U.filter (fun u ↦ A.Adj u w)).sup (fun u ↦ #(W.filter (A.Adj u))) =
        ∑ w ∈ W, (U.filter (A.Adj w)).sup (fun u ↦ #(W.filter (fun w' ↦ A.Adj w' u))) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hflt : U.filter (fun u ↦ A.Adj u w) = U.filter (A.Adj w) :=
      Finset.filter_congr fun u _ ↦ A.adj_comm u w
    rw [hflt]
    refine Finset.sup_congr rfl fun u _ ↦ ?_
    congr 1
    exact Finset.filter_congr fun w' _ ↦ A.adj_comm u w'
  have hW :
      ∑ w ∈ W, (U.filter (fun u ↦ A.Adj u w)).sup (fun u ↦ #(W.filter (A.Adj u))) ≤
        2 * #(A.induce (W : Set V)).edgeFinset + #W := by
    rw [hW_eq]
    exact sum_sup_filter_le_two_mul_card_edgeFinset_add_card A hUW
  omega

/-- For a simple graph `A` with finitely many edges (`[Fintype A.edgeSet]`) and disjoint finite
vertex sets `U, W : Finset V`, `#(A.interedges U W)` equals the number of edges in `A.edgeFinset`
having one endpoint in `U` and the other in `W`. -/
theorem card_interedges_eq_card_edgeFinset_filter [DecidableEq V] (A : _root_.SimpleGraph V)
    [DecidableRel A.Adj] [Fintype A.edgeSet] {U W : Finset V} (hdisj : Disjoint U W) :
    #(A.interedges U W) =
      #(A.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)) := by
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun e he ↦ ?_)
  · obtain ⟨hu, hw, hadj⟩ := A.mem_interedges_iff.mp hp
    exact Finset.mem_filter.mpr ⟨A.mem_edgeFinset.mpr hadj, p.1, hu, p.2, hw, rfl⟩
  · obtain ⟨hp₁1, _, _⟩ := A.mem_interedges_iff.mp hp₁
    obtain ⟨_, hp₂2, _⟩ := A.mem_interedges_iff.mp hp₂
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁1 (h1 ▸ hp₂2))
  · obtain ⟨heA, u, hu, w, hw, rfl⟩ := Finset.mem_filter.mp he
    exact ⟨(u, w), A.mk_mem_interedges_iff.mpr ⟨hu, hw, A.mem_edgeFinset.mp heA⟩, rfl⟩

/-- Edge-finset filter form of
`PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood` for a simple graph with
finitely many edges and disjoint finite vertex sets `U, W : Finset V`. -/
theorem two_mul_card_edgeFinset_filter_le_of_hasCliqueNeighborhood [DecidableEq V]
    (A : _root_.SimpleGraph V) [DecidableRel A.Adj] [Fintype A.edgeSet] {U W : Finset V}
    (hdisj : Disjoint U W) (hUW : HasCliqueNeighborhood A (U : Set V) (W : Set V))
    (hWU : HasCliqueNeighborhood A (W : Set V) (U : Set V)) :
    2 * #(A.edgeFinset.filter fun e ↦ ∃ u ∈ U, ∃ w ∈ W, e = s(u, w)) ≤
      2 * #(A.induce (U : Set V)).edgeFinset + 2 * #(A.induce (W : Set V)).edgeFinset +
        #U + #W := by
  rw [← card_interedges_eq_card_edgeFinset_filter A hdisj]
  exact two_mul_card_interedges_le_of_hasCliqueNeighborhood A hUW hWU

private lemma card_edgeFinset_induce_eq_filter_subset [DecidableEq V] (A : _root_.SimpleGraph V)
    [DecidableRel A.Adj] {X S : Finset V} (hXS : X ⊆ S) (X' : Finset ↥(S : Set V))
    (hmemX' : ∀ x : ↥(S : Set V), x ∈ X' ↔ x.1 ∈ X) :
    #(A.induce (X : Set V)).edgeFinset =
      #((A.induce (S : Set V)).edgeFinset.filter fun e ↦
        ∃ x₁ ∈ X', ∃ x₂ ∈ X', e = s(x₁, x₂)) := by
  classical
  let ι : ↥(X : Set V) → ↥(S : Set V) := fun x ↦ ⟨x.1, hXS x.2⟩
  have hι : Function.Injective ι := by rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl
  refine Finset.card_bij (fun e _ ↦ Sym2.map ι e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective hι h) (fun e he ↦ ?_)
  · induction e using Sym2.ind with | _ x₁ x₂ =>
      have hadj : (A.induce (S : Set V)).Adj (ι x₁) (ι x₂) :=
        (A.induce (X : Set V)).mem_edgeFinset.mp he
      exact Finset.mem_filter.mpr ⟨(A.induce (S : Set V)).mem_edgeFinset.mpr hadj,
        ι x₁, (hmemX' _).mpr x₁.2, ι x₂, (hmemX' _).mpr x₂.2, rfl⟩
  · obtain ⟨heS, x₁, hx₁, x₂, hx₂, rfl⟩ := Finset.mem_filter.mp he
    have hadj : A.Adj x₁.1 x₂.1 := (A.induce (S : Set V)).mem_edgeFinset.mp heS
    exact ⟨s(⟨x₁.1, (hmemX' x₁).mp hx₁⟩, ⟨x₂.1, (hmemX' x₂).mp hx₂⟩),
      (A.induce (X : Set V)).mem_edgeFinset.mpr hadj, rfl⟩

/-- For disjoint finite vertex sets `U, W : Finset V`, the edges of the induced subgraph on `U ∪ W`
partition into the edges induced on `U`, the edges induced on `W`, and the crossing edges between
`U` and `W`. -/
theorem card_edgeFinset_induce_union_eq [DecidableEq V] (A : _root_.SimpleGraph V)
    [DecidableRel A.Adj] {U W : Finset V} (hdisj : Disjoint U W) :
    #(A.induce ((U ∪ W : Finset V) : Set V)).edgeFinset =
      #(A.induce (U : Set V)).edgeFinset + #(A.induce (W : Set V)).edgeFinset +
        #(A.interedges U W) := by
  classical
  let S : Finset V := U ∪ W
  let A_S := A.induce (S : Set V)
  let U' : Finset ↥(S : Set V) := Finset.univ.filter (fun x ↦ x.1 ∈ U)
  let W' : Finset ↥(S : Set V) := Finset.univ.filter (fun x ↦ x.1 ∈ W)
  have hmemU' : ∀ x : ↥(S : Set V), x ∈ U' ↔ x.1 ∈ U := fun x ↦ by simp [U']
  have hmemW' : ∀ x : ↥(S : Set V), x ∈ W' ↔ x.1 ∈ W := fun x ↦ by simp [W']
  have hdisj' : Disjoint U' W' := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    exact Finset.disjoint_left.mp hdisj ((hmemU' x).mp hxU) ((hmemW' x).mp hxW)
  let EU := A_S.edgeFinset.filter fun e ↦ ∃ u₁ ∈ U', ∃ u₂ ∈ U', e = s(u₁, u₂)
  let EW := A_S.edgeFinset.filter fun e ↦ ∃ w₁ ∈ W', ∃ w₂ ∈ W', e = s(w₁, w₂)
  let EUW := A_S.edgeFinset.filter fun e ↦ ∃ u ∈ U', ∃ w ∈ W', e = s(u, w)
  -- Step 1: Verify pairwise disjointness of `EU`, `EW`, and `EUW`.
  have hEUW_disj : Disjoint (EU ∪ EW) EUW := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨_, u, huU, w, hwW, rfl⟩ := Finset.mem_filter.mp he2
    rcases Finset.mem_union.mp he1 with heU | heW
    · obtain ⟨_, u₁, hu₁, u₂, hu₂, heq⟩ := Finset.mem_filter.mp heU
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Finset.disjoint_left.mp hdisj' (h2 ▸ hu₂) hwW
      · exact Finset.disjoint_left.mp hdisj' (h2 ▸ hu₁) hwW
    · obtain ⟨_, w₁, hw₁, w₂, hw₂, heq⟩ := Finset.mem_filter.mp heW
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Finset.disjoint_left.mp hdisj' huU (h1 ▸ hw₁)
      · exact Finset.disjoint_left.mp hdisj' huU (h1 ▸ hw₂)
  have hEU_EW_disj : Disjoint EU EW := by
    rw [Finset.disjoint_left]
    intro e heU heW
    obtain ⟨_, u₁, hu₁, _, _, rfl⟩ := Finset.mem_filter.mp heU
    obtain ⟨_, w₁, hw₁, w₂, hw₂, heq⟩ := Finset.mem_filter.mp heW
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hdisj' hu₁ (h1 ▸ hw₁)
    · exact Finset.disjoint_left.mp hdisj' hu₁ (h1 ▸ hw₂)
  -- Step 2: Partition `A_S.edgeFinset` as `EU ∪ EW ∪ EUW`.
  have hunion : A_S.edgeFinset = EU ∪ EW ∪ EUW := by
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · induction e using Sym2.ind with | _ x y =>
        rcases Finset.mem_union.mp x.2 with hxU | hxW <;>
          rcases Finset.mem_union.mp y.2 with hyU | hyW
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨he, x, (hmemU' x).mpr hxU, y, (hmemU' y).mpr hyU, rfl⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, x, (hmemU' x).mpr hxU, y, (hmemW' y).mpr hyW, rfl⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, y, (hmemU' y).mpr hyU, x, (hmemW' x).mpr hxW,
              Sym2.eq_swap⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, x, (hmemW' x).mpr hxW, y, (hmemW' y).mpr hyW, rfl⟩))
    · rcases Finset.mem_union.mp he with he1 | he2
      · rcases Finset.mem_union.mp he1 with heU | heW
        · exact (Finset.mem_filter.mp heU).1
        · exact (Finset.mem_filter.mp heW).1
      · exact (Finset.mem_filter.mp he2).1
  -- Step 3: Match cardinalities of the three parts with `U`, `W`, and `interedges U W`.
  have hcard_EU : #(A.induce (U : Set V)).edgeFinset = #EU := by
    convert card_edgeFinset_induce_eq_filter_subset A Finset.subset_union_left U' hmemU'
  have hcard_EW : #(A.induce (W : Set V)).edgeFinset = #EW := by
    convert card_edgeFinset_induce_eq_filter_subset A Finset.subset_union_right W' hmemW'
  have hcard_EUW : #(A.interedges U W) = #EUW := by
    have hmap : #(A.interedges U W) = #(A_S.interedges U' W') := by
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1, Finset.mem_union_left W (A.mem_interedges_iff.mp hp).1⟩,
          ⟨p.2, Finset.mem_union_right U (A.mem_interedges_iff.mp hp).2.1⟩))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
      · obtain ⟨hu, hw, hadj⟩ := A.mem_interedges_iff.mp hp
        exact A_S.mk_mem_interedges_iff.mpr ⟨(hmemU' _).mpr hu, (hmemW' _).mpr hw, hadj⟩
      · exact Prod.ext (congrArg Subtype.val (Prod.mk.inj h).1)
          (congrArg Subtype.val (Prod.mk.inj h).2)
      · obtain ⟨hq1, hq2, hadj⟩ := A_S.mem_interedges_iff.mp hq
        exact ⟨(q.1.1, q.2.1),
          A.mk_mem_interedges_iff.mpr ⟨(hmemU' q.1).mp hq1, (hmemW' q.2).mp hq2, hadj⟩,
          Prod.ext (Subtype.eta q.1 _) (Subtype.eta q.2 _)⟩
    rw [hmap]
    exact card_interedges_eq_card_edgeFinset_filter A_S hdisj'
  rw [show #(A.induce (S : Set V)).edgeFinset = #A_S.edgeFinset from rfl, hunion,
    Finset.card_union_of_disjoint hEUW_disj, Finset.card_union_of_disjoint hEU_EW_disj,
    hcard_EU, hcard_EW, hcard_EUW]

/-- Disjoint induced-union corollary of
`PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood`:
if `U, W : Finset V` are disjoint and satisfy both `HasCliqueNeighborhood A U W` and
`HasCliqueNeighborhood A W U`, then
`4 * #(A.interedges U W) ≤ 2 * #(A.induce ↑(U ∪ W)).edgeFinset + #U + #W`. -/
theorem four_mul_card_interedges_le_of_hasCliqueNeighborhood [DecidableEq V]
    (A : _root_.SimpleGraph V) [DecidableRel A.Adj] {U W : Finset V} (hdisj : Disjoint U W)
    (hUW : HasCliqueNeighborhood A (U : Set V) (W : Set V))
    (hWU : HasCliqueNeighborhood A (W : Set V) (U : Set V)) :
    4 * #(A.interedges U W) ≤
      2 * #(A.induce ((U ∪ W : Finset V) : Set V)).edgeFinset + #U + #W := by
  have h1 := two_mul_card_interedges_le_of_hasCliqueNeighborhood A hUW hWU
  have h2 := card_edgeFinset_induce_union_eq A hdisj
  omega

end NeighborhoodCliqueBound

/-! ### 4. Sharpness and Counterexamples on `Fin 4` -/

section Witnesses

private lemma card_edgeFinset_induce_top_fin4_of_card_two {S : Finset (Fin 4)} (hS : #S = 2) :
    #((⊤ : _root_.SimpleGraph (Fin 4)).induce (S : Set (Fin 4))).edgeFinset = 1 := by
  classical
  rw [← Set.ncard_coe_finset, _root_.SimpleGraph.coe_edgeFinset, _root_.SimpleGraph.induce_top,
    ← _root_.SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    _root_.SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  have hcard : Fintype.card (S : Set (Fin 4)) = 2 := by simpa using hS
  rw [hcard]
  decide

/-- Positive tightness result on `Fin 4`: inside the complete graph `⊤ : SimpleGraph (Fin 4)`,
the bipartition `U = {0, 1}`, `W = {2, 3}` satisfies both `HasCliqueNeighborhood` hypotheses and
achieves exact equality `2 * 4 = 2 * 1 + 2 * 1 + 2 + 2` in
`PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood`. -/
theorem hasCliqueNeighborhood_tightness_fin4 :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      HasCliqueNeighborhood (⊤ : _root_.SimpleGraph (Fin 4))
        (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      HasCliqueNeighborhood (⊤ : _root_.SimpleGraph (Fin 4))
        (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∧
      #((⊤ : _root_.SimpleGraph (Fin 4)).interedges {0, 1} {2, 3}) = 4 ∧
      #((⊤ : _root_.SimpleGraph (Fin 4)).induce
          (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 ∧
      #((⊤ : _root_.SimpleGraph (Fin 4)).induce
          (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 ∧
      2 * #((⊤ : _root_.SimpleGraph (Fin 4)).interedges {0, 1} {2, 3}) =
        2 * #((⊤ : _root_.SimpleGraph (Fin 4)).induce
            (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset +
          2 * #((⊤ : _root_.SimpleGraph (Fin 4)).induce
            (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset +
          #({0, 1} : Finset (Fin 4)) + #({2, 3} : Finset (Fin 4)) := by
  have hdisj : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
  have hinter : #((⊤ : _root_.SimpleGraph (Fin 4)).interedges {0, 1} {2, 3}) = 4 := by decide
  have hindU :
      #((⊤ : _root_.SimpleGraph (Fin 4)).induce
          (({0, 1} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 :=
    card_edgeFinset_induce_top_fin4_of_card_two (by decide)
  have hindW :
      #((⊤ : _root_.SimpleGraph (Fin 4)).induce
          (({2, 3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 1 :=
    card_edgeFinset_induce_top_fin4_of_card_two (by decide)
  have hcU : (#({0, 1} : Finset (Fin 4)) : ℕ) = 2 := by decide
  have hcW : (#({2, 3} : Finset (Fin 4)) : ℕ) = 2 := by decide
  refine ⟨hdisj, hasCliqueNeighborhood_top _ _, hasCliqueNeighborhood_top _ _,
    hinter, hindU, hindW, ?_⟩
  omega

/-- Negative sharpness counterexample on `Fin 4`: the star graph `K_{3,1}` on `Fin 4` with parts
`U = {0, 1, 2}` and `W = {3}` satisfies the one-sided condition `HasCliqueNeighborhood A U W`,
violates `HasCliqueNeighborhood A W U`, and strictly exceeds the bound of
`PaperLib.SimpleGraph.two_mul_card_interedges_le_of_hasCliqueNeighborhood` (`2 * 3 = 6 > 4`). -/
theorem hasCliqueNeighborhood_one_sided_counterexample_fin4 :
    Disjoint ({0, 1, 2} : Finset (Fin 4)) {3} ∧
      HasCliqueNeighborhood
        ((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4)))
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) (({3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ HasCliqueNeighborhood
        ((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4)))
        (({3} : Finset (Fin 4)) : Set (Fin 4)) (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
      #(((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4))).interedges {0, 1, 2} {3}) = 3 ∧
      #(((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4))).induce
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 0 ∧
      #(((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4))).induce
        (({3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset = 0 ∧
      2 * #(((⊤ : _root_.SimpleGraph (Fin 4)).between
            (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
            (({3} : Finset (Fin 4)) : Set (Fin 4))).induce
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset +
        2 * #(((⊤ : _root_.SimpleGraph (Fin 4)).between
            (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
            (({3} : Finset (Fin 4)) : Set (Fin 4))).induce
          (({3} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset +
        #({0, 1, 2} : Finset (Fin 4)) + #({3} : Finset (Fin 4)) <
        2 * #(((⊤ : _root_.SimpleGraph (Fin 4)).between
          (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))
          (({3} : Finset (Fin 4)) : Set (Fin 4))).interedges {0, 1, 2} {3}) := by
  let U : Finset (Fin 4) := {0, 1, 2}
  let W : Finset (Fin 4) := {3}
  let A : _root_.SimpleGraph (Fin 4) :=
    (⊤ : _root_.SimpleGraph (Fin 4)).between (U : Set (Fin 4)) (W : Set (Fin 4))
  have hdisj : Disjoint U W := by decide
  have hUW : HasCliqueNeighborhood A (U : Set (Fin 4)) (W : Set (Fin 4)) :=
    HasCliqueNeighborhood.of_subsingleton_right A _ (by simp [W])
  have hnotWU : ¬ HasCliqueNeighborhood A (W : Set (Fin 4)) (U : Set (Fin 4)) := by
    intro h
    have h01 : A.Adj (0 : Fin 4) 1 := by
      refine h.adj (u := 3) (w₁ := 0) (w₂ := 1) (by simp [W]) (by simp [U]) (by simp [U]) ?_ ?_
        (by decide)
      · exact ⟨by decide, Or.inr ⟨by simp [W], by simp [U]⟩⟩
      · exact ⟨by decide, Or.inr ⟨by simp [W], by simp [U]⟩⟩
    rcases h01 with ⟨_, ⟨_, h1⟩ | ⟨h0, _⟩⟩
    · revert h1; decide
    · revert h0; decide
  have hinter : #(A.interedges U W) = 3 := by
    have heq : A.interedges U W = U ×ˢ W := by
      ext ⟨x, y⟩
      simp only [_root_.SimpleGraph.mem_interedges_iff, Finset.mem_product]
      refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hx, hy⟩ ↦ ⟨hx, hy, ?_⟩⟩
      have hne : x ≠ y := fun heq ↦ Finset.disjoint_left.mp hdisj hx (heq ▸ hy)
      exact ⟨hne, Or.inl ⟨hx, hy⟩⟩
    rw [heq, Finset.card_product]
    decide
  have hindU : #(A.induce (U : Set (Fin 4))).edgeFinset = 0 := by
    rw [Finset.card_eq_zero, _root_.SimpleGraph.edgeFinset_eq_empty]
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [_root_.SimpleGraph.induce_adj, _root_.SimpleGraph.bot_adj, iff_false]
    rintro ⟨_, ⟨_, hyW⟩ | ⟨hxW, _⟩⟩
    · exact Finset.disjoint_left.mp hdisj hy hyW
    · exact Finset.disjoint_left.mp hdisj hx hxW
  have hindW : #(A.induce (W : Set (Fin 4))).edgeFinset = 0 := by
    rw [Finset.card_eq_zero, _root_.SimpleGraph.edgeFinset_eq_empty]
    ext ⟨x, hx⟩ ⟨y, hy⟩
    have hx3 : x = 3 := by simpa [W] using hx
    have hy3 : y = 3 := by simpa [W] using hy
    simp [hx3, hy3]
  have hcU : #U = 3 := by decide
  have hcW : #W = 1 := by decide
  refine ⟨hdisj, hUW, hnotWU, hinter, hindU, hindW, ?_⟩
  dsimp only [A, U, W] at hinter hindU hindW hcU hcW
  omega

end Witnesses

end PaperLib.SimpleGraph

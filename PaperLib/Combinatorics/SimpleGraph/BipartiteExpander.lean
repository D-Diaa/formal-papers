module

public import PaperLib.Combinatorics.SimpleGraph.Jumbled

/-!
# Bipartite Expanders and Labeled Homomorphism Counting

This module develops bipartite one-sided `(p, η)`-expanders, degree-concentration bounds, and
labeled homomorphism counting lemmas in `k`-partite expander graphs:

1. **Bipartite edge counts and expanders**: `SimpleGraph.edgeCountBetweenRel`,
   `SimpleGraph.bipartiteRel`, `SimpleGraph.IsBipartiteExpander`, symmetry, and the quantitative
   bridge from `SimpleGraph.IsJumbled`.
2. **Degree concentration**: `SimpleGraph.IsBipartiteExpander.card_bad_degree_le`, showing that
   at most `2 * η * |U|` vertices in `X ⊆ U` deviate from expected degree `p * |Y|` into `Y` by
   more than `η * p * |Y|`.
3. **Labeled homomorphism counting lemmas**: `SimpleGraph.labeledHomFinset`,
   `SimpleGraph.abs_card_labeledHomFinset_sub_le` (error `6 * η * |E(H)| * N ^ k` for `0 ≤ p ≤ 1`),
   and the sharper bound `SimpleGraph.abs_card_labeledHomFinset_sub_le_of_le_half` (error
   `3 * η * |E(H)| * N ^ k` when `0 ≤ p ≤ 1 / 2`).

## Main declarations

* `SimpleGraph.edgeCountBetweenRel`, `SimpleGraph.edgeCountBetweenRel_def`,
  `SimpleGraph.edgeCountBetweenRel_eq_card_filter`, `SimpleGraph.edgeCountBetweenRel_empty_left`,
  `SimpleGraph.edgeCountBetweenRel_empty_right`, `SimpleGraph.edgeCountBetweenRel_comm`,
  `SimpleGraph.edgeCountBetweenRel_le_card_mul_card`, `SimpleGraph.edgeCountBetweenRel_eq_sum`,
  `SimpleGraph.bipartiteRel`, `SimpleGraph.bipartiteRel_def`, `SimpleGraph.bipartiteRel_apply`,
  `SimpleGraph.edgeCountBetweenRel_bipartiteRel`: ordered edge counts for bipartite relations.
* `SimpleGraph.IsBipartiteExpander`, `SimpleGraph.isBipartiteExpander_def`,
  `SimpleGraph.isBipartiteExpander_iff`, `SimpleGraph.IsBipartiteExpander.symm`,
  `SimpleGraph.IsJumbled.isBipartiteExpander`: bipartite one-sided `(p, η)`-expanders.
* `SimpleGraph.IsBipartiteExpander.card_bad_degree_le`: degree-typicality bound for subsets of
  bipartite expanders.
* `SimpleGraph.labeledHomFinset`, `SimpleGraph.labeledHomFinset_def`,
  `SimpleGraph.mem_labeledHomFinset`, `SimpleGraph.abs_card_labeledHomFinset_sub_le`,
  `SimpleGraph.abs_card_labeledHomFinset_sub_le_of_le_half`: labeled pattern counting in
  `k`-partite expanders.
-/

public section

open Finset

namespace SimpleGraph

section BipartiteExpander

variable {U V : Type*}

/-- The number of pairs `(u, v) ∈ X ×ˢ Y` satisfying a bipartite relation `E : U → V → Prop`. -/
noncomputable def edgeCountBetweenRel (E : U → V → Prop) (X : Finset U) (Y : Finset V) : ℕ := by
  classical exact #{p ∈ X ×ˢ Y | E p.1 p.2}

/-- Definitional `Set.ncard` characterization of `SimpleGraph.edgeCountBetweenRel`. -/
lemma edgeCountBetweenRel_def (E : U → V → Prop) (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel E X Y = ({p : U × V | p.1 ∈ X ∧ p.2 ∈ Y ∧ E p.1 p.2}).ncard := by
  classical
  unfold edgeCountBetweenRel
  rw [← Set.ncard_coe_finset]
  congr 1; ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Set.mem_ofPred, and_assoc]

/-- On a decidable relation `E`, `edgeCountBetweenRel E X Y` equals
`#{p ∈ X ×ˢ Y | E p.1 p.2}`. -/
theorem edgeCountBetweenRel_eq_card_filter (E : U → V → Prop) [DecidableRel E]
    (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel E X Y = #{p ∈ X ×ˢ Y | E p.1 p.2} := by
  unfold edgeCountBetweenRel; congr

@[simp]
theorem edgeCountBetweenRel_empty_left (E : U → V → Prop) (Y : Finset V) :
    edgeCountBetweenRel E ∅ Y = 0 := by
  classical simp [edgeCountBetweenRel]

@[simp]
theorem edgeCountBetweenRel_empty_right (E : U → V → Prop) (X : Finset U) :
    edgeCountBetweenRel E X ∅ = 0 := by
  classical simp [edgeCountBetweenRel]

/-- Symmetry of `SimpleGraph.edgeCountBetweenRel` under swapping `X` and `Y`. -/
theorem edgeCountBetweenRel_comm (E : U → V → Prop) (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel E X Y = edgeCountBetweenRel (fun y x ↦ E x y) Y X := by
  classical
  unfold edgeCountBetweenRel
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨p.swap, ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, Prod.swap_swap p⟩

/-- Trivial upper bound `edgeCountBetweenRel E X Y ≤ #X * #Y`. -/
theorem edgeCountBetweenRel_le_card_mul_card (E : U → V → Prop) (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel E X Y ≤ #X * #Y := by
  classical
  unfold edgeCountBetweenRel
  rw [← Finset.card_product]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Row-sum decomposition of `edgeCountBetweenRel E X Y`. -/
theorem edgeCountBetweenRel_eq_sum (E : U → V → Prop) (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel E X Y = ∑ x ∈ X, edgeCountBetweenRel E {x} Y := by
  classical
  simp_rw [edgeCountBetweenRel]
  have hbiUnion :
      {p ∈ X ×ˢ Y | E p.1 p.2} =
        X.biUnion fun x ↦ {p ∈ ({x} : Finset U) ×ˢ Y | E p.1 p.2} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, ⟨rfl, hy⟩, hxy⟩,
      fun ⟨_, hx, ⟨hEq, hy⟩, hxy⟩ ↦ ⟨⟨hEq ▸ hx, hy⟩, hxy⟩⟩
  rw [hbiUnion, Finset.card_biUnion]
  intro x₁ _ x₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro ⟨u, v⟩ h1 h2
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at h1 h2
  exact hne (h1.1.1.symm.trans h2.1.1)

/-- Bipartite adjacency relation `u ~ v` extracted from a simple graph on `U ⊕ V`. -/
def bipartiteRel (G : SimpleGraph (U ⊕ V)) (u : U) (v : V) : Prop :=
  G.Adj (.inl u) (.inr v)

/-- Definitional unfolding of `SimpleGraph.bipartiteRel`. -/
theorem bipartiteRel_def (G : SimpleGraph (U ⊕ V)) (u : U) (v : V) :
    G.bipartiteRel u v = G.Adj (.inl u) (.inr v) := by
  unfold bipartiteRel; rfl

@[simp]
theorem bipartiteRel_apply (G : SimpleGraph (U ⊕ V)) (u : U) (v : V) :
    G.bipartiteRel u v ↔ G.Adj (.inl u) (.inr v) := by
  unfold bipartiteRel; rfl

/-- Agreement between `edgeCountBetweenRel G.bipartiteRel` and `SimpleGraph.edgeCountBetween`. -/
theorem edgeCountBetweenRel_bipartiteRel (G : SimpleGraph (U ⊕ V)) (X : Finset U) (Y : Finset V) :
    edgeCountBetweenRel G.bipartiteRel X Y =
      G.edgeCountBetween (X.map Function.Embedding.inl) (Y.map Function.Embedding.inr) := by
  classical
  unfold edgeCountBetweenRel
  rw [G.edgeCountBetween_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.1 h.2
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hab
    rcases hab with ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, hadj⟩
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hadj⟩, rfl⟩

/-- A bipartite relation `E : U → V → Prop` on finite sets `U, V` is a `(p, η)`-expander if for
all `X ⊆ U` and `Y ⊆ V` with `|X| ≥ η |U|` and `|Y| ≥ η |V|`, the edge count between `X` and `Y`
satisfies `|e(X, Y) - p |X| |Y|| ≤ η * (p * |X| * |Y|)`. -/
def IsBipartiteExpander [Fintype U] [Fintype V] (E : U → V → Prop) (p η : ℝ) : Prop :=
  ∀ (X : Finset U) (Y : Finset V),
    η * (Fintype.card U : ℝ) ≤ (#X : ℝ) →
    η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
      |(edgeCountBetweenRel E X Y : ℝ) - p * (#X : ℝ) * (#Y : ℝ)| ≤ η * (p * (#X : ℝ) * (#Y : ℝ))

/-- Definitional unfolding of `SimpleGraph.IsBipartiteExpander`. -/
theorem isBipartiteExpander_def [Fintype U] [Fintype V] (E : U → V → Prop) (p η : ℝ) :
    IsBipartiteExpander E p η =
      ∀ (X : Finset U) (Y : Finset V),
        η * (Fintype.card U : ℝ) ≤ (#X : ℝ) →
        η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
          |(edgeCountBetweenRel E X Y : ℝ) - p * (#X : ℝ) * (#Y : ℝ)| ≤
            η * (p * (#X : ℝ) * (#Y : ℝ)) := by
  unfold IsBipartiteExpander; rfl

/-- Characterization of `SimpleGraph.IsBipartiteExpander`. -/
theorem isBipartiteExpander_iff [Fintype U] [Fintype V] {E : U → V → Prop} {p η : ℝ} :
    IsBipartiteExpander E p η ↔
      ∀ (X : Finset U) (Y : Finset V),
        η * (Fintype.card U : ℝ) ≤ (#X : ℝ) →
        η * (Fintype.card V : ℝ) ≤ (#Y : ℝ) →
          |(edgeCountBetweenRel E X Y : ℝ) - p * (#X : ℝ) * (#Y : ℝ)| ≤
            η * (p * (#X : ℝ) * (#Y : ℝ)) := by
  unfold IsBipartiteExpander; rfl

/-- Symmetry of `SimpleGraph.IsBipartiteExpander` under transposing the parts `U` and `V`. -/
theorem IsBipartiteExpander.symm [Fintype U] [Fintype V] {E : U → V → Prop} {p η : ℝ}
    (h : IsBipartiteExpander E p η) :
    IsBipartiteExpander (fun v u ↦ E u v) p η := by
  intro Y X hY hX
  rw [← edgeCountBetweenRel_comm]
  have hmul : p * (#Y : ℝ) * (#X : ℝ) = p * (#X : ℝ) * (#Y : ℝ) := by ring
  rw [hmul]
  exact h X Y hX hY

/-- A jumbled simple graph on `U ⊕ V` with `|U| = |V| = N` and jumbledness parameter
`η ^ 2 * p * N` induces a bipartite `(p, η)`-expander on `U × V`. -/
theorem IsJumbled.isBipartiteExpander [Fintype U] [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {N : ℕ} (hU : Fintype.card U = N) (hV : Fintype.card V = N) {p η : ℝ}
    (hp : 0 ≤ p) (hη : 0 ≤ η) (hG : G.IsJumbled p (η ^ 2 * p * (N : ℝ))) :
    IsBipartiteExpander G.bipartiteRel p η := by
  intro X Y hX hY
  rw [hU] at hX
  rw [hV] at hY
  let X' : Finset (U ⊕ V) := X.map Function.Embedding.inl
  let Y' : Finset (U ⊕ V) := Y.map Function.Embedding.inr
  have hdisj : Disjoint X' Y' := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [X', Y', Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hz1 hz2
    rcases hz1 with ⟨u, _, rfl⟩
    rcases hz2 with ⟨v, _, h⟩
    cases h
  have hcardX : #X' = #X := Finset.card_map _
  have hcardY : #Y' = #Y := Finset.card_map _
  have hj := SimpleGraph.isJumbled_iff.mp hG X' Y' hdisj
  rw [← edgeCountBetweenRel_bipartiteRel, hcardX, hcardY] at hj
  have hsqrt_ge : η * (N : ℝ) ≤ Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := by
    rw [← Real.sqrt_sq (mul_nonneg hη (Nat.cast_nonneg N))]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact mul_le_mul hX hY (mul_nonneg hη (Nat.cast_nonneg N)) (Nat.cast_nonneg _)
  have hsq_id : Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) =
      (#X : ℝ) * (#Y : ℝ) :=
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  calc
    |(edgeCountBetweenRel G.bipartiteRel X Y : ℝ) - p * (#X : ℝ) * (#Y : ℝ)|
      ≤ (η ^ 2 * p * (N : ℝ)) * Real.sqrt ((#X : ℝ) * (#Y : ℝ)) := hj
    _ = (η * (N : ℝ)) * (η * p * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by ring
    _ ≤ Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * (η * p * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) :=
        mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
    _ = η * p * (Real.sqrt ((#X : ℝ) * (#Y : ℝ)) * Real.sqrt ((#X : ℝ) * (#Y : ℝ))) := by ring
    _ = η * (p * (#X : ℝ) * (#Y : ℝ)) := by rw [hsq_id]; ring

private lemma card_high_degree_le [Fintype U] [Fintype V]
    {E : U → V → Prop} {p η : ℝ} (hExp : IsBipartiteExpander E p η) (hη : 0 ≤ η)
    (X : Finset U) (Y : Finset V) (hY : η * (Fintype.card V : ℝ) ≤ (#Y : ℝ)) :
    let X₁ : Finset U := by
      classical
      exact {x ∈ X | p * (#Y : ℝ) + η * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ)}
    (#X₁ : ℝ) ≤ η * (Fintype.card U : ℝ) := by
  classical
  dsimp only
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hEmpty :
        {x ∈ X | p * (#Y : ℝ) + 0 * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ)} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 : (0 : ℝ) * (Fintype.card U : ℝ) ≤ (#({x} : Finset U) : ℝ) := by simp
      have h2 : (0 : ℝ) * (Fintype.card V : ℝ) ≤ (#Y : ℝ) := by simp
      have hexp := (abs_le.mp (hExp {x} Y h1 h2)).2
      simp only [Finset.card_singleton, Nat.cast_one, mul_one, zero_mul] at hexp
      linarith [hx.2]
    rw [hEmpty]; simp
  · by_cases hU : Nonempty U
    · have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let X₁ : Finset U :=
        {x ∈ X | p * (#Y : ℝ) + η * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ)}
      by_contra hlt
      push Not at hlt
      have hge : η * (Fintype.card U : ℝ) ≤ (#X₁ : ℝ) := hlt.le
      have hX₁_pos : 0 < (#X₁ : ℝ) := (mul_pos hη_pos hU_pos).trans hlt
      have hX₁_ne : X₁.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX₁_pos)
      have hsum_gt :
          ∑ _x ∈ X₁, (p * (#Y : ℝ) + η * (p * (#Y : ℝ))) <
            ∑ x ∈ X₁, (edgeCountBetweenRel E {x} Y : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hX₁_ne fun x hx ↦ (Finset.mem_filter.mp hx).2
      simp only [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
        ← edgeCountBetweenRel_eq_sum] at hsum_gt
      have hexp := (abs_le.mp (hExp X₁ Y hge hY)).2
      linarith [show (#X₁ : ℝ) * (p * (#Y : ℝ) + η * (p * (#Y : ℝ))) =
        p * (#X₁ : ℝ) * (#Y : ℝ) + η * (p * (#X₁ : ℝ) * (#Y : ℝ)) by ring]
    · rw [not_nonempty_iff] at hU
      have hEmpty :
          {x ∈ X | p * (#Y : ℝ) + η * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ)} = ∅ :=
        Finset.eq_empty_of_isEmpty _
      rw [hEmpty]; simp

private lemma card_low_degree_le [Fintype U] [Fintype V]
    {E : U → V → Prop} {p η : ℝ} (hExp : IsBipartiteExpander E p η) (hη : 0 ≤ η)
    (X : Finset U) (Y : Finset V) (hY : η * (Fintype.card V : ℝ) ≤ (#Y : ℝ)) :
    let X₂ : Finset U := by
      classical
      exact {x ∈ X | (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - η * (p * (#Y : ℝ))}
    (#X₂ : ℝ) ≤ η * (Fintype.card U : ℝ) := by
  classical
  dsimp only
  rcases eq_or_lt_of_le hη with rfl | hη_pos
  · have hEmpty :
        {x ∈ X | (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - 0 * (p * (#Y : ℝ))} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 : (0 : ℝ) * (Fintype.card U : ℝ) ≤ (#({x} : Finset U) : ℝ) := by simp
      have h2 : (0 : ℝ) * (Fintype.card V : ℝ) ≤ (#Y : ℝ) := by simp
      have hexp := (abs_le.mp (hExp {x} Y h1 h2)).1
      simp only [Finset.card_singleton, Nat.cast_one, mul_one, zero_mul] at hexp
      linarith [hx.2]
    rw [hEmpty]; simp
  · by_cases hU : Nonempty U
    · have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      let X₂ : Finset U :=
        {x ∈ X | (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - η * (p * (#Y : ℝ))}
      by_contra hlt
      push Not at hlt
      have hge : η * (Fintype.card U : ℝ) ≤ (#X₂ : ℝ) := hlt.le
      have hX₂_pos : 0 < (#X₂ : ℝ) := (mul_pos hη_pos hU_pos).trans hlt
      have hX₂_ne : X₂.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hX₂_pos)
      have hsum_lt :
          ∑ x ∈ X₂, (edgeCountBetweenRel E {x} Y : ℝ) <
            ∑ _x ∈ X₂, (p * (#Y : ℝ) - η * (p * (#Y : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty hX₂_ne fun x hx ↦ (Finset.mem_filter.mp hx).2
      simp only [Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
        ← edgeCountBetweenRel_eq_sum] at hsum_lt
      have hexp := (abs_le.mp (hExp X₂ Y hge hY)).1
      linarith [show (#X₂ : ℝ) * (p * (#Y : ℝ) - η * (p * (#Y : ℝ))) =
        p * (#X₂ : ℝ) * (#Y : ℝ) - η * (p * (#X₂ : ℝ) * (#Y : ℝ)) by ring]
    · rw [not_nonempty_iff] at hU
      have hEmpty :
          {x ∈ X | (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - η * (p * (#Y : ℝ))} = ∅ :=
        Finset.eq_empty_of_isEmpty _
      rw [hEmpty]; simp

/-- **Degree concentration in bipartite expanders**: if `E` is a `(p, η)`-expander (`p, η ≥ 0`)
and `Y ⊆ V` satisfies `|Y| ≥ η |V|`, then for every `X ⊆ U`, at most `2 * η * |U|` vertices
`x ∈ X` fail to satisfy `|e({x}, Y) - p |Y|| ≤ η * (p * |Y|)`. -/
theorem IsBipartiteExpander.card_bad_degree_le [Fintype U] [DecidableEq U] [Fintype V]
    {E : U → V → Prop} {p η : ℝ} (hExp : IsBipartiteExpander E p η) (_hp : 0 ≤ p) (hη : 0 ≤ η)
    (X : Finset U) (Y : Finset V) (hY : η * (Fintype.card V : ℝ) ≤ (#Y : ℝ)) :
    ∃ X' ⊆ X, (#(X \ X') : ℝ) ≤ 2 * η * (Fintype.card U : ℝ) ∧
      ∀ x ∈ X', |(edgeCountBetweenRel E {x} Y : ℝ) - p * (#Y : ℝ)| ≤ η * (p * (#Y : ℝ)) := by
  classical
  let X₁ : Finset U :=
    {x ∈ X | p * (#Y : ℝ) + η * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ)}
  let X₂ : Finset U :=
    {x ∈ X | (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - η * (p * (#Y : ℝ))}
  let X' : Finset U := X \ (X₁ ∪ X₂)
  have hX₁_le : (#X₁ : ℝ) ≤ η * (Fintype.card U : ℝ) := card_high_degree_le hExp hη X Y hY
  have hX₂_le : (#X₂ : ℝ) ≤ η * (Fintype.card U : ℝ) := card_low_degree_le hExp hη X Y hY
  refine ⟨X', Finset.sdiff_subset, ?_, ?_⟩
  · have hsub : X \ X' ⊆ X₁ ∪ X₂ := by
      intro x hx
      simp only [X', Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      by_contra hnot
      exact hx.2 ⟨hx.1, hnot⟩
    have hcard_le : #(X \ X') ≤ #X₁ + #X₂ :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le X₁ X₂)
    have hcast : (#(X \ X') : ℝ) ≤ (#X₁ : ℝ) + (#X₂ : ℝ) := by exact_mod_cast hcard_le
    linarith
  · intro x hx
    simp only [X', X₁, X₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
      not_or, not_and] at hx
    rw [abs_le]
    have hlow : ¬ (edgeCountBetweenRel E {x} Y : ℝ) < p * (#Y : ℝ) - η * (p * (#Y : ℝ)) :=
      hx.2.2 hx.1
    have hhigh : ¬ p * (#Y : ℝ) + η * (p * (#Y : ℝ)) < (edgeCountBetweenRel E {x} Y : ℝ) :=
      hx.2.1 hx.1
    push Not at hlow hhigh
    exact ⟨by linarith, by linarith⟩

end BipartiteExpander

section HomomorphismCounting

/-- The finite set of labeled homomorphisms from `H : SimpleGraph (Fin k)` into a `k`-partite
relation `E : ∀ i j : Fin k, V i → V j → Prop` restricted to subsets `U i ⊆ V i`. -/
noncomputable def labeledHomFinset {k : ℕ} {V : Fin k → Type*}
    (H : SimpleGraph (Fin k)) (E : ∀ i j : Fin k, V i → V j → Prop)
    (U : ∀ i : Fin k, Finset (V i)) : Finset (∀ i : Fin k, V i) := by
  classical
  exact {v ∈ Fintype.piFinset U | ∀ i j, H.Adj i j → E i j (v i) (v j)}

/-- Definitional unfolding of `SimpleGraph.labeledHomFinset` under decidability instances. -/
theorem labeledHomFinset_def {k : ℕ} {V : Fin k → Type*}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (E : ∀ i j : Fin k, V i → V j → Prop) [∀ i j, DecidableRel (E i j)]
    (U : ∀ i : Fin k, Finset (V i)) :
    labeledHomFinset H E U =
      {v ∈ Fintype.piFinset U | ∀ i j, H.Adj i j → E i j (v i) (v j)} := by
  classical
  unfold labeledHomFinset
  congr

@[simp]
theorem mem_labeledHomFinset {k : ℕ} {V : Fin k → Type*}
    {H : SimpleGraph (Fin k)} {E : ∀ i j : Fin k, V i → V j → Prop}
    {U : ∀ i : Fin k, Finset (V i)} {v : ∀ i : Fin k, V i} :
    v ∈ labeledHomFinset H E U ↔
      (∀ i, v i ∈ U i) ∧ (∀ i j, H.Adj i j → E i j (v i) (v j)) := by
  classical
  simp [labeledHomFinset, Fintype.mem_piFinset]

private lemma card_labeledHomFinset_le_prod {k : ℕ} {V : Fin k → Type*}
    (H : SimpleGraph (Fin k)) (E : ∀ i j : Fin k, V i → V j → Prop)
    (U : ∀ i : Fin k, Finset (V i)) :
    (labeledHomFinset H E U).card ≤ ∏ i : Fin k, #(U i) := by
  classical
  calc
    (labeledHomFinset H E U).card ≤ (Fintype.piFinset U).card := by
      unfold labeledHomFinset
      exact Finset.card_le_card (Finset.filter_subset _ _)
    _ = ∏ i : Fin k, #(U i) := Fintype.card_piFinset U

private lemma prod_card_le_pow {k N : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (hcard : ∀ i : Fin k, Fintype.card (V i) = N) (U : ∀ i : Fin k, Finset (V i)) :
    ∏ i : Fin k, (#(U i) : ℝ) ≤ (N : ℝ) ^ k := by
  calc
    ∏ i : Fin k, (#(U i) : ℝ) ≤ ∏ _i : Fin k, (N : ℝ) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
      have hle : #(U i) ≤ Fintype.card (V i) := Finset.card_le_univ (U i)
      rw [hcard i] at hle
      exact Nat.cast_le.mpr hle
    _ = (N : ℝ) ^ k := by simp

private lemma prod_card_le_of_exists_lt {k N : ℕ} {V : Fin k → Type*} [∀ i, Fintype (V i)]
    (hcard : ∀ i : Fin k, Fintype.card (V i) = N) (U : ∀ i : Fin k, Finset (V i))
    {B : ℝ} (hB : 0 ≤ B) {i₀ : Fin k} (hi₀ : (#(U i₀) : ℝ) ≤ B) :
    ∏ i : Fin k, (#(U i) : ℝ) ≤ B * (N : ℝ) ^ (k - 1) := by
  have hsplit :
      ∏ i : Fin k, (#(U i) : ℝ) =
        (#(U i₀) : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (#(U i) : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun i ↦ (#(U i) : ℝ)) (Finset.mem_univ i₀)).symm
  have herase_le : ∏ i ∈ Finset.univ.erase i₀, (#(U i) : ℝ) ≤ (N : ℝ) ^ (k - 1) := by
    calc
      ∏ i ∈ Finset.univ.erase i₀, (#(U i) : ℝ) ≤ ∏ _i ∈ Finset.univ.erase i₀, (N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
        have hle : #(U i) ≤ Fintype.card (V i) := Finset.card_le_univ (U i)
        rw [hcard i] at hle
        exact Nat.cast_le.mpr hle
      _ = (N : ℝ) ^ #(Finset.univ.erase i₀) := Finset.prod_const _
      _ = (N : ℝ) ^ (k - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [hsplit]
  exact mul_le_mul hi₀ herase_le (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) hB

private lemma abs_sub_le_of_nonneg_le {a b M : ℝ} (ha₀ : 0 ≤ a) (haM : a ≤ M)
    (hb₀ : 0 ≤ b) (hbM : b ≤ M) :
    |a - b| ≤ M := by
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma one_add_pow_le {η : ℝ} (hη : 0 ≤ η) (s : ℕ) (hs : (s : ℝ) * η ≤ 1 / 2) :
    (1 + η) ^ s ≤ 1 + 2 * (s : ℝ) * η := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_prev : (s : ℝ) * η ≤ 1 / 2 := by
      have : (s : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.le_succ s
      nlinarith
    have ih' := ih hs_prev
    have hquad : 2 * (s : ℝ) * η ^ 2 ≤ η := by
      have h2 : 2 * (s : ℝ) * η ≤ 1 := by linarith
      nlinarith
    rw [pow_succ]
    calc
      (1 + η) ^ s * (1 + η) ≤ (1 + 2 * (s : ℝ) * η) * (1 + η) :=
        mul_le_mul_of_nonneg_right ih' (by linarith)
      _ = 1 + (2 * (s : ℝ) + 1) * η + 2 * (s : ℝ) * η ^ 2 := by ring
      _ ≤ 1 + (2 * (s : ℝ) + 1) * η + η := by linarith
      _ = 1 + 2 * ((s + 1 : ℕ) : ℝ) * η := by push_cast; ring

private lemma one_sub_pow_ge {η : ℝ} (hη1 : η ≤ 1) (s : ℕ) :
    1 - (s : ℝ) * η ≤ (1 - η) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hnn : 0 ≤ 1 - η := by linarith
    have hsq : 0 ≤ (s : ℝ) * η ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg η)
    rw [pow_succ]
    calc
      1 - ((s + 1 : ℕ) : ℝ) * η ≤ 1 - ((s : ℝ) + 1) * η + (s : ℝ) * η ^ 2 := by
        push_cast; linarith
      _ = (1 - (s : ℝ) * η) * (1 - η) := by ring
      _ ≤ (1 - η) ^ s * (1 - η) := mul_le_mul_of_nonneg_right ih hnn

private lemma prod_approx_error_le {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : Fin n → ℝ} {p η : ℝ} (hp : 0 ≤ p) (hη : 0 ≤ η)
    (hs : (#(Finset.univ.filter P) : ℝ) * η ≤ 1 / 2)
    (hb : ∀ i, 0 ≤ b i)
    (ha_true : ∀ i, P i → (1 - η) * (p * b i) ≤ a i ∧ a i ≤ (1 + η) * (p * b i))
    (ha_false : ∀ i, ¬ P i → a i = b i) :
    |(∏ i : Fin n, a i) - p ^ #(Finset.univ.filter P) * (∏ i : Fin n, b i)| ≤
      2 * (#(Finset.univ.filter P) : ℝ) * η *
        (p ^ #(Finset.univ.filter P) * (∏ i : Fin n, b i)) := by
  let S : Finset (Fin n) := Finset.univ.filter P
  by_cases hS0 : #S = 0
  · have hPfalse : ∀ i, ¬ P i := by
      intro i hi
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [Finset.card_eq_zero.mp hS0] at hmem
      exact Finset.notMem_empty i hmem
    have hab : ∀ i, a i = b i := fun i ↦ ha_false i (hPfalse i)
    simp only [S, hS0, Nat.cast_zero, pow_zero, one_mul, mul_zero, zero_mul]
    have hprod_eq : ∏ i : Fin n, a i = ∏ i : Fin n, b i := Finset.prod_congr rfl fun i _ ↦ hab i
    rw [hprod_eq, sub_self, abs_zero]
  · have hS1 : (1 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hη1 : η ≤ 1 := by nlinarith
    have ha_nonneg : ∀ i, 0 ≤ a i := by
      intro i
      by_cases hi : P i
      · exact (mul_nonneg (sub_nonneg.mpr hη1) (mul_nonneg hp (hb i))).trans (ha_true i hi).1
      · rw [ha_false i hi]; exact hb i
    have hcomp : ∏ i ∈ Sᶜ, a i = ∏ i ∈ Sᶜ, b i := by
      refine Finset.prod_congr rfl fun i hi ↦ ha_false i ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hi
    have hS_upper : ∏ i ∈ S, a i ≤ (1 + η) ^ #S * (p ^ #S * ∏ i ∈ S, b i) := by
      calc
        ∏ i ∈ S, a i ≤ ∏ i ∈ S, (1 + η) * (p * b i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ ha_nonneg i) fun i hi ↦
            (ha_true i (Finset.mem_filter.mp hi).2).2
        _ = (1 + η) ^ #S * (p ^ #S * ∏ i ∈ S, b i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const]
    have hS_lower : (1 - η) ^ #S * (p ^ #S * ∏ i ∈ S, b i) ≤ ∏ i ∈ S, a i := by
      calc
        (1 - η) ^ #S * (p ^ #S * ∏ i ∈ S, b i)
          = ∏ i ∈ S, (1 - η) * (p * b i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
              Finset.prod_const]
        _ ≤ ∏ i ∈ S, a i :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (sub_nonneg.mpr hη1) (mul_nonneg hp (hb i)))
            fun i hi ↦ (ha_true i (Finset.mem_filter.mp hi).2).1
    have hcomp_nonneg : 0 ≤ ∏ i ∈ Sᶜ, b i := Finset.prod_nonneg fun i _ ↦ hb i
    have hfull_b : (∏ i ∈ S, b i) * (∏ i ∈ Sᶜ, b i) = ∏ i : Fin n, b i :=
      Finset.prod_mul_prod_compl S b
    have hfull_a : (∏ i ∈ S, a i) * (∏ i ∈ Sᶜ, b i) = ∏ i : Fin n, a i := by
      rw [← hcomp]; exact Finset.prod_mul_prod_compl S a
    let M : ℝ := p ^ #S * ∏ i : Fin n, b i
    have hM_nonneg : 0 ≤ M := mul_nonneg (pow_nonneg hp _) (Finset.prod_nonneg fun i _ ↦ hb i)
    have hupper : ∏ i : Fin n, a i ≤ (1 + 2 * (#S : ℝ) * η) * M := by
      calc
        ∏ i : Fin n, a i = (∏ i ∈ S, a i) * (∏ i ∈ Sᶜ, b i) := hfull_a.symm
        _ ≤ ((1 + η) ^ #S * (p ^ #S * ∏ i ∈ S, b i)) * (∏ i ∈ Sᶜ, b i) :=
          mul_le_mul_of_nonneg_right hS_upper hcomp_nonneg
        _ = (1 + η) ^ #S * M := by dsimp [M]; rw [← hfull_b]; ring
        _ ≤ (1 + 2 * (#S : ℝ) * η) * M :=
          mul_le_mul_of_nonneg_right (one_add_pow_le hη #S hs) hM_nonneg
    have hlower : (1 - 2 * (#S : ℝ) * η) * M ≤ ∏ i : Fin n, a i := by
      have h1sub : 1 - 2 * (#S : ℝ) * η ≤ (1 - η) ^ #S := by
        have := one_sub_pow_ge hη1 #S
        have hpos : 0 ≤ (#S : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
        linarith
      calc
        (1 - 2 * (#S : ℝ) * η) * M ≤ (1 - η) ^ #S * M :=
          mul_le_mul_of_nonneg_right h1sub hM_nonneg
        _ = ((1 - η) ^ #S * (p ^ #S * ∏ i ∈ S, b i)) * (∏ i ∈ Sᶜ, b i) := by
          dsimp [M]; rw [← hfull_b]; ring
        _ ≤ (∏ i ∈ S, a i) * (∏ i ∈ Sᶜ, b i) :=
          mul_le_mul_of_nonneg_right hS_lower hcomp_nonneg
        _ = ∏ i : Fin n, a i := hfull_a
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private lemma prod_approx_error_singleton_le {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    {a b : Fin n → ℝ} {p η : ℝ} (hs : #(Finset.univ.filter P) = 1)
    (hb : ∀ i, 0 ≤ b i)
    (ha_true : ∀ i, P i → (1 - η) * (p * b i) ≤ a i ∧ a i ≤ (1 + η) * (p * b i))
    (ha_false : ∀ i, ¬ P i → a i = b i) :
    |(∏ i : Fin n, a i) - p * (∏ i : Fin n, b i)| ≤ η * p * (∏ i : Fin n, b i) := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hs
  have hPi₀ : P i₀ := by
    have hmem : i₀ ∈ Finset.univ.filter P := hi₀.symm ▸ Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hnotP : ∀ i ∈ Finset.univ.erase i₀, ¬ P i := by
    intro i hi hPi
    have hmem : i ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPi⟩
    rw [hi₀, Finset.mem_singleton] at hmem
    exact (Finset.mem_erase.mp hi).1 hmem
  have hrest : ∏ i ∈ Finset.univ.erase i₀, a i = ∏ i ∈ Finset.univ.erase i₀, b i :=
    Finset.prod_congr rfl fun i hi ↦ ha_false i (hnotP i hi)
  have hprod_a :
      ∏ i : Fin n, a i = a i₀ * ∏ i ∈ Finset.univ.erase i₀, b i := by
    rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i₀), hrest]
  have hprod_b :
      ∏ i : Fin n, b i = b i₀ * ∏ i ∈ Finset.univ.erase i₀, b i :=
    (Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i₀)).symm
  have hdiff_i₀ : |a i₀ - p * b i₀| ≤ η * (p * b i₀) := by
    have hbound := ha_true i₀ hPi₀
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.univ.erase i₀, b i := Finset.prod_nonneg fun i _ ↦ hb i
  calc
    |(∏ i : Fin n, a i) - p * (∏ i : Fin n, b i)|
      = |(a i₀ - p * b i₀) * ∏ i ∈ Finset.univ.erase i₀, b i| := by
        rw [hprod_a, hprod_b]; ring_nf
    _ = |a i₀ - p * b i₀| * (∏ i ∈ Finset.univ.erase i₀, b i) := by
        rw [abs_mul, abs_of_nonneg hprod_nn]
    _ ≤ (η * (p * b i₀)) * ∏ i ∈ Finset.univ.erase i₀, b i :=
        mul_le_mul_of_nonneg_right hdiff_i₀ hprod_nn
    _ = η * p * (∏ i : Fin n, b i) := by rw [hprod_b]; ring

private lemma card_edgeSet_ncard_fin_succ {n : ℕ} (H : SimpleGraph (Fin (n + 1)))
    [DecidableRel H.Adj] :
    H.edgeSet.ncard =
      (H.comap Fin.castSuccEmb).edgeSet.ncard +
        #(Finset.univ.filter (fun i : Fin n ↦ H.Adj i.castSucc (Fin.last n))) := by
  let H' : SimpleGraph (Fin n) := H.comap Fin.castSuccEmb
  let nbrs : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ H.Adj i.castSucc (Fin.last n))
  let E_cast : Finset (Sym2 (Fin (n + 1))) := H'.edgeFinset.image (Sym2.map Fin.castSucc)
  let E_last : Finset (Sym2 (Fin (n + 1))) := nbrs.image (fun i ↦ s(i.castSucc, Fin.last n))
  have hdisj : Disjoint E_cast E_last := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [E_cast, E_last, Finset.mem_image] at h1 h2
    rcases h1 with ⟨⟨a, b⟩, _, rfl⟩
    rcases h2 with ⟨i, _, heq⟩
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h.symm (Fin.castSucc_ne_last _)
  have hunion : H.edgeFinset = E_cast ∪ E_last := by
    ext e
    rcases e with ⟨a, b⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp only [mem_edgeFinset, Finset.mem_union, E_cast, E_last, Finset.mem_image]
        constructor
        · intro hadj; exact absurd hadj (H.loopless.irrefl _)
        · rintro (⟨⟨x, y⟩, _, he⟩ | ⟨k, _, he⟩)
          · simp only [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (Fin.castSucc_ne_last _)
          · simp only [Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (Fin.castSucc_ne_last k)
      · simp only [mem_edgeFinset, Finset.mem_union, E_cast, E_last, nbrs, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          exact Or.inr ⟨j, hadj.symm, Sym2.eq_swap⟩
        · rintro (⟨⟨x, y⟩, _, he⟩ | ⟨k, hk, he⟩)
          · simp only [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1 (Fin.castSucc_ne_last x)
            · exact absurd h2 (Fin.castSucc_ne_last y)
          · simp only [Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact absurd h1 (Fin.castSucc_ne_last k)
            · rw [← Fin.castSucc_inj.mp h1]; exact hk.symm
    · refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · simp only [mem_edgeFinset, Finset.mem_union, E_cast, E_last, nbrs, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          exact Or.inr ⟨i, hadj, rfl⟩
        · rintro (⟨⟨x, y⟩, _, he⟩ | ⟨k, hk, he⟩)
          · simp only [Sym2.map_mk, Sym2.eq_iff] at he
            rcases he with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact absurd h2 (Fin.castSucc_ne_last y)
            · exact absurd h1 (Fin.castSucc_ne_last x)
          · simp only [Sym2.eq_iff] at he
            rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
            · rw [← Fin.castSucc_inj.mp h1]; exact hk
            · exact absurd h1 (Fin.castSucc_ne_last k)
      · simp only [mem_edgeFinset, Finset.mem_union, E_cast, E_last, Finset.mem_image]
        constructor
        · intro hadj
          refine Or.inl ⟨s(i, j), ?_, rfl⟩
          change H.Adj i.castSucc j.castSucc
          exact hadj
        · rintro (⟨⟨i', j'⟩, he', heq⟩ | ⟨k, _, heq⟩)
          · simp only [Sym2.map_mk, Sym2.eq_iff, Fin.castSucc_inj] at heq
            have hadj' : H'.Adj i' j' := by simpa using he'
            change H.Adj i'.castSucc j'.castSucc at hadj'
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hadj'
            · exact hadj'.symm
          · simp only [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2.symm (Fin.castSucc_ne_last j)
            · exact absurd h2.symm (Fin.castSucc_ne_last i)
  have hcard_cast : #E_cast = #H'.edgeFinset :=
    Finset.card_image_of_injective _ (Sym2.map.injective (Fin.castSucc_injective n))
  have hcard_last : #E_last = #nbrs := by
    refine Finset.card_image_of_injOn fun i₁ _ i₂ _ heq ↦ ?_
    simp only [Sym2.eq_iff, Fin.castSucc_inj] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h (Fin.castSucc_ne_last i₁)
  rw [← coe_edgeFinset H, ← coe_edgeFinset H', Set.ncard_coe_finset, Set.ncard_coe_finset]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_cast, hcard_last]

private lemma card_labeledHomFinset_fin_succ {n : ℕ} {V : Fin (n + 1) → Type*}
    (H : SimpleGraph (Fin (n + 1))) (E : ∀ i j : Fin (n + 1), V i → V j → Prop)
    (hEsymm : ∀ i j x y, H.Adj i j → (E i j x y ↔ E j i y x))
    (U : ∀ i : Fin (n + 1), Finset (V i)) :
    (labeledHomFinset H E U).card =
      ∑ w ∈ U (Fin.last n),
        (labeledHomFinset (H.comap Fin.castSuccEmb)
          (fun i j ↦ E i.castSucc j.castSucc)
          (fun i ↦ by
            classical
            exact if H.Adj i.castSucc (Fin.last n) then
              {u ∈ U i.castSucc | E i.castSucc (Fin.last n) u w}
            else U i.castSucc)).card := by
  classical
  let H' : SimpleGraph (Fin n) := H.comap Fin.castSuccEmb
  let E' : ∀ i j : Fin n, V i.castSucc → V j.castSucc → Prop :=
    fun i j ↦ E i.castSucc j.castSucc
  let Γ : V (Fin.last n) → ∀ i : Fin n, Finset (V i.castSucc) := fun w i ↦
    if H.Adj i.castSucc (Fin.last n) then
      {u ∈ U i.castSucc | E i.castSucc (Fin.last n) u w}
    else U i.castSucc
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun v _ ↦ ⟨v (Fin.last n), fun i : Fin n ↦ v i.castSucc⟩) ?_ ?_ ?_
  · intro v hv
    rw [mem_labeledHomFinset] at hv
    rw [Finset.mem_sigma, mem_labeledHomFinset]
    refine ⟨hv.1 (Fin.last n), fun i ↦ ?_, fun i j hij ↦ hv.2 i.castSucc j.castSucc hij⟩
    dsimp [Γ]
    split_ifs with hadj
    · exact Finset.mem_filter.mpr ⟨hv.1 i.castSucc, hv.2 i.castSucc (Fin.last n) hadj⟩
    · exact hv.1 i.castSucc
  · intro v₁ _ v₂ _ h
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
    rcases h with ⟨hlast, hcast⟩
    have hfun : ∀ i : Fin n, v₁ i.castSucc = v₂ i.castSucc := fun i ↦ congrFun hcast i
    ext j
    exact Fin.lastCases hlast hfun j
  · rintro ⟨w, v'⟩ hw
    rw [Finset.mem_sigma, mem_labeledHomFinset] at hw
    let v : ∀ j : Fin (n + 1), V j := Fin.lastCases w v'
    have hv_last : v (Fin.last n) = w := Fin.lastCases_last
    have hv_cast : ∀ i : Fin n, v i.castSucc = v' i := fun i ↦ Fin.lastCases_castSucc i
    refine ⟨v, ?_, ?_⟩
    · rw [mem_labeledHomFinset]
      constructor
      · intro j
        refine Fin.lastCases (hv_last ▸ hw.1) (fun i ↦ ?_) j
        rw [hv_cast i]
        have hΓ := hw.2.1 i
        dsimp [Γ] at hΓ
        split_ifs at hΓ with hadj
        · exact (Finset.mem_filter.mp hΓ).1
        · exact hΓ
      · intro a b
        refine Fin.lastCases ?_ (fun i ↦ ?_) a
        · refine Fin.lastCases (fun hab ↦ absurd hab (H.loopless.irrefl _)) (fun j hab ↦ ?_) b
          rw [hv_last, hv_cast j, hEsymm _ _ _ _ hab]
          have hadj' : H.Adj j.castSucc (Fin.last n) := hab.symm
          have hΓ := hw.2.1 j
          dsimp [Γ] at hΓ
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hadj' hn)] at hΓ
          exact (Finset.mem_filter.mp hΓ).2
        · refine Fin.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_) b
          · rw [hv_cast i, hv_last]
            have hΓ := hw.2.1 i
            dsimp [Γ] at hΓ
            rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hab hn)] at hΓ
            exact (Finset.mem_filter.mp hΓ).2
          · rw [hv_cast i, hv_cast j]
            exact hw.2.2 i j hab
    · ext
      · exact hv_last
      · refine heq_of_eq ?_
        ext i
        exact hv_cast i

private lemma abs_card_labeledHomFinset_sub_le_aux {k N : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] (hcard : ∀ i : Fin k, Fintype.card (V i) = N)
    (H : SimpleGraph (Fin k)) (E : ∀ i j : Fin k, V i → V j → Prop)
    (hEsymm : ∀ i j x y, H.Adj i j → (E i j x y ↔ E j i y x))
    {p η C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hη : 0 ≤ η)
    (hC : C = 6 ∨ (C = 3 ∧ p ≤ 1 / 2))
    (hExp : ∀ i j, H.Adj i j → IsBipartiteExpander (E i j) p η)
    (U : ∀ i : Fin k, Finset (V i)) :
    |(labeledHomFinset H E U).card - p ^ H.edgeSet.ncard * ∏ i : Fin k, (#(U i) : ℝ)| ≤
      C * η * (H.edgeSet.ncard : ℝ) * (N : ℝ) ^ k := by
  classical
  induction k with
  | zero =>
    have : IsEmpty (Sym2 (Fin 0)) := ⟨fun e ↦ e.ind fun i _ ↦ Fin.elim0 i⟩
    have hE0 : H.edgeSet.ncard = 0 := by
      rw [Set.eq_empty_of_isEmpty H.edgeSet, Set.ncard_empty]
    have hcard1 : (labeledHomFinset H E U).card = 1 := by
      have huniv : labeledHomFinset H E U = Fintype.piFinset U := by
        ext v
        simp only [mem_labeledHomFinset, Fintype.mem_piFinset, and_iff_left_iff_imp]
        intro _ i _ _
        exact Fin.elim0 i
      rw [huniv, Fintype.card_piFinset]
      simp
    simp [hE0, hcard1]
  | succ n ih =>
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    by_cases hE0 : H.edgeSet.ncard = 0
    · have hE0_set : H.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite H.edgeSet)).mp hE0
      have hadj_false : ∀ i j, ¬ H.Adj i j := by
        intro i j hij
        have hmem : s(i, j) ∈ H.edgeSet := by simpa using hij
        rw [hE0_set] at hmem
        exact hmem
      have huniv : labeledHomFinset H E U = Fintype.piFinset U := by
        ext v
        simp only [mem_labeledHomFinset, Fintype.mem_piFinset, and_iff_left_iff_imp]
        intro _ i j hij
        exact absurd hij (hadj_false i j)
      rw [huniv, Fintype.card_piFinset, Nat.cast_prod, hE0]
      simp
    · have hE_pos : 1 ≤ H.edgeSet.ncard := Nat.pos_of_ne_zero hE0
      have hE_real : (1 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by exact_mod_cast hE_pos
      have hC_pos : (3 : ℝ) ≤ C := by
        rcases hC with rfl | ⟨rfl, _⟩ <;> norm_num
      by_cases hbig : 1 ≤ C * η * (H.edgeSet.ncard : ℝ)
      · have h1_nonneg : 0 ≤ ((labeledHomFinset H E U).card : ℝ) := Nat.cast_nonneg _
        have h1_le : ((labeledHomFinset H E U).card : ℝ) ≤ (N : ℝ) ^ (n + 1) := by
          have hle : ((labeledHomFinset H E U).card : ℝ) ≤ ∏ i : Fin (n + 1), (#(U i) : ℝ) := by
            exact_mod_cast card_labeledHomFinset_le_prod H E U
          exact hle.trans (prod_card_le_pow hcard U)
        have h2_nonneg : 0 ≤ p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ) :=
          mul_nonneg (pow_nonneg hp₀ _) (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
        have h2_le :
            p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ) ≤ (N : ℝ) ^ (n + 1) := by
          calc
            p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ)
              ≤ 1 * (N : ℝ) ^ (n + 1) :=
                mul_le_mul (pow_le_one₀ hp₀ hp₁) (prod_card_le_pow hcard U)
                  (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) zero_le_one
            _ = (N : ℝ) ^ (n + 1) := one_mul _
        exact (abs_sub_le_of_nonneg_le h1_nonneg h1_le h2_nonneg h2_le).trans
          (by simpa using mul_le_mul_of_nonneg_right hbig (pow_nonneg hN_nn (n + 1)))
      · push Not at hbig
        by_cases hsmall : ∃ i₀ : Fin (n + 1), (#(U i₀) : ℝ) < η * (N : ℝ)
        · obtain ⟨i₀, hi₀⟩ := hsmall
          have hprod_le : ∏ i : Fin (n + 1), (#(U i) : ℝ) ≤ η * (N : ℝ) ^ (n + 1) := by
            have := prod_card_le_of_exists_lt hcard U (mul_nonneg hη hN_nn) hi₀.le
            simpa [pow_succ', mul_assoc, mul_left_comm] using this
          have h1_nonneg : 0 ≤ ((labeledHomFinset H E U).card : ℝ) := Nat.cast_nonneg _
          have h1_le : ((labeledHomFinset H E U).card : ℝ) ≤ η * (N : ℝ) ^ (n + 1) := by
            have hle : ((labeledHomFinset H E U).card : ℝ) ≤ ∏ i : Fin (n + 1), (#(U i) : ℝ) := by
              exact_mod_cast card_labeledHomFinset_le_prod H E U
            exact hle.trans hprod_le
          have h2_nonneg : 0 ≤ p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ) :=
            mul_nonneg (pow_nonneg hp₀ _) (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
          have h2_le :
              p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ) ≤ η * (N : ℝ) ^ (n + 1) := by
            calc
              p ^ H.edgeSet.ncard * ∏ i : Fin (n + 1), (#(U i) : ℝ)
                ≤ 1 * (η * (N : ℝ) ^ (n + 1)) :=
                  mul_le_mul (pow_le_one₀ hp₀ hp₁) hprod_le
                    (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) zero_le_one
              _ = η * (N : ℝ) ^ (n + 1) := one_mul _
          have h1C : (1 : ℝ) ≤ C := by linarith
          have hη_le : η ≤ C * η * (H.edgeSet.ncard : ℝ) := by
            calc
              η = 1 * η * 1 := by ring
              _ ≤ C * η * (H.edgeSet.ncard : ℝ) := by gcongr
          exact (abs_sub_le_of_nonneg_le h1_nonneg h1_le h2_nonneg h2_le).trans
            (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right hη_le (pow_nonneg hN_nn (n + 1)))
        · push Not at hsmall
          let H' : SimpleGraph (Fin n) := H.comap Fin.castSuccEmb
          let E' : ∀ i j : Fin n, V i.castSucc → V j.castSucc → Prop :=
            fun i j ↦ E i.castSucc j.castSucc
          let U' : ∀ i : Fin n, Finset (V i.castSucc) := fun i ↦ U i.castSucc
          let nbrs : Finset (Fin n) :=
            Finset.univ.filter (fun i : Fin n ↦ H.Adj i.castSucc (Fin.last n))
          let s : ℕ := #nbrs
          let l : ℕ := H.edgeSet.ncard
          let l' : ℕ := H'.edgeSet.ncard
          have hl_eq : l = l' + s := by
            convert @card_edgeSet_ncard_fin_succ n H (Classical.decRel H.Adj)
          let Γ : V (Fin.last n) → ∀ i : Fin n, Finset (V i.castSucc) := fun w i ↦
            if H.Adj i.castSucc (Fin.last n) then
              {u ∈ U i.castSucc | E i.castSucc (Fin.last n) u w}
            else U i.castSucc
          have hU_last_le : (#(U (Fin.last n)) : ℝ) ≤ (N : ℝ) := by
            have hle : #(U (Fin.last n)) ≤ Fintype.card (V (Fin.last n)) :=
              Finset.card_le_univ _
            rw [hcard (Fin.last n)] at hle
            exact_mod_cast hle
          have hcard_split :
              ((labeledHomFinset H E U).card : ℝ) =
                ∑ w ∈ U (Fin.last n), ((labeledHomFinset H' E' (Γ w)).card : ℝ) := by
            exact_mod_cast card_labeledHomFinset_fin_succ H E hEsymm U
          have hprod_split :
              p ^ l * ∏ i : Fin (n + 1), (#(U i) : ℝ) =
                ∑ _w ∈ U (Fin.last n), (p ^ l * ∏ i : Fin n, (#(U' i) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Fin.prod_univ_castSucc]
            dsimp [U']; ring
          have hih_w : ∀ w : V (Fin.last n),
              |((labeledHomFinset H' E' (Γ w)).card : ℝ) -
                  p ^ l' * ∏ i : Fin n, (#(Γ w i) : ℝ)| ≤
                C * η * (l' : ℝ) * (N : ℝ) ^ n := fun w ↦
            ih (fun i ↦ hcard i.castSucc) H' E'
              (fun i j x y hij ↦ hEsymm i.castSucc j.castSucc x y hij)
              (fun i j hij ↦ hExp i.castSucc j.castSucc hij) (Γ w)
          by_cases hs0 : s = 0
          · have hnbrs_empty : nbrs = ∅ := Finset.card_eq_zero.mp hs0
            have hnot_adj : ∀ i : Fin n, ¬ H.Adj i.castSucc (Fin.last n) := by
              intro i hi
              have hmem : i ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              rw [hnbrs_empty] at hmem
              exact Finset.notMem_empty i hmem
            have hΓ_eq : ∀ w : V (Fin.last n), Γ w = U' := by
              intro w; ext i u; dsimp [Γ, U']
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hnot_adj i))]
            have hl_eq' : l = l' := by rw [hl_eq, hs0, add_zero]
            rw [hcard_split, hprod_split, ← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hsum_le :
                ∑ w ∈ U (Fin.last n),
                    |((labeledHomFinset H' E' (Γ w)).card : ℝ) -
                      p ^ l * ∏ i : Fin n, (#(U' i) : ℝ)| ≤
                  ∑ _w ∈ U (Fin.last n), (C * η * (l' : ℝ) * (N : ℝ) ^ n) := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              rw [hΓ_eq w, hl_eq']
              simpa [hΓ_eq w] using hih_w w
            refine hsum_le.trans ?_
            rw [Finset.sum_const, nsmul_eq_mul, ← hl_eq', pow_succ']
            have hnonneg : 0 ≤ C * η * (l : ℝ) * (N : ℝ) ^ n := by positivity
            calc
              (#(U (Fin.last n)) : ℝ) * (C * η * (l : ℝ) * (N : ℝ) ^ n)
                ≤ (N : ℝ) * (C * η * (l : ℝ) * (N : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right hU_last_le hnonneg
              _ = C * η * (l : ℝ) * ((N : ℝ) * (N : ℝ) ^ n) := by ring
          · have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero hs0
            have hn_pos : 1 ≤ n := by
              obtain ⟨i₀, _⟩ := Finset.card_pos.mp hs_pos
              exact i₀.pos
            have hsl : s ≤ l := by omega
            have hs_η_le : (s : ℝ) * η ≤ 1 / 2 := by
              have hsl_r : (s : ℝ) ≤ (l : ℝ) := by exact_mod_cast hsl
              have h3s : 3 * η * (s : ℝ) ≤ C * η * (H.edgeSet.ncard : ℝ) := by
                change 3 * η * (s : ℝ) ≤ C * η * (l : ℝ)
                gcongr
              linarith
            have hcard_Γ_adj : ∀ (w : V (Fin.last n)) (i : Fin n),
                H.Adj i.castSucc (Fin.last n) →
                  #(Γ w i) = edgeCountBetweenRel (fun w' u ↦ E i.castSucc (Fin.last n) u w')
                    {w} (U i.castSucc) := by
              intro w i hadj
              dsimp [Γ]
              rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hadj hn)]
              unfold edgeCountBetweenRel
              refine Finset.card_bij (fun u _ ↦ (w, u)) ?_ ?_ ?_
              · intro u hu
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hu ⊢
                exact ⟨⟨trivial, hu.1⟩, hu.2⟩
              · intro u₁ _ u₂ _ h
                exact (Prod.mk.inj h).2
              · rintro ⟨w', u⟩ hwu
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hwu
                rcases hwu with ⟨⟨rfl, hu⟩, he⟩
                exact ⟨u, Finset.mem_filter.mpr ⟨hu, he⟩, rfl⟩
            let X₁_fn : ∀ i ∈ nbrs, Finset (V (Fin.last n)) := fun i _ ↦
              {w ∈ U (Fin.last n) |
                p * (#(U' i) : ℝ) + η * (p * (#(U' i) : ℝ)) < (#(Γ w i) : ℝ)}
            let X₂_fn : ∀ i ∈ nbrs, Finset (V (Fin.last n)) := fun i _ ↦
              {w ∈ U (Fin.last n) |
                (#(Γ w i) : ℝ) < p * (#(U' i) : ℝ) - η * (p * (#(U' i) : ℝ))}
            have hX₁_card : ∀ i (hi : i ∈ nbrs), (#(X₁_fn i hi) : ℝ) ≤ η * (N : ℝ) := by
              intro i hi
              have hadj : H.Adj i.castSucc (Fin.last n) := (Finset.mem_filter.mp hi).2
              have hexp_sym := (hExp i.castSucc (Fin.last n) hadj).symm
              have hY_ge : η * (Fintype.card (V i.castSucc) : ℝ) ≤ (#(U' i) : ℝ) := by
                rw [hcard i.castSucc]; exact hsmall i.castSucc
              have hle := card_high_degree_le hexp_sym hη (U (Fin.last n)) (U' i) hY_ge
              rw [hcard (Fin.last n)] at hle
              have hset :
                  X₁_fn i hi =
                    {w ∈ U (Fin.last n) |
                      p * (#(U' i) : ℝ) + η * (p * (#(U' i) : ℝ)) <
                        (edgeCountBetweenRel (fun w' u ↦ E i.castSucc (Fin.last n) u w')
                          {w} (U' i) : ℝ)} := by
                ext w
                simp only [X₁_fn, Finset.mem_filter, hcard_Γ_adj w i hadj, U']
              rw [hset]
              exact hle
            have hX₂_card : ∀ i (hi : i ∈ nbrs), (#(X₂_fn i hi) : ℝ) ≤ η * (N : ℝ) := by
              intro i hi
              have hadj : H.Adj i.castSucc (Fin.last n) := (Finset.mem_filter.mp hi).2
              have hexp_sym := (hExp i.castSucc (Fin.last n) hadj).symm
              have hY_ge : η * (Fintype.card (V i.castSucc) : ℝ) ≤ (#(U' i) : ℝ) := by
                rw [hcard i.castSucc]; exact hsmall i.castSucc
              have hle := card_low_degree_le hexp_sym hη (U (Fin.last n)) (U' i) hY_ge
              rw [hcard (Fin.last n)] at hle
              have hset :
                  X₂_fn i hi =
                    {w ∈ U (Fin.last n) |
                      (edgeCountBetweenRel (fun w' u ↦ E i.castSucc (Fin.last n) u w')
                        {w} (U' i) : ℝ) <
                        p * (#(U' i) : ℝ) - η * (p * (#(U' i) : ℝ))} := by
                ext w
                simp only [X₂_fn, Finset.mem_filter, hcard_Γ_adj w i hadj, U']
              rw [hset]
              exact hle
            let B₁ : Finset (V (Fin.last n)) := nbrs.attach.biUnion fun i ↦ X₁_fn i.1 i.2
            let B₂ : Finset (V (Fin.last n)) :=
              (nbrs.attach.biUnion fun i ↦ X₂_fn i.1 i.2) \ B₁
            let U_good : Finset (V (Fin.last n)) := U (Fin.last n) \ (B₁ ∪ B₂)
            have hB₁_le : (#B₁ : ℝ) ≤ (s : ℝ) * η * (N : ℝ) := by
              have hle : (#B₁ : ℝ) ≤ ∑ i ∈ nbrs.attach, (#(X₁_fn i.1 i.2) : ℝ) := by
                exact_mod_cast Finset.card_biUnion_le
              calc
                (#B₁ : ℝ) ≤ ∑ i ∈ nbrs.attach, (#(X₁_fn i.1 i.2) : ℝ) := hle
                _ ≤ ∑ _i ∈ nbrs.attach, (η * (N : ℝ)) :=
                    Finset.sum_le_sum fun i _ ↦ hX₁_card i.1 i.2
                _ = (s : ℝ) * η * (N : ℝ) := by
                    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
            have hB₂_le : (#B₂ : ℝ) ≤ (s : ℝ) * η * (N : ℝ) := by
              have hle1 : #B₂ ≤ #(nbrs.attach.biUnion fun i ↦ X₂_fn i.1 i.2) :=
                Finset.card_le_card Finset.sdiff_subset
              have hle2 :
                  #(nbrs.attach.biUnion fun i ↦ X₂_fn i.1 i.2) ≤
                    ∑ i ∈ nbrs.attach, #(X₂_fn i.1 i.2) :=
                Finset.card_biUnion_le
              have hle : (#B₂ : ℝ) ≤ ∑ i ∈ nbrs.attach, (#(X₂_fn i.1 i.2) : ℝ) := by
                exact_mod_cast hle1.trans hle2
              calc
                (#B₂ : ℝ) ≤ ∑ i ∈ nbrs.attach, (#(X₂_fn i.1 i.2) : ℝ) := hle
                _ ≤ ∑ _i ∈ nbrs.attach, (η * (N : ℝ)) :=
                    Finset.sum_le_sum fun i _ ↦ hX₂_card i.1 i.2
                _ = (s : ℝ) * η * (N : ℝ) := by
                    rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]; ring
            have hU_good_le : (#U_good : ℝ) ≤ (N : ℝ) := by
              have hle : (#U_good : ℝ) ≤ (#(U (Fin.last n)) : ℝ) := by
                exact_mod_cast Finset.card_le_card Finset.sdiff_subset
              exact hle.trans hU_last_le
            have hpart_union : U (Fin.last n) = U_good ∪ (B₁ ∪ B₂) := by
              ext w
              simp only [U_good, Finset.mem_union, Finset.mem_sdiff]
              constructor
              · intro hw
                by_cases hB : w ∈ B₁ ∨ w ∈ B₂
                · exact Or.inr hB
                · exact Or.inl ⟨hw, hB⟩
              · rintro (⟨hw, _⟩ | hw | hw)
                · exact hw
                · rcases Finset.mem_biUnion.mp hw with ⟨⟨i, hi⟩, _, hwi⟩
                  exact (Finset.mem_filter.mp hwi).1
                · rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hw).1 with ⟨⟨i, hi⟩, _, hwi⟩
                  exact (Finset.mem_filter.mp hwi).1
            have hdisj_good : Disjoint U_good (B₁ ∪ B₂) := disjoint_sdiff_self_left
            have hdisj_B : Disjoint B₁ B₂ := disjoint_sdiff_self_right
            let err : V (Fin.last n) → ℝ := fun w ↦
              |((labeledHomFinset H' E' (Γ w)).card : ℝ) - p ^ l * ∏ i : Fin n, (#(U' i) : ℝ)|
            have htri_sum :
                |(labeledHomFinset H E U).card -
                    p ^ l * ((∏ i : Fin n, (#(U' i) : ℝ)) * (#(U (Fin.last n)) : ℝ))| ≤
                  ∑ w ∈ U_good, err w + ∑ w ∈ B₁, err w + ∑ w ∈ B₂, err w := by
              have hmain :
                  |(labeledHomFinset H E U).card - p ^ l * ∏ i : Fin (n + 1), (#(U i) : ℝ)| ≤
                    ∑ w ∈ U (Fin.last n), err w := by
                rw [hcard_split, hprod_split, ← Finset.sum_sub_distrib]
                exact Finset.abs_sum_le_sum_abs _ _
              have hsplit_sum :
                  ∑ w ∈ U (Fin.last n), err w =
                    ∑ w ∈ U_good, err w + ∑ w ∈ B₁, err w + ∑ w ∈ B₂, err w := by
                conv_lhs => rw [hpart_union]
                rw [Finset.sum_union hdisj_good, Finset.sum_union hdisj_B, add_assoc]
              rw [Fin.prod_univ_castSucc] at hmain
              simpa only [U', hsplit_sum] using hmain
            have hLHS_eq :
                |(labeledHomFinset H E U).card - p ^ l * ∏ i : Fin (n + 1), (#(U i) : ℝ)| =
                  |(labeledHomFinset H E U).card -
                    p ^ l * ((∏ i : Fin n, (#(U' i) : ℝ)) * (#(U (Fin.last n)) : ℝ))| := by
              rw [Fin.prod_univ_castSucc]
            rw [hLHS_eq]
            have herr_triv : ∀ w : V (Fin.last n), err w ≤ (N : ℝ) ^ n := by
              intro w
              have h1_nn : 0 ≤ ((labeledHomFinset H' E' (Γ w)).card : ℝ) := Nat.cast_nonneg _
              have h1_le : ((labeledHomFinset H' E' (Γ w)).card : ℝ) ≤ (N : ℝ) ^ n := by
                have hle : ((labeledHomFinset H' E' (Γ w)).card : ℝ) ≤
                    ∏ i : Fin n, (#(Γ w i) : ℝ) := by
                  exact_mod_cast card_labeledHomFinset_le_prod H' E' (Γ w)
                exact hle.trans (prod_card_le_pow (fun i ↦ hcard i.castSucc) (Γ w))
              have h2_nn : 0 ≤ p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) :=
                mul_nonneg (pow_nonneg hp₀ _) (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
              have h2_le : p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) ≤ (N : ℝ) ^ n := by
                calc
                  p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) ≤ 1 * (N : ℝ) ^ n :=
                    mul_le_mul (pow_le_one₀ hp₀ hp₁)
                      (prod_card_le_pow (fun i ↦ hcard i.castSucc) U')
                      (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) zero_le_one
                  _ = (N : ℝ) ^ n := one_mul _
              exact abs_sub_le_of_nonneg_le h1_nn h1_le h2_nn h2_le
            have hB₁_sum : ∑ w ∈ B₁, err w ≤ (s : ℝ) * η * (N : ℝ) ^ (n + 1) := by
              calc
                ∑ w ∈ B₁, err w ≤ ∑ _w ∈ B₁, (N : ℝ) ^ n :=
                  Finset.sum_le_sum fun w _ ↦ herr_triv w
                _ = (#B₁ : ℝ) * (N : ℝ) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((s : ℝ) * η * (N : ℝ)) * (N : ℝ) ^ n :=
                  mul_le_mul_of_nonneg_right hB₁_le (pow_nonneg hN_nn n)
                _ = (s : ℝ) * η * (N : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
            have hgood_bounds : ∀ w ∈ U_good, ∀ i : Fin n, H.Adj i.castSucc (Fin.last n) →
                (1 - η) * (p * (#(U' i) : ℝ)) ≤ (#(Γ w i) : ℝ) ∧
                  (#(Γ w i) : ℝ) ≤ (1 + η) * (p * (#(U' i) : ℝ)) := by
              intro w hw i hi
              have hwU : w ∈ U (Fin.last n) := (Finset.mem_sdiff.mp hw).1
              have hw_not_B₁ : w ∉ B₁ := fun h ↦
                (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
              have hw_not_B₂ : w ∉ B₂ := fun h ↦
                (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
              have hw_not_X₂ : w ∉ nbrs.attach.biUnion fun j ↦ X₂_fn j.1 j.2 := fun h ↦
                hw_not_B₂ (Finset.mem_sdiff.mpr ⟨h, hw_not_B₁⟩)
              have him : i ∈ nbrs := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
              have hnot1 : w ∉ X₁_fn i him := fun h ↦ hw_not_B₁
                (Finset.mem_biUnion.mpr ⟨⟨i, him⟩, Finset.mem_attach _ _, h⟩)
              have hnot2 : w ∉ X₂_fn i him := fun h ↦ hw_not_X₂
                (Finset.mem_biUnion.mpr ⟨⟨i, him⟩, Finset.mem_attach _ _, h⟩)
              simp only [X₁_fn, X₂_fn, Finset.mem_filter, not_and, not_lt] at hnot1 hnot2
              exact ⟨by linarith [hnot2 hwU], by linarith [hnot1 hwU]⟩
            have herr_good_prod : ∀ w ∈ U_good,
                |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)| ≤
                  2 * (s : ℝ) * η * (p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)) := by
              intro w hw
              refine prod_approx_error_le (P := fun i : Fin n ↦ H.Adj i.castSucc (Fin.last n))
                hp₀ hη hs_η_le (fun i ↦ Nat.cast_nonneg _) (hgood_bounds w hw) ?_
              intro i hi; dsimp [Γ, U']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            have hsplit_err : ∀ w : V (Fin.last n),
                err w ≤
                  |((labeledHomFinset H' E' (Γ w)).card : ℝ) -
                      p ^ l' * ∏ i : Fin n, (#(Γ w i) : ℝ)| +
                    p ^ l' *
                      |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)| := by
              intro w
              have h_id :
                  ((labeledHomFinset H' E' (Γ w)).card : ℝ) - p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) =
                    (((labeledHomFinset H' E' (Γ w)).card : ℝ) -
                        p ^ l' * ∏ i : Fin n, (#(Γ w i) : ℝ)) +
                      p ^ l' *
                        (∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)) := by
                rw [hl_eq, pow_add]; ring
              dsimp only [err]
              rw [h_id]
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_of_nonneg (pow_nonneg hp₀ l')]
            let c₂ : ℝ := if C = 6 then 1 else 1 / 2
            let cU : ℝ := if C = 6 then 2 else 1 / 2
            have hc₂_nn : 0 ≤ c₂ := by dsimp [c₂]; split_ifs <;> norm_num
            have hcU_nn : 0 ≤ cU := by dsimp [cU]; split_ifs <;> norm_num
            have hB₂_sum : ∑ w ∈ B₂, err w ≤ c₂ * (s : ℝ) * η * (N : ℝ) ^ (n + 1) := by
              have heach_B₂ : ∀ w ∈ B₂, err w ≤ c₂ * (N : ℝ) ^ n := by
                intro w hw
                rcases hC with rfl | ⟨rfl, hp_half⟩
                · simpa [c₂] using herr_triv w
                · have hc₂_val : c₂ = 1 / 2 := by simp [c₂]
                  rw [hc₂_val]
                  have hw' := (Finset.mem_sdiff.mp hw).1
                  rw [Finset.mem_biUnion] at hw'
                  rcases hw' with ⟨⟨i₀, hi₀⟩, _, hwi₀⟩
                  have hlt := (Finset.mem_filter.mp hwi₀).2
                  have hU'_le : (#(U' i₀) : ℝ) ≤ (N : ℝ) := by
                    have hle : #(U' i₀) ≤ Fintype.card (V i₀.castSucc) := Finset.card_le_univ _
                    rw [hcard i₀.castSucc] at hle
                    exact_mod_cast hle
                  have hΓ_i₀_le : (#(Γ w i₀) : ℝ) ≤ p * (N : ℝ) := by
                    have h1m : (1 - η) * (p * (#(U' i₀) : ℝ)) ≤ p * (N : ℝ) := by
                      nlinarith [mul_nonneg hp₀ (Nat.cast_nonneg (#(U' i₀)))]
                    linarith
                  have hprod_Γ_le : ∏ i : Fin n, (#(Γ w i) : ℝ) ≤ p * (N : ℝ) ^ n := by
                    have hle := prod_card_le_of_exists_lt (fun i ↦ hcard i.castSucc) (Γ w)
                      (mul_nonneg hp₀ hN_nn) hΓ_i₀_le
                    calc
                      ∏ i : Fin n, (#(Γ w i) : ℝ) ≤ (p * (N : ℝ)) * (N : ℝ) ^ (n - 1) := hle
                      _ = p * ((N : ℝ) * (N : ℝ) ^ (n - 1)) := by ring
                      _ = p * (N : ℝ) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn_pos]
                  have h1_nn : 0 ≤ ((labeledHomFinset H' E' (Γ w)).card : ℝ) := Nat.cast_nonneg _
                  have h1_le : ((labeledHomFinset H' E' (Γ w)).card : ℝ) ≤ (1 / 2) * (N : ℝ) ^ n :=
                    (show ((labeledHomFinset H' E' (Γ w)).card : ℝ) ≤ ∏ i : Fin n, (#(Γ w i) : ℝ) by
                      exact_mod_cast card_labeledHomFinset_le_prod H' E' (Γ w)).trans
                      (hprod_Γ_le.trans (mul_le_mul_of_nonneg_right hp_half (pow_nonneg hN_nn n)))
                  have h2_nn : 0 ≤ p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) :=
                    mul_nonneg (pow_nonneg hp₀ _) (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
                  have h2_le : p ^ l * ∏ i : Fin n, (#(U' i) : ℝ) ≤ (1 / 2) * (N : ℝ) ^ n := by
                    have hpl_le : p ^ l ≤ p :=
                      (pow_le_pow_of_le_one hp₀ hp₁ (le_trans hs_pos hsl)).trans_eq (pow_one p)
                    calc
                      p ^ l * ∏ i : Fin n, (#(U' i) : ℝ)
                        ≤ p * (N : ℝ) ^ n :=
                          mul_le_mul hpl_le (prod_card_le_pow (fun i ↦ hcard i.castSucc) U')
                            (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) hp₀
                      _ ≤ (1 / 2) * (N : ℝ) ^ n :=
                          mul_le_mul_of_nonneg_right hp_half (pow_nonneg hN_nn n)
                  exact abs_sub_le_of_nonneg_le h1_nn h1_le h2_nn h2_le
              calc
                ∑ w ∈ B₂, err w ≤ ∑ _w ∈ B₂, (c₂ * (N : ℝ) ^ n) :=
                  Finset.sum_le_sum heach_B₂
                _ = (#B₂ : ℝ) * (c₂ * (N : ℝ) ^ n) := by rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ ((s : ℝ) * η * (N : ℝ)) * (c₂ * (N : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right hB₂_le (mul_nonneg hc₂_nn (pow_nonneg hN_nn n))
                _ = c₂ * (s : ℝ) * η * (N : ℝ) ^ (n + 1) := by rw [pow_succ']; ring
            have hU_good_sum :
                ∑ w ∈ U_good, err w ≤
                  (C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ (n + 1) := by
              have hU'_prod : ∏ i : Fin n, (#(U' i) : ℝ) ≤ (N : ℝ) ^ n :=
                prod_card_le_pow (fun i ↦ hcard i.castSucc) U'
              have heach : ∀ w ∈ U_good,
                  err w ≤ (C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ n := by
                intro w hw
                have hih' := hih_w w
                have hinner :
                    |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)| ≤
                      cU * (s : ℝ) * η * (N : ℝ) ^ n := by
                  rcases hC with rfl | ⟨rfl, hp_half⟩
                  · have hcU_val : cU = 2 := by simp [cU]
                    rw [hcU_val]
                    have hM_le : p ^ s * ∏ i : Fin n, (#(U' i) : ℝ) ≤ (N : ℝ) ^ n := by
                      calc
                        p ^ s * ∏ i : Fin n, (#(U' i) : ℝ) ≤ 1 * (N : ℝ) ^ n :=
                          mul_le_mul (pow_le_one₀ hp₀ hp₁) hU'_prod
                            (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) zero_le_one
                        _ = (N : ℝ) ^ n := one_mul _
                    exact (herr_good_prod w hw).trans
                      (mul_le_mul_of_nonneg_left hM_le (by positivity))
                  · have hcU_val : cU = 1 / 2 := by simp [cU]
                    rw [hcU_val]
                    rcases eq_or_lt_of_le hs_pos with hs1 | hs2
                    · have hs1' : s = 1 := hs1.symm
                      have hsing := prod_approx_error_singleton_le
                        (P := fun i : Fin n ↦ H.Adj i.castSucc (Fin.last n))
                        (a := fun i ↦ (#(Γ w i) : ℝ)) (b := fun i ↦ (#(U' i) : ℝ))
                        (p := p) (η := η) hs1' (fun i ↦ Nat.cast_nonneg _) (hgood_bounds w hw)
                        (fun i hi ↦ by
                          dsimp [Γ, U']; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi])
                      rw [hs1', pow_one, Nat.cast_one, mul_one]
                      calc
                        |∏ i : Fin n, (#(Γ w i) : ℝ) - p * ∏ i : Fin n, (#(U' i) : ℝ)|
                          ≤ η * p * ∏ i : Fin n, (#(U' i) : ℝ) := hsing
                        _ ≤ η * (1 / 2) * (N : ℝ) ^ n :=
                            mul_le_mul (mul_le_mul_of_nonneg_left hp_half hη)
                              hU'_prod (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
                              (by positivity)
                        _ = (1 / 2) * η * (N : ℝ) ^ n := by ring
                    · have hps_le : p ^ s ≤ (1 / 2) ^ 2 :=
                        (pow_le_pow_of_le_one hp₀ hp₁ hs2).trans (pow_le_pow_left₀ hp₀ hp_half 2)
                      calc
                        |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)|
                          ≤ 2 * (s : ℝ) * η * (p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)) :=
                            herr_good_prod w hw
                        _ ≤ 2 * (s : ℝ) * η * ((1 / 2) ^ 2 * (N : ℝ) ^ n) :=
                            mul_le_mul_of_nonneg_left
                              (mul_le_mul hps_le hU'_prod
                                (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _) (by positivity))
                              (by positivity)
                        _ = (1 / 2) * (s : ℝ) * η * (N : ℝ) ^ n := by ring
                have hprod_le :
                    p ^ l' * |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)| ≤
                      cU * (s : ℝ) * η * (N : ℝ) ^ n := by
                  calc
                    p ^ l' *
                        |∏ i : Fin n, (#(Γ w i) : ℝ) - p ^ s * ∏ i : Fin n, (#(U' i) : ℝ)|
                      ≤ 1 * (cU * (s : ℝ) * η * (N : ℝ) ^ n) :=
                        mul_le_mul (pow_le_one₀ hp₀ hp₁) hinner (abs_nonneg _) zero_le_one
                    _ = cU * (s : ℝ) * η * (N : ℝ) ^ n := one_mul _
                linarith [hsplit_err w]
              calc
                ∑ w ∈ U_good, err w ≤
                    ∑ _w ∈ U_good, ((C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ n) :=
                  Finset.sum_le_sum heach
                _ = (#U_good : ℝ) * ((C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ n) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (N : ℝ) * ((C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ n) :=
                  mul_le_mul_of_nonneg_right hU_good_le (by positivity)
                _ = (C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ (n + 1) := by
                  rw [pow_succ']; ring
            have hl_r : (l : ℝ) = (l' : ℝ) + (s : ℝ) := by exact_mod_cast hl_eq
            have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
            have hcoeff : C * (l' : ℝ) + (cU + 1 + c₂) * (s : ℝ) ≤ C * ((l' : ℝ) + (s : ℝ)) := by
              rcases hC with rfl | ⟨rfl, _⟩
              · have hcU4 : cU + 1 + c₂ = 4 := by dsimp [cU, c₂]; norm_num
                rw [hcU4]; linarith
              · have hcU2 : cU + 1 + c₂ = 2 := by dsimp [cU, c₂]; norm_num
                rw [hcU2]; linarith
            calc
              |(labeledHomFinset H E U).card -
                  p ^ l * ((∏ i : Fin n, (#(U' i) : ℝ)) * (#(U (Fin.last n)) : ℝ))|
                ≤ ∑ w ∈ U_good, err w + ∑ w ∈ B₁, err w + ∑ w ∈ B₂, err w := htri_sum
              _ ≤ (C * (l' : ℝ) + cU * (s : ℝ)) * η * (N : ℝ) ^ (n + 1) +
                    (s : ℝ) * η * (N : ℝ) ^ (n + 1) +
                    c₂ * (s : ℝ) * η * (N : ℝ) ^ (n + 1) := by linarith
              _ = (C * (l' : ℝ) + (cU + 1 + c₂) * (s : ℝ)) * η * (N : ℝ) ^ (n + 1) := by ring
              _ ≤ C * ((l' : ℝ) + (s : ℝ)) * η * (N : ℝ) ^ (n + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcoeff hη) (pow_nonneg hN_nn (n + 1))
              _ = C * η * (l : ℝ) * (N : ℝ) ^ (n + 1) := by rw [← hl_r]; ring

/-- **Counting lemma for `k`-partite bipartite expanders**: if every edge of
`H : SimpleGraph (Fin k)` corresponds to a symmetric `(p, η)`-expander relation `E i j` on parts
of equal size `N`, then for any subsets `U i ⊆ V i`, the number of labeled `H`-homomorphisms into
`U` lies within `6 * η * |E(H)| * N ^ k` of `p ^ |E(H)| * ∏_i |U_i|`. -/
theorem abs_card_labeledHomFinset_sub_le {k N : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] (hcard : ∀ i : Fin k, Fintype.card (V i) = N)
    (H : SimpleGraph (Fin k)) [Fintype H.edgeSet] (E : ∀ i j : Fin k, V i → V j → Prop)
    (hEsymm : ∀ i j x y, H.Adj i j → (E i j x y ↔ E j i y x))
    {p η : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hη : 0 ≤ η)
    (hExp : ∀ i j, H.Adj i j → IsBipartiteExpander (E i j) p η)
    (U : ∀ i : Fin k, Finset (V i)) :
    |(labeledHomFinset H E U).card - p ^ (#H.edgeFinset) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
      6 * η * (#H.edgeFinset : ℝ) * (N : ℝ) ^ k := by
  have hnc : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
  rw [← hnc]
  exact abs_card_labeledHomFinset_sub_le_aux hcard H E hEsymm hp₀ hp₁ hη (Or.inl rfl) hExp U

/-- **Sharper counting lemma when `p ≤ 1 / 2`**: under the hypotheses of
`SimpleGraph.abs_card_labeledHomFinset_sub_le` with `p ≤ 1 / 2`, the discrepancy from
`p ^ |E(H)| * ∏_i |U_i|` is at most `3 * η * |E(H)| * N ^ k`. -/
theorem abs_card_labeledHomFinset_sub_le_of_le_half {k N : ℕ} {V : Fin k → Type*}
    [∀ i, Fintype (V i)] (hcard : ∀ i : Fin k, Fintype.card (V i) = N)
    (H : SimpleGraph (Fin k)) [Fintype H.edgeSet] (E : ∀ i j : Fin k, V i → V j → Prop)
    (hEsymm : ∀ i j x y, H.Adj i j → (E i j x y ↔ E j i y x))
    {p η : ℝ} (hp₀ : 0 ≤ p) (hp_half : p ≤ 1 / 2) (hη : 0 ≤ η)
    (hExp : ∀ i j, H.Adj i j → IsBipartiteExpander (E i j) p η)
    (U : ∀ i : Fin k, Finset (V i)) :
    |(labeledHomFinset H E U).card - p ^ (#H.edgeFinset) * ∏ i : Fin k, (#(U i) : ℝ)| ≤
      3 * η * (#H.edgeFinset : ℝ) * (N : ℝ) ^ k := by
  have hnc : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← Set.ncard_coe_finset H.edgeFinset, coe_edgeFinset]
  rw [← hnc]
  exact abs_card_labeledHomFinset_sub_le_aux hcard H E hEsymm hp₀ (by linarith) hη
    (Or.inr ⟨rfl, hp_half⟩) hExp U

end HomomorphismCounting

end SimpleGraph

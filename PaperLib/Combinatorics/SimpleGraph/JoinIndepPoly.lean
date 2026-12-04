module

public import PaperLib.Combinatorics.Domination.IndepPolynomial

/-!
# Independence Polynomials of Graph Joins and Complete Bipartite Graphs

This module establishes the join additivity identity for the independence polynomial of finite
simple graphs,
$$I(G \vee H, X) = I(G, X) + I(H, X) - 1,$$
together with the structural decomposition `completeBipartiteGraph V W = ⊥ ∨ ⊥` and concrete
witnesses on small graphs.

## Main declarations

- `SimpleGraph.independencePolynomial_join`: join formula
  `(G.join H).independencePolynomial = G.independencePolynomial + H.independencePolynomial - 1`.
- `SimpleGraph.completeBipartiteGraph_eq_join`: identification of `completeBipartiteGraph V W`
  with `(⊥ : SimpleGraph V).join (⊥ : SimpleGraph W)`.
- `SimpleGraph.independencePolynomial_join_top_fin_two_bot_fin_three`: concrete evaluation on
  $K_2 \vee \overline{K}_3$.

## References

* I. Gutman and F. Harary, *Generalizations of the matching polynomials*, Utilitas Math. 24
  (1983), 97--106.
-/

public section

namespace SimpleGraph

variable {V W : Type*}

private lemma subset_range_inl_of_preimage_inr_eq_empty {S : Set (V ⊕ W)}
    (h : Sum.inr ⁻¹' S = ∅) : S ⊆ Set.range Sum.inl := by
  rintro (u | w) hx
  · exact ⟨u, rfl⟩
  · have : w ∈ (∅ : Set W) := h ▸ hx
    exact False.elim this

private lemma subset_range_inr_of_preimage_inl_eq_empty {S : Set (V ⊕ W)}
    (h : Sum.inl ⁻¹' S = ∅) : S ⊆ Set.range Sum.inr := by
  rintro (u | w) hx
  · have : u ∈ (∅ : Set V) := h ▸ hx
    exact False.elim this
  · exact ⟨w, rfl⟩

private lemma preimage_inl_coe_map (A : Finset V) :
    Sum.inl ⁻¹' ((A.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) =
      (A : Set V) := by
  ext u
  simp

private lemma preimage_inr_coe_map (B : Finset W) :
    Sum.inr ⁻¹' ((B.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) =
      (B : Set W) := by
  ext w
  simp

private lemma preimage_inr_coe_map_inl (A : Finset V) :
    Sum.inr ⁻¹' ((A.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) = ∅ := by
  ext w
  simp

private lemma preimage_inl_coe_map_inr (B : Finset W) :
    Sum.inl ⁻¹' ((B.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (V ⊕ W)) : Set (V ⊕ W)) = ∅ := by
  ext u
  simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by
  ext u
  simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by
  ext w
  simp

private lemma eq_map_toLeft_of_subset_range_inl {S : Finset (V ⊕ W)}
    (h : (S : Set (V ⊕ W)) ⊆ Set.range Sum.inl) :
    S.toLeft.map ⟨Sum.inl, Sum.inl_injective⟩ = S := by
  ext x
  rcases x with u | w
  · simp
  · simp only [Finset.mem_map, Finset.mem_toLeft, Function.Embedding.coeFn_mk, reduceCtorEq,
      and_false, exists_false, false_iff]
    intro hw
    rcases h hw with ⟨_, heq⟩
    exact Sum.inl_ne_inr heq

private lemma eq_map_toRight_of_subset_range_inr {S : Finset (V ⊕ W)}
    (h : (S : Set (V ⊕ W)) ⊆ Set.range Sum.inr) :
    S.toRight.map ⟨Sum.inr, Sum.inr_injective⟩ = S := by
  ext x
  rcases x with u | w
  · simp only [Finset.mem_map, Finset.mem_toRight, Function.Embedding.coeFn_mk, reduceCtorEq,
      and_false, exists_false, false_iff]
    intro hu
    rcases h hu with ⟨_, heq⟩
    exact Sum.inr_ne_inl heq
  · simp

/-- Graph-join identity for the independence polynomial of arbitrary finite simple graphs:
$I(G \vee H, X) = I(G, X) + I(H, X) - 1$. -/
theorem independencePolynomial_join [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    (G.join H).independencePolynomial =
      G.independencePolynomial + H.independencePolynomial - 1 := by
  classical
  rw [independencePolynomial_def, independencePolynomial_def, independencePolynomial_def]
  let eL : Finset V ↪ Finset (V ⊕ W) :=
    (Finset.mapEmbedding ⟨Sum.inl, Sum.inl_injective⟩).toEmbedding
  let eR : Finset W ↪ Finset (V ⊕ W) :=
    (Finset.mapEmbedding ⟨Sum.inr, Sum.inr_injective⟩).toEmbedding
  let L := G.indepFinsets.map eL
  let R := H.indepFinsets.map eR
  have hunion : (G.join H).indepFinsets = L ∪ R := by
    ext S
    simp only [mem_indepFinsets, isIndepSet_join_iff, L, R, Finset.mem_union, Finset.mem_map,
      eL, eR, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨hSG, hSH, hL0 | hR0⟩
      · exact Or.inr ⟨S.toRight, preimage_inr_coe_finset S ▸ hSH,
          eq_map_toRight_of_subset_range_inr (subset_range_inr_of_preimage_inl_eq_empty hL0)⟩
      · exact Or.inl ⟨S.toLeft, preimage_inl_coe_finset S ▸ hSG,
          eq_map_toLeft_of_subset_range_inl (subset_range_inl_of_preimage_inr_eq_empty hR0)⟩
    · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
      · exact ⟨(preimage_inl_coe_map A).symm ▸ hA,
          (preimage_inr_coe_map_inl A).symm ▸ by simp [IsIndepSet],
          Or.inr (preimage_inr_coe_map_inl A)⟩
      · exact ⟨(preimage_inl_coe_map_inr B).symm ▸ by simp [IsIndepSet],
          (preimage_inr_coe_map B).symm ▸ hB,
          Or.inl (preimage_inl_coe_map_inr B)⟩
  have hinter : L ∩ R = {∅} := by
    ext S
    simp only [Finset.mem_inter, Finset.mem_singleton, L, R, Finset.mem_map, mem_indepFinsets,
      eL, eR, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨A, _, rfl⟩, ⟨B, _, hBA⟩⟩
      ext x; rcases x with u | w
      · have : Sum.inl u ∉ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
        rw [hBA] at this; simpa using this
      · simp
    · rintro rfl
      exact ⟨⟨∅, by simp [IsIndepSet], by simp⟩, ⟨∅, by simp [IsIndepSet], by simp⟩⟩
  have hadd := Finset.sum_union_inter (s₁ := L) (s₂ := R)
    (f := fun S ↦ (Polynomial.X : Polynomial ℤ) ^ S.card)
  have hL : ∑ S ∈ L, (Polynomial.X : Polynomial ℤ) ^ S.card =
      ∑ A ∈ G.indepFinsets, Polynomial.X ^ A.card := by
    dsimp only [L]; rw [Finset.sum_map]; simp [eL]
  have hR : ∑ S ∈ R, (Polynomial.X : Polynomial ℤ) ^ S.card =
      ∑ B ∈ H.indepFinsets, Polynomial.X ^ B.card := by
    dsimp only [R]; rw [Finset.sum_map]; simp [eR]
  rw [hunion]
  rw [hinter, Finset.sum_singleton, Finset.card_empty, pow_zero, hL, hR] at hadd
  exact eq_sub_of_add_eq hadd

/-- The complete bipartite graph `completeBipartiteGraph V W` is equal to the graph join of two
edgeless graphs `(⊥ : SimpleGraph V).join (⊥ : SimpleGraph W)`. -/
theorem completeBipartiteGraph_eq_join (V W : Type*) :
    completeBipartiteGraph V W = (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) := by
  ext (u₁ | w₁) (u₂ | w₂) <;> simp

/-- Concrete evaluation of the independence polynomial of $K_2 \vee \overline{K}_3$:
$I(K_2 \vee \overline{K}_3, X) = (1 + 2X) + (1 + X)^3 - 1 = 1 + 5X + 3X^2 + X^3$. -/
theorem independencePolynomial_join_top_fin_two_bot_fin_three :
    ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))).independencePolynomial =
      1 + 5 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  have htop : (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 1 + 2 * Polynomial.X := by
    rw [independencePolynomial_def]
    have hs : (⊤ : SimpleGraph (Fin 2)).indepFinsets = {∅, {0}, {1}} := by
      ext I
      simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
      revert I
      decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp
    ring
  have hbot : (⊥ : SimpleGraph (Fin 3)).independencePolynomial =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [independencePolynomial_def]
    have hs : (⊥ : SimpleGraph (Fin 3)).indepFinsets =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
      ext I
      simp only [mem_indepFinsets, Finset.mem_insert, Finset.mem_singleton]
      revert I
      decide
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one,
      Finset.card_insert_of_notMem (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      Finset.card_insert_of_notMem (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Finset.card_insert_of_notMem (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))]
    ring
  rw [independencePolynomial_join, htop, hbot]
  ring

/-- Concrete witness identifying `completeBipartiteGraph (Fin 2) (Fin 3)` with
`(⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3))`. -/
theorem completeBipartiteGraph_fin_two_three_eq_join :
    completeBipartiteGraph (Fin 2) (Fin 3) =
      (⊥ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 3)) :=
  completeBipartiteGraph_eq_join (Fin 2) (Fin 3)

end SimpleGraph

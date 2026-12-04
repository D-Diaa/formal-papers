module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import TauCeti.Combinatorics.Regularity.Graph.SteppedInducedCount
public import TauCeti.Combinatorics.Regularity.Graph.StrongRegularity

import Mathlib.Data.Fintype.CardEmbedding
import TauCeti.Combinatorics.Regularity.Graph.Counting
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Regularity-Reduced Graphs, Complement Duality of Induced Counts, and Triangle Counting

Given a simple graph `G` on `α`, a finite vertex subset `A : Finset α`, a finite partition
`P : Finpartition A`, and parameters `ε δ : 𝕜`, Mathlib's regularity-reduced graph
`G.regularityReduced P ε δ` retains those edges of `G` whose endpoints belong to distinct parts
`U ≠ V` of `P` such that `(U, V)` is `ε`-uniform in `G` and `δ ≤ G.edgeDensity U V`.

This module develops:
1. **Structural calculus of `SimpleGraph.regularityReduced`**: independence of every part `U ∈ P`
   in `G.regularityReduced P ε δ`, exact preservation of interedge sets and edge densities on
   `ε`-uniform `δ`-dense off-diagonal pairs of parts, and vanishing of interedges and edge
   densities on diagonal, non-uniform, or sparse pairs of parts.
2. **Quantitative edge-loss bounds for `G.regularityReduced P (ε / 8) (ε / 4)`**: for any
   `(ε / 8)`-uniform equipartition `P` of `A` with `4 / ε ≤ #P.parts`, deleting internal,
   non-uniform, and sparse edges removes at most `2 * ε * #A ^ 2` ordered edges of `G` in `A ×ˢ A`
   (strictly fewer when `A.Nonempty`), so `#(G.interedges A A)` exceeds
   `#((G.regularityReduced P (ε / 8) (ε / 4)).interedges A A)` by at most `2 * ε * #A ^ 2`.
3. **Triangle lower bound and existence in uniform dense triples**: if three cells `A 0, A 1, A 2`
   are pairwise `ε`-uniform with edge densities at least `δ ≥ 0`, then at least
   `(δ ^ 3 - 3 * ε) * ∏ i, #(A i)` triples in `A 0 ×ˢ A 1 ×ˢ A 2` form triangles in `G`; in
   particular, when all three cells are nonempty and `3 * ε < δ ^ 3`, `G` contains a triangle
   transversal to `A 0, A 1, A 2`.
4. **Complement duality and isomorphism invariance of labelled three-vertex induced counts**:
   simultaneous complement invariance `Jᶜ.inducedGraphCount3 Gᶜ = J.inducedGraphCount3 G`,
   invariance under graph isomorphisms `J₁ ≃g J₂` and `G₁ ≃g G₂`, exact complement invariance of
   the coarse partition prediction
   `Jᶜ.coarseInducedGraphEstimate Gᶜ P = J.coarseInducedGraphEstimate G P`, and the
   `3 * m * |V|²` complement stability bound for `SimpleGraph.steppedInducedGraphCount3`.
5. **Clique specializations and strong regularity triangle counting**: identification of
   `(⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 G` with `6 * #(G.cliqueFinset 3)` and of
   `(⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 G` with `6 * #(Gᶜ.cliqueFinset 3)`, exact
   evaluations on `⊤` and `⊥` host graphs, and the quantitative `6 * #(G.cliqueFinset 3)`
   approximation for strong regularity witnesses `G.StrongRegular P Q ε F l₀`.

## Main declarations

* `SimpleGraph.regularityReduced_bot_graph`,
  `SimpleGraph.not_regularityReduced_adj_of_mem_part`,
  `SimpleGraph.isIndepSet_regularityReduced_of_mem_parts`,
  `SimpleGraph.interedges_regularityReduced_self_eq_empty`,
  `SimpleGraph.edgeDensity_regularityReduced_self`,
  `SimpleGraph.regularityReduced_adj_iff_of_isUniform`,
  `SimpleGraph.interedges_regularityReduced_eq_of_isUniform`,
  `SimpleGraph.edgeDensity_regularityReduced_eq_of_isUniform`,
  `SimpleGraph.interedges_regularityReduced_eq_empty_of_or`,
  `SimpleGraph.edgeDensity_regularityReduced_eq_zero_of_or`: structural API for
  `SimpleGraph.regularityReduced`.
* `SimpleGraph.card_unreduced_edges_lt`, `SimpleGraph.card_unreduced_edges_le`,
  `SimpleGraph.card_interedges_le_regularityReduced_add`: quantitative `2 * ε * #A ^ 2` edge-loss
  bounds for `G.regularityReduced P (ε / 8) (ε / 4)`.
* `SimpleGraph.sub_le_card_induced_top_fin_three`,
  `SimpleGraph.sub_le_card_triangles_piFinset`,
  `SimpleGraph.exists_triangle_of_isUniform_of_lt`: `(δ ^ 3 - 3 * ε) * ∏ i, #(A i)` triangle count
  lower bound and transversal triangle existence in pairwise `ε`-uniform `δ`-dense triples.
* `SimpleGraph.inducedGraphCount3_compl`, `SimpleGraph.inducedGraphCount3_congr`,
  `SimpleGraph.coarseInducedGraphEstimate_compl`,
  `SimpleGraph.abs_steppedInducedGraphCount3_compl_sub_le`: complement duality and isomorphism
  invariance for induced counts and their partition predictions.
* `SimpleGraph.inducedGraphCount3_top_left`, `SimpleGraph.inducedGraphCount3_bot_left`,
  `SimpleGraph.inducedGraphCount3_top_top`, `SimpleGraph.inducedGraphCount3_bot_bot`,
  `SimpleGraph.inducedGraphCount3_top_bot`, `SimpleGraph.inducedGraphCount3_bot_top`,
  `SimpleGraph.StrongRegular.abs_six_mul_card_cliqueFinset_three_sub_coarseInducedGraphEstimate_le`:
  clique specializations, extremal host evaluations, and strong-regularity triangle counting.
-/

@[expose] public section

open Finset Finpartition Function

namespace SimpleGraph

/-! ### Section 1: Structural Properties of the Regularity-Reduced Graph -/

section ReducedGraphStructure

variable {α 𝕜 : Type*} [DecidableEq α] [Field 𝕜] [LinearOrder 𝕜] {G : SimpleGraph α}
  [DecidableRel G.Adj] {A : Finset α} {P : Finpartition A} {ε δ : 𝕜}

/-- The regularity-reduced graph of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem regularityReduced_bot_graph (P : Finpartition A) (ε δ : 𝕜) :
    (⊥ : SimpleGraph α).regularityReduced P ε δ = ⊥ :=
  eq_bot_iff.2 regularityReduced_le

/-- No two vertices in the same part `U ∈ P.parts` are adjacent in `G.regularityReduced P ε δ`. -/
theorem not_regularityReduced_adj_of_mem_part {U : Finset α} (hU : U ∈ P.parts) {a b : α}
    (ha : a ∈ U) (hb : b ∈ U) :
    ¬(G.regularityReduced P ε δ).Adj a b := by
  rintro ⟨-, U', hU', V', hV', ha', hb', hne, -⟩
  have hUU' : U = U' := P.disjoint.elim_finset hU hU' a ha ha'
  have hUV' : U = V' := P.disjoint.elim_finset hU hV' b hb hb'
  exact hne (hUU'.symm.trans hUV')

/-- Every part `U ∈ P.parts` is an independent set in `G.regularityReduced P ε δ`. -/
theorem isIndepSet_regularityReduced_of_mem_parts {U : Finset α} (hU : U ∈ P.parts) :
    (G.regularityReduced P ε δ).IsIndepSet (U : Set α) :=
  fun _ ha _ hb _ ↦ not_regularityReduced_adj_of_mem_part hU ha hb

/-- On any single part `U ∈ P.parts`, `G.regularityReduced P ε δ` has no internal ordered edges. -/
@[simp]
theorem interedges_regularityReduced_self_eq_empty {U : Finset α} (hU : U ∈ P.parts) :
    (G.regularityReduced P ε δ).interedges U U = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hab
  rw [(G.regularityReduced P ε δ).mem_interedges_iff] at hab
  exact not_regularityReduced_adj_of_mem_part hU hab.1 hab.2.1 hab.2.2

/-- On any single part `U ∈ P.parts`, the internal edge density of `G.regularityReduced P ε δ` is
`0`. -/
@[simp]
theorem edgeDensity_regularityReduced_self {U : Finset α} (hU : U ∈ P.parts) :
    (G.regularityReduced P ε δ).edgeDensity U U = 0 := by
  simp [edgeDensity_def, interedges_regularityReduced_self_eq_empty hU]

/-- Between distinct parts `U, V ∈ P.parts` that are `ε`-uniform in `G` with edge density at least
`δ`, adjacency in `G.regularityReduced P ε δ` coincides with adjacency in `G`. -/
theorem regularityReduced_adj_iff_of_isUniform {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hUV : U ≠ V) (hunif : G.IsUniform ε U V) (hdens : δ ≤ G.edgeDensity U V)
    {a b : α} (ha : a ∈ U) (hb : b ∈ V) :
    (G.regularityReduced P ε δ).Adj a b ↔ G.Adj a b :=
  ⟨fun h ↦ h.1, fun hab ↦ ⟨hab, U, hU, V, hV, ha, hb, hUV, hunif, hdens⟩⟩

/-- Between distinct parts `U, V ∈ P.parts` that are `ε`-uniform in `G` with edge density at least
`δ`, `G.regularityReduced P ε δ` has the same interedges as `G`. -/
theorem interedges_regularityReduced_eq_of_isUniform {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hUV : U ≠ V) (hunif : G.IsUniform ε U V) (hdens : δ ≤ G.edgeDensity U V) :
    (G.regularityReduced P ε δ).interedges U V = G.interedges U V := by
  ext ⟨a, b⟩
  rw [(G.regularityReduced P ε δ).mem_interedges_iff, G.mem_interedges_iff]
  exact and_congr_right fun ha ↦ and_congr_right fun hb ↦
    regularityReduced_adj_iff_of_isUniform hU hV hUV hunif hdens ha hb

/-- Between distinct parts `U, V ∈ P.parts` that are `ε`-uniform in `G` with edge density at least
`δ`, `G.regularityReduced P ε δ` has the same edge density as `G`. -/
theorem edgeDensity_regularityReduced_eq_of_isUniform {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hUV : U ≠ V) (hunif : G.IsUniform ε U V) (hdens : δ ≤ G.edgeDensity U V) :
    (G.regularityReduced P ε δ).edgeDensity U V = G.edgeDensity U V := by
  simp [edgeDensity_def, interedges_regularityReduced_eq_of_isUniform hU hV hUV hunif hdens]

/-- Between parts `U, V ∈ P.parts` that are not `ε`-uniform in `G`, `G.regularityReduced P ε δ` has
no interedges. -/
theorem interedges_regularityReduced_eq_empty_of_not_isUniform {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hnot : ¬G.IsUniform ε U V) :
    (G.regularityReduced P ε δ).interedges U V = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hab
  rw [(G.regularityReduced P ε δ).mem_interedges_iff] at hab
  obtain ⟨ha, hb, -, U', hU', V', hV', ha', hb', -, hunif, -⟩ := hab
  have hUU' : U = U' := P.disjoint.elim_finset hU hU' a ha ha'
  have hVV' : V = V' := P.disjoint.elim_finset hV hV' b hb hb'
  exact hnot (hUU' ▸ hVV' ▸ hunif)

/-- Between parts `U, V ∈ P.parts` that are not `ε`-uniform in `G`, the edge density of
`G.regularityReduced P ε δ` is `0`. -/
theorem edgeDensity_regularityReduced_eq_zero_of_not_isUniform {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hnot : ¬G.IsUniform ε U V) :
    (G.regularityReduced P ε δ).edgeDensity U V = 0 := by
  simp [edgeDensity_def, interedges_regularityReduced_eq_empty_of_not_isUniform hU hV hnot]

/-- Between parts `U, V ∈ P.parts` with edge density strictly below `δ`,
`G.regularityReduced P ε δ` has no interedges. -/
theorem interedges_regularityReduced_eq_empty_of_edgeDensity_lt {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hlt : (G.edgeDensity U V : 𝕜) < δ) :
    (G.regularityReduced P ε δ).interedges U V = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hab
  rw [(G.regularityReduced P ε δ).mem_interedges_iff] at hab
  obtain ⟨ha, hb, -, U', hU', V', hV', ha', hb', -, -, hdens⟩ := hab
  have hUU' : U = U' := P.disjoint.elim_finset hU hU' a ha ha'
  have hVV' : V = V' := P.disjoint.elim_finset hV hV' b hb hb'
  exact hlt.not_ge (hUU' ▸ hVV' ▸ hdens)

/-- Between parts `U, V ∈ P.parts` with edge density strictly below `δ`, the edge density of
`G.regularityReduced P ε δ` is `0`. -/
theorem edgeDensity_regularityReduced_eq_zero_of_edgeDensity_lt {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (hlt : (G.edgeDensity U V : 𝕜) < δ) :
    (G.regularityReduced P ε δ).edgeDensity U V = 0 := by
  simp [edgeDensity_def, interedges_regularityReduced_eq_empty_of_edgeDensity_lt hU hV hlt]

/-- If `U, V ∈ P.parts` are equal, not `ε`-uniform in `G`, or have edge density below `δ`, then
`G.regularityReduced P ε δ` has no interedges between `U` and `V`. -/
theorem interedges_regularityReduced_eq_empty_of_or {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (h : U = V ∨ ¬G.IsUniform ε U V ∨ (G.edgeDensity U V : 𝕜) < δ) :
    (G.regularityReduced P ε δ).interedges U V = ∅ := by
  rcases h with rfl | hnot | hlt
  · exact interedges_regularityReduced_self_eq_empty hU
  · exact interedges_regularityReduced_eq_empty_of_not_isUniform hU hV hnot
  · exact interedges_regularityReduced_eq_empty_of_edgeDensity_lt hU hV hlt

/-- If `U, V ∈ P.parts` are equal, not `ε`-uniform in `G`, or have edge density below `δ`, then the
edge density of `G.regularityReduced P ε δ` between `U` and `V` is `0`. -/
theorem edgeDensity_regularityReduced_eq_zero_of_or {U V : Finset α} (hU : U ∈ P.parts)
    (hV : V ∈ P.parts) (h : U = V ∨ ¬G.IsUniform ε U V ∨ (G.edgeDensity U V : 𝕜) < δ) :
    (G.regularityReduced P ε δ).edgeDensity U V = 0 := by
  simp [edgeDensity_def, interedges_regularityReduced_eq_empty_of_or hU hV h]

end ReducedGraphStructure

/-! ### Section 2: Quantitative Edge-Loss Bound for Regularity-Reduced Graphs -/

section ReducedGraphEdgeLoss

variable {α 𝕜 : Type*} [DecidableEq α] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {G : SimpleGraph α} [DecidableRel G.Adj] {A : Finset α} {P : Finpartition A} {ε : 𝕜}

/-- **Strict quantitative edge-loss bound for the regularity-reduced graph.** On a nonempty vertex
set `A`, if `P` is an `(ε / 8)`-uniform equipartition of `A` with `4 / ε ≤ #P.parts`, then fewer
than `2 * ε * #A ^ 2` ordered edges of `G` in `A ×ˢ A` are deleted in
`G.regularityReduced P (ε / 8) (ε / 4)`. -/
theorem card_unreduced_edges_lt (hA : A.Nonempty) (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G (ε / 8)) (hP' : 4 / ε ≤ #P.parts) :
    (#((A ×ˢ A).filter (fun (x, y) ↦
      G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) : 𝕜) <
        2 * ε * #A ^ 2 := by
  have hsub : #((A ×ˢ A).filter (fun (x, y) ↦
      G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) ≤
      #((P.nonUniforms G (ε / 8)).biUnion fun (U, V) ↦ U ×ˢ V) +
        #(P.parts.biUnion offDiag) +
        #((P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V) :=
    (card_le_card unreduced_edges_subset).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hsub' : (#((A ×ˢ A).filter (fun (x, y) ↦
      G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) : 𝕜) ≤
      (#((P.nonUniforms G (ε / 8)).biUnion fun (U, V) ↦ U ×ˢ V) : 𝕜) +
        (#(P.parts.biUnion offDiag) : 𝕜) +
        (#((P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V) : 𝕜) := by
    exact_mod_cast hsub
  have h1 := hP.sum_nonUniforms_lt hA (by positivity : 0 < ε / 8) hG
  have h2 := hP.card_biUnion_offDiag_le hε hP'
  have h3 := hP.card_interedges_sparsePairs_le (G := G) (by positivity : 0 ≤ ε / 4)
  calc (#((A ×ˢ A).filter (fun (x, y) ↦
        G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) : 𝕜)
      ≤ (#((P.nonUniforms G (ε / 8)).biUnion fun (U, V) ↦ U ×ˢ V) : 𝕜) +
          (#(P.parts.biUnion offDiag) : 𝕜) +
          (#((P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V) : 𝕜) := hsub'
    _ < 4 * (ε / 8) * #A ^ 2 + ε / 2 * #A ^ 2 + 4 * (ε / 4) * #A ^ 2 :=
        add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le h1 h2) h3
    _ = 2 * ε * #A ^ 2 := by ring

/-- **Quantitative edge-loss bound for the regularity-reduced graph.** If `P` is an
`(ε / 8)`-uniform equipartition of `A` with `4 / ε ≤ #P.parts`, then at most `2 * ε * #A ^ 2`
ordered edges of `G` in `A ×ˢ A` are deleted in `G.regularityReduced P (ε / 8) (ε / 4)`. -/
theorem card_unreduced_edges_le (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G (ε / 8)) (hP' : 4 / ε ≤ #P.parts) :
    (#((A ×ˢ A).filter (fun (x, y) ↦
      G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) : 𝕜) ≤
        2 * ε * #A ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · exact (card_unreduced_edges_lt hA hε hP hG hP').le

/-- The total number of ordered edges of `G` in `A ×ˢ A` exceeds the number of ordered edges of
`G.regularityReduced P (ε / 8) (ε / 4)` in `A ×ˢ A` by at most `2 * ε * #A ^ 2`. -/
theorem card_interedges_le_regularityReduced_add (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G (ε / 8)) (hP' : 4 / ε ≤ #P.parts) :
    (#(G.interedges A A) : 𝕜) ≤
      #((G.regularityReduced P (ε / 8) (ε / 4)).interedges A A) + 2 * ε * #A ^ 2 := by
  have hsub : G.interedges A A ⊆ (G.regularityReduced P (ε / 8) (ε / 4)).interedges A A ∪
      (A ×ˢ A).filter (fun (x, y) ↦
        G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y) := by
    rintro ⟨x, y⟩ hxy
    rw [G.mem_interedges_iff] at hxy
    rw [mem_union, (G.regularityReduced P (ε / 8) (ε / 4)).mem_interedges_iff, mem_filter,
      mem_product]
    by_cases hred : (G.regularityReduced P (ε / 8) (ε / 4)).Adj x y
    · exact Or.inl ⟨hxy.1, hxy.2.1, hred⟩
    · exact Or.inr ⟨⟨hxy.1, hxy.2.1⟩, hxy.2.2, hred⟩
  have hcard : #(G.interedges A A) ≤
      #((G.regularityReduced P (ε / 8) (ε / 4)).interedges A A) +
        #((A ×ˢ A).filter (fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hcard' : (#(G.interedges A A) : 𝕜) ≤
      (#((G.regularityReduced P (ε / 8) (ε / 4)).interedges A A) : 𝕜) +
        (#((A ×ˢ A).filter (fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P (ε / 8) (ε / 4)).Adj x y)) : 𝕜) := by
    exact_mod_cast hcard
  exact hcard'.trans (add_le_add le_rfl (card_unreduced_edges_le hε hP hG hP'))

end ReducedGraphEdgeLoss

/-! ### Section 3: Triangle Lower Bound and Existence in Uniform Dense Triples -/

section TriangleLowerBound

variable {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {G : SimpleGraph α} [DecidableRel G.Adj] {ε δ : 𝕜}

/-- **Triangle lower bound in pairwise uniform dense triples (induced-`K₃` form).** If three vertex
sets `A 0, A 1, A 2` are pairwise `ε`-uniform in `G` and have pairwise edge densities at least
`δ ≥ 0`, then at least `(δ ^ 3 - 3 * ε) * ∏ i, #(A i)` maps `g ∈ Fintype.piFinset A` induce the
complete graph `⊤` on `Fin 3` in `G`. -/
theorem sub_le_card_induced_top_fin_three {A : Fin 3 → Finset α}
    (hA : ∀ i j, i < j → G.IsUniform ε (A i) (A j)) (hδ₀ : 0 ≤ δ)
    (hdens : ∀ i j, i < j → δ ≤ G.edgeDensity (A i) (A j)) :
    (δ ^ 3 - 3 * ε) * (∏ i, (#(A i) : 𝕜)) ≤
      #{g ∈ Fintype.piFinset A |
        ∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j ↔ G.Adj (g i) (g j)} := by
  have hcount := (abs_le.1 (G.abs_card_induced_fin_three_sub_le (⊤ : SimpleGraph (Fin 3)) hA)).1
  have hprod : δ ^ 3 ≤ ∏ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
      (G.patternDensity ((⊤ : SimpleGraph (Fin 3)).Adj p.1.1 p.1.2) (A p.1.1) (A p.1.2) : 𝕜) := by
    have hcard : Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3 := by decide
    have hconst : (∏ _p : {p : Fin 3 × Fin 3 // p.1 < p.2}, δ) = δ ^ 3 := by
      rw [prod_const, card_univ, hcard]
    rw [← hconst]
    gcongr with p _
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj p.1.1 p.1.2 := p.2.ne
    rw [G.patternDensity_of_pos hadj]
    exact hdens p.1.1 p.1.2 p.2
  have hvol : 0 ≤ (∏ i, (#(A i) : 𝕜)) := by positivity
  have hmul : (∏ i, (#(A i) : 𝕜)) * δ ^ 3 ≤
      (∏ i, (#(A i) : 𝕜)) * ∏ p : {p : Fin 3 × Fin 3 // p.1 < p.2},
        (G.patternDensity ((⊤ : SimpleGraph (Fin 3)).Adj p.1.1 p.1.2) (A p.1.1) (A p.1.2) : 𝕜) :=
    mul_le_mul_of_nonneg_left hprod hvol
  linarith

/-- **Triangle lower bound in pairwise uniform dense triples (pairwise-adjacency form).** If three
vertex sets `A 0, A 1, A 2` are pairwise `ε`-uniform in `G` and have pairwise edge densities at
least `δ ≥ 0`, then at least `(δ ^ 3 - 3 * ε) * ∏ i, #(A i)` maps `g ∈ Fintype.piFinset A` send
distinct indices to adjacent vertices of `G`. -/
theorem sub_le_card_triangles_piFinset {A : Fin 3 → Finset α}
    (hA : ∀ i j, i < j → G.IsUniform ε (A i) (A j)) (hδ₀ : 0 ≤ δ)
    (hdens : ∀ i j, i < j → δ ≤ G.edgeDensity (A i) (A j)) :
    (δ ^ 3 - 3 * ε) * (∏ i, (#(A i) : 𝕜)) ≤
      #{g ∈ Fintype.piFinset A | ∀ i j, i ≠ j → G.Adj (g i) (g j)} := by
  have heq : #{g ∈ Fintype.piFinset A | ∀ i j, i ≠ j → G.Adj (g i) (g j)} =
      #{g ∈ Fintype.piFinset A |
        ∀ i j, (⊤ : SimpleGraph (Fin 3)).Adj i j ↔ G.Adj (g i) (g j)} := by
    refine congrArg card (filter_congr fun g _ ↦ forall₂_congr fun i j ↦ ?_)
    rw [top_adj]
    exact ⟨fun h ↦ ⟨h, fun hadj hEq ↦ G.loopless.irrefl (g i) (hEq ▸ hadj)⟩, fun h ↦ h.1⟩
  rw [heq]
  exact sub_le_card_induced_top_fin_three hA hδ₀ hdens

/-- **Existence of a transversal triangle in a pairwise uniform dense triple.** If `A 0, A 1, A 2`
are nonempty, pairwise `ε`-uniform in `G` with pairwise edge densities at least `δ ≥ 0`, and
`3 * ε < δ ^ 3`, then there exist `x₀ ∈ A 0`, `x₁ ∈ A 1`, `x₂ ∈ A 2` that are pairwise adjacent in
`G`. -/
theorem exists_triangle_of_isUniform_of_lt {A : Fin 3 → Finset α}
    (hne : ∀ i, (A i).Nonempty) (hA : ∀ i j, i < j → G.IsUniform ε (A i) (A j)) (hδ₀ : 0 ≤ δ)
    (hdens : ∀ i j, i < j → δ ≤ G.edgeDensity (A i) (A j)) (hlt : 3 * ε < δ ^ 3) :
    ∃ x₀ ∈ A 0, ∃ x₁ ∈ A 1, ∃ x₂ ∈ A 2, G.Adj x₀ x₁ ∧ G.Adj x₀ x₂ ∧ G.Adj x₁ x₂ := by
  have hvol_pos : (0 : 𝕜) < ∏ i, (#(A i) : 𝕜) :=
    prod_pos fun i _ ↦ Nat.cast_pos.2 (hne i).card_pos
  have hpos : (0 : 𝕜) < #{g ∈ Fintype.piFinset A | ∀ i j, i ≠ j → G.Adj (g i) (g j)} :=
    (mul_pos (sub_pos.2 hlt) hvol_pos).trans_le (sub_le_card_triangles_piFinset hA hδ₀ hdens)
  obtain ⟨g, hg⟩ := card_pos.1 (Nat.cast_pos.1 hpos)
  rw [mem_filter, Fintype.mem_piFinset] at hg
  exact ⟨g 0, hg.1 0, g 1, hg.1 1, g 2, hg.1 2,
    hg.2 0 1 (by decide), hg.2 0 2 (by decide), hg.2 1 2 (by decide)⟩

end TriangleLowerBound

/-! ### Section 4: Complement Duality and Isomorphism Invariance of Induced Three-Vertex Counts -/

section InducedCountDuality

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Complement duality for labelled three-vertex induced counts.** Taking the complement of both
the pattern graph `J` on `Fin 3` and the host graph `G` preserves `SimpleGraph.inducedGraphCount3`.
-/
@[simp]
theorem inducedGraphCount3_compl (J : SimpleGraph (Fin 3)) [DecidableRel J.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Jᶜ.inducedGraphCount3 Gᶜ = J.inducedGraphCount3 G := by
  rw [inducedGraphCount3_def, inducedGraphCount3_def]
  refine congrArg card (filter_congr fun g _ ↦ and_congr_right fun hg ↦
    forall₂_congr fun i j ↦ ?_)
  by_cases hij : i = j
  · subst hij
    simp
  · rw [compl_adj, compl_adj, and_iff_right hij, and_iff_right (hg.ne hij), not_iff_not]

/-- **Isomorphism invariance of labelled three-vertex induced counts.** Isomorphic pattern graphs on
`Fin 3` and isomorphic finite host graphs have equal `SimpleGraph.inducedGraphCount3`. -/
theorem inducedGraphCount3_congr {J₁ J₂ : SimpleGraph (Fin 3)} [DecidableRel J₁.Adj]
    [DecidableRel J₂.Adj] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (eJ : J₁ ≃g J₂) (eG : G₁ ≃g G₂) :
    J₁.inducedGraphCount3 G₁ = J₂.inducedGraphCount3 G₂ := by
  rw [J₁.inducedGraphCount3_eq_card_embedding G₁, J₂.inducedGraphCount3_eq_card_embedding G₂]
  refine Fintype.card_congr
    { toFun := fun f ↦ (eG.toEmbedding.comp f).comp eJ.symm.toEmbedding
      invFun := fun f ↦ (eG.symm.toEmbedding.comp f).comp eJ.toEmbedding
      left_inv := fun f ↦ by ext i; simp
      right_inv := fun f ↦ by ext i; simp }

/-- **Complement duality for coarse induced-count predictions.** For any finite pattern graph `J` on
a linearly ordered index type `ι` and any partition `P` of `V`, taking the complement of both `J`
and `G` preserves `SimpleGraph.coarseInducedGraphEstimate`. -/
@[simp]
theorem coarseInducedGraphEstimate_compl {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : SimpleGraph ι) [DecidableRel J.Adj] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset V)) :
    Jᶜ.coarseInducedGraphEstimate Gᶜ P = J.coarseInducedGraphEstimate G P := by
  rw [coarseInducedGraphEstimate_def, coarseInducedGraphEstimate_def]
  refine sum_congr rfl fun φ hφ ↦ congrArg _ (prod_congr rfl fun p _ ↦ ?_)
  have hφinj : Injective φ := (mem_filter.1 hφ).2
  have hne : (φ p.1.1 : Finset V) ≠ (φ p.1.2 : Finset V) :=
    Subtype.coe_injective.ne (hφinj.ne p.2.ne)
  have hdisj : Disjoint (φ p.1.1 : Finset V) (φ p.1.2 : Finset V) :=
    P.disjoint (φ p.1.1).2 (φ p.1.2).2 hne
  have hne₁ : (φ p.1.1 : Finset V).Nonempty := P.nonempty_of_mem_parts (φ p.1.1).2
  have hne₂ : (φ p.1.2 : Finset V).Nonempty := P.nonempty_of_mem_parts (φ p.1.2).2
  have hcompl : (Gᶜ.edgeDensity (φ p.1.1) (φ p.1.2) : ℝ) =
      1 - G.edgeDensity (φ p.1.1) (φ p.1.2) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact_mod_cast G.edgeDensity_add_edgeDensity_compl hne₁ hne₂ hdisj
  by_cases hadj : J.Adj p.1.1 p.1.2
  · have hcadj : ¬Jᶜ.Adj p.1.1 p.1.2 := by simp [hadj]
    rw [G.patternDensity_of_pos hadj, Gᶜ.patternDensity_of_neg hcadj, hcompl]
    ring
  · have hcadj : Jᶜ.Adj p.1.1 p.1.2 := by simp [hadj, p.2.ne]
    rw [G.patternDensity_of_neg hadj, Gᶜ.patternDensity_of_pos hcadj, hcompl]

/-- **Complement stability bound for stepped induced-count predictions.** If every part of `P` has
at most `m` vertices, then `Jᶜ.steppedInducedGraphCount3 Gᶜ P` and
`J.steppedInducedGraphCount3 G P` differ by at most `3 * m * |V|²`. -/
theorem abs_steppedInducedGraphCount3_compl_sub_le (J : SimpleGraph (Fin 3)) [DecidableRel J.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finpartition (univ : Finset V)) {m : ℕ}
    (hm : ∀ A ∈ P.parts, #A ≤ m) :
    |Jᶜ.steppedInducedGraphCount3 Gᶜ P - J.steppedInducedGraphCount3 G P| ≤
      3 * m * (Fintype.card V : ℝ) ^ 2 := by
  have h1 := J.coarseInducedGraphEstimate_le_steppedInducedGraphCount3 G P
  have h2 := J.steppedInducedGraphCount3_le_coarseInducedGraphEstimate_add G P hm
  have h3 := Jᶜ.coarseInducedGraphEstimate_le_steppedInducedGraphCount3 Gᶜ P
  have h4 := Jᶜ.steppedInducedGraphCount3_le_coarseInducedGraphEstimate_add Gᶜ P hm
  rw [coarseInducedGraphEstimate_compl] at h3 h4
  rw [abs_le]
  constructor <;> linarith

end InducedCountDuality

/-! ### Section 5: Clique Specializations and Strong Regularity Triangle Counting -/

section CliqueSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For the complete pattern graph `⊤` on `Fin 3`, the labelled induced count in `G` is `6` times
the number of `3`-cliques `#(G.cliqueFinset 3)`. -/
theorem inducedGraphCount3_top_left (G : SimpleGraph V) [DecidableRel G.Adj] :
    (⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 G = 6 * #(G.cliqueFinset 3) := by
  rw [(⊤ : SimpleGraph (Fin 3)).inducedGraphCount3_eq_card_embedding G]
  have hequiv : ((⊤ : SimpleGraph (Fin 3)) ↪g G) ≃ ((⊤ : SimpleGraph (Fin 3)) →g G) :=
    { toFun := fun f ↦ f.toHom
      invFun := fun φ ↦
        { toFun := φ
          inj' := φ.injective_of_top_hom
          map_rel_iff' := fun {i j} ↦
            ⟨fun h ↦ by
              by_cases hij : i = j
              · subst hij
                exact (G.loopless.irrefl _ h).elim
              · exact hij,
            fun h ↦ φ.map_rel h⟩ }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard := G.card_top_hom (V := Fin 3)
  rw [Nat.card_eq_fintype_card] at hcard
  exact (Fintype.card_congr hequiv).trans hcard

/-- For the edgeless pattern graph `⊥` on `Fin 3`, the labelled induced count in `G` is `6` times
the number of `3`-cliques in the complement graph `Gᶜ` (i.e. `3`-independent sets in `G`). -/
theorem inducedGraphCount3_bot_left (G : SimpleGraph V) [DecidableRel G.Adj] :
    (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 G = 6 * #(Gᶜ.cliqueFinset 3) := by
  have h1 : (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 G =
      (⊤ : SimpleGraph (Fin 3))ᶜ.inducedGraphCount3 Gᶜᶜ := by
    simp only [inducedGraphCount3_def, compl_top, compl_compl]
  rw [h1, inducedGraphCount3_compl, inducedGraphCount3_top_left]

/-- On the complete host graph `⊤` on `V`, the labelled induced count of `K₃` equals the falling
factorial `(Fintype.card V).descFactorial 3`. -/
@[simp]
theorem inducedGraphCount3_top_top :
    (⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊤ : SimpleGraph V) =
      (Fintype.card V).descFactorial 3 := by
  rw [(⊤ : SimpleGraph (Fin 3)).inducedGraphCount3_eq_card_embedding (⊤ : SimpleGraph V)]
  have hequiv : ((⊤ : SimpleGraph (Fin 3)) ↪g (⊤ : SimpleGraph V)) ≃ (Fin 3 ↪ V) :=
    { toFun := fun f ↦ f.toEmbedding
      invFun := fun f ↦ ⟨f, by simp [f.injective.eq_iff]⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr hequiv, Fintype.card_embedding_eq, Fintype.card_fin]

/-- Expanded product form `|V| * (|V| - 1) * (|V| - 2)` for
`(⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊤ : SimpleGraph V)`. -/
theorem inducedGraphCount3_top_top_eq_mul :
    (⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊤ : SimpleGraph V) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  rw [inducedGraphCount3_top_top, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one]
  ring

/-- On the edgeless host graph `⊥` on `V`, the labelled induced count of the edgeless pattern `⊥`
on `Fin 3` equals `(Fintype.card V).descFactorial 3`. -/
@[simp]
theorem inducedGraphCount3_bot_bot :
    (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph V) =
      (Fintype.card V).descFactorial 3 := by
  have h1 : (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph V) =
      (⊤ : SimpleGraph (Fin 3))ᶜ.inducedGraphCount3 (⊤ : SimpleGraph V)ᶜ := by
    simp only [inducedGraphCount3_def, compl_top]
  rw [h1, inducedGraphCount3_compl, inducedGraphCount3_top_top]

/-- Expanded product form `|V| * (|V| - 1) * (|V| - 2)` for
`(⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph V)`. -/
theorem inducedGraphCount3_bot_bot_eq_mul :
    (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph V) =
      Fintype.card V * (Fintype.card V - 1) * (Fintype.card V - 2) := by
  rw [inducedGraphCount3_bot_bot, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one]
  ring

/-- On the edgeless host graph `⊥`, the labelled induced count of `K₃` is `0`. -/
@[simp]
theorem inducedGraphCount3_top_bot :
    (⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph V) = 0 := by
  rw [inducedGraphCount3_def, card_eq_zero, filter_eq_empty_iff]
  intro g _ hg
  exact (hg.2 0 1).1 (by decide)

/-- On the complete host graph `⊤`, the labelled induced count of the edgeless pattern `⊥` on
`Fin 3` is `0`. -/
@[simp]
theorem inducedGraphCount3_bot_top :
    (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊤ : SimpleGraph V) = 0 := by
  rw [inducedGraphCount3_def, card_eq_zero, filter_eq_empty_iff]
  intro g _ hg
  have h01 : (⊤ : SimpleGraph V).Adj (g 0) (g 1) := hg.1.ne (by decide)
  exact (hg.2 0 1).2 h01

/-- **Strong regularity triangle-counting estimate.** If `(P, Q)` is a strong regularity witness for
`G` with `F #P.parts > 0` and every part of `P` has at most `m` vertices, then
`6 * #(G.cliqueFinset 3)` is within `(15 * F #P.parts + 3 * √ε) * |V|³ + 6 * m * |V|²` of the
coarse prediction `(⊤ : SimpleGraph (Fin 3)).coarseInducedGraphEstimate G P`. -/
theorem StrongRegular.abs_six_mul_card_cliqueFinset_three_sub_coarseInducedGraphEstimate_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {P Q : Finpartition (univ : Finset V)} {ε : ℝ}
    {F : ℕ → ℝ} {l₀ : ℕ} (h : G.StrongRegular P Q ε F l₀) (hF : 0 < F #P.parts) {m : ℕ}
    (hm : ∀ A ∈ P.parts, #A ≤ m) :
    |(6 * (#(G.cliqueFinset 3) : ℝ)) -
        (⊤ : SimpleGraph (Fin 3)).coarseInducedGraphEstimate G P| ≤
      (15 * F #P.parts + 3 * √ε) * (Fintype.card V : ℝ) ^ 3 +
        6 * m * (Fintype.card V : ℝ) ^ 2 := by
  have hest := h.inducedGraphCount3_estimate (⊤ : SimpleGraph (Fin 3)) hF hm
  rw [inducedGraphCount3_top_left G, Nat.cast_mul, Nat.cast_ofNat] at hest
  exact hest

/-- On `Fin 3`, the complete graph `⊤` has `6` labelled induced triangles. -/
theorem inducedGraphCount3_top_top_fin3 :
    (⊤ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊤ : SimpleGraph (Fin 3)) = 6 := by
  rw [inducedGraphCount3_top_top]
  decide

/-- On `Fin 3`, the edgeless graph `⊥` has `6` labelled induced independent triples. -/
theorem inducedGraphCount3_bot_bot_fin3 :
    (⊥ : SimpleGraph (Fin 3)).inducedGraphCount3 (⊥ : SimpleGraph (Fin 3)) = 6 := by
  rw [inducedGraphCount3_bot_bot]
  decide

/-- On any finite carrier `V` with at least `3` elements, the complete graph `⊤` has a positive
number of `3`-cliques. -/
theorem card_cliqueFinset_three_top_pos_of_three_le_card (hV : 3 ≤ Fintype.card V) :
    0 < #((⊤ : SimpleGraph V).cliqueFinset 3) := by
  have hpos : 0 < (Fintype.card V).descFactorial 3 := Nat.descFactorial_pos.2 hV
  rw [← inducedGraphCount3_top_top, inducedGraphCount3_top_left] at hpos
  omega

/-- On any finite nontrivial carrier `V`, the regularity-reduced graph of `⊤` along `⊥` is strictly
larger than `⊥` at tolerance `ε = 1` and density threshold `δ = 0`. -/
theorem regularityReduced_top_bot_ne_bot_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).regularityReduced (⊥ : Finpartition (univ : Finset V)) (1 : ℝ) 0 ≠ ⊥ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  intro hbot
  have hadj : ((⊤ : SimpleGraph V).regularityReduced
      (⊥ : Finpartition (univ : Finset V)) (1 : ℝ) 0).Adj x y :=
    ⟨hxy, {x}, mem_bot_iff.2 ⟨x, mem_univ x, rfl⟩,
      {y}, mem_bot_iff.2 ⟨y, mem_univ y, rfl⟩, mem_singleton_self x, mem_singleton_self y,
      fun h ↦ hxy (mem_singleton.1 (h ▸ mem_singleton_self x)),
      (⊤ : SimpleGraph V).isUniform_one,
      mod_cast (⊤ : SimpleGraph V).edgeDensity_nonneg {x} {y}⟩
  rw [hbot] at hadj
  exact hadj

end CliqueSpecializations

end SimpleGraph

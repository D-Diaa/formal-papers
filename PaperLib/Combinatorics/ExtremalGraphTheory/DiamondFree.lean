/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirac–Erdős Extremal Theorem for Diamond-Free Graphs

This module establishes the sharp extremal edge bound and uniqueness characterization for finite
diamond-free graphs (`diamondGraph.Free G`, where `SimpleGraph.diamondGraph` is `K₄⁻`, the
`4`-vertex graph obtained from `K₄` by deleting an edge), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Triangle neighborhood and deletion bound**: in a `diamondGraph`-free graph, any vertex outside
   a triangle `{a, b, c}` has at most one neighbor in `{a, b, c}`
   (`PaperLib.SimpleGraph.Free.not_adj_and_adj_triangle`,
   `PaperLib.SimpleGraph.Free.eq_of_adj_triangle`), so deleting `{a, b, c}` removes at most `|V|`
   edges (`PaperLib.SimpleGraph.card_edgeFinset_le_induce_compl_triangle_add`).
2. **Small-order bound (`4 ≤ |V| ≤ 6`)**: every `diamondGraph`-free graph on `4 ≤ n ≤ 6` vertices
   has at most `⌊n² / 4⌋` edges
   (`PaperLib.SimpleGraph.card_edgeFinset_le_of_free_diamondGraph_of_four_le_le_six`).
3. **Dirac–Erdős theorem (`|V| ≥ 7`)**: every `diamondGraph`-free graph on `n ≥ 4` vertices has at
   most `⌊n² / 4⌋` edges (`PaperLib.SimpleGraph.card_edgeFinset_le_of_free_diamondGraph`), and for
   `n ≥ 7`, equality forces triangle-freeness
   (`PaperLib.SimpleGraph.cliqueFree_three_of_free_diamondGraph_of_le_card_edgeFinset`) and
   isomorphism to `turanGraph n 2`
   (`PaperLib.SimpleGraph.nonempty_iso_turanGraph_two_of_free_diamondGraph`) and
   `completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2))`
   (`PaperLib.SimpleGraph.nonempty_iso_completeBipartiteGraph_of_free_diamondGraph`).
4. **Sharpness witnesses**: `(⊤ : SimpleGraph (Fin 3))` witnesses failure of the `⌊n² / 4⌋` bound at
   `n = 3`, `turanGraph n 2` achieves `⌊n² / 4⌋` for all `n`, and the triangular prism
   `PaperLib.SimpleGraph.triangularPrismGraph` on `Fin 6` is `diamondGraph`-free with
   `9 = ⌊6² / 4⌋` edges while failing triangle-freeness, bipartiteness, and isomorphism to
   `turanGraph 6 2`.

## Main definitions

* `PaperLib.SimpleGraph.triangularPrismGraph`: the `6`-vertex `3`-regular triangular prism graph on
  `Fin 6`.

## Main results

* `PaperLib.SimpleGraph.CliqueFree.free_diamondGraph`,
  `PaperLib.SimpleGraph.Free.not_adj_and_adj_triangle`,
  `PaperLib.SimpleGraph.Free.eq_of_adj_triangle`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_induce_compl_triangle_add`: triangle-freeness
  implication, triangle neighborhood restriction, and triangle-deletion edge bound.
* `PaperLib.SimpleGraph.card_edgeFinset_le_of_free_diamondGraph_of_four_le_le_six`,
  `PaperLib.SimpleGraph.card_edgeFinset_le_of_free_diamondGraph`,
  `PaperLib.SimpleGraph.cliqueFree_three_of_free_diamondGraph_of_le_card_edgeFinset`,
  `PaperLib.SimpleGraph.turanGraph_two_iso_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.nonempty_iso_turanGraph_two_of_free_diamondGraph`,
  `PaperLib.SimpleGraph.nonempty_iso_completeBipartiteGraph_of_free_diamondGraph`:
  small-order bound, Dirac–Erdős edge bound, triangle-free threshold at `n ≥ 7`, balanced complete
  bipartite model of `turanGraph n 2`, and extremal uniqueness.
* `PaperLib.SimpleGraph.diamondGraph_free_turanGraph_two`,
  `PaperLib.SimpleGraph.card_edgeFinset_turanGraph_two`,
  `PaperLib.SimpleGraph.diamondGraph_free_top_fin_three`,
  `PaperLib.SimpleGraph.card_edgeFinset_top_fin_three`,
  `PaperLib.SimpleGraph.lt_card_edgeFinset_top_fin_three`,
  `PaperLib.SimpleGraph.triangularPrismGraph_adj`,
  `PaperLib.SimpleGraph.diamondGraph_free_triangularPrismGraph`,
  `PaperLib.SimpleGraph.card_edgeFinset_triangularPrismGraph`,
  `PaperLib.SimpleGraph.not_cliqueFree_three_triangularPrismGraph`,
  `PaperLib.SimpleGraph.not_isBipartite_triangularPrismGraph`,
  `PaperLib.SimpleGraph.not_nonempty_iso_turanGraph_triangularPrismGraph`:
  threshold sharpness and small-order non-uniqueness witnesses on `K₃`, `T_{n,2}`, and the
  triangular prism.

## References

* G. A. Dirac, *Extensions of Turán's theorem on graphs*, Acta Math. Acad. Sci. Hungar. **14**
  (1963), 417–422, `doi:10.1007/bf01895726`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  London, 2008, `doi:10.1007/978-1-84628-970-5`.

## Tags

diamond-free, Turán theorem, Dirac–Erdős theorem, extremal graph theory, triangular prism
-/

public section

open SimpleGraph Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Diamond-Free Triangle Neighborhood Lemmas -/

section TriangleNeighborhood

/-- Every triangle-free simple graph is `diamondGraph`-free. -/
theorem CliqueFree.free_diamondGraph {V : Type*} {G : SimpleGraph V} (hcf : G.CliqueFree 3) :
    diamondGraph.Free G := fun ⟨f⟩ ↦ by
  classical
  refine hcf {f 0, f 1, f 2} (is3Clique_triple_iff.mpr ⟨?_, ?_, ?_⟩)
  · exact f.toHom.map_adj (by decide : diamondGraph.Adj 0 1)
  · exact f.toHom.map_adj (by decide : diamondGraph.Adj 0 2)
  · exact f.toHom.map_adj (by decide : diamondGraph.Adj 1 2)

/-- In a `diamondGraph`-free graph, a vertex outside a triangle `{a, b, c}` cannot be adjacent to
both `a` and `b`. -/
theorem Free.not_adj_and_adj_triangle {V : Type*} {G : SimpleGraph V}
    (hfree : diamondGraph.Free G) {a b c v : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hv : v ∉ ({a, b, c} : Set V)) : ¬ (G.Adj v a ∧ G.Adj v b) := by
  rintro ⟨hva, hvb⟩
  have hne : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hv
  let f : Fin 4 → V
    | 0 => c | 1 => a | 2 => b | 3 => v
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.ne, hab.ne.symm, hbc.ne, hbc.ne.symm, hac.ne, hac.ne.symm,
        hne.1, hne.1.symm, hne.2.1, hne.2.1.symm, hne.2.2, hne.2.2.symm]
  exact hfree ⟨⟨⟨f, fun {i j} hij ↦ by
    rw [diamondGraph_adj] at hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f, hab.symm, hbc.symm, hac.symm, hva.symm, hvb.symm]⟩, hinj⟩⟩

/-- In a `diamondGraph`-free graph, any vertex `v` outside a triangle `{a, b, c}` has at most one
neighbor in `{a, b, c}`. -/
theorem Free.eq_of_adj_triangle {V : Type*} {G : SimpleGraph V}
    (hfree : diamondGraph.Free G) {a b c v : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c)
    (hv : v ∉ ({a, b, c} : Set V)) :
    ∀ x ∈ ({a, b, c} : Set V), ∀ y ∈ ({a, b, c} : Set V),
      G.Adj v x → G.Adj v y → x = y := by
  intro x hx y hy hvx hvy
  have hset_acb : ({a, c, b} : Set V) = {a, b, c} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hset_bca : ({b, c, a} : Set V) = {a, b, c} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · rfl
  · exact absurd ⟨hvx, hvy⟩ (Free.not_adj_and_adj_triangle hfree hab hbc hac hv)
  · exact absurd ⟨hvx, hvy⟩
      (Free.not_adj_and_adj_triangle hfree hac hbc.symm hab (hset_acb ▸ hv))
  · exact absurd ⟨hvy, hvx⟩ (Free.not_adj_and_adj_triangle hfree hab hbc hac hv)
  · rfl
  · exact absurd ⟨hvx, hvy⟩
      (Free.not_adj_and_adj_triangle hfree hbc hac.symm hab.symm (hset_bca ▸ hv))
  · exact absurd ⟨hvy, hvx⟩
      (Free.not_adj_and_adj_triangle hfree hac hbc.symm hab (hset_acb ▸ hv))
  · exact absurd ⟨hvy, hvx⟩
      (Free.not_adj_and_adj_triangle hfree hbc hac.symm hab.symm (hset_bca ▸ hv))
  · rfl

/-- Deleting a triangle `{a, b, c}` from a finite `diamondGraph`-free graph on `V` removes at most
`Fintype.card V` edges. -/
theorem card_edgeFinset_le_induce_compl_triangle_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : diamondGraph.Free G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    #G.edgeFinset ≤ #(G.induce ({a, b, c} : Set V)ᶜ).edgeFinset + Fintype.card V := by
  classical
  let T : Finset V := {a, b, c}
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ Tᶜ
  let E_T : Finset (Sym2 V) := {s(a, b), s(b, c), s(a, c)}
  let E_cross : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e ↦ ∃ v ∈ Tᶜ, ∃ x ∈ T, e = s(v, x)
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac.ne]
  have hV_ge : 3 ≤ Fintype.card V := hT_card ▸ T.card_le_univ
  have hE_in : E_in.card = #(G.induce ({a, b, c} : Set V)ᶜ).edgeFinset := by
    have hcoe : ∀ z : V, z ∈ (↑(Tᶜ) : Set V) ↔ z ∈ ({a, b, c} : Set V)ᶜ := fun z ↦ by
      simp [T]; tauto
    have hiso : G.induce (↑(Tᶜ) : Set V) ≃g G.induce ({a, b, c} : Set V)ᶜ :=
      { toFun := fun x ↦ ⟨x.1, (hcoe x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hcoe x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [← hiso.card_edgeFinset_eq]
    exact G.card_filter_edgeFinset_toFinset_subset Tᶜ
  have hE_T : E_T.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hE_cross : E_cross.card ≤ Fintype.card V - 3 := by
    let P : Finset V := Tᶜ.filter fun v ↦ ∃ x ∈ T, G.Adj v x
    let g : V → Sym2 V := fun v ↦
      if h : ∃ x ∈ T, G.Adj v x then s(v, Classical.choose h) else s(v, v)
    have hsub : E_cross ⊆ P.image g := by
      intro e he
      obtain ⟨heG, v, hvT, x, hxT, rfl⟩ := Finset.mem_filter.mp he
      have hadj : G.Adj v x := (G.mem_edgeFinset.mp heG : G.Adj v x)
      have hvP : v ∈ P := Finset.mem_filter.mpr ⟨hvT, x, hxT, hadj⟩
      have hex : ∃ y ∈ T, G.Adj v y := ⟨x, hxT, hadj⟩
      have hy_mem : Classical.choose hex ∈ T := (Classical.choose_spec hex).1
      have hy_adj : G.Adj v (Classical.choose hex) := (Classical.choose_spec hex).2
      have hv_not : v ∉ ({a, b, c} : Set V) := by simpa [T] using hvT
      have hxy : Classical.choose hex = x := Free.eq_of_adj_triangle hfree hab hbc hac hv_not
        (Classical.choose hex) (by simpa [T] using hy_mem) x (by simpa [T] using hxT) hy_adj hadj
      refine Finset.mem_image.mpr ⟨v, hvP, ?_⟩
      simp only [g, hex, ↓reduceDIte, hxy]
    have hP_le : P.card ≤ Fintype.card V - 3 := by
      calc P.card ≤ (Tᶜ).card := Finset.card_filter_le _ _
        _ = Fintype.card V - 3 := by rw [Finset.card_compl, hT_card]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hP_le)
  have hcover : G.edgeFinset ⊆ E_in ∪ (E_T ∪ E_cross) := by
    intro e he
    induction e using Sym2.ind with | _ u w =>
    have huw : G.Adj u w := G.mem_edgeFinset.mp he
    by_cases hu : u ∈ T <;> by_cases hw : w ∈ T
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      simp only [T, E_T, Finset.mem_insert, Finset.mem_singleton] at hu hw ⊢
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
        first | exact absurd rfl huw.ne | simp [Sym2.eq_swap]
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, w, Finset.mem_compl.mpr hw, u, hu, Sym2.eq_swap⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, u, Finset.mem_compl.mpr hu, w, hw, rfl⟩))
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, ?_⟩)
      intro z hz
      simp only [Sym2.mem_toFinset, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_compl.mpr hu
      · exact Finset.mem_compl.mpr hw
  have hle := (Finset.card_le_card hcover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega

end TriangleNeighborhood

/-! ### 2. Small-Order `K₄⁻`-Free Bounds (`4 ≤ n ≤ 6`) -/

section SmallOrders

private lemma card_compl_triangle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    Fintype.card (({a, b, c} : Set V)ᶜ : Set V) = Fintype.card V - 3 := by
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc.ne]
    · simp [hab.ne, hac.ne]
  have hcoe : ∀ z : V, z ∈ ({a, b, c} : Set V) ↔ z ∈ ({a, b, c} : Finset V) := fun _ ↦ by simp
  have hT_card : Fintype.card ({a, b, c} : Set V) = 3 := by
    rw [← hcard, ← Fintype.card_coe ({a, b, c} : Finset V)]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, (hcoe x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hcoe x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Fintype.card_compl_set, hT_card]

private lemma exists_triangle_compl_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : diamondGraph.Free G)
    (hcf : ¬ G.CliqueFree 3) :
    ∃ a b c : V,
      Fintype.card (({a, b, c} : Set V)ᶜ : Set V) = Fintype.card V - 3 ∧
      diamondGraph.Free (G.induce ({a, b, c} : Set V)ᶜ) ∧
      #G.edgeFinset ≤ #(G.induce ({a, b, c} : Set V)ᶜ).edgeFinset + Fintype.card V := by
  classical
  obtain ⟨t, ht⟩ := not_forall_not.mp hcf
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp ht
  refine ⟨a, b, c, card_compl_triangle hab hbc hac, ?_,
    card_edgeFinset_le_induce_compl_triangle_add hfree hab hbc hac⟩
  exact fun ⟨f⟩ ↦ hfree ⟨(Copy.induce G ({a, b, c} : Set V)ᶜ).comp f⟩

/-- Every `diamondGraph`-free finite simple graph on `4 ≤ |V| ≤ 6` vertices has at most
`⌊|V|² / 4⌋` edges. -/
theorem card_edgeFinset_le_of_free_diamondGraph_of_four_le_le_six
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : 4 ≤ Fintype.card V) (h6 : Fintype.card V ≤ 6) (hfree : diamondGraph.Free G) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  classical
  by_cases hcf : G.CliqueFree 3
  · exact mantel_card_edgeFinset_le G hcf
  · obtain ⟨a, b, c, hS_card, _, hdel⟩ := exists_triangle_compl_le hfree hcf
    have hcomp := (G.induce ({a, b, c} : Set V)ᶜ).card_edgeFinset_le_card_choose_two
    rw [hS_card] at hcomp
    have hbound : (Fintype.card V - 3).choose 2 + Fintype.card V ≤ Fintype.card V ^ 2 / 4 := by
      rcases (by omega : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6) with
        hn | hn | hn <;> rw [hn] <;> decide
    omega

end SmallOrders

/-! ### 3. Dirac–Erdős Theorem (`n ≥ 7`) -/

section DiracErdos

private lemma triangle_delete_edge_lt_quarter_sq {n q : ℕ} (h7 : 7 ≤ n)
    (hq : q ≤ (n - 3) ^ 2 / 4) : q + n < n ^ 2 / 4 := by
  have h4q : 4 * q ≤ (n - 3) ^ 2 := (Nat.mul_le_mul_left 4 hq).trans (Nat.mul_div_le _ 4)
  have hsq : ((n - 3 : ℕ) : ℤ) ^ 2 = ((n : ℤ) - 3) ^ 2 := by
    have h3 : 3 ≤ n := by omega
    push_cast [h3]; ring
  have h4qn : 4 * (q + n) + 4 ≤ n ^ 2 := by
    have h4q_z : 4 * (q : ℤ) ≤ ((n : ℤ) - 3) ^ 2 := hsq ▸ by exact_mod_cast h4q
    have h7_z : (7 : ℤ) ≤ n := by exact_mod_cast h7
    exact_mod_cast (by nlinarith [h4q_z, h7_z] : 4 * ((q : ℤ) + n) + 4 ≤ (n : ℤ) ^ 2)
  omega

/-- Every `diamondGraph`-free finite simple graph on `n ≥ 4` vertices has at most `⌊n² / 4⌋`
edges. -/
theorem card_edgeFinset_le_of_free_diamondGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h4 : 4 ≤ Fintype.card V) (hfree : diamondGraph.Free G) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 / 4 := by
  classical
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases h6 : n ≤ 6
    · exact hn ▸ card_edgeFinset_le_of_free_diamondGraph_of_four_le_le_six
        (hn ▸ h4) (hn ▸ h6) hfree
    · have h7 : 7 ≤ n := by omega
      by_cases hcf : G.CliqueFree 3
      · exact hn ▸ mantel_card_edgeFinset_le G hcf
      · obtain ⟨a, b, c, hS_card, hfree', hdel⟩ := exists_triangle_compl_le hfree hcf
        have hih := ih (n - 3) (by omega) (G := G.induce ({a, b, c} : Set V)ᶜ)
          (by omega) hfree' (hS_card.trans (by rw [hn]))
        have hlt := triangle_delete_edge_lt_quarter_sq h7 hih
        omega

/-- Every `diamondGraph`-free graph on `n ≥ 7` vertices with at least `⌊n² / 4⌋` edges is
triangle-free. -/
theorem cliqueFree_three_of_free_diamondGraph_of_le_card_edgeFinset
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h7 : 7 ≤ Fintype.card V) (hfree : diamondGraph.Free G)
    (hedge : Fintype.card V ^ 2 / 4 ≤ #G.edgeFinset) :
    G.CliqueFree 3 := by
  classical
  by_contra hcf
  obtain ⟨a, b, c, hS_card, hfree', hdel⟩ := exists_triangle_compl_le hfree hcf
  have hle := card_edgeFinset_le_of_free_diamondGraph (G := G.induce ({a, b, c} : Set V)ᶜ)
    (by omega) hfree'
  rw [hS_card] at hle
  have hlt := triangle_delete_edge_lt_quarter_sq h7 hle
  omega

/-- The `2`-part Turán graph `turanGraph n 2` is isomorphic to the balanced complete bipartite graph
`completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2))`. -/
theorem turanGraph_two_iso_completeBipartiteGraph (n : ℕ) :
    Nonempty (turanGraph n 2 ≃g completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2))) := by
  refine ⟨{
    toFun := fun i ↦
      if h : i.val % 2 = 0 then Sum.inl ⟨i.val / 2, by omega⟩
      else Sum.inr ⟨i.val / 2, by omega⟩
    invFun := fun
      | Sum.inl k => ⟨2 * k.val, by omega⟩
      | Sum.inr k => ⟨2 * k.val + 1, by omega⟩
    left_inv := fun i ↦ by dsimp only; split_ifs <;> exact Fin.ext (by dsimp only; omega)
    right_inv := fun x ↦ by
      cases x with
      | inl k =>
        simp only [show (2 * k.val) % 2 = 0 by omega, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by dsimp only; omega))
      | inr k =>
        simp only [show ¬ ((2 * k.val + 1) % 2 = 0) by omega, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by dsimp only; omega))
    map_rel_iff' := by
      intro u v
      simp only [Equiv.coe_fn_mk, turanGraph_adj, completeBipartiteGraph_adj]
      by_cases hu : u.val % 2 = 0 <;> by_cases hv : v.val % 2 = 0
      · simp only [hu, hv, ↓reduceDIte, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
          and_false, and_true, or_self, ne_self_iff_false]
      · simp only [hu, hv, ↓reduceDIte, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
          Sum.isRight_inr, Bool.false_eq_true, and_self, or_false, true_iff]
        omega
      · simp only [hu, hv, ↓reduceDIte, Sum.isLeft_inr, Sum.isLeft_inl, Sum.isRight_inr,
          Sum.isRight_inl, Bool.false_eq_true, and_self, false_or, true_iff]
        omega
      · simp only [hu, hv, ↓reduceDIte, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
          and_false, and_true, or_self, false_iff]
        omega
  }⟩

/-- **Dirac–Erdős uniqueness theorem (Turán graph form).** Every `diamondGraph`-free graph on
`n ≥ 7` vertices with `⌊n² / 4⌋` edges is isomorphic to `turanGraph n 2`. -/
theorem nonempty_iso_turanGraph_two_of_free_diamondGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h7 : 7 ≤ Fintype.card V) (hfree : diamondGraph.Free G)
    (hedge : #G.edgeFinset = Fintype.card V ^ 2 / 4) :
    Nonempty (G ≃g turanGraph (Fintype.card V) 2) := by
  have hcf := cliqueFree_three_of_free_diamondGraph_of_le_card_edgeFinset h7 hfree hedge.ge
  have hmax : G.IsTuranMaximal 2 :=
    ⟨hcf, fun H _ hcfH ↦ hcfH.card_edgeFinset_le.trans (by rw [turanNumber_two, hedge])⟩
  exact hmax.nonempty_iso_turanGraph

/-- **Dirac–Erdős uniqueness theorem (complete bipartite form).** Every `diamondGraph`-free graph
on `n ≥ 7` vertices with `⌊n² / 4⌋` edges is isomorphic to
`completeBipartiteGraph (Fin ((n + 1) / 2)) (Fin (n / 2))`. -/
theorem nonempty_iso_completeBipartiteGraph_of_free_diamondGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h7 : 7 ≤ Fintype.card V) (hfree : diamondGraph.Free G)
    (hedge : #G.edgeFinset = Fintype.card V ^ 2 / 4) :
    Nonempty (G ≃g completeBipartiteGraph (Fin ((Fintype.card V + 1) / 2))
      (Fin (Fintype.card V / 2))) :=
  let ⟨e₁⟩ := nonempty_iso_turanGraph_two_of_free_diamondGraph h7 hfree hedge
  let ⟨e₂⟩ := turanGraph_two_iso_completeBipartiteGraph (Fintype.card V)
  ⟨e₁.trans e₂⟩

/-- Every `2`-part Turán graph `turanGraph n 2` is `diamondGraph`-free. -/
theorem diamondGraph_free_turanGraph_two (n : ℕ) : diamondGraph.Free (turanGraph n 2) :=
  CliqueFree.free_diamondGraph (turanGraph_cliqueFree (n := n) (by omega : 0 < 2))

/-- Every `2`-part Turán graph `turanGraph n 2` has `⌊n² / 4⌋` edges. -/
theorem card_edgeFinset_turanGraph_two (n : ℕ) : #(turanGraph n 2).edgeFinset = n ^ 2 / 4 :=
  turanNumber_two

end DiracErdos

/-! ### 4. Sharpness Witnesses -/

section Sharpness

/-- The complete triangle `(⊤ : SimpleGraph (Fin 3))` is `diamondGraph`-free. -/
theorem diamondGraph_free_top_fin_three : diamondGraph.Free (⊤ : SimpleGraph (Fin 3)) :=
  fun ⟨f⟩ ↦ by
    have hcard := Fintype.card_le_of_injective f f.injective
    norm_num at hcard

/-- `(⊤ : SimpleGraph (Fin 3))` has `3` edges. -/
theorem card_edgeFinset_top_fin_three : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide

/-- At `n = 3`, `(⊤ : SimpleGraph (Fin 3))` has `3 > ⌊3² / 4⌋` edges, showing sharpness of the
`4 ≤ Fintype.card V` threshold in `PaperLib.SimpleGraph.card_edgeFinset_le_of_free_diamondGraph`. -/
theorem lt_card_edgeFinset_top_fin_three :
    Fintype.card (Fin 3) ^ 2 / 4 < #(⊤ : SimpleGraph (Fin 3)).edgeFinset := by decide

/-- The triangular prism graph on `Fin 6`: two vertex-disjoint triangles `{0, 1, 2}` and
`{3, 4, 5}` joined by the matching `{0-3, 1-4, 2-5}`. -/
@[expose]
def triangularPrismGraph : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    (u.val < 3 ∧ v.val < 3 ∨ 3 ≤ u.val ∧ 3 ≤ v.val ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.triangularPrismGraph`. -/
instance instDecidableRelTriangularPrismGraph : DecidableRel triangularPrismGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧
    (u.val < 3 ∧ v.val < 3 ∨ 3 ≤ u.val ∧ 3 ≤ v.val ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val)))

/-- Adjacency characterization of `PaperLib.SimpleGraph.triangularPrismGraph`. -/
@[simp, grind =]
theorem triangularPrismGraph_adj {u v : Fin 6} :
    triangularPrismGraph.Adj u v ↔ u ≠ v ∧
      (u.val < 3 ∧ v.val < 3 ∨ 3 ≤ u.val ∧ 3 ≤ v.val ∨ u.val + 3 = v.val ∨ v.val + 3 = u.val) :=
  Iff.rfl

/-- `triangularPrismGraph` is `diamondGraph`-free. -/
theorem diamondGraph_free_triangularPrismGraph :
    diamondGraph.Free triangularPrismGraph := fun ⟨f⟩ ↦ by
  have h12 : triangularPrismGraph.Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : diamondGraph.Adj 1 2)
  have h01 : triangularPrismGraph.Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : diamondGraph.Adj 0 1)
  have h02 : triangularPrismGraph.Adj (f 0) (f 2) :=
    f.toHom.map_adj (by decide : diamondGraph.Adj 0 2)
  have h31 : triangularPrismGraph.Adj (f 3) (f 1) :=
    f.toHom.map_adj (by decide : diamondGraph.Adj 3 1)
  have h32 : triangularPrismGraph.Adj (f 3) (f 2) :=
    f.toHom.map_adj (by decide : diamondGraph.Adj 3 2)
  have h03 : (f 0).val ≠ (f 3).val := Fin.val_ne_of_ne (f.injective.ne (by decide))
  rw [triangularPrismGraph_adj, ne_eq, Fin.ext_iff] at h12 h01 h02 h31 h32
  omega

/-- `triangularPrismGraph` has `9 = ⌊6² / 4⌋` edges. -/
theorem card_edgeFinset_triangularPrismGraph : #triangularPrismGraph.edgeFinset = 9 := by decide

/-- `triangularPrismGraph` contains the triangle `{0, 1, 2}` and is not triangle-free. -/
theorem not_cliqueFree_three_triangularPrismGraph : ¬ triangularPrismGraph.CliqueFree 3 :=
  fun hcf ↦ hcf {0, 1, 2} (is3Clique_triple_iff.mpr ⟨by decide, by decide, by decide⟩)

/-- `triangularPrismGraph` is not bipartite. -/
theorem not_isBipartite_triangularPrismGraph : ¬ triangularPrismGraph.IsBipartite := by
  rintro ⟨c⟩
  have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
  omega

/-- `triangularPrismGraph` is not isomorphic to `turanGraph 6 2`, showing sharpness of the
`7 ≤ Fintype.card V` threshold in
`PaperLib.SimpleGraph.nonempty_iso_turanGraph_two_of_free_diamondGraph`. -/
theorem not_nonempty_iso_turanGraph_triangularPrismGraph :
    ¬ Nonempty (triangularPrismGraph ≃g turanGraph 6 2) := by
  rintro ⟨e⟩
  apply not_isBipartite_triangularPrismGraph
  exact ⟨Coloring.mk (fun v ↦ ⟨(e v).val % 2, Nat.mod_lt _ (by omega)⟩) fun {u v} huv ↦ by
    have hadj : (turanGraph 6 2).Adj (e u) (e v) := e.map_adj_iff.mpr huv
    rw [turanGraph_adj] at hadj
    exact Fin.ne_of_val_ne hadj⟩

end Sharpness

end PaperLib.SimpleGraph

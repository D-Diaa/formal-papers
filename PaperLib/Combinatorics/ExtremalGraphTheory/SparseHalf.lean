/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.NormNum

/-!
# Erdős' Sparse Half and Bipartite Edit Distance Conjectures

This module formalizes two classical open conjectures of Paul Erdős on triangle-free finite simple
graphs on top of `Mathlib.Combinatorics.SimpleGraph.Clique` and
`PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance`:

1. **Erdős' Sparse Half Conjecture (`SimpleGraph.ErdosSparseHalfConjecture`)**: every `n`-vertex
   triangle-free graph contains a vertex subset `S` of size `⌊n / 2⌋` (`n / 2`) spanning at most
   `n ^ 2 / 50` edges.
2. **Erdős' Bipartite Edit Distance Conjecture (`SimpleGraph.ErdosBipartiteEditConjecture`)**:
   every `n`-vertex triangle-free graph has bipartite edit distance `bipartiteDist G ≤ n ^ 2 / 25`
   (equivalently, is `⌊n ^ 2 / 25⌋₊`-close to bipartite).

For both conjectures we provide definitional/logical unfolding lemmas, universe-polymorphic
equivalences across arbitrary finite vertex types `{V : Type u}`, concrete non-vacuity and
sharpness checks on `cycleGraph 5`, and unconditional proofs for small vertex counts (`n ≤ 5` for
the sparse half conjecture and `n ≤ 4` for the bipartite edit distance conjecture).

## Main declarations

- `SimpleGraph.ErdosSparseHalfConjecture`, `SimpleGraph.erdosSparseHalfConjecture_def`,
  `SimpleGraph.erdosSparseHalfConjecture_iff`,
  `SimpleGraph.erdosSparseHalfConjecture_iff_forall_fintype`,
  `SimpleGraph.ErdosSparseHalfConjecture.exists_card_edgeFinset_induce_le`.
- `SimpleGraph.ErdosBipartiteEditConjecture`, `SimpleGraph.erdosBipartiteEditConjecture_def`,
  `SimpleGraph.erdosBipartiteEditConjecture_iff`,
  `SimpleGraph.erdosBipartiteEditConjecture_iff_forall_fintype`,
  `SimpleGraph.ErdosBipartiteEditConjecture.bipartiteDist_le`,
  `SimpleGraph.ErdosBipartiteEditConjecture.isCloseToBipartite`.
- Unconditional base cases and sharpness: `SimpleGraph.exists_indepSet_card_div_two_of_le_five`,
  `SimpleGraph.sparseHalf_of_card_le_five`,
  `SimpleGraph.isBipartite_of_cliqueFree_three_of_le_four`,
  `SimpleGraph.bipartiteEdit_of_card_le_four`, `SimpleGraph.bipartiteDist_cycleGraph_five`,
  `SimpleGraph.bipartiteDist_cycleGraph_five_eq_div_25`.
-/

public section

open Finset

namespace SimpleGraph

private def isoComapEquiv {V W : Type*} (G : SimpleGraph V) (e : V ≃ W) :
    G ≃g G.comap e.symm.toEmbedding where
  toEquiv := e
  map_rel_iff' := by simp

private lemma card_edgeFinset_congr_fintype {V : Type*} (G : SimpleGraph V)
    (h1 h2 : Fintype G.edgeSet) :
    (@edgeFinset V G h1).card = (@edgeFinset V G h2).card := by
  rw [Subsingleton.elim h1 h2]

private lemma bipartiteDist_congr {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r1 r2 : DecidableRel G.Adj) :
    @bipartiteDist V _ _ G r1 = @bipartiteDist V _ _ G r2 := by
  have hr : r1 = r2 := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hr; rfl

private lemma card_edgeFinset_induce_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Finset V)
    [Fintype (G.induce (S : Set V)).edgeSet]
    [Fintype (H.induce ((S.map e.toEquiv.toEmbedding) : Set W)).edgeSet] :
    (H.induce ((S.map e.toEquiv.toEmbedding) : Set W)).edgeFinset.card =
      (G.induce (S : Set V)).edgeFinset.card := by
  let eS : (S : Set V) ≃ (S.map e.toEquiv.toEmbedding : Set W) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        rcases Finset.mem_map.mp hw with ⟨v, hv, hvw⟩
        simpa [← hvw] using hv⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }
  let isoS : G.induce (S : Set V) ≃g H.induce ((S.map e.toEquiv.toEmbedding) : Set W) :=
    { toEquiv := eS
      map_rel_iff' := fun {a b} ↦ e.map_rel_iff }
  refine Finset.card_bij
    (fun x _ ↦ Sym2.map isoS.symm x)
    (fun x hx ↦ by
      induction x using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at hx ⊢
      exact (isoS.symm.map_rel_iff).mpr hx)
    (fun x _ y _ h ↦ Sym2.map.injective isoS.symm.injective h)
    (fun y hy ↦ by
      induction y using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset] at hy
      refine ⟨s(isoS u, isoS v), ?_, ?_⟩
      · rw [mem_edgeFinset]
        exact (isoS.map_rel_iff).mpr hy
      · simp)

private lemma bipartiteDist_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    {rG : DecidableRel G.Adj} {rH : DecidableRel H.Adj} (e : G ≃g H) :
    @bipartiteDist V _ _ G rG = @bipartiteDist W _ _ H rH := by
  refine le_antisymm ?_ ?_
  · rw [← G.isCloseToBipartite_iff_bipartiteDist_le H.bipartiteDist]
    obtain ⟨s, hs, ⟨c⟩⟩ := H.isCloseToBipartite_bipartiteDist
    let f : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
    refine ⟨s.map f, (Finset.card_map f).symm ▸ hs, ⟨c.comp ⟨e, ?_⟩⟩⟩
    intro u v huv
    rw [deleteEdges_adj] at huv ⊢
    refine ⟨e.map_rel_iff.mpr huv.1, fun hmem ↦ huv.2 ?_⟩
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨s(e u, e v), Finset.mem_coe.mp hmem, by simp [f]⟩
  · rw [← H.isCloseToBipartite_iff_bipartiteDist_le G.bipartiteDist]
    obtain ⟨s, hs, ⟨c⟩⟩ := G.isCloseToBipartite_bipartiteDist
    let f : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
    refine ⟨s.map f, (Finset.card_map f).symm ▸ hs, ⟨c.comp ⟨e.symm, ?_⟩⟩⟩
    intro u v huv
    rw [deleteEdges_adj] at huv ⊢
    refine ⟨e.symm.map_rel_iff.mpr huv.1, fun hmem ↦ huv.2 ?_⟩
    rw [Finset.mem_coe, Finset.mem_map]
    exact ⟨s(e.symm u, e.symm v), Finset.mem_coe.mp hmem, by simp [f]⟩

private lemma cliqueFree_three_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.CliqueFree 3) : H.CliqueFree 3 := by
  intro t ht
  refine hG (t.map e.symm.toEquiv.toEmbedding) ⟨fun x hx y hy hxy ↦ ?_, by simp [ht.2]⟩
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact e.symm.map_rel_iff.mpr (ht.1 ha hb (fun hab ↦ hxy (congrArg e.symm hab)))

/-! ### 1. Erdős' Sparse Half Conjecture -/

section SparseHalfConjecture

/-- **Erdős' Sparse Half Conjecture (1975)**: every `n`-vertex triangle-free simple graph
contains a subset `S` of `⌊n / 2⌋` (`n / 2`) vertices whose induced subgraph spans at most
`n ^ 2 / 50` edges.

Reference: P. Erdős, "Problems and results on finite and infinite graphs", in
*Recent Advances in Graph Theory* (Proc. Second Czechoslovak Sympos., Prague, 1974),
Academia, Prague (1975), 183–192; see also A. A. Razborov (2022), "On the Sparse Half Conjecture".
-/
def ErdosSparseHalfConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    ∃ S : Finset (Fin n), S.card = n / 2 ∧
      by
        classical
        exact ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 50

/-- Definitional unfolding of `SimpleGraph.ErdosSparseHalfConjecture`. -/
theorem erdosSparseHalfConjecture_def :
    ErdosSparseHalfConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
        ∃ S : Finset (Fin n), S.card = n / 2 ∧
          by
            classical
            exact ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 50) := by
  unfold ErdosSparseHalfConjecture
  rfl

/-- Logical unfolding characterization of `SimpleGraph.ErdosSparseHalfConjecture`. -/
@[simp, grind =]
theorem erdosSparseHalfConjecture_iff :
    ErdosSparseHalfConjecture ↔
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
        ∃ S : Finset (Fin n), S.card = n / 2 ∧
          by
            classical
            exact ((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 / 50) := by
  unfold ErdosSparseHalfConjecture
  exact Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.ErdosSparseHalfConjecture` across all
finite vertex types `{V : Type u} [Fintype V] [DecidableEq V]`. -/
theorem erdosSparseHalfConjecture_iff_forall_fintype.{u} :
    ErdosSparseHalfConjecture ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 →
          ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
            ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  rw [erdosSparseHalfConjecture_iff]
  refine ⟨fun h {V} _ _ G _ hG ↦ ?_, fun h n G hG ↦ ?_⟩
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm.toEmbedding := isoComapEquiv G e
    have hcf : (G.comap e.symm.toEmbedding).CliqueFree 3 := cliqueFree_three_of_iso iso hG
    obtain ⟨S, hScard, hSedges⟩ := h (Fintype.card V) (G.comap e.symm.toEmbedding) hcf
    refine ⟨S.map iso.symm.toEquiv.toEmbedding, by simpa using hScard, ?_⟩
    refine le_trans (le_of_eq ?_) hSedges
    exact_mod_cast (card_edgeFinset_induce_iso iso.symm S).trans
      (card_edgeFinset_congr_fintype _ _ _)
  · classical
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.{u, 0}.symm
    let iso : G ≃g G.comap e.symm.toEmbedding := isoComapEquiv G e
    have hcf : (G.comap e.symm.toEmbedding).CliqueFree 3 := cliqueFree_three_of_iso iso hG
    obtain ⟨S, hScard, hSedges⟩ := h (G.comap e.symm.toEmbedding) hcf
    refine ⟨S.map iso.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · simpa [Fintype.card_ulift, Fintype.card_fin] using hScard
    · have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
      rw [hcard] at hSedges
      refine le_trans (le_of_eq ?_) hSedges
      exact_mod_cast (card_edgeFinset_induce_iso iso.symm S).trans
        (card_edgeFinset_congr_fintype _ _ _)

/-- Extraction form of `SimpleGraph.ErdosSparseHalfConjecture` on any finite vertex type
`{V : Type*}`. -/
theorem ErdosSparseHalfConjecture.exists_card_edgeFinset_induce_le {V : Type*} [Fintype V]
    (hSH : ErdosSparseHalfConjecture) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  classical
  exact erdosSparseHalfConjecture_iff_forall_fintype.mp hSH G hG

end SparseHalfConjecture

/-! ### 2. Erdős' Bipartite Edit Distance Conjecture -/

section BipartiteEditConjecture

/-- **Erdős' Bipartite Edit Distance Conjecture (1975)**: every `n`-vertex triangle-free simple
graph can be made bipartite by deleting at most `n ^ 2 / 25` edges, i.e.,
`G.bipartiteDist ≤ n ^ 2 / 25`.

Reference: P. Erdős, "Problems and results on finite and infinite graphs", in
*Recent Advances in Graph Theory* (Proc. Second Czechoslovak Sympos., Prague, 1974),
Academia, Prague (1975), 183–192.
-/
def ErdosBipartiteEditConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
    by
      classical
      exact (G.bipartiteDist : ℝ) ≤ (n : ℝ) ^ 2 / 25

/-- Definitional unfolding of `SimpleGraph.ErdosBipartiteEditConjecture`. -/
theorem erdosBipartiteEditConjecture_def :
    ErdosBipartiteEditConjecture =
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
        by
          classical
          exact (G.bipartiteDist : ℝ) ≤ (n : ℝ) ^ 2 / 25) := by
  unfold ErdosBipartiteEditConjecture
  rfl

/-- Logical unfolding characterization of `SimpleGraph.ErdosBipartiteEditConjecture`. -/
@[simp, grind =]
theorem erdosBipartiteEditConjecture_iff :
    ErdosBipartiteEditConjecture ↔
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 →
        by
          classical
          exact (G.bipartiteDist : ℝ) ≤ (n : ℝ) ^ 2 / 25) := by
  unfold ErdosBipartiteEditConjecture
  exact Iff.rfl

/-- Universe-polymorphic equivalence for `SimpleGraph.ErdosBipartiteEditConjecture` across all
finite vertex types `{V : Type u} [Fintype V] [DecidableEq V]`. -/
theorem erdosBipartiteEditConjecture_iff_forall_fintype.{u} :
    ErdosBipartiteEditConjecture ↔
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → (G.bipartiteDist : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  rw [erdosBipartiteEditConjecture_iff]
  refine ⟨fun h {V} _ _ G _ hG ↦ ?_, fun h n G hG ↦ ?_⟩
  · classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G ≃g G.comap e.symm.toEmbedding := isoComapEquiv G e
    have hcf : (G.comap e.symm.toEmbedding).CliqueFree 3 := cliqueFree_three_of_iso iso hG
    have hbd := h (Fintype.card V) (G.comap e.symm.toEmbedding) hcf
    refine le_trans (le_of_eq ?_) hbd
    exact_mod_cast bipartiteDist_eq_of_iso iso
  · classical
    let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.{u, 0}.symm
    let iso : G ≃g G.comap e.symm.toEmbedding := isoComapEquiv G e
    have hcf : (G.comap e.symm.toEmbedding).CliqueFree 3 := cliqueFree_three_of_iso iso hG
    have hbd := h (G.comap e.symm.toEmbedding) hcf
    have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    rw [hcard] at hbd
    refine le_trans (le_of_eq ?_) hbd
    exact_mod_cast bipartiteDist_eq_of_iso iso

/-- Bipartite edit distance bound from `SimpleGraph.ErdosBipartiteEditConjecture` on any finite
vertex type `{V : Type*}`. -/
theorem ErdosBipartiteEditConjecture.bipartiteDist_le {V : Type*} [Fintype V] [DecidableEq V]
    (hBE : ErdosBipartiteEditConjecture) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) :
    (G.bipartiteDist : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 :=
  erdosBipartiteEditConjecture_iff_forall_fintype.mp hBE G hG

/-- Closeness-to-bipartite form of `SimpleGraph.ErdosBipartiteEditConjecture`. -/
theorem ErdosBipartiteEditConjecture.isCloseToBipartite {V : Type*} [Fintype V]
    (hBE : ErdosBipartiteEditConjecture) (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    G.IsCloseToBipartite ⌊(Fintype.card V : ℝ) ^ 2 / 25⌋₊ := by
  classical
  rw [G.isCloseToBipartite_iff_bipartiteDist_le]
  exact Nat.le_floor (hBE.bipartiteDist_le G hG)

end BipartiteEditConjecture

/-! ### 3. Unconditional Base Cases and Sharpness on `C_5` -/

section BaseCasesAndSharpness

private lemma card_induce_empty_of_indepSet {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (G.induce (S : Set V)).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.ind with | _ u v =>
  rw [mem_edgeFinset] at he
  exact hS u.2 v.2 (Subtype.coe_ne_coe.mpr ((G.induce (S : Set V)).ne_of_adj he)) he

/-- Every triangle-free finite simple graph on `n ≤ 5` vertices contains an independent set of size
`n / 2`. -/
theorem exists_indepSet_card_div_two_of_le_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hcard : Fintype.card V ≤ 5) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧ G.IsIndepSet (S : Set V) := by
  classical
  by_cases h4 : Fintype.card V / 2 ≤ 1
  · by_cases h0 : Fintype.card V / 2 = 0
    · exact ⟨∅, by simp [h0], by simp⟩
    · have h1 : Fintype.card V / 2 = 1 := by omega
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      exact ⟨{v}, by simp [h1], by simp [IsIndepSet]⟩
  · have h2 : Fintype.card V / 2 = 2 := by omega
    have h4le : 4 ≤ Fintype.card V := by omega
    by_cases hcompl : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v
    · obtain ⟨u, v, huv, hnadj⟩ := hcompl
      refine ⟨{u, v}, by simp [Finset.card_pair huv, h2], fun a ha b hb hab hbadj ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hnadj hbadj
      · exact hnadj hbadj.symm
      · exact hab rfl
    · push Not at hcompl
      obtain ⟨s, -, hscard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
        (by rw [Finset.card_univ]; omega : 3 ≤ (Finset.univ : Finset V).card)
      exfalso
      exact hG s ⟨fun x _ y _ hxy ↦ hcompl x y hxy, hscard⟩

/-- Unconditional verification of Erdős' Sparse Half Conjecture for all triangle-free graphs on at
most `5` vertices. -/
theorem sparseHalf_of_card_le_five {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hcard : Fintype.card V ≤ 5) :
    ∃ S : Finset V, S.card = Fintype.card V / 2 ∧
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 50 := by
  obtain ⟨S, hScard, hSindep⟩ := exists_indepSet_card_div_two_of_le_five G hG hcard
  refine ⟨S, hScard, ?_⟩
  rw [card_induce_empty_of_indepSet hSindep, Nat.cast_zero]
  positivity

/-- Every triangle-free finite simple graph on at most `4` vertices is bipartite. -/
theorem isBipartite_of_cliqueFree_three_of_le_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (hcard : Fintype.card V ≤ 4) :
    G.IsBipartite := by
  classical
  let indepSets : Finset (Finset V) :=
    (Finset.univ : Finset V).powerset.filter fun S ↦ G.IsIndepSet (S : Set V)
  have hne_ind : indepSets.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image indepSets Finset.card hne_ind
  have hS_ind : G.IsIndepSet (S : Set V) := (Finset.mem_filter.mp hS_mem).2
  by_cases hSc_ind : G.IsIndepSet ((Sᶜ : Finset V) : Set V)
  · refine IsBipartiteWith.isBipartite (s := (S : Set V)) (t := ((Sᶜ : Finset V) : Set V))
      ⟨Finset.disjoint_coe.mpr disjoint_compl_right, fun u v huv ↦ ?_⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · exact absurd huv (hS_ind hu hv huv.ne)
    · exact Or.inl ⟨hu, Finset.mem_compl.mpr hv⟩
    · exact Or.inr ⟨Finset.mem_compl.mpr hu, hv⟩
    · exact absurd huv (hSc_ind (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr hv) huv.ne)
  · obtain ⟨c, hc_not, d, hd_not, hcd_ne, hcd_adj⟩ := by
      simpa [IsIndepSet, Set.Pairwise] using hSc_ind
    have hc_compl : c ∈ Sᶜ := Finset.mem_compl.mpr hc_not
    have hd_compl : d ∈ Sᶜ := Finset.mem_compl.mpr hd_not
    have h2_compl : 2 ≤ Sᶜ.card := by
      have hsub : ({c, d} : Finset V) ⊆ Sᶜ := Finset.insert_subset_iff.mpr ⟨hc_compl,
        Finset.singleton_subset_iff.mpr hd_compl⟩
      simpa [Finset.card_pair hcd_ne] using Finset.card_le_card hsub
    have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
    have hnot_max : ∀ {x : V}, x ∉ S → ¬ G.IsIndepSet ((insert x S : Finset V) : Set V) := by
      intro x hx hind
      have hmem : insert x S ∈ indepSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hind⟩
      have hle := hS_max (insert x S) hmem
      rw [Finset.card_insert_of_notMem hx] at hle
      omega
    have hhas_nbr : ∀ {x : V}, x ∉ S → ∃ a ∈ S, G.Adj a x := by
      intro x hx
      by_contra! hno
      refine hnot_max hx fun u hu v hv huv hadj ↦ ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
      rcases hu with rfl | huS <;> rcases hv with rfl | hvS
      · exact huv rfl
      · exact hno v hvS hadj.symm
      · exact hno u huS hadj
      · exact hS_ind huS hvS huv hadj
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      have ⟨a, ha, _⟩ := hhas_nbr hc_not
      simp [hEmp] at ha
    have hcard_S : S.card = 1 ∨ S.card = 2 := by
      have hpos := hS_ne.card_pos
      omega
    rcases hcard_S with hS1 | hS2
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS1
      obtain ⟨a, ha, hac⟩ := hhas_nbr hc_not
      obtain ⟨b, hb, hbd⟩ := hhas_nbr hd_not
      rw [Finset.mem_singleton] at ha hb
      rw [ha] at hac
      rw [hb] at hbd
      have hcu_ne : u ≠ c := hac.ne
      have hdu_ne : u ≠ d := hbd.ne
      have hclq : G.IsClique ({u, c, d} : Finset V) := by
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hac
        · exact hbd
        · exact hac.symm
        · exact absurd rfl hxy
        · exact hcd_adj
        · exact hbd.symm
        · exact hcd_adj.symm
        · exact absurd rfl hxy
      have h3 : ({u, c, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
        simp [hcu_ne, hdu_ne]
      exact False.elim (hG _ ⟨hclq, h3⟩)
    · have hSc2 : Sᶜ = {c, d} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hc_compl,
          Finset.singleton_subset_iff.mpr hd_compl⟩) ?_).symm
        rw [Finset.card_pair hcd_ne]
        omega
      obtain ⟨a, haS, hac⟩ := hhas_nbr hc_not
      have hnad : ¬ G.Adj a d := fun had ↦ by
        have hclq : G.IsClique ({a, c, d} : Finset V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hac
          · exact had
          · exact hac.symm
          · exact absurd rfl hxy
          · exact hcd_adj
          · exact had.symm
          · exact hcd_adj.symm
          · exact absurd rfl hxy
        have hac_ne : a ≠ c := hac.ne
        have had_ne : a ≠ d := had.ne
        have h3 : ({a, c, d} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
          simp [hac_ne, had_ne]
        exact hG _ ⟨hclq, h3⟩
      obtain ⟨b, hbS, hbd⟩ := hhas_nbr hd_not
      have hba : b ≠ a := fun h ↦ hnad (h ▸ hbd)
      have hS_eq : S = {a, b} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨haS,
          Finset.singleton_subset_iff.mpr hbS⟩) ?_).symm
        rw [Finset.card_pair hba.symm, hS2]
      have hnbc : ¬ G.Adj b c := fun hbc ↦ by
        have hclq : G.IsClique ({b, c, d} : Finset V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
          · exact absurd rfl hxy
          · exact hbc
          · exact hbd
          · exact hbc.symm
          · exact absurd rfl hxy
          · exact hcd_adj
          · exact hbd.symm
          · exact hcd_adj.symm
          · exact absurd rfl hxy
        have hbc_ne : b ≠ c := hbc.ne
        have hbd_ne : b ≠ d := hbd.ne
        have h3 : ({b, c, d} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hcd_ne]
          simp [hbc_ne, hbd_ne]
        exact hG _ ⟨hclq, h3⟩
      refine IsBipartiteWith.isBipartite (s := ({a, d} : Set V)) (t := ({b, c} : Set V)) ⟨?_, ?_⟩
      · rw [Set.disjoint_left]
        intro x hx hy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hba rfl
        · exact hc_not haS
        · exact hd_not hbS
        · exact hcd_ne rfl
      · intro u v huv
        have hu_mem : u ∈ S ∨ u ∈ Sᶜ := by
          by_cases h : u ∈ S <;> simp [h]
        have hv_mem : v ∈ S ∨ v ∈ Sᶜ := by
          by_cases h : v ∈ S <;> simp [h]
        rw [hSc2, hS_eq] at hu_mem hv_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        rcases hu_mem with (rfl | rfl) | (rfl | rfl) <;>
          rcases hv_mem with (rfl | rfl) | (rfl | rfl)
        all_goals first
          | exact absurd huv (G.loopless.irrefl _)
          | exact absurd huv hnad
          | exact absurd huv (fun h ↦ hnad h.symm)
          | exact absurd huv hnbc
          | exact absurd huv (fun h ↦ hnbc h.symm)
          | (refine Or.inl ?_; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          | (refine Or.inr ?_; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

/-- Unconditional verification of Erdős' Bipartite Edit Distance Conjecture for all triangle-free
graphs on at most `4` vertices. -/
theorem bipartiteEdit_of_card_le_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hcard : Fintype.card V ≤ 4) :
    (G.bipartiteDist : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 := by
  have hbip : G.IsBipartite := isBipartite_of_cliqueFree_three_of_le_four G hG hcard
  rw [(G.bipartiteDist_eq_zero_iff_isBipartite).mpr hbip, Nat.cast_zero]
  positivity

/-- The `5`-cycle `cycleGraph 5` has bipartite edit distance `1`. -/
theorem bipartiteDist_cycleGraph_five : (cycleGraph 5).bipartiteDist = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← (cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 1]
    exact isCloseToBipartite_witness_pos
  · by_contra! hlt
    have h0 : (cycleGraph 5).bipartiteDist ≤ 0 := by omega
    rw [← (cycleGraph 5).isCloseToBipartite_iff_bipartiteDist_le 0] at h0
    exact isCloseToBipartite_witness_neg h0

/-- Sharpness witness for `SimpleGraph.ErdosBipartiteEditConjecture` at `n = 5`: `cycleGraph 5`
is triangle-free and attains exact equality `bipartiteDist (cycleGraph 5) = 5 ^ 2 / 25 = 1`. -/
theorem bipartiteDist_cycleGraph_five_eq_div_25 :
    (cycleGraph 5).CliqueFree 3 ∧
      ((cycleGraph 5).bipartiteDist : ℝ) = (Fintype.card (Fin 5) : ℝ) ^ 2 / 25 := by
  refine ⟨?_, ?_⟩
  · have hno : ∀ a b c : Fin 5,
        ¬ ((cycleGraph 5).Adj a b ∧ (cycleGraph 5).Adj a c ∧ (cycleGraph 5).Adj b c) := by
      decide
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    exact hno a b c ⟨hab, hac, hbc⟩
  · rw [bipartiteDist_cycleGraph_five, Fintype.card_fin]
    norm_num

end BaseCasesAndSharpness

end SimpleGraph

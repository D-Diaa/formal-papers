module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.SimpleGraph.HomeomorphicallyIrreducibleTree
import PaperLib.Combinatorics.SimpleGraph.MonogenicBipartiteBipartition

/-!
# Classification of Monogenic Factorial Bipartite Graph Classes

This module completes the Allen–Lozin–Zamaraev classification of finite colored bipartite
obstructions defining factorial monogenic bipartite classes under standard Lean axioms: combining
bi-acyclicity from `PaperLib.Combinatorics.SimpleGraph.MonogenicBipartiteBipartition` with the
structural classification of bi-acyclic colored bipartite graphs, every such obstruction `H` embeds
into `subdividedClawS123`, `bipartitePath7`, or `doubleStarFStar p q` for some `p, q ≥ 1`.

## Main results

* `PaperLib.SimpleGraph.allen_lozin_zamaraev_monogenic_factorial_proof`: complete classification of
  finite colored bipartite obstructions defining factorial monogenic bipartite classes.

## References

* P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties",
  *J. Graph Theory* **60**:3 (2009), 219–241, Theorem 2, `doi:10.1002/jgt.20355`.
* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, Theorem 1,
  `doi:10.1016/j.ejc.2017.05.008`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 3. Structural Classification of Bi-Acyclic Colored Bipartite Graphs -/

private lemma no_four_cycle_of_isAcyclic {a b : ℕ} {H : ColoredBipartiteGraph (Fin a) (Fin b)}
    (hacyc : H.toSimpleGraph.IsAcyclic) {x₁ x₂ : Fin a} {y₁ y₂ : Fin b}
    (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h11 : H.Adj x₁ y₁) (h12 : H.Adj x₁ y₂) (h21 : H.Adj x₂ y₁) (h22 : H.Adj x₂ y₂) : False := by
  have e1 : H.toSimpleGraph.Adj (Sum.inl x₁) (Sum.inr y₁) := h11
  have e2 : H.toSimpleGraph.Adj (Sum.inr y₁) (Sum.inl x₂) := h21
  have e3 : H.toSimpleGraph.Adj (Sum.inl x₂) (Sum.inr y₂) := h22
  have e4 : H.toSimpleGraph.Adj (Sum.inr y₂) (Sum.inl x₁) := h12
  let w : H.toSimpleGraph.Walk (Sum.inl x₁) (Sum.inl x₁) :=
    .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simp [hy, hx.symm]
    · simp [hx, hy]
  exact hacyc w hcyc

private lemma card_edges_eq_card_edgeFinset {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) [DecidableRel H.Adj]
    [Fintype H.toSimpleGraph.edgeSet] :
    (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card =
      H.toSimpleGraph.edgeFinset.card := by
  refine Finset.card_bij (fun p _ ↦ s(Sum.inl p.1, Sum.inr p.2))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun e he ↦ ?_)
  · rw [SimpleGraph.mem_edgeFinset]
    exact (Finset.mem_filter.mp hp).2
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  · induction e using Sym2.ind with
    | _ u v =>
      have hadj : H.toSimpleGraph.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
      rcases u with x | y <;> rcases v with x' | y'
      · cases hadj
      · exact ⟨(x, y'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      · exact ⟨(x', y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, Sym2.eq_swap⟩
      · cases hadj

private lemma card_edges_le_and_connected_of_isAcyclic {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) [DecidableRel H.Adj]
    (hab : 1 ≤ a + b) (hacyc : H.toSimpleGraph.IsAcyclic) :
    (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card + 1 ≤ a + b ∧
      ((Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card + 1 = a + b →
        H.toSimpleGraph.Connected) := by
  classical
  have hsum := hacyc.card_edgeFinset_add_card_connectedComponent'
  rw [← card_edges_eq_card_edgeFinset H, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hsum
  have : Nonempty (Fin a ⊕ Fin b) := by
    by_cases ha : 0 < a
    · exact ⟨Sum.inl ⟨0, ha⟩⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  have : Nonempty H.toSimpleGraph.ConnectedComponent :=
    ⟨H.toSimpleGraph.connectedComponentMk (Classical.arbitrary _)⟩
  have hcc_pos : 1 ≤ Nat.card H.toSimpleGraph.ConnectedComponent := Nat.card_pos
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hcc1 : Nat.card H.toSimpleGraph.ConnectedComponent = 1 := by omega
  have hsub : Subsingleton H.toSimpleGraph.ConnectedComponent :=
    (Finite.card_le_one_iff_subsingleton).mp (le_of_eq hcc1)
  refine ⟨fun u v ↦ ?_⟩
  exact SimpleGraph.ConnectedComponent.exact (hsub.elim _ _)

private lemma embed_doubleStarFStar_of_le_two {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) (ha : a ≤ 2)
    (hacyc : H.toSimpleGraph.IsAcyclic) (hacycC : H.bipCompl.toSimpleGraph.IsAcyclic) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ HasInducedBipartiteSubgraph H (doubleStarFStar p q) := by
  classical
  let p := max b 1
  have hp : 1 ≤ p := le_max_right b 1
  have hbp : b ≤ p := le_max_left b 1
  match a with
  | 0 =>
    refine ⟨p, p, hp, hp, Or.inl ⟨⟨⟨Fin.elim0, fun x ↦ x.elim0⟩,
      ⟨fun y ↦ ⟨y.1, by omega⟩, fun y₁ y₂ h ↦ Fin.ext (Fin.mk.inj h)⟩,
      fun x ↦ x.elim0⟩⟩⟩
  | 1 =>
    let fR : Fin b → Fin (p + p + 2) := fun y ↦
      if H.Adj 0 y then ⟨y.1, by omega⟩ else ⟨p + y.1, by omega⟩
    have hfR_inj : Function.Injective fR := by
      intro y₁ y₂ heq
      dsimp only [fR] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (Fin.mk.inj heq)
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · have hv := Fin.mk.inj heq; exact Fin.ext (by omega)
    refine ⟨p, p, hp, hp, Or.inl ⟨⟨⟨fun _ ↦ 0, fun x₁ x₂ _ ↦ Subsingleton.elim x₁ x₂⟩,
      ⟨fR, hfR_inj⟩, fun x y ↦ ?_⟩⟩⟩
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    rw [doubleStarFStar_adj_iff]
    dsimp only [Function.Embedding.coeFn_mk, fR]
    split_ifs with h
    · exact iff_of_true h (Or.inl ⟨rfl, Or.inl (lt_of_lt_of_le y.2 hbp)⟩)
    · refine iff_of_false h ?_
      rintro (⟨_, hlt | heq⟩ | ⟨h01, _⟩)
      · dsimp only at hlt; omega
      · dsimp only at heq; have := y.2; omega
      · cases h01
  | 2 =>
    let fR : Fin b → Fin (p + p + 2) := fun y ↦
      if H.Adj 0 y then
        if H.Adj 1 y then ⟨p + p, by omega⟩ else ⟨y.1, by omega⟩
      else
        if H.Adj 1 y then ⟨p + y.1, by omega⟩ else ⟨p + p + 1, by omega⟩
    have hfR_inj : Function.Injective fR := by
      intro y₁ y₂ heq
      by_contra hne
      dsimp only [fR] at heq
      by_cases h01 : H.Adj 0 y₁ <;> by_cases h11 : H.Adj 1 y₁ <;>
        by_cases h02 : H.Adj 0 y₂ <;> by_cases h12 : H.Adj 1 y₂ <;>
        simp only [h01, h11, h02, h12, ↓reduceIte] at heq
      · exact no_four_cycle_of_isAcyclic hacyc (by decide : (0 : Fin 2) ≠ 1) hne h01 h02 h11 h12
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · have hv := Fin.mk.inj heq; omega
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · exact hne (Fin.ext (Fin.mk.inj heq))
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · have hv := Fin.mk.inj heq; exact hne (Fin.ext (by omega))
      · have hv := Fin.mk.inj heq; have := y₁.2; omega
      · have hv := Fin.mk.inj heq; omega
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · have hv := Fin.mk.inj heq; have := y₂.2; omega
      · exact no_four_cycle_of_isAcyclic hacycC (by decide : (0 : Fin 2) ≠ 1) hne h01 h02 h11 h12
    refine ⟨p, p, hp, hp, Or.inl ⟨⟨Function.Embedding.refl _, ⟨fR, hfR_inj⟩, fun x y ↦ ?_⟩⟩⟩
    rw [doubleStarFStar_adj_iff]
    fin_cases x <;> dsimp only [Function.Embedding.refl_apply, Function.Embedding.coeFn_mk, fR]
    · split_ifs with h0 h1 h1
      · exact iff_of_true h0 (Or.inl ⟨rfl, Or.inr rfl⟩)
      · exact iff_of_true h0 (Or.inl ⟨rfl, Or.inl (lt_of_lt_of_le y.2 hbp)⟩)
      · refine iff_of_false h0 ?_
        rintro (⟨_, hlt | heq⟩ | ⟨h01, _⟩)
        · dsimp only at hlt; omega
        · dsimp only at heq; have := y.2; omega
        · cases h01
      · refine iff_of_false h0 ?_
        rintro (⟨_, hlt | heq⟩ | ⟨h01, _⟩)
        · dsimp only at hlt; omega
        · dsimp only at heq; omega
        · cases h01
    · split_ifs with h0 h1 h1
      · exact iff_of_true h1 (Or.inr ⟨rfl, Or.inr rfl⟩)
      · refine iff_of_false h1 ?_
        rintro (⟨h10, _⟩ | ⟨_, ⟨hge, _⟩ | heq⟩)
        · cases h10
        · dsimp only at hge; have := y.2; omega
        · dsimp only at heq; have := y.2; omega
      · exact iff_of_true h1 (Or.inr ⟨rfl, Or.inl ⟨Nat.le_add_right p y.1,
          by dsimp only; have := y.2; omega⟩⟩)
      · refine iff_of_false h1 ?_
        rintro (⟨h10, _⟩ | ⟨_, ⟨_, hlt⟩ | heq⟩)
        · cases h10
        · dsimp only at hlt; omega
        · dsimp only at heq; omega

private lemma hasInduced_of_swap {X₁ Y₁ X₂ Y₂ : Type*}
    {H : ColoredBipartiteGraph X₁ Y₁} {G : ColoredBipartiteGraph X₂ Y₂}
    (h : HasInducedBipartiteSubgraph H.swap G) : HasInducedBipartiteSubgraph H G := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact Or.inr ⟨⟨f.mapRight, f.mapLeft, fun x y ↦ f.map_adj_iff y x⟩⟩
  · exact Or.inl ⟨⟨f.mapRight, f.mapLeft, fun x y ↦ f.map_adj_iff y x⟩⟩

private lemma hasInduced_of_iso_left {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Type*}
    {H₁ : ColoredBipartiteGraph X₁ Y₁} {H₂ : ColoredBipartiteGraph X₂ Y₂}
    {G : ColoredBipartiteGraph X₃ Y₃}
    (hiso : IsColoredBipartiteIso H₁ H₂) (hemb : HasInducedBipartiteSubgraph H₂ G) :
    HasInducedBipartiteSubgraph H₁ G := by
  rcases hiso with ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
  · rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact Or.inl ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ (hiff x y).trans (f.map_adj_iff _ _)⟩⟩
    · exact Or.inr ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ (hiff x y).trans (f.map_adj_iff _ _)⟩⟩
  · rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact Or.inr ⟨⟨ex.toEmbedding.trans f.mapRight, ey.toEmbedding.trans f.mapLeft,
        fun x y ↦ (hiff x y).trans (f.map_adj_iff (ey y) (ex x))⟩⟩
    · exact Or.inl ⟨⟨ex.toEmbedding.trans f.mapRight, ey.toEmbedding.trans f.mapLeft,
        fun x y ↦ (hiff x y).trans (f.map_adj_iff (ey y) (ex x))⟩⟩

private lemma sum_degL_eq_card_edges {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) [DecidableRel H.Adj] :
    (∑ x : Fin a, (Finset.univ.filter fun y : Fin b ↦ H.Adj x y).card) =
      (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card := by
  have hpart : (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2) =
      Finset.univ.biUnion fun x : Fin a ↦
        (Finset.univ.filter fun y : Fin b ↦ H.Adj x y).image fun y ↦ (x, y) := by
    ext ⟨x, y⟩; simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj h2').1.symm

private lemma sum_degR_eq_card_edges {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) [DecidableRel H.Adj] :
    (∑ y : Fin b, (Finset.univ.filter fun x : Fin a ↦ H.Adj x y).card) =
      (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card := by
  have hpart : (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2) =
      Finset.univ.biUnion fun y : Fin b ↦
        (Finset.univ.filter fun x : Fin a ↦ H.Adj x y).image fun x ↦ (x, y) := by
    ext ⟨x, y⟩; simp
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (Prod.mk.inj h2').2.symm

private lemma deg_pos_of_connected {a b : ℕ} {H : ColoredBipartiteGraph (Fin a) (Fin b)}
    [DecidableRel H.Adj] (hb : 0 < b) (hconn : H.toSimpleGraph.Connected) (x : Fin a) :
    1 ≤ (Finset.univ.filter fun y : Fin b ↦ H.Adj x y).card := by
  obtain ⟨w⟩ := hconn (Sum.inl x) (Sum.inr ⟨0, hb⟩)
  cases w with
  | cons hadj _ =>
    rename_i u _
    cases u with
    | inl _ => cases hadj
    | inr y =>
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hadj⟩⟩

private lemma degR_pos_of_connected {a b : ℕ} {H : ColoredBipartiteGraph (Fin a) (Fin b)}
    [DecidableRel H.Adj] (ha : 0 < a) (hconn : H.toSimpleGraph.Connected) (y : Fin b) :
    1 ≤ (Finset.univ.filter fun x : Fin a ↦ H.Adj x y).card := by
  obtain ⟨w⟩ := hconn (Sum.inr y) (Sum.inl ⟨0, ha⟩)
  cases w with
  | cons hadj _ =>
    rename_i u _
    cases u with
    | inr _ => cases hadj
    | inl x =>
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hadj⟩⟩

private lemma card_edges_add_compl {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b)) [DecidableRel H.Adj]
    [DecidableRel H.bipCompl.Adj] :
    (Finset.univ.filter fun p : Fin a × Fin b ↦ H.Adj p.1 p.2).card +
      (Finset.univ.filter fun p : Fin a × Fin b ↦ H.bipCompl.Adj p.1 p.2).card = a * b := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin a × Fin b))) (p := fun p ↦ H.Adj p.1 p.2)
  have hcongr : (Finset.univ.filter fun p : Fin a × Fin b ↦ ¬H.Adj p.1 p.2) =
      Finset.univ.filter fun p : Fin a × Fin b ↦ H.bipCompl.Adj p.1 p.2 := by
    ext p; simp [ColoredBipartiteGraph.bipCompl_adj_iff]
  rw [hcongr] at h
  simpa using h

private lemma embed_of_three_four (H : ColoredBipartiteGraph (Fin 3) (Fin 4))
    (hacyc : H.toSimpleGraph.IsAcyclic) (hacycC : H.bipCompl.toSimpleGraph.IsAcyclic) :
    HasInducedBipartiteSubgraph H subdividedClawS123 ∨
      HasInducedBipartiteSubgraph H bipartitePath7 := by
  classical
  have h1 := card_edges_le_and_connected_of_isAcyclic H (by omega) hacyc
  have h2 := card_edges_le_and_connected_of_isAcyclic H.bipCompl (by omega) hacycC
  have hsum := card_edges_add_compl H
  have heqH : (Finset.univ.filter fun p : Fin 3 × Fin 4 ↦ H.Adj p.1 p.2).card = 6 := by omega
  have heqC : (Finset.univ.filter fun p : Fin 3 × Fin 4 ↦ H.bipCompl.Adj p.1 p.2).card = 6 := by
    omega
  have hconn : H.toSimpleGraph.Connected := h1.2 (by omega)
  have hconnC : H.bipCompl.toSimpleGraph.Connected := h2.2 (by omega)
  let dL (x : Fin 3) : ℕ := (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x y).card
  let dR (y : Fin 4) : ℕ := (Finset.univ.filter fun x : Fin 3 ↦ H.Adj x y).card
  have hdL_ge : ∀ x : Fin 3, 1 ≤ dL x := deg_pos_of_connected (by omega) hconn
  have hdL_le : ∀ x : Fin 3, dL x ≤ 3 := fun x ↦ by
    have hC := deg_pos_of_connected (H := H.bipCompl) (by omega) hconnC x
    have hcongr : (Finset.univ.filter fun y : Fin 4 ↦ ¬H.Adj x y) =
        Finset.univ.filter fun y : Fin 4 ↦ H.bipCompl.Adj x y := by
      ext y; simp [ColoredBipartiteGraph.bipCompl_adj_iff]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4))) (p := fun y ↦ H.Adj x y)
    rw [hcongr] at hadd
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    dsimp only [dL]; omega
  have hdR_ge : ∀ y : Fin 4, 1 ≤ dR y := degR_pos_of_connected (by omega) hconn
  have hdR_le : ∀ y : Fin 4, dR y ≤ 2 := fun y ↦ by
    have hC := degR_pos_of_connected (H := H.bipCompl) (by omega) hconnC y
    have hcongr : (Finset.univ.filter fun x : Fin 3 ↦ ¬H.Adj x y) =
        Finset.univ.filter fun x : Fin 3 ↦ H.bipCompl.Adj x y := by
      ext x; simp [ColoredBipartiteGraph.bipCompl_adj_iff]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3))) (p := fun x ↦ H.Adj x y)
    rw [hcongr] at hadd
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    dsimp only [dR]; omega
  have hsumL : dL 0 + dL 1 + dL 2 = 6 := by
    have hs := sum_degL_eq_card_edges H
    rw [heqH, Fin.sum_univ_three] at hs
    exact hs
  have hsumR : dR 0 + dR 1 + dR 2 + dR 3 = 6 := by
    have hs := sum_degR_eq_card_edges H
    rw [heqH, Fin.sum_univ_four] at hs
    exact hs
  by_cases hex3 : ∃ x₀ : Fin 3, dL x₀ = 3
  · -- Left degrees `{3, 2, 1}` → `H ≃ subdividedClawS123`
    left
    obtain ⟨x₀, hx₀⟩ := hex3
    have hex2 : ∃ x₂ : Fin 3, x₂ ≠ x₀ ∧ dL x₂ = 2 := by
      have h0 := hdL_ge 0; have h1' := hdL_ge 1; have h2' := hdL_ge 2
      have k0 := hdL_le 0; have k1 := hdL_le 1; have k2 := hdL_le 2
      fin_cases x₀
      · change dL 0 = 3 at hx₀
        by_cases h : dL 1 = 2
        · exact ⟨1, by decide, h⟩
        · exact ⟨2, by decide, by omega⟩
      · change dL 1 = 3 at hx₀
        by_cases h : dL 0 = 2
        · exact ⟨0, by decide, h⟩
        · exact ⟨2, by decide, by omega⟩
      · change dL 2 = 3 at hx₀
        by_cases h : dL 0 = 2
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, by omega⟩
    obtain ⟨x₂, hx20, hx₂⟩ := hex2
    have hex1 : ∃ x₁ : Fin 3, x₁ ≠ x₀ ∧ x₁ ≠ x₂ ∧ dL x₁ = 1 := by
      have h0 := hdL_ge 0; have h1' := hdL_ge 1; have h2' := hdL_ge 2
      fin_cases x₀ <;> fin_cases x₂ <;> simp only [Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] at hx₀ hx₂
      all_goals first
        | exact (hx20 rfl).elim
        | exact ⟨0, by decide, by decide, by omega⟩
        | exact ⟨1, by decide, by decide, by omega⟩
        | exact ⟨2, by decide, by decide, by omega⟩
    obtain ⟨x₁, hx10, hx12, hx₁⟩ := hex1
    -- Unique non-neighbor `y₃` of `x₀`
    have hnon0_card : (Finset.univ.filter fun y : Fin 4 ↦ ¬H.Adj x₀ y).card = 1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (p := fun y ↦ H.Adj x₀ y)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      dsimp only [dL] at hx₀; omega
    obtain ⟨y₃, hy₃_eq⟩ := Finset.card_eq_one.mp hnon0_card
    have hx0_adj_iff : ∀ y : Fin 4, H.Adj x₀ y ↔ y ≠ y₃ := fun y ↦ by
      have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ ¬H.Adj x₀ y) ↔ y = y₃ := by
        rw [hy₃_eq, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      tauto
    -- `x₂` must be adjacent to `y₃` (otherwise both neighbors lie in `N(x₀)`, giving `C_4`)
    have hx2_y3 : H.Adj x₂ y₃ := by
      by_contra hn
      obtain ⟨yA, hyA, yB, hyB, hAB⟩ := Finset.one_lt_card.mp (by omega : 1 < dL x₂)
      have hA : H.Adj x₂ yA := (Finset.mem_filter.mp hyA).2
      have hB : H.Adj x₂ yB := (Finset.mem_filter.mp hyB).2
      have hA0 : H.Adj x₀ yA := (hx0_adj_iff yA).mpr fun h ↦ hn (h ▸ hA)
      have hB0 : H.Adj x₀ yB := (hx0_adj_iff yB).mpr fun h ↦ hn (h ▸ hB)
      exact no_four_cycle_of_isAcyclic hacyc hx20.symm hAB hA0 hB0 hA hB
    -- Unique second neighbor `y₂ ≠ y₃` of `x₂`
    have hx2_other_card : ((Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₃).card = 1 := by
      have h2eq : (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).card = 2 := hx₂
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_y3⟩), h2eq]
    obtain ⟨y₂, hy₂_eq⟩ := Finset.card_eq_one.mp hx2_other_card
    have hy2_ne_y3 : y₂ ≠ y₃ := by
      have hmem : y₂ ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₃ := by
        rw [hy₂_eq]; exact Finset.mem_singleton_self y₂
      exact (Finset.mem_erase.mp hmem).1
    have hx2_adj_iff : ∀ y : Fin 4, H.Adj x₂ y ↔ y = y₂ ∨ y = y₃ := fun y ↦ by
      by_cases hy : y = y₃
      · subst hy; exact iff_of_true hx2_y3 (Or.inr rfl)
      · have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₃ ↔ y = y₂ := by
          rw [hy₂_eq, Finset.mem_singleton]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hy,
          ne_eq, not_false_eq_true] at hmem
        constructor
        · intro h; exact Or.inl (hmem.mp h)
        · rintro (rfl | h)
          · exact hmem.mpr rfl
          · exact (hy h).elim
    -- Unique neighbor `y₁` of `x₁`
    obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hx₁
    have hx1_adj_iff : ∀ y : Fin 4, H.Adj x₁ y ↔ y = y₁ := fun y ↦ by
      have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₁ y) ↔ y = y₁ := by
        rw [hy₁_eq, Finset.mem_singleton]
      simpa using hmem
    -- Remaining two vertices of `Fin 4 \ {y₂, y₃}` cannot both be missed by `x₁`
    have hrem_card : ((Finset.univ : Finset (Fin 4)) \ {y₂, y₃}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hy2_ne_y3]
    obtain ⟨uA, uB, huAB, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have huA_not : uA ≠ y₂ ∧ uA ≠ y₃ := by
      have h := Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self uA {uB})
      simpa [Finset.mem_insert, Finset.mem_singleton] using h.2
    have huB_not : uB ≠ y₂ ∧ uB ≠ y₃ := by
      have h := Finset.mem_sdiff.mp
        (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self uB))
      simpa [Finset.mem_insert, Finset.mem_singleton] using h.2
    have hy1_mem_rem : y₁ = uA ∨ y₁ = uB := by
      by_contra hnot
      push Not at hnot
      have h1A : H.bipCompl.Adj x₁ uA := by
        rw [ColoredBipartiteGraph.bipCompl_adj_iff, hx1_adj_iff]; exact Ne.symm hnot.1
      have h1B : H.bipCompl.Adj x₁ uB := by
        rw [ColoredBipartiteGraph.bipCompl_adj_iff, hx1_adj_iff]; exact Ne.symm hnot.2
      have h2A : H.bipCompl.Adj x₂ uA := by
        rw [ColoredBipartiteGraph.bipCompl_adj_iff,
          hx2_adj_iff]; rintro (h | h) <;> [exact huA_not.1 h; exact huA_not.2 h]
      have h2B : H.bipCompl.Adj x₂ uB := by
        rw [ColoredBipartiteGraph.bipCompl_adj_iff,
          hx2_adj_iff]; rintro (h | h) <;> [exact huB_not.1 h; exact huB_not.2 h]
      exact no_four_cycle_of_isAcyclic hacycC hx12 huAB h1A h1B h2A h2B
    -- Set `y₀` to the other vertex in `{uA, uB}`
    let y₀ : Fin 4 := if y₁ = uA then uB else uA
    have hy0_ne : y₀ ≠ y₁ ∧ y₀ ≠ y₂ ∧ y₀ ≠ y₃ := by
      dsimp only [y₀]
      rcases hy1_mem_rem with h | h
      · simp only [h, ↓reduceIte]; exact ⟨h ▸ huAB.symm, huB_not.1, huB_not.2⟩
      · simp only [h ▸ huAB.symm, ↓reduceIte]; exact ⟨h ▸ huAB, huA_not.1, huA_not.2⟩
    have hy1_ne : y₁ ≠ y₂ ∧ y₁ ≠ y₃ := by
      rcases hy1_mem_rem with rfl | rfl <;> assumption
    -- Build explicit `LeftInducedEmb H subdividedClawS123`
    let fL : Fin 3 → Fin 3 := fun x ↦ if x = x₀ then 0 else if x = x₁ then 1 else 2
    let fR : Fin 4 → Fin 4 := fun y ↦
      if y = y₀ then 0 else if y = y₁ then 1 else if y = y₂ then 2 else 3
    have hx_cov : ∀ x : Fin 3, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
      fin_cases x₀ <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x <;> simp_all
    have hy_cov : ∀ y : Fin 4, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃ := fun y ↦ by
      by_cases h23 : y ∈ ({y₂, y₃} : Finset (Fin 4))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h23
        rcases h23 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · have hrem : y ∈ ({uA, uB} : Finset (Fin 4)) := by
          rw [← hrem_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, h23⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrem
        dsimp only [y₀]
        rcases hy1_mem_rem with h1 | h1 <;> rcases hrem with rfl | rfl
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inl (by simp only [h1, ↓reduceIte])
        · exact Or.inl (by simp only [h1 ▸ huAB.symm, ↓reduceIte])
        · exact Or.inr (Or.inl h1.symm)
    have hfL_inj : Function.Injective fL := fun a b hab ↦ by
      rcases hx_cov a with rfl | rfl | rfl <;> rcases hx_cov b with rfl | rfl | rfl <;>
        simp [fL, hx10, hx20, hx12.symm] at hab ⊢
    have hfR_inj : Function.Injective fR := fun a b hab ↦ by
      rcases hy_cov a with rfl | rfl | rfl | rfl <;> rcases hy_cov b with rfl | rfl | rfl | rfl <;>
        simp [fR, hy0_ne.1.symm, hy0_ne.2.1.symm, hy0_ne.2.2.symm, hy1_ne.1.symm, hy1_ne.2.symm,
          hy2_ne_y3.symm] at hab ⊢
    refine Or.inl ⟨⟨⟨fL, hfL_inj⟩, ⟨fR, hfR_inj⟩, fun x y ↦ ?_⟩⟩
    rcases hx_cov x with rfl | rfl | rfl <;> rcases hy_cov y with rfl | rfl | rfl | rfl <;>
      simp [fL, fR, hx0_adj_iff, hx1_adj_iff, hx2_adj_iff, subdividedClawS123_adj_iff,
        hx10, hx20, hx12.symm,
        hy0_ne.1, hy0_ne.2.1, hy0_ne.2.2, hy1_ne.1, hy1_ne.2, hy2_ne_y3,
        hy0_ne.1.symm, hy0_ne.2.1.symm, hy0_ne.2.2.symm, hy1_ne.1.symm, hy1_ne.2.symm,
        hy2_ne_y3.symm]
  · -- All left degrees equal `2` → `H ≃ bipartitePath7.swap`
    right
    push Not at hex3
    have hdL2 : ∀ x : Fin 3, dL x = 2 := fun x ↦ by
      have h0 := hdL_ge 0; have h1' := hdL_ge 1; have h2' := hdL_ge 2
      have k0 := hdL_le 0; have k1 := hdL_le 1; have k2 := hdL_le 2
      have n0 := hex3 0; have n1 := hex3 1; have n2 := hex3 2
      fin_cases x
      · change dL 0 = 2; omega
      · change dL 1 = 2; omega
      · change dL 2 = 2; omega
    have hdeg2_card : (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2).card = 2 := by
      have hsum_split : (∑ y : Fin 4, dR y) =
          (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2).card * 2 +
          (Finset.univ.filter fun y : Fin 4 ↦ dR y = 1).card * 1 := by
        have hpart : (Finset.univ : Finset (Fin 4)) =
            (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2) ∪
            (Finset.univ.filter fun y : Fin 4 ↦ dR y = 1) := by
          ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            true_iff]
          have := hdR_ge y; have := hdR_le y; omega
        have hdisj : Disjoint (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2)
            (Finset.univ.filter fun y : Fin 4 ↦ dR y = 1) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2; omega
        conv_lhs => rw [hpart, Finset.sum_union hdisj]
        have s2 : ∑ y ∈ Finset.univ.filter (fun y : Fin 4 ↦ dR y = 2), dR y =
            (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2).card * 2 := by
          rw [Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const,
            smul_eq_mul]
        have s1 : ∑ y ∈ Finset.univ.filter (fun y : Fin 4 ↦ dR y = 1), dR y =
            (Finset.univ.filter fun y : Fin 4 ↦ dR y = 1).card * 1 := by
          rw [Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2, Finset.sum_const,
            smul_eq_mul]
        rw [s2, s1]
      have hcard_add : (Finset.univ.filter fun y : Fin 4 ↦ dR y = 2).card +
          (Finset.univ.filter fun y : Fin 4 ↦ dR y = 1).card = 4 := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 4))) (p := fun y ↦ dR y = 2)
        have hcongr : (Finset.univ.filter fun y : Fin 4 ↦ ¬dR y = 2) =
            Finset.univ.filter fun y : Fin 4 ↦ dR y = 1 := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have := hdR_ge y; have := hdR_le y; omega
        rw [hcongr] at h; simpa using h
      rw [Fin.sum_univ_four] at hsum_split; omega
    obtain ⟨y₁, y₂, hy12, hdeg2_eq⟩ := Finset.card_eq_two.mp hdeg2_card
    have hy1_mem : y₁ ∈ Finset.univ.filter fun y : Fin 4 ↦ dR y = 2 := by
      rw [hdeg2_eq]; exact Finset.mem_insert_self y₁ {y₂}
    have hy2_mem : y₂ ∈ Finset.univ.filter fun y : Fin 4 ↦ dR y = 2 := by
      rw [hdeg2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self y₂)
    have hdR_y1 : dR y₁ = 2 := (Finset.mem_filter.mp hy1_mem).2
    have hdR_y2 : dR y₂ = 2 := (Finset.mem_filter.mp hy2_mem).2
    -- Neighbor sets of `y₁` and `y₂` are 2-subsets of `Fin 3`, hence share a unique vertex `x₁`
    let N1 : Finset (Fin 3) := Finset.univ.filter fun x ↦ H.Adj x y₁
    let N2 : Finset (Fin 3) := Finset.univ.filter fun x ↦ H.Adj x y₂
    have hinter_card : (N1 ∩ N2).card = 1 := by
      have hunion_le : (N1 ∪ N2).card ≤ 3 := (Finset.card_le_univ _).trans_eq (by simp)
      have hinc := Finset.card_union_add_card_inter N1 N2
      have hge1 : 1 ≤ (N1 ∩ N2).card := by
        change N1.card = 2 at hdR_y1; change N2.card = 2 at hdR_y2; omega
      have hle1 : (N1 ∩ N2).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        have h1a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
        have h2a := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
        have h1b := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
        have h2b := (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
        exact no_four_cycle_of_isAcyclic hacyc hab hy12 h1a h2a h1b h2b
      omega
    obtain ⟨x₁, hx1_inter⟩ := Finset.card_eq_one.mp hinter_card
    have hx1_N1 : x₁ ∈ N1 := (Finset.mem_inter.mp (hx1_inter ▸ Finset.mem_singleton_self x₁)).1
    have hx1_N2 : x₁ ∈ N2 := (Finset.mem_inter.mp (hx1_inter ▸ Finset.mem_singleton_self x₁)).2
    have hN1_er : (N1.erase x₁).card = 1 := by
      rw [Finset.card_erase_of_mem hx1_N1]; change N1.card = 2 at hdR_y1; omega
    have hN2_er : (N2.erase x₁).card = 1 := by
      rw [Finset.card_erase_of_mem hx1_N2]; change N2.card = 2 at hdR_y2; omega
    obtain ⟨x₀, hx0_eq⟩ := Finset.card_eq_one.mp hN1_er
    obtain ⟨x₂, hx2_eq⟩ := Finset.card_eq_one.mp hN2_er
    have hx0_mem : x₀ ∈ N1.erase x₁ := hx0_eq ▸ Finset.mem_singleton_self x₀
    have hx2_mem : x₂ ∈ N2.erase x₁ := hx2_eq ▸ Finset.mem_singleton_self x₂
    have hx01 : x₀ ≠ x₁ := (Finset.mem_erase.mp hx0_mem).1
    have hx21 : x₂ ≠ x₁ := (Finset.mem_erase.mp hx2_mem).1
    have hx02 : x₀ ≠ x₂ := fun h ↦ by
      have hmem : x₀ ∈ N1 ∩ N2 :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx0_mem).2, h ▸ (Finset.mem_erase.mp hx2_mem).2⟩
      rw [hx1_inter, Finset.mem_singleton] at hmem
      exact hx01 hmem
    -- `x₀` has a unique second neighbor `y₀ ≠ y₁`, and `x₂` has a unique second neighbor `y₃ ≠ y₂`
    have hx0_y1 : H.Adj x₀ y₁ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx0_mem).2).2
    have hx1_y1 : H.Adj x₁ y₁ := (Finset.mem_filter.mp hx1_N1).2
    have hx1_y2 : H.Adj x₁ y₂ := (Finset.mem_filter.mp hx1_N2).2
    have hx2_y2 : H.Adj x₂ y₂ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx2_mem).2).2
    have hx0_not_y2 : ¬H.Adj x₀ y₂ := fun h ↦ by
      have hmem : x₀ ∈ N1 ∩ N2 :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx0_mem).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      rw [hx1_inter, Finset.mem_singleton] at hmem; exact hx01 hmem
    have hx2_not_y1 : ¬H.Adj x₂ y₁ := fun h ↦ by
      have hmem : x₂ ∈ N1 ∩ N2 :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          (Finset.mem_erase.mp hx2_mem).2⟩
      rw [hx1_inter, Finset.mem_singleton] at hmem; exact hx21 hmem
    have hx0_er : ((Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₀ y).erase y₁).card = 1 := by
      have h2x0 : (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₀ y).card = 2 := hdL2 x₀
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0_y1⟩), h2x0]
    have hx2_er : ((Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₂).card = 1 := by
      have h2x2 : (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).card = 2 := hdL2 x₂
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_y2⟩), h2x2]
    obtain ⟨y₀, hy0_eq⟩ := Finset.card_eq_one.mp hx0_er
    obtain ⟨y₃, hy3_eq⟩ := Finset.card_eq_one.mp hx2_er
    have hy0_mem : y₀ ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₀ y).erase y₁ :=
      hy0_eq ▸ Finset.mem_singleton_self y₀
    have hy3_mem : y₃ ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₂ :=
      hy3_eq ▸ Finset.mem_singleton_self y₃
    have hy01 : y₀ ≠ y₁ := (Finset.mem_erase.mp hy0_mem).1
    have hx0_y0 : H.Adj x₀ y₀ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy0_mem).2).2
    have hy02 : y₀ ≠ y₂ := fun h ↦ hx0_not_y2 (h ▸ hx0_y0)
    have hy32 : y₃ ≠ y₂ := (Finset.mem_erase.mp hy3_mem).1
    have hx2_y3 : H.Adj x₂ y₃ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy3_mem).2).2
    have hy31 : y₃ ≠ y₁ := fun h ↦ hx2_not_y1 (h ▸ hx2_y3)
    have hdR_y0 : dR y₀ = 1 := by
      have hnot2 : dR y₀ ≠ 2 := fun h ↦ by
        have hmem : y₀ ∈ ({y₁, y₂} : Finset (Fin 4)) := by
          rw [← hdeg2_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> [exact hy01 rfl; exact hy02 rfl]
      have := hdR_ge y₀; have := hdR_le y₀; omega
    have hy03 : y₀ ≠ y₃ := fun h ↦ by
      have hle := Finset.card_le_one.mp (le_of_eq hdR_y0)
      exact hx02 (hle x₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx0_y0⟩)
        x₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ x₂, h ▸ hx2_y3⟩))
    have hx0_adj_iff : ∀ y : Fin 4, H.Adj x₀ y ↔ y = y₀ ∨ y = y₁ := fun y ↦ by
      by_cases hy : y = y₁
      · subst hy; exact iff_of_true hx0_y1 (Or.inr rfl)
      · have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₀ y).erase y₁ ↔ y = y₀ := by
          rw [hy0_eq, Finset.mem_singleton]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hy, ne_eq,
          not_false_eq_true] at hmem
        constructor
        · intro h; exact Or.inl (hmem.mp h)
        · rintro (rfl | h)
          · exact hmem.mpr rfl
          · exact (hy h).elim
    have hx1_adj_iff : ∀ y : Fin 4, H.Adj x₁ y ↔ y = y₁ ∨ y = y₂ := fun y ↦ by
      have hset : (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₁ y) = {y₁, y₂} :=
        Finset.eq_of_subset_of_card_le
          (fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_y1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_y2⟩)
          (by rw [Finset.card_pair hy12]; exact le_of_eq (hdL2 x₁)) |>.symm
      have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₁ y) ↔ y ∈ ({y₁, y₂} : Finset _) :=
        by rw [hset]
      simpa using hmem
    have hx2_adj_iff : ∀ y : Fin 4, H.Adj x₂ y ↔ y = y₂ ∨ y = y₃ := fun y ↦ by
      by_cases hy : y = y₂
      · subst hy; exact iff_of_true hx2_y2 (Or.inl rfl)
      · have hmem : y ∈ (Finset.univ.filter fun y : Fin 4 ↦ H.Adj x₂ y).erase y₂ ↔ y = y₃ := by
          rw [hy3_eq, Finset.mem_singleton]
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hy, ne_eq,
          not_false_eq_true] at hmem
        constructor
        · intro h; exact Or.inr (hmem.mp h)
        · rintro (h | rfl)
          · exact (hy h).elim
          · exact hmem.mpr rfl
    have hx_cov : ∀ x : Fin 3, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
      have hset : ({x₀, x₁, x₂} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx21.symm,
            Fintype.card_fin])
      have hmem : x ∈ ({x₀, x₁, x₂} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ x
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hy_cov : ∀ y : Fin 4, y = y₀ ∨ y = y₁ ∨ y = y₂ ∨ y = y₃ := fun y ↦ by
      have hset : ({y₀, y₁, y₂, y₃} : Finset (Fin 4)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hy01, hy02, hy03]),
            Finset.card_insert_of_notMem (by simp [hy12, hy31.symm]),
            Finset.card_pair hy32.symm, Fintype.card_fin])
      have hmem : y ∈ ({y₀, y₁, y₂, y₃} : Finset (Fin 4)) := hset.symm ▸ Finset.mem_univ y
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    let fL : Fin 3 → Fin 3 := fun x ↦ if x = x₀ then 0 else if x = x₁ then 1 else 2
    let fR : Fin 4 → Fin 4 := fun y ↦
      if y = y₀ then 0 else if y = y₁ then 1 else if y = y₂ then 2 else 3
    have hfL_inj : Function.Injective fL := fun a b hab ↦ by
      rcases hx_cov a with rfl | rfl | rfl <;> rcases hx_cov b with rfl | rfl | rfl <;>
        simp [fL, hx21, hx01.symm, hx02.symm] at hab ⊢
    have hfR_inj : Function.Injective fR := fun a b hab ↦ by
      rcases hy_cov a with rfl | rfl | rfl | rfl <;> rcases hy_cov b with rfl | rfl | rfl | rfl <;>
        simp [fR, hy31, hy32, hy01.symm, hy02.symm, hy03.symm, hy12.symm] at hab ⊢
    refine Or.inr ⟨⟨⟨fL, hfL_inj⟩, ⟨fR, hfR_inj⟩, fun x y ↦ ?_⟩⟩
    rcases hx_cov x with rfl | rfl | rfl <;> rcases hy_cov y with rfl | rfl | rfl | rfl <;>
      simp [fL, fR, hx0_adj_iff, hx1_adj_iff, hx2_adj_iff, ColoredBipartiteGraph.swap_adj_iff,
        bipartitePath7_adj_iff, hx21, hx01.symm, hx02.symm,
        hy01, hy02, hy03, hy12, hy31, hy32,
        hy01.symm, hy02.symm, hy03.symm, hy12.symm, hy31.symm, hy32.symm]

private def s122Bip : ColoredBipartiteGraph (Fin 3) (Fin 3) where
  edges := {(0, 0), (0, 1), (0, 2), (1, 1), (2, 2)}

private def path6Bip : ColoredBipartiteGraph (Fin 3) (Fin 3) where
  edges := {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)}

private lemma classify_three_three_tree (T : ColoredBipartiteGraph (Fin 3) (Fin 3))
    [DecidableRel T.Adj]
    (hacyc : T.toSimpleGraph.IsAcyclic) (hacycC : T.bipCompl.toSimpleGraph.IsAcyclic)
    (heq : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ T.Adj p.1 p.2).card = 5) :
    IsColoredBipartiteIso T s122Bip ∨ IsColoredBipartiteIso T path6Bip := by
  classical
  have hconn : T.toSimpleGraph.Connected :=
    (card_edges_le_and_connected_of_isAcyclic T (by omega) hacyc).2 (by omega)
  let dL (x : Fin 3) : ℕ := (Finset.univ.filter fun y : Fin 3 ↦ T.Adj x y).card
  let dR (y : Fin 3) : ℕ := (Finset.univ.filter fun x : Fin 3 ↦ T.Adj x y).card
  have hdL_ge : ∀ x : Fin 3, 1 ≤ dL x := deg_pos_of_connected (by omega) hconn
  have hdR_ge : ∀ y : Fin 3, 1 ≤ dR y := degR_pos_of_connected (by omega) hconn
  have hsumL : dL 0 + dL 1 + dL 2 = 5 := by
    have hs := sum_degL_eq_card_edges T; rw [heq, Fin.sum_univ_three] at hs; exact hs
  have hsumR : dR 0 + dR 1 + dR 2 = 5 := by
    have hs := sum_degR_eq_card_edges T; rw [heq, Fin.sum_univ_three] at hs; exact hs
  have hdeg3_case : ∀ (U : ColoredBipartiteGraph (Fin 3) (Fin 3)),
      U.toSimpleGraph.IsAcyclic → U.bipCompl.toSimpleGraph.IsAcyclic →
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ U.Adj p.1 p.2).card = 5 →
      (∃ x₀ : Fin 3, (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x₀ y).card = 3) →
      IsColoredBipartiteIso U s122Bip := by
    intro U hU hUC hU5 ⟨x₀, hx₀⟩
    have hUconn : U.toSimpleGraph.Connected :=
      (card_edges_le_and_connected_of_isAcyclic U (by omega) hU).2 (by omega)
    have hUge : ∀ x : Fin 3, 1 ≤ (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x y).card :=
      deg_pos_of_connected (by omega) hUconn
    have hUsum : (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 0 y).card +
        (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 1 y).card +
        (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 2 y).card = 5 := by
      have hs := sum_degL_eq_card_edges U; rw [hU5, Fin.sum_univ_three] at hs; exact hs
    have hx0_all : ∀ y : Fin 3, U.Adj x₀ y := fun y ↦ by
      have huniv := Finset.eq_univ_of_card _ (by rw [hx₀, Fintype.card_fin])
      exact (Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ y)).2
    have hother : ∃ x₁ x₂ : Fin 3, x₁ ≠ x₀ ∧ x₂ ≠ x₀ ∧ x₁ ≠ x₂ ∧
        (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x₁ y).card = 1 ∧
        (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x₂ y).card = 1 := by
      have g0 := hUge 0; have g1 := hUge 1; have g2 := hUge 2
      fin_cases x₀
      · change (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 0 y).card = 3 at hx₀
        exact ⟨1, 2, by decide, by decide, by decide, by omega, by omega⟩
      · change (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 1 y).card = 3 at hx₀
        exact ⟨0, 2, by decide, by decide, by decide, by omega, by omega⟩
      · change (Finset.univ.filter fun y : Fin 3 ↦ U.Adj 2 y).card = 3 at hx₀
        exact ⟨0, 1, by decide, by decide, by decide, by omega, by omega⟩
    obtain ⟨x₁, x₂, hx10, hx20, hx12, hx₁, hx₂⟩ := hother
    obtain ⟨y₁, hy1_eq⟩ := Finset.card_eq_one.mp hx₁
    obtain ⟨y₂, hy2_eq⟩ := Finset.card_eq_one.mp hx₂
    have hx1_iff : ∀ y : Fin 3, U.Adj x₁ y ↔ y = y₁ := fun y ↦ by
      have h : y ∈ (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x₁ y) ↔ y = y₁ := by
        rw [hy1_eq, Finset.mem_singleton]
      simpa using h
    have hx2_iff : ∀ y : Fin 3, U.Adj x₂ y ↔ y = y₂ := fun y ↦ by
      have h : y ∈ (Finset.univ.filter fun y : Fin 3 ↦ U.Adj x₂ y) ↔ y = y₂ := by
        rw [hy2_eq, Finset.mem_singleton]
      simpa using h
    have hy12 : y₁ ≠ y₂ := fun heq_y ↦ by
      subst heq_y
      have her : ((Finset.univ : Finset (Fin 3)).erase y₁).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      obtain ⟨z₁, z₂, hz12, hz_eq⟩ := Finset.card_eq_two.mp her
      have hz1 : z₁ ≠ y₁ := (Finset.mem_erase.mp (hz_eq ▸ Finset.mem_insert_self z₁ {z₂})).1
      have hz2 : z₂ ≠ y₁ :=
        (Finset.mem_erase.mp (hz_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))).1
      exact no_four_cycle_of_isAcyclic hUC hx12 hz12
        ((ColoredBipartiteGraph.bipCompl_adj_iff U x₁ z₁).mpr (mt (hx1_iff z₁).mp hz1))
        ((ColoredBipartiteGraph.bipCompl_adj_iff U x₁ z₂).mpr (mt (hx1_iff z₂).mp hz2))
        ((ColoredBipartiteGraph.bipCompl_adj_iff U x₂ z₁).mpr (mt (hx2_iff z₁).mp hz1))
        ((ColoredBipartiteGraph.bipCompl_adj_iff U x₂ z₂).mpr (mt (hx2_iff z₂).mp hz2))
    have hy0_ex : ∃ y₀ : Fin 3, y₀ ≠ y₁ ∧ y₀ ≠ y₂ := by
      fin_cases y₁ <;> fin_cases y₂
      all_goals
        first
        | exact (hy12 rfl).elim
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    obtain ⟨y₀, hy01, hy02⟩ := hy0_ex
    have hx_cov : ∀ x : Fin 3, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
      have hset : ({x₀, x₁, x₂} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hx10.symm, hx20.symm]), Finset.card_pair hx12,
            Fintype.card_fin])
      have hmem : x ∈ ({x₀, x₁, x₂} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ x
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hy_cov : ∀ y : Fin 3, y = y₀ ∨ y = y₁ ∨ y = y₂ := fun y ↦ by
      have hset : ({y₀, y₁, y₂} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hy01, hy02]), Finset.card_pair hy12,
            Fintype.card_fin])
      have hmem : y ∈ ({y₀, y₁, y₂} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ y
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    let ex : Fin 3 ≃ Fin 3 :=
      { toFun := fun x ↦ if x = x₀ then 0 else if x = x₁ then 1 else 2
        invFun := ![x₀, x₁, x₂]
        left_inv := fun x ↦ by
          rcases hx_cov x with rfl | rfl | rfl <;> simp [hx10, hx20, hx12.symm]
        right_inv := fun i ↦ by
          fin_cases i <;> simp [hx10, hx20, hx12.symm] }
    let ey : Fin 3 ≃ Fin 3 :=
      { toFun := fun y ↦ if y = y₀ then 0 else if y = y₁ then 1 else 2
        invFun := ![y₀, y₁, y₂]
        left_inv := fun y ↦ by
          rcases hy_cov y with rfl | rfl | rfl <;> simp [hy01.symm, hy02.symm, hy12.symm]
        right_inv := fun j ↦ by
          fin_cases j <;> simp [hy01.symm, hy02.symm, hy12.symm] }
    refine Or.inl ⟨ex, ey, fun x y ↦ ?_⟩
    rcases hx_cov x with rfl | rfl | rfl <;> rcases hy_cov y with rfl | rfl | rfl <;>
      simp [ex, ey, hx0_all, hx1_iff, hx2_iff, s122Bip,
        hx10, hx20, hx12.symm, hy01, hy02, hy12, hy01.symm, hy02.symm, hy12.symm]
  by_cases hL3 : ∃ x₀ : Fin 3, dL x₀ = 3
  · exact Or.inl (hdeg3_case T hacyc hacycC (by rw [← heq]; congr 1; ext p; simp)
      (by convert hL3))
  by_cases hR3 : ∃ y₀ : Fin 3, dR y₀ = 3
  · left
    have hsw : T.swap.toSimpleGraph.IsAcyclic := by
      let iso : T.swap.toSimpleGraph ≃g T.toSimpleGraph :=
        { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
          map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
      intro u c hc; exact hacyc (c.map iso.toHom) (hc.map iso.injective)
    have hswC : T.swap.bipCompl.toSimpleGraph.IsAcyclic := by
      let iso : T.swap.bipCompl.toSimpleGraph ≃g T.bipCompl.toSimpleGraph :=
        { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
          map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
      intro u c hc; exact hacycC (c.map iso.toHom) (hc.map iso.injective)
    have hsw5 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ T.swap.Adj p.1 p.2).card = 5 := by
      rw [← heq]
      exact Finset.card_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          Prod.swap_swap p⟩)
    rcases hdeg3_case T.swap hsw hswC hsw5
        (by
          obtain ⟨y₀, hy₀⟩ := hR3
          refine ⟨y₀, ?_⟩
          exact (congrArg Finset.card (Finset.ext fun x ↦ by
            simp [ColoredBipartiteGraph.swap_adj_iff])).trans hy₀) with
      ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
    · exact Or.inr ⟨ey, ex, fun x y ↦ hiff y x⟩
    · exact Or.inl ⟨ey, ex, fun x y ↦ hiff y x⟩
  · -- `∀ x, dL x ≤ 2` and `∀ y, dR y ≤ 2`, sums both 5 → `T ≃ path6Bip`
    right
    push Not at hL3 hR3
    have hdL_le : ∀ x : Fin 3, dL x ≤ 2 := fun x ↦ by
      have hle : dL x ≤ 3 := (Finset.card_le_univ _).trans_eq (by simp)
      have hne := hL3 x; omega
    have hdR_le : ∀ y : Fin 3, dR y ≤ 2 := fun y ↦ by
      have hle : dR y ≤ 3 := (Finset.card_le_univ _).trans_eq (by simp)
      have hne := hR3 y; omega
    have hexL : ∃ x₀ x₁ x₂ : Fin 3, x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧
        dL x₀ = 2 ∧ dL x₁ = 2 ∧ dL x₂ = 1 := by
      have g0 := hdL_ge 0; have g1 := hdL_ge 1; have g2 := hdL_ge 2
      have k0 := hdL_le 0; have k1 := hdL_le 1; have k2 := hdL_le 2
      by_cases h0 : dL 0 = 1
      · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, by omega, h0⟩
      by_cases h1 : dL 1 = 1
      · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, by omega, h1⟩
      · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩
    obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hd0, hd1, hd2⟩ := hexL
    let N0 : Finset (Fin 3) := Finset.univ.filter fun y ↦ T.Adj x₀ y
    let N1 : Finset (Fin 3) := Finset.univ.filter fun y ↦ T.Adj x₁ y
    have hinter_card : (N0 ∩ N1).card = 1 := by
      have hunion_le : (N0 ∪ N1).card ≤ 3 := (Finset.card_le_univ _).trans_eq (by simp)
      have hinc := Finset.card_union_add_card_inter N0 N1
      have hge1 : 1 ≤ (N0 ∩ N1).card := by
        change N0.card = 2 at hd0; change N1.card = 2 at hd1; omega
      have hle1 : (N0 ∩ N1).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        by_contra hab
        exact no_four_cycle_of_isAcyclic hacyc hx01 hab
          (Finset.mem_filter.mp (Finset.mem_inter.mp ha).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2
          (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2
      omega
    obtain ⟨y₁, hy1_inter⟩ := Finset.card_eq_one.mp hinter_card
    have hy1_N0 : y₁ ∈ N0 := (Finset.mem_inter.mp (hy1_inter ▸ Finset.mem_singleton_self y₁)).1
    have hy1_N1 : y₁ ∈ N1 := (Finset.mem_inter.mp (hy1_inter ▸ Finset.mem_singleton_self y₁)).2
    have hN0_er : (N0.erase y₁).card = 1 := by
      rw [Finset.card_erase_of_mem hy1_N0]; change N0.card = 2 at hd0; omega
    have hN1_er : (N1.erase y₁).card = 1 := by
      rw [Finset.card_erase_of_mem hy1_N1]; change N1.card = 2 at hd1; omega
    obtain ⟨y₀, hy0_eq⟩ := Finset.card_eq_one.mp hN0_er
    obtain ⟨y₂, hy2_eq⟩ := Finset.card_eq_one.mp hN1_er
    have hy0_mem : y₀ ∈ N0.erase y₁ := hy0_eq ▸ Finset.mem_singleton_self y₀
    have hy2_mem : y₂ ∈ N1.erase y₁ := hy2_eq ▸ Finset.mem_singleton_self y₂
    have hy01 : y₀ ≠ y₁ := (Finset.mem_erase.mp hy0_mem).1
    have hy21 : y₂ ≠ y₁ := (Finset.mem_erase.mp hy2_mem).1
    have hy02 : y₀ ≠ y₂ := fun h ↦ by
      have hmem : y₀ ∈ N0 ∩ N1 :=
        Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hy0_mem).2, h ▸ (Finset.mem_erase.mp hy2_mem).2⟩
      rw [hy1_inter, Finset.mem_singleton] at hmem; exact hy01 hmem
    -- Unique neighbor `z` of `x₂` cannot be `y₁` (since `dR y₁ ≤ 2` and `x₀, x₁` already neighbor
    -- `y₁`)
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hd2
    have hx2_iff : ∀ y : Fin 3, T.Adj x₂ y ↔ y = z := fun y ↦ by
      have h : y ∈ (Finset.univ.filter fun y : Fin 3 ↦ T.Adj x₂ y) ↔ y = z := by
        rw [hz_eq, Finset.mem_singleton]
      simpa using h
    have hz_ne_y1 : z ≠ y₁ := fun hz ↦ by
      have hsub : ({x₀, x₁, x₂} : Finset (Fin 3)) ⊆ Finset.univ.filter fun x ↦ T.Adj x y₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hy1_N0).2
        · exact (Finset.mem_filter.mp hy1_N1).2
        · exact (hx2_iff y₁).mpr hz.symm
      have h3 : ({x₀, x₁, x₂} : Finset (Fin 3)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx12]
      have hle := (Finset.card_le_card hsub).trans (hdR_le y₁); omega
    have hx_cov : ∀ x : Fin 3, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
      have hset : ({x₀, x₁, x₂} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hx01, hx02]), Finset.card_pair hx12,
            Fintype.card_fin])
      have hmem : x ∈ ({x₀, x₁, x₂} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ x
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hy_cov : ∀ y : Fin 3, y = y₀ ∨ y = y₁ ∨ y = y₂ := fun y ↦ by
      have hset : ({y₀, y₁, y₂} : Finset (Fin 3)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by
          rw [Finset.card_insert_of_notMem (by simp [hy01, hy02]), Finset.card_pair hy21.symm,
            Fintype.card_fin])
      have hmem : y ∈ ({y₀, y₁, y₂} : Finset (Fin 3)) := by rw [hset]; exact Finset.mem_univ y
      simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
    have hx0_iff : ∀ y : Fin 3, T.Adj x₀ y ↔ y = y₀ ∨ y = y₁ := fun y ↦ by
      by_cases hy : y = y₁
      · subst hy; exact iff_of_true (Finset.mem_filter.mp hy1_N0).2 (Or.inr rfl)
      · have hmem : y ∈ N0.erase y₁ ↔ y = y₀ := by rw [hy0_eq, Finset.mem_singleton]
        simp only [N0, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hy, ne_eq,
          not_false_eq_true] at hmem
        constructor
        · intro h; exact Or.inl (hmem.mp h)
        · rintro (rfl | h)
          · exact hmem.mpr rfl
          · exact (hy h).elim
    have hx1_iff : ∀ y : Fin 3, T.Adj x₁ y ↔ y = y₁ ∨ y = y₂ := fun y ↦ by
      by_cases hy : y = y₁
      · subst hy; exact iff_of_true (Finset.mem_filter.mp hy1_N1).2 (Or.inl rfl)
      · have hmem : y ∈ N1.erase y₁ ↔ y = y₂ := by rw [hy2_eq, Finset.mem_singleton]
        simp only [N1, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, hy, ne_eq,
          not_false_eq_true] at hmem
        constructor
        · intro h; exact Or.inr (hmem.mp h)
        · rintro (h | rfl)
          · exact (hy h).elim
          · exact hmem.mpr rfl
    rcases hy_cov z with hz | hz | hz
    · -- `z = y₀`: map `(x₁, x₀, x₂) ↦ (0, 1, 2)` and `(y₂, y₁, y₀) ↦ (0, 1, 2)`
      rw [hz] at hx2_iff
      let ex : Fin 3 ≃ Fin 3 :=
        { toFun := fun x ↦ if x = x₁ then 0 else if x = x₀ then 1 else 2
          invFun := ![x₁, x₀, x₂]
          left_inv := fun x ↦ by
            rcases hx_cov x with rfl | rfl | rfl <;> simp [hx01, hx02.symm, hx12.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [hx01, hx02.symm, hx12.symm] }
      let ey : Fin 3 ≃ Fin 3 :=
        { toFun := fun y ↦ if y = y₂ then 0 else if y = y₁ then 1 else 2
          invFun := ![y₂, y₁, y₀]
          left_inv := fun y ↦ by
            rcases hy_cov y with rfl | rfl | rfl <;> simp [hy01, hy02, hy21.symm]
          right_inv := fun j ↦ by fin_cases j <;> simp [hy01, hy02, hy21.symm] }
      refine Or.inl ⟨ex, ey, fun x y ↦ ?_⟩
      rcases hx_cov x with rfl | rfl | rfl <;> rcases hy_cov y with rfl | rfl | rfl <;>
        simp [ex, ey, hx0_iff, hx1_iff, hx2_iff, path6Bip,
          hx01, hx02.symm, hx12.symm,
          hy01, hy02, hy21, hy01.symm, hy02.symm, hy21.symm]
    · exact (hz_ne_y1 hz).elim
    · -- `z = y₂`: map `(x₀, x₁, x₂) ↦ (0, 1, 2)` and `(y₀, y₁, y₂) ↦ (0, 1, 2)`
      rw [hz] at hx2_iff
      let ex : Fin 3 ≃ Fin 3 :=
        { toFun := fun x ↦ if x = x₀ then 0 else if x = x₁ then 1 else 2
          invFun := ![x₀, x₁, x₂]
          left_inv := fun x ↦ by
            rcases hx_cov x with rfl | rfl | rfl <;> simp [hx01.symm, hx02.symm, hx12.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [hx01.symm, hx02.symm, hx12.symm] }
      let ey : Fin 3 ≃ Fin 3 :=
        { toFun := fun y ↦ if y = y₀ then 0 else if y = y₁ then 1 else 2
          invFun := ![y₀, y₁, y₂]
          left_inv := fun y ↦ by
            rcases hy_cov y with rfl | rfl | rfl <;> simp [hy01.symm, hy02.symm, hy21]
          right_inv := fun j ↦ by fin_cases j <;> simp [hy01.symm, hy02.symm, hy21] }
      refine Or.inl ⟨ex, ey, fun x y ↦ ?_⟩
      rcases hx_cov x with rfl | rfl | rfl <;> rcases hy_cov y with rfl | rfl | rfl <;>
        simp [ex, ey, hx0_iff, hx1_iff, hx2_iff, path6Bip,
          hx01.symm, hx02.symm, hx12.symm,
          hy01, hy02, hy21, hy01.symm, hy02.symm, hy21.symm]

private lemma embed_of_three_three (H : ColoredBipartiteGraph (Fin 3) (Fin 3))
    (hacyc : H.toSimpleGraph.IsAcyclic) (hacycC : H.bipCompl.toSimpleGraph.IsAcyclic) :
    HasInducedBipartiteSubgraph H subdividedClawS123 ∨
      HasInducedBipartiteSubgraph H bipartitePath7 := by
  classical
  have hs122 : HasInducedBipartiteSubgraph s122Bip subdividedClawS123 :=
    Or.inl ⟨⟨Function.Embedding.refl _, Fin.castSuccEmb, fun x y ↦ by
      fin_cases x <;> fin_cases y <;> simp [s122Bip, subdividedClawS123_adj_iff]⟩⟩
  have hs122C : HasInducedBipartiteSubgraph s122Bip.bipCompl subdividedClawS123 :=
    Or.inl ⟨⟨⟨![1, 2, 0], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      ⟨![2, 0, 3], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
      fun x y ↦ by
        change ¬s122Bip.Adj x y ↔ subdividedClawS123.Adj ((![1, 2, 0] : Fin 3 → Fin 3) x)
          ((![2, 0, 3] : Fin 3 → Fin 4) y)
        fin_cases x <;> fin_cases y <;> simp [s122Bip, subdividedClawS123_adj_iff]⟩⟩
  have hpath6 : HasInducedBipartiteSubgraph path6Bip bipartitePath7 :=
    Or.inr ⟨⟨Function.Embedding.refl _, Fin.castSuccEmb, fun x y ↦ by
      fin_cases x <;> fin_cases y <;>
        simp [path6Bip, bipartitePath7_adj_iff, ColoredBipartiteGraph.swap_adj_iff]⟩⟩
  have hpath6C : HasInducedBipartiteSubgraph path6Bip.bipCompl bipartitePath7 := by
    have h1 : HasInducedBipartiteSubgraph path6Bip.bipCompl bipartitePath7.bipCompl :=
      Or.inr ⟨⟨Function.Embedding.refl _, Fin.castSuccEmb, fun x y ↦ by
        fin_cases x <;> fin_cases y <;>
          simp [path6Bip, bipartitePath7_adj_iff, ColoredBipartiteGraph.swap_adj_iff,
            ColoredBipartiteGraph.bipCompl_adj_iff]⟩⟩
    rcases bipCompl_bipartitePath7_iso with ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
    · rcases h1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Or.inl ⟨⟨f.mapLeft.trans ex.symm.toEmbedding, f.mapRight.trans ey.symm.toEmbedding,
          fun x y ↦ (f.map_adj_iff x y).trans (by simpa using (hiff (ex.symm _) (ey.symm _)).symm)⟩⟩
      · exact Or.inr ⟨⟨f.mapLeft.trans ey.symm.toEmbedding, f.mapRight.trans ex.symm.toEmbedding,
          fun x y ↦ (f.map_adj_iff x y).trans (by simpa using (hiff (ex.symm _) (ey.symm _)).symm)⟩⟩
    · rcases h1 with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Or.inr ⟨⟨f.mapLeft.trans ey.symm.toEmbedding, f.mapRight.trans ex.symm.toEmbedding,
          fun x y ↦ (f.map_adj_iff x y).trans (by simpa using (hiff (ex.symm _) (ey.symm _)).symm)⟩⟩
      · exact Or.inl ⟨⟨f.mapLeft.trans ex.symm.toEmbedding, f.mapRight.trans ey.symm.toEmbedding,
          fun x y ↦ (f.map_adj_iff x y).trans (by simpa using (hiff (ex.symm _) (ey.symm _)).symm)⟩⟩
  have h1 := (card_edges_le_and_connected_of_isAcyclic H (by omega) hacyc).1
  have h2 := (card_edges_le_and_connected_of_isAcyclic H.bipCompl (by omega) hacycC).1
  have hsum := card_edges_add_compl H
  by_cases hE5 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ H.Adj p.1 p.2).card = 5
  · rcases classify_three_three_tree H hacyc hacycC hE5 with hiso | hiso
    · exact Or.inl (hasInduced_of_iso_left hiso hs122)
    · exact Or.inr (hasInduced_of_iso_left hiso hpath6)
  · have hC5 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ H.bipCompl.Adj p.1 p.2).card = 5 := by
      omega
    have hCC : H.bipCompl.bipCompl.toSimpleGraph.IsAcyclic := by
      simpa [ColoredBipartiteGraph.bipCompl_bipCompl] using hacyc
    have hcomp_iso : ∀ {K : ColoredBipartiteGraph (Fin 3) (Fin 3)},
        IsColoredBipartiteIso H.bipCompl K → IsColoredBipartiteIso H K.bipCompl := by
      intro K hi
      rcases hi with ⟨ex, ey, hiff⟩ | ⟨ex, ey, hiff⟩
      · exact Or.inl ⟨ex, ey, fun x y ↦ by
          have h := not_iff_not.mpr (hiff x y)
          simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using h⟩
      · exact Or.inr ⟨ex, ey, fun x y ↦ by
          have h := not_iff_not.mpr (hiff x y)
          simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using h⟩
    rcases classify_three_three_tree H.bipCompl hacycC hCC hC5 with hiso | hiso
    · exact Or.inl (hasInduced_of_iso_left (hcomp_iso hiso) hs122C)
    · exact Or.inr (hasInduced_of_iso_left (hcomp_iso hiso) hpath6C)

/-- **Allen–Lozin–Zamaraev classification of monogenic factorial bipartite classes** (proved
unconditionally under standard Lean axioms): if `(hFreeBipartiteFamily H).HasAtMostFactorialSpeed`,
then `H` embeds as an induced colored bipartite subgraph into `subdividedClawS123`,
`bipartitePath7`, or `doubleStarFStar p q` for some `p, q ≥ 1`. -/
theorem allen_lozin_zamaraev_monogenic_factorial_proof {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b))
    (hfac : (hFreeBipartiteFamily H).HasAtMostFactorialSpeed) :
    HasInducedBipartiteSubgraph H subdividedClawS123 ∨
      HasInducedBipartiteSubgraph H bipartitePath7 ∨
      ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ HasInducedBipartiteSubgraph H (doubleStarFStar p q) := by
  classical
  have hacyc : H.toSimpleGraph.IsAcyclic := isAcyclic_of_hasAtMostFactorialSpeed_hFree H hfac
  have hfacC : (hFreeBipartiteFamily H.bipCompl).HasAtMostFactorialSpeed := by
    obtain ⟨C, hC⟩ := hfac
    refine ⟨C, fun m n ↦ ?_⟩
    have heq : (hFreeBipartiteFamily H.bipCompl).sliceCard m n =
        (hFreeBipartiteFamily H).sliceCard m n := by
      have hbi : (hFreeBipartiteFamily H.bipCompl).slice m n ≃
          (hFreeBipartiteFamily H).slice m n :=
        { toFun := fun ⟨G, hG⟩ ↦ ⟨G.bipCompl, fun hemb ↦ hG (by
            rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
            · exact Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ by
                simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using
                  not_iff_not.mpr (f.map_adj_iff x y)⟩⟩
            · exact Or.inr ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ by
                simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using
                  not_iff_not.mpr (f.map_adj_iff x y)⟩⟩)⟩
          invFun := fun ⟨G, hG⟩ ↦ ⟨G.bipCompl, fun hemb ↦ hG (by
            rcases hemb with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
            · exact Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ by
                simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using
                  not_iff_not.mpr (f.map_adj_iff x y)⟩⟩
            · exact Or.inr ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ by
                simpa [ColoredBipartiteGraph.bipCompl_adj_iff] using
                  not_iff_not.mpr (f.map_adj_iff x y)⟩⟩)⟩
          left_inv := fun ⟨G, _⟩ ↦ Subtype.ext (ColoredBipartiteGraph.bipCompl_bipCompl G)
          right_inv := fun ⟨G, _⟩ ↦ Subtype.ext (ColoredBipartiteGraph.bipCompl_bipCompl G) }
      exact BipartiteGraphFamily.sliceCard_eq_of_equiv hbi
    rw [heq]; exact hC m n
  have hacycC : H.bipCompl.toSimpleGraph.IsAcyclic :=
    isAcyclic_of_hasAtMostFactorialSpeed_hFree H.bipCompl hfacC
  by_cases ha : a ≤ 2
  · exact Or.inr (Or.inr (embed_doubleStarFStar_of_le_two H ha hacyc hacycC))
  by_cases hb : b ≤ 2
  · have hsw : H.swap.toSimpleGraph.IsAcyclic := by
      let iso : H.swap.toSimpleGraph ≃g H.toSimpleGraph :=
        { toEquiv := Equiv.sumComm (Fin b) (Fin a)
          map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
      intro u c hc; exact hacyc (c.map iso.toHom) (hc.map iso.injective)
    have hswC : H.swap.bipCompl.toSimpleGraph.IsAcyclic := by
      let iso : H.swap.bipCompl.toSimpleGraph ≃g H.bipCompl.toSimpleGraph :=
        { toEquiv := Equiv.sumComm (Fin b) (Fin a)
          map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
      intro u c hc; exact hacycC (c.map iso.toHom) (hc.map iso.injective)
    obtain ⟨p, q, hp, hq, hemb⟩ := embed_doubleStarFStar_of_le_two H.swap hb hsw hswC
    exact Or.inr (Or.inr ⟨p, q, hp, hq, hasInduced_of_swap hemb⟩)
  · have h1 := (card_edges_le_and_connected_of_isAcyclic H (by omega) hacyc).1
    have h2 := (card_edges_le_and_connected_of_isAcyclic H.bipCompl (by omega) hacycC).1
    have hsum := card_edges_add_compl H
    have hab_bound : a * b + 2 ≤ 2 * (a + b) := by omega
    have hcases : (a = 3 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
      have ha4 : a ≤ 4 := by nlinarith
      have hb4 : b ≤ 4 := by nlinarith
      have hnot44 : ¬(a = 4 ∧ b = 4) := by rintro ⟨rfl, rfl⟩; omega
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases embed_of_three_three H hacyc hacycC with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rcases embed_of_three_four H hacyc hacycC with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hsw : H.swap.toSimpleGraph.IsAcyclic := by
        let iso : H.swap.toSimpleGraph ≃g H.toSimpleGraph :=
          { toEquiv := Equiv.sumComm (Fin 3) (Fin 4)
            map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
        intro u c hc; exact hacyc (c.map iso.toHom) (hc.map iso.injective)
      have hswC : H.swap.bipCompl.toSimpleGraph.IsAcyclic := by
        let iso : H.swap.bipCompl.toSimpleGraph ≃g H.bipCompl.toSimpleGraph :=
          { toEquiv := Equiv.sumComm (Fin 3) (Fin 4)
            map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
        intro u c hc; exact hacycC (c.map iso.toHom) (hc.map iso.injective)
      rcases embed_of_three_four H.swap hsw hswC with h | h
      · exact Or.inl (hasInduced_of_swap h)
      · exact Or.inr (Or.inl (hasInduced_of_swap h))

end PaperLib.SimpleGraph

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.EdgeColoring.KernelListColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClassesCore1

@[expose] public section

namespace PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

open SimpleGraph

/-!
# Basic Perfect Graph Classes, Lovász Weak Perfect Graph Theorem, and Double Split Graphs

This module develops the foundational theory of perfect graphs:

1. **Perfection criteria and vertex replication**: characterizations of perfection via
   independent sets meeting all maximum cliques, together with Lovász's replication lemma.
2. **Lovász's Weak Perfect Graph Theorem**: a graph `G` is perfect if and only if its
   complement `Gᶜ` is perfect, proved via clique-expansion and Lovász's replication lemma.
3. **Basic perfect graph classes**: perfection of bipartite graphs, line graphs of bipartite
   graphs, double split graphs, and all their complements.
4. **Odd holes, odd antiholes, and Berge graphs**: definitions and the necessity direction
   that every perfect graph is Berge.
-/

section DoubleSplitGraphs

variable {V : Type*}

/-- A witness that a graph `G` is a *double split graph*: a partition of `V` into four sets
`A₁, A₂, B₁, B₂` such that `A₁, A₂` are independent sets with a (partial) matching between them,
`B₁, B₂` are cliques with a (partial) antimatching between them, `A₁` is complete to `B₁` and
anticomplete to `B₂`, and `A₂` is complete to `B₂` and anticomplete to `B₁`. -/
structure DoubleSplitPartition (G : SimpleGraph V) where
  /-- First independent set. -/
  A₁ : Set V
  /-- Second independent set. -/
  A₂ : Set V
  /-- First clique. -/
  B₁ : Set V
  /-- Second clique. -/
  B₂ : Set V
  /-- The four parts cover `V`. -/
  cover : ∀ v : V, v ∈ A₁ ∨ v ∈ A₂ ∨ v ∈ B₁ ∨ v ∈ B₂
  /-- `A₁` and `A₂` are disjoint. -/
  disj_A₁_A₂ : Disjoint A₁ A₂
  /-- `A₁` and `B₁` are disjoint. -/
  disj_A₁_B₁ : Disjoint A₁ B₁
  /-- `A₁` and `B₂` are disjoint. -/
  disj_A₁_B₂ : Disjoint A₁ B₂
  /-- `A₂` and `B₁` are disjoint. -/
  disj_A₂_B₁ : Disjoint A₂ B₁
  /-- `A₂` and `B₂` are disjoint. -/
  disj_A₂_B₂ : Disjoint A₂ B₂
  /-- `B₁` and `B₂` are disjoint. -/
  disj_B₁_B₂ : Disjoint B₁ B₂
  /-- `A₁` is an independent set. -/
  indep_A₁ : G.IsIndepSet A₁
  /-- `A₂` is an independent set. -/
  indep_A₂ : G.IsIndepSet A₂
  /-- `B₁` is a clique. -/
  clique_B₁ : G.IsClique B₁
  /-- `B₂` is a clique. -/
  clique_B₂ : G.IsClique B₂
  /-- Every vertex in `A₁` has at most one neighbor in `A₂`. -/
  match_A₁ : ∀ a ∈ A₁, ∀ b₁ ∈ A₂, ∀ b₂ ∈ A₂, G.Adj a b₁ → G.Adj a b₂ → b₁ = b₂
  /-- Every vertex in `A₂` has at most one neighbor in `A₁`. -/
  match_A₂ : ∀ b ∈ A₂, ∀ a₁ ∈ A₁, ∀ a₂ ∈ A₁, G.Adj b a₁ → G.Adj b a₂ → a₁ = a₂
  /-- Every vertex in `B₁` has at most one non-neighbor in `B₂`. -/
  antimatch_B₁ : ∀ a ∈ B₁, ∀ b₁ ∈ B₂, ∀ b₂ ∈ B₂, ¬ G.Adj a b₁ → ¬ G.Adj a b₂ → b₁ = b₂
  /-- Every vertex in `B₂` has at most one non-neighbor in `B₁`. -/
  antimatch_B₂ : ∀ b ∈ B₂, ∀ a₁ ∈ B₁, ∀ a₂ ∈ B₁, ¬ G.Adj b a₁ → ¬ G.Adj b a₂ → a₁ = a₂
  /-- `A₁` is complete to `B₁`. -/
  complete_A₁_B₁ : ∀ a ∈ A₁, ∀ b ∈ B₁, G.Adj a b
  /-- `A₁` is anticomplete to `B₂`. -/
  anticomplete_A₁_B₂ : ∀ a ∈ A₁, ∀ b ∈ B₂, ¬ G.Adj a b
  /-- `A₂` is complete to `B₂`. -/
  complete_A₂_B₂ : ∀ a ∈ A₂, ∀ b ∈ B₂, G.Adj a b
  /-- `A₂` is anticomplete to `B₁`. -/
  anticomplete_A₂_B₁ : ∀ a ∈ A₂, ∀ b ∈ B₁, ¬ G.Adj a b

/-- A graph is a *double split graph* if it admits a `DoubleSplitPartition`. -/
def IsDoubleSplit (G : SimpleGraph V) : Prop :=
  Nonempty (DoubleSplitPartition G)

/-- The complement of a double split graph is again a double split graph. -/
theorem IsDoubleSplit.compl {G : SimpleGraph V} (hG : IsDoubleSplit G) :
    IsDoubleSplit Gᶜ := by
  rcases hG with ⟨P⟩
  refine ⟨{
    A₁ := P.B₁
    A₂ := P.B₂
    B₁ := P.A₂
    B₂ := P.A₁
    cover := fun v => by
      rcases P.cover v with h | h | h | h <;> tauto
    disj_A₁_A₂ := P.disj_B₁_B₂
    disj_A₁_B₁ := P.disj_A₂_B₁.symm
    disj_A₁_B₂ := P.disj_A₁_B₁.symm
    disj_A₂_B₁ := P.disj_A₂_B₂.symm
    disj_A₂_B₂ := P.disj_A₁_B₂.symm
    disj_B₁_B₂ := P.disj_A₁_A₂.symm
    indep_A₁ := fun _ hx _ hy hxy h => h.2 (P.clique_B₁ hx hy hxy)
    indep_A₂ := fun _ hx _ hy hxy h => h.2 (P.clique_B₂ hx hy hxy)
    clique_B₁ := fun _ hx _ hy hxy => ⟨hxy, P.indep_A₂ hx hy hxy⟩
    clique_B₂ := fun _ hx _ hy hxy => ⟨hxy, P.indep_A₁ hx hy hxy⟩
    match_A₁ := fun a ha b₁ hb₁ b₂ hb₂ h₁ h₂ =>
      P.antimatch_B₁ a ha b₁ hb₁ b₂ hb₂ h₁.2 h₂.2
    match_A₂ := fun b hb a₁ ha₁ a₂ ha₂ h₁ h₂ =>
      P.antimatch_B₂ b hb a₁ ha₁ a₂ ha₂ h₁.2 h₂.2
    antimatch_B₁ := fun a ha b₁ hb₁ b₂ hb₂ h₁ h₂ => by
      have hne₁ : a ≠ b₁ := fun h => Set.disjoint_left.mp P.disj_A₁_A₂ hb₁ (h ▸ ha)
      have hne₂ : a ≠ b₂ := fun h => Set.disjoint_left.mp P.disj_A₁_A₂ hb₂ (h ▸ ha)
      have hadj₁ : G.Adj a b₁ := by
        by_contra h
        exact h₁ ⟨hne₁, h⟩
      have hadj₂ : G.Adj a b₂ := by
        by_contra h
        exact h₂ ⟨hne₂, h⟩
      exact P.match_A₂ a ha b₁ hb₁ b₂ hb₂ hadj₁ hadj₂
    antimatch_B₂ := fun b hb a₁ ha₁ a₂ ha₂ h₁ h₂ => by
      have hne₁ : b ≠ a₁ := fun h => Set.disjoint_left.mp P.disj_A₁_A₂ hb (h ▸ ha₁)
      have hne₂ : b ≠ a₂ := fun h => Set.disjoint_left.mp P.disj_A₁_A₂ hb (h ▸ ha₂)
      have hadj₁ : G.Adj b a₁ := by
        by_contra h
        exact h₁ ⟨hne₁, h⟩
      have hadj₂ : G.Adj b a₂ := by
        by_contra h
        exact h₂ ⟨hne₂, h⟩
      exact P.match_A₁ b hb a₁ ha₁ a₂ ha₂ hadj₁ hadj₂
    complete_A₁_B₁ := fun a ha b hb =>
      ⟨fun h => Set.disjoint_left.mp P.disj_A₂_B₁ hb (h ▸ ha),
        fun h => P.anticomplete_A₂_B₁ b hb a ha h.symm⟩
    anticomplete_A₁_B₂ := fun a ha b hb h =>
      h.2 (P.complete_A₁_B₁ b hb a ha).symm
    complete_A₂_B₂ := fun a ha b hb =>
      ⟨fun h => Set.disjoint_left.mp P.disj_A₁_B₂ hb (h ▸ ha),
        fun h => P.anticomplete_A₁_B₂ b hb a ha h.symm⟩
    anticomplete_A₂_B₁ := fun a ha b hb h =>
      h.2 (P.complete_A₂_B₂ b hb a ha).symm
  }⟩

/-- Every induced subgraph of a double split graph is a double split graph. -/
lemma IsDoubleSplit.induce {G : SimpleGraph V} (hG : IsDoubleSplit G) (S : Set V) :
    IsDoubleSplit (G.induce S) := by
  rcases hG with ⟨P⟩
  exact ⟨{
    A₁ := Subtype.val ⁻¹' P.A₁
    A₂ := Subtype.val ⁻¹' P.A₂
    B₁ := Subtype.val ⁻¹' P.B₁
    B₂ := Subtype.val ⁻¹' P.B₂
    cover := fun v => P.cover v.1
    disj_A₁_A₂ := P.disj_A₁_A₂.preimage Subtype.val
    disj_A₁_B₁ := P.disj_A₁_B₁.preimage Subtype.val
    disj_A₁_B₂ := P.disj_A₁_B₂.preimage Subtype.val
    disj_A₂_B₁ := P.disj_A₂_B₁.preimage Subtype.val
    disj_A₂_B₂ := P.disj_A₂_B₂.preimage Subtype.val
    disj_B₁_B₂ := P.disj_B₁_B₂.preimage Subtype.val
    indep_A₁ := fun x hx y hy hxy => P.indep_A₁ hx hy (Subtype.coe_ne_coe.mpr hxy)
    indep_A₂ := fun x hx y hy hxy => P.indep_A₂ hx hy (Subtype.coe_ne_coe.mpr hxy)
    clique_B₁ := fun x hx y hy hxy => P.clique_B₁ hx hy (Subtype.coe_ne_coe.mpr hxy)
    clique_B₂ := fun x hx y hy hxy => P.clique_B₂ hx hy (Subtype.coe_ne_coe.mpr hxy)
    match_A₁ := fun a ha b₁ hb₁ b₂ hb₂ h₁ h₂ =>
      Subtype.ext (P.match_A₁ a.1 ha b₁.1 hb₁ b₂.1 hb₂ h₁ h₂)
    match_A₂ := fun b hb a₁ ha₁ a₂ ha₂ h₁ h₂ =>
      Subtype.ext (P.match_A₂ b.1 hb a₁.1 ha₁ a₂.1 ha₂ h₁ h₂)
    antimatch_B₁ := fun a ha b₁ hb₁ b₂ hb₂ h₁ h₂ =>
      Subtype.ext (P.antimatch_B₁ a.1 ha b₁.1 hb₁ b₂.1 hb₂ h₁ h₂)
    antimatch_B₂ := fun b hb a₁ ha₁ a₂ ha₂ h₁ h₂ =>
      Subtype.ext (P.antimatch_B₂ b.1 hb a₁.1 ha₁ a₂.1 ha₂ h₁ h₂)
    complete_A₁_B₁ := fun a ha b hb => P.complete_A₁_B₁ a.1 ha b.1 hb
    anticomplete_A₁_B₂ := fun a ha b hb => P.anticomplete_A₁_B₂ a.1 ha b.1 hb
    complete_A₂_B₂ := fun a ha b hb => P.complete_A₂_B₂ a.1 ha b.1 hb
    anticomplete_A₂_B₁ := fun a ha b hb => P.anticomplete_A₂_B₁ a.1 ha b.1 hb
  }⟩

/-- Lower bounds on the clique number of a finite double split graph in terms of its partition
sizes and the number of non-edges between `B₁` and `B₂`. -/
lemma doubleSplit_cliqueNum_bounds [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : DoubleSplitPartition G)
    (A₁F A₂F B₁F B₂F : Finset V)
    (hA₁ : (A₁F : Set V) = P.A₁) (hA₂ : (A₂F : Set V) = P.A₂)
    (hB₁ : (B₁F : Set V) = P.B₁) (hB₂ : (B₂F : Set V) = P.B₂)
    (B₁₀ : Finset V) (hB₁₀ : B₁₀ = B₁F.filter (fun u => ∃ v ∈ B₂F, ¬ G.Adj u v)) :
    B₁F.card + B₂F.card - B₁₀.card ≤ G.cliqueNum ∧
      (A₁F.Nonempty → B₁F.card + 1 ≤ G.cliqueNum) ∧
      (A₂F.Nonempty → B₂F.card + 1 ≤ G.cliqueNum) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hmemA₁ : ∀ {x}, x ∈ A₁F → x ∈ P.A₁ := fun hx => hA₁ ▸ Finset.mem_coe.mpr hx
  have hmemA₂ : ∀ {x}, x ∈ A₂F → x ∈ P.A₂ := fun hx => hA₂ ▸ Finset.mem_coe.mpr hx
  have hmemB₁ : ∀ {x}, x ∈ B₁F → x ∈ P.B₁ := fun hx => hB₁ ▸ Finset.mem_coe.mpr hx
  have hmemB₂ : ∀ {x}, x ∈ B₂F → x ∈ P.B₂ := fun hx => hB₂ ▸ Finset.mem_coe.mpr hx
  refine ⟨?_, ?_, ?_⟩
  · have hsub : B₁₀ ⊆ B₁F := hB₁₀ ▸ Finset.filter_subset _ B₁F
    have hdisj : Disjoint (B₁F \ B₁₀) B₂F :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        Set.disjoint_left.mp P.disj_B₁_B₂ (hmemB₁ (Finset.mem_sdiff.mp hx1).1) (hmemB₂ hx2)
    have hclique : G.IsClique (((B₁F \ B₁₀) ∪ B₂F : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_union, Finset.coe_sdiff, Set.mem_union, Set.mem_sdiff,
        Finset.mem_coe] at hx hy
      rcases hx with ⟨hx1, hx0⟩ | hx2 <;> rcases hy with ⟨hy1, hy0⟩ | hy2
      · exact P.clique_B₁ (hmemB₁ hx1) (hmemB₁ hy1) hxy
      · rw [hB₁₀, Finset.mem_filter] at hx0
        push Not at hx0
        exact hx0 hx1 y hy2
      · rw [hB₁₀, Finset.mem_filter] at hy0
        push Not at hy0
        exact G.symm.symm _ _ (hy0 hy1 x hx2)
      · exact P.clique_B₂ (hmemB₂ hx2) (hmemB₂ hy2) hxy
    have hle := hclique.card_le_cliqueNum
    have hcard_union : ((B₁F \ B₁₀) ∪ B₂F).card = (B₁F \ B₁₀).card + B₂F.card :=
      Finset.card_union_of_disjoint hdisj
    have hcard_sdiff : (B₁F \ B₁₀).card + B₁₀.card = B₁F.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    omega
  · rintro ⟨a, ha⟩
    have ha_not : a ∉ B₁F := fun h =>
      Set.disjoint_left.mp P.disj_A₁_B₁ (hmemA₁ ha) (hmemB₁ h)
    have hclique : G.IsClique ((insert a B₁F : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact P.complete_A₁_B₁ _ (hmemA₁ ha) _ (hmemB₁ hy)
      · exact G.symm.symm _ _ (P.complete_A₁_B₁ _ (hmemA₁ ha) _ (hmemB₁ hx))
      · exact P.clique_B₁ (hmemB₁ hx) (hmemB₁ hy) hxy
    have hle := hclique.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem ha_not] at hle
    exact hle
  · rintro ⟨a, ha⟩
    have ha_not : a ∉ B₂F := fun h =>
      Set.disjoint_left.mp P.disj_A₂_B₂ (hmemA₂ ha) (hmemB₂ h)
    have hclique : G.IsClique ((insert a B₂F : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact P.complete_A₂_B₂ _ (hmemA₂ ha) _ (hmemB₂ hy)
      · exact G.symm.symm _ _ (P.complete_A₂_B₂ _ (hmemA₂ ha) _ (hmemB₂ hx))
      · exact P.clique_B₂ (hmemB₂ hx) (hmemB₂ hy) hxy
    have hle := hclique.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem ha_not] at hle
    exact hle

/-- Enumeration of the antimatching between `B₁` and `B₂` in a finite double split graph:
we can index the matched non-edge pairs by `Fin m` and the remaining vertices of `B₁` and `B₂`
by `Fin (|B₁| - m)` and `Fin (|B₂| - m)`. -/
lemma doubleSplit_antimatching_decomp [Finite V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (P : DoubleSplitPartition G)
    (B₁F B₂F : Finset V)
    (hB₁ : (B₁F : Set V) = P.B₁) (hB₂ : (B₂F : Set V) = P.B₂) :
    ∃ (m : ℕ) (B₁₀ B₂₀ : Finset V) (e₁ : B₁₀ ≃ Fin m) (e₂ : B₂₀ ≃ Fin m),
      B₁₀ ⊆ B₁F ∧ B₂₀ ⊆ B₂F ∧
      B₁₀ = B₁F.filter (fun u => ∃ v ∈ B₂F, ¬ G.Adj u v) ∧
      ∀ u ∈ B₁F, ∀ v ∈ B₂F,
        ¬ G.Adj u v ↔ ∃ (hu : u ∈ B₁₀) (hv : v ∈ B₂₀), e₁ ⟨u, hu⟩ = e₂ ⟨v, hv⟩ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let B₁₀ : Finset V := B₁F.filter (fun u => ∃ v ∈ B₂F, ¬ G.Adj u v)
  let B₂₀ : Finset V := B₂F.filter (fun v => ∃ u ∈ B₁F, ¬ G.Adj u v)
  have hB₁₀_sub : B₁₀ ⊆ B₁F := Finset.filter_subset _ _
  have hB₂₀_sub : B₂₀ ⊆ B₂F := Finset.filter_subset _ _
  let toFun : B₁₀ → B₂₀ := fun x =>
    let hex : ∃ v ∈ B₂F, ¬ G.Adj x.1 v := (Finset.mem_filter.mp x.2).2
    ⟨hex.choose, Finset.mem_filter.mpr ⟨hex.choose_spec.1, x.1, hB₁₀_sub x.2, hex.choose_spec.2⟩⟩
  let invFun : B₂₀ → B₁₀ := fun y =>
    let hex : ∃ u ∈ B₁F, ¬ G.Adj u y.1 := (Finset.mem_filter.mp y.2).2
    ⟨hex.choose, Finset.mem_filter.mpr ⟨hex.choose_spec.1, y.1, hB₂₀_sub y.2, hex.choose_spec.2⟩⟩
  have htoFun : ∀ x : B₁₀, ¬ G.Adj x.1 (toFun x).1 := fun x =>
    ((Finset.mem_filter.mp x.2).2).choose_spec.2
  have hinvFun : ∀ y : B₂₀, ¬ G.Adj (invFun y).1 y.1 := fun y =>
    ((Finset.mem_filter.mp y.2).2).choose_spec.2
  let f : B₁₀ ≃ B₂₀ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        apply Subtype.ext
        have hy := htoFun x
        have hx' := hinvFun (toFun x)
        exact P.antimatch_B₂ (toFun x).1 (by rw [← hB₂]; exact hB₂₀_sub (toFun x).2)
          (invFun (toFun x)).1 (by rw [← hB₁]; exact hB₁₀_sub (invFun (toFun x)).2)
          x.1 (by rw [← hB₁]; exact hB₁₀_sub x.2)
          (fun h => hx' h.symm) (fun h => hy h.symm)
      right_inv := fun y => by
        apply Subtype.ext
        have hx := hinvFun y
        have hy' := htoFun (invFun y)
        exact P.antimatch_B₁ (invFun y).1 (by rw [← hB₁]; exact hB₁₀_sub (invFun y).2)
          (toFun (invFun y)).1 (by rw [← hB₂]; exact hB₂₀_sub (toFun (invFun y)).2)
          y.1 (by rw [← hB₂]; exact hB₂₀_sub y.2)
          hy' hx }
  let e₁ : B₁₀ ≃ Fin (Fintype.card B₁₀) := Fintype.equivFin B₁₀
  let e₂ : B₂₀ ≃ Fin (Fintype.card B₁₀) := f.symm.trans e₁
  refine ⟨Fintype.card B₁₀, B₁₀, B₂₀, e₁, e₂, hB₁₀_sub, hB₂₀_sub, rfl, ?_⟩
  intro u hu v hv
  constructor
  · intro huv
    have hu₀ : u ∈ B₁₀ := Finset.mem_filter.mpr ⟨hu, v, hv, huv⟩
    have hv₀ : v ∈ B₂₀ := Finset.mem_filter.mpr ⟨hv, u, hu, huv⟩
    refine ⟨hu₀, hv₀, ?_⟩
    change e₁ ⟨u, hu₀⟩ = e₁ (f.symm ⟨v, hv₀⟩)
    congr 1
    rw [Equiv.eq_symm_apply]
    apply Subtype.ext
    exact P.antimatch_B₁ u (by rw [← hB₁]; exact hu)
      (toFun ⟨u, hu₀⟩).1 (by rw [← hB₂]; exact hB₂₀_sub (toFun ⟨u, hu₀⟩).2)
      v (by rw [← hB₂]; exact hv)
      (htoFun ⟨u, hu₀⟩) huv
  · rintro ⟨hu₀, hv₀, heq⟩
    have hfeq : f ⟨u, hu₀⟩ = ⟨v, hv₀⟩ := by
      rw [← Equiv.eq_symm_apply]
      exact e₁.injective heq
    have hval : (toFun ⟨u, hu₀⟩).1 = v := congrArg Subtype.val hfeq
    rw [← hval]
    exact htoFun ⟨u, hu₀⟩

/-- A double split graph with empty `B₁` and `B₂` is 2-colorable, hence `cliqueNum`-colorable. -/
lemma doubleSplit_colorable_of_empty_B [Finite V] {G : SimpleGraph V}
    (P : DoubleSplitPartition G) (hB₁ : P.B₁ = ∅) (hB₂ : P.B₂ = ∅) :
    G.Colorable G.cliqueNum := by
  classical
  have h2 : G.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ P.A₁ then (0 : Fin 2) else 1) ?_⟩
    intro u v huv hc
    by_cases hu : u ∈ P.A₁ <;> by_cases hv : v ∈ P.A₁
    · exact P.indep_A₁ hu hv huv.ne huv
    · simp [hu, hv] at hc
    · simp [hu, hv] at hc
    · have hu₂ : u ∈ P.A₂ := by
        rcases P.cover u with h | h | h | h
        · exact (hu h).elim
        · exact h
        · rw [hB₁] at h; exact h.elim
        · rw [hB₂] at h; exact h.elim
      have hv₂ : v ∈ P.A₂ := by
        rcases P.cover v with h | h | h | h
        · exact (hv h).elim
        · exact h
        · rw [hB₁] at h; exact h.elim
        · rw [hB₂] at h; exact h.elim
      exact P.indep_A₂ hu₂ hv₂ huv.ne huv
  have := Fintype.ofFinite V
  have hbdd : BddAbove {n | ∃ s : Finset V, G.IsNClique n s} :=
    ⟨Fintype.card V, by rintro n ⟨s, hs⟩; rw [← hs.card_eq]; exact s.card_le_univ⟩
  by_cases h2le : 2 ≤ G.cliqueNum
  · exact h2.mono h2le
  · by_cases h0 : G.cliqueNum = 0
    · have hempty : ∀ v : V, False := by
        intro v
        have h1le : 1 ≤ G.cliqueNum :=
          le_csSup hbdd ⟨{v}, ⟨by simp [SimpleGraph.isClique_iff], Finset.card_singleton v⟩⟩
        omega
      exact ⟨SimpleGraph.Coloring.mk (fun v => (hempty v).elim) (fun {v} => (hempty v).elim)⟩
    · have h1 : G.cliqueNum = 1 := by omega
      have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
        intro u v huv
        have h2le' : 2 ≤ G.cliqueNum :=
          le_csSup hbdd ⟨{u, v}, ⟨by
            intro x hx y hy hxy
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [huv.symm],
            Finset.card_pair huv.ne⟩⟩
        omega
      rw [h1]
      exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) (fun huv => (hnoedge _ _ huv).elim)⟩

/-- Coloring a finite double split graph when `B₁` and `B₂` are complete to each other (`m = 0`)
and at least one of `B₁`, `B₂` is nonempty. -/
lemma doubleSplit_colorable_of_complete_B [Finite V] {G : SimpleGraph V}
    (P : DoubleSplitPartition G)
    (hcomp : ∀ u ∈ P.B₁, ∀ v ∈ P.B₂, G.Adj u v) (hne : P.B₁.Nonempty ∨ P.B₂.Nonempty) :
    G.Colorable G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set A₁F : Finset V := P.A₁.toFinset
  set A₂F : Finset V := P.A₂.toFinset
  set B₁F : Finset V := P.B₁.toFinset
  set B₂F : Finset V := P.B₂.toFinset
  have hA₁ : (A₁F : Set V) = P.A₁ := Set.coe_toFinset P.A₁
  have hA₂ : (A₂F : Set V) = P.A₂ := Set.coe_toFinset P.A₂
  have hB₁ : (B₁F : Set V) = P.B₁ := Set.coe_toFinset P.B₁
  have hB₂ : (B₂F : Set V) = P.B₂ := Set.coe_toFinset P.B₂
  set B₁₀ : Finset V := B₁F.filter (fun u => ∃ v ∈ B₂F, ¬ G.Adj u v)
  have hB₁₀_empty : B₁₀ = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [Finset.mem_filter] at hu
    rcases hu with ⟨hu₁, v, hv₂, hnadj⟩
    exact hnadj (hcomp u (hB₁ ▸ hu₁) v (hB₂ ▸ hv₂))
  have hbounds := doubleSplit_cliqueNum_bounds P A₁F A₂F B₁F B₂F hA₁ hA₂ hB₁ hB₂ B₁₀ rfl
  rw [hB₁₀_empty, Finset.card_empty, Nat.sub_zero] at hbounds
  rcases hbounds with ⟨hB_le, hA₁_le, hA₂_le⟩
  let e₁ : B₁F ≃ Fin B₁F.card := B₁F.equivFin
  let e₂ : B₂F ≃ Fin B₂F.card := B₂F.equivFin
  suffices ∃ f : V → ℕ, (∀ v, f v < G.cliqueNum) ∧ (∀ u v, G.Adj u v → f u ≠ f v) by
    rcases this with ⟨f, hlt, hvalid⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨f v, hlt v⟩) fun h heq =>
      hvalid _ _ h (congrArg Fin.val heq)⟩
  have hmemA₂ : ∀ v, v ∉ B₁F → v ∉ B₂F → v ∉ A₁F → v ∈ P.A₂ := by
    intro v h1 h2 h3
    rcases P.cover v with h | h | h | h
    · exact absurd (Set.mem_toFinset.mpr h) h3
    · exact h
    · exact absurd (Set.mem_toFinset.mpr h) h1
    · exact absurd (Set.mem_toFinset.mpr h) h2
  by_cases hb₁ : 0 < B₁F.card
  · refine ⟨fun v =>
      if hv₁ : v ∈ B₁F then (e₁ ⟨v, hv₁⟩).val
      else if hv₂ : v ∈ B₂F then B₁F.card + (e₂ ⟨v, hv₂⟩).val
      else if v ∈ A₁F then B₁F.card
      else 0, ?_, ?_⟩
    · intro v
      by_cases hv₁ : v ∈ B₁F
      · simp only [hv₁, ↓reduceDIte]
        have := (e₁ ⟨v, hv₁⟩).isLt
        omega
      · by_cases hv₂ : v ∈ B₂F
        · simp only [hv₁, hv₂, ↓reduceDIte]
          have := (e₂ ⟨v, hv₂⟩).isLt
          omega
        · by_cases hvA₁ : v ∈ A₁F
          · simp only [hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
            have := hA₁_le ⟨v, hvA₁⟩
            omega
          · simp only [hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
            omega
    · intro u v hadj
      by_cases hu₁ : u ∈ B₁F
      · by_cases hv₁ : v ∈ B₁F
        · simp only [hu₁, hv₁, ↓reduceDIte]
          intro heq
          have := e₁.injective (Fin.ext heq)
          exact G.ne_of_adj hadj (congrArg Subtype.val this)
        · by_cases hv₂ : v ∈ B₂F
          · simp only [hu₁, hv₁, hv₂, ↓reduceDIte]
            have := (e₁ ⟨u, hu₁⟩).isLt
            omega
          · by_cases hvA₁ : v ∈ A₁F
            · simp only [hu₁, hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
              have := (e₁ ⟨u, hu₁⟩).isLt
              omega
            · exact absurd hadj.symm (P.anticomplete_A₂_B₁ v (hmemA₂ v hv₁ hv₂ hvA₁) u (hB₁ ▸ hu₁))
      · by_cases hu₂ : u ∈ B₂F
        · by_cases hv₁ : v ∈ B₁F
          · simp only [hu₁, hu₂, hv₁, ↓reduceDIte]
            have := (e₁ ⟨v, hv₁⟩).isLt
            omega
          · by_cases hv₂ : v ∈ B₂F
            · simp only [hu₁, hu₂, hv₁, hv₂, ↓reduceDIte]
              intro heq
              have heq' : (e₂ ⟨u, hu₂⟩).val = (e₂ ⟨v, hv₂⟩).val := by omega
              have := e₂.injective (Fin.ext heq')
              exact G.ne_of_adj hadj (congrArg Subtype.val this)
            · by_cases hvA₁ : v ∈ A₁F
              · exact absurd hadj.symm (P.anticomplete_A₁_B₂ v (hA₁ ▸ hvA₁) u (hB₂ ▸ hu₂))
              · simp only [hu₁, hu₂, hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
                omega
        · by_cases huA₁ : u ∈ A₁F
          · by_cases hv₁ : v ∈ B₁F
            · simp only [hu₁, hu₂, huA₁, hv₁, ↓reduceDIte, ↓reduceIte]
              have := (e₁ ⟨v, hv₁⟩).isLt
              omega
            · by_cases hv₂ : v ∈ B₂F
              · exact absurd hadj (P.anticomplete_A₁_B₂ u (hA₁ ▸ huA₁) v (hB₂ ▸ hv₂))
              · by_cases hvA₁ : v ∈ A₁F
                · exact absurd hadj (P.indep_A₁ (hA₁ ▸ huA₁) (hA₁ ▸ hvA₁) (G.ne_of_adj hadj))
                · simp only [hu₁, hu₂, huA₁, hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
                  omega
          · have huA₂ : u ∈ P.A₂ := hmemA₂ u hu₁ hu₂ huA₁
            by_cases hv₁ : v ∈ B₁F
            · exact absurd hadj (P.anticomplete_A₂_B₁ u huA₂ v (hB₁ ▸ hv₁))
            · by_cases hv₂ : v ∈ B₂F
              · simp only [hu₁, hu₂, huA₁, hv₁, hv₂, ↓reduceDIte, ↓reduceIte]
                omega
              · by_cases hvA₁ : v ∈ A₁F
                · simp only [hu₁, hu₂, huA₁, hv₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
                  omega
                · exact absurd hadj (P.indep_A₂ huA₂ (hmemA₂ v hv₁ hv₂ hvA₁) (G.ne_of_adj hadj))
  · have hB₁_empty : B₁F = ∅ := Finset.card_eq_zero.mp (by omega)
    have hb₂ : 0 < B₂F.card := by
      rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
      · have : x ∈ B₁F := Set.mem_toFinset.mpr hx
        rw [hB₁_empty] at this
        exact absurd this (Finset.notMem_empty x)
      · exact Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx⟩
    have hnotB₁ : ∀ v, v ∉ B₁F
        := fun v hv => by rw [hB₁_empty] at hv; exact Finset.notMem_empty v hv
    refine ⟨fun v =>
      if hv₂ : v ∈ B₂F then (e₂ ⟨v, hv₂⟩).val
      else if v ∈ A₁F then 0
      else B₂F.card, ?_, ?_⟩
    · intro v
      by_cases hv₂ : v ∈ B₂F
      · simp only [hv₂, ↓reduceDIte]
        have := (e₂ ⟨v, hv₂⟩).isLt
        omega
      · by_cases hvA₁ : v ∈ A₁F
        · simp only [hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
          omega
        · simp only [hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
          have hvA₂ : v ∈ A₂F := Set.mem_toFinset.mpr (hmemA₂ v (hnotB₁ v) hv₂ hvA₁)
          have := hA₂_le ⟨v, hvA₂⟩
          omega
    · intro u v hadj
      by_cases hu₂ : u ∈ B₂F
      · by_cases hv₂ : v ∈ B₂F
        · simp only [hu₂, hv₂, ↓reduceDIte]
          intro heq
          have := e₂.injective (Fin.ext heq)
          exact G.ne_of_adj hadj (congrArg Subtype.val this)
        · by_cases hvA₁ : v ∈ A₁F
          · exact absurd hadj.symm (P.anticomplete_A₁_B₂ v (hA₁ ▸ hvA₁) u (hB₂ ▸ hu₂))
          · simp only [hu₂, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
            have := (e₂ ⟨u, hu₂⟩).isLt
            omega
      · by_cases huA₁ : u ∈ A₁F
        · by_cases hv₂ : v ∈ B₂F
          · exact absurd hadj (P.anticomplete_A₁_B₂ u (hA₁ ▸ huA₁) v (hB₂ ▸ hv₂))
          · by_cases hvA₁ : v ∈ A₁F
            · exact absurd hadj (P.indep_A₁ (hA₁ ▸ huA₁) (hA₁ ▸ hvA₁) (G.ne_of_adj hadj))
            · simp only [hu₂, huA₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
              omega
        · have huA₂ : u ∈ P.A₂ := hmemA₂ u (hnotB₁ u) hu₂ huA₁
          by_cases hv₂ : v ∈ B₂F
          · simp only [hu₂, huA₁, hv₂, ↓reduceDIte, ↓reduceIte]
            have := (e₂ ⟨v, hv₂⟩).isLt
            omega
          · by_cases hvA₁ : v ∈ A₁F
            · simp only [hu₂, huA₁, hv₂, hvA₁, ↓reduceDIte, ↓reduceIte]
              omega
            · exact absurd hadj (P.indep_A₂ huA₂ (hmemA₂ v (hnotB₁ v) hv₂ hvA₁) (G.ne_of_adj hadj))

/-- Coloring a finite double split graph when the antimatching has size `m ≥ 1` and
`|B₁| + |B₂| - m < G.cliqueNum` (shifted coloring of the first non-edge pair). -/
lemma doubleSplit_colorable_of_antimatch_lt [Finite V] {G : SimpleGraph V}
    (P : DoubleSplitPartition G)
    {B₁F B₂F B₁₀ B₂₀ : Finset V} {m : ℕ} (e₁ : B₁₀ ≃ Fin m) (e₂ : B₂₀ ≃ Fin m)
    (hB₁ : (B₁F : Set V) = P.B₁) (hB₂ : (B₂F : Set V) = P.B₂)
    (hsub₁ : B₁₀ ⊆ B₁F) (hsub₂ : B₂₀ ⊆ B₂F)
    (hanti : ∀ u ∈ B₁F, ∀ v ∈ B₂F,
      ¬ G.Adj u v ↔ ∃ (hu : u ∈ B₁₀) (hv : v ∈ B₂₀), e₁ ⟨u, hu⟩ = e₂ ⟨v, hv⟩)
    (hm : 1 ≤ m) (hlt : B₁F.card + B₂F.card - m < G.cliqueNum) :
    G.Colorable G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hm₁ : B₁₀.card = m := by simpa using Fintype.card_congr e₁
  have hm₂ : B₂₀.card = m := by simpa using Fintype.card_congr e₂
  have hcard₁ : (B₁F \ B₁₀).card + B₁₀.card = B₁F.card :=
    Finset.card_sdiff_add_card_eq_card hsub₁
  have hcard₂ : (B₂F \ B₂₀).card + B₂₀.card = B₂F.card :=
    Finset.card_sdiff_add_card_eq_card hsub₂
  let f₁ : ↥(B₁F \ B₁₀) ≃ Fin (B₁F \ B₁₀).card := (B₁F \ B₁₀).equivFin
  let f₂ : ↥(B₂F \ B₂₀) ≃ Fin (B₂F \ B₂₀).card := (B₂F \ B₂₀).equivFin
  let top : ℕ := B₁F.card + B₂F.card - m
  let c : V → ℕ := fun v =>
    if hv₁₀ : v ∈ B₁₀ then (e₁ ⟨v, hv₁₀⟩).val
    else if hv₁ : v ∈ B₁F then m + (f₁ ⟨v, Finset.mem_sdiff.mpr ⟨hv₁, hv₁₀⟩⟩).val
    else if hv₂₀ : v ∈ B₂₀ then
      if (e₂ ⟨v, hv₂₀⟩).val = 0 then top else (e₂ ⟨v, hv₂₀⟩).val
    else if hv₂ : v ∈ B₂F then B₁F.card + (f₂ ⟨v, Finset.mem_sdiff.mpr ⟨hv₂, hv₂₀⟩⟩).val
    else if v ∈ P.A₁ then top
    else 0
  have hc_le : ∀ v, c v ≤ top := by
    intro v
    dsimp only [c, top]
    split_ifs with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · have := (e₁ ⟨v, hv₁₀⟩).isLt; omega
    · have := (f₁ ⟨v, Finset.mem_sdiff.mpr ⟨hv₁, hv₁₀⟩⟩).isLt; omega
    · omega
    · have := (e₂ ⟨v, hv₂₀⟩).isLt; omega
    · have := (f₂ ⟨v, Finset.mem_sdiff.mpr ⟨hv₂, hv₂₀⟩⟩).isLt; omega
    · omega
    · omega
  have hc_lt : ∀ v, c v < G.cliqueNum := fun v => lt_of_le_of_lt (hc_le v) hlt
  have hc_zero : ∀ v, c v = 0 → (∃ hv : v ∈ B₁₀, (e₁ ⟨v, hv⟩).val = 0) ∨ v ∈ P.A₂ := by
    intro v hv
    dsimp only [c, top] at hv
    split_ifs at hv with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · exact Or.inl ⟨hv₁₀, hv⟩
    · omega
    · omega
    · exact (he₂ hv).elim
    · omega
    · omega
    · rcases P.cover v with h | h | h | h
      · exact (hvA₁ h).elim
      · exact Or.inr h
      · exact (hv₁ (by simpa [← hB₁] using h)).elim
      · exact (hv₂ (by simpa [← hB₂] using h)).elim
  have hc_mid : ∀ v, 1 ≤ c v → c v < m →
      (∃ hv : v ∈ B₁₀, (e₁ ⟨v, hv⟩).val = c v) ∨ (∃ hv : v ∈ B₂₀, (e₂ ⟨v, hv⟩).val = c v) := by
    intro v h1 h2
    dsimp only [c, top] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · exact Or.inl ⟨hv₁₀, rfl⟩
    · omega
    · omega
    · exact Or.inr ⟨hv₂₀, rfl⟩
    · omega
    · omega
    · omega
  have hc_B₁ : ∀ v, m ≤ c v → c v < B₁F.card →
      ∃ hv : v ∈ B₁F \ B₁₀, m + (f₁ ⟨v, hv⟩).val = c v := by
    intro v h1 h2
    dsimp only [c, top] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · have := (e₁ ⟨v, hv₁₀⟩).isLt; omega
    · exact ⟨Finset.mem_sdiff.mpr ⟨hv₁, hv₁₀⟩, rfl⟩
    · omega
    · have := (e₂ ⟨v, hv₂₀⟩).isLt; omega
    · omega
    · omega
    · omega
  have hc_B₂ : ∀ v, B₁F.card ≤ c v → c v < top →
      ∃ hv : v ∈ B₂F \ B₂₀, B₁F.card + (f₂ ⟨v, hv⟩).val = c v := by
    intro v h1 h2
    dsimp only [c, top] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢ with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · have := (e₁ ⟨v, hv₁₀⟩).isLt; omega
    · have := (f₁ ⟨v, Finset.mem_sdiff.mpr ⟨hv₁, hv₁₀⟩⟩).isLt; omega
    · omega
    · have := (e₂ ⟨v, hv₂₀⟩).isLt; omega
    · exact ⟨Finset.mem_sdiff.mpr ⟨hv₂, hv₂₀⟩, rfl⟩
    · omega
    · omega
  have hc_top : ∀ v, c v = top → (∃ hv : v ∈ B₂₀, (e₂ ⟨v, hv⟩).val = 0) ∨ v ∈ P.A₁ := by
    intro v hv
    dsimp only [c, top] at hv
    split_ifs at hv with hv₁₀ hv₁ hv₂₀ he₂ hv₂ hvA₁
    · have := (e₁ ⟨v, hv₁₀⟩).isLt; omega
    · have := (f₁ ⟨v, Finset.mem_sdiff.mpr ⟨hv₁, hv₁₀⟩⟩).isLt; omega
    · exact Or.inl ⟨hv₂₀, he₂⟩
    · have := (e₂ ⟨v, hv₂₀⟩).isLt; omega
    · have := (f₂ ⟨v, Finset.mem_sdiff.mpr ⟨hv₂, hv₂₀⟩⟩).isLt; omega
    · exact Or.inr hvA₁
    · omega
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨c v, hc_lt v⟩) ?_⟩
  intro u v huv heq
  have hce : c u = c v := congrArg Fin.val heq
  have hle : c u ≤ top := hc_le u
  by_cases h0 : c u = 0
  · rcases hc_zero u h0 with ⟨hu, heu⟩ | hu
    · rcases hc_zero v (hce ▸ h0) with ⟨hv, hev⟩ | hv
      · have : (⟨u, hu⟩ : ↥B₁₀) = ⟨v, hv⟩ := e₁.injective (Fin.ext (by omega))
        exact huv.ne (congrArg Subtype.val this)
      · exact P.anticomplete_A₂_B₁ v hv u (hB₁ ▸ Finset.mem_coe.mpr (hsub₁ hu)) huv.symm
    · rcases hc_zero v (hce ▸ h0) with ⟨hv, _⟩ | hv
      · exact P.anticomplete_A₂_B₁ u hu v (hB₁ ▸ Finset.mem_coe.mpr (hsub₁ hv)) huv
      · exact P.indep_A₂ hu hv huv.ne huv
  · by_cases hmid : c u < m
    · rcases hc_mid u (by omega) hmid with ⟨hu, heu⟩ | ⟨hu, heu⟩
      · rcases hc_mid v (by omega) (hce ▸ hmid) with ⟨hv, hev⟩ | ⟨hv, hev⟩
        · have : (⟨u, hu⟩ : ↥B₁₀) = ⟨v, hv⟩ := e₁.injective (Fin.ext (by omega))
          exact huv.ne (congrArg Subtype.val this)
        · exact ((hanti u (hsub₁ hu) v (hsub₂ hv)).mpr ⟨hu, hv, Fin.ext (by omega)⟩) huv
      · rcases hc_mid v (by omega) (hce ▸ hmid) with ⟨hv, hev⟩ | ⟨hv, hev⟩
        · exact ((hanti v (hsub₁ hv) u (hsub₂ hu)).mpr ⟨hv, hu, Fin.ext (by omega)⟩) huv.symm
        · have : (⟨u, hu⟩ : ↥B₂₀) = ⟨v, hv⟩ := e₂.injective (Fin.ext (by omega))
          exact huv.ne (congrArg Subtype.val this)
    · by_cases hB₁c : c u < B₁F.card
      · rcases hc_B₁ u (by omega) hB₁c with ⟨hu, hfu⟩
        rcases hc_B₁ v (by omega) (hce ▸ hB₁c) with ⟨hv, hfv⟩
        have : (⟨u, hu⟩ : ↥(B₁F \ B₁₀)) = ⟨v, hv⟩ := f₁.injective (Fin.ext (by omega))
        exact huv.ne (congrArg Subtype.val this)
      · by_cases hB₂c : c u < top
        · rcases hc_B₂ u (by omega) hB₂c with ⟨hu, hfu⟩
          rcases hc_B₂ v (by omega) (hce ▸ hB₂c) with ⟨hv, hfv⟩
          have : (⟨u, hu⟩ : ↥(B₂F \ B₂₀)) = ⟨v, hv⟩ := f₂.injective (Fin.ext (by omega))
          exact huv.ne (congrArg Subtype.val this)
        · have htop : c u = top := by omega
          rcases hc_top u htop with ⟨hu, heu⟩ | hu
          · rcases hc_top v (hce ▸ htop) with ⟨hv, hev⟩ | hv
            · have : (⟨u, hu⟩ : ↥B₂₀) = ⟨v, hv⟩ := e₂.injective (Fin.ext (by omega))
              exact huv.ne (congrArg Subtype.val this)
            · exact P.anticomplete_A₁_B₂ v hv u (hB₂ ▸ Finset.mem_coe.mpr (hsub₂ hu)) huv.symm
          · rcases hc_top v (hce ▸ htop) with ⟨hv, _⟩ | hv
            · exact P.anticomplete_A₁_B₂ u hu v (hB₂ ▸ Finset.mem_coe.mpr (hsub₂ hv)) huv
            · exact P.indep_A₁ hu hv huv.ne huv

/-- Coloring a finite double split graph when the antimatching has size `m ≥ 1` and
`|B₁| + |B₂| - m = G.cliqueNum` (unshifted coloring). -/
lemma doubleSplit_colorable_of_antimatch_eq [Finite V] {G : SimpleGraph V}
    (P : DoubleSplitPartition G)
    {B₁F B₂F B₁₀ B₂₀ : Finset V} {m : ℕ} (e₁ : B₁₀ ≃ Fin m) (e₂ : B₂₀ ≃ Fin m)
    (hB₁ : (B₁F : Set V) = P.B₁) (hB₂ : (B₂F : Set V) = P.B₂)
    (hsub₁ : B₁₀ ⊆ B₁F) (hsub₂ : B₂₀ ⊆ B₂F)
    (hanti : ∀ u ∈ B₁F, ∀ v ∈ B₂F,
      ¬ G.Adj u v ↔ ∃ (hu : u ∈ B₁₀) (hv : v ∈ B₂₀), e₁ ⟨u, hu⟩ = e₂ ⟨v, hv⟩)
    (_hm : 1 ≤ m) (heq : B₁F.card + B₂F.card - m = G.cliqueNum) :
    G.Colorable G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hm₁ : B₁₀.card = m := by
    simpa using Fintype.card_congr e₁
  have hm₂ : B₂₀.card = m := by
    simpa using Fintype.card_congr e₂
  have hm_le_b₁ : m ≤ B₁F.card := hm₁ ▸ Finset.card_le_card hsub₁
  have hm_le_b₂ : m ≤ B₂F.card := hm₂ ▸ Finset.card_le_card hsub₂
  have hcard_diff₁ : Fintype.card ↥(B₁F \ B₁₀) = B₁F.card - m := by
    have h := Finset.card_sdiff_add_card_eq_card hsub₁
    rw [Fintype.card_coe]
    omega
  have hcard_diff₂ : Fintype.card ↥(B₂F \ B₂₀) = B₂F.card - m := by
    have h := Finset.card_sdiff_add_card_eq_card hsub₂
    rw [Fintype.card_coe]
    omega
  let f₁ : ↥(B₁F \ B₁₀) ≃ Fin (B₁F.card - m) := Fintype.equivFinOfCardEq hcard_diff₁
  let f₂ : ↥(B₂F \ B₂₀) ≃ Fin (B₂F.card - m) := Fintype.equivFinOfCardEq hcard_diff₂
  have hbounds := doubleSplit_cliqueNum_bounds P P.A₁.toFinset P.A₂.toFinset B₁F B₂F
    (Set.coe_toFinset _) (Set.coe_toFinset _) hB₁ hB₂
    (B₁F.filter (fun u => ∃ v ∈ B₂F, ¬ G.Adj u v)) rfl
  have hA₁_bound : ∀ v ∈ P.A₁, B₁F.card + 1 ≤ G.cliqueNum :=
    fun v hv => hbounds.2.1 ⟨v, Set.mem_toFinset.mpr hv⟩
  have hA₂_bound : ∀ v ∈ P.A₂, B₂F.card + 1 ≤ G.cliqueNum :=
    fun v hv => hbounds.2.2 ⟨v, Set.mem_toFinset.mpr hv⟩
  have mem_B₁F : ∀ {v}, v ∈ P.B₁ ↔ v ∈ B₁F := by
    intro v; rw [← hB₁, Finset.mem_coe]
  have mem_B₂F : ∀ {v}, v ∈ P.B₂ ↔ v ∈ B₂F := by
    intro v; rw [← hB₂, Finset.mem_coe]
  let col : V → ℕ := fun v =>
    if hv : v ∈ B₁₀ then (e₁ ⟨v, hv⟩).val
    else if hv : v ∈ B₁F \ B₁₀ then m + (f₁ ⟨v, hv⟩).val
    else if hv : v ∈ B₂₀ then (e₂ ⟨v, hv⟩).val
    else if hv : v ∈ B₂F \ B₂₀ then B₁F.card + (f₂ ⟨v, hv⟩).val
    else if v ∈ P.A₁ then B₁F.card
    else m
  have hcol_B₁₀ : ∀ {v} (hv : v ∈ B₁₀), col v = (e₁ ⟨v, hv⟩).val := by
    intro v hv
    simp only [col, dite_eq_left hv]
  have hcol_B₁_diff : ∀ {v} (hv : v ∈ B₁F \ B₁₀), col v = m + (f₁ ⟨v, hv⟩).val := by
    intro v hv
    have hv₀ : v ∉ B₁₀ := (Finset.mem_sdiff.mp hv).2
    simp only [col, dite_eq_right hv₀, dite_eq_left hv]
  have hcol_B₂₀ : ∀ {v} (hv : v ∈ B₂₀), col v = (e₂ ⟨v, hv⟩).val := by
    intro v hv
    have hvB₂ : v ∈ P.B₂ := mem_B₂F.mpr (hsub₂ hv)
    have hvB₁ : v ∉ B₁F := fun h => Set.disjoint_left.mp P.disj_B₁_B₂ (mem_B₁F.mpr h) hvB₂
    have hv₁₀ : v ∉ B₁₀ := fun h => hvB₁ (hsub₁ h)
    have hv₁d : v ∉ B₁F \ B₁₀ := fun h => hvB₁ (Finset.mem_sdiff.mp h).1
    simp only [col, dite_eq_right hv₁₀, dite_eq_right hv₁d, dite_eq_left hv]
  have hcol_B₂_diff : ∀ {v} (hv : v ∈ B₂F \ B₂₀), col v = B₁F.card + (f₂ ⟨v, hv⟩).val := by
    intro v hv
    have hvB₂ : v ∈ P.B₂ := mem_B₂F.mpr (Finset.mem_sdiff.mp hv).1
    have hvB₁ : v ∉ B₁F := fun h => Set.disjoint_left.mp P.disj_B₁_B₂ (mem_B₁F.mpr h) hvB₂
    have hv₁₀ : v ∉ B₁₀ := fun h => hvB₁ (hsub₁ h)
    have hv₁d : v ∉ B₁F \ B₁₀ := fun h => hvB₁ (Finset.mem_sdiff.mp h).1
    have hv₂₀ : v ∉ B₂₀ := (Finset.mem_sdiff.mp hv).2
    simp only [col, dite_eq_right hv₁₀, dite_eq_right hv₁d, dite_eq_right hv₂₀, dite_eq_left hv]
  have hcol_A₁ : ∀ {v}, v ∈ P.A₁ → col v = B₁F.card := by
    intro v hv
    have hvB₁ : v ∉ B₁F := fun h => Set.disjoint_left.mp P.disj_A₁_B₁ hv (mem_B₁F.mpr h)
    have hvB₂ : v ∉ B₂F := fun h => Set.disjoint_left.mp P.disj_A₁_B₂ hv (mem_B₂F.mpr h)
    have hv₁₀ : v ∉ B₁₀ := fun h => hvB₁ (hsub₁ h)
    have hv₁d : v ∉ B₁F \ B₁₀ := fun h => hvB₁ (Finset.mem_sdiff.mp h).1
    have hv₂₀ : v ∉ B₂₀ := fun h => hvB₂ (hsub₂ h)
    have hv₂d : v ∉ B₂F \ B₂₀ := fun h => hvB₂ (Finset.mem_sdiff.mp h).1
    simp only [col, dite_eq_right hv₁₀, dite_eq_right hv₁d, dite_eq_right hv₂₀,
        dite_eq_right hv₂d, ite_eq_left hv]
  have hcol_A₂ : ∀ {v}, v ∈ P.A₂ → col v = m := by
    intro v hv
    have hvA₁ : v ∉ P.A₁ := fun h => Set.disjoint_left.mp P.disj_A₁_A₂ h hv
    have hvB₁ : v ∉ B₁F := fun h => Set.disjoint_left.mp P.disj_A₂_B₁ hv (mem_B₁F.mpr h)
    have hvB₂ : v ∉ B₂F := fun h => Set.disjoint_left.mp P.disj_A₂_B₂ hv (mem_B₂F.mpr h)
    have hv₁₀ : v ∉ B₁₀ := fun h => hvB₁ (hsub₁ h)
    have hv₁d : v ∉ B₁F \ B₁₀ := fun h => hvB₁ (Finset.mem_sdiff.mp h).1
    have hv₂₀ : v ∉ B₂₀ := fun h => hvB₂ (hsub₂ h)
    have hv₂d : v ∉ B₂F \ B₂₀ := fun h => hvB₂ (Finset.mem_sdiff.mp h).1
    simp only [col, dite_eq_right hv₁₀, dite_eq_right hv₁d, dite_eq_right hv₂₀,
        dite_eq_right hv₂d, ite_eq_right hvA₁]
  have hcol_lt : ∀ v : V, col v < G.cliqueNum := by
    intro v
    rcases P.cover v with hv | hv | hv | hv
    · rw [hcol_A₁ hv]
      have := hA₁_bound v hv
      omega
    · rw [hcol_A₂ hv]
      have := hA₂_bound v hv
      omega
    · have hvF : v ∈ B₁F := mem_B₁F.mp hv
      by_cases hv₀ : v ∈ B₁₀
      · rw [hcol_B₁₀ hv₀]
        have := (e₁ ⟨v, hv₀⟩).isLt
        omega
      · have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁_diff hvd]
        have := (f₁ ⟨v, hvd⟩).isLt
        omega
    · have hvF : v ∈ B₂F := mem_B₂F.mp hv
      by_cases hv₀ : v ∈ B₂₀
      · rw [hcol_B₂₀ hv₀]
        have := (e₂ ⟨v, hv₀⟩).isLt
        omega
      · have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂_diff hvd]
        have := (f₂ ⟨v, hvd⟩).isLt
        omega
  have hcol_ne : ∀ {u v : V}, G.Adj u v → col u ≠ col v := by
    intro u v huv
    have hne : u ≠ v := G.ne_of_adj huv
    rcases P.cover u with hu | hu | hu | hu <;> rcases P.cover v with hv | hv | hv | hv
    · exact (P.indep_A₁ hu hv hne huv).elim
    · rw [hcol_A₁ hu, hcol_A₂ hv]
      have := hA₂_bound v hv
      omega
    · rw [hcol_A₁ hu]
      have hvF : v ∈ B₁F := mem_B₁F.mp hv
      by_cases hv₀ : v ∈ B₁₀
      · rw [hcol_B₁₀ hv₀]
        have := (e₁ ⟨v, hv₀⟩).isLt
        omega
      · have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁_diff hvd]
        have := (f₁ ⟨v, hvd⟩).isLt
        omega
    · exact (P.anticomplete_A₁_B₂ u hu v hv huv).elim
    · rw [hcol_A₂ hu, hcol_A₁ hv]
      have := hA₂_bound u hu
      omega
    · exact (P.indep_A₂ hu hv hne huv).elim
    · exact (P.anticomplete_A₂_B₁ u hu v hv huv).elim
    · rw [hcol_A₂ hu]
      have hvF : v ∈ B₂F := mem_B₂F.mp hv
      have hA₂ := hA₂_bound u hu
      by_cases hv₀ : v ∈ B₂₀
      · rw [hcol_B₂₀ hv₀]
        have := (e₂ ⟨v, hv₀⟩).isLt
        omega
      · have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂_diff hvd]
        have := (f₂ ⟨v, hvd⟩).isLt
        omega
    · rw [hcol_A₁ hv]
      have huF : u ∈ B₁F := mem_B₁F.mp hu
      by_cases hu₀ : u ∈ B₁₀
      · rw [hcol_B₁₀ hu₀]
        have := (e₁ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₁_diff hud]
        have := (f₁ ⟨u, hud⟩).isLt
        omega
    · exact (P.anticomplete_A₂_B₁ v hv u hu huv.symm).elim
    · have huF : u ∈ B₁F := mem_B₁F.mp hu
      have hvF : v ∈ B₁F := mem_B₁F.mp hv
      by_cases hu₀ : u ∈ B₁₀ <;> by_cases hv₀ : v ∈ B₁₀
      · rw [hcol_B₁₀ hu₀, hcol_B₁₀ hv₀]
        intro h
        apply hne
        have h' : e₁ ⟨u, hu₀⟩ = e₁ ⟨v, hv₀⟩ := Fin.ext h
        exact congrArg Subtype.val (e₁.injective h')
      · have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁₀ hu₀, hcol_B₁_diff hvd]
        have := (e₁ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₁_diff hud, hcol_B₁₀ hv₀]
        have := (e₁ ⟨v, hv₀⟩).isLt
        omega
      · have hud : u ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁_diff hud, hcol_B₁_diff hvd]
        intro h
        apply hne
        have h' : f₁ ⟨u, hud⟩ = f₁ ⟨v, hvd⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (f₁.injective h')
    · have huF : u ∈ B₁F := mem_B₁F.mp hu
      have hvF : v ∈ B₂F := mem_B₂F.mp hv
      by_cases hu₀ : u ∈ B₁₀ <;> by_cases hv₀ : v ∈ B₂₀
      · rw [hcol_B₁₀ hu₀, hcol_B₂₀ hv₀]
        intro h
        have h' : e₁ ⟨u, hu₀⟩ = e₂ ⟨v, hv₀⟩ := Fin.ext h
        exact ((hanti u huF v hvF).mpr ⟨hu₀, hv₀, h'⟩) huv
      · have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁₀ hu₀, hcol_B₂_diff hvd]
        have := (e₁ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₁_diff hud, hcol_B₂₀ hv₀]
        have := (e₂ ⟨v, hv₀⟩).isLt
        omega
      · have hud : u ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₁_diff hud, hcol_B₂_diff hvd]
        have := (f₁ ⟨u, hud⟩).isLt
        omega
    · exact (P.anticomplete_A₁_B₂ v hv u hu huv.symm).elim
    · rw [hcol_A₂ hv]
      have huF : u ∈ B₂F := mem_B₂F.mp hu
      have hA₂ := hA₂_bound v hv
      by_cases hu₀ : u ∈ B₂₀
      · rw [hcol_B₂₀ hu₀]
        have := (e₂ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₂_diff hud]
        have := (f₂ ⟨u, hud⟩).isLt
        omega
    · have huF : u ∈ B₂F := mem_B₂F.mp hu
      have hvF : v ∈ B₁F := mem_B₁F.mp hv
      by_cases hv₀ : v ∈ B₁₀ <;> by_cases hu₀ : u ∈ B₂₀
      · rw [hcol_B₂₀ hu₀, hcol_B₁₀ hv₀]
        intro h
        have h' : e₁ ⟨v, hv₀⟩ = e₂ ⟨u, hu₀⟩ := Fin.ext h.symm
        exact ((hanti v hvF u huF).mpr ⟨hv₀, hu₀, h'⟩) huv.symm
      · have hud : u ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₂_diff hud, hcol_B₁₀ hv₀]
        have := (e₁ ⟨v, hv₀⟩).isLt
        omega
      · have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂₀ hu₀, hcol_B₁_diff hvd]
        have := (e₂ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        have hvd : v ∈ B₁F \ B₁₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂_diff hud, hcol_B₁_diff hvd]
        have := (f₁ ⟨v, hvd⟩).isLt
        omega
    · have huF : u ∈ B₂F := mem_B₂F.mp hu
      have hvF : v ∈ B₂F := mem_B₂F.mp hv
      by_cases hu₀ : u ∈ B₂₀ <;> by_cases hv₀ : v ∈ B₂₀
      · rw [hcol_B₂₀ hu₀, hcol_B₂₀ hv₀]
        intro h
        apply hne
        have h' : e₂ ⟨u, hu₀⟩ = e₂ ⟨v, hv₀⟩ := Fin.ext h
        exact congrArg Subtype.val (e₂.injective h')
      · have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂₀ hu₀, hcol_B₂_diff hvd]
        have := (e₂ ⟨u, hu₀⟩).isLt
        omega
      · have hud : u ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        rw [hcol_B₂_diff hud, hcol_B₂₀ hv₀]
        have := (e₂ ⟨v, hv₀⟩).isLt
        omega
      · have hud : u ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨huF, hu₀⟩
        have hvd : v ∈ B₂F \ B₂₀ := Finset.mem_sdiff.mpr ⟨hvF, hv₀⟩
        rw [hcol_B₂_diff hud, hcol_B₂_diff hvd]
        intro h
        apply hne
        have h' : f₂ ⟨u, hud⟩ = f₂ ⟨v, hvd⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (f₂.injective h')
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨col v, hcol_lt v⟩) (fun huv h =>
    hcol_ne huv (congrArg Fin.val h))⟩

/-- Every finite double split graph is colorable with `G.cliqueNum` colors. -/
lemma IsDoubleSplit.colorable_cliqueNum [Finite V] {G : SimpleGraph V}
    (hG : IsDoubleSplit G) : G.Colorable G.cliqueNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨P⟩ := hG
  by_cases hempty : P.B₁ = ∅ ∧ P.B₂ = ∅
  · exact doubleSplit_colorable_of_empty_B P hempty.1 hempty.2
  have hne : P.B₁.Nonempty ∨ P.B₂.Nonempty := by
    rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty]
    tauto
  let A₁F : Finset V := P.A₁.toFinset
  let A₂F : Finset V := P.A₂.toFinset
  let B₁F : Finset V := P.B₁.toFinset
  let B₂F : Finset V := P.B₂.toFinset
  have hA₁ : (A₁F : Set V) = P.A₁ := Set.coe_toFinset P.A₁
  have hA₂ : (A₂F : Set V) = P.A₂ := Set.coe_toFinset P.A₂
  have hB₁ : (B₁F : Set V) = P.B₁ := Set.coe_toFinset P.B₁
  have hB₂ : (B₂F : Set V) = P.B₂ := Set.coe_toFinset P.B₂
  obtain ⟨m, B₁₀, B₂₀, e₁, e₂, hsub₁, hsub₂, hB₁₀, hanti⟩ :=
    doubleSplit_antimatching_decomp P B₁F B₂F hB₁ hB₂
  by_cases hm0 : m = 0
  · subst hm0
    have hcomp : ∀ u ∈ P.B₁, ∀ v ∈ P.B₂, G.Adj u v := by
      intro u hu v hv
      by_contra hadj
      have hu' : u ∈ B₁F := by rwa [← Finset.mem_coe, hB₁]
      have hv' : v ∈ B₂F := by rwa [← Finset.mem_coe, hB₂]
      obtain ⟨hu₀, _, _⟩ := (hanti u hu' v hv').mp hadj
      exact (e₁ ⟨u, hu₀⟩).elim0
    exact doubleSplit_colorable_of_complete_B P hcomp hne
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hcard : B₁₀.card = m := by simpa using Fintype.card_congr e₁
    have hbound : B₁F.card + B₂F.card - m ≤ G.cliqueNum := by
      rw [← hcard]
      exact (doubleSplit_cliqueNum_bounds P A₁F A₂F B₁F B₂F hA₁ hA₂ hB₁ hB₂ B₁₀ hB₁₀).1
    rcases lt_or_eq_of_le hbound with hlt | heq
    · exact doubleSplit_colorable_of_antimatch_lt P e₁ e₂ hB₁ hB₂ hsub₁ hsub₂ hanti hm hlt
    · exact doubleSplit_colorable_of_antimatch_eq P e₁ e₂ hB₁ hB₂ hsub₁ hsub₂ hanti hm heq

/-- Every double split graph is perfect. -/
theorem IsDoubleSplit.isPerfect {G : SimpleGraph V} (hG : IsDoubleSplit G) :
    G.IsPerfect := by
  rw [SimpleGraph.isPerfect_iff]
  intro S hS
  have : Finite S := hS.to_subtype
  exact chromaticNumber_eq_cliqueNum_of_colorable (hG.induce S).colorable_cliqueNum

end DoubleSplitGraphs

section BergeGraphs

variable {V W : Type*}

/-- A graph has an *odd hole* if it contains an induced odd cycle of length at least `5`. -/
def HasOddHole (G : SimpleGraph V) : Prop :=
  ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ↪g G)

/-- A graph has an *odd antihole* if its complement has an odd hole. -/
def HasOddAntihole (G : SimpleGraph V) : Prop :=
  HasOddHole Gᶜ

/-- A graph is a *Berge graph* if it contains neither an odd hole nor an odd antihole. -/
def IsBerge (G : SimpleGraph V) : Prop :=
  ¬ HasOddHole G ∧ ¬ HasOddAntihole G

lemma isBerge_compl_iff {G : SimpleGraph V} : IsBerge Gᶜ ↔ IsBerge G := by
  simp [IsBerge, HasOddAntihole, compl_compl, and_comm]

lemma IsBerge.induce {G : SimpleGraph V} (hG : IsBerge G) (S : Set V) :
    IsBerge (G.induce S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, h5, ⟨f⟩⟩
    exact hG.1 ⟨n, hn, h5, ⟨f.trans ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩⟩⟩
  · rintro ⟨n, hn, h5, ⟨f⟩⟩
    refine hG.2 ⟨n, hn, h5, ⟨f.trans ⟨⟨Subtype.val, Subtype.val_injective⟩, ?_⟩⟩⟩
    intro a b
    simp [compl_adj, Subtype.ext_iff]

lemma Iso.isBerge_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsBerge G ↔ IsBerge H := by
  have hhole : ∀ {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (f : G₁ ≃g G₂),
      HasOddHole G₁ ↔ HasOddHole G₂ := by
    intro G₁ G₂ f
    constructor
    · rintro ⟨n, hodd, h5, ⟨g⟩⟩
      exact ⟨n, hodd, h5, ⟨g.trans f.toEmbedding⟩⟩
    · rintro ⟨n, hodd, h5, ⟨g⟩⟩
      exact ⟨n, hodd, h5, ⟨g.trans f.symm.toEmbedding⟩⟩
  let e_compl : Gᶜ ≃g Hᶜ :=
    { toEquiv := e.toEquiv
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.compl_adj, ne_eq, Equiv.apply_eq_iff_eq, e.map_rel_iff'] }
  simp only [IsBerge, HasOddAntihole, hhole e, hhole e_compl]

/-- Any cycle graph of length at least `4` has clique number `2`. -/
lemma cliqueNum_cycleGraph_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    (cycleGraph n).cliqueNum = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have h1val : (1 : Fin (k + 4)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < k + 4)]
  have hle : 2 ≤ (cycleGraph (k + 4)).cliqueNum := by
    have hne : (0 : Fin (k + 4)) ≠ 1 := by
      intro h
      have hval := congrArg Fin.val h
      rw [Fin.val_zero, h1val] at hval
      omega
    have hcl : (cycleGraph (k + 4)).IsClique
        (({0, 1} : Finset (Fin (k + 4))) : Set (Fin (k + 4))) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inr (sub_zero 1)
      · exact Or.inl (sub_zero 1)
      · exact (hxy rfl).elim
    simpa [Finset.card_pair hne] using hcl.card_le_cliqueNum
  have hge : (cycleGraph (k + 4)).cliqueNum ≤ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨C, hC⟩ := (cycleGraph (k + 4)).exists_isNClique_cliqueNum
    have hcard : 2 < C.card := by rw [hC.card_eq]; exact hlt
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
    have h1 : (a - b : Fin (k + 4)) = 1 ∨ (b - a : Fin (k + 4)) = 1 := hC.isClique ha hb hab
    have h2 : (a - c : Fin (k + 4)) = 1 ∨ (c - a : Fin (k + 4)) = 1 := hC.isClique ha hc hac
    have h3 : (b - c : Fin (k + 4)) = 1 ∨ (c - b : Fin (k + 4)) = 1 := hC.isClique hb hc hbc
    have h10 : (1 : Fin (k + 4)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [h1val, Fin.val_zero] at hval
      omega
    have h30 : (1 + 1 + 1 : Fin (k + 4)) ≠ 0 := by
      intro h
      have hval := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_add, h1val, Fin.val_zero] at hval
      rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < k + 4),
        Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < k + 4)] at hval
      omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hbc (sub_right_inj.mp (h1.trans h2.symm))
    · rcases h3 with h3 | h3
      · apply h30
        calc (1 + 1 + 1 : Fin (k + 4))
            = (a - b) + (b - c) + (c - a) := by rw [h1, h3, h2]
          _ = (a - c) + (c - a) := by rw [sub_add_sub_cancel]
          _ = a - a := by rw [sub_add_sub_cancel]
          _ = 0 := sub_self a
      · have hcb : (1 : Fin (k + 4)) + 0 = 1 + 1 := by
          calc (1 : Fin (k + 4)) + 0 = c - b := by rw [add_zero, h3]
            _ = (c - a) + (a - b) := (sub_add_sub_cancel c a b).symm
            _ = 1 + 1 := by rw [h2, h1]
        exact h10 (add_left_cancel hcb).symm
    · rcases h3 with h3 | h3
      · have hbc' : (1 : Fin (k + 4)) + 0 = 1 + 1 := by
          calc (1 : Fin (k + 4)) + 0 = b - c := by rw [add_zero, h3]
            _ = (b - a) + (a - c) := (sub_add_sub_cancel b a c).symm
            _ = 1 + 1 := by rw [h1, h2]
        exact h10 (add_left_cancel hbc').symm
      · apply h30
        calc (1 + 1 + 1 : Fin (k + 4))
            = (b - a) + (a - c) + (c - b) := by rw [h1, h2, h3]
          _ = (b - c) + (c - b) := by rw [sub_add_sub_cancel]
          _ = b - b := by rw [sub_add_sub_cancel]
          _ = 0 := sub_self b
    · exact hbc (sub_left_inj.mp (h1.trans h2.symm))
  exact le_antisymm hge hle

/-- No odd cycle of length at least `3` is 2-colorable. -/
lemma not_colorable_two_cycleGraph_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    ¬ (cycleGraph n).Colorable 2 := by
  intro ⟨c⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hadj : ∀ (k : ℕ) (hk : k + 1 < m + 3),
      (cycleGraph (m + 3)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    have huv : (⟨k + 1, hk⟩ : Fin (m + 3)) - ⟨k, by omega⟩ = 1 := by
      apply sub_eq_of_eq_add
      ext
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3),
        Nat.mod_eq_of_lt (by omega : 1 + k < m + 3)]
      omega
    simp [cycleGraph, huv]
  have hparity : ∀ (k : ℕ) (hk : k < m + 3), c ⟨k, hk⟩ = c 0 ↔ Even k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hne : c ⟨k, by omega⟩ ≠ c ⟨k + 1, hk⟩ := c.valid (hadj k hk)
      have hflip : c ⟨k + 1, hk⟩ = c 0 ↔ c ⟨k, by omega⟩ ≠ c 0 := by
        have h2 : ∀ a b d : Fin 2, a ≠ b → (b = d ↔ a ≠ d) := by
          intro a b d hab
          fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
        exact h2 _ _ _ hne
      rw [hflip, ne_eq, ih (by omega), Nat.even_add_one]
  have heven : Even (m + 2) := by
    obtain ⟨r, hr⟩ := hodd
    exact ⟨r, by omega⟩
  have heq : c ⟨m + 2, by omega⟩ = c 0 := (hparity (m + 2) (by omega)).mpr heven
  have hlast : (0 : Fin (m + 3)) - ⟨m + 2, by omega⟩ = 1 := by
    apply sub_eq_of_eq_add
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    have hsum : 1 + (m + 2) = m + 3 := by omega
    simp [hsum]
  have hadj0 : (cycleGraph (m + 3)).Adj 0 ⟨m + 2, by omega⟩ := by
    simp [cycleGraph, hlast]
  exact c.valid hadj0 heq.symm

/-- No odd cycle of length at least `5` is perfect. -/
lemma not_isPerfect_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n).IsPerfect := by
  intro hperf
  have hc := (isPerfect_iff_forall_induce_colorable (cycleGraph n)).mp hperf Set.univ
  have hle : ((cycleGraph n).induce Set.univ).cliqueNum ≤ (cycleGraph n).cliqueNum := by
    obtain ⟨C, hC⟩ := ((cycleGraph n).induce Set.univ).exists_isNClique_cliqueNum
    have hcl : (cycleGraph n).IsClique
        ((C.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset (Fin n)) : Set (Fin n)) := by
      intro u hu v hv huv
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
          Finset.mem_coe] at hu hv
      obtain ⟨⟨u, _⟩, hu, rfl⟩ := hu
      obtain ⟨⟨v, _⟩, hv, rfl⟩ := hv
      exact hC.1 hu hv (by simpa using huv)
    simpa [hC.2] using hcl.card_le_cliqueNum
  rw [cliqueNum_cycleGraph_of_four_le (by omega)] at hle
  obtain ⟨c⟩ := hc.mono hle
  exact not_colorable_two_cycleGraph_of_odd hodd (by omega)
    ⟨c.comp ⟨fun v => ⟨v, trivial⟩, fun h => h⟩⟩

/-- No complement of an odd cycle of length at least `5` is perfect. -/
lemma not_isPerfect_compl_cycleGraph_of_odd_five_le {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n) :
    ¬ (cycleGraph n)ᶜ.IsPerfect :=
  fun h => not_isPerfect_cycleGraph_of_odd_five_le hodd hn (isPerfect_compl_iff.mp h)

/-- Every perfect graph is a Berge graph. -/
theorem isBerge_of_isPerfect {G : SimpleGraph V} (hG : G.IsPerfect) : IsBerge G := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_isPerfect_cycleGraph_of_odd_five_le hodd hn (f.isPerfect hG)
  · rintro ⟨n, hodd, hn, ⟨f⟩⟩
    exact not_isPerfect_cycleGraph_of_odd_five_le hodd hn
      (f.isPerfect (isPerfect_compl_iff.mpr hG))

/-- Every bipartite graph is Berge. -/
theorem isBerge_of_colorable_two {G : SimpleGraph V} (hG : G.Colorable 2) : IsBerge G :=
  isBerge_of_isPerfect (isPerfect_of_colorable_two hG)

/-- Every line graph of a bipartite graph is Berge. -/
theorem isBerge_lineGraph_of_isBipartite {G : SimpleGraph V} (hG : G.IsBipartite) :
    IsBerge G.lineGraph :=
  isBerge_of_isPerfect (isPerfect_lineGraph_of_isBipartite hG)

/-- Every double split graph is Berge. -/
theorem IsDoubleSplit.isBerge {G : SimpleGraph V} (hG : IsDoubleSplit G) : IsBerge G :=
  isBerge_of_isPerfect hG.isPerfect

end BergeGraphs

end PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.BasicClasses

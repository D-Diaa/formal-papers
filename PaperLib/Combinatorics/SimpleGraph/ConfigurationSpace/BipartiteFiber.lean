/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ConfigurationSpace.Bipartite
public import PaperLib.Combinatorics.SimpleGraph.FeasibleIndepSet

/-!
# Bipartite Configuration Space Realization Fibers

This module specializes the feasible-independent-set framework of
`PaperLib.Combinatorics.SimpleGraph.FeasibleIndepSet` to the bipartite configuration space
`SimpleGraph.bipartiteConfigSpace`
(`PaperLib.Combinatorics.SimpleGraph.ConfigurationSpace.Bipartite`) of finite degree sequences
`d : V → ℕ` and `d' : V' → ℕ`. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.bipartiteConfigSpaceEquivRel`: multi-edge equivalence relation `R_{d,d'}`
  identifying edge-vertices of `completeBipartiteGraph (Stub d) (Stub d')` with matching base
  endpoints in `V ⊕ V'`.
* `PaperLib.SimpleGraph.bipartiteConfigSpaceInducedGraph`: bipartite simple graph on `V ⊕ V'`
  induced by a finset `S` of vertices in `bipartiteConfigSpace d d'`.
* `PaperLib.SimpleGraph.bipartiteConfigSpaceRealizationFiber`: finset of maximum independent sets
  of `bipartiteConfigSpace d d'` that are pairwise non-`R_{d,d'}`-equivalent and induce `G`.

## Main results

* `PaperLib.SimpleGraph.bipartiteConfigSpaceEquivRel_iff`,
  `PaperLib.SimpleGraph.bipartiteConfigSpaceEquivRel_iff_prod`,
  `PaperLib.SimpleGraph.equivalence_bipartiteConfigSpaceEquivRel`: characterizations and equivalence
  properties of `bipartiteConfigSpaceEquivRel`.
* `PaperLib.SimpleGraph.bipartiteConfigSpaceInducedGraph_adj_iff`,
  `PaperLib.SimpleGraph.bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff`,
  `PaperLib.SimpleGraph.bipartiteConfigSpaceInducedGraph_le`,
  `PaperLib.SimpleGraph.isBipartiteWith_bipartiteConfigSpaceInducedGraph`: adjacency and
  bipartite subgraph structure of `bipartiteConfigSpaceInducedGraph`.
* `PaperLib.SimpleGraph.mem_bipartiteConfigSpaceRealizationFiber_iff`,
  `PaperLib.SimpleGraph.mem_bipartiteConfigSpaceRealizationFiber_iff_feasible`: membership
  characterizations and bridge to `SimpleGraph.IsFeasibleMaxIndepSet`.
* `PaperLib.SimpleGraph.degree_inl_bipartiteConfigSpaceInducedGraph_eq_of_feasible`,
  `PaperLib.SimpleGraph.degree_inr_bipartiteConfigSpaceInducedGraph_eq_of_feasible`: degree
  preservation for feasible maximum independent sets when
  `degreeSequenceSum d = degreeSequenceSum d'`.
* `PaperLib.SimpleGraph.card_bipartiteConfigSpaceRealizationFiber`,
  `PaperLib.SimpleGraph.natCard_bipartiteConfigSpaceRealizationFiber`,
  `PaperLib.SimpleGraph.bipartiteConfigSpaceRealizationFiber_nonempty`: exact realization fiber
  count `(∏ v, (d v)!) * (∏ v', (d' v')!)` and nonemptiness.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, ISBN 0521330599.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Springer, Ch. 1–2,
  doi:10.1007/978-3-662-70107-2.
-/

public section

open _root_.SimpleGraph ProbabilityTheory.ConfigurationModel

namespace PaperLib.SimpleGraph

section BipartiteFiber

variable {V V' : Type*}

/-! ### 1. Equivalence Relation, Induced Graph, and Realization Fiber -/

/-- Multi-edge equivalence relation `R_{d, d'}` on vertices of `bipartiteConfigSpace d d'`,
relating two stub pairs when they project to the same unordered pair of base vertices in
`V ⊕ V'`. -/
def bipartiteConfigSpaceEquivRel (d : V → ℕ) (d' : V' → ℕ)
    (u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) : Prop :=
  u.1.map (Sum.map Sigma.fst Sigma.fst) = v.1.map (Sum.map Sigma.fst Sigma.fst)

/-- Characterization of `bipartiteConfigSpaceEquivRel` via base-vertex projection of edges. -/
@[simp, grind =]
theorem bipartiteConfigSpaceEquivRel_iff (d : V → ℕ) (d' : V' → ℕ)
    (u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    bipartiteConfigSpaceEquivRel d d' u v ↔
      u.1.map (Sum.map Sigma.fst Sigma.fst) = v.1.map (Sum.map Sigma.fst Sigma.fst) :=
  Iff.rfl

/-- Product-coordinate characterization of `bipartiteConfigSpaceEquivRel` via
`bipartiteConfigSpaceVertexEquiv`. -/
theorem bipartiteConfigSpaceEquivRel_iff_prod (d : V → ℕ) (d' : V' → ℕ)
    (u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    bipartiteConfigSpaceEquivRel d d' u v ↔
      (bipartiteConfigSpaceVertexEquiv d d' u).1.1 =
        (bipartiteConfigSpaceVertexEquiv d d' v).1.1 ∧
      (bipartiteConfigSpaceVertexEquiv d d' u).2.1 =
        (bipartiteConfigSpaceVertexEquiv d d' v).2.1 := by
  rw [bipartiteConfigSpaceEquivRel_iff, coe_bipartiteConfigSpaceVertexEquiv d d' u,
    coe_bipartiteConfigSpaceVertexEquiv d d' v, Sym2.map_mk, Sym2.map_mk]
  simp only [Sum.map_inl, Sum.map_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
    Sum.inl_ne_inr, Sum.inr_ne_inl, and_self, or_false]

/-- Reflexivity of `bipartiteConfigSpaceEquivRel`. -/
theorem bipartiteConfigSpaceEquivRel_refl (d : V → ℕ) (d' : V' → ℕ)
    (u : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    bipartiteConfigSpaceEquivRel d d' u u :=
  (bipartiteConfigSpaceEquivRel_iff d d' u u).mpr rfl

/-- Symmetry of `bipartiteConfigSpaceEquivRel`. -/
theorem bipartiteConfigSpaceEquivRel_symm {d : V → ℕ} {d' : V' → ℕ}
    {u v : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (h : bipartiteConfigSpaceEquivRel d d' u v) :
    bipartiteConfigSpaceEquivRel d d' v u :=
  h.symm

/-- Transitivity of `bipartiteConfigSpaceEquivRel`. -/
theorem bipartiteConfigSpaceEquivRel_trans {d : V → ℕ} {d' : V' → ℕ}
    {u v w : ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (huv : bipartiteConfigSpaceEquivRel d d' u v) (hvw : bipartiteConfigSpaceEquivRel d d' v w) :
    bipartiteConfigSpaceEquivRel d d' u w :=
  huv.trans hvw

/-- `bipartiteConfigSpaceEquivRel d d'` is an equivalence relation. -/
theorem equivalence_bipartiteConfigSpaceEquivRel (d : V → ℕ) (d' : V' → ℕ) :
    Equivalence (bipartiteConfigSpaceEquivRel d d') :=
  ⟨bipartiteConfigSpaceEquivRel_refl d d',
   fun h ↦ bipartiteConfigSpaceEquivRel_symm h,
   fun h1 h2 ↦ bipartiteConfigSpaceEquivRel_trans h1 h2⟩

/-- Bipartite simple graph on `V ⊕ V'` induced by a vertex finset `S` of
`bipartiteConfigSpace d d'`. -/
def bipartiteConfigSpaceInducedGraph (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    SimpleGraph (V ⊕ V') where
  Adj a b := a ≠ b ∧ ∃ u ∈ S, u.1.map (Sum.map Sigma.fst Sigma.fst) = s(a, b)
  symm := ⟨fun _ _ ⟨hab, u, hu, h⟩ ↦ ⟨hab.symm, u, hu, h.trans Sym2.eq_swap⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `bipartiteConfigSpaceInducedGraph`. -/
@[grind =]
theorem bipartiteConfigSpaceInducedGraph_adj_iff (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) (a b : V ⊕ V') :
    (bipartiteConfigSpaceInducedGraph d d' S).Adj a b ↔
      a ≠ b ∧ ∃ u ∈ S, u.1.map (Sum.map Sigma.fst Sigma.fst) = s(a, b) :=
  Iff.rfl

/-- Every induced graph `bipartiteConfigSpaceInducedGraph d d' S` is a subgraph of
`completeBipartiteGraph V V'`. -/
theorem bipartiteConfigSpaceInducedGraph_le (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    bipartiteConfigSpaceInducedGraph d d' S ≤ completeBipartiteGraph V V' := by
  rintro a b ⟨_, u, _, hu⟩
  rw [coe_bipartiteConfigSpaceVertexEquiv d d' u, Sym2.map_mk] at hu
  rcases Sym2.eq_iff.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> simp

/-- No two left vertices are adjacent in `bipartiteConfigSpaceInducedGraph d d' S`. -/
@[simp]
theorem bipartiteConfigSpaceInducedGraph_not_adj_inl (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) (v₁ v₂ : V) :
    ¬ (bipartiteConfigSpaceInducedGraph d d' S).Adj (.inl v₁) (.inl v₂) := fun h ↦ by
  simpa using bipartiteConfigSpaceInducedGraph_le d d' S h

/-- No two right vertices are adjacent in `bipartiteConfigSpaceInducedGraph d d' S`. -/
@[simp]
theorem bipartiteConfigSpaceInducedGraph_not_adj_inr (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) (v₁' v₂' : V') :
    ¬ (bipartiteConfigSpaceInducedGraph d d' S).Adj (.inr v₁') (.inr v₂') := fun h ↦ by
  simpa using bipartiteConfigSpaceInducedGraph_le d d' S h

/-- Cross-part adjacency in `bipartiteConfigSpaceInducedGraph d d' S` expressed in terms of
`bipartiteConfigSpaceVertexEquiv`. -/
theorem bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) (v : V) (v' : V') :
    (bipartiteConfigSpaceInducedGraph d d' S).Adj (.inl v) (.inr v') ↔
      ∃ u ∈ S, (bipartiteConfigSpaceVertexEquiv d d' u).1.1 = v ∧
        (bipartiteConfigSpaceVertexEquiv d d' u).2.1 = v' := by
  rw [bipartiteConfigSpaceInducedGraph_adj_iff]
  refine ⟨fun ⟨_, u, hu, hmap⟩ ↦ ⟨u, hu, ?_⟩, fun ⟨u, hu, hv, hv'⟩ ↦
    ⟨Sum.inl_ne_inr, u, hu, ?_⟩⟩
  · rw [coe_bipartiteConfigSpaceVertexEquiv d d' u, Sym2.map_mk] at hmap
    simpa only [Sum.map_inl, Sum.map_inr, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, and_self, or_false] using hmap
  · rw [coe_bipartiteConfigSpaceVertexEquiv d d' u, Sym2.map_mk, Sum.map_inl, Sum.map_inr, hv, hv']

/-- The empty vertex finset induces the edgeless graph `⊥`. -/
@[simp]
theorem bipartiteConfigSpaceInducedGraph_empty (d : V → ℕ) (d' : V' → ℕ) :
    bipartiteConfigSpaceInducedGraph d d' ∅ = ⊥ := by
  ext a b
  simp [bipartiteConfigSpaceInducedGraph_adj_iff]

/-- Inclusion monotonicity of `bipartiteConfigSpaceInducedGraph`. -/
@[gcongr]
theorem bipartiteConfigSpaceInducedGraph_mono {d : V → ℕ} {d' : V' → ℕ}
    {S T : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)} (hST : S ⊆ T) :
    bipartiteConfigSpaceInducedGraph d d' S ≤ bipartiteConfigSpaceInducedGraph d d' T :=
  fun _ _ ⟨hne, u, hu, hmap⟩ ↦ ⟨hne, u, hST hu, hmap⟩

/-- Every induced graph `bipartiteConfigSpaceInducedGraph d d' S` is bipartite with respect to
`Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteConfigSpaceInducedGraph (d : V → ℕ) (d' : V' → ℕ)
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    (bipartiteConfigSpaceInducedGraph d d' S).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) :=
  let hcb := IsBipartiteWith.completeBipartiteGraph V V'
  ⟨hcb.disjoint, fun {_ _} hab ↦ hcb.mem_of_adj (bipartiteConfigSpaceInducedGraph_le d d' S hab)⟩

/-- Feasible maximum independent sets of `(bipartiteConfigSpace d d', ∅, R_{d,d'})` inducing `G`.
-/
noncomputable def bipartiteConfigSpaceRealizationFiber [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ) (G : SimpleGraph (V ⊕ V')) :
    Finset (Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) := by
  classical
  have : Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) :=
    Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d').symm
  exact Finset.univ.filter fun S ↦
    (bipartiteConfigSpace d d').IsMaximumIndepSet S ∧
    ((S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v) ∧
    bipartiteConfigSpaceInducedGraph d d' S = G

/-- Membership characterization for `bipartiteConfigSpaceRealizationFiber`. -/
@[grind =]
theorem mem_bipartiteConfigSpaceRealizationFiber_iff [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ) (G : SimpleGraph (V ⊕ V'))
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    S ∈ bipartiteConfigSpaceRealizationFiber d d' G ↔
      (bipartiteConfigSpace d d').IsMaximumIndepSet S ∧
      ((S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v) ∧
      bipartiteConfigSpaceInducedGraph d d' S = G := by
  classical
  simp [bipartiteConfigSpaceRealizationFiber]

/-- Every element of `bipartiteConfigSpaceRealizationFiber d d' G` is a maximum independent set of
`bipartiteConfigSpace d d'`. -/
theorem isMaximumIndepSet_of_mem_bipartiteConfigSpaceRealizationFiber [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : S ∈ bipartiteConfigSpaceRealizationFiber d d' G) :
    (bipartiteConfigSpace d d').IsMaximumIndepSet S :=
  ((mem_bipartiteConfigSpaceRealizationFiber_iff d d' G S).mp hS).1

/-- Distinct elements in a member of `bipartiteConfigSpaceRealizationFiber d d' G` are not
`bipartiteConfigSpaceEquivRel`-related. -/
theorem pairwise_not_bipartiteConfigSpaceEquivRel_of_mem_bipartiteConfigSpaceRealizationFiber
    [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : S ∈ bipartiteConfigSpaceRealizationFiber d d' G) :
    (S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v :=
  ((mem_bipartiteConfigSpaceRealizationFiber_iff d d' G S).mp hS).2.1

/-- Every element `S ∈ bipartiteConfigSpaceRealizationFiber d d' G` satisfies
`bipartiteConfigSpaceInducedGraph d d' S = G`. -/
theorem bipartiteConfigSpaceInducedGraph_eq_of_mem_bipartiteConfigSpaceRealizationFiber
    [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : S ∈ bipartiteConfigSpaceRealizationFiber d d' G) :
    bipartiteConfigSpaceInducedGraph d d' S = G :=
  ((mem_bipartiteConfigSpaceRealizationFiber_iff d d' G S).mp hS).2.2

/-- If `G` is not a subgraph of `completeBipartiteGraph V V'`, its realization fiber is empty. -/
theorem bipartiteConfigSpaceRealizationFiber_eq_empty_of_not_le [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ) {G : SimpleGraph (V ⊕ V')}
    (hG : ¬ G ≤ completeBipartiteGraph V V') :
    bipartiteConfigSpaceRealizationFiber d d' G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  apply hG
  rw [← bipartiteConfigSpaceInducedGraph_eq_of_mem_bipartiteConfigSpaceRealizationFiber hS]
  exact bipartiteConfigSpaceInducedGraph_le d d' S

/-- Membership in `bipartiteConfigSpaceRealizationFiber d d' G` expressed via
`SimpleGraph.IsFeasibleMaxIndepSet`. -/
theorem mem_bipartiteConfigSpaceRealizationFiber_iff_feasible [Fintype V] [Fintype V']
    (d : V → ℕ) (d' : V' → ℕ) (G : SimpleGraph (V ⊕ V'))
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) :
    S ∈ bipartiteConfigSpaceRealizationFiber d d' G ↔
      (bipartiteConfigSpace d d').IsFeasibleMaxIndepSet ∅
          (bipartiteConfigSpaceEquivRel d d') S ∧
        bipartiteConfigSpaceInducedGraph d d' S = G := by
  rw [mem_bipartiteConfigSpaceRealizationFiber_iff, isFeasibleMaxIndepSet_iff,
    isFeasibleIndepSet_iff]
  constructor
  · rintro ⟨hmax, hR, hG⟩
    exact ⟨⟨hmax, hmax.isIndepSet, Set.disjoint_left.mpr fun _ _ h ↦ h,
      fun u hu v hv hne ↦ hR hu hv hne⟩, hG⟩
  · rintro ⟨⟨hmax, _, _, hR⟩, hG⟩
    exact ⟨hmax, fun u hu v hv hne ↦ hR u hu v hv hne, hG⟩

/-! ### 2. Degree Preservation and Exact Fiber Count -/

private def bipCoveredLeft [DecidableEq V] {d : V → ℕ} {d' : V' → ℕ}
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) : Finset (Stub d) :=
  S.image fun u ↦ (bipartiteConfigSpaceVertexEquiv d d' u).1

private def bipCoveredRight [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    (S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)) : Finset (Stub d') :=
  S.image fun u ↦ (bipartiteConfigSpaceVertexEquiv d d' u).2

private lemma card_bipCoveredLeft_of_isIndepSet [DecidableEq V] {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    (bipCoveredLeft S).card = S.card :=
  Finset.card_image_of_injOn fun _ hu _ hv heq ↦ by_contra fun hne ↦
    ((isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS hu hv hne).1 heq

private lemma card_bipCoveredRight_of_isIndepSet [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ}
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsIndepSet (S : Set _)) :
    (bipCoveredRight S).card = S.card :=
  Finset.card_image_of_injOn fun _ hu _ hv heq ↦ by_contra fun hne ↦
    ((isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS hu hv hne).2 heq

private lemma bipartiteMis_exists_right [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S) (x : Stub d) :
    ∃ y : Stub d', (bipartiteConfigSpaceVertexEquiv d d').symm (x, y) ∈ S := by
  classical
  obtain ⟨hSind, hScard⟩ := (bipartiteConfigSpace_isMaximumIndepSet_iff_card rfl hd.symm S).mp hS
  have hcov : bipCoveredLeft S = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_bipCoveredLeft_of_isIndepSet hSind, hScard, card_stub])
  obtain ⟨u, hu, hxu⟩ := Finset.mem_image.mp (hcov.symm ▸ Finset.mem_univ x)
  have heq : (bipartiteConfigSpaceVertexEquiv d d').symm
      (x, (bipartiteConfigSpaceVertexEquiv d d' u).2) = u :=
    (bipartiteConfigSpaceVertexEquiv d d').symm_apply_eq.mpr (Prod.ext hxu.symm rfl)
  exact ⟨(bipartiteConfigSpaceVertexEquiv d d' u).2, by rwa [heq]⟩

private lemma bipartiteMis_exists_left [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S) (y : Stub d') :
    ∃ x : Stub d, (bipartiteConfigSpaceVertexEquiv d d').symm (x, y) ∈ S := by
  classical
  obtain ⟨hSind, hScard⟩ := (bipartiteConfigSpace_isMaximumIndepSet_iff_card rfl hd.symm S).mp hS
  have hcov : bipCoveredRight S = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [card_bipCoveredRight_of_isIndepSet hSind, hScard, card_stub, hd])
  obtain ⟨u, hu, hyu⟩ := Finset.mem_image.mp (hcov.symm ▸ Finset.mem_univ y)
  have heq : (bipartiteConfigSpaceVertexEquiv d d').symm
      ((bipartiteConfigSpaceVertexEquiv d d' u).1, y) = u :=
    (bipartiteConfigSpaceVertexEquiv d d').symm_apply_eq.mpr (Prod.ext rfl hyu.symm)
  exact ⟨(bipartiteConfigSpaceVertexEquiv d d' u).1, by rwa [heq]⟩

private noncomputable def bipartiteMisEquiv [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S) : Stub d ≃ Stub d' :=
  have hpw := (isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS.isIndepSet
  { toFun := fun x ↦ (bipartiteMis_exists_right hd hS x).choose
    invFun := fun y ↦ (bipartiteMis_exists_left hd hS y).choose
    left_inv := fun x ↦ by_contra fun hne ↦
      (hpw (bipartiteMis_exists_left hd hS _).choose_spec
        (bipartiteMis_exists_right hd hS x).choose_spec
        (fun h ↦ hne (congrArg Prod.fst
          ((bipartiteConfigSpaceVertexEquiv d d').symm.injective h)))).2 (by simp)
    right_inv := fun y ↦ by_contra fun hne ↦
      (hpw (bipartiteMis_exists_right hd hS _).choose_spec
        (bipartiteMis_exists_left hd hS y).choose_spec
        (fun h ↦ hne (congrArg Prod.snd
          ((bipartiteConfigSpaceVertexEquiv d d').symm.injective h)))).1 (by simp) }

private lemma bipartiteMisEquiv_mem_iff [Fintype V] [Fintype V'] {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S) (x : Stub d) (y : Stub d') :
    (bipartiteConfigSpaceVertexEquiv d d').symm (x, y) ∈ S ↔
      bipartiteMisEquiv hd hS x = y := by
  have hmem := (bipartiteMis_exists_right hd hS x).choose_spec
  refine ⟨fun hxy ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ hmem⟩
  have hpw := (isIndepSet_bipartiteConfigSpace_iff_pairwise d d' _).mp hS.isIndepSet
  exact (hpw hmem hxy (fun h ↦ hne (congrArg Prod.snd
    ((bipartiteConfigSpaceVertexEquiv d d').symm.injective h)))).1 (by simp)

private noncomputable def bipartiteMisInducedEquivL [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v)
    [(bipartiteConfigSpaceInducedGraph d d' S).LocallyFinite] (v : V) :
    Fin (d v) ≃ (bipartiteConfigSpaceInducedGraph d d' S).neighborFinset (.inl v) :=
  let e := bipartiteConfigSpaceVertexEquiv d d'
  let σ := bipartiteMisEquiv hd hS
  let ψ : Fin (d v) → (bipartiteConfigSpaceInducedGraph d d' S).neighborFinset (.inl v) :=
    fun i ↦ ⟨.inr (σ ⟨v, i⟩).1, (mem_neighborFinset _ _ _).mpr
      ((bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff d d' S v _).mpr
        ⟨e.symm (⟨v, i⟩, σ ⟨v, i⟩), (bipartiteMisEquiv_mem_iff hd hS ⟨v, i⟩ _).mpr rfl,
          by simp [e]⟩)⟩
  Equiv.ofBijective ψ ⟨fun i₁ i₂ heq ↦ by
    have hval : (σ ⟨v, i₁⟩).1 = (σ ⟨v, i₂⟩).1 := Sum.inr.inj (congrArg Subtype.val heq)
    have hueq : e.symm (⟨v, i₁⟩, σ ⟨v, i₁⟩) = e.symm (⟨v, i₂⟩, σ ⟨v, i₂⟩) := by_contra fun hne ↦
      hR ((bipartiteMisEquiv_mem_iff hd hS _ _).mpr rfl)
        ((bipartiteMisEquiv_mem_iff hd hS _ _).mpr rfl) hne
        ((bipartiteConfigSpaceEquivRel_iff_prod d d' _ _).mpr (by simpa using hval))
    exact eq_of_heq (Sigma.mk.inj (congrArg Prod.fst (e.symm.injective hueq))).2,
  fun ⟨w, hw⟩ ↦ by
    have hadj := (mem_neighborFinset _ _ _).mp hw
    cases w with
    | inl v₂ => exact absurd hadj (bipartiteConfigSpaceInducedGraph_not_adj_inl d d' S v v₂)
    | inr v' =>
      obtain ⟨u, huS, hv1, hv2⟩ :=
        (bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff d d' S v v').mp hadj
      let i : Fin (d v) := cast (by rw [hv1]) (e u).1.2
      have hxi : (⟨v, i⟩ : Stub d) = (e u).1 := Sigma.ext hv1.symm (by simp [i])
      have hσ : σ ⟨v, i⟩ = (e u).2 := (bipartiteMisEquiv_mem_iff hd hS ⟨v, i⟩ _).mp
        (by rw [hxi, Equiv.symm_apply_apply]; exact huS)
      exact ⟨i, Subtype.ext (by dsimp only [ψ]; rw [hσ, hv2])⟩⟩

private noncomputable def bipartiteMisInducedEquivR [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ}
    (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v)
    [(bipartiteConfigSpaceInducedGraph d d' S).LocallyFinite] (v' : V') :
    Fin (d' v') ≃ (bipartiteConfigSpaceInducedGraph d d' S).neighborFinset (.inr v') :=
  let e := bipartiteConfigSpaceVertexEquiv d d'
  let σ := bipartiteMisEquiv hd hS
  let ψ : Fin (d' v') → (bipartiteConfigSpaceInducedGraph d d' S).neighborFinset (.inr v') :=
    fun j ↦ ⟨.inl (σ.symm ⟨v', j⟩).1, (mem_neighborFinset _ _ _).mpr
      ((bipartiteConfigSpaceInducedGraph d d' S).adj_comm _ _ |>.mpr
        ((bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff d d' S _ v').mpr
          ⟨e.symm (σ.symm ⟨v', j⟩, ⟨v', j⟩),
            (bipartiteMisEquiv_mem_iff hd hS _ ⟨v', j⟩).mpr (σ.apply_symm_apply _),
            by simp [e]⟩))⟩
  Equiv.ofBijective ψ ⟨fun j₁ j₂ heq ↦ by
    have hval : (σ.symm ⟨v', j₁⟩).1 = (σ.symm ⟨v', j₂⟩).1 := Sum.inl.inj (congrArg Subtype.val heq)
    have hueq : e.symm (σ.symm ⟨v', j₁⟩, ⟨v', j₁⟩) = e.symm (σ.symm ⟨v', j₂⟩, ⟨v', j₂⟩) :=
      by_contra fun hne ↦ hR ((bipartiteMisEquiv_mem_iff hd hS _ _).mpr (σ.apply_symm_apply _))
        ((bipartiteMisEquiv_mem_iff hd hS _ _).mpr (σ.apply_symm_apply _)) hne
        ((bipartiteConfigSpaceEquivRel_iff_prod d d' _ _).mpr (by simpa using hval))
    exact eq_of_heq (Sigma.mk.inj (congrArg Prod.snd (e.symm.injective hueq))).2,
  fun ⟨w, hw⟩ ↦ by
    have hadj := (mem_neighborFinset _ _ _).mp hw
    cases w with
    | inr v₂' => exact absurd hadj (bipartiteConfigSpaceInducedGraph_not_adj_inr d d' S v' v₂')
    | inl v =>
      obtain ⟨u, huS, hv1, hv2⟩ := (bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff d d' S v v').mp
        hadj.symm
      let j : Fin (d' v') := cast (by rw [hv2]) (e u).2.2
      have hyj : (⟨v', j⟩ : Stub d') = (e u).2 := Sigma.ext hv2.symm (by simp [j])
      have hσ : σ (e u).1 = ⟨v', j⟩ := (bipartiteMisEquiv_mem_iff hd hS _ _).mp
        (by rw [hyj, Equiv.symm_apply_apply]; exact huS)
      exact ⟨j, Subtype.ext (by dsimp only [ψ]; rw [← hσ, σ.symm_apply_apply, hv1])⟩⟩

/-- Left degrees of `bipartiteConfigSpaceInducedGraph d d' S` equal `d` for any feasible maximum
independent set `S`. -/
theorem degree_inl_bipartiteConfigSpaceInducedGraph_eq_of_feasible [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v)
    [(bipartiteConfigSpaceInducedGraph d d' S).LocallyFinite] (v : V) :
    (bipartiteConfigSpaceInducedGraph d d' S).degree (.inl v) = d v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
  convert (Fintype.card_congr (bipartiteMisInducedEquivL hd hS hR v)).symm.trans
    (Fintype.card_fin (d v))

/-- Right degrees of `bipartiteConfigSpaceInducedGraph d d' S` equal `d'` for any feasible maximum
independent set `S`. -/
theorem degree_inr_bipartiteConfigSpaceInducedGraph_eq_of_feasible [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} (hd : degreeSequenceSum d = degreeSequenceSum d')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : (bipartiteConfigSpace d d').IsMaximumIndepSet S)
    (hR : (S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v)
    [(bipartiteConfigSpaceInducedGraph d d' S).LocallyFinite] (v' : V') :
    (bipartiteConfigSpaceInducedGraph d d' S).degree (.inr v') = d' v' := by
  classical
  rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
  convert (Fintype.card_congr (bipartiteMisInducedEquivR hd hS hR v')).symm.trans
    (Fintype.card_fin (d' v'))

private lemma degreeSequenceSum_eq_of_le_completeBipartiteGraph [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v') :
    degreeSequenceSum d = degreeSequenceSum d' := by
  classical
  let s : Finset (V ⊕ V') := Finset.univ.image Sum.inl
  let t : Finset (V ⊕ V') := Finset.univ.image Sum.inr
  have hcb := IsBipartiteWith.completeBipartiteGraph V V'
  have hbip : G.IsBipartiteWith (s : Set _) (t : Set _) :=
    ⟨by simpa [s, t] using hcb.disjoint, fun {_ _} hab ↦ by
      simpa [s, t] using hcb.mem_of_adj (hG hab)⟩
  have hsum := G.isBipartiteWith_sum_degrees_eq hbip
  simp only [s, t, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)] at hsum
  simp only [degreeSequenceSum_def, ← hdegL, ← hdegR, hsum]

private def adjInrOfInl {G : SimpleGraph (V ⊕ V')} (hG : G ≤ completeBipartiteGraph V V')
    {a : V} : ∀ {b : V ⊕ V'}, G.Adj (.inl a) b → {b' : V' // b = .inr b'}
  | .inl _, hab => False.elim (by simpa using hG hab)
  | .inr b', _ => ⟨b', rfl⟩

private def adjInlOfInr {G : SimpleGraph (V ⊕ V')} (hG : G ≤ completeBipartiteGraph V V')
    {a' : V'} : ∀ {b : V ⊕ V'}, G.Adj (.inr a') b → {b' : V // b = .inl b'}
  | .inl b', _ => ⟨b', rfl⟩
  | .inr _, hab => False.elim (by simpa using hG hab)

private lemma neighbor_equiv_heq {α γ : Type*} {G : SimpleGraph γ} [G.LocallyFinite]
    {f : α → γ} {d : α → ℕ} (φ : ∀ a : α, G.neighborFinset (f a) ≃ Fin (d a))
    {a a' : α} (ha : a = a') {u : G.neighborFinset (f a)} {u' : G.neighborFinset (f a')}
    (hu : u.1 = u'.1) : φ a u ≍ φ a' u' := by
  cases ha
  exact heq_of_eq (congrArg (φ a) (Subtype.ext hu))

private noncomputable def bipartiteEquivOfLabelings [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V')
    (φL : ∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v))
    (φR : ∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v')) : Stub d ≃ Stub d' where
  toFun x :=
    let w := (φL x.1).symm x.2
    let p := adjInrOfInl hG ((G.mem_neighborFinset _ _).mp w.2)
    ⟨p.1, φR p.1 ⟨.inl x.1, (G.mem_neighborFinset _ _).mpr
      (p.2 ▸ ((G.mem_neighborFinset _ _).mp w.2).symm)⟩⟩
  invFun y :=
    let w := (φR y.1).symm y.2
    let q := adjInlOfInr hG ((G.mem_neighborFinset _ _).mp w.2)
    ⟨q.1, φL q.1 ⟨.inr y.1, (G.mem_neighborFinset _ _).mpr
      (q.2 ▸ ((G.mem_neighborFinset _ _).mp w.2).symm)⟩⟩
  left_inv := fun ⟨v, i⟩ ↦ by
    dsimp only
    let w := (φL v).symm i
    let p := adjInrOfInl hG ((G.mem_neighborFinset _ _).mp w.2)
    let arg : G.neighborFinset (.inr p.1) :=
      ⟨.inl v, (G.mem_neighborFinset _ _).mpr (p.2 ▸ ((G.mem_neighborFinset _ _).mp w.2).symm)⟩
    have hval : ((φR p.1).symm (φR p.1 arg)).1 = .inl v :=
      congrArg Subtype.val ((φR p.1).symm_apply_apply arg)
    let q := adjInlOfInr hG ((G.mem_neighborFinset _ _).mp ((φR p.1).symm (φR p.1 arg)).2)
    have hq1 : q.1 = v := Sum.inl.inj (q.2.symm.trans hval)
    exact Sigma.ext hq1
      ((neighbor_equiv_heq φL hq1 p.2.symm).trans (heq_of_eq ((φL v).apply_symm_apply i)))
  right_inv := fun ⟨v', j⟩ ↦ by
    dsimp only
    let w := (φR v').symm j
    let q := adjInlOfInr hG ((G.mem_neighborFinset _ _).mp w.2)
    let arg : G.neighborFinset (.inl q.1) :=
      ⟨.inr v', (G.mem_neighborFinset _ _).mpr (q.2 ▸ ((G.mem_neighborFinset _ _).mp w.2).symm)⟩
    have hval : ((φL q.1).symm (φL q.1 arg)).1 = .inr v' :=
      congrArg Subtype.val ((φL q.1).symm_apply_apply arg)
    let p := adjInrOfInl hG ((G.mem_neighborFinset _ _).mp ((φL q.1).symm (φL q.1 arg)).2)
    have hp1 : p.1 = v' := Sum.inr.inj (p.2.symm.trans hval)
    exact Sigma.ext hp1
      ((neighbor_equiv_heq φR hp1 q.2.symm).trans (heq_of_eq ((φR v').apply_symm_apply j)))

private noncomputable def bipartiteMisOfLabelings [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V')
    (φL : ∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v))
    (φR : ∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v')) :
    Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) :=
  Finset.univ.image fun x : Stub d ↦
    (bipartiteConfigSpaceVertexEquiv d d').symm (x, bipartiteEquivOfLabelings hG φL φR x)

private lemma bipartiteMisOfLabelings_mem_fiber [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v')
    (φL : ∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v))
    (φR : ∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v')) :
    bipartiteMisOfLabelings hG φL φR ∈ bipartiteConfigSpaceRealizationFiber d d' G := by
  let σ := bipartiteEquivOfLabelings hG φL φR
  let S := bipartiteMisOfLabelings hG φL φR
  let e := bipartiteConfigSpaceVertexEquiv d d'
  have hd := degreeSequenceSum_eq_of_le_completeBipartiteGraph hG hdegL hdegR
  -- Step 1: Verify that `S` is a maximum independent set of `bipartiteConfigSpace d d'`.
  have hSind : (bipartiteConfigSpace d d').IsIndepSet (S : Set _) := by
    rw [isIndepSet_bipartiteConfigSpace_iff_pairwise]
    intro u hu v hv hne
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hx12 : x₁ ≠ x₂ := fun h ↦ hne (by rw [h])
    simp only [Equiv.apply_symm_apply]
    exact ⟨hx12, fun h ↦ hx12 (σ.injective h)⟩
  have hScard : S.card = degreeSequenceSum d := by
    dsimp only [S, bipartiteMisOfLabelings]
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst (e.symm.injective h)),
      Finset.card_univ, card_stub]
  rw [mem_bipartiteConfigSpaceRealizationFiber_iff]
  refine ⟨(bipartiteConfigSpace_isMaximumIndepSet_iff_card rfl hd.symm S).mpr ⟨hSind, hScard⟩,
    ?_, ?_⟩
  -- Step 2: Show distinct elements of `S` are not `bipartiteConfigSpaceEquivRel`-related.
  · intro u hu v hv hne hrel
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    rw [bipartiteConfigSpaceEquivRel_iff_prod] at hrel
    simp only [Equiv.apply_symm_apply] at hrel
    rcases x₁ with ⟨a, i₁⟩
    rcases x₂ with ⟨b, i₂⟩
    dsimp only at hrel
    obtain ⟨rfl, hsnd⟩ := hrel
    simp only [bipartiteEquivOfLabelings, Equiv.coe_fn_mk] at hsnd
    have hw₁ := (adjInrOfInl hG ((G.mem_neighborFinset _ _).mp ((φL a).symm i₁).2)).2
    have hw₂ := (adjInrOfInl hG ((G.mem_neighborFinset _ _).mp ((φL a).symm i₂).2)).2
    have hi : i₁ = i₂ := (φL a).symm.injective
      (Subtype.ext (hw₁.trans (by rw [hsnd]; exact hw₂.symm)))
    exact hne (by rw [hi])
  -- Step 3: Verify that `bipartiteConfigSpaceInducedGraph d d' S = G`.
  · have hLR : ∀ (v : V) (v' : V'),
        (bipartiteConfigSpaceInducedGraph d d' S).Adj (.inl v) (.inr v') ↔
          G.Adj (.inl v) (.inr v') := fun v v' ↦ by
      rw [bipartiteConfigSpaceInducedGraph_adj_inl_inr_iff]
      refine ⟨?_, fun hab ↦ ?_⟩
      · rintro ⟨u, hu, hv, hv'⟩
        obtain ⟨⟨a, i⟩, -, rfl⟩ := Finset.mem_image.mp hu
        simp only [Equiv.apply_symm_apply] at hv hv'
        subst hv
        have hmem := (G.mem_neighborFinset _ _).mp ((φL a).symm i).2
        have hbase := (adjInrOfInl hG hmem).2
        have hσv' : (σ ⟨a, i⟩).1 = v' := hv'
        simp only [σ, bipartiteEquivOfLabelings, Equiv.coe_fn_mk] at hσv'
        rw [hσv'] at hbase
        rwa [hbase] at hmem
      · let arg : G.neighborFinset (.inl v) := ⟨.inr v', (G.mem_neighborFinset _ _).mpr hab⟩
        refine ⟨e.symm (⟨v, φL v arg⟩, σ ⟨v, φL v arg⟩),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
        · simp [e]
        · have hmem := (G.mem_neighborFinset _ _).mp ((φL v).symm (φL v arg)).2
          have hv' : (σ ⟨v, φL v arg⟩).1 = v' := Sum.inr.inj
            ((adjInrOfInl hG hmem).2.symm.trans
              (congrArg Subtype.val ((φL v).symm_apply_apply arg)))
          simpa [e] using hv'
    ext a b
    cases a with
    | inl v₁ => cases b with
      | inl v₂ =>
        exact ⟨fun h ↦ absurd h (bipartiteConfigSpaceInducedGraph_not_adj_inl d d' S v₁ v₂),
          fun h ↦ by simpa using hG h⟩
      | inr v' => exact hLR v₁ v'
    | inr v₁' => cases b with
      | inl v₂ =>
        rw [(bipartiteConfigSpaceInducedGraph d d' S).adj_comm, G.adj_comm]
        exact hLR v₂ v₁'
      | inr v₂' =>
        exact ⟨fun h ↦ absurd h (bipartiteConfigSpaceInducedGraph_not_adj_inr d d' S v₁' v₂'),
          fun h ↦ by simpa using hG h⟩

private lemma bipartiteMisOfLabelings_injective [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V') :
    Function.Injective (fun φ :
      (∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v)) ×
        (∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v')) ↦
      bipartiteMisOfLabelings hG φ.1 φ.2) := by
  rintro ⟨φL₁, φR₁⟩ ⟨φL₂, φR₂⟩ heq
  dsimp only at heq
  have hσ : ∀ x : Stub d, bipartiteEquivOfLabelings hG φL₁ φR₁ x =
      bipartiteEquivOfLabelings hG φL₂ φR₂ x := fun x ↦ by
    have hmem : (bipartiteConfigSpaceVertexEquiv d d').symm
        (x, bipartiteEquivOfLabelings hG φL₁ φR₁ x) ∈
        bipartiteMisOfLabelings hG φL₁ φR₁ := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    rw [heq] at hmem
    obtain ⟨x', -, hx'⟩ := Finset.mem_image.mp hmem
    have hp := (bipartiteConfigSpaceVertexEquiv d d').symm.injective hx'
    exact (congrArg Prod.snd hp).symm.trans
      (congrArg (bipartiteEquivOfLabelings hG φL₂ φR₂) (congrArg Prod.fst hp))
  have hL : φL₁ = φL₂ := by
    funext v; apply Equiv.ext; intro w; let i := φL₁ v w
    have hσi : (bipartiteEquivOfLabelings hG φL₂ φR₂ ⟨v, i⟩).1 =
        (bipartiteEquivOfLabelings hG φL₁ φR₁ ⟨v, i⟩).1 := congrArg Sigma.fst (hσ ⟨v, i⟩).symm
    simp only [bipartiteEquivOfLabelings, Equiv.coe_fn_mk] at hσi
    have hw₁ := (adjInrOfInl hG ((G.mem_neighborFinset _ _).mp ((φL₁ v).symm i).2)).2
    have hw₂ := (adjInrOfInl hG ((G.mem_neighborFinset _ _).mp ((φL₂ v).symm i).2)).2
    have hsym₁ : ((φL₁ v).symm i).1 = w.1 := congrArg Subtype.val ((φL₁ v).symm_apply_apply w)
    exact ((φL₂ v).symm_apply_eq).mp
      (Subtype.ext (hw₂.trans (by rw [hσi]; exact hw₁.symm.trans hsym₁)))
  have hR : φR₁ = φR₂ := by
    funext v'; apply Equiv.ext; intro w; let j := φR₁ v' w
    have hσj := congrArg (bipartiteEquivOfLabelings hG φL₂ φR₂).symm
      (hσ ((bipartiteEquivOfLabelings hG φL₁ φR₁).symm ⟨v', j⟩))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hσj
    have hσj1 : ((bipartiteEquivOfLabelings hG φL₂ φR₂).symm ⟨v', j⟩).1 =
        ((bipartiteEquivOfLabelings hG φL₁ φR₁).symm ⟨v', j⟩).1 := congrArg Sigma.fst hσj
    simp only [bipartiteEquivOfLabelings, Equiv.coe_fn_symm_mk] at hσj1
    have hw₁ := (adjInlOfInr hG ((G.mem_neighborFinset _ _).mp ((φR₁ v').symm j).2)).2
    have hw₂ := (adjInlOfInr hG ((G.mem_neighborFinset _ _).mp ((φR₂ v').symm j).2)).2
    have hsym₁ : ((φR₁ v').symm j).1 = w.1 := congrArg Subtype.val ((φR₁ v').symm_apply_apply w)
    exact ((φR₂ v').symm_apply_eq).mp
      (Subtype.ext (hw₂.trans (by rw [hσj1]; exact hw₁.symm.trans hsym₁)))
  exact Prod.ext hL hR

private lemma bipartiteMisOfLabelings_surjective [Fintype V] [Fintype V']
    [DecidableEq V] [DecidableEq V'] {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v')
    {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet)}
    (hS : S ∈ bipartiteConfigSpaceRealizationFiber d d' G) :
    ∃ φ : (∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v)) ×
        (∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v')),
      bipartiteMisOfLabelings hG φ.1 φ.2 = S := by
  classical
  obtain ⟨hSmis, hSR, hSG⟩ := (mem_bipartiteConfigSpaceRealizationFiber_iff d d' G S).mp hS
  have hd := degreeSequenceSum_eq_of_le_completeBipartiteGraph hG hdegL hdegR
  have : DecidableRel (bipartiteConfigSpaceInducedGraph d d' S).Adj := Classical.decRel _
  let φL : ∀ v : V, G.neighborFinset (.inl v) ≃ Fin (d v) := fun v ↦
    ((bipartiteMisInducedEquivL hd hSmis hSR v).trans (neighborFinsetEquivOfEq hSG (.inl v))).symm
  let φR : ∀ v' : V', G.neighborFinset (.inr v') ≃ Fin (d' v') := fun v' ↦
    ((bipartiteMisInducedEquivR hd hSmis hSR v').trans
      (neighborFinsetEquivOfEq hSG (.inr v'))).symm
  refine ⟨(φL, φR), ?_⟩
  have hσ_eq : ∀ x : Stub d, bipartiteEquivOfLabelings hG φL φR x =
      bipartiteMisEquiv hd hSmis x := fun ⟨v, i⟩ ↦ by
    let y := bipartiteMisEquiv hd hSmis ⟨v, i⟩
    have hmemL := (G.mem_neighborFinset _ _).mp ((φL v).symm i).2
    have hφL_val : ((φL v).symm i).1 = .inr y.1 := by
      dsimp only [φL]
      rw [Equiv.symm_symm, Equiv.trans_apply, neighborFinsetEquivOfEq_apply_coe]
      rfl
    have hp1 : (adjInrOfInl hG hmemL).1 = y.1 :=
      Sum.inr.inj ((adjInrOfInl hG hmemL).2.symm.trans hφL_val)
    have hsym_y : (((bipartiteMisInducedEquivR hd hSmis hSR y.1).trans
        (neighborFinsetEquivOfEq hSG (.inr y.1))) y.2).1 = .inl v := by
      rw [Equiv.trans_apply, neighborFinsetEquivOfEq_apply_coe]
      exact congrArg Sum.inl
        (congrArg Sigma.fst ((bipartiteMisEquiv hd hSmis).symm_apply_apply ⟨v, i⟩))
    have hφR : φR y.1 ⟨.inl v, (G.mem_neighborFinset _ _).mpr
        (hφL_val ▸ hmemL).symm⟩ = y.2 :=
      (((bipartiteMisInducedEquivR hd hSmis hSR y.1).trans
        (neighborFinsetEquivOfEq hSG (.inr y.1))).symm_apply_eq).mpr (Subtype.ext hsym_y.symm)
    exact Sigma.ext hp1 ((neighbor_equiv_heq φR hp1 rfl).trans (heq_of_eq hφR))
  ext u
  simp only [bipartiteMisOfLabelings, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun huS ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    rw [hσ_eq x]
    exact (bipartiteMisEquiv_mem_iff hd hSmis x _).mpr rfl
  · let e := bipartiteConfigSpaceVertexEquiv d d'
    have hu' : e.symm ((e u).1, (e u).2) ∈ S := by simpa [e] using huS
    refine ⟨(e u).1, ?_⟩
    rw [hσ_eq, (bipartiteMisEquiv_mem_iff hd hSmis (e u).1 (e u).2).mp hu',
      Prod.mk.eta, Equiv.symm_apply_apply]

/-- Exact bipartite realization fiber count:
`|(bipartiteConfigSpaceRealizationFiber d d' G)| = (∏ v, (d v)!) * (∏ v', (d' v')!)`. -/
theorem card_bipartiteConfigSpaceRealizationFiber [Fintype V] [Fintype V']
    {d : V → ℕ} {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')}
    [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v') :
    (bipartiteConfigSpaceRealizationFiber d d' G).card =
      (∏ v : V, (d v).factorial) * (∏ v' : V', (d' v').factorial) := by
  classical
  -- Step 1: Rewrite the factorial product as the cardinality of dependent stub-labeling pairs.
  have hprodL := card_pi_equiv_fin (fun v : V ↦ by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdegL v])
  have hprodR := card_pi_equiv_fin (fun v' : V' ↦ by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree, hdegR v'])
  rw [← hprodL, ← hprodR, ← Fintype.card_prod,
    ← Fintype.card_coe (bipartiteConfigSpaceRealizationFiber d d' G)]
  -- Step 2: Establish a bijection from dependent labeling pairs onto the realization fiber.
  refine (Fintype.card_of_bijective (f := fun φ ↦
    ⟨bipartiteMisOfLabelings hG φ.1 φ.2,
      bipartiteMisOfLabelings_mem_fiber hG hdegL hdegR φ.1 φ.2⟩) ⟨?_, ?_⟩).symm
  · intro φ₁ φ₂ heq
    exact bipartiteMisOfLabelings_injective hG (Subtype.mk.inj heq)
  · rintro ⟨S, hS⟩
    obtain ⟨φ, hφ⟩ := bipartiteMisOfLabelings_surjective hG hdegL hdegR hS
    exact ⟨φ, Subtype.ext hφ⟩

/-- `Nat.card` form of the exact bipartite realization fiber count for locally finite `G`. -/
theorem natCard_bipartiteConfigSpaceRealizationFiber [Fintype V] [Fintype V'] {d : V → ℕ}
    {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')} [G.LocallyFinite]
    (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v') :
    Nat.card {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) //
      (bipartiteConfigSpace d d').IsMaximumIndepSet S ∧
      ((S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d' u v) ∧
      bipartiteConfigSpaceInducedGraph d d' S = G} =
      (∏ v : V, (d v).factorial) * (∏ v' : V', (d' v').factorial) := by
  classical
  have : Fintype ↥((completeBipartiteGraph (Stub d) (Stub d')).edgeSet) :=
    Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d').symm
  rw [natCard_filter_eq_card (mem_bipartiteConfigSpaceRealizationFiber_iff d d' G)]
  convert @card_bipartiteConfigSpaceRealizationFiber V V' _ _ d d' G (Classical.decRel G.Adj) hG
    (fun v ↦ by convert hdegL v) (fun v' ↦ by convert hdegR v')

/-- Every bipartite simple graph `G ≤ completeBipartiteGraph V V'` with left degrees `d` and right
degrees `d'` has a nonempty realization fiber. -/
theorem bipartiteConfigSpaceRealizationFiber_nonempty [Fintype V] [Fintype V'] {d : V → ℕ}
    {d' : V' → ℕ} {G : SimpleGraph (V ⊕ V')} [DecidableRel G.Adj]
    (hG : G ≤ completeBipartiteGraph V V')
    (hdegL : ∀ v : V, G.degree (.inl v) = d v) (hdegR : ∀ v' : V', G.degree (.inr v') = d' v') :
    (bipartiteConfigSpaceRealizationFiber d d' G).Nonempty := by
  rw [← Finset.card_pos, card_bipartiteConfigSpaceRealizationFiber hG hdegL hdegR]
  exact Nat.mul_pos (Finset.prod_pos fun v _ ↦ Nat.factorial_pos (d v))
    (Finset.prod_pos fun v' _ ↦ Nat.factorial_pos (d' v'))

end BipartiteFiber

section BipartiteWitnesses

-- Sanity check: `Fin 2 → 1` matching `inl i ~ inr i` has fiber card 1 and is two-uniform.
example :
    let d : Fin 2 → ℕ := fun _ ↦ 1
    let G : SimpleGraph (Fin 2 ⊕ Fin 2) := SimpleGraph.mk
      (fun a b ↦ ∃ i : Fin 2, (a = .inl i ∧ b = .inr i) ∨ (a = .inr i ∧ b = .inl i))
      ⟨by rintro a b ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
          [exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩]⟩
      ⟨by rintro a ⟨i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩; · exact Sum.inl_ne_inr h
          · exact Sum.inr_ne_inl h⟩
    Nat.card ↥((completeBipartiteGraph (Stub d) (Stub d)).edgeSet) = 4 ∧
      (bipartiteConfigSpace d d).indepNum = 2 ∧
      (bipartiteConfigSpace d d).IsTwoUniform ∧
      (bipartiteConfigSpaceRealizationFiber d d G).card = 1 := by
  intro d G
  have : Fintype ↥((completeBipartiteGraph (Stub d) (Stub d)).edgeSet) :=
    Fintype.ofEquiv _ (bipartiteConfigSpaceVertexEquiv d d).symm
  let _ : DecidableRel G.Adj := fun a b ↦ inferInstanceAs (Decidable
    (∃ i : Fin 2, (a = .inl i ∧ b = .inr i) ∨ (a = .inr i ∧ b = .inl i)))
  have hG : G ≤ completeBipartiteGraph (Fin 2) (Fin 2) := by
    rintro a b ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  have hdegL : ∀ v : Fin 2, G.degree (.inl v) = d v := Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  have hdegR : ∀ v' : Fin 2, G.degree (.inr v') = d v' :=
    Fin.forall_fin_two.mpr ⟨by decide, by decide⟩
  refine ⟨by rw [Nat.card_eq_fintype_card, card_bipartiteConfigSpace_vertex]; decide,
    by rw [bipartiteConfigSpace_indepNum_eq_min]; decide,
    bipartiteConfigSpace_isTwoUniform_of_eq rfl (by decide),
    by rw [card_bipartiteConfigSpaceRealizationFiber hG hdegL hdegR]; decide⟩

-- Sanity check: 2-regular `K_{2,2}` has realization fiber cardinality 16.
example :
    let d : Fin 2 → ℕ := fun _ ↦ 2
    Nat.card {S : Finset ↥((completeBipartiteGraph (Stub d) (Stub d)).edgeSet) //
      (bipartiteConfigSpace d d).IsMaximumIndepSet S ∧
      ((S : Set _).Pairwise fun u v ↦ ¬ bipartiteConfigSpaceEquivRel d d u v) ∧
      bipartiteConfigSpaceInducedGraph d d S = completeBipartiteGraph (Fin 2) (Fin 2)} = 16 := by
  classical
  intro d
  have : DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj := Classical.decRel _
  have hdegL : ∀ v : Fin 2, (completeBipartiteGraph (Fin 2) (Fin 2)).degree (.inl v) = d v := by
    intro v; rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
    refine (Fintype.card_congr
      { toFun := fun u ↦ match h : u.1 with
          | .inr j => j | .inl _ => False.elim (by have := u.2; simp [h] at this)
        invFun := fun j ↦ ⟨.inr j, by simp⟩
        left_inv := fun ⟨u, hu⟩ ↦ by cases u <;> [simp at hu; rfl]
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 2)
  have hdegR : ∀ v' : Fin 2, (completeBipartiteGraph (Fin 2) (Fin 2)).degree (.inr v') = d v' := by
    intro v'; rw [← card_neighborFinset_eq_degree, ← Fintype.card_coe]
    refine (Fintype.card_congr
      { toFun := fun u ↦ match h : u.1 with
          | .inl i => i | .inr _ => False.elim (by have := u.2; simp [h] at this)
        invFun := fun i ↦ ⟨.inl i, by simp⟩
        left_inv := fun ⟨u, hu⟩ ↦ by cases u <;> [rfl; simp at hu]
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin 2)
  rw [natCard_bipartiteConfigSpaceRealizationFiber le_rfl hdegL hdegR]; decide

end BipartiteWitnesses

end PaperLib.SimpleGraph

module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.StructuralDecomposition.Twin

/-!
# Graph Twin Equivalence Classes, Dichotomy, and Twin-Reduced Graphs

This module develops the canonical twin equivalence relation on the vertices of any simple graph
`G : SimpleGraph V` over an arbitrary vertex type `V : Type*`, its quotient `SimpleGraph.TwinClass`,
the modular partition into twin classes, the clique-or-independent dichotomy for each twin class,
the twin-reduced quotient graph `SimpleGraph.twinReducedGraph`, Gallai's substitution
reconstruction, cograph and connectivity invariance under twin reduction, isomorphism and complement
functoriality, and concrete `[Nontrivial]` separating witnesses.

1. **Twin equivalence relation and twin classes (`def:sd_twin_class`,
   `prop:sd_twin_class_partition`)**:
   - `SimpleGraph.twinClassSetoid`: the equivalence relation `u = v ∨ G.AreTwins u v` on `V`,
     with decidability on finite graphs and the removed-endpoint neighborhood characterization
     `G.neighborSet u \ {v} = G.neighborSet v \ {u}` (`twinClassSetoid_iff_neighborSet_diff`).
   - `SimpleGraph.TwinClass`: the quotient type `Quotient G.twinClassSetoid`.
   - `SimpleGraph.twinClass`: the fiber `{v : V | Quotient.mk G.twinClassSetoid v = c}` of a twin
     class `c : G.TwinClass`, forming a nonempty, pairwise disjoint cover of `Set.univ`.
2. **Modularity and clique/independent dichotomy (`thm:sd_twin_class_dichotomy`)**:
   - Every twin class is a module (`SimpleGraph.isModule_twinClass`), and the family of all twin
     classes forms a modular partition (`SimpleGraph.isModularPartition_twinClass`).
   - Every twin class is either a clique or an independent set
     (`SimpleGraph.twinClass_isClique_or_isIndepSet`), exclusively whenever
     `2 ≤ (G.twinClass c).ncard` (`SimpleGraph.not_isClique_and_isIndepSet_of_two_le_ncard`);
     equivalently, `G.induce (G.twinClass c) = ⊤ ∨ G.induce (G.twinClass c) = ⊥`
     (`SimpleGraph.twinClass_induce_eq_top_or_bot`).
   - Distinct twin classes have complete or empty cross-adjacency
     (`SimpleGraph.twinClass_adj_forall_or_disjoint`).
3. **Twin-reduced graph, substitution reconstruction, and structural preservation
   (`def:sd_twin_reduced_graph`, `thm:sd_twin_reduced_structure`)**:
   - `SimpleGraph.twinReducedGraph`: the modular quotient `G.modularQuotient G.twinClass`.
   - Transversal embedding and isomorphism (`SimpleGraph.twinReducedGraphEmbedding`,
     `SimpleGraph.twinReducedGraphIso`), Gallai substitution reconstruction
     (`SimpleGraph.twinSubstIso`), isomorphism with `G` when `G` is twin-free
     (`SimpleGraph.twinReducedGraphIsoSelf`), cograph equivalence
     (`SimpleGraph.isCograph_iff_twinReducedGraph`), and reachability/connectivity equivalence under
     `[Nontrivial G.TwinClass]` (`SimpleGraph.reachable_twinReducedGraph_iff`,
     `SimpleGraph.preconnected_twinReducedGraph_iff`,
     `SimpleGraph.Connected.twinReducedGraph_iff`).
4. **Functoriality and concrete witnesses (`prop:sd_twin_class_functorial`,
   `rem:sd_twin_class_witnesses`)**:
   - Isomorphism functoriality (`SimpleGraph.Iso.twinClassEquiv`,
     `SimpleGraph.Iso.twinReducedGraphIso`) and complement duality
     (`SimpleGraph.complTwinClassEquiv`, `SimpleGraph.complTwinReducedGraphIso`).
   - Concrete witnesses separating false-twin independent classes (`cycleGraph 4`), true-twin clique
     classes (`cycleGraph 3`), and twin-free singleton classes (`pathGraph 4`).

## Main declarations

* `SimpleGraph.twinClassSetoid`, `SimpleGraph.TwinClass`, `SimpleGraph.twinClass`
* `SimpleGraph.twinClassSetoid_iff`, `SimpleGraph.twinClassSetoid_iff_neighborSet_diff`,
  `SimpleGraph.isModule_twinClass`, `SimpleGraph.isModularPartition_twinClass`
* `SimpleGraph.twinClass_isClique_or_isIndepSet`,
  `SimpleGraph.not_isClique_and_isIndepSet_of_two_le_ncard`,
  `SimpleGraph.twinClass_induce_eq_top_or_bot`, `SimpleGraph.twinClass_adj_forall_or_disjoint`
* `SimpleGraph.twinReducedGraph`, `SimpleGraph.twinReducedGraph_adj`,
  `SimpleGraph.twinReducedGraph_mk_adj_iff`, `SimpleGraph.twinReducedGraphIso`,
  `SimpleGraph.twinSubstIso`, `SimpleGraph.isCograph_iff_twinReducedGraph`,
  `SimpleGraph.Connected.twinReducedGraph_iff`
* `SimpleGraph.Iso.twinClassEquiv`, `SimpleGraph.Iso.twinReducedGraphIso`,
  `SimpleGraph.complTwinReducedGraphIso`
-/

public section

open Function

namespace SimpleGraph

/-! ### Twin equivalence relation and twin-class partition -/

section TwinClassPartition

variable {V : Type*}

private lemma twinRel_equivalence (G : SimpleGraph V) :
    Equivalence (fun u v : V ↦ u = v ∨ G.AreTwins u v) where
  refl _ := Or.inl rfl
  symm h := h.elim (fun heq ↦ Or.inl heq.symm) (fun ht ↦ Or.inr ht.symm)
  trans := by
    rintro u v w (rfl | huv) (rfl | hvw)
    · exact Or.inl rfl
    · exact Or.inr hvw
    · exact Or.inr huv
    · by_cases huw : u = w
      · exact Or.inl huw
      · refine Or.inr ⟨huw, fun z hzu hzw ↦ ?_⟩
        by_cases hzv : z = v
        · subst hzv
          exact (G.adj_comm u z).trans <|
            ((hvw.adj_iff huv.ne huw).trans (G.adj_comm w u)).trans <|
              ((huv.adj_iff (Ne.symm huw) hvw.ne.symm).trans (G.adj_comm z w))
        · exact (huv.adj_iff hzu hzv).trans (hvw.adj_iff hzv hzw)

/-- The twin equivalence relation `u = v ∨ G.AreTwins u v` on the vertices of `G`, packaged as a
`Setoid V`. -/
def twinClassSetoid (G : SimpleGraph V) : Setoid V :=
  ⟨fun u v ↦ u = v ∨ G.AreTwins u v, twinRel_equivalence G⟩

/-- Definitional expansion of `SimpleGraph.twinClassSetoid`. -/
theorem twinClassSetoid_def (G : SimpleGraph V) :
    G.twinClassSetoid.r = fun u v ↦ u = v ∨ G.AreTwins u v := by
  rfl

/-- Equivalence unfolding `SimpleGraph.twinClassSetoid`. -/
@[simp]
theorem twinClassSetoid_iff {G : SimpleGraph V} {u v : V} :
    G.twinClassSetoid.r u v ↔ u = v ∨ G.AreTwins u v := by
  rfl

/-- Decidability of `SimpleGraph.twinClassSetoid` on finite vertex types with decidable equality and
adjacency. -/
instance instDecidableRelTwinClassSetoid [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel G.twinClassSetoid.r :=
  fun _ _ ↦ decidable_of_iff' _ twinClassSetoid_iff

/-- Two vertices `u` and `v` are twin-equivalent in `G` if and only if their open neighborhoods
coincide after removing the other endpoint: `G.neighborSet u \ {v} = G.neighborSet v \ {u}`. -/
theorem twinClassSetoid_iff_neighborSet_diff {G : SimpleGraph V} {u v : V} :
    G.twinClassSetoid.r u v ↔ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rw [twinClassSetoid_iff]
  refine ⟨fun h ↦ ?_, fun hN ↦ ?_⟩
  · rcases h with rfl | ht
    · rfl
    · ext w
      simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
      refine ⟨fun ⟨huw, hwv⟩ ↦ ⟨(ht.adj_iff huw.ne.symm hwv).mp huw, huw.ne.symm⟩,
        fun ⟨hvw, hwu⟩ ↦ ⟨(ht.adj_iff hwu hvw.ne.symm).mpr hvw, hvw.ne.symm⟩⟩
  · by_cases huv : u = v
    · exact Or.inl huv
    · refine Or.inr ⟨huv, fun w hwu hwv ↦ ?_⟩
      have hmem := Set.ext_iff.mp hN w
      simpa only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff,
        and_iff_left hwv, and_iff_left hwu] using hmem

/-- Twin equivalence is invariant under graph complementation. -/
theorem twinClassSetoid_compl_iff {G : SimpleGraph V} {u v : V} :
    Gᶜ.twinClassSetoid.r u v ↔ G.twinClassSetoid.r u v := by
  simp only [twinClassSetoid_iff, areTwins_compl]

/-- The twin setoid of `Gᶜ` coincides with that of `G`. -/
theorem twinClassSetoid_compl (G : SimpleGraph V) : Gᶜ.twinClassSetoid = G.twinClassSetoid :=
  Setoid.ext fun _ _ ↦ twinClassSetoid_compl_iff

/-- The type of twin equivalence classes of vertices in `G`. -/
abbrev TwinClass (G : SimpleGraph V) := Quotient G.twinClassSetoid

/-- The vertex subset (fiber) belonging to a twin equivalence class `c : G.TwinClass`. -/
def twinClass (G : SimpleGraph V) (c : G.TwinClass) : Set V :=
  {v : V | Quotient.mk G.twinClassSetoid v = c}

/-- Definitional expansion of `SimpleGraph.twinClass`. -/
theorem twinClass_def (G : SimpleGraph V) (c : G.TwinClass) :
    G.twinClass c = {v : V | Quotient.mk G.twinClassSetoid v = c} := by
  rfl

/-- Membership in a twin class `G.twinClass c` characterizes vertices projecting to `c`. -/
@[simp, grind =]
theorem mem_twinClass_iff {G : SimpleGraph V} {c : G.TwinClass} {v : V} :
    v ∈ G.twinClass c ↔ Quotient.mk G.twinClassSetoid v = c := by
  rfl

/-- Membership in the twin class of `v` is equivalent to `u = v ∨ G.AreTwins u v`. -/
theorem mem_twinClass_mk_iff {G : SimpleGraph V} {u v : V} :
    u ∈ G.twinClass (Quotient.mk G.twinClassSetoid v) ↔ u = v ∨ G.AreTwins u v := by
  simp [Quotient.eq]

/-- Every vertex belongs to its own twin class. -/
theorem mem_twinClass_self (G : SimpleGraph V) (v : V) :
    v ∈ G.twinClass (Quotient.mk G.twinClassSetoid v) := by
  rfl

/-- Every twin class is nonempty. -/
theorem twinClass_nonempty (G : SimpleGraph V) (c : G.TwinClass) : (G.twinClass c).Nonempty :=
  Quotient.mk_surjective c

/-- Distinct twin classes have distinct underlying vertex sets (`G.twinClass` is injective). -/
theorem twinClass_injective (G : SimpleGraph V) : Injective G.twinClass := by
  intro c₁ c₂ h
  obtain ⟨v, hv⟩ := G.twinClass_nonempty c₁
  have hv2 : v ∈ G.twinClass c₂ := h ▸ hv
  rw [mem_twinClass_iff] at hv hv2
  exact hv.symm.trans hv2

/-- Two twin classes have equal vertex subsets if and only if they are equal. -/
@[simp]
theorem twinClass_eq_iff {G : SimpleGraph V} {c₁ c₂ : G.TwinClass} :
    G.twinClass c₁ = G.twinClass c₂ ↔ c₁ = c₂ :=
  G.twinClass_injective.eq_iff

/-- Distinct twin classes are disjoint. -/
theorem twinClass_disjoint_of_ne {G : SimpleGraph V} {c₁ c₂ : G.TwinClass} (hne : c₁ ≠ c₂) :
    Disjoint (G.twinClass c₁) (G.twinClass c₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The twin classes of `G` are pairwise disjoint. -/
theorem twinClass_pairwiseDisjoint (G : SimpleGraph V) :
    Pairwise (fun c₁ c₂ : G.TwinClass ↦ Disjoint (G.twinClass c₁) (G.twinClass c₂)) :=
  fun _ _ ↦ G.twinClass_disjoint_of_ne

/-- The twin classes of `G` cover the entire vertex set `Set.univ`. -/
theorem twinClass_iUnion_eq_univ (G : SimpleGraph V) :
    (⋃ c : G.TwinClass, G.twinClass c) = Set.univ :=
  Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.mpr ⟨Quotient.mk G.twinClassSetoid v, rfl⟩

/-- Any two vertices in the same twin class are twin-equivalent. -/
theorem twinClassSetoid_of_mem_twinClass {G : SimpleGraph V} {c : G.TwinClass} {u v : V}
    (hu : u ∈ G.twinClass c) (hv : v ∈ G.twinClass c) : G.twinClassSetoid.r u v :=
  Quotient.exact (hu.trans hv.symm)

/-- Any two distinct vertices in the same twin class are twins in `G`. -/
theorem areTwins_of_mem_twinClass {G : SimpleGraph V} {c : G.TwinClass} {u v : V}
    (hu : u ∈ G.twinClass c) (hv : v ∈ G.twinClass c) (huv : u ≠ v) : G.AreTwins u v :=
  (twinClassSetoid_iff.mp (twinClassSetoid_of_mem_twinClass hu hv)).resolve_left huv

/-- A graph is twin-free (`¬ G.HasTwinPair`) if and only if the quotient map
`Quotient.mk G.twinClassSetoid` is injective. -/
theorem not_hasTwinPair_iff_injective_mk (G : SimpleGraph V) :
    ¬ G.HasTwinPair ↔ Injective (Quotient.mk G.twinClassSetoid) := by
  refine ⟨fun h u v heq ↦ ?_, fun hinj ⟨u, v, ht⟩ ↦ ?_⟩
  · rcases twinClassSetoid_iff.mp (Quotient.exact heq) with rfl | ht
    · rfl
    · exact (h ⟨u, v, ht⟩).elim
  · exact ht.ne (hinj (Quotient.sound (twinClassSetoid_iff.mpr (Or.inr ht))))

/-- A graph is twin-free (`¬ G.HasTwinPair`) if and only if every twin class is a subsingleton. -/
theorem not_hasTwinPair_iff_forall_subsingleton_twinClass (G : SimpleGraph V) :
    ¬ G.HasTwinPair ↔ ∀ c : G.TwinClass, (G.twinClass c).Subsingleton := by
  rw [not_hasTwinPair_iff_injective_mk]
  refine ⟨fun hinj c u hu v hv ↦ hinj (hu.trans hv.symm), fun hsub u v heq ↦ ?_⟩
  exact hsub (Quotient.mk G.twinClassSetoid v) heq rfl

/-- The edgeless graph `⊥` has at most one twin class (`Subsingleton (⊥).TwinClass`). -/
theorem subsingleton_twinClass_bot (V : Type*) : Subsingleton (⊥ : SimpleGraph V).TwinClass :=
  ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun u v ↦ Quotient.sound <| by
    change (⊥ : SimpleGraph V).twinClassSetoid.r u v
    by_cases huv : u = v <;> simp [huv]⟩

/-- The complete graph `⊤` has at most one twin class (`Subsingleton (⊤).TwinClass`). -/
theorem subsingleton_twinClass_top (V : Type*) : Subsingleton (⊤ : SimpleGraph V).TwinClass :=
  ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun u v ↦ Quotient.sound <| by
    change (⊤ : SimpleGraph V).twinClassSetoid.r u v
    by_cases huv : u = v <;> simp [huv]⟩

end TwinClassPartition

/-! ### Modularity and the clique/independent dichotomy -/

section ModularityAndDichotomy

variable {V : Type*}

/-- Every twin class `G.twinClass c` is a module of `G`. -/
theorem isModule_twinClass (G : SimpleGraph V) (c : G.TwinClass) : G.IsModule (G.twinClass c) := by
  intro x hx u v hu hv
  rcases eq_or_ne u v with rfl | huv
  · rfl
  · have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    exact (G.adj_comm x u).trans
      (((areTwins_of_mem_twinClass hu hv huv).adj_iff hxu hxv).trans (G.adj_comm v x))

/-- The twin classes of `G` form a modular partition of `G`. -/
theorem isModularPartition_twinClass (G : SimpleGraph V) : G.IsModularPartition G.twinClass :=
  ⟨G.twinClass_nonempty, G.twinClass_pairwiseDisjoint, G.twinClass_iUnion_eq_univ,
    G.isModule_twinClass⟩

/-- Every twin class of `G` is either a clique in `G` or an independent set in `G`. -/
theorem twinClass_isClique_or_isIndepSet (G : SimpleGraph V) (c : G.TwinClass) :
    G.IsClique (G.twinClass c) ∨ G.IsIndepSet (G.twinClass c) := by
  classical
  by_cases hadj : ∃ u₀ ∈ G.twinClass c, ∃ v₀ ∈ G.twinClass c, G.Adj u₀ v₀
  · refine Or.inl ?_
    have hstep : ∀ ⦃y : V⦄, y ∈ G.twinClass c → (∃ z ∈ G.twinClass c, G.Adj z y) →
        ∀ ⦃x : V⦄, x ∈ G.twinClass c → x ≠ y → G.Adj x y := by
      intro y _ ⟨z, hz, hzy⟩ x hx hxy
      rcases eq_or_ne x z with rfl | hxz
      · exact hzy
      · exact ((areTwins_of_mem_twinClass hx hz hxz).adj_iff hxy.symm hzy.ne.symm).mpr hzy
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hadj
    intro u hu v hv huv
    rcases eq_or_ne u v₀ with rfl | huv₀'
    · exact (hstep hv₀ ⟨u₀, hu₀, huv₀⟩ hv huv.symm).symm
    · have huv₀'' : G.Adj u v₀ := hstep hv₀ ⟨u₀, hu₀, huv₀⟩ hu huv₀'
      exact (hstep hu ⟨v₀, hv₀, huv₀''.symm⟩ hv huv.symm).symm
  · push Not at hadj
    exact Or.inr fun u hu v hv _ ↦ hadj u hu v hv

/-- A nontrivial twin class cannot be simultaneously a clique and an independent set. -/
theorem not_isClique_and_isIndepSet_of_nontrivial {G : SimpleGraph V} {c : G.TwinClass}
    (hc : (G.twinClass c).Nontrivial) :
    ¬ (G.IsClique (G.twinClass c) ∧ G.IsIndepSet (G.twinClass c)) := by
  rintro ⟨hclique, hindep⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hc
  exact hindep hu hv huv (hclique hu hv huv)

/-- Any twin class of cardinality at least `2` cannot be simultaneously a clique and an
independent set. -/
theorem not_isClique_and_isIndepSet_of_two_le_ncard {G : SimpleGraph V} {c : G.TwinClass}
    (hc : 2 ≤ (G.twinClass c).ncard) :
    ¬ (G.IsClique (G.twinClass c) ∧ G.IsIndepSet (G.twinClass c)) := by
  refine not_isClique_and_isIndepSet_of_nontrivial ?_
  by_contra hnot
  have hsub : (G.twinClass c).Subsingleton := fun x hx y hy ↦ by_contra fun hne ↦
    hnot ⟨x, hx, y, hy, hne⟩
  rcases hsub.eq_empty_or_singleton with hempty | ⟨v, hv⟩
  · simp [hempty] at hc
  · simp [hv] at hc

/-- An induced subgraph `G.induce s` is edgeless (`⊥`) if and only if `s` is an independent set
in `G`. -/
theorem induce_eq_bot_iff {G : SimpleGraph V} {s : Set V} :
    G.induce s = ⊥ ↔ G.IsIndepSet s := by
  refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h ↦ ?_⟩
  · have hbot : (G.induce s).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rw [h, bot_adj] at hbot
    exact hbot
  · ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, bot_adj, iff_false]
    intro hadj
    exact h hu hv hadj.ne hadj

/-- Every twin class induces either a complete graph `⊤` or an edgeless graph `⊥`. -/
theorem twinClass_induce_eq_top_or_bot (G : SimpleGraph V) (c : G.TwinClass) :
    G.induce (G.twinClass c) = ⊤ ∨ G.induce (G.twinClass c) = ⊥ := by
  simpa only [induce_eq_top, induce_eq_bot_iff] using G.twinClass_isClique_or_isIndepSet c

end ModularityAndDichotomy

/-! ### Twin-reduced graph, substitution reconstruction, and structural preservation -/

section TwinReducedGraph

variable {V : Type*}

/-- The *twin-reduced graph* `G.twinReducedGraph` on `G.TwinClass`, defined as the modular
quotient `G.modularQuotient G.twinClass`. -/
def twinReducedGraph (G : SimpleGraph V) : SimpleGraph G.TwinClass :=
  G.modularQuotient G.twinClass

/-- Definitional unfolding of `SimpleGraph.twinReducedGraph`. -/
theorem twinReducedGraph_def (G : SimpleGraph V) :
    G.twinReducedGraph = G.modularQuotient G.twinClass := by
  rfl

/-- Adjacency characterization in `SimpleGraph.twinReducedGraph`. -/
@[simp, grind =]
theorem twinReducedGraph_adj {G : SimpleGraph V} {c₁ c₂ : G.TwinClass} :
    G.twinReducedGraph.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ u ∈ G.twinClass c₁, ∃ v ∈ G.twinClass c₂, G.Adj u v := by
  rfl

/-- Distinct twin classes `c₁ ≠ c₂` are adjacent in `G.twinReducedGraph` if and only if every
vertex of `c₁` is adjacent to every vertex of `c₂` in `G`. -/
theorem twinReducedGraph_adj_iff_forall {G : SimpleGraph V} {c₁ c₂ : G.TwinClass}
    (hne : c₁ ≠ c₂) :
    G.twinReducedGraph.Adj c₁ c₂ ↔ ∀ u ∈ G.twinClass c₁, ∀ v ∈ G.twinClass c₂, G.Adj u v :=
  G.isModularPartition_twinClass.modularQuotient_adj_iff_forall hne

/-- Distinct twin classes have either complete or empty cross-adjacency in `G`. -/
theorem twinClass_adj_forall_or_disjoint {G : SimpleGraph V} {c₁ c₂ : G.TwinClass}
    (hne : c₁ ≠ c₂) :
    (∀ u ∈ G.twinClass c₁, ∀ v ∈ G.twinClass c₂, G.Adj u v) ∨
      (∀ u ∈ G.twinClass c₁, ∀ v ∈ G.twinClass c₂, ¬ G.Adj u v) := by
  by_cases hadj : G.twinReducedGraph.Adj c₁ c₂
  · exact Or.inl ((twinReducedGraph_adj_iff_forall hne).mp hadj)
  · exact Or.inr fun u hu v hv h ↦ hadj (twinReducedGraph_adj.mpr ⟨hne, u, hu, v, hv, h⟩)

/-- For vertices `u` and `v` in distinct twin classes, adjacency of their classes in
`G.twinReducedGraph` coincides with adjacency of `u` and `v` in `G`. -/
theorem twinReducedGraph_mk_adj_iff {G : SimpleGraph V} {u v : V}
    (hne : Quotient.mk G.twinClassSetoid u ≠ Quotient.mk G.twinClassSetoid v) :
    G.twinReducedGraph.Adj (Quotient.mk G.twinClassSetoid u) (Quotient.mk G.twinClassSetoid v) ↔
      G.Adj u v := by
  rw [twinReducedGraph_adj_iff_forall hne]
  exact ⟨fun hall ↦ hall u rfl v rfl, fun hadj _ hu _ hv ↦
    ((twinReducedGraph_adj_iff_forall hne).mp
      (twinReducedGraph_adj.mpr ⟨hne, u, rfl, v, rfl, hadj⟩)) _ hu _ hv⟩

/-- If `u ∉ G.twinClass (Quotient.mk G.twinClassSetoid v)`, then adjacency of the classes of `u`
and `v` in `G.twinReducedGraph` coincides with `G.Adj u v`. -/
theorem twinReducedGraph_mk_adj_iff_not_mem {G : SimpleGraph V} {u v : V}
    (hu : u ∉ G.twinClass (Quotient.mk G.twinClassSetoid v)) :
    G.twinReducedGraph.Adj (Quotient.mk G.twinClassSetoid u) (Quotient.mk G.twinClassSetoid v) ↔
      G.Adj u v :=
  twinReducedGraph_mk_adj_iff hu

/-- Any choice of twin-class representatives `r : G.TwinClass → V` with `r c ∈ G.twinClass c`
defines an induced graph embedding `G.twinReducedGraph ↪g G`. -/
def twinReducedGraphEmbedding (G : SimpleGraph V) (r : G.TwinClass → V)
    (hr : ∀ c, r c ∈ G.twinClass c) : G.twinReducedGraph ↪g G :=
  G.isModularPartition_twinClass.quotientEmbedding r hr

/-- Evaluation of `SimpleGraph.twinReducedGraphEmbedding` at a twin class `c`. -/
@[simp]
theorem twinReducedGraphEmbedding_apply (G : SimpleGraph V) (r : G.TwinClass → V)
    (hr : ∀ c, r c ∈ G.twinClass c) (c : G.TwinClass) :
    G.twinReducedGraphEmbedding r hr c = r c := by
  rfl

/-- Any choice of twin-class representatives `r : G.TwinClass → V` identifies `G.twinReducedGraph`
isomorphically with the induced subgraph `G.induce (Set.range r)`. -/
noncomputable def twinReducedGraphIso (G : SimpleGraph V) (r : G.TwinClass → V)
    (hr : ∀ c, r c ∈ G.twinClass c) : G.twinReducedGraph ≃g G.induce (Set.range r) :=
  G.isModularPartition_twinClass.quotientIsoInduce r hr

/-- Underlying vertex evaluation of `SimpleGraph.twinReducedGraphIso`. -/
@[simp]
theorem coe_twinReducedGraphIso_apply (G : SimpleGraph V) (r : G.TwinClass → V)
    (hr : ∀ c, r c ∈ G.twinClass c) (c : G.TwinClass) :
    (G.twinReducedGraphIso r hr c : V) = r c :=
  G.isModularPartition_twinClass.coe_quotientIsoInduce_apply r hr c

/-- The twin-reduced graph `G.twinReducedGraph` embeds into `G` as an induced subgraph. -/
theorem nonempty_twinReducedGraph_embedding (G : SimpleGraph V) :
    Nonempty (G.twinReducedGraph ↪g G) :=
  G.isModularPartition_twinClass.nonempty_quotient_embedding

/-- Gallai substitution reconstruction over twin classes: substituting the complete or edgeless
induced subgraphs `G.induce (G.twinClass c)` into `G.twinReducedGraph` reconstructs `G`. -/
noncomputable def twinSubstIso (G : SimpleGraph V) :
    G.twinReducedGraph.subst (fun c ↦ G.induce (G.twinClass c)) ≃g G :=
  G.isModularPartition_twinClass.substIso

/-- Forward evaluation of `SimpleGraph.twinSubstIso`. -/
@[simp]
theorem twinSubstIso_apply (G : SimpleGraph V) (x : Σ c : G.TwinClass, G.twinClass c) :
    G.twinSubstIso x = x.2.1 := by
  rfl

/-- Second-coordinate value of the inverse of `SimpleGraph.twinSubstIso`. -/
@[simp]
theorem twinSubstIso_symm_snd_coe (G : SimpleGraph V) (v : V) :
    ((G.twinSubstIso.symm v).2 : V) = v := by
  rfl

/-- The inverse of `SimpleGraph.twinSubstIso` maps each vertex `v` into the twin class indexing
its first coordinate. -/
theorem twinSubstIso_symm_mem (G : SimpleGraph V) (v : V) :
    v ∈ G.twinClass (G.twinSubstIso.symm v).1 :=
  G.isModularPartition_twinClass.substIso_symm_mem v

/-- If `G` has no twin pair, then `G.twinReducedGraph` is canonically isomorphic to `G`. -/
noncomputable def twinReducedGraphIsoSelf {G : SimpleGraph V} (hG : ¬ G.HasTwinPair) :
    G.twinReducedGraph ≃g G :=
  let e : V ≃ G.TwinClass :=
    Equiv.ofBijective (Quotient.mk G.twinClassSetoid)
      ⟨(not_hasTwinPair_iff_injective_mk G).mp hG, Quotient.mk_surjective⟩
  ({ toEquiv := e
     map_rel_iff' := fun {u v} ↦ by
       rcases eq_or_ne u v with rfl | huv
       · simp
       · exact twinReducedGraph_mk_adj_iff (e.injective.ne huv) } : G ≃g G.twinReducedGraph).symm

/-- Inverse evaluation of `SimpleGraph.twinReducedGraphIsoSelf`. -/
@[simp]
theorem twinReducedGraphIsoSelf_symm_apply {G : SimpleGraph V} (hG : ¬ G.HasTwinPair) (v : V) :
    (G.twinReducedGraphIsoSelf hG).symm v = Quotient.mk G.twinClassSetoid v := by
  rfl

/-- Evaluation of `SimpleGraph.twinReducedGraphIsoSelf` on quotient classes `⟦v⟧`. -/
theorem twinReducedGraphIsoSelf_mk {G : SimpleGraph V} (hG : ¬ G.HasTwinPair) (v : V) :
    G.twinReducedGraphIsoSelf hG (Quotient.mk G.twinClassSetoid v) = v :=
  (G.twinReducedGraphIsoSelf hG).apply_symm_apply v

/-- A simple graph `G` on an arbitrary vertex type is a cograph if and only if its twin-reduced
graph `G.twinReducedGraph` is a cograph. -/
theorem isCograph_iff_twinReducedGraph (G : SimpleGraph V) :
    G.IsCograph ↔ G.twinReducedGraph.IsCograph := by
  refine ⟨fun h ↦ G.isModularPartition_twinClass.isCograph_modularQuotient h, fun hred ↦ ?_⟩
  refine ⟨fun e ↦ ?_⟩
  have hinj : Injective (fun i : Fin 4 ↦ Quotient.mk G.twinClassSetoid (e i)) := by
    intro i j hij
    by_contra hne
    have htwins : G.AreTwins (e i) (e j) :=
      (twinClassSetoid_iff.mp (Quotient.exact hij)).resolve_left (e.injective.ne hne)
    have htind : (G.induce (Set.range e)).HasTwinPair :=
      ⟨_, _, htwins.induce (S := Set.range e) ⟨i, rfl⟩ ⟨j, rfl⟩⟩
    exact not_hasTwinPair_pathGraph_four (e.isoInduceRange.hasTwinPair_iff.mp htind)
  let f : pathGraph 4 ↪g G.twinReducedGraph :=
    { toFun := fun i ↦ Quotient.mk G.twinClassSetoid (e i)
      inj' := hinj
      map_rel_iff' := fun {i j} ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact (twinReducedGraph_mk_adj_iff (hinj.ne hij)).trans e.map_adj_iff }
  exact hred.false f

/-- Reachability in `G` projects to reachability in `G.twinReducedGraph`. -/
theorem reachable_twinReducedGraph_mk_of_reachable {G : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) :
    G.twinReducedGraph.Reachable (Quotient.mk G.twinClassSetoid u)
      (Quotient.mk G.twinClassSetoid v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab _ ih =>
    rcases eq_or_ne (Quotient.mk G.twinClassSetoid a) (Quotient.mk G.twinClassSetoid b) with
      hmk | hmk
    · simpa only [hmk] using ih
    · exact ((twinReducedGraph_mk_adj_iff hmk).mpr hab).reachable.trans ih

/-- For vertices `u` and `v` in distinct twin classes, reachability in `G.twinReducedGraph`
between their classes is equivalent to reachability in `G`. -/
theorem reachable_twinReducedGraph_iff {G : SimpleGraph V} {u v : V}
    (hne : Quotient.mk G.twinClassSetoid u ≠ Quotient.mk G.twinClassSetoid v) :
    G.twinReducedGraph.Reachable (Quotient.mk G.twinClassSetoid u)
      (Quotient.mk G.twinClassSetoid v) ↔ G.Reachable u v := by
  classical
  refine ⟨fun hreach ↦ ?_, reachable_twinReducedGraph_mk_of_reachable⟩
  let r : G.TwinClass → V := fun c ↦
    if c = Quotient.mk G.twinClassSetoid u then u
    else if c = Quotient.mk G.twinClassSetoid v then v
    else (G.twinClass_nonempty c).some
  have hr : ∀ c, r c ∈ G.twinClass c := fun c ↦ by
    by_cases hcu : c = Quotient.mk G.twinClassSetoid u
    · simp [r, hcu]
    · by_cases hcv : c = Quotient.mk G.twinClassSetoid v
      · simp [r, hcv, hne.symm]
      · simp [r, hcu, hcv, (G.twinClass_nonempty c).some_mem]
  have hru : r (Quotient.mk G.twinClassSetoid u) = u := by simp [r]
  have hrv : r (Quotient.mk G.twinClassSetoid v) = v := by simp [r, hne.symm]
  have hmap := hreach.map (G.twinReducedGraphEmbedding r hr).toHom
  simpa only [RelEmbedding.coe_toRelHom, twinReducedGraphEmbedding_apply, hru, hrv] using hmap

/-- If `G` is preconnected, then `G.twinReducedGraph` is preconnected. -/
theorem Preconnected.twinReducedGraph {G : SimpleGraph V} (hG : G.Preconnected) :
    G.twinReducedGraph.Preconnected := fun c₁ c₂ ↦
  Quotient.inductionOn₂ c₁ c₂ fun u v ↦ reachable_twinReducedGraph_mk_of_reachable (hG u v)

/-- When `G` has at least two twin classes (`[Nontrivial G.TwinClass]`), `G` is preconnected if
and only if `G.twinReducedGraph` is preconnected. -/
theorem preconnected_twinReducedGraph_iff (G : SimpleGraph V) [Nontrivial G.TwinClass] :
    G.Preconnected ↔ G.twinReducedGraph.Preconnected := by
  classical
  refine ⟨Preconnected.twinReducedGraph, fun hred u v ↦ ?_⟩
  let r : G.TwinClass → V := fun c ↦ (G.twinClass_nonempty c).some
  have hr : ∀ c, r c ∈ G.twinClass c := fun c ↦ (G.twinClass_nonempty c).some_mem
  have hreach_rep : ∀ x : V, G.Reachable x (r (Quotient.mk G.twinClassSetoid x)) := fun x ↦ by
    obtain ⟨c', hc'⟩ := hred.exists_adj_of_nontrivial (Quotient.mk G.twinClassSetoid x)
    have hx' : G.Adj x (r c') :=
      (twinReducedGraph_adj_iff_forall hc'.ne).mp hc' x rfl (r c') (hr c')
    have hrx' : G.Adj (r (Quotient.mk G.twinClassSetoid x)) (r c') :=
      (twinReducedGraph_adj_iff_forall hc'.ne).mp hc' _ (hr _) (r c') (hr c')
    exact ⟨Walk.cons hx' (Walk.cons hrx'.symm .nil)⟩
  have hmid : G.Reachable (r (Quotient.mk G.twinClassSetoid u))
      (r (Quotient.mk G.twinClassSetoid v)) := by
    have hmap := (hred (Quotient.mk G.twinClassSetoid u) (Quotient.mk G.twinClassSetoid v)).map
      (G.twinReducedGraphEmbedding r hr).toHom
    simpa only [RelEmbedding.coe_toRelHom, twinReducedGraphEmbedding_apply] using hmap
  exact (hreach_rep u).trans (hmid.trans (hreach_rep v).symm)

/-- If `G` is connected, then `G.twinReducedGraph` is connected. -/
theorem Connected.twinReducedGraph {G : SimpleGraph V} (hG : G.Connected) :
    G.twinReducedGraph.Connected :=
  { preconnected := hG.preconnected.twinReducedGraph
    nonempty := ⟨Quotient.mk G.twinClassSetoid hG.nonempty.some⟩ }

/-- When `G` has at least two twin classes (`[Nontrivial G.TwinClass]`), `G` is connected if and
only if `G.twinReducedGraph` is connected. -/
theorem Connected.twinReducedGraph_iff (G : SimpleGraph V) [Nontrivial G.TwinClass] :
    G.Connected ↔ G.twinReducedGraph.Connected :=
  ⟨Connected.twinReducedGraph, fun h ↦
    { preconnected := (preconnected_twinReducedGraph_iff G).mpr h.preconnected
      nonempty := let ⟨c⟩ := ‹Nontrivial G.TwinClass›.to_nonempty
        ⟨(G.twinClass_nonempty c).some⟩ }⟩

end TwinReducedGraph

/-! ### Isomorphism and complement functoriality, and concrete witnesses -/

section FunctorialityAndWitnesses

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- Every graph isomorphism `e : G ≃g H` induces a bijection between twin equivalence classes
`G.TwinClass ≃ H.TwinClass`. -/
def Iso.twinClassEquiv (e : G ≃g H) : G.TwinClass ≃ H.TwinClass :=
  Quotient.congr e.toEquiv fun {u v} ↦ by
    change G.twinClassSetoid.r u v ↔ H.twinClassSetoid.r (e u) (e v)
    simp only [twinClassSetoid_iff, e.injective.eq_iff, e.areTwins_iff]

/-- Evaluation of `SimpleGraph.Iso.twinClassEquiv` on a quotient class `⟦v⟧`. -/
@[simp]
theorem Iso.twinClassEquiv_mk (e : G ≃g H) (v : V) :
    e.twinClassEquiv (Quotient.mk G.twinClassSetoid v) = Quotient.mk H.twinClassSetoid (e v) := by
  rfl

/-- Inverse compatibility for `SimpleGraph.Iso.twinClassEquiv`. -/
@[simp]
theorem Iso.twinClassEquiv_symm (e : G ≃g H) : e.twinClassEquiv.symm = e.symm.twinClassEquiv := by
  ext c
  induction c using Quotient.inductionOn with
  | h w => rfl

/-- Image of a twin-class fiber under `SimpleGraph.Iso.twinClassEquiv`. -/
@[simp]
theorem Iso.twinClass_twinClassEquiv (e : G ≃g H) (c : G.TwinClass) :
    H.twinClass (e.twinClassEquiv c) = e '' G.twinClass c := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [mem_twinClass_iff, ← e.twinClassEquiv_mk v, e.twinClassEquiv.apply_eq_iff_eq,
    ← mem_twinClass_iff, e.injective.mem_set_image]

/-- Identity compatibility for `SimpleGraph.Iso.twinClassEquiv`. -/
@[simp]
theorem Iso.twinClassEquiv_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).twinClassEquiv = Equiv.refl G.TwinClass := by
  ext c
  induction c using Quotient.inductionOn with
  | h v => rfl

/-- Composition compatibility for `SimpleGraph.Iso.twinClassEquiv`. -/
theorem Iso.twinClassEquiv_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.twinClassEquiv (e₁.trans e₂) = e₁.twinClassEquiv.trans e₂.twinClassEquiv := by
  ext c
  induction c using Quotient.inductionOn with
  | h v => rfl

/-- Every graph isomorphism `e : G ≃g H` induces a graph isomorphism between twin-reduced graphs
`G.twinReducedGraph ≃g H.twinReducedGraph`. -/
def Iso.twinReducedGraphIso (e : G ≃g H) : G.twinReducedGraph ≃g H.twinReducedGraph where
  toEquiv := e.twinClassEquiv
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using Quotient.inductionOn with
    | h u =>
      induction c₂ using Quotient.inductionOn with
      | h v =>
        rcases eq_or_ne (Quotient.mk G.twinClassSetoid u) (Quotient.mk G.twinClassSetoid v) with
          hc | hne
        · simp [hc]
        · have hne' : Quotient.mk H.twinClassSetoid (e u) ≠ Quotient.mk H.twinClassSetoid (e v) :=
            fun h ↦ hne (e.twinClassEquiv.injective h)
          change H.twinReducedGraph.Adj (Quotient.mk H.twinClassSetoid (e u))
            (Quotient.mk H.twinClassSetoid (e v)) ↔ _
          rw [twinReducedGraph_mk_adj_iff hne', twinReducedGraph_mk_adj_iff hne, e.map_adj_iff]

/-- Evaluation of `SimpleGraph.Iso.twinReducedGraphIso` agrees with `Iso.twinClassEquiv`. -/
@[simp]
theorem Iso.twinReducedGraphIso_apply (e : G ≃g H) (c : G.TwinClass) :
    e.twinReducedGraphIso c = e.twinClassEquiv c := by
  rfl

/-- Inverse compatibility for `SimpleGraph.Iso.twinReducedGraphIso`. -/
@[simp]
theorem Iso.twinReducedGraphIso_symm (e : G ≃g H) :
    e.twinReducedGraphIso.symm = e.symm.twinReducedGraphIso := by
  ext c
  induction c using Quotient.inductionOn with
  | h w => rfl

/-- Identity compatibility for `SimpleGraph.Iso.twinReducedGraphIso`. -/
@[simp]
theorem Iso.twinReducedGraphIso_refl (G : SimpleGraph V) :
    (Iso.refl : G ≃g G).twinReducedGraphIso = Iso.refl := by
  ext c
  induction c using Quotient.inductionOn with
  | h v => rfl

/-- Composition compatibility for `SimpleGraph.Iso.twinReducedGraphIso`. -/
theorem Iso.twinReducedGraphIso_trans (e₁ : G ≃g H) (e₂ : H ≃g K) :
    Iso.twinReducedGraphIso (e₁.trans e₂) =
      e₁.twinReducedGraphIso.trans e₂.twinReducedGraphIso := by
  ext c
  induction c using Quotient.inductionOn with
  | h v => rfl

/-- Canonical bijection between the twin classes of `Gᶜ` and those of `G`. -/
def complTwinClassEquiv (G : SimpleGraph V) : Gᶜ.TwinClass ≃ G.TwinClass :=
  Quotient.congr (Equiv.refl V) fun {_ _} ↦ twinClassSetoid_compl_iff

/-- Forward evaluation of `SimpleGraph.complTwinClassEquiv`. -/
@[simp]
theorem complTwinClassEquiv_mk (G : SimpleGraph V) (v : V) :
    G.complTwinClassEquiv (Quotient.mk Gᶜ.twinClassSetoid v) = Quotient.mk G.twinClassSetoid v := by
  rfl

/-- Inverse evaluation of `SimpleGraph.complTwinClassEquiv`. -/
@[simp]
theorem complTwinClassEquiv_symm_mk (G : SimpleGraph V) (v : V) :
    G.complTwinClassEquiv.symm (Quotient.mk G.twinClassSetoid v) =
      Quotient.mk Gᶜ.twinClassSetoid v := by
  rfl

/-- Complementation commutes with twin reduction up to canonical isomorphism:
`Gᶜ.twinReducedGraph ≃g (G.twinReducedGraph)ᶜ`. -/
def complTwinReducedGraphIso (G : SimpleGraph V) :
    Gᶜ.twinReducedGraph ≃g (G.twinReducedGraph)ᶜ where
  toEquiv := G.complTwinClassEquiv
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using Quotient.inductionOn with
    | h u =>
      induction c₂ using Quotient.inductionOn with
      | h v =>
        rcases eq_or_ne (Quotient.mk Gᶜ.twinClassSetoid u)
          (Quotient.mk Gᶜ.twinClassSetoid v) with hc | hne
        · simp [hc]
        · have hne' : Quotient.mk G.twinClassSetoid u ≠ Quotient.mk G.twinClassSetoid v :=
            fun h ↦ hne (G.complTwinClassEquiv.injective h)
          have huv : u ≠ v := fun h ↦ hne (congrArg (Quotient.mk Gᶜ.twinClassSetoid) h)
          change (G.twinReducedGraph)ᶜ.Adj (Quotient.mk G.twinClassSetoid u)
            (Quotient.mk G.twinClassSetoid v) ↔
              Gᶜ.twinReducedGraph.Adj (Quotient.mk Gᶜ.twinClassSetoid u)
                (Quotient.mk Gᶜ.twinClassSetoid v)
          rw [compl_adj, and_iff_right hne', twinReducedGraph_mk_adj_iff hne',
            twinReducedGraph_mk_adj_iff hne, compl_adj, and_iff_right huv]

/-- Evaluation of `SimpleGraph.complTwinReducedGraphIso` agrees with `complTwinClassEquiv`. -/
@[simp]
theorem complTwinReducedGraphIso_apply (G : SimpleGraph V) (c : Gᶜ.TwinClass) :
    G.complTwinReducedGraphIso c = G.complTwinClassEquiv c := by
  rfl

/-! #### Concrete separating witnesses -/

private lemma cycleGraph_four_one_three_twins : (cycleGraph 4).AreTwins 1 3 := by
  decide

/-- On `cycleGraph 4`, the twin-reduced graph is isomorphic to `K₂` (`⊤ : SimpleGraph (Fin 2)`),
collapsing `{0, 2}` and `{1, 3}` to the two adjacent classes. -/
def cycleGraphFourTwinReducedIso :
    (cycleGraph 4).twinReducedGraph ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun := Quotient.lift (fun i : Fin 4 ↦ if i = 0 ∨ i = 2 then (0 : Fin 2) else 1) <| by
    intro a b hab
    change (cycleGraph 4).twinClassSetoid.r a b at hab
    rw [twinClassSetoid_iff] at hab
    revert a b hab
    decide
  invFun j := if j = 0 then Quotient.mk (cycleGraph 4).twinClassSetoid 0
    else Quotient.mk (cycleGraph 4).twinClassSetoid 1
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h i =>
      have h02 : Quotient.mk (cycleGraph 4).twinClassSetoid 2 =
          Quotient.mk (cycleGraph 4).twinClassSetoid 0 :=
        Quotient.sound
          (twinClassSetoid_iff.mpr (Or.inr isFalseTwin_cycleGraph_four_zero_two.areTwins.symm))
      have h13 : Quotient.mk (cycleGraph 4).twinClassSetoid 3 =
          Quotient.mk (cycleGraph 4).twinClassSetoid 1 :=
        Quotient.sound (twinClassSetoid_iff.mpr (Or.inr cycleGraph_four_one_three_twins.symm))
      fin_cases i <;> dsimp only
      · rfl
      · rfl
      · simpa using h02.symm
      · simpa using h13.symm
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using Quotient.inductionOn with
    | h i =>
      induction c₂ using Quotient.inductionOn with
      | h j =>
        rcases eq_or_ne (Quotient.mk (cycleGraph 4).twinClassSetoid i)
          (Quotient.mk (cycleGraph 4).twinClassSetoid j) with hij | hij
        · simp [hij]
        · rw [twinReducedGraph_mk_adj_iff hij]
          have htw : ¬ (cycleGraph 4).twinClassSetoid.r i j :=
            mt (fun h ↦ Quotient.sound h) hij
          rw [twinClassSetoid_iff] at htw
          revert i j htw
          decide

/-- The `4`-cycle `cycleGraph 4` has exactly `2` twin classes. -/
theorem card_twinClass_cycleGraph_four : Nat.card (cycleGraph 4).TwinClass = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr cycleGraphFourTwinReducedIso.toEquiv,
    Fintype.card_fin]

/-- Both twin classes of `cycleGraph 4` induce edgeless graphs `⊥`. -/
theorem twinClass_cycleGraph_four_induce_eq_bot (c : (cycleGraph 4).TwinClass) :
    (cycleGraph 4).induce ((cycleGraph 4).twinClass c) = ⊥ := by
  induction c using Quotient.inductionOn with
  | h i =>
    refine induce_eq_bot_iff.mpr fun a ha b hb _ ↦ ?_
    rw [mem_twinClass_mk_iff] at ha hb
    revert i a b ha hb
    decide

/-- Every twin class of `cycleGraph 4` has cardinality `2`. -/
theorem twinClass_cycleGraph_four_ncard (c : (cycleGraph 4).TwinClass) :
    ((cycleGraph 4).twinClass c).ncard = 2 := by
  induction c using Quotient.inductionOn with
  | h i =>
    have hcl : (cycleGraph 4).twinClass (Quotient.mk (cycleGraph 4).twinClassSetoid i) =
        if i = 0 ∨ i = 2 then ({0, 2} : Set (Fin 4)) else ({1, 3} : Set (Fin 4)) := by
      ext k
      rw [mem_twinClass_mk_iff]
      split_ifs with hi <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      · revert i k hi; decide
      · revert i k hi; decide
    rw [hcl]
    split_ifs <;> exact Set.ncard_pair (by decide)

/-- Since `pathGraph 4` is twin-free, its twin-reduced graph is isomorphic to `pathGraph 4`. -/
noncomputable def pathGraphFourTwinReducedIso : (pathGraph 4).twinReducedGraph ≃g pathGraph 4 :=
  twinReducedGraphIsoSelf not_hasTwinPair_pathGraph_four

/-- The `4`-vertex path `pathGraph 4` has `4` twin classes. -/
theorem card_twinClass_pathGraph_four : Nat.card (pathGraph 4).TwinClass = 4 := by
  rw [Nat.card_congr pathGraphFourTwinReducedIso.toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Every twin class of `pathGraph 4` is a singleton. -/
theorem twinClass_pathGraph_four_eq_singleton (i : Fin 4) :
    (pathGraph 4).twinClass (Quotient.mk (pathGraph 4).twinClassSetoid i) = {i} := by
  ext j
  simp only [mem_twinClass_iff, Set.mem_singleton_iff]
  exact ((not_hasTwinPair_iff_injective_mk (pathGraph 4)).mp
    not_hasTwinPair_pathGraph_four).eq_iff

/-- The `3`-cycle `cycleGraph 3` (`K₃`) has a single twin class (`Nat.card = 1`). -/
theorem card_twinClass_cycleGraph_three : Nat.card (cycleGraph 3).TwinClass = 1 := by
  have hsub : Subsingleton (cycleGraph 3).TwinClass :=
    ⟨fun c₁ c₂ ↦ Quotient.inductionOn₂ c₁ c₂ fun a b ↦ Quotient.sound <| by
      change (cycleGraph 3).twinClassSetoid.r a b
      rw [twinClassSetoid_iff]
      revert a b
      decide⟩
  exact Nat.card_unique

/-- The unique twin class of `cycleGraph 3` induces a complete graph `⊤` (a true-twin clique). -/
theorem twinClass_cycleGraph_three_induce_eq_top (c : (cycleGraph 3).TwinClass) :
    (cycleGraph 3).induce ((cycleGraph 3).twinClass c) = ⊤ := by
  refine induce_eq_top.mpr fun a ha b hb hab ↦ ?_
  induction c using Quotient.inductionOn with
  | h i =>
    rw [mem_twinClass_mk_iff] at ha hb
    revert i a b ha hb hab
    decide

/-- Sharpness witness for `SimpleGraph.Connected.twinReducedGraph_iff`: the edgeless graph on
`Fin 2` is disconnected, whereas its `1`-vertex twin-reduced graph is connected. -/
theorem not_connected_and_connected_twinReducedGraph_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      (⊥ : SimpleGraph (Fin 2)).twinReducedGraph.Connected := by
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hsub : Subsingleton (Fin 2) := (connected_bot_iff.mp hc).1
    exact absurd (hsub.elim 0 1) (by decide)
  · exact { preconnected := fun c₁ c₂ ↦ by
              rw [(subsingleton_twinClass_bot (Fin 2)).elim c₁ c₂]
            nonempty := ⟨Quotient.mk (⊥ : SimpleGraph (Fin 2)).twinClassSetoid 0⟩ }

end FunctorialityAndWitnesses

end SimpleGraph

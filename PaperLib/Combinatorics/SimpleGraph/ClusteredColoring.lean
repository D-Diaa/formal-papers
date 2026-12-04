module

public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring
public import PaperLib.Combinatorics.SimpleGraph.MutualVisibility
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Monochromatic Subgraphs, Clustered Colorings, List Colorings, and Choosability

This module develops monochromatic subgraphs (`SimpleGraph.monoSubgraph`), clustered colorings
(`SimpleGraph.IsClusteredColoring`), clustered colorability and choosability (bridging upstream
`SimpleGraph.ImproperColorable` and `SimpleGraph.IsImproperChoosable`), and balanced small-graph
list colorings:

1. **Monochromatic subgraphs**: `SimpleGraph.monoSubgraph` retains edges whose endpoints share a
   color, bridging vertex degrees and `maxDegree` to `SimpleGraph.IsImproperColoring`.
2. **Clustered colorings, bridges, and partition gluing**: `SimpleGraph.IsClusteredColoring`, the
   unconditional bridges `SimpleGraph.IsImproperColoring.isClusteredColoring_two` and
   `isClusteredColoring_of_defect_zero`, and partition gluing across vertex cuts.
3. **Colorability, list coloring, choosability, and small-graph balance**:
   closure and defect-to-clustering bridges for `SimpleGraph.ImproperColorable`,
   `SimpleGraph.IsClusteredColorable`, `SimpleGraph.IsClusteredListColoring`, and
   `SimpleGraph.IsClusteredChoosable`, arbitrary-palette `k ≤ #(L v)` reductions, and balanced
   list-coloring fiber bounds (`SimpleGraph.exists_listColoring_card_fiber_le`,
   `SimpleGraph.exists_isImproperListColoring_of_card_le`,
   `SimpleGraph.exists_isClusteredListColoring_of_card_le`).
4. **Nontrivial witnesses**: exact clustered colorability and choosability witnesses on $K_3$ and
   $K_4$.

## Main declarations

- `SimpleGraph.monoSubgraph`, `SimpleGraph.isImproperColoring_iff_forall_monoSubgraph_degree_le`,
  `SimpleGraph.isImproperColoring_iff_monoSubgraph_maxDegree_le`, `SimpleGraph.Iso.monoSubgraphIso`
- `SimpleGraph.IsClusteredColoring`, `SimpleGraph.IsImproperColoring.isClusteredColoring_two`,
  `SimpleGraph.isImproperColoring_of_partition`, `SimpleGraph.isClusteredColoring_of_partition`
- `SimpleGraph.IsClusteredColorable`, `SimpleGraph.IsClusteredListColoring`,
  `SimpleGraph.IsClusteredChoosable`, `SimpleGraph.IsImproperChoosable.improperColorable`,
  `SimpleGraph.ImproperColorable.isClusteredColorable_two`,
  `SimpleGraph.IsImproperChoosable.exists_listColoring_of_le`,
  `SimpleGraph.IsClusteredChoosable.exists_listColoring_of_le`,
  `SimpleGraph.exists_listColoring_card_fiber_le`,
  `SimpleGraph.exists_isImproperListColoring_of_card_le`,
  `SimpleGraph.exists_isClusteredListColoring_of_card_le`
- `SimpleGraph.isClusteredColorable_completeGraph_fin_three_three_one`,
  `SimpleGraph.not_isClusteredColorable_completeGraph_fin_three_two_one`,
  `SimpleGraph.isClusteredChoosable_completeGraph_fin_four_two_two`
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Monochromatic Subgraphs -/

section MonoSubgraph

variable {V W α β : Type*}

/-- The *monochromatic subgraph* `G.monoSubgraph c` retaining edges whose endpoints have equal
`c`-color. -/
def monoSubgraph (G : SimpleGraph V) (c : V → α) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u = c v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `SimpleGraph.monoSubgraph`. -/
lemma monoSubgraph_def (G : SimpleGraph V) (c : V → α) :
    G.monoSubgraph c =
      SimpleGraph.mk (fun u v ↦ G.Adj u v ∧ c u = c v)
        ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩ ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ := rfl

/-- Adjacency characterization of `SimpleGraph.monoSubgraph`. -/
@[simp, grind =] theorem monoSubgraph_adj {G : SimpleGraph V} {c : V → α} {u v : V} :
    (G.monoSubgraph c).Adj u v ↔ G.Adj u v ∧ c u = c v := Iff.rfl

/-- Decidability of adjacency in `G.monoSubgraph c`. -/
instance instDecidableRelAdjMonoSubgraph (G : SimpleGraph V) (c : V → α)
    [DecidableRel G.Adj] [DecidableEq α] : DecidableRel (G.monoSubgraph c).Adj :=
  fun u v ↦ decidable_of_iff (G.Adj u v ∧ c u = c v) monoSubgraph_adj.symm

/-- Every monochromatic subgraph is a spanning subgraph of `G`. -/
theorem monoSubgraph_le (G : SimpleGraph V) (c : V → α) : G.monoSubgraph c ≤ G :=
  fun _ _ h ↦ (monoSubgraph_adj.mp h).1

/-- The monochromatic subgraph of `⊥` is `⊥`. -/
@[simp] theorem monoSubgraph_bot (c : V → α) : (⊥ : SimpleGraph V).monoSubgraph c = ⊥ := by
  ext u v; simp

/-- Post-composing a coloring with an injective map leaves `monoSubgraph` unchanged. -/
@[simp] theorem monoSubgraph_comp_of_injective (G : SimpleGraph V) (c : V → α) {f : α → β}
    (hf : Function.Injective f) : G.monoSubgraph (f ∘ c) = G.monoSubgraph c := by
  ext u v; simp [hf.eq_iff]

/-- Restricting to `s : Set V` commutes with taking the monochromatic subgraph. -/
theorem monoSubgraph_induce (G : SimpleGraph V) (c : V → α) (s : Set V) :
    (G.induce s).monoSubgraph (c ∘ Subtype.val) = (G.monoSubgraph c).induce s := by
  ext u v; simp

/-- Spanning-subgraph monotonicity of `monoSubgraph`. -/
theorem monoSubgraph_anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) (c : V → α) :
    G₁.monoSubgraph c ≤ G₂.monoSubgraph c := fun _ _ h ↦
  let ⟨hadj, heq⟩ := monoSubgraph_adj.mp h; monoSubgraph_adj.mpr ⟨hG hadj, heq⟩

/-- The neighbor set of `v` in `G.monoSubgraph c` equals `G.monoNeighborSet c v`. -/
theorem monoSubgraph_neighborSet_eq_monoNeighborSet (G : SimpleGraph V) (c : V → α) (v : V) :
    (G.monoSubgraph c).neighborSet v = G.monoNeighborSet c v := by
  ext w; simp [mem_neighborSet, mem_monoNeighborSet_iff, eq_comm]

/-- On finite `V`, `(G.monoSubgraph c).degree v` equals `(G.monoNeighborSet c v).ncard`. -/
theorem monoSubgraph_degree_eq_ncard_monoNeighborSet [Fintype V] (G : SimpleGraph V) (c : V → α)
    [DecidableRel (G.monoSubgraph c).Adj] (v : V) :
    (G.monoSubgraph c).degree v = (G.monoNeighborSet c v).ncard := by
  rw [← ncard_neighborSet, monoSubgraph_neighborSet_eq_monoNeighborSet]

/-- On finite `V`, `c` is `d`-improper iff every vertex has degree `≤ d` in `G.monoSubgraph c`. -/
theorem isImproperColoring_iff_forall_monoSubgraph_degree_le [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {c : V → α} [DecidableRel (G.monoSubgraph c).Adj] :
    G.IsImproperColoring d c ↔ ∀ v : V, (G.monoSubgraph c).degree v ≤ d := by
  rw [isImproperColoring_iff_ncard_le]
  exact forall_congr' fun v ↦ by rw [monoSubgraph_degree_eq_ncard_monoNeighborSet]

/-- On finite `V`, `c` is `d`-improper iff `(G.monoSubgraph c).maxDegree ≤ d`. -/
theorem isImproperColoring_iff_monoSubgraph_maxDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    {c : V → α} [DecidableRel (G.monoSubgraph c).Adj] :
    G.IsImproperColoring d c ↔ (G.monoSubgraph c).maxDegree ≤ d := by
  rw [isImproperColoring_iff_forall_monoSubgraph_degree_le]
  exact ⟨fun h ↦ (G.monoSubgraph c).maxDegree_le_of_forall_degree_le d h,
    fun h v ↦ ((G.monoSubgraph c).degree_le_maxDegree v).trans h⟩

/-- Graph isomorphisms induce graph isomorphisms between monochromatic subgraphs. -/
def Iso.monoSubgraphIso {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') (c' : W → α) :
    G.monoSubgraph (c' ∘ φ) ≃g G'.monoSubgraph c' where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v; simp only [RelIso.coe_fn_toEquiv, monoSubgraph_adj, Function.comp_apply,
      φ.map_adj_iff]

/-- Forward vertex evaluation of `SimpleGraph.Iso.monoSubgraphIso`. -/
@[simp] theorem Iso.monoSubgraphIso_apply {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    (c' : W → α) (v : V) : (φ.monoSubgraphIso c') v = φ v := rfl

/-- Inverse vertex evaluation of `SimpleGraph.Iso.monoSubgraphIso`. -/
@[simp] theorem Iso.monoSubgraphIso_symm_apply {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (c' : W → α) (w : W) : (φ.monoSubgraphIso c').symm w = φ.symm w := rfl

/-- Reachable vertices in `G.monoSubgraph c` share the same color under `c`. -/
theorem monoSubgraph_reachable_color_eq {G : SimpleGraph V} {c : V → α} {u v : V}
    (h : (G.monoSubgraph c).Reachable u v) : c u = c v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (monoSubgraph_adj.mp hadj).2.trans ih

/-- On `⊤`, reachability in `monoSubgraph c` coincides with equal colors. -/
theorem monoSubgraph_top_reachable_iff {c : V → α} {u v : V} :
    ((⊤ : SimpleGraph V).monoSubgraph c).Reachable u v ↔ c u = c v := by
  refine ⟨monoSubgraph_reachable_color_eq, fun heq ↦ ?_⟩
  rcases eq_or_ne u v with rfl | hne
  · exact Reachable.rfl
  · exact Adj.reachable (monoSubgraph_adj.mpr ⟨hne, heq⟩)

end MonoSubgraph

/-! ### 2. Clustered Colorings, Defect-1 Bridge, and Partition Gluing -/

section ClusteredColoring

variable {V W α β : Type*}

/-- A coloring `c : V → α` is a *`k`-clustered coloring* (has *clustering `k`*) on `G` if every
connected component of `G.monoSubgraph c` is finite of cardinality at most `k`. -/
def IsClusteredColoring (G : SimpleGraph V) (k : ℕ) (c : V → α) : Prop :=
  ∀ C : (G.monoSubgraph c).ConnectedComponent, C.supp.Finite ∧ C.supp.ncard ≤ k

/-- Definitional expansion of `SimpleGraph.IsClusteredColoring`. -/
lemma isClusteredColoring_def (G : SimpleGraph V) (k : ℕ) (c : V → α) :
    G.IsClusteredColoring k c ↔
      ∀ C : (G.monoSubgraph c).ConnectedComponent, C.supp.Finite ∧ C.supp.ncard ≤ k := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsClusteredColoring`. -/
@[simp, grind =] theorem isClusteredColoring_iff {G : SimpleGraph V} {k : ℕ} {c : V → α} :
    G.IsClusteredColoring k c ↔
      ∀ C : (G.monoSubgraph c).ConnectedComponent, C.supp.Finite ∧ C.supp.ncard ≤ k := Iff.rfl

/-- On finite `V`, `G.IsClusteredColoring k c ↔ ∀ C, C.supp.ncard ≤ k`. -/
theorem isClusteredColoring_iff_ncard_le [Finite V] {G : SimpleGraph V} {k : ℕ} {c : V → α} :
    G.IsClusteredColoring k c ↔
      ∀ C : (G.monoSubgraph c).ConnectedComponent, C.supp.ncard ≤ k := by simp [Set.toFinite]

/-- On finite `V`, `c` has clustering `≤ k` iff every vertex reaches at most `k` vertices in
`G.monoSubgraph c`. -/
theorem isClusteredColoring_iff_ncard_reachable_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : V → α} :
    G.IsClusteredColoring k c ↔
      ∀ v : V, {w : V | (G.monoSubgraph c).Reachable v w}.ncard ≤ k := by
  rw [isClusteredColoring_iff_ncard_le, ConnectedComponent.forall]
  refine forall_congr' fun v ↦ ?_
  have hsupp : ((G.monoSubgraph c).connectedComponentMk v).supp =
      {w : V | (G.monoSubgraph c).Reachable v w} := by
    ext w; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  rw [hsupp]

/-- Relaxing the cluster bound (`k₁ ≤ k₂`) preserves `k`-clustered colorings. -/
theorem IsClusteredColoring.mono_cluster {G : SimpleGraph V} {k₁ k₂ : ℕ} {c : V → α}
    (hc : G.IsClusteredColoring k₁ c) (hk : k₁ ≤ k₂) : G.IsClusteredColoring k₂ c :=
  fun C ↦ ⟨(hc C).1, (hc C).2.trans hk⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `k`-clustered colorings. -/
theorem IsClusteredColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {k : ℕ}
    {c : V → α} (hc : G₂.IsClusteredColoring k c) : G₁.IsClusteredColoring k c := fun C ↦ by
  let f : G₁.monoSubgraph c →g G₂.monoSubgraph c := Hom.ofLE (monoSubgraph_anti_graph hG c)
  have hsub : C.supp ⊆ (C.map f).supp := fun w hw ↦ by
    have hC : (G₁.monoSubgraph c).connectedComponentMk w = C :=
      (ConnectedComponent.mem_supp_iff C w).mp hw
    rw [ConnectedComponent.mem_supp_iff, ← hC]; rfl
  exact ⟨(hc (C.map f)).1.subset hsub, (Set.ncard_le_ncard hsub (hc (C.map f)).1).trans
    (hc (C.map f)).2⟩

/-- Post-composing a `k`-clustered coloring with an injective map preserves `k`-clusteredness. -/
theorem IsClusteredColoring.comp_of_injective {G : SimpleGraph V} {k : ℕ} {c : V → α}
    (hc : G.IsClusteredColoring k c) {f : α → β} (hf : Function.Injective f) :
    G.IsClusteredColoring k (f ∘ c) := by
  rw [isClusteredColoring_def, monoSubgraph_comp_of_injective G c hf]; exact hc

/-- For injective `f`, `f ∘ c` is `k`-clustered iff `c` is `k`-clustered. -/
theorem isClusteredColoring_comp_iff_of_injective {G : SimpleGraph V} {k : ℕ}
    {c : V → α} {f : α → β} (hf : Function.Injective f) :
    G.IsClusteredColoring k (f ∘ c) ↔ G.IsClusteredColoring k c := by
  rw [isClusteredColoring_def, monoSubgraph_comp_of_injective G c hf, isClusteredColoring_def]

/-- Graph isomorphisms preserve and reflect `k`-clustered colorings under precomposition. -/
theorem Iso.isClusteredColoring_comp_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {k : ℕ} {c' : W → α} : G.IsClusteredColoring k (c' ∘ φ) ↔ G'.IsClusteredColoring k c' := by
  let ψ := φ.monoSubgraphIso c'
  have himg : ∀ C : (G.monoSubgraph (c' ∘ φ)).ConnectedComponent,
      φ '' C.supp = (ψ.connectedComponentEquiv C).supp := fun C ↦ by
    ext w; simp only [Set.mem_image, ConnectedComponent.mem_supp_iff]
    refine ⟨fun ⟨v, hv, hvw⟩ ↦ hvw ▸ by rw [← hv]; rfl, fun hw ↦ ⟨φ.symm w, ?_,
      φ.apply_symm_apply w⟩⟩
    exact (ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map (φ := ψ) (v' := w) (C := C)).mpr hw
  rw [isClusteredColoring_def, isClusteredColoring_def]
  refine ⟨fun h C' ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨C, rfl⟩ := ψ.connectedComponentEquiv.surjective C'
    rw [← himg C, Set.ncard_image_of_injective _ φ.injective]
    exact ⟨(h C).1.image φ, (h C).2⟩
  · have hC' := h (ψ.connectedComponentEquiv C)
    rw [← himg C, Set.ncard_image_of_injective _ φ.injective] at hC'
    exact ⟨(Set.finite_image_iff φ.injective.injOn).mp hC'.1, hC'.2⟩

private lemma bot_supp_singleton (v : V) :
    ((⊥ : SimpleGraph V).connectedComponentMk v).supp = {v} := by
  ext w; simp [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_bot, eq_comm]

/-- For `1 ≤ k`, every vertex map is a `k`-clustered coloring of `⊥`. -/
theorem bot_isClusteredColoring {k : ℕ} (hk : 1 ≤ k) (c : V → α) :
    (⊥ : SimpleGraph V).IsClusteredColoring k c := by
  rw [isClusteredColoring_def, monoSubgraph_bot, ConnectedComponent.forall]
  intro v; rw [bot_supp_singleton]
  exact ⟨Set.finite_singleton v, by simpa using hk⟩

/-- `c` is `1`-clustered on `G` iff adjacent vertices receive distinct colors. -/
theorem isClusteredColoring_one_iff {G : SimpleGraph V} {c : V → α} :
    G.IsClusteredColoring 1 c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  refine ⟨fun hc u v hadj heq ↦ ?_, fun h ↦ ?_⟩
  · let C := (G.monoSubgraph c).connectedComponentMk u
    have hsub : ({u, v} : Set V) ⊆ C.supp := by
      rintro w (rfl | rfl)
      · exact rfl
      · exact (ConnectedComponent.mem_supp_congr_adj C (monoSubgraph_adj.mpr ⟨hadj, heq⟩)).mp rfl
    have hcard := (Set.ncard_le_ncard hsub (hc C).1).trans (hc C).2
    rw [Set.ncard_pair (G.ne_of_adj hadj)] at hcard; omega
  · have hbot : G.monoSubgraph c = ⊥ := by
      ext u v; simp only [monoSubgraph_adj, bot_adj, iff_false, not_and]; exact fun a e ↦ h a e
    rw [isClusteredColoring_def, hbot, ConnectedComponent.forall]
    intro v; rw [bot_supp_singleton]; exact ⟨Set.finite_singleton v, by simp⟩

/-- On finite `V`, if `Nat.card V ≤ k`, every coloring is `k`-clustered. -/
theorem isClusteredColoring_of_card_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : Nat.card V ≤ k) (c : V → α) : G.IsClusteredColoring k c := fun C ↦
  ⟨Set.toFinite C.supp, (Set.ncard_le_ncard (Set.subset_univ C.supp) Set.finite_univ).trans
    (by simpa [Set.ncard_univ] using hk)⟩

/-- Restricting a `k`-clustered coloring to `G.induce s` preserves `k`-clusteredness. -/
theorem IsClusteredColoring.induce {G : SimpleGraph V} {k : ℕ} {c : V → α}
    (hc : G.IsClusteredColoring k c) (s : Set V) :
    (G.induce s).IsClusteredColoring k (c ∘ Subtype.val) := fun C ↦ by
  let f : ((G.induce s).monoSubgraph (c ∘ Subtype.val)) →g G.monoSubgraph c :=
    { toFun := Subtype.val
      map_rel' := fun h ↦ let ⟨a, e⟩ := monoSubgraph_adj.mp h; monoSubgraph_adj.mpr ⟨a, e⟩ }
  have hsub : Subtype.val '' C.supp ⊆ (C.map f).supp := by
    rintro _ ⟨x, hx, rfl⟩
    have hC : ((G.induce s).monoSubgraph (c ∘ Subtype.val)).connectedComponentMk x = C :=
      (ConnectedComponent.mem_supp_iff C x).mp hx
    rw [ConnectedComponent.mem_supp_iff, ← hC]; rfl
  have hfin_img := (hc (C.map f)).1.subset hsub
  refine ⟨(Set.finite_image_iff Subtype.val_injective.injOn).mp hfin_img, ?_⟩
  rw [← Set.ncard_image_of_injective C.supp Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (hc (C.map f)).1).trans (hc (C.map f)).2

/-- Restricting a `d`-improper coloring to `G.induce s` preserves `d`-improperness. -/
theorem IsImproperColoring.induce {G : SimpleGraph V} {d : ℕ} {c : V → α}
    (hc : G.IsImproperColoring d c) (s : Set V) :
    (G.induce s).IsImproperColoring d (c ∘ Subtype.val) := fun v ↦ by
  have hsub : Subtype.val '' (G.induce s).monoNeighborSet (c ∘ Subtype.val) v ⊆
      G.monoNeighborSet c v.1 := by
    rintro _ ⟨w, hw, rfl⟩; obtain ⟨a, e⟩ := mem_monoNeighborSet_iff.mp hw
    exact mem_monoNeighborSet_iff.mpr ⟨a, e⟩
  have hfin := (Set.finite_image_iff Subtype.val_injective.injOn).mp ((hc v.1).1.subset hsub)
  refine ⟨hfin, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact (Set.ncard_le_ncard hsub (hc v.1).1).trans (hc v.1).2

/-- On `(⊤ : SimpleGraph V)` with finite `V`, `c` is `k`-clustered iff every color fiber has card
at most `k`. -/
theorem top_isClusteredColoring_iff_card_fiber_le [Fintype V] [DecidableEq α] {k : ℕ}
    {c : V → α} :
    (⊤ : SimpleGraph V).IsClusteredColoring k c ↔
      ∀ a : α, #(Finset.univ.filter fun v : V ↦ c v = a) ≤ k := by
  classical
  rw [isClusteredColoring_iff_ncard_reachable_le]
  have hset : ∀ v : V, {w : V | ((⊤ : SimpleGraph V).monoSubgraph c).Reachable v w} =
      ((Finset.univ.filter fun w : V ↦ c w = c v : Finset V) : Set V) := fun v ↦ by
    ext w; simp [monoSubgraph_top_reachable_iff, eq_comm]
  refine ⟨fun h a ↦ ?_, fun h v ↦ by rw [hset v, Set.ncard_coe_finset]; exact h (c v)⟩
  by_cases hne : (Finset.univ.filter fun w : V ↦ c w = a).Nonempty
  · obtain ⟨v, hv⟩ := hne
    have hv' := h v
    rw [hset v, Set.ncard_coe_finset, (Finset.mem_filter.mp hv).2] at hv'
    exact hv'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le k

/-- **Defect-1 to clustering-2 bridge.** Every `1`-improper coloring has clustering at most `2`. -/
theorem IsImproperColoring.isClusteredColoring_two {G : SimpleGraph V} {c : V → α}
    (hc : G.IsImproperColoring 1 c) : G.IsClusteredColoring 2 c := by
  rw [isImproperColoring_def] at hc; rw [isClusteredColoring_def]
  intro C
  let H := G.monoSubgraph c
  have hsubsing : ∀ x : V, (H.neighborSet x).Subsingleton := fun x ↦ by
    have hfin : (H.neighborSet x).Finite := by
      rw [monoSubgraph_neighborSet_eq_monoNeighborSet]; exact (hc x).1
    have hle : (H.neighborSet x).ncard ≤ 1 := by
      rw [monoSubgraph_neighborSet_eq_monoNeighborSet]; exact (hc x).2
    exact fun _ ha _ hb ↦ (Set.ncard_le_one_iff hfin).mp hle ha hb
  let u : V := C.out
  have hsub : C.supp ⊆ insert u (H.neighborSet u) := fun v hv ↦ by
    obtain ⟨p, hp⟩ := (C.reachable_of_mem_supp C.out_eq hv).exists_isPath
    cases p with
    | nil => exact Set.mem_insert u _
    | @cons _ x _ hux q =>
      cases q with
      | nil => exact Set.mem_insert_of_mem u hux
      | @cons _ y _ hxy q' =>
        have hyu : y = u := hsubsing x hxy hux.symm
        have hy_mem : y ∈ (Walk.cons hxy q').support := by simp
        have hnodup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact (hnodup.1 (hyu ▸ hy_mem)).elim
  have hfin_u : (insert u (H.neighborSet u)).Finite := by
    rw [monoSubgraph_neighborSet_eq_monoNeighborSet]; exact (hc u).1.insert u
  have hle_u : (insert u (H.neighborSet u)).ncard ≤ 2 := by
    have h1 := Set.ncard_insert_le u (H.neighborSet u)
    have h2 : (H.neighborSet u).ncard ≤ 1 := by
      rw [monoSubgraph_neighborSet_eq_monoNeighborSet]; exact (hc u).2
    omega
  exact ⟨hfin_u.subset hsub, (Set.ncard_le_ncard hsub hfin_u).trans hle_u⟩

/-- Every `0`-improper coloring is a `1`-clustered coloring. -/
theorem IsImproperColoring.isClusteredColoring_of_defect_zero {G : SimpleGraph V} {c : V → α}
    (hc : G.IsImproperColoring 0 c) : G.IsClusteredColoring 1 c :=
  isClusteredColoring_one_iff.mpr (isImproperColoring_zero_iff.mp hc)

/-- **Partition gluing for improper colorings.** -/
theorem isImproperColoring_of_partition {G : SimpleGraph V} {d : ℕ} {c : V → α} (s : Set V)
    (hs : (G.induce s).IsImproperColoring d (c ∘ Subtype.val))
    (hsc : (G.induce sᶜ).IsImproperColoring d (c ∘ Subtype.val))
    (hcross : ∀ u ∈ s, ∀ v ∉ s, G.Adj u v → c u ≠ c v) : G.IsImproperColoring d c := by
  rw [isImproperColoring_def] at hs hsc ⊢
  intro v
  by_cases hv : v ∈ s
  · have himg : G.monoNeighborSet c v ⊆
        Subtype.val '' (G.induce s).monoNeighborSet (c ∘ Subtype.val) ⟨v, hv⟩ := fun w hw ↦ by
      obtain ⟨hadj, heq⟩ := mem_monoNeighborSet_iff.mp hw
      exact ⟨⟨w, by by_contra hns; exact hcross v hv w hns hadj heq.symm⟩,
        mem_monoNeighborSet_iff.mpr ⟨hadj, heq⟩, rfl⟩
    refine ⟨((hs ⟨v, hv⟩).1.image Subtype.val).subset himg,
      ((Set.ncard_le_ncard himg ((hs ⟨v, hv⟩).1.image Subtype.val)).trans ?_).trans
        (hs ⟨v, hv⟩).2⟩
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
  · have himg : G.monoNeighborSet c v ⊆
        Subtype.val '' (G.induce sᶜ).monoNeighborSet (c ∘ Subtype.val) ⟨v, hv⟩ := fun w hw ↦ by
      obtain ⟨hadj, heq⟩ := mem_monoNeighborSet_iff.mp hw
      exact ⟨⟨w, fun hws ↦ hcross w hws v hv hadj.symm heq⟩,
        mem_monoNeighborSet_iff.mpr ⟨hadj, heq⟩, rfl⟩
    refine ⟨((hsc ⟨v, hv⟩).1.image Subtype.val).subset himg,
      ((Set.ncard_le_ncard himg ((hsc ⟨v, hv⟩).1.image Subtype.val)).trans ?_).trans
        (hsc ⟨v, hv⟩).2⟩
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma reachable_monoSubgraph_induce_of_no_cross {G : SimpleGraph V} {c : V → α}
    (t : Set V) (hcut : ∀ u ∈ t, ∀ v ∉ t, G.Adj u v → c u ≠ c v) {u v : V}
    (hreach : (G.monoSubgraph c).Reachable u v) (hu : u ∈ t) :
    ∃ hv : v ∈ t, ((G.induce t).monoSubgraph (c ∘ Subtype.val)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact ⟨hu, Reachable.rfl⟩
  | @cons x y z hadj _ ih =>
    obtain ⟨hGadj, hceq⟩ := monoSubgraph_adj.mp hadj
    have hy : y ∈ t := by by_contra hnt; exact hcut x hu y hnt hGadj hceq
    obtain ⟨hz, hreach_yz⟩ := ih hy
    have hadj_t : ((G.induce t).monoSubgraph (c ∘ Subtype.val)).Adj ⟨x, hu⟩ ⟨y, hy⟩ :=
      monoSubgraph_adj.mpr ⟨hGadj, hceq⟩
    exact ⟨hz, hadj_t.reachable.trans hreach_yz⟩

private lemma component_bound_of_partition_side {G : SimpleGraph V} {k : ℕ} {c : V → α}
    (t : Set V) (ht : (G.induce t).IsClusteredColoring k (c ∘ Subtype.val))
    (hcut : ∀ u ∈ t, ∀ v ∉ t, G.Adj u v → c u ≠ c v)
    (C : (G.monoSubgraph c).ConnectedComponent) {u : V} (hu_C : u ∈ C.supp) (hu_t : u ∈ t) :
    C.supp.Finite ∧ C.supp.ncard ≤ k := by
  let D := ((G.induce t).monoSubgraph (c ∘ Subtype.val)).connectedComponentMk ⟨u, hu_t⟩
  have hsub : C.supp ⊆ Subtype.val '' D.supp := fun v hv ↦ by
    obtain ⟨hv_t, hreach⟩ := reachable_monoSubgraph_induce_of_no_cross t hcut
      (C.reachable_of_mem_supp hu_C hv) hu_t
    exact ⟨⟨v, hv_t⟩, ConnectedComponent.eq.mpr hreach.symm, rfl⟩
  have hD := ht D; have hfin_img := hD.1.image Subtype.val
  exact ⟨hfin_img.subset hsub, (Set.ncard_le_ncard hsub hfin_img).trans
    (by rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hD.2)⟩

/-- **Partition gluing for clustered colorings.** -/
theorem isClusteredColoring_of_partition {G : SimpleGraph V} {k : ℕ} {c : V → α} (s : Set V)
    (hs : (G.induce s).IsClusteredColoring k (c ∘ Subtype.val))
    (hsc : (G.induce sᶜ).IsClusteredColoring k (c ∘ Subtype.val))
    (hcross : ∀ u ∈ s, ∀ v ∉ s, G.Adj u v → c u ≠ c v) : G.IsClusteredColoring k c := fun C ↦ by
  by_cases hus : C.out ∈ s
  · exact component_bound_of_partition_side s hs hcross C C.out_eq hus
  · exact component_bound_of_partition_side sᶜ hsc
      (fun u hu v hv hadj heq ↦ hcross v (not_not.mp hv) u hu hadj.symm heq.symm) C C.out_eq hus

end ClusteredColoring

/-! ### 3. Colorability, List Coloring, Choosability, and Small-Graph Balance -/

section ClusteredColorabilityAndList

variable {V W γ : Type*}

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `ImproperColorable`. -/
theorem ImproperColorable.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {d k : ℕ}
    (h : G₂.ImproperColorable d k) : G₁.ImproperColorable d k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.anti_graph hG⟩

/-- Restricting to an induced subgraph `G.induce s` preserves `ImproperColorable`. -/
theorem ImproperColorable.induce {G : SimpleGraph V} {d k : ℕ}
    (h : G.ImproperColorable d k) (s : Set V) : (G.induce s).ImproperColorable d k :=
  let ⟨f, hf⟩ := h; ⟨f ∘ Subtype.val, hf.induce s⟩

/-- `0`-defective `2`-colorability coincides with `G.IsBipartite`. -/
theorem improperColorable_zero_two_iff_isBipartite {G : SimpleGraph V} :
    G.ImproperColorable 0 2 ↔ G.IsBipartite := improperColorable_zero_iff_colorable

/-- Every proper `k`-colorable graph is `d`-improper `k`-colorable. -/
theorem Colorable.improperColorable {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) (d : ℕ) :
    G.ImproperColorable d k :=
  (improperColorable_zero_iff_colorable.mpr h).mono_defect (Nat.zero_le d)

/-- For `1 ≤ k`, `⊥` is `d`-improper `k`-colorable. -/
theorem bot_improperColorable {d k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).ImproperColorable d k := ⟨fun _ ↦ ⟨0, hk⟩, bot_isImproperColoring d _⟩

/-- On finite `V`, if `1 ≤ k` and `Nat.card V ≤ d + 1`, then `G` is `d`-improper `k`-colorable. -/
theorem improperColorable_of_card_le [Finite V] {G : SimpleGraph V} {d k : ℕ} (hk : 1 ≤ k)
    (hd : Nat.card V ≤ d + 1) : G.ImproperColorable d k := by
  refine ⟨fun _ ↦ ⟨0, hk⟩, isImproperColoring_iff_ncard_le.mpr fun v ↦ ?_⟩
  have hsub : G.monoNeighborSet (fun _ : V ↦ (⟨0, hk⟩ : Fin k)) v ⊆ Set.univ \ {v} := fun w hw ↦
    ⟨Set.mem_univ w, fun heq ↦ G.notMem_monoNeighborSet_self _ v (heq ▸ hw)⟩
  have hle := Set.ncard_le_ncard hsub Set.finite_univ.sdiff
  rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ v), Set.ncard_univ] at hle; omega

/-- On finite `V`, `1 ≤ k` and `G.maxDegree < k * (d + 1)` imply `G.ImproperColorable d k`. -/
theorem improperColorable_of_maxDegree_lt [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d k : ℕ} (hk : 1 ≤ k) (hdeg : G.maxDegree < k * (d + 1)) : G.ImproperColorable d k :=
  exists_isImproperColoring_of_maxDegree_lt hk hdeg

/-- On finite `V`, `G.maxDegree < 2 * (d + 1)` implies `G.ImproperColorable d 2`. -/
theorem improperColorable_two_of_maxDegree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hdeg : G.maxDegree < 2 * (d + 1)) :
    G.ImproperColorable d 2 := improperColorable_of_maxDegree_lt (by decide) hdeg

/-- Every `d`-improper `k`-choosable graph is `d`-improper `k`-colorable. -/
theorem IsImproperChoosable.improperColorable {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsImproperChoosable d k) : G.ImproperColorable d k := by
  obtain ⟨c, hcL, hc⟩ := h (fun _ ↦ Finset.range k) fun _ ↦ Finset.card_range k
  let f : V → Fin k := fun v ↦ ⟨c v, Finset.mem_range.mp (hcL v)⟩
  have hcomp : Fin.val ∘ f = c := funext fun _ ↦ rfl
  exact ⟨f, (isImproperColoring_comp_iff_of_injective Fin.val_injective).mp (hcomp ▸ hc)⟩

/-- `G` is *`k`-colorable with clustering `c`* if it admits a `c`-clustered `Fin k`-coloring. -/
def IsClusteredColorable (G : SimpleGraph V) (c k : ℕ) : Prop :=
  ∃ f : V → Fin k, G.IsClusteredColoring c f

/-- Definitional expansion of `SimpleGraph.IsClusteredColorable`. -/
lemma isClusteredColorable_def (G : SimpleGraph V) (c k : ℕ) :
    G.IsClusteredColorable c k ↔ ∃ f : V → Fin k, G.IsClusteredColoring c f := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsClusteredColorable`. -/
@[simp, grind =] theorem isClusteredColorable_iff {G : SimpleGraph V} {c k : ℕ} :
    G.IsClusteredColorable c k ↔ ∃ f : V → Fin k, G.IsClusteredColoring c f := Iff.rfl

/-- Relaxing the cluster bound (`c₁ ≤ c₂`) preserves `IsClusteredColorable`. -/
theorem IsClusteredColorable.mono_cluster {G : SimpleGraph V} {c₁ c₂ k : ℕ}
    (h : G.IsClusteredColorable c₁ k) (hc : c₁ ≤ c₂) : G.IsClusteredColorable c₂ k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_cluster hc⟩

/-- Increasing the number of colors (`k₁ ≤ k₂`) preserves `IsClusteredColorable`. -/
theorem IsClusteredColorable.mono_colors {G : SimpleGraph V} {c k₁ k₂ : ℕ}
    (h : G.IsClusteredColorable c k₁) (hk : k₁ ≤ k₂) : G.IsClusteredColorable c k₂ :=
  let ⟨f, hf⟩ := h; ⟨Fin.castLE hk ∘ f, hf.comp_of_injective (Fin.castLE_injective hk)⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `IsClusteredColorable`. -/
theorem IsClusteredColorable.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {c k : ℕ}
    (h : G₂.IsClusteredColorable c k) : G₁.IsClusteredColorable c k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.anti_graph hG⟩

/-- Restricting to an induced subgraph `G.induce s` preserves `IsClusteredColorable`. -/
theorem IsClusteredColorable.induce {G : SimpleGraph V} {c k : ℕ}
    (h : G.IsClusteredColorable c k) (s : Set V) : (G.induce s).IsClusteredColorable c k :=
  let ⟨f, hf⟩ := h; ⟨f ∘ Subtype.val, hf.induce s⟩

/-- Graph isomorphisms preserve and reflect `IsClusteredColorable`. -/
theorem Iso.isClusteredColorable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {c k : ℕ} : G.IsClusteredColorable c k ↔ G'.IsClusteredColorable c k :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ φ.symm, φ.symm.isClusteredColoring_comp_iff.mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ φ, φ.isClusteredColoring_comp_iff.mpr hf⟩⟩

/-- For `1 ≤ c` and `1 ≤ k`, `⊥` is `k`-colorable with clustering `c`. -/
theorem bot_isClusteredColorable {c k : ℕ} (hc : 1 ≤ c) (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).IsClusteredColorable c k :=
  ⟨fun _ ↦ ⟨0, hk⟩, bot_isClusteredColoring hc _⟩

/-- `1`-clustered `k`-colorability coincides with proper `k`-colorability. -/
theorem isClusteredColorable_one_iff_colorable {G : SimpleGraph V} {k : ℕ} :
    G.IsClusteredColorable 1 k ↔ G.Colorable k :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨Coloring.mk f fun {_ _} hadj ↦ isClusteredColoring_one_iff.mp hf hadj⟩,
    fun ⟨f⟩ ↦ ⟨f, isClusteredColoring_one_iff.mpr fun {_ _} hadj ↦ f.valid hadj⟩⟩

/-- On finite `V`, `1 ≤ k` and `Nat.card V ≤ c` imply `G` is `k`-colorable with clustering `c`. -/
theorem isClusteredColorable_of_card_le [Finite V] {G : SimpleGraph V} {c k : ℕ} (hk : 1 ≤ k)
    (hc : Nat.card V ≤ c) : G.IsClusteredColorable c k :=
  ⟨fun _ ↦ ⟨0, hk⟩, isClusteredColoring_of_card_le hc _⟩

/-- On `(⊤ : SimpleGraph V)` with finite `V`, `k * c < |V|` refutes `IsClusteredColorable`. -/
theorem top_not_isClusteredColorable_of_mul_lt_card [Fintype V] {c k : ℕ}
    (hlt : k * c < Fintype.card V) : ¬ (⊤ : SimpleGraph V).IsClusteredColorable c k := by
  rintro ⟨f, hf⟩; rw [top_isClusteredColoring_iff_card_fiber_le] at hf
  have hcard : Fintype.card V ≤ k * c := calc
    Fintype.card V = ∑ a : Fin k, #(Finset.univ.filter fun v : V ↦ f v = a) := by
      rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise fun v _ ↦ Finset.mem_univ _
    _ ≤ ∑ _a : Fin k, c := Finset.sum_le_sum fun a _ ↦ hf a
    _ = k * c := by simp
  omega

/-- Every `1`-improper `k`-colorable graph is `k`-colorable with clustering `2`. -/
theorem ImproperColorable.isClusteredColorable_two {G : SimpleGraph V} {k : ℕ}
    (h : G.ImproperColorable 1 k) : G.IsClusteredColorable 2 k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isClusteredColoring_two⟩

/-- Every `0`-improper `k`-colorable graph is `k`-colorable with clustering `1`. -/
theorem ImproperColorable.isClusteredColorable_of_defect_zero {G : SimpleGraph V} {k : ℕ}
    (h : G.ImproperColorable 0 k) : G.IsClusteredColorable 1 k :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isClusteredColoring_of_defect_zero⟩

/-- `f` is a *`c`-clustered `L`-list coloring* of `G` if `∀ v, f v ∈ L v` and `f` has clustering
at most `c`. -/
def IsClusteredListColoring (G : SimpleGraph V) (c : ℕ) (L : V → Finset γ) (f : V → γ) : Prop :=
  (∀ v : V, f v ∈ L v) ∧ G.IsClusteredColoring c f

/-- Definitional expansion of `SimpleGraph.IsClusteredListColoring`. -/
lemma isClusteredListColoring_def (G : SimpleGraph V) (c : ℕ) (L : V → Finset γ) (f : V → γ) :
    G.IsClusteredListColoring c L f ↔
      (∀ v : V, f v ∈ L v) ∧ G.IsClusteredColoring c f := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsClusteredListColoring`. -/
@[simp, grind =] theorem isClusteredListColoring_iff {G : SimpleGraph V} {c : ℕ}
    {L : V → Finset γ} {f : V → γ} :
    G.IsClusteredListColoring c L f ↔ (∀ v : V, f v ∈ L v) ∧ G.IsClusteredColoring c f := Iff.rfl

/-- Relaxing the cluster bound (`c₁ ≤ c₂`) preserves `c`-clustered `L`-list colorings. -/
theorem IsClusteredListColoring.mono_cluster {G : SimpleGraph V} {c₁ c₂ : ℕ} {L : V → Finset γ}
    {f : V → γ} (hf : G.IsClusteredListColoring c₁ L f) (hc : c₁ ≤ c₂) :
    G.IsClusteredListColoring c₂ L f := ⟨hf.1, hf.2.mono_cluster hc⟩

/-- Enlarging lists (`L₁ v ⊆ L₂ v`) preserves `c`-clustered list colorings. -/
theorem IsClusteredListColoring.mono_list {G : SimpleGraph V} {c : ℕ} {L₁ L₂ : V → Finset γ}
    {f : V → γ} (hf : G.IsClusteredListColoring c L₁ f) (hL : ∀ v : V, L₁ v ⊆ L₂ v) :
    G.IsClusteredListColoring c L₂ f := ⟨fun v ↦ hL v (hf.1 v), hf.2⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `c`-clustered list colorings. -/
theorem IsClusteredListColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {c : ℕ}
    {L : V → Finset γ} {f : V → γ} (hf : G₂.IsClusteredListColoring c L f) :
    G₁.IsClusteredListColoring c L f := ⟨hf.1, hf.2.anti_graph hG⟩

/-- Restricting to an induced subgraph `G.induce s` preserves `c`-clustered list colorings. -/
theorem IsClusteredListColoring.induce {G : SimpleGraph V} {c : ℕ} {L : V → Finset γ}
    {f : V → γ} (hf : G.IsClusteredListColoring c L f) (s : Set V) :
    (G.induce s).IsClusteredListColoring c (L ∘ Subtype.val) (f ∘ Subtype.val) :=
  ⟨fun v ↦ hf.1 v.1, hf.2.induce s⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `d`-improper list colorings. -/
theorem IsImproperListColoring.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {d : ℕ}
    {L : V → Finset γ} {f : V → γ} (hf : G₂.IsImproperListColoring d L f) :
    G₁.IsImproperListColoring d L f := ⟨hf.1, hf.2.anti_graph hG⟩

/-- Restricting to an induced subgraph `G.induce s` preserves `d`-improper list colorings. -/
theorem IsImproperListColoring.induce {G : SimpleGraph V} {d : ℕ} {L : V → Finset γ}
    {f : V → γ} (hf : G.IsImproperListColoring d L f) (s : Set V) :
    (G.induce s).IsImproperListColoring d (L ∘ Subtype.val) (f ∘ Subtype.val) :=
  ⟨fun v ↦ hf.1 v.1, hf.2.induce s⟩

/-- Every `1`-improper `L`-list coloring is a `2`-clustered `L`-list coloring. -/
theorem IsImproperListColoring.isClusteredListColoring_two {G : SimpleGraph V} {L : V → Finset γ}
    {f : V → γ} (hf : G.IsImproperListColoring 1 L f) : G.IsClusteredListColoring 2 L f :=
  ⟨hf.1, hf.2.isClusteredColoring_two⟩

/-- Every `0`-improper `L`-list coloring is a `1`-clustered `L`-list coloring. -/
theorem IsImproperListColoring.isClusteredListColoring_of_defect_zero {G : SimpleGraph V}
    {L : V → Finset γ} {f : V → γ} (hf : G.IsImproperListColoring 0 L f) :
    G.IsClusteredListColoring 1 L f := ⟨hf.1, hf.2.isClusteredColoring_of_defect_zero⟩

/-- **Partition gluing for clustered list colorings.** -/
theorem isClusteredListColoring_of_partition {G : SimpleGraph V} {c : ℕ} {L : V → Finset γ}
    {f : V → γ} (s : Set V)
    (hs : (G.induce s).IsClusteredListColoring c (L ∘ Subtype.val) (f ∘ Subtype.val))
    (hsc : (G.induce sᶜ).IsClusteredListColoring c (L ∘ Subtype.val) (f ∘ Subtype.val))
    (hcross : ∀ u ∈ s, ∀ v ∉ s, G.Adj u v → f u ≠ f v) : G.IsClusteredListColoring c L f :=
  ⟨fun v ↦ by by_cases hv : v ∈ s; exacts [hs.1 ⟨v, hv⟩, hsc.1 ⟨v, hv⟩],
    isClusteredColoring_of_partition s hs.2 hsc.2 hcross⟩

/-- **Partition gluing for improper list colorings.** -/
theorem isImproperListColoring_of_partition {G : SimpleGraph V} {d : ℕ} {L : V → Finset γ}
    {f : V → γ} (s : Set V)
    (hs : (G.induce s).IsImproperListColoring d (L ∘ Subtype.val) (f ∘ Subtype.val))
    (hsc : (G.induce sᶜ).IsImproperListColoring d (L ∘ Subtype.val) (f ∘ Subtype.val))
    (hcross : ∀ u ∈ s, ∀ v ∉ s, G.Adj u v → f u ≠ f v) : G.IsImproperListColoring d L f :=
  ⟨fun v ↦ by by_cases hv : v ∈ s; exacts [hs.1 ⟨v, hv⟩, hsc.1 ⟨v, hv⟩],
    isImproperColoring_of_partition s hs.2 hsc.2 hcross⟩

/-- `G` is *`k`-choosable with clustering `c`* if every `k`-uniform `ℕ`-list assignment admits a
`c`-clustered list coloring. -/
def IsClusteredChoosable (G : SimpleGraph V) (c k : ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) → ∃ f : V → ℕ, G.IsClusteredListColoring c L f

/-- Definitional expansion of `SimpleGraph.IsClusteredChoosable`. -/
lemma isClusteredChoosable_def (G : SimpleGraph V) (c k : ℕ) :
    G.IsClusteredChoosable c k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) →
        ∃ f : V → ℕ, G.IsClusteredListColoring c L f := Iff.rfl

/-- Logical characterization of `SimpleGraph.IsClusteredChoosable`. -/
@[simp, grind =] theorem isClusteredChoosable_iff {G : SimpleGraph V} {c k : ℕ} :
    G.IsClusteredChoosable c k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, #(L v) = k) →
        ∃ f : V → ℕ, G.IsClusteredListColoring c L f := Iff.rfl

/-- Relaxing the cluster bound (`c₁ ≤ c₂`) preserves `IsClusteredChoosable`. -/
theorem IsClusteredChoosable.mono_cluster {G : SimpleGraph V} {c₁ c₂ k : ℕ}
    (h : G.IsClusteredChoosable c₁ k) (hc : c₁ ≤ c₂) : G.IsClusteredChoosable c₂ k :=
  fun L hL ↦ let ⟨f, hf⟩ := h L hL; ⟨f, hf.mono_cluster hc⟩

/-- Increasing the list size (`k₁ ≤ k₂`) preserves `IsClusteredChoosable`. -/
theorem IsClusteredChoosable.mono_colors {G : SimpleGraph V} {c k₁ k₂ : ℕ}
    (h : G.IsClusteredChoosable c k₁) (hk : k₁ ≤ k₂) : G.IsClusteredChoosable c k₂ :=
  fun L hL ↦ by
    have hex : ∀ v : V, ∃ S ⊆ L v, #S = k₁ := fun v ↦ Finset.exists_subset_card_eq (hL v ▸ hk)
    obtain ⟨f, hf⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
    exact ⟨f, hf.mono_list fun v ↦ (hex v).choose_spec.1⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `IsClusteredChoosable`. -/
theorem IsClusteredChoosable.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {c k : ℕ}
    (h : G₂.IsClusteredChoosable c k) : G₁.IsClusteredChoosable c k :=
  fun L hL ↦ let ⟨f, hf⟩ := h L hL; ⟨f, hf.anti_graph hG⟩

/-- Restricting to a spanning subgraph `G₁ ≤ G₂` preserves `IsImproperChoosable`. -/
theorem IsImproperChoosable.anti_graph {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) {d k : ℕ}
    (h : G₂.IsImproperChoosable d k) : G₁.IsImproperChoosable d k :=
  fun L hL ↦ let ⟨f, hf⟩ := h L hL; ⟨f, hf.anti_graph hG⟩

private lemma extend_list_on_set (s : Set V) {k : ℕ} (L : s → Finset ℕ) (hL : ∀ v : s, #(L v) = k) :
    ∃ L' : V → Finset ℕ, (∀ v : V, #(L' v) = k) ∧ ∀ v : s, L' v.1 = L v := by
  classical
  refine ⟨fun v ↦ if hv : v ∈ s then L ⟨v, hv⟩ else Finset.range k, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases hv : v ∈ s <;> simp [hv, hL]
  · simp [v.2]

/-- Restricting to `G.induce s` preserves `IsClusteredChoosable`. -/
theorem IsClusteredChoosable.induce {G : SimpleGraph V} {c k : ℕ}
    (h : G.IsClusteredChoosable c k) (s : Set V) : (G.induce s).IsClusteredChoosable c k :=
  fun L hL ↦ by
    classical
    obtain ⟨L', hL', hLeq⟩ := extend_list_on_set s L hL
    obtain ⟨f, hfL, hfc⟩ := h L' hL'
    exact ⟨f ∘ Subtype.val, fun v ↦ hLeq v ▸ hfL v.1, hfc.induce s⟩

/-- Restricting to `G.induce s` preserves `IsImproperChoosable`. -/
theorem IsImproperChoosable.induce {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsImproperChoosable d k) (s : Set V) : (G.induce s).IsImproperChoosable d k :=
  fun L hL ↦ by
    classical
    obtain ⟨L', hL', hLeq⟩ := extend_list_on_set s L hL
    obtain ⟨f, hfL, hfc⟩ := h L' hL'
    exact ⟨f ∘ Subtype.val, fun v ↦ hLeq v ▸ hfL v.1, hfc.induce s⟩

/-- Graph isomorphisms preserve and reflect `IsClusteredChoosable`. -/
theorem Iso.isClusteredChoosable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {c k : ℕ} : G.IsClusteredChoosable c k ↔ G'.IsClusteredChoosable c k := by
  refine ⟨fun h L' hL' ↦ ?_, fun h L hL ↦ ?_⟩
  · obtain ⟨f, hfL, hfc⟩ := h (L' ∘ φ) fun v ↦ hL' (φ v)
    exact ⟨f ∘ φ.symm, fun w ↦ by simpa using hfL (φ.symm w),
      φ.isClusteredColoring_comp_iff.mp (by simpa [Function.comp_def] using hfc)⟩
  · obtain ⟨f', hfL', hfc'⟩ := h (L ∘ φ.symm) fun w ↦ hL (φ.symm w)
    exact ⟨f' ∘ φ, fun v ↦ by simpa using hfL' (φ v), φ.isClusteredColoring_comp_iff.mpr hfc'⟩

/-- Graph isomorphisms preserve and reflect `IsImproperChoosable`. -/
theorem Iso.isImproperChoosable_iff {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G')
    {d k : ℕ} : G.IsImproperChoosable d k ↔ G'.IsImproperChoosable d k := by
  refine ⟨fun h L' hL' ↦ ?_, fun h L hL ↦ ?_⟩
  · obtain ⟨f, hfL, hfc⟩ := h (L' ∘ φ) fun v ↦ hL' (φ v)
    exact ⟨f ∘ φ.symm, fun w ↦ by simpa using hfL (φ.symm w),
      φ.isImproperColoring_comp_iff.mp (by simpa [Function.comp_def] using hfc)⟩
  · obtain ⟨f', hfL', hfc'⟩ := h (L ∘ φ.symm) fun w ↦ hL (φ.symm w)
    exact ⟨f' ∘ φ, fun v ↦ by simpa using hfL' (φ v), φ.isImproperColoring_comp_iff.mpr hfc'⟩

/-- Every `k`-choosable graph with clustering `c` is `k`-colorable with clustering `c`. -/
theorem IsClusteredChoosable.isClusteredColorable {G : SimpleGraph V} {c k : ℕ}
    (h : G.IsClusteredChoosable c k) : G.IsClusteredColorable c k := by
  obtain ⟨f, hfL, hfc⟩ := h (fun _ ↦ Finset.range k) fun _ ↦ Finset.card_range k
  let g : V → Fin k := fun v ↦ ⟨f v, Finset.mem_range.mp (hfL v)⟩
  have hcomp : Fin.val ∘ g = f := funext fun _ ↦ rfl
  exact ⟨g, (isClusteredColoring_comp_iff_of_injective Fin.val_injective).mp (hcomp ▸ hfc)⟩

/-- Every `k`-choosable graph with defect `1` is `k`-choosable with clustering `2`. -/
theorem IsImproperChoosable.isClusteredChoosable_two {G : SimpleGraph V} {k : ℕ}
    (h : G.IsImproperChoosable 1 k) : G.IsClusteredChoosable 2 k :=
  fun L hL ↦ let ⟨f, hf⟩ := h L hL; ⟨f, hf.isClusteredListColoring_two⟩

/-- Every `k`-choosable graph with defect `0` is `k`-choosable with clustering `1`. -/
theorem IsImproperChoosable.isClusteredChoosable_of_defect_zero {G : SimpleGraph V} {k : ℕ}
    (h : G.IsImproperChoosable 0 k) : G.IsClusteredChoosable 1 k :=
  fun L hL ↦ let ⟨f, hf⟩ := h L hL; ⟨f, hf.isClusteredListColoring_of_defect_zero⟩

private lemma exists_nat_list_palette_transfer [Finite V] (S : V → Finset γ) :
    ∃ (L' : V → Finset ℕ), (∀ v : V, #(L' v) = #(S v)) ∧
      ∀ g : V → ℕ, (∀ v : V, g v ∈ L' v) →
        ∃ f : V → γ, (∀ v : V, f v ∈ S v) ∧ ∀ u v : V, f u = f v ↔ g u = g v := by
  classical
  cases nonempty_fintype V
  let U : Finset γ := Finset.univ.biUnion S
  have hmemU : ∀ {x : γ} (v : V), x ∈ S v → x ∈ U :=
    fun v hx ↦ Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩
  let ι : γ → ℕ := fun x ↦ if hx : x ∈ U then (U.equivFin ⟨x, hx⟩).1 else 0
  have hι_eq : ∀ {x : γ} (hx : x ∈ U), ι x = (U.equivFin ⟨x, hx⟩).1 := fun hx ↦ by simp [ι, hx]
  have hι_inj : Set.InjOn ι U := fun _ hx _ hy hxy ↦ by
    rw [hι_eq (Finset.mem_coe.mp hx), hι_eq (Finset.mem_coe.mp hy)] at hxy
    exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext hxy))
  refine ⟨fun v ↦ (S v).image ι,
    fun v ↦ Finset.card_image_of_injOn (hι_inj.mono fun _ hx ↦ hmemU v hx), fun g hg ↦ ?_⟩
  choose f hfS hfg using fun v ↦ Finset.mem_image.mp (hg v)
  refine ⟨f, hfS, fun u v ↦ ?_⟩
  rw [← hfg u, ← hfg v]
  exact (hι_inj.eq_iff (hmemU u (hfS u)) (hmemU v (hfS v))).symm

/-- **Arbitrary-palette reduction for improper choosability.** On finite `V`, if `G` is
`k`-choosable with defect `d`, then every list assignment `L : V → Finset γ` with `k ≤ #(L v)`
admits a `d`-improper `L`-list coloring. -/
theorem IsImproperChoosable.exists_listColoring_of_le [Finite V] {G : SimpleGraph V} {d k : ℕ}
    (h : G.IsImproperChoosable d k) {L : V → Finset γ} (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsImproperListColoring d L f := by
  have hex : ∀ v : V, ∃ S ⊆ L v, #S = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨L', hL', hback⟩ := exists_nat_list_palette_transfer (fun v ↦ (hex v).choose)
  obtain ⟨g, hgL, hgc⟩ := h L' fun v ↦ (hL' v).trans (hex v).choose_spec.2
  obtain ⟨f, hfS, heq⟩ := hback g hgL
  refine ⟨f, fun v ↦ (hex v).choose_spec.1 (hfS v), fun v ↦ ?_⟩
  have hset : G.monoNeighborSet f v = G.monoNeighborSet g v := by
    ext w; simp only [mem_monoNeighborSet_iff, heq]
  rw [hset]; exact (isImproperColoring_def G d g).mp hgc v

/-- **Arbitrary-palette reduction for clustered choosability.** On finite `V`, if `G` is
`k`-choosable with clustering `c`, then every list assignment `L : V → Finset γ` with
`k ≤ #(L v)` admits a `c`-clustered `L`-list coloring. -/
theorem IsClusteredChoosable.exists_listColoring_of_le [Finite V] {G : SimpleGraph V} {c k : ℕ}
    (h : G.IsClusteredChoosable c k) {L : V → Finset γ} (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsClusteredListColoring c L f := by
  have hex : ∀ v : V, ∃ S ⊆ L v, #S = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨L', hL', hback⟩ := exists_nat_list_palette_transfer (fun v ↦ (hex v).choose)
  obtain ⟨g, hgL, hgc⟩ := h L' fun v ↦ (hL' v).trans (hex v).choose_spec.2
  obtain ⟨f, hfS, heq⟩ := hback g hgL
  refine ⟨f, fun v ↦ (hex v).choose_spec.1 (hfS v), ?_⟩
  have hsub : G.monoSubgraph f = G.monoSubgraph g := by ext u v; simp only [monoSubgraph_adj, heq]
  rw [isClusteredColoring_def, hsub]; exact hgc

/-- Equivalence between `k`-uniform `ℕ`-list choosability and `(≥ k)`-list choosability for
improper colorings. -/
theorem isImproperChoosable_iff_forall_le_nat {G : SimpleGraph V} {d k : ℕ} :
    G.IsImproperChoosable d k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, k ≤ #(L v)) → ∃ f : V → ℕ, G.IsImproperListColoring d L f := by
  refine ⟨fun h L hL ↦ ?_, fun h L hL ↦ h L fun v ↦ (hL v).ge⟩
  have hex : ∀ v : V, ∃ S ⊆ L v, #S = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨f, hf⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
  exact ⟨f, hf.mono_list fun v ↦ (hex v).choose_spec.1⟩

/-- Equivalence between `k`-uniform `ℕ`-list choosability and `(≥ k)`-list choosability for
clustered colorings. -/
theorem isClusteredChoosable_iff_forall_le_nat {G : SimpleGraph V} {c k : ℕ} :
    G.IsClusteredChoosable c k ↔
      ∀ L : V → Finset ℕ, (∀ v : V, k ≤ #(L v)) →
        ∃ f : V → ℕ, G.IsClusteredListColoring c L f := by
  refine ⟨fun h L hL ↦ ?_, fun h L hL ↦ h L fun v ↦ (hL v).ge⟩
  have hex : ∀ v : V, ∃ S ⊆ L v, #S = k := fun v ↦ Finset.exists_subset_card_eq (hL v)
  obtain ⟨f, hf⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
  exact ⟨f, hf.mono_list fun v ↦ (hex v).choose_spec.1⟩

private lemma exists_listColoring_card_fiber_le_finset [DecidableEq γ] [Nonempty γ]
    {k m : ℕ} (L : V → Finset γ) (hL : ∀ v : V, k ≤ #(L v)) :
    ∀ S : Finset V, #S ≤ k * m →
      ∃ f : V → γ, (∀ v ∈ S, f v ∈ L v) ∧ ∀ α : γ, #(S.filter fun v ↦ f v = α) ≤ m := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _; exact ⟨fun _ ↦ Classical.arbitrary γ, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ ↦ by simp⟩
  | @insert v S hv ih =>
    intro hcard; rw [Finset.card_insert_of_notMem hv] at hcard
    obtain ⟨f₀, hf₀L, hf₀m⟩ := ih (by omega)
    let F : Finset γ := (L v).filter fun α ↦ #(S.filter fun u ↦ f₀ u = α) = m
    have hdisj : (F : Set γ).PairwiseDisjoint fun α ↦ S.filter fun u ↦ f₀ u = α :=
      fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
    have hF_mul : #F * m ≤ #S := calc
      #F * m = ∑ _α ∈ F, m := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ α ∈ F, #(S.filter fun u ↦ f₀ u = α) :=
          Finset.sum_congr rfl fun α hα ↦ (Finset.mem_filter.mp hα).2.symm
      _ = #(F.biUnion fun α ↦ S.filter fun u ↦ f₀ u = α) := (Finset.card_biUnion hdisj).symm
      _ ≤ #S := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
    have hF_lt_km : #F * m < k * m := lt_of_le_of_lt hF_mul hcard
    have hF_lt_k : #F < k := Nat.lt_of_mul_lt_mul_right hF_lt_km
    have hex_avail : ∃ α ∈ L v, α ∉ F := by
      by_contra hnone; push Not at hnone
      have := hL v; have := Finset.card_le_card hnone; omega
    obtain ⟨α, hαL, hαF⟩ := hex_avail
    have hα_lt : #(S.filter fun u ↦ f₀ u = α) < m := by
      have hle := hf₀m α
      have hne : #(S.filter fun u ↦ f₀ u = α) ≠ m :=
        fun heq ↦ hαF (Finset.mem_filter.mpr ⟨hαL, heq⟩)
      omega
    refine ⟨Function.update f₀ v α, fun u hu ↦ ?_, fun β ↦ ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | huS
      · simpa using hαL
      · have huv : u ≠ v := fun h ↦ hv (h ▸ huS)
        simpa [Function.update_of_ne huv] using hf₀L u huS
    · have hsub : (insert v S).filter (fun u ↦ Function.update f₀ v α u = β) ⊆
          if β = α then insert v (S.filter fun u ↦ f₀ u = β)
          else S.filter fun u ↦ f₀ u = β := fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨hu_ins, hu_eq⟩
        rcases Finset.mem_insert.mp hu_ins with rfl | huS
        · simp only [Function.update_self] at hu_eq
          simp [hu_eq.symm]
        · have huv : u ≠ v := fun h ↦ hv (h ▸ huS)
          rw [Function.update_of_ne huv] at hu_eq
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huS, hu_eq⟩)
          · exact Finset.mem_filter.mpr ⟨huS, hu_eq⟩
      refine (Finset.card_le_card hsub).trans ?_
      split_ifs with hβα
      · subst hβα; exact (Finset.card_insert_le _ _).trans (by omega)
      · exact hf₀m β

private lemma nat_le_mul_ceil_div {n k : ℕ} (hk : 1 ≤ k) : n ≤ k * ((n + k - 1) / k) := by
  have hmod : (n + k - 1) % k < k := Nat.mod_lt _ hk
  have hdiv := Nat.div_add_mod (n + k - 1) k
  omega

private lemma nat_ceil_div_eq_div (n k : ℕ) (hk : 1 ≤ k) :
    Nat.ceil ((n : ℝ) / (k : ℝ)) = (n + k - 1) / k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases Nat.eq_zero_or_pos ((n + k - 1) / k) with h0 | hpos
  · have hn0 : n = 0 := by have := nat_le_mul_ceil_div (n := n) hk; rw [h0] at this; omega
    simp only [hn0, Nat.cast_zero, zero_div, Nat.ceil_zero, zero_add]
    exact (Nat.div_eq_of_lt (by omega)).symm
  · rw [Nat.ceil_eq_iff hpos.ne']
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hk_pos]
      have hlt : ((n + k - 1) / k) * k ≤ n + k - 1 := Nat.div_mul_le_self _ _
      have h1 : ((n + k - 1) / k - 1) * k + k = ((n + k - 1) / k) * k := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos]
      have hnat : ((n + k - 1) / k - 1) * k < n := by omega
      exact_mod_cast hnat
    · rw [div_le_iff₀ hk_pos]
      have hcast : (n : ℝ) ≤ (k : ℝ) * (((n + k - 1) / k : ℕ) : ℝ) := by
        exact_mod_cast nat_le_mul_ceil_div (n := n) hk
      linarith

/-- **Small-graph balanced list-coloring lemma.** For finite `V` and `1 ≤ k`, if every list
`L v` has size at least `k`, then there exists a list selection `f` whose color fibers each have
cardinality at most `⌈|V| / k⌉ = (|V| + k - 1) / k`. -/
theorem exists_listColoring_card_fiber_le [Fintype V] [DecidableEq γ] {k : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, (∀ v : V, f v ∈ L v) ∧
      ∀ α : γ, #(Finset.univ.filter fun v : V ↦ f v = α) ≤ (Fintype.card V + k - 1) / k := by
  classical
  cases isEmpty_or_nonempty V
  · exact ⟨isEmptyElim, isEmptyElim, fun α ↦ by simp⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨α₀, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le hk (hL v₀))
    have : Nonempty γ := ⟨α₀⟩
    obtain ⟨f, hfL, hfm⟩ := exists_listColoring_card_fiber_le_finset L hL Finset.univ
      (by simpa using nat_le_mul_ceil_div (n := Fintype.card V) hk)
    exact ⟨f, fun v ↦ hfL v (Finset.mem_univ v), hfm⟩

/-- `Nat.ceil` formulation of `SimpleGraph.exists_listColoring_card_fiber_le`. -/
theorem exists_listColoring_card_fiber_le_ceil [Fintype V] [DecidableEq γ] {k : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, (∀ v : V, f v ∈ L v) ∧
      ∀ α : γ, #(Finset.univ.filter fun v : V ↦ f v = α) ≤
        Nat.ceil ((Fintype.card V : ℝ) / (k : ℝ)) := by
  simpa [nat_ceil_div_eq_div _ _ hk] using exists_listColoring_card_fiber_le hk hL

/-- Every finite graph on at most `n₀ - 1` vertices (`1 ≤ n₀`) with lists of size `≥ k ≥ 1`
admits a `((n₀ - 1 + k - 1) / k - 1)`-improper list coloring. -/
theorem exists_isImproperListColoring_of_card_le [Fintype V] {G : SimpleGraph V} {k n₀ : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (_hn₀ : 1 ≤ n₀) (hcard : Fintype.card V ≤ n₀ - 1)
    (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsImproperListColoring ((n₀ - 1 + k - 1) / k - 1) L f := by
  classical
  obtain ⟨f, hfL, hfib⟩ := exists_listColoring_card_fiber_le hk hL
  refine ⟨f, hfL, isImproperColoring_iff_ncard_le.mpr fun v ↦ ?_⟩
  have hsub : G.monoNeighborSet f v ⊆
      (((Finset.univ.filter fun w : V ↦ f w = f v).erase v : Finset V) : Set V) := fun w hw ↦ by
    obtain ⟨hadj, heq⟩ := mem_monoNeighborSet_iff.mp hw
    exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨(G.ne_of_adj hadj).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩⟩)
  have hmem : v ∈ Finset.univ.filter fun w : V ↦ f w = f v := by simp
  have hle_fib : (G.monoNeighborSet f v).ncard ≤ (Fintype.card V + k - 1) / k - 1 := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset, Finset.card_erase_of_mem hmem]
    exact Nat.sub_le_sub_right (hfib (f v)) 1
  exact hle_fib.trans (Nat.sub_le_sub_right
    (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hcard k) 1)) 1)

/-- Every finite graph on at most `n₀ - 1` vertices (`1 ≤ n₀`) with lists of size `≥ k ≥ 1`
admits a `((n₀ - 1 + k - 1) / k)`-clustered list coloring. -/
theorem exists_isClusteredListColoring_of_card_le [Fintype V] {G : SimpleGraph V} {k n₀ : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (_hn₀ : 1 ≤ n₀) (hcard : Fintype.card V ≤ n₀ - 1)
    (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsClusteredListColoring ((n₀ - 1 + k - 1) / k) L f := by
  classical
  obtain ⟨f, hfL, hfib⟩ := exists_listColoring_card_fiber_le hk hL
  refine ⟨f, hfL, isClusteredColoring_iff_ncard_reachable_le.mpr fun v ↦ ?_⟩
  have hsub : {w : V | (G.monoSubgraph f).Reachable v w} ⊆
      ((Finset.univ.filter fun w : V ↦ f w = f v : Finset V) : Set V) := fun w hw ↦
    Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, (monoSubgraph_reachable_color_eq hw).symm⟩)
  have hle_fib :
      {w : V | (G.monoSubgraph f).Reachable v w}.ncard ≤ (Fintype.card V + k - 1) / k := by
    refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
    rw [Set.ncard_coe_finset]; exact hfib (f v)
  exact hle_fib.trans (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hcard k) 1))

/-- `Nat.ceil` formulation of `SimpleGraph.exists_isImproperListColoring_of_card_le`. -/
theorem exists_isImproperListColoring_of_card_le_ceil [Fintype V] {G : SimpleGraph V} {k n₀ : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (hn₀ : 1 ≤ n₀) (hcard : Fintype.card V ≤ n₀ - 1)
    (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsImproperListColoring (Nat.ceil (((n₀ - 1 : ℕ) : ℝ) / (k : ℝ)) - 1) L f := by
  simpa [nat_ceil_div_eq_div _ _ hk] using
    exists_isImproperListColoring_of_card_le (G := G) hk hn₀ hcard hL

/-- `Nat.ceil` formulation of `SimpleGraph.exists_isClusteredListColoring_of_card_le`. -/
theorem exists_isClusteredListColoring_of_card_le_ceil [Fintype V] {G : SimpleGraph V} {k n₀ : ℕ}
    {L : V → Finset γ} (hk : 1 ≤ k) (hn₀ : 1 ≤ n₀) (hcard : Fintype.card V ≤ n₀ - 1)
    (hL : ∀ v : V, k ≤ #(L v)) :
    ∃ f : V → γ, G.IsClusteredListColoring (Nat.ceil (((n₀ - 1 : ℕ) : ℝ) / (k : ℝ))) L f := by
  simpa [nat_ceil_div_eq_div _ _ hk] using
    exists_isClusteredListColoring_of_card_le (G := G) hk hn₀ hcard hL

end ClusteredColorabilityAndList

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: $K_3$ (`completeGraph (Fin 3)`) is `1`-colorable with clustering `3`. -/
theorem isClusteredColorable_completeGraph_fin_three_three_one :
    (completeGraph (Fin 3)).IsClusteredColorable 3 1 :=
  isClusteredColorable_of_card_le (by decide) (by simp)

/-- Negative witness: $K_3$ (`completeGraph (Fin 3)`) is not `1`-colorable with clustering `2`. -/
theorem not_isClusteredColorable_completeGraph_fin_three_two_one :
    ¬ (completeGraph (Fin 3)).IsClusteredColorable 2 1 := by
  simpa [completeGraph] using
    top_not_isClusteredColorable_of_mul_lt_card (V := Fin 3) (c := 2) (k := 1) (by decide)

/-- Positive choosability witness: $K_3$ is `2`-choosable with clustering `2`. -/
theorem isClusteredChoosable_completeGraph_fin_three_two_two :
    (completeGraph (Fin 3)).IsClusteredChoosable 2 2 :=
  (isImproperChoosable_of_maxDegree_lt (G := completeGraph (Fin 3)) (d := 1) (k := 2)
    (by decide) (by simp [completeGraph])).isClusteredChoosable_two

/-- Positive choosability witness: $K_4$ is `2`-choosable with clustering `2`. -/
theorem isClusteredChoosable_completeGraph_fin_four_two_two :
    (completeGraph (Fin 4)).IsClusteredChoosable 2 2 :=
  (isImproperChoosable_of_maxDegree_lt (G := completeGraph (Fin 4)) (d := 1) (k := 2)
    (by decide) (by simp [completeGraph])).isClusteredChoosable_two

/-- Negative witness: $K_4$ (`completeGraph (Fin 4)`) is not `1`-colorable with clustering `3`. -/
theorem not_isClusteredColorable_completeGraph_fin_four_three_one :
    ¬ (completeGraph (Fin 4)).IsClusteredColorable 3 1 := by
  simpa [completeGraph] using
    top_not_isClusteredColorable_of_mul_lt_card (V := Fin 4) (c := 3) (k := 1) (by decide)

end Witnesses

end SimpleGraph

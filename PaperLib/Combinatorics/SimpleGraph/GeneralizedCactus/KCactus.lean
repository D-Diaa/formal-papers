/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCactus.Coalescence
public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle

import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Generalized $k$-Cacti, Edge Cycle Counts, and Block/Coalescence Localization

Develops the foundational theory of generalized $k$-cactus graphs on canonical `Mathlib`
`SimpleGraph` carriers and `SimpleGraph.SimpleCycle`, including functoriality of `SimpleCycle`
under injective graph homomorphisms and graph isomorphisms, edge cycle counting, the $k$-cactus
and nice $k$-cactus predicates, low-$k$ identifications ($0$-cacti as trees and finite $1$-cacti as
classical cactus graphs), block localization, and coalescence preservation.

## Main definitions

- `PaperLib.SimpleGraph.SimpleCycle.mapOfInj`, `PaperLib.SimpleGraph.SimpleCycle.mapIso`,
  `PaperLib.SimpleGraph.SimpleCycle.induceEquiv`: pushforward of unoriented simple cycles along
  injective graph homomorphisms, induced equivalences for graph isomorphisms, and canonical
  bijections with cycles of induced subgraphs.
- `PaperLib.SimpleGraph.edgeCycleSet`, `PaperLib.SimpleGraph.edgeCycleEncard`: set and extended
  cardinality (in `ℕ∞`) of unoriented simple cycles containing a given vertex pair.
- `PaperLib.SimpleGraph.IsKCactus`, `PaperLib.SimpleGraph.IsNiceKCactus`: generalized $k$-cactus
  and nice $k$-cactus predicates.

## Main results

- **SimpleCycle functoriality & edge cycle counting**:
  `PaperLib.SimpleGraph.SimpleCycle.edges_mapOfInj`,
  `PaperLib.SimpleGraph.SimpleCycle.mem_edges_mapOfInj_iff`,
  `PaperLib.SimpleGraph.SimpleCycle.map_mem_edges_mapOfInj_iff`,
  `PaperLib.SimpleGraph.SimpleCycle.mapOfInj_injective`,
  `PaperLib.SimpleGraph.SimpleCycle.mapOfInj_id`,
  `PaperLib.SimpleGraph.SimpleCycle.mapOfInj_comp`,
  `PaperLib.SimpleGraph.SimpleCycle.mapOfInj_ofWalk`,
  `PaperLib.SimpleGraph.SimpleCycle.mapIso_apply`,
  `PaperLib.SimpleGraph.SimpleCycle.mapIso_symm_apply`,
  `PaperLib.SimpleGraph.SimpleCycle.mem_edges_mapIso_iff`,
  `PaperLib.SimpleGraph.SimpleCycle.ofWalk_eq_iff_toSubgraph_eq`,
  `PaperLib.SimpleGraph.edgeCycleSet_def`, `PaperLib.SimpleGraph.mem_edgeCycleSet_iff`,
  `PaperLib.SimpleGraph.finite_edgeCycleSet`,
  `PaperLib.SimpleGraph.edgeCycleSet_eq_empty_of_notMem_edgeSet`,
  `PaperLib.SimpleGraph.edgeCycleEncard_def`,
  `PaperLib.SimpleGraph.edgeCycleEncard_eq_zero_of_notMem_edgeSet`,
  `PaperLib.SimpleGraph.edgeCycleEncard_lt_top`,
  `PaperLib.SimpleGraph.Iso.edgeCycleEncard_eq`,
  `PaperLib.SimpleGraph.edgeCycleEncard_le_of_inj`.
- **Generalized $k$-cacti & nice $k$-cacti**: `PaperLib.SimpleGraph.isKCactus_def`,
  `PaperLib.SimpleGraph.isKCactus_iff`, `PaperLib.SimpleGraph.IsKCactus.connected`,
  `PaperLib.SimpleGraph.IsKCactus.edgeCycleEncard_le`,
  `PaperLib.SimpleGraph.IsKCactus.edgeCycleEncard_le_all`,
  `PaperLib.SimpleGraph.IsKCactus.mono`, `PaperLib.SimpleGraph.Iso.isKCactus_iff`,
  `PaperLib.SimpleGraph.IsKCactus.of_inj_hom`, `PaperLib.SimpleGraph.isNiceKCactus_def`,
  `PaperLib.SimpleGraph.isNiceKCactus_iff`, `PaperLib.SimpleGraph.IsNiceKCactus.isKCactus`,
  `PaperLib.SimpleGraph.Iso.isNiceKCactus_iff`.
- **Low-$k$, block-local, and coalescence characterizations**:
  `PaperLib.SimpleGraph.isKCactus_zero_iff_isTree`,
  `PaperLib.SimpleGraph.isKCactus_one_iff_isCactus`,
  `PaperLib.SimpleGraph.Walk.IsCycle.existsUnique_isBlock_superset_support`,
  `PaperLib.SimpleGraph.SimpleCycle.existsUnique_isBlock_mem`,
  `PaperLib.SimpleGraph.SimpleCycle.induceEquiv_symm_apply`,
  `PaperLib.SimpleGraph.SimpleCycle.mem_edges_induceEquiv_iff`,
  `PaperLib.SimpleGraph.IsBlock.edgeCycleEncard_induce_eq`,
  `PaperLib.SimpleGraph.IsKCactus.induce_of_isBlock`,
  `PaperLib.SimpleGraph.isKCactus_iff_forall_isBlock`,
  `PaperLib.SimpleGraph.isKCactus_coalesce_iff`,
  `PaperLib.SimpleGraph.IsOrderedCoalescence.isKCactus_iff`,
  `PaperLib.SimpleGraph.IsCoalescence.isKCactus_iff`.
- **Standard concrete witnesses**: `PaperLib.SimpleGraph.IsTree.isKCactus`,
  `PaperLib.SimpleGraph.IsCactus.isKCactus_one`, `PaperLib.SimpleGraph.IsCactus.isKCactus`,
  `PaperLib.SimpleGraph.isNiceKCactus_cycleGraph`,
  `PaperLib.SimpleGraph.isKCactus_completeGraph_two`,
  `PaperLib.SimpleGraph.isNiceKCactus_completeGraph_four`,
  `PaperLib.SimpleGraph.not_isKCactus_completeGraph_four_three`,
  `PaperLib.SimpleGraph.isKCactus_pUnit`.

## References

- F. Harary and G. E. Uhlenbeck, *On the number of Husimi trees*, Proc. Natl. Acad. Sci. U.S.A.
  **39** (1953), 315–322, `doi:10.1073/pnas.39.4.315`.
- H. Whitney, *Non-separable and planar graphs*, Trans. Amer. Math. Soc. **34** (1932), 339–362,
  `doi:10.1090/s0002-9947-1932-1501641-2`.
- R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.

## Tags

simple graph, k-cactus, cactus graph, simple cycle, block decomposition, coalescence
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section SimpleCycleFunctoriality

variable {V V₁ V₂ V₃ : Type*} {G : SimpleGraph V} {G₁ : SimpleGraph V₁}
  {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}

namespace SimpleCycle

open _root_.SimpleGraph.SimpleCycle

/-- Push forward an unoriented simple cycle along an injective graph homomorphism. -/
@[expose]
def mapOfInj {f : G₁ →g G₂} (hf : Function.Injective f) (γ : SimpleCycle G₁) :
    SimpleCycle G₂ :=
  ⟨γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩, by
    obtain ⟨u, c, hc, hm⟩ := γ.isSimpleCycleEdgeSet
    refine ⟨f u, c.map f, hc.map hf, fun e ↦ ?_⟩
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Walk.edges_map, List.mem_map]
    exact exists_congr fun x ↦ and_congr_left fun _ ↦ hm x⟩

/-- Edge finset of `PaperLib.SimpleGraph.SimpleCycle.mapOfInj`. -/
theorem edges_mapOfInj {f : G₁ →g G₂} (hf : Function.Injective f) (γ : SimpleCycle G₁) :
    (mapOfInj hf γ).edges = γ.edges.map ⟨Sym2.map f, Sym2.map.injective hf⟩ :=
  rfl

@[grind =]
theorem mem_edges_mapOfInj_iff {f : G₁ →g G₂} (hf : Function.Injective f) (γ : SimpleCycle G₁)
    (e : Sym2 V₂) :
    e ∈ (mapOfInj hf γ).edges ↔ ∃ x ∈ γ.edges, Sym2.map f x = e := by
  rw [edges_mapOfInj, Finset.mem_map]
  rfl

theorem map_mem_edges_mapOfInj_iff {f : G₁ →g G₂} (hf : Function.Injective f)
    (γ : SimpleCycle G₁) (x : Sym2 V₁) :
    Sym2.map f x ∈ (mapOfInj hf γ).edges ↔ x ∈ γ.edges := by
  simp [mem_edges_mapOfInj_iff, (Sym2.map.injective hf).eq_iff]

/-- Pushing simple cycles forward along an injective graph homomorphism is injective. -/
theorem mapOfInj_injective {f : G₁ →g G₂} (hf : Function.Injective f) :
    Function.Injective (mapOfInj (f := f) hf) := by
  intro γ₁ γ₂ h
  apply _root_.SimpleGraph.SimpleCycle.ext
  exact Finset.map_inj.mp (by rw [← edges_mapOfInj hf, ← edges_mapOfInj hf, h])

@[simp]
theorem mapOfInj_id (γ : SimpleCycle G) :
    mapOfInj (f := Hom.id) Function.injective_id γ = γ := by
  apply _root_.SimpleGraph.SimpleCycle.ext
  have h1 : (mapOfInj (f := Hom.id) Function.injective_id γ).edges =
      γ.edges.map ⟨Sym2.map Hom.id, Sym2.map.injective Function.injective_id⟩ := rfl
  rw [h1]
  ext e
  simp [Hom.coe_id]

theorem mapOfInj_comp {f : G₁ →g G₂} (hf : Function.Injective f)
    {g : G₂ →g G₃} (hg : Function.Injective g) (γ : SimpleCycle G₁) :
    mapOfInj hg (mapOfInj hf γ) = mapOfInj (f := g.comp f) (hg.comp hf) γ := by
  apply _root_.SimpleGraph.SimpleCycle.ext
  have h1 : (mapOfInj (f := g.comp f) (hg.comp hf) γ).edges =
      γ.edges.map ⟨Sym2.map (g.comp f), Sym2.map.injective (hg.comp hf)⟩ := rfl
  rw [edges_mapOfInj, edges_mapOfInj, h1]
  ext e
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp [Sym2.map_map]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Sym2.map f x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩

theorem mapOfInj_ofWalk {f : G₁ →g G₂} (hf : Function.Injective f) {u : V₁} (c : G₁.Walk u u)
    (hc : c.IsCycle) :
    mapOfInj hf (ofWalk c hc) = ofWalk (c.map f) (hc.map hf) := by
  ext e
  simp [mem_edges_mapOfInj_iff, Walk.edges_map]

/-- Equivalence between `SimpleCycle G₁` and `SimpleCycle G₂` induced by a graph isomorphism
`e : G₁ ≃g G₂`. -/
@[expose]
def mapIso (e : G₁ ≃g G₂) : SimpleCycle G₁ ≃ SimpleCycle G₂ where
  toFun := mapOfInj (f := e.toHom) e.injective
  invFun := mapOfInj (f := e.symm.toHom) e.symm.injective
  left_inv γ := by
    ext x
    simp only [mem_edges_mapOfInj_iff]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hx
      exact ⟨Sym2.map e x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
  right_inv γ := by
    ext y
    simp only [mem_edges_mapOfInj_iff]
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      simpa [Sym2.map_map] using hz
    · intro hy
      exact ⟨Sym2.map e.symm y, ⟨y, hy, rfl⟩, by simp [Sym2.map_map]⟩

@[simp]
theorem mapIso_apply (e : G₁ ≃g G₂) (γ : SimpleCycle G₁) :
    mapIso e γ = mapOfInj (f := e.toHom) e.injective γ :=
  rfl

@[simp]
theorem mapIso_symm_apply (e : G₁ ≃g G₂) (γ : SimpleCycle G₂) :
    (mapIso e).symm γ = mapOfInj (f := e.symm.toHom) e.symm.injective γ :=
  rfl

theorem mem_edges_mapIso_iff (e : G₁ ≃g G₂) (γ : SimpleCycle G₁) (y : Sym2 V₂) :
    y ∈ (mapIso e γ).edges ↔ Sym2.map e.symm y ∈ γ.edges := by
  rw [mapIso_apply, mem_edges_mapOfInj_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Sym2.map_map] using hx
  · intro hy
    exact ⟨Sym2.map e.symm y, hy, by simp [Sym2.map_map]⟩

/-- Two closed cycle walks define the same `SimpleCycle G` if and only if they have the same
subgraph `toSubgraph`. -/
theorem ofWalk_eq_iff_toSubgraph_eq {u₁ u₂ : V} (c₁ : G.Walk u₁ u₁) (hc₁ : c₁.IsCycle)
    (c₂ : G.Walk u₂ u₂) (hc₂ : c₂.IsCycle) :
    ofWalk c₁ hc₁ = ofWalk c₂ hc₂ ↔ c₁.toSubgraph = c₂.toSubgraph := by
  constructor
  · intro heq
    have hedge : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ c₂.edges := fun e ↦ by
      simpa using congrArg (fun γ : SimpleCycle G ↦ e ∈ γ.edges) heq
    ext x y
    · simp only [Walk.mem_verts_toSubgraph]
      rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hc₁.not_nil,
        Walk.mem_support_iff_exists_mem_edges_of_not_nil hc₂.not_nil]
      exact exists_congr fun e ↦ and_congr_left fun _ ↦ hedge e
    · simp only [Walk.adj_toSubgraph_iff_mem_edges, hedge]
  · intro hsub
    ext e
    simp only [mem_edges_ofWalk_iff, ← Walk.mem_edges_toSubgraph, hsub]

end SimpleCycle

/-- Set of unoriented simple cycles of `G` containing the vertex pair `e`. -/
@[expose]
def edgeCycleSet (G : SimpleGraph V) (e : Sym2 V) : Set (SimpleCycle G) :=
  {γ | e ∈ γ.edges}

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCycleSet`. -/
theorem edgeCycleSet_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeCycleSet G e = {γ | e ∈ γ.edges} :=
  rfl

@[simp, grind =]
theorem mem_edgeCycleSet_iff (G : SimpleGraph V) (e : Sym2 V) (γ : SimpleCycle G) :
    γ ∈ edgeCycleSet G e ↔ e ∈ γ.edges :=
  Iff.rfl

/-- On a finite vertex type, `edgeCycleSet G e` is finite. -/
theorem finite_edgeCycleSet [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    (edgeCycleSet G e).Finite :=
  Set.toFinite _

/-- A non-edge belongs to no simple cycle of `G`. -/
theorem edgeCycleSet_eq_empty_of_notMem_edgeSet {e : Sym2 V} (he : e ∉ G.edgeSet) :
    edgeCycleSet G e = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun γ hγ ↦ he (γ.edges_subset_edgeSet hγ)

/-- Number of unoriented simple cycles of `G` containing `e` (in `ℕ∞`). -/
@[expose]
noncomputable def edgeCycleEncard (G : SimpleGraph V) (e : Sym2 V) : ℕ∞ :=
  (edgeCycleSet G e).encard

/-- Definitional expansion of `PaperLib.SimpleGraph.edgeCycleEncard`. -/
theorem edgeCycleEncard_def (G : SimpleGraph V) (e : Sym2 V) :
    edgeCycleEncard G e = (edgeCycleSet G e).encard :=
  rfl

/-- A non-edge has edge cycle count `0`. -/
theorem edgeCycleEncard_eq_zero_of_notMem_edgeSet {e : Sym2 V} (he : e ∉ G.edgeSet) :
    edgeCycleEncard G e = 0 := by
  rw [edgeCycleEncard_def, edgeCycleSet_eq_empty_of_notMem_edgeSet he, Set.encard_empty]

/-- On a finite vertex type, every edge cycle count is finite. -/
theorem edgeCycleEncard_lt_top [Finite V] (G : SimpleGraph V) (e : Sym2 V) :
    edgeCycleEncard G e < ⊤ :=
  Set.encard_lt_top_iff.mpr (finite_edgeCycleSet G e)

/-- Graph isomorphisms preserve `edgeCycleEncard`. -/
theorem Iso.edgeCycleEncard_eq (e : G₁ ≃g G₂) (x : Sym2 V₁) :
    edgeCycleEncard G₂ (Sym2.map e x) = edgeCycleEncard G₁ x := by
  rw [edgeCycleEncard_def, edgeCycleEncard_def]
  symm
  refine Set.encard_congr
    { toFun γ := ⟨SimpleCycle.mapIso e γ.1, by
        have hγ : x ∈ γ.1.edges := (mem_edgeCycleSet_iff G₁ x γ.1).mp γ.2
        rw [mem_edgeCycleSet_iff, SimpleCycle.mem_edges_mapIso_iff, Sym2.map_map]
        simpa using hγ⟩
      invFun γ := ⟨(SimpleCycle.mapIso e).symm γ.1, by
        rw [mem_edgeCycleSet_iff, SimpleCycle.mapIso_symm_apply,
          SimpleCycle.mem_edges_mapOfInj_iff]
        exact ⟨Sym2.map e x, γ.2, by simp [Sym2.map_map]⟩⟩
      left_inv γ := Subtype.ext ((SimpleCycle.mapIso e).symm_apply_apply γ.1)
      right_inv γ := Subtype.ext ((SimpleCycle.mapIso e).apply_symm_apply γ.1) }

/-- An injective graph homomorphism does not decrease edge cycle counts. -/
theorem edgeCycleEncard_le_of_inj {f : G₁ →g G₂} (hf : Function.Injective f) (x : Sym2 V₁) :
    edgeCycleEncard G₁ x ≤ edgeCycleEncard G₂ (Sym2.map f x) := by
  rw [edgeCycleEncard_def, edgeCycleEncard_def]
  refine Set.encard_le_encard_of_injOn (f := SimpleCycle.mapOfInj hf) (fun γ hγ ↦ ?_)
    (SimpleCycle.mapOfInj_injective hf).injOn
  rw [mem_edgeCycleSet_iff, SimpleCycle.map_mem_edges_mapOfInj_iff]
  exact hγ

end SimpleCycleFunctoriality

section KCactusDefs

variable {V W V₁ V₂ : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A simple graph `G` is a **`k`-cactus** if it is connected and every edge of `G` lies in at most
`k` unoriented simple cycles. -/
@[expose]
def IsKCactus (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.Connected ∧ ∀ e ∈ G.edgeSet, edgeCycleEncard G e ≤ k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsKCactus`. -/
theorem isKCactus_def (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k = (G.Connected ∧ ∀ e ∈ G.edgeSet, edgeCycleEncard G e ≤ k) :=
  rfl

@[grind =]
theorem isKCactus_iff (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k ↔ G.Connected ∧ ∀ e ∈ G.edgeSet, edgeCycleEncard G e ≤ k :=
  Iff.rfl

/-- Every `k`-cactus is connected. -/
theorem IsKCactus.connected {k : ℕ} (h : IsKCactus G k) : G.Connected :=
  h.1

/-- Every edge of a `k`-cactus belongs to at most `k` simple cycles. -/
theorem IsKCactus.edgeCycleEncard_le {k : ℕ} (h : IsKCactus G k) {e : Sym2 V}
    (he : e ∈ G.edgeSet) : edgeCycleEncard G e ≤ k :=
  h.2 e he

/-- Every vertex pair `e` in a `k`-cactus has `edgeCycleEncard G e ≤ k`. -/
theorem IsKCactus.edgeCycleEncard_le_all {k : ℕ} (h : IsKCactus G k) (e : Sym2 V) :
    edgeCycleEncard G e ≤ k := by
  by_cases he : e ∈ G.edgeSet
  · exact h.edgeCycleEncard_le he
  · rw [edgeCycleEncard_eq_zero_of_notMem_edgeSet he]
    exact bot_le

/-- Monotonicity of `IsKCactus` in `k`. -/
theorem IsKCactus.mono {k l : ℕ} (hkl : k ≤ l) (h : IsKCactus G k) : IsKCactus G l :=
  ⟨h.connected, fun _ he ↦ (h.edgeCycleEncard_le he).trans (Nat.cast_le.mpr hkl)⟩

/-- Being a `k`-cactus is invariant under graph isomorphism. -/
theorem Iso.isKCactus_iff (e : G ≃g H) (k : ℕ) : IsKCactus H k ↔ IsKCactus G k := by
  rw [PaperLib.SimpleGraph.isKCactus_iff, PaperLib.SimpleGraph.isKCactus_iff, e.connected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · have hx' : Sym2.map e x ∈ H.edgeSet := by
      induction x using Sym2.ind with | _ a b => exact e.map_adj_iff.mpr hx
    rw [← Iso.edgeCycleEncard_eq e x]
    exact h _ hx'
  · have hy' : Sym2.map e.symm y ∈ G.edgeSet := by
      induction y using Sym2.ind with | _ a b => exact e.symm.map_adj_iff.mpr hy
    rw [← Iso.edgeCycleEncard_eq e.symm y]
    exact h _ hy'

/-- Any connected graph admitting an injective homomorphism into a `k`-cactus is itself a
`k`-cactus. -/
theorem IsKCactus.of_inj_hom {k : ℕ} (f : G₁ →g G₂) (hf : Function.Injective f)
    (hconn : G₁.Connected) (hG₂ : IsKCactus G₂ k) : IsKCactus G₁ k := by
  refine ⟨hconn, fun e he ↦ ?_⟩
  have he₂ : Sym2.map f e ∈ G₂.edgeSet := by
    induction e using Sym2.ind with | _ a b => exact f.map_adj he
  exact (edgeCycleEncard_le_of_inj hf e).trans (hG₂.edgeCycleEncard_le he₂)

/-- A `k`-cactus `G` is **nice** if at least one edge of `G` lies in exactly `k` simple cycles. -/
@[expose]
def IsNiceKCactus (G : SimpleGraph V) (k : ℕ) : Prop :=
  IsKCactus G k ∧ ∃ e ∈ G.edgeSet, edgeCycleEncard G e = k

/-- Definitional expansion of `PaperLib.SimpleGraph.IsNiceKCactus`. -/
theorem isNiceKCactus_def (G : SimpleGraph V) (k : ℕ) :
    IsNiceKCactus G k = (IsKCactus G k ∧ ∃ e ∈ G.edgeSet, edgeCycleEncard G e = k) :=
  rfl

@[grind =]
theorem isNiceKCactus_iff (G : SimpleGraph V) (k : ℕ) :
    IsNiceKCactus G k ↔ IsKCactus G k ∧ ∃ e ∈ G.edgeSet, edgeCycleEncard G e = k :=
  Iff.rfl

/-- Every nice `k`-cactus is a `k`-cactus. -/
theorem IsNiceKCactus.isKCactus {k : ℕ} (h : IsNiceKCactus G k) : IsKCactus G k :=
  h.1

/-- Being a nice `k`-cactus is invariant under graph isomorphism. -/
theorem Iso.isNiceKCactus_iff (e : G ≃g H) (k : ℕ) :
    IsNiceKCactus H k ↔ IsNiceKCactus G k := by
  rw [PaperLib.SimpleGraph.isNiceKCactus_iff, PaperLib.SimpleGraph.isNiceKCactus_iff,
    Iso.isKCactus_iff e k]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy, hcy⟩
    refine ⟨Sym2.map e.symm y, ?_, ?_⟩
    · induction y using Sym2.ind with | _ a b => exact e.symm.map_adj_iff.mpr hy
    · rwa [Iso.edgeCycleEncard_eq e.symm y]
  · rintro ⟨x, hx, hcx⟩
    refine ⟨Sym2.map e x, ?_, ?_⟩
    · induction x using Sym2.ind with | _ a b => exact e.map_adj_iff.mpr hx
    · rwa [Iso.edgeCycleEncard_eq e x]

/-- A simple graph is a `0`-cactus if and only if it is a tree. -/
theorem isKCactus_zero_iff_isTree : IsKCactus G 0 ↔ G.IsTree := by
  rw [isKCactus_iff, isTree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v c hc ↦ ?_, fun h e _ ↦ ?_⟩
  · have hmem : s(v, c.snd) ∈ c.edges := Walk.mk_start_snd_mem_edges hc.not_nil
    have he : s(v, c.snd) ∈ G.edgeSet := c.edges_subset_edgeSet hmem
    have hpos : (0 : ℕ∞) < edgeCycleEncard G s(v, c.snd) := by
      rw [edgeCycleEncard_def, Set.encard_pos]
      exact ⟨_root_.SimpleGraph.SimpleCycle.ofWalk c hc, hmem⟩
    have hle := h s(v, c.snd) he
    simp only [Nat.cast_zero] at hle
    exact (hle.trans_lt hpos).false
  · have hempty : edgeCycleSet G e = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun γ _ ↦ ?_
      obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq
      exact h c hc
    rw [edgeCycleEncard_def, hempty, Set.encard_empty]
    simp

end KCactusDefs

section BlockLocalization

variable {V : Type*} {G : SimpleGraph V}

private lemma connected_and_not_isCutVertex_of_isCycle_support {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    (G.induce {x | x ∈ c.support}).Connected ∧
      ∀ v : ↑({x | x ∈ c.support} : Set V), ¬(G.induce {x | x ∈ c.support}).IsCutVertex v := by
  have hbi := isVertexConnected_two_iff.mp hc.isVertexConnected_two_toSubgraph
  let S : Set V := {x | x ∈ c.support}
  let f : c.toSubgraph.coe →g G.induce S :=
    { toFun x := ⟨x.1, c.mem_verts_toSubgraph.mp x.2⟩
      map_rel' h := c.toSubgraph.adj_sub h }
  have hfsurj : Function.Surjective f :=
    fun ⟨y, hy⟩ ↦ ⟨⟨y, c.mem_verts_toSubgraph.mpr hy⟩, rfl⟩
  refine ⟨hbi.2.1.map f hfsurj, fun v hvcut ↦ ?_⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hvcut
  obtain ⟨a, b, hav, hbv, -, hall⟩ := hvcut
  let a' : c.toSubgraph.verts := ⟨a.1, c.mem_verts_toSubgraph.mpr a.2⟩
  let b' : c.toSubgraph.verts := ⟨b.1, c.mem_verts_toSubgraph.mpr b.2⟩
  let v' : c.toSubgraph.verts := ⟨v.1, c.mem_verts_toSubgraph.mpr v.2⟩
  have hav' : a' ≠ v' := fun h ↦
    hav (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  have hbv' : b' ≠ v' := fun h ↦
    hbv (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  obtain ⟨q, hq⟩ := (hbi.2.1 a' b').exists_walk_notMem_support_of_not_isCutVertex
    (hbi.2.2 v') hav' hbv'
  have hvmem := hall ((q.map f).copy rfl rfl)
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvmem
  obtain ⟨y, hy, hy_eq⟩ := hvmem
  exact hq ((Subtype.ext (congrArg (Subtype.val : S → V) hy_eq) : y = v') ▸ hy)

private lemma subset_of_isBlock_of_connected_not_isCutVertex {B S : Set V}
    (hB : G.IsBlock B) (hSconn : (G.induce S).Connected)
    (hScut : ∀ v : S, ¬(G.induce S).IsCutVertex v)
    {u v : V} (huB : u ∈ B) (huS : u ∈ S) (hvB : v ∈ B) (hvS : v ∈ S) (huv : u ≠ v) :
    S ⊆ B := by
  classical
  have hconn : (G.induce (B ∪ S)).Connected :=
    G.induce_union_connected hB.connected.preconnected hSconn.preconnected ⟨u, huB, huS⟩
  have hcut : ∀ x : ↑(B ∪ S), ¬(G.induce (B ∪ S)).IsCutVertex x := by
    intro x
    obtain ⟨z, hzB, hzS, hzx⟩ : ∃ z, z ∈ B ∧ z ∈ S ∧ z ≠ x.1 := by
      by_cases hxu : x.1 = u
      · exact ⟨v, hvB, hvS, fun hvx ↦ huv (hxu.symm.trans hvx.symm)⟩
      · exact ⟨u, huB, huS, Ne.symm hxu⟩
    let zU : ↑(B ∪ S) := ⟨z, Or.inl hzB⟩
    have connect (a : ↑(B ∪ S)) (hax : a ≠ x) :
        ∃ p : (G.induce (B ∪ S)).Walk a zU, ∀ y ∈ p.support, y ≠ x := by
      have hax' : a.1 ≠ x.1 := fun h ↦ hax (Subtype.ext h)
      obtain ⟨p, hp⟩ : ∃ p : G.Walk a.1 z, ∀ y ∈ p.support, y ∈ B ∪ S ∧ y ≠ x.1 := by
        rcases a.property with haB | haS
        · obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected
            hB.not_isCutVertex haB hzB hax' hzx
          exact ⟨p, fun y hy ↦ ⟨Or.inl (hp y hy).1, (hp y hy).2⟩⟩
        · obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hSconn hScut haS hzS hax' hzx
          exact ⟨p, fun y hy ↦ ⟨Or.inr (hp y hy).1, (hp y hy).2⟩⟩
      refine ⟨p.induce (B ∪ S) fun y hy ↦ (hp y hy).1, fun y hy hyx ↦ ?_⟩
      rw [Walk.support_induce, List.mem_attachWith] at hy
      exact (hp y hy).2 (congrArg Subtype.val hyx)
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    rintro ⟨a, b, hax, hbx, -, hall⟩
    obtain ⟨p, hp⟩ := connect a hax
    obtain ⟨q, hq⟩ := connect b hbx
    have hvmem := hall (p.append q.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hvmem
    exact hvmem.elim (fun h ↦ hp x h rfl) (fun h ↦ hq x h rfl)
  have hBU : B = B ∪ S := hB.eq_of_subset hconn hcut Set.subset_union_left
  exact hBU ▸ Set.subset_union_right

/-- In a simple graph, the vertex support of every simple cycle lies in a unique block. -/
theorem Walk.IsCycle.existsUnique_isBlock_superset_support {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    ∃! B : Set V, G.IsBlock B ∧ {x | x ∈ c.support} ⊆ B := by
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset
    (connected_and_not_isCutVertex_of_isCycle_support hc).1
    (connected_and_not_isCutVertex_of_isCycle_support hc).2
  refine ⟨B, ⟨hB, hSB⟩, fun C ⟨hC, hSC⟩ ↦ hC.eq_of_inter_nontrivial hB ?_⟩
  exact ⟨u, ⟨hSC c.start_mem_support, hSB c.start_mem_support⟩,
    c.snd, ⟨hSC (c.getVert_mem_support 1), hSB (c.getVert_mem_support 1)⟩,
    (c.adj_snd hc.not_nil).ne⟩

/-- In a simple graph, every unoriented simple cycle has all edges and vertices contained in
a unique block. -/
theorem SimpleCycle.existsUnique_isBlock_mem (γ : SimpleCycle G) :
    ∃! B : Set V, G.IsBlock B ∧ ∀ x ∈ γ.edges, ∀ v ∈ x, v ∈ B := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hiff (B : Set V) :
      (∀ x ∈ (_root_.SimpleGraph.SimpleCycle.ofWalk c hc).edges, ∀ v ∈ x, v ∈ B) ↔
        {x | x ∈ c.support} ⊆ B := by
    constructor
    · intro h v hv
      change v ∈ c.support at hv
      rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil] at hv
      obtain ⟨e, he, hve⟩ := hv
      exact h e he v hve
    · intro h x hx v hvx
      exact h (c.mem_support_of_mem_edges hx hvx)
  simpa only [hiff] using Walk.IsCycle.existsUnique_isBlock_superset_support hc

end BlockLocalization

section InduceEquiv

variable {V : Type*}

/-- Canonical bijection between unoriented simple cycles of `G` whose vertices all lie in `B`
and unoriented simple cycles of `G.induce B`. -/
@[expose]
noncomputable def SimpleCycle.induceEquiv (G : SimpleGraph V) (B : Set V) :
    {γ : SimpleCycle G // ∀ e ∈ γ.edges, ∀ v ∈ e, v ∈ B} ≃ SimpleCycle (G.induce B) :=
  Equiv.symm <| Equiv.ofBijective
    (fun γ' : SimpleCycle (G.induce B) ↦
      ⟨SimpleCycle.mapOfInj (f := (Embedding.induce (G := G) B).toHom)
          (Embedding.induce (G := G) B).injective γ',
        fun e he v hv ↦ by
          rw [SimpleCycle.mem_edges_mapOfInj_iff] at he
          obtain ⟨x, -, rfl⟩ := he
          induction x using Sym2.ind with | _ a b =>
          have hv' : v ∈ s(a.1, b.1) := hv
          rcases Sym2.mem_iff.mp hv' with rfl | rfl
          · exact a.2
          · exact b.2⟩)
    ⟨fun γ₁' γ₂' h ↦ SimpleCycle.mapOfInj_injective (Embedding.induce (G := G) B).injective
      (congrArg Subtype.val h),
     fun ⟨γ, hγ⟩ ↦ by
      obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
      have hSB : {x | x ∈ c.support} ⊆ B := fun v hv ↦ by
        change v ∈ c.support at hv
        rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil] at hv
        obtain ⟨e, he, hve⟩ := hv
        exact hγ e he v hve
      have hcyc : (c.induce B hSB).IsCycle := by
        have hmap : ((c.induce B hSB).map (Embedding.induce B).toHom) = c := Walk.map_induce c hSB
        exact Walk.IsCycle.of_map (f := (Embedding.induce B).toHom) (hmap.symm ▸ hc)
      refine ⟨_root_.SimpleGraph.SimpleCycle.ofWalk (c.induce B hSB) hcyc, Subtype.ext ?_⟩
      apply _root_.SimpleGraph.SimpleCycle.ext
      refine Finset.ext fun e ↦ ?_
      change e ∈ (SimpleCycle.mapOfInj
        (f := (Embedding.induce (G := G) B).toHom)
        (Embedding.induce (G := G) B).injective
        (_root_.SimpleGraph.SimpleCycle.ofWalk (c.induce B hSB) hcyc)).edges ↔
        e ∈ (_root_.SimpleGraph.SimpleCycle.ofWalk c hc).edges
      have hmap : (c.induce B hSB).map (Embedding.induce (G := G) B).toHom = c :=
        Walk.map_induce c hSB
      rw [SimpleCycle.mapOfInj_ofWalk, _root_.SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff,
        _root_.SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff, hmap]
      rfl⟩

@[simp]
theorem SimpleCycle.induceEquiv_symm_apply (G : SimpleGraph V) (B : Set V)
    (γ' : SimpleCycle (G.induce B)) :
    ((SimpleCycle.induceEquiv G B).symm γ' : SimpleCycle G) =
      SimpleCycle.mapOfInj (f := (Embedding.induce (G := G) B).toHom)
        (Embedding.induce (G := G) B).injective γ' :=
  rfl

theorem SimpleCycle.mem_edges_induceEquiv_iff (G : SimpleGraph V) (B : Set V)
    (γ : {γ : SimpleCycle G // ∀ e ∈ γ.edges, ∀ v ∈ e, v ∈ B}) (x : Sym2 B) :
    x ∈ (SimpleCycle.induceEquiv G B γ).edges ↔ Sym2.map Subtype.val x ∈ γ.1.edges := by
  have hsymm : ((SimpleCycle.induceEquiv G B).symm (SimpleCycle.induceEquiv G B γ) :
      SimpleCycle G) = γ.1 :=
    congrArg Subtype.val ((SimpleCycle.induceEquiv G B).symm_apply_apply γ)
  rw [SimpleCycle.induceEquiv_symm_apply] at hsymm
  rw [← hsymm]
  exact (SimpleCycle.map_mem_edges_mapOfInj_iff (Embedding.induce (G := G) B).injective _ x).symm

end InduceEquiv

section BlockLocalization

variable {V : Type*} {G : SimpleGraph V}

/-- For any block `B` of `G` and `u, v : B`, the cycle count of `s(u, v)` in `G.induce B` equals
the cycle count of `s(u.1, v.1)` in `G`. -/
theorem IsBlock.edgeCycleEncard_induce_eq {B : Set V} (hB : G.IsBlock B) (u v : B) :
    edgeCycleEncard (G.induce B) s(u, v) = edgeCycleEncard G s(u.1, v.1) := by
  rw [edgeCycleEncard_def, edgeCycleEncard_def]
  let f : G.induce B →g G := (Embedding.induce (G := G) B).toHom
  have hf : Function.Injective f := (Embedding.induce (G := G) B).injective
  have hsub : ∀ γ : SimpleCycle G, s(u.1, v.1) ∈ γ.edges → ∀ e ∈ γ.edges, ∀ w ∈ e, w ∈ B := by
    intro γ hγ
    obtain ⟨r, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    have he : s(u.1, v.1) ∈ c.edges := hγ
    have huv : u.1 ≠ v.1 := G.ne_of_adj (c.adj_of_mem_edges he)
    obtain ⟨hSconn, hScut⟩ := connected_and_not_isCutVertex_of_isCycle_support hc
    have hSB : {x | x ∈ c.support} ⊆ B :=
      subset_of_isBlock_of_connected_not_isCutVertex hB hSconn hScut u.2
        (c.fst_mem_support_of_mem_edges he) v.2 (c.snd_mem_support_of_mem_edges he) huv
    exact fun e he' w hwe ↦ hSB (c.mem_support_of_mem_edges he' hwe)
  symm
  refine Set.encard_congr
    { toFun γ := ⟨SimpleCycle.induceEquiv G B ⟨γ.1, hsub γ.1 γ.2⟩, by
        rw [mem_edgeCycleSet_iff]
        have hmem : Sym2.map f s(u, v) ∈
            (SimpleCycle.mapOfInj hf (SimpleCycle.induceEquiv G B ⟨γ.1, hsub γ.1 γ.2⟩)).edges := by
          have hsymm : ((SimpleCycle.induceEquiv G B).symm
              (SimpleCycle.induceEquiv G B ⟨γ.1, hsub γ.1 γ.2⟩) : SimpleCycle G) = γ.1 :=
            congrArg Subtype.val ((SimpleCycle.induceEquiv G B).symm_apply_apply _)
          change s(u.1, v.1) ∈ ((SimpleCycle.induceEquiv G B).symm
            (SimpleCycle.induceEquiv G B ⟨γ.1, hsub γ.1 γ.2⟩) : SimpleCycle G).edges
          rw [hsymm]
          exact γ.2
        exact (SimpleCycle.map_mem_edges_mapOfInj_iff hf _ _).mp hmem⟩
      invFun γ' := ⟨SimpleCycle.mapOfInj hf γ'.1, by
        rw [mem_edgeCycleSet_iff]
        change Sym2.map f s(u, v) ∈ (SimpleCycle.mapOfInj hf γ'.1).edges
        exact (SimpleCycle.map_mem_edges_mapOfInj_iff hf _ _).mpr γ'.2⟩
      left_inv γ := Subtype.ext <| by
        have hsymm := congrArg Subtype.val
          ((SimpleCycle.induceEquiv G B).symm_apply_apply ⟨γ.1, hsub γ.1 γ.2⟩)
        rw [SimpleCycle.induceEquiv_symm_apply] at hsymm
        exact hsymm
      right_inv γ' := Subtype.ext <| by
        have hsub' : ∀ e ∈ (SimpleCycle.mapOfInj hf γ'.1).edges, ∀ w ∈ e, w ∈ B := by
          intro e he w hw
          rw [SimpleCycle.mem_edges_mapOfInj_iff] at he
          obtain ⟨x, -, rfl⟩ := he
          induction x using Sym2.ind with | _ a b =>
          have hw' : w ∈ s(a.1, b.1) := hw
          rcases Sym2.mem_iff.mp hw' with rfl | rfl
          · exact a.2
          · exact b.2
        have h1 : (⟨SimpleCycle.mapOfInj hf γ'.1, hsub'⟩ :
            {γ : SimpleCycle G // ∀ e ∈ γ.edges, ∀ w ∈ e, w ∈ B}) =
            (SimpleCycle.induceEquiv G B).symm γ' :=
          Subtype.ext rfl
        exact (congrArg (SimpleCycle.induceEquiv G B) h1).trans
          ((SimpleCycle.induceEquiv G B).apply_symm_apply γ') }

/-- Every block of a `k`-cactus induces a `k`-cactus. -/
theorem IsKCactus.induce_of_isBlock {k : ℕ} (hG : IsKCactus G k) {B : Set V} (hB : G.IsBlock B) :
    IsKCactus (G.induce B) k := by
  refine ⟨hB.connected, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  rw [IsBlock.edgeCycleEncard_induce_eq hB u v]
  exact hG.edgeCycleEncard_le (by simpa using he)

/-- A simple graph is a `k`-cactus if and only if it is connected and every block induces a
`k`-cactus. -/
theorem isKCactus_iff_forall_isBlock (G : SimpleGraph V) (k : ℕ) :
    IsKCactus G k ↔ G.Connected ∧ ∀ B : Set V, G.IsBlock B → IsKCactus (G.induce B) k := by
  refine ⟨fun h ↦ ⟨h.connected, fun _ hB ↦ h.induce_of_isBlock hB⟩, fun ⟨hconn, hblocks⟩ ↦ ?_⟩
  refine ⟨hconn, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ u v =>
  have hadj : G.Adj u v := by simpa using he
  obtain ⟨B, hB, huv⟩ := hadj.exists_isBlock_superset_pair
  let u' : B := ⟨u, huv (by simp)⟩
  let v' : B := ⟨v, huv (by simp)⟩
  rw [← IsBlock.edgeCycleEncard_induce_eq hB u' v']
  exact (hblocks B hB).edgeCycleEncard_le (by simpa using hadj)

end BlockLocalization

section CactusIdentification

variable {V : Type*} {G : SimpleGraph V}

private lemma subsingleton_simpleCycle_cycleGraph {i : ℕ} (hi : 3 ≤ i) :
    Subsingleton (SimpleCycle (cycleGraph i)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
  have hmem_all : ∀ (γ : SimpleCycle (cycleGraph (m + 3))) {a b : Fin (m + 3)},
      (cycleGraph (m + 3)).Adj a b → s(a, b) ∈ γ.edges := by
    intro γ a b hab
    have step : ∀ ⦃x w : Fin (m + 3)⦄, (∃ e ∈ γ.edges, x ∈ e) →
        (cycleGraph (m + 3)).Adj x w → s(x, w) ∈ γ.edges := by
      intro x w hx hadj
      have hne : x + 1 ≠ x - 1 := fun heq ↦ by
        have h1 : x + (1 + 1) = x + 0 :=
          (add_assoc _ _ _).symm.trans (by rw [heq, sub_add_cancel, add_zero])
        have h2 := congrArg Fin.val (add_left_cancel h1)
        rw [Fin.val_add, Fin.val_one, Fin.val_zero,
          Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 3)] at h2
        omega
      have hne_pair : s(x, x + 1) ≠ s(x, x - 1) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact hne h2
        · exact hne (h2.trans h1)
      have hsub : γ.edges.filter (fun e ↦ x ∈ e) ⊆ {s(x, x + 1), s(x, x - 1)} := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp he.2
        have hxy : (cycleGraph (m + 3)).Adj x y := by simpa using γ.edges_subset_edgeSet he.1
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | hxy'
        · exact Or.inl rfl
        · exact Or.inr (by rw [hxy', add_sub_cancel_right])
      have heq : γ.edges.filter (fun e ↦ x ∈ e) = {s(x, x + 1), s(x, x - 1)} :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [γ.card_edges_incident_of_mem hx, Finset.card_pair hne_pair])
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hxw
      · exact (Finset.mem_filter.mp (heq ▸ by simp : s(x, x + 1) ∈ γ.edges.filter (x ∈ ·))).1
      · have hw : w = x - 1 := by rw [hxw, add_sub_cancel_right]
        rw [hw]
        exact (Finset.mem_filter.mp (heq ▸ by simp : s(x, x - 1) ∈ γ.edges.filter (x ∈ ·))).1
    obtain ⟨e₀, he₀⟩ : γ.edges.Nonempty := Finset.card_pos.mp
      (by rw [← _root_.SimpleGraph.SimpleCycle.length_def]; have := γ.three_le_length; omega)
    induction e₀ using Sym2.ind with | _ x₀ _ =>
    obtain ⟨p⟩ := (connected_cycleGraph_add_one (n := m + 2)).preconnected x₀ a
    have hreach : ∀ {u v : Fin (m + 3)}, (cycleGraph (m + 3)).Walk u v →
        (∃ e ∈ γ.edges, u ∈ e) → ∃ e ∈ γ.edges, v ∈ e := by
      intro _ _ q hu
      induction q with
      | nil => exact hu
      | cons hadj _ ih => exact ih ⟨_, step hu hadj, Sym2.mem_mk_right _ _⟩
    exact step (hreach p ⟨_, he₀, Sym2.mem_mk_left _ _⟩) hab
  refine ⟨fun γ₁ γ₂ ↦ _root_.SimpleGraph.SimpleCycle.ext (Finset.ext fun e ↦ ?_)⟩
  induction e using Sym2.ind with | _ a b =>
  exact ⟨fun h ↦ hmem_all γ₂ (by simpa using γ₁.edges_subset_edgeSet h),
    fun h ↦ hmem_all γ₁ (by simpa using γ₂.edges_subset_edgeSet h)⟩

private lemma earStart_exists_cycle {V : Type*} {G : SimpleGraph V} {I : G.Subgraph}
    (s : G.EarStart I) (hs : s.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.toSubgraph = I := by
  cases s with
  | vertex _ => simp at hs
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

private lemma isKCactus_one_of_isCactus (hG : G.IsCactus) : IsKCactus G 1 := by
  refine ⟨hG.1, fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ a b =>
  have hadj : G.Adj a b := by simpa using he
  obtain ⟨B, hB, hab⟩ := hadj.exists_isBlock_superset_pair
  have ha : a ∈ B := hab (Set.mem_insert a _)
  have hb : b ∈ B := hab (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rw [← IsBlock.edgeCycleEncard_induce_eq hB ⟨a, ha⟩ ⟨b, hb⟩]
  have hnt : ¬ B.Subsingleton := fun hsub ↦ hadj.ne (hsub ha hb)
  rcases hG.2 B hB with hsub | hE | hC
  · exact absurd hsub hnt
  · obtain ⟨-, ⟨φ⟩⟩ := isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hE
    rw [← Iso.edgeCycleEncard_eq φ, edgeCycleEncard_def]
    have hempty : edgeCycleSet (completeGraph (Fin 2))
        (Sym2.map φ s(⟨a, ha⟩, ⟨b, hb⟩)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun γ _ ↦ ?_
      obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq
      exact (IsAcyclic.of_card_le_two (V := Fin 2) (by simp)) c hc
    rw [hempty, Set.encard_empty]
    exact bot_le
  · obtain ⟨-, i, hi, ⟨φ⟩⟩ := isCycleBlock_iff.mp hC
    rw [← Iso.edgeCycleEncard_eq φ, edgeCycleEncard_def, Nat.cast_one,
      Set.encard_le_one_iff_subsingleton]
    have _ : Subsingleton (SimpleCycle (cycleGraph i)) := subsingleton_simpleCycle_cycleGraph hi
    intro γ₁ _ γ₂ _
    exact Subsingleton.elim γ₁ γ₂

private lemma isCactus_of_isKCactus_one [Finite V] (hG : IsKCactus G 1) : G.IsCactus := by
  classical
  refine ⟨hG.connected, fun B hB ↦ ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · have hnt : B.Nontrivial := Set.not_subsingleton_iff.mp hsub
    by_cases h2 : B.ncard = 2
    · exact Or.inr (Or.inl ⟨hB, h2⟩)
    · have hB_one_lt : 1 < B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hnt
      have hB3 : 3 ≤ B.ncard := by omega
      let H := G.induce B
      have hvc : H.IsVertexConnected 2 := by
        apply hB.isVertexConnected_two
        calc (3 : ℕ∞) ≤ (B.ncard : ℕ∞) := Nat.cast_le.mpr hB3
          _ = B.encard := Set.Finite.cast_ncard_eq (Set.toFinite B)
      have hH1 : IsKCactus H 1 := hG.induce_of_isBlock hB
      obtain ⟨d, hd⟩ := H.isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hvc
      obtain ⟨u, c, hc, hctop⟩ := earStart_exists_cycle d.start hd.start_isCycle
      have hd0 : d.length = 0 := by
        by_contra hlen
        have hpos : 0 < d.length := Nat.pos_of_ne_zero hlen
        let j : Fin d.length := ⟨0, hpos⟩
        have hinit_eq : c.toSubgraph = d.subgraphAfter j.castSucc := by
          have hj0 : j.castSucc = 0 := Fin.ext rfl
          rw [hj0, hctop]
        have hne_edges : (d.earAt j).toWalk.2.2.edges ≠ [] := fun hnil ↦ by
          have h0 : (d.earAt j).toWalk.2.2.edges.length = 0 := by simp [hnil]
          rw [Walk.length_edges] at h0
          exact (d.earAt j).length_pos.ne' h0
        obtain ⟨f₀, hf₀⟩ := List.exists_mem_of_ne_nil _ hne_edges
        induction f₀ using Sym2.ind with | _ x y =>
        have hfnot : s(x, y) ∉ (d.subgraphAfter j.castSucc).edgeSet :=
          (d.earAt j).edges_notMem_edgeSet hf₀
        have hadj_adj : (d.earAt j).adjoin.Adj x y := by
          rw [← Subgraph.mem_edgeSet, (d.earAt j).edgeSet_adjoin,
            (d.earAt j).toSubgraph_eq_toWalk]
          exact Or.inr ((Walk.mem_edges_toSubgraph _).mpr hf₀)
        have hadj_vc : (d.earAt j).adjoin.coe.IsVertexConnected 2 := by
          have hvc' := hd.isVertexConnected_two_subgraphAfter j.succ
          rw [d.subgraphAfter_succ j] at hvc'
          exact hvc'
        have hce : s(u, c.snd) ∈ c.edges := Walk.mk_start_snd_mem_edges hc.not_nil
        have hKadj : (d.subgraphAfter j.castSucc).Adj u c.snd := by
          rw [← hinit_eq, Walk.adj_toSubgraph_iff_mem_edges]
          exact hce
        have hAadj : (d.earAt j).adjoin.Adj u c.snd := (d.earAt j).le_adjoin.2 hKadj
        let e' : Sym2 (d.earAt j).adjoin.verts :=
          s(⟨u, (d.earAt j).adjoin.edge_vert hAadj⟩,
            ⟨c.snd, (d.earAt j).adjoin.edge_vert hAadj.symm⟩)
        let f' : Sym2 (d.earAt j).adjoin.verts :=
          s(⟨x, (d.earAt j).adjoin.edge_vert hadj_adj⟩,
            ⟨y, (d.earAt j).adjoin.edge_vert hadj_adj.symm⟩)
        obtain ⟨c₂, hc₂, hec₂, hfc₂⟩ := hadj_vc.exists_isCycle_mem_edges_mem_edges
          (v := ⟨u, (d.earAt j).adjoin.edge_vert hAadj⟩) (e := e') (f := f')
          hAadj hadj_adj (Sym2.mem_mk_left _ _)
        let γ₁ : SimpleCycle H := _root_.SimpleGraph.SimpleCycle.ofWalk c hc
        have hinj : Function.Injective (d.earAt j).adjoin.hom := Subtype.val_injective
        let γ₂ : SimpleCycle H :=
          SimpleCycle.mapOfInj (f := (d.earAt j).adjoin.hom) hinj
            (_root_.SimpleGraph.SimpleCycle.ofWalk c₂ hc₂)
        have hγ₁ : s(u, c.snd) ∈ γ₁.edges := hce
        have hγ₂ : s(u, c.snd) ∈ γ₂.edges := by
          dsimp only [γ₂]
          rw [SimpleCycle.mem_edges_mapOfInj_iff]
          exact ⟨e', (_root_.SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ _).mpr hec₂, rfl⟩
        have hfγ₂ : s(x, y) ∈ γ₂.edges := by
          dsimp only [γ₂]
          rw [SimpleCycle.mem_edges_mapOfInj_iff]
          exact ⟨f', (_root_.SimpleGraph.SimpleCycle.mem_edges_ofWalk_iff c₂ hc₂ _).mpr hfc₂, rfl⟩
        have hfγ₁ : s(x, y) ∉ γ₁.edges := fun hm ↦
          hfnot (hinit_eq ▸ (Walk.adj_toSubgraph_iff_mem_edges).mpr hm)
        have hne_γ : γ₁ ≠ γ₂ := fun h ↦ hfγ₁ (h ▸ hfγ₂)
        have hle := hH1.edgeCycleEncard_le (e := s(u, c.snd)) (c.edges_subset_edgeSet hce)
        rw [edgeCycleEncard_def, Nat.cast_one, Set.encard_le_one_iff_subsingleton] at hle
        exact hne_γ (hle hγ₁ hγ₂)
      have htop : c.toSubgraph = ⊤ := by
        have h0 : Fin.last d.length = 0 := Fin.ext (by simp [hd0])
        calc c.toSubgraph = d.subgraphAfter 0 := hctop
          _ = d.subgraphAfter (Fin.last d.length) := by rw [h0]
          _ = ⊤ := d.subgraphAfter_last
      have hlen3 : 3 ≤ c.length := hc.three_le_length
      have : NeZero c.length := ⟨by omega⟩
      have h1val : (1 : Fin c.length).val = 1 := by
        rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
      have hsup_eq : ({x : B | x ∈ c.support} : Set B) = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hx : x ∈ c.toSubgraph.verts := by rw [htop]; simp
        simpa using hx
      have hmem (z : B) : z ∈ c.support ↔ z ∈ c.support.tail := by
        rw [← Walk.cons_tail_support c, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hzu ↦ hzu ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
      have hlen_tail : c.support.tail.length = c.length := by
        have := c.length_support
        rw [← Walk.cons_tail_support c, List.length_cons] at this
        omega
      have hB_card : Nat.card B = c.length := by
        have hfin :
            ({x : B | x ∈ c.support.tail} : Set B) = (c.support.tail.toFinset : Set B) := by
          ext z; simp
        have hset : (Set.univ : Set B) = (c.support.tail.toFinset : Set B) := by
          rw [← hsup_eq, ← hfin]
          ext z; exact hmem z
        rw [← Set.ncard_univ, hset, Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hc.support_nodup, hlen_tail]
      let _ : Fintype B := Fintype.ofFinite B
      let g : Fin c.length → B := fun k ↦ c.getVert k.1
      have hginj : Function.Injective g := fun i j hij ↦
        Fin.ext (hc.getVert_injOn' (Set.mem_ofPred.mpr (Nat.le_sub_one_of_lt i.isLt))
          (Set.mem_ofPred.mpr (Nat.le_sub_one_of_lt j.isLt)) hij)
      let eqv : Fin c.length ≃ B :=
        Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨hginj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hB_card]⟩)
      have hiso : H ≃g cycleGraph c.length := by
        refine ⟨eqv.symm, ?_⟩
        have hadj_g (i j : Fin c.length) :
            (cycleGraph c.length).Adj i j ↔ H.Adj (g i) (g j) := by
          have key (k : Fin c.length) : H.Adj (g k) (g (k + 1)) := by
            by_cases hk : k.1 + 1 < c.length
            · have hval : (k + 1).1 = k.1 + 1 := by
                rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk]
              simpa [g, hval] using c.adj_getVert_succ k.isLt
            · have hlast : k.1 + 1 = c.length := by omega
              have hval : (k + 1).1 = 0 := by
                rw [Fin.val_add, h1val, hlast, Nat.mod_self]
              have hk_last : k.1 = c.length - 1 := by omega
              simpa [g, hval, hk_last] using c.adj_penultimate hc.not_nil
          constructor
          · intro hij
            rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | hi
            · exact key i
            · exact (hi ▸ key j).symm
          · intro hadj
            have hedge : s(g i, g j) ∈ c.edges := by
              rw [← Walk.adj_toSubgraph_iff_mem_edges, htop]
              exact hadj
            obtain ⟨k, hk_lt, hk_eq⟩ := c.mk_mem_edges_iff_exists.mp hedge
            have hi_or : (g i = c.getVert k ∧ g j = c.getVert (k + 1)) ∨
                (g i = c.getVert (k + 1) ∧ g j = c.getVert k) := by
              simpa [Sym2.eq_iff] using hk_eq.symm
            let k₀ : Fin c.length := ⟨k, hk_lt⟩
            have hk1 : (k₀ + 1 : Fin c.length).1 =
                if k + 1 < c.length then k + 1 else 0 := by
              split_ifs with hlt
              · rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
              · have : k + 1 = c.length := by omega
                rw [Fin.val_add, h1val, this, Nat.mod_self]
            have hk_succ : c.getVert (k + 1) = g (k₀ + 1) := by
              simp only [g, hk1]
              split_ifs with hlt
              · rfl
              · have : k + 1 = c.length := by omega
                rw [this, Walk.getVert_length]
                exact c.getVert_zero.symm
            rcases hi_or with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
            · have hi' : i = k₀ := hginj hi_eq
              have hj' : j = k₀ + 1 := hginj (hj_eq.trans hk_succ)
              subst hi' hj'
              exact TauCeti.cycleGraph_adj_add_one hlen3 k₀
            · have hi' : i = k₀ + 1 := hginj (hi_eq.trans hk_succ)
              have hj' : j = k₀ := hginj hj_eq
              subst hi' hj'
              exact (TauCeti.cycleGraph_adj_add_one hlen3 k₀).symm
        intro x y
        have hxy := hadj_g (eqv.symm x) (eqv.symm y)
        have hgx : g (eqv.symm x) = x := eqv.apply_symm_apply x
        have hgy : g (eqv.symm y) = y := eqv.apply_symm_apply y
        rwa [hgx, hgy] at hxy
      exact Or.inr (Or.inr ⟨hB, c.length, hlen3, ⟨hiso⟩⟩)

/-- A finite simple graph is a `1`-cactus if and only if it is a cactus graph. -/
theorem isKCactus_one_iff_isCactus [Finite V] : IsKCactus G 1 ↔ G.IsCactus :=
  ⟨isCactus_of_isKCactus_one, isKCactus_one_of_isCactus⟩

end CactusIdentification

section CoalescencePreservation

private def coalesceLeftIsoOfSubsingleton {V₁ V₂ : Type*} [Subsingleton V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    G₁ ≃g coalesce G₁ v₁ G₂ v₂ where
  toFun := Sum.inl
  invFun := Sum.elim id fun w ↦ absurd (Subsingleton.elim w.1 v₂) w.2
  left_inv _ := rfl
  right_inv a := by
    rcases a with x | w
    · rfl
    · exact absurd (Subsingleton.elim w.1 v₂) w.2
  map_rel_iff' := Iff.rfl

private noncomputable def coalesceRightIsoOfSubsingleton {V₁ V₂ : Type*} [Subsingleton V₁]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) :
    G₂ ≃g coalesce G₁ v₁ G₂ v₂ where
  toFun := coalesceRightEmb G₁ v₁ G₂ v₂
  invFun := Sum.elim (fun _ ↦ v₂) Subtype.val
  left_inv w := by
    by_cases hw : w = v₂
    · subst hw; simp
    · simp [hw]
  right_inv a := by
    rcases a with x | w
    · simp [Subsingleton.elim x v₁]
    · simp [w.2]
  map_rel_iff' := (coalesceRightEmb G₁ v₁ G₂ v₂).map_rel_iff

private def coalesceInlInduceIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (v₁ : V₁)
    (G₂ : SimpleGraph V₂) (v₂ : V₂) (B : Set V₁) :
    G₁.induce B ≃g (coalesce G₁ v₁ G₂ v₂).induce (Sum.inl '' B) where
  toFun x := ⟨Sum.inl x.1, mem_image_of_mem _ x.2⟩
  invFun y := match hy : y.1 with
    | Sum.inl x => ⟨x, by have h := y.2; rw [hy] at h; simpa using h⟩
    | Sum.inr _ => False.elim (by have h := y.2; rw [hy] at h; simp at h)
  left_inv _ := rfl
  right_inv y := by rcases y with ⟨x | w, hy⟩ <;> [rfl; simp at hy]
  map_rel_iff' := Iff.rfl

private noncomputable def coalesceRightInduceIso {V₁ V₂ : Type*} [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) (B' : Set V₂) :
    G₂.induce B' ≃g
      (coalesce G₁ v₁ G₂ v₂).induce (coalesceRightEmb G₁ v₁ G₂ v₂ '' B') where
  toFun x := ⟨coalesceRightEmb G₁ v₁ G₂ v₂ x.1, mem_image_of_mem _ x.2⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := Subtype.ext ((coalesceRightEmb G₁ v₁ G₂ v₂).injective
    (Classical.choose_spec (mem_image_of_mem (coalesceRightEmb G₁ v₁ G₂ v₂) x.2)).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_rel_iff' :=
    (coalesceRightEmb G₁ v₁ G₂ v₂).map_rel_iff

/-- Pointed coalescence preserves and reflects the `k`-cactus property on finite graphs. -/
theorem isKCactus_coalesce_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (v₁ : V₁) (G₂ : SimpleGraph V₂) (v₂ : V₂) (k : ℕ) :
    IsKCactus (coalesce G₁ v₁ G₂ v₂) k ↔ IsKCactus G₁ k ∧ IsKCactus G₂ k := by
  classical
  have _ : Nonempty V₁ := ⟨v₁⟩
  have _ : Nonempty V₂ := ⟨v₂⟩
  by_cases h₁ : Subsingleton V₁
  · have hiso := coalesceRightIsoOfSubsingleton G₁ v₁ G₂ v₂
    have hG₁ : IsKCactus G₁ k := (isKCactus_zero_iff_isTree.mpr IsTree.of_subsingleton).mono
      (Nat.zero_le k)
    rw [← Iso.isKCactus_iff hiso k]
    exact (and_iff_right hG₁).symm
  · by_cases h₂ : Subsingleton V₂
    · have hiso := coalesceLeftIsoOfSubsingleton G₁ v₁ G₂ v₂
      have hG₂ : IsKCactus G₂ k := (isKCactus_zero_iff_isTree.mpr IsTree.of_subsingleton).mono
        (Nat.zero_le k)
      rw [← Iso.isKCactus_iff hiso k]
      exact (and_iff_left hG₂).symm
    · have _ : Nontrivial V₁ := not_subsingleton_iff_nontrivial.mp h₁
      have _ : Nontrivial V₂ := not_subsingleton_iff_nontrivial.mp h₂
      let _ : Fintype V₁ := Fintype.ofFinite V₁
      let _ : Fintype V₂ := Fintype.ofFinite V₂
      have _ : Finite (V₁ ⊕ {w : V₂ // w ≠ v₂}) := Fintype.finite inferInstance
      rw [isKCactus_iff_forall_isBlock, isKCactus_iff_forall_isBlock, isKCactus_iff_forall_isBlock,
        connected_coalesce_iff]
      refine ⟨fun ⟨⟨hconn₁, hconn₂⟩, hblocks⟩ ↦
          ⟨⟨hconn₁, fun B hB ↦ ?_⟩, ⟨hconn₂, fun B' hB' ↦ ?_⟩⟩,
        fun ⟨⟨hconn₁, hb₁⟩, ⟨hconn₂, hb₂⟩⟩ ↦ ⟨⟨hconn₁, hconn₂⟩, fun C hC ↦ ?_⟩⟩
      · have hC : (coalesce G₁ v₁ G₂ v₂).IsBlock (Sum.inl '' B) :=
          (isBlock_coalesce_iff hconn₁ v₁ hconn₂ v₂).mpr (Or.inl ⟨B, hB, rfl⟩)
        exact (Iso.isKCactus_iff (coalesceInlInduceIso G₁ v₁ G₂ v₂ B) k).mp (hblocks _ hC)
      · have hC : (coalesce G₁ v₁ G₂ v₂).IsBlock
            (coalesceRightEmb G₁ v₁ G₂ v₂ '' B') :=
          (isBlock_coalesce_iff hconn₁ v₁ hconn₂ v₂).mpr (Or.inr ⟨B', hB', rfl⟩)
        exact (Iso.isKCactus_iff (coalesceRightInduceIso G₁ v₁ G₂ v₂ B') k).mp (hblocks _ hC)
      · rcases (isBlock_coalesce_iff hconn₁ v₁ hconn₂ v₂).mp hC with
          ⟨B, hB, rfl⟩ | ⟨B', hB', rfl⟩
        · exact (Iso.isKCactus_iff (coalesceInlInduceIso G₁ v₁ G₂ v₂ B) k).mpr (hb₁ B hB)
        · exact (Iso.isKCactus_iff (coalesceRightInduceIso G₁ v₁ G₂ v₂ B') k).mpr (hb₂ B' hB')

universe u

/-- Ordered coalescence of finite nonempty graphs is a `k`-cactus iff every component is a
`k`-cactus. -/
theorem IsOrderedCoalescence.isKCactus_iff :
    ∀ {gs : List (Σ V : Type u, SimpleGraph V)} {W : Type u} {G : SimpleGraph W},
      IsOrderedCoalescence gs W G →
      (∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) →
      ∀ k : ℕ, IsKCactus G k ↔ ∀ g ∈ gs, IsKCactus g.2 k
  | _, _, _, .singleton G₁ ⟨e⟩, _, k => by
      rw [Iso.isKCactus_iff e.symm k]
      simp
  | _, _, _, .snoc _ Gₜ hK u vₜ ⟨e⟩, hfin, k => by
      have ih := IsOrderedCoalescence.isKCactus_iff hK
        (fun g hg ↦ hfin g (List.mem_append_left _ hg)) k
      obtain ⟨hfinK, _⟩ := hK.finite_and_nonempty (fun g hg ↦ hfin g (List.mem_append_left _ hg))
      obtain ⟨hfinₜ, _⟩ := hfin ⟨_, Gₜ⟩ (by simp)
      have _ : Finite _ := hfinK
      have _ : Finite _ := hfinₜ
      rw [← Iso.isKCactus_iff e k, isKCactus_coalesce_iff, ih]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨fun ⟨h₁, h₂⟩ g hg ↦ hg.elim (h₁ g) (fun h ↦ h ▸ h₂),
        fun h ↦ ⟨fun g hg ↦ h g (Or.inl hg), h _ (Or.inr rfl)⟩⟩

/-- Any coalescence of finite nonempty graphs is a `k`-cactus iff every component is a
`k`-cactus. -/
theorem IsCoalescence.isKCactus_iff {gs : List (Σ V : Type u, SimpleGraph V)}
    {W : Type u} {G : SimpleGraph W}
    (hfin : ∀ g ∈ gs, Finite g.1 ∧ Nonempty g.1) (h : IsCoalescence gs G) (k : ℕ) :
    IsKCactus G k ↔ ∀ g ∈ gs, IsKCactus g.2 k := by
  obtain ⟨gs', hperm, hord⟩ := h
  rw [hord.isKCactus_iff (fun g hg ↦ hfin g (hperm.mem_iff.mp hg)) k]
  exact ⟨fun h g hg ↦ h g (hperm.mem_iff.mpr hg), fun h g hg ↦ h g (hperm.mem_iff.mp hg)⟩

end CoalescencePreservation

section ConcreteWitnesses

variable {V : Type*} {G : SimpleGraph V}

/-- Every tree is a `k`-cactus for every `k : ℕ`. -/
theorem IsTree.isKCactus (h : G.IsTree) (k : ℕ) : IsKCactus G k :=
  (isKCactus_zero_iff_isTree.mpr h).mono (Nat.zero_le k)

/-- Every finite cactus graph is a `1`-cactus. -/
theorem IsCactus.isKCactus_one [Finite V] (h : G.IsCactus) : IsKCactus G 1 :=
  isKCactus_one_iff_isCactus.mpr h

/-- Every finite cactus graph is a `k`-cactus for every `k ≥ 1`. -/
theorem IsCactus.isKCactus [Finite V] (h : G.IsCactus) {k : ℕ} (hk : 1 ≤ k) : IsKCactus G k :=
  (IsCactus.isKCactus_one h).mono hk

/-- Every cycle graph `cycleGraph n` (`n ≥ 3`) is a nice `1`-cactus. -/
theorem isNiceKCactus_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsNiceKCactus (cycleGraph n) 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hcak : IsKCactus (cycleGraph (m + 3)) 1 := IsCactus.isKCactus_one (isCactus_cycleGraph hn)
  have hadj : (cycleGraph (m + 3)).Adj 0 1 := by
    simpa using TauCeti.cycleGraph_adj_add_one hn 0
  have hedge : s((0 : Fin (m + 3)), 1) ∈ (cycleGraph (m + 3)).edgeSet := hadj
  have hcyc : s((0 : Fin (m + 3)), 1) ∈ (cycleGraph.cycle m).edges := by
    have hlt : m + 2 < (cycleGraph.cycle m).length := by simp
    have hget := Walk.toSubgraph_adj_getVert (cycleGraph.cycle m) hlt
    rw [Walk.adj_toSubgraph_iff_mem_edges] at hget
    have hv1 : (cycleGraph.cycle m).getVert (m + 2) = 1 := by
      rw [cycleGraph.getVert_cycle (by omega)]
      ext
      simp [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
    have hv0 : (cycleGraph.cycle m).getVert (m + 2 + 1) = 0 := by
      rw [cycleGraph.getVert_cycle (by omega)]
      ext
      simp
    rw [hv1, hv0, Sym2.eq_swap] at hget
    exact hget
  refine ⟨hcak, s(0, 1), hedge, le_antisymm (hcak.edgeCycleEncard_le hedge) ?_⟩
  rw [edgeCycleEncard_def, Nat.cast_one, Order.one_le_iff_pos, Set.encard_pos]
  exact ⟨_root_.SimpleGraph.SimpleCycle.ofWalk (cycleGraph.cycle m) cycleGraph.isCycle_cycle, hcyc⟩

/-- `completeGraph (Fin 2)` (`K_2`) is a `k`-cactus for every `k : ℕ`. -/
theorem isKCactus_completeGraph_two (k : ℕ) : IsKCactus (completeGraph (Fin 2)) k :=
  IsTree.isKCactus (⟨connected_top, IsAcyclic.of_card_le_two (by simp)⟩ :
    (completeGraph (Fin 2)).IsTree) k

private def k4Walk₁ : (completeGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 4)) (by decide)
    (Walk.cons (v := (2 : Fin 4)) (by decide)
      (Walk.cons (v := (0 : Fin 4)) (by decide) Walk.nil))

private def k4Walk₂ : (completeGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 4)) (by decide)
    (Walk.cons (v := (3 : Fin 4)) (by decide)
      (Walk.cons (v := (0 : Fin 4)) (by decide) Walk.nil))

private def k4Walk₃ : (completeGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 4)) (by decide)
    (Walk.cons (v := (2 : Fin 4)) (by decide)
      (Walk.cons (v := (3 : Fin 4)) (by decide)
        (Walk.cons (v := (0 : Fin 4)) (by decide) Walk.nil)))

private def k4Walk₄ : (completeGraph (Fin 4)).Walk 0 0 :=
  Walk.cons (v := (1 : Fin 4)) (by decide)
    (Walk.cons (v := (3 : Fin 4)) (by decide)
      (Walk.cons (v := (2 : Fin 4)) (by decide)
        (Walk.cons (v := (0 : Fin 4)) (by decide) Walk.nil)))

private lemma isCycle_k4Walks :
    k4Walk₁.IsCycle ∧ k4Walk₂.IsCycle ∧ k4Walk₃.IsCycle ∧ k4Walk₄.IsCycle := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private lemma k4_zero_one_mem_edges (γ : SimpleCycle (completeGraph (Fin 4)))
    (hγ : γ ∈ edgeCycleSet (completeGraph (Fin 4)) s(0, 1)) :
    γ = _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₁ isCycle_k4Walks.1 ∨
      γ = _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₂ isCycle_k4Walks.2.1 ∨
      γ = _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₃ isCycle_k4Walks.2.2.1 ∨
      γ = _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₄ isCycle_k4Walks.2.2.2 := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have h0c : (0 : Fin 4) ∈ c.support := c.fst_mem_support_of_mem_edges hγ
  let c₁ := c.rotate 0 h0c
  have hc₁ : c₁.IsCycle := hc.rotate h0c
  have he₁ : s(0, 1) ∈ c₁.edges := (c.rotate_edges 0 h0c).mem_iff.mpr hγ
  have hdrop : c₁.dropLast.IsPath :=
    (Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc₁).1
  have hdir : (1 : Fin 4) = c₁.snd ∨ (1 : Fin 4) = c₁.penultimate :=
    hdrop.eq_snd_or_eq_penultimate_of_start_mem_edges he₁
  suffices key : ∀ (c₂ : (completeGraph (Fin 4)).Walk 0 0) (hc₂ : c₂.IsCycle),
      c₂.snd = 1 →
      _root_.SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ =
          _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₁ isCycle_k4Walks.1 ∨
        _root_.SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ =
          _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₂ isCycle_k4Walks.2.1 ∨
        _root_.SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ =
          _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₃ isCycle_k4Walks.2.2.1 ∨
        _root_.SimpleGraph.SimpleCycle.ofWalk c₂ hc₂ =
          _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₄ isCycle_k4Walks.2.2.2 by
    rcases hdir with hsnd | hpen
    · rw [← _root_.SimpleGraph.SimpleCycle.ofWalk_rotate c hc h0c]
      exact key c₁ hc₁ hsnd.symm
    · have hrev : _root_.SimpleGraph.SimpleCycle.ofWalk c₁.reverse hc₁.reverse =
          _root_.SimpleGraph.SimpleCycle.ofWalk c hc := by
        rw [_root_.SimpleGraph.SimpleCycle.ofWalk_reverse c₁ hc₁,
          _root_.SimpleGraph.SimpleCycle.ofWalk_rotate]
      rw [← hrev]
      exact key c₁.reverse hc₁.reverse (by simpa using hpen.symm)
  intro c₂ hc₂ hsnd
  cases c₂ with
  | nil => exact (hc₂.ne_nil rfl).elim
  | @cons _ z _ h₀ q =>
    have hz : z = 1 := by simpa using hsnd
    subst hz
    rcases (Walk.cons_isCycle_iff q h₀).mp hc₂ with ⟨hq, hnot⟩
    cases q with
    | @cons _ x _ h₁ₓ q₁ =>
      have hq₁ : q₁.IsPath := hq.of_cons
      have h1q₁ : (1 : Fin 4) ∉ q₁.support := (Walk.cons_isPath_iff h₁ₓ q₁).mp hq |>.2
      obtain rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by fin_cases x <;> simp
      · cases q₁ with
        | nil => exact absurd (by simp : s((0 : Fin 4), 1) ∈ (Walk.cons h₁ₓ Walk.nil).edges) hnot
        | cons _ _ => simp at hq₁
      · exact absurd rfl h₁ₓ
      · cases q₁ with
        | @cons _ y _ h₂ᵧ q₂ =>
          have hq₂ : q₂.IsPath := hq₁.of_cons
          have h2q₂ : (2 : Fin 4) ∉ q₂.support := (Walk.cons_isPath_iff h₂ᵧ q₂).mp hq₁ |>.2
          have h1q₂ : (1 : Fin 4) ∉ q₂.support := fun h ↦ h1q₁ (List.mem_cons_of_mem _ h)
          obtain rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> simp
          · cases q₂ with
            | nil => exact Or.inl (_root_.SimpleGraph.SimpleCycle.ext rfl)
            | cons _ _ => simp at hq₂
          · simp at h1q₁
          · exact absurd rfl h₂ᵧ
          · cases q₂ with
            | @cons _ w _ h₃w q₃ =>
              have hq₃ : q₃.IsPath := hq₂.of_cons
              have h3q₃ : (3 : Fin 4) ∉ q₃.support := (Walk.cons_isPath_iff h₃w q₃).mp hq₂ |>.2
              have h2q₃ : (2 : Fin 4) ∉ q₃.support := fun h ↦ h2q₂ (List.mem_cons_of_mem _ h)
              have h1q₃ : (1 : Fin 4) ∉ q₃.support := fun h ↦ h1q₂ (List.mem_cons_of_mem _ h)
              obtain rfl | rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
                fin_cases w <;> simp
              · cases q₃ with
                | nil =>
                    exact Or.inr (Or.inr (Or.inl (_root_.SimpleGraph.SimpleCycle.ext rfl)))
                | cons _ _ => simp at hq₃
              · simp at h1q₂
              · simp at h2q₂
              · exact absurd rfl h₃w
      · cases q₁ with
        | @cons _ y _ h₃ᵧ q₂ =>
          have hq₂ : q₂.IsPath := hq₁.of_cons
          have h3q₂ : (3 : Fin 4) ∉ q₂.support := (Walk.cons_isPath_iff h₃ᵧ q₂).mp hq₁ |>.2
          have h1q₂ : (1 : Fin 4) ∉ q₂.support := fun h ↦ h1q₁ (List.mem_cons_of_mem _ h)
          obtain rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> simp
          · cases q₂ with
            | nil => exact Or.inr (Or.inl (_root_.SimpleGraph.SimpleCycle.ext rfl))
            | cons _ _ => simp at hq₂
          · simp at h1q₁
          · cases q₂ with
            | @cons _ w _ h₂w q₃ =>
              have hq₃ : q₃.IsPath := hq₂.of_cons
              have h2q₃ : (2 : Fin 4) ∉ q₃.support := (Walk.cons_isPath_iff h₂w q₃).mp hq₂ |>.2
              have h3q₃ : (3 : Fin 4) ∉ q₃.support := fun h ↦ h3q₂ (List.mem_cons_of_mem _ h)
              have h1q₃ : (1 : Fin 4) ∉ q₃.support := fun h ↦ h1q₂ (List.mem_cons_of_mem _ h)
              obtain rfl | rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by
                fin_cases w <;> simp
              · cases q₃ with
                | nil =>
                    exact Or.inr (Or.inr (Or.inr (_root_.SimpleGraph.SimpleCycle.ext rfl)))
                | cons _ _ => simp at hq₃
              · simp at h1q₂
              · exact absurd rfl h₂w
              · simp at h3q₂
          · exact absurd rfl h₃ᵧ

private lemma edgeCycleEncard_completeGraph_four {e : Sym2 (Fin 4)}
    (he : e ∈ (completeGraph (Fin 4)).edgeSet) :
    edgeCycleEncard (completeGraph (Fin 4)) e = 4 := by
  classical
  have h01 : edgeCycleEncard (completeGraph (Fin 4)) s(0, 1) = 4 := by
    let γ₁ := _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₁ isCycle_k4Walks.1
    let γ₂ := _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₂ isCycle_k4Walks.2.1
    let γ₃ := _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₃ isCycle_k4Walks.2.2.1
    let γ₄ := _root_.SimpleGraph.SimpleCycle.ofWalk k4Walk₄ isCycle_k4Walks.2.2.2
    have hset : edgeCycleSet (completeGraph (Fin 4)) s(0, 1) = {γ₁, γ₂, γ₃, γ₄} := by
      ext γ
      simp only [mem_edgeCycleSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨k4_zero_one_mem_edges γ, ?_⟩
      rintro (rfl | rfl | rfl | rfl) <;>
        simp [γ₁, γ₂, γ₃, γ₄, k4Walk₁, k4Walk₂, k4Walk₃, k4Walk₄]
    have h12 : γ₁ ≠ γ₂ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(1, 2) ∈ γ.edges) h
      simp [γ₁, γ₂, k4Walk₁, k4Walk₂] at hm
    have h13 : γ₁ ≠ γ₃ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(2, 3) ∈ γ.edges) h
      simp [γ₁, γ₃, k4Walk₁, k4Walk₃] at hm
    have h14 : γ₁ ≠ γ₄ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(2, 3) ∈ γ.edges) h
      simp [γ₁, γ₄, k4Walk₁, k4Walk₄] at hm
    have h23 : γ₂ ≠ γ₃ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(2, 3) ∈ γ.edges) h
      simp [γ₂, γ₃, k4Walk₂, k4Walk₃] at hm
    have h24 : γ₂ ≠ γ₄ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(2, 3) ∈ γ.edges) h
      simp [γ₂, γ₄, k4Walk₂, k4Walk₄] at hm
    have h34 : γ₃ ≠ γ₄ := fun h ↦ by
      have hm := congrArg (fun γ : SimpleCycle _ ↦ s(1, 2) ∈ γ.edges) h
      simp [γ₃, γ₄, k4Walk₃, k4Walk₄] at hm
    rw [edgeCycleEncard_def, hset, Set.encard_insert_of_notMem (by simp [h12, h13, h14]),
      Set.encard_insert_of_notMem (by simp [h23, h24]), Set.encard_insert_of_notMem (by simp [h34]),
      Set.encard_singleton]
    norm_num
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := by simpa using he
  let σ₁ := Equiv.swap (0 : Fin 4) a
  let σ := Equiv.swap (σ₁ 1) b * σ₁
  have hσ0 : σ 0 = a := by
    have h0a : σ₁ 0 = a := Equiv.swap_apply_left 0 a
    have h1 : σ₁ 1 ≠ a := h0a ▸ σ₁.injective.ne (by decide)
    change Equiv.swap (σ₁ 1) b (σ₁ 0) = a
    rw [h0a, Equiv.swap_apply_of_ne_of_ne h1.symm hab]
  have hσ1 : σ 1 = b := by
    change Equiv.swap (σ₁ 1) b (σ₁ 1) = b
    rw [Equiv.swap_apply_left]
  have hmap : Sym2.map (Iso.completeGraph σ) s(0, 1) = s(a, b) := by
    change s(σ 0, σ 1) = s(a, b)
    rw [hσ0, hσ1]
  rw [← hmap, Iso.edgeCycleEncard_eq (Iso.completeGraph σ) s(0, 1), h01]

/-- `completeGraph (Fin 4)` (`K_4`) is a nice `4`-cactus. -/
theorem isNiceKCactus_completeGraph_four : IsNiceKCactus (completeGraph (Fin 4)) 4 :=
  ⟨⟨connected_top, fun _ he ↦ (edgeCycleEncard_completeGraph_four he).le⟩,
    s(0, 1), by decide, edgeCycleEncard_completeGraph_four (by decide)⟩

/-- `completeGraph (Fin 4)` (`K_4`) is not a `3`-cactus. -/
theorem not_isKCactus_completeGraph_four_three : ¬IsKCactus (completeGraph (Fin 4)) 3 := by
  intro h
  have hle := h.edgeCycleEncard_le (e := s(0, 1)) (by decide)
  rw [edgeCycleEncard_completeGraph_four (by decide)] at hle
  exact absurd hle (by decide)

/-- Every simple graph on `PUnit` is a `k`-cactus for every `k : ℕ`. -/
theorem isKCactus_pUnit (G : SimpleGraph PUnit) (k : ℕ) : IsKCactus G k :=
  IsTree.isKCactus (IsTree.of_subsingleton (G := G)) k

end ConcreteWitnesses

end PaperLib.SimpleGraph

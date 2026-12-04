module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Cycle
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Quotient
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First Homology, Spanning Trees, and Edge Contractions of Dual Graphs

First integral homology $H_1(G, \mathbb{Z})$, edge-length integration pairings, spanning trees and
forests, unique tree paths, fundamental cycle $\mathbb{Z}$-bases, and arbitrary edge-subset
contractions $G/S$ on `TauCeti.DualGraph`.

## Main declarations
1. `TauCeti.DualGraph.boundaryMap`, `TauCeti.DualGraph.firstHomology`,
   `TauCeti.DualGraph.sum_boundaryMap_eq_zero`, `TauCeti.DualGraph.edgePairing`,
   `TauCeti.DualGraph.cyclePairing`, `TauCeti.DualGraph.cyclePairing_self_nonneg`,
   `TauCeti.DualGraph.cyclePairing_self_pos_of_ne_zero`.
2. `TauCeti.DualGraph.EdgeAdj`, `TauCeti.DualGraph.IsConnectedEdgeSet`,
   `TauCeti.DualGraph.IsAcyclicEdgeSet`, `TauCeti.DualGraph.IsSpanningTree`,
   `TauCeti.DualGraph.reachSetoid`, `TauCeti.DualGraph.numComp`,
   `TauCeti.DualGraph.exists_spanningForest`, `TauCeti.DualGraph.exists_spanningTree`,
   `TauCeti.DualGraph.card_vertex_le_numComp_add_card`,
   `TauCeti.DualGraph.card_vertex_eq_numComp_add_card_iff`,
   `TauCeti.DualGraph.IsSpanningTree.card_eq`,
   `TauCeti.DualGraph.IsSpanningTree.compl_card_eq`,
   `TauCeti.DualGraph.IsSpanningTree.not_isLoop`,
   `TauCeti.DualGraph.isSpanningTree_iff_connected_card`,
   `TauCeti.DualGraph.isSpanningTree_iff_acyclic_card`,
   `TauCeti.DualGraph.IsConnectedEdgeSet.exists_treeChain`,
   `TauCeti.DualGraph.IsSpanningTree.treePath`.
3. `TauCeti.DualGraph.IsSpanningTree.fundamentalCycle`,
   `TauCeti.DualGraph.IsSpanningTree.fundamentalBasis`,
   `TauCeti.DualGraph.instModuleFreeFirstHomology`,
   `TauCeti.DualGraph.instModuleFiniteFirstHomology`,
   `TauCeti.DualGraph.finrank_firstHomology`.
4. `TauCeti.DualGraph.contractSetoid`, `TauCeti.DualGraph.ContractVertex`,
   `TauCeti.DualGraph.ContractEdge`, `TauCeti.DualGraph.contractVertexGenus`,
   `TauCeti.DualGraph.card_compVert_le_card_compEdge_add_one`,
   `TauCeti.DualGraph.contractEdges`, `TauCeti.DualGraph.arithmeticGenus_contractEdges`,
   `TauCeti.DualGraph.contractChains`, `TauCeti.DualGraph.boundaryMap_contractChains`,
   `TauCeti.DualGraph.contractHomology`, `TauCeti.DualGraph.isSpanningTree_union_lift`,
   `TauCeti.DualGraph.contractHomology_fundamentalCycle_of_notMem`,
   `TauCeti.DualGraph.contractHomology_fundamentalCycle_of_mem`,
   `TauCeti.DualGraph.cyclePairing_contractHomology`.
5. `TauCeti.DualGraph.finrank_firstHomology_cycle_two`,
   `TauCeti.DualGraph.isSpanningTree_cycle_two_singleton_zero`,
   `TauCeti.DualGraph.fundamentalCycle_cycle_two`.
-/

@[expose] public section

namespace TauCeti.DualGraph

open Finset

universe u v

variable {ι : Type v} (G : DualGraph.{u} ι)

/-! ### 1. Chains, Boundary Map, First Homology, and Integration Pairing -/

/-- The cellular boundary map `∂ : C₁(G, ℤ) → C₀(G, ℤ)`, sending a 1-chain `c` to
`v ↦ ∑ e, (if endpoint e 1 = v then c e else 0) - (if endpoint e 0 = v then c e else 0)`. -/
def boundaryMap : (G.Edge → ℤ) →ₗ[ℤ] (G.Vertex → ℤ) where
  toFun c v :=
    ∑ e : G.Edge,
      ((if G.endpoint e 1 = v then c e else 0) - (if G.endpoint e 0 = v then c e else 0))
  map_add' c₁ c₂ := by
    ext v
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring
  map_smul' r c := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> ring

lemma boundaryMap_def (c : G.Edge → ℤ) :
    G.boundaryMap c = fun v ↦ ∑ e : G.Edge,
      ((if G.endpoint e 1 = v then c e else 0) - (if G.endpoint e 0 = v then c e else 0)) :=
  rfl

@[simp, grind =]
lemma boundaryMap_apply (c : G.Edge → ℤ) (v : G.Vertex) :
    G.boundaryMap c v = ∑ e : G.Edge,
      ((if G.endpoint e 1 = v then c e else 0) - (if G.endpoint e 0 = v then c e else 0)) :=
  rfl

@[simp]
lemma boundaryMap_single (e : G.Edge) (a : ℤ) :
    G.boundaryMap (Pi.single e a) =
      Pi.single (G.endpoint e 1) a - Pi.single (G.endpoint e 0) a := by
  ext v
  rw [boundaryMap_apply, Finset.sum_eq_single e]
  · simp [Pi.single_apply, eq_comm]
  · intro f _ hfe
    simp [Pi.single_eq_of_ne hfe]
  · intro h
    exact absurd (Finset.mem_univ e) h

/-- The boundary of a chain supported on a loop vanishes. -/
lemma boundaryMap_single_of_loop {e : G.Edge} (h : G.endpoint e 0 = G.endpoint e 1) (a : ℤ) :
    G.boundaryMap (Pi.single e a) = 0 := by
  rw [boundaryMap_single, h, sub_self]

/-- The first integral homology `H₁(G, ℤ) = ker ∂` of a dual graph `G`. -/
def firstHomology : Submodule ℤ (G.Edge → ℤ) :=
  LinearMap.ker G.boundaryMap

@[simp, grind =]
lemma mem_firstHomology_iff {c : G.Edge → ℤ} :
    c ∈ G.firstHomology ↔ G.boundaryMap c = 0 :=
  LinearMap.mem_ker

/-- The sum of `∂c` over any vertex subset `C` equals the net flow of `c` into `C`. -/
theorem sum_boundaryMap_over_finset (C : Finset G.Vertex) (c : G.Edge → ℤ) :
    ∑ v ∈ C, G.boundaryMap c v = ∑ e : G.Edge,
      ((if G.endpoint e 1 ∈ C then c e else 0) - (if G.endpoint e 0 ∈ C then c e else 0)) := by
  simp only [boundaryMap_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := C)]
  simp only [Finset.sum_ite_eq]

/-- The sum of the boundary of any 1-chain over all vertices vanishes. -/
theorem sum_boundaryMap_eq_zero (c : G.Edge → ℤ) :
    ∑ v : G.Vertex, G.boundaryMap c v = 0 := by
  rw [G.sum_boundaryMap_over_finset Finset.univ c]
  simp

/-- The symmetric bilinear edge-length pairing on 1-chains `C₁(G, ℤ)`, defined by
`(c₁, c₂) ↦ ∑ e, c₁(e) · c₂(e) · ℓ(e)`. -/
def edgePairing (ℓ : G.Edge → ℝ) : (G.Edge → ℤ) →ₗ[ℤ] (G.Edge → ℤ) →ₗ[ℤ] ℝ :=
  LinearMap.mk₂ ℤ (fun c₁ c₂ ↦ ∑ e : G.Edge, (c₁ e : ℝ) * (c₂ e : ℝ) * ℓ e)
    (fun c₁ c₂ d ↦ by
      simp only [Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring)
    (fun r c d ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring)
    (fun c d₁ d₂ ↦ by
      simp only [Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring)
    (fun r c d ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring)

lemma edgePairing_def (ℓ : G.Edge → ℝ) (c₁ : G.Edge → ℤ) :
    (G.edgePairing ℓ c₁ : (G.Edge → ℤ) → ℝ) =
      fun c₂ ↦ ∑ e : G.Edge, (c₁ e : ℝ) * (c₂ e : ℝ) * ℓ e :=
  rfl

@[simp, grind =]
lemma edgePairing_apply (ℓ : G.Edge → ℝ) (c₁ c₂ : G.Edge → ℤ) :
    G.edgePairing ℓ c₁ c₂ = ∑ e : G.Edge, (c₁ e : ℝ) * (c₂ e : ℝ) * ℓ e :=
  rfl

/-- The integration pairing on `H₁(G, ℤ)` induced by edge lengths `ℓ : G.Edge → ℝ`. -/
def cyclePairing (ℓ : G.Edge → ℝ) : G.firstHomology →ₗ[ℤ] G.firstHomology →ₗ[ℤ] ℝ :=
  (G.edgePairing ℓ).compl₂ G.firstHomology.subtype ∘ₗ G.firstHomology.subtype

lemma cyclePairing_def (ℓ : G.Edge → ℝ) (γ₁ : G.firstHomology) :
    (G.cyclePairing ℓ γ₁ : G.firstHomology → ℝ) =
      fun γ₂ ↦ ∑ e : G.Edge, (γ₁.1 e : ℝ) * (γ₂.1 e : ℝ) * ℓ e :=
  rfl

@[simp, grind =]
lemma cyclePairing_apply (ℓ : G.Edge → ℝ) (γ₁ γ₂ : G.firstHomology) :
    G.cyclePairing ℓ γ₁ γ₂ = ∑ e : G.Edge, (γ₁.1 e : ℝ) * (γ₂.1 e : ℝ) * ℓ e :=
  rfl

/-- The edge-length pairing on 1-chains is symmetric. -/
theorem edgePairing_symm (ℓ : G.Edge → ℝ) (c₁ c₂ : G.Edge → ℤ) :
    G.edgePairing ℓ c₁ c₂ = G.edgePairing ℓ c₂ c₁ := by
  simp only [edgePairing_apply]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

/-- The integration pairing on `H₁(G, ℤ)` is symmetric. -/
theorem cyclePairing_symm (ℓ : G.Edge → ℝ) (γ₁ γ₂ : G.firstHomology) :
    G.cyclePairing ℓ γ₁ γ₂ = G.cyclePairing ℓ γ₂ γ₁ :=
  G.edgePairing_symm ℓ γ₁.1 γ₂.1

/-- For nonnegative edge lengths `ℓ`, the self-pairing `⟨γ, γ⟩_ℓ` is nonnegative. -/
theorem cyclePairing_self_nonneg (ℓ : G.Edge → ℝ) (hℓ : ∀ e, 0 ≤ ℓ e) (γ : G.firstHomology) :
    0 ≤ G.cyclePairing ℓ γ γ := by
  rw [cyclePairing_apply]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (mul_self_nonneg _) (hℓ e)

/-- For strictly positive edge lengths `ℓ`, the integration pairing on `H₁(G, ℤ)` is positive
definite. -/
theorem cyclePairing_self_pos_of_ne_zero (ℓ : G.Edge → ℝ) (hℓ : ∀ e, 0 < ℓ e)
    {γ : G.firstHomology} (hγ : γ ≠ 0) : 0 < G.cyclePairing ℓ γ γ := by
  have hne : ∃ e : G.Edge, γ.1 e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hγ (Subtype.ext (funext hall))
  obtain ⟨e₀, he₀⟩ := hne
  rw [cyclePairing_apply]
  refine Finset.sum_pos' (fun e _ ↦ mul_nonneg (mul_self_nonneg _) (hℓ e).le)
    ⟨e₀, Finset.mem_univ e₀, mul_pos (mul_self_pos.mpr (Int.cast_ne_zero.mpr he₀)) (hℓ e₀)⟩

/-! ### 2. Edge Subsets, Connectivity, Acyclicity, Spanning Trees, and Tree Paths -/

/-- Two vertices are adjacent in the spanning subgraph `(V(G), S)` when some edge in `S` joins
them in either orientation. -/
def EdgeAdj (S : Finset G.Edge) (v w : G.Vertex) : Prop :=
  ∃ e ∈ S, (G.endpoint e 0 = v ∧ G.endpoint e 1 = w) ∨ (G.endpoint e 0 = w ∧ G.endpoint e 1 = v)

lemma edgeAdj_iff {S : Finset G.Edge} {v w : G.Vertex} :
    G.EdgeAdj S v w ↔
      ∃ e ∈ S, (G.endpoint e 0 = v ∧ G.endpoint e 1 = w) ∨
        (G.endpoint e 0 = w ∧ G.endpoint e 1 = v) :=
  Iff.rfl

/-- An edge subset `S` is connected when every pair of vertices is joined by a walk in `S`. -/
def IsConnectedEdgeSet (S : Finset G.Edge) : Prop :=
  ∀ v w : G.Vertex, Relation.ReflTransGen (G.EdgeAdj S) v w

lemma isConnectedEdgeSet_iff {S : Finset G.Edge} :
    G.IsConnectedEdgeSet S ↔ ∀ v w : G.Vertex, Relation.ReflTransGen (G.EdgeAdj S) v w :=
  Iff.rfl

/-- An edge subset `S` is acyclic (a forest) when every integral 1-cycle supported on `S` is
zero. -/
def IsAcyclicEdgeSet (S : Finset G.Edge) : Prop :=
  ∀ c ∈ G.firstHomology, (∀ e ∉ S, c e = 0) → c = 0

lemma isAcyclicEdgeSet_iff {S : Finset G.Edge} :
    G.IsAcyclicEdgeSet S ↔ ∀ c ∈ G.firstHomology, (∀ e ∉ S, c e = 0) → c = 0 :=
  Iff.rfl

/-- An edge subset `T` is a spanning tree when it is both connected and acyclic. -/
def IsSpanningTree (T : Finset G.Edge) : Prop :=
  G.IsConnectedEdgeSet T ∧ G.IsAcyclicEdgeSet T

lemma isSpanningTree_iff {T : Finset G.Edge} :
    G.IsSpanningTree T ↔ G.IsConnectedEdgeSet T ∧ G.IsAcyclicEdgeSet T :=
  Iff.rfl

variable {G} in
lemma edgeAdj_symm {S : Finset G.Edge} {v w : G.Vertex} (h : G.EdgeAdj S v w) :
    G.EdgeAdj S w v := by
  obtain ⟨e, he, h | h⟩ := h
  exacts [⟨e, he, Or.inr h⟩, ⟨e, he, Or.inl h⟩]

variable {G} in
lemma edgeAdj_mono {S₁ S₂ : Finset G.Edge} (hS : S₁ ⊆ S₂) {v w : G.Vertex}
    (h : G.EdgeAdj S₁ v w) : G.EdgeAdj S₂ v w := by
  obtain ⟨e, he, h'⟩ := h
  exact ⟨e, hS he, h'⟩

variable {G} in
lemma reach_symm {S : Finset G.Edge} {v w : G.Vertex}
    (h : Relation.ReflTransGen (G.EdgeAdj S) v w) :
    Relation.ReflTransGen (G.EdgeAdj S) w v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (edgeAdj_symm hbc) ih

variable {G} in
lemma reach_mono {S₁ S₂ : Finset G.Edge} (hS : S₁ ⊆ S₂) {v w : G.Vertex}
    (h : Relation.ReflTransGen (G.EdgeAdj S₁) v w) :
    Relation.ReflTransGen (G.EdgeAdj S₂) v w :=
  Relation.ReflTransGen.mono (fun _ _ hab ↦ edgeAdj_mono hS hab) _ _ h

/-- The full edge set `Finset.univ` is connected. -/
theorem isConnectedEdgeSet_univ : G.IsConnectedEdgeSet Finset.univ := fun v w ↦
  Relation.ReflTransGen.mono (fun _ _ ⟨e, h⟩ ↦ ⟨e, Finset.mem_univ e, h⟩) _ _ (G.connected v w)

variable {G} in
/-- Every subset of an acyclic edge set is acyclic. -/
lemma IsAcyclicEdgeSet.subset {S₁ S₂ : Finset G.Edge} (h₂ : G.IsAcyclicEdgeSet S₂)
    (h : S₁ ⊆ S₂) : G.IsAcyclicEdgeSet S₁ :=
  fun c hc hsupp ↦ h₂ c hc fun e he ↦ hsupp e (fun he' ↦ he (h he'))

/-- The empty edge set is acyclic. -/
lemma isAcyclicEdgeSet_empty : G.IsAcyclicEdgeSet ∅ :=
  fun _ _ hsupp ↦ funext fun e ↦ hsupp e (Finset.notMem_empty e)

/-- The cut-sum lemma: if `c` is a 1-cycle supported on `S` with `c e ≠ 0`, then the two endpoints
of `e` remain connected in `S.erase e`. -/
theorem reach_erase_of_mem_firstHomology_ne_zero {S : Finset G.Edge} {c : G.Edge → ℤ}
    (hc : c ∈ G.firstHomology) (hsupp : ∀ f ∉ S, c f = 0) {e : G.Edge} (he : c e ≠ 0) :
    Relation.ReflTransGen (G.EdgeAdj (S.erase e)) (G.endpoint e 0) (G.endpoint e 1) := by
  classical
  by_contra hnot
  let C : Finset G.Vertex :=
    Finset.univ.filter fun v ↦ Relation.ReflTransGen (G.EdgeAdj (S.erase e)) (G.endpoint e 0) v
  have h0 : G.endpoint e 0 ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have h1 : G.endpoint e 1 ∉ C := by simp [C, hnot]
  have hbd0 : G.boundaryMap c = 0 := G.mem_firstHomology_iff.mp hc
  have hsum : ∑ v ∈ C, G.boundaryMap c v = 0 := by
    rw [hbd0]
    simp
  rw [G.sum_boundaryMap_over_finset C c] at hsum
  have hterm : ∀ f : G.Edge, f ≠ e →
      (if G.endpoint f 1 ∈ C then c f else 0) - (if G.endpoint f 0 ∈ C then c f else 0) = 0 := by
    intro f hfe
    by_cases hfS : f ∈ S
    · have hfmem : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hfe, hfS⟩
      have hiff : G.endpoint f 1 ∈ C ↔ G.endpoint f 0 ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.tail ⟨f, hfmem, Or.inr ⟨rfl, rfl⟩⟩,
               fun h ↦ h.tail ⟨f, hfmem, Or.inl ⟨rfl, rfl⟩⟩⟩
      by_cases h0f : G.endpoint f 0 ∈ C
      · simp [h0f, hiff.mpr h0f]
      · simp [h0f, mt hiff.mp h0f]
    · simp [hsupp f hfS]
  rw [Finset.sum_eq_single e (fun f _ hfe ↦ hterm f hfe) (fun h ↦ absurd (Finset.mem_univ e) h)]
    at hsum
  simp only [h0, h1, ↓reduceIte, zero_sub, neg_eq_zero] at hsum
  exact he hsum

/-- Removing an edge whose endpoints are already connected in `S.erase e` preserves reachability. -/
private lemma reach_erase_iff_of_reach {S : Finset G.Edge} {e : G.Edge}
    (hreach : Relation.ReflTransGen (G.EdgeAdj (S.erase e)) (G.endpoint e 0) (G.endpoint e 1))
    (v w : G.Vertex) :
    Relation.ReflTransGen (G.EdgeAdj (S.erase e)) v w ↔
      Relation.ReflTransGen (G.EdgeAdj S) v w := by
  refine ⟨reach_mono (Finset.erase_subset e S), fun h ↦ ?_⟩
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨f, hfS, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hbc
    · by_cases hfe : f = e
      · subst hfe; subst h0; subst h1; exact ih.trans hreach
      · exact ih.tail ⟨f, Finset.mem_erase.mpr ⟨hfe, hfS⟩, Or.inl ⟨h0, h1⟩⟩
    · by_cases hfe : f = e
      · subst hfe; subst h0; subst h1; exact ih.trans (reach_symm hreach)
      · exact ih.tail ⟨f, Finset.mem_erase.mpr ⟨hfe, hfS⟩, Or.inr ⟨h0, h1⟩⟩

/-- Every edge subset `S` contains a spanning forest `F ⊆ S`: an acyclic subset with the exact
same reachability relation as `S`. -/
theorem exists_spanningForest (S : Finset G.Edge) :
    ∃ F ⊆ S, G.IsAcyclicEdgeSet F ∧
      ∀ v w, Relation.ReflTransGen (G.EdgeAdj F) v w ↔ Relation.ReflTransGen (G.EdgeAdj S) v w := by
  classical
  let ℱ : Finset (Finset G.Edge) :=
    S.powerset.filter fun F ↦
      ∀ v w, Relation.ReflTransGen (G.EdgeAdj F) v w ↔ Relation.ReflTransGen (G.EdgeAdj S) v w
  have hSmem : S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, fun _ _ ↦ Iff.rfl⟩
  obtain ⟨F, hFmem, hFmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨S, hSmem⟩
  obtain ⟨hFsub, hFreach⟩ := Finset.mem_filter.mp hFmem
  refine ⟨F, Finset.mem_powerset.mp hFsub, fun c hc hsupp ↦ ?_, hFreach⟩
  by_contra hc0
  have hex : ∃ e : G.Edge, c e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc0 (funext hall)
  obtain ⟨e, he⟩ := hex
  have heF : e ∈ F := by
    by_contra hnot
    exact he (hsupp e hnot)
  have hre : Relation.ReflTransGen (G.EdgeAdj (F.erase e)) (G.endpoint e 0) (G.endpoint e 1) :=
    G.reach_erase_of_mem_firstHomology_ne_zero hc hsupp he
  have herase_mem : F.erase e ∈ ℱ := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset e F).trans (Finset.mem_powerset.mp hFsub)),
       fun v w ↦ (G.reach_erase_iff_of_reach hre v w).trans (hFreach v w)⟩
  have hle : F.card ≤ (F.erase e).card := hFmin (F.erase e) herase_mem
  have hlt : (F.erase e).card < F.card := Finset.card_erase_lt_of_mem heF
  omega

/-- Every dual graph `G` admits a spanning tree. -/
theorem exists_spanningTree : ∃ T : Finset G.Edge, G.IsSpanningTree T := by
  obtain ⟨T, -, hacyc, hreach⟩ := G.exists_spanningForest Finset.univ
  exact ⟨T, fun v w ↦ (hreach v w).mpr (G.isConnectedEdgeSet_univ v w), hacyc⟩

/-- Exact-length reachability in `(V(G), S)`, used to build simple `{-1, 0, 1}`-valued walk
chains. -/
private def ReachIn (S : Finset G.Edge) : ℕ → G.Vertex → G.Vertex → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, G.EdgeAdj S u w ∧ ReachIn S n w v

private lemma reach_iff_exists_reachIn (S : Finset G.Edge) (u v : G.Vertex) :
    Relation.ReflTransGen (G.EdgeAdj S) u v ↔ ∃ n, ReachIn G S n u v := by
  constructor
  · intro h
    refine Relation.ReflTransGen.head_induction_on h ⟨0, rfl⟩ ?_
    rintro a b hab _ ⟨n, hn⟩
    exact ⟨n + 1, b, hab, hn⟩
  · rintro ⟨n, hn⟩
    induction n generalizing u with
    | zero =>
      subst hn
      exact .refl
    | succ n ih =>
      obtain ⟨w, huw, hwv⟩ := hn
      exact .head huw (ih w hwv)

/-- A shortest walk of length `n` in `S` from `u` to `v` yields a 1-chain supported on `S` with
boundary `v - u`, coefficients in `{-1, 0, 1}`, and every used edge having both endpoints within
distance `n` of `v`. -/
private lemma exists_simpleChain_of_min_reachIn (S : Finset G.Edge) :
    ∀ n (u v : G.Vertex), ReachIn G S n u v → (∀ m < n, ¬ ReachIn G S m u v) →
      ∃ p : G.Edge → ℤ,
        (∀ f ∉ S, p f = 0) ∧
        G.boundaryMap p = Pi.single v 1 - Pi.single u 1 ∧
        (∀ f, p f = -1 ∨ p f = 0 ∨ p f = 1) ∧
        (∀ f, p f ≠ 0 → ∀ i : Fin 2, ∃ m ≤ n, ReachIn G S m (G.endpoint f i) v)
  | 0, u, v, huv, _ => by
    subst huv
    refine ⟨0, fun _ _ ↦ rfl, by simp, fun _ ↦ Or.inr (Or.inl rfl), fun _ h ↦ absurd rfl h⟩
  | n + 1, u, v, ⟨w, huw, hwv⟩, hmin => by
    have hwmin : ∀ m < n, ¬ ReachIn G S m w v := fun m hm hmwv ↦
      hmin (m + 1) (Nat.add_lt_add_right hm 1) ⟨w, huw, hmwv⟩
    obtain ⟨p', hsupp', hbd', hcoeff', hdist'⟩ :=
      exists_simpleChain_of_min_reachIn S n w v hwv hwmin
    obtain ⟨e, heS, ⟨he0, he1⟩ | ⟨he0, he1⟩⟩ := huw
    · have hpe : p' e = 0 := by
        by_contra hne
        obtain ⟨m, hmn, hm⟩ := hdist' e hne 0
        rw [he0] at hm
        exact hmin m (Nat.lt_succ_of_le hmn) hm
      refine ⟨p' + Pi.single e 1, ?_, ?_, ?_, ?_⟩
      · intro f hf
        have hfe : f ≠ e := fun h ↦ hf (h ▸ heS)
        simp [hsupp' f hf, Pi.single_eq_of_ne hfe]
      · rw [map_add, hbd', boundaryMap_single, he0, he1]
        abel
      · intro f
        by_cases hfe : f = e
        · subst hfe; simp [hpe]
        · simpa [Pi.single_eq_of_ne hfe] using hcoeff' f
      · intro f hf i
        by_cases hfe : f = e
        · subst hfe
          fin_cases i
          · exact ⟨n + 1, le_rfl, he0 ▸ ⟨w, ⟨f, heS, Or.inl ⟨he0, he1⟩⟩, hwv⟩⟩
          · exact ⟨n, Nat.le_succ n, he1 ▸ hwv⟩
        · have hf' : p' f ≠ 0 := by simpa [Pi.single_eq_of_ne hfe] using hf
          obtain ⟨m, hmn, hm⟩ := hdist' f hf' i
          exact ⟨m, Nat.le_succ_of_le hmn, hm⟩
    · have hpe : p' e = 0 := by
        by_contra hne
        obtain ⟨m, hmn, hm⟩ := hdist' e hne 1
        rw [he1] at hm
        exact hmin m (Nat.lt_succ_of_le hmn) hm
      refine ⟨p' - Pi.single e 1, ?_, ?_, ?_, ?_⟩
      · intro f hf
        have hfe : f ≠ e := fun h ↦ hf (h ▸ heS)
        simp [hsupp' f hf, Pi.single_eq_of_ne hfe]
      · rw [map_sub, hbd', boundaryMap_single, he0, he1]
        abel
      · intro f
        by_cases hfe : f = e
        · subst hfe; simp [hpe]
        · simpa [Pi.single_eq_of_ne hfe] using hcoeff' f
      · intro f hf i
        by_cases hfe : f = e
        · subst hfe
          fin_cases i
          · exact ⟨n, Nat.le_succ n, he0 ▸ hwv⟩
          · exact ⟨n + 1, le_rfl, he1 ▸ ⟨w, ⟨f, heS, Or.inr ⟨he0, he1⟩⟩, hwv⟩⟩
        · have hf' : p' f ≠ 0 := by simpa [Pi.single_eq_of_ne hfe] using hf
          obtain ⟨m, hmn, hm⟩ := hdist' f hf' i
          exact ⟨m, Nat.le_succ_of_le hmn, hm⟩

/-- Any two vertices joined by a walk in `S` are joined by a simple `{-1, 0, 1}`-valued 1-chain
supported on `S`. -/
theorem exists_simpleChain_of_reach {S : Finset G.Edge} {u v : G.Vertex}
    (h : Relation.ReflTransGen (G.EdgeAdj S) u v) :
    ∃ p : G.Edge → ℤ,
      (∀ e ∉ S, p e = 0) ∧
      G.boundaryMap p = Pi.single v 1 - Pi.single u 1 ∧
      ∀ e, p e = -1 ∨ p e = 0 ∨ p e = 1 := by
  classical
  have hex : ∃ n, ReachIn G S n u v := (G.reach_iff_exists_reachIn S u v).mp h
  let n := Nat.find hex
  have hn : ReachIn G S n u v := Nat.find_spec hex
  have hmin : ∀ m < n, ¬ ReachIn G S m u v := fun m hm ↦ Nat.find_min hex hm
  obtain ⟨p, hsupp, hbd, hcoeff, -⟩ := exists_simpleChain_of_min_reachIn G S n u v hn hmin
  exact ⟨p, hsupp, hbd, hcoeff⟩

/-- The setoid of reachability along edges in `S`. -/
def reachSetoid (S : Finset G.Edge) : Setoid G.Vertex where
  r v w := Relation.ReflTransGen (G.EdgeAdj S) v w
  iseqv := ⟨fun _ ↦ .refl, fun h ↦ reach_symm h, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Finiteness of the set of connected components of `(V(G), S)`. -/
noncomputable instance instFintypeQuotientReachSetoid (S : Finset G.Edge) :
    Fintype (Quotient (G.reachSetoid S)) :=
  Fintype.ofFinite _

/-- Classical decidable equality on connected components of `(V(G), S)`. -/
noncomputable instance instDecidableEqQuotientReachSetoid (S : Finset G.Edge) :
    DecidableEq (Quotient (G.reachSetoid S)) :=
  Classical.decEq _

/-- The number of connected components of the spanning subgraph `(V(G), S)`. -/
noncomputable def numComp (S : Finset G.Edge) : ℕ :=
  Fintype.card (Quotient (G.reachSetoid S))

lemma numComp_def (S : Finset G.Edge) :
    G.numComp S = Fintype.card (Quotient (G.reachSetoid S)) :=
  rfl

/-- With no edges, every vertex is its own connected component. -/
theorem numComp_empty : G.numComp ∅ = Fintype.card G.Vertex := by
  rw [numComp_def]
  refine Fintype.card_congr (Equiv.ofBijective (Quotient.mk (G.reachSetoid ∅))
    ⟨?_, Quotient.mk_surjective⟩).symm
  intro v w h
  cases Quotient.exact h with
  | refl => rfl
  | tail _ hstep =>
    obtain ⟨e, he, _⟩ := hstep
    exact absurd he (Finset.notMem_empty e)

/-- Two edge sets with the same reachability relation have the same number of components. -/
theorem numComp_eq_of_reach_iff {S₁ S₂ : Finset G.Edge}
    (h : ∀ v w, Relation.ReflTransGen (G.EdgeAdj S₁) v w ↔
      Relation.ReflTransGen (G.EdgeAdj S₂) v w) :
    G.numComp S₁ = G.numComp S₂ := by
  rw [numComp_def, numComp_def]
  refine Fintype.card_congr
    { toFun := Quotient.lift (Quotient.mk (G.reachSetoid S₂))
        fun _ _ hab ↦ Quotient.sound ((h _ _).mp hab)
      invFun := Quotient.lift (Quotient.mk (G.reachSetoid S₁))
        fun _ _ hab ↦ Quotient.sound ((h _ _).mpr hab)
      left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
      right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ rfl }

/-- An edge subset `S` is connected if and only if `(V(G), S)` has a single component. -/
theorem numComp_eq_one_iff (S : Finset G.Edge) :
    G.numComp S = 1 ↔ G.IsConnectedEdgeSet S := by
  rw [numComp_def, Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩ v w
    exact Quotient.exact ((hq (Quotient.mk (G.reachSetoid S) v)).trans
      (hq (Quotient.mk (G.reachSetoid S) w)).symm)
  · intro hconn
    obtain ⟨v₀⟩ := G.vertexNonempty
    refine ⟨Quotient.mk (G.reachSetoid S) v₀, fun q ↦ ?_⟩
    refine Quotient.inductionOn q fun v ↦ Quotient.sound (hconn v v₀)

/-- Inserting an edge `e` whose endpoints are already connected in `S` leaves `numComp`
unchanged. -/
private lemma numComp_insert_of_reach {S : Finset G.Edge} {e : G.Edge}
    (h : Relation.ReflTransGen (G.EdgeAdj S) (G.endpoint e 0) (G.endpoint e 1)) :
    G.numComp (insert e S) = G.numComp S := by
  refine G.numComp_eq_of_reach_iff fun v w ↦ ⟨fun h' ↦ ?_, reach_mono (Finset.subset_insert e S)⟩
  induction h' with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨f, hf, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hbc
    · rcases Finset.mem_insert.mp hf with rfl | hfS
      · subst h0; subst h1; exact ih.trans h
      · exact ih.tail ⟨f, hfS, Or.inl ⟨h0, h1⟩⟩
    · rcases Finset.mem_insert.mp hf with rfl | hfS
      · subst h0; subst h1; exact ih.trans (reach_symm h)
      · exact ih.tail ⟨f, hfS, Or.inr ⟨h0, h1⟩⟩

/-- Inserting an edge `e` joining two distinct components of `S` decreases `numComp` by one. -/
private lemma numComp_insert_add_one_of_not_reach {S : Finset G.Edge} {e : G.Edge}
    (h : ¬ Relation.ReflTransGen (G.EdgeAdj S) (G.endpoint e 0) (G.endpoint e 1)) :
    G.numComp (insert e S) + 1 = G.numComp S := by
  let q : G.Vertex → Quotient (G.reachSetoid S) := Quotient.mk (G.reachSetoid S)
  let q' : G.Vertex → Quotient (G.reachSetoid (insert e S)) :=
    Quotient.mk (G.reachSetoid (insert e S))
  let qa := q (G.endpoint e 0)
  let qb := q (G.endpoint e 1)
  have hne : qa ≠ qb := fun heq ↦ h (Quotient.exact heq)
  let f : G.Vertex → {x : Quotient (G.reachSetoid S) // x ≠ qb} :=
    fun v ↦ if hv : q v = qb then ⟨qa, hne⟩ else ⟨q v, hv⟩
  have hf_eq : ∀ u w, Relation.ReflTransGen (G.EdgeAdj (insert e S)) u w → f u = f w := by
    intro u w huw
    induction huw with
    | refl => rfl
    | tail _ hbc ih =>
      refine ih.trans ?_
      obtain ⟨g, hg, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hbc
      · rcases Finset.mem_insert.mp hg with rfl | hgS
        · subst h0; subst h1; simp [f, qa, qb, hne]
        · have hq : q _ = q _ := Quotient.sound (.single ⟨g, hgS, Or.inl ⟨h0, h1⟩⟩)
          simp only [f, hq]
      · rcases Finset.mem_insert.mp hg with rfl | hgS
        · subst h0; subst h1; simp [f, qa, qb, hne]
        · have hq : q _ = q _ := Quotient.sound (.single ⟨g, hgS, Or.inr ⟨h0, h1⟩⟩)
          simp only [f, hq]
  let equiv : Quotient (G.reachSetoid (insert e S)) ≃
      {x : Quotient (G.reachSetoid S) // x ≠ qb} :=
    { toFun := Quotient.lift f hf_eq
      invFun := fun x ↦ Quotient.lift q'
        (fun _ _ h' ↦ Quotient.sound (reach_mono (Finset.subset_insert e S) h')) x.1
      left_inv := fun y ↦ Quotient.inductionOn y fun v ↦ by
        change Quotient.lift q' _ (f v).1 = q' v
        by_cases hv : q v = qb
        · simp only [f, hv, dite_true]
          have h1 : q' (G.endpoint e 0) = q' (G.endpoint e 1) :=
            Quotient.sound (.single ⟨e, Finset.mem_insert_self e S, Or.inl ⟨rfl, rfl⟩⟩)
          have h2 : q' v = q' (G.endpoint e 1) :=
            Quotient.sound (reach_mono (Finset.subset_insert e S) (Quotient.exact hv))
          exact h1.trans h2.symm
        · simp only [f, hv, dite_false]
          rfl
      right_inv := fun ⟨x, hx⟩ ↦ Quotient.inductionOn x (fun v hv ↦ by
        change f v = ⟨q v, hv⟩
        dsimp only [f]
        exact dite_eq_right hv) hx }
  have hcard : G.numComp (insert e S) = Fintype.card {x : Quotient (G.reachSetoid S) // x ≠ qb} :=
    Fintype.card_congr equiv
  have hsub : Fintype.card {x : Quotient (G.reachSetoid S) // x ≠ qb} + 1 =
      Fintype.card (Quotient (G.reachSetoid S)) := by
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : Quotient (G.reachSetoid S) // x = qb} = 1 :=
      Fintype.card_unique
    rw [h1]
    have hpos : 0 < Fintype.card (Quotient (G.reachSetoid S)) :=
      Fintype.card_pos_iff.mpr ⟨qa⟩
    omega
  rw [hcard, hsub, numComp_def]

/-- Inductive invariant relating `|V(G)|`, `numComp S + |S|`, and acyclicity of `S`. -/
private lemma card_vertex_le_and_eq_iff_acyclic (S : Finset G.Edge) :
    Fintype.card G.Vertex ≤ G.numComp S + S.card ∧
      (Fintype.card G.Vertex = G.numComp S + S.card ↔ G.IsAcyclicEdgeSet S) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [G.numComp_empty, Finset.card_empty, add_zero]
    exact ⟨le_rfl, ⟨fun _ ↦ G.isAcyclicEdgeSet_empty, fun _ ↦ rfl⟩⟩
  | @insert e S heS ih =>
    rw [Finset.card_insert_of_notMem heS]
    by_cases hreach : Relation.ReflTransGen (G.EdgeAdj S) (G.endpoint e 0) (G.endpoint e 1)
    · have hnc := G.numComp_insert_of_reach hreach
      have hnot : ¬ G.IsAcyclicEdgeSet (insert e S) := by
        intro hacyc
        obtain ⟨p, hsupp, hbd, -⟩ := G.exists_simpleChain_of_reach (reach_symm hreach)
        let c : G.Edge → ℤ := Pi.single e 1 + p
        have hc : c ∈ G.firstHomology := by
          rw [G.mem_firstHomology_iff]
          change G.boundaryMap (Pi.single e 1 + p) = 0
          rw [map_add, boundaryMap_single, hbd]
          abel
        have hcsupp : ∀ f ∉ insert e S, c f = 0 := by
          intro f hf
          have hfe : f ≠ e := fun h ↦ hf (h ▸ Finset.mem_insert_self e S)
          have hfS : f ∉ S := fun h ↦ hf (Finset.mem_insert_of_mem h)
          simp [c, Pi.single_eq_of_ne hfe, hsupp f hfS]
        have hc0 : c = 0 := hacyc c hc hcsupp
        have hce : c e = 1 := by simp [c, hsupp e heS]
        have : (1 : ℤ) = 0 := by rw [← hce, hc0]; rfl
        omega
      refine ⟨by omega, ⟨fun heq ↦ by omega, fun hacyc ↦ absurd hacyc hnot⟩⟩
    · have hnc := G.numComp_insert_add_one_of_not_reach hreach
      have hiff : G.IsAcyclicEdgeSet (insert e S) ↔ G.IsAcyclicEdgeSet S := by
        refine ⟨fun h ↦ h.subset (Finset.subset_insert e S), fun hS c hc hsupp ↦ ?_⟩
        have hce : c e = 0 := by
          by_contra hne
          have hre := G.reach_erase_of_mem_firstHomology_ne_zero hc hsupp hne
          have hsub : (insert e S).erase e ⊆ S := by
            intro f hf
            rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hf) with rfl | hfS
            · exact absurd rfl (Finset.ne_of_mem_erase hf)
            · exact hfS
          exact hreach (reach_mono hsub hre)
        refine hS c hc fun f hfS ↦ ?_
        by_cases hfe : f = e
        · exact hfe ▸ hce
        · exact hsupp f (fun h ↦ (Finset.mem_insert.mp h).elim hfe hfS)
      exact ⟨by omega, by rw [hiff, ← ih.2]; omega⟩

/-- For any edge subset `S`, `|V(G)| ≤ numComp S + |S|`. -/
theorem card_vertex_le_numComp_add_card (S : Finset G.Edge) :
    Fintype.card G.Vertex ≤ G.numComp S + S.card :=
  (G.card_vertex_le_and_eq_iff_acyclic S).1

/-- Equality `|V(G)| = numComp S + |S|` holds if and only if `S` is acyclic. -/
theorem card_vertex_eq_numComp_add_card_iff (S : Finset G.Edge) :
    Fintype.card G.Vertex = G.numComp S + S.card ↔ G.IsAcyclicEdgeSet S :=
  (G.card_vertex_le_and_eq_iff_acyclic S).2

variable {G} in
/-- Every spanning tree `T` has `|T| + 1 = |V(G)|`. -/
theorem IsSpanningTree.card_eq {T : Finset G.Edge} (hT : G.IsSpanningTree T) :
    T.card + 1 = Fintype.card G.Vertex := by
  have h1 := (G.numComp_eq_one_iff T).mpr hT.1
  have h2 := (G.card_vertex_eq_numComp_add_card_iff T).mpr hT.2
  omega

variable {G} in
/-- The number of edges outside a spanning tree equals the first Betti number `b₁(G)`. -/
theorem IsSpanningTree.compl_card_eq {T : Finset G.Edge} (hT : G.IsSpanningTree T) :
    Tᶜ.card = G.firstBetti := by
  have hcard := hT.card_eq
  have hbetti := G.firstBetti_add_card_vertex
  have hcompl := Finset.card_add_card_compl T
  omega

variable {G} in
/-- A spanning tree contains no loop edge. -/
theorem IsSpanningTree.not_isLoop {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {e : G.Edge} (he : e ∈ T) : G.endpoint e 0 ≠ G.endpoint e 1 := by
  intro hloop
  have hc : Pi.single e (1 : ℤ) ∈ G.firstHomology := by
    rw [G.mem_firstHomology_iff]
    exact G.boundaryMap_single_of_loop hloop 1
  have h0 : Pi.single e (1 : ℤ) = 0 := hT.2 _ hc fun f hf ↦ by
    have hfe : f ≠ e := fun h ↦ hf (h ▸ he)
    exact Pi.single_eq_of_ne hfe 1
  have : (1 : ℤ) = 0 := by simpa using congrFun h0 e
  omega

/-- An edge subset is a spanning tree iff it is connected and has `|V(G)| - 1` edges. -/
theorem isSpanningTree_iff_connected_card (T : Finset G.Edge) :
    G.IsSpanningTree T ↔ G.IsConnectedEdgeSet T ∧ T.card + 1 = Fintype.card G.Vertex := by
  refine ⟨fun hT ↦ ⟨hT.1, hT.card_eq⟩, fun ⟨hconn, hcard⟩ ↦ ⟨hconn, ?_⟩⟩
  rw [← G.card_vertex_eq_numComp_add_card_iff T]
  have h1 := (G.numComp_eq_one_iff T).mpr hconn
  omega

/-- An edge subset is a spanning tree iff it is acyclic and has `|V(G)| - 1` edges. -/
theorem isSpanningTree_iff_acyclic_card (T : Finset G.Edge) :
    G.IsSpanningTree T ↔ G.IsAcyclicEdgeSet T ∧ T.card + 1 = Fintype.card G.Vertex := by
  refine ⟨fun hT ↦ ⟨hT.2, hT.card_eq⟩, fun ⟨hacyc, hcard⟩ ↦ ⟨?_, hacyc⟩⟩
  rw [← G.numComp_eq_one_iff T]
  have h2 := (G.card_vertex_eq_numComp_add_card_iff T).mpr hacyc
  omega

variable {G} in
/-- In a connected edge set `T`, any two vertices `u, v` are joined by a simple `{-1, 0, 1}`-valued
1-chain supported on `T` with boundary `v - u`. -/
theorem IsConnectedEdgeSet.exists_treeChain {T : Finset G.Edge} (hT : G.IsConnectedEdgeSet T)
    (u v : G.Vertex) :
    ∃ p : G.Edge → ℤ,
      (∀ e ∉ T, p e = 0) ∧
      G.boundaryMap p = Pi.single v 1 - Pi.single u 1 ∧
      ∀ e, p e = -1 ∨ p e = 0 ∨ p e = 1 :=
  G.exists_simpleChain_of_reach (hT u v)

variable {G} in
/-- The unique 1-chain supported on a spanning tree `T` with boundary `v - u`. -/
noncomputable def IsSpanningTree.treePath {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v : G.Vertex) : G.Edge → ℤ :=
  (hT.1.exists_treeChain u v).choose

variable {G} in
lemma IsSpanningTree.treePath_eq_zero_of_notMem {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v : G.Vertex) {e : G.Edge} (he : e ∉ T) : hT.treePath u v e = 0 :=
  (hT.1.exists_treeChain u v).choose_spec.1 e he

variable {G} in
@[simp]
lemma IsSpanningTree.boundaryMap_treePath {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v : G.Vertex) : G.boundaryMap (hT.treePath u v) = Pi.single v 1 - Pi.single u 1 :=
  (hT.1.exists_treeChain u v).choose_spec.2.1

variable {G} in
lemma IsSpanningTree.treePath_coeff_mem {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v : G.Vertex) (e : G.Edge) : hT.treePath u v e ∈ ({-1, 0, 1} : Set ℤ) := by
  exact (hT.1.exists_treeChain u v).choose_spec.2.2 e

variable {G} in
/-- Uniqueness of the tree path: any 1-chain supported on `T` with boundary `v - u` equals
`hT.treePath u v`. -/
theorem IsSpanningTree.treePath_unique {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {u v : G.Vertex} {p : G.Edge → ℤ} (hsupp : ∀ e ∉ T, p e = 0)
    (hbd : G.boundaryMap p = Pi.single v 1 - Pi.single u 1) :
    p = hT.treePath u v := by
  have hmem : p - hT.treePath u v ∈ G.firstHomology := by
    rw [G.mem_firstHomology_iff, map_sub, hbd, hT.boundaryMap_treePath, sub_self]
  have h0 : p - hT.treePath u v = 0 :=
    hT.2 _ hmem fun e he ↦ by simp [hsupp e he, hT.treePath_eq_zero_of_notMem u v he]
  exact sub_eq_zero.mp h0

variable {G} in
@[simp]
lemma IsSpanningTree.treePath_self {T : Finset G.Edge} (hT : G.IsSpanningTree T) (u : G.Vertex) :
    hT.treePath u u = 0 :=
  (hT.treePath_unique (p := 0) (fun _ _ ↦ rfl) (by rw [map_zero, sub_self])).symm

variable {G} in
lemma IsSpanningTree.treePath_symm {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v : G.Vertex) : hT.treePath v u = -hT.treePath u v :=
  (hT.treePath_unique
    (fun e he ↦ by simp [hT.treePath_eq_zero_of_notMem u v he])
    (by rw [map_neg, hT.boundaryMap_treePath]; abel)).symm

variable {G} in
lemma IsSpanningTree.treePath_trans {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (u v w : G.Vertex) : hT.treePath u v + hT.treePath v w = hT.treePath u w :=
  hT.treePath_unique
    (fun e he ↦ by
      simp [hT.treePath_eq_zero_of_notMem u v he, hT.treePath_eq_zero_of_notMem v w he])
    (by rw [map_add, hT.boundaryMap_treePath, hT.boundaryMap_treePath]; abel)

/-! ### 3. Fundamental Cycles and `ℤ`-Basis of `H₁(G, ℤ)` -/

variable {G} in
/-- The fundamental cycle associated to a non-tree edge `e ∉ T`: `e` closed up by the unique tree
path in `T` from `endpoint e 1` back to `endpoint e 0`. -/
noncomputable def IsSpanningTree.fundamentalCycle {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (e : G.Edge) (_he : e ∉ T) : G.firstHomology :=
  ⟨Pi.single e 1 + hT.treePath (G.endpoint e 1) (G.endpoint e 0), by
    rw [G.mem_firstHomology_iff, map_add, boundaryMap_single, hT.boundaryMap_treePath]
    abel⟩

variable {G} in
@[simp]
lemma IsSpanningTree.fundamentalCycle_apply_self {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (e : G.Edge) (he : e ∉ T) : (hT.fundamentalCycle e he).1 e = 1 := by
  simp [fundamentalCycle, hT.treePath_eq_zero_of_notMem _ _ he]

variable {G} in
lemma IsSpanningTree.fundamentalCycle_apply_of_notMem {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {e f : G.Edge} (he : e ∉ T) (hf : f ∉ T) (hfe : f ≠ e) :
    (hT.fundamentalCycle e he).1 f = 0 := by
  simp [fundamentalCycle, Pi.single_eq_of_ne hfe, hT.treePath_eq_zero_of_notMem _ _ hf]

variable {G} in
/-- Uniqueness of the fundamental cycle: any 1-cycle taking value `1` on `e ∉ T` and vanishing on
all other edges outside `T` equals `hT.fundamentalCycle e he`. -/
theorem IsSpanningTree.fundamentalCycle_unique {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {e : G.Edge} (he : e ∉ T) {c : G.Edge → ℤ} (hc : c ∈ G.firstHomology)
    (hsupp : ∀ f, f ≠ e → f ∉ T → c f = 0) (hce : c e = 1) :
    c = (hT.fundamentalCycle e he).1 := by
  have hdiff : c - (hT.fundamentalCycle e he).1 ∈ G.firstHomology :=
    G.firstHomology.sub_mem hc (hT.fundamentalCycle e he).2
  have h0 : c - (hT.fundamentalCycle e he).1 = 0 := by
    apply hT.2 _ hdiff
    intro f hf
    by_cases hfe : f = e
    · subst hfe; simp [hce]
    · simp [hsupp f hfe hf, hT.fundamentalCycle_apply_of_notMem he hf hfe]
  exact sub_eq_zero.mp h0

variable {G} in
/-- Every coefficient of a fundamental cycle lies in `{-1, 0, 1}`. -/
lemma IsSpanningTree.fundamentalCycle_coeff_mem {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (e : G.Edge) (he : e ∉ T) (f : G.Edge) :
    (hT.fundamentalCycle e he).1 f = -1 ∨
      (hT.fundamentalCycle e he).1 f = 0 ∨
      (hT.fundamentalCycle e he).1 f = 1 := by
  by_cases hfe : f = e
  · subst hfe
    exact Or.inr (Or.inr (hT.fundamentalCycle_apply_self f he))
  · have h := hT.treePath_coeff_mem (G.endpoint e 1) (G.endpoint e 0) f
    simpa [fundamentalCycle, Pi.single_eq_of_ne hfe] using h

variable {G} in
/-- Evaluation of a `ℤ`-linear combination of fundamental cycles at any non-tree edge `f ∉ T`
recovers the coefficient of `f`. -/
private lemma fundamentalCycle_sum_apply_of_notMem {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (α : {e : G.Edge // e ∉ T} → ℤ) {f : G.Edge} (hf : f ∉ T) :
    (∑ e : {e : G.Edge // e ∉ T}, α e • hT.fundamentalCycle e.1 e.2).1 f = α ⟨f, hf⟩ := by
  have hcoe : (∑ e : {e : G.Edge // e ∉ T}, α e • hT.fundamentalCycle e.1 e.2).1 =
      ∑ e : {e : G.Edge // e ∉ T}, (α e • hT.fundamentalCycle e.1 e.2).1 :=
    map_sum G.firstHomology.subtype _ _
  rw [hcoe, Finset.sum_apply, Finset.sum_eq_single (⟨f, hf⟩ : {e : G.Edge // e ∉ T})]
  · simp
  · intro e _ hef
    have hne : f ≠ e.1 := fun h ↦ hef (Subtype.ext h.symm)
    simp [hT.fundamentalCycle_apply_of_notMem e.2 hf hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {G} in
/-- The linear equivalence identifying `H₁(G, ℤ)` with functions on the non-tree edges via
restriction and expansion in fundamental cycles. -/
noncomputable def IsSpanningTree.fundamentalEquiv {T : Finset G.Edge}
    (hT : G.IsSpanningTree T) : G.firstHomology ≃ₗ[ℤ] ({e : G.Edge // e ∉ T} → ℤ) where
  toFun γ e := γ.1 e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun α := ∑ e : {e : G.Edge // e ∉ T}, α e • hT.fundamentalCycle e.1 e.2
  left_inv γ := by
    apply Subtype.ext
    have hdiff : (∑ e : {e : G.Edge // e ∉ T}, γ.1 e.1 • hT.fundamentalCycle e.1 e.2).1 - γ.1 ∈
        G.firstHomology :=
      G.firstHomology.sub_mem
        (∑ e : {e : G.Edge // e ∉ T}, γ.1 e.1 • hT.fundamentalCycle e.1 e.2).2 γ.2
    have h0 : (∑ e : {e : G.Edge // e ∉ T}, γ.1 e.1 • hT.fundamentalCycle e.1 e.2).1 - γ.1 = 0 := by
      apply hT.2 _ hdiff
      intro f hf
      simp only [Pi.sub_apply]
      rw [fundamentalCycle_sum_apply_of_notMem hT (fun e ↦ γ.1 e.1) hf, sub_self]
    exact sub_eq_zero.mp h0
  right_inv α := by
    ext ⟨f, hf⟩
    exact fundamentalCycle_sum_apply_of_notMem hT α hf

variable {G} in
/-- The fundamental cycle `ℤ`-basis of `H₁(G, ℤ)` indexed by the non-tree edges `{e // e ∉ T}`. -/
noncomputable def IsSpanningTree.fundamentalBasis {T : Finset G.Edge} (hT : G.IsSpanningTree T) :
    Module.Basis {e : G.Edge // e ∉ T} ℤ G.firstHomology :=
  Module.Basis.ofEquivFun hT.fundamentalEquiv

variable {G} in
@[simp]
lemma IsSpanningTree.fundamentalBasis_apply {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (e : {e : G.Edge // e ∉ T}) :
    hT.fundamentalBasis e = hT.fundamentalCycle e.1 e.2 := by
  rw [fundamentalBasis, Module.Basis.coe_ofEquivFun]
  change ∑ f : {e : G.Edge // e ∉ T},
      (Pi.single e (1 : ℤ) : {e : G.Edge // e ∉ T} → ℤ) f • hT.fundamentalCycle f.1 f.2 =
    hT.fundamentalCycle e.1 e.2
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    simp [Pi.single_eq_of_ne hfe]
  · intro h
    exact absurd (Finset.mem_univ e) h

variable {G} in
@[simp]
lemma IsSpanningTree.fundamentalBasis_repr {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    (c : G.firstHomology) (e : {e : G.Edge // e ∉ T}) :
    (hT.fundamentalBasis.repr c) e = c.1 e.1 :=
  Module.Basis.ofEquivFun_repr_apply hT.fundamentalEquiv c e

/-- The first integral homology `H₁(G, ℤ)` is a free `ℤ`-module. -/
instance instModuleFreeFirstHomology : Module.Free ℤ G.firstHomology := by
  obtain ⟨T, hT⟩ := G.exists_spanningTree
  exact Module.Free.of_basis hT.fundamentalBasis

/-- The first integral homology `H₁(G, ℤ)` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteFirstHomology : Module.Finite ℤ G.firstHomology := by
  obtain ⟨T, hT⟩ := G.exists_spanningTree
  exact Module.Finite.of_basis hT.fundamentalBasis

/-- The rank of `H₁(G, ℤ)` equals the combinatorial first Betti number `b₁(G)`. -/
theorem finrank_firstHomology : Module.finrank ℤ G.firstHomology = G.firstBetti := by
  obtain ⟨T, hT⟩ := G.exists_spanningTree
  rw [Module.finrank_eq_card_basis hT.fundamentalBasis]
  have hcard : Fintype.card {e : G.Edge // e ∉ T} = Tᶜ.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext e
    simp
  rw [hcard, hT.compl_card_eq]

/-! ### 4. Arbitrary Edge-Subset Contraction `G / S` -/

/-- The equivalence relation identifying vertices in the same connected component of `(V(G), S)`. -/
abbrev contractSetoid (S : Finset G.Edge) : Setoid G.Vertex :=
  G.reachSetoid S

/-- The vertices of the contracted dual graph `G / S`: connected components of `(V(G), S)`. -/
abbrev ContractVertex (S : Finset G.Edge) : Type u :=
  Quotient (G.contractSetoid S)

/-- The edges of the contracted dual graph `G / S`: edges of `G` outside `S`. -/
abbrev ContractEdge (S : Finset G.Edge) : Type u :=
  {e : G.Edge // e ∉ S}

/-- Endpoints of a contracted edge `e ∈ S` map to the same vertex of `G / S`. -/
lemma quotient_mk_endpoint_eq_of_mem {S : Finset G.Edge} {e : G.Edge} (he : e ∈ S) (i j : Fin 2) :
    Quotient.mk (G.contractSetoid S) (G.endpoint e i) =
      Quotient.mk (G.contractSetoid S) (G.endpoint e j) := by
  have h : Quotient.mk (G.contractSetoid S) (G.endpoint e 0) =
      Quotient.mk (G.contractSetoid S) (G.endpoint e 1) :=
    Quotient.sound (.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩)
  fin_cases i <;> fin_cases j <;> simp [h]

/-- The connected subgraph of `(V(G), S)` corresponding to a single component `q`. -/
private noncomputable def contractComponent (S : Finset G.Edge) (q : G.ContractVertex S) :
    DualGraph.{u} Empty where
  Vertex := {v : G.Vertex // Quotient.mk (G.contractSetoid S) v = q}
  vertexNonempty := by
    obtain ⟨v, hv⟩ := Quotient.exists_rep q
    exact ⟨⟨v, hv⟩⟩
  Edge := {e : G.Edge // e ∈ S ∧ Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q}
  endpoint e i := ⟨G.endpoint e.1 i, (G.quotient_mk_endpoint_eq_of_mem e.2.1 i 0).trans e.2.2⟩
  genus v := G.genus v.1
  marking := Empty.elim
  connected := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    have hreach : Relation.ReflTransGen (G.EdgeAdj S) v w := Quotient.exact (hv.trans hw.symm)
    suffices ∀ a b, Relation.ReflTransGen (G.EdgeAdj S) a b →
        (ha : Quotient.mk (G.contractSetoid S) a = q) →
        (hb : Quotient.mk (G.contractSetoid S) b = q) →
        Relation.ReflTransGen
          (fun x y : {v : G.Vertex // Quotient.mk (G.contractSetoid S) v = q} ↦
            ∃ e : {e : G.Edge // e ∈ S ∧ Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q},
              ((⟨G.endpoint e.1 0, (G.quotient_mk_endpoint_eq_of_mem e.2.1 0 0).trans e.2.2⟩ = x ∧
                ⟨G.endpoint e.1 1, (G.quotient_mk_endpoint_eq_of_mem e.2.1 1 0).trans e.2.2⟩ = y) ∨
               (⟨G.endpoint e.1 0, (G.quotient_mk_endpoint_eq_of_mem e.2.1 0 0).trans e.2.2⟩ = y ∧
                ⟨G.endpoint e.1 1, (G.quotient_mk_endpoint_eq_of_mem e.2.1 1 0).trans e.2.2⟩ = x)))
          ⟨a, ha⟩ ⟨b, hb⟩ from this v w hreach hv hw
    intro a b hab ha hb
    induction hab with
    | refl => exact .refl
    | @tail c d hac hcd ih =>
      have hc : Quotient.mk (G.contractSetoid S) c = q :=
        (Quotient.sound hac).symm.trans ha
      obtain ⟨e, heS, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hcd
      · have he0 : Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q := h0 ▸ hc
        exact (ih hc).tail ⟨⟨e, heS, he0⟩, Or.inl ⟨Subtype.ext h0, Subtype.ext h1⟩⟩
      · have he0 : Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q := h0 ▸ hb
        exact (ih hc).tail ⟨⟨e, heS, he0⟩, Or.inr ⟨Subtype.ext h0, Subtype.ext h1⟩⟩

/-- Every contracted component `q` has at most `|E_q| + 1` vertices, so the component genus
formula is free of `ℕ`-subtraction truncation. -/
theorem card_compVert_le_card_compEdge_add_one (S : Finset G.Edge) (q : G.ContractVertex S) :
    (Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)).card ≤
      (S.filter (fun e : G.Edge ↦
        Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q)).card + 1 := by
  have h := (G.contractComponent S q).card_vertex_le_card_edge_add_one
  have hV : Fintype.card (G.contractComponent S q).Vertex =
      (Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)).card :=
    Fintype.card_subtype _
  have hE : Fintype.card (G.contractComponent S q).Edge =
      (S.filter (fun e : G.Edge ↦
        Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q)).card := by
    change Fintype.card
      {e : G.Edge // e ∈ S ∧ Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q} = _
    rw [Fintype.card_subtype]
    congr 1
    ext e
    simp
  rw [hV, hE] at h
  exact h

/-- The genus of a vertex `q` in the contracted graph `G / S`: the sum of the genera of the
vertices in `q` plus the first Betti number `|E_q| + 1 - |V_q|` of that component. -/
noncomputable def contractVertexGenus (S : Finset G.Edge) (q : G.ContractVertex S) : ℕ :=
  (∑ v ∈ Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q),
      G.genus v) +
    ((S.filter (fun e : G.Edge ↦ Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q)).card + 1 -
      (Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)).card)

/-- The dual graph `G / S` obtained by contracting an arbitrary edge subset `S ⊆ E(G)`. -/
noncomputable abbrev contractEdges (S : Finset G.Edge) : DualGraph.{u} ι where
  Vertex := G.ContractVertex S
  vertexNonempty := by
    obtain ⟨v⟩ := G.vertexNonempty
    exact ⟨Quotient.mk (G.contractSetoid S) v⟩
  Edge := G.ContractEdge S
  endpoint e i := Quotient.mk (G.contractSetoid S) (G.endpoint e.1 i)
  genus q := G.contractVertexGenus S q
  marking i := Quotient.mk (G.contractSetoid S) (G.marking i)
  connected := by
    refine G.connected_of_surjective
      (f := fun (e : G.ContractEdge S) i ↦ Quotient.mk (G.contractSetoid S) (G.endpoint e.1 i))
      (Quotient.mk (G.contractSetoid S)) Quotient.mk_surjective fun e ↦ ?_
    by_cases he : e ∈ S
    · exact Or.inl (G.quotient_mk_endpoint_eq_of_mem he 0 1)
    · exact Or.inr ⟨⟨e, he⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma endpoint_contractEdges (S : Finset G.Edge) (e : (G.contractEdges S).Edge) (i : Fin 2) :
    (G.contractEdges S).endpoint e i = Quotient.mk (G.contractSetoid S) (G.endpoint e.1 i) :=
  rfl

lemma genus_contractEdges (S : Finset G.Edge) (q : (G.contractEdges S).Vertex) :
    (G.contractEdges S).genus q = G.contractVertexGenus S q :=
  rfl

lemma marking_contractEdges (S : Finset G.Edge) (i : ι) :
    (G.contractEdges S).marking i = Quotient.mk (G.contractSetoid S) (G.marking i) :=
  rfl

/-- Contracting `S` leaves exactly `|E(G)| - |S|` edges. -/
lemma card_edge_contractEdges (S : Finset G.Edge) :
    Fintype.card (G.contractEdges S).Edge + S.card = Fintype.card G.Edge := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have := S.card_le_univ
  omega

/-- Contracting an arbitrary edge subset preserves the arithmetic genus. -/
@[simp]
theorem arithmeticGenus_contractEdges (S : Finset G.Edge) :
    (G.contractEdges S).arithmeticGenus = G.arithmeticGenus := by
  have hX := (G.contractEdges S).arithmeticGenus_add_card_vertex
  have hG := G.arithmeticGenus_add_card_vertex
  have hE := G.card_edge_contractEdges S
  have hq : ∀ q : (G.contractEdges S).Vertex,
      (G.contractEdges S).genus q +
        (Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)).card =
      (∑ v ∈ Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q),
          G.genus v) +
        (S.filter (fun e : G.Edge ↦
          Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q)).card + 1 := by
    intro q
    have hle := G.card_compVert_le_card_compEdge_add_one S q
    rw [genus_contractEdges, contractVertexGenus]
    omega
  have hV : ∑ q : (G.contractEdges S).Vertex,
      (Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)).card =
      Fintype.card G.Vertex :=
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
      (f := Quotient.mk (G.contractSetoid S)) (by simp)).symm.trans Finset.card_univ
  have hS : ∑ q : (G.contractEdges S).Vertex,
      (S.filter (fun e : G.Edge ↦
        Quotient.mk (G.contractSetoid S) (G.endpoint e 0) = q)).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ)
      (f := fun e : G.Edge ↦ Quotient.mk (G.contractSetoid S) (G.endpoint e 0)) (by simp)).symm
  have hsum : ∑ q : (G.contractEdges S).Vertex, (G.contractEdges S).genus q +
      Fintype.card G.Vertex =
      ∑ v : G.Vertex, G.genus v + S.card + Fintype.card (G.contractEdges S).Vertex := by
    have htot := Finset.sum_congr rfl fun q
      (_ : q ∈ (Finset.univ : Finset (G.contractEdges S).Vertex)) ↦ hq q
    simpa [Finset.sum_add_distrib, hV, hS, Finset.sum_fiberwise] using htot
  omega

/-- The chain-level contraction map `C₁(G, ℤ) → C₁(G/S, ℤ)` restricting a 1-chain to edges
outside `S`. -/
def contractChains (S : Finset G.Edge) :
    (G.Edge → ℤ) →ₗ[ℤ] ((G.contractEdges S).Edge → ℤ) where
  toFun c e := c e.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma contractChains_def (S : Finset G.Edge) (c : G.Edge → ℤ) :
    G.contractChains S c = fun e ↦ c e.1 :=
  rfl

@[simp, grind =]
lemma contractChains_apply (S : Finset G.Edge) (c : G.Edge → ℤ) (e : (G.contractEdges S).Edge) :
    G.contractChains S c e = c e.1 :=
  rfl

/-- The boundary of a contracted 1-chain at a vertex `q` of `G / S` equals the sum of the original
boundary over the vertices contracted to `q`. -/
theorem boundaryMap_contractChains (S : Finset G.Edge) (c : G.Edge → ℤ)
    (q : (G.contractEdges S).Vertex) :
    (G.contractEdges S).boundaryMap (G.contractChains S c) q =
      ∑ v ∈ Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q),
        G.boundaryMap c v := by
  let Vq : Finset G.Vertex :=
    Finset.univ.filter (fun v : G.Vertex ↦ Quotient.mk (G.contractSetoid S) v = q)
  rw [G.sum_boundaryMap_over_finset Vq c, ← Finset.sum_add_sum_compl S]
  have hS : ∑ e ∈ S,
      ((if G.endpoint e 1 ∈ Vq then c e else 0) -
        (if G.endpoint e 0 ∈ Vq then c e else 0)) = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have heq : Quotient.mk (G.contractSetoid S) (G.endpoint e 1) =
        Quotient.mk (G.contractSetoid S) (G.endpoint e 0) :=
      G.quotient_mk_endpoint_eq_of_mem he 1 0
    simp [Vq, heq]
  rw [hS, zero_add, boundaryMap_apply]
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans
    (Finset.sum_subtype Sᶜ (fun _ ↦ Finset.mem_compl)
      (fun e ↦ (if G.endpoint e 1 ∈ Vq then c e else 0) -
        (if G.endpoint e 0 ∈ Vq then c e else 0))).symm
  simp only [Vq, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The induced contraction homomorphism `H₁(G, ℤ) → H₁(G/S, ℤ)`. -/
noncomputable def contractHomology (S : Finset G.Edge) :
    G.firstHomology →ₗ[ℤ] (G.contractEdges S).firstHomology :=
  LinearMap.codRestrict (G.contractEdges S).firstHomology
    ((G.contractChains S).comp G.firstHomology.subtype)
    fun γ ↦ by
      rw [mem_firstHomology_iff]
      ext q
      rw [LinearMap.comp_apply, Submodule.coe_subtype, G.boundaryMap_contractChains S γ.1 q]
      have h0 : G.boundaryMap γ.1 = 0 := G.mem_firstHomology_iff.mp γ.2
      rw [h0]
      simp

@[simp, grind =]
lemma contractHomology_apply (S : Finset G.Edge) (γ : G.firstHomology)
    (e : (G.contractEdges S).Edge) : (G.contractHomology S γ).1 e = γ.1 e.1 :=
  rfl

/-- Lifting a spanning tree `T'` of `G / S` along a spanning forest `F` of `S` yields a spanning
tree `F ∪ T'` of `G`. -/
theorem isSpanningTree_union_lift (S : Finset G.Edge) {F : Finset G.Edge}
    (hFS : F ⊆ S) (hFacyc : G.IsAcyclicEdgeSet F)
    (hFreach : ∀ v w, Relation.ReflTransGen (G.EdgeAdj F) v w ↔
      Relation.ReflTransGen (G.EdgeAdj S) v w)
    {T' : Finset (G.contractEdges S).Edge} (hT' : (G.contractEdges S).IsSpanningTree T') :
    G.IsSpanningTree (F ∪ T'.image Subtype.val) := by
  let T : Finset G.Edge := F ∪ T'.image Subtype.val
  rw [G.isSpanningTree_iff_connected_card]
  refine ⟨?_, ?_⟩
  · intro v w
    have hq : Relation.ReflTransGen ((G.contractEdges S).EdgeAdj T')
        (Quotient.mk (G.contractSetoid S) v) (Quotient.mk (G.contractSetoid S) w) :=
      hT'.1 _ _
    suffices ∀ q₁ q₂, Relation.ReflTransGen ((G.contractEdges S).EdgeAdj T') q₁ q₂ →
        ∀ u₁ u₂, Quotient.mk (G.contractSetoid S) u₁ = q₁ →
          Quotient.mk (G.contractSetoid S) u₂ = q₂ →
          Relation.ReflTransGen (G.EdgeAdj T) u₁ u₂ from this _ _ hq v w rfl rfl
    intro q₁ q₂ hreach
    induction hreach with
    | refl =>
      intro u₁ u₂ h₁ h₂
      exact reach_mono Finset.subset_union_left
        ((hFreach u₁ u₂).mpr (Quotient.exact (h₁.trans h₂.symm)))
    | @tail qm q₂ _ hstep ih =>
      intro u₁ u₂ h₁ h₂
      obtain ⟨e, heT', ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hstep
      · have heT : e.1 ∈ T := Finset.mem_union_right F (Finset.mem_image_of_mem Subtype.val heT')
        have p₁ := ih u₁ (G.endpoint e.1 0) h₁ h0
        have p₂ : Relation.ReflTransGen (G.EdgeAdj T) (G.endpoint e.1 0) (G.endpoint e.1 1) :=
          .single ⟨e.1, heT, Or.inl ⟨rfl, rfl⟩⟩
        have p₃ : Relation.ReflTransGen (G.EdgeAdj T) (G.endpoint e.1 1) u₂ :=
          reach_mono Finset.subset_union_left
            ((hFreach _ _).mpr (Quotient.exact (h1.trans h₂.symm)))
        exact (p₁.trans p₂).trans p₃
      · have heT : e.1 ∈ T := Finset.mem_union_right F (Finset.mem_image_of_mem Subtype.val heT')
        have p₁ := ih u₁ (G.endpoint e.1 1) h₁ h1
        have p₂ : Relation.ReflTransGen (G.EdgeAdj T) (G.endpoint e.1 1) (G.endpoint e.1 0) :=
          .single ⟨e.1, heT, Or.inr ⟨rfl, rfl⟩⟩
        have p₃ : Relation.ReflTransGen (G.EdgeAdj T) (G.endpoint e.1 0) u₂ :=
          reach_mono Finset.subset_union_left
            ((hFreach _ _).mpr (Quotient.exact (h0.trans h₂.symm)))
        exact (p₁.trans p₂).trans p₃
  · have hdisj : Disjoint F (T'.image Subtype.val) := by
      rw [Finset.disjoint_left]
      intro e heF heIm
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp heIm
      exact e'.2 (hFS heF)
    have hcardT : (F ∪ T'.image Subtype.val).card = F.card + T'.card := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective T' Subtype.val_injective]
    have hFcard := (G.card_vertex_eq_numComp_add_card_iff F).mpr hFacyc
    have hnc : G.numComp F = G.numComp S := G.numComp_eq_of_reach_iff hFreach
    have hT'card : T'.card + 1 = G.numComp S := hT'.card_eq
    omega

/-- An uncontracted edge belongs to `F ∪ T'.image Subtype.val` (with `F ⊆ S`) iff it belongs to
`T'`. -/
lemma mem_union_lift_iff_of_subset (S : Finset G.Edge) {F : Finset G.Edge} (hFS : F ⊆ S)
    (T' : Finset (G.contractEdges S).Edge) (e : (G.contractEdges S).Edge) :
    e.1 ∈ F ∪ T'.image Subtype.val ↔ e ∈ T' := by
  simp only [Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (heF | ⟨f, hfT', hfe⟩)
    · exact absurd (hFS heF) e.2
    · exact (Subtype.ext hfe) ▸ hfT'
  · intro heT'
    exact Or.inr ⟨e, heT', rfl⟩

/-- Contracting `S` sends the fundamental cycle of a non-tree uncontracted edge `e ∉ T'` to its
fundamental cycle in `G / S`, whenever every uncontracted edge of `T` lies in `T'`. -/
theorem contractHomology_fundamentalCycle_of_notMem (S : Finset G.Edge)
    {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {T' : Finset (G.contractEdges S).Edge} (hT' : (G.contractEdges S).IsSpanningTree T')
    (hTT' : ∀ f : (G.contractEdges S).Edge, f.1 ∈ T → f ∈ T')
    (e : (G.contractEdges S).Edge) (he : e ∉ T') :
    G.contractHomology S (hT.fundamentalCycle e.1 (fun h ↦ he (hTT' e h))) =
      hT'.fundamentalCycle e he := by
  apply Subtype.ext
  refine hT'.fundamentalCycle_unique he (G.contractHomology S _).2 ?_ ?_
  · intro f hfe hfT'
    have hfT : f.1 ∉ T := fun h ↦ hfT' (hTT' f h)
    have hne : f.1 ≠ e.1 := fun h ↦ hfe (Subtype.ext h)
    exact hT.fundamentalCycle_apply_of_notMem (fun h ↦ he (hTT' e h)) hfT hne
  · exact hT.fundamentalCycle_apply_self e.1 (fun h ↦ he (hTT' e h))

/-- Contracting `S` annihilates the fundamental cycle of any contracted non-tree edge `e ∈ S \ T`,
whenever every uncontracted edge of `T` lies in `T'`. -/
theorem contractHomology_fundamentalCycle_of_mem (S : Finset G.Edge)
    {T : Finset G.Edge} (hT : G.IsSpanningTree T)
    {T' : Finset (G.contractEdges S).Edge} (hT' : (G.contractEdges S).IsSpanningTree T')
    (hTT' : ∀ f : (G.contractEdges S).Edge, f.1 ∈ T → f ∈ T')
    {e : G.Edge} (heS : e ∈ S) (he : e ∉ T) :
    G.contractHomology S (hT.fundamentalCycle e he) = 0 := by
  apply Subtype.ext
  refine hT'.2 _ (G.contractHomology S _).2 fun f hfT' ↦ ?_
  have hfT : f.1 ∉ T := fun h ↦ hfT' (hTT' f h)
  have hne : f.1 ≠ e := fun h ↦ f.2 (h ▸ heS)
  exact hT.fundamentalCycle_apply_of_notMem he hfT hne

/-- The homology contraction map `H₁(G, ℤ) → H₁(G/S, ℤ)` is surjective. -/
theorem contractHomology_surjective (S : Finset G.Edge) :
    Function.Surjective (G.contractHomology S) := by
  obtain ⟨F, hFS, hFacyc, hFreach⟩ := G.exists_spanningForest S
  obtain ⟨T', hT'⟩ := (G.contractEdges S).exists_spanningTree
  have hT := G.isSpanningTree_union_lift S hFS hFacyc hFreach hT'
  have hTT' : ∀ f : (G.contractEdges S).Edge, f.1 ∈ F ∪ T'.image Subtype.val → f ∈ T' :=
    fun f hf ↦ (G.mem_union_lift_iff_of_subset S hFS T' f).mp hf
  intro γ
  refine ⟨∑ e : {e : (G.contractEdges S).Edge // e ∉ T'},
      γ.1 e.1 • hT.fundamentalCycle e.1.1 (fun h ↦ e.2 (hTT' e.1 h)), ?_⟩
  rw [map_sum]
  calc ∑ e : {e : (G.contractEdges S).Edge // e ∉ T'},
        G.contractHomology S (γ.1 e.1 • hT.fundamentalCycle e.1.1 (fun h ↦ e.2 (hTT' e.1 h)))
      = ∑ e : {e : (G.contractEdges S).Edge // e ∉ T'},
          γ.1 e.1 • hT'.fundamentalCycle e.1 e.2 := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [map_zsmul, G.contractHomology_fundamentalCycle_of_notMem S hT hT' hTT' e.1 e.2]
    _ = γ := hT'.fundamentalEquiv.left_inv γ

/-- When edges in `S` have zero length and `ℓ₀` restricts `ℓ` to uncontracted edges, contraction
preserves the integration pairing on `H₁`. -/
theorem cyclePairing_contractHomology (S : Finset G.Edge)
    (ℓ : G.Edge → ℝ) (ℓ₀ : (G.contractEdges S).Edge → ℝ)
    (hS : ∀ e ∈ S, ℓ e = 0)
    (hℓ : ∀ e : (G.contractEdges S).Edge, ℓ₀ e = ℓ e.1)
    (γ₁ γ₂ : G.firstHomology) :
    (G.contractEdges S).cyclePairing ℓ₀ (G.contractHomology S γ₁) (G.contractHomology S γ₂) =
      G.cyclePairing ℓ γ₁ γ₂ := by
  rw [cyclePairing_apply, cyclePairing_apply]
  rw [← Finset.sum_add_sum_compl S]
  have hzero : ∑ e ∈ S, (γ₁.1 e : ℝ) * (γ₂.1 e : ℝ) * ℓ e = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp [hS e he]
  rw [hzero, zero_add]
  refine (Finset.sum_congr rfl fun e _ ↦ ?_).trans
    (Finset.sum_subtype Sᶜ (fun _ ↦ Finset.mem_compl)
      (fun e ↦ (γ₁.1 e : ℝ) * (γ₂.1 e : ℝ) * ℓ e)).symm
  rw [contractHomology_apply, contractHomology_apply, hℓ]

/-! ### 5. Concrete Witness: The 2-Cycle `TauCeti.DualGraph.cycle 2` -/

/-- A cycle graph of any positive length `r` has first Betti number `1`. -/
theorem firstBetti_cycle (r : ℕ) [NeZero r] : (cycle r).firstBetti = 1 := by
  have h := (cycle r).firstBetti_add_card_vertex
  change (cycle r).firstBetti + Fintype.card (ZMod r) = Fintype.card (ZMod r) + 1 at h
  omega

/-- The 2-cycle `cycle 2` has first homology of `ℤ`-rank `1`. -/
theorem finrank_firstHomology_cycle_two :
    Module.finrank ℤ (cycle 2).firstHomology = 1 := by
  rw [finrank_firstHomology, firstBetti_cycle]

/-- The singleton `{0}` is a spanning tree of `cycle 2`. -/
theorem isSpanningTree_cycle_two_singleton_zero :
    (cycle 2).IsSpanningTree ({(0 : ZMod 2)} : Finset (cycle 2).Edge) := by
  rw [(cycle 2).isSpanningTree_iff_connected_card]
  refine ⟨fun v w ↦ ?_, by decide⟩
  fin_cases v <;> fin_cases w
  · exact .refl
  · exact .single ⟨0, Finset.mem_singleton_self 0, Or.inl ⟨rfl, rfl⟩⟩
  · exact .single ⟨0, Finset.mem_singleton_self 0, Or.inr ⟨rfl, rfl⟩⟩
  · exact .refl

/-- For the spanning tree `{0}` of `cycle 2`, the fundamental cycle of the non-tree edge `1` is the
constant `1` 1-chain. -/
theorem fundamentalCycle_cycle_two :
    (isSpanningTree_cycle_two_singleton_zero.fundamentalCycle (1 : ZMod 2) (by decide)).1 =
      fun _ ↦ 1 := by
  symm
  refine isSpanningTree_cycle_two_singleton_zero.fundamentalCycle_unique (by decide) ?_ ?_ rfl
  · rw [mem_firstHomology_iff]
    ext v
    fin_cases v <;> decide
  · intro f hf1 hf0
    fin_cases f
    · exact absurd (Finset.mem_singleton_self 0) hf0
    · exact absurd rfl hf1

end TauCeti.DualGraph

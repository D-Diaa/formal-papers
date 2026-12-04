module

public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hypergraphs: Basic Theory, Degrees, Codegrees, Links, Shadows, and Linearity

This module develops the general theory of `r`-uniform hypergraphs on an arbitrary vertex type
`V : Type u` whose hyperedges form a `Set (Finset V)` of `r`-element subsets, together with
computable `Finset`-level APIs on finite vertex types and canonical bridges to `SimpleGraph V`,
Mathlib's `Hypergraph V`, and `TauCeti.UniformHypergraph r V`.

## Main declarations

- `Combinatorics.UniformHypergraph`: an `r`-uniform hypergraph on `V : Type u`.
- `Combinatorics.UniformHypergraph.edgeFinset`: the `Finset` of hyperedges on `[Fintype V]`.
- `Combinatorics.UniformHypergraph.equivSimpleGraph`: equivalence
  `UniformHypergraph V 2 ≃ SimpleGraph V`.
- `Combinatorics.UniformHypergraph.ofTauCeti`, `Combinatorics.UniformHypergraph.toTauCeti`,
  `Combinatorics.UniformHypergraph.toHypergraph`: canonical bridges to `TauCeti` and `Mathlib`.
- `Combinatorics.UniformHypergraph.IsPartite`, `Combinatorics.UniformHypergraph.completePartite`:
  `r`-partite uniform hypergraphs and their edge-count bound.
- `Combinatorics.UniformHypergraph.vertexDegree`, `Combinatorics.UniformHypergraph.codegree`:
  vertex degrees, `s`-set codegrees, and their double-counting identities.
- `Combinatorics.UniformHypergraph.induce`, `Combinatorics.UniformHypergraph.restrict`,
  `Combinatorics.UniformHypergraph.linkHypergraph`: induced subhypergraphs and `(r - 1)`-uniform
  vertex links.
- `Combinatorics.UniformHypergraph.lowerShadow`: the `(r - 1)`-uniform lower shadow with the
  local Lubell–Yamamoto–Meshalkin (LYM) inequality.
- `Combinatorics.UniformHypergraph.IsLinear`: linear uniform hypergraphs with degree and Steiner
  pair-packing edge bounds.
- `Combinatorics.UniformHypergraph.fanoHypergraph`: the 7-vertex 3-uniform Fano plane witness.
-/

universe u

public section

namespace Combinatorics

/-- An `r`-uniform hypergraph on a vertex type `V`, given by a set of `r`-element finite subsets
of `V`. -/
@[ext]
structure UniformHypergraph (V : Type u) (r : ℕ) where
  /-- The set of hyperedges of the uniform hypergraph. -/
  edges : Set (Finset V)
  /-- Every hyperedge has cardinality `r`. -/
  edge_card : ∀ ⦃e : Finset V⦄, e ∈ edges → e.card = r

namespace UniformHypergraph

variable {V : Type u} {r : ℕ}

/-! ### Basic Lattice and Order Structure -/

/-- Every uniform hypergraph has `r`-sized edge set in the sense of `Set.Sized`. -/
theorem sized_edges (H : UniformHypergraph V r) : H.edges.Sized r :=
  fun _ he ↦ H.edge_card he

/-- Partial order on `r`-uniform hypergraphs given by inclusion of edge sets. -/
instance instPartialOrder : PartialOrder (UniformHypergraph V r) where
  le H₁ H₂ := H₁.edges ⊆ H₂.edges
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm _ _ h₁ h₂ := UniformHypergraph.ext (Set.Subset.antisymm h₁ h₂)

/-- Definitional characterization of the subhypergraph order `H₁ ≤ H₂`. -/
lemma le_def (H₁ H₂ : UniformHypergraph V r) : (H₁ ≤ H₂) = (H₁.edges ⊆ H₂.edges) := by rfl

@[simp, grind =]
theorem le_iff_edges_subset {H₁ H₂ : UniformHypergraph V r} :
    H₁ ≤ H₂ ↔ H₁.edges ⊆ H₂.edges := by rfl

/-- The empty `r`-uniform hypergraph on `V`. -/
instance instBot : Bot (UniformHypergraph V r) where
  bot := ⟨∅, fun _ h ↦ h.elim⟩

/-- The complete `r`-uniform hypergraph on `V`, containing all `r`-element finite subsets. -/
instance instTop : Top (UniformHypergraph V r) where
  top := ⟨{e : Finset V | e.card = r}, fun _ h ↦ h⟩

/-- Bounded order structure on `r`-uniform hypergraphs on `V`. -/
instance instBoundedOrder : BoundedOrder (UniformHypergraph V r) where
  bot_le _ := Set.empty_subset _
  le_top H _ he := H.edge_card he

/-- Lattice structure on `r`-uniform hypergraphs given by union and intersection of edge sets. -/
instance instLattice : Lattice (UniformHypergraph V r) where
  sup H₁ H₂ := ⟨H₁.edges ∪ H₂.edges, fun _ h ↦ h.elim (H₁.edge_card ·) (H₂.edge_card ·)⟩
  inf H₁ H₂ := ⟨H₁.edges ∩ H₂.edges, fun _ h ↦ H₁.edge_card h.1⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂

@[simp, grind =]
theorem edges_bot : (⊥ : UniformHypergraph V r).edges = ∅ := by rfl

@[simp, grind =]
theorem edges_top : (⊤ : UniformHypergraph V r).edges = {e : Finset V | e.card = r} := by rfl

/-- A finite vertex subset belongs to the complete `r`-uniform hypergraph if and only if its
cardinality is `r`. -/
theorem mem_edges_top {e : Finset V} :
    e ∈ (⊤ : UniformHypergraph V r).edges ↔ e.card = r := by rfl

@[simp, grind =]
theorem edges_sup (H₁ H₂ : UniformHypergraph V r) :
    (H₁ ⊔ H₂).edges = H₁.edges ∪ H₂.edges := by rfl

@[simp, grind =]
theorem edges_inf (H₁ H₂ : UniformHypergraph V r) :
    (H₁ ⊓ H₂).edges = H₁.edges ∩ H₂.edges := by rfl

/-- Decidability of edge membership for the empty hypergraph `⊥`. -/
instance instDecidablePredMemEdgesBot :
    DecidablePred (· ∈ (⊥ : UniformHypergraph V r).edges) :=
  fun e ↦ isFalse (Set.notMem_empty e)

/-- Decidability of edge membership for the complete hypergraph `⊤`. -/
instance instDecidablePredMemEdgesTop :
    DecidablePred (· ∈ (⊤ : UniformHypergraph V r).edges) :=
  fun e ↦ inferInstanceAs (Decidable (e.card = r))

/-! ### Finite Edge Finset API -/

/-- The `Finset` of hyperedges of a uniform hypergraph on a finite vertex type `V`. -/
def edgeFinset [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    Finset (Finset V) :=
  (Finset.univ.powersetCard r).filter (· ∈ H.edges)

/-- Definitional unfolding of `edgeFinset`. -/
lemma edgeFinset_def [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    H.edgeFinset = (Finset.univ.powersetCard r).filter (· ∈ H.edges) := by rfl

@[simp, grind =]
theorem mem_edgeFinset_iff [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)]
    {e : Finset V} :
    e ∈ H.edgeFinset ↔ e ∈ H.edges := by
  simp only [edgeFinset, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨H.edge_card h, h⟩⟩

@[simp]
theorem coe_edgeFinset [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    (H.edgeFinset : Set (Finset V)) = H.edges := by
  ext e
  exact mem_edgeFinset_iff H

/-- The edge `Finset` of an `r`-uniform hypergraph is `r`-sized. -/
theorem sized_edgeFinset [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    (H.edgeFinset : Set (Finset V)).Sized r := by
  rw [coe_edgeFinset]
  exact H.sized_edges

/-- Every hyperedge in `H.edgeFinset` lies in `Finset.univ.powersetCard r`. -/
theorem edgeFinset_subset_powersetCard [Fintype V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.edgeFinset ⊆ (Finset.univ : Finset V).powersetCard r :=
  Finset.filter_subset _ _

/-- Monotonicity of `edgeFinset` with respect to the subhypergraph order. -/
theorem edgeFinset_mono [Fintype V] {H₁ H₂ : UniformHypergraph V r}
    [DecidablePred (· ∈ H₁.edges)] [DecidablePred (· ∈ H₂.edges)] (h : H₁ ≤ H₂) :
    H₁.edgeFinset ⊆ H₂.edgeFinset := by
  intro e he
  exact (mem_edgeFinset_iff H₂).mpr (h ((mem_edgeFinset_iff H₁).mp he))

@[simp]
theorem edgeFinset_bot [Fintype V] :
    (⊥ : UniformHypergraph V r).edgeFinset = ∅ := by
  ext e
  simp

@[simp]
theorem edgeFinset_top [Fintype V] :
    (⊤ : UniformHypergraph V r).edgeFinset = (Finset.univ : Finset V).powersetCard r := by
  ext e
  simp

/-- The number of hyperedges of an `r`-uniform hypergraph on `V` is at most `C(|V|, r)`. -/
theorem card_edgeFinset_le [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    H.edgeFinset.card ≤ (Fintype.card V).choose r := by
  calc H.edgeFinset.card
      ≤ ((Finset.univ : Finset V).powersetCard r).card :=
        Finset.card_le_card (edgeFinset_subset_powersetCard H)
    _ = (Fintype.card V).choose r := by
        rw [Finset.card_powersetCard, Finset.card_univ]

/-- The complete `r`-uniform hypergraph on `V` has exactly `C(|V|, r)` hyperedges. -/
theorem card_edgeFinset_top [Fintype V] :
    (⊤ : UniformHypergraph V r).edgeFinset.card = (Fintype.card V).choose r := by
  rw [edgeFinset_top, Finset.card_powersetCard, Finset.card_univ]

/-! ### Canonical Bridges to `Hypergraph`, `TauCeti.UniformHypergraph`, and `SimpleGraph` -/

/-- Convert an `r`-uniform hypergraph on `V` into a Mathlib `Hypergraph V` with vertex set
`Set.univ`. -/
def toHypergraph (H : UniformHypergraph V r) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := (fun e : Finset V ↦ (e : Set V)) '' H.edges
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `toHypergraph`. -/
lemma toHypergraph_def (H : UniformHypergraph V r) :
    H.toHypergraph =
      ⟨Set.univ, (fun e : Finset V ↦ (e : Set V)) '' H.edges, fun _ _ ↦ Set.subset_univ _⟩ := by
  rfl

@[simp, grind =]
theorem toHypergraph_vertexSet (H : UniformHypergraph V r) :
    H.toHypergraph.vertexSet = Set.univ := by rfl

@[simp, grind =]
theorem coe_mem_toHypergraph_edgeSet (H : UniformHypergraph V r) {e : Finset V} :
    (e : Set V) ∈ H.toHypergraph.edgeSet ↔ e ∈ H.edges := by
  constructor
  · rintro ⟨f, hf, hfe⟩
    exact Finset.coe_injective hfe ▸ hf
  · exact fun he ↦ ⟨e, he, rfl⟩

/-- Convert a finite `TauCeti.UniformHypergraph r V` into a
`Combinatorics.UniformHypergraph V r`. -/
def ofTauCeti (H : TauCeti.UniformHypergraph r V) : UniformHypergraph V r where
  edges := (H.edges : Set (Finset V))
  edge_card _ he := H.edge_card _ he

/-- Definitional unfolding of `ofTauCeti`. -/
lemma ofTauCeti_def (H : TauCeti.UniformHypergraph r V) :
    ofTauCeti H = ⟨(H.edges : Set (Finset V)), fun _ he ↦ H.edge_card _ he⟩ := by rfl

@[simp, grind =]
theorem mem_edges_ofTauCeti (H : TauCeti.UniformHypergraph r V) {e : Finset V} :
    e ∈ (ofTauCeti H).edges ↔ e ∈ H.edges := by rfl

/-- Decidability of edge membership for `ofTauCeti H`. -/
instance instDecidablePredMemEdgesOfTauCeti [DecidableEq V] (H : TauCeti.UniformHypergraph r V) :
    DecidablePred (· ∈ (ofTauCeti H).edges) :=
  fun e ↦ inferInstanceAs (Decidable (e ∈ H.edges))

@[simp]
theorem edgeFinset_ofTauCeti [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V) :
    (ofTauCeti H).edgeFinset = H.edges := by
  ext e
  simp

/-- Convert a `Combinatorics.UniformHypergraph V r` on a finite vertex type into a
`TauCeti.UniformHypergraph r V`. -/
def toTauCeti [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    TauCeti.UniformHypergraph r V where
  edges := H.edgeFinset
  edge_card _ he := H.edge_card ((mem_edgeFinset_iff H).mp he)

/-- Definitional unfolding of `toTauCeti`. -/
lemma toTauCeti_def [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    H.toTauCeti = ⟨H.edgeFinset, fun _ he ↦ H.edge_card ((mem_edgeFinset_iff H).mp he)⟩ := by rfl

@[simp, grind =]
theorem edges_toTauCeti [Fintype V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    H.toTauCeti.edges = H.edgeFinset := by rfl

@[simp]
theorem ofTauCeti_toTauCeti [Fintype V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    ofTauCeti H.toTauCeti = H := by
  ext e
  simp

@[simp]
theorem toTauCeti_ofTauCeti [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V) :
    (ofTauCeti H).toTauCeti = H := by
  ext e
  simp

/-- Equivalence between `Combinatorics.UniformHypergraph V r` and `TauCeti.UniformHypergraph r V`
when `V` is finite. -/
noncomputable def equivTauCeti [Fintype V] :
    UniformHypergraph V r ≃ TauCeti.UniformHypergraph r V where
  toFun H := by
    classical
    exact H.toTauCeti
  invFun := ofTauCeti
  left_inv H := by
    classical
    ext e
    simp
  right_inv H := by
    classical
    ext e
    simp

@[simp]
theorem equivTauCeti_apply [Fintype V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    equivTauCeti H = H.toTauCeti := by
  classical
  ext e
  simp [equivTauCeti]

@[simp]
theorem mem_edges_equivTauCeti [Fintype V] (H : UniformHypergraph V r) {e : Finset V} :
    e ∈ (equivTauCeti H).edges ↔ e ∈ H.edges := by
  classical
  simp [equivTauCeti]

@[simp]
theorem equivTauCeti_symm_apply [Fintype V] (H : TauCeti.UniformHypergraph r V) :
    equivTauCeti.symm H = ofTauCeti H := by rfl

/-- The `SimpleGraph V` associated with a `2`-uniform hypergraph on `V`. -/
def toSimpleGraph (H : UniformHypergraph V 2) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ ⟨he.1, he.2.2, he.2.1⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `toSimpleGraph`. -/
lemma toSimpleGraph_adj_def (H : UniformHypergraph V 2) (u v : V) :
    H.toSimpleGraph.Adj u v = (u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e) := by rfl

/-- In a `2`-uniform hypergraph with decidable equality on `V`, two vertices are adjacent in
`H.toSimpleGraph` if and only if they are distinct and their pair is a hyperedge. -/
@[simp, grind =]
theorem toSimpleGraph_adj_iff [DecidableEq V] (H : UniformHypergraph V 2) {u v : V} :
    H.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ({u, v} : Finset V) ∈ H.edges := by
  constructor
  · rintro ⟨huv, e, he, hu, hv⟩
    refine ⟨huv, ?_⟩
    have hsub : ({u, v} : Finset V) ⊆ e := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard : ({u, v} : Finset V).card = e.card := by
      rw [Finset.card_pair huv, H.edge_card he]
    rwa [Finset.eq_of_subset_of_card_le hsub hcard.ge]
  · rintro ⟨huv, he⟩
    exact ⟨huv, {u, v}, he, by simp, by simp⟩

/-- The `2`-uniform hypergraph associated with a `SimpleGraph V`. -/
def ofSimpleGraph (G : SimpleGraph V) : UniformHypergraph V 2 where
  edges := {e : Finset V | ∃ u v : V, G.Adj u v ∧ (e : Set V) = {u, v}}
  edge_card e he := by
    classical
    rcases he with ⟨u, v, hadj, hset⟩
    have heq : e = ({u, v} : Finset V) := by
      apply Finset.coe_injective
      simpa using hset
    rw [heq, Finset.card_pair (G.ne_of_adj hadj)]

/-- Definitional unfolding of `ofSimpleGraph`. -/
lemma ofSimpleGraph_edges_def (G : SimpleGraph V) :
    (ofSimpleGraph G).edges =
      {e : Finset V | ∃ u v : V, G.Adj u v ∧ (e : Set V) = {u, v}} := by rfl

@[simp, grind =]
theorem pair_mem_ofSimpleGraph_edges [DecidableEq V] (G : SimpleGraph V) {u v : V} :
    ({u, v} : Finset V) ∈ (ofSimpleGraph G).edges ↔ G.Adj u v := by
  constructor
  · rintro ⟨a, b, hab, hset⟩
    have hu : u ∈ ({a, b} : Set V) := by
      rw [← hset]
      simp
    have hv : v ∈ ({a, b} : Set V) := by
      rw [← hset]
      simp
    have ha : a ∈ ({u, v} : Set V) := by
      have : a ∈ (({u, v} : Finset V) : Set V) := by rw [hset]; simp
      simpa using this
    have hb : b ∈ ({u, v} : Set V) := by
      have : b ∈ (({u, v} : Finset V) : Set V) := by rw [hset]; simp
      simpa using this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv ha hb
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rcases hb with rfl | rfl
      · exact (G.ne_of_adj hab rfl).elim
      · exact (G.ne_of_adj hab rfl).elim
    · exact hab
    · exact hab.symm
    · rcases ha with rfl | rfl
      · exact (G.ne_of_adj hab rfl).elim
      · exact (G.ne_of_adj hab rfl).elim
  · intro h
    exact ⟨u, v, h, by simp⟩

/-- Canonical equivalence between `2`-uniform hypergraphs on `V` and simple graphs on `V`,
valid for an arbitrary (possibly infinite) vertex type `V`. -/
def equivSimpleGraph (V : Type u) : UniformHypergraph V 2 ≃ SimpleGraph V where
  toFun := toSimpleGraph
  invFun := ofSimpleGraph
  left_inv H := by
    classical
    ext e
    constructor
    · rintro ⟨u, v, hadj, hset⟩
      have heq : e = ({u, v} : Finset V) := Finset.coe_injective (by simpa using hset)
      rw [heq]
      exact ((toSimpleGraph_adj_iff H).mp hadj).2
    · intro he
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (H.edge_card he)
      exact ⟨u, v, (toSimpleGraph_adj_iff H).mpr ⟨huv, he⟩, by simp⟩
  right_inv G := by
    classical
    ext u v
    rw [toSimpleGraph_adj_iff, pair_mem_ofSimpleGraph_edges]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

@[simp]
theorem equivSimpleGraph_apply (H : UniformHypergraph V 2) :
    equivSimpleGraph V H = H.toSimpleGraph := by rfl

@[simp]
theorem equivSimpleGraph_symm_apply (G : SimpleGraph V) :
    (equivSimpleGraph V).symm G = ofSimpleGraph G := by rfl

/-! ### `r`-Partite Uniform Hypergraphs -/

/-- A map `f : V → Fin r` is a valid `r`-partition of an `r`-uniform hypergraph `H` if `f` is
injective on every hyperedge (equivalently, every hyperedge meets each color class in a unique
vertex). -/
def IsPartitePartition (H : UniformHypergraph V r) (f : V → Fin r) : Prop :=
  ∀ ⦃e : Finset V⦄, e ∈ H.edges → Set.InjOn f (e : Set V)

/-- Definitional unfolding of `IsPartitePartition`. -/
lemma isPartitePartition_def (H : UniformHypergraph V r) (f : V → Fin r) :
    H.IsPartitePartition f = ∀ ⦃e : Finset V⦄, e ∈ H.edges → Set.InjOn f (e : Set V) := by rfl

@[simp, grind =]
theorem isPartitePartition_iff {H : UniformHypergraph V r} {f : V → Fin r} :
    H.IsPartitePartition f ↔ ∀ ⦃e : Finset V⦄, e ∈ H.edges → Set.InjOn f (e : Set V) := by rfl

/-- An `r`-uniform hypergraph `H` is `r`-partite if its vertex set admits a partition into `r`
classes such that every hyperedge contains one vertex from each class. -/
def IsPartite (H : UniformHypergraph V r) : Prop :=
  ∃ f : V → Fin r, H.IsPartitePartition f

/-- Definitional unfolding of `IsPartite`. -/
lemma isPartite_def (H : UniformHypergraph V r) :
    H.IsPartite = ∃ f : V → Fin r, H.IsPartitePartition f := by rfl

@[simp, grind =]
theorem isPartite_iff {H : UniformHypergraph V r} :
    H.IsPartite ↔ ∃ f : V → Fin r, H.IsPartitePartition f := by rfl

/-- In an `r`-uniform hypergraph, `f : V → Fin r` is injective on every hyperedge if and only if
every hyperedge intersects each of the `r` fibers of `f` in a unique vertex. -/
theorem isPartitePartition_iff_existsUnique {H : UniformHypergraph V r} {f : V → Fin r} :
    H.IsPartitePartition f ↔ ∀ ⦃e : Finset V⦄, e ∈ H.edges → ∀ i : Fin r, ∃! v ∈ e, f v = i := by
  classical
  constructor
  · intro hf e he i
    have hinj : Set.InjOn f (e : Set V) := hf he
    have himg_card : (e.image f).card = Fintype.card (Fin r) := by
      rw [Finset.card_image_of_injOn hinj, H.edge_card he, Fintype.card_fin]
    have himg_eq : e.image f = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    have hi : i ∈ e.image f := by
      rw [himg_eq]
      exact Finset.mem_univ i
    obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp hi
    exact ⟨v, ⟨hv, hfv⟩, fun w ⟨hw, hfw⟩ ↦ hinj hw hv (hfw.trans hfv.symm)⟩
  · intro h e he u hu v hv huv
    obtain ⟨w, _, huniq⟩ := h he (f u)
    have huw : u = w := huniq u ⟨hu, rfl⟩
    have hvw : v = w := huniq v ⟨hv, huv.symm⟩
    exact huw.trans hvw.symm

/-- The complete `r`-partite hypergraph determined by a partition `f : V → Fin r`. -/
def completePartite (f : V → Fin r) : UniformHypergraph V r where
  edges := {e : Finset V | e.card = r ∧ Set.InjOn f (e : Set V)}
  edge_card _ h := h.1

/-- Definitional unfolding of `completePartite`. -/
lemma completePartite_edges_def (f : V → Fin r) :
    (completePartite f).edges = {e : Finset V | e.card = r ∧ Set.InjOn f (e : Set V)} := by rfl

@[simp, grind =]
theorem mem_edges_completePartite {f : V → Fin r} {e : Finset V} :
    e ∈ (completePartite f).edges ↔ e.card = r ∧ Set.InjOn f (e : Set V) := by rfl

/-- The complete `r`-partite hypergraph for `f` is `r`-partite with partition `f`. -/
theorem isPartitePartition_completePartite (f : V → Fin r) :
    (completePartite f).IsPartitePartition f :=
  fun _ he ↦ he.2

/-- The complete `r`-partite hypergraph for `f` is `r`-partite. -/
theorem isPartite_completePartite (f : V → Fin r) : (completePartite f).IsPartite :=
  ⟨f, isPartitePartition_completePartite f⟩

/-- A hypergraph admits `f` as an `r`-partition if and only if it is a subhypergraph of
`completePartite f`. -/
theorem isPartitePartition_iff_le_completePartite {H : UniformHypergraph V r} {f : V → Fin r} :
    H.IsPartitePartition f ↔ H ≤ completePartite f := by
  constructor
  · intro h e he
    exact ⟨H.edge_card he, h he⟩
  · intro h e he
    exact (h he).2

/-- A `2`-uniform hypergraph is `2`-partite if and only if its associated simple graph is
`2`-colorable (bipartite). -/
theorem isPartite_iff_toSimpleGraph_colorable {H : UniformHypergraph V 2} :
    H.IsPartite ↔ H.toSimpleGraph.Colorable 2 := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v hadj
    rcases hadj with ⟨huv, e, he, hu, hv⟩
    intro hEq
    exact huv (hf he hu hv hEq)
  · rintro ⟨c⟩
    refine ⟨c, ?_⟩
    intro e he u hu v hv hEq
    by_contra huv
    have hadj : H.toSimpleGraph.Adj u v := ⟨huv, e, he, hu, hv⟩
    exact c.valid hadj hEq

/-- The number of hyperedges in an `r`-partite hypergraph with partition `f : V → Fin r` is at most
the product of the part sizes. -/
theorem card_edgeFinset_le_prod_of_isPartitePartition [Fintype V]
    {H : UniformHypergraph V r} [DecidablePred (· ∈ H.edges)]
    {f : V → Fin r} (hf : H.IsPartitePartition f) :
    H.edgeFinset.card ≤ ∏ i : Fin r, (Finset.univ.filter fun v : V ↦ f v = i).card := by
  classical
  let parts : Fin r → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ f v = i
  have huniq := isPartitePartition_iff_existsUnique.mp hf
  let φ : H.edgeFinset → (i : Fin r) → parts i := fun ⟨e, he⟩ i ↦
    let hex := huniq ((mem_edgeFinset_iff H).mp he) i
    ⟨hex.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex.choose_spec.1.2⟩⟩
  have hinj : Function.Injective φ := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hφ
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have h1 := congrFun hφ (f v)
      have hv1 : (φ ⟨e₁, he₁⟩ (f v)).1 = v := by
        have hex := huniq ((mem_edgeFinset_iff H).mp he₁) (f v)
        exact (hex.choose_spec.2 v ⟨hv, rfl⟩).symm
      have hv2 : (φ ⟨e₂, he₂⟩ (f v)).1 ∈ e₂ :=
        (huniq ((mem_edgeFinset_iff H).mp he₂) (f v)).choose_spec.1.1
      have hval : (φ ⟨e₁, he₁⟩ (f v)).1 = (φ ⟨e₂, he₂⟩ (f v)).1 := congrArg Subtype.val h1
      rw [hv1] at hval
      exact hval ▸ hv2
    · intro hv
      have h1 := congrFun hφ (f v)
      have hv2 : (φ ⟨e₂, he₂⟩ (f v)).1 = v := by
        have hex := huniq ((mem_edgeFinset_iff H).mp he₂) (f v)
        exact (hex.choose_spec.2 v ⟨hv, rfl⟩).symm
      have hv1 : (φ ⟨e₁, he₁⟩ (f v)).1 ∈ e₁ :=
        (huniq ((mem_edgeFinset_iff H).mp he₁) (f v)).choose_spec.1.1
      have hval : (φ ⟨e₁, he₁⟩ (f v)).1 = (φ ⟨e₂, he₂⟩ (f v)).1 := congrArg Subtype.val h1
      rw [hv2] at hval
      exact hval ▸ hv1
  calc H.edgeFinset.card
      = Fintype.card H.edgeFinset := (Fintype.card_coe _).symm
    _ ≤ Fintype.card ((i : Fin r) → parts i) := Fintype.card_le_of_injective φ hinj
    _ = ∏ i : Fin r, Fintype.card (parts i) := Fintype.card_pi
    _ = ∏ i : Fin r, (parts i).card := by
        congr 1 with i
        exact Fintype.card_coe (parts i)

/-! ### Vertex Degrees, Codegrees, and Double-Counting Identities -/

/-- The degree of a vertex `v` in a finite `r`-uniform hypergraph `H`: the number of hyperedges
containing `v`. -/
def vertexDegree [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (v : V) : ℕ :=
  (H.edgeFinset.filter (v ∈ ·)).card

/-- Definitional unfolding of `vertexDegree`. -/
lemma vertexDegree_def [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (v : V) :
    H.vertexDegree v = (H.edgeFinset.filter (v ∈ ·)).card := by rfl

/-- The codegree of a finite vertex set `S` in a finite `r`-uniform hypergraph `H`: the number of
hyperedges containing `S`. -/
def codegree [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (S : Finset V) : ℕ :=
  (H.edgeFinset.filter (S ⊆ ·)).card

/-- Definitional unfolding of `codegree`. -/
lemma codegree_def [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (S : Finset V) :
    H.codegree S = (H.edgeFinset.filter (S ⊆ ·)).card := by rfl

@[simp, grind =]
theorem codegree_singleton [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (v : V) :
    H.codegree {v} = H.vertexDegree v := by
  simp [codegree, vertexDegree]

@[simp, grind =]
theorem codegree_empty [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.codegree ∅ = H.edgeFinset.card := by
  simp [codegree]

@[simp]
theorem vertexDegree_bot [Fintype V] [DecidableEq V] (v : V) :
    (⊥ : UniformHypergraph V r).vertexDegree v = 0 := by
  simp [vertexDegree]

@[simp]
theorem codegree_bot [Fintype V] [DecidableEq V] (S : Finset V) :
    (⊥ : UniformHypergraph V r).codegree S = 0 := by
  simp [codegree]

/-- Monotonicity of `codegree` with respect to the subhypergraph order. -/
theorem codegree_mono [Fintype V] [DecidableEq V] {H₁ H₂ : UniformHypergraph V r}
    [DecidablePred (· ∈ H₁.edges)] [DecidablePred (· ∈ H₂.edges)]
    (h : H₁ ≤ H₂) (S : Finset V) :
    H₁.codegree S ≤ H₂.codegree S := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (edgeFinset_mono h))

/-- Monotonicity of `vertexDegree` with respect to the subhypergraph order. -/
theorem vertexDegree_mono [Fintype V] [DecidableEq V] {H₁ H₂ : UniformHypergraph V r}
    [DecidablePred (· ∈ H₁.edges)] [DecidablePred (· ∈ H₂.edges)]
    (h : H₁ ≤ H₂) (v : V) :
    H₁.vertexDegree v ≤ H₂.vertexDegree v := by
  simpa using codegree_mono h {v}

/-- Antitonicity of `codegree` with respect to subset inclusion of `S`. -/
theorem codegree_anti [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) :
    H.codegree S₂ ≤ H.codegree S₁ := by
  refine Finset.card_le_card fun e he ↦ ?_
  simp only [Finset.mem_filter] at he ⊢
  exact ⟨he.1, h.trans he.2⟩

/-- Any vertex subset of cardinality strictly exceeding `r` has codegree `0`. -/
theorem codegree_eq_zero_of_lt [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] {S : Finset V} (hS : r < S.card) :
    H.codegree S = 0 := by
  rw [codegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e he hSe
  have hle : S.card ≤ e.card := Finset.card_le_card hSe
  have hcard : e.card = r := H.edge_card ((mem_edgeFinset_iff H).mp he)
  omega

/-- The codegree of an `s`-subset `S` in the complete `r`-uniform hypergraph on `V` is
`C(|V| - |S|, r - |S|)` whenever `|S| ≤ r`. -/
theorem codegree_top [Fintype V] [DecidableEq V] {S : Finset V} (hS : S.card ≤ r) :
    (⊤ : UniformHypergraph V r).codegree S = (Fintype.card V - S.card).choose (r - S.card) := by
  rw [codegree, edgeFinset_top]
  have hbij :
      (((Finset.univ : Finset V).powersetCard r).filter (S ⊆ ·)).card =
        ((Finset.univ \ S).powersetCard (r - S.card)).card := by
    refine Finset.card_bij (fun e _ ↦ e \ S) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he
      refine Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _), ?_⟩
      rw [Finset.card_sdiff_of_subset he.2, he.1]
    · intro e₁ he₁ e₂ he₂ hEq
      simp only [Finset.mem_filter] at he₁ he₂
      have h1 : e₁ \ S ∪ S = e₁ := Finset.sdiff_union_of_subset he₁.2
      have h2 : e₂ \ S ∪ S = e₂ := Finset.sdiff_union_of_subset he₂.2
      rw [← h1, ← h2, hEq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      have hdisj : Disjoint t S :=
        Finset.disjoint_left.mpr fun x hx hxs ↦ (Finset.mem_sdiff.mp (ht.1 hx)).2 hxs
      refine ⟨t ∪ S, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, ht.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ]

/-- The degree of any vertex in the complete `r`-uniform hypergraph on `V` is
`C(|V| - 1, r - 1)` when `1 ≤ r`. -/
theorem vertexDegree_top [Fintype V] [DecidableEq V] (hr : 1 ≤ r) (v : V) :
    (⊤ : UniformHypergraph V r).vertexDegree v = (Fintype.card V - 1).choose (r - 1) := by
  rw [← codegree_singleton, codegree_top (by simpa using hr), Finset.card_singleton]

/-- Codegree double-counting identity: summing `H.codegree S` over all `s`-element subsets `S` of
`V` equals `C(r, s) * |E(H)|`. -/
theorem sum_codegree_powersetCard [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (s : ℕ) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard s, H.codegree S =
      r.choose s * H.edgeFinset.card := by
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (S e : Finset V) ↦ S ⊆ e)
    (s := (Finset.univ : Finset V).powersetCard s) (t := H.edgeFinset)
  have hLHS :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard s,
        (H.edgeFinset.bipartiteAbove (fun S e ↦ S ⊆ e) S).card =
      ∑ S ∈ (Finset.univ : Finset V).powersetCard s, H.codegree S := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rfl
  have hRHS :
      ∑ e ∈ H.edgeFinset,
        (((Finset.univ : Finset V).powersetCard s).bipartiteBelow (fun S e ↦ S ⊆ e) e).card =
      r.choose s * H.edgeFinset.card := by
    have hterm :
        ∀ e ∈ H.edgeFinset,
          (((Finset.univ : Finset V).powersetCard s).bipartiteBelow (fun S e ↦ S ⊆ e) e).card =
            r.choose s := by
      intro e he
      have hfilt :
          ((Finset.univ : Finset V).powersetCard s).filter (· ⊆ e) = e.powersetCard s := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
      change (((Finset.univ : Finset V).powersetCard s).filter (· ⊆ e)).card = r.choose s
      rw [hfilt, Finset.card_powersetCard, H.edge_card ((mem_edgeFinset_iff H).mp he)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hLHS, hdc, hRHS]

/-- Handshaking lemma for `r`-uniform hypergraphs: the sum of vertex degrees equals `r * |E(H)|`. -/
theorem sum_vertexDegree [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    ∑ v : V, H.vertexDegree v = r * H.edgeFinset.card := by
  have h1 := sum_codegree_powersetCard H 1
  rw [Nat.choose_one_right] at h1
  have hsum :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard 1, H.codegree S =
        ∑ v : V, H.vertexDegree v := by
    rw [Finset.powersetCard_one, Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp
  rw [← hsum, h1]

/-! ### Induced Subhypergraphs, Restrictions, and Vertex Links -/

/-- The subhypergraph of `H` induced on a subset `S : Set V`, with vertex type `S`. -/
def induce (H : UniformHypergraph V r) (S : Set V) : UniformHypergraph S r where
  edges := {e : Finset S | e.map (Function.Embedding.subtype (· ∈ S)) ∈ H.edges}
  edge_card e he := by
    have hcard := H.edge_card he
    simpa using hcard

/-- Definitional unfolding of `induce`. -/
lemma induce_edges_def (H : UniformHypergraph V r) (S : Set V) :
    (H.induce S).edges = {e : Finset S | e.map (Function.Embedding.subtype (· ∈ S)) ∈ H.edges} := by
  rfl

@[simp, grind =]
theorem mem_induce_edges (H : UniformHypergraph V r) (S : Set V) {e : Finset S} :
    e ∈ (H.induce S).edges ↔ e.map (Function.Embedding.subtype (· ∈ S)) ∈ H.edges := by rfl

/-- Decidability of edge membership for `H.induce S`. -/
instance instDecidablePredMemEdgesInduce (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (S : Set V) :
    DecidablePred (· ∈ (H.induce S).edges) :=
  fun e ↦ inferInstanceAs (Decidable (e.map (Function.Embedding.subtype (· ∈ S)) ∈ H.edges))

/-- The spanning restriction of `H` retaining only hyperedges contained in `S : Set V`. -/
def restrict (H : UniformHypergraph V r) (S : Set V) : UniformHypergraph V r where
  edges := {e ∈ H.edges | (e : Set V) ⊆ S}
  edge_card _ he := H.edge_card he.1

/-- Definitional unfolding of `restrict`. -/
lemma restrict_edges_def (H : UniformHypergraph V r) (S : Set V) :
    (H.restrict S).edges = {e ∈ H.edges | (e : Set V) ⊆ S} := by rfl

@[simp, grind =]
theorem mem_restrict_edges (H : UniformHypergraph V r) (S : Set V) {e : Finset V} :
    e ∈ (H.restrict S).edges ↔ e ∈ H.edges ∧ (e : Set V) ⊆ S := by rfl

/-- Restricting a hypergraph yields a subhypergraph. -/
theorem restrict_le (H : UniformHypergraph V r) (S : Set V) :
    H.restrict S ≤ H :=
  fun _ he ↦ he.1

/-- The `(r - 1)`-uniform link hypergraph of a vertex `v` in `H`, whose edges are the sets `f`
not containing `v` such that `insert v f ∈ H.edges`. -/
def linkHypergraph [DecidableEq V] (H : UniformHypergraph V r) (v : V) :
    UniformHypergraph V (r - 1) where
  edges := {f : Finset V | v ∉ f ∧ insert v f ∈ H.edges}
  edge_card f hf := by
    have hcard : (insert v f).card = r := H.edge_card hf.2
    rw [Finset.card_insert_of_notMem hf.1] at hcard
    omega

/-- Definitional unfolding of `linkHypergraph`. -/
lemma linkHypergraph_edges_def [DecidableEq V] (H : UniformHypergraph V r) (v : V) :
    (H.linkHypergraph v).edges = {f : Finset V | v ∉ f ∧ insert v f ∈ H.edges} := by rfl

@[simp, grind =]
theorem mem_linkHypergraph_edges [DecidableEq V] (H : UniformHypergraph V r) (v : V)
    {f : Finset V} :
    f ∈ (H.linkHypergraph v).edges ↔ v ∉ f ∧ insert v f ∈ H.edges := by rfl

/-- Decidability of edge membership for `H.linkHypergraph v`. -/
instance instDecidablePredMemEdgesLink [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (v : V) :
    DecidablePred (· ∈ (H.linkHypergraph v).edges) :=
  fun f ↦ inferInstanceAs (Decidable (v ∉ f ∧ insert v f ∈ H.edges))

/-- The number of edges of the link hypergraph at `v` equals the vertex degree of `v`. -/
@[simp]
theorem card_edgeFinset_linkHypergraph [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] (v : V) :
    (H.linkHypergraph v).edgeFinset.card = H.vertexDegree v := by
  rw [vertexDegree]
  refine Finset.card_bij (fun f _ ↦ insert v f) ?_ ?_ ?_
  · intro f hf
    rw [mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf
    exact Finset.mem_filter.mpr ⟨(mem_edgeFinset_iff H).mpr hf.2, Finset.mem_insert_self v f⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf₁ hf₂
    have := congrArg (fun s ↦ s.erase v) hEq
    simpa [Finset.erase_insert hf₁.1, Finset.erase_insert hf₂.1] using this
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨e.erase v, ?_, Finset.insert_erase he.2⟩
    rw [mem_edgeFinset_iff, mem_linkHypergraph_edges]
    refine ⟨Finset.notMem_erase v e, ?_⟩
    rw [Finset.insert_erase he.2]
    exact (mem_edgeFinset_iff H).mp he.1

/-- For any vertex set `S` not containing `v`, the codegree of `S` in `H.linkHypergraph v` equals
the codegree of `insert v S` in `H`. -/
theorem codegree_linkHypergraph [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] {v : V} {S : Finset V} (hv : v ∉ S) :
    (H.linkHypergraph v).codegree S = H.codegree (insert v S) := by
  rw [codegree, codegree]
  refine Finset.card_bij (fun f _ ↦ insert v f) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf
    exact Finset.mem_filter.mpr
      ⟨(mem_edgeFinset_iff H).mpr hf.1.2, Finset.insert_subset_insert v hf.2⟩
  · intro f₁ hf₁ f₂ hf₂ hEq
    rw [Finset.mem_filter, mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf₁ hf₂
    have := congrArg (fun s ↦ s.erase v) hEq
    simpa [Finset.erase_insert hf₁.1.1, Finset.erase_insert hf₂.1.1] using this
  · intro e he
    rw [Finset.mem_filter] at he
    have hve : v ∈ e := he.2 (Finset.mem_insert_self v S)
    refine ⟨e.erase v, ?_, Finset.insert_erase hve⟩
    rw [Finset.mem_filter, mem_edgeFinset_iff, mem_linkHypergraph_edges]
    refine ⟨⟨Finset.notMem_erase v e, ?_⟩, ?_⟩
    · rw [Finset.insert_erase hve]
      exact (mem_edgeFinset_iff H).mp he.1
    · intro x hx
      refine Finset.mem_erase.mpr ⟨fun hxv ↦ hv (hxv ▸ hx), he.2 (Finset.mem_insert_of_mem hx)⟩

/-! ### Lower Shadow and Local LYM Inequality -/

/-- The `(r - 1)`-uniform lower shadow `∂H` of an `r`-uniform hypergraph `H`, whose hyperedges are
the `(r - 1)`-element subsets obtained by deleting a single vertex from a hyperedge of `H`. -/
def lowerShadow [DecidableEq V] (H : UniformHypergraph V r) : UniformHypergraph V (r - 1) where
  edges := {t : Finset V | ∃ e ∈ H.edges, ∃ v ∈ e, e.erase v = t}
  edge_card t ht := by
    rcases ht with ⟨e, he, v, hv, rfl⟩
    rw [Finset.card_erase_of_mem hv, H.edge_card he]

/-- Definitional unfolding of `lowerShadow`. -/
lemma lowerShadow_edges_def [DecidableEq V] (H : UniformHypergraph V r) :
    H.lowerShadow.edges = {t : Finset V | ∃ e ∈ H.edges, ∃ v ∈ e, e.erase v = t} := by rfl

@[simp, grind =]
theorem mem_lowerShadow_edges [DecidableEq V] (H : UniformHypergraph V r) {t : Finset V} :
    t ∈ H.lowerShadow.edges ↔ ∃ e ∈ H.edges, ∃ v ∈ e, e.erase v = t := by rfl

/-- Characterization of the lower shadow via vertex insertion. -/
theorem mem_lowerShadow_edges_iff_insert [DecidableEq V] (H : UniformHypergraph V r)
    {t : Finset V} :
    t ∈ H.lowerShadow.edges ↔ ∃ v ∉ t, insert v t ∈ H.edges := by
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨v, Finset.notMem_erase v e, by rwa [Finset.insert_erase hv]⟩
  · rintro ⟨v, hvt, he⟩
    exact ⟨insert v t, he, v, Finset.mem_insert_self v t, Finset.erase_insert hvt⟩

/-- Decidability of edge membership for `H.lowerShadow` on a finite vertex type. -/
instance instDecidablePredMemEdgesLowerShadow [Fintype V] [DecidableEq V]
    (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)] :
    DecidablePred (· ∈ H.lowerShadow.edges) :=
  fun t ↦ decidable_of_iff (∃ v : V, v ∉ t ∧ insert v t ∈ H.edges)
    (mem_lowerShadow_edges_iff_insert H).symm

/-- Monotonicity of the lower shadow with respect to subhypergraph inclusion. -/
theorem lowerShadow_mono [DecidableEq V] {H₁ H₂ : UniformHypergraph V r} (h : H₁ ≤ H₂) :
    H₁.lowerShadow ≤ H₂.lowerShadow := by
  rintro t ⟨e, he, v, hv, rfl⟩
  exact ⟨e, h he, v, hv, rfl⟩

/-- On a finite vertex type, the edge `Finset` of `H.lowerShadow` agrees with Mathlib's
`Finset.shadow H.edgeFinset`. -/
@[simp]
theorem edgeFinset_lowerShadow [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.lowerShadow.edgeFinset = Finset.shadow H.edgeFinset := by
  ext t
  rw [mem_edgeFinset_iff, mem_lowerShadow_edges, Finset.mem_shadow_iff]
  constructor
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨e, (mem_edgeFinset_iff H).mpr he, v, hv, rfl⟩
  · rintro ⟨e, he, v, hv, rfl⟩
    exact ⟨e, (mem_edgeFinset_iff H).mp he, v, hv, rfl⟩

/-- Local Lubell–Yamamoto–Meshalkin (LYM) inequality in multiplicative form:
`|E(H)| * r ≤ |E(∂H)| * (|V| - r + 1)`. -/
theorem local_lym_mul [Fintype V] [DecidableEq V] (H : UniformHypergraph V r)
    [DecidablePred (· ∈ H.edges)] :
    H.edgeFinset.card * r ≤ H.lowerShadow.edgeFinset.card * (Fintype.card V - r + 1) := by
  rw [edgeFinset_lowerShadow]
  exact Finset.local_lubell_yamamoto_meshalkin_inequality_mul (sized_edgeFinset H)

/-- Local Lubell–Yamamoto–Meshalkin (LYM) inequality in normalized density form:
`|E(H)| / C(|V|, r) ≤ |E(∂H)| / C(|V|, r - 1)` for `1 ≤ r ≤ |V|`. -/
theorem local_lym_div {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Fintype V] [DecidableEq V] (H : UniformHypergraph V r) [DecidablePred (· ∈ H.edges)]
    (hr : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    (H.edgeFinset.card : 𝕜) / ((Fintype.card V).choose r : 𝕜) ≤
      (H.lowerShadow.edgeFinset.card : 𝕜) / ((Fintype.card V).choose (r - 1) : 𝕜) := by
  have hpos_r : (0 : 𝕜) < ((Fintype.card V).choose r : 𝕜) :=
    Nat.cast_pos.mpr (Nat.choose_pos hrn)
  have hpos_r1 : (0 : 𝕜) < ((Fintype.card V).choose (r - 1) : 𝕜) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hr_pos : (0 : 𝕜) < (r : 𝕜) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hpos_r hpos_r1]
  have hcho : (Fintype.card V).choose r * r =
      (Fintype.card V).choose (r - 1) * (Fintype.card V - r + 1) := by
    have h := Nat.choose_succ_right_eq (Fintype.card V) (r - 1)
    have hr1 : r - 1 + 1 = r := Nat.sub_add_cancel hr
    have hsub : Fintype.card V - (r - 1) = Fintype.card V - r + 1 := by omega
    rw [hr1, hsub] at h
    exact h
  have hmul : H.edgeFinset.card * (Fintype.card V).choose (r - 1) * r ≤
      H.lowerShadow.edgeFinset.card * (Fintype.card V).choose r * r := by
    calc H.edgeFinset.card * (Fintype.card V).choose (r - 1) * r
        = (H.edgeFinset.card * r) * (Fintype.card V).choose (r - 1) := by ring
      _ ≤ (H.lowerShadow.edgeFinset.card * (Fintype.card V - r + 1)) *
            (Fintype.card V).choose (r - 1) :=
          Nat.mul_le_mul_right _ (local_lym_mul H)
      _ = H.lowerShadow.edgeFinset.card *
            ((Fintype.card V).choose (r - 1) * (Fintype.card V - r + 1)) := by ring
      _ = H.lowerShadow.edgeFinset.card * ((Fintype.card V).choose r * r) := by rw [← hcho]
      _ = H.lowerShadow.edgeFinset.card * (Fintype.card V).choose r * r := by ring
  have hcast :
      ((H.edgeFinset.card : 𝕜) * ((Fintype.card V).choose (r - 1) : 𝕜)) * (r : 𝕜) ≤
        ((H.lowerShadow.edgeFinset.card : 𝕜) * ((Fintype.card V).choose r : 𝕜)) * (r : 𝕜) := by
    exact_mod_cast hmul
  exact le_of_mul_le_mul_right hcast hr_pos

/-! ### Linear Uniform Hypergraphs and Degree / Steiner Edge Bounds -/

/-- An `r`-uniform hypergraph is *linear* if any two distinct hyperedges intersect in at most one
vertex. -/
def IsLinear (H : UniformHypergraph V r) : Prop :=
  ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
    e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Subsingleton

/-- Definitional unfolding of `IsLinear`. -/
lemma isLinear_def (H : UniformHypergraph V r) :
    H.IsLinear =
      ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
        e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Subsingleton := by rfl

/-- Linearity in terms of finite intersection cardinality `|e₁ ∩ e₂| ≤ 1`. -/
theorem isLinear_iff_card_inter_le_one [DecidableEq V] {H : UniformHypergraph V r} :
    H.IsLinear ↔
      ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
        e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ ?_, fun h e₁ he₁ e₂ he₂ hne ↦ ?_⟩
  · exact Finset.card_le_one.mpr fun a ha b hb ↦
      h he₁ he₂ hne (by simpa using ha) (by simpa using hb)
  · intro a ha b hb
    exact Finset.card_le_one.mp (h he₁ he₂ hne)
      a (Finset.mem_inter.mpr ⟨ha.1, ha.2⟩) b (Finset.mem_inter.mpr ⟨hb.1, hb.2⟩)

/-- Linearity of `H` agrees with Mathlib's `Hypergraph.IsLinear` on `H.toHypergraph`. -/
theorem isLinear_iff_toHypergraph_isLinear {H : UniformHypergraph V r} :
    H.IsLinear ↔ H.toHypergraph.IsLinear := by
  rw [Hypergraph.isLinear_def]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hne
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, rfl⟩
    exact h he₁ he₂ fun hEq ↦ hne (congrArg (fun e : Finset V ↦ (e : Set V)) hEq)
  · intro h e₁ he₁ e₂ he₂ hne
    exact h ((coe_mem_toHypergraph_edgeSet H).mpr he₁)
      ((coe_mem_toHypergraph_edgeSet H).mpr he₂)
      (fun hEq ↦ hne (Finset.coe_injective hEq))

/-- Linearity is hereditary under taking subhypergraphs. -/
theorem IsLinear.anti {H₁ H₂ : UniformHypergraph V r} (h : H₁ ≤ H₂) (hlin : H₂.IsLinear) :
    H₁.IsLinear :=
  fun _ he₁ _ he₂ hne ↦ hlin (h he₁) (h he₂) hne

/-- In a linear hypergraph, any two distinct vertices lie in at most one common hyperedge. -/
theorem IsLinear.codegree_pair_le_one [Fintype V] [DecidableEq V] {H : UniformHypergraph V r}
    [DecidablePred (· ∈ H.edges)] (hlin : H.IsLinear) {u v : V} (huv : u ≠ v) :
    H.codegree {u, v} ≤ 1 := by
  rw [codegree]
  refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  rw [Finset.mem_filter] at he₁ he₂
  by_contra hne
  have hu : u ∈ (e₁ : Set V) ∩ (e₂ : Set V) :=
    ⟨he₁.2 (Finset.mem_insert_self u {v}), he₂.2 (Finset.mem_insert_self u {v})⟩
  have hv : v ∈ (e₁ : Set V) ∩ (e₂ : Set V) :=
    ⟨he₁.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)),
     he₂.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
  exact huv (hlin ((mem_edgeFinset_iff H).mp he₁.1) ((mem_edgeFinset_iff H).mp he₂.1) hne hu hv)

/-- Degree bound for linear `r`-uniform hypergraphs: `(r - 1) * deg_H(v) ≤ |V| - 1`. -/
theorem IsLinear.vertexDegree_mul_le [Fintype V] [DecidableEq V] {H : UniformHypergraph V r}
    [DecidablePred (· ∈ H.edges)] (hlin : H.IsLinear) (v : V) :
    (r - 1) * H.vertexDegree v ≤ Fintype.card V - 1 := by
  rw [← card_edgeFinset_linkHypergraph H v]
  let L := (H.linkHypergraph v).edgeFinset
  have hdisj : (L : Set (Finset V)).PairwiseDisjoint id := by
    intro f₁ hf₁ f₂ hf₂ hne
    rw [Finset.mem_coe, mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf₁ hf₂
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have hne_ins : insert v f₁ ≠ insert v f₂ := by
      intro hEq
      have := congrArg (fun s ↦ s.erase v) hEq
      exact hne (by simpa [Finset.erase_insert hf₁.1, Finset.erase_insert hf₂.1] using this)
    have hv_inter : v ∈ ((insert v f₁ : Finset V) : Set V) ∩ ((insert v f₂ : Finset V) : Set V) :=
      ⟨Finset.mem_insert_self v f₁, Finset.mem_insert_self v f₂⟩
    have hw_inter : w ∈ ((insert v f₁ : Finset V) : Set V) ∩ ((insert v f₂ : Finset V) : Set V) :=
      ⟨Finset.mem_insert_of_mem hw₁, Finset.mem_insert_of_mem hw₂⟩
    have hwv : w = v := hlin hf₁.2 hf₂.2 hne_ins hw_inter hv_inter
    exact hf₁.1 (hwv ▸ hw₁)
  have hsub : L.biUnion id ⊆ (Finset.univ : Finset V).erase v := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨f, hf, hwf⟩
    rw [mem_edgeFinset_iff, mem_linkHypergraph_edges] at hf
    exact Finset.mem_erase.mpr ⟨fun hwv ↦ hf.1 (hwv ▸ hwf), Finset.mem_univ w⟩
  have hcard_union : (L.biUnion id).card = (r - 1) * L.card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ f ∈ L, (id f).card = r - 1 := fun f hf ↦
      (H.linkHypergraph v).edge_card ((mem_edgeFinset_iff _).mp hf)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  calc (r - 1) * L.card
      = (L.biUnion id).card := hcard_union.symm
    _ ≤ ((Finset.univ : Finset V).erase v).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

/-- Steiner pair-packing bound for linear `r`-uniform hypergraphs:
`C(r, 2) * |E(H)| ≤ C(|V|, 2)`. -/
theorem IsLinear.choose_two_mul_card_edgeFinset_le [Fintype V]
    {H : UniformHypergraph V r} [DecidablePred (· ∈ H.edges)] (hlin : H.IsLinear) :
    r.choose 2 * H.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← sum_codegree_powersetCard H 2]
  calc ∑ S ∈ (Finset.univ : Finset V).powersetCard 2, H.codegree S
      ≤ ∑ _S ∈ (Finset.univ : Finset V).powersetCard 2, 1 := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
        exact hlin.codegree_pair_le_one huv
    _ = ((Finset.univ : Finset V).powersetCard 2).card := by simp
    _ = (Fintype.card V).choose 2 := by
        rw [Finset.card_powersetCard, Finset.card_univ]

/-- Expanded Steiner edge bound for linear `r`-uniform hypergraphs:
`r * (r - 1) * |E(H)| ≤ |V| * (|V| - 1)`. -/
theorem IsLinear.mul_card_edgeFinset_le [Fintype V]
    {H : UniformHypergraph V r} [DecidablePred (· ∈ H.edges)] (hlin : H.IsLinear) :
    r * (r - 1) * H.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  have h := hlin.choose_two_mul_card_edgeFinset_le
  have hr : 2 * r.choose 2 = r * (r - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
  have hn : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (Fintype.card V)).two_dvd
  nlinarith

/-! ### Non-Degenerate Witnesses -/

/-- The `Finset` of the 7 lines of the Fano plane on `Fin 7`. -/
def fanoEdgeFinset : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- Definitional unfolding of `fanoEdgeFinset`. -/
lemma fanoEdgeFinset_def :
    fanoEdgeFinset =
      {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}} := by rfl

/-- The Fano plane as a `3`-uniform hypergraph on `Fin 7`. -/
def fanoHypergraph : UniformHypergraph (Fin 7) 3 where
  edges := (fanoEdgeFinset : Set (Finset (Fin 7)))
  edge_card := by
    intro e he
    simp only [fanoEdgeFinset, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Edge membership characterization for `fanoHypergraph`. -/
@[simp]
theorem mem_edges_fanoHypergraph {e : Finset (Fin 7)} :
    e ∈ fanoHypergraph.edges ↔ e ∈ fanoEdgeFinset := by rfl

/-- Decidability of edge membership for `fanoHypergraph`. -/
instance instDecidablePredMemEdgesFano :
    DecidablePred (· ∈ fanoHypergraph.edges) :=
  fun e ↦ inferInstanceAs (Decidable (e ∈ fanoEdgeFinset))

@[simp]
theorem edgeFinset_fanoHypergraph : fanoHypergraph.edgeFinset = fanoEdgeFinset := by
  ext e
  rw [mem_edgeFinset_iff]
  rfl

/-- The Fano plane has `7` hyperedges. -/
theorem card_edgeFinset_fanoHypergraph : fanoHypergraph.edgeFinset.card = 7 := by
  rw [edgeFinset_fanoHypergraph]
  decide

/-- The Fano plane is a linear `3`-uniform hypergraph. -/
theorem isLinear_fanoHypergraph : fanoHypergraph.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  change e₁ ∈ fanoEdgeFinset at he₁
  change e₂ ∈ fanoEdgeFinset at he₂
  simp only [fanoEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
  rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- Every vertex of the Fano plane has degree `3`, attaining the linear degree bound
`(3 - 1) * 3 = 7 - 1`. -/
theorem vertexDegree_fanoHypergraph (v : Fin 7) : fanoHypergraph.vertexDegree v = 3 := by
  rw [vertexDegree, edgeFinset_fanoHypergraph]
  revert v
  decide

/-- The complete `3`-uniform hypergraph on `Fin 4` is not linear. -/
theorem not_isLinear_top_three_fin4 : ¬ (⊤ : UniformHypergraph (Fin 4) 3).IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro h
  have h1 : ({0, 1, 2} : Finset (Fin 4)) ∈ (⊤ : UniformHypergraph (Fin 4) 3).edges := by decide
  have h2 : ({0, 1, 3} : Finset (Fin 4)) ∈ (⊤ : UniformHypergraph (Fin 4) 3).edges := by decide
  have hne : ({0, 1, 2} : Finset (Fin 4)) ≠ ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hle := h h1 h2 hne
  have hcard : (({0, 1, 2} : Finset (Fin 4)) ∩ {0, 1, 3}).card = 2 := by decide
  omega

/-- The complete `3`-uniform hypergraph on `Fin 4` is not `3`-partite. -/
theorem not_isPartite_top_three_fin4 : ¬ (⊤ : UniformHypergraph (Fin 4) 3).IsPartite := by
  rintro ⟨f, hf⟩
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨u, v, huv, hne⟩ := hnotinj
  obtain ⟨w, hwu, hwv⟩ : ∃ w : Fin 4, w ≠ u ∧ w ≠ v := by
    have hcard : (({u, v} : Finset (Fin 4))ᶜ).card = 2 := by
      rw [Finset.card_compl, Finset.card_pair hne]
      simp
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (({u, v} : Finset (Fin 4))ᶜ).card)
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  let e : Finset (Fin 4) := {u, v, w}
  have he_card : e.card = 3 := by
    simp [e, Finset.card_insert_of_notMem, hne, hwu.symm, hwv.symm]
  have he_mem : e ∈ (⊤ : UniformHypergraph (Fin 4) 3).edges := he_card
  have hu : u ∈ (e : Set (Fin 4)) := by simp [e]
  have hv : v ∈ (e : Set (Fin 4)) := by simp [e]
  exact hne (hf he_mem hu hv huv)

/-- Non-degenerate `3`-partite witness on `Fin 6` with partition `i ↦ i mod 3` and `8` edges. -/
theorem exists_isPartite_three_fin6_nonempty :
    ∃ H : UniformHypergraph (Fin 6) 3, H.IsPartite ∧ H.edges.Nonempty := by
  let f : Fin 6 → Fin 3 := fun i ↦ ⟨i.1 % 3, Nat.mod_lt _ (by omega)⟩
  refine ⟨completePartite f, isPartite_completePartite f, ?_⟩
  refine ⟨{0, 1, 2}, ?_, ?_⟩
  · decide
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | exact absurd hab (by decide)

end UniformHypergraph

end Combinatorics

end

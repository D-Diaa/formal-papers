module

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Count
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite Graph Isomorphism Classes, Edge Decks, and Edge-Reconstructibility

This module develops combinatorial infrastructure for edge reconstruction of finite simple graphs
on top of the canonical small quotient carrier `SimpleGraph.FinGraphIso` and projection
`SimpleGraph.toFinGraphIso` (`PaperLib.Combinatorics.GraphMinor.ObstructionSet`):
1. Lifted structural and numerical invariants on `SimpleGraph.FinGraphIso` (`cardVerts`,
   `cardEdges`, `cardComponents`, `cyclomaticNumber`, `IsConnectedClass`, `IsTreeClass`,
   `IsAcyclicClass`, `IsUnicyclicClass`) and `SimpleGraph.Iso.toFinGraphIso_eq`.
2. Unlabeled edge deck `SimpleGraph.edgeDeck`, its multiset bijection characterization
   `SimpleGraph.edgeDeck_eq_iff`, and universe-polymorphic edge-reconstructibility
   `SimpleGraph.IsEdgeReconstructible`.
3. Edge-deck parameter reconstruction (edge count, Kelly's edge-count sum, vertex count for
   nonempty edge sets, cycle-edge vs. bridge dichotomy in unicyclic graphs, and
   edge-reconstructibility of unicyclicity and unique-cycle length).
4. Harary's Edge Reconstruction Conjecture (`SimpleGraph.EdgeReconstructionConjecture`), complete
   low-edge sharpness witnesses (`|E| = 0` failure, `|E| = 1` reconstructibility, `|E| = 2`
   counterexample $P_3 \sqcup K_1$ vs. $2 K_2$, and Harary's `|E| = 3` counterexample `clawFin4`
   vs. `triangleIsolatedFin4`), and unconditional edge-reconstructibility of all cycle graphs
   `cycleGraph n` ($n \ge 3$), in particular `cycleGraph 4` at the threshold `|E| = 4`.

## Main declarations

* `SimpleGraph.Iso.toFinGraphIso_eq`, `SimpleGraph.FinGraphIso.exists_rep`,
  `SimpleGraph.FinGraphIso.cardVerts`, `SimpleGraph.FinGraphIso.cardEdges`,
  `SimpleGraph.FinGraphIso.cardComponents`, `SimpleGraph.FinGraphIso.cyclomaticNumber`,
  `SimpleGraph.FinGraphIso.IsConnectedClass`, `SimpleGraph.FinGraphIso.IsTreeClass`,
  `SimpleGraph.FinGraphIso.IsAcyclicClass`, `SimpleGraph.FinGraphIso.IsUnicyclicClass`:
  structural graph invariants lifted to `SimpleGraph.FinGraphIso`.
* `SimpleGraph.edgeDeck`, `SimpleGraph.edgeDeck_eq_map_edgeFinset`, `SimpleGraph.card_edgeDeck`,
  `SimpleGraph.Iso.edgeDeck_eq`, `SimpleGraph.edgeDeck_eq_iff`,
  `SimpleGraph.IsEdgeReconstructible`, `SimpleGraph.isEdgeReconstructible_iff_fin`,
  `SimpleGraph.IsEdgeReconstructible.nonempty_iso`: unlabeled edge deck, edge-bijection criterion,
  and edge-reconstructibility.
* `SimpleGraph.ncard_edgeSet_eq_of_edgeDeck_eq`, `SimpleGraph.card_edgeFinset_eq_of_edgeDeck_eq`,
  `SimpleGraph.sum_cardEdges_edgeDeck`, `SimpleGraph.natCard_verts_eq_of_edgeDeck_eq`,
  `SimpleGraph.card_verts_eq_of_edgeDeck_eq`, `SimpleGraph.treeDeckCount`,
  `SimpleGraph.IsUnicyclic.deleteEdge_isTree_iff_mem_edges`,
  `SimpleGraph.IsUnicyclic.isBridge_iff_notMem_edges`,
  `SimpleGraph.IsUnicyclic.card_connectedComponent_deleteEdge_of_notMem_edges`,
  `SimpleGraph.IsUnicyclic.countP_isTreeClass_edgeDeck_eq_length`,
  `SimpleGraph.IsUnicyclic.treeDeckCount_edgeDeck_eq_length`,
  `SimpleGraph.IsUnicyclic.of_edgeDeck_eq`, `SimpleGraph.IsUnicyclic.length_eq_of_edgeDeck_eq`:
  edge-deck parameter invariants and edge-reconstructibility of unicyclicity and cycle length.
* `SimpleGraph.EdgeReconstructionConjecture`,
  `SimpleGraph.EdgeReconstructionConjecture.isEdgeReconstructible`,
  `SimpleGraph.not_isEdgeReconstructible_bot`,
  `SimpleGraph.isEdgeReconstructible_of_ncard_edgeSet_eq_one`,
  `SimpleGraph.adjPairFin4`, `SimpleGraph.matchingFin4`,
  `SimpleGraph.not_isEdgeReconstructible_adjPairFin4`,
  `SimpleGraph.clawFin4`, `SimpleGraph.triangleIsolatedFin4`,
  `SimpleGraph.edgeDeck_clawFin4_eq_triangleIsolatedFin4`,
  `SimpleGraph.isEmpty_iso_clawFin4_triangleIsolatedFin4`,
  `SimpleGraph.not_isEdgeReconstructible_clawFin4`,
  `SimpleGraph.card_edgeFinset_cycleGraph_four`, `SimpleGraph.isUnicyclic_cycleGraph`,
  `SimpleGraph.isEdgeReconstructible_cycleGraph`,
  `SimpleGraph.isEdgeReconstructible_cycleGraph_four`:
  Harary's conjecture, low-edge sharpness classification, and unconditional positive witnesses at
  `|E| = 4` and all $n \ge 3$.
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-! ### 1. Lifted Invariants on Finite Simple-Graph Isomorphism Classes -/

/-- Canonical isomorphism `G.comap (Finite.equivFin V).symm ≃g G` used in `toFinGraphIso`. -/
private noncomputable def comapEquivFinIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.comap (Finite.equivFin V).symm ≃g G :=
  Iso.comap (Finite.equivFin V).symm G

/-- Isomorphic finite simple graphs define the same `SimpleGraph.FinGraphIso`. -/
theorem Iso.toFinGraphIso_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.toFinGraphIso = H.toFinGraphIso :=
  toFinGraphIso_eq_iff.mpr ⟨e⟩

namespace FinGraphIso

/-- Every element of `FinGraphIso` is represented as `G.toFinGraphIso` for some `G` on `Fin n`. -/
theorem exists_rep (c : FinGraphIso) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.toFinGraphIso = c := by
  refine Quotient.inductionOn c fun x ↦ ⟨x.1, x.2, ?_⟩
  exact Quotient.sound ⟨comapEquivFinIso x.2⟩

/-- Vertex count lifted to `SimpleGraph.FinGraphIso`. -/
def cardVerts (c : FinGraphIso) : ℕ :=
  Quotient.lift (s := finGraphIsoSetoid) (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.1)
    (fun _ _ ⟨e⟩ ↦ by simpa using Fintype.card_congr e.toEquiv) c

theorem cardVerts_def (c : FinGraphIso) :
    c.cardVerts = Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.1)
      (fun _ _ ⟨e⟩ ↦ by simpa using Fintype.card_congr e.toEquiv) c := rfl

@[simp, grind =] theorem cardVerts_toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.toFinGraphIso.cardVerts = Nat.card V := rfl

/-- On a `Fintype`, `FinGraphIso.cardVerts` evaluates to `Fintype.card V`. -/
theorem cardVerts_toFinGraphIso_eq_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.toFinGraphIso.cardVerts = Fintype.card V := Nat.card_eq_fintype_card

/-- Edge count lifted to `SimpleGraph.FinGraphIso`. -/
noncomputable def cardEdges (c : FinGraphIso) : ℕ :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.edgeSet.ncard)
    (fun _ _ ⟨e⟩ ↦ by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e.mapEdgeSet) c

theorem cardEdges_def (c : FinGraphIso) :
    c.cardEdges = Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.edgeSet.ncard)
      (fun _ _ ⟨e⟩ ↦ by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_congr e.mapEdgeSet) c := rfl

@[simp, grind =] theorem cardEdges_toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.toFinGraphIso.cardEdges = G.edgeSet.ncard := by
  change (G.comap (Finite.equivFin V).symm).edgeSet.ncard = G.edgeSet.ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (comapEquivFinIso G).mapEdgeSet

/-- On a `Fintype` with decidable adjacency, `FinGraphIso.cardEdges` evaluates to
`G.edgeFinset.card`. -/
theorem cardEdges_toFinGraphIso_eq_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toFinGraphIso.cardEdges = G.edgeFinset.card := by
  rw [cardEdges_toFinGraphIso, ← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Number of connected components lifted to `SimpleGraph.FinGraphIso`. -/
noncomputable def cardComponents (c : FinGraphIso) : ℕ :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ Nat.card x.2.ConnectedComponent)
    (fun _ _ ⟨e⟩ ↦ Nat.card_congr e.connectedComponentEquiv) c

theorem cardComponents_def (c : FinGraphIso) :
    c.cardComponents = Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ Nat.card x.2.ConnectedComponent)
      (fun _ _ ⟨e⟩ ↦ Nat.card_congr e.connectedComponentEquiv) c := rfl

@[simp, grind =] theorem cardComponents_toFinGraphIso {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.toFinGraphIso.cardComponents = Nat.card G.ConnectedComponent :=
  Nat.card_congr (comapEquivFinIso G).connectedComponentEquiv

/-- Cyclomatic number `e(c) + ω(c) - v(c)` on `SimpleGraph.FinGraphIso`. -/
noncomputable def cyclomaticNumber (c : FinGraphIso) : ℕ :=
  c.cardEdges + c.cardComponents - c.cardVerts

theorem cyclomaticNumber_def (c : FinGraphIso) :
    c.cyclomaticNumber = c.cardEdges + c.cardComponents - c.cardVerts := rfl

@[simp, grind =] theorem cyclomaticNumber_toFinGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.toFinGraphIso.cyclomaticNumber = G.cyclomaticNumber := by
  rw [cyclomaticNumber_def, cardEdges_toFinGraphIso, ← G.coe_edgeFinset, Set.ncard_coe_finset,
    cardComponents_toFinGraphIso, cardVerts_toFinGraphIso_eq_card, SimpleGraph.cyclomaticNumber_def]

/-- Connectedness predicate lifted to `SimpleGraph.FinGraphIso`. -/
def IsConnectedClass (c : FinGraphIso) : Prop :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.Connected)
    (fun _ _ ⟨e⟩ ↦ propext e.connected_iff) c

theorem isConnectedClass_def (c : FinGraphIso) :
    c.IsConnectedClass ↔ Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.Connected)
      (fun _ _ ⟨e⟩ ↦ propext e.connected_iff) c := Iff.rfl

@[simp, grind =] theorem isConnectedClass_toFinGraphIso_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.toFinGraphIso.IsConnectedClass ↔ G.Connected :=
  (comapEquivFinIso G).connected_iff

/-- Tree predicate lifted to `SimpleGraph.FinGraphIso`. -/
def IsTreeClass (c : FinGraphIso) : Prop :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.IsTree)
    (fun _ _ ⟨e⟩ ↦ propext e.isTree_iff) c

theorem isTreeClass_def (c : FinGraphIso) :
    c.IsTreeClass ↔ Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.IsTree)
      (fun _ _ ⟨e⟩ ↦ propext e.isTree_iff) c := Iff.rfl

@[simp, grind =] theorem isTreeClass_toFinGraphIso_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.toFinGraphIso.IsTreeClass ↔ G.IsTree := (comapEquivFinIso G).isTree_iff

/-- Acyclicity (forest) predicate lifted to `SimpleGraph.FinGraphIso`. -/
def IsAcyclicClass (c : FinGraphIso) : Prop :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.IsAcyclic)
    (fun _ _ ⟨e⟩ ↦ propext e.isAcyclic_iff) c

theorem isAcyclicClass_def (c : FinGraphIso) :
    c.IsAcyclicClass ↔ Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦ x.2.IsAcyclic)
      (fun _ _ ⟨e⟩ ↦ propext e.isAcyclic_iff) c := Iff.rfl

@[simp, grind =] theorem isAcyclicClass_toFinGraphIso_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} : G.toFinGraphIso.IsAcyclicClass ↔ G.IsAcyclic :=
  (comapEquivFinIso G).isAcyclic_iff

/-- Unicyclicity predicate lifted to `SimpleGraph.FinGraphIso`. -/
def IsUnicyclicClass (c : FinGraphIso) : Prop :=
  Quotient.lift (s := finGraphIsoSetoid)
    (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦
      @IsUnicyclic (Fin x.1) _ x.2 (Classical.decRel x.2.Adj))
    (fun x y ⟨e⟩ ↦ propext <|
      @Iso.isUnicyclic_iff (Fin x.1) (Fin y.1) _ _ x.2 y.2
        (Classical.decRel x.2.Adj) (Classical.decRel y.2.Adj) e) c

theorem isUnicyclicClass_def (c : FinGraphIso) :
    c.IsUnicyclicClass ↔ Quotient.lift (s := finGraphIsoSetoid)
      (fun x : Σ n : ℕ, SimpleGraph (Fin n) ↦
        @IsUnicyclic (Fin x.1) _ x.2 (Classical.decRel x.2.Adj))
      (fun x y ⟨e⟩ ↦ propext <|
        @Iso.isUnicyclic_iff (Fin x.1) (Fin y.1) _ _ x.2 y.2
          (Classical.decRel x.2.Adj) (Classical.decRel y.2.Adj) e) c := Iff.rfl

@[simp, grind =] theorem isUnicyclicClass_toFinGraphIso_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.toFinGraphIso.IsUnicyclicClass ↔ G.IsUnicyclic :=
  @Iso.isUnicyclic_iff (Fin (Nat.card V)) V _ _ (G.comap (Finite.equivFin V).symm) G
    (Classical.decRel _) _ (comapEquivFinIso G)

end FinGraphIso

/-! ### 2. Unlabeled Edge Deck and Edge-Reconstructibility -/

/-- A graph isomorphism `φ : G ≃g H` induces an isomorphism `G - e ≃g H - (e.map φ)` on
single-edge-deleted subgraphs. -/
def Iso.deleteEdge {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {e.map φ} where
  toEquiv := φ.toEquiv
  map_rel_iff' {a b} := by
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, Set.mem_singleton_iff, φ.map_rel_iff]
    refine and_congr_right' (not_congr ?_)
    change Sym2.map φ s(a, b) = Sym2.map φ e ↔ s(a, b) = e
    exact (Sym2.map.injective φ.injective).eq_iff

@[simp, grind =] theorem Iso.deleteEdge_apply {V : Type u} {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) (e : Sym2 V) (u : V) : φ.deleteEdge e u = φ u := rfl

/-- The unlabeled *edge deck* of a finite simple graph `G`, defined as the multiset of isomorphism
classes `(G.deleteEdges {e}).toFinGraphIso` over all edges `e ∈ G.edgeSet`. -/
noncomputable def edgeDeck {V : Type*} [Finite V] (G : SimpleGraph V) : Multiset FinGraphIso := by
  classical
  exact (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet)).val.map
    fun e : G.edgeSet ↦ (G.deleteEdges {e.1}).toFinGraphIso

theorem edgeDeck_def {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.edgeDeck = (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet)).val.map
      fun e : G.edgeSet ↦ (G.deleteEdges {e.1}).toFinGraphIso := rfl

/-- On a `Fintype` with decidable adjacency, `G.edgeDeck` equals the multiset map over
`G.edgeFinset.val`. -/
theorem edgeDeck_eq_map_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeDeck = G.edgeFinset.val.map fun e ↦ (G.deleteEdges {e}).toFinGraphIso := by
  have huniv : (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet)).map
      ⟨Subtype.val, Subtype.val_injective⟩ = G.edgeFinset := by
    ext e
    simp only [Finset.mem_map, Subtype.exists, Function.Embedding.coeFn_mk, mem_edgeFinset]
    exact ⟨fun ⟨_, he, _, hEq⟩ ↦ hEq ▸ he,
      fun he ↦ ⟨e, he, @Finset.mem_univ G.edgeSet (Fintype.ofFinite G.edgeSet) ⟨e, he⟩, rfl⟩⟩
  have hval : (@Finset.univ G.edgeSet (Fintype.ofFinite G.edgeSet)).val.map Subtype.val =
      G.edgeFinset.val := congrArg Finset.val huniv
  rw [edgeDeck_def, ← hval, Multiset.map_map]; rfl

@[simp] theorem card_edgeDeck {V : Type*} [Finite V] (G : SimpleGraph V) :
    Multiset.card G.edgeDeck = G.edgeSet.ncard := by
  rw [edgeDeck_def, Multiset.card_map, Finset.card_val,
    @Finset.card_univ G.edgeSet (Fintype.ofFinite G.edgeSet),
    ← @Nat.card_eq_fintype_card G.edgeSet (Fintype.ofFinite G.edgeSet), Nat.card_coe_set_eq]

/-- On a `Fintype` with decidable adjacency, `Multiset.card G.edgeDeck = G.edgeFinset.card`. -/
theorem card_edgeDeck_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Multiset.card G.edgeDeck = G.edgeFinset.card := by
  rw [edgeDeck_eq_map_edgeFinset, Multiset.card_map, Finset.card_val]

@[simp] theorem edgeDeck_bot {V : Type*} [Finite V] : (⊥ : SimpleGraph V).edgeDeck = 0 := by
  rw [← Multiset.card_eq_zero, card_edgeDeck, edgeSet_bot, Set.ncard_empty]

/-- The unlabeled edge deck of a finite simple graph is empty (`0`) iff the graph is edgeless. -/
@[simp] theorem edgeDeck_eq_zero_iff_eq_bot {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.edgeDeck = 0 ↔ G = ⊥ := by
  rw [← Multiset.card_eq_zero, card_edgeDeck, Set.ncard_eq_zero (s := G.edgeSet), edgeSet_eq_empty]

private lemma multiset_map_univ_eq_iff {α : Type u} {β : Type v} {γ : Type*}
    [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) :
    (Finset.univ : Finset α).val.map f = (Finset.univ : Finset β).val.map g ↔
      ∃ e : α ≃ β, ∀ a : α, f a = g (e a) := by
  classical
  refine ⟨fun hmap ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} := by
      intro c
      have hc := congrArg (Multiset.count c) hmap
      rw [Multiset.count_map, Multiset.count_map] at hc
      have ha : (Multiset.filter (fun a : α ↦ c = f a) Finset.univ.val).card =
          Fintype.card {a : α // f a = c} := by
        change (Finset.univ.filter fun a : α ↦ c = f a).card = Fintype.card {a : α // f a = c}
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (by ext a; simp [eq_comm])
      have hb : (Multiset.filter (fun b : β ↦ c = g b) Finset.univ.val).card =
          Fintype.card {b : β // g b = c} := by
        change (Finset.univ.filter fun b : β ↦ c = g b).card = Fintype.card {b : β // g b = c}
        rw [Fintype.card_subtype]
        exact congrArg Finset.card (by ext b; simp [eq_comm])
      omega
    let efib : ∀ c : γ, {a : α // f a = c} ≃ {b : β // g b = c} :=
      fun c ↦ Fintype.equivOfCardEq (hcard c)
    exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight efib).trans (Equiv.sigmaFiberEquiv g)),
      fun a ↦ (efib (f a) ⟨a, rfl⟩).2.symm⟩
  · have huniv : (Finset.univ : Finset α).map e.toEmbedding = (Finset.univ : Finset β) := by
      ext b; simp
    have hval : (Finset.univ : Finset α).val.map e = (Finset.univ : Finset β).val :=
      congrArg Finset.val huniv
    calc (Finset.univ : Finset α).val.map f
        = (Finset.univ : Finset α).val.map (fun a ↦ g (e a)) :=
          Multiset.map_congr rfl fun a _ ↦ he a
      _ = ((Finset.univ : Finset α).val.map e).map g := (Multiset.map_map g e _).symm
      _ = (Finset.univ : Finset β).val.map g := by rw [hval]

/-- **Fundamental Edge-Deck Bijection Theorem**: two finite simple graphs `G` and `H` (potentially
in distinct universes) have equal unlabeled edge decks if and only if there exists a bijection
`β : G.edgeSet ≃ H.edgeSet` such that `G - e ≃g H - β(e)` for every `e : G.edgeSet`. -/
theorem edgeDeck_eq_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    G.edgeDeck = H.edgeDeck ↔
      ∃ β : G.edgeSet ≃ H.edgeSet,
        ∀ e : G.edgeSet,
          Nonempty (G.deleteEdges {(e : Sym2 V)} ≃g H.deleteEdges {(β e : Sym2 W)}) := by
  rw [edgeDeck_def, edgeDeck_def,
    @multiset_map_univ_eq_iff G.edgeSet H.edgeSet FinGraphIso
      (Fintype.ofFinite G.edgeSet) (Fintype.ofFinite H.edgeSet)]
  simp_rw [toFinGraphIso_eq_iff]

/-- Isomorphic finite simple graphs have equal unlabeled edge decks. -/
theorem Iso.edgeDeck_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.edgeDeck = H.edgeDeck :=
  edgeDeck_eq_iff.mpr ⟨φ.mapEdgeSet, fun e ↦ ⟨φ.deleteEdge e.1⟩⟩

/-- A finite simple graph `G` on `V : Type u` is *edge-reconstructible* if every finite simple
graph `H` on `W : Type u` with `G.edgeDeck = H.edgeDeck` is isomorphic to `G`. -/
def IsEdgeReconstructible {V : Type u} [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W), G.edgeDeck = H.edgeDeck → Nonempty (G ≃g H)

theorem isEdgeReconstructible_def {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsEdgeReconstructible = (∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W),
      G.edgeDeck = H.edgeDeck → Nonempty (G ≃g H)) := rfl

@[simp, grind =] theorem isEdgeReconstructible_iff {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsEdgeReconstructible ↔ ∀ ⦃W : Type u⦄ [Finite W] (H : SimpleGraph W),
      G.edgeDeck = H.edgeDeck → Nonempty (G ≃g H) := Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeReconstructible` quantifying solely over canonical
finite graphs `SimpleGraph (Fin n)`. -/
theorem isEdgeReconstructible_iff_fin {V : Type u} [Finite V] {G : SimpleGraph V} :
    G.IsEdgeReconstructible ↔
      ∀ ⦃n : ℕ⦄ (H : SimpleGraph (Fin n)), G.edgeDeck = H.edgeDeck → Nonempty (G ≃g H) := by
  refine ⟨fun hG n H hdeck ↦ ?_, fun hfin W _ H hdeck ↦ ?_⟩
  · let H' : SimpleGraph (ULift.{u} (Fin n)) := H.comap Equiv.ulift
    have eH : H' ≃g H := Iso.comap Equiv.ulift H
    obtain ⟨φ⟩ := hG H' (hdeck.trans eH.edgeDeck_eq.symm)
    exact ⟨φ.trans eH⟩
  · let H₀ : SimpleGraph (Fin (Nat.card W)) := H.comap (Finite.equivFin W).symm
    have eH : H₀ ≃g H := comapEquivFinIso H
    obtain ⟨φ⟩ := hfin H₀ (hdeck.trans eH.edgeDeck_eq.symm)
    exact ⟨φ.trans eH⟩

/-- Universe-polymorphic elimination rule for `SimpleGraph.IsEdgeReconstructible`: if `G` is
edge-reconstructible and `H` (in any universe `Type v`) has the same edge deck, then `G ≃g H`. -/
theorem IsEdgeReconstructible.nonempty_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.IsEdgeReconstructible) {H : SimpleGraph W}
    (hdeck : G.edgeDeck = H.edgeDeck) : Nonempty (G ≃g H) := by
  let H₀ : SimpleGraph (Fin (Nat.card W)) := H.comap (Finite.equivFin W).symm
  have eH : H₀ ≃g H := comapEquivFinIso H
  obtain ⟨φ⟩ := isEdgeReconstructible_iff_fin.mp hG H₀ (hdeck.trans eH.edgeDeck_eq.symm)
  exact ⟨φ.trans eH⟩

/-- Edge-reconstructibility is invariant under graph isomorphism across arbitrary universes. -/
theorem Iso.isEdgeReconstructible_iff {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsEdgeReconstructible ↔ H.IsEdgeReconstructible := by
  rw [isEdgeReconstructible_iff_fin, isEdgeReconstructible_iff_fin]
  refine ⟨fun hG n K hHK ↦ ?_, fun hH n K hGK ↦ ?_⟩
  · obtain ⟨φ⟩ := hG K (e.edgeDeck_eq.trans hHK); exact ⟨e.symm.trans φ⟩
  · obtain ⟨φ⟩ := hH K (e.symm.edgeDeck_eq.trans hGK); exact ⟨e.trans φ⟩

/-! ### 3. Edge-Deck Invariants and Reconstructibility of Unicyclicity -/

/-- Equal unlabeled edge decks imply equal edge-set cardinalities. -/
theorem ncard_edgeSet_eq_of_edgeDeck_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hdeck : G.edgeDeck = H.edgeDeck) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  rw [← card_edgeDeck, ← card_edgeDeck, hdeck]

/-- Equal unlabeled edge decks on `Fintype`s imply equal `edgeFinset` cardinalities. -/
theorem card_edgeFinset_eq_of_edgeDeck_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeck : G.edgeDeck = H.edgeDeck) :
    G.edgeFinset.card = H.edgeFinset.card := by
  rw [← card_edgeDeck_eq_card_edgeFinset, ← card_edgeDeck_eq_card_edgeFinset, hdeck]

/-- Every card `c ∈ G.edgeDeck` has `c.cardEdges + 1 = G.edgeSet.ncard`. -/
theorem cardEdges_add_one_of_mem_edgeDeck {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : FinGraphIso} (hc : c ∈ G.edgeDeck) :
    c.cardEdges + 1 = G.edgeSet.ncard := by
  rw [edgeDeck_def] at hc
  obtain ⟨e, -, rfl⟩ := Multiset.mem_map.mp hc
  rw [FinGraphIso.cardEdges_toFinGraphIso, edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one e.2

/-- **Kelly's Edge-Deck Sum Identity**: summing `FinGraphIso.cardEdges` over all cards in
`G.edgeDeck` equals `m * (m - 1)` where `m = G.edgeSet.ncard`. -/
theorem sum_cardEdges_edgeDeck {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.edgeDeck.map FinGraphIso.cardEdges).sum = G.edgeSet.ncard * (G.edgeSet.ncard - 1) := by
  have hrep : G.edgeDeck.map FinGraphIso.cardEdges =
      Multiset.replicate G.edgeSet.ncard (G.edgeSet.ncard - 1) := by
    rw [Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, card_edgeDeck], fun k hk ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp hk
    have hadd := cardEdges_add_one_of_mem_edgeDeck hc
    omega
  rw [hrep, Multiset.sum_replicate, smul_eq_mul]

/-- If `G` has at least one edge, any finite graph `H` with `G.edgeDeck = H.edgeDeck` has the same
number of vertices `Nat.card V = Nat.card W`. -/
theorem natCard_verts_eq_of_edgeDeck_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hne : G.edgeSet.Nonempty)
    (hdeck : G.edgeDeck = H.edgeDeck) :
    Nat.card V = Nat.card W := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨β, hβ⟩ := edgeDeck_eq_iff.mp hdeck
  obtain ⟨φ⟩ := hβ ⟨e₀, he₀⟩
  exact Nat.card_congr φ.toEquiv

/-- On `Fintype`s, if `1 ≤ G.edgeFinset.card` and `G.edgeDeck = H.edgeDeck`, then
`Fintype.card V = Fintype.card W`. -/
theorem card_verts_eq_of_edgeDeck_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hcard : 1 ≤ G.edgeFinset.card) (hdeck : G.edgeDeck = H.edgeDeck) :
    Fintype.card V = Fintype.card W := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  have hnat := natCard_verts_eq_of_edgeDeck_eq ⟨e, G.mem_edgeFinset.mp he⟩ hdeck
  simpa only [Nat.card_eq_fintype_card] using hnat

/-- Number of tree cards in an unlabeled graph deck `D`. -/
noncomputable def treeDeckCount (D : Multiset FinGraphIso) : ℕ := by
  classical exact Multiset.countP FinGraphIso.IsTreeClass D

/-- Definitional unfolding of `SimpleGraph.treeDeckCount`. -/
theorem treeDeckCount_def (D : Multiset FinGraphIso) :
    treeDeckCount D =
      @Multiset.countP FinGraphIso FinGraphIso.IsTreeClass (Classical.decPred _) D := rfl

/-- In a unicyclic graph `G` with simple cycle `γ`, deleting `e` produces a tree if and only if
`e ∈ γ.edges`. -/
theorem IsUnicyclic.deleteEdge_isTree_iff_mem_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G) {e : Sym2 V} :
    (G.deleteEdges {e}).IsTree ↔ e ∈ γ.edges := by
  refine ⟨fun hT ↦ ?_, fun he ↦ hG.deleteEdge_isTree_of_mem he⟩
  by_contra hnot
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at hnot
  have hsub : ∀ e' ∈ c.edges, e' ∈ (G.deleteEdges {e}).edgeSet := fun e' he' ↦ by
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨c.edges_subset_edgeSet he', fun hEq ↦ hnot (hEq ▸ he')⟩
  exact hT.isAcyclic (c.transfer (G.deleteEdges {e}) hsub) (hc.transfer hsub)

/-- In a unicyclic graph `G` with simple cycle `γ`, an edge `e ∈ G.edgeSet` is a bridge of `G`
if and only if `e ∉ γ.edges`. -/
theorem IsUnicyclic.isBridge_iff_notMem_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ e ∉ γ.edges := by
  rw [isBridge_iff_forall_cycle_notMem he]
  obtain ⟨_, -, huniq⟩ := hG.existsUnique_simpleCycle
  refine ⟨fun h hmem ↦ ?_, fun hnot v p hp hmem ↦ ?_⟩
  · obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    exact h c hc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp hmem)
  · have heq : SimpleCycle.ofWalk p hp = γ :=
      (huniq (SimpleCycle.ofWalk p hp) trivial).trans (huniq γ trivial).symm
    exact hnot (heq ▸ (SimpleCycle.mem_edges_ofWalk_iff p hp e).mpr hmem)

/-- Deleting a non-cycle edge `e ∈ G.edgeSet` (`e ∉ γ.edges`) from a unicyclic graph `G` yields a
graph with exactly `2` connected components. -/
theorem IsUnicyclic.card_connectedComponent_deleteEdge_of_notMem_edges {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnot : e ∉ γ.edges) :
    Nat.card (G.deleteEdges {e}).ConnectedComponent = 2 := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at hnot
  have hsub : ∀ e' ∈ c.edges, e' ∈ (G.deleteEdges {e}).edgeSet := fun e' he' ↦ by
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨c.edges_subset_edgeSet he', fun hEq ↦ hnot (hEq ▸ he')⟩
  let c' := c.transfer (G.deleteEdges {e}) hsub
  have hc' : c'.IsCycle := hc.transfer hsub
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c'.edges (by simp [hc'.not_nil])
  have he₀_del : e₀ ∈ (G.deleteEdges {e}).edgeSet := c'.edges_subset_edgeSet he₀
  have hnb₀ : ¬(G.deleteEdges {e}).IsBridge e₀ :=
    fun hbr ↦ hbr.notMem_edges_of_isCycle hc' he₀
  have hcyc_step := cyclomaticNumber_deleteEdges_singleton_of_not_isBridge he₀_del hnb₀
  have he₀_c : e₀ ∈ (SimpleCycle.ofWalk c hc).edges := by
    rw [SimpleCycle.mem_edges_ofWalk_iff]; simpa [c'] using he₀
  have hTree₀ : (G.deleteEdges {e₀}).IsTree := hG.deleteEdge_isTree_of_mem he₀_c
  have hle₀ : (G.deleteEdges {e}).deleteEdges {e₀} ≤ G.deleteEdges {e₀} := by
    rw [deleteEdges_deleteEdges]; exact deleteEdges_anti Set.subset_union_right
  have hzero₀ : ((G.deleteEdges {e}).deleteEdges {e₀}).cyclomaticNumber = 0 :=
    cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (hTree₀.isAcyclic.anti hle₀)
  have hbal := (G.deleteEdges {e}).cyclomaticNumber_add_card_verts
  have hedge : (G.deleteEdges {e}).edgeFinset.card + 1 = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset (G.deleteEdges {e}).edgeFinset, (G.deleteEdges {e}).coe_edgeFinset,
      ← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset, edgeSet_deleteEdges]
    exact Set.ncard_sdiff_singleton_add_one he
  have h3 := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  have huni := hG.2
  omega

/-- In a unicyclic graph `G`, the number of tree cards in `G.edgeDeck` equals the length of its
unique simple cycle `γ`. -/
theorem IsUnicyclic.countP_isTreeClass_edgeDeck_eq_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (γ : SimpleCycle G) [DecidablePred FinGraphIso.IsTreeClass] :
    Multiset.countP FinGraphIso.IsTreeClass G.edgeDeck = γ.length := by
  classical
  rw [edgeDeck_eq_map_edgeFinset, Multiset.countP_map]
  change (G.edgeFinset.filter fun e ↦ (G.deleteEdges {e}).toFinGraphIso.IsTreeClass).card =
    γ.length
  have hfilt : (G.edgeFinset.filter fun e ↦ (G.deleteEdges {e}).toFinGraphIso.IsTreeClass) =
      γ.edges := by
    ext e
    simp only [Finset.mem_filter, mem_edgeFinset, FinGraphIso.isTreeClass_toFinGraphIso_iff,
      hG.deleteEdge_isTree_iff_mem_edges γ, and_iff_right_iff_imp]
    exact fun he ↦ γ.edges_subset_edgeSet he
  rw [hfilt, SimpleCycle.length_def]

/-- Parameter-free version of `IsUnicyclic.countP_isTreeClass_edgeDeck_eq_length` using
`SimpleGraph.treeDeckCount`. -/
theorem IsUnicyclic.treeDeckCount_edgeDeck_eq_length {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G) :
    treeDeckCount G.edgeDeck = γ.length := by
  rw [treeDeckCount_def]
  exact @IsUnicyclic.countP_isTreeClass_edgeDeck_eq_length V _ G _ hG γ (Classical.decPred _)

/-- **Unicyclicity is edge-reconstructible**: if `G` is unicyclic and `G.edgeDeck = H.edgeDeck`,
then `H` is also unicyclic. -/
theorem IsUnicyclic.of_edgeDeck_eq {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsUnicyclic) (hdeck : G.edgeDeck = H.edgeDeck) : H.IsUnicyclic := by
  obtain ⟨e, he, hT⟩ := hG.exists_deleteEdge_isTree
  obtain ⟨β, hβ⟩ := edgeDeck_eq_iff.mp hdeck
  obtain ⟨φ⟩ := hβ ⟨e, he⟩
  have hTH : (H.deleteEdges {(β ⟨e, he⟩ : Sym2 W)}).IsTree := φ.isTree_iff.mp hT
  have hConnH : H.Connected := hTH.connected.mono (deleteEdges_le _)
  have hverts : Fintype.card V = Fintype.card W := Fintype.card_congr φ.toEquiv
  have hedges : G.edgeFinset.card = H.edgeFinset.card := card_edgeFinset_eq_of_edgeDeck_eq hdeck
  rw [isUnicyclic_iff] at hG ⊢
  exact ⟨hConnH, by omega⟩

/-- If `G` is unicyclic and `G.edgeDeck = H.edgeDeck`, then the unique simple cycle of `G` and any
simple cycle of `H` have the same length. -/
theorem IsUnicyclic.length_eq_of_edgeDeck_eq {V : Type u} {W : Type v} [Fintype V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (hdeck : G.edgeDeck = H.edgeDeck)
    (γG : SimpleCycle G) (γH : SimpleCycle H) :
    γG.length = γH.length := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  have hH : H.IsUnicyclic := hG.of_edgeDeck_eq hdeck
  rw [← hG.treeDeckCount_edgeDeck_eq_length γG, ← hH.treeDeckCount_edgeDeck_eq_length γH, hdeck]

/-! ### 4. Harary's Edge Reconstruction Conjecture, Low-Edge Sharpness, and Cycle Witnesses -/

/-- **Harary's Edge Reconstruction Conjecture** (1964): every finite simple graph with at least `4`
edges is edge-reconstructible from its unlabeled edge deck.

Reference: F. Harary, "On the reconstruction of a graph from a collection of subgraphs",
*Theory of Graphs and its Applications* (Proc. Sympos. Smolenice, 1963), Publishing House of the
Czechoslovak Academy of Sciences, Prague, and Academic Press, New York, 1964, pp. 47–52. -/
def EdgeReconstructionConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ G.edgeFinset.card → G.IsEdgeReconstructible

theorem edgeReconstructionConjecture_def :
    EdgeReconstructionConjecture = (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 4 ≤ G.edgeFinset.card → G.IsEdgeReconstructible) := rfl

@[simp, grind =] theorem edgeReconstructionConjecture_iff :
    EdgeReconstructionConjecture ↔ ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj], 4 ≤ G.edgeFinset.card → G.IsEdgeReconstructible := Iff.rfl

/-- Universe-polymorphic elimination rule for `SimpleGraph.EdgeReconstructionConjecture`. -/
theorem EdgeReconstructionConjecture.isEdgeReconstructible {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : EdgeReconstructionConjecture)
    (hcard : 4 ≤ G.edgeFinset.card) : G.IsEdgeReconstructible := by
  classical
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap eV
  have φ : G₀ ≃g G := Iso.comap eV G
  have hcard₀ : 4 ≤ G₀.edgeFinset.card := by rwa [φ.card_edgeFinset_eq]
  exact φ.isEdgeReconstructible_iff.mp (h G₀ hcard₀)

/-- Failure at `|E| = 0`: no edgeless finite graph is edge-reconstructible. -/
theorem not_isEdgeReconstructible_bot {V : Type u} [Finite V] :
    ¬(⊥ : SimpleGraph V).IsEdgeReconstructible := by
  rw [isEdgeReconstructible_iff_fin]
  intro hrec
  obtain ⟨φ⟩ := hrec (⊥ : SimpleGraph (Fin (Nat.card V + 1))) (by simp)
  have hcard : Nat.card V = Nat.card (Fin (Nat.card V + 1)) := Nat.card_congr φ.toEquiv
  simp at hcard

private lemma nonempty_iso_of_ncard_edgeSet_eq_one {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG1 : G.edgeSet.ncard = 1)
    (hH1 : H.edgeSet.ncard = 1) (hVW : Nat.card V = Nat.card W) :
    Nonempty (G ≃g H) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨eG, heG⟩ := Set.ncard_eq_one.mp hG1
  obtain ⟨eH, heH⟩ := Set.ncard_eq_one.mp hH1
  have hGmem : eG ∈ G.edgeSet := heG.symm ▸ Set.mem_singleton eG
  have hHmem : eH ∈ H.edgeSet := heH.symm ▸ Set.mem_singleton eH
  induction eG using Sym2.ind with
  | _ u₀ v₀ =>
    induction eH using Sym2.ind with
    | _ u₁ v₁ =>
      have huv₀ : u₀ ≠ v₀ := G.ne_of_adj hGmem
      have huv₁ : u₁ ≠ v₁ := H.ne_of_adj hHmem
      have hcVW : Fintype.card V = Fintype.card W := by
        simpa [Nat.card_eq_fintype_card] using hVW
      let e₀ : V ≃ W := Fintype.equivOfCardEq hcVW
      let e₁ : V ≃ W := e₀.trans (Equiv.swap (e₀ u₀) u₁)
      have he₁_u : e₁ u₀ = u₁ := by simp [e₁]
      have he₁_ne : u₁ ≠ e₁ v₀ := fun h ↦ huv₀ (e₁.injective (he₁_u.trans h))
      let eTot : V ≃ W := e₁.trans (Equiv.swap (e₁ v₀) v₁)
      have heTot_u : eTot u₀ = u₁ := by
        simp only [eTot, Equiv.trans_apply, he₁_u]
        exact Equiv.swap_apply_of_ne_of_ne he₁_ne huv₁
      have heTot_v : eTot v₀ = v₁ := by simp [eTot]
      refine ⟨{ toEquiv := eTot, map_rel_iff' := ?_ }⟩
      intro a b
      rw [← mem_edgeSet, ← mem_edgeSet, heG, heH, Set.mem_singleton_iff, Set.mem_singleton_iff,
        ← heTot_u, ← heTot_v]
      change Sym2.map eTot s(a, b) = Sym2.map eTot s(u₀, v₀) ↔ s(a, b) = s(u₀, v₀)
      exact (Sym2.map.injective eTot.injective).eq_iff

/-- **Unconditional reconstructibility at `|E| = 1`**: every finite simple graph with exactly one
edge is edge-reconstructible. -/
theorem isEdgeReconstructible_of_ncard_edgeSet_eq_one {V : Type u} [Finite V]
    {G : SimpleGraph V} (hG1 : G.edgeSet.ncard = 1) :
    G.IsEdgeReconstructible := by
  intro W _ H hdeck
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hG1
  have hne : G.edgeSet.Nonempty := ⟨e, he.symm ▸ Set.mem_singleton e⟩
  have hH1 : H.edgeSet.ncard = 1 := (ncard_edgeSet_eq_of_edgeDeck_eq hdeck).symm.trans hG1
  have hVW : Nat.card V = Nat.card W := natCard_verts_eq_of_edgeDeck_eq hne hdeck
  exact nonempty_iso_of_ncard_edgeSet_eq_one hG1 hH1 hVW

/-- The graph $P_3 \sqcup K_1$ on `Fin 4` with the `2` adjacent edges `{0, 1}` and `{0, 2}`. -/
def adjPairFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `SimpleGraph.adjPairFin4`. -/
instance instDecidableRelAdjPairFin4 : DecidableRel adjPairFin4.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2))))

/-- The matching graph $2 K_2$ on `Fin 4` with the `2` disjoint edges `{0, 1}` and `{2, 3}`. -/
def matchingFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `SimpleGraph.matchingFin4`. -/
instance instDecidableRelMatchingFin4 : DecidableRel matchingFin4.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- `adjPairFin4` ($P_3 \sqcup K_1$) has `2` edges. -/
theorem card_edgeFinset_adjPairFin4 : adjPairFin4.edgeFinset.card = 2 := by decide

/-- `matchingFin4` ($2 K_2$) has `2` edges. -/
theorem card_edgeFinset_matchingFin4 : matchingFin4.edgeFinset.card = 2 := by decide

/-- Counterexample at `|E| = 2`: `adjPairFin4` ($P_3 \sqcup K_1$) and `matchingFin4` ($2 K_2$)
have identical unlabeled edge decks. -/
theorem edgeDeck_adjPairFin4_eq_matchingFin4 :
    adjPairFin4.edgeDeck = matchingFin4.edgeDeck := by
  let b₀ : SimpleGraph (Fin 4) := adjPairFin4.deleteEdges {s(0, 1)}
  have hb₀ : b₀.edgeSet.ncard = 1 := by
    rw [← b₀.coe_edgeFinset, Set.ncard_coe_finset]; decide
  have h1 : adjPairFin4.edgeDeck = Multiset.replicate 2 b₀.toFinGraphIso := by
    rw [edgeDeck_eq_map_edgeFinset, Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, Finset.card_val, card_edgeFinset_adjPairFin4], fun c hc ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
    have hc1 : (adjPairFin4.deleteEdges {e}).edgeSet.ncard = 1 := by
      have hadd := Set.ncard_sdiff_singleton_add_one (adjPairFin4.mem_edgeFinset.mp he)
      rw [← edgeSet_deleteEdges, ← adjPairFin4.coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_adjPairFin4] at hadd; omega
    exact toFinGraphIso_eq_iff.mpr (nonempty_iso_of_ncard_edgeSet_eq_one hc1 hb₀ rfl)
  have h2 : matchingFin4.edgeDeck = Multiset.replicate 2 b₀.toFinGraphIso := by
    rw [edgeDeck_eq_map_edgeFinset, Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, Finset.card_val, card_edgeFinset_matchingFin4], fun c hc ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
    have hc1 : (matchingFin4.deleteEdges {e}).edgeSet.ncard = 1 := by
      have hadd := Set.ncard_sdiff_singleton_add_one (matchingFin4.mem_edgeFinset.mp he)
      rw [← edgeSet_deleteEdges, ← matchingFin4.coe_edgeFinset, Set.ncard_coe_finset,
        card_edgeFinset_matchingFin4] at hadd; omega
    exact toFinGraphIso_eq_iff.mpr (nonempty_iso_of_ncard_edgeSet_eq_one hc1 hb₀ rfl)
  exact h1.trans h2.symm

/-- `adjPairFin4` ($P_3 \sqcup K_1$) and `matchingFin4` ($2 K_2$) are non-isomorphic. -/
theorem isEmpty_iso_adjPairFin4_matchingFin4 : IsEmpty (adjPairFin4 ≃g matchingFin4) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdeg : matchingFin4.degree (φ 0) = adjPairFin4.degree 0 := φ.degree_eq 0
  have hd0 : adjPairFin4.degree 0 = 2 := by decide
  rw [hd0] at hdeg; revert hdeg; generalize φ 0 = x; revert x; decide

/-- `adjPairFin4` ($P_3 \sqcup K_1$, with `2` edges) is not edge-reconstructible. -/
theorem not_isEdgeReconstructible_adjPairFin4 : ¬adjPairFin4.IsEdgeReconstructible := by
  intro hrec
  obtain ⟨φ⟩ := hrec matchingFin4 edgeDeck_adjPairFin4_eq_matchingFin4
  exact isEmpty_iso_adjPairFin4_matchingFin4.false φ

/-- The claw graph $K_{1,3}$ on `Fin 4`, with center vertex `0` adjacent to leaves `1, 2, 3`. -/
def clawFin4 : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `SimpleGraph.clawFin4`. -/
instance instDecidableRelClawFin4 : DecidableRel clawFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

@[simp, grind =] theorem clawFin4_adj {u v : Fin 4} :
    clawFin4.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

/-- The claw graph `clawFin4` has exactly `3` edges. -/
theorem card_edgeFinset_clawFin4 : clawFin4.edgeFinset.card = 3 := by decide

/-- The graph $K_3 \sqcup K_1$ on `Fin 4`, with isolated vertex `0` and triangle `{1, 2, 3}`. -/
def triangleIsolatedFin4 : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u ≠ 0 ∧ v ≠ 0
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `SimpleGraph.triangleIsolatedFin4`. -/
instance instDecidableRelTriangleIsolatedFin4 : DecidableRel triangleIsolatedFin4.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u ≠ 0 ∧ v ≠ 0))

@[simp, grind =] theorem triangleIsolatedFin4_adj {u v : Fin 4} :
    triangleIsolatedFin4.Adj u v ↔ u ≠ v ∧ u ≠ 0 ∧ v ≠ 0 := Iff.rfl

/-- The graph `triangleIsolatedFin4` has exactly `3` edges. -/
theorem card_edgeFinset_triangleIsolatedFin4 : triangleIsolatedFin4.edgeFinset.card = 3 := by
  decide

private lemma clawFin4_deleteEdge_iso_base {e : Sym2 (Fin 4)} (he : e ∈ clawFin4.edgeFinset) :
    Nonempty (clawFin4.deleteEdges {e} ≃g clawFin4.deleteEdges {s(0, 1)}) := by
  have hmem : e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3) := by revert e he; decide
  rcases hmem with rfl | rfl | rfl
  · exact ⟨Iso.refl⟩
  · exact ⟨{ toEquiv := Equiv.swap 1 2, map_rel_iff' := by decide }⟩
  · exact ⟨{ toEquiv := Equiv.swap 1 3, map_rel_iff' := by decide }⟩

private lemma triangleIsolatedFin4_deleteEdge_iso_base {e : Sym2 (Fin 4)}
    (he : e ∈ triangleIsolatedFin4.edgeFinset) :
    Nonempty (triangleIsolatedFin4.deleteEdges {e} ≃g clawFin4.deleteEdges {s(0, 1)}) := by
  have hmem : e = s(2, 3) ∨ e = s(1, 3) ∨ e = s(1, 2) := by revert e he; decide
  rcases hmem with rfl | rfl | rfl
  · exact ⟨{ toEquiv := Equiv.swap 0 1, map_rel_iff' := by decide }⟩
  · exact ⟨{ toEquiv := (Equiv.swap 1 2).trans (Equiv.swap 0 1), map_rel_iff' := by decide }⟩
  · exact ⟨{ toEquiv := (Equiv.swap 1 3).trans (Equiv.swap 0 1), map_rel_iff' := by decide }⟩

/-- **Harary's sharpness counterexample at `|E| = 3`**: the claw $K_{1,3}$ (`clawFin4`) and
$K_3 \sqcup K_1$ (`triangleIsolatedFin4`) have identical unlabeled edge decks (three copies of
$P_3 \sqcup K_1$). -/
theorem edgeDeck_clawFin4_eq_triangleIsolatedFin4 :
    clawFin4.edgeDeck = triangleIsolatedFin4.edgeDeck := by
  let c₀ : FinGraphIso := (clawFin4.deleteEdges {s(0, 1)}).toFinGraphIso
  have hclaw : clawFin4.edgeDeck = Multiset.replicate 3 c₀ := by
    rw [edgeDeck_eq_map_edgeFinset, Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, Finset.card_val, card_edgeFinset_clawFin4], fun c hc ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
    exact toFinGraphIso_eq_iff.mpr (clawFin4_deleteEdge_iso_base he)
  have htri : triangleIsolatedFin4.edgeDeck = Multiset.replicate 3 c₀ := by
    rw [edgeDeck_eq_map_edgeFinset, Multiset.eq_replicate]
    refine ⟨by rw [Multiset.card_map, Finset.card_val, card_edgeFinset_triangleIsolatedFin4],
      fun c hc ↦ ?_⟩
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hc
    exact toFinGraphIso_eq_iff.mpr (triangleIsolatedFin4_deleteEdge_iso_base he)
  exact hclaw.trans htri.symm

/-- `clawFin4` ($K_{1,3}$) and `triangleIsolatedFin4` ($K_3 \sqcup K_1$) are non-isomorphic. -/
theorem isEmpty_iso_clawFin4_triangleIsolatedFin4 :
    IsEmpty (clawFin4 ≃g triangleIsolatedFin4) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdeg : triangleIsolatedFin4.degree (φ 0) = clawFin4.degree 0 := φ.degree_eq 0
  have hc0 : clawFin4.degree 0 = 3 := by decide
  rw [hc0] at hdeg; revert hdeg; generalize φ 0 = x; revert x; decide

/-- `clawFin4` ($K_{1,3}$, with `3` edges) is not edge-reconstructible, demonstrating that the
hypothesis `4 ≤ G.edgeFinset.card` in `EdgeReconstructionConjecture` cannot be lowered to `3`. -/
theorem not_isEdgeReconstructible_clawFin4 : ¬clawFin4.IsEdgeReconstructible := by
  intro hrec
  obtain ⟨φ⟩ := hrec triangleIsolatedFin4 edgeDeck_clawFin4_eq_triangleIsolatedFin4
  exact isEmpty_iso_clawFin4_triangleIsolatedFin4.false φ

/-- `triangleIsolatedFin4` ($K_3 \sqcup K_1$, with `3` edges) is not edge-reconstructible. -/
theorem not_isEdgeReconstructible_triangleIsolatedFin4 :
    ¬triangleIsolatedFin4.IsEdgeReconstructible := by
  intro hrec
  obtain ⟨φ⟩ := hrec clawFin4 edgeDeck_clawFin4_eq_triangleIsolatedFin4.symm
  exact isEmpty_iso_clawFin4_triangleIsolatedFin4.false φ.symm

/-- The `4`-cycle `cycleGraph 4` has exactly `4` edges. -/
theorem card_edgeFinset_cycleGraph_four : (cycleGraph 4).edgeFinset.card = 4 :=
  card_edgeFinset_cycleGraph (by omega)

/-- For every `n ≥ 3`, `cycleGraph n` is unicyclic. -/
theorem isUnicyclic_cycleGraph {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isUnicyclic_iff]
  exact ⟨connected_cycleGraph_add_one,
    (card_edgeFinset_cycleGraph hn).trans (Fintype.card_fin (m + 3)).symm⟩

/-- Every cycle graph `cycleGraph n` with `n ≥ 3` is unconditionally edge-reconstructible. -/
theorem isEdgeReconstructible_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsEdgeReconstructible := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  rw [isEdgeReconstructible_iff_fin]
  intro k H hdeck
  classical
  have hcardG : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := card_edgeFinset_cycleGraph hn
  have hone : 1 ≤ (cycleGraph (m + 3)).edgeFinset.card := by omega
  have hk : m + 3 = k := by simpa using card_verts_eq_of_edgeDeck_eq hone hdeck
  subst hk
  have hUniG : (cycleGraph (m + 3)).IsUnicyclic := isUnicyclic_cycleGraph hn
  have hUniH : H.IsUnicyclic := hUniG.of_edgeDeck_eq hdeck
  let γG : SimpleCycle (cycleGraph (m + 3)) :=
    SimpleCycle.ofWalk (cycleGraph.cycle m) cycleGraph.isCycle_cycle
  obtain ⟨γH, -, -⟩ := hUniH.existsUnique_simpleCycle
  have hlenH : γH.length = m + 3 := by
    have heq := hUniG.length_eq_of_edgeDeck_eq hdeck γG γH
    rw [← heq, SimpleCycle.length_ofWalk, cycleGraph.length_cycle]
  obtain ⟨u, c, hc, rfl⟩ := γH.exists_ofWalk_eq
  rw [SimpleCycle.length_ofWalk] at hlenH
  have hcont : cycleGraph (m + 3) ⊑ H :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨u, c, hc, hlenH⟩
  obtain ⟨f⟩ := hcont
  let e : Fin (m + 3) ≃ Fin (m + 3) :=
    Equiv.ofBijective f.toHom (Finite.injective_iff_bijective.mp f.injective')
  let H₀ : SimpleGraph (Fin (m + 3)) := (cycleGraph (m + 3)).map e
  have φ₀ : cycleGraph (m + 3) ≃g H₀ := Iso.map e (cycleGraph (m + 3))
  have hsub : H₀.edgeFinset ⊆ H.edgeFinset := edgeFinset_subset_edgeFinset.mpr f.toHom.map_le
  have hcardH₀ : H₀.edgeFinset.card = H.edgeFinset.card := by
    rw [← φ₀.card_edgeFinset_eq, card_edgeFinset_eq_of_edgeDeck_eq hdeck]
  have heqH : H₀ = H := edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (by omega))
  exact ⟨heqH ▸ φ₀⟩

/-- **Positive unconditional witness at the Harary threshold `|E| = 4`**: `cycleGraph 4` is
edge-reconstructible. -/
theorem isEdgeReconstructible_cycleGraph_four : (cycleGraph 4).IsEdgeReconstructible :=
  isEdgeReconstructible_cycleGraph (by omega)

end SimpleGraph

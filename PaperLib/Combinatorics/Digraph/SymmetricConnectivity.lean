module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Domination
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.Network.Connectivity.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.Digraph.Fragment
import PaperLib.Combinatorics.Digraph.QuiverSimpleBridge.CarrierWalkEquiv
import PaperLib.Combinatorics.Digraph.TournamentConnectivity
import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.Algebra.Order.Rearrangement

/-!
# Symmetric Digraph Connectivity, $2$-Cycle Independence, and Rearrangement Bounds

This module develops $2$-cycle independence (`Digraph.alphaTwo`), vertex-list bridges for
avoiding reachability (`TauCeti.ReachableAvoiding`) and $k$-vertex-strong connectivity
(`TauCeti.IsVertexStrong`), bidirectional bridges between symmetric digraphs (`G.toDigraph` and
`D.toSimpleGraphStrict`) and simple graphs for vertex connectivity, Hamiltonian cycles, and
fixed-endpoint Hamiltonian paths, an antitone rearrangement inequality on `Fin m`, and concrete
witnesses on `Fin 4`.

## Main declarations

- **2-cycle independence (`Digraph.alphaTwo`)**:
  `Digraph.alphaTwo`, `Digraph.alphaTwo_def`, `Digraph.alphaTwo_toDigraph`,
  `Digraph.alphaTwo_induce`, `Digraph.alphaTwo_induce_le`, `Digraph.indepNum_le_alphaTwo`,
  `Digraph.alphaTwo_mono_anti`, `Digraph.Iso.alphaTwo_eq`, `Digraph.alphaTwo_pos`,
  `Digraph.toSimpleGraphStrict_eq_top_of_alphaTwo_le_one`.
- **Directed path / avoiding-reachability bridges**:
  `Digraph.exists_isDirectedPathFromTo_of_reachableAvoiding`,
  `Digraph.reachableAvoiding_of_exists_isDirectedPathFromTo`,
  `Digraph.isVertexStrong_iff_directedPath`.
- **Simple-graph and symmetric-digraph connectivity & Hamiltonicity bridges**:
  `SimpleGraph.isVertexStrong_toDigraph_iff`, `SimpleGraph.vertexStrongConnectivity_toDigraph`,
  `SimpleGraph.IsHamiltonian.hasDirectedHamiltonCycle_toDigraph`,
  `SimpleGraph.Walk.IsHamiltonian.exists_directedPathFromTo_toDigraph`,
  `Digraph.eq_toDigraph_toSimpleGraphStrict`,
  `Digraph.vertexStrongConnectivity_eq_toSimpleGraphStrict`.
- **Rearrangement inequality & concrete witnesses**:
  `Digraph.sum_mul_comp_le_of_antitone`, `Digraph.alphaTwo_fin4_top`,
  `Digraph.alphaTwo_fin4_bot`, `Digraph.vertexStrongConnectivity_fin4_top`,
  `Digraph.vertexStrongConnectivity_fin4_bot`.
-/

public section

open Finset Function

namespace Digraph

section AlphaTwo
variable {V W : Type*}

/-- The $2$-cycle independence number $\alpha_2(D) = \alpha(G(D))$ of a digraph `D`, defined as
the independence number of its strict underlying simple graph `D.toSimpleGraphStrict`. -/
@[expose] noncomputable def alphaTwo (D : Digraph V) : ℕ := D.toSimpleGraphStrict.indepNum

/-- Definitional unfolding of `Digraph.alphaTwo`. -/
lemma alphaTwo_def (D : Digraph V) : D.alphaTwo = D.toSimpleGraphStrict.indepNum := rfl

/-- On a bidirected simple graph `G.toDigraph`, `alphaTwo` coincides with `G.indepNum`. -/
@[simp] theorem alphaTwo_toDigraph (G : SimpleGraph V) : G.toDigraph.alphaTwo = G.indepNum := by
  rw [alphaTwo_def, G.toSimpleGraphStrict_toDigraph]

/-- Inducing `alphaTwo` on a subset `S` agrees with inducing `D.toSimpleGraphStrict` on `S`. -/
theorem alphaTwo_induce (D : Digraph V) (S : Set V) :
    (D.induce S).alphaTwo = (D.toSimpleGraphStrict.induce S).indepNum := by
  rw [alphaTwo_def, toSimpleGraphStrict_induce]

/-- Inducing on a vertex subset cannot increase `alphaTwo` on a finite vertex type. -/
theorem alphaTwo_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).alphaTwo ≤ D.alphaTwo := by
  rw [alphaTwo_induce, alphaTwo_def]
  exact D.toSimpleGraphStrict.indepNum_mono_embedding (SimpleGraph.Embedding.induce S)

/-- The ordinary digraph independence number is at most `D.alphaTwo` on a finite vertex type. -/
theorem indepNum_le_alphaTwo [Finite V] (D : Digraph V) : D.indepNum ≤ D.alphaTwo := by
  rw [indepNum_def, alphaTwo_def]
  exact SimpleGraph.indepNum_anti (toSimpleGraphStrict_subgraph_toSimpleGraphInclusive D)

/-- Adding arcs cannot increase `D.alphaTwo` on a finite vertex type. -/
theorem alphaTwo_mono_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₂.alphaTwo ≤ D₁.alphaTwo := by
  rw [alphaTwo_def, alphaTwo_def]
  exact SimpleGraph.indepNum_anti (toSimpleGraphStrict_mono h)

/-- Digraph isomorphisms preserve `alphaTwo`. -/
theorem Iso.alphaTwo_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.alphaTwo = E.alphaTwo := by
  rw [alphaTwo_def, alphaTwo_def]
  exact SimpleGraph.indepNum_eq_of_iso φ.toSimpleGraphStrict

/-- Every nonempty finite digraph has `1 ≤ D.alphaTwo`. -/
theorem alphaTwo_pos [Finite V] [Nonempty V] (D : Digraph V) : 1 ≤ D.alphaTwo := by
  rw [alphaTwo_def]
  obtain ⟨v⟩ := ‹Nonempty V›
  have hind : D.toSimpleGraphStrict.IsIndepSet (({v} : Finset V) : Set V) := by
    simp [SimpleGraph.IsIndepSet]
  simpa using hind.card_le_indepNum

/-- If `D.alphaTwo ≤ 1` on a finite vertex type, then every pair of distinct vertices is joined by
arcs in both directions (`D.toSimpleGraphStrict = ⊤`). -/
theorem toSimpleGraphStrict_eq_top_of_alphaTwo_le_one [Finite V] {D : Digraph V}
    (h : D.alphaTwo ≤ 1) : D.toSimpleGraphStrict = ⊤ := by
  classical
  rw [alphaTwo_def] at h
  ext u v
  simp only [SimpleGraph.top_adj]
  refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
  by_contra hnadj
  have hind : D.toSimpleGraphStrict.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro x hx y hy hxy hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hxy rfl
    · exact hnadj hadj
    · exact hnadj hadj.symm
    · exact hxy rfl
  have hcard : ({u, v} : Finset V).card ≤ D.toSimpleGraphStrict.indepNum := hind.card_le_indepNum
  rw [Finset.card_pair huv] at hcard
  omega

end AlphaTwo

section DirectedPathReachability
variable {V : Type*}

/-- Extract a simple directed path `P : List V` from `s` to `t` avoiding `X` from a
`TauCeti.ReachableAvoiding D.AdjHom X s t` witness. -/
theorem exists_isDirectedPathFromTo_of_reachableAvoiding {D : Digraph V} {X : Set V} {s t : V}
    (h : TauCeti.ReachableAvoiding D.AdjHom X s t) :
    ∃ P : List V, D.IsDirectedPathFromTo P s t ∧ ∀ w ∈ P, w ∉ X := by
  obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp h
  obtain ⟨q, hqpath, hqsub⟩ := p.exists_isPath_vertices_subset
  rw [TauCeti.ArrowWalk.isPath_def] at hqpath
  refine ⟨q.vertices, ⟨⟨@Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s t q, hqpath,
    isChain_vertices q⟩, @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ s t q,
    q.vertices_getLast?⟩, fun w hw ↦ hp w (hqsub hw)⟩

/-- Construct a `TauCeti.ReachableAvoiding D.AdjHom X s t` witness from a directed path `P` from
`s` to `t` avoiding `X`. -/
theorem reachableAvoiding_of_exists_isDirectedPathFromTo {D : Digraph V} {X : Set V} {s t : V}
    {P : List V} (hP : D.IsDirectedPathFromTo P s t) (hX : ∀ w ∈ P, w ∉ X) :
    TauCeti.ReachableAvoiding D.AdjHom X s t := by
  have hchain : P.IsChain fun v w ↦ Nonempty (D.AdjHom v w) :=
    hP.isDirectedPath.isChain.imp fun _ _ hadj ↦ ⟨⟨hadj⟩⟩
  obtain ⟨p, hp⟩ :=
    TauCeti.ArrowWalk.exists_vertices_eq_of_isChain hchain hP.head?_eq hP.getLast?_eq
  exact TauCeti.reachableAvoiding_def.mpr ⟨p, fun w hw ↦ hX w (hp ▸ hw)⟩

/-- Vertex-list path characterization of `TauCeti.IsVertexStrong D.AdjHom k`. -/
theorem isVertexStrong_iff_directedPath {D : Digraph V} {k : ℕ} :
    TauCeti.IsVertexStrong D.AdjHom k ↔
      (k : ℕ∞) < ENat.card V ∧
        ∀ X : Finset V, X.card < k → ∀ ⦃s⦄, s ∉ X → ∀ ⦃t⦄, t ∉ X →
          ∃ P : List V, D.IsDirectedPathFromTo P s t ∧ ∀ w ∈ P, w ∉ X := by
  rw [TauCeti.isVertexStrong_def]
  refine and_congr_right fun _ ↦ forall_congr' fun X ↦ forall_congr' fun _ ↦
    forall_congr' fun s ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦
      forall_congr' fun _ ↦ ?_
  exact ⟨exists_isDirectedPathFromTo_of_reachableAvoiding,
    fun ⟨_, hP, hX⟩ ↦ reachableAvoiding_of_exists_isDirectedPathFromTo hP hX⟩

end DirectedPathReachability

end Digraph

namespace SimpleGraph

section ConnectivityBridge
variable {V : Type*}

/-- A simple graph `G` is `k`-vertex-connected if and only if its bidirected digraph `G.toDigraph`
is `k`-vertex-strong. -/
theorem isVertexStrong_toDigraph_iff {G : SimpleGraph V} {k : ℕ} :
    TauCeti.IsVertexStrong G.toDigraph.AdjHom k ↔ G.IsVertexConnected k := by
  rw [TauCeti.isVertexStrong_def, isVertexConnected_def,
    ENat.add_one_le_iff (ENat.natCast_ne_top k)]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u v
    rw [isVertexReachable_iff_exists_walk]
    intro s hs hu hv
    lift s to Finset V using Set.encard_lt_top_iff.mp (hs.trans (ENat.natCast_lt_top k))
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hs
    obtain ⟨p, hp⟩ := TauCeti.reachableAvoiding_def.mp (h s hs hu hv)
    refine ⟨Combinatorics.DigraphInterop.arrowWalkToSimpleGraphWalk p, fun x hx hxs ↦ ?_⟩
    rw [Combinatorics.DigraphInterop.support_arrowWalkToSimpleGraphWalk] at hx
    exact hp x hx hxs
  · intro h X hX s hs t ht
    have hXs : (X : Set V).encard < k := by
      rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt]; exact hX
    obtain ⟨w, hw⟩ := isVertexReachable_iff_exists_walk.mp (h s t) hXs hs ht
    refine TauCeti.reachableAvoiding_def.mpr
      ⟨Combinatorics.DigraphInterop.simpleGraphWalkToArrowWalk w, fun x hx hxs ↦ ?_⟩
    rw [Combinatorics.DigraphInterop.vertices_simpleGraphWalkToArrowWalk] at hx
    exact hw x hx hxs

private lemma enat_eq_of_forall_natCast_le_iff {a b : ℕ∞}
    (h : ∀ k : ℕ, (k : ℕ∞) ≤ a ↔ (k : ℕ∞) ≤ b) : a = b := by
  cases a with
  | top => exact (ENat.eq_top_iff_forall_ge.mpr fun k ↦ (h k).mp le_top).symm
  | coe m => cases b with
    | top => exact ENat.eq_top_iff_forall_ge.mpr fun k ↦ (h k).mpr le_top
    | coe n => exact congrArg Nat.cast (le_antisymm (Nat.cast_le.mp ((h m).mp le_rfl))
        (Nat.cast_le.mp ((h n).mpr le_rfl)))

/-- The vertex strong connectivity of `G.toDigraph` equals `G.vertexConnectivity`. -/
theorem vertexStrongConnectivity_toDigraph (G : SimpleGraph V) :
    TauCeti.vertexStrongConnectivity G.toDigraph.AdjHom = G.vertexConnectivity := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · refine enat_eq_of_forall_natCast_le_iff fun k ↦ ?_
    rw [← TauCeti.isVertexStrong_iff_le_vertexStrongConnectivity,
      ← isVertexConnected_iff_le_vertexConnectivity]
    exact isVertexStrong_toDigraph_iff

end ConnectivityBridge

section HamiltonianBridge
variable {V : Type*}

/-- Every Hamiltonian simple graph on at least `3` vertices has a directed Hamiltonian cycle in
its bidirected digraph `G.toDigraph`. -/
theorem IsHamiltonian.hasDirectedHamiltonCycle_toDigraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) (hG : G.IsHamiltonian) :
    G.toDigraph.HasDirectedHamiltonCycle := by
  classical
  obtain ⟨v, c, hc⟩ := hG (by omega : Fintype.card V ≠ 1)
  have hcnil : ¬ c.Nil := hc.not_nil
  let C : List V := c.support.dropLast
  have hClen : C.length = Fintype.card V := by
    rw [List.length_dropLast, c.length_support, hc.length_eq, Nat.add_sub_cancel]
  have hCne : C ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hCnd : C.Nodup := hc.isCycle.nodup_dropLast_support
  have hCchain : C.IsChain G.toDigraph.Adj :=
    c.isChain_adj_support.dropLast.imp fun _ _ hadj ↦ (toDigraph_adj G _ _).mpr hadj
  have hCclose : G.toDigraph.Adj (C.getLast hCne) (C.head hCne) := by
    rw [toDigraph_adj]
    have hdl : c.dropLast.support = C := c.support_dropLast hcnil
    have hdl_ne : c.dropLast.support ≠ [] := hdl.symm ▸ hCne
    have hhead : C.head hCne = v := by
      have hpos : 0 < C.length := List.length_pos_iff.mpr hCne
      rw [List.head_eq_getElem_zero, List.getElem_dropLast hpos]
      exact c.support_getElem_zero
    have hlast : C.getLast hCne = c.penultimate := by
      have h1 : C.getLast hCne = c.dropLast.support.getLast hdl_ne := by
        congr 1; exact hdl.symm
      rw [h1, c.dropLast.getLast_support]
    rw [hlast, hhead]
    exact c.adj_penultimate hcnil
  exact Digraph.IsDirectedCycle.hasDirectedHamiltonCycle_of_length_eq_card
    ⟨hCne, hCnd, hCchain, hCclose⟩ hClen

/-- Every `(u, v)`-Hamiltonian path in `G` yields a directed path from `u` to `v` of length
`Fintype.card V` in `G.toDigraph`. -/
theorem Walk.IsHamiltonian.exists_directedPathFromTo_toDigraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsHamiltonian) :
    ∃ P : List V, G.toDigraph.IsDirectedPathFromTo P u v ∧ P.length = Fintype.card V := by
  refine ⟨p.support, ⟨⟨p.support_ne_nil, hp.isPath.support_nodup, ?_⟩, ?_, ?_⟩,
    hp.length_support⟩
  · exact p.isChain_adj_support.imp fun _ _ hadj ↦ (toDigraph_adj G _ _).mpr hadj
  · rw [List.head?_eq_some_head p.support_ne_nil, p.head_support]
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

end HamiltonianBridge

end SimpleGraph

namespace Digraph

section SymmetricCharacterization
variable {V : Type*}

/-- Every loopless symmetric digraph `D` equals the bidirected digraph of `D.toSimpleGraphStrict`.
-/
theorem eq_toDigraph_toSimpleGraphStrict {D : Digraph V}
    (hloop : D.IsLoopless) (hsymm : D.IsSymmetric) :
    D.toSimpleGraphStrict.toDigraph = D := by
  ext u v
  rw [SimpleGraph.toDigraph_adj]
  exact ⟨fun h ↦ h.2.1, fun huv ↦ ⟨hloop.ne_of_adj huv, huv, hsymm huv⟩⟩

/-- For every loopless symmetric digraph `D`, `TauCeti.vertexStrongConnectivity D.AdjHom` equals
`D.toSimpleGraphStrict.vertexConnectivity`. -/
theorem vertexStrongConnectivity_eq_toSimpleGraphStrict {D : Digraph V}
    (hloop : D.IsLoopless) (hsymm : D.IsSymmetric) :
    TauCeti.vertexStrongConnectivity D.AdjHom = D.toSimpleGraphStrict.vertexConnectivity := by
  conv_lhs => rw [← eq_toDigraph_toSimpleGraphStrict hloop hsymm]
  exact D.toSimpleGraphStrict.vertexStrongConnectivity_toDigraph

end SymmetricCharacterization

section Rearrangement

/-- **Antitone rearrangement inequality on `Fin m`**: for `Antitone` sequences `f, g : Fin m → ℕ`
and any permutation `σ : Equiv.Perm (Fin m)`, `∑ i, f i * g (σ i) ≤ ∑ i, f i * g i`. -/
theorem sum_mul_comp_le_of_antitone {m : ℕ} {f g : Fin m → ℕ}
    (hf : Antitone f) (hg : Antitone g) (σ : Equiv.Perm (Fin m)) :
    ∑ i : Fin m, f i * g (σ i) ≤ ∑ i : Fin m, f i * g i :=
  (hf.monovary hg).sum_mul_comp_perm_le_sum_mul

end Rearrangement

section Witnesses

/-- Positive witness for `alphaTwo` on `⊤ : Digraph (Fin 4)`: `(⊤ : Digraph (Fin 4)).alphaTwo = 1`.
-/
theorem alphaTwo_fin4_top : (⊤ : Digraph (Fin 4)).alphaTwo = 1 := by
  rw [alphaTwo_def, toSimpleGraphStrict_top]
  exact SimpleGraph.indepNum_top_of_nonempty

/-- Negative/complementary witness for `alphaTwo` on `⊥ : Digraph (Fin 4)`:
`(⊥ : Digraph (Fin 4)).alphaTwo = 4`. -/
theorem alphaTwo_fin4_bot : (⊥ : Digraph (Fin 4)).alphaTwo = 4 := by
  rw [alphaTwo_def, toSimpleGraphStrict_bot, SimpleGraph.indepNum_bot, Nat.card_fin]

/-- Positive witness for `vertexStrongConnectivity` on the loopless complete digraph on `Fin 4`:
`TauCeti.vertexStrongConnectivity (⊤ : SimpleGraph (Fin 4)).toDigraph.AdjHom = 3`. -/
theorem vertexStrongConnectivity_fin4_top :
    TauCeti.vertexStrongConnectivity (⊤ : SimpleGraph (Fin 4)).toDigraph.AdjHom = 3 := by
  rw [SimpleGraph.vertexStrongConnectivity_toDigraph, SimpleGraph.vertexConnectivity_top,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

/-- Negative witness for `vertexStrongConnectivity` on `(⊥ : Digraph (Fin 4))`:
`TauCeti.vertexStrongConnectivity (⊥ : Digraph (Fin 4)).AdjHom = 0`. -/
theorem vertexStrongConnectivity_fin4_bot :
    TauCeti.vertexStrongConnectivity (⊥ : Digraph (Fin 4)).AdjHom = 0 := by
  rw [← SimpleGraph.toDigraph_bot, SimpleGraph.vertexStrongConnectivity_toDigraph]
  have hlt : ¬ ((1 : ℕ) : ℕ∞) ≤ (⊥ : SimpleGraph (Fin 4)).vertexConnectivity := by
    rw [← SimpleGraph.isVertexConnected_iff_le_vertexConnectivity]
    simpa [SimpleGraph.isVertexConnected_one] using
      fun hconn _ ↦ (SimpleGraph.not_connected_bot (V := Fin 4)) hconn
  have hlt' : (⊥ : SimpleGraph (Fin 4)).vertexConnectivity < 1 := lt_of_not_ge hlt
  exact Order.lt_one_iff.mp (by simpa using hlt')

end Witnesses

end Digraph

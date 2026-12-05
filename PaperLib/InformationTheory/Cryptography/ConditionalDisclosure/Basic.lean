module

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.Basic

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Conditional Disclosure of Secrets: Characteristic Graphs, Cover Number, and Entropic Schemes

Foundational formalization of Conditional Disclosure of Secrets (CDS) in Lean under standard Lean
axioms:

1. **Characteristic bipartite graphs** (`PaperLib.InformationTheory.CDSInstance`,
   `PaperLib.InformationTheory.CDSInstance.ofFunction`): pairs of edge-disjoint bipartite simple
   graphs `(G_Q, G_U)` on `α ⊕ β` encoding qualified (authorized) and unqualified (unauthorized)
   input pairs, with bipartite adjacency, edge-disjointness, and coloring API.
2. **Connected qualified edge covers and minimum cover number**
   (`PaperLib.InformationTheory.CDSInstance.IsQualifiedPath`,
   `PaperLib.InformationTheory.CDSInstance.IsUnqualifiedPath`,
   `PaperLib.InformationTheory.CDSInstance.IsInternalQualifiedEdge`,
   `PaperLib.InformationTheory.CDSInstance.IsConnectedEdgeCover`,
   `PaperLib.InformationTheory.CDSInstance.pairCoverNumber`,
   `PaperLib.InformationTheory.CDSInstance.minCoverNumber`): connected subgraphs of `G_Q` covering
   an unqualified path together with an internal qualified edge, the universal lower bound
   `5 ≤ M.card` (`PaperLib.InformationTheory.CDSInstance.five_le_card_of_isConnectedEdgeCover`,
   `PaperLib.InformationTheory.CDSInstance.five_le_pairCoverNumber`,
   `PaperLib.InformationTheory.CDSInstance.five_le_minCoverNumber`) proved via bipartite walk
   parity, edge-disjointness, and the connected-graph edge bound `|V(M)| - 1 ≤ |M|`, and a sharp
   `5`-edge witness (`PaperLib.InformationTheory.CDSInstance.fiveEdgeWitness`).
3. **Entropic CDS schemes and capacity** (`PaperLib.InformationTheory.EntropicCDSScheme`,
   `PaperLib.InformationTheory.EntropicCDSScheme.probMeasure`,
   `PaperLib.InformationTheory.EntropicCDSScheme.secretRV`,
   `PaperLib.InformationTheory.EntropicCDSScheme.noiseRV`,
   `PaperLib.InformationTheory.EntropicCDSScheme.jointSignalRV`,
   `PaperLib.InformationTheory.EntropicCDSScheme.IsCDSScheme`,
   `PaperLib.InformationTheory.EntropicCDSScheme.rate`,
   `PaperLib.InformationTheory.CDSInstance.AchievableEntropicRate`,
   `PaperLib.InformationTheory.CDSInstance.entropicCapacity`): uniform secret-and-noise probability
   spaces, independence of secret and noise, secret entropy evaluation, deterministic signal
   conditional entropy vanishing, scheme correctness and security, communication rate
   `L / (2 * N)`, and non-vacuity witnesses over `ZMod 2`.

## Main definitions

- `PaperLib.InformationTheory.CDSInstance`, `PaperLib.InformationTheory.CDSInstance.ofFunction`.
- `PaperLib.InformationTheory.CDSInstance.IsQualifiedPath`,
  `PaperLib.InformationTheory.CDSInstance.IsUnqualifiedPath`,
  `PaperLib.InformationTheory.CDSInstance.IsInternalQualifiedEdge`,
  `PaperLib.InformationTheory.CDSInstance.IsConnectedEdgeCover`,
  `PaperLib.InformationTheory.CDSInstance.pairCoverNumber`,
  `PaperLib.InformationTheory.CDSInstance.minCoverNumber`.
- `PaperLib.InformationTheory.EntropicCDSScheme`,
  `PaperLib.InformationTheory.EntropicCDSScheme.probMeasure`,
  `PaperLib.InformationTheory.EntropicCDSScheme.secretRV`,
  `PaperLib.InformationTheory.EntropicCDSScheme.noiseRV`,
  `PaperLib.InformationTheory.EntropicCDSScheme.jointSignalRV`,
  `PaperLib.InformationTheory.EntropicCDSScheme.IsCDSScheme`,
  `PaperLib.InformationTheory.EntropicCDSScheme.rate`,
  `PaperLib.InformationTheory.CDSInstance.AchievableEntropicRate`,
  `PaperLib.InformationTheory.CDSInstance.entropicCapacity`.

## Main results

- `PaperLib.InformationTheory.CDSInstance.five_le_card_of_isConnectedEdgeCover`,
  `PaperLib.InformationTheory.CDSInstance.five_le_pairCoverNumber`,
  `PaperLib.InformationTheory.CDSInstance.five_le_minCoverNumber`,
  `PaperLib.InformationTheory.CDSInstance.fiveEdgeWitness_minCoverNumber`.
- `PaperLib.InformationTheory.EntropicCDSScheme.secretRV_indepFun_noiseRV`,
  `PaperLib.InformationTheory.EntropicCDSScheme.shannonEntropyRVReal_secretRV`,
  `PaperLib.InformationTheory.EntropicCDSScheme.condEntropyRVReal_jointSignalRV_self`,
  `PaperLib.InformationTheory.EntropicCDSScheme.IsCDSScheme.indepFun_of_unqualified`,
  `PaperLib.InformationTheory.CDSInstance.rate_le_one_of_isCDSScheme`,
  `PaperLib.InformationTheory.CDSInstance.entropicCapacity_le_one_of_qualified_adj`,
  `PaperLib.InformationTheory.EntropicCDSScheme.eqTwoBitScheme_isCDSScheme`.

## References

- Y. Gertner, Y. Ishai, E. Kushilevitz, and T. Malkin, *Protecting data privacy in private
  information retrieval schemes*, Journal of Computer and System Sciences (2000),
  doi:10.1006/jcss.1999.1689.
- R. Cramer, I. B. Damgård, and J. B. Nielsen, *Secure Multiparty Computation and Secret Sharing*,
  Cambridge University Press (2015), doi:10.1017/CBO9781107337756.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, Wiley (2006),
  ISBN 978-0-471-24195-9.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace PaperLib.InformationTheory

/-! ### 1. Characteristic Bipartite Graphs for Conditional Disclosure of Secrets -/

/-- A Conditional Disclosure of Secrets (CDS) characteristic graph instance on Alice's input type
`α` and Bob's input type `β`, consisting of two edge-disjoint bipartite graphs on `α ⊕ β`:
`qualifiedGraph` for authorized pairs and `unqualifiedGraph` for unauthorized pairs. -/
@[ext]
structure CDSInstance (α β : Type*) where
  /-- The bipartite simple graph of qualified (authorized) vertex pairs. -/
  qualifiedGraph : SimpleGraph (α ⊕ β)
  /-- The bipartite simple graph of unqualified (unauthorized) vertex pairs. -/
  unqualifiedGraph : SimpleGraph (α ⊕ β)
  /-- Every edge of `qualifiedGraph` joins a left vertex (`α`) and a right vertex (`β`). -/
  qualified_bipartite : ∀ {u v}, qualifiedGraph.Adj u v →
    (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  /-- Every edge of `unqualifiedGraph` joins a left vertex (`α`) and a right vertex (`β`). -/
  unqualified_bipartite : ∀ {u v}, unqualifiedGraph.Adj u v →
    (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)
  /-- The qualified and unqualified graphs share no edges. -/
  disjoint_edges : Disjoint qualifiedGraph unqualifiedGraph

namespace CDSInstance

section BasicAPI

variable {α β : Type*} (G : CDSInstance α β)

/-- Adjacent vertices in `G.qualifiedGraph` lie on opposite sides of the bipartition `α ⊕ β`. -/
theorem qualified_adj_ne_isLeft {u v : α ⊕ β} (h : G.qualifiedGraph.Adj u v) :
    u.isLeft ≠ v.isLeft := by
  rcases G.qualified_bipartite h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp_all

/-- Adjacent vertices in `G.unqualifiedGraph` lie on opposite sides of the bipartition `α ⊕ β`. -/
theorem unqualified_adj_ne_isLeft {u v : α ⊕ β} (h : G.unqualifiedGraph.Adj u v) :
    u.isLeft ≠ v.isLeft := by
  rcases G.unqualified_bipartite h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp_all

/-- Adjacent vertices in `G.qualifiedGraph` have distinct `isRight` flags. -/
theorem qualified_adj_ne_isRight {u v : α ⊕ β} (h : G.qualifiedGraph.Adj u v) :
    u.isRight ≠ v.isRight := by
  rcases G.qualified_bipartite h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp_all

/-- Adjacent vertices in `G.unqualifiedGraph` have distinct `isRight` flags. -/
theorem unqualified_adj_ne_isRight {u v : α ⊕ β} (h : G.unqualifiedGraph.Adj u v) :
    u.isRight ≠ v.isRight := by
  rcases G.unqualified_bipartite h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp_all

/-- No two left vertices are adjacent in `G.qualifiedGraph`. -/
@[simp] theorem not_qualified_adj_inl_inl (x x' : α) :
    ¬ G.qualifiedGraph.Adj (Sum.inl x) (Sum.inl x') := fun h ↦ G.qualified_adj_ne_isLeft h rfl

/-- No two right vertices are adjacent in `G.qualifiedGraph`. -/
@[simp] theorem not_qualified_adj_inr_inr (y y' : β) :
    ¬ G.qualifiedGraph.Adj (Sum.inr y) (Sum.inr y') := fun h ↦ G.qualified_adj_ne_isRight h rfl

/-- No two left vertices are adjacent in `G.unqualifiedGraph`. -/
@[simp] theorem not_unqualified_adj_inl_inl (x x' : α) :
    ¬ G.unqualifiedGraph.Adj (Sum.inl x) (Sum.inl x') := fun h ↦ G.unqualified_adj_ne_isLeft h rfl

/-- No two right vertices are adjacent in `G.unqualifiedGraph`. -/
@[simp] theorem not_unqualified_adj_inr_inr (y y' : β) :
    ¬ G.unqualifiedGraph.Adj (Sum.inr y) (Sum.inr y') := fun h ↦ G.unqualified_adj_ne_isRight h rfl

/-- Symmetry of adjacency in `G.qualifiedGraph`. -/
theorem qualified_adj_comm {u v : α ⊕ β} :
    G.qualifiedGraph.Adj u v ↔ G.qualifiedGraph.Adj v u := G.qualifiedGraph.adj_comm u v

/-- Symmetry of adjacency in `G.unqualifiedGraph`. -/
theorem unqualified_adj_comm {u v : α ⊕ β} :
    G.unqualifiedGraph.Adj u v ↔ G.unqualifiedGraph.Adj v u := G.unqualifiedGraph.adj_comm u v

/-- An edge of `G.qualifiedGraph` cannot also be an edge of `G.unqualifiedGraph`. -/
theorem not_unqualified_adj_of_qualified_adj {u v : α ⊕ β} (h : G.qualifiedGraph.Adj u v) :
    ¬ G.unqualifiedGraph.Adj u v := by
  intro hu
  have hinf : (G.qualifiedGraph ⊓ G.unqualifiedGraph).Adj u v := ⟨h, hu⟩
  rw [G.disjoint_edges.eq_bot] at hinf
  exact hinf

/-- An edge of `G.unqualifiedGraph` cannot also be an edge of `G.qualifiedGraph`. -/
theorem not_qualified_adj_of_unqualified_adj {u v : α ⊕ β} (h : G.unqualifiedGraph.Adj u v) :
    ¬ G.qualifiedGraph.Adj u v := fun hq ↦ G.not_unqualified_adj_of_qualified_adj hq h

/-- The edge sets of `G.qualifiedGraph` and `G.unqualifiedGraph` are disjoint. -/
theorem disjoint_edgeSet : Disjoint G.qualifiedGraph.edgeSet G.unqualifiedGraph.edgeSet := by
  rw [Set.disjoint_left]
  intro e hq hu
  induction e using Sym2.ind with
  | _ u v => exact G.not_unqualified_adj_of_qualified_adj hq hu

/-- Canonical `Bool` two-coloring of `G.qualifiedGraph` via `Sum.isLeft`. -/
def qualifiedColoring : G.qualifiedGraph.Coloring Bool :=
  SimpleGraph.Coloring.mk Sum.isLeft fun h ↦ G.qualified_adj_ne_isLeft h

/-- Canonical `Bool` two-coloring of `G.unqualifiedGraph` via `Sum.isLeft`. -/
def unqualifiedColoring : G.unqualifiedGraph.Coloring Bool :=
  SimpleGraph.Coloring.mk Sum.isLeft fun h ↦ G.unqualified_adj_ne_isLeft h

/-- `G.qualifiedGraph` is bipartite. -/
theorem qualifiedGraph_isBipartite : G.qualifiedGraph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u ↦ if u.isLeft then 0 else 1) fun {u v} h ↦ by
    have hne := G.qualified_adj_ne_isLeft h
    cases hu : u.isLeft <;> cases hv : v.isLeft <;> simp_all⟩

/-- `G.unqualifiedGraph` is bipartite. -/
theorem unqualifiedGraph_isBipartite : G.unqualifiedGraph.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun u ↦ if u.isLeft then 0 else 1) fun {u v} h ↦ by
    have hne := G.unqualified_adj_ne_isLeft h
    cases hu : u.isLeft <;> cases hv : v.isLeft <;> simp_all⟩

/-- Construct a `CDSInstance α β` from a promise domain `I : Set (α × β)` and a Boolean predicate
`f : α → β → Bool`: pairs `(x, y) ∈ I` with `f x y = true` form `qualifiedGraph`, while pairs
`(x, y) ∈ I` with `f x y = false` form `unqualifiedGraph`. -/
def ofFunction {α β : Type*} (I : Set (α × β)) (f : α → β → Bool) : CDSInstance α β where
  qualifiedGraph :=
    { Adj u v := ∃ x y, (x, y) ∈ I ∧ f x y = true ∧
        ((u = Sum.inl x ∧ v = Sum.inr y) ∨ (u = Sum.inr y ∧ v = Sum.inl x))
      symm := ⟨by rintro u v ⟨x, y, hI, hf, h | h⟩ <;> exact ⟨x, y, hI, hf, by tauto⟩⟩
      loopless := ⟨by rintro u ⟨x, y, _, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h⟩ }
  unqualifiedGraph :=
    { Adj u v := ∃ x y, (x, y) ∈ I ∧ f x y = false ∧
        ((u = Sum.inl x ∧ v = Sum.inr y) ∨ (u = Sum.inr y ∧ v = Sum.inl x))
      symm := ⟨by rintro u v ⟨x, y, hI, hf, h | h⟩ <;> exact ⟨x, y, hI, hf, by tauto⟩⟩
      loopless := ⟨by rintro u ⟨x, y, _, _, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> cases h⟩ }
  qualified_bipartite := by rintro u v ⟨x, y, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  unqualified_bipartite := by rintro u v ⟨x, y, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  disjoint_edges := by
    intro H hq hu
    rw [le_bot_iff]
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    intro huv
    rcases hq huv with ⟨x, y, _, ht, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases hu huv with ⟨x', y', _, hf, h'⟩ <;>
      rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      cases h1 <;> cases h2 <;> simp [ht] at hf

/-- Characterization of `(ofFunction I f).qualifiedGraph.Adj (Sum.inl x) (Sum.inr y)`. -/
@[simp, grind =]
theorem ofFunction_qualifiedGraph_adj_inl_inr (I : Set (α × β)) (f : α → β → Bool)
    (x : α) (y : β) :
    (ofFunction I f).qualifiedGraph.Adj (Sum.inl x) (Sum.inr y) ↔
      (x, y) ∈ I ∧ f x y = true := by
  dsimp only [ofFunction]
  refine ⟨?_, fun ⟨hI, hf⟩ ↦ ⟨x, y, hI, hf, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨x', y', hI, hf, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · cases h1; cases h2; exact ⟨hI, hf⟩
  · cases h1

/-- Characterization of `(ofFunction I f).qualifiedGraph.Adj (Sum.inr y) (Sum.inl x)`. -/
@[simp, grind =]
theorem ofFunction_qualifiedGraph_adj_inr_inl (I : Set (α × β)) (f : α → β → Bool)
    (y : β) (x : α) :
    (ofFunction I f).qualifiedGraph.Adj (Sum.inr y) (Sum.inl x) ↔
      (x, y) ∈ I ∧ f x y = true := by rw [qualified_adj_comm, ofFunction_qualifiedGraph_adj_inl_inr]

/-- Characterization of `(ofFunction I f).unqualifiedGraph.Adj (Sum.inl x) (Sum.inr y)`. -/
@[simp, grind =]
theorem ofFunction_unqualifiedGraph_adj_inl_inr (I : Set (α × β)) (f : α → β → Bool)
    (x : α) (y : β) :
    (ofFunction I f).unqualifiedGraph.Adj (Sum.inl x) (Sum.inr y) ↔
      (x, y) ∈ I ∧ f x y = false := by
  dsimp only [ofFunction]
  refine ⟨?_, fun ⟨hI, hf⟩ ↦ ⟨x, y, hI, hf, Or.inl ⟨rfl, rfl⟩⟩⟩
  rintro ⟨x', y', hI, hf, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · cases h1; cases h2; exact ⟨hI, hf⟩
  · cases h1

/-- Characterization of `(ofFunction I f).unqualifiedGraph.Adj (Sum.inr y) (Sum.inl x)`. -/
@[simp, grind =]
theorem ofFunction_unqualifiedGraph_adj_inr_inl (I : Set (α × β)) (f : α → β → Bool)
    (y : β) (x : α) :
    (ofFunction I f).unqualifiedGraph.Adj (Sum.inr y) (Sum.inl x) ↔
      (x, y) ∈ I ∧ f x y = false := by
  rw [unqualified_adj_comm, ofFunction_unqualifiedGraph_adj_inl_inr]

end BasicAPI

/-! ### 2. Connected Qualified Edge Covers and Minimum Cover Number -/

section EdgeCovers

variable {α β : Type*} (G : CDSInstance α β)

/-- A walk in `G.qualifiedGraph` is a qualified path when it is a simple path (`p.IsPath`). -/
def IsQualifiedPath {u v : α ⊕ β} (p : G.qualifiedGraph.Walk u v) : Prop := p.IsPath

/-- Equivalence characterization of `CDSInstance.IsQualifiedPath`. -/
@[simp] theorem isQualifiedPath_iff {u v : α ⊕ β} (p : G.qualifiedGraph.Walk u v) :
    G.IsQualifiedPath p ↔ p.IsPath := Iff.rfl

/-- A walk in `G.unqualifiedGraph` is an unqualified path when it is a simple path (`p.IsPath`). -/
def IsUnqualifiedPath {u v : α ⊕ β} (p : G.unqualifiedGraph.Walk u v) : Prop := p.IsPath

/-- Equivalence characterization of `CDSInstance.IsUnqualifiedPath`. -/
@[simp] theorem isUnqualifiedPath_iff {u v : α ⊕ β} (p : G.unqualifiedGraph.Walk u v) :
    G.IsUnqualifiedPath p ↔ p.IsPath := Iff.rfl

/-- An edge `e : Sym2 (α ⊕ β)` is an *internal qualified edge* of an unqualified walk `p` if `e`
belongs to `G.qualifiedGraph.edgeSet`, `p` is a path in `G.unqualifiedGraph`, and both endpoints
of `e` lie on `p.support`. -/
def IsInternalQualifiedEdge (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) : Prop :=
  e ∈ G.qualifiedGraph.edgeSet ∧ p.IsPath ∧ ∃ a b, e = s(a, b) ∧ a ∈ p.support ∧ b ∈ p.support

/-- Definitional unfolding of `CDSInstance.IsInternalQualifiedEdge`. -/
theorem isInternalQualifiedEdge_def (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) :
    G.IsInternalQualifiedEdge e p =
      (e ∈ G.qualifiedGraph.edgeSet ∧ p.IsPath ∧
        ∃ a b, e = s(a, b) ∧ a ∈ p.support ∧ b ∈ p.support) := by rfl

/-- A finite edge set `M : Finset (Sym2 (α ⊕ β))` is a *connected edge cover* for `(e, p)` if:
(1) every edge in `M` belongs to `G.qualifiedGraph.edgeSet`,
(2) `e ∈ M`,
(3) the subgraph `SimpleGraph.fromEdgeSet (M : Set (Sym2 (α ⊕ β)))` is connected on the set of
    vertices incident to `M`, and
(4) every vertex of `p.support` is incident to at least one edge in `M`. -/
def IsConnectedEdgeCover (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) (M : Finset (Sym2 (α ⊕ β))) : Prop :=
  (∀ e' ∈ M, e' ∈ G.qualifiedGraph.edgeSet) ∧
  e ∈ M ∧
  (∀ x y, (∃ ex ∈ M, x ∈ ex) → (∃ ey ∈ M, y ∈ ey) →
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 (α ⊕ β)))).Reachable x y) ∧
  (∀ w ∈ p.support, ∃ e' ∈ M, w ∈ e')

/-- Definitional unfolding of `CDSInstance.IsConnectedEdgeCover`. -/
theorem isConnectedEdgeCover_def (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) (M : Finset (Sym2 (α ⊕ β))) :
    G.IsConnectedEdgeCover e p M =
      ((∀ e' ∈ M, e' ∈ G.qualifiedGraph.edgeSet) ∧
        e ∈ M ∧
        (∀ x y, (∃ ex ∈ M, x ∈ ex) → (∃ ey ∈ M, y ∈ ey) →
          (SimpleGraph.fromEdgeSet (M : Set (Sym2 (α ⊕ β)))).Reachable x y) ∧
        (∀ w ∈ p.support, ∃ e' ∈ M, w ∈ e')) := by rfl

/-- The *pair cover number* of `(e, p)` in `G`, defined as the infimum in `WithTop ℕ` of `M.card`
over all connected edge covers `M` for `(e, p)`. -/
def pairCoverNumber (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) : WithTop ℕ :=
  sInf {k : WithTop ℕ | ∃ M, G.IsConnectedEdgeCover e p M ∧ k = (M.card : WithTop ℕ)}

/-- Definitional unfolding of `CDSInstance.pairCoverNumber`. -/
theorem pairCoverNumber_def (e : Sym2 (α ⊕ β)) {u v : α ⊕ β}
    (p : G.unqualifiedGraph.Walk u v) :
    G.pairCoverNumber e p =
      sInf {k : WithTop ℕ | ∃ M, G.IsConnectedEdgeCover e p M ∧ k = (M.card : WithTop ℕ)} := by rfl

/-- The *minimum cover number* of `G`, defined as the infimum in `WithTop ℕ` of
`G.pairCoverNumber e p` over all internal qualified edges `e` of unqualified paths `p` in `G`. -/
def minCoverNumber : WithTop ℕ :=
  sInf {k : WithTop ℕ | ∃ (e : Sym2 (α ⊕ β)) (u v : α ⊕ β)
    (p : G.unqualifiedGraph.Walk u v),
    G.IsInternalQualifiedEdge e p ∧ k = G.pairCoverNumber e p}

/-- Definitional unfolding of `CDSInstance.minCoverNumber`. -/
theorem minCoverNumber_def :
    G.minCoverNumber =
      sInf {k : WithTop ℕ | ∃ (e : Sym2 (α ⊕ β)) (u v : α ⊕ β)
        (p : G.unqualifiedGraph.Walk u v),
        G.IsInternalQualifiedEdge e p ∧ k = G.pairCoverNumber e p} := by rfl

private lemma ne_of_isLeft_ne {α β : Type*} {x y : α ⊕ β} (h : x.isLeft ≠ y.isLeft) : x ≠ y :=
  fun heq ↦ h (heq ▸ rfl)

private lemma bool_ne_of_ne_of_ne {a b c : Bool} (hab : a ≠ b) (hbc : b ≠ c) : a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

private lemma walk_getVert_isLeft_eq_iff_even_sub {α β : Type*} {H : SimpleGraph (α ⊕ β)}
    (hbip : ∀ {u v}, H.Adj u v → u.isLeft ≠ v.isLeft) {u v : α ⊕ β} (p : H.Walk u v) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      ((p.getVert i).isLeft = (p.getVert j).isLeft ↔ Even (j - i)) := by
  intro i j hij hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ k ih =>
    have hk_le : i + k ≤ p.length := by omega
    have hadj : H.Adj (p.getVert (i + k)) (p.getVert (i + k + 1)) :=
      p.adj_getVert_succ (by omega)
    have hne : (p.getVert (i + k)).isLeft ≠ (p.getVert (i + k + 1)).isLeft := hbip hadj
    have ihk := ih (Nat.le_add_right i k) hk_le
    rw [Nat.even_add_one]
    cases h1 : (p.getVert i).isLeft <;>
      cases h2 : (p.getVert (i + k)).isLeft <;>
      cases h3 : (p.getVert (i + k + 1)).isLeft <;>
      simp_all

private lemma card_biUnion_toFinset_le_card_add_one {V : Type*} [DecidableEq V]
    {M : Finset (Sym2 V)} (hne : M.Nonempty)
    (hconn : ∀ x y, (∃ ex ∈ M, x ∈ ex) → (∃ ey ∈ M, y ∈ ey) →
      (SimpleGraph.fromEdgeSet (M : Set (Sym2 V))).Reachable x y) :
    (M.biUnion Sym2.toFinset).card ≤ M.card + 1 := by
  let VM : Finset V := M.biUnion Sym2.toFinset
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (M : Set (Sym2 V))
  have hmemVM : ∀ x : V, x ∈ VM ↔ ∃ e' ∈ M, x ∈ e' := fun x ↦ by
    simp [VM, Sym2.mem_toFinset]
  have hwalkVM : ∀ {x y : V}, x ∈ VM → ∀ (q : H.Walk x y), ∀ z ∈ q.support, z ∈ VM := by
    intro x y hx q
    induction q with
    | nil =>
      intro z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hx
    | @cons a b c hadj q' ih =>
      intro z hz
      have hb : b ∈ VM :=
        (hmemVM b).2 ⟨s(a, b), ((SimpleGraph.fromEdgeSet_adj _).1 hadj).1, Sym2.mem_mk_right a b⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hx
      · exact ih hb z hz'
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀_VM⟩ : ∃ v₀, v₀ ∈ VM := by
    induction e₀ using Sym2.ind with
    | _ x y => exact ⟨x, (hmemVM x).2 ⟨s(x, y), he₀, Sym2.mem_mk_left x y⟩⟩
  have hIndConn : (H.induce (VM : Set V)).Connected := by
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨v₀, hv₀_VM⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨q⟩ := hconn v₀ y ((hmemVM v₀).1 hv₀_VM) ((hmemVM y).1 hy)
    exact ⟨q.induce (VM : Set V) fun z hz ↦ hwalkVM hv₀_VM q z hz⟩
  have hle := hIndConn.card_vert_le_card_edgeSet_add_one
  have hV_card : Nat.card ↥(VM : Set V) = (M.biUnion Sym2.toFinset).card :=
    (Nat.card_coe_set_eq (VM : Set V)).trans (Set.ncard_coe_finset VM)
  have hE_card : Nat.card (H.induce (VM : Set V)).edgeSet ≤ M.card := by
    let φ : (H.induce (VM : Set V)).edgeSet → M := fun ⟨e', he'⟩ ↦
      ⟨Sym2.map Subtype.val e', by
        induction e' using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at he'
          simpa using he'.1⟩
    have hφ : Function.Injective φ := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      ext : 1
      have hval : Sym2.map Subtype.val e₁ = Sym2.map Subtype.val e₂ := congrArg Subtype.val h
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          change s(x₁.1, y₁.1) = s(x₂.1, y₂.1) at hval
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [Subtype.ext hx, Subtype.ext hy]
    exact (Nat.card_le_card_of_injective φ hφ).trans_eq
      ((Nat.card_coe_set_eq (M : Set (Sym2 V))).trans (Set.ncard_coe_finset M))
  omega

/-- Every connected qualified edge cover `M` of an internal qualified edge `e` along an
unqualified path `p` contains at least `5` edges. -/
theorem five_le_card_of_isConnectedEdgeCover {e : Sym2 (α ⊕ β)} {u v : α ⊕ β}
    {p : G.unqualifiedGraph.Walk u v} {M : Finset (Sym2 (α ⊕ β))}
    (he : G.IsInternalQualifiedEdge e p) (hcov : G.IsConnectedEdgeCover e p M) :
    5 ≤ M.card := by
  classical
  obtain ⟨he_qual, hp_path, a, b, rfl, ha, hb⟩ := he
  obtain ⟨hM_qual, heM, hM_conn, hp_cov⟩ := hcov
  have hVM_le : (M.biUnion Sym2.toFinset).card ≤ M.card + 1 :=
    card_biUnion_toFinset_le_card_add_one ⟨s(a, b), heM⟩ hM_conn
  have hp_VM : ∀ w ∈ p.support, w ∈ M.biUnion Sym2.toFinset := fun w hw ↦ by
    obtain ⟨e', he'M, hwe'⟩ := hp_cov w hw
    exact Finset.mem_biUnion.2 ⟨e', he'M, Sym2.mem_toFinset.2 hwe'⟩
  obtain ⟨ia, hga, hia_le⟩ := p.mem_support_iff_exists_getVert.1 ha
  obtain ⟨ib, hgb, hib_le⟩ := p.mem_support_iff_exists_getVert.1 hb
  obtain ⟨i, j, hij_le, hj_le, hs03⟩ :
      ∃ i j : ℕ, i ≤ j ∧ j ≤ p.length ∧ s(p.getVert i, p.getVert j) = s(a, b) := by
    rcases le_total ia ib with h | h
    · exact ⟨ia, ib, h, hib_le, by rw [hga, hgb]⟩
    · exact ⟨ib, ia, h, hia_le, by rw [hga, hgb, Sym2.eq_swap]⟩
  have hi_le : i ≤ p.length := hij_le.trans hj_le
  have hadj03 : G.qualifiedGraph.Adj (p.getVert i) (p.getVert j) := by
    rw [← SimpleGraph.mem_edgeSet, hs03]
    exact he_qual
  have hij_lt : i < j := lt_of_le_of_ne hij_le fun hij_eq ↦ hadj03.ne (by rw [hij_eq])
  have hij_ne_succ : j ≠ i + 1 := by
    intro hsucc
    have hu03 : G.unqualifiedGraph.Adj (p.getVert i) (p.getVert j) := by
      simpa [hsucc] using p.adj_getVert_succ (by omega : i < p.length)
    exact G.not_unqualified_adj_of_qualified_adj hadj03 hu03
  have hodd : ¬ Even (j - i) := by
    rw [← walk_getVert_isLeft_eq_iff_even_sub G.unqualified_adj_ne_isLeft p hij_le hj_le]
    exact G.qualified_adj_ne_isLeft hadj03
  have hsix_VM : 6 ≤ (M.biUnion Sym2.toFinset).card := by
    by_cases hj3 : j = i + 3
    · subst hj3
      let v₀ := p.getVert i
      let v₁ := p.getVert (i + 1)
      let v₂ := p.getVert (i + 2)
      let v₃ := p.getVert (i + 3)
      have hi1_le : i + 1 ≤ p.length := by omega
      have hi2_le : i + 2 ≤ p.length := by omega
      have hinj := hp_path.getVert_injOn
      have h01 : v₀ ≠ v₁ := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self i) (hinj hi_le hi1_le h)
      have h02 : v₀ ≠ v₂ := fun h ↦ Nat.ne_of_lt (by omega : i < i + 2) (hinj hi_le hi2_le h)
      have h03 : v₀ ≠ v₃ := hadj03.ne
      have h12 : v₁ ≠ v₂ := fun h ↦ Nat.ne_of_lt (by omega : i + 1 < i + 2) (hinj hi1_le hi2_le h)
      have h13 : v₁ ≠ v₃ := fun h ↦ Nat.ne_of_lt (by omega : i + 1 < i + 3) (hinj hi1_le hj_le h)
      have h23 : v₂ ≠ v₃ := fun h ↦ Nat.ne_of_lt (by omega : i + 2 < i + 3) (hinj hi2_le hj_le h)
      have hadj01 : G.unqualifiedGraph.Adj v₀ v₁ := p.adj_getVert_succ (by omega)
      have hadj12 : G.unqualifiedGraph.Adj v₁ v₂ := p.adj_getVert_succ (by omega)
      have hadj23 : G.unqualifiedGraph.Adj v₂ v₃ := p.adj_getVert_succ (by omega)
      obtain ⟨e₁, he₁M, hv₁e₁⟩ := hp_cov v₁ (p.getVert_mem_support (i + 1))
      obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.1 hv₁e₁
      have hw₁_VM : w₁ ∈ M.biUnion Sym2.toFinset :=
        Finset.mem_biUnion.2 ⟨s(v₁, w₁), he₁M, by simp⟩
      have hadj_1w1 : G.qualifiedGraph.Adj v₁ w₁ := hM_qual s(v₁, w₁) he₁M
      obtain ⟨e₂, he₂M, hv₂e₂⟩ := hp_cov v₂ (p.getVert_mem_support (i + 2))
      obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.1 hv₂e₂
      have hw₂_VM : w₂ ∈ M.biUnion Sym2.toFinset :=
        Finset.mem_biUnion.2 ⟨s(v₂, w₂), he₂M, by simp⟩
      have hadj_2w2 : G.qualifiedGraph.Adj v₂ w₂ := hM_qual s(v₂, w₂) he₂M
      have hb01 : v₀.isLeft ≠ v₁.isLeft := G.unqualified_adj_ne_isLeft hadj01
      have hb12 : v₁.isLeft ≠ v₂.isLeft := G.unqualified_adj_ne_isLeft hadj12
      have hb03 : v₀.isLeft ≠ v₃.isLeft := G.qualified_adj_ne_isLeft hadj03
      have hw1_L : w₁.isLeft = v₀.isLeft :=
        bool_ne_of_ne_of_ne (G.qualified_adj_ne_isLeft hadj_1w1).symm hb01.symm
      have hw2_L : w₂.isLeft = v₁.isLeft :=
        bool_ne_of_ne_of_ne (G.qualified_adj_ne_isLeft hadj_2w2).symm hb12.symm
      have hw1_ne_v0 : w₁ ≠ v₀ :=
        fun h ↦ G.not_qualified_adj_of_unqualified_adj hadj01.symm (h ▸ hadj_1w1)
      have hw1_ne_v1 : w₁ ≠ v₁ := hadj_1w1.ne'
      have hw1_ne_v2 : w₁ ≠ v₂ :=
        fun h ↦ G.not_qualified_adj_of_unqualified_adj hadj12 (h ▸ hadj_1w1)
      have hw1_ne_v3 : w₁ ≠ v₃ := ne_of_isLeft_ne (hw1_L ▸ hb03)
      have hw2_ne_v0 : w₂ ≠ v₀ := ne_of_isLeft_ne (hw2_L ▸ hb01.symm)
      have hw2_ne_v1 : w₂ ≠ v₁ :=
        fun h ↦ G.not_qualified_adj_of_unqualified_adj hadj12.symm (h ▸ hadj_2w2)
      have hw2_ne_v2 : w₂ ≠ v₂ := hadj_2w2.ne'
      have hw2_ne_v3 : w₂ ≠ v₃ :=
        fun h ↦ G.not_qualified_adj_of_unqualified_adj hadj23 (h ▸ hadj_2w2)
      have hw2_ne_w1 : w₂ ≠ w₁ := ne_of_isLeft_ne (hw2_L ▸ hw1_L ▸ hb01.symm)
      let S6 : Finset (α ⊕ β) := {v₀, v₁, v₂, v₃, w₁, w₂}
      have hS6_sub : S6 ⊆ M.biUnion Sym2.toFinset := by
        intro z hz
        simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact hp_VM _ (p.getVert_mem_support _) | exact hw₁_VM | exact hw₂_VM
      have hS6_card : S6.card = 6 := by
        simp [S6, h01, h02, h03, hw1_ne_v0.symm, hw2_ne_v0.symm, h12, h13, hw1_ne_v1.symm,
          hw2_ne_v1.symm, h23, hw1_ne_v2.symm, hw2_ne_v2.symm, hw1_ne_v3.symm, hw2_ne_v3.symm,
          hw2_ne_w1.symm]
      exact hS6_card ▸ Finset.card_le_card hS6_sub
    · have hj5 : i + 5 ≤ j := by
        have hne2 : j - i ≠ 2 := fun h2 ↦ hodd (h2 ▸ even_two)
        have hne4 : j - i ≠ 4 := fun h4 ↦ hodd (h4 ▸ (by decide : Even 4))
        omega
      let S6 : Finset (α ⊕ β) := (Finset.range 6).image fun k ↦ p.getVert (i + k)
      have hS6_sub : S6 ⊆ M.biUnion Sym2.toFinset := fun z hz ↦ by
        rcases Finset.mem_image.1 hz with ⟨k, _, rfl⟩
        exact hp_VM _ (p.getVert_mem_support (i + k))
      have hS6_card : S6.card = 6 := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
        have := hp_path.getVert_injOn (by omega : i + k₁ ≤ p.length)
          (by omega : i + k₂ ≤ p.length) heq
        omega
      exact hS6_card ▸ Finset.card_le_card hS6_sub
  omega

/-- The pair cover number of any internal qualified edge `e` along an unqualified path `p` in `G`
is at least `5`. -/
theorem five_le_pairCoverNumber {e : Sym2 (α ⊕ β)} {u v : α ⊕ β}
    {p : G.unqualifiedGraph.Walk u v} (he : G.IsInternalQualifiedEdge e p) :
    (5 : WithTop ℕ) ≤ G.pairCoverNumber e p :=
  le_sInf fun _ ⟨_, hcov, hk⟩ ↦ hk ▸ Nat.cast_le.2 (G.five_le_card_of_isConnectedEdgeCover he hcov)

/-- The minimum cover number `G.minCoverNumber` of any CDS characteristic graph `G` is at least
`5`. -/
theorem five_le_minCoverNumber : (5 : WithTop ℕ) ≤ G.minCoverNumber :=
  le_sInf fun _ ⟨_, _, _, _, he, hk⟩ ↦ hk ▸ G.five_le_pairCoverNumber he

end EdgeCovers

end CDSInstance

/-! ### 3. Entropic CDS Schemes, Validity, Rate, and Capacity -/

/-- An entropic Conditional Disclosure of Secrets (CDS) scheme over a finite field `F` for
Alice's input type `α` and Bob's input type `β`: Alice and Bob share a uniform random noise vector
of length `LZ`, wish to conditionally disclose a uniform secret vector of length `L`, and each
send a message vector of length `N > 0` over `F`. -/
structure EntropicCDSScheme (α β F : Type*) where
  /-- Length of the secret vector over `F`. -/
  L : ℕ
  /-- Length of the shared random noise vector over `F`. -/
  LZ : ℕ
  /-- Per-party message length over `F`. -/
  N : ℕ
  /-- Positivity of the per-party message length `N`. -/
  N_pos : 0 < N
  /-- Alice's encoding map taking her input, secret vector, and shared randomness to her message. -/
  encodeA : α → (Fin L → F) → (Fin LZ → F) → (Fin N → F)
  /-- Bob's encoding map taking his input, secret vector, and shared randomness to his message. -/
  encodeB : β → (Fin L → F) → (Fin LZ → F) → (Fin N → F)

namespace EntropicCDSScheme

section SchemeTheory

variable {α β F : Type*}

/-- The uniform probability measure on `(Fin S.L → F) × (Fin S.LZ → F)` inducing independent
uniform secret and shared randomness vectors. -/
def probMeasure [Fintype F] [Nonempty F] [MeasurableSpace F]
    (S : EntropicCDSScheme α β F) :
    Measure ((Fin S.L → F) × (Fin S.LZ → F)) :=
  (PMF.uniformFintype ((Fin S.L → F) × (Fin S.LZ → F))).toMeasure

/-- Definitional unfolding of `EntropicCDSScheme.probMeasure`. -/
lemma probMeasure_def [Fintype F] [Nonempty F] [MeasurableSpace F]
    (S : EntropicCDSScheme α β F) :
    S.probMeasure = (PMF.uniformFintype ((Fin S.L → F) × (Fin S.LZ → F))).toMeasure := by rfl

/-- `S.probMeasure` is a probability measure. -/
instance instIsProbabilityMeasureProbMeasure [Fintype F] [Nonempty F] [MeasurableSpace F]
    (S : EntropicCDSScheme α β F) : IsProbabilityMeasure S.probMeasure :=
  PMF.toMeasure.isProbabilityMeasure _

/-- The secret random variable extracting the `Fin S.L → F` component from `(s, z)`. -/
def secretRV (S : EntropicCDSScheme α β F) :
    (Fin S.L → F) × (Fin S.LZ → F) → (Fin S.L → F) := Prod.fst

/-- Definitional unfolding of `EntropicCDSScheme.secretRV`. -/
lemma secretRV_def (S : EntropicCDSScheme α β F) : S.secretRV = Prod.fst := by rfl

/-- The shared randomness (noise) random variable extracting the `Fin S.LZ → F` component from
`(s, z)`. -/
def noiseRV (S : EntropicCDSScheme α β F) :
    (Fin S.L → F) × (Fin S.LZ → F) → (Fin S.LZ → F) := Prod.snd

/-- Definitional unfolding of `EntropicCDSScheme.noiseRV`. -/
lemma noiseRV_def (S : EntropicCDSScheme α β F) : S.noiseRV = Prod.snd := by rfl

/-- The joint transcript random variable `(S.encodeA x s z, S.encodeB y s z)` observed for input
pair `(x, y) : α × β`. -/
def jointSignalRV (S : EntropicCDSScheme α β F) (x : α) (y : β) :
    (Fin S.L → F) × (Fin S.LZ → F) → (Fin S.N → F) × (Fin S.N → F) :=
  fun ω ↦ (S.encodeA x ω.1 ω.2, S.encodeB y ω.1 ω.2)

/-- Definitional unfolding of `EntropicCDSScheme.jointSignalRV`. -/
lemma jointSignalRV_def (S : EntropicCDSScheme α β F) (x : α) (y : β) :
    S.jointSignalRV x y = fun ω ↦ (S.encodeA x ω.1 ω.2, S.encodeB y ω.1 ω.2) := by rfl

private lemma measurable_of_finite_singleton {A B : Type*} [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] (f : A → B) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma toMeasure_uniformFintype_prod (X Y : Type*) [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] :
    (PMF.uniformFintype (X × Y)).toMeasure =
      (PMF.uniformFintype X).toMeasure.prod (PMF.uniformFintype Y).toMeasure := by
  refine Measure.ext_of_singleton fun ⟨x, y⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_equiv_uniformFintype {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) :
    (PMF.uniformFintype Ω).toMeasure.map e = (PMF.uniformFintype Ω).toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_of_finite_singleton e) (measurableSet_singleton y),
    show (e ⁻¹' {y} : Set Ω) = {e.symm y} by ext x; simp [Equiv.eq_symm_apply],
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply]

private lemma map_secretRV_probMeasure [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) :
    S.probMeasure.map S.secretRV = (PMF.uniformFintype (Fin S.L → F)).toMeasure := by
  rw [probMeasure_def, secretRV_def, toMeasure_uniformFintype_prod, Measure.map_fst_prod,
    measure_univ, one_smul]

private lemma map_noiseRV_probMeasure [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) :
    S.probMeasure.map S.noiseRV = (PMF.uniformFintype (Fin S.LZ → F)).toMeasure := by
  rw [probMeasure_def, noiseRV_def, toMeasure_uniformFintype_prod, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- The secret random variable `S.secretRV` and shared randomness `S.noiseRV` are independent
under `S.probMeasure`. -/
theorem secretRV_indepFun_noiseRV [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) :
    S.secretRV ⟂ᵢ[S.probMeasure] S.noiseRV := by
  rw [secretRV_def, noiseRV_def, indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  rw [← secretRV_def S, ← noiseRV_def S, map_secretRV_probMeasure, map_noiseRV_probMeasure,
    probMeasure_def, ← toMeasure_uniformFintype_prod]
  exact Measure.map_id

/-- The real-valued discrete Shannon entropy of `S.secretRV` under `S.probMeasure` equals
`S.L * Real.log (Fintype.card F)`. -/
theorem shannonEntropyRVReal_secretRV [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) :
    shannonEntropyRVReal S.secretRV S.probMeasure = (S.L : ℝ) * Real.log (Fintype.card F) := by
  rw [shannonEntropyRVReal_def, map_secretRV_probMeasure, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

/-- The real-valued discrete Shannon entropy of `S.noiseRV` under `S.probMeasure` equals
`S.LZ * Real.log (Fintype.card F)`. -/
theorem shannonEntropyRVReal_noiseRV [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) :
    shannonEntropyRVReal S.noiseRV S.probMeasure = (S.LZ : ℝ) * Real.log (Fintype.card F) := by
  rw [shannonEntropyRVReal_def, map_noiseRV_probMeasure, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Real.log_pow]

/-- The joint signal `S.jointSignalRV x y` is a deterministic function of `(S.secretRV, S.noiseRV)`,
so its conditional Shannon entropy given `id` vanishes. -/
theorem condEntropyRVReal_jointSignalRV_self [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] (S : EntropicCDSScheme α β F) (x : α) (y : β) :
    condEntropyRVReal (S.jointSignalRV x y) id S.probMeasure = 0 := by
  change condEntropyRVReal ((S.jointSignalRV x y) ∘ id) id S.probMeasure = 0
  exact condEntropyRVReal_comp_self (measurable_of_finite_singleton _) aemeasurable_id

/-- Correctness and security of an entropic CDS scheme `S` for a characteristic graph instance `G`:
(1) for every qualified pair `(x, y)`, `H(secret | jointSignal x y) = 0` (correctness), and
(2) for every unqualified pair `(x, y)`, `H(secret | jointSignal x y) = H(secret)` (security). -/
def IsCDSScheme [Fintype F] [Nonempty F] [MeasurableSpace F]
    (S : EntropicCDSScheme α β F) (G : CDSInstance α β) : Prop :=
  (∀ x y, G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y) →
    condEntropyRVReal S.secretRV (S.jointSignalRV x y) S.probMeasure = 0) ∧
  (∀ x y, G.unqualifiedGraph.Adj (Sum.inl x) (Sum.inr y) →
    condEntropyRVReal S.secretRV (S.jointSignalRV x y) S.probMeasure =
      shannonEntropyRVReal S.secretRV S.probMeasure)

/-- Definitional unfolding of `EntropicCDSScheme.IsCDSScheme`. -/
lemma isCDSScheme_def [Fintype F] [Nonempty F] [MeasurableSpace F]
    (S : EntropicCDSScheme α β F) (G : CDSInstance α β) :
    S.IsCDSScheme G =
      ((∀ x y, G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y) →
        condEntropyRVReal S.secretRV (S.jointSignalRV x y) S.probMeasure = 0) ∧
      (∀ x y, G.unqualifiedGraph.Adj (Sum.inl x) (Sum.inr y) →
        condEntropyRVReal S.secretRV (S.jointSignalRV x y) S.probMeasure =
          shannonEntropyRVReal S.secretRV S.probMeasure)) := by rfl

/-- For an unqualified pair `(x, y)`, security of `S` is equivalent to statistical independence
`S.secretRV ⟂ᵢ[S.probMeasure] S.jointSignalRV x y`. -/
theorem IsCDSScheme.indepFun_of_unqualified [Fintype F] [Nonempty F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {S : EntropicCDSScheme α β F} {G : CDSInstance α β}
    (hS : S.IsCDSScheme G) {x : α} {y : β}
    (hadj : G.unqualifiedGraph.Adj (Sum.inl x) (Sum.inr y)) :
    S.secretRV ⟂ᵢ[S.probMeasure] S.jointSignalRV x y :=
  (condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
    (measurable_of_finite_singleton _).aemeasurable).1 (hS.2 x y hadj)

/-- The communication rate `S.L / (2 * S.N)` (secret symbols per total communicated symbol) of
an entropic CDS scheme `S`. -/
def rate (S : EntropicCDSScheme α β F) : ℝ := (S.L : ℝ) / (2 * S.N)

/-- Definitional unfolding of `EntropicCDSScheme.rate`. -/
lemma rate_def (S : EntropicCDSScheme α β F) : S.rate = (S.L : ℝ) / (2 * S.N) := by rfl

/-- The communication rate `S.rate` of any entropic CDS scheme is nonnegative. -/
theorem rate_nonneg (S : EntropicCDSScheme α β F) : 0 ≤ S.rate := by rw [rate_def]; positivity

end SchemeTheory

end EntropicCDSScheme

namespace CDSInstance

section Capacity

variable {α β : Type*} (G : CDSInstance α β)

/-- A nonnegative real rate `R` is *achievable* by entropic CDS schemes for `G` if there exist a
finite field `F` and a valid entropic CDS scheme `S : EntropicCDSScheme α β F` with `R ≤ S.rate`. -/
def AchievableEntropicRate (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (F : Type) (_ : Field F) (_ : Fintype F)
    (_ : MeasurableSpace F) (_ : MeasurableSingletonClass F)
    (S : EntropicCDSScheme α β F), S.IsCDSScheme G ∧ R ≤ S.rate

/-- Definitional unfolding of `CDSInstance.AchievableEntropicRate`. -/
lemma achievableEntropicRate_def (R : ℝ) :
    G.AchievableEntropicRate R =
      (0 ≤ R ∧ ∃ (F : Type) (_ : Field F) (_ : Fintype F)
        (_ : MeasurableSpace F) (_ : MeasurableSingletonClass F)
        (S : EntropicCDSScheme α β F), S.IsCDSScheme G ∧ R ≤ S.rate) := by rfl

/-- Downward closure of `CDSInstance.AchievableEntropicRate` on `[0, ∞)`. -/
theorem achievableEntropicRate_of_le {G : CDSInstance α β} {R₁ R₂ : ℝ} (h0 : 0 ≤ R₁)
    (h12 : R₁ ≤ R₂) (h2 : G.AchievableEntropicRate R₂) : G.AchievableEntropicRate R₁ := by
  obtain ⟨_, F, _, _, _, _, S, hS, hR₂⟩ := h2
  exact ⟨h0, F, inferInstance, inferInstance, inferInstance, inferInstance, S, hS, h12.trans hR₂⟩

/-- The *entropic CDS capacity* of `G`, defined as the supremum of all achievable entropic CDS
rates. -/
def entropicCapacity : ℝ := sSup {R : ℝ | G.AchievableEntropicRate R}

/-- Definitional unfolding of `CDSInstance.entropicCapacity`. -/
lemma entropicCapacity_def :
    G.entropicCapacity = sSup {R : ℝ | G.AchievableEntropicRate R} := by rfl

/-- The entropic CDS capacity of any characteristic graph instance `G` is nonnegative. -/
theorem entropicCapacity_nonneg : 0 ≤ G.entropicCapacity :=
  Real.sSup_nonneg fun _ hR ↦ hR.1

/-- Whenever `G.qualifiedGraph` has at least one edge `(Sum.inl x, Sum.inr y)`, every valid
entropic CDS scheme `S` satisfies `S.rate ≤ 1`. -/
theorem rate_le_one_of_isCDSScheme {F : Type*} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {G : CDSInstance α β} {S : EntropicCDSScheme α β F}
    (hS : S.IsCDSScheme G) {x : α} {y : β}
    (hadj : G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y)) :
    S.rate ≤ 1 := by
  have hU : AEMeasurable S.secretRV S.probMeasure := measurable_fst.aemeasurable
  have hV : AEMeasurable (S.jointSignalRV x y) S.probMeasure :=
    (EntropicCDSScheme.measurable_of_finite_singleton _).aemeasurable
  have hle_sig : shannonEntropyRVReal S.secretRV S.probMeasure ≤
      shannonEntropyRVReal (S.jointSignalRV x y) S.probMeasure := by
    linarith [hS.1 x y hadj, shannonEntropyRVReal_prod_eq_right hU hV,
      shannonEntropyRVReal_prod_eq_left hU hV,
      condEntropyRVReal_nonneg (S.jointSignalRV x y) S.secretRV S.probMeasure]
  have hsig_le : shannonEntropyRVReal (S.jointSignalRV x y) S.probMeasure ≤
      (2 * (S.N : ℝ)) * Real.log (Fintype.card F) := by
    refine (shannonEntropyReal_le_log_card _).trans_eq ?_
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.cast_pow,
      Real.log_pow]
    push_cast; ring
  have hle_card := hle_sig.trans hsig_le
  rw [S.shannonEntropyRVReal_secretRV] at hle_card
  have hlog_pos : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (Fintype.one_lt_card_iff.2 ⟨0, 1, zero_ne_one⟩))
  have hLN : (S.L : ℝ) ≤ 2 * (S.N : ℝ) := le_of_mul_le_mul_right hle_card hlog_pos
  have hN_pos : (0 : ℝ) < S.N := Nat.cast_pos.2 S.N_pos
  rw [S.rate_def, div_le_one (by positivity)]
  exact hLN

/-- Whenever `G.qualifiedGraph` has at least one edge, `G.entropicCapacity ≤ 1`. -/
theorem entropicCapacity_le_one_of_qualified_adj {G : CDSInstance α β} {x : α} {y : β}
    (hadj : G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y)) :
    G.entropicCapacity ≤ 1 := by
  rw [entropicCapacity_def]
  by_cases hne : {R : ℝ | G.AchievableEntropicRate R}.Nonempty
  · refine csSup_le hne ?_
    rintro R ⟨_, F, _, _, _, _, S, hS, hR⟩
    exact hR.trans (rate_le_one_of_isCDSScheme hS hadj)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; norm_num

/-- Whenever `G.qualifiedGraph` has an edge and `S.IsCDSScheme G`, `S.rate ≤ G.entropicCapacity`. -/
theorem le_entropicCapacity_of_isCDSScheme {F : Type} [Field F] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {G : CDSInstance α β} {S : EntropicCDSScheme α β F}
    (hS : S.IsCDSScheme G) {x : α} {y : β}
    (hadj : G.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y)) :
    S.rate ≤ G.entropicCapacity :=
  le_csSup ⟨1, fun _ ⟨_, _, _, _, _, _, _, hS', hR⟩ ↦
    hR.trans (rate_le_one_of_isCDSScheme hS' hadj)⟩
    ⟨S.rate_nonneg, F, inferInstance, inferInstance, inferInstance, inferInstance, S, hS, le_rfl⟩

end Capacity

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witness

/-- A single-edge bipartite CDS instance on `Unit ⊕ Unit`: `(Sum.inl (), Sum.inr ())` is a
qualified edge and `unqualifiedGraph` is empty. -/
def trivialSingleEdge : CDSInstance Unit Unit := ofFunction Set.univ (fun _ _ ↦ true)

/-- The unique pair `(Sum.inl (), Sum.inr ())` is adjacent in `trivialSingleEdge.qualifiedGraph`. -/
@[simp] theorem trivialSingleEdge_qualifiedGraph_adj (x y : Unit) :
    trivialSingleEdge.qualifiedGraph.Adj (Sum.inl x) (Sum.inr y) := by simp [trivialSingleEdge]

/-- `trivialSingleEdge.unqualifiedGraph` has no edges. -/
@[simp] theorem not_trivialSingleEdge_unqualifiedGraph_adj (u v : Unit ⊕ Unit) :
    ¬ trivialSingleEdge.unqualifiedGraph.Adj u v := by
  rcases u with x | y <;> rcases v with x' | y' <;> simp [trivialSingleEdge]

/-- A `6`-vertex bipartite CDS instance on `Fin 3 ⊕ Fin 3` containing a length-`3` unqualified
path `Sum.inl 0 — Sum.inr 0 — Sum.inl 1 — Sum.inr 1` with internal qualified chord
`s(Sum.inl 0, Sum.inr 1)` covered by `5` qualified edges, witnessing sharpness of
`five_le_card_of_isConnectedEdgeCover`, `five_le_pairCoverNumber`, and `five_le_minCoverNumber`. -/
def fiveEdgeWitness : CDSInstance (Fin 3) (Fin 3) :=
  ofFunction Set.univ fun x y : Fin 3 ↦
    !((x == 0 && y == 0) || (x == 1 && y == 0) || (x == 1 && y == 1))

/-- The length-`3` unqualified path `Sum.inl 0 — Sum.inr 0 — Sum.inl 1 — Sum.inr 1` in
`CDSInstance.fiveEdgeWitness`. -/
def fiveEdgeWitnessPath :
    fiveEdgeWitness.unqualifiedGraph.Walk (Sum.inl 0) (Sum.inr 1) :=
  SimpleGraph.Walk.cons (v := Sum.inr 0) (by simp [fiveEdgeWitness])
    (SimpleGraph.Walk.cons (v := Sum.inl 1) (by simp [fiveEdgeWitness])
      (SimpleGraph.Walk.cons (v := Sum.inr 1) (by simp [fiveEdgeWitness])
        SimpleGraph.Walk.nil))

/-- The internal qualified edge `s(Sum.inl 0, Sum.inr 1)` of `CDSInstance.fiveEdgeWitnessPath`. -/
def fiveEdgeWitnessEdge : Sym2 (Fin 3 ⊕ Fin 3) := s(Sum.inl 0, Sum.inr 1)

/-- The `5`-edge connected qualified cover of `(fiveEdgeWitnessEdge, fiveEdgeWitnessPath)`. -/
def fiveEdgeWitnessCover : Finset (Sym2 (Fin 3 ⊕ Fin 3)) :=
  {s(Sum.inl 0, Sum.inr 1), s(Sum.inl 2, Sum.inr 0), s(Sum.inl 1, Sum.inr 2),
    s(Sum.inl 2, Sum.inr 2), s(Sum.inl 2, Sum.inr 1)}

/-- `CDSInstance.fiveEdgeWitnessEdge` is an internal qualified edge of
`CDSInstance.fiveEdgeWitnessPath`. -/
theorem fiveEdgeWitnessEdge_isInternal :
    fiveEdgeWitness.IsInternalQualifiedEdge fiveEdgeWitnessEdge fiveEdgeWitnessPath := by
  refine ⟨?_, ?_, Sum.inl 0, Sum.inr 1, rfl, ?_, ?_⟩
  · simp [fiveEdgeWitnessEdge, fiveEdgeWitness]
  · rw [SimpleGraph.Walk.isPath_def]; dsimp only [fiveEdgeWitnessPath]; simp
  · simp [fiveEdgeWitnessPath]
  · simp [fiveEdgeWitnessPath]

/-- `CDSInstance.fiveEdgeWitnessCover` is a connected qualified edge cover of cardinality `5` for
`(fiveEdgeWitnessEdge, fiveEdgeWitnessPath)`. -/
theorem fiveEdgeWitnessCover_isConnectedEdgeCover :
    fiveEdgeWitness.IsConnectedEdgeCover
      fiveEdgeWitnessEdge fiveEdgeWitnessPath fiveEdgeWitnessCover := by
  let H := SimpleGraph.fromEdgeSet (fiveEdgeWitnessCover : Set (Sym2 (Fin 3 ⊕ Fin 3)))
  have hadj : ∀ {a b : Fin 3 ⊕ Fin 3}, s(a, b) ∈ fiveEdgeWitnessCover → a ≠ b → H.Adj a b :=
    fun hab hne ↦ (SimpleGraph.fromEdgeSet_adj _).2 ⟨hab, hne⟩
  have h01 : H.Adj (Sum.inl 0) (Sum.inr 1) := hadj (by simp [fiveEdgeWitnessCover]) (by decide)
  have h20 : H.Adj (Sum.inl 2) (Sum.inr 0) := hadj (by simp [fiveEdgeWitnessCover]) (by decide)
  have h12 : H.Adj (Sum.inl 1) (Sum.inr 2) := hadj (by simp [fiveEdgeWitnessCover]) (by decide)
  have h22 : H.Adj (Sum.inl 2) (Sum.inr 2) := hadj (by simp [fiveEdgeWitnessCover]) (by decide)
  have h21 : H.Adj (Sum.inl 2) (Sum.inr 1) := hadj (by simp [fiveEdgeWitnessCover]) (by decide)
  have hreach_center : ∀ x, (∃ ex ∈ fiveEdgeWitnessCover, x ∈ ex) →
      H.Reachable x (Sum.inl 2) := by
    rintro x ⟨ex, hex, hx⟩
    simp only [fiveEdgeWitnessCover, Finset.mem_insert, Finset.mem_singleton] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
      first
      | exact SimpleGraph.Reachable.refl _
      | exact h21.symm.reachable
      | exact h20.symm.reachable
      | exact h22.symm.reachable
      | exact h01.reachable.trans h21.symm.reachable
      | exact h12.reachable.trans h22.symm.reachable
  refine ⟨fun e' he' ↦ ?_, by simp [fiveEdgeWitnessEdge, fiveEdgeWitnessCover],
    fun x y hx hy ↦ (hreach_center x hx).trans (hreach_center y hy).symm, fun w hw ↦ ?_⟩
  · simp only [fiveEdgeWitnessCover, Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl <;> simp [fiveEdgeWitness]
  · simp only [fiveEdgeWitnessPath, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨s(Sum.inl 0, Sum.inr 1), by simp [fiveEdgeWitnessCover], by simp⟩
    · exact ⟨s(Sum.inl 2, Sum.inr 0), by simp [fiveEdgeWitnessCover], by simp⟩
    · exact ⟨s(Sum.inl 1, Sum.inr 2), by simp [fiveEdgeWitnessCover], by simp⟩
    · exact ⟨s(Sum.inl 0, Sum.inr 1), by simp [fiveEdgeWitnessCover], by simp⟩

/-- Sharpness of `five_le_minCoverNumber`: `CDSInstance.fiveEdgeWitness.minCoverNumber = 5`. -/
theorem fiveEdgeWitness_minCoverNumber : fiveEdgeWitness.minCoverNumber = 5 := by
  have hpair : fiveEdgeWitness.pairCoverNumber fiveEdgeWitnessEdge fiveEdgeWitnessPath = 5 :=
    le_antisymm
      (sInf_le ⟨fiveEdgeWitnessCover, fiveEdgeWitnessCover_isConnectedEdgeCover, by decide⟩)
      (fiveEdgeWitness.five_le_pairCoverNumber fiveEdgeWitnessEdge_isInternal)
  exact le_antisymm
    (sInf_le ⟨fiveEdgeWitnessEdge, Sum.inl 0, Sum.inr 1, fiveEdgeWitnessPath,
      fiveEdgeWitnessEdge_isInternal, hpair.symm⟩)
    fiveEdgeWitness.five_le_minCoverNumber

/-- Two-bit equality CDS instance on `Bool ⊕ Bool`: `(x, y)` is qualified when `x = y` and
unqualified when `x ≠ y`. -/
@[expose] def eqTwoBitWitness : CDSInstance Bool Bool := ofFunction Set.univ fun x y ↦ x == y

end Witness

end CDSInstance

namespace EntropicCDSScheme

/-- Concrete `1`-bit secret, `0`-noise, `1`-bit per-party message entropic CDS scheme over
`ZMod 2` for `CDSInstance.trivialSingleEdge`, achieving communication rate `1 / 2`. -/
def trivialSingleEdge : EntropicCDSScheme Unit Unit (ZMod 2) where
  L := 1
  LZ := 0
  N := 1
  N_pos := Nat.one_pos
  encodeA := fun _ s _ ↦ s
  encodeB := fun _ _ _ ↦ 0

/-- The communication rate of `EntropicCDSScheme.trivialSingleEdge` is `1 / 2`. -/
theorem trivialSingleEdge_rate : trivialSingleEdge.rate = 1 / 2 := by
  rw [rate_def]; norm_num [trivialSingleEdge]

/-- `EntropicCDSScheme.trivialSingleEdge` is a valid entropic CDS scheme for
`CDSInstance.trivialSingleEdge`. -/
theorem trivialSingleEdge_isCDSScheme :
    trivialSingleEdge.IsCDSScheme CDSInstance.trivialSingleEdge := by
  refine ⟨fun x y _ ↦ ?_, fun x y h ↦ False.elim (by simp at h)⟩
  have hsec : trivialSingleEdge.secretRV = Prod.fst ∘ trivialSingleEdge.jointSignalRV x y := by
    ext ω i; rfl
  rw [hsec]
  exact condEntropyRVReal_comp_self measurable_fst (measurable_of_finite_singleton _).aemeasurable

/-- Rate `1 / 2` is achievable for `CDSInstance.trivialSingleEdge`. -/
theorem achievableEntropicRate_trivialSingleEdge :
    CDSInstance.trivialSingleEdge.AchievableEntropicRate (1 / 2) :=
  ⟨by norm_num, ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance,
    trivialSingleEdge, trivialSingleEdge_isCDSScheme, le_of_eq trivialSingleEdge_rate.symm⟩

/-- Concrete `1`-bit secret, `1`-bit noise, `1`-bit per-party message one-time-pad CDS scheme over
`ZMod 2` realizing `CDSInstance.eqTwoBitWitness` (having both qualified and unqualified pairs)
at communication rate `1 / 2`. -/
def eqTwoBitScheme : EntropicCDSScheme Bool Bool (ZMod 2) where
  L := 1
  LZ := 1
  N := 1
  N_pos := Nat.one_pos
  encodeA := fun x s z ↦ if x then s + z else z
  encodeB := fun y s z ↦ if y then z else s + z

/-- `EntropicCDSScheme.eqTwoBitScheme` has communication rate `1 / 2`. -/
theorem eqTwoBitScheme_rate : eqTwoBitScheme.rate = 1 / 2 := by
  rw [rate_def]; norm_num [eqTwoBitScheme]

/-- `EntropicCDSScheme.eqTwoBitScheme` realizes `CDSInstance.eqTwoBitWitness`, witnessing joint
non-vacuity of both qualified correctness and unqualified security. -/
theorem eqTwoBitScheme_isCDSScheme :
    eqTwoBitScheme.IsCDSScheme CDSInstance.eqTwoBitWitness := by
  refine ⟨fun x y hadj ↦ ?_, fun x y hadj ↦ ?_⟩
  · simp only [CDSInstance.eqTwoBitWitness, CDSInstance.ofFunction_qualifiedGraph_adj_inl_inr,
      Set.mem_univ, beq_iff_eq, true_and] at hadj
    subst hadj
    have hsec : eqTwoBitScheme.secretRV =
        (fun p : (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2) ↦ if x then p.1 - p.2 else p.2 - p.1) ∘
          eqTwoBitScheme.jointSignalRV x x := by
      rw [secretRV_def, jointSignalRV_def]
      dsimp only [eqTwoBitScheme]
      ext ω i
      cases x <;> simp
    rw [hsec]
    exact condEntropyRVReal_comp_self (measurable_of_finite_singleton _)
      (measurable_of_finite_singleton _).aemeasurable
  · simp only [CDSInstance.eqTwoBitWitness, CDSInstance.ofFunction_unqualifiedGraph_adj_inl_inr,
      Set.mem_univ, beq_eq_false_iff_ne, ne_eq, true_and] at hadj
    rw [secretRV_def, condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_fst.aemeasurable
      (measurable_of_finite_singleton _).aemeasurable]
    rcases x with _ | _ <;> rcases y with _ | _
    · exact False.elim (hadj rfl)
    · have hsig : eqTwoBitScheme.jointSignalRV false true =
          (fun z : Fin 1 → ZMod 2 ↦ (z, z)) ∘ eqTwoBitScheme.noiseRV := by ext ω i <;> rfl
      rw [hsig]
      exact eqTwoBitScheme.secretRV_indepFun_noiseRV.comp measurable_id
        (measurable_of_finite_singleton _)
    · let Ω := (Fin 1 → ZMod 2) × (Fin 1 → ZMod 2)
      let φ : Ω ≃ Ω :=
        { toFun := fun ω ↦ (ω.1, ω.1 + ω.2)
          invFun := fun ω ↦ (ω.1, ω.2 - ω.1)
          left_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl (add_sub_cancel_left s z)
          right_inv := fun ⟨s, u⟩ ↦ Prod.ext rfl (add_sub_cancel s u) }
      have hindep_sum : (Prod.fst : Ω → Fin 1 → ZMod 2) ⟂ᵢ[(PMF.uniformFintype Ω).toMeasure]
          (fun ω : Ω ↦ ω.1 + ω.2) := by
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          (measurable_of_finite_singleton _).aemeasurable]
        change (PMF.uniformFintype Ω).toMeasure.map φ =
          ((PMF.uniformFintype Ω).toMeasure.map Prod.fst).prod
            ((PMF.uniformFintype Ω).toMeasure.map (Prod.snd ∘ φ))
        rw [← Measure.map_map measurable_snd (measurable_of_finite_singleton φ),
          map_equiv_uniformFintype φ]
        have hind : (Prod.fst : Ω → Fin 1 → ZMod 2) ⟂ᵢ[(PMF.uniformFintype Ω).toMeasure]
            Prod.snd := eqTwoBitScheme.secretRV_indepFun_noiseRV
        rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable] at hind
        rwa [show (fun ω : Ω ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id] at hind
      have hsig : eqTwoBitScheme.jointSignalRV true false =
          (fun u : Fin 1 → ZMod 2 ↦ (u, u)) ∘ (fun ω : Ω ↦ ω.1 + ω.2) := by ext ω i <;> rfl
      change (Prod.fst : Ω → Fin 1 → ZMod 2) ⟂ᵢ[(PMF.uniformFintype Ω).toMeasure]
        (eqTwoBitScheme.jointSignalRV true false)
      rw [hsig]
      exact hindep_sum.comp measurable_id (measurable_of_finite_singleton _)
    · exact False.elim (hadj rfl)

end EntropicCDSScheme

end PaperLib.InformationTheory

end

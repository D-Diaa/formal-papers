module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.Chain

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Ring

/-!
# Vertex-Labeled Directed Graphs and the Labeled Direct Product

This module develops the combinatorial theory of vertex-labeled directed and undirected graphs,
their finite and infinite walk spellings, extremal string-matching invariants, and the labeled
direct product $G_1 \otimes G_2$ (the subgraph of the tensor/direct product induced by pairs of
equally labeled vertices), formalized under standard Lean axioms.

## Main definitions

* `PaperLib.LabeledDigraph`: vertex-labeled directed graph extending `Digraph V` with
  `label : V → α`.
* `PaperLib.LabeledSimpleGraph`: vertex-labeled simple graph extending `SimpleGraph V`, with
  symmetric biorientation `PaperLib.LabeledSimpleGraph.toLabeledDigraph`.
* `PaperLib.LabeledDigraph.IsWalk`, `IsWalkFrom`, `IsWalkTo`, `IsWalkBetween`, `IsPathWalk`,
  `IsClosedWalk`, `IsClosedWalkAt`, `IsInfWalk`, `IsInfWalkFrom`: finite, simple, closed, and
  infinite walk predicates.
* `PaperLib.LabeledDigraph.spell`, `infSpell`, `periodicSeq`, `listPow`: finite, infinite,
  periodic, and pumped walk spellings.
* `PaperLib.LabeledDigraph.OccursIn`, `OccursFrom`, `PathOccursIn`, `InfOccursIn`, `InfOccursFrom`,
  `IsCommonString`, `IsInfCommonString`, `IsRepeatedString`, `IsPathRepeatedString`,
  `IsInfRepeatedString`, `HasUnboundedRepeatedStrings`: string occurrence and repetition predicates.
* `PaperLib.LabeledDigraph.longestCommonLength`, `matchingStat`, `pairMatchingStat`,
  `longestRepeatedLength`, `longestPathRepeatedLength`: extremal string-length invariants in `ℕ∞`
  and `ℕ`.
* `PaperLib.LabeledDigraph.ProductVertex`, `directProduct`: the labeled direct product
  $G_1 \otimes G_2$, with walk projections `fstWalk`, `sndWalk`, `fstInfWalk`, `sndInfWalk` and
  synchronous pairings `pairWalk`, `pairInfWalk`.

## Main results

* `PaperLib.LabeledDigraph.card_le_two_mul_arcCount`: a finite digraph without isolated vertices
  satisfies $|V| \le 2|E|$.
* `PaperLib.LabeledDigraph.occursIn_directProduct_iff`,
  `PaperLib.LabeledDigraph.infOccursIn_directProduct_iff`: finite and infinite walks in
  $G_1 \otimes G_2$ correspond precisely to pairs of equally spelled walks in $G_1$ and $G_2$.
* `PaperLib.LabeledDigraph.isAcyclic_self_directProduct_iff`: $G \otimes G$ is acyclic iff $G$ is.

## References

* R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, 2nd ed., CRC Press, 2011,
  ISBN 978-1-4398-1304-1.
* F. Harary and G. W. Wilcox, *Boolean operations on graphs*, Math. Scand. 20 (1967), 41–51,
  doi:10.7146/math.scand.a-10818.
* M. O. Rabin and D. Scott, *Finite automata and their decision problems*, IBM J. Res. Dev. 3
  (1959), 114–125, doi:10.1147/rd.32.0114.
* N. Rizzo, A. I. Tomescu, and A. Policriti, *The labeled direct product optimally solves string
  problems on graphs*, Algorithmica 84 (2022), 1484–1509, doi:10.1007/s00453-022-00989-x.

## Tags

directed graph, vertex labeling, direct product, graph walks, string matching, longest repeated
substring, longest common substring, matching statistics
-/

public section

namespace PaperLib

open Finset Function Relation

/-- A vertex-labeled directed graph `G = (V, E, L)` over vertex type `V` and alphabet `α`. -/
@[ext]
structure LabeledDigraph (V : Type*) (α : Type*) extends Digraph V where
  /-- The label assigned to each vertex of the directed graph. -/
  label : V → α

instance instInhabitedLabeledDigraph (V : Type*) (α : Type*) [Inhabited α] :
    Inhabited (LabeledDigraph V α) :=
  ⟨⟨⊥, fun _ ↦ default⟩⟩

/-- A vertex-labeled undirected simple graph `G = (V, E, L)` over vertex type `V` and
alphabet `α`. -/
@[ext]
structure LabeledSimpleGraph (V : Type*) (α : Type*) extends SimpleGraph V where
  /-- The label assigned to each vertex of the simple graph. -/
  label : V → α

instance instInhabitedLabeledSimpleGraph (V : Type*) (α : Type*) [Inhabited α] :
    Inhabited (LabeledSimpleGraph V α) :=
  ⟨⟨⊥, fun _ ↦ default⟩⟩

namespace LabeledSimpleGraph

variable {V α : Type*} (G : LabeledSimpleGraph V α)

/-- Symmetric biorientation viewing an undirected labeled simple graph as a labeled digraph in which
each undirected edge may be traversed in either direction. -/
@[expose] def toLabeledDigraph : LabeledDigraph V α where
  Adj := G.Adj
  label := G.label

@[simp] theorem toLabeledDigraph_adj (u v : V) : G.toLabeledDigraph.Adj u v ↔ G.Adj u v := by rfl

@[simp] theorem toLabeledDigraph_label (u : V) : G.toLabeledDigraph.label u = G.label u := by rfl

/-- The bioriented digraph of a labeled simple graph has symmetric adjacency. -/
theorem toLabeledDigraph_adj_symm {u v : V} (h : G.toLabeledDigraph.Adj u v) :
    G.toLabeledDigraph.Adj v u :=
  G.symm.symm _ _ h

/-- The bioriented digraph of a labeled simple graph is loopless. -/
theorem toLabeledDigraph_loopless (v : V) : ¬ G.toLabeledDigraph.Adj v v :=
  G.loopless.irrefl v

end LabeledSimpleGraph

namespace LabeledDigraph

section BasicDefs

variable {V α : Type*} (G : LabeledDigraph V α)

/-- Induced vertex-labeled subdigraph on a subset `S : Set V`. -/
@[expose] def induce (S : Set V) : LabeledDigraph S α where
  Adj u v := G.Adj u.1 v.1
  label u := G.label u.1

@[simp] theorem induce_adj (S : Set V) (u v : S) : (G.induce S).Adj u v ↔ G.Adj u.1 v.1 := by rfl

@[simp] theorem induce_label (S : Set V) (u : S) : (G.induce S).label u = G.label u.1 := by rfl

/-- Canonical vertex-labeled directed path on `Fin S.length` spelling `S : List α`. -/
@[expose] def pathDigraph (S : List α) : LabeledDigraph (Fin S.length) α where
  Adj i j := i.1 + 1 = j.1
  label i := S[i.1]

@[simp] theorem pathDigraph_adj (S : List α) (i j : Fin S.length) :
    (pathDigraph S).Adj i j ↔ i.1 + 1 = j.1 := by rfl

@[simp] theorem pathDigraph_label (S : List α) (i : Fin S.length) :
    (pathDigraph S).label i = S[i.1] := by rfl

/-- A labeled digraph is acyclic (a DAG) if no vertex reaches itself by a nonempty directed walk. -/
@[expose] def IsAcyclic : Prop := ∀ v : V, ¬ TransGen G.Adj v v

/-- A vertex belongs to the cyclic set of `G` if it lies on at least one directed cycle. -/
@[expose] def IsCycVertex (v : V) : Prop := TransGen G.Adj v v

/-- Two vertices are strongly connected in `G` if each is reachable from the other. -/
@[expose] def StronglyConnected (u v : V) : Prop := ReflTransGen G.Adj u v ∧ ReflTransGen G.Adj v u

/-- In-degree of vertex `v` in a finite labeled digraph `G`. -/
noncomputable def inDegree [Fintype V] (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun u : V ↦ G.Adj u v).card

/-- Out-degree of vertex `v` in a finite labeled digraph `G`. -/
noncomputable def outDegree [Fintype V] (v : V) : ℕ := by
  classical exact (Finset.univ.filter fun w : V ↦ G.Adj v w).card

/-- Number of directed edges (arcs) in a finite labeled digraph `G`. -/
noncomputable def arcCount [Fintype V] : ℕ := by
  classical exact (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2).card

/-- Every vertex of `G` has at least one incoming or outgoing arc. -/
@[expose] def HasNoIsolatedVertices : Prop := ∀ v : V, (∃ u : V, G.Adj u v) ∨ (∃ w : V, G.Adj v w)

/-- A vertex `v` is deterministic if distinct out-neighbors of `v` carry distinct labels. -/
@[expose] def IsDeterministicVertex (v : V) : Prop :=
  ∀ ⦃w₁ w₂ : V⦄, G.Adj v w₁ → G.Adj v w₂ → G.label w₁ = G.label w₂ → w₁ = w₂

/-- A vertex `v` is non-deterministic if it has two distinct out-neighbors with the same label. -/
@[expose] def IsNondeterministicVertex (v : V) : Prop :=
  ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ G.Adj v w₁ ∧ G.Adj v w₂ ∧ G.label w₁ = G.label w₂

/-- A labeled digraph is deterministic if all of its vertices are deterministic. -/
@[expose] def IsDeterministic : Prop := ∀ v : V, G.IsDeterministicVertex v

/-- A finite walk in `G` is a nonempty list of vertices chained by `G.Adj`. -/
@[expose] def IsWalk (p : List V) : Prop := p ≠ [] ∧ p.IsChain G.Adj

/-- A finite walk starting at vertex `u`. -/
@[expose] def IsWalkFrom (u : V) (p : List V) : Prop := G.IsWalk p ∧ p.head? = some u

/-- A finite walk ending at vertex `v`. -/
@[expose] def IsWalkTo (v : V) (p : List V) : Prop := G.IsWalk p ∧ p.getLast? = some v

/-- A finite walk starting at `u` and ending at `v`. -/
@[expose] def IsWalkBetween (u v : V) (p : List V) : Prop :=
  G.IsWalk p ∧ p.head? = some u ∧ p.getLast? = some v

/-- A simple directed path in `G`: a finite walk whose vertices are pairwise distinct. -/
@[expose] def IsPathWalk (p : List V) : Prop := G.IsWalk p ∧ p.Nodup

/-- A closed finite walk `(c₀, …, c_{ℓ-1})` (`ℓ ≥ 1`) with a closing arc `c_{ℓ-1} → c₀`. -/
@[expose] def IsClosedWalk (c : List V) : Prop :=
  ∃ h : c ≠ [], c.IsChain G.Adj ∧ G.Adj (c.getLast h) (c.head h)

/-- A closed finite walk based at initial vertex `v` (returning to `v` via its closing arc). -/
@[expose] def IsClosedWalkAt (v : V) (c : List V) : Prop := G.IsClosedWalk c ∧ c.head? = some v

/-- An infinite walk in `G`: a sequence `p : ℕ → V` with `G.Adj (p i) (p (i + 1))` for all `i`. -/
@[expose] def IsInfWalk (p : ℕ → V) : Prop := ∀ i : ℕ, G.Adj (p i) (p (i + 1))

/-- An infinite walk in `G` starting at vertex `v`. -/
@[expose] def IsInfWalkFrom (v : V) (p : ℕ → V) : Prop := G.IsInfWalk p ∧ p 0 = v

/-- Finite string spelled by concatenating the vertex labels along `p : List V`. -/
@[expose] def spell (p : List V) : List α := p.map G.label

/-- Infinite string `ℕ → α` spelled by an infinite vertex sequence `p : ℕ → V`. -/
@[expose] def infSpell (p : ℕ → V) : ℕ → α := fun i ↦ G.label (p i)

/-- `m`-fold concatenation `s^m` of a finite list `s`. -/
@[expose] def listPow {β : Type*} (s : List β) : ℕ → List β
  | 0 => []
  | m + 1 => s ++ listPow s m

/-- Ultimately periodic infinite sequence `r s^ω` for prefix `r` and nonempty period `s`. -/
@[expose] def periodicSeq {β : Type*} (r s : List β) (hs : s ≠ []) : ℕ → β := fun i ↦
  if hi : i < r.length then r[i]
  else s[(i - r.length) % s.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hs))

/-- A finite string `S` occurs in `G` if some finite walk in `G` spells `S`. -/
@[expose] def OccursIn (S : List α) : Prop := ∃ p, G.IsWalk p ∧ G.spell p = S

/-- A finite string `S` occurs in `G` from `v` if some walk starting at `v` spells `S`. -/
@[expose] def OccursFrom (v : V) (S : List α) : Prop := ∃ p, G.IsWalkFrom v p ∧ G.spell p = S

/-- A finite string `S` path-occurs in `G` if some simple directed path in `G` spells `S`. -/
@[expose] def PathOccursIn (S : List α) : Prop := ∃ p, G.IsPathWalk p ∧ G.spell p = S

/-- An infinite word `w` occurs in `G` if some infinite walk in `G` spells `w`. -/
@[expose] def InfOccursIn (w : ℕ → α) : Prop := ∃ p, G.IsInfWalk p ∧ G.infSpell p = w

/-- An infinite word `w` occurs in `G` starting from `v`. -/
@[expose] def InfOccursFrom (v : V) (w : ℕ → α) : Prop :=
  ∃ p, G.IsInfWalkFrom v p ∧ G.infSpell p = w

/-- A finite string `S` is repeated in `G` if two distinct finite walks spell `S`. -/
@[expose] def IsRepeatedString (S : List α) : Prop :=
  ∃ p q, G.IsWalk p ∧ G.IsWalk q ∧ p ≠ q ∧ G.spell p = S ∧ G.spell q = S

/-- A finite string `S` is path-repeated in `G` if two distinct simple directed paths spell `S`. -/
@[expose] def IsPathRepeatedString (S : List α) : Prop :=
  ∃ p q, G.IsPathWalk p ∧ G.IsPathWalk q ∧ p ≠ q ∧ G.spell p = S ∧ G.spell q = S

/-- An infinite word `w` is repeated in `G` if two distinct infinite walks spell `w`. -/
@[expose] def IsInfRepeatedString (w : ℕ → α) : Prop :=
  ∃ p q, G.IsInfWalk p ∧ G.IsInfWalk q ∧ p ≠ q ∧ G.infSpell p = w ∧ G.infSpell q = w

/-- `G` has repeated finite strings of unbounded length if repeated strings exceed every `n : ℕ`. -/
@[expose] def HasUnboundedRepeatedStrings : Prop :=
  ∀ n : ℕ, ∃ S, G.IsRepeatedString S ∧ n < S.length

/-- Supremum in `ℕ∞` of the lengths of all finite repeated strings in `G` (`0` if none exist). -/
@[expose] noncomputable def longestRepeatedLength : ℕ∞ :=
  sSup ((fun S : List α ↦ (S.length : ℕ∞)) '' {S | G.IsRepeatedString S})

/-- Maximum length in `ℕ` of a path-repeated string in `G` (`0` if none exist). -/
@[expose] noncomputable def longestPathRepeatedLength : ℕ :=
  sSup (insert 0 {n : ℕ | ∃ S, G.IsPathRepeatedString S ∧ S.length = n})

end BasicDefs

section PairDefs

variable {V₁ V₂ α : Type*} (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α)

/-- A finite string `S` is common to `G₁` and `G₂` if it occurs in both. -/
@[expose] def IsCommonString (S : List α) : Prop := G₁.OccursIn S ∧ G₂.OccursIn S

/-- An infinite word `w` is common to `G₁` and `G₂` if it occurs in both. -/
@[expose] def IsInfCommonString (w : ℕ → α) : Prop := G₁.InfOccursIn w ∧ G₂.InfOccursIn w

/-- Supremum in `ℕ∞` of the lengths of all finite common strings of `G₁` and `G₂`. -/
@[expose] noncomputable def longestCommonLength : ℕ∞ :=
  sSup ((fun S : List α ↦ (S.length : ℕ∞)) '' {S | IsCommonString G₁ G₂ S})

/-- Matching statistics `MS(v)` in `ℕ∞`: supremum length of strings occurring from `v` in `G₁`
and anywhere in `G₂`. -/
@[expose] noncomputable def matchingStat (v : V₁) : ℕ∞ :=
  sSup ((fun S : List α ↦ (S.length : ℕ∞)) '' {S | G₁.OccursFrom v S ∧ G₂.OccursIn S})

/-- Point-pair matching statistics `MSP*` in `ℕ∞`: supremum length of strings occurring from `v₁`
in `G₁` and from `v₂` in `G₂`. -/
@[expose] noncomputable def pairMatchingStat (v₁ : V₁) (v₂ : V₂) : ℕ∞ :=
  sSup ((fun S : List α ↦ (S.length : ℕ∞)) '' {S | G₁.OccursFrom v₁ S ∧ G₂.OccursFrom v₂ S})

end PairDefs

section DegreeAndWalkAPI

variable {V α : Type*} {G : LabeledDigraph V α}

private lemma transGen_of_adj_reflTransGen {a b c : V} (h₁ : G.Adj a b)
    (h₂ : ReflTransGen G.Adj b c) : TransGen G.Adj a c := by
  induction h₂ with
  | refl => exact .single h₁
  | tail _ hcd ih => exact ih.tail hcd

private lemma transGen_of_reflTransGen_adj {a b c : V} (h₁ : ReflTransGen G.Adj a b)
    (h₂ : G.Adj b c) : TransGen G.Adj a c := by
  rcases ReflTransGen.cases_head h₁ with rfl | ⟨d, had, hdb⟩
  · exact .single h₂
  · exact transGen_of_adj_reflTransGen had (hdb.tail h₂)

/-- Characterization of `IsAcyclic` via absence of cyclic vertices. -/
theorem isAcyclic_iff : G.IsAcyclic ↔ ∀ v : V, ¬ G.IsCycVertex v := by rfl

/-- Characterization of `IsCycVertex` via transitive self-reachability. -/
theorem isCycVertex_iff {v : V} : G.IsCycVertex v ↔ TransGen G.Adj v v := by rfl

/-- A vertex lies on a directed cycle iff it has a self-loop or is strongly connected to a
distinct vertex. -/
theorem isCycVertex_iff_adj_or_exists_ne_stronglyConnected {v : V} :
    G.IsCycVertex v ↔ G.Adj v v ∨ ∃ w : V, w ≠ v ∧ G.StronglyConnected v w := by
  constructor
  · intro hcyc
    rcases TransGen.head'_iff.mp hcyc with ⟨w, hvw, hwv⟩
    by_cases heq : w = v
    · exact .inl (heq ▸ hvw)
    · exact .inr ⟨w, heq, .single hvw, hwv⟩
  · rintro (hloop | ⟨w, hne, hvw, hwv⟩)
    · exact .single hloop
    · rcases ReflTransGen.cases_head hvw with rfl | ⟨u, hvu, huw⟩
      · exact (hne rfl).elim
      · exact transGen_of_adj_reflTransGen hvu (huw.trans hwv)

/-- In a loopless digraph, a vertex is cyclic iff its strongly connected component contains at
least two distinct vertices. -/
theorem isCycVertex_iff_exists_ne_stronglyConnected (hirr : ∀ u : V, ¬ G.Adj u u) {v : V} :
    G.IsCycVertex v ↔ ∃ w : V, w ≠ v ∧ G.StronglyConnected v w := by
  rw [isCycVertex_iff_adj_or_exists_ne_stronglyConnected]
  exact ⟨fun h ↦ h.resolve_left (hirr v), .inr⟩

/-- Removing all cyclic vertices (or any superset thereof) yields an acyclic induced subdigraph. -/
theorem isAcyclic_induce_of_not_isCycVertex {S : Set V} (hS : ∀ v ∈ S, ¬ G.IsCycVertex v) :
    (G.induce S).IsAcyclic := by
  intro u hcyc
  have lift : ∀ a b : S, TransGen (G.induce S).Adj a b → TransGen G.Adj a.1 b.1 := by
    intro a b h
    induction h with
    | single hab => exact .single hab
    | tail _ hbc ih => exact ih.tail hbc
  exact hS u.1 u.2 (lift u u hcyc)

/-- Explicit filter formula for `arcCount`. -/
theorem arcCount_eq_card_filter [Fintype V] (G : LabeledDigraph V α) [DecidableRel G.Adj] :
    G.arcCount = (Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2).card := by
  unfold arcCount; congr 1; ext e; simp

/-- Explicit filter formula for `inDegree`. -/
theorem inDegree_eq_card_filter [Fintype V] (G : LabeledDigraph V α) (v : V)
    [DecidablePred (G.Adj · v)] :
    G.inDegree v = (Finset.univ.filter fun u : V ↦ G.Adj u v).card := by
  unfold inDegree; congr 1; ext u; simp

/-- Explicit filter formula for `outDegree`. -/
theorem outDegree_eq_card_filter [Fintype V] (G : LabeledDigraph V α) (v : V)
    [DecidablePred (G.Adj v)] :
    G.outDegree v = (Finset.univ.filter fun w : V ↦ G.Adj v w).card := by
  unfold outDegree; congr 1; ext w; simp

/-- Positivity characterization for `inDegree`. -/
theorem inDegree_pos_iff [Fintype V] {v : V} : 0 < G.inDegree v ↔ ∃ u : V, G.Adj u v := by
  classical
  rw [G.inDegree_eq_card_filter v, Finset.card_pos]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩⟩

/-- Positivity characterization for `outDegree`. -/
theorem outDegree_pos_iff [Fintype V] {v : V} : 0 < G.outDegree v ↔ ∃ w : V, G.Adj v w := by
  classical
  rw [G.outDegree_eq_card_filter v, Finset.card_pos]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩⟩

/-- Sum of in-degrees equals `arcCount`. -/
theorem sum_inDegree_eq_arcCount [Fintype V] (G : LabeledDigraph V α) :
    ∑ v : V, G.inDegree v = G.arcCount := by
  classical
  simp_rw [G.inDegree_eq_card_filter, G.arcCount_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) fun e he ↦ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩
  · rcases Prod.mk.inj h with ⟨h2, h1⟩
    cases a; cases b; dsimp at h1 h2; subst h1 h2; rfl
  · exact ⟨⟨e.2, e.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩, rfl⟩

/-- Sum of out-degrees equals `arcCount`. -/
theorem sum_outDegree_eq_arcCount [Fintype V] (G : LabeledDigraph V α) :
    ∑ v : V, G.outDegree v = G.arcCount := by
  classical
  simp_rw [G.outDegree_eq_card_filter, G.arcCount_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_) (fun a _ b _ h ↦ ?_) fun e he ↦ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩
  · rcases Prod.mk.inj h with ⟨h1, h2⟩
    cases a; cases b; dsimp at h1 h2; subst h1 h2; rfl
  · exact ⟨⟨e.1, e.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩, rfl⟩

/-- In a finite labeled digraph without isolated vertices, `|V| ≤ 2 * |E|`. -/
theorem card_le_two_mul_arcCount [Fintype V] (h : G.HasNoIsolatedVertices) :
    Fintype.card V ≤ 2 * G.arcCount := by
  have h1 : ∀ v : V, 1 ≤ G.inDegree v + G.outDegree v := fun v ↦ by
    rcases h v with hv | hv
    · have := G.inDegree_pos_iff.mpr hv; omega
    · have := G.outDegree_pos_iff.mpr hv; omega
  calc Fintype.card V = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v : V, (G.inDegree v + G.outDegree v) := Finset.sum_le_sum fun v _ ↦ h1 v
    _ = 2 * G.arcCount := by
      rw [Finset.sum_add_distrib, G.sum_inDegree_eq_arcCount, G.sum_outDegree_eq_arcCount, two_mul]

/-- A vertex is non-deterministic iff it is not deterministic. -/
theorem not_isDeterministicVertex_iff {v : V} :
    ¬ G.IsDeterministicVertex v ↔ G.IsNondeterministicVertex v := by
  simp only [IsDeterministicVertex, IsNondeterministicVertex]
  push Not
  exact ⟨fun ⟨w₁, w₂, h₁, h₂, hl, hne⟩ ↦ ⟨w₁, w₂, hne, h₁, h₂, hl⟩,
    fun ⟨w₁, w₂, hne, h₁, h₂, hl⟩ ↦ ⟨w₁, w₂, h₁, h₂, hl, hne⟩⟩

/-- Two finite walks from the same vertex in a deterministic digraph with equal spellings are
identical. -/
theorem IsDeterministic.eq_of_isWalkFrom_of_spell_eq (hdet : G.IsDeterministic) {v : V}
    {p q : List V} (hp : G.IsWalkFrom v p) (hq : G.IsWalkFrom v q)
    (hsp : G.spell p = G.spell q) : p = q := by
  obtain ⟨⟨hpne, hpch⟩, hphd⟩ := hp
  obtain ⟨⟨hqne, hqch⟩, hqhd⟩ := hq
  induction p generalizing q v with
  | nil => exact (hpne rfl).elim
  | cons u ps ih =>
    rcases q with _ | ⟨w, qs⟩
    · exact (hqne rfl).elim
    simp only [List.head?_cons, Option.some.injEq] at hphd hqhd
    subst u; subst w
    rcases ps with _ | ⟨u', ps'⟩ <;> rcases qs with _ | ⟨w', qs'⟩
    · rfl
    · simp [spell] at hsp
    · simp [spell] at hsp
    · have hp' := List.isChain_cons_cons.mp hpch
      have hq' := List.isChain_cons_cons.mp hqch
      simp only [spell, List.map_cons, List.cons.injEq] at hsp
      have huw : u' = w' := hdet v hp'.1 hq'.1 hsp.2.1
      subst huw
      have hsp' : G.spell (u' :: ps') = G.spell (u' :: qs') := by
        simp only [spell, List.map_cons, hsp.2.2]
      exact congrArg (v :: ·)
        (ih (v := u') (q := u' :: qs') hsp' rfl (List.cons_ne_nil _ _) hp'.2
          rfl (List.cons_ne_nil _ _) hq'.2)

/-- Characterization of `IsWalk`. -/
theorem isWalk_iff {p : List V} : G.IsWalk p ↔ p ≠ [] ∧ p.IsChain G.Adj := by rfl

/-- Every finite walk is nonempty. -/
theorem IsWalk.ne_nil {p : List V} (hp : G.IsWalk p) : p ≠ [] := hp.1

/-- Two finite walks with equal heads and equal spellings in a deterministic digraph are equal. -/
theorem IsDeterministic.eq_of_isWalk_same_head (hdet : G.IsDeterministic) {p q : List V}
    (hp : G.IsWalk p) (hq : G.IsWalk q) (hhd : p.head hp.ne_nil = q.head hq.ne_nil)
    (hsp : G.spell p = G.spell q) : p = q :=
  hdet.eq_of_isWalkFrom_of_spell_eq ⟨hp, List.head?_eq_some_head hp.ne_nil⟩
    ⟨hq, hhd ▸ List.head?_eq_some_head hq.ne_nil⟩ hsp

@[simp] theorem spell_nil (G : LabeledDigraph V α) : G.spell [] = [] := by rfl

@[simp] theorem spell_cons (G : LabeledDigraph V α) (v : V) (p : List V) :
    G.spell (v :: p) = G.label v :: G.spell p := by rfl

@[simp] theorem spell_append (G : LabeledDigraph V α) (p q : List V) :
    G.spell (p ++ q) = G.spell p ++ G.spell q := List.map_append

@[simp] theorem length_spell (G : LabeledDigraph V α) (p : List V) :
    (G.spell p).length = p.length := List.length_map _

@[simp] theorem spell_eq_nil_iff {p : List V} : G.spell p = [] ↔ p = [] := List.map_eq_nil_iff

@[simp] theorem infSpell_apply (G : LabeledDigraph V α) (p : ℕ → V) (i : ℕ) :
    G.infSpell p i = G.label (p i) := by rfl

/-- Every finite walk satisfies `List.IsChain G.Adj`. -/
theorem IsWalk.isChain {p : List V} (hp : G.IsWalk p) : p.IsChain G.Adj := hp.2

/-- Every finite walk has positive length. -/
theorem IsWalk.length_pos {p : List V} (hp : G.IsWalk p) : 0 < p.length :=
  List.length_pos_iff.mpr hp.1

/-- Every singleton list `[v]` is a walk in `G`. -/
@[simp] theorem isWalk_singleton (G : LabeledDigraph V α) (v : V) : G.IsWalk [v] :=
  ⟨List.cons_ne_nil _ _, List.isChain_singleton v⟩

/-- A pair `[u, v]` is a walk iff `G.Adj u v`. -/
@[simp] theorem isWalk_pair_iff {u v : V} : G.IsWalk [u, v] ↔ G.Adj u v := by
  simp [IsWalk]

/-- Two-step cons characterization for `IsWalk`. -/
theorem isWalk_cons_cons_iff {u v : V} {r : List V} :
    G.IsWalk (u :: v :: r) ↔ G.Adj u v ∧ G.IsWalk (v :: r) := by
  simp [IsWalk, List.isChain_cons_cons]

/-- Concatenating two walks across a connecting arc yields a walk. -/
theorem IsWalk.append {p q : List V} (hp : G.IsWalk p) (hq : G.IsWalk q)
    (hadj : G.Adj (p.getLast hp.ne_nil) (q.head hq.ne_nil)) : G.IsWalk (p ++ q) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hp.ne_nil q,
    List.isChain_append.mpr ⟨hp.isChain, hq.isChain, fun x hx y hy ↦ ?_⟩⟩
  rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.mem_def, Option.some.injEq] at hx
  rw [List.head?_eq_some_head hq.ne_nil, Option.mem_def, Option.some.injEq] at hy
  exact hx ▸ hy ▸ hadj

/-- Joining a walk ending at `v` with the tail of a walk starting at `v` yields a walk. -/
theorem IsWalk.append_tail {p q : List V} (hp : G.IsWalk p) (hq : G.IsWalk q)
    (hjoin : p.getLast hp.ne_nil = q.head hq.ne_nil) : G.IsWalk (p ++ q.tail) := by
  rcases q with _ | ⟨v, _ | ⟨w, rs⟩⟩
  · exact absurd rfl hq.ne_nil
  · simpa using hp
  · have hvw := isWalk_cons_cons_iff.mp hq
    exact hp.append hvw.2 (by simpa [show p.getLast hp.ne_nil = v from hjoin] using hvw.1)

/-- Any nonempty prefix `p.take k` (`1 ≤ k`) of a walk `p` is a walk. -/
theorem IsWalk.take {p : List V} (hp : G.IsWalk p) {k : ℕ} (hk : 1 ≤ k) :
    G.IsWalk (p.take k) := by
  refine ⟨List.ne_nil_of_length_pos ?_, hp.isChain.take k⟩
  have := hp.length_pos
  rw [List.length_take]; omega

/-- Any nonempty suffix `p.drop k` (`k < p.length`) of a walk `p` is a walk. -/
theorem IsWalk.drop {p : List V} (hp : G.IsWalk p) {k : ℕ} (hk : k < p.length) :
    G.IsWalk (p.drop k) := by
  refine ⟨List.ne_nil_of_length_pos ?_, hp.isChain.drop k⟩
  rw [List.length_drop]; omega

/-- Every finite prefix `(p 0, …, p (k - 1))` (`1 ≤ k`) of an infinite walk is a finite walk. -/
theorem IsInfWalk.take {p : ℕ → V} (hp : G.IsInfWalk p) {k : ℕ} (hk : 1 ≤ k) :
    G.IsWalk ((List.range k).map p) := by
  refine ⟨by simp; omega, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi ⊢
  exact hp i

/-- Every closed walk is nonempty. -/
theorem IsClosedWalk.ne_nil {c : List V} (hc : G.IsClosedWalk c) : c ≠ [] :=
  let ⟨h, _⟩ := hc; h

/-- Every closed walk is a finite walk. -/
theorem IsClosedWalk.isWalk {c : List V} (hc : G.IsClosedWalk c) : G.IsWalk c :=
  let ⟨h, hch, _⟩ := hc; ⟨h, hch⟩

/-- Closing arc of a closed walk. -/
theorem IsClosedWalk.close_adj {c : List V} (hc : G.IsClosedWalk c) :
    G.Adj (c.getLast hc.ne_nil) (c.head hc.ne_nil) := by
  obtain ⟨_, _, hcl⟩ := hc; exact hcl

/-- If `p` is a walk, then its first vertex reaches its last vertex via `ReflTransGen G.Adj`. -/
theorem IsWalk.reflTransGen {p : List V} (hp : G.IsWalk p) :
    ReflTransGen G.Adj (p.head hp.ne_nil) (p.getLast hp.ne_nil) := by
  rcases hp with ⟨hne, hch⟩
  induction p with
  | nil => exact (hne rfl).elim
  | cons u ps ih =>
    rcases ps with _ | ⟨v, rs⟩
    · exact .refl
    · have h := List.isChain_cons_cons.mp hch
      exact ReflTransGen.head h.1 (ih (List.cons_ne_nil _ _) h.2)

/-- If `p` is a walk of length at least `2`, its first vertex reaches its last via `TransGen`. -/
theorem IsWalk.transGen_of_two_le {p : List V} (hp : G.IsWalk p) (hlen : 2 ≤ p.length) :
    TransGen G.Adj (p.head hp.ne_nil) (p.getLast hp.ne_nil) := by
  rcases p with _ | ⟨u, _ | ⟨v, rs⟩⟩
  · simp at hlen
  · simp at hlen
  · have h := isWalk_cons_cons_iff.mp hp
    exact transGen_of_adj_reflTransGen h.1 h.2.reflTransGen

/-- `ReflTransGen G.Adj u v` holds iff there is a finite walk from `u` to `v`. -/
theorem reflTransGen_iff_exists_isWalkBetween {u v : V} :
    ReflTransGen G.Adj u v ↔ ∃ p, G.IsWalkBetween u v p := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[u], isWalk_singleton G u, rfl, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨p, hp, hhd, hlt⟩ := ih
      have hlast : p.getLast hp.ne_nil = b := by
        rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.some.injEq] at hlt; exact hlt
      refine ⟨p ++ [c], hp.append (isWalk_singleton G c) (by simpa [hlast] using hbc), ?_, by simp⟩
      rwa [List.head?_append_of_ne_nil _ hp.ne_nil]
  · rintro ⟨p, hp, hhd, hlt⟩
    rw [List.head?_eq_some_head hp.ne_nil, Option.some.injEq] at hhd
    rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.some.injEq] at hlt
    exact hhd ▸ hlt ▸ hp.reflTransGen

/-- Shortcutting lemma: every walk from `u` to `v` can be shortened to a simple directed path
from `u` to `v`. -/
theorem IsWalkBetween.exists_isPathWalk {u v : V} {p : List V} (hp : G.IsWalkBetween u v p) :
    ∃ q, G.IsPathWalk q ∧ G.IsWalkBetween u v q ∧ q.length ≤ p.length := by
  classical
  generalize hn : p.length = n
  induction n using Nat.strong_induction_on generalizing p u with
  | ind n ih =>
    by_cases hnd : p.Nodup
    · exact ⟨p, ⟨hp.1, hnd⟩, hp, hn ▸ le_rfl⟩
    · rcases p with _ | ⟨a, rest⟩
      · exact absurd rfl hp.1.ne_nil
      have hhd : a = u := by simpa using hp.2.1
      subst hhd
      rw [List.nodup_cons] at hnd
      by_cases ha_mem : a ∈ rest
      · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha_mem
        let p' := a :: l₂
        have hch' : p'.IsChain G.Adj := by
          have h1 : ((a :: l₁) ++ p').IsChain G.Adj := by
            simpa [p', hsplit, List.cons_append] using hp.1.isChain
          exact (List.isChain_append.mp h1).2.1
        have hlt' : p'.getLast? = some v := by
          have h1 : ((a :: l₁) ++ p').getLast? = some v := by
            simpa [p', hsplit, List.cons_append] using hp.2.2
          rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h1
        have hlen' : p'.length < n := by
          rw [← hn, hsplit]; simp [p']
        obtain ⟨q, hqp, hqb, hqlen⟩ :=
          ih p'.length hlen' ⟨⟨List.cons_ne_nil _ _, hch'⟩, rfl, hlt'⟩ rfl
        exact ⟨q, hqp, hqb, hqlen.trans (Nat.le_of_lt hlen')⟩
      · have hrest_nd : ¬ rest.Nodup := fun hr ↦ hnd ⟨ha_mem, hr⟩
        rcases rest with _ | ⟨b, rs⟩
        · exact (hrest_nd (List.nodup_nil)).elim
        have hstep := isWalk_cons_cons_iff.mp hp.1
        have hlt_b : (b :: rs).getLast? = some v := by
          simpa using hp.2.2
        obtain ⟨q, hqp, hqb, hqlen⟩ :=
          ih (b :: rs).length (by rw [← hn]; simp) ⟨hstep.2, rfl, hlt_b⟩ rfl
        by_cases ha_q : a ∈ q
        · obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem ha_q
          let q' := a :: l₂
          have hch' : q'.IsChain G.Adj :=
            (List.isChain_append.mp (show (l₁ ++ q').IsChain G.Adj from hsplit ▸ hqp.1.isChain)).2.1
          have hnd' : q'.Nodup := (List.nodup_append.mp (hsplit ▸ hqp.2)).2.1
          have hlt' : q'.getLast? = some v := by
            have h1 := hqb.2.2
            rw [hsplit, List.getLast?_append_of_ne_nil _ (by simp)] at h1
            exact h1
          have hq'_le : q'.length ≤ n := by
            have h1 : q'.length ≤ q.length := by rw [hsplit]; simp [q']
            rw [← hn]; simp at hqlen ⊢; omega
          exact ⟨q', ⟨⟨List.cons_ne_nil _ _, hch'⟩, hnd'⟩,
            ⟨⟨List.cons_ne_nil _ _, hch'⟩, rfl, hlt'⟩, hq'_le⟩
        · rcases q with _ | ⟨b', qs⟩
          · exact absurd rfl hqb.1.ne_nil
          have hb' : b' = b := by simpa using hqb.2.1
          subst hb'
          have hw' : G.IsWalk (a :: b' :: qs) := isWalk_cons_cons_iff.mpr ⟨hstep.1, hqb.1⟩
          refine ⟨a :: b' :: qs, ⟨hw', List.nodup_cons.mpr ⟨ha_q, hqp.2⟩⟩,
            ⟨hw', rfl, by simpa using hqb.2.2⟩, by rw [← hn]; simp at hqlen ⊢; omega⟩

/-- `ReflTransGen G.Adj u v` holds iff there is a simple directed path from `u` to `v`. -/
theorem reflTransGen_iff_exists_isPathWalk {u v : V} :
    ReflTransGen G.Adj u v ↔ ∃ p, G.IsPathWalk p ∧ G.IsWalkBetween u v p :=
  reflTransGen_iff_exists_isWalkBetween.trans
    ⟨fun ⟨_, hp⟩ ↦ let ⟨q, hqp, hqb, _⟩ := hp.exists_isPathWalk; ⟨q, hqp, hqb⟩,
      fun ⟨p, _, hpb⟩ ↦ ⟨p, hpb⟩⟩

/-- A vertex `v` is cyclic iff there exists a closed walk based at `v` (with no duplicate vertices
in its half-open list representation). -/
theorem isCycVertex_iff_exists_isClosedWalkAt {v : V} :
    G.IsCycVertex v ↔ ∃ c, G.IsClosedWalkAt v c ∧ c.Nodup := by
  constructor
  · intro hcyc
    rcases TransGen.tail'_iff.mp hcyc with ⟨u, hvu, huv⟩
    obtain ⟨p, hpp, hpb⟩ := reflTransGen_iff_exists_isPathWalk.mp hvu
    have hlt : p.getLast hpp.1.ne_nil = u := by
      have := hpb.2.2; rwa [List.getLast?_eq_some_getLast hpp.1.ne_nil, Option.some.injEq] at this
    have hhd : p.head hpp.1.ne_nil = v := by
      have := hpb.2.1; rwa [List.head?_eq_some_head hpp.1.ne_nil, Option.some.injEq] at this
    exact ⟨p, ⟨⟨hpp.1.ne_nil, hpp.1.isChain, hlt ▸ hhd ▸ huv⟩, hpb.2.1⟩, hpp.2⟩
  · rintro ⟨c, ⟨⟨hne, hch, hclose⟩, hhd⟩, _⟩
    have hhd' : c.head hne = v := by
      rwa [List.head?_eq_some_head hne, Option.some.injEq] at hhd
    have hw : G.IsWalk c := ⟨hne, hch⟩
    exact hhd' ▸ transGen_of_reflTransGen_adj hw.reflTransGen hclose

/-- Every finite walk in an acyclic labeled digraph is automatically duplicate-free (a path). -/
theorem IsAcyclic.nodup_of_isWalk (hacyc : G.IsAcyclic) {p : List V} (hp : G.IsWalk p) :
    p.Nodup := by
  rcases hp with ⟨hne, hch⟩
  induction p with
  | nil => exact List.nodup_nil
  | cons u ps ih =>
    rcases ps with _ | ⟨v, rs⟩
    · exact List.nodup_singleton u
    have hstep := List.isChain_cons_cons.mp hch
    refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, ih (List.cons_ne_nil _ _) hstep.2⟩
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hmem
    have hpre : G.IsWalk (v :: rs) := ⟨List.cons_ne_nil _ _, hstep.2⟩
    have htake : G.IsWalk ((l₁ ++ u :: l₂).take (l₁.length + 1)) :=
      (hsplit ▸ hpre).take (by omega)
    have hhd : ((l₁ ++ u :: l₂).take (l₁.length + 1)).head htake.ne_nil = v := by
      have h1 := congrArg List.head? hsplit
      rcases l₁ with _ | ⟨a, as⟩
      · simp at h1; simp [h1.symm]
      · simp at h1; simp [h1.symm]
    have hlt : ((l₁ ++ u :: l₂).take (l₁.length + 1)).getLast htake.ne_nil = u := by
      have heq : (l₁ ++ u :: l₂).take (l₁.length + 1) = l₁ ++ [u] := by
        rw [List.take_append, show l₁.length + 1 - l₁.length = 1 by omega]; simp
      simp [heq]
    have hvu : ReflTransGen G.Adj v u := by
      have h0 := htake.reflTransGen
      rwa [hhd, hlt] at h0
    exact hacyc u (transGen_of_adj_reflTransGen hstep.1 hvu)

/-- In a finite acyclic labeled digraph, every walk has length at most `Fintype.card V`. -/
theorem IsAcyclic.length_le_card_of_isWalk [Fintype V] (hacyc : G.IsAcyclic) {p : List V}
    (hp : G.IsWalk p) : p.length ≤ Fintype.card V :=
  (hacyc.nodup_of_isWalk hp).length_le_card

/-- An acyclic finite labeled digraph admits no infinite walks. -/
theorem IsAcyclic.not_isInfWalk [Finite V] (hacyc : G.IsAcyclic) {p : ℕ → V}
    (hp : G.IsInfWalk p) : False := by
  cases nonempty_fintype V
  have hw := hp.take (k := Fintype.card V + 1) (by omega)
  have hle := hacyc.length_le_card_of_isWalk hw
  simp at hle

/-- In a finite labeled digraph, an infinite walk exists iff some vertex is cyclic. -/
theorem exists_isInfWalk_iff_exists_isCycVertex [Finite V] :
    (∃ p, G.IsInfWalk p) ↔ ∃ v : V, G.IsCycVertex v := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite p
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm heq.symm (by omega)
    refine ⟨p i, ?_⟩
    have htrans : ∀ d : ℕ, 0 < d → TransGen G.Adj (p i) (p (i + d)) := by
      intro d hd
      induction d with
      | zero => omega
      | succ k ih =>
        rcases k with _ | k'
        · simpa using TransGen.single (hp i)
        · exact (ih (by omega)).tail (by simpa [Nat.add_assoc] using hp (i + (k' + 1)))
    have h1 := htrans (j - i) (by omega)
    rw [show i + (j - i) = j by omega, ← heq] at h1
    exact h1
  · rintro ⟨v, hv⟩
    obtain ⟨c, ⟨⟨hne, hch, hclose⟩, _⟩, _⟩ := isCycVertex_iff_exists_isClosedWalkAt.mp hv
    refine ⟨periodicSeq [] c hne, fun i ↦ ?_⟩
    have hpos : 0 < c.length := List.length_pos_iff.mpr hne
    simp only [periodicSeq, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
    by_cases hlast : i % c.length + 1 = c.length
    · have hmod : (i + 1) % c.length = 0 := by
        rcases Nat.eq_or_lt_of_le (show 1 ≤ c.length by omega) with hc1 | hc1
        · rw [← hc1]; exact Nat.mod_one _
        · rw [Nat.add_mod, Nat.mod_eq_of_lt hc1, hlast, Nat.mod_self]
      have hgl : c[i % c.length]'(Nat.mod_lt i hpos) = c.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hgh : c[(i + 1) % c.length]'(Nat.mod_lt _ hpos) = c.head hne := by
        simp [hmod, List.head_eq_getElem]
      rw [hgl, hgh]; exact hclose
    · have hlt : i % c.length + 1 < c.length := by
        have := Nat.mod_lt i hpos; omega
      have hmod : (i + 1) % c.length = i % c.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c.length by omega), Nat.mod_eq_of_lt hlt]
      simp_rw [hmod]
      exact List.isChain_iff_getElem.mp hch (i % c.length) hlt

/-- Validity of an ultimately periodic infinite walk `periodicSeq r s hs`. -/
theorem isInfWalk_periodicSeq {r s : List V} (hs : G.IsClosedWalk s)
    (hr : r.IsChain G.Adj) (hjoin : ∀ h : r ≠ [], G.Adj (r.getLast h) (s.head hs.ne_nil)) :
    G.IsInfWalk (periodicSeq r s hs.ne_nil) := by
  have hspos : 0 < s.length := List.length_pos_iff.mpr hs.ne_nil
  intro i
  by_cases hi1 : i + 1 < r.length
  · have hi : i < r.length := by omega
    simp only [periodicSeq, hi, hi1, ↓reduceDIte]
    exact List.isChain_iff_getElem.mp hr i hi1
  · by_cases hi : i < r.length
    · have hrne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
      simp only [periodicSeq, hi, hi1, ↓reduceDIte, show i + 1 - r.length = 0 by omega,
        Nat.zero_mod]
      have hgl : r[i] = r.getLast hrne := by rw [List.getLast_eq_getElem]; congr 1; omega
      have hgh : s[0]'hspos = s.head hs.ne_nil := (List.head_eq_getElem hs.ne_nil).symm
      rw [hgl, hgh]; exact hjoin hrne
    · simp only [periodicSeq, hi, hi1, ↓reduceDIte,
        show i + 1 - r.length = (i - r.length) + 1 by omega]
      set k := i - r.length
      by_cases hlast : k % s.length + 1 = s.length
      · have hmod : (k + 1) % s.length = 0 := by
          rcases Nat.eq_or_lt_of_le (show 1 ≤ s.length by omega) with hs1 | hs1
          · rw [← hs1]; exact Nat.mod_one _
          · rw [Nat.add_mod, Nat.mod_eq_of_lt hs1, hlast, Nat.mod_self]
        have hgl : s[k % s.length]'(Nat.mod_lt k hspos) = s.getLast hs.ne_nil := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hgh : s[(k + 1) % s.length]'(Nat.mod_lt _ hspos) = s.head hs.ne_nil := by
          simp [hmod, List.head_eq_getElem]
        rw [hgl, hgh]; exact hs.close_adj
      · have hlt : k % s.length + 1 < s.length := by have := Nat.mod_lt k hspos; omega
        have hmod : (k + 1) % s.length = k % s.length + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < s.length by omega), Nat.mod_eq_of_lt hlt]
        have hgn : s[(k + 1) % s.length]'(Nat.mod_lt _ hspos) = s[k % s.length + 1]'hlt := by
          congr 1
        rw [hgn]
        exact List.isChain_iff_getElem.mp hs.isWalk.isChain (k % s.length) hlt

@[simp] theorem getElem?_spell (G : LabeledDigraph V α) (p : List V) (i : ℕ) :
    (G.spell p)[i]? = p[i]?.map G.label := List.getElem?_map

@[simp] theorem periodicSeq_nil {β : Type*} (s : List β) (hs : s ≠ []) (i : ℕ) :
    periodicSeq [] s hs i = s[i % s.length]'(Nat.mod_lt i (List.length_pos_iff.mpr hs)) := by
  simp [periodicSeq]

/-- The infinite spelling of `periodicSeq r s hs` is `periodicSeq (G.spell r) (G.spell s) _`. -/
theorem infSpell_periodicSeq (G : LabeledDigraph V α) (r s : List V) (hs : s ≠ []) :
    G.infSpell (periodicSeq r s hs) =
      periodicSeq (G.spell r) (G.spell s) (fun h ↦ hs (spell_eq_nil_iff.mp h)) := by
  funext i
  by_cases hi : i < r.length <;>
    simp [infSpell, periodicSeq, hi, spell, List.getElem_map]

@[simp] theorem listPow_zero {β : Type*} (s : List β) : listPow s 0 = [] := by rfl

@[simp] theorem listPow_succ {β : Type*} (s : List β) (m : ℕ) :
    listPow s (m + 1) = s ++ listPow s m := by rfl

@[simp] theorem length_listPow {β : Type*} (s : List β) (m : ℕ) :
    (listPow s m).length = m * s.length := by
  induction m with | zero => simp | succ m ih => simp [ih, Nat.add_mul, Nat.add_comm]

/-- Spelling commutes with `listPow`. -/
@[simp] theorem spell_listPow (G : LabeledDigraph V α) (s : List V) (m : ℕ) :
    G.spell (listPow s m) = listPow (G.spell s) m := by
  induction m with | zero => simp | succ m ih => simp [listPow_succ, spell_append, ih]

/-- Pumping a closed walk `c` `m` times (`m ≥ 1`) before a walk `t` starting at `c.head` yields a
valid walk. -/
theorem isWalk_listPow_append {c t : List V} (hc : G.IsClosedWalk c) (ht : G.IsWalk t)
    (hjoin : t.head ht.ne_nil = c.head hc.ne_nil) :
    ∀ {m : ℕ}, 1 ≤ m → G.IsWalk (listPow c m ++ t) ∧
      (listPow c m ++ t).head (List.append_ne_nil_of_right_ne_nil _ ht.ne_nil) =
        c.head hc.ne_nil
  | 0, hm => by omega
  | 1, _ => by
    simp only [listPow_succ, listPow_zero, List.append_nil]
    refine ⟨hc.isWalk.append ht (hjoin ▸ hc.close_adj), ?_⟩
    rw [List.head_append_of_ne_nil hc.ne_nil]
  | m + 2, _ => by
    obtain ⟨hw, hhd⟩ := isWalk_listPow_append hc ht hjoin (m := m + 1) (by omega)
    have hsplit : listPow c (m + 2) ++ t = c ++ (listPow c (m + 1) ++ t) := by
      rw [listPow_succ, List.append_assoc]
    simp_rw [hsplit]
    exact ⟨hc.isWalk.append hw (hhd ▸ hc.close_adj), List.head_append_of_ne_nil hc.ne_nil⟩

/-- The canonical path digraph `pathDigraph S` spells `S` along `List.finRange S.length`. -/
theorem spell_finRange_pathDigraph (S : List α) :
    (pathDigraph S).spell (List.finRange S.length) = S :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp [spell]

/-- For nonempty `S`, `List.finRange S.length` is a walk of length `S.length` in `pathDigraph S`. -/
theorem isWalk_finRange_pathDigraph {S : List α} (hS : S ≠ []) :
    (pathDigraph S).IsWalk (List.finRange S.length) := by
  refine ⟨by simpa using hS, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  simp

/-- `pathDigraph S` is always acyclic. -/
theorem isAcyclic_pathDigraph (S : List α) : (pathDigraph S).IsAcyclic := by
  intro i hcyc
  have hlt : ∀ a b : Fin S.length, TransGen (pathDigraph S).Adj a b → a.1 < b.1 := by
    intro a b h
    induction h with
    | single hab => rw [pathDigraph_adj] at hab; omega
    | tail _ hbc ih => rw [pathDigraph_adj] at hbc; omega
  exact Nat.lt_irrefl i.1 (hlt i i hcyc)

/-- Every walk of length `S.length` in `pathDigraph S` equals `List.finRange S.length`. -/
theorem eq_finRange_of_isWalk_pathDigraph {S : List α} {p : List (Fin S.length)}
    (hp : (pathDigraph S).IsWalk p) (hlen : p.length = S.length) :
    p = List.finRange S.length := by
  have hstep : ∀ (i : ℕ) (hi : i < p.length), (p[i]'hi).1 = (p[0]'hp.length_pos).1 + i := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hadj : (p[k]'(by omega)).1 + 1 = (p[k + 1]'hk).1 :=
        (pathDigraph_adj S _ _).mp (List.isChain_iff_getElem.mp hp.isChain k (by omega))
      have := ih (by omega); omega
  have hp0 : (p[0]'hp.length_pos).1 = 0 := by
    have hlast := hstep (p.length - 1) (by have := hp.length_pos; omega)
    have hlt := (p[p.length - 1]'(by have := hp.length_pos; omega)).2
    omega
  refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ Fin.ext ?_
  simp [hstep i hi, hp0]

/-- Empty string never occurs via a nonempty walk. -/
theorem not_occursIn_nil : ¬ G.OccursIn [] :=
  fun ⟨_, hp, hsp⟩ ↦ hp.ne_nil (spell_eq_nil_iff.mp hsp)

/-- A singleton string `[a]` occurs in `G` iff `a ∈ Set.range G.label`. -/
theorem occursIn_singleton_iff {a : α} : G.OccursIn [a] ↔ a ∈ Set.range G.label := by
  refine ⟨fun ⟨p, hp, hsp⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨[v], isWalk_singleton G v, by simp [hv]⟩⟩
  rcases p with _ | ⟨v, _⟩
  exacts [absurd rfl hp.ne_nil, ⟨v, (List.cons.inj hsp).1⟩]

/-- Any occurrence starting from `v` is an occurrence in `G`. -/
theorem OccursFrom.occursIn {v : V} {S : List α} (h : G.OccursFrom v S) : G.OccursIn S :=
  let ⟨p, hp, hsp⟩ := h; ⟨p, hp.1, hsp⟩

/-- Every repeated finite string has length at most `longestRepeatedLength`. -/
theorem le_longestRepeatedLength {S : List α} (hS : G.IsRepeatedString S) :
    (S.length : ℕ∞) ≤ G.longestRepeatedLength :=
  le_sSup ⟨S, hS, rfl⟩

/-- `longestRepeatedLength G = ⊤` iff `G.HasUnboundedRepeatedStrings`. -/
theorem longestRepeatedLength_eq_top_iff :
    G.longestRepeatedLength = ⊤ ↔ G.HasUnboundedRepeatedStrings := by
  constructor
  · intro htop n
    by_contra hno
    push Not at hno
    have hle : G.longestRepeatedLength ≤ (n : ℕ∞) := by
      rw [longestRepeatedLength]; refine sSup_le ?_
      rintro _ ⟨S, hS, rfl⟩; dsimp only; exact_mod_cast hno S hS
    rw [htop] at hle; exact absurd hle (by simp)
  · intro hunb
    by_contra hne
    lift G.longestRepeatedLength to ℕ using hne with m hm
    obtain ⟨S, hS, hlt⟩ := hunb m
    have hle := le_longestRepeatedLength hS
    rw [← hm] at hle
    have : S.length ≤ m := WithTop.coe_le_coe.mp hle
    omega

/-- Equivalence form: `HasUnboundedRepeatedStrings` implies `longestRepeatedLength = ⊤`. -/
theorem HasUnboundedRepeatedStrings.longestRepeatedLength_eq_top
    (h : G.HasUnboundedRepeatedStrings) : G.longestRepeatedLength = ⊤ :=
  longestRepeatedLength_eq_top_iff.mpr h

/-- Any infinite repeated string induces repeated finite strings of unbounded length. -/
theorem HasUnboundedRepeatedStrings.of_isInfRepeatedString {w : ℕ → α}
    (hw : G.IsInfRepeatedString w) : G.HasUnboundedRepeatedStrings := by
  rcases hw with ⟨p, q, hp, hq, hpq, rfl, hsq⟩
  have ⟨i, hi⟩ : ∃ i, p i ≠ q i := Function.ne_iff.mp hpq
  intro n
  let k := max n i + 1
  have hk : 1 ≤ k := by omega
  refine ⟨G.spell ((List.range k).map p), ⟨(List.range k).map p, (List.range k).map q,
    hp.take hk, hq.take hk, fun heq ↦ hi ?_, rfl, ?_⟩, by simp; omega⟩
  · have hget := congrArg (fun l ↦ l[i]?) heq
    have hilt : i < k := by omega
    simp only [List.getElem?_map, List.getElem?_range hilt, Option.map_some,
      Option.some.injEq] at hget
    exact hget
  · refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
    simp only [spell, List.length_map, List.length_range, List.getElem_map,
      List.getElem_range] at hj ⊢
    simpa [infSpell] using congrFun hsq j

/-- `G.longestRepeatedLength = 0` iff `G.label` is injective. -/
theorem longestRepeatedLength_eq_zero_iff :
    G.longestRepeatedLength = 0 ↔ Injective G.label := by
  rw [longestRepeatedLength, ← nonpos_iff_eq_zero, sSup_le_iff]
  constructor
  · intro h u v huv
    by_contra hne
    have hrep : G.IsRepeatedString [G.label u] :=
      ⟨[u], [v], isWalk_singleton G u, isWalk_singleton G v,
        fun heq ↦ hne (List.cons.inj heq).1, rfl, by simp [huv]⟩
    exact absurd (h 1 ⟨[G.label u], hrep, rfl⟩) (by decide)
  · rintro hinj _ ⟨_, ⟨p, q, _, _, hpq, rfl, hsq⟩, rfl⟩
    exact (hpq ((List.map_injective_iff.mpr hinj) hsq.symm)).elim

/-- Every path-repeated string on a finite vertex type has length at most `Fintype.card V`. -/
theorem IsPathRepeatedString.length_le_card [Fintype V] {S : List α}
    (hS : G.IsPathRepeatedString S) : S.length ≤ Fintype.card V :=
  let ⟨_, _, hp, _, _, hsp, _⟩ := hS; hsp ▸ (G.length_spell _).trans_le hp.2.length_le_card

private lemma bddAbove_pathRepeatedLengths [Finite V] (G : LabeledDigraph V α) :
    BddAbove (insert 0 {n : ℕ | ∃ S, G.IsPathRepeatedString S ∧ S.length = n}) := by
  cases nonempty_fintype V
  refine ⟨Fintype.card V, fun n hn ↦ ?_⟩
  rcases hn with rfl | ⟨S, hS, rfl⟩
  exacts [Nat.zero_le _, hS.length_le_card]

/-- Every path-repeated string has length at most `longestPathRepeatedLength`. -/
theorem le_longestPathRepeatedLength [Finite V] {S : List α} (hS : G.IsPathRepeatedString S) :
    S.length ≤ G.longestPathRepeatedLength :=
  le_csSup (bddAbove_pathRepeatedLengths G) (.inr ⟨S, hS, rfl⟩)

/-- Upper bound `longestPathRepeatedLength G ≤ Fintype.card V`. -/
theorem longestPathRepeatedLength_le_card [Fintype V] (G : LabeledDigraph V α) :
    G.longestPathRepeatedLength ≤ Fintype.card V :=
  csSup_le ⟨0, .inl rfl⟩ fun _ hn ↦ hn.elim (fun h ↦ h ▸ Nat.zero_le _)
    fun ⟨_, hS, hlen⟩ ↦ hlen ▸ hS.length_le_card

/-- On an acyclic labeled digraph, path-repeated strings coincide with walk-repeated strings. -/
theorem IsAcyclic.isPathRepeatedString_iff (hacyc : G.IsAcyclic) {S : List α} :
    G.IsPathRepeatedString S ↔ G.IsRepeatedString S :=
  ⟨fun ⟨p, q, hp, hq, hne, h1, h2⟩ ↦ ⟨p, q, hp.1, hq.1, hne, h1, h2⟩,
   fun ⟨p, q, hp, hq, hne, h1, h2⟩ ↦
     ⟨p, q, ⟨hp, hacyc.nodup_of_isWalk hp⟩, ⟨hq, hacyc.nodup_of_isWalk hq⟩, hne, h1, h2⟩⟩

/-- Every common string has length at most `longestCommonLength G₁ G₂`. -/
theorem le_longestCommonLength {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α}
    {G₂ : LabeledDigraph V₂ α} {S : List α} (hS : IsCommonString G₁ G₂ S) :
    (S.length : ℕ∞) ≤ longestCommonLength G₁ G₂ :=
  le_sSup ⟨S, hS, rfl⟩

/-- Every string occurring from `v` in `G₁` and in `G₂` has length `≤ matchingStat G₁ G₂ v`. -/
theorem le_matchingStat {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {v : V₁} {S : List α} (h₁ : G₁.OccursFrom v S) (h₂ : G₂.OccursIn S) :
    (S.length : ℕ∞) ≤ matchingStat G₁ G₂ v :=
  le_sSup ⟨S, ⟨h₁, h₂⟩, rfl⟩

/-- Every string occurring from `v₁` in `G₁` and `v₂` in `G₂` has length at most
`pairMatchingStat G₁ G₂ v₁ v₂`. -/
theorem le_pairMatchingStat {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α}
    {G₂ : LabeledDigraph V₂ α} {v₁ : V₁} {v₂ : V₂} {S : List α}
    (h₁ : G₁.OccursFrom v₁ S) (h₂ : G₂.OccursFrom v₂ S) :
    (S.length : ℕ∞) ≤ pairMatchingStat G₁ G₂ v₁ v₂ :=
  le_sSup ⟨S, ⟨h₁, h₂⟩, rfl⟩

/-- `longestCommonLength G₁ G₂ = 0` iff the label ranges of `G₁` and `G₂` are disjoint. -/
theorem longestCommonLength_eq_zero_iff {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α}
    {G₂ : LabeledDigraph V₂ α} :
    longestCommonLength G₁ G₂ = 0 ↔ Disjoint (Set.range G₁.label) (Set.range G₂.label) := by
  rw [longestCommonLength, ← nonpos_iff_eq_zero, sSup_le_iff, Set.disjoint_left]
  constructor
  · rintro h _ ⟨u, rfl⟩ ⟨v, hv⟩
    have hc : IsCommonString G₁ G₂ [G₁.label u] :=
      ⟨occursIn_singleton_iff.mpr ⟨u, rfl⟩, occursIn_singleton_iff.mpr ⟨v, hv⟩⟩
    exact absurd (h 1 ⟨[G₁.label u], hc, rfl⟩) (by decide)
  · rintro hdisj _ ⟨_, ⟨⟨p, hp, rfl⟩, ⟨q, hq, hsq⟩⟩, rfl⟩
    rcases p with _ | ⟨u, _⟩; · exact absurd rfl hp.ne_nil
    rcases q with _ | ⟨v, _⟩; · exact absurd rfl hq.ne_nil
    exact (hdisj ⟨u, rfl⟩ ⟨v, (List.cons.inj hsq).1⟩).elim

theorem longestRepeatedLength_le {b : ℕ∞} (h : ∀ S, G.IsRepeatedString S → (S.length : ℕ∞) ≤ b) :
    G.longestRepeatedLength ≤ b := sSup_le fun _ ⟨S, hS, he⟩ ↦ he ▸ h S hS

theorem longestCommonLength_le {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {b : ℕ∞} (h : ∀ S, IsCommonString G₁ G₂ S → (S.length : ℕ∞) ≤ b) :
    longestCommonLength G₁ G₂ ≤ b := sSup_le fun _ ⟨S, hS, he⟩ ↦ he ▸ h S hS

theorem matchingStat_le {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {v : V₁} {b : ℕ∞} (h : ∀ S, G₁.OccursFrom v S → G₂.OccursIn S → (S.length : ℕ∞) ≤ b) :
    matchingStat G₁ G₂ v ≤ b := sSup_le fun _ ⟨S, ⟨h₁, h₂⟩, he⟩ ↦ he ▸ h S h₁ h₂

theorem pairMatchingStat_le {V₁ V₂ : Type*} {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {v₁ : V₁} {v₂ : V₂} {b : ℕ∞}
    (h : ∀ S, G₁.OccursFrom v₁ S → G₂.OccursFrom v₂ S → (S.length : ℕ∞) ≤ b) :
    pairMatchingStat G₁ G₂ v₁ v₂ ≤ b := sSup_le fun _ ⟨S, ⟨h₁, h₂⟩, he⟩ ↦ he ▸ h S h₁ h₂

end DegreeAndWalkAPI

section DirectProduct

variable {V V₁ V₂ α : Type*}

/-- A vertex of the labeled direct product `G₁ ⊗ G₂`: a pair `(fst, snd)` with matching labels. -/
@[ext]
structure ProductVertex (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) where
  /-- First vertex coordinate in `V₁`. -/
  fst : V₁
  /-- Second vertex coordinate in `V₂`. -/
  snd : V₂
  /-- Label-agreement proof `G₁.label fst = G₂.label snd`. -/
  label_eq : G₁.label fst = G₂.label snd

instance instDecidableEqProductVertex {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    [DecidableEq V₁] [DecidableEq V₂] : DecidableEq (ProductVertex G₁ G₂) :=
  fun a b ↦
    if h : a.fst = b.fst ∧ a.snd = b.snd then isTrue (ProductVertex.ext h.1 h.2)
    else isFalse fun heq ↦ h ⟨congrArg ProductVertex.fst heq, congrArg ProductVertex.snd heq⟩

/-- Canonical equivalence between `ProductVertex G₁ G₂` and the matching-label subtype of
`V₁ × V₂`. -/
def productVertexEquivSubtype (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    ProductVertex G₁ G₂ ≃ {q : V₁ × V₂ // G₁.label q.1 = G₂.label q.2} where
  toFun q := ⟨(q.fst, q.snd), q.label_eq⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl

noncomputable instance instFintypeProductVertex (G₁ : LabeledDigraph V₁ α)
    (G₂ : LabeledDigraph V₂ α) [Fintype V₁] [Fintype V₂] : Fintype (ProductVertex G₁ G₂) := by
  classical exact Fintype.ofEquiv _ (productVertexEquivSubtype G₁ G₂).symm

instance instFiniteProductVertex (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α)
    [Finite V₁] [Finite V₂] : Finite (ProductVertex G₁ G₂) := by
  cases nonempty_fintype V₁; cases nonempty_fintype V₂; infer_instance

/-- Diagonal vertex `(v, v)` of the labeled direct self-product `G ⊗ G`. -/
@[expose] def diagVertex (G : LabeledDigraph V α) (v : V) : ProductVertex G G := ⟨v, v, rfl⟩

@[simp] theorem diagVertex_fst (G : LabeledDigraph V α) (v : V) :
    (G.diagVertex v).fst = v := by rfl

@[simp] theorem diagVertex_snd (G : LabeledDigraph V α) (v : V) :
    (G.diagVertex v).snd = v := by rfl

/-- The labeled direct product `G₁ ⊗ G₂` of two vertex-labeled directed graphs. -/
@[expose] def directProduct (G₁ : LabeledDigraph V₁ α) (G₂ : LabeledDigraph V₂ α) :
    LabeledDigraph (ProductVertex G₁ G₂) α where
  Adj q q' := G₁.Adj q.fst q'.fst ∧ G₂.Adj q.snd q'.snd
  label q := G₁.label q.fst

@[simp] theorem directProduct_adj {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q q' : ProductVertex G₁ G₂) :
    (G₁.directProduct G₂).Adj q q' ↔ G₁.Adj q.fst q'.fst ∧ G₂.Adj q.snd q'.snd := by rfl

@[simp] theorem directProduct_label {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ProductVertex G₁ G₂) : (G₁.directProduct G₂).label q = G₁.label q.fst := by rfl

/-- Second-coordinate label identity on `G₁ ⊗ G₂`. -/
theorem directProduct_label_snd {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ProductVertex G₁ G₂) : (G₁.directProduct G₂).label q = G₂.label q.snd :=
  q.label_eq

/-- First finite-walk projection `π₁` from `G₁ ⊗ G₂` to `G₁`. -/
@[expose] def fstWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) : List V₁ :=
  q.map ProductVertex.fst

/-- Second finite-walk projection `π₂` from `G₁ ⊗ G₂` to `G₂`. -/
@[expose] def sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) : List V₂ :=
  q.map ProductVertex.snd

/-- Synchronous pairing `p₁ ⊗ p₂` of finite vertex lists in `G₁` and `G₂` with equal spellings. -/
@[expose] def pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α} :
    ∀ (p₁ : List V₁) (p₂ : List V₂), G₁.spell p₁ = G₂.spell p₂ → List (ProductVertex G₁ G₂)
  | [], [], _ => []
  | u :: p₁, v :: p₂, h => ⟨u, v, (List.cons.inj h).1⟩ :: pairWalk p₁ p₂ (List.cons.inj h).2
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

@[simp] theorem length_fstWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) : (fstWalk q).length = q.length := List.length_map _

@[simp] theorem length_sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) : (sndWalk q).length = q.length := List.length_map _

@[simp] theorem fstWalk_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : List V₁) (p₂ : List V₂) (h : G₁.spell p₁ = G₂.spell p₂) :
    fstWalk (pairWalk p₁ p₂ h) = p₁ := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => rfl | cons _ _ => nomatch h
  | cons u _ ih =>
    cases p₂ with
    | nil => nomatch h
    | cons _ q => exact congrArg (u :: ·) (ih q (List.cons.inj h).2)

@[simp] theorem sndWalk_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : List V₁) (p₂ : List V₂) (h : G₁.spell p₁ = G₂.spell p₂) :
    sndWalk (pairWalk p₁ p₂ h) = p₂ := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => rfl | cons _ _ => nomatch h
  | cons _ _ ih =>
    cases p₂ with
    | nil => nomatch h
    | cons v q => exact congrArg (v :: ·) (ih q (List.cons.inj h).2)

@[simp] theorem length_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : List V₁) (p₂ : List V₂) (h : G₁.spell p₁ = G₂.spell p₂) :
    (pairWalk p₁ p₂ h).length = p₁.length := by
  rw [← length_fstWalk, fstWalk_pairWalk]

@[simp] theorem spell_fstWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) :
    G₁.spell (fstWalk q) = (G₁.directProduct G₂).spell q := by
  induction q with | nil => rfl | cons _ _ ih => exact congrArg₂ List.cons rfl ih

@[simp] theorem spell_sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) :
    G₂.spell (sndWalk q) = (G₁.directProduct G₂).spell q := by
  induction q with | nil => rfl | cons x _ ih => exact congrArg₂ List.cons x.label_eq.symm ih

@[simp] theorem pairWalk_fstWalk_sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : List (ProductVertex G₁ G₂)) :
    pairWalk (fstWalk q) (sndWalk q) ((spell_fstWalk q).trans (spell_sndWalk q).symm) = q := by
  induction q with | nil => rfl | cons x _ ih => exact congrArg (x :: ·) ih

@[simp] theorem spell_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : List V₁) (p₂ : List V₂) (h : G₁.spell p₁ = G₂.spell p₂) :
    (G₁.directProduct G₂).spell (pairWalk p₁ p₂ h) = G₁.spell p₁ := by
  rw [← spell_fstWalk, fstWalk_pairWalk]

private lemma isChain_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {p₁ : List V₁} {p₂ : List V₂} (h₁ : p₁.IsChain G₁.Adj) (h₂ : p₂.IsChain G₂.Adj)
    (hsp : G₁.spell p₁ = G₂.spell p₂) :
    (pairWalk p₁ p₂ hsp).IsChain (G₁.directProduct G₂).Adj := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => exact List.isChain_nil | cons _ _ => nomatch hsp
  | cons u₁ r₁ ih =>
    cases p₂ with
    | nil => nomatch hsp
    | cons u₂ r₂ =>
      rcases r₁ with _ | ⟨w₁, r₁'⟩ <;> rcases r₂ with _ | ⟨w₂, r₂'⟩
      · exact List.isChain_singleton _
      · simp at hsp
      · simp at hsp
      · have hc₁ := List.isChain_cons_cons.mp h₁
        have hc₂ := List.isChain_cons_cons.mp h₂
        exact List.isChain_cons_cons.mpr ⟨⟨hc₁.1, hc₂.1⟩, ih hc₁.2 hc₂.2 (List.cons.inj hsp).2⟩

/-- Pairing two equally spelled finite walks produces a finite walk in `G₁ ⊗ G₂`. -/
theorem isWalk_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {p₁ : List V₁} {p₂ : List V₂} (hp₁ : G₁.IsWalk p₁) (hp₂ : G₂.IsWalk p₂)
    (hsp : G₁.spell p₁ = G₂.spell p₂) :
    (G₁.directProduct G₂).IsWalk (pairWalk p₁ p₂ hsp) := by
  refine ⟨fun hnil ↦ hp₁.ne_nil ?_, isChain_pairWalk hp₁.isChain hp₂.isChain hsp⟩
  rw [← fstWalk_pairWalk p₁ p₂ hsp, hnil]; rfl

/-- The first projection of a finite walk in `G₁ ⊗ G₂` is a finite walk in `G₁`. -/
theorem isWalk_fstWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : List (ProductVertex G₁ G₂)} (hq : (G₁.directProduct G₂).IsWalk q) :
    G₁.IsWalk (fstWalk q) :=
  ⟨fun h ↦ hq.ne_nil (List.map_eq_nil_iff.mp h),
    List.isChain_map_of_isChain ProductVertex.fst (fun _ _ hadj ↦ hadj.1) hq.isChain⟩

/-- The second projection of a finite walk in `G₁ ⊗ G₂` is a finite walk in `G₂`. -/
theorem isWalk_sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : List (ProductVertex G₁ G₂)} (hq : (G₁.directProduct G₂).IsWalk q) :
    G₂.IsWalk (sndWalk q) :=
  ⟨fun h ↦ hq.ne_nil (List.map_eq_nil_iff.mp h),
    List.isChain_map_of_isChain ProductVertex.snd (fun _ _ hadj ↦ hadj.2) hq.isChain⟩

/-- A finite string occurs in `G₁ ⊗ G₂` iff it is a common string of `G₁` and `G₂`. -/
theorem occursIn_directProduct_iff {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {S : List α} : (G₁.directProduct G₂).OccursIn S ↔ IsCommonString G₁ G₂ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨fstWalk q, isWalk_fstWalk hq, spell_fstWalk q⟩,
      ⟨sndWalk q, isWalk_sndWalk hq, spell_sndWalk q⟩⟩
  · rintro ⟨⟨p₁, hp₁, hsp₁⟩, ⟨p₂, hp₂, hsp₂⟩⟩
    have h := hsp₁.trans hsp₂.symm
    exact ⟨pairWalk p₁ p₂ h, isWalk_pairWalk hp₁ hp₂ h, (spell_pairWalk p₁ p₂ h).trans hsp₁⟩

/-- A string occurs from `u` in `G₁` and anywhere in `G₂` iff it occurs in `G₁ ⊗ G₂` from some
product vertex `q` with `q.fst = u`. -/
theorem occursFrom_and_occursIn_iff_directProduct {G₁ : LabeledDigraph V₁ α}
    {G₂ : LabeledDigraph V₂ α} {u : V₁} {S : List α} :
    (G₁.OccursFrom u S ∧ G₂.OccursIn S) ↔
      ∃ q : ProductVertex G₁ G₂, q.fst = u ∧ (G₁.directProduct G₂).OccursFrom q S := by
  constructor
  · rintro ⟨⟨p₁, ⟨hp₁, hhd₁⟩, hsp₁⟩, ⟨p₂, hp₂, hsp₂⟩⟩
    have h := hsp₁.trans hsp₂.symm
    rcases p₁ with _ | ⟨u', r₁⟩; · exact absurd rfl hp₁.ne_nil
    rcases p₂ with _ | ⟨v, r₂⟩; · exact absurd rfl hp₂.ne_nil
    simp only [List.head?_cons, Option.some.injEq] at hhd₁; subst u'
    exact ⟨⟨u, v, (List.cons.inj h).1⟩, rfl, pairWalk (u :: r₁) (v :: r₂) h,
      ⟨isWalk_pairWalk hp₁ hp₂ h, rfl⟩, (spell_pairWalk _ _ h).trans hsp₁⟩
  · rintro ⟨q, rfl, p, ⟨hp, hhd⟩, rfl⟩
    refine ⟨⟨fstWalk p, ⟨isWalk_fstWalk hp, ?_⟩, spell_fstWalk p⟩,
      ⟨sndWalk p, isWalk_sndWalk hp, spell_sndWalk p⟩⟩
    simp [fstWalk, hhd]

/-- A string occurs from `v₁` in `G₁` and from `v₂` in `G₂` iff there is a product vertex
`q = (v₁, v₂)` from which it occurs in `G₁ ⊗ G₂`. -/
theorem occursFrom_and_occursFrom_iff_directProduct {G₁ : LabeledDigraph V₁ α}
    {G₂ : LabeledDigraph V₂ α} {v₁ : V₁} {v₂ : V₂} {S : List α} :
    (G₁.OccursFrom v₁ S ∧ G₂.OccursFrom v₂ S) ↔
      ∃ h : G₁.label v₁ = G₂.label v₂, (G₁.directProduct G₂).OccursFrom ⟨v₁, v₂, h⟩ S := by
  constructor
  · rintro ⟨⟨p₁, ⟨hp₁, hhd₁⟩, hsp₁⟩, ⟨p₂, ⟨hp₂, hhd₂⟩, hsp₂⟩⟩
    have h := hsp₁.trans hsp₂.symm
    rcases p₁ with _ | ⟨u₁, r₁⟩; · exact absurd rfl hp₁.ne_nil
    rcases p₂ with _ | ⟨u₂, r₂⟩; · exact absurd rfl hp₂.ne_nil
    simp only [List.head?_cons, Option.some.injEq] at hhd₁ hhd₂; subst u₁; subst u₂
    exact ⟨(List.cons.inj h).1, pairWalk (v₁ :: r₁) (v₂ :: r₂) h,
      ⟨isWalk_pairWalk hp₁ hp₂ h, rfl⟩, (spell_pairWalk _ _ h).trans hsp₁⟩
  · rintro ⟨_, p, ⟨hp, hhd⟩, rfl⟩
    exact ⟨⟨fstWalk p, ⟨isWalk_fstWalk hp, by simp [fstWalk, hhd]⟩, spell_fstWalk p⟩,
      ⟨sndWalk p, ⟨isWalk_sndWalk hp, by simp [sndWalk, hhd]⟩, spell_sndWalk p⟩⟩

/-- Two finite walks in `G` with equal spellings are distinct iff their paired walk in `G ⊗ G`
visits an off-diagonal vertex `q` with `q.fst ≠ q.snd`. -/
theorem exists_mem_pairWalk_fst_ne_snd_iff {G : LabeledDigraph V α} {p₁ p₂ : List V}
    (h : G.spell p₁ = G.spell p₂) :
    (∃ q ∈ pairWalk p₁ p₂ h, q.fst ≠ q.snd) ↔ p₁ ≠ p₂ := by
  induction p₁ generalizing p₂ with
  | nil => cases p₂ with | nil => simp [pairWalk] | cons _ _ => nomatch h
  | cons u r₁ ih =>
    cases p₂ with
    | nil => nomatch h
    | cons v r₂ =>
      simp only [pairWalk, List.mem_cons, exists_eq_or_imp, ih (List.cons.inj h).2,
        ne_eq, List.cons.injEq, not_and_or]

/-- A string `S` is repeated in `G` iff some walk in `G ⊗ G` spelling `S` visits an off-diagonal
vertex `q` with `q.fst ≠ q.snd`. -/
theorem isRepeatedString_iff_directProduct {G : LabeledDigraph V α} {S : List α} :
    G.IsRepeatedString S ↔ ∃ w, (G.directProduct G).IsWalk w ∧
      (∃ q ∈ w, q.fst ≠ q.snd) ∧ (G.directProduct G).spell w = S := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, hne, hsp₁, hsp₂⟩
    have h := hsp₁.trans hsp₂.symm
    exact ⟨pairWalk p₁ p₂ h, isWalk_pairWalk hp₁ hp₂ h,
      (exists_mem_pairWalk_fst_ne_snd_iff h).mpr hne, (spell_pairWalk p₁ p₂ h).trans hsp₁⟩
  · rintro ⟨w, hw, hdiff, rfl⟩
    refine ⟨fstWalk w, sndWalk w, isWalk_fstWalk hw, isWalk_sndWalk hw, fun heq ↦ ?_,
      spell_fstWalk w, spell_sndWalk w⟩
    obtain ⟨q, hqw, hne⟩ := hdiff
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqw
    have hget := congrArg (fun l ↦ l[i]?) heq
    simp only [fstWalk, sndWalk, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.some.injEq] at hget
    exact hne hget

/-- Closed walks in `G₁` and `G₂` with equal spellings pair to a closed walk in `G₁ ⊗ G₂`. -/
theorem isClosedWalk_pairWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {p₁ : List V₁} {p₂ : List V₂} (hc₁ : G₁.IsClosedWalk p₁) (hc₂ : G₂.IsClosedWalk p₂)
    (hsp : G₁.spell p₁ = G₂.spell p₂) :
    (G₁.directProduct G₂).IsClosedWalk (pairWalk p₁ p₂ hsp) := by
  have hw := isWalk_pairWalk hc₁.isWalk hc₂.isWalk hsp
  refine ⟨hw.ne_nil, hw.isChain, ?_⟩
  have hf₁ := congrArg List.getLast? (fstWalk_pairWalk p₁ p₂ hsp)
  have hh₁ := congrArg List.head? (fstWalk_pairWalk p₁ p₂ hsp)
  have hf₂ := congrArg List.getLast? (sndWalk_pairWalk p₁ p₂ hsp)
  have hh₂ := congrArg List.head? (sndWalk_pairWalk p₁ p₂ hsp)
  simp only [fstWalk, sndWalk, List.getLast?_map, List.head?_map,
    List.getLast?_eq_some_getLast hw.ne_nil, List.getLast?_eq_some_getLast hc₁.ne_nil,
    List.getLast?_eq_some_getLast hc₂.ne_nil, List.head?_eq_some_head hw.ne_nil,
    List.head?_eq_some_head hc₁.ne_nil, List.head?_eq_some_head hc₂.ne_nil, Option.map_some,
    Option.some.injEq] at hf₁ hh₁ hf₂ hh₂
  exact ⟨by simpa only [← hf₁, ← hh₁] using hc₁.close_adj,
    by simpa only [← hf₂, ← hh₂] using hc₂.close_adj⟩

/-- First projection of a closed walk in `G₁ ⊗ G₂` is a closed walk in `G₁`. -/
theorem isClosedWalk_fstWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : List (ProductVertex G₁ G₂)} (hq : (G₁.directProduct G₂).IsClosedWalk q) :
    G₁.IsClosedWalk (fstWalk q) := by
  have hw := isWalk_fstWalk hq.isWalk
  refine ⟨hw.ne_nil, hw.isChain, ?_⟩
  simp only [fstWalk, List.getLast_map, List.head_map]; exact hq.close_adj.1

/-- Second projection of a closed walk in `G₁ ⊗ G₂` is a closed walk in `G₂`. -/
theorem isClosedWalk_sndWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : List (ProductVertex G₁ G₂)} (hq : (G₁.directProduct G₂).IsClosedWalk q) :
    G₂.IsClosedWalk (sndWalk q) := by
  have hw := isWalk_sndWalk hq.isWalk
  refine ⟨hw.ne_nil, hw.isChain, ?_⟩
  simp only [sndWalk, List.getLast_map, List.head_map]; exact hq.close_adj.2

/-- First infinite-walk projection `π₁` from `G₁ ⊗ G₂` to `G₁`. -/
@[expose] def fstInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ℕ → ProductVertex G₁ G₂) : ℕ → V₁ := fun i ↦ (q i).fst

/-- Second infinite-walk projection `π₂` from `G₁ ⊗ G₂` to `G₂`. -/
@[expose] def sndInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ℕ → ProductVertex G₁ G₂) : ℕ → V₂ := fun i ↦ (q i).snd

/-- Synchronous pairing `p₁ ⊗ p₂` of infinite vertex sequences with equal infinite spellings. -/
@[expose] def pairInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : ℕ → V₁) (p₂ : ℕ → V₂) (h : G₁.infSpell p₁ = G₂.infSpell p₂) :
    ℕ → ProductVertex G₁ G₂ := fun i ↦ ⟨p₁ i, p₂ i, congrFun h i⟩

@[simp] theorem fstInfWalk_pairInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : ℕ → V₁) (p₂ : ℕ → V₂) (h : G₁.infSpell p₁ = G₂.infSpell p₂) :
    fstInfWalk (pairInfWalk p₁ p₂ h) = p₁ := by rfl

@[simp] theorem sndInfWalk_pairInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : ℕ → V₁) (p₂ : ℕ → V₂) (h : G₁.infSpell p₁ = G₂.infSpell p₂) :
    sndInfWalk (pairInfWalk p₁ p₂ h) = p₂ := by rfl

@[simp] theorem infSpell_fstInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ℕ → ProductVertex G₁ G₂) :
    G₁.infSpell (fstInfWalk q) = (G₁.directProduct G₂).infSpell q := by rfl

@[simp] theorem infSpell_sndInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (q : ℕ → ProductVertex G₁ G₂) :
    G₂.infSpell (sndInfWalk q) = (G₁.directProduct G₂).infSpell q :=
  funext fun i ↦ (q i).label_eq.symm

@[simp] theorem infSpell_pairInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    (p₁ : ℕ → V₁) (p₂ : ℕ → V₂) (h : G₁.infSpell p₁ = G₂.infSpell p₂) :
    (G₁.directProduct G₂).infSpell (pairInfWalk p₁ p₂ h) = G₁.infSpell p₁ := by rfl

/-- Pairing two equally spelled infinite walks gives an infinite walk in `G₁ ⊗ G₂`. -/
theorem isInfWalk_pairInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {p₁ : ℕ → V₁} {p₂ : ℕ → V₂} (hp₁ : G₁.IsInfWalk p₁) (hp₂ : G₂.IsInfWalk p₂)
    (h : G₁.infSpell p₁ = G₂.infSpell p₂) :
    (G₁.directProduct G₂).IsInfWalk (pairInfWalk p₁ p₂ h) :=
  fun i ↦ ⟨hp₁ i, hp₂ i⟩

/-- First projection of an infinite walk in `G₁ ⊗ G₂` is an infinite walk in `G₁`. -/
theorem isInfWalk_fstInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : ℕ → ProductVertex G₁ G₂} (hq : (G₁.directProduct G₂).IsInfWalk q) :
    G₁.IsInfWalk (fstInfWalk q) := fun i ↦ (hq i).1

/-- Second projection of an infinite walk in `G₁ ⊗ G₂` is an infinite walk in `G₂`. -/
theorem isInfWalk_sndInfWalk {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {q : ℕ → ProductVertex G₁ G₂} (hq : (G₁.directProduct G₂).IsInfWalk q) :
    G₂.IsInfWalk (sndInfWalk q) := fun i ↦ (hq i).2

/-- An infinite word occurs in `G₁ ⊗ G₂` iff it is a common infinite string of `G₁` and `G₂`. -/
theorem infOccursIn_directProduct_iff {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {w : ℕ → α} : (G₁.directProduct G₂).InfOccursIn w ↔ IsInfCommonString G₁ G₂ w := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨fstInfWalk q, isInfWalk_fstInfWalk hq, infSpell_fstInfWalk q⟩,
      ⟨sndInfWalk q, isInfWalk_sndInfWalk hq, infSpell_sndInfWalk q⟩⟩
  · rintro ⟨⟨p₁, hp₁, hsp₁⟩, ⟨p₂, hp₂, hsp₂⟩⟩
    have h := hsp₁.trans hsp₂.symm
    exact ⟨pairInfWalk p₁ p₂ h, isInfWalk_pairInfWalk hp₁ hp₂ h,
      (infSpell_pairInfWalk p₁ p₂ h).trans hsp₁⟩

/-- An infinite word is repeated in `G` iff some infinite walk in `G ⊗ G` spelling it visits an
off-diagonal vertex `q i` with `(q i).fst ≠ (q i).snd`. -/
theorem isInfRepeatedString_iff_directProduct {G : LabeledDigraph V α} {w : ℕ → α} :
    G.IsInfRepeatedString w ↔ ∃ q, (G.directProduct G).IsInfWalk q ∧
      (∃ i : ℕ, (q i).fst ≠ (q i).snd) ∧ (G.directProduct G).infSpell q = w := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, hne, hsp₁, hsp₂⟩
    have h := hsp₁.trans hsp₂.symm
    exact ⟨pairInfWalk p₁ p₂ h, isInfWalk_pairInfWalk hp₁ hp₂ h,
      Function.ne_iff.mp hne, (infSpell_pairInfWalk p₁ p₂ h).trans hsp₁⟩
  · rintro ⟨q, hq, ⟨i, hi⟩, rfl⟩
    exact ⟨fstInfWalk q, sndInfWalk q, isInfWalk_fstInfWalk hq, isInfWalk_sndInfWalk hq,
      fun heq ↦ hi (congrFun heq i), infSpell_fstInfWalk q, infSpell_sndInfWalk q⟩

private lemma transGen_fst {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {a b : ProductVertex G₁ G₂} (h : TransGen (G₁.directProduct G₂).Adj a b) :
    TransGen G₁.Adj a.fst b.fst := by
  induction h with
  | single hab => exact .single hab.1
  | tail _ hbc ih => exact ih.tail hbc.1

private lemma transGen_snd {G₁ : LabeledDigraph V₁ α} {G₂ : LabeledDigraph V₂ α}
    {a b : ProductVertex G₁ G₂} (h : TransGen (G₁.directProduct G₂).Adj a b) :
    TransGen G₂.Adj a.snd b.snd := by
  induction h with
  | single hab => exact .single hab.2
  | tail _ hbc ih => exact ih.tail hbc.2

private lemma transGen_diag {G : LabeledDigraph V α} {u v : V} (h : TransGen G.Adj u v) :
    TransGen (G.directProduct G).Adj (G.diagVertex u) (G.diagVertex v) := by
  induction h with
  | single hab => exact .single ⟨hab, hab⟩
  | tail _ hbc ih => exact ih.tail ⟨hbc, hbc⟩

/-- If `G₁` is acyclic, then `G₁ ⊗ G₂` is acyclic. -/
theorem isAcyclic_directProduct_left {G₁ : LabeledDigraph V₁ α} (h₁ : G₁.IsAcyclic)
    (G₂ : LabeledDigraph V₂ α) : (G₁.directProduct G₂).IsAcyclic :=
  fun q hcyc ↦ h₁ q.fst (transGen_fst hcyc)

/-- If `G₂` is acyclic, then `G₁ ⊗ G₂` is acyclic. -/
theorem isAcyclic_directProduct_right (G₁ : LabeledDigraph V₁ α) {G₂ : LabeledDigraph V₂ α}
    (h₂ : G₂.IsAcyclic) : (G₁.directProduct G₂).IsAcyclic :=
  fun q hcyc ↦ h₂ q.snd (transGen_snd hcyc)

/-- The labeled direct self-product `G ⊗ G` is acyclic iff `G` itself is acyclic. -/
theorem isAcyclic_self_directProduct_iff {G : LabeledDigraph V α} :
    (G.directProduct G).IsAcyclic ↔ G.IsAcyclic :=
  ⟨fun h v hcyc ↦ h (G.diagVertex v) (transGen_diag hcyc),
    fun h ↦ isAcyclic_directProduct_left h G⟩

end DirectProduct

end LabeledDigraph

-- Sanity witness kept private: a 3-vertex labeled digraph with nontrivial labeled self-product.
private example : ∃ G : LabeledDigraph (Fin 3) Bool,
    G.IsAcyclic ∧ G.HasNoIsolatedVertices ∧ G.longestRepeatedLength = 2 := by
  let G : LabeledDigraph (Fin 3) Bool :=
    ⟨⟨fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)⟩, fun u ↦ decide (u ≠ 0)⟩
  refine ⟨G, fun v hv ↦ ?_, fun v ↦ ?_, ?_⟩
  · rcases TransGen.head'_iff.mp hv with ⟨w, ⟨rfl, rfl | rfl⟩, hw⟩ <;>
      rcases ReflTransGen.cases_head hw with h | ⟨_, ⟨h, _⟩, _⟩ <;>
      exact absurd h (by decide)
  · match v with
    | ⟨0, _⟩ => exact .inr ⟨1, rfl, .inl rfl⟩
    | ⟨1, _⟩ => exact .inl ⟨0, rfl, .inl rfl⟩
    | ⟨2, _⟩ => exact .inl ⟨0, rfl, .inr rfl⟩
  · refine le_antisymm ?_
      (LabeledDigraph.le_longestRepeatedLength (S := [false, true])
        ⟨[0, 1], [0, 2], LabeledDigraph.isWalk_pair_iff.mpr ⟨rfl, .inl rfl⟩,
          LabeledDigraph.isWalk_pair_iff.mpr ⟨rfl, .inr rfl⟩, by decide, rfl, rfl⟩)
    rw [LabeledDigraph.longestRepeatedLength]; refine sSup_le ?_
    rintro _ ⟨_, ⟨p, _, hp, _, _, rfl, _⟩, rfl⟩
    dsimp only; rw [LabeledDigraph.length_spell]
    rcases p with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · exact absurd rfl hp.ne_nil
    · exact (by decide : (1 : ℕ∞) ≤ 2)
    · exact le_rfl
    · have h1 := (LabeledDigraph.isWalk_cons_cons_iff.mp hp)
      have h2 := (LabeledDigraph.isWalk_cons_cons_iff.mp h1.2).1
      rcases h1.1 with ⟨rfl, rfl | rfl⟩ <;> exact absurd h2.1 (by decide)

end PaperLib

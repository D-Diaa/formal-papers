module

public import PaperLib.Combinatorics.FlagAlgebra.Unlabel
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flag Algebras: Computable `Sym2` Reflection and Rational $LDL^\top$ Certificates

Computable combinatorial reflection carriers and rational evaluators for Razborov's flag algebras on
finite simple graphs, together with a rational $LDL^\top$ positive-semidefiniteness certificate
bridge for `Matrix.PosSemidef`, proved under standard Lean axioms.

Because `SimpleGraph V` stores its adjacency relation in `Prop`, subflag counts, pair densities,
and unlabeling probabilities on `FlagAlgebra.Flag` and `FlagAlgebra.FlagClass` require classical
choice to decide graph adjacency and flag isomorphism. Representing finite simple graphs and
$\sigma$-flags explicitly via finite edge sets in `Sym2 (Fin n)` makes adjacency, flag isomorphism,
subflag counts, pair counts, and unlabeling counts kernel-computable over `ℕ` and `ℚ`, while
remaining canonically equivalent to `SimpleGraph (Fin n)` and `FlagAlgebra.FlagClass`.

## Main declarations

- Computable finite graphs in `SimpleGraph`: `SimpleGraph.Sym2Graph`,
  `SimpleGraph.Sym2Graph.toSimpleGraph`, `SimpleGraph.Sym2Graph.toSimpleGraph_adj`,
  `SimpleGraph.instDecidableRelSym2GraphAdj`, `SimpleGraph.Sym2Graph.ofSimpleGraph`,
  `SimpleGraph.Sym2Graph.toSimpleGraph_ofSimpleGraph`,
  `SimpleGraph.Sym2Graph.ofSimpleGraph_toSimpleGraph`,
  `SimpleGraph.Sym2Graph.equivSimpleGraph`.
- Computable $\sigma$-flags and quotients in `FlagAlgebra`: `FlagAlgebra.Sym2FlagType`,
  `FlagAlgebra.Sym2LabeledGraph`, `FlagAlgebra.Sym2LabeledGraph.toFlag`,
  `FlagAlgebra.Sym2LabeledGraph.ofFlag`, `FlagAlgebra.Sym2LabeledGraph.unlabeled`,
  `FlagAlgebra.Sym2LabeledGraph.induce`, `FlagAlgebra.Sym2LabeledGraph.IsIso`,
  `FlagAlgebra.instDecidableSym2LabeledGraphIsIso`, `FlagAlgebra.Sym2LabeledGraph.isoSetoid`,
  `FlagAlgebra.Sym2Flag`, `FlagAlgebra.Sym2Flag.toFlagClass`,
  `FlagAlgebra.Sym2Flag.toFlagClass_injective`, `FlagAlgebra.Sym2Flag.toFlagClass_surjective`,
  `FlagAlgebra.Sym2Flag.toFlagClassEquiv`.
- Computable rational evaluators and adequacy bridges: `FlagAlgebra.sym2SubflagCount`,
  `FlagAlgebra.sym2SubflagDensity`, `FlagAlgebra.subflagDensity_toFlag_eq`,
  `FlagAlgebra.sym2PairCount`, `FlagAlgebra.sym2PairDensity`,
  `FlagAlgebra.pairDensity_toFlag_eq`, `FlagAlgebra.sym2UnlabelCount`,
  `FlagAlgebra.sym2UnlabelProb`, `FlagAlgebra.unlabelProb_toFlag_eq`,
  `FlagAlgebra.Sym2Flag.density`, `FlagAlgebra.Sym2Flag.density_toFlagClass_eq`,
  `FlagAlgebra.Sym2Flag.pairDensity`, `FlagAlgebra.Sym2Flag.pairDensity_toFlagClass_eq`,
  `FlagAlgebra.Sym2Flag.unlabelProb`, `FlagAlgebra.Sym2Flag.unlabelProb_toFlagClass_eq`.
- Rational $LDL^\top$ positive-semidefiniteness certificate in `Matrix`:
  `Matrix.PosSemidef.of_rat_LDLt`.
- Kernel-verified non-vacuity and separation witnesses: `FlagAlgebra.emptySym2FlagType`,
  `FlagAlgebra.singleVertexSym2Type`, `FlagAlgebra.sym2EdgeFlagOne`,
  `FlagAlgebra.sym2NonEdgeFlagOne`, `FlagAlgebra.sym2IsolatedRootFlag`,
  `FlagAlgebra.sym2CherryFlagEmpty`, `FlagAlgebra.sym2EdgeFlagEmpty`.
-/

public section

open Finset Function

/-! ### 1. Computable edge-set graphs `SimpleGraph.Sym2Graph` -/

namespace SimpleGraph

/-- A computable finite simple graph on `Fin n`, represented by a finite set of non-diagonal
unordered vertex pairs in `Sym2 (Fin n)`. -/
@[ext]
structure Sym2Graph (n : ℕ) where
  /-- The finite set of undirected edges of the graph. -/
  edges : Finset (Sym2 (Fin n))
  /-- Every edge in `edges` connects two distinct vertices (no self-loops). -/
  edges_valid : ∀ e ∈ edges, ¬ e.IsDiag

/-- Computable equality decision procedure on `Sym2Graph n` via edge-finset equality. -/
instance Sym2Graph.instDecidableEq {n : ℕ} : DecidableEq (Sym2Graph n) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.edges = G₂.edges) Sym2Graph.ext_iff.symm

/-- Computable finite enumeration of all `Sym2Graph n` graphs on `Fin n`. -/
instance Sym2Graph.instFintype {n : ℕ} : Fintype (Sym2Graph n) :=
  Fintype.ofEquiv {E : Finset (Sym2 (Fin n)) // ∀ e ∈ E, ¬ e.IsDiag}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun G ↦ ⟨G.edges, G.edges_valid⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The edgeless `Sym2Graph` on `Fin n`. -/
@[expose] def Sym2Graph.bot (n : ℕ) : Sym2Graph n :=
  ⟨∅, fun _ he ↦ absurd he (Finset.notMem_empty _)⟩

@[simp]
lemma Sym2Graph.bot_edges (n : ℕ) : (Sym2Graph.bot n).edges = ∅ := rfl

/-- Interpret a `Sym2Graph n` as a `SimpleGraph (Fin n)` via `SimpleGraph.fromEdgeSet`. -/
@[expose] def Sym2Graph.toSimpleGraph {n : ℕ} (G : Sym2Graph n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (G.edges : Set (Sym2 (Fin n)))

lemma Sym2Graph.toSimpleGraph_def {n : ℕ} (G : Sym2Graph n) :
    G.toSimpleGraph = SimpleGraph.fromEdgeSet (G.edges : Set (Sym2 (Fin n))) := rfl

/-- Two vertices `u, v : Fin n` are adjacent in `G.toSimpleGraph` iff `s(u, v) ∈ G.edges`. -/
@[simp, grind =]
lemma Sym2Graph.toSimpleGraph_adj {n : ℕ} (G : Sym2Graph n) (u v : Fin n) :
    G.toSimpleGraph.Adj u v ↔ s(u, v) ∈ G.edges := by
  rw [Sym2Graph.toSimpleGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun huv ↦ G.edges_valid _ h (by
    subst huv; exact Sym2.mk_isDiag_iff.mpr rfl)⟩⟩

@[simp]
lemma Sym2Graph.bot_toSimpleGraph (n : ℕ) :
    (Sym2Graph.bot n).toSimpleGraph = (⊥ : SimpleGraph (Fin n)) := by
  ext u v; simp

/-- Computable adjacency decision procedure for `G.toSimpleGraph` via membership in `G.edges`. -/
instance instDecidableRelSym2GraphAdj {n : ℕ} (G : Sym2Graph n) :
    DecidableRel G.toSimpleGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ G.edges) (G.toSimpleGraph_adj u v).symm

/-- Reify a `SimpleGraph (Fin n)` with decidable adjacency into a `Sym2Graph n`. -/
@[expose] def Sym2Graph.ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Sym2Graph n :=
  ⟨G.edgeFinset, fun _ he ↦ G.not_isDiag_of_mem_edgeFinset he⟩

lemma Sym2Graph.ofSimpleGraph_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Sym2Graph.ofSimpleGraph G = ⟨G.edgeFinset, fun _ he ↦ G.not_isDiag_of_mem_edgeFinset he⟩ :=
  rfl

@[simp]
lemma Sym2Graph.ofSimpleGraph_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (Sym2Graph.ofSimpleGraph G).edges = G.edgeFinset := rfl

/-- Converting a `SimpleGraph (Fin n)` to `Sym2Graph n` and back recovers the original graph. -/
@[simp]
theorem Sym2Graph.toSimpleGraph_ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (Sym2Graph.ofSimpleGraph G).toSimpleGraph = G := by
  ext u v
  simp [SimpleGraph.mem_edgeFinset]

/-- Reifying `G.toSimpleGraph` recovers `G`. -/
@[simp]
theorem Sym2Graph.ofSimpleGraph_toSimpleGraph {n : ℕ} (G : Sym2Graph n)
    [DecidableRel G.toSimpleGraph.Adj] :
    Sym2Graph.ofSimpleGraph G.toSimpleGraph = G := by
  ext e
  simp only [Sym2Graph.ofSimpleGraph_edges, SimpleGraph.mem_edgeFinset]
  induction e using Sym2.ind with
  | _ u v => simp [SimpleGraph.mem_edgeSet]

/-- Injectivity of `Sym2Graph.toSimpleGraph`. -/
theorem Sym2Graph.toSimpleGraph_injective {n : ℕ} :
    Function.Injective (@Sym2Graph.toSimpleGraph n) := by
  intro G₁ G₂ h
  ext e
  have hadj : ∀ u v : Fin n, s(u, v) ∈ G₁.edges ↔ s(u, v) ∈ G₂.edges := fun u v ↦ by
    rw [← G₁.toSimpleGraph_adj, ← G₂.toSimpleGraph_adj, h]
  induction e using Sym2.ind with
  | _ u v => exact hadj u v

/-- Surjectivity of `Sym2Graph.toSimpleGraph`. -/
theorem Sym2Graph.toSimpleGraph_surjective {n : ℕ} :
    Function.Surjective (@Sym2Graph.toSimpleGraph n) := fun G ↦ by
  classical
  exact ⟨Sym2Graph.ofSimpleGraph G, Sym2Graph.toSimpleGraph_ofSimpleGraph G⟩

/-- Canonical equivalence between `Sym2Graph n` and `SimpleGraph (Fin n)`. -/
noncomputable def Sym2Graph.equivSimpleGraph {n : ℕ} : Sym2Graph n ≃ SimpleGraph (Fin n) where
  toFun := Sym2Graph.toSimpleGraph
  invFun G := by classical exact Sym2Graph.ofSimpleGraph G
  left_inv G := by classical simp
  right_inv G := by classical simp

@[simp]
lemma Sym2Graph.equivSimpleGraph_apply {n : ℕ} (G : Sym2Graph n) :
    Sym2Graph.equivSimpleGraph G = G.toSimpleGraph := by
  dsimp [Sym2Graph.equivSimpleGraph]

@[simp]
lemma Sym2Graph.equivSimpleGraph_symm_apply {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    Sym2Graph.equivSimpleGraph.symm G = Sym2Graph.ofSimpleGraph G := by
  apply Sym2Graph.toSimpleGraph_injective
  simp [Sym2Graph.equivSimpleGraph]

end SimpleGraph

/-! ### 2. Computable `σ`-flags, decidable isomorphism, and quotient equivalence -/

namespace FlagAlgebra

/-- A computable flag type of order `k`, represented as a `SimpleGraph.Sym2Graph k`. -/
abbrev Sym2FlagType (k : ℕ) : Type := SimpleGraph.Sym2Graph k

/-- The empty `Sym2FlagType` of order `0`. -/
@[expose] def emptySym2FlagType : Sym2FlagType 0 := SimpleGraph.Sym2Graph.bot 0

@[simp]
lemma emptySym2FlagType_toSimpleGraph : emptySym2FlagType.toSimpleGraph = emptyType := by
  ext i; exact Fin.elim0 i

/-- A concrete `σ`-flag on `Fin (k + n)` represented by a finite set of non-diagonal edges in
`Sym2 (Fin (k + n))` and an embedding `type_embed : Fin k ↪ Fin (k + n)` inducing `σ`. -/
@[ext]
structure Sym2LabeledGraph {k : ℕ} (σ : Sym2FlagType k) (n : ℕ) where
  /-- The finite set of undirected edges on `Fin (k + n)`. -/
  edges : Finset (Sym2 (Fin (k + n)))
  /-- Every edge in `edges` is non-diagonal. -/
  edges_valid : ∀ e ∈ edges, ¬ e.IsDiag
  /-- The labeled root embedding of `Fin k` into `Fin (k + n)`. -/
  type_embed : Fin k ↪ Fin (k + n)
  /-- The root embedding preserves both edges and non-edges of `σ`. -/
  map_adj_iff : ∀ i j : Fin k, s(type_embed i, type_embed j) ∈ edges ↔ s(i, j) ∈ σ.edges

attribute [nolint defsWithUnderscore] Sym2LabeledGraph.type_embed

/-- Computable equality decision procedure on `Sym2LabeledGraph σ n`. -/
instance Sym2LabeledGraph.instDecidableEq {k n : ℕ} {σ : Sym2FlagType k} :
    DecidableEq (Sym2LabeledGraph σ n) :=
  fun G₁ G₂ ↦ decidable_of_iff (G₁.edges = G₂.edges ∧ G₁.type_embed = G₂.type_embed)
    ⟨fun ⟨he, ht⟩ ↦ Sym2LabeledGraph.ext he ht, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

/-- Computable finite enumeration of all concrete `σ`-flags `Sym2LabeledGraph σ n`. -/
instance Sym2LabeledGraph.instFintype {k n : ℕ} {σ : Sym2FlagType k} :
    Fintype (Sym2LabeledGraph σ n) :=
  Fintype.ofEquiv
    {p : Finset (Sym2 (Fin (k + n))) × (Fin k → Fin (k + n)) //
      Function.Injective p.2 ∧ (∀ e ∈ p.1, ¬ e.IsDiag) ∧
        (∀ i j : Fin k, s(p.2 i, p.2 j) ∈ p.1 ↔ s(i, j) ∈ σ.edges)}
    { toFun := fun s ↦ ⟨s.1.1, s.2.2.1, ⟨s.1.2, s.2.1⟩, s.2.2.2⟩
      invFun := fun G ↦ ⟨(G.edges, G.type_embed), G.type_embed.injective,
        G.edges_valid, G.map_adj_iff⟩
      left_inv := fun ⟨⟨_, _⟩, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, ⟨_, _⟩, _⟩ ↦ rfl }

/-- The underlying `SimpleGraph.Sym2Graph (k + n)` of a `Sym2LabeledGraph σ n`. -/
@[expose] def Sym2LabeledGraph.toSym2Graph {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : SimpleGraph.Sym2Graph (k + n) :=
  ⟨G.edges, G.edges_valid⟩

@[simp]
lemma Sym2LabeledGraph.toSym2Graph_edges {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : G.toSym2Graph.edges = G.edges := rfl

/-- Interpret a `Sym2LabeledGraph σ n` as a semantic `Flag σ.toSimpleGraph (Fin (k + n))`. -/
@[expose] def Sym2LabeledGraph.toFlag {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : Flag σ.toSimpleGraph (Fin (k + n)) where
  graph := G.toSym2Graph.toSimpleGraph
  embed := G.type_embed
  map_adj_iff i j := by
    simp only [SimpleGraph.Sym2Graph.toSimpleGraph_adj, Sym2LabeledGraph.toSym2Graph_edges]
    exact G.map_adj_iff i j

lemma Sym2LabeledGraph.toFlag_def {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    G.toFlag = ⟨G.toSym2Graph.toSimpleGraph, G.type_embed, fun i j ↦ by
      simp only [SimpleGraph.Sym2Graph.toSimpleGraph_adj, Sym2LabeledGraph.toSym2Graph_edges]
      exact G.map_adj_iff i j⟩ := rfl

@[simp, grind =]
lemma Sym2LabeledGraph.toFlag_graph_adj {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) (u v : Fin (k + n)) :
    G.toFlag.graph.Adj u v ↔ s(u, v) ∈ G.edges :=
  G.toSym2Graph.toSimpleGraph_adj u v

@[simp]
lemma Sym2LabeledGraph.toFlag_embed {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : G.toFlag.embed = G.type_embed := rfl

/-- Computable adjacency decision procedure for `(G.toFlag).graph`. -/
instance Sym2LabeledGraph.instDecidableRelToFlagAdj {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : DecidableRel G.toFlag.graph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ G.edges) (G.toFlag_graph_adj u v).symm

/-- Reify a semantic `Flag σ.toSimpleGraph (Fin (k + n))` with decidable adjacency into a
`Sym2LabeledGraph σ n`. -/
@[expose] def Sym2LabeledGraph.ofFlag {k n : ℕ} {σ : Sym2FlagType k}
    (F : Flag σ.toSimpleGraph (Fin (k + n))) [DecidableRel F.graph.Adj] :
    Sym2LabeledGraph σ n where
  edges := F.graph.edgeFinset
  edges_valid _ he := F.graph.not_isDiag_of_mem_edgeFinset he
  type_embed := F.embed
  map_adj_iff i j := by
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact (F.map_adj_iff i j).trans (σ.toSimpleGraph_adj i j)

@[simp]
lemma Sym2LabeledGraph.toFlag_ofFlag {k n : ℕ} {σ : Sym2FlagType k}
    (F : Flag σ.toSimpleGraph (Fin (k + n))) [DecidableRel F.graph.Adj] :
    (Sym2LabeledGraph.ofFlag F).toFlag = F := by
  ext u v
  · simp [Sym2LabeledGraph.ofFlag, SimpleGraph.mem_edgeFinset]
  · rfl

@[simp]
lemma Sym2LabeledGraph.ofFlag_toFlag {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) [DecidableRel G.toFlag.graph.Adj] :
    Sym2LabeledGraph.ofFlag G.toFlag = G := by
  ext e
  · simp only [Sym2LabeledGraph.ofFlag, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | _ u v => simp [SimpleGraph.mem_edgeSet]
  · rfl

/-- Injectivity of `Sym2LabeledGraph.toFlag`. -/
theorem Sym2LabeledGraph.toFlag_injective {k n : ℕ} {σ : Sym2FlagType k} :
    Function.Injective (@Sym2LabeledGraph.toFlag k n σ) := by
  intro G₁ G₂ h
  refine Sym2LabeledGraph.ext (Finset.ext fun e ↦ ?_) (Function.Embedding.ext fun x ↦ ?_)
  · induction e using Sym2.ind with
    | _ u v => rw [← G₁.toFlag_graph_adj, ← G₂.toFlag_graph_adj, h]
  · exact DFunLike.congr_fun (congrArg Flag.embed h) x

/-- Two `Sym2LabeledGraph`s are isomorphic if there exists a `Flag.Iso` between their semantic
`Flag`s. -/
@[expose] def Sym2LabeledGraph.IsIso {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G₁ : Sym2LabeledGraph σ n₁) (G₂ : Sym2LabeledGraph σ n₂) : Prop :=
  Nonempty (Flag.Iso G₁.toFlag G₂.toFlag)

lemma Sym2LabeledGraph.isIso_def {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G₁ : Sym2LabeledGraph σ n₁) (G₂ : Sym2LabeledGraph σ n₂) :
    G₁.IsIso G₂ ↔ Nonempty (Flag.Iso G₁.toFlag G₂.toFlag) := Iff.rfl

@[simp, grind =]
lemma Sym2LabeledGraph.isIso_iff_toFlag_isIso {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G₁ : Sym2LabeledGraph σ n₁) (G₂ : Sym2LabeledGraph σ n₂) :
    G₁.IsIso G₂ ↔ G₁.toFlag.IsIso G₂.toFlag := Iff.rfl

lemma Sym2LabeledGraph.IsIso.refl {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : G.IsIso G :=
  Flag.IsIso.refl G.toFlag

lemma Sym2LabeledGraph.IsIso.symm {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    {G₁ : Sym2LabeledGraph σ n₁} {G₂ : Sym2LabeledGraph σ n₂} (h : G₁.IsIso G₂) :
    G₂.IsIso G₁ :=
  Flag.IsIso.symm h

lemma Sym2LabeledGraph.IsIso.trans {k n₁ n₂ n₃ : ℕ} {σ : Sym2FlagType k}
    {G₁ : Sym2LabeledGraph σ n₁} {G₂ : Sym2LabeledGraph σ n₂} {G₃ : Sym2LabeledGraph σ n₃}
    (h₁ : G₁.IsIso G₂) (h₂ : G₂.IsIso G₃) : G₁.IsIso G₃ :=
  Flag.IsIso.trans h₁ h₂

/-- Computable finite set of all bijections `Fin m₁ ≃ Fin m₂`, constructed directly from
`permsOfFinset` when `m₁ = m₂` (and empty otherwise). -/
@[expose] def finEquivFinset (m₁ m₂ : ℕ) : Finset (Fin m₁ ≃ Fin m₂) :=
  if h : m₁ = m₂ then
    (permsOfFinset (Finset.univ : Finset (Fin m₁))).image fun p ↦ p.trans (finCongr h)
  else ∅

@[simp]
lemma mem_finEquivFinset {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) :
    e ∈ finEquivFinset m₁ m₂ := by
  have h : m₁ = m₂ := by simpa using Fintype.card_congr e
  simp only [finEquivFinset, h, ↓reduceDIte, Finset.mem_image]
  refine ⟨e.trans (finCongr h).symm, ?_, by ext x; simp⟩
  rw [mem_perms_of_finset_iff]
  intro x _; exact Finset.mem_univ x

lemma Sym2LabeledGraph.isIso_iff_exists_equiv {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G₁ : Sym2LabeledGraph σ n₁) (G₂ : Sym2LabeledGraph σ n₂) :
    G₁.IsIso G₂ ↔ ∃ e ∈ finEquivFinset (k + n₁) (k + n₂),
      (∀ i : Fin k, e (G₁.type_embed i) = G₂.type_embed i) ∧
        (∀ u v : Fin (k + n₁), s(e u, e v) ∈ G₂.edges ↔ s(u, v) ∈ G₁.edges) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toIso.toEquiv, mem_finEquivFinset _, φ.map_embed, fun u v ↦ ?_⟩
    rw [← G₂.toFlag_graph_adj, ← G₁.toFlag_graph_adj]
    exact φ.toIso.map_rel_iff
  · rintro ⟨e, _, hemb, hadj⟩
    refine ⟨⟨{ toEquiv := e, map_rel_iff' := fun {u v} ↦ ?_ }, hemb⟩⟩
    rw [G₂.toFlag_graph_adj, G₁.toFlag_graph_adj]
    exact hadj u v

/-- Explicit computable decision procedure for `Sym2LabeledGraph.IsIso`, enumerating bijections
`Fin (k + n₁) ≃ Fin (k + n₂)` without `Classical.dec` so `decide` reduces in the Lean kernel. -/
instance instDecidableSym2LabeledGraphIsIso {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G₁ : Sym2LabeledGraph σ n₁) (G₂ : Sym2LabeledGraph σ n₂) :
    Decidable (G₁.IsIso G₂) :=
  decidable_of_iff
    (∃ e ∈ finEquivFinset (k + n₁) (k + n₂),
      (∀ i : Fin k, e (G₁.type_embed i) = G₂.type_embed i) ∧
        (∀ u v : Fin (k + n₁), s(e u, e v) ∈ G₂.edges ↔ s(u, v) ∈ G₁.edges))
    (G₁.isIso_iff_exists_equiv G₂).symm

/-- The isomorphism equivalence relation on `Sym2LabeledGraph σ n`. -/
@[expose] def Sym2LabeledGraph.isoSetoid {k : ℕ} (σ : Sym2FlagType k) (n : ℕ) :
    Setoid (Sym2LabeledGraph σ n) where
  r := Sym2LabeledGraph.IsIso
  iseqv := ⟨Sym2LabeledGraph.IsIso.refl, Sym2LabeledGraph.IsIso.symm,
    Sym2LabeledGraph.IsIso.trans⟩

/-- Isomorphism classes of computable `σ`-flags with `n` unlabeled vertices. -/
@[expose] def Sym2Flag {k : ℕ} (σ : Sym2FlagType k) (n : ℕ) : Type :=
  Quotient (Sym2LabeledGraph.isoSetoid σ n)

namespace Sym2Flag

variable {k n n₁ n₂ n₃ : ℕ} {σ : Sym2FlagType k}

/-- Quotient class constructor for `Sym2Flag σ n`. -/
@[expose] def mk (G : Sym2LabeledGraph σ n) : Sym2Flag σ n :=
  Quotient.mk (Sym2LabeledGraph.isoSetoid σ n) G

@[elab_as_elim]
lemma ind {motive : Sym2Flag σ n → Prop}
    (h : ∀ G : Sym2LabeledGraph σ n, motive (mk G)) (x : Sym2Flag σ n) : motive x :=
  Quotient.ind h x

@[elab_as_elim]
lemma ind₂ {motive : Sym2Flag σ n₁ → Sym2Flag σ n₂ → Prop}
    (h : ∀ G₁ G₂, motive (mk G₁) (mk G₂)) (x : Sym2Flag σ n₁) (y : Sym2Flag σ n₂) :
    motive x y :=
  Quotient.inductionOn₂ x y h

@[elab_as_elim]
lemma ind₃ {motive : Sym2Flag σ n₁ → Sym2Flag σ n₂ → Sym2Flag σ n₃ → Prop}
    (h : ∀ G₁ G₂ G₃, motive (mk G₁) (mk G₂) (mk G₃))
    (x : Sym2Flag σ n₁) (y : Sym2Flag σ n₂) (z : Sym2Flag σ n₃) :
    motive x y z :=
  Quotient.inductionOn₃ x y z h

lemma sound {G₁ G₂ : Sym2LabeledGraph σ n} (h : G₁.IsIso G₂) : mk G₁ = mk G₂ :=
  Quotient.sound h

lemma exact {G₁ G₂ : Sym2LabeledGraph σ n} (h : mk G₁ = mk G₂) : G₁.IsIso G₂ :=
  Quotient.exact h

@[simp]
lemma mk_eq_mk_iff {G₁ G₂ : Sym2LabeledGraph σ n} : mk G₁ = mk G₂ ↔ G₁.IsIso G₂ :=
  ⟨exact, sound⟩

/-- Lift a function invariant under `Sym2LabeledGraph.IsIso` to `Sym2Flag σ n`. -/
@[expose] def lift {α : Sort*} (f : Sym2LabeledGraph σ n → α)
    (hf : ∀ G₁ G₂, G₁.IsIso G₂ → f G₁ = f G₂) : Sym2Flag σ n → α :=
  Quotient.lift f hf

@[simp]
lemma lift_mk {α : Sort*} (f : Sym2LabeledGraph σ n → α)
    (hf : ∀ G₁ G₂, G₁.IsIso G₂ → f G₁ = f G₂) (G : Sym2LabeledGraph σ n) :
    lift f hf (mk G) = f G := rfl

/-- Computable equality decision procedure on `Sym2Flag σ n`. -/
instance instDecidableEq : DecidableEq (Sym2Flag σ n) :=
  @Quotient.decidableEq (Sym2LabeledGraph σ n) (Sym2LabeledGraph.isoSetoid σ n)
    (fun G₁ G₂ ↦ instDecidableSym2LabeledGraphIsIso G₁ G₂)

/-- Computable finite enumeration of `Sym2Flag σ n`. -/
instance instFintype : Fintype (Sym2Flag σ n) where
  elems := Finset.univ.image mk
  complete := Quotient.ind fun G ↦ Finset.mem_image.mpr ⟨G, Finset.mem_univ G, rfl⟩

/-- Canonical map sending a computable isomorphism class `Sym2Flag σ n` to the semantic
isomorphism class `FlagClass σ.toSimpleGraph n`. -/
@[expose] def toFlagClass : Sym2Flag σ n → FlagClass σ.toSimpleGraph n :=
  lift (fun G ↦ FlagClass.mk G.toFlag) (fun _ _ h ↦ FlagClass.sound h)

@[simp]
lemma toFlagClass_mk (G : Sym2LabeledGraph σ n) :
    (mk G).toFlagClass = FlagClass.mk G.toFlag := rfl

/-- Injectivity of `Sym2Flag.toFlagClass`. -/
theorem toFlagClass_injective : Function.Injective (@toFlagClass k n σ) := by
  refine ind₂ fun G₁ G₂ h ↦ ?_
  rw [toFlagClass_mk, toFlagClass_mk, FlagClass.mk_eq_mk_iff] at h
  exact sound h

/-- Surjectivity of `Sym2Flag.toFlagClass`. -/
theorem toFlagClass_surjective : Function.Surjective (@toFlagClass k n σ) := by
  refine FlagClass.ind fun F ↦ ?_
  classical
  refine ⟨mk (Sym2LabeledGraph.ofFlag F), ?_⟩
  rw [toFlagClass_mk, Sym2LabeledGraph.toFlag_ofFlag]

/-- Canonical bijection between computable `Sym2Flag σ n` classes and semantic
`FlagClass σ.toSimpleGraph n` classes. -/
noncomputable def toFlagClassEquiv : Sym2Flag σ n ≃ FlagClass σ.toSimpleGraph n :=
  Equiv.ofBijective toFlagClass ⟨toFlagClass_injective, toFlagClass_surjective⟩

@[simp]
lemma toFlagClassEquiv_apply (F : Sym2Flag σ n) :
    F.toFlagClassEquiv = F.toFlagClass := by
  unfold toFlagClassEquiv
  exact Equiv.ofBijective_apply _ _ F

@[simp]
lemma toFlagClass_toFlagClassEquiv_symm (F : FlagClass σ.toSimpleGraph n) :
    (toFlagClassEquiv.symm F).toFlagClass = F :=
  toFlagClassEquiv.apply_symm_apply F

end Sym2Flag

/-! ### 3. Computable subflag, pair, and unlabeling evaluators and adequacy theorems -/

/-- The computable finite set of unlabeled vertices of a `Sym2LabeledGraph σ n`. -/
@[expose] def Sym2LabeledGraph.unlabeled {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : Finset (Fin (k + n)) :=
  Finset.univ \ Finset.univ.image G.type_embed

@[simp]
lemma Sym2LabeledGraph.mem_unlabeled_iff {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) {v : Fin (k + n)} :
    v ∈ G.unlabeled ↔ v ∉ Set.range G.type_embed := by
  simp [Sym2LabeledGraph.unlabeled]

lemma Sym2LabeledGraph.unlabeled_eq_toFlag_unlabeled {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : G.unlabeled = G.toFlag.unlabeled := by
  ext v; simp

@[simp]
lemma Sym2LabeledGraph.card_unlabeled {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : G.unlabeled.card = n := by
  rw [G.unlabeled_eq_toFlag_unlabeled, G.toFlag.card_unlabeled_fin]

/-- Kernel-exposed ordered enumeration list of a `Finset (Fin m)` via `List.finRange`. -/
@[expose] def finsetEnumList {m : ℕ} (W : Finset (Fin m)) : List (Fin m) :=
  (List.finRange m).filter (· ∈ W)

@[simp]
lemma mem_finsetEnumList {m : ℕ} (W : Finset (Fin m)) (x : Fin m) :
    x ∈ finsetEnumList W ↔ x ∈ W := by
  simp [finsetEnumList]

lemma nodup_finsetEnumList {m : ℕ} (W : Finset (Fin m)) :
    (finsetEnumList W).Nodup :=
  (List.nodup_finRange m).filter _

@[simp]
lemma length_finsetEnumList {m : ℕ} (W : Finset (Fin m)) :
    (finsetEnumList W).length = W.card := by
  have hto : (finsetEnumList W).toFinset = W := by ext x; simp
  rw [← List.toFinset_card_of_nodup (nodup_finsetEnumList W), hto]

/-- Kernel-exposed embedding `Fin n ↪ Fin m` enumerating a `Finset (Fin m)` of cardinality `n`. -/
@[expose] def finsetEnumEmb {m n : ℕ} (W : Finset (Fin m)) (hcard : W.card = n) :
    Fin n ↪ Fin m where
  toFun j := (finsetEnumList W)[j.val]'(by rw [length_finsetEnumList, hcard]; exact j.isLt)
  inj' j₁ j₂ h := Fin.ext ((nodup_finsetEnumList W).getElem_inj_iff.mp h)

@[simp]
lemma finsetEnumEmb_mem {m n : ℕ} (W : Finset (Fin m)) (hcard : W.card = n) (j : Fin n) :
    finsetEnumEmb W hcard j ∈ W :=
  (mem_finsetEnumList W _).mp (List.getElem_mem _)

private noncomputable def finsetEnumEquiv {m n : ℕ} (W : Finset (Fin m)) (hcard : W.card = n) :
    Fin n ≃ ↥W :=
  Equiv.ofBijective
    (fun j ↦ ⟨finsetEnumEmb W hcard j, finsetEnumEmb_mem W hcard j⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (finsetEnumEmb W hcard).injective (congrArg Subtype.val h), by simp [hcard]⟩)

@[simp]
private lemma coe_finsetEnumEquiv_apply {m n : ℕ} (W : Finset (Fin m)) (hcard : W.card = n)
    (j : Fin n) :
    ((finsetEnumEquiv W hcard j) : Fin m) = finsetEnumEmb W hcard j := by
  unfold finsetEnumEquiv
  rw [Equiv.ofBijective_apply]

/-- Computable vertex embedding `Fin (k + n₁) ↪ Fin (k + n₂)` combining `G.type_embed` on the
first `k` coordinates with `finsetEnumEmb W hcard` on the remaining `n₁` coordinates. -/
@[expose] def Sym2LabeledGraph.induceVertEmb {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) :
    Fin (k + n₁) ↪ Fin (k + n₂) where
  toFun x :=
    if hx : x.val < k then
      G.type_embed ⟨x.val, hx⟩
    else
      finsetEnumEmb W hcard ⟨x.val - k, by omega⟩
  inj' x y hxy := by
    by_cases hx : x.val < k <;> by_cases hy : y.val < k
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hval := congrArg (fun z : Fin k ↦ z.val) (G.type_embed.injective hxy)
      exact Fin.ext hval
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : finsetEnumEmb W hcard ⟨y.val - k, by omega⟩ ∈ G.unlabeled :=
        hW (finsetEnumEmb_mem W hcard _)
      exact False.elim ((G.mem_unlabeled_iff.mp hmem) ⟨⟨x.val, hx⟩, hxy⟩)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hmem : finsetEnumEmb W hcard ⟨x.val - k, by omega⟩ ∈ G.unlabeled :=
        hW (finsetEnumEmb_mem W hcard _)
      exact False.elim ((G.mem_unlabeled_iff.mp hmem) ⟨⟨y.val, hy⟩, hxy.symm⟩)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hsub := congrArg (fun z : Fin n₁ ↦ z.val) ((finsetEnumEmb W hcard).injective hxy)
      dsimp only at hsub
      exact Fin.ext (by omega)

@[simp]
lemma Sym2LabeledGraph.induceVertEmb_apply {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) (x : Fin (k + n₁)) :
    G.induceVertEmb W hW hcard x =
      if hx : x.val < k then
        G.type_embed ⟨x.val, hx⟩
      else
        finsetEnumEmb W hcard ⟨x.val - k, by omega⟩ := rfl

lemma Sym2LabeledGraph.induceVertEmb_castAdd {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) (i : Fin k) :
    G.induceVertEmb W hW hcard (Fin.castAdd n₁ i) = G.type_embed i := by
  rw [Sym2LabeledGraph.induceVertEmb_apply]
  simp [i.isLt]

/-- Computable induced `Sym2LabeledGraph σ n₁` of `G` on an `n₁`-element subset `W` of
`G.unlabeled`. -/
@[expose] def Sym2LabeledGraph.induce {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) :
    Sym2LabeledGraph σ n₁ where
  edges := (Finset.univ : Finset (Sym2 (Fin (k + n₁)))).filter fun e ↦
    e.map (G.induceVertEmb W hW hcard) ∈ G.edges
  edges_valid e he := by
    intro hdiag
    rcases Finset.mem_filter.mp he with ⟨_, hmem⟩
    refine G.edges_valid _ hmem ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u = v := Sym2.mk_isDiag_iff.mp hdiag
      subst huv
      exact Sym2.mk_isDiag_iff.mpr rfl
  type_embed := Fin.castAddEmb n₁
  map_adj_iff i j := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_castAddEmb]
    change s(G.induceVertEmb W hW hcard (Fin.castAdd n₁ i),
        G.induceVertEmb W hW hcard (Fin.castAdd n₁ j)) ∈ G.edges ↔ s(i, j) ∈ σ.edges
    rw [G.induceVertEmb_castAdd W hW hcard i, G.induceVertEmb_castAdd W hW hcard j]
    exact G.map_adj_iff i j

@[simp]
lemma Sym2LabeledGraph.mem_induce_edges {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) (u v : Fin (k + n₁)) :
    s(u, v) ∈ (G.induce W hW hcard).edges ↔
      s(G.induceVertEmb W hW hcard u, G.induceVertEmb W hW hcard v) ∈ G.edges := by
  simp only [Sym2LabeledGraph.induce, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

@[simp]
lemma Sym2LabeledGraph.induce_type_embed {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) :
    (G.induce W hW hcard).type_embed = Fin.castAddEmb n₁ := rfl

private def finSplitEquiv (k n : ℕ) : Fin (k + n) ≃ Fin k ⊕ Fin n where
  toFun x := if hx : x.val < k then Sum.inl ⟨x.val, hx⟩ else Sum.inr ⟨x.val - k, by omega⟩
  invFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr j => ⟨k + j.val, by omega⟩
  left_inv x := by
    by_cases hx : x.val < k
    · simp [hx]
    · simp only [hx, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  right_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr j => by
      have hnot : ¬ (k + j.val < k) := by omega
      simp [hnot]

/-- Canonical `Flag.Iso` between `(G.induce W hW hcard).toFlag` and the semantic induced subflag
`G.toFlag.induce W _`. -/
noncomputable def Sym2LabeledGraph.induceToFlagIso {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n₂) (W : Finset (Fin (k + n₂)))
    (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) :
    Flag.Iso (G.induce W hW hcard).toFlag
      (G.toFlag.induce W
        (G.toFlag.subset_unlabeled_iff.mp (G.unlabeled_eq_toFlag_unlabeled ▸ hW))) where
  toIso :=
    { toEquiv := (finSplitEquiv k n₁).trans
        (Equiv.sumCongr (Equiv.refl (Fin k)) (finsetEnumEquiv W hcard))
      map_rel_iff' := fun {u v} ↦ by
        have hval : ∀ x : Fin (k + n₁),
            Sum.elim G.toFlag.embed Subtype.val
              (((finSplitEquiv k n₁).trans
                (Equiv.sumCongr (Equiv.refl (Fin k)) (finsetEnumEquiv W hcard))) x) =
              G.induceVertEmb W hW hcard x := fun x ↦ by
          rw [Sym2LabeledGraph.induceVertEmb_apply, Equiv.trans_apply]
          unfold finSplitEquiv
          by_cases hx : x.val < k <;> simp [hx]
        rw [Flag.induce_adj_iff, hval u, hval v, G.toFlag_graph_adj,
          Sym2LabeledGraph.toFlag_graph_adj, Sym2LabeledGraph.mem_induce_edges] }
  map_embed i := by
    rw [Flag.induce_embed]
    change Equiv.sumCongr (Equiv.refl (Fin k)) (finsetEnumEquiv W hcard)
      (finSplitEquiv k n₁ (Fin.castAdd n₁ i)) = Sum.inl i
    unfold finSplitEquiv
    simp [i.isLt]

lemma Sym2LabeledGraph.subset_unlabeled_of_matches_toFlag {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂)
    {W : Finset (Fin (k + n₂))} (hm : F.toFlag.Matches G.toFlag W) :
    W ⊆ G.unlabeled := by
  rw [Flag.matches_def] at hm
  rcases hm with ⟨hdisj, _⟩
  rw [G.unlabeled_eq_toFlag_unlabeled]
  exact G.toFlag.subset_unlabeled_iff.mpr hdisj

lemma Sym2LabeledGraph.card_eq_of_matches_toFlag {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂)
    {W : Finset (Fin (k + n₂))} (hm : F.toFlag.Matches G.toFlag W) :
    W.card = n₁ := by
  rw [Flag.matches_def] at hm
  rcases hm with ⟨_, hiso⟩
  have hcard := hiso.card_eq
  simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe] at hcard
  omega

lemma Sym2LabeledGraph.matches_toFlag_iff_isIso_induce {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂)
    {W : Finset (Fin (k + n₂))} (hW : W ⊆ G.unlabeled) (hcard : W.card = n₁) :
    F.toFlag.Matches G.toFlag W ↔ F.IsIso (G.induce W hW hcard) := by
  have hW' : W ⊆ G.toFlag.unlabeled := G.unlabeled_eq_toFlag_unlabeled ▸ hW
  rw [F.toFlag.matches_iff_of_subset hW', Sym2LabeledGraph.isIso_iff_toFlag_isIso]
  exact ⟨fun h ↦ h.trans ⟨(G.induceToFlagIso W hW hcard).symm⟩,
    fun h ↦ h.trans ⟨G.induceToFlagIso W hW hcard⟩⟩

/-- Computable decision procedure for subflag matching `F.toFlag.Matches G.toFlag W`. -/
instance instDecidableMatchesToFlag {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂)
    (W : Finset (Fin (k + n₂))) :
    Decidable (F.toFlag.Matches G.toFlag W) :=
  if hW : W ⊆ G.unlabeled then
    if hcard : W.card = n₁ then
      decidable_of_iff (F.IsIso (G.induce W hW hcard))
        (F.matches_toFlag_iff_isIso_induce G hW hcard).symm
    else
      isFalse fun hm ↦ hcard (F.card_eq_of_matches_toFlag G hm)
  else
    isFalse fun hm ↦ hW (F.subset_unlabeled_of_matches_toFlag G hm)

/-- Computable count of `n₁`-element subsets `W ⊆ G.unlabeled` where `F.toFlag.Matches G.toFlag W`.
Evaluates directly in the Lean kernel via `decide`. -/
@[expose] def sym2SubflagCount {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) : ℕ :=
  ((G.unlabeled.powersetCard n₁).filter (F.toFlag.Matches G.toFlag)).card

lemma sym2SubflagCount_def {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    sym2SubflagCount F G =
      ((G.unlabeled.powersetCard n₁).filter (F.toFlag.Matches G.toFlag)).card := rfl

/-- Exact rational subflag density `P(F, G) ∈ ℚ` on `Sym2LabeledGraph`. -/
@[expose] def sym2SubflagDensity {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) : ℚ :=
  (sym2SubflagCount F G : ℚ) / (n₂.choose n₁ : ℚ)

lemma sym2SubflagDensity_def {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    sym2SubflagDensity F G = (sym2SubflagCount F G : ℚ) / (n₂.choose n₁ : ℚ) := rfl

lemma sym2SubflagDensity_eq_mkRat {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    sym2SubflagDensity F G = mkRat (sym2SubflagCount F G) (n₂.choose n₁) := by
  rw [Rat.mkRat_eq_div, Int.cast_natCast, sym2SubflagDensity_def]

/-- Adequacy of `sym2SubflagCount` against `FlagAlgebra.subflagCount`. -/
theorem subflagCount_toFlag_eq {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    subflagCount F.toFlag G.toFlag = sym2SubflagCount F G := by
  classical
  rw [subflagCount_def, sym2SubflagCount_def, G.unlabeled_eq_toFlag_unlabeled]
  simp only [Fintype.card_fin, add_tsub_cancel_left]
  congr 1
  ext W
  simp

/-- Adequacy of `sym2SubflagDensity`: casting the computable rational subflag density to `ℝ`
equals `FlagAlgebra.subflagDensity F.toFlag G.toFlag`. -/
theorem subflagDensity_toFlag_eq {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    subflagDensity F.toFlag G.toFlag = (sym2SubflagDensity F G : ℝ) := by
  classical
  rw [subflagDensity_def, sym2SubflagDensity_def, ← subflagCount_toFlag_eq, subflagCount_def]
  simp only [Fintype.card_fin, add_tsub_cancel_left, Rat.cast_div, Rat.cast_natCast]
  congr 2
  congr 1
  ext W
  simp only [Finset.mem_filter, Flag.matches_def]

lemma sym2SubflagCount_congr {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    {F₁ F₂ : Sym2LabeledGraph σ n₁} {G₁ G₂ : Sym2LabeledGraph σ n₂}
    (hF : F₁.IsIso F₂) (hG : G₁.IsIso G₂) :
    sym2SubflagCount F₁ G₁ = sym2SubflagCount F₂ G₂ := by
  rw [← subflagCount_toFlag_eq, ← subflagCount_toFlag_eq]
  exact subflagCount_congr hF hG

lemma sym2SubflagDensity_congr {k n₁ n₂ : ℕ} {σ : Sym2FlagType k}
    {F₁ F₂ : Sym2LabeledGraph σ n₁} {G₁ G₂ : Sym2LabeledGraph σ n₂}
    (hF : F₁.IsIso F₂) (hG : G₁.IsIso G₂) :
    sym2SubflagDensity F₁ G₁ = sym2SubflagDensity F₂ G₂ := by
  apply Rat.cast_injective (α := ℝ)
  rw [← subflagDensity_toFlag_eq, ← subflagDensity_toFlag_eq]
  exact subflagDensity_congr hF hG

/-- Computable count of ordered disjoint pairs `(W₁, W₂)` of subsets of `G.unlabeled` of sizes
`n₁` and `n₂` inducing `F₁` and `F₂`. -/
@[expose] def sym2PairCount {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) : ℕ :=
  ((((G.unlabeled.powersetCard n₁) ×ˢ (G.unlabeled.powersetCard n₂)).filter
    (fun p ↦ Disjoint p.1 p.2)).filter
    (fun p ↦ F₁.toFlag.Matches G.toFlag p.1 ∧ F₂.toFlag.Matches G.toFlag p.2)).card

lemma sym2PairCount_def {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    sym2PairCount F₁ F₂ G =
      ((((G.unlabeled.powersetCard n₁) ×ˢ (G.unlabeled.powersetCard n₂)).filter
        (fun p ↦ Disjoint p.1 p.2)).filter
        (fun p ↦ F₁.toFlag.Matches G.toFlag p.1 ∧ F₂.toFlag.Matches G.toFlag p.2)).card := rfl

/-- Exact rational pair density `P(F₁, F₂; G) ∈ ℚ` on `Sym2LabeledGraph`. -/
@[expose] def sym2PairDensity {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) : ℚ :=
  (sym2PairCount F₁ F₂ G : ℚ) /
    ((m.choose n₁ : ℚ) * ((m - n₁).choose n₂ : ℚ))

lemma sym2PairDensity_def {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    sym2PairDensity F₁ F₂ G =
      (sym2PairCount F₁ F₂ G : ℚ) /
        ((m.choose n₁ : ℚ) * ((m - n₁).choose n₂ : ℚ)) := rfl

lemma sym2PairDensity_eq_mkRat {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    sym2PairDensity F₁ F₂ G =
      mkRat (sym2PairCount F₁ F₂ G) (m.choose n₁ * (m - n₁).choose n₂) := by
  rw [Rat.mkRat_eq_div, Int.cast_natCast, Nat.cast_mul, sym2PairDensity_def]

/-- Adequacy of `sym2PairCount` against `FlagAlgebra.pairCount`. -/
theorem pairCount_toFlag_eq {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    pairCount F₁.toFlag F₂.toFlag G.toFlag = sym2PairCount F₁ F₂ G := by
  classical
  rw [pairCount_def, sym2PairCount_def]
  simp only [Fintype.card_fin, add_tsub_cancel_left]
  congr 1
  ext ⟨W₁, W₂⟩
  simp [mem_disjointPairs, Finset.mem_powersetCard, G.unlabeled_eq_toFlag_unlabeled, and_assoc]

/-- Adequacy of `sym2PairDensity`: casting the computable rational pair density to `ℝ` equals
`FlagAlgebra.pairDensity F₁.toFlag F₂.toFlag G.toFlag`. -/
theorem pairDensity_toFlag_eq {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    pairDensity F₁.toFlag F₂.toFlag G.toFlag = (sym2PairDensity F₁ F₂ G : ℝ) := by
  rw [pairDensity_def, pairCount_toFlag_eq, sym2PairDensity_def]
  simp [Fintype.card_fin]

lemma sym2PairDensity_congr {k n₁ n₂ m : ℕ} {σ : Sym2FlagType k}
    {F₁ F₁' : Sym2LabeledGraph σ n₁} {F₂ F₂' : Sym2LabeledGraph σ n₂}
    {G G' : Sym2LabeledGraph σ m}
    (h₁ : F₁.IsIso F₁') (h₂ : F₂.IsIso F₂') (hG : G.IsIso G') :
    sym2PairDensity F₁ F₂ G = sym2PairDensity F₁' F₂' G' := by
  apply Rat.cast_injective (α := ℝ)
  rw [← pairDensity_toFlag_eq, ← pairDensity_toFlag_eq]
  exact pairDensity_congr h₁ h₂ hG

/-- Computable finite set of all injective maps `Fin k ↪ Fin m`, avoiding the noncomputable
`Function.Embedding.fintype` instance. -/
@[expose] def finEmbeddings (k m : ℕ) : Finset (Fin k ↪ Fin m) :=
  ((Finset.univ : Finset {f : Fin k → Fin m // Function.Injective f})).map
    ⟨fun f ↦ ⟨f.1, f.2⟩, fun _ _ h ↦ Subtype.ext (funext fun x ↦ DFunLike.congr_fun h x)⟩

@[simp]
lemma mem_finEmbeddings {k m : ℕ} (ι : Fin k ↪ Fin m) :
    ι ∈ finEmbeddings k m := by
  rw [finEmbeddings, Finset.mem_map]
  exact ⟨⟨ι, ι.injective⟩, Finset.mem_univ _, by ext x; rfl⟩

/-- Computable unlabeling count: the number of embeddings `ι : Fin k ↪ Fin (k + n)` inducing `σ`
in `G.edges` such that `(G, ι)` is isomorphic to `G`. -/
@[expose] def sym2UnlabelCount {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : ℕ :=
  ((finEmbeddings k (k + n)).filter fun ι ↦
    ∃ h : ∀ i j : Fin k, s(ι i, ι j) ∈ G.edges ↔ s(i, j) ∈ σ.edges,
      (Sym2LabeledGraph.mk G.edges G.edges_valid ι h).IsIso G).card

lemma sym2UnlabelCount_def {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    sym2UnlabelCount G =
      ((finEmbeddings k (k + n)).filter fun ι ↦
        ∃ h : ∀ i j : Fin k, s(ι i, ι j) ∈ G.edges ↔ s(i, j) ∈ σ.edges,
          (Sym2LabeledGraph.mk G.edges G.edges_valid ι h).IsIso G).card := rfl

/-- Exact rational unlabeling probability `q_σ(G) ∈ ℚ` on `Sym2LabeledGraph`. -/
@[expose] def sym2UnlabelProb {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) : ℚ :=
  (sym2UnlabelCount G : ℚ) / ((k + n).descFactorial k : ℚ)

lemma sym2UnlabelProb_def {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    sym2UnlabelProb G = (sym2UnlabelCount G : ℚ) / ((k + n).descFactorial k : ℚ) := rfl

lemma sym2UnlabelProb_eq_mkRat {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    sym2UnlabelProb G = mkRat (sym2UnlabelCount G) ((k + n).descFactorial k) := by
  rw [Rat.mkRat_eq_div, Int.cast_natCast, sym2UnlabelProb_def]

/-- Adequacy of `sym2UnlabelCount` against `FlagAlgebra.unlabelCount`. -/
theorem unlabelCount_toFlag_eq {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    unlabelCount G.toFlag = sym2UnlabelCount G := by
  classical
  rw [unlabelCount_def, sym2UnlabelCount_def]
  congr 1
  ext ι
  simp only [Finset.mem_filter, Finset.mem_univ, mem_finEmbeddings, true_and]
  have hiff : Flag.IsTypeEmbed σ.toSimpleGraph G.toFlag.graph ι ↔
      ∀ i j : Fin k, s(ι i, ι j) ∈ G.edges ↔ s(i, j) ∈ σ.edges := by
    change (∀ i j : Fin k, G.toFlag.graph.Adj (ι i) (ι j) ↔ σ.toSimpleGraph.Adj i j) ↔ _
    simp
  constructor
  · rintro ⟨hT, hiso⟩
    exact ⟨hiff.mp hT, hiso⟩
  · rintro ⟨hE, hiso⟩
    exact ⟨hiff.mpr hE, hiso⟩

/-- Adequacy of `sym2UnlabelProb`: casting the computable rational unlabeling probability to `ℝ`
equals `FlagAlgebra.unlabelProb G.toFlag`. -/
theorem unlabelProb_toFlag_eq {k n : ℕ} {σ : Sym2FlagType k}
    (G : Sym2LabeledGraph σ n) :
    unlabelProb G.toFlag = (sym2UnlabelProb G : ℝ) := by
  rw [unlabelProb_def, unlabelCount_toFlag_eq, sym2UnlabelProb_def]
  simp

lemma sym2UnlabelProb_congr {k n : ℕ} {σ : Sym2FlagType k}
    {G₁ G₂ : Sym2LabeledGraph σ n} (h : G₁.IsIso G₂) :
    sym2UnlabelProb G₁ = sym2UnlabelProb G₂ := by
  apply Rat.cast_injective (α := ℝ)
  rw [← unlabelProb_toFlag_eq, ← unlabelProb_toFlag_eq]
  exact unlabelProb_congr h

namespace Sym2Flag

variable {k n n₁ n₂ m : ℕ} {σ : Sym2FlagType k}

/-- Computable rational subflag density descended to `Sym2Flag` isomorphism classes. -/
@[expose] def density (F : Sym2Flag σ n₁) (G : Sym2Flag σ n₂) : ℚ :=
  F.lift
    (fun f ↦ G.lift (fun g ↦ sym2SubflagDensity f g)
      (fun _ _ hG ↦ sym2SubflagDensity_congr (Sym2LabeledGraph.IsIso.refl f) hG))
    (fun _ _ hF ↦ ind (fun g ↦ sym2SubflagDensity_congr hF (Sym2LabeledGraph.IsIso.refl g)) G)

@[simp]
lemma density_mk (F : Sym2LabeledGraph σ n₁) (G : Sym2LabeledGraph σ n₂) :
    (mk F).density (mk G) = sym2SubflagDensity F G := rfl

/-- Adequacy of `Sym2Flag.density` against `FlagClass.density`. -/
@[simp]
theorem density_toFlagClass_eq (F : Sym2Flag σ n₁) (G : Sym2Flag σ n₂) :
    F.toFlagClass.density G.toFlagClass = (F.density G : ℝ) := by
  refine ind₂ (fun f g ↦ ?_) F G
  rw [toFlagClass_mk, toFlagClass_mk, FlagClass.density_mk, density_mk]
  exact subflagDensity_toFlag_eq f g

/-- Computable rational pair density descended to `Sym2Flag` isomorphism classes. -/
@[expose] def pairDensity (F₁ : Sym2Flag σ n₁) (F₂ : Sym2Flag σ n₂) (G : Sym2Flag σ m) : ℚ :=
  F₁.lift
    (fun f₁ ↦ F₂.lift
      (fun f₂ ↦ G.lift (fun g ↦ sym2PairDensity f₁ f₂ g)
        (fun _ _ hG ↦ sym2PairDensity_congr
          (Sym2LabeledGraph.IsIso.refl f₁) (Sym2LabeledGraph.IsIso.refl f₂) hG))
      (fun _ _ h₂ ↦ ind (fun g ↦ sym2PairDensity_congr
        (Sym2LabeledGraph.IsIso.refl f₁) h₂ (Sym2LabeledGraph.IsIso.refl g)) G))
    (fun _ _ h₁ ↦ ind₂ (fun f₂ g ↦ sym2PairDensity_congr
      h₁ (Sym2LabeledGraph.IsIso.refl f₂) (Sym2LabeledGraph.IsIso.refl g)) F₂ G)

@[simp]
lemma pairDensity_mk (F₁ : Sym2LabeledGraph σ n₁) (F₂ : Sym2LabeledGraph σ n₂)
    (G : Sym2LabeledGraph σ m) :
    (mk F₁).pairDensity (mk F₂) (mk G) = sym2PairDensity F₁ F₂ G := rfl

/-- Adequacy of `Sym2Flag.pairDensity` against `FlagClass.pairDensity`. -/
@[simp]
theorem pairDensity_toFlagClass_eq (F₁ : Sym2Flag σ n₁) (F₂ : Sym2Flag σ n₂)
    (G : Sym2Flag σ m) :
    F₁.toFlagClass.pairDensity F₂.toFlagClass G.toFlagClass = (F₁.pairDensity F₂ G : ℝ) := by
  refine ind₃ (fun f₁ f₂ g ↦ ?_) F₁ F₂ G
  rw [toFlagClass_mk, toFlagClass_mk, toFlagClass_mk, FlagClass.pairDensity_mk, pairDensity_mk]
  exact pairDensity_toFlag_eq f₁ f₂ g

/-- Computable rational unlabeling probability descended to `Sym2Flag` isomorphism classes. -/
@[expose] def unlabelProb (G : Sym2Flag σ n) : ℚ :=
  G.lift sym2UnlabelProb (fun _ _ h ↦ sym2UnlabelProb_congr h)

@[simp]
lemma unlabelProb_mk (G : Sym2LabeledGraph σ n) :
    (mk G).unlabelProb = sym2UnlabelProb G := rfl

/-- Adequacy of `Sym2Flag.unlabelProb` against `FlagClass.unlabelProb`. -/
@[simp]
theorem unlabelProb_toFlagClass_eq (G : Sym2Flag σ n) :
    G.toFlagClass.unlabelProb = (G.unlabelProb : ℝ) := by
  refine ind (fun g ↦ ?_) G
  rw [toFlagClass_mk, FlagClass.unlabelProb_mk, unlabelProb_mk]
  exact unlabelProb_toFlag_eq g

end Sym2Flag

end FlagAlgebra

/-! ### 4. Rational $LDL^\top$ positive-semidefiniteness certificate -/

namespace Matrix

/-- **Rational $LDL^\top$ positive-semidefiniteness certificate**: if a rational matrix
`M : Matrix (Fin n) (Fin n) ℚ` factors as `M = L * Matrix.diagonal d * Lᵀ` with nonnegative
rational pivots `∀ i, 0 ≤ d i`, then its real cast `M.map (Rat.cast : ℚ → ℝ)` is positive
semidefinite (`Matrix.PosSemidef`). -/
theorem PosSemidef.of_rat_LDLt {n : ℕ} {M L : Matrix (Fin n) (Fin n) ℚ} {d : Fin n → ℚ}
    (hd : ∀ i, 0 ≤ d i) (hM : M = L * Matrix.diagonal d * Lᵀ) :
    (M.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  let L' : Matrix (Fin n) (Fin n) ℝ := L.map (Rat.cast : ℚ → ℝ)
  let d' : Fin n → ℝ := fun i ↦ (d i : ℝ)
  have hhom : ∀ A : Matrix (Fin n) (Fin n) ℚ,
      A.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix A :=
    fun A ↦ (RingHom.mapMatrix_apply (Rat.castHom ℝ) A).symm
  have hdiag : (Matrix.diagonal d).map (Rat.cast : ℚ → ℝ) = Matrix.diagonal d' := by
    ext i j; by_cases hij : i = j <;> simp [d', hij]
  have htr : Lᵀ.map (Rat.cast : ℚ → ℝ) = L'ᵀ := by
    ext i j; rfl
  have hcast : M.map (Rat.cast : ℚ → ℝ) = L' * Matrix.diagonal d' * L'ᵀ := by
    rw [hM, hhom, map_mul, map_mul, ← hhom, ← hhom, ← hhom, hdiag, htr]
  rw [hcast]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc]
  · let y : Fin n → ℝ := L'ᵀ *ᵥ x
    have hv : x ᵥ* L' = y := by
      ext i; simp [y, vecMul, mulVec, dotProduct, mul_comm]
    have hquad : star x ⬝ᵥ ((L' * Matrix.diagonal d' * L'ᵀ) *ᵥ x) =
        ∑ i : Fin n, d' i * (y i) ^ 2 := by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, hv]
      change y ⬝ᵥ (Matrix.diagonal d' *ᵥ y) = ∑ i : Fin n, d' i * (y i) ^ 2
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Rat.cast_nonneg.mpr (hd i)) (sq_nonneg _)

end Matrix

/-! ### 5. Kernel-verified non-vacuity and separation witnesses -/

namespace FlagAlgebra

/-- The computable 1-vertex edgeless type on `Fin 1`. -/
@[expose] def singleVertexSym2Type : Sym2FlagType 1 := SimpleGraph.Sym2Graph.bot 1

@[simp]
lemma singleVertexSym2Type_toSimpleGraph :
    singleVertexSym2Type.toSimpleGraph = singleVertexType := by
  ext i j
  rw [Subsingleton.elim i j]
  simp

/-- Computable 1-rooted edge flag on `Fin (1 + 1)` with edge `{0, 1}`. -/
@[expose] def sym2EdgeFlagOne : Sym2LabeledGraph singleVertexSym2Type 1 where
  edges := {s(0, 1)}
  edges_valid e he := by
    rw [Finset.mem_singleton] at he; subst he; decide
  type_embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; decide

/-- Computable 1-rooted non-edge flag on `Fin (1 + 1)` with no edges. -/
@[expose] def sym2NonEdgeFlagOne : Sym2LabeledGraph singleVertexSym2Type 1 where
  edges := ∅
  edges_valid _ he := absurd he (Finset.notMem_empty _)
  type_embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; decide

/-- Computable 1-rooted 3-vertex flag on `Fin (1 + 2)` whose root `0` is isolated and whose two
unlabeled vertices `1` and `2` are joined by an edge. -/
@[expose] def sym2IsolatedRootFlag : Sym2LabeledGraph singleVertexSym2Type 2 where
  edges := {s(1, 2)}
  edges_valid e he := by
    rw [Finset.mem_singleton] at he; subst he; decide
  type_embed := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
  map_adj_iff i j := by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; decide

/-- Computable unlabeled cherry ($P_3$) flag on `Fin (0 + 3)` with edges `{0, 1}` and `{1, 2}`. -/
@[expose] def sym2CherryFlagEmpty : Sym2LabeledGraph emptySym2FlagType 3 where
  edges := {s(0, 1), s(1, 2)}
  edges_valid e he := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  type_embed := Function.Embedding.ofIsEmpty
  map_adj_iff i := Fin.elim0 i

/-- Computable unlabeled edge flag $K_2$ on `Fin (0 + 2)` with edge `{0, 1}`. -/
@[expose] def sym2EdgeFlagEmpty : Sym2LabeledGraph emptySym2FlagType 2 where
  edges := {s(0, 1)}
  edges_valid e he := by
    rw [Finset.mem_singleton] at he; subst he; decide
  type_embed := Function.Embedding.ofIsEmpty
  map_adj_iff i := Fin.elim0 i

/-- Kernel-decided isomorphism separation between `sym2EdgeFlagOne` and `sym2NonEdgeFlagOne`. -/
theorem sym2EdgeFlagOne_not_isIso_sym2NonEdgeFlagOne :
    ¬ sym2EdgeFlagOne.IsIso sym2NonEdgeFlagOne := by decide

/-- Kernel-decided combinatorial counts for subflags, disjoint pairs, and unlabeling. -/
theorem sym2Counts_kernel_witness :
    sym2SubflagCount sym2EdgeFlagEmpty sym2CherryFlagEmpty = 2 ∧
      sym2PairCount sym2EdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 0 ∧
      sym2PairCount sym2NonEdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 2 ∧
      sym2UnlabelCount sym2IsolatedRootFlag = 1 := by decide

/-- Rational subflag density: the edge flag $K_2$ has density `2 / 3` inside the 3-vertex cherry
flag $P_3$. -/
theorem sym2SubflagDensity_edge_cherry :
    sym2SubflagDensity sym2EdgeFlagEmpty sym2CherryFlagEmpty = 2 / 3 := by
  have hc : sym2SubflagCount sym2EdgeFlagEmpty sym2CherryFlagEmpty = 2 := by decide
  rw [sym2SubflagDensity_def, hc]
  norm_num

/-- Rational pair density: in `sym2IsolatedRootFlag`, the ordered pair density of
`sym2EdgeFlagOne` and `sym2NonEdgeFlagOne` vanishes, while that of two copies of
`sym2NonEdgeFlagOne` equals `1`. -/
theorem sym2PairDensity_nonEdge_isolatedRoot :
    sym2PairDensity sym2EdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 0 ∧
      sym2PairDensity sym2NonEdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 1 := by
  have hc₁ : sym2PairCount sym2EdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 0 := by decide
  have hc₂ : sym2PairCount sym2NonEdgeFlagOne sym2NonEdgeFlagOne sym2IsolatedRootFlag = 2 := by
    decide
  rw [sym2PairDensity_def, sym2PairDensity_def, hc₁, hc₂]
  norm_num

/-- Fractional rational unlabeling probability: `sym2IsolatedRootFlag` has rational unlabeling
probability `1 / 3`. -/
theorem sym2UnlabelProb_isolatedRoot :
    sym2UnlabelProb sym2IsolatedRootFlag = 1 / 3 := by
  have hc : sym2UnlabelCount sym2IsolatedRootFlag = 1 := by decide
  rw [sym2UnlabelProb_def, hc]
  norm_num

/-- Non-vacuity witness for `Matrix.PosSemidef.of_rat_LDLt` on the non-diagonal $2 \times 2$
rational matrix $\begin{pmatrix} 2 & 2 \\ 2 & 5 \end{pmatrix} =
\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}
\begin{pmatrix} 2 & 0 \\ 0 & 3 \end{pmatrix}
\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem posSemidef_rat_ldlt_two_by_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 5 else 2
    (M.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 5 else 2
  let L : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 0 else 1
  let d : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 3
  refine Matrix.PosSemidef.of_rat_LDLt (L := L) (d := d) ?_ ?_
  · intro i; fin_cases i <;> norm_num [d]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, L, d, Matrix.mul_apply, Fin.sum_univ_two]

end FlagAlgebra

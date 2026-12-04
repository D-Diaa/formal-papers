module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preferential Attachment Markov Chain on Growing Simple Graphs

This module formalizes the finite-state discrete-time preferential attachment Markov chain
parametrized by an attachment exponent `α : ℝ` on finite simple graphs, starting from an
arbitrary finite initial graph `G₀ : SimpleGraph (Fin s₀)` with at least one edge.

At each discrete step `t → t + 1`, the graph state `S` on `s₀ + t` vertices grows by adding one
new vertex `Fin.last (s₀ + t)` attached to a single existing vertex `i : Fin (s₀ + t)` chosen with
probability proportional to `(S.degree i : ℝ) ^ α` (or uniformly when `S` has no edges).

## Main declarations

- `ProbabilityTheory.PreferentialGraphState`,
  `ProbabilityTheory.instMeasurableSpacePreferentialGraphState`,
  `ProbabilityTheory.instDiscreteMeasurableSpacePreferentialGraphState`,
  `ProbabilityTheory.instCountablePreferentialGraphState`: discrete countable state space of
  time-indexed finite graphs `SimpleGraph (Fin (s₀ + time))`.
- `ProbabilityTheory.PreferentialGraphState.degree`,
  `ProbabilityTheory.PreferentialGraphState.maxDegree`,
  `ProbabilityTheory.PreferentialGraphState.edgeCount`,
  `ProbabilityTheory.PreferentialGraphState.addVertexAttach`: clean classical wrappers and the
  single-vertex preferential attachment transition step with degree and edge-count identities.
- `ProbabilityTheory.preferentialAttachmentWeight`,
  `ProbabilityTheory.preferentialAttachmentStepPMF`,
  `ProbabilityTheory.preferentialAttachmentGraphKernel`,
  `ProbabilityTheory.preferentialAttachmentPathLaw`: normalized transition weights, one-step PMF,
  Markov transition kernel, and homogeneous Markov chain path law via
  `TauCeti.Probability.markovChainLaw`.
- `ProbabilityTheory.ae_growing_preferentialAttachmentPathLaw`: almost sure structural growth
  invariant (`time = t`, `edgeCount = edgeCount₀ + t`, nonempty edge set, one step attachment).
- `ProbabilityTheory.preferentialAttachmentGraphKernel_step_two_prob`: exact transition
  probability computation at `t = 1` from `⊤ : SimpleGraph (Fin 2)` after one attachment to
  vertex `0`.
- `ProbabilityTheory.preferentialAttachment_not_tendsto_one_of_alpha_zero`: sharpness showing
  that for uniform attachment (`α = 0`) starting from `⊤ : SimpleGraph (Fin 2)`, the normalized
  maximum degree fails to converge to `1` almost surely.
-/

public section

noncomputable section

open Finset MeasureTheory TauCeti.Probability
open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### 1. State space and graph attachment step -/

section StateSpace

/-- State of a discrete-time growing simple graph process starting with `s₀` vertices:
a step count `time : ℕ` together with a simple graph on `Fin (s₀ + time)`. -/
structure PreferentialGraphState (s₀ : ℕ) where
  /-- Number of attachment steps elapsed since initialization. -/
  time : ℕ
  /-- Simple graph on the `s₀ + time` vertices present at this step. -/
  graph : SimpleGraph (Fin (s₀ + time))

/-- Discrete measurable space (`⊤`) on `PreferentialGraphState s₀`. -/
instance instMeasurableSpacePreferentialGraphState (s₀ : ℕ) :
    MeasurableSpace (PreferentialGraphState s₀) := ⊤

/-- Every subset of `PreferentialGraphState s₀` is measurable. -/
instance instDiscreteMeasurableSpacePreferentialGraphState (s₀ : ℕ) :
    DiscreteMeasurableSpace (PreferentialGraphState s₀) :=
  ⟨fun _ ↦ trivial⟩

/-- `PreferentialGraphState s₀` is countable, by embedding into `(t : ℕ) × Finset (Sym2 _)`. -/
instance instCountablePreferentialGraphState (s₀ : ℕ) :
    Countable (PreferentialGraphState s₀) := by
  classical
  refine Function.Injective.countable
    (β := (t : ℕ) × Finset (Sym2 (Fin (s₀ + t))))
    (f := fun S ↦ ⟨S.time, S.graph.edgeFinset⟩) fun S₁ S₂ h ↦ ?_
  rcases S₁ with ⟨t₁, G₁⟩
  rcases S₂ with ⟨t₂, G₂⟩
  simp only [Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, hG⟩
  have hG' : G₁.edgeFinset = G₂.edgeFinset := eq_of_heq hG
  rw [SimpleGraph.edgeFinset_inj] at hG'
  subst hG'
  rfl

namespace PreferentialGraphState

/-- Classical wrapper for the degree of vertex `v` in `S.graph`. -/
noncomputable def degree {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (v : Fin (s₀ + S.time)) : ℕ := by
  classical
  exact S.graph.degree v

/-- `PreferentialGraphState.degree` equals the `Set.ncard` cardinality of
`S.graph.neighborSet`. -/
theorem degree_eq_ncard {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (v : Fin (s₀ + S.time)) :
    S.degree v = (S.graph.neighborSet v).ncard := by
  classical
  change S.graph.degree v = (S.graph.neighborSet v).ncard
  exact (SimpleGraph.ncard_neighborSet S.graph v).symm

/-- `PreferentialGraphState.degree` agrees with `SimpleGraph.degree` for any `Fintype` instance
on the neighbor set. -/
@[simp]
theorem degree_eq {s₀ : ℕ} (S : PreferentialGraphState s₀) (v : Fin (s₀ + S.time))
    [Fintype (S.graph.neighborSet v)] :
    S.degree v = S.graph.degree v := by
  rw [degree_eq_ncard, SimpleGraph.ncard_neighborSet]

/-- Classical wrapper for the maximum vertex degree of `S.graph`. -/
noncomputable def maxDegree {s₀ : ℕ} (S : PreferentialGraphState s₀) : ℕ := by
  classical
  exact S.graph.maxDegree

/-- Every vertex degree is bounded above by `S.maxDegree`. -/
theorem degree_le_maxDegree {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (v : Fin (s₀ + S.time)) : S.degree v ≤ S.maxDegree := by
  classical
  change S.degree v ≤ S.graph.maxDegree
  rw [degree_eq]
  exact SimpleGraph.degree_le_maxDegree S.graph v

/-- If `k` bounds every `S.degree v`, then `S.maxDegree ≤ k`. -/
theorem maxDegree_le_of_forall_degree_le {s₀ : ℕ} (S : PreferentialGraphState s₀) (k : ℕ)
    (h : ∀ v : Fin (s₀ + S.time), S.degree v ≤ k) : S.maxDegree ≤ k := by
  classical
  change S.graph.maxDegree ≤ k
  refine SimpleGraph.maxDegree_le_of_forall_degree_le S.graph k fun v ↦ ?_
  rw [← degree_eq]
  exact h v

/-- `PreferentialGraphState.maxDegree` agrees with `SimpleGraph.maxDegree` for any `DecidableRel`
instance on `S.graph.Adj`. -/
@[simp]
theorem maxDegree_eq {s₀ : ℕ} (S : PreferentialGraphState s₀) [DecidableRel S.graph.Adj] :
    S.maxDegree = S.graph.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine S.maxDegree_le_of_forall_degree_le S.graph.maxDegree fun v ↦ ?_
    rw [degree_eq]
    exact SimpleGraph.degree_le_maxDegree S.graph v
  · refine SimpleGraph.maxDegree_le_of_forall_degree_le S.graph S.maxDegree fun v ↦ ?_
    rw [← degree_eq]
    exact S.degree_le_maxDegree v

/-- Classical wrapper for the number of edges in `S.graph`. -/
noncomputable def edgeCount {s₀ : ℕ} (S : PreferentialGraphState s₀) : ℕ := by
  classical
  exact S.graph.edgeFinset.card

/-- `PreferentialGraphState.edgeCount` equals `(S.graph.edgeSet).ncard`. -/
theorem edgeCount_eq_ncard {s₀ : ℕ} (S : PreferentialGraphState s₀) :
    S.edgeCount = S.graph.edgeSet.ncard := by
  classical
  change S.graph.edgeFinset.card = S.graph.edgeSet.ncard
  rw [← S.graph.coe_edgeFinset, Set.ncard_coe_finset]

/-- `PreferentialGraphState.edgeCount` agrees with `S.graph.edgeFinset.card` for any `Fintype`
instance on `S.graph.edgeSet`. -/
@[simp]
theorem edgeCount_eq {s₀ : ℕ} (S : PreferentialGraphState s₀) [Fintype S.graph.edgeSet] :
    S.edgeCount = S.graph.edgeFinset.card := by
  rw [edgeCount_eq_ncard, ← S.graph.coe_edgeFinset, Set.ncard_coe_finset]

/-- When `0 < s₀ + S.time`, some vertex attains `S.maxDegree`. -/
theorem exists_maximal_degree_vertex {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (hne : 0 < s₀ + S.time) : ∃ v : Fin (s₀ + S.time), S.maxDegree = S.degree v := by
  classical
  have : Nonempty (Fin (s₀ + S.time)) := ⟨⟨0, hne⟩⟩
  simpa [maxDegree_eq, degree_eq] using SimpleGraph.exists_maximal_degree_vertex S.graph

/-- Simple graph obtained by adding vertex `Fin.last n` connected solely to `Fin.castSucc i`,
preserving all existing edges on `Fin.castSucc`. -/
def addVertexAttachGraph {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    SimpleGraph (Fin (n + 1)) where
  Adj u v :=
    (u = Fin.last n ∧ v = Fin.castSucc i) ∨
    (v = Fin.last n ∧ u = Fin.castSucc i) ∨
    (∃ a b : Fin n, u = Fin.castSucc a ∧ v = Fin.castSucc b ∧ G.Adj a b)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨a, b, hu, hv, hab⟩
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inr ⟨b, a, hv, hu, SimpleGraph.adj_symm G hab⟩)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨a, b, hu, hv, hab⟩
    · exact (Fin.castSucc_lt_last i).ne (hv.symm.trans hu)
    · exact (Fin.castSucc_lt_last i).ne (hu.symm.trans hv)
    · have hab_eq : a = b := Fin.castSucc_injective _ (hu.symm.trans hv)
      exact G.loopless.irrefl a (hab_eq ▸ hab)⟩

/-- Adjacency between two old vertices is preserved by `addVertexAttachGraph`. -/
@[simp]
theorem adj_addVertexAttachGraph_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (i a b : Fin n) :
    (addVertexAttachGraph G i).Adj (Fin.castSucc a) (Fin.castSucc b) ↔ G.Adj a b := by
  constructor
  · rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨a', b', ha', hb', hab⟩)
    · exact False.elim ((Fin.castSucc_lt_last a).ne h1)
    · exact False.elim ((Fin.castSucc_lt_last b).ne h2)
    · have ha : a = a' := Fin.castSucc_injective _ ha'
      have hb : b = b' := Fin.castSucc_injective _ hb'
      subst ha hb
      exact hab
  · intro hab
    exact Or.inr (Or.inr ⟨a, b, rfl, rfl, hab⟩)

/-- Adjacency from `Fin.last n` in `addVertexAttachGraph G i` holds only to `Fin.castSucc i`. -/
@[simp]
theorem adj_addVertexAttachGraph_last_left {n : ℕ} (G : SimpleGraph (Fin n))
    (i : Fin n) (v : Fin (n + 1)) :
    (addVertexAttachGraph G i).Adj (Fin.last n) v ↔ v = Fin.castSucc i := by
  constructor
  · rintro (⟨_, hv⟩ | ⟨hv, h2⟩ | ⟨a, _, ha, _, _⟩)
    · exact hv
    · exact False.elim ((Fin.castSucc_lt_last i).ne h2.symm)
    · exact False.elim ((Fin.castSucc_lt_last a).ne ha.symm)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- Adjacency to `Fin.last n` in `addVertexAttachGraph G i` holds only from `Fin.castSucc i`. -/
@[simp]
theorem adj_addVertexAttachGraph_last_right {n : ℕ} (G : SimpleGraph (Fin n))
    (i : Fin n) (u : Fin (n + 1)) :
    (addVertexAttachGraph G i).Adj u (Fin.last n) ↔ u = Fin.castSucc i := by
  rw [SimpleGraph.adj_comm]
  exact adj_addVertexAttachGraph_last_left G i u

/-- Attach one new vertex `Fin.last (s₀ + S.time)` connected solely to `Fin.castSucc i`,
preserving all existing edges on `Fin.castSucc`. -/
@[expose, reducible]
def addVertexAttach {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) : PreferentialGraphState s₀ where
  time := S.time + 1
  graph := addVertexAttachGraph S.graph i

/-- `addVertexAttach` advances the step clock by `1`. -/
theorem time_addVertexAttach {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).time = S.time + 1 := by
  rfl

/-- Adjacency between two old vertices is preserved by `addVertexAttach`. -/
theorem adj_addVertexAttach_castSucc {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i a b : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).graph.Adj (Fin.castSucc a) (Fin.castSucc b) ↔ S.graph.Adj a b :=
  adj_addVertexAttachGraph_castSucc S.graph i a b

/-- Adjacency from the newly added vertex `Fin.last (s₀ + S.time)` holds only to
`Fin.castSucc i`. -/
theorem adj_addVertexAttach_last_left {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) (v : Fin (s₀ + S.time + 1)) :
    (S.addVertexAttach i).graph.Adj (Fin.last (s₀ + S.time)) v ↔ v = Fin.castSucc i :=
  adj_addVertexAttachGraph_last_left S.graph i v

/-- Adjacency to the newly added vertex `Fin.last (s₀ + S.time)` holds only from
`Fin.castSucc i`. -/
theorem adj_addVertexAttach_last_right {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) (u : Fin (s₀ + S.time + 1)) :
    (S.addVertexAttach i).graph.Adj u (Fin.last (s₀ + S.time)) ↔ u = Fin.castSucc i :=
  adj_addVertexAttachGraph_last_right S.graph i u

/-- `S.addVertexAttach` is injective in the attachment target `i`. -/
theorem addVertexAttach_injective {s₀ : ℕ} (S : PreferentialGraphState s₀) :
    Function.Injective S.addVertexAttach := by
  intro i j hij
  have h1 : (S.addVertexAttach i).graph.Adj (Fin.last (s₀ + S.time)) (Fin.castSucc i) :=
    (adj_addVertexAttach_last_left S i (Fin.castSucc i)).2 rfl
  have hgraph : (S.addVertexAttach i).graph = (S.addVertexAttach j).graph := by
    have hheq : ∀ a b : PreferentialGraphState s₀, a = b → HEq a.graph b.graph := by
      intro a b hab
      subst hab
      rfl
    exact eq_of_heq (hheq _ _ hij)
  have h2 : (S.addVertexAttach j).graph.Adj (Fin.last (s₀ + S.time)) (Fin.castSucc i) := by
    rwa [← hgraph]
  rw [adj_addVertexAttach_last_left] at h2
  exact Fin.castSucc_injective _ h2

/-- Attaching to `i` increases the degree of `Fin.castSucc i` by `1`. -/
theorem degree_addVertexAttach_eq_succ {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).degree (Fin.castSucc i) = S.degree i + 1 := by
  classical
  rw [degree_eq, degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : Fin.last (s₀ + S.time) ∉
      (S.graph.neighborFinset i).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro a _ ha
    exact (Fin.castSucc_lt_last a).ne ha
  have hset : (S.addVertexAttach i).graph.neighborFinset (Fin.castSucc i) =
      insert (Fin.last (s₀ + S.time)) ((S.graph.neighborFinset i).map Fin.castSuccEmb) := by
    ext v
    refine Fin.lastCases (n := s₀ + S.time) ?_ (fun b ↦ ?_) v
    · dsimp only [addVertexAttach]
      simp
    · dsimp only [addVertexAttach]
      simp only [SimpleGraph.mem_neighborFinset, adj_addVertexAttachGraph_castSucc,
        Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj,
        exists_eq_right]
      constructor
      · intro h
        exact Or.inr h
      · rintro (h | h)
        · exact False.elim ((Fin.castSucc_lt_last b).ne h)
        · exact h
  rw [hset, Finset.card_insert_of_notMem hmem, Finset.card_map]

/-- Attaching to `i` leaves the degree of every other old vertex `j ≠ i` unchanged. -/
theorem degree_addVertexAttach_eq_of_ne {s₀ : ℕ} (S : PreferentialGraphState s₀)
    {i j : Fin (s₀ + S.time)} (hji : j ≠ i) :
    (S.addVertexAttach i).degree (Fin.castSucc j) = S.degree j := by
  classical
  rw [degree_eq, degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (S.addVertexAttach i).graph.neighborFinset (Fin.castSucc j) =
      (S.graph.neighborFinset j).map Fin.castSuccEmb := by
    ext v
    refine Fin.lastCases (n := s₀ + S.time) ?_ (fun b ↦ ?_) v
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Fin.castSuccEmb_apply]
      have hadj : (S.addVertexAttach i).graph.Adj (Fin.castSucc j) (Fin.last (s₀ + S.time)) ↔
          Fin.castSucc j = Fin.castSucc i :=
        adj_addVertexAttachGraph_last_right S.graph i (Fin.castSucc j)
      rw [hadj]
      constructor
      · intro h
        exact False.elim (hji (Fin.castSucc_injective _ h))
      · rintro ⟨a, _, ha⟩
        exact False.elim ((Fin.castSucc_lt_last a).ne ha)
    · dsimp only [addVertexAttach]
      simp only [SimpleGraph.mem_neighborFinset, adj_addVertexAttachGraph_castSucc,
        Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
  rw [hset, Finset.card_map]

/-- The newly added vertex `Fin.last (s₀ + S.time)` always has degree `1`. -/
@[simp]
theorem degree_addVertexAttach_last {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).degree (Fin.last (s₀ + S.time)) = 1 := by
  classical
  rw [degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (S.addVertexAttach i).graph.neighborFinset (Fin.last (s₀ + S.time)) =
      {Fin.castSucc i} := by
    ext v
    dsimp only [addVertexAttach]
    simp
  rw [hset, Finset.card_singleton]

/-- Every `S.addVertexAttach i` has a nonempty edge set, containing
`s(Fin.last (s₀ + S.time), Fin.castSucc i)`. -/
theorem edgeSet_nonempty_addVertexAttach {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).graph.edgeSet.Nonempty :=
  ⟨s(Fin.last (s₀ + S.time), Fin.castSucc i),
    (adj_addVertexAttach_last_left S i (Fin.castSucc i)).2 rfl⟩

/-- `addVertexAttach` adds exactly one edge to the graph. -/
@[simp]
theorem edgeCount_addVertexAttach {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (i : Fin (s₀ + S.time)) :
    (S.addVertexAttach i).edgeCount = S.edgeCount + 1 := by
  classical
  rw [edgeCount_eq, edgeCount_eq]
  let fEmb : Sym2 (Fin (s₀ + S.time)) ↪ Sym2 (Fin (s₀ + S.time + 1)) :=
    ⟨Sym2.map Fin.castSucc, fun x y hxy ↦ by
      induction x using Sym2.ind with | _ a b =>
      induction y using Sym2.ind with | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.castSucc_injective _ h1, Fin.castSucc_injective _ h2]
      · rw [Fin.castSucc_injective _ h1, Fin.castSucc_injective _ h2, Sym2.eq_swap]⟩
  let newEdge : Sym2 (Fin (s₀ + S.time + 1)) := s(Fin.last (s₀ + S.time), Fin.castSucc i)
  have hnot : newEdge ∉ S.graph.edgeFinset.map fEmb := by
    simp only [Finset.mem_map, not_exists, not_and]
    intro e _ he
    induction e using Sym2.ind with | _ a b =>
    have hmem : Fin.last (s₀ + S.time) ∈ s(Fin.castSucc a, Fin.castSucc b) := by
      change Fin.last (s₀ + S.time) ∈ fEmb s(a, b)
      rw [he]
      exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact (Fin.castSucc_lt_last a).ne h.symm
    · exact (Fin.castSucc_lt_last b).ne h.symm
  have hset : (S.addVertexAttach i).graph.edgeFinset =
      insert newEdge (S.graph.edgeFinset.map fEmb) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine Fin.lastCases (n := s₀ + S.time) ?_ (fun a ↦ ?_) u <;>
      refine Fin.lastCases (n := s₀ + S.time) ?_ (fun b ↦ ?_) v
    · have hadj : (S.addVertexAttach i).graph.Adj
          (Fin.last (s₀ + S.time)) (Fin.last (s₀ + S.time)) ↔
          Fin.last (s₀ + S.time) = Fin.castSucc i :=
        adj_addVertexAttachGraph_last_left S.graph i (Fin.last (s₀ + S.time))
      rw [hadj, Finset.mem_insert, Finset.mem_map]
      constructor
      · intro h
        exact False.elim ((Fin.castSucc_lt_last i).ne h.symm)
      · rintro (h | ⟨e', _, he'⟩)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact h1
        · induction e' using Sym2.ind with | _ c d =>
          have hmem : Fin.last (s₀ + S.time) ∈ s(Fin.castSucc c, Fin.castSucc d) := by
            change Fin.last (s₀ + S.time) ∈ fEmb s(c, d)
            rw [he']
            exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · exact False.elim ((Fin.castSucc_lt_last c).ne h.symm)
          · exact False.elim ((Fin.castSucc_lt_last d).ne h.symm)
    · have hadj : (S.addVertexAttach i).graph.Adj
          (Fin.last (s₀ + S.time)) (Fin.castSucc b) ↔
          Fin.castSucc b = Fin.castSucc i :=
        adj_addVertexAttachGraph_last_left S.graph i (Fin.castSucc b)
      rw [hadj, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro h
        exact Or.inl (by rw [h]; rfl)
      · rintro (h | ⟨e', _, he'⟩)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · exact False.elim ((Fin.castSucc_lt_last i).ne h1.symm)
        · induction e' using Sym2.ind with | _ c d =>
          have hmem : Fin.last (s₀ + S.time) ∈ s(Fin.castSucc c, Fin.castSucc d) := by
            change Fin.last (s₀ + S.time) ∈ fEmb s(c, d)
            rw [he']
            exact Sym2.mem_mk_left _ _
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · exact False.elim ((Fin.castSucc_lt_last c).ne h.symm)
          · exact False.elim ((Fin.castSucc_lt_last d).ne h.symm)
    · have hadj : (S.addVertexAttach i).graph.Adj
          (Fin.castSucc a) (Fin.last (s₀ + S.time)) ↔
          Fin.castSucc a = Fin.castSucc i :=
        adj_addVertexAttachGraph_last_right S.graph i (Fin.castSucc a)
      rw [hadj, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro h
        exact Or.inl (by rw [h, Sym2.eq_swap]; rfl)
      · rintro (h | ⟨e', _, he'⟩)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact False.elim ((Fin.castSucc_lt_last a).ne h1)
          · exact h1
        · induction e' using Sym2.ind with | _ c d =>
          have hmem : Fin.last (s₀ + S.time) ∈ s(Fin.castSucc c, Fin.castSucc d) := by
            change Fin.last (s₀ + S.time) ∈ fEmb s(c, d)
            rw [he']
            exact Sym2.mem_mk_right _ _
          simp only [Sym2.mem_iff] at hmem
          rcases hmem with h | h
          · exact False.elim ((Fin.castSucc_lt_last c).ne h.symm)
          · exact False.elim ((Fin.castSucc_lt_last d).ne h.symm)
    · rw [adj_addVertexAttachGraph_castSucc, Finset.mem_insert, Finset.mem_map]
      constructor
      · intro hab
        exact Or.inr ⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩
      · rintro (h | ⟨e', he', heq⟩)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact False.elim ((Fin.castSucc_lt_last a).ne h1)
          · exact False.elim ((Fin.castSucc_lt_last b).ne h2)
        · induction e' using Sym2.ind with | _ c d =>
          change s(Fin.castSucc c, Fin.castSucc d) = s(Fin.castSucc a, Fin.castSucc b) at heq
          rw [Sym2.eq_iff] at heq
          have he'adj : S.graph.Adj c d := SimpleGraph.mem_edgeFinset.mp he'
          rcases heq with ⟨hca, hdb⟩ | ⟨hcb, hda⟩
          · rw [← Fin.castSucc_injective _ hca, ← Fin.castSucc_injective _ hdb]
            exact he'adj
          · rw [← Fin.castSucc_injective _ hda, ← Fin.castSucc_injective _ hcb]
            exact SimpleGraph.adj_symm S.graph he'adj
  rw [hset, Finset.card_insert_of_notMem hnot, Finset.card_map]

end PreferentialGraphState

end StateSpace

/-! ### 2. Transition weights, one-step PMF, Markov kernel, and path law -/

section TransitionKernel

/-- One-step preferential attachment transition probability weight assigned to vertex
`i : Fin (s₀ + S.time)` from state `S` with attachment exponent `α : ℝ`. When `S.graph` has at
least one edge, the weight is `(S.degree i : ℝ) ^ α / ∑ j, (S.degree j : ℝ) ^ α`; otherwise it is
the uniform weight `(s₀ + S.time : ℝ)⁻¹`. -/
noncomputable def preferentialAttachmentWeight {s₀ : ℕ} (α : ℝ)
    (S : PreferentialGraphState s₀) (i : Fin (s₀ + S.time)) : ℝ := by
  classical
  exact if S.graph.edgeSet.Nonempty then
    (S.degree i : ℝ) ^ α / ∑ j : Fin (s₀ + S.time), (S.degree j : ℝ) ^ α
  else
    (s₀ + S.time : ℝ)⁻¹

/-- Evaluation of `preferentialAttachmentWeight` when `S.graph.edgeSet.Nonempty`. -/
theorem preferentialAttachmentWeight_of_nonempty {s₀ : ℕ} (α : ℝ)
    {S : PreferentialGraphState s₀} (hE : S.graph.edgeSet.Nonempty)
    (i : Fin (s₀ + S.time)) :
    preferentialAttachmentWeight α S i =
      (S.degree i : ℝ) ^ α / ∑ j : Fin (s₀ + S.time), (S.degree j : ℝ) ^ α := by
  classical
  change (if S.graph.edgeSet.Nonempty then _ else _) = _
  exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hE)

/-- Evaluation of `preferentialAttachmentWeight` when `S.graph.edgeSet` is empty. -/
theorem preferentialAttachmentWeight_of_not_nonempty {s₀ : ℕ} (α : ℝ)
    {S : PreferentialGraphState s₀} (hE : ¬ S.graph.edgeSet.Nonempty)
    (i : Fin (s₀ + S.time)) :
    preferentialAttachmentWeight α S i = (s₀ + S.time : ℝ)⁻¹ := by
  classical
  change (if S.graph.edgeSet.Nonempty then _ else _) = _
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hE h)

private theorem sum_degree_rpow_pos_of_edgeSet_nonempty {s₀ : ℕ}
    (S : PreferentialGraphState s₀) (α : ℝ) (hE : S.graph.edgeSet.Nonempty) :
    0 < ∑ j : Fin (s₀ + S.time), (S.degree j : ℝ) ^ α := by
  classical
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with | _ u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  have hdu : 0 < S.degree u := by
    rw [PreferentialGraphState.degree_eq]
    exact he.degree_pos_left
  have hterm : 0 < (S.degree u : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdu) α
  refine lt_of_lt_of_le hterm ?_
  exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α)
    (Finset.mem_univ u)

/-- Every preferential attachment weight is nonnegative. -/
theorem preferentialAttachmentWeight_nonneg {s₀ : ℕ} (α : ℝ)
    (S : PreferentialGraphState s₀) (i : Fin (s₀ + S.time)) :
    0 ≤ preferentialAttachmentWeight α S i := by
  by_cases hE : S.graph.edgeSet.Nonempty
  · rw [preferentialAttachmentWeight_of_nonempty α hE]
    exact div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) α)
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) α)
  · rw [preferentialAttachmentWeight_of_not_nonempty α hE]
    positivity

/-- Preferential attachment weights sum to `1` whenever the vertex set is nonempty. -/
theorem sum_preferentialAttachmentWeight_eq_one {s₀ : ℕ} (α : ℝ)
    (S : PreferentialGraphState s₀) (hs : 0 < s₀ + S.time) :
    ∑ i : Fin (s₀ + S.time), preferentialAttachmentWeight α S i = 1 := by
  by_cases hE : S.graph.edgeSet.Nonempty
  · simp_rw [preferentialAttachmentWeight_of_nonempty α hE]
    rw [← Finset.sum_div]
    exact div_self (sum_degree_rpow_pos_of_edgeSet_nonempty S α hE).ne'
  · simp_rw [preferentialAttachmentWeight_of_not_nonempty α hE]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (s₀ + S.time : ℝ) := by exact_mod_cast hs
    push_cast
    exact mul_inv_cancel₀ hpos.ne'

/-- At exponent `α = 0`, every vertex receives the uniform attachment weight `(s₀ + S.time)⁻¹`. -/
@[simp]
theorem preferentialAttachmentWeight_zero {s₀ : ℕ} (S : PreferentialGraphState s₀)
    (hs : 0 < s₀ + S.time) (i : Fin (s₀ + S.time)) :
    preferentialAttachmentWeight 0 S i = (s₀ + S.time : ℝ)⁻¹ := by
  by_cases hE : S.graph.edgeSet.Nonempty
  · rw [preferentialAttachmentWeight_of_nonempty 0 hE]
    have hpos : (0 : ℝ) < (s₀ + S.time : ℝ) := by exact_mod_cast hs
    simp only [Real.rpow_zero, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rw [one_div]
  · exact preferentialAttachmentWeight_of_not_nonempty 0 hE i

private lemma preferentialAttachmentIndex_sum_eq_one (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) :
    ∑ i : Fin (s₀ + S.time), ENNReal.ofReal (preferentialAttachmentWeight α S i) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ preferentialAttachmentWeight_nonneg α S i),
    sum_preferentialAttachmentWeight_eq_one α S (Nat.add_pos_left hs₀ S.time),
    ENNReal.ofReal_one]

/-- One-step preferential attachment transition PMF on `PreferentialGraphState s₀`, supported on
`Finset.univ.image S.addVertexAttach`. -/
noncomputable def preferentialAttachmentStepPMF (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) : PMF (PreferentialGraphState s₀) :=
  (PMF.ofFintype (fun i ↦ ENNReal.ofReal (preferentialAttachmentWeight α S i))
    (preferentialAttachmentIndex_sum_eq_one s₀ hs₀ α S)).map S.addVertexAttach

private theorem preferentialAttachmentStepPMF_eq_map (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) :
    preferentialAttachmentStepPMF s₀ hs₀ α S =
      (PMF.ofFintype (fun i ↦ ENNReal.ofReal (preferentialAttachmentWeight α S i))
        (preferentialAttachmentIndex_sum_eq_one s₀ hs₀ α S)).map S.addVertexAttach := by
  rfl

/-- Probability assigned by `preferentialAttachmentStepPMF` to attaching to vertex `i`. -/
@[simp, grind =]
theorem preferentialAttachmentStepPMF_apply_addVertexAttach (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) (i : Fin (s₀ + S.time)) :
    preferentialAttachmentStepPMF s₀ hs₀ α S (S.addVertexAttach i) =
      ENNReal.ofReal (preferentialAttachmentWeight α S i) := by
  classical
  rw [preferentialAttachmentStepPMF_eq_map, PMF.map_apply]
  refine (tsum_eq_single i fun j hji ↦ ?_).trans ?_
  · exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hji (S.addVertexAttach_injective heq).symm)
  · simp

/-- Any state not of the form `S.addVertexAttach i` receives zero probability under
`preferentialAttachmentStepPMF`. -/
theorem preferentialAttachmentStepPMF_apply_of_notMem_range (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S S' : PreferentialGraphState s₀) (hS' : S' ∉ Set.range S.addVertexAttach) :
    preferentialAttachmentStepPMF s₀ hs₀ α S S' = 0 := by
  classical
  rw [preferentialAttachmentStepPMF_eq_map, PMF.map_apply]
  have hzero : (fun i : Fin (s₀ + S.time) ↦
      if S' = S.addVertexAttach i then
        PMF.ofFintype (fun j ↦ ENNReal.ofReal (preferentialAttachmentWeight α S j))
          (preferentialAttachmentIndex_sum_eq_one s₀ hs₀ α S) i
      else 0) = fun _ ↦ 0 := by
    funext i
    exact ite_eq_right_iff.mpr fun heq ↦ False.elim (hS' ⟨i, heq.symm⟩)
  rw [hzero, tsum_zero]

/-- The support of `preferentialAttachmentStepPMF` is contained in
`Set.range S.addVertexAttach`. -/
theorem support_preferentialAttachmentStepPMF_subset_range (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) :
    (preferentialAttachmentStepPMF s₀ hs₀ α S).support ⊆ Set.range S.addVertexAttach := by
  intro S' hS'
  by_contra hnot
  exact hS' (preferentialAttachmentStepPMF_apply_of_notMem_range s₀ hs₀ α S S' hnot)

/-- The support of `preferentialAttachmentStepPMF` is contained in
`Finset.univ.image S.addVertexAttach`. -/
theorem support_preferentialAttachmentStepPMF_subset (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) [DecidableEq (PreferentialGraphState s₀)] :
    (preferentialAttachmentStepPMF s₀ hs₀ α S).support ⊆
      ↑(Finset.univ.image S.addVertexAttach) := by
  intro S' hS'
  obtain ⟨i, rfl⟩ := support_preferentialAttachmentStepPMF_subset_range s₀ hs₀ α S hS'
  simp

/-- Homogeneous Markov transition kernel of preferential attachment on `PreferentialGraphState s₀`
with exponent `α`. -/
noncomputable def preferentialAttachmentGraphKernel (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ) :
    Kernel (PreferentialGraphState s₀) (PreferentialGraphState s₀) :=
  Kernel.ofFunOfCountable fun S ↦ (preferentialAttachmentStepPMF s₀ hs₀ α S).toMeasure

/-- Definitional unfolding of `preferentialAttachmentGraphKernel` evaluated at a state `S`. -/
theorem preferentialAttachmentGraphKernel_apply (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) :
    preferentialAttachmentGraphKernel s₀ hs₀ α S =
      (preferentialAttachmentStepPMF s₀ hs₀ α S).toMeasure := by
  rfl

/-- `preferentialAttachmentGraphKernel` is a Markov kernel. -/
instance instIsMarkovKernelPreferentialAttachmentGraphKernel (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ) :
    IsMarkovKernel (preferentialAttachmentGraphKernel s₀ hs₀ α) :=
  ⟨fun S ↦ by rw [preferentialAttachmentGraphKernel_apply]; infer_instance⟩

/-- Singleton transition mass of `preferentialAttachmentGraphKernel` at `S.addVertexAttach i`. -/
@[simp, grind =]
theorem preferentialAttachmentGraphKernel_apply_singleton (s₀ : ℕ) (hs₀ : 0 < s₀) (α : ℝ)
    (S : PreferentialGraphState s₀) (i : Fin (s₀ + S.time)) :
    preferentialAttachmentGraphKernel s₀ hs₀ α S {S.addVertexAttach i} =
      ENNReal.ofReal (preferentialAttachmentWeight α S i) := by
  rw [preferentialAttachmentGraphKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    preferentialAttachmentStepPMF_apply_addVertexAttach]

/-- A finite graph on `Fin s₀` with nonempty edge set has `0 < s₀`. -/
theorem pos_of_edgeSet_nonempty {s₀ : ℕ} {G₀ : SimpleGraph (Fin s₀)}
    (hE : G₀.edgeSet.Nonempty) : 0 < s₀ := by
  obtain ⟨e, _⟩ := hE
  induction e using Sym2.ind with | _ u _ =>
  exact Fin.pos u

/-- The complete graph on `Fin 2` has nonempty edge set. -/
theorem top_fin_two_edgeSet_nonempty : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty :=
  ⟨s(0, 1), by simp⟩

/-- Path law on `ℕ → PreferentialGraphState s₀` of the preferential attachment Markov chain
initialized deterministically at `⟨0, G₀⟩`. -/
noncomputable def preferentialAttachmentPathLaw {s₀ : ℕ} (G₀ : SimpleGraph (Fin s₀))
    (hE : G₀.edgeSet.Nonempty) (α : ℝ) : Measure (ℕ → PreferentialGraphState s₀) :=
  markovChainLaw (Measure.dirac (⟨0, G₀⟩ : PreferentialGraphState s₀))
    (preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α)

/-- Definitional unfolding of `preferentialAttachmentPathLaw`. -/
theorem preferentialAttachmentPathLaw_def {s₀ : ℕ} (G₀ : SimpleGraph (Fin s₀))
    (hE : G₀.edgeSet.Nonempty) (α : ℝ) :
    preferentialAttachmentPathLaw G₀ hE α =
      markovChainLaw (Measure.dirac (⟨0, G₀⟩ : PreferentialGraphState s₀))
        (preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α) := by
  rfl

/-- `preferentialAttachmentPathLaw G₀ hE α` is a probability measure on path space. -/
instance instIsProbabilityMeasurePreferentialAttachmentPathLaw {s₀ : ℕ}
    (G₀ : SimpleGraph (Fin s₀)) (hE : G₀.edgeSet.Nonempty) (α : ℝ) :
    IsProbabilityMeasure (preferentialAttachmentPathLaw G₀ hE α) := by
  rw [preferentialAttachmentPathLaw_def]
  infer_instance

private lemma preferentialAttachmentPathLaw_map_pair_succ {s₀ : ℕ}
    (G₀ : SimpleGraph (Fin s₀)) (hE : G₀.edgeSet.Nonempty) (α : ℝ) (t : ℕ) :
    (preferentialAttachmentPathLaw G₀ hE α).map (fun ω ↦ (ω t, ω (t + 1))) =
      ((preferentialAttachmentPathLaw G₀ hE α).map (fun ω ↦ ω t)) ⊗ₘ
        (preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α) := by
  have h := markovChainLaw_map_pair_succ
    (Measure.dirac (⟨0, G₀⟩ : PreferentialGraphState s₀))
    (preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α) t
  rwa [← preferentialAttachmentPathLaw_def G₀ hE α] at h

end TransitionKernel

/-! ### 3. Unmarked path invariants, base-case calculation, and `α = 0` sharpness -/

section StandardTheorems

/-- Almost surely along `preferentialAttachmentPathLaw G₀ hE α`, the chain starts at `⟨0, G₀⟩`
and advances at every time `t` by a single `addVertexAttach` step, preserving `time = t`,
`edgeCount = edgeCount₀ + t`, and nonempty edge set. -/
theorem ae_growing_preferentialAttachmentPathLaw {s₀ : ℕ} (G₀ : SimpleGraph (Fin s₀))
    (hE : G₀.edgeSet.Nonempty) (α : ℝ) :
    ∀ᵐ ω ∂(preferentialAttachmentPathLaw G₀ hE α),
      ω 0 = ⟨0, G₀⟩ ∧
      ∀ t : ℕ, (ω t).time = t ∧
        (ω t).edgeCount = (⟨0, G₀⟩ : PreferentialGraphState s₀).edgeCount + t ∧
        (ω t).graph.edgeSet.Nonempty ∧
        ∃ i : Fin (s₀ + (ω t).time), ω (t + 1) = (ω t).addVertexAttach i := by
  have h₀ : ∀ᵐ ω ∂(preferentialAttachmentPathLaw G₀ hE α), ω 0 = ⟨0, G₀⟩ := by
    rw [preferentialAttachmentPathLaw_def]
    exact markovChainLaw_dirac_ae_apply_zero
      (preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α) ⟨0, G₀⟩
  have hstep : ∀ t : ℕ,
      ∀ᵐ ω ∂(preferentialAttachmentPathLaw G₀ hE α),
        ∃ i : Fin (s₀ + (ω t).time), ω (t + 1) = (ω t).addVertexAttach i := by
    intro t
    let B : Set (PreferentialGraphState s₀ × PreferentialGraphState s₀) :=
      {p | ∀ i : Fin (s₀ + p.1.time), p.2 ≠ p.1.addVertexAttach i}
    have hB_eq : B = ⋃ S : PreferentialGraphState s₀,
        {S} ×ˢ (Set.range S.addVertexAttach)ᶜ := by
      ext ⟨S₁, S₂⟩
      simp [B, Set.mem_range, eq_comm]
    have hB_meas : MeasurableSet B := by
      rw [hB_eq]
      refine MeasurableSet.iUnion fun S ↦ (measurableSet_singleton S).prod ?_
      trivial
    have hpair := preferentialAttachmentPathLaw_map_pair_succ G₀ hE α t
    have hm_pair : Measurable fun ω : ℕ → PreferentialGraphState s₀ ↦ (ω t, ω (t + 1)) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    have hnull : (preferentialAttachmentPathLaw G₀ hE α)
        {ω | ¬ ∃ i : Fin (s₀ + (ω t).time), ω (t + 1) = (ω t).addVertexAttach i} = 0 := by
      have hpre : {ω : ℕ → PreferentialGraphState s₀ |
          ¬ ∃ i : Fin (s₀ + (ω t).time), ω (t + 1) = (ω t).addVertexAttach i} =
          (fun ω ↦ (ω t, ω (t + 1))) ⁻¹' B := by
        ext ω
        simp [B]
      rw [hpre, ← Measure.map_apply hm_pair hB_meas, hpair, Measure.compProd_apply hB_meas]
      have hzero : ∀ S : PreferentialGraphState s₀,
          preferentialAttachmentGraphKernel s₀ (pos_of_edgeSet_nonempty hE) α S
            (Prod.mk S ⁻¹' B) = 0 := by
        intro S
        have hsec : Prod.mk S ⁻¹' B = (Set.range S.addVertexAttach)ᶜ := by
          ext S'
          simp [B, Set.mem_range, eq_comm]
        rw [hsec, preferentialAttachmentGraphKernel_apply,
          PMF.toMeasure_apply_eq_zero_iff _ (by trivial)]
        exact Set.disjoint_compl_right_iff_subset.mpr
          (support_preferentialAttachmentStepPMF_subset_range s₀ (pos_of_edgeSet_nonempty hE) α S)
      simp_rw [hzero]
      simp
    exact ae_iff.mpr hnull
  have hall : ∀ᵐ ω ∂(preferentialAttachmentPathLaw G₀ hE α), ∀ t : ℕ,
      ∃ i : Fin (s₀ + (ω t).time), ω (t + 1) = (ω t).addVertexAttach i :=
    ae_all_iff.mpr hstep
  filter_upwards [h₀, hall] with ω hω0 hωstep
  refine ⟨hω0, fun t ↦ ?_⟩
  induction t with
  | zero =>
    refine ⟨?_, ?_, ?_, hωstep 0⟩
    · rw [hω0]
    · rw [hω0, add_zero]
    · rw [hω0]
      exact hE
  | succ t ih =>
    rcases ih with ⟨ht_time, ht_edge, _, i, hnext⟩
    refine ⟨?_, ?_, ?_, hωstep (t + 1)⟩
    · rw [hnext, PreferentialGraphState.time_addVertexAttach, ht_time]
    · rw [hnext, PreferentialGraphState.edgeCount_addVertexAttach, ht_edge, add_assoc]
    · rw [hnext]
      exact (ω t).edgeSet_nonempty_addVertexAttach i

/-- Concrete base-case transition calculation from `⊤ : SimpleGraph (Fin 2)`: after one
attachment step to hub `0`, the next attachment weights at `t = 1` are `(2 : ℝ) ^ α / (2 ^ α + 2)`
on hub `0` and `1 / (2 ^ α + 2)` on leaves `1` and `2`. -/
theorem preferentialAttachmentGraphKernel_step_two_prob (α : ℝ) :
    let S₀ : PreferentialGraphState 2 := ⟨0, ⊤⟩
    let S₁ : PreferentialGraphState 2 := S₀.addVertexAttach 0
    preferentialAttachmentGraphKernel 2 (by decide) α S₁ {S₁.addVertexAttach 0} =
      ENNReal.ofReal ((2 : ℝ) ^ α / ((2 : ℝ) ^ α + 2)) ∧
    preferentialAttachmentGraphKernel 2 (by decide) α S₁ {S₁.addVertexAttach 1} =
      ENNReal.ofReal (1 / ((2 : ℝ) ^ α + 2)) ∧
    preferentialAttachmentGraphKernel 2 (by decide) α S₁ {S₁.addVertexAttach 2} =
      ENNReal.ofReal (1 / ((2 : ℝ) ^ α + 2)) := by
  dsimp only
  let S₀ : PreferentialGraphState 2 := ⟨0, ⊤⟩
  let S₁ : PreferentialGraphState 2 := S₀.addVertexAttach 0
  have hdeg0_init : S₀.degree 0 = 1 := by
    rw [PreferentialGraphState.degree_eq]
    simp [S₀]
  have hdeg1_init : S₀.degree 1 = 1 := by
    rw [PreferentialGraphState.degree_eq]
    simp [S₀]
  have hd0 : S₁.degree 0 = 2 := by
    change (S₀.addVertexAttach 0).degree (Fin.castSucc (0 : Fin 2)) = 2
    rw [PreferentialGraphState.degree_addVertexAttach_eq_succ, hdeg0_init]
  have hd1 : S₁.degree 1 = 1 := by
    change (S₀.addVertexAttach 0).degree (Fin.castSucc (1 : Fin 2)) = 1
    rw [PreferentialGraphState.degree_addVertexAttach_eq_of_ne S₀ (by decide : (1 : Fin 2) ≠ 0),
      hdeg1_init]
  have hd2 : S₁.degree 2 = 1 := by
    change (S₀.addVertexAttach 0).degree (Fin.last 2) = 1
    exact PreferentialGraphState.degree_addVertexAttach_last S₀ 0
  have hE₁ : S₁.graph.edgeSet.Nonempty := S₀.edgeSet_nonempty_addVertexAttach 0
  have hsum : ∑ j : Fin (2 + S₁.time), (S₁.degree j : ℝ) ^ α = (2 : ℝ) ^ α + 2 := by
    let f : Fin 3 → ℝ := fun j ↦ (S₁.degree j : ℝ) ^ α
    change ∑ j : Fin 3, f j = (2 : ℝ) ^ α + 2
    rw [Fin.sum_univ_three]
    dsimp [f]
    rw [hd0, hd1, hd2]
    norm_num [Real.one_rpow]
    ring
  have hweight : ∀ i : Fin (2 + S₁.time), preferentialAttachmentWeight α S₁ i =
      (S₁.degree i : ℝ) ^ α / ((2 : ℝ) ^ α + 2) := by
    intro i
    rw [preferentialAttachmentWeight_of_nonempty α hE₁ i, hsum]
  rw [preferentialAttachmentGraphKernel_apply_singleton,
    preferentialAttachmentGraphKernel_apply_singleton,
    preferentialAttachmentGraphKernel_apply_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rw [hweight 0, hd0]; norm_num
  · rw [hweight 1, hd1]; norm_num [Real.one_rpow]
  · rw [hweight 2, hd2]; norm_num [Real.one_rpow]

private noncomputable def degAt (v : ℕ) (S : PreferentialGraphState 2) : ℕ :=
  if h : v < 2 + S.time then S.degree ⟨v, h⟩ else 0

private lemma degAt_eq_degree {v : ℕ} {S : PreferentialGraphState 2} (hv : v < 2 + S.time) :
    degAt v S = S.degree ⟨v, hv⟩ := by
  rw [degAt]
  split_ifs
  rfl

private lemma degAt_of_ge {v : ℕ} {S : PreferentialGraphState 2} (hv : 2 + S.time ≤ v) :
    degAt v S = 0 := by
  rw [degAt]
  exact dite_eq_right_iff.mpr fun hlt ↦ False.elim (not_lt.mpr hv hlt)

private lemma degAt_addVertexAttach_eq_succ {v : ℕ} {S : PreferentialGraphState 2}
    (hv : v < 2 + S.time) :
    degAt v (S.addVertexAttach ⟨v, hv⟩) = degAt v S + 1 := by
  have hv' : v < 2 + (S.addVertexAttach ⟨v, hv⟩).time := by
    rw [PreferentialGraphState.time_addVertexAttach]
    omega
  rw [degAt_eq_degree hv', degAt_eq_degree hv]
  change (S.addVertexAttach ⟨v, hv⟩).degree (Fin.castSucc ⟨v, hv⟩) = S.degree ⟨v, hv⟩ + 1
  exact PreferentialGraphState.degree_addVertexAttach_eq_succ S ⟨v, hv⟩

private lemma degAt_addVertexAttach_eq_of_ne {v : ℕ} {S : PreferentialGraphState 2}
    (hv : v < 2 + S.time) {i : Fin (2 + S.time)} (hiv : i.1 ≠ v) :
    degAt v (S.addVertexAttach i) = degAt v S := by
  have hv' : v < 2 + (S.addVertexAttach i).time := by
    rw [PreferentialGraphState.time_addVertexAttach]
    omega
  rw [degAt_eq_degree hv', degAt_eq_degree hv]
  have hne : (⟨v, hv⟩ : Fin (2 + S.time)) ≠ i := fun h ↦ hiv (congrArg Fin.val h).symm
  change (S.addVertexAttach i).degree (Fin.castSucc ⟨v, hv⟩) = S.degree ⟨v, hv⟩
  exact PreferentialGraphState.degree_addVertexAttach_eq_of_ne S hne

private lemma degAt_addVertexAttach_last {S : PreferentialGraphState 2}
    (i : Fin (2 + S.time)) :
    degAt (2 + S.time) (S.addVertexAttach i) = 1 := by
  have hv' : 2 + S.time < 2 + (S.addVertexAttach i).time := by
    rw [PreferentialGraphState.time_addVertexAttach]
    omega
  rw [degAt_eq_degree hv']
  change (S.addVertexAttach i).degree (Fin.last (2 + S.time)) = 1
  exact PreferentialGraphState.degree_addVertexAttach_last S i

private lemma degAt_addVertexAttach_of_gt {v : ℕ} {S : PreferentialGraphState 2}
    (hv : 2 + S.time < v) (i : Fin (2 + S.time)) :
    degAt v (S.addVertexAttach i) = 0 := by
  refine degAt_of_ge ?_
  rw [PreferentialGraphState.time_addVertexAttach]
  omega

private noncomputable def mgfAt (v : ℕ) (S : PreferentialGraphState 2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (degAt v S))

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos (1 / 2)
  have hrec : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hrec] at hhalf
  have hle2 : Real.exp (1 / 2) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hhalf hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    linarith
  have hsq : Real.exp 1 = (Real.exp (1 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith

private lemma lintegral_mgfAt_step_le (v : ℕ) {S : PreferentialGraphState 2} {t : ℕ}
    (ht : S.time = t) :
    ∫⁻ S', mgfAt v S' ∂(preferentialAttachmentGraphKernel 2 (by decide) 0 S) ≤
      if v < 2 + t then
        ENNReal.ofReal (((t + 5 : ℝ)) / ((t + 2 : ℝ))) * mgfAt v S
      else
        ENNReal.ofReal (Real.exp 1) := by
  rw [preferentialAttachmentGraphKernel_apply, preferentialAttachmentStepPMF_eq_map,
    ← PMF.toMeasure_map _ _ (measurable_of_countable S.addVertexAttach),
    lintegral_map (measurable_of_countable (mgfAt v))
      (measurable_of_countable S.addVertexAttach),
    lintegral_countable']
  have hp : ∀ i : Fin (2 + S.time),
      (PMF.ofFintype (fun j ↦ ENNReal.ofReal (preferentialAttachmentWeight 0 S j))
        (preferentialAttachmentIndex_sum_eq_one 2 (by decide) 0 S)).toMeasure {i} =
        ENNReal.ofReal ((2 + t : ℝ)⁻¹) := by
    intro i
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
      preferentialAttachmentWeight_zero S (Nat.add_pos_left (by decide) S.time), ht]
    norm_num
  simp_rw [hp, tsum_fintype, mul_comm (mgfAt v _)]
  have hinv_nonneg : (0 : ℝ) ≤ (2 + t : ℝ)⁻¹ := by positivity
  have hpos_t : (0 : ℝ) < (2 + t : ℝ) := by positivity
  split_ifs with hv
  · have hvS : v < 2 + S.time := ht ▸ hv
    let vFin : Fin (2 + S.time) := ⟨v, hvS⟩
    have hsum :
        (∑ i : Fin (2 + S.time), ENNReal.ofReal ((2 + t : ℝ)⁻¹) *
          mgfAt v (S.addVertexAttach i)) =
        ENNReal.ofReal ((2 + t : ℝ)⁻¹ *
          ∑ i : Fin (2 + S.time), Real.exp (degAt v (S.addVertexAttach i))) := by
      simp_rw [mgfAt, ← ENNReal.ofReal_mul hinv_nonneg]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.mul_sum]
    rw [hsum, mgfAt, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsplit :
        ∑ i : Fin (2 + S.time), Real.exp (degAt v (S.addVertexAttach i)) =
          Real.exp (degAt v (S.addVertexAttach vFin)) +
          ∑ i ∈ Finset.univ.erase vFin, Real.exp (degAt v (S.addVertexAttach i)) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ vFin)).symm
    have hrest :
        ∑ i ∈ Finset.univ.erase vFin, Real.exp (degAt v (S.addVertexAttach i)) =
          ((2 + S.time - 1 : ℕ) : ℝ) * Real.exp (degAt v S) := by
      have hcongr :
          ∑ i ∈ Finset.univ.erase vFin, Real.exp (degAt v (S.addVertexAttach i)) =
            ∑ _i ∈ Finset.univ.erase vFin, Real.exp (degAt v S) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ vFin := (Finset.mem_erase.mp hi).1
        have hne' : i.1 ≠ v := fun heq ↦ hne (Fin.ext heq)
        rw [degAt_addVertexAttach_eq_of_ne hvS hne']
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ vFin),
        Finset.card_fin, nsmul_eq_mul]
    rw [hsplit, hrest, degAt_addVertexAttach_eq_succ hvS]
    push_cast
    have hcast : ((2 + S.time - 1 : ℕ) : ℝ) = (t + 1 : ℝ) := by
      rw [ht]
      have hsub : 2 + t - 1 = t + 1 := by omega
      rw [hsub]
      push_cast
      ring
    rw [hcast]
    have hexp_succ : Real.exp ((degAt v S : ℝ) + 1) =
        Real.exp 1 * Real.exp (degAt v S) := by
      rw [add_comm (degAt v S : ℝ) 1, Real.exp_add]
    rw [hexp_succ]
    have h4 : Real.exp 1 ≤ 4 := exp_one_le_four
    have hexp_pos : 0 ≤ Real.exp (degAt v S) := (Real.exp_pos _).le
    have hbound : Real.exp 1 * Real.exp (degAt v S) + (t + 1 : ℝ) * Real.exp (degAt v S) ≤
        (t + 5 : ℝ) * Real.exp (degAt v S) := by
      nlinarith
    calc
      (2 + (t : ℝ))⁻¹ *
          (Real.exp 1 * Real.exp (degAt v S) + (t + 1 : ℝ) * Real.exp (degAt v S))
        ≤ (2 + (t : ℝ))⁻¹ * ((t + 5 : ℝ) * Real.exp (degAt v S)) :=
          mul_le_mul_of_nonneg_left hbound hinv_nonneg
      _ = (t + 5 : ℝ) / (t + 2 : ℝ) * Real.exp (degAt v S) := by ring
  · have hvS : 2 + S.time ≤ v := ht ▸ not_lt.mp hv
    have hle : ∀ i : Fin (2 + S.time),
        ENNReal.ofReal ((2 + t : ℝ)⁻¹) * mgfAt v (S.addVertexAttach i) ≤
          ENNReal.ofReal ((2 + t : ℝ)⁻¹ * Real.exp 1) := by
      intro i
      rw [mgfAt, ← ENNReal.ofReal_mul hinv_nonneg]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hinv_nonneg)
      rcases eq_or_lt_of_le hvS with rfl | hgt
      · rw [degAt_addVertexAttach_last]
        norm_num
      · rw [degAt_addVertexAttach_of_gt hgt i]
        norm_num
    calc
      ∑ i : Fin (2 + S.time), ENNReal.ofReal ((2 + t : ℝ)⁻¹) * mgfAt v (S.addVertexAttach i)
        ≤ ∑ _i : Fin (2 + S.time), ENNReal.ofReal ((2 + t : ℝ)⁻¹ * Real.exp 1) :=
          Finset.sum_le_sum fun i _ ↦ hle i
      _ = ((2 + t : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 + t : ℝ)⁻¹ * Real.exp 1) := by
          rw [Finset.sum_const, Finset.card_fin, ht, nsmul_eq_mul]
      _ = ENNReal.ofReal (((2 + t : ℕ) : ℝ) * ((2 + t : ℝ)⁻¹ * Real.exp 1)) := by
          rw [← ENNReal.ofReal_natCast (2 + t), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal (Real.exp 1) := by
          congr 1
          push_cast
          rw [← mul_assoc, mul_inv_cancel₀ hpos_t.ne', one_mul]

private lemma lintegral_mgfAt_le (v t : ℕ) :
    ∫⁻ ω, mgfAt v (ω t) ∂(preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
        top_fin_two_edgeSet_nonempty 0) ≤
      ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ))) := by
  let μ := preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
    top_fin_two_edgeSet_nonempty 0
  have hgrow := ae_growing_preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
    top_fin_two_edgeSet_nonempty 0
  induction t with
  | zero =>
    have h₀ : ∀ᵐ ω ∂μ, ω 0 = ⟨0, ⊤⟩ := hgrow.mono fun ω h ↦ h.1
    have hcongr : ∫⁻ ω, mgfAt v (ω 0) ∂μ = mgfAt v ⟨0, ⊤⟩ := by
      rw [lintegral_congr_ae (h₀.mono fun ω hω ↦ by rw [hω]), lintegral_const,
        measure_univ, mul_one]
    rw [hcongr, mgfAt]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdeg_le : degAt v ⟨0, ⊤⟩ ≤ 1 := by
      by_cases hv : v < 2
      · rw [degAt_eq_degree (by simpa using hv), PreferentialGraphState.degree_eq]
        simp
      · rw [degAt_of_ge (by simpa using not_lt.mp hv)]
        decide
    norm_num
    exact_mod_cast hdeg_le
  | succ t ih =>
    let μt := μ.map (fun ω ↦ ω t)
    let κ := preferentialAttachmentGraphKernel 2
      (pos_of_edgeSet_nonempty top_fin_two_edgeSet_nonempty) 0
    have hmeas_t : Measurable fun ω : ℕ → PreferentialGraphState 2 ↦ ω t := measurable_pi_apply t
    have hmeas_pair : Measurable fun ω : ℕ → PreferentialGraphState 2 ↦ (ω t, ω (t + 1)) :=
      hmeas_t.prodMk (measurable_pi_apply (t + 1))
    have hpair := preferentialAttachmentPathLaw_map_pair_succ
      (⊤ : SimpleGraph (Fin 2)) top_fin_two_edgeSet_nonempty 0 t
    have hcomp :
        ∫⁻ ω, mgfAt v (ω (t + 1)) ∂μ =
          ∫⁻ S, (∫⁻ S', mgfAt v S' ∂(κ S)) ∂μt := by
      have h1 :
          ∫⁻ ω, mgfAt v (ω (t + 1)) ∂μ =
            ∫⁻ p : PreferentialGraphState 2 × PreferentialGraphState 2, mgfAt v p.2
              ∂(μ.map (fun ω ↦ (ω t, ω (t + 1)))) := by
        rw [lintegral_map (measurable_of_countable (fun p :
            PreferentialGraphState 2 × PreferentialGraphState 2 ↦ mgfAt v p.2)) hmeas_pair]
      rw [h1, hpair, Measure.lintegral_compProd (measurable_of_countable (fun p :
          PreferentialGraphState 2 × PreferentialGraphState 2 ↦ mgfAt v p.2))]
    have hae_time : ∀ᵐ S ∂μt, S.time = t := by
      have hmset : MeasurableSet {S : PreferentialGraphState 2 | S.time = t} := by trivial
      rw [ae_map_iff hmeas_t.aemeasurable hmset]
      exact hgrow.mono fun ω hω ↦ (hω.2 t).1
    have : IsProbabilityMeasure μt :=
      ⟨by rw [Measure.map_apply hmeas_t MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    rw [hcomp]
    by_cases hv : v < 2 + t
    · have hae_bound :
          ∀ᵐ S ∂μt, ∫⁻ S', mgfAt v S' ∂(κ S) ≤
            ENNReal.ofReal ((t + 5 : ℝ) / (t + 2 : ℝ)) * mgfAt v S := by
        filter_upwards [hae_time] with S hS
        have hstep := lintegral_mgfAt_step_le v hS
        rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hv)] at hstep
        exact hstep
      calc
        ∫⁻ S, (∫⁻ S', mgfAt v S' ∂(κ S)) ∂μt
          ≤ ∫⁻ S, ENNReal.ofReal ((t + 5 : ℝ) / (t + 2 : ℝ)) * mgfAt v S ∂μt :=
            lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal ((t + 5 : ℝ) / (t + 2 : ℝ)) * ∫⁻ S, mgfAt v S ∂μt :=
            lintegral_const_mul _ (measurable_of_countable _)
        _ = ENNReal.ofReal ((t + 5 : ℝ) / (t + 2 : ℝ)) * ∫⁻ ω, mgfAt v (ω t) ∂μ := by
            rw [lintegral_map (measurable_of_countable (mgfAt v)) hmeas_t]
        _ ≤ ENNReal.ofReal ((t + 5 : ℝ) / (t + 2 : ℝ)) *
              ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ENNReal.ofReal (((t + 5 : ℝ) / (t + 2 : ℝ)) *
              ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((Real.exp 1 / 24) *
              (((t + 1 : ℕ) + 2 : ℝ) * ((t + 1 : ℕ) + 3 : ℝ) * ((t + 1 : ℕ) + 4 : ℝ))) := by
            congr 1
            have hne : (t + 2 : ℝ) ≠ 0 := by positivity
            push_cast
            field_simp [hne]
            ring
    · have hae_bound :
          ∀ᵐ S ∂μt, ∫⁻ S', mgfAt v S' ∂(κ S) ≤ ENNReal.ofReal (Real.exp 1) := by
        filter_upwards [hae_time] with S hS
        have hstep := lintegral_mgfAt_step_le v hS
        rw [ite_eq_right_iff.mpr fun hlt ↦ False.elim (hv hlt)] at hstep
        exact hstep
      calc
        ∫⁻ S, (∫⁻ S', mgfAt v S' ∂(κ S)) ∂μt
          ≤ ∫⁻ _S, ENNReal.ofReal (Real.exp 1) ∂μt := lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal (Real.exp 1) := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ENNReal.ofReal ((Real.exp 1 / 24) *
              (((t + 1 : ℕ) + 2 : ℝ) * ((t + 1 : ℕ) + 3 : ℝ) * ((t + 1 : ℕ) + 4 : ℝ))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp_pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
            have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
            have h24 : (24 : ℝ) ≤
                ((t + 1 : ℕ) + 2 : ℝ) * ((t + 1 : ℕ) + 3 : ℝ) * ((t + 1 : ℕ) + 4 : ℝ) := by
              push_cast
              calc
                (24 : ℝ) ≤ 3 * 4 * 5 := by norm_num
                _ ≤ ((t : ℝ) + 1 + 2) * ((t : ℝ) + 1 + 3) * ((t : ℝ) + 1 + 4) := by
                  gcongr <;> linarith
            calc
              Real.exp 1 = (Real.exp 1 / 24) * 24 := by ring
              _ ≤ (Real.exp 1 / 24) *
                    (((t + 1 : ℕ) + 2 : ℝ) * ((t + 1 : ℕ) + 3 : ℝ) *
                      ((t + 1 : ℕ) + 4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left h24 (by positivity)

/-- Sharpness of the superlinear exponent condition `1 < α`: for uniform attachment (`α = 0`)
initialized at `⊤ : SimpleGraph (Fin 2)`, the normalized maximum degree does not converge to `1`
almost surely. -/
theorem preferentialAttachment_not_tendsto_one_of_alpha_zero :
    ¬ ∀ᵐ ω ∂(preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
        top_fin_two_edgeSet_nonempty 0),
      Filter.Tendsto (fun t : ℕ ↦ ((ω t).maxDegree : ℝ) / ((2 + t : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
  intro h_ae
  let μ := preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
    top_fin_two_edgeSet_nonempty 0
  let E : ℕ → Set (ℕ → PreferentialGraphState 2) := fun t ↦ {ω | 2 + t ≤ 2 * (ω t).maxDegree}
  have hE_meas : ∀ t : ℕ, MeasurableSet (E t) := fun t ↦ by
    have hmeas : Measurable fun ω : ℕ → PreferentialGraphState 2 ↦ (ω t).maxDegree :=
      (measurable_of_countable (fun S : PreferentialGraphState 2 ↦ S.maxDegree)).comp
        (measurable_pi_apply t)
    exact measurableSet_le measurable_const (measurable_const.mul hmeas)
  let A : ℕ → Set (ℕ → PreferentialGraphState 2) := fun N ↦ ⋂ t ≥ N, E t
  have hA_meas : ∀ N : ℕ, MeasurableSet (A N) := fun N ↦
    MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦ hE_meas t
  have hA_mono : Monotone A := fun m n hmn ω hω ↦
    Set.mem_iInter₂.mpr fun t ht ↦ Set.mem_iInter₂.mp hω t (hmn.trans ht)
  have hEv : ∀ᵐ ω ∂μ, ω ∈ ⋃ N : ℕ, A N := by
    filter_upwards [h_ae] with ω hω
    have hhalf : ∀ᶠ t : ℕ in Filter.atTop, (1 / 2 : ℝ) <
        ((ω t).maxDegree : ℝ) / ((2 + t : ℕ) : ℝ) :=
      hω.eventually (Ioi_mem_nhds (by norm_num))
    rw [Filter.eventually_atTop] at hhalf
    obtain ⟨N, hN⟩ := hhalf
    refine Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr fun t ht ↦ ?_⟩
    have hdiv := hN t ht
    have hpos : (0 : ℝ) < ((2 + t : ℕ) : ℝ) := by positivity
    have hmul : ((2 + t : ℕ) : ℝ) < 2 * ((ω t).maxDegree : ℝ) := by
      have := (lt_div_iff₀ hpos).mp hdiv
      linarith
    exact_mod_cast hmul.le
  have hUnion : μ (⋃ N : ℕ, A N) = 1 := by
    have hsum := measure_union (μ := μ) disjoint_compl_right (MeasurableSet.iUnion hA_meas).compl
    have hnull : μ (⋃ N : ℕ, A N)ᶜ = 0 := ae_iff.mp hEv
    rw [Set.union_compl_self, measure_univ, hnull, add_zero] at hsum
    exact hsum.symm
  have hSup : ⨆ N : ℕ, μ (A N) = 1 := by
    rw [← hA_mono.measure_iUnion]
    exact hUnion
  have hHalf : (1 / 2 : ℝ≥0∞) < ⨆ N : ℕ, μ (A N) := by
    rw [hSup]
    norm_num
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hHalf
  let t : ℕ := max N 200000
  have htN : N ≤ t := le_max_left N 200000
  have ht200k : 200000 ≤ t := le_max_right N 200000
  have hEt_lb : (1 / 2 : ℝ≥0∞) < μ (E t) :=
    hN.trans_le (measure_mono (Set.iInter₂_subset t htN))
  have hgrow := ae_growing_preferentialAttachmentPathLaw (⊤ : SimpleGraph (Fin 2))
    top_fin_two_edgeSet_nonempty 0
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((2 + (t : ℝ)) / 2))
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hEt_sub : E t ⊆ {ω | (ω t).time ≠ t} ∪
      ⋃ v : Fin (2 + t), {ω | C ≤ mgfAt v.1 (ω t)} := by
    intro ω hω
    by_cases ht_eq : (ω t).time = t
    · right
      obtain ⟨j, hj⟩ := (ω t).exists_maximal_degree_vertex (by omega)
      have hv_lt : j.1 < 2 + t := by
        have hlt := j.isLt
        omega
      refine Set.mem_iUnion.mpr ⟨⟨j.1, hv_lt⟩, ?_⟩
      change ENNReal.ofReal (Real.exp ((2 + (t : ℝ)) / 2)) ≤
        ENNReal.ofReal (Real.exp (degAt j.1 (ω t)))
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hdeg_j : degAt j.1 (ω t) = (ω t).maxDegree := by
        rw [degAt_eq_degree j.isLt]
        exact hj.symm
      rw [hdeg_j]
      have hmem : 2 + t ≤ 2 * (ω t).maxDegree := hω
      have hreal : (2 + (t : ℝ)) ≤ 2 * ((ω t).maxDegree : ℝ) := by exact_mod_cast hmem
      linarith
    · exact Or.inl ht_eq
  have hnull_time : μ {ω | (ω t).time ≠ t} = 0 := by
    rw [← ae_iff]
    exact hgrow.mono fun ω hω ↦ (hω.2 t).1
  have hEt_ub : μ (E t) ≤ ∑ v : Fin (2 + t), μ {ω | C ≤ mgfAt v.1 (ω t)} := by
    calc
      μ (E t) ≤ μ ({ω | (ω t).time ≠ t} ∪ ⋃ v : Fin (2 + t), {ω | C ≤ mgfAt v.1 (ω t)}) :=
          measure_mono hEt_sub
      _ ≤ μ {ω | (ω t).time ≠ t} + μ (⋃ v : Fin (2 + t), {ω | C ≤ mgfAt v.1 (ω t)}) :=
          measure_union_le _ _
      _ = μ (⋃ v : Fin (2 + t), {ω | C ≤ mgfAt v.1 (ω t)}) := by rw [hnull_time, zero_add]
      _ ≤ ∑ v : Fin (2 + t), μ {ω | C ≤ mgfAt v.1 (ω t)} := measure_iUnion_fintype_le _ _
  have hMarkov : ∀ v : Fin (2 + t),
      μ {ω | C ≤ mgfAt v.1 (ω t)} ≤
        ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
          Real.exp ((2 + (t : ℝ)) / 2)) := by
    intro v
    have hmeas_mgf : Measurable fun ω : ℕ → PreferentialGraphState 2 ↦ mgfAt v.1 (ω t) :=
      (measurable_of_countable (fun S : PreferentialGraphState 2 ↦ mgfAt v.1 S)).comp
        (measurable_pi_apply t)
    have hmul := mul_meas_ge_le_lintegral₀ (μ := μ) hmeas_mgf.aemeasurable C
    have hdiv : μ {ω | C ≤ mgfAt v.1 (ω t)} ≤ (∫⁻ ω, mgfAt v.1 (ω t) ∂μ) / C :=
      (ENNReal.le_div_iff_mul_le (Or.inl hC_pos.ne') (Or.inl hC_top)).mpr
        (by rw [mul_comm]; exact hmul)
    refine hdiv.trans ?_
    have ihv := lintegral_mgfAt_le v.1 t
    calc
      (∫⁻ ω, mgfAt v.1 (ω t) ∂μ) / C
        ≤ ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ))) / C :=
          ENNReal.div_le_div_right ihv C
      _ = ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
            Real.exp ((2 + (t : ℝ)) / 2)) := by
          rw [ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  have hsum_ub :
      μ (E t) ≤ ENNReal.ofReal ((2 + (t : ℝ)) * ((Real.exp 1 / 24) *
        ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) / Real.exp ((2 + (t : ℝ)) / 2))) := by
    calc
      μ (E t) ≤ ∑ v : Fin (2 + t), μ {ω | C ≤ mgfAt v.1 (ω t)} := hEt_ub
      _ ≤ ∑ _v : Fin (2 + t),
            ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
              Real.exp ((2 + (t : ℝ)) / 2)) := Finset.sum_le_sum fun v _ ↦ hMarkov v
      _ = ((2 + t : ℕ) : ℝ≥0∞) *
            ENNReal.ofReal ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
              Real.exp ((2 + (t : ℝ)) / 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 + (t : ℝ)) * ((Real.exp 1 / 24) *
            ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) / Real.exp ((2 + (t : ℝ)) / 2))) := by
          rw [← ENNReal.ofReal_natCast (2 + t), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast
          rfl
  have hexp_lb : ((2 + (t : ℝ)) / 10) ^ 5 ≤ Real.exp ((2 + (t : ℝ)) / 2) := by
    have hq : 0 ≤ (2 + (t : ℝ)) / 10 := by positivity
    have h1 : (2 + (t : ℝ)) / 10 ≤ Real.exp ((2 + (t : ℝ)) / 10) := by
      linarith [Real.add_one_le_exp ((2 + (t : ℝ)) / 10)]
    have h5 : ((2 + (t : ℝ)) / 10) ^ 5 ≤ (Real.exp ((2 + (t : ℝ)) / 10)) ^ 5 :=
      pow_le_pow_left₀ hq h1 5
    rwa [← Real.exp_nat_mul,
      show (5 : ℕ) * ((2 + (t : ℝ)) / 10) = (2 + (t : ℝ)) / 2 by ring] at h5
  have hreal_lt :
      (2 + (t : ℝ)) * ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
        Real.exp ((2 + (t : ℝ)) / 2)) < 1 / 2 := by
    have ht_real : (200000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht200k
    have hnum_le :
        (2 + (t : ℝ)) * ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ))) ≤
          (2 / 3 : ℝ) * (t + 2 : ℝ) ^ 4 := by
      have h1 : Real.exp 1 ≤ 4 := exp_one_le_four
      have h2 : (t + 3 : ℝ) ≤ 2 * (t + 2 : ℝ) := by linarith
      have h3 : (t + 4 : ℝ) ≤ 2 * (t + 2 : ℝ) := by linarith
      have h4 : 0 ≤ (t + 2 : ℝ) := by positivity
      have hsq : 0 ≤ (t + 2 : ℝ) ^ 2 := by positivity
      have hcube : (t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ) ≤ 4 * (t + 2 : ℝ) ^ 3 := by
        nlinarith [pow_succ (t + 2 : ℝ) 2]
      have hquad : (2 + (t : ℝ)) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) ≤
          4 * (t + 2 : ℝ) ^ 4 := by
        have hpow4 : (t + 2 : ℝ) ^ 4 = (t + 2 : ℝ) * (t + 2 : ℝ) ^ 3 := by ring
        nlinarith
      nlinarith
    have hpow_pos : 0 < ((2 + (t : ℝ)) / 10) ^ 5 := by positivity
    have hfrac :
        (2 + (t : ℝ)) * ((Real.exp 1 / 24) * ((t + 2 : ℝ) * (t + 3 : ℝ) * (t + 4 : ℝ)) /
          Real.exp ((2 + (t : ℝ)) / 2)) ≤
          ((2 / 3 : ℝ) * (t + 2 : ℝ) ^ 4) / ((2 + (t : ℝ)) / 10) ^ 5 := by
      rw [← mul_div_assoc]
      exact div_le_div₀ (by positivity) hnum_le hpow_pos hexp_lb
    have hsimp : ((2 / 3 : ℝ) * (t + 2 : ℝ) ^ 4) / ((2 + (t : ℝ)) / 10) ^ 5 =
        (200000 / 3 : ℝ) / (t + 2 : ℝ) := by
      have hne : (t + 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hlt : (200000 / 3 : ℝ) / (t + 2 : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  have hEt_lt : μ (E t) < 1 / 2 := by
    refine hsum_ub.trans_lt ?_
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [hhalf_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hreal_lt
  exact absurd (hEt_lb.trans hEt_lt) (lt_irrefl _)

end StandardTheorems

end ProbabilityTheory

end
end


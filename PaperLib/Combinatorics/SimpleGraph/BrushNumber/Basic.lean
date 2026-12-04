module

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Graph Cleaning Processes, Brush Numbers, and Acyclic Orientation Duality

This module develops the sequential undirected and directed brush-cleaning processes on graphs
(McKeil 2007; Messinger–Nowakowski–Prałat 2008), vertex outdegree–indegree brush imbalances, and
the Messinger–Nowakowski–Prałat acyclic-orientation duality theorem:

1. **Undirected sequential brush-cleaning process (`PaperLib.SimpleGraph.CleanStep`,
   `PaperLib.SimpleGraph.CleanAlong`, `PaperLib.SimpleGraph.IsCleaningAllocation`,
   `PaperLib.SimpleGraph.brushNumber`)**:
   one-step and multi-step edge-cleaning relations formulated via `Set.ncard` and
   `SimpleGraph.deleteIncidenceSet` without `[DecidableRel]` parameters; excess brush counts
   `PaperLib.SimpleGraph.cleanExcess`; initiation predicate
   `PaperLib.SimpleGraph.CanInitiateClean` and its minimum-degree threshold
   `PaperLib.SimpleGraph.sInf_sum_canInitiateClean_eq_minDegree`; universal cleaning allocation
   `PaperLib.SimpleGraph.isCleaningAllocation_ncard_neighborSet`; and the finite brush number
   `PaperLib.SimpleGraph.brushNumber` with isomorphism invariance and `minDegree` lower bound.
2. **Directed brush cleaning, vertex imbalance, and reversal symmetry
   (`PaperLib.Digraph.DirectedCleanStep`, `PaperLib.Digraph.brushImbalance`,
   `PaperLib.Digraph.brushSum`, `PaperLib.Digraph.orientedBrushNumber`)**:
   source-initiated directed cleaning steps; exact pointwise characterization
   `PaperLib.Digraph.isDirectedCleaningAllocation_iff_isAcyclic`
   (`D.IsAcyclic ∧ ∀ v, brushImbalance D v ≤ β v`); acyclicity criterion
   `PaperLib.Digraph.exists_isDirectedCleaningAllocation_iff_isAcyclic` and `ℕ∞`-infimum formula
   `PaperLib.Digraph.iInf_sum_isDirectedCleaningAllocation_eq_orientedBrushNumber`;
   absolute-imbalance handshaking identity `PaperLib.Digraph.two_mul_brushSum_eq_sum_natAbs`;
   and converse invariance `PaperLib.Digraph.brushSum_reverse`.
3. **Messinger–Nowakowski–Prałat duality, orientation enumeration, and odd-degree bound
   (`PaperLib.SimpleGraph.brushNumber_eq_inf'_acyclicOrientation`,
   `PaperLib.SimpleGraph.IsOptimalBrushOrientation`)**:
   equivalence between undirected cleaning allocations of `G` and directed cleaning allocations of
   orientations of `G`; duality `brushNumber G = min_{ρ ∈ Acyc(G)} brushSum ρ.toDigraph` and its
   `ℕ∞` orientation infimum; existence and reversal closure of optimal brush orientations; exact
   count `2 ^ #G.edgeFinset` of digraph orientations
   (`PaperLib.SimpleGraph.card_isOrientationOf`); and the odd-degree lower bound
   `PaperLib.SimpleGraph.card_odd_degree_le_two_mul_brushNumber`.

## Main definitions

- `PaperLib.SimpleGraph.CleanStep`, `PaperLib.SimpleGraph.cleanExcess`,
  `PaperLib.SimpleGraph.CleanAlong`, `PaperLib.SimpleGraph.CleanReach`,
  `PaperLib.SimpleGraph.IsCleaningAllocation`, `PaperLib.SimpleGraph.CanInitiateClean`,
  `PaperLib.SimpleGraph.brushNumber`, `PaperLib.SimpleGraph.IsOptimalBrushOrientation`
- `PaperLib.Digraph.DirectedCleanStep`, `PaperLib.Digraph.DirectedCleanAlong`,
  `PaperLib.Digraph.DirectedCleanReach`, `PaperLib.Digraph.IsDirectedCleaningAllocation`,
  `PaperLib.Digraph.brushImbalance`, `PaperLib.Digraph.brushSum`,
  `PaperLib.Digraph.orientedBrushNumber`

## Main results

- `PaperLib.SimpleGraph.sInf_sum_canInitiateClean_eq_minDegree`,
  `PaperLib.SimpleGraph.Connected.sInf_sum_canInitiateClean_eq_minDegree`,
  `PaperLib.SimpleGraph.isCleaningAllocation_ncard_neighborSet`,
  `PaperLib.SimpleGraph.minDegree_le_brushNumber`, `PaperLib.SimpleGraph.Iso.brushNumber_eq`
- `PaperLib.Digraph.coe_brushImbalance_eq_max`,
  `PaperLib.Digraph.isDirectedCleaningAllocation_iff_isAcyclic`,
  `PaperLib.Digraph.exists_isDirectedCleaningAllocation_iff_isAcyclic`,
  `PaperLib.Digraph.iInf_sum_isDirectedCleaningAllocation_eq_orientedBrushNumber`,
  `PaperLib.Digraph.two_mul_brushSum_eq_sum_natAbs`, `PaperLib.Digraph.brushSum_reverse`
- `PaperLib.SimpleGraph.isCleaningAllocation_iff_exists_isOrientationOf`,
  `PaperLib.SimpleGraph.brushNumber_le_brushSum_of_isAcyclic`,
  `PaperLib.SimpleGraph.exists_isOptimalBrushOrientation`,
  `PaperLib.SimpleGraph.brushNumber_eq_inf'_acyclicOrientation`,
  `PaperLib.SimpleGraph.coe_brushNumber_eq_iInf_orientedBrushNumber`,
  `PaperLib.SimpleGraph.card_isOrientationOf`,
  `PaperLib.SimpleGraph.card_odd_degree_le_two_mul_brushNumber`,
  `PaperLib.SimpleGraph.brushNumber_le_card_edgeFinset`

## References

- M.-E. Messinger, R. J. Nowakowski, and P. Prałat, *Cleaning a network with brushes*,
  Theoretical Computer Science (2008), `zbl:1187.68185`.
- N. Alon, P. Prałat, and N. Wormald, *Cleaning regular graphs with brushes*,
  SIAM Journal on Discrete Mathematics (2008), `doi:10.1137/070703053`.
- S. Gaspers, M.-E. Messinger, R. J. Nowakowski, and P. Prałat,
  *Parallel cleaning of a network with brushes*,
  Discrete Applied Mathematics (2009), `doi:10.1016/j.dam.2009.11.003`.
- R. Diestel, *Graph Theory*, Springer (2025), `doi:10.1007/978-3-662-70107-2`.
-/

public section

open Finset Relation

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Undirected Sequential Graph-Cleaning Process -/

section UndirectedCleaning

/-- One undirected sequential brush-cleaning step at vertex `v` (McKeil 2007;
Messinger–Nowakowski–Prałat 2008): vertex `v` has a finite open neighborhood `H.neighborSet v`,
holds at least `(H.neighborSet v).ncard` brushes, deletes all incident dirty edges
(`H' = H.deleteIncidenceSet v`), and transfers one brush along each cleaned edge to every
`H`-neighbor of `v` while leaving non-neighbors unchanged. -/
def CleanStep {V : Type*} (H : SimpleGraph V) (β : V → ℕ) (v : V)
    (H' : SimpleGraph V) (β' : V → ℕ) : Prop :=
  (H.neighborSet v).Finite ∧
    (H.neighborSet v).ncard ≤ β v ∧
    H' = H.deleteIncidenceSet v ∧
    ∀ u : V, (H.Adj v u → β' u = β u + 1) ∧ (¬ H.Adj v u → β' u = β u)

/-- Definitional unfolding of `PaperLib.SimpleGraph.CleanStep`. -/
lemma cleanStep_def {V : Type*} (H : SimpleGraph V) (β : V → ℕ) (v : V)
    (H' : SimpleGraph V) (β' : V → ℕ) :
    CleanStep H β v H' β' =
      ((H.neighborSet v).Finite ∧
        (H.neighborSet v).ncard ≤ β v ∧
        H' = H.deleteIncidenceSet v ∧
        ∀ u : V, (H.Adj v u → β' u = β u + 1) ∧ (¬ H.Adj v u → β' u = β u)) := by rfl

@[grind =]
theorem cleanStep_iff {V : Type*} {H : SimpleGraph V} {β : V → ℕ} {v : V}
    {H' : SimpleGraph V} {β' : V → ℕ} :
    CleanStep H β v H' β' ↔
      (H.neighborSet v).Finite ∧
        (H.neighborSet v).ncard ≤ β v ∧
        H' = H.deleteIncidenceSet v ∧
        ∀ u : V, (H.Adj v u → β' u = β u + 1) ∧ (¬ H.Adj v u → β' u = β u) := .rfl

/-- On a finite vertex type with decidable adjacency, `PaperLib.SimpleGraph.CleanStep` compares
`β v` directly against `H.degree v`. -/
theorem cleanStep_iff_degree {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (β : V → ℕ) (v : V) (H' : SimpleGraph V) (β' : V → ℕ) :
    CleanStep H β v H' β' ↔
      H.degree v ≤ β v ∧
        H' = H.deleteIncidenceSet v ∧
        ∀ u : V, (H.Adj v u → β' u = β u + 1) ∧ (¬ H.Adj v u → β' u = β u) := by
  rw [cleanStep_iff, H.ncard_neighborSet, and_iff_right (Set.toFinite _)]

/-- The number of redundant (excess) brushes at vertex `v` beyond the incident dirty edges of `H`,
defined via extended cardinality `((β v : ℕ∞) - (H.neighborSet v).encard).toNat` so that infinite
open neighborhoods yield `0` excess brushes. -/
noncomputable def cleanExcess {V : Type*} (H : SimpleGraph V) (β : V → ℕ) (v : V) : ℕ :=
  ((β v : ℕ∞) - (H.neighborSet v).encard).toNat

/-- Definitional unfolding of `PaperLib.SimpleGraph.cleanExcess`. -/
lemma cleanExcess_def {V : Type*} (H : SimpleGraph V) (β : V → ℕ) (v : V) :
    cleanExcess H β v = ((β v : ℕ∞) - (H.neighborSet v).encard).toNat := by rfl

/-- When `H.neighborSet v` is finite, `cleanExcess H β v = β v - (H.neighborSet v).ncard`. -/
theorem cleanExcess_of_finite {V : Type*} {H : SimpleGraph V} {v : V}
    (hfin : (H.neighborSet v).Finite) (β : V → ℕ) :
    cleanExcess H β v = β v - (H.neighborSet v).ncard := by
  rw [cleanExcess_def, ← hfin.cast_ncard_eq, ← ENat.natCast_sub, ENat.toNat_natCast]

/-- When `H.neighborSet v` is infinite, `cleanExcess H β v = 0`. -/
@[simp]
theorem cleanExcess_of_infinite {V : Type*} {H : SimpleGraph V} {v : V}
    (hinf : (H.neighborSet v).Infinite) (β : V → ℕ) :
    cleanExcess H β v = 0 := by
  rw [cleanExcess_def, hinf.encard_eq, ENat.sub_top, ENat.toNat_zero]

/-- On a finite vertex type with decidable adjacency, `cleanExcess H β v = β v - H.degree v`. -/
theorem cleanExcess_eq_sub_degree {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (β : V → ℕ) (v : V) :
    cleanExcess H β v = β v - H.degree v := by
  rw [cleanExcess_of_finite (Set.toFinite _), H.ncard_neighborSet]

/-- When `v` cleans its incident edges in `H`, its brush allocation decomposes into the cleaned
degree `(H.neighborSet v).ncard` plus the redundant brushes `cleanExcess H β v`. -/
theorem ncard_neighborSet_add_cleanExcess_of_cleanStep {V : Type*} {H H' : SimpleGraph V}
    {β β' : V → ℕ} {v : V} (h : CleanStep H β v H' β') :
    (H.neighborSet v).ncard + cleanExcess H β v = β v := by
  have hle := h.2.1
  rw [cleanExcess_of_finite h.1]
  omega

/-- Multi-step undirected brush-cleaning process along an explicit vertex cleaning sequence
`l : List V`. -/
inductive CleanAlong {V : Type*} :
    SimpleGraph V → (V → ℕ) → List V → SimpleGraph V → (V → ℕ) → Prop
  | nil (H : SimpleGraph V) (β : V → ℕ) : CleanAlong H β [] H β
  | cons {H H₁ H₂ : SimpleGraph V} {β β₁ β₂ : V → ℕ} {v : V} {l : List V} :
      CleanStep H β v H₁ β₁ → CleanAlong H₁ β₁ l H₂ β₂ → CleanAlong H β (v :: l) H₂ β₂

/-- Definitional characterization of `PaperLib.SimpleGraph.CleanAlong` on the empty list and
`cons`. -/
lemma cleanAlong_def {V : Type*} (H : SimpleGraph V) (β : V → ℕ) (l : List V)
    (H' : SimpleGraph V) (β' : V → ℕ) :
    CleanAlong H β l H' β' ↔
      (l = [] ∧ H' = H ∧ β' = β) ∨
        ∃ v l₁ H₁ β₁, l = v :: l₁ ∧ CleanStep H β v H₁ β₁ ∧ CleanAlong H₁ β₁ l₁ H' β' := by
  constructor
  · intro h
    cases h with
    | nil => exact .inl ⟨rfl, rfl, rfl⟩
    | cons h₁ h₂ => exact .inr ⟨_, _, _, _, rfl, h₁, h₂⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨v, l₁, H₁, β₁, rfl, h₁, h₂⟩)
    · exact .nil _ _
    · exact .cons h₁ h₂

@[simp, grind =]
theorem cleanAlong_nil_iff {V : Type*} {H H' : SimpleGraph V} {β β' : V → ℕ} :
    CleanAlong H β [] H' β' ↔ H' = H ∧ β' = β := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil _ _

@[grind =]
theorem cleanAlong_cons_iff {V : Type*} {H H₂ : SimpleGraph V} {β β₂ : V → ℕ}
    {v : V} {l : List V} :
    CleanAlong H β (v :: l) H₂ β₂ ↔
      ∃ H₁ β₁, CleanStep H β v H₁ β₁ ∧ CleanAlong H₁ β₁ l H₂ β₂ := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨_, _, h₁, h₂⟩
  · rintro ⟨H₁, β₁, h₁, h₂⟩; exact .cons h₁ h₂

/-- Concatenation of multi-step undirected brush-cleaning sequences. -/
theorem CleanAlong.trans {V : Type*} {H H₁ H₂ : SimpleGraph V} {β β₁ β₂ : V → ℕ}
    {l₁ l₂ : List V} (h₁ : CleanAlong H β l₁ H₁ β₁) (h₂ : CleanAlong H₁ β₁ l₂ H₂ β₂) :
    CleanAlong H β (l₁ ++ l₂) H₂ β₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

/-- Every undirected cleaning sequence yields a spanning subgraph `H' ≤ H`. -/
theorem CleanAlong.le {V : Type*} {H H' : SimpleGraph V} {β β' : V → ℕ} {l : List V}
    (h : CleanAlong H β l H' β') : H' ≤ H := by
  induction h with
  | nil => exact le_rfl
  | cons hs _ ih => exact ih.trans (hs.2.2.1 ▸ deleteIncidenceSet_le _ _)

/-- Vertex brush counts are pointwise nondecreasing along any undirected cleaning sequence. -/
theorem CleanAlong.beta_le {V : Type*} {H H' : SimpleGraph V} {β β' : V → ℕ} {l : List V}
    (h : CleanAlong H β l H' β') : β ≤ β' := by
  induction h with
  | nil => exact le_rfl
  | @cons H₀ _ _ β₀ β₁ _ v _ hs _ ih =>
    intro u
    refine le_trans ?_ (ih u)
    by_cases hadj : H₀.Adj v u
    · rw [(hs.2.2.2 u).1 hadj]; exact Nat.le_succ _
    · rw [(hs.2.2.2 u).2 hadj]

/-- Reachability `(H, β) →* (H', β')` under zero or more undirected brush-cleaning steps. -/
def CleanReach {V : Type*} (H : SimpleGraph V) (β : V → ℕ)
    (H' : SimpleGraph V) (β' : V → ℕ) : Prop :=
  ∃ l : List V, CleanAlong H β l H' β'

/-- Definitional unfolding of `PaperLib.SimpleGraph.CleanReach`. -/
lemma cleanReach_def {V : Type*} (H : SimpleGraph V) (β : V → ℕ)
    (H' : SimpleGraph V) (β' : V → ℕ) :
    CleanReach H β H' β' = ∃ l : List V, CleanAlong H β l H' β' := by rfl

@[grind =]
theorem cleanReach_iff {V : Type*} {H H' : SimpleGraph V} {β β' : V → ℕ} :
    CleanReach H β H' β' ↔ ∃ l : List V, CleanAlong H β l H' β' := .rfl

/-- Zero-step reflexivity of `PaperLib.SimpleGraph.CleanReach`. -/
theorem CleanReach.refl {V : Type*} (H : SimpleGraph V) (β : V → ℕ) :
    CleanReach H β H β := ⟨[], .nil H β⟩

/-- Transitivity of `PaperLib.SimpleGraph.CleanReach`. -/
theorem CleanReach.trans {V : Type*} {H H₁ H₂ : SimpleGraph V} {β β₁ β₂ : V → ℕ}
    (h₁ : CleanReach H β H₁ β₁) (h₂ : CleanReach H₁ β₁ H₂ β₂) :
    CleanReach H β H₂ β₂ := by
  obtain ⟨l₁, hl₁⟩ := h₁
  obtain ⟨l₂, hl₂⟩ := h₂
  exact ⟨l₁ ++ l₂, hl₁.trans hl₂⟩

/-- An initial brush allocation `β : V → ℕ` cleans `G` if some finite cleaning sequence deletes all
edges of `G`, reaching `⊥`. -/
def IsCleaningAllocation {V : Type*} (G : SimpleGraph V) (β : V → ℕ) : Prop :=
  ∃ l β', CleanAlong G β l ⊥ β'

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsCleaningAllocation`. -/
lemma isCleaningAllocation_def {V : Type*} (G : SimpleGraph V) (β : V → ℕ) :
    IsCleaningAllocation G β = ∃ l β', CleanAlong G β l ⊥ β' := by rfl

@[grind =]
theorem isCleaningAllocation_iff {V : Type*} {G : SimpleGraph V} {β : V → ℕ} :
    IsCleaningAllocation G β ↔ ∃ l β', CleanAlong G β l ⊥ β' := .rfl

/-- Characterization of `PaperLib.SimpleGraph.IsCleaningAllocation` via
`PaperLib.SimpleGraph.CleanReach`. -/
theorem isCleaningAllocation_iff_cleanReach {V : Type*} {G : SimpleGraph V} {β : V → ℕ} :
    IsCleaningAllocation G β ↔ ∃ β', CleanReach G β ⊥ β' :=
  ⟨fun ⟨l, β', h⟩ ↦ ⟨β', l, h⟩, fun ⟨β', l, h⟩ ↦ ⟨l, β', h⟩⟩

/-- Every brush allocation cleans the edgeless graph `⊥` in zero steps. -/
@[simp]
theorem isCleaningAllocation_bot {V : Type*} (β : V → ℕ) :
    IsCleaningAllocation (⊥ : SimpleGraph V) β :=
  ⟨[], β, .nil ⊥ β⟩

private lemma cleanStep_mono_beta {V : Type*} {H H' : SimpleGraph V} {β₁ β₁' β₂ : V → ℕ}
    {v : V} (hs : CleanStep H β₁ v H' β₁') (hle : β₁ ≤ β₂) :
    ∃ β₂', CleanStep H β₂ v H' β₂' ∧ β₁' ≤ β₂' := by
  classical
  let β₂' : V → ℕ := fun u ↦ if H.Adj v u then β₂ u + 1 else β₂ u
  refine ⟨β₂', ⟨hs.1, hs.2.1.trans (hle v), hs.2.2.1, fun u ↦ ?_⟩, fun u ↦ ?_⟩
  · exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩
  · by_cases hadj : H.Adj v u
    · rw [(hs.2.2.2 u).1 hadj]
      simp only [β₂', ite_eq_left hadj]
      exact Nat.add_le_add_right (hle u) 1
    · rw [(hs.2.2.2 u).2 hadj]; simp only [β₂', ite_eq_right hadj]; exact hle u

/-- Pointwise larger brush allocations follow every cleaning sequence of a smaller allocation. -/
theorem CleanAlong.mono_beta {V : Type*} {H H' : SimpleGraph V} {β₁ β₁' β₂ : V → ℕ}
    {l : List V} (h : CleanAlong H β₁ l H' β₁') (hle : β₁ ≤ β₂) :
    ∃ β₂', CleanAlong H β₂ l H' β₂' ∧ β₁' ≤ β₂' := by
  induction h generalizing β₂ with
  | nil => exact ⟨β₂, .nil _ _, hle⟩
  | cons hs _ ih =>
    obtain ⟨β₂₁, hs₂, hle₁⟩ := cleanStep_mono_beta hs hle
    obtain ⟨β₂', hrest, hle'⟩ := ih hle₁
    exact ⟨β₂', .cons hs₂ hrest, hle'⟩

/-- Cleaning allocations are upward closed under pointwise inequality `β₁ ≤ β₂`. -/
theorem IsCleaningAllocation.mono {V : Type*} {G : SimpleGraph V} {β₁ β₂ : V → ℕ}
    (h : IsCleaningAllocation G β₁) (hle : β₁ ≤ β₂) : IsCleaningAllocation G β₂ := by
  obtain ⟨l, β₁', hl⟩ := h
  obtain ⟨β₂', hl₂, -⟩ := hl.mono_beta hle
  exact ⟨l, β₂', hl₂⟩

end UndirectedCleaning

/-! ### 2. First-Step Initiation Threshold and Finite Brush Number -/

section InitiationAndBrushNumber

/-- An allocation `β : V → ℕ` can initiate a genuine (edge-deleting) first step of cleaning `G` if
some vertex `v` has at least one dirty incident edge (`0 < (G.neighborSet v).ncard`) and at least
`(G.neighborSet v).ncard` brushes. -/
def CanInitiateClean {V : Type*} (G : SimpleGraph V) (β : V → ℕ) : Prop :=
  ∃ v : V, 0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ β v

/-- Definitional unfolding of `PaperLib.SimpleGraph.CanInitiateClean`. -/
lemma canInitiateClean_def {V : Type*} (G : SimpleGraph V) (β : V → ℕ) :
    CanInitiateClean G β =
      ∃ v : V, 0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ β v := by rfl

@[grind =]
theorem canInitiateClean_iff {V : Type*} {G : SimpleGraph V} {β : V → ℕ} :
    CanInitiateClean G β ↔
      ∃ v : V, 0 < (G.neighborSet v).ncard ∧ (G.neighborSet v).ncard ≤ β v := .rfl

/-- Degree characterization of `PaperLib.SimpleGraph.CanInitiateClean` on finite vertex types. -/
theorem canInitiateClean_iff_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (β : V → ℕ) :
    CanInitiateClean G β ↔ ∃ v : V, 0 < G.degree v ∧ G.degree v ≤ β v := by
  simp_rw [canInitiateClean_iff, G.ncard_neighborSet]

/-- Every cleaning allocation of a graph possessing at least one edge initiates a genuine first
cleaning step. -/
theorem IsCleaningAllocation.canInitiateClean {V : Type*} {G : SimpleGraph V}
    {β : V → ℕ} (hβ : IsCleaningAllocation G β) (hadj : ∃ u w : V, G.Adj u w) :
    CanInitiateClean G β := by
  obtain ⟨l, β', hl⟩ := hβ
  have haux : ∀ {H H' : SimpleGraph V} {γ γ' : V → ℕ} {s : List V},
      CleanAlong H γ s H' γ' → H' = ⊥ → (∃ u w : V, H.Adj u w) → CanInitiateClean H γ := by
    intro H H' γ γ' s hc hbot hex
    induction hc with
    | nil =>
      subst hbot
      obtain ⟨_, _, huw⟩ := hex
      exact False.elim huw
    | @cons H₀ H₁ _ γ₀ γ₁ _ v _ hs _ ih =>
      rcases Nat.eq_zero_or_pos (H₀.neighborSet v).ncard with hzero | hpos
      · have hempty : H₀.neighborSet v = ∅ :=
          (Set.ncard_eq_zero hs.1).mp hzero
        have hnadj : ∀ u, ¬ H₀.Adj v u := fun u hu ↦ by
          have : u ∈ (∅ : Set V) := hempty ▸ hu
          exact this
        have hH₁ : H₁ = H₀ := by
          rw [hs.2.2.1]
          ext x y
          rw [deleteIncidenceSet_adj]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hxv ↦ hnadj y (hxv ▸ h),
            fun hyv ↦ hnadj x (hyv ▸ h.symm)⟩⟩
        have hγ₁ : γ₁ = γ₀ := funext fun u ↦ (hs.2.2.2 u).2 (hnadj u)
        rw [← hH₁, ← hγ₁]
        exact ih hbot (hH₁ ▸ hex)
      · exact ⟨v, hpos, hs.2.1⟩
  exact haux hl rfl hadj

/-- On any finite graph with positive minimum degree (`0 < G.minDegree`, i.e., nonempty and free of
isolated vertices), the minimum total brush count required to initiate the first cleaning step
equals `G.minDegree`, attained by placing `G.minDegree` brushes at a minimum-degree vertex. -/
theorem sInf_sum_canInitiateClean_eq_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hmin : 0 < G.minDegree) :
    sInf {k : ℕ | ∃ β : V → ℕ, CanInitiateClean G β ∧ ∑ v, β v = k} = G.minDegree := by
  classical
  have hne : Nonempty V := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact Nat.lt_irrefl 0 (G.minDegree_of_subsingleton ▸ hmin)
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  let β₀ : V → ℕ := fun v ↦ if v = v₀ then G.degree v₀ else 0
  have hmem : G.minDegree ∈ {k : ℕ | ∃ β : V → ℕ, CanInitiateClean G β ∧ ∑ v, β v = k} := by
    refine ⟨β₀, (canInitiateClean_iff_degree G β₀).mpr ⟨v₀, hv₀ ▸ hmin, ?_⟩, ?_⟩
    · simp [β₀]
    · simp [β₀, hv₀]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨G.minDegree, hmem⟩ ?_)
  rintro k ⟨β, hβ, rfl⟩
  obtain ⟨v, -, hv⟩ := (canInitiateClean_iff_degree G β).mp hβ
  exact (G.minDegree_le_degree v).trans
    (hv.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)))

/-- On any finite connected graph on at least two vertices, the minimum total number of brushes
required to initiate cleaning equals `G.minDegree`. -/
theorem Connected.sInf_sum_canInitiateClean_eq_minDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    sInf {k : ℕ | ∃ β : V → ℕ, CanInitiateClean G β ∧ ∑ v, β v = k} = G.minDegree := by
  have : Nonempty V := hconn.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine PaperLib.SimpleGraph.sInf_sum_canInitiateClean_eq_minDegree ?_
  refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
  obtain ⟨u, huv⟩ := exists_ne v
  obtain ⟨p⟩ := hconn.preconnected v u
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hvw _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩

/-- Boundary witness on `Fin 3`: on a disconnected graph possessing both an edge `{0, 1}` and an
isolated vertex `2`, `G.minDegree = 0` whereas initiating a genuine cleaning step requires `1`
brush. -/
theorem exists_minDegree_zero_lt_sInf_canInitiateClean :
    ∃ G : SimpleGraph (Fin 3), ∃ _ : DecidableRel G.Adj,
      (∃ u w : Fin 3, G.Adj u w) ∧
        G.minDegree = 0 ∧
        sInf {k : ℕ | ∃ β : Fin 3 → ℕ, CanInitiateClean G β ∧ ∑ v, β v = k} = 1 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]⟩
      loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)⟩ }
  let inst : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))
  refine ⟨G, inst, ⟨0, 1, .inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · have hdeg2 : G.degree 2 = 0 := by decide
    exact Nat.eq_zero_of_le_zero ((G.minDegree_le_degree 2).trans_eq hdeg2)
  · let S := {k : ℕ | ∃ β : Fin 3 → ℕ, CanInitiateClean G β ∧ ∑ v, β v = k}
    have hmem : 1 ∈ S := by
      refine ⟨fun v ↦ if v = 0 then 1 else 0, ?_, by decide⟩
      rw [canInitiateClean_iff_degree]
      exact ⟨0, by decide, by decide⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨1, hmem⟩ ?_)
    rintro k ⟨β, hβ, rfl⟩
    obtain ⟨v, hpos, hv⟩ := (canInitiateClean_iff_degree G β).mp hβ
    have hle : 1 ≤ β v := by omega
    exact hle.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v))

private lemma exists_cleanAlong_of_forall_ncard_le {V : Type*} [Finite V] (H : SimpleGraph V)
    (β : V → ℕ) (l : List V) (hβ : ∀ v ∈ l, (H.neighborSet v).ncard ≤ β v) :
    ∃ H' β', CleanAlong H β l H' β' ∧ ∀ v ∈ l, ∀ w : V, ¬ H'.Adj v w := by
  induction l generalizing H β with
  | nil =>
    exact ⟨H, β, .nil H β, fun _ hv ↦ nomatch hv⟩
  | cons v l ih =>
    classical
    let H₁ := H.deleteIncidenceSet v
    let β₁ : V → ℕ := fun u ↦ if H.Adj v u then β u + 1 else β u
    have hs : CleanStep H β v H₁ β₁ :=
      ⟨Set.toFinite _, hβ v List.mem_cons_self, rfl,
        fun u ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩⟩
    have hβ₁ : ∀ u ∈ l, (H₁.neighborSet u).ncard ≤ β₁ u := by
      intro u hu
      have hsub : H₁.neighborSet u ⊆ H.neighborSet u :=
        fun x hx ↦ deleteIncidenceSet_le H v hx
      have hcard : (H₁.neighborSet u).ncard ≤ (H.neighborSet u).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle_β : β u ≤ β₁ u := by
        dsimp only [β₁]; split_ifs <;> omega
      exact hcard.trans ((hβ u (List.mem_cons_of_mem v hu)).trans hle_β)
    obtain ⟨H', β', hrest, hclean⟩ := ih H₁ β₁ hβ₁
    refine ⟨H', β', .cons hs hrest, fun u hu w hadj ↦ ?_⟩
    rcases List.mem_cons.mp hu with rfl | hul
    · have hadj₁ : H₁.Adj u w := hrest.le hadj
      exact (deleteIncidenceSet_adj.mp hadj₁).2.1 rfl
    · exact hclean u hul w hadj

/-- Allocating `(G.neighborSet v).ncard` brushes to every vertex `v` unconditionally cleans any
simple graph `G` on a finite vertex type `V`. -/
theorem isCleaningAllocation_ncard_neighborSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsCleaningAllocation G (fun v ↦ (G.neighborSet v).ncard) := by
  cases nonempty_fintype V
  classical
  let l : List V := Finset.univ.toList
  obtain ⟨H', β', hc, hclean⟩ :=
    exists_cleanAlong_of_forall_ncard_le G (fun v ↦ (G.neighborSet v).ncard) l fun _ _ ↦ le_rfl
  have hbot : H' = ⊥ := by
    ext u w
    exact iff_of_false (hclean u (Finset.mem_toList.mpr (Finset.mem_univ u)) w) False.elim
  exact ⟨l, β', hbot ▸ hc⟩

/-- The set of total brush sums of cleaning allocations of a finite simple graph `G` is always
nonempty. -/
theorem nonempty_cleaningAllocationSums {V : Type*} [Fintype V] (G : SimpleGraph V) :
    {k : ℕ | ∃ β : V → ℕ, IsCleaningAllocation G β ∧ ∑ v, β v = k}.Nonempty :=
  ⟨∑ v, (G.neighborSet v).ncard, fun v ↦ (G.neighborSet v).ncard,
    isCleaningAllocation_ncard_neighborSet G, rfl⟩

/-- The brush number `b_r(G)` of a simple graph `G` on a finite vertex type `V`: the minimum total
number of brushes `∑ v, β v` over all cleaning allocations `β : V → ℕ` of `G`. -/
noncomputable def brushNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ β : V → ℕ, IsCleaningAllocation G β ∧ ∑ v, β v = k}

/-- Definitional unfolding of `PaperLib.SimpleGraph.brushNumber`. -/
lemma brushNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    brushNumber G = sInf {k : ℕ | ∃ β : V → ℕ, IsCleaningAllocation G β ∧ ∑ v, β v = k} := by rfl

/-- Every finite simple graph `G` admits an optimal cleaning allocation `β` with
`∑ v, β v = brushNumber G`. -/
theorem exists_isCleaningAllocation_sum_eq_brushNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ β : V → ℕ, IsCleaningAllocation G β ∧ ∑ v, β v = brushNumber G :=
  Nat.sInf_mem (nonempty_cleaningAllocationSums G)

/-- Every cleaning allocation `β` of `G` has total brush sum at least `brushNumber G`. -/
theorem brushNumber_le_sum_of_isCleaningAllocation {V : Type*} [Fintype V] {G : SimpleGraph V}
    {β : V → ℕ} (hβ : IsCleaningAllocation G β) :
    brushNumber G ≤ ∑ v, β v :=
  Nat.sInf_le ⟨β, hβ, rfl⟩

/-- The brush number of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem brushNumber_bot {V : Type*} [Fintype V] :
    brushNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero <|
    (brushNumber_le_sum_of_isCleaningAllocation (isCleaningAllocation_bot 0)).trans_eq (by simp)

/-- A finite simple graph has brush number `0` if and only if it has no edges (`G = ⊥`). -/
@[simp]
theorem brushNumber_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} :
    brushNumber G = 0 ↔ G = ⊥ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ brushNumber_bot⟩
  obtain ⟨β, hβ, hsum⟩ := exists_isCleaningAllocation_sum_eq_brushNumber G
  rw [h0] at hsum
  by_contra hne
  have hadj : ∃ u w : V, G.Adj u w := by
    by_contra hall
    push Not at hall
    exact hne (_root_.SimpleGraph.ext
      (funext₂ fun u w ↦ propext (iff_of_false (hall u w) False.elim)))
  obtain ⟨v, hpos, hv⟩ := hβ.canInitiateClean hadj
  have hβv : β v ≤ ∑ u, β u := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  omega

/-- The minimum degree `G.minDegree` is unconditionally a lower bound for `brushNumber G`. -/
theorem minDegree_le_brushNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.minDegree ≤ brushNumber G := by
  rcases Nat.eq_zero_or_pos G.minDegree with h0 | hpos
  · omega
  · have hne : Nonempty V := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      exact Nat.lt_irrefl 0 (G.minDegree_of_subsingleton ▸ hpos)
    obtain ⟨v₀⟩ := hne
    have hdeg : 0 < G.degree v₀ := hpos.trans_le (G.minDegree_le_degree v₀)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree v₀ ▸ hdeg)
    obtain ⟨β, hβ, hsum⟩ := exists_isCleaningAllocation_sum_eq_brushNumber G
    obtain ⟨v, -, hv⟩ :=
      (canInitiateClean_iff_degree G β).mp
        (hβ.canInitiateClean ⟨v₀, w, (G.mem_neighborFinset v₀ w).mp hw⟩)
    exact (G.minDegree_le_degree v).trans
      (hv.trans ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans_eq
        hsum))

private lemma comap_cleanStep {V W : Type*} (e : V ≃ W) {H H' : SimpleGraph V}
    {β β' : V → ℕ} {v : V} (hs : CleanStep H β v H' β') :
    CleanStep (H.comap e.symm) (β ∘ e.symm) (e v) (H'.comap e.symm) (β' ∘ e.symm) := by
  have himg : (H.comap e.symm).neighborSet (e v) = e '' H.neighborSet v := by
    ext w
    simp only [mem_neighborSet, comap_adj, e.symm_apply_apply, Set.mem_image]
    exact ⟨fun h ↦ ⟨e.symm w, h, e.apply_symm_apply w⟩,
      fun ⟨u, hu, heu⟩ ↦ by subst heu; simpa using hu⟩
  refine ⟨himg ▸ hs.1.image e, ?_, ?_, fun w ↦ ?_⟩
  · rw [himg, Set.ncard_image_of_injective _ e.injective]
    simpa using hs.2.1
  · ext x y
    simp [hs.2.2.1, deleteIncidenceSet_adj, e.symm_apply_eq]
  · simpa [comap_adj] using hs.2.2.2 (e.symm w)

private lemma comap_cleanAlong {V W : Type*} (e : V ≃ W) {H H' : SimpleGraph V}
    {β β' : V → ℕ} {l : List V} (h : CleanAlong H β l H' β') :
    CleanAlong (H.comap e.symm) (β ∘ e.symm) (l.map e) (H'.comap e.symm) (β' ∘ e.symm) := by
  induction h with
  | nil => exact .nil _ _
  | cons hs _ ih => exact .cons (comap_cleanStep e hs) ih

private lemma comap_symm_eq_of_iso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : G₁.comap e.toEquiv.symm = G₂ := by
  ext x y
  exact e.symm.map_rel_iff

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.IsCleaningAllocation`. -/
theorem Iso.isCleaningAllocation_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) {β : W → ℕ} :
    IsCleaningAllocation G₁ (β ∘ e) ↔ IsCleaningAllocation G₂ β := by
  constructor
  · rintro ⟨l, β', hl⟩
    have hm := comap_cleanAlong e.toEquiv hl
    rw [comap_symm_eq_of_iso e] at hm
    have hcomp : (β ∘ e) ∘ e.toEquiv.symm = β :=
      funext fun w ↦ congrArg β (e.toEquiv.apply_symm_apply w)
    rw [hcomp] at hm
    exact ⟨l.map e.toEquiv, β' ∘ e.toEquiv.symm, hm⟩
  · rintro ⟨l, β', hl⟩
    have hm := comap_cleanAlong e.symm.toEquiv hl
    rw [comap_symm_eq_of_iso e.symm] at hm
    exact ⟨l.map e.symm.toEquiv, β' ∘ e.symm.toEquiv.symm, hm⟩

/-- Graph isomorphisms preserve the brush number `PaperLib.SimpleGraph.brushNumber`. -/
theorem Iso.brushNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    brushNumber G₁ = brushNumber G₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨β, hβ, hsum⟩ := exists_isCleaningAllocation_sum_eq_brushNumber G₂
    refine (brushNumber_le_sum_of_isCleaningAllocation
      ((Iso.isCleaningAllocation_iff e).mpr hβ)).trans_eq ?_
    exact (e.toEquiv.sum_comp β).trans hsum
  · obtain ⟨β, hβ, hsum⟩ := exists_isCleaningAllocation_sum_eq_brushNumber G₁
    refine (brushNumber_le_sum_of_isCleaningAllocation
      ((Iso.isCleaningAllocation_iff e.symm).mpr hβ)).trans_eq ?_
    exact (e.symm.toEquiv.sum_comp β).trans hsum

end InitiationAndBrushNumber

end PaperLib.SimpleGraph

namespace PaperLib.Digraph

open _root_.Digraph _root_.SimpleGraph

/-! ### 3. Directed Brush-Cleaning Process and Vertex Imbalance -/

section DirectedCleaning

/-- One directed brush-cleaning step at a source vertex `v` of `D`: no arc enters `v`, vertex `v`
has a finite out-neighborhood `D.outNeighborSet v` and holds at least `(D.outNeighborSet v).ncard`
brushes, all outgoing arcs from `v` are deleted (`D' = ⟨fun x y ↦ D.Adj x y ∧ x ≠ v⟩`), and one
brush is forwarded along each outgoing arc from `v` to its head. -/
def DirectedCleanStep {V : Type*} (D : Digraph V) (β : V → ℕ) (v : V)
    (D' : Digraph V) (β' : V → ℕ) : Prop :=
  (∀ u : V, ¬ D.Adj u v) ∧
    (D.outNeighborSet v).Finite ∧
    (D.outNeighborSet v).ncard ≤ β v ∧
    D' = ⟨fun x y ↦ D.Adj x y ∧ x ≠ v⟩ ∧
    ∀ u : V, (D.Adj v u → β' u = β u + 1) ∧ (¬ D.Adj v u → β' u = β u)

/-- Definitional unfolding of `PaperLib.Digraph.DirectedCleanStep`. -/
lemma directedCleanStep_def {V : Type*} (D : Digraph V) (β : V → ℕ) (v : V)
    (D' : Digraph V) (β' : V → ℕ) :
    DirectedCleanStep D β v D' β' =
      ((∀ u : V, ¬ D.Adj u v) ∧
        (D.outNeighborSet v).Finite ∧
        (D.outNeighborSet v).ncard ≤ β v ∧
        D' = ⟨fun x y ↦ D.Adj x y ∧ x ≠ v⟩ ∧
        ∀ u : V, (D.Adj v u → β' u = β u + 1) ∧ (¬ D.Adj v u → β' u = β u)) := by rfl

@[grind =]
theorem directedCleanStep_iff {V : Type*} {D : Digraph V} {β : V → ℕ} {v : V}
    {D' : Digraph V} {β' : V → ℕ} :
    DirectedCleanStep D β v D' β' ↔
      (∀ u : V, ¬ D.Adj u v) ∧
        (D.outNeighborSet v).Finite ∧
        (D.outNeighborSet v).ncard ≤ β v ∧
        D' = ⟨fun x y ↦ D.Adj x y ∧ x ≠ v⟩ ∧
        ∀ u : V, (D.Adj v u → β' u = β u + 1) ∧ (¬ D.Adj v u → β' u = β u) := .rfl

/-- Multi-step directed brush-cleaning process along an explicit vertex sequence `l : List V`. -/
inductive DirectedCleanAlong {V : Type*} :
    Digraph V → (V → ℕ) → List V → Digraph V → (V → ℕ) → Prop
  | nil (D : Digraph V) (β : V → ℕ) : DirectedCleanAlong D β [] D β
  | cons {D D₁ D₂ : Digraph V} {β β₁ β₂ : V → ℕ} {v : V} {l : List V} :
      DirectedCleanStep D β v D₁ β₁ →
        DirectedCleanAlong D₁ β₁ l D₂ β₂ → DirectedCleanAlong D β (v :: l) D₂ β₂

/-- Definitional characterization of `PaperLib.Digraph.DirectedCleanAlong`. -/
lemma directedCleanAlong_def {V : Type*} (D : Digraph V) (β : V → ℕ) (l : List V)
    (D' : Digraph V) (β' : V → ℕ) :
    DirectedCleanAlong D β l D' β' ↔
      (l = [] ∧ D' = D ∧ β' = β) ∨
        ∃ v l₁ D₁ β₁,
          l = v :: l₁ ∧ DirectedCleanStep D β v D₁ β₁ ∧ DirectedCleanAlong D₁ β₁ l₁ D' β' := by
  constructor
  · intro h
    cases h with
    | nil => exact .inl ⟨rfl, rfl, rfl⟩
    | cons h₁ h₂ => exact .inr ⟨_, _, _, _, rfl, h₁, h₂⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨v, l₁, D₁, β₁, rfl, h₁, h₂⟩)
    · exact .nil _ _
    · exact .cons h₁ h₂

@[simp, grind =]
theorem directedCleanAlong_nil_iff {V : Type*} {D D' : Digraph V} {β β' : V → ℕ} :
    DirectedCleanAlong D β [] D' β' ↔ D' = D ∧ β' = β := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil _ _

@[grind =]
theorem directedCleanAlong_cons_iff {V : Type*} {D D₂ : Digraph V} {β β₂ : V → ℕ}
    {v : V} {l : List V} :
    DirectedCleanAlong D β (v :: l) D₂ β₂ ↔
      ∃ D₁ β₁, DirectedCleanStep D β v D₁ β₁ ∧ DirectedCleanAlong D₁ β₁ l D₂ β₂ := by
  constructor
  · intro h; cases h with | cons h₁ h₂ => exact ⟨_, _, h₁, h₂⟩
  · rintro ⟨D₁, β₁, h₁, h₂⟩; exact .cons h₁ h₂

/-- Reachability `(D, β) →* (D', β')` under zero or more directed brush-cleaning steps. -/
def DirectedCleanReach {V : Type*} (D : Digraph V) (β : V → ℕ)
    (D' : Digraph V) (β' : V → ℕ) : Prop :=
  ∃ l : List V, DirectedCleanAlong D β l D' β'

/-- Definitional unfolding of `PaperLib.Digraph.DirectedCleanReach`. -/
lemma directedCleanReach_def {V : Type*} (D : Digraph V) (β : V → ℕ)
    (D' : Digraph V) (β' : V → ℕ) :
    DirectedCleanReach D β D' β' = ∃ l : List V, DirectedCleanAlong D β l D' β' := by rfl

@[grind =]
theorem directedCleanReach_iff {V : Type*} {D D' : Digraph V} {β β' : V → ℕ} :
    DirectedCleanReach D β D' β' ↔ ∃ l : List V, DirectedCleanAlong D β l D' β' := .rfl

/-- An initial brush allocation `β : V → ℕ` cleans a digraph `D` if some finite source-cleaning
sequence deletes all arcs of `D`, reaching `⊥`. -/
def IsDirectedCleaningAllocation {V : Type*} (D : Digraph V) (β : V → ℕ) : Prop :=
  ∃ l β', DirectedCleanAlong D β l ⊥ β'

/-- Definitional unfolding of `PaperLib.Digraph.IsDirectedCleaningAllocation`. -/
lemma isDirectedCleaningAllocation_def {V : Type*} (D : Digraph V) (β : V → ℕ) :
    IsDirectedCleaningAllocation D β = ∃ l β', DirectedCleanAlong D β l ⊥ β' := by rfl

@[grind =]
theorem isDirectedCleaningAllocation_iff {V : Type*} {D : Digraph V} {β : V → ℕ} :
    IsDirectedCleaningAllocation D β ↔ ∃ l β', DirectedCleanAlong D β l ⊥ β' := .rfl

/-- Every brush allocation cleans the empty digraph `⊥` in zero steps. -/
@[simp]
theorem isDirectedCleaningAllocation_bot {V : Type*} (β : V → ℕ) :
    IsDirectedCleaningAllocation (⊥ : Digraph V) β :=
  ⟨[], β, .nil ⊥ β⟩

end DirectedCleaning

section ImbalanceAndCharacterization

variable {V : Type*} [Fintype V]

/-- The positive outdegree–indegree brush imbalance `max(0, d⁺(v) - d⁻(v))` at vertex `v` in a
finite digraph `D`, realized in `ℕ` via truncated subtraction `D.outDegree v - D.inDegree v`. -/
noncomputable def brushImbalance (D : Digraph V) (v : V) : ℕ :=
  D.outDegree v - D.inDegree v

/-- Definitional unfolding of `PaperLib.Digraph.brushImbalance`. -/
lemma brushImbalance_def (D : Digraph V) (v : V) :
    brushImbalance D v = D.outDegree v - D.inDegree v := by rfl

@[simp]
theorem brushImbalance_bot (v : V) : brushImbalance (⊥ : Digraph V) v = 0 := by
  simp [brushImbalance_def]

/-- Integer bridge identity: casting `brushImbalance D v` to `ℤ` equals
`max 0 ((D.outDegree v : ℤ) - D.inDegree v)`. -/
theorem coe_brushImbalance_eq_max (D : Digraph V) (v : V) :
    (brushImbalance D v : ℤ) = max 0 ((D.outDegree v : ℤ) - D.inDegree v) := by
  rw [brushImbalance_def]
  omega

/-- The total brush imbalance `∑ v, max(0, d⁺(v) - d⁻(v))` across all vertices of a finite digraph
`D`. -/
noncomputable def brushSum (D : Digraph V) : ℕ :=
  ∑ v : V, brushImbalance D v

/-- Definitional unfolding of `PaperLib.Digraph.brushSum`. -/
lemma brushSum_def (D : Digraph V) : brushSum D = ∑ v : V, brushImbalance D v := by rfl

@[simp]
theorem brushSum_bot : brushSum (⊥ : Digraph V) = 0 := by
  simp [brushSum_def]

/-- Digraph isomorphisms preserve `PaperLib.Digraph.brushImbalance` at corresponding vertices. -/
theorem Iso.brushImbalance_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) :
    brushImbalance E (φ v) = brushImbalance D v := by
  rw [brushImbalance_def, brushImbalance_def, φ.outDegree_eq, φ.inDegree_eq]

/-- Digraph isomorphisms preserve `PaperLib.Digraph.brushSum`. -/
theorem Iso.brushSum_eq {W : Type*} [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) :
    brushSum E = brushSum D := by
  rw [brushSum_def, brushSum_def, ← φ.toEquiv.sum_comp (fun w ↦ brushImbalance E w)]
  exact Finset.sum_congr rfl fun v _ ↦ Iso.brushImbalance_eq φ v

/-- The oriented brush number `b_r^D ∈ ℕ∞` of a finite digraph `D`: equal to `(brushSum D : ℕ∞)`
when `D` is acyclic and `⊤` (`∞`) when `D` contains a directed cycle. -/
noncomputable def orientedBrushNumber (D : Digraph V) : ℕ∞ := by
  classical exact if D.IsAcyclic then (brushSum D : ℕ∞) else ⊤

/-- Definitional unfolding of `PaperLib.Digraph.orientedBrushNumber` under any
`Decidable D.IsAcyclic` instance. -/
lemma orientedBrushNumber_def (D : Digraph V) [Decidable D.IsAcyclic] :
    orientedBrushNumber D = if D.IsAcyclic then (brushSum D : ℕ∞) else ⊤ := by
  rw [orientedBrushNumber]
  congr

/-- When `D` is acyclic, `orientedBrushNumber D` equals `(brushSum D : ℕ∞)`. -/
theorem orientedBrushNumber_of_isAcyclic {D : Digraph V} (h : D.IsAcyclic) :
    orientedBrushNumber D = (brushSum D : ℕ∞) := by
  classical rw [orientedBrushNumber_def, ite_eq_left h]

/-- When `D` is not acyclic, `orientedBrushNumber D = ⊤`. -/
theorem orientedBrushNumber_of_not_isAcyclic {D : Digraph V} (h : ¬ D.IsAcyclic) :
    orientedBrushNumber D = ⊤ := by
  classical rw [orientedBrushNumber_def, ite_eq_right h]

@[simp]
theorem orientedBrushNumber_bot : orientedBrushNumber (⊥ : Digraph V) = 0 := by
  rw [orientedBrushNumber_of_isAcyclic isAcyclic_bot, brushSum_bot, Nat.cast_zero]

/-- **Absolute-imbalance handshaking identity**: twice `brushSum D` equals the sum of the absolute
degree imbalances `|d⁺(v) - d⁻(v)|` over all vertices of `D`. -/
theorem two_mul_brushSum_eq_sum_natAbs (D : Digraph V) :
    2 * brushSum D = ∑ v : V, ((D.outDegree v : ℤ) - D.inDegree v).natAbs := by
  apply Nat.cast_injective (R := ℤ)
  rw [brushSum_def, Finset.mul_sum, Nat.cast_sum, Nat.cast_sum]
  have hpt : ∀ v : V,
      ((2 * brushImbalance D v : ℕ) : ℤ) =
        (((D.outDegree v : ℤ) - D.inDegree v).natAbs : ℤ) +
          ((D.outDegree v : ℤ) - D.inDegree v) := fun v ↦ by
    rw [Nat.cast_mul, Nat.cast_ofNat, coe_brushImbalance_eq_max]
    omega
  calc
    ∑ v : V, ((2 * brushImbalance D v : ℕ) : ℤ)
        = ∑ v : V, ((((D.outDegree v : ℤ) - D.inDegree v).natAbs : ℤ) +
            ((D.outDegree v : ℤ) - D.inDegree v)) :=
      Finset.sum_congr rfl fun v _ ↦ hpt v
    _ = (∑ v : V, (((D.outDegree v : ℤ) - D.inDegree v).natAbs : ℤ)) +
          ((∑ v : V, (D.outDegree v : ℤ)) - ∑ v : V, (D.inDegree v : ℤ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ v : V, (((D.outDegree v : ℤ) - D.inDegree v).natAbs : ℤ) := by
      have hbal : (∑ v : V, (D.outDegree v : ℤ)) = ∑ v : V, (D.inDegree v : ℤ) := by
        exact_mod_cast D.sum_outDegree_eq_sum_inDegree
      omega

/-- **Reversal symmetry of `PaperLib.Digraph.brushSum`**: reversing every arc of a finite digraph
leaves `brushSum D` unchanged. -/
@[simp]
theorem brushSum_reverse (D : Digraph V) : brushSum D.reverse = brushSum D := by
  have h₁ := two_mul_brushSum_eq_sum_natAbs D.reverse
  have h₂ := two_mul_brushSum_eq_sum_natAbs D
  have heq :
      (∑ v : V, ((D.reverse.outDegree v : ℤ) - D.reverse.inDegree v).natAbs) =
        ∑ v : V, ((D.outDegree v : ℤ) - D.inDegree v).natAbs := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [outDegree_reverse, inDegree_reverse]
    omega
  omega

/-- Reversing all arcs preserves `PaperLib.Digraph.orientedBrushNumber`. -/
@[simp]
theorem orientedBrushNumber_reverse (D : Digraph V) :
    orientedBrushNumber D.reverse = orientedBrushNumber D := by
  by_cases h : D.IsAcyclic
  · rw [orientedBrushNumber_of_isAcyclic h.reverse, orientedBrushNumber_of_isAcyclic h,
      brushSum_reverse]
  · rw [orientedBrushNumber_of_not_isAcyclic (mt isAcyclic_reverse_iff.mp h),
      orientedBrushNumber_of_not_isAcyclic h]

private lemma isAcyclic_of_directedCleanStep {U : Type*} {D D' : Digraph U} {β β' : U → ℕ}
    {v : U} (hs : DirectedCleanStep D β v D' β') (hacyc : D'.IsAcyclic) : D.IsAcyclic := by
  have hnot_to_v : ∀ x : U, ¬ TransGen D.Adj x v := by
    intro x hxv
    obtain ⟨u, -, huv⟩ := TransGen.tail'_iff.mp hxv
    exact hs.1 u huv
  have hlift : ∀ {x y : U}, x ≠ v → TransGen D.Adj x y → TransGen D'.Adj x y := by
    intro x y hxv hxy
    induction hxy with
    | single hadj =>
      rw [hs.2.2.2.1]; exact .single ⟨hadj, hxv⟩
    | @tail z w hxz hzw ih =>
      have hzv : z ≠ v := fun heq ↦ hnot_to_v x (heq ▸ hxz)
      have hzw' : D'.Adj z w := by rw [hs.2.2.2.1]; exact ⟨hzw, hzv⟩
      exact ih.tail hzw'
  intro w hww
  rcases eq_or_ne w v with rfl | hwv
  · exact hnot_to_v w hww
  · exact hacyc w (hlift hwv hww)

private lemma brushImbalance_step_invariant {D D' : Digraph V} {β β' : V → ℕ} {v : V}
    (hs : DirectedCleanStep D β v D' β') :
    brushImbalance D v ≤ β v ∧
      ∀ u : V, u ≠ v →
        D'.outDegree u = D.outDegree u ∧ β' u + D'.inDegree u = β u + D.inDegree u := by
  have hin0 : D.inDegree v = 0 := inDegree_eq_zero_iff.mpr hs.1
  have hout_le : D.outDegree v ≤ β v := by rw [outDegree_def]; exact hs.2.2.1
  refine ⟨by rw [brushImbalance_def, hin0]; omega, fun u huv ↦ ⟨?_, ?_⟩⟩
  · rw [outDegree_def, outDegree_def]
    congr 1; ext y
    simp [hs.2.2.2.1, huv]
  · by_cases hadj : D.Adj v u
    · rw [(hs.2.2.2.2 u).1 hadj]
      have hset : D.inNeighborSet u = insert v (D'.inNeighborSet u) := by
        ext x
        simp only [mem_inNeighborSet_iff, hs.2.2.2.1, Set.mem_insert_iff]
        exact ⟨fun hxu ↦ (eq_or_ne x v).elim .inl fun hxv ↦ .inr ⟨hxu, hxv⟩,
          fun h ↦ h.elim (fun hxv ↦ hxv ▸ hadj) fun hx ↦ hx.1⟩
      have hnotMem : v ∉ D'.inNeighborSet u := by simp [hs.2.2.2.1]
      have hdeg : D.inDegree u = D'.inDegree u + 1 := by
        rw [inDegree_def, inDegree_def, hset, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]
      omega
    · rw [(hs.2.2.2.2 u).2 hadj]
      have hdeg : D'.inDegree u = D.inDegree u := by
        rw [inDegree_def, inDegree_def]
        congr 1; ext x
        simp only [mem_inNeighborSet_iff, hs.2.2.2.1, and_iff_left_iff_imp]
        rintro hxu rfl
        exact hadj hxu
      omega

/-- **Exact pointwise characterization of directed cleaning allocations**: on a finite vertex type,
`β` cleans a digraph `D` if and only if `D` is acyclic and `brushImbalance D v ≤ β v` for every
vertex `v`. -/
theorem isDirectedCleaningAllocation_iff_isAcyclic {D : Digraph V} {β : V → ℕ} :
    IsDirectedCleaningAllocation D β ↔ D.IsAcyclic ∧ ∀ v : V, brushImbalance D v ≤ β v := by
  constructor
  · rintro ⟨l, β', hl⟩
    have haux : ∀ {E E' : Digraph V} {γ γ' : V → ℕ} {s : List V},
        DirectedCleanAlong E γ s E' γ' → E' = ⊥ →
          E.IsAcyclic ∧ ∀ u : V, brushImbalance E u ≤ γ u := by
      intro E E' γ γ' s hc hbot
      induction hc with
      | nil =>
        subst hbot
        exact ⟨isAcyclic_bot, fun u ↦ by simp⟩
      | @cons E₀ E₁ _ γ₀ γ₁ _ v _ hs _ ih =>
        obtain ⟨hacyc₁, himb₁⟩ := ih hbot
        obtain ⟨hv_le, hinv⟩ := brushImbalance_step_invariant hs
        refine ⟨isAcyclic_of_directedCleanStep hs hacyc₁, fun u ↦ ?_⟩
        rcases eq_or_ne u v with rfl | huv
        · exact hv_le
        · obtain ⟨hout, hsum⟩ := hinv u huv
          have hu₁ := himb₁ u
          rw [brushImbalance_def] at hu₁ ⊢
          omega
    exact haux hl rfl
  · rintro ⟨hacycD, himbD⟩
    refine Nat.strongRecOn (motive := fun n ↦
      ∀ (E : Digraph V) (γ : V → ℕ), E.arcCount = n →
        E.IsAcyclic → (∀ u : V, brushImbalance E u ≤ γ u) →
          IsDirectedCleaningAllocation E γ)
      D.arcCount (fun n ih E γ hcard hacyc himb ↦ ?_) D β rfl hacycD himbD
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [arcCount_eq_zero_iff.mp hcard]
      exact isDirectedCleaningAllocation_bot γ
    · classical
      obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
      obtain ⟨x₀, y₀, hxy₀⟩ := arcCount_pos_iff.mp (hcard ▸ hpos)
      let S : Finset (Fin (Fintype.card V)) :=
        Finset.univ.filter fun k ↦ ∃ y : V, E.Adj (σ.symm k) y
      have hSne : S.Nonempty := ⟨σ x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y₀, by simpa⟩⟩
      let k₀ := S.min' hSne
      have hk₀ : k₀ ∈ S := Finset.min'_mem S hSne
      let v : V := σ.symm k₀
      obtain ⟨y₁, hvy₁⟩ : ∃ y : V, E.Adj v y := (Finset.mem_filter.mp hk₀).2
      have hsource : ∀ u : V, ¬ E.Adj u v := by
        intro u huv
        have huS : σ u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, by simpa⟩
        have hle : k₀ ≤ σ u := Finset.min'_le S (σ u) huS
        have hlt : σ u < k₀ := by simpa [v] using hσ huv
        exact not_lt_of_ge hle hlt
      have hin0 : E.inDegree v = 0 := inDegree_eq_zero_iff.mpr hsource
      have hout_le : (E.outNeighborSet v).ncard ≤ γ v := by
        rw [← outDegree_def]
        have hv := himb v
        rw [brushImbalance_def, hin0] at hv
        omega
      let E₁ : Digraph V := ⟨fun x y ↦ E.Adj x y ∧ x ≠ v⟩
      let γ₁ : V → ℕ := fun u ↦ if E.Adj v u then γ u + 1 else γ u
      have hs : DirectedCleanStep E γ v E₁ γ₁ :=
        ⟨hsource, Set.toFinite _, hout_le, rfl,
          fun u ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩⟩
      have hle_E : E₁ ≤ E := fun _ _ h ↦ h.1
      have hlt_arc : E₁.arcCount < n := by
        rw [← hcard, arcCount_def, arcCount_def]
        refine Set.ncard_lt_ncard ⟨fun p hp ↦ hle_E hp, fun hsub ↦ ?_⟩ (Set.toFinite _)
        exact (@hsub (v, y₁) hvy₁).2 rfl
      obtain ⟨-, hinv⟩ := brushImbalance_step_invariant hs
      have himb₁ : ∀ u : V, brushImbalance E₁ u ≤ γ₁ u := by
        intro u
        rcases eq_or_ne u v with rfl | huv
        · have hout0 : E₁.outDegree v = 0 := outDegree_eq_zero_iff.mpr fun w hw ↦ hw.2 rfl
          rw [brushImbalance_def, hout0]; omega
        · obtain ⟨hout, hsum⟩ := hinv u huv
          have hu := himb u
          rw [brushImbalance_def] at hu ⊢
          omega
      obtain ⟨l, γ', hl⟩ := ih E₁.arcCount hlt_arc E₁ γ₁ rfl (hacyc.anti hle_E) himb₁
      exact ⟨v :: l, γ', .cons hs hl⟩

/-- The infimum in `ℕ∞` of `∑ v, β v` over all directed cleaning allocations `β` of `D` equals
`orientedBrushNumber D`. -/
theorem iInf_sum_isDirectedCleaningAllocation_eq_orientedBrushNumber (D : Digraph V) :
    (⨅ (β : V → ℕ) (_ : IsDirectedCleaningAllocation D β), (∑ v, β v : ℕ∞)) =
      orientedBrushNumber D := by
  by_cases hacyc : D.IsAcyclic
  · rw [orientedBrushNumber_of_isAcyclic hacyc]
    refine le_antisymm ?_ ?_
    · have hmem : IsDirectedCleaningAllocation D (brushImbalance D) :=
        isDirectedCleaningAllocation_iff_isAcyclic.mpr ⟨hacyc, fun _ ↦ le_rfl⟩
      refine iInf₂_le_of_le (brushImbalance D) hmem ?_
      rw [← Nat.cast_sum, brushSum_def]
    · refine le_iInf₂ fun β hβ ↦ ?_
      rw [← Nat.cast_sum, Nat.cast_le, brushSum_def]
      exact Finset.sum_le_sum fun v _ ↦ (isDirectedCleaningAllocation_iff_isAcyclic.mp hβ).2 v
  · rw [orientedBrushNumber_of_not_isAcyclic hacyc, iInf_eq_top]
    intro β
    rw [iInf_eq_top]
    intro hβ
    exact absurd (isDirectedCleaningAllocation_iff_isAcyclic.mp hβ).1 hacyc

end ImbalanceAndCharacterization

/-- A finite digraph `D` admits a directed cleaning allocation if and only if `D` is acyclic. -/
theorem exists_isDirectedCleaningAllocation_iff_isAcyclic {V : Type*} [Finite V] {D : Digraph V} :
    (∃ β : V → ℕ, IsDirectedCleaningAllocation D β) ↔ D.IsAcyclic := by
  cases nonempty_fintype V
  exact ⟨fun ⟨_, h⟩ ↦ (isDirectedCleaningAllocation_iff_isAcyclic.mp h).1,
    fun h ↦ ⟨brushImbalance D,
      isDirectedCleaningAllocation_iff_isAcyclic.mpr ⟨h, fun _ ↦ le_rfl⟩⟩⟩

end PaperLib.Digraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 4. Messinger–Nowakowski–Prałat Duality, Orientation Counts, and Degree Parity Bound -/

section Duality

private lemma cleanStep_and_isOrientationOf_of_directedCleanStep {V : Type*}
    {H : SimpleGraph V} {D D' : Digraph V} {β β' : V → ℕ} {v : V}
    (hD : D.IsOrientationOf H) (hs : PaperLib.Digraph.DirectedCleanStep D β v D' β') :
    CleanStep H β v (H.deleteIncidenceSet v) β' ∧
      D'.IsOrientationOf (H.deleteIncidenceSet v) := by
  have hadj_iff : ∀ u : V, H.Adj v u ↔ D.Adj v u :=
    fun u ↦ ⟨fun huv ↦ (hD.adj_or_adj_of_adj huv).resolve_right (hs.1 u), hD.adj_of_adj⟩
  have hset : H.neighborSet v = D.outNeighborSet v := Set.ext hadj_iff
  refine ⟨⟨hset ▸ hs.2.1, hset ▸ hs.2.2.1, rfl, fun u ↦ ?_⟩, ?_⟩
  · simpa [hadj_iff u] using hs.2.2.2.2 u
  · rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext x y
      rw [hs.2.2.2.1]
      simp only [_root_.Digraph.inf_adj, _root_.Digraph.reverse_adj, _root_.Digraph.bot_adj,
        iff_false]
      rintro ⟨⟨hxy, -⟩, hyx, -⟩
      exact hD.isOriented.not_adj_symm hxy hyx
    · ext x y
      rw [hs.2.2.2.1]
      simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj,
        deleteIncidenceSet_adj]
      constructor
      · rintro (⟨hxy, hxv⟩ | ⟨hyx, hyv⟩)
        · exact ⟨hD.adj_of_adj hxy, hxv, fun hyv ↦ hs.1 x (hyv ▸ hxy)⟩
        · exact ⟨(hD.adj_of_adj hyx).symm, fun hxv ↦ hs.1 y (hxv ▸ hyx), hyv⟩
      · rintro ⟨hxy, hxv, hyv⟩
        rcases hD.adj_or_adj_of_adj hxy with hxyD | hyxD
        · exact .inl ⟨hxyD, hxv⟩
        · exact .inr ⟨hyxD, hyv⟩

private lemma cleanAlong_of_directedCleanAlong {V : Type*} {H : SimpleGraph V}
    {D D' : Digraph V} {β β' : V → ℕ} {l : List V}
    (hD : D.IsOrientationOf H) (hc : PaperLib.Digraph.DirectedCleanAlong D β l D' β') :
    ∃ H' : SimpleGraph V, D'.IsOrientationOf H' ∧ CleanAlong H β l H' β' := by
  induction hc generalizing H with
  | nil => exact ⟨H, hD, .nil _ _⟩
  | cons hs _ ih =>
    obtain ⟨hs_undir, hD₁⟩ := cleanStep_and_isOrientationOf_of_directedCleanStep hD hs
    obtain ⟨H', hD', hrest⟩ := ih hD₁
    exact ⟨H', hD', .cons hs_undir hrest⟩

private lemma exists_isOrientationOf_directedCleanAlong_of_cleanAlong {V : Type*}
    {H H' : SimpleGraph V} {β β' : V → ℕ} {l : List V}
    (hc : CleanAlong H β l H' β') (hbot : H' = ⊥) :
    ∃ D : Digraph V, D.IsOrientationOf H ∧ PaperLib.Digraph.DirectedCleanAlong D β l ⊥ β' := by
  induction hc with
  | nil =>
    subst hbot
    exact ⟨⊥, _root_.Digraph.isOrientationOf_bot_iff.mpr rfl, .nil _ _⟩
  | @cons H₀ H₁ _ β₀ β₁ _ v l₁ hs _ ih =>
    obtain ⟨D₁, hD₁, hc₁⟩ := ih hbot
    have hD₁_del : D₁.IsOrientationOf (H₀.deleteIncidenceSet v) := hs.2.2.1 ▸ hD₁
    have hiso_out : ∀ y : V, ¬ D₁.Adj v y :=
      fun y hvy ↦ (deleteIncidenceSet_adj.mp (hD₁_del.adj_of_adj hvy)).2.1 rfl
    have hiso_in : ∀ x : V, ¬ D₁.Adj x v :=
      fun x hxv ↦ (deleteIncidenceSet_adj.mp (hD₁_del.adj_of_adj hxv)).2.2 rfl
    let D : Digraph V := ⟨fun x y ↦ D₁.Adj x y ∨ (x = v ∧ H₀.Adj v y)⟩
    have hD : D.IsOrientationOf H₀ := by
      rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext x y
        simp only [_root_.Digraph.inf_adj, _root_.Digraph.reverse_adj, _root_.Digraph.bot_adj,
          iff_false, not_and, D]
        rintro (hxy | ⟨rfl, hxy⟩) (hyx | ⟨rfl, _⟩)
        · exact hD₁_del.isOriented.not_adj_symm hxy hyx
        · exact hiso_in _ hxy
        · exact hiso_in _ hyx
        · exact H₀.loopless.irrefl _ hxy
      · ext x y
        simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, D]
        constructor
        · rintro ((hxy | ⟨rfl, hxy⟩) | (hyx | ⟨rfl, hyx⟩))
          · exact (deleteIncidenceSet_adj.mp (hD₁_del.adj_of_adj hxy)).1
          · exact hxy
          · exact (deleteIncidenceSet_adj.mp (hD₁_del.adj_of_adj hyx)).1.symm
          · exact hyx.symm
        · intro hxy
          rcases eq_or_ne x v with rfl | hxv
          · exact .inl (.inr ⟨rfl, hxy⟩)
          · rcases eq_or_ne y v with rfl | hyv
            · exact .inr (.inr ⟨rfl, hxy.symm⟩)
            · rcases hD₁_del.adj_or_adj_of_adj (deleteIncidenceSet_adj.mpr ⟨hxy, hxv, hyv⟩) with
                h₁ | h₂
              · exact .inl (.inl h₁)
              · exact .inr (.inl h₂)
    have hadj_v : ∀ u : V, D.Adj v u ↔ H₀.Adj v u := by
      intro u
      simp only [D, true_and]
      exact ⟨fun h ↦ h.elim (fun hvu ↦ (hiso_out u hvu).elim) id, .inr⟩
    have hset : D.outNeighborSet v = H₀.neighborSet v := Set.ext hadj_v
    have hs_dir : PaperLib.Digraph.DirectedCleanStep D β₀ v D₁ β₁ := by
      refine ⟨?_, hset ▸ hs.1, hset ▸ hs.2.1, ?_, fun u ↦ ?_⟩
      · rintro u (huv | ⟨rfl, hvv⟩)
        · exact hiso_in u huv
        · exact H₀.loopless.irrefl u hvv
      · ext x y
        simp only [D]
        exact ⟨fun h ↦ ⟨.inl h, fun hxv ↦ hiso_out y (hxv ▸ h)⟩,
          fun ⟨hor, hxv⟩ ↦ hor.resolve_right fun h ↦ hxv h.1⟩
      · simpa [hadj_v u] using hs.2.2.2 u
    exact ⟨D, hD, .cons hs_dir hc₁⟩

/-- **Universal undirected–directed cleaning correspondence**: on an arbitrary (possibly infinite)
vertex type `V`, a brush allocation `β` cleans a simple graph `G` if and only if `β` is a directed
cleaning allocation of some orientation `D` of `G`. -/
theorem isCleaningAllocation_iff_exists_isOrientationOf {V : Type*} {G : SimpleGraph V}
    {β : V → ℕ} :
    IsCleaningAllocation G β ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ PaperLib.Digraph.IsDirectedCleaningAllocation D β := by
  constructor
  · rintro ⟨l, β', hl⟩
    obtain ⟨D, hD, hlD⟩ := exists_isOrientationOf_directedCleanAlong_of_cleanAlong hl rfl
    exact ⟨D, hD, l, β', hlD⟩
  · rintro ⟨D, hD, l, β', hlD⟩
    obtain ⟨H', hbot_or, hl⟩ := cleanAlong_of_directedCleanAlong hD hlD
    have hH' : H' = ⊥ := by
      rw [← hbot_or.toSimpleGraphInclusive_eq]
      ext u v
      simp [_root_.Digraph.toSimpleGraphInclusive]
    exact ⟨l, β', hH' ▸ hl⟩

section FiniteDuality

variable {V : Type*} [Fintype V]

/-- Every acyclic orientation `D` of a finite simple graph `G` satisfies
`brushNumber G ≤ PaperLib.Digraph.brushSum D`, witnessed by the cleaning allocation
`PaperLib.Digraph.brushImbalance D`. -/
theorem brushNumber_le_brushSum_of_isAcyclic {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G) (hacyc : D.IsAcyclic) :
    brushNumber G ≤ PaperLib.Digraph.brushSum D := by
  have hclean_dir : PaperLib.Digraph.IsDirectedCleaningAllocation D
      (PaperLib.Digraph.brushImbalance D) :=
    PaperLib.Digraph.isDirectedCleaningAllocation_iff_isAcyclic.mpr ⟨hacyc, fun _ ↦ le_rfl⟩
  have hclean : IsCleaningAllocation G (PaperLib.Digraph.brushImbalance D) :=
    isCleaningAllocation_iff_exists_isOrientationOf.mpr ⟨D, hD, hclean_dir⟩
  exact brushNumber_le_sum_of_isCleaningAllocation hclean

/-- A digraph `D` is an optimal brush orientation of `G` if `D` is an acyclic orientation of `G`
attaining `PaperLib.Digraph.brushSum D = brushNumber G`. -/
def IsOptimalBrushOrientation (G : SimpleGraph V) (D : Digraph V) : Prop :=
  D.IsOrientationOf G ∧ D.IsAcyclic ∧ PaperLib.Digraph.brushSum D = brushNumber G

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsOptimalBrushOrientation`. -/
lemma isOptimalBrushOrientation_def (G : SimpleGraph V) (D : Digraph V) :
    IsOptimalBrushOrientation G D =
      (D.IsOrientationOf G ∧ D.IsAcyclic ∧ PaperLib.Digraph.brushSum D = brushNumber G) := by rfl

@[grind =]
theorem isOptimalBrushOrientation_iff {G : SimpleGraph V} {D : Digraph V} :
    IsOptimalBrushOrientation G D ↔
      D.IsOrientationOf G ∧ D.IsAcyclic ∧ PaperLib.Digraph.brushSum D = brushNumber G := .rfl

/-- Every finite simple graph `G` possesses at least one optimal brush orientation. -/
theorem exists_isOptimalBrushOrientation (G : SimpleGraph V) :
    ∃ D : Digraph V, IsOptimalBrushOrientation G D := by
  obtain ⟨β, hβ, hsum⟩ := exists_isCleaningAllocation_sum_eq_brushNumber G
  obtain ⟨D, hD, hDβ⟩ := isCleaningAllocation_iff_exists_isOrientationOf.mp hβ
  obtain ⟨hacyc, himb⟩ := PaperLib.Digraph.isDirectedCleaningAllocation_iff_isAcyclic.mp hDβ
  have hle₁ : brushNumber G ≤ PaperLib.Digraph.brushSum D :=
    brushNumber_le_brushSum_of_isAcyclic hD hacyc
  have hle₂ : PaperLib.Digraph.brushSum D ≤ brushNumber G :=
    (Finset.sum_le_sum fun v _ ↦ himb v).trans_eq hsum
  exact ⟨D, hD, hacyc, le_antisymm hle₂ hle₁⟩

/-- Arc reversal preserves optimality of a brush orientation. -/
theorem IsOptimalBrushOrientation.reverse {G : SimpleGraph V} {D : Digraph V}
    (h : IsOptimalBrushOrientation G D) :
    IsOptimalBrushOrientation G D.reverse :=
  ⟨_root_.Digraph.isOrientationOf_reverse_iff.mpr h.1, h.2.1.reverse,
    (PaperLib.Digraph.brushSum_reverse D).trans h.2.2⟩

/-- **Messinger–Nowakowski–Prałat duality theorem (acyclic orientation form)**: the brush number of
a finite simple graph `G` equals the minimum of `PaperLib.Digraph.brushSum ρ.toDigraph` over all
acyclic orientations `ρ : G.AcyclicOrientation`. -/
theorem brushNumber_eq_inf'_acyclicOrientation (G : SimpleGraph V) :
    brushNumber G =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr G.nonempty_acyclicOrientation)
        (fun ρ : G.AcyclicOrientation ↦ PaperLib.Digraph.brushSum ρ.toDigraph) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun ρ _ ↦ ?_
    exact brushNumber_le_brushSum_of_isAcyclic ρ.isOrientationOf ρ.isAcyclic
  · obtain ⟨D, hD, hacyc, hsum⟩ := exists_isOptimalBrushOrientation G
    let ρ : G.AcyclicOrientation := ⟨D, hD, hacyc⟩
    exact (Finset.inf'_le _ (Finset.mem_univ ρ)).trans_eq hsum

/-- **Messinger–Nowakowski–Prałat duality theorem (`ℕ∞` general orientation form)**: casting
`brushNumber G` to `ℕ∞` equals the infimum of `PaperLib.Digraph.orientedBrushNumber D` over all
digraph orientations `D` of `G`. -/
theorem coe_brushNumber_eq_iInf_orientedBrushNumber (G : SimpleGraph V) :
    (brushNumber G : ℕ∞) =
      ⨅ D : {D : Digraph V // D.IsOrientationOf G},
        PaperLib.Digraph.orientedBrushNumber D.1 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ⟨D, hD⟩ ↦ ?_
    by_cases hacyc : D.IsAcyclic
    · rw [PaperLib.Digraph.orientedBrushNumber_of_isAcyclic hacyc]
      exact Nat.cast_le.mpr (brushNumber_le_brushSum_of_isAcyclic hD hacyc)
    · rw [PaperLib.Digraph.orientedBrushNumber_of_not_isAcyclic hacyc]
      exact le_top
  · obtain ⟨D, hD, hacyc, hsum⟩ := exists_isOptimalBrushOrientation G
    refine iInf_le_of_le ⟨D, hD⟩ ?_
    rw [PaperLib.Digraph.orientedBrushNumber_of_isAcyclic hacyc, hsum]

/-- Fintype instance on the subtype `{D : Digraph V // D.IsOrientationOf G}` of all digraph
orientations of a simple graph `G` on a finite vertex type `V`. -/
noncomputable instance instFintypeIsOrientationOf (G : SimpleGraph V) :
    Fintype {D : Digraph V // D.IsOrientationOf G} := by
  classical infer_instance

/-- Every finite simple graph `G` has exactly `2 ^ G.edgeFinset.card` digraph orientations. -/
theorem card_isOrientationOf (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card {D : Digraph V // D.IsOrientationOf G} = 2 ^ G.edgeFinset.card := by
  let σ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let P (D : Digraph V) (e : Sym2 V) : Prop :=
    ∃ u v : V, e = s(u, v) ∧ σ u < σ v ∧ D.Adj u v
  let toFun : {D : Digraph V // D.IsOrientationOf G} → (G.edgeFinset → Bool) :=
    fun D e ↦ @decide (P D.1 e.1) (Classical.propDecidable _)
  let mkDigraph : (G.edgeFinset → Bool) → Digraph V := fun f ↦
    ⟨fun u v ↦ ∃ h : G.Adj u v,
      if σ u < σ v then f ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ = true
      else f ⟨s(u, v), G.mem_edgeFinset.mpr h⟩ = false⟩
  have hmk : ∀ f : G.edgeFinset → Bool, (mkDigraph f).IsOrientationOf G := by
    intro f
    rw [_root_.Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [_root_.Digraph.inf_adj, _root_.Digraph.reverse_adj, _root_.Digraph.bot_adj,
        iff_false, not_and, mkDigraph]
      rintro ⟨huv, h₁⟩ ⟨hvu, h₂⟩
      have hedge : (⟨s(v, u), G.mem_edgeFinset.mpr hvu⟩ : G.edgeFinset) =
          ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ := Subtype.ext Sym2.eq_swap
      rw [hedge] at h₂
      rcases lt_or_gt_of_ne (σ.injective.ne huv.ne) with hlt | hgt
      · rw [ite_eq_left hlt] at h₁; rw [ite_eq_right (not_lt_of_gt hlt)] at h₂
        exact Bool.false_ne_true (h₂.symm.trans h₁)
      · rw [ite_eq_right (not_lt_of_gt hgt)] at h₁; rw [ite_eq_left hgt] at h₂
        exact Bool.false_ne_true (h₁.symm.trans h₂)
    · ext u v
      simp only [_root_.Digraph.sup_adj, _root_.Digraph.reverse_adj, toDigraph_adj, mkDigraph]
      refine ⟨fun h ↦ h.elim (fun ⟨huv, _⟩ ↦ huv) (fun ⟨hvu, _⟩ ↦ hvu.symm), fun huv ↦ ?_⟩
      have hedge : (⟨s(v, u), G.mem_edgeFinset.mpr huv.symm⟩ : G.edgeFinset) =
          ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩ := Subtype.ext Sym2.eq_swap
      rcases lt_or_gt_of_ne (σ.injective.ne huv.ne) with hlt | hgt
      · cases hf : f ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        · exact .inr ⟨huv.symm, by rw [ite_eq_right (not_lt_of_gt hlt), hedge, hf]⟩
        · exact .inl ⟨huv, by rw [ite_eq_left hlt, hf]⟩
      · cases hf : f ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
        · exact .inl ⟨huv, by rw [ite_eq_right (not_lt_of_gt hgt), hf]⟩
        · exact .inr ⟨huv.symm, by rw [ite_eq_left hgt, hedge, hf]⟩
  let eqv : {D : Digraph V // D.IsOrientationOf G} ≃ (G.edgeFinset → Bool) :=
    { toFun := toFun
      invFun := fun f ↦ ⟨mkDigraph f, hmk f⟩
      left_inv := by
        rintro ⟨D, hD⟩
        ext a b
        simp only [mkDigraph, toFun]
        constructor
        · rintro ⟨hab, hif⟩
          rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with hlt | hgt
          · rw [ite_eq_left hlt, @decide_eq_true_eq _ (Classical.propDecidable _)] at hif
            obtain ⟨u, v, heq, huv_lt, huvD⟩ := hif
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact huvD
            · exact absurd huv_lt (not_lt_of_gt hlt)
          · rw [ite_eq_right (not_lt_of_gt hgt),
              @decide_eq_false_iff_not _ (Classical.propDecidable _)] at hif
            exact (hD.adj_or_adj_of_adj hab).resolve_right fun hba ↦
              hif ⟨b, a, Sym2.eq_swap, hgt, hba⟩
        · intro habD
          have hab : G.Adj a b := hD.adj_of_adj habD
          refine ⟨hab, ?_⟩
          rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with hlt | hgt
          · rw [ite_eq_left hlt, @decide_eq_true_eq _ (Classical.propDecidable _)]
            exact ⟨a, b, rfl, hlt, habD⟩
          · rw [ite_eq_right (not_lt_of_gt hgt),
              @decide_eq_false_iff_not _ (Classical.propDecidable _)]
            rintro ⟨u, v, heq, huv_lt, huvD⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact not_lt_of_gt hgt huv_lt
            · exact hD.isOriented.not_adj_symm habD huvD
      right_inv := by
        intro f
        ext ⟨e, he⟩
        induction e using Sym2.ind with | _ a b =>
        have hab : G.Adj a b := G.mem_edgeFinset.mp he
        dsimp only [toFun]
        rcases lt_or_gt_of_ne (σ.injective.ne hab.ne) with hlt | hgt
        · cases hf : f ⟨s(a, b), he⟩
          · rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
            rintro ⟨u, v, heq, huv_lt, ⟨_, hif⟩⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [ite_eq_left hlt, hf] at hif; exact Bool.false_ne_true hif
            · exact not_lt_of_gt hlt huv_lt
          · rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
            exact ⟨a, b, rfl, hlt, hab, by rw [ite_eq_left hlt, hf]⟩
        · have hswap : (⟨s(b, a), G.mem_edgeFinset.mpr hab.symm⟩ : G.edgeFinset) =
              ⟨s(a, b), he⟩ := Subtype.ext Sym2.eq_swap
          cases hf : f ⟨s(a, b), he⟩
          · rw [@decide_eq_false_iff_not _ (Classical.propDecidable _)]
            rintro ⟨u, v, heq, huv_lt, ⟨_, hif⟩⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact not_lt_of_gt hgt huv_lt
            · rw [ite_eq_left hgt, hswap, hf] at hif; exact Bool.false_ne_true hif
          · rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
            exact ⟨b, a, Sym2.eq_swap, hgt, hab.symm, by rw [ite_eq_left hgt, hswap, hf]⟩ }
  classical
  rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

/-- **Odd-degree lower bound**: the number of odd-degree vertices of a finite simple graph `G` is at
most `2 * brushNumber G`. -/
theorem card_odd_degree_le_two_mul_brushNumber (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v ↦ Odd (G.degree v)).card ≤ 2 * brushNumber G := by
  obtain ⟨D, hD, -, hsum⟩ := exists_isOptimalBrushOrientation G
  rw [← hsum, PaperLib.Digraph.two_mul_brushSum_eq_sum_natAbs D]
  have hodd_pos : ∀ v ∈ Finset.univ.filter (fun v ↦ Odd (G.degree v)),
      1 ≤ ((D.outDegree v : ℤ) - D.inDegree v).natAbs := by
    intro v hv
    have hodd : Odd (G.degree v) := (Finset.mem_filter.mp hv).2
    have hdeg := hD.outDegree_add_inDegree v
    have hne : D.outDegree v ≠ D.inDegree v := by
      intro heq
      rw [← hdeg, heq, ← two_mul] at hodd
      exact Nat.not_even_iff_odd.mpr hodd ⟨D.inDegree v, two_mul _⟩
    omega
  calc
    (Finset.univ.filter fun v ↦ Odd (G.degree v)).card
        = ∑ _v ∈ Finset.univ.filter (fun v ↦ Odd (G.degree v)), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ Odd (G.degree v)),
          ((D.outDegree v : ℤ) - D.inDegree v).natAbs :=
      Finset.sum_le_sum hodd_pos
    _ ≤ ∑ v : V, ((D.outDegree v : ℤ) - D.inDegree v).natAbs :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- The brush number of any finite simple graph `G` never exceeds its number of edges
`#G.edgeFinset`. -/
theorem brushNumber_le_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    brushNumber G ≤ G.edgeFinset.card := by
  obtain ⟨D, hD, -, hsum⟩ := exists_isOptimalBrushOrientation G
  rw [← hsum, ← hD.arcCount_eq_card_edgeFinset, ← D.sum_outDegree_eq_arcCount,
    PaperLib.Digraph.brushSum_def]
  exact Finset.sum_le_sum fun v _ ↦ Nat.sub_le _ _

end FiniteDuality

/-- Infinite-degree boundary witness on `ℕ`: the infinite star centered at `0` has infinitely many
neighbors at `0`, so the zero allocation `(fun _ ↦ 0)` cannot clean it and `cleanExcess` at `0`
evaluates to `0` under any finite allocation `(fun _ ↦ 5)`. -/
theorem not_isCleaningAllocation_zero_and_cleanExcess_infinite_star_nat :
    let G : SimpleGraph ℕ := fromRel (fun a b : ℕ ↦ a = 0 ∧ b ≠ 0)
    ¬ IsCleaningAllocation G (fun _ ↦ 0) ∧
      cleanExcess G (fun _ ↦ 5) 0 = 0 := by
  intro G
  have hinf : (G.neighborSet 0).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ n + 1)
      (fun _ _ h ↦ Nat.succ.inj h) fun n ↦ ?_
    simp [G, fromRel_adj]
  refine ⟨?_, cleanExcess_of_infinite hinf (fun _ ↦ 5)⟩
  rintro ⟨l, β', hc⟩
  cases l with
  | nil =>
    have hbot : (⊥ : SimpleGraph ℕ) = G := (cleanAlong_nil_iff.mp hc).1
    have hadj : G.Adj 0 1 := by simp [G, fromRel_adj]
    rw [← hbot] at hadj
    exact hadj
  | cons v rest =>
    obtain ⟨H₁, β₁, hs, -⟩ := cleanAlong_cons_iff.mp hc
    rcases eq_or_ne v 0 with rfl | hv
    · exact hinf hs.1
    · have hv0 : (0 : ℕ) ∈ G.neighborSet v := by simp [G, fromRel_adj, hv]
      exact Nat.not_lt_zero _ (((Set.ncard_pos hs.1).mpr ⟨0, hv0⟩).trans_le hs.2.1)

end Duality

end PaperLib.SimpleGraph

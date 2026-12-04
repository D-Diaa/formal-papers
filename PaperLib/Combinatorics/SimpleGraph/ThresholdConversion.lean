module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Set.Card

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Irreversible Threshold Conversion Processes on Simple Graphs

This module formalizes the irreversible $k$-threshold conversion process (also known as vertex
$k$-neighbor bootstrap percolation or target set selection) on `SimpleGraph V`, introduced in graph
theory by Dreyer and Roberts:

1. **Step and iterated conversion operators**: `SimpleGraph.thresholdConvStep`,
   `SimpleGraph.thresholdConvIter`, and `SimpleGraph.IsThresholdConvSet`, defined universe
   polymorphically via `Set.encard` on open-neighborhood intersections so no finiteness or
   decidability assumptions are needed on `V`, together with `Set.ncard` and `Finset` bridges.
2. **Deficient-boundary traps and low-degree forced seeds**: any vertex set `R` disjoint from the
   seed set `S` in which every `v ∈ R` has fewer than `k` neighbors outside `R` remains permanently
   uncolored, forcing every vertex of degree strictly less than `k` into any conversion set.
3. **Conversion number and inconvertibility**: `SimpleGraph.thresholdConvNumber` (`C_k(G)`) and
   `SimpleGraph.IsThresholdInconvertible` (`C_k(G) = Nat.card V`) on finite vertex types under
   standard Lean axioms, graph isomorphism invariance, additivity across disjoint unions
   (`SimpleGraph.sum`), `C_0(G) = 0`, and `C_1(G) = 1` on connected graphs.
4. **Cycle graphs**: for `3 ≤ n`, `S` is a $2$-conversion set of `cycleGraph n` if and only if `Sᶜ`
   is an independent set, yielding `C_2(cycleGraph n) = (n + 1) / 2` and $k$-inconvertibility of
   `cycleGraph n` for `3 ≤ k`, together with sharpness at `n = 2`.

## Main declarations

- `SimpleGraph.thresholdConvStep`, `SimpleGraph.thresholdConvIter`,
  `SimpleGraph.IsThresholdConvSet`
- `SimpleGraph.disjoint_thresholdConvIter_of_neighbor_diff_lt`,
  `SimpleGraph.not_isThresholdConvSet_of_neighbor_diff_lt`,
  `SimpleGraph.mem_of_isThresholdConvSet_of_degree_lt`
- `SimpleGraph.thresholdConvNumber`, `SimpleGraph.IsThresholdInconvertible`,
  `SimpleGraph.isThresholdInconvertible_iff_forall_eq_univ`
- `SimpleGraph.Iso.thresholdConvNumber_eq`, `SimpleGraph.thresholdConvNumber_sum`,
  `SimpleGraph.Preconnected.isThresholdConvSet_one_singleton`,
  `SimpleGraph.Connected.thresholdConvNumber_one`
- `SimpleGraph.cycleGraph_isThresholdConvSet_two_iff_isIndepSet_compl`,
  `SimpleGraph.cycleGraph_thresholdConvNumber_two`,
  `SimpleGraph.cycleGraph_isThresholdInconvertible`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Step Operator, Iterates, and Conversion Sets -/

section Process

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- One synchronous step of the irreversible `k`-threshold conversion process on `G`: a vertex is
colored at the next step if it is already in `S` or has at least `k` neighbors in `S`. -/
def thresholdConvStep (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set V :=
  S ∪ {v | (k : ℕ∞) ≤ (G.neighborSet v ∩ S).encard}

/-- Definitional unfolding of `SimpleGraph.thresholdConvStep`. -/
theorem thresholdConvStep_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.thresholdConvStep k S = S ∪ {v | (k : ℕ∞) ≤ (G.neighborSet v ∩ S).encard} := rfl

@[simp, grind =]
theorem mem_thresholdConvStep {k : ℕ} {S : Set V} {v : V} :
    v ∈ G.thresholdConvStep k S ↔ v ∈ S ∨ (k : ℕ∞) ≤ (G.neighborSet v ∩ S).encard := Iff.rfl

/-- Irreversibility: every currently colored vertex remains colored after a threshold step. -/
theorem subset_thresholdConvStep (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    S ⊆ G.thresholdConvStep k S :=
  Set.subset_union_left

/-- Monotonicity of `SimpleGraph.thresholdConvStep` with respect to the colored set. -/
theorem thresholdConvStep_mono (G : SimpleGraph V) (k : ℕ) {S T : Set V} (hST : S ⊆ T) :
    G.thresholdConvStep k S ⊆ G.thresholdConvStep k T := by
  intro v hv
  rcases hv with hv | hv
  · exact Or.inl (hST hv)
  · exact Or.inr (hv.trans (Set.encard_le_encard (Set.inter_subset_inter_right _ hST)))

/-- Antitonicity of `SimpleGraph.thresholdConvStep` in the threshold parameter `k`. -/
theorem thresholdConvStep_anti_threshold (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (S : Set V) : G.thresholdConvStep k₂ S ⊆ G.thresholdConvStep k₁ S := by
  intro v hv
  rw [mem_thresholdConvStep] at hv ⊢
  exact hv.imp_right (Nat.cast_le.mpr hk).trans

@[simp]
theorem thresholdConvStep_univ (G : SimpleGraph V) (k : ℕ) :
    G.thresholdConvStep k Set.univ = Set.univ :=
  Set.eq_univ_of_subset (G.subset_thresholdConvStep k Set.univ) rfl

@[simp]
theorem thresholdConvStep_zero (G : SimpleGraph V) (S : Set V) :
    G.thresholdConvStep 0 S = Set.univ := by
  ext v
  simp

/-- Characterization of `SimpleGraph.thresholdConvStep` via `Set.ncard` on finite vertex types. -/
theorem mem_thresholdConvStep_ncard [Finite V] {k : ℕ} {S : Set V} {v : V} :
    v ∈ G.thresholdConvStep k S ↔ v ∈ S ∨ k ≤ (G.neighborSet v ∩ S).ncard := by
  rw [mem_thresholdConvStep, ← (Set.toFinite (G.neighborSet v ∩ S)).cast_ncard_eq, Nat.cast_le]

/-- Characterization of `SimpleGraph.thresholdConvStep` via `SimpleGraph.neighborFinset` on
`Fintype` vertex types. -/
theorem mem_thresholdConvStep_finset [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    {k : ℕ} {S : Finset V} {v : V} :
    v ∈ G.thresholdConvStep k (S : Set V) ↔ v ∈ S ∨ k ≤ (G.neighborFinset v ∩ S).card := by
  rw [mem_thresholdConvStep_ncard, Finset.mem_coe]
  have heq : G.neighborSet v ∩ (S : Set V) = ((G.neighborFinset v ∩ S : Finset V) : Set V) := by
    ext w
    simp
  rw [heq, Set.ncard_coe_finset]

/-- The `t`-fold iterate of the irreversible `k`-threshold conversion step starting from `S`. -/
def thresholdConvIter (G : SimpleGraph V) (k : ℕ) : ℕ → Set V → Set V
  | 0, S => S
  | t + 1, S => G.thresholdConvStep k (G.thresholdConvIter k t S)

/-- Definitional unfolding of `SimpleGraph.thresholdConvIter` at `0`. -/
@[simp, grind =]
theorem thresholdConvIter_zero (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.thresholdConvIter k 0 S = S := rfl

/-- Definitional unfolding of `SimpleGraph.thresholdConvIter` at `t + 1`. -/
@[simp, grind =]
theorem thresholdConvIter_succ (G : SimpleGraph V) (k t : ℕ) (S : Set V) :
    G.thresholdConvIter k (t + 1) S = G.thresholdConvStep k (G.thresholdConvIter k t S) := rfl

/-- Semigroup law for `SimpleGraph.thresholdConvIter` under addition of step counts. -/
theorem thresholdConvIter_add (G : SimpleGraph V) (k t₁ t₂ : ℕ) (S : Set V) :
    G.thresholdConvIter k (t₁ + t₂) S =
      G.thresholdConvIter k t₂ (G.thresholdConvIter k t₁ S) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih => rw [Nat.add_succ, thresholdConvIter_succ, ih, thresholdConvIter_succ]

/-- Every initial vertex remains colored at step `t`. -/
theorem subset_thresholdConvIter (G : SimpleGraph V) (k t : ℕ) (S : Set V) :
    S ⊆ G.thresholdConvIter k t S := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih => exact ih.trans (G.subset_thresholdConvStep k _)

/-- Monotonicity of `SimpleGraph.thresholdConvIter` in the step count `t`. -/
theorem thresholdConvIter_mono_nat (G : SimpleGraph V) (k : ℕ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (S : Set V) : G.thresholdConvIter k t₁ S ⊆ G.thresholdConvIter k t₂ S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [thresholdConvIter_add]
  exact G.subset_thresholdConvIter k d _

/-- Monotonicity of `SimpleGraph.thresholdConvIter` in the seed set `S`. -/
theorem thresholdConvIter_mono_set (G : SimpleGraph V) (k t : ℕ) {S T : Set V} (hST : S ⊆ T) :
    G.thresholdConvIter k t S ⊆ G.thresholdConvIter k t T := by
  induction t with
  | zero => exact hST
  | succ t ih => exact G.thresholdConvStep_mono k ih

/-- Antitonicity of `SimpleGraph.thresholdConvIter` in the threshold `k`. -/
theorem thresholdConvIter_anti_threshold (G : SimpleGraph V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (t : ℕ) (S : Set V) : G.thresholdConvIter k₂ t S ⊆ G.thresholdConvIter k₁ t S := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ t ih =>
    exact (G.thresholdConvStep_anti_threshold hk _).trans (G.thresholdConvStep_mono k₁ ih)

@[simp]
theorem thresholdConvIter_univ (G : SimpleGraph V) (k t : ℕ) :
    G.thresholdConvIter k t Set.univ = Set.univ :=
  Set.eq_univ_of_subset (G.subset_thresholdConvIter k t Set.univ) rfl

/-- A vertex subset `S` is an *irreversible `k`-threshold conversion set* of `G` if some finite
iterate of `G.thresholdConvStep k` colors the entire vertex set `Set.univ`. -/
def IsThresholdConvSet (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∃ t : ℕ, G.thresholdConvIter k t S = Set.univ

/-- Definitional unfolding of `SimpleGraph.IsThresholdConvSet`. -/
theorem isThresholdConvSet_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsThresholdConvSet k S = (∃ t : ℕ, G.thresholdConvIter k t S = Set.univ) := rfl

@[simp, grind =]
theorem isThresholdConvSet_iff {k : ℕ} {S : Set V} :
    G.IsThresholdConvSet k S ↔ ∃ t : ℕ, G.thresholdConvIter k t S = Set.univ := Iff.rfl

theorem isThresholdConvSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsThresholdConvSet k Set.univ :=
  ⟨0, rfl⟩

theorem isThresholdConvSet_zero_empty (G : SimpleGraph V) :
    G.IsThresholdConvSet 0 ∅ :=
  ⟨1, by simp⟩

/-- Supersets of `k`-threshold conversion sets are `k`-threshold conversion sets. -/
theorem IsThresholdConvSet.mono {k : ℕ} {S T : Set V} (hS : G.IsThresholdConvSet k S)
    (hST : S ⊆ T) : G.IsThresholdConvSet k T := by
  obtain ⟨t, ht⟩ := hS
  exact ⟨t, Set.eq_univ_of_subset (G.thresholdConvIter_mono_set k t hST) ht⟩

/-- Lowering the threshold preserves `k`-threshold conversion sets. -/
theorem IsThresholdConvSet.anti_threshold {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Set V}
    (hS : G.IsThresholdConvSet k₂ S) : G.IsThresholdConvSet k₁ S := by
  obtain ⟨t, ht⟩ := hS
  exact ⟨t, Set.eq_univ_of_subset (G.thresholdConvIter_anti_threshold hk t S) ht⟩

/-- If `S'` reaches a superset of a `k`-threshold conversion set `S` after `d` steps, then `S'` is
itself a `k`-threshold conversion set. -/
theorem IsThresholdConvSet.of_subset_iter {k d : ℕ} {S S' : Set V}
    (hS : G.IsThresholdConvSet k S) (hsub : S ⊆ G.thresholdConvIter k d S') :
    G.IsThresholdConvSet k S' := by
  obtain ⟨t, ht⟩ := hS
  refine ⟨d + t, ?_⟩
  rw [thresholdConvIter_add]
  exact Set.eq_univ_of_subset (G.thresholdConvIter_mono_set k t hsub) ht

/-! ### 2. Deficient-Boundary Traps and Low-Degree Forced Seeds -/

/-- **Deficient-boundary invariance**: if `R` is disjoint from `S` and every vertex in `R` has
fewer than `k` neighbors outside `R`, then `R` remains disjoint from every `k`-threshold iterate
of `S`. -/
theorem disjoint_thresholdConvIter_of_neighbor_diff_lt {k : ℕ} {S R : Set V}
    (hSR : Disjoint S R) (hR : ∀ v ∈ R, (G.neighborSet v \ R).encard < (k : ℕ∞)) :
    ∀ t : ℕ, Disjoint (G.thresholdConvIter k t S) R
  | 0 => hSR
  | t + 1 => by
    have ih := disjoint_thresholdConvIter_of_neighbor_diff_lt hSR hR t
    rw [Set.disjoint_left] at ih ⊢
    intro v hv hvR
    rcases hv with hv | hv
    · exact ih hv hvR
    · have hsub : G.neighborSet v ∩ G.thresholdConvIter k t S ⊆ G.neighborSet v \ R :=
        fun w ⟨hvw, hw⟩ ↦ ⟨hvw, ih hw⟩
      exact not_lt_of_ge hv ((Set.encard_le_encard hsub).trans_lt (hR v hvR))

/-- A nonempty subset `R` disjoint from `S` in which every vertex has fewer than `k` neighbors
outside `R` obstructs `k`-threshold conversion. -/
theorem not_isThresholdConvSet_of_neighbor_diff_lt {k : ℕ} {S R : Set V}
    (hne : R.Nonempty) (hSR : Disjoint S R)
    (hR : ∀ v ∈ R, (G.neighborSet v \ R).encard < (k : ℕ∞)) :
    ¬ G.IsThresholdConvSet k S := by
  rintro ⟨t, ht⟩
  obtain ⟨v, hv⟩ := hne
  have hdisj := G.disjoint_thresholdConvIter_of_neighbor_diff_lt hSR hR t
  rw [ht] at hdisj
  exact Set.disjoint_left.mp hdisj (Set.mem_univ v) hv

/-- Finite-vertex `Set.ncard` formulation of `not_isThresholdConvSet_of_neighbor_diff_lt`. -/
theorem not_isThresholdConvSet_of_ncard_neighbor_diff_lt [Finite V] {k : ℕ} {S R : Set V}
    (hne : R.Nonempty) (hSR : Disjoint S R)
    (hR : ∀ v ∈ R, (G.neighborSet v \ R).ncard < k) :
    ¬ G.IsThresholdConvSet k S := by
  refine G.not_isThresholdConvSet_of_neighbor_diff_lt hne hSR fun v hv ↦ ?_
  rw [← (Set.toFinite (G.neighborSet v \ R)).cast_ncard_eq, Nat.cast_lt]
  exact hR v hv

/-- Every vertex whose open neighborhood has `encard` strictly less than `k` must belong to any
irreversible `k`-threshold conversion set. -/
theorem mem_of_isThresholdConvSet_of_encard_neighborSet_lt {k : ℕ} {S : Set V}
    (hS : G.IsThresholdConvSet k S) {v : V} (hv : (G.neighborSet v).encard < (k : ℕ∞)) :
    v ∈ S := by
  by_contra hvS
  refine G.not_isThresholdConvSet_of_neighbor_diff_lt ⟨v, rfl⟩
    (Set.disjoint_singleton_right.mpr hvS) (fun w hw ↦ ?_) hS
  rw [Set.mem_singleton_iff.mp hw]
  exact (Set.encard_le_encard Set.sdiff_subset).trans_lt hv

/-- Every vertex of degree strictly less than `k` must belong to any irreversible `k`-threshold
conversion set. -/
theorem mem_of_isThresholdConvSet_of_degree_lt [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {S : Set V} (hS : G.IsThresholdConvSet k S) {v : V} (hv : G.degree v < k) : v ∈ S := by
  refine G.mem_of_isThresholdConvSet_of_encard_neighborSet_lt hS ?_
  rw [← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard, card_neighborFinset_eq_degree,
    Nat.cast_lt]
  exact hv

end Process

/-! ### 3. Conversion Number and `k`-Inconvertibility -/

section ConvNumber

variable {V W : Type*}

/-- The *irreversible `k`-threshold conversion number* `C_k(G)` of a simple graph `G`: the minimum
cardinality of a finite irreversible `k`-threshold conversion set of `G` (meaningful for
`[Finite V]`, where `Set.univ` is a finite conversion set of cardinality `Nat.card V`). -/
noncomputable def thresholdConvNumber (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Set V, S.Finite ∧ G.IsThresholdConvSet k S ∧ S.ncard = m}

/-- Definitional unfolding of `SimpleGraph.thresholdConvNumber`. -/
theorem thresholdConvNumber_def (G : SimpleGraph V) (k : ℕ) :
    G.thresholdConvNumber k =
      sInf {m : ℕ | ∃ S : Set V, S.Finite ∧ G.IsThresholdConvSet k S ∧ S.ncard = m} := rfl

/-- Existence of a minimum-cardinality `k`-threshold conversion set achieving
`G.thresholdConvNumber k` on a finite graph. -/
theorem exists_isThresholdConvSet_ncard_eq [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ S : Set V, G.IsThresholdConvSet k S ∧ S.ncard = G.thresholdConvNumber k := by
  have hne :
      {m : ℕ | ∃ S : Set V, S.Finite ∧ G.IsThresholdConvSet k S ∧ S.ncard = m}.Nonempty :=
    ⟨Nat.card V, Set.univ, Set.finite_univ, G.isThresholdConvSet_univ k, Set.ncard_univ V⟩
  obtain ⟨S, _, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard⟩

/-- Any `k`-threshold conversion set of a finite graph has cardinality at least
`G.thresholdConvNumber k`. -/
theorem thresholdConvNumber_le_ncard [Finite V] {G : SimpleGraph V} {k : ℕ} {S : Set V}
    (hS : G.IsThresholdConvSet k S) : G.thresholdConvNumber k ≤ S.ncard :=
  Nat.sInf_le ⟨S, Set.toFinite S, hS, rfl⟩

/-- `Finset` cardinality upper bound for `G.thresholdConvNumber k`. -/
theorem thresholdConvNumber_le_card {G : SimpleGraph V} {k : ℕ} {S : Finset V}
    (hS : G.IsThresholdConvSet k (S : Set V)) : G.thresholdConvNumber k ≤ S.card :=
  Nat.sInf_le (s := {m : ℕ | ∃ S : Set V, S.Finite ∧ G.IsThresholdConvSet k S ∧ S.ncard = m})
    ⟨(S : Set V), S.finite_toSet, hS, Set.ncard_coe_finset S⟩

/-- `G.thresholdConvNumber k` never exceeds the total number of vertices `Nat.card V`. -/
theorem thresholdConvNumber_le_natCard [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.thresholdConvNumber k ≤ Nat.card V := by
  simpa [Set.ncard_univ] using G.thresholdConvNumber_le_ncard (G.isThresholdConvSet_univ k)

/-- Lower-bound characterization of `G.thresholdConvNumber k` on a finite graph. -/
theorem le_thresholdConvNumber_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    m ≤ G.thresholdConvNumber k ↔ ∀ S : Set V, G.IsThresholdConvSet k S → m ≤ S.ncard := by
  constructor
  · intro hm S hS
    exact hm.trans (G.thresholdConvNumber_le_ncard hS)
  · intro hm
    obtain ⟨S, hS, hcard⟩ := G.exists_isThresholdConvSet_ncard_eq k
    exact hcard ▸ hm S hS

/-- Exact value characterization of `G.thresholdConvNumber k` on a finite graph. -/
theorem thresholdConvNumber_eq_iff [Finite V] {G : SimpleGraph V} {k m : ℕ} :
    G.thresholdConvNumber k = m ↔
      (∃ S : Set V, G.IsThresholdConvSet k S ∧ S.ncard = m) ∧
        ∀ S : Set V, G.IsThresholdConvSet k S → m ≤ S.ncard := by
  constructor
  · rintro rfl
    exact ⟨G.exists_isThresholdConvSet_ncard_eq k,
      fun S hS ↦ G.thresholdConvNumber_le_ncard hS⟩
  · rintro ⟨⟨S, hS, rfl⟩, hmin⟩
    exact le_antisymm (G.thresholdConvNumber_le_ncard hS) (le_thresholdConvNumber_iff.mpr hmin)

/-- Monotonicity of `G.thresholdConvNumber k` in the threshold `k`. -/
theorem thresholdConvNumber_mono_threshold [Finite V] (G : SimpleGraph V) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : G.thresholdConvNumber k₁ ≤ G.thresholdConvNumber k₂ := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isThresholdConvSet_ncard_eq k₂
  exact hcard ▸ G.thresholdConvNumber_le_ncard (hS.anti_threshold hk)

@[simp]
theorem thresholdConvNumber_zero (G : SimpleGraph V) :
    G.thresholdConvNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (Nat.sInf_le ⟨∅, Set.finite_empty, G.isThresholdConvSet_zero_empty, Set.ncard_empty V⟩)

@[simp]
theorem thresholdConvNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.thresholdConvNumber k = 0 :=
  Nat.eq_zero_of_le_zero <| (G.thresholdConvNumber_le_natCard k).trans (by simp)

/-- A finite graph `G` is *`k`-inconvertible* if its `k`-threshold conversion number equals
`|V(G)|` (`Nat.card V`), i.e., only the full vertex set converts `G`. -/
def IsThresholdInconvertible (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.thresholdConvNumber k = Nat.card V

/-- Definitional unfolding of `SimpleGraph.IsThresholdInconvertible`. -/
theorem isThresholdInconvertible_def (G : SimpleGraph V) (k : ℕ) :
    G.IsThresholdInconvertible k = (G.thresholdConvNumber k = Nat.card V) := rfl

@[simp, grind =]
theorem isThresholdInconvertible_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsThresholdInconvertible k ↔ G.thresholdConvNumber k = Nat.card V := Iff.rfl

/-- `G` is `k`-inconvertible if and only if `Set.univ` is the unique `k`-threshold conversion set
of `G`. -/
theorem isThresholdInconvertible_iff_forall_eq_univ [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.IsThresholdInconvertible k ↔ ∀ S : Set V, G.IsThresholdConvSet k S → S = Set.univ := by
  rw [isThresholdInconvertible_iff, thresholdConvNumber_eq_iff]
  constructor
  · rintro ⟨_, hmin⟩ S hS
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
      (by simpa [Set.ncard_univ] using hmin S hS)
  · intro hall
    refine ⟨⟨Set.univ, G.isThresholdConvSet_univ k, Set.ncard_univ V⟩, fun S hS ↦ ?_⟩
    rw [hall S hS, Set.ncard_univ]

/-- Any finite graph in which every vertex has open neighborhood `encard < k` is
`k`-inconvertible. -/
theorem isThresholdInconvertible_of_forall_encard_neighborSet_lt [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hdeg : ∀ v : V, (G.neighborSet v).encard < (k : ℕ∞)) :
    G.IsThresholdInconvertible k :=
  isThresholdInconvertible_iff_forall_eq_univ.mpr fun _ hS ↦
    Set.eq_univ_iff_forall.mpr fun v ↦
      G.mem_of_isThresholdConvSet_of_encard_neighborSet_lt hS (hdeg v)

/-- Any finite graph of maximum vertex degree strictly less than `k` is `k`-inconvertible. -/
theorem isThresholdInconvertible_of_forall_degree_lt [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v < k) :
    G.IsThresholdInconvertible k :=
  isThresholdInconvertible_iff_forall_eq_univ.mpr fun _ hS ↦
    Set.eq_univ_iff_forall.mpr fun v ↦ G.mem_of_isThresholdConvSet_of_degree_lt hS (hdeg v)

/-! ### 4. Isomorphism Invariance and Disjoint Unions -/

/-- Graph isomorphisms commute with `SimpleGraph.thresholdConvStep`. -/
theorem Iso.thresholdConvStep {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (S : Set V) :
    H.thresholdConvStep k (e '' S) = e '' G.thresholdConvStep k S := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [mem_thresholdConvStep, Set.mem_image, e.injective.eq_iff, exists_eq_right]
  refine or_congr Iff.rfl ?_
  have himg : H.neighborSet (e v) ∩ e '' S = e '' (G.neighborSet v ∩ S) := by
    ext z
    obtain ⟨u, rfl⟩ := e.surjective z
    simp [mem_neighborSet, e.map_adj_iff, e.injective.eq_iff]
  rw [himg, e.injective.encard_image]

/-- Graph isomorphisms commute with `SimpleGraph.thresholdConvIter`. -/
theorem Iso.thresholdConvIter {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k t : ℕ) (S : Set V) :
    H.thresholdConvIter k t (e '' S) = e '' G.thresholdConvIter k t S := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih, e.thresholdConvStep]

/-- Graph isomorphisms preserve `k`-threshold conversion sets. -/
theorem Iso.isThresholdConvSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} {S : Set V} :
    H.IsThresholdConvSet k (e '' S) ↔ G.IsThresholdConvSet k S := by
  simp only [SimpleGraph.isThresholdConvSet_iff, e.thresholdConvIter]
  refine exists_congr fun t ↦ ?_
  rw [← Set.image_univ_of_surjective e.surjective, Set.image_eq_image e.injective]

/-- Isomorphic finite graphs have equal `k`-threshold conversion numbers. -/
theorem Iso.thresholdConvNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.thresholdConvNumber k = H.thresholdConvNumber k := by
  apply le_antisymm
  · obtain ⟨T, hT, hcard⟩ := H.exists_isThresholdConvSet_ncard_eq k
    have hpre : T = e '' (e ⁻¹' T) := (Set.image_preimage_eq T e.surjective).symm
    rw [hpre] at hT hcard
    rw [Set.ncard_image_of_injective _ e.injective] at hcard
    exact hcard ▸ G.thresholdConvNumber_le_ncard (e.isThresholdConvSet_iff.mp hT)
  · obtain ⟨S, hS, hcard⟩ := G.exists_isThresholdConvSet_ncard_eq k
    rw [← Set.ncard_image_of_injective S e.injective] at hcard
    exact hcard ▸ H.thresholdConvNumber_le_ncard (e.isThresholdConvSet_iff.mpr hS)

/-- Isomorphic finite graphs have equivalent `k`-inconvertibility. -/
theorem Iso.isThresholdInconvertible_iff [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.IsThresholdInconvertible k ↔ H.IsThresholdInconvertible k := by
  simp [IsThresholdInconvertible, e.thresholdConvNumber_eq k, Nat.card_congr e.toEquiv]

/-- Decomposition of `SimpleGraph.thresholdConvStep` across a disjoint union `G.sum H`. -/
theorem thresholdConvStep_sum (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) (S : Set (V ⊕ W)) :
    (G.sum H).thresholdConvStep k S =
      Sum.inl '' G.thresholdConvStep k (Sum.inl ⁻¹' S) ∪
        Sum.inr '' H.thresholdConvStep k (Sum.inr ⁻¹' S) := by
  ext (v | w)
  · have hmem :
        (Sum.inl v : V ⊕ W) ∈ Sum.inl '' G.thresholdConvStep k (Sum.inl ⁻¹' S) ∪
            Sum.inr '' H.thresholdConvStep k (Sum.inr ⁻¹' S) ↔
          v ∈ G.thresholdConvStep k (Sum.inl ⁻¹' S) := by
      simp
    rw [hmem, mem_thresholdConvStep, mem_thresholdConvStep, Set.mem_preimage]
    refine or_congr Iff.rfl ?_
    have himg : (G.sum H).neighborSet (.inl v) ∩ S =
        Sum.inl '' (G.neighborSet v ∩ (Sum.inl ⁻¹' S)) := by
      ext (v' | w') <;> simp [mem_neighborSet]
    rw [himg, Sum.inl_injective.encard_image]
  · have hmem :
        (Sum.inr w : V ⊕ W) ∈ Sum.inl '' G.thresholdConvStep k (Sum.inl ⁻¹' S) ∪
            Sum.inr '' H.thresholdConvStep k (Sum.inr ⁻¹' S) ↔
          w ∈ H.thresholdConvStep k (Sum.inr ⁻¹' S) := by
      simp
    rw [hmem, mem_thresholdConvStep, mem_thresholdConvStep, Set.mem_preimage]
    refine or_congr Iff.rfl ?_
    have himg : (G.sum H).neighborSet (.inr w) ∩ S =
        Sum.inr '' (H.neighborSet w ∩ (Sum.inr ⁻¹' S)) := by
      ext (v' | w') <;> simp [mem_neighborSet]
    rw [himg, Sum.inr_injective.encard_image]

/-- Decomposition of `SimpleGraph.thresholdConvIter` across a disjoint union `G.sum H`. -/
theorem thresholdConvIter_sum (G : SimpleGraph V) (H : SimpleGraph W) (k t : ℕ)
    (S : Set (V ⊕ W)) :
    (G.sum H).thresholdConvIter k t S =
      Sum.inl '' G.thresholdConvIter k t (Sum.inl ⁻¹' S) ∪
        Sum.inr '' H.thresholdConvIter k t (Sum.inr ⁻¹' S) := by
  induction t with
  | zero =>
    ext (v | w) <;> simp
  | succ t ih =>
    rw [thresholdConvIter_succ, ih, thresholdConvStep_sum]
    have h1 : Sum.inl ⁻¹' (Sum.inl '' G.thresholdConvIter k t (Sum.inl ⁻¹' S) ∪
        Sum.inr '' H.thresholdConvIter k t (Sum.inr ⁻¹' S)) =
        G.thresholdConvIter k t (Sum.inl ⁻¹' S) := by
      ext v
      simp
    have h2 : Sum.inr ⁻¹' (Sum.inl '' G.thresholdConvIter k t (Sum.inl ⁻¹' S) ∪
        Sum.inr '' H.thresholdConvIter k t (Sum.inr ⁻¹' S)) =
        H.thresholdConvIter k t (Sum.inr ⁻¹' S) := by
      ext w
      simp
    rw [h1, h2]
    rfl

/-- A subset of `V ⊕ W` converts `G.sum H` iff its two projections convert `G` and `H`. -/
theorem isThresholdConvSet_sum_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    {S : Set (V ⊕ W)} :
    (G.sum H).IsThresholdConvSet k S ↔
      G.IsThresholdConvSet k (Sum.inl ⁻¹' S) ∧ H.IsThresholdConvSet k (Sum.inr ⁻¹' S) := by
  constructor
  · rintro ⟨t, ht⟩
    rw [thresholdConvIter_sum] at ht
    refine ⟨⟨t, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩,
      ⟨t, Set.eq_univ_iff_forall.mpr fun w ↦ ?_⟩⟩
    · have hv : (Sum.inl v : V ⊕ W) ∈ Set.univ := Set.mem_univ _
      rw [← ht] at hv
      simpa using hv
    · have hw : (Sum.inr w : V ⊕ W) ∈ Set.univ := Set.mem_univ _
      rw [← ht] at hw
      simpa using hw
  · rintro ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    refine ⟨max t₁ t₂, ?_⟩
    rw [thresholdConvIter_sum]
    have h₁ : G.thresholdConvIter k (max t₁ t₂) (Sum.inl ⁻¹' S) = Set.univ :=
      Set.eq_univ_of_subset (G.thresholdConvIter_mono_nat k (le_max_left t₁ t₂) _) ht₁
    have h₂ : H.thresholdConvIter k (max t₁ t₂) (Sum.inr ⁻¹' S) = Set.univ :=
      Set.eq_univ_of_subset (H.thresholdConvIter_mono_nat k (le_max_right t₁ t₂) _) ht₂
    rw [h₁, h₂]
    ext (v | w) <;> simp

/-- Additivity of `SimpleGraph.thresholdConvNumber` over disjoint unions `G.sum H`. -/
theorem thresholdConvNumber_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) :
    (G.sum H).thresholdConvNumber k = G.thresholdConvNumber k + H.thresholdConvNumber k := by
  apply le_antisymm
  · obtain ⟨S₁, hS₁, hc₁⟩ := G.exists_isThresholdConvSet_ncard_eq k
    obtain ⟨S₂, hS₂, hc₂⟩ := H.exists_isThresholdConvSet_ncard_eq k
    let S : Set (V ⊕ W) := Sum.inl '' S₁ ∪ Sum.inr '' S₂
    have hS : (G.sum H).IsThresholdConvSet k S := by
      rw [isThresholdConvSet_sum_iff]
      have hp₁ : Sum.inl ⁻¹' S = S₁ := by ext v; simp [S]
      have hp₂ : Sum.inr ⁻¹' S = S₂ := by ext w; simp [S]
      exact ⟨hp₁ ▸ hS₁, hp₂ ▸ hS₂⟩
    have hdisj : Disjoint (Sum.inl '' S₁ : Set (V ⊕ W)) (Sum.inr '' S₂) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h2⟩
      cases h2
    have hcard : S.ncard = G.thresholdConvNumber k + H.thresholdConvNumber k := by
      rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, hc₁, hc₂]
    exact hcard ▸ (G.sum H).thresholdConvNumber_le_ncard hS
  · obtain ⟨S, hS, hc⟩ := (G.sum H).exists_isThresholdConvSet_ncard_eq k
    obtain ⟨hS₁, hS₂⟩ := isThresholdConvSet_sum_iff.mp hS
    have hdecomp : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
      ext (v | w) <;> simp
    have hdisj : Disjoint (Sum.inl '' (Sum.inl ⁻¹' S) : Set (V ⊕ W))
        (Sum.inr '' (Sum.inr ⁻¹' S)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, _, rfl⟩ ⟨_, _, h2⟩
      cases h2
    have hcard : S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
      conv_lhs => rw [hdecomp]
      rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [← hc, hcard]
    exact Nat.add_le_add (G.thresholdConvNumber_le_ncard hS₁)
      (H.thresholdConvNumber_le_ncard hS₂)

/-! ### 5. Threshold `k = 1` on Connected Graphs -/

/-- Along any walk ending at `v`, the starting vertex enters `G.thresholdConvIter 1` of `{v}`
within the walk length. -/
private theorem mem_thresholdConvIter_one_of_walk {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : u ∈ G.thresholdConvIter 1 p.length {v} := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    simp only [Walk.length_cons, thresholdConvIter_succ, mem_thresholdConvStep]
    right
    have hb : b ∈ G.neighborSet a ∩ G.thresholdConvIter 1 q.length {c} := ⟨hab, ih⟩
    exact Order.one_le_iff_pos.mpr (Set.encard_pos.mpr ⟨b, hb⟩)

/-- On a finite preconnected graph, every singleton `{v}` is a `1`-threshold conversion set. -/
protected theorem Preconnected.isThresholdConvSet_one_singleton [Finite V] {G : SimpleGraph V}
    (hG : G.Preconnected) (v : V) : G.IsThresholdConvSet 1 {v} := by
  classical
  cases nonempty_fintype V
  have hex : ∀ u : V, ∃ t : ℕ, u ∈ G.thresholdConvIter 1 t {v} := fun u ↦ by
    obtain ⟨p⟩ := hG u v
    exact ⟨p.length, mem_thresholdConvIter_one_of_walk p⟩
  choose f hf using hex
  refine ⟨Finset.univ.sup f, Set.eq_univ_iff_forall.mpr fun u ↦ ?_⟩
  exact G.thresholdConvIter_mono_nat 1 (Finset.le_sup (Finset.mem_univ u)) {v} (hf u)

/-- Every conversion set for `k ≥ 1` on a nonempty finite graph has cardinality at least `1`. -/
theorem one_le_thresholdConvNumber_of_nonempty [Finite V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ G.thresholdConvNumber k := by
  rw [le_thresholdConvNumber_iff]
  intro S hS
  by_contra hlt
  have hempty : S = ∅ := (Set.ncard_eq_zero (s := S)).mp (Nat.lt_one_iff.mp (not_le.mp hlt))
  subst hempty
  have hstep : G.thresholdConvStep k ∅ = ∅ := by
    ext v
    simp [Nat.pos_iff_ne_zero.mp hk]
  have hiter : ∀ t : ℕ, G.thresholdConvIter k t ∅ = ∅ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [thresholdConvIter_succ, ih, hstep]
  obtain ⟨t, ht⟩ := hS
  rw [hiter t] at ht
  exact Set.empty_ne_univ ht

/-- On a finite connected graph, the `1`-threshold conversion number is `1`. -/
protected theorem Connected.thresholdConvNumber_one [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : G.thresholdConvNumber 1 = 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v⟩ := ‹Nonempty V›
  apply le_antisymm
  · simpa using G.thresholdConvNumber_le_ncard (hG.preconnected.isThresholdConvSet_one_singleton v)
  · exact G.one_le_thresholdConvNumber_of_nonempty (le_refl 1)

end ConvNumber

/-! ### 6. Cycle Graphs `cycleGraph n` (Dreyer--Roberts) -/

section CycleGraph

/-- On `cycleGraph n` with `3 ≤ n`, a subset `S` is a `2`-threshold conversion set if and only if
its complement `Sᶜ` is an independent set of `cycleGraph n`. -/
theorem cycleGraph_isThresholdConvSet_two_iff_isIndepSet_compl {n : ℕ} (hn : 3 ≤ n)
    {S : Set (Fin n)} :
    (cycleGraph n).IsThresholdConvSet 2 S ↔ (cycleGraph n).IsIndepSet Sᶜ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h3a : 3 + m = m + 3 := by omega
  constructor
  · intro hS u hu w hw _ hadj
    refine (cycleGraph (3 + m)).not_isThresholdConvSet_of_ncard_neighbor_diff_lt
      (R := {u, w}) ⟨u, Set.mem_insert u {w}⟩ ?_ ?_ hS
    · rw [Set.disjoint_right]
      rintro x (rfl | rfl) hxS
      · exact hu hxS
      · exact hw hxS
    · intro x hx
      have hnc : ((cycleGraph (3 + m)).neighborSet x).ncard = 2 := by
        rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree]
        have hdeg : ∀ {k : ℕ} (hk : k = m + 3) (y : Fin k), (cycleGraph k).degree y = 2 := by
          rintro _ rfl y
          exact cycleGraph_degree_three_le
        exact hdeg h3a x
      rcases Set.mem_insert_iff.mp hx with rfl | hxw
      · have hw_mem : w ∈ (cycleGraph (3 + m)).neighborSet x := hadj
        have hsub : (cycleGraph (3 + m)).neighborSet x \ {x, w} ⊆
            (cycleGraph (3 + m)).neighborSet x \ {w} :=
          Set.sdiff_subset_sdiff_right (Set.subset_insert x {w})
        have hlt : ((cycleGraph (3 + m)).neighborSet x \ {w}).ncard <
            ((cycleGraph (3 + m)).neighborSet x).ncard :=
          Set.ncard_sdiff_singleton_lt_of_mem hw_mem (Set.toFinite _)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (hnc ▸ hlt)
      · rw [Set.mem_singleton_iff.mp hxw] at hnc ⊢
        have hu_mem : u ∈ (cycleGraph (3 + m)).neighborSet w := hadj.symm
        have hsub : (cycleGraph (3 + m)).neighborSet w \ {u, w} ⊆
            (cycleGraph (3 + m)).neighborSet w \ {u} :=
          Set.sdiff_subset_sdiff_right (by intro z hz; exact Or.inl (Set.mem_singleton_iff.mp hz))
        have hlt : ((cycleGraph (3 + m)).neighborSet w \ {u}).ncard <
            ((cycleGraph (3 + m)).neighborSet w).ncard :=
          Set.ncard_sdiff_singleton_lt_of_mem hu_mem (Set.toFinite _)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt (hnc ▸ hlt)
  · intro hindep
    refine ⟨1, Set.eq_univ_iff_forall.mpr fun v ↦ ?_⟩
    simp only [thresholdConvIter_succ, thresholdConvIter_zero, mem_thresholdConvStep_ncard]
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      have hadj_prev : (cycleGraph (3 + m)).Adj v (v - 1) := by
        have h := TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 3 + m) (v - 1)
        simpa using h.symm
      have hadj_next : (cycleGraph (3 + m)).Adj v (v + 1) :=
        TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ 3 + m) v
      have hprevS : v - 1 ∈ S := by
        by_contra hnot
        exact hindep hv hnot hadj_prev.ne hadj_prev
      have hnextS : v + 1 ∈ S := by
        by_contra hnot
        exact hindep hv hnot hadj_next.ne hadj_next
      have hne : v - 1 ≠ v + 1 := by
        intro heq
        have ha : v + 1 = (v - 1) + (1 + 1) := by
          have hv1 : v = (v - 1) + 1 := (sub_add_cancel v 1).symm
          conv_lhs => rw [hv1]
          rw [add_assoc]
        have h1_val : (1 : Fin (3 + m)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        have h11_val : ((1 : Fin (3 + m)) + 1).val = 2 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt (by omega)]
        have hv2 : (v + 1).val = ((v - 1).val + 2) % (3 + m) := by
          rw [ha, Fin.val_add, h11_val]
        have hveq : (v - 1).val = (v + 1).val := congrArg Fin.val heq
        have hlt_v : (v - 1).val < 3 + m := (v - 1).isLt
        rcases lt_or_ge ((v - 1).val + 2) (3 + m) with hlt2 | hge2
        · rw [Nat.mod_eq_of_lt hlt2] at hv2
          omega
        · rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at hv2
          omega
      have hpair : ({v - 1, v + 1} : Set (Fin (3 + m))) ⊆
          (cycleGraph (3 + m)).neighborSet v ∩ S := by
        rintro x (rfl | rfl)
        · exact ⟨hadj_prev, hprevS⟩
        · exact ⟨hadj_next, hnextS⟩
      calc 2 = ({v - 1, v + 1} : Set (Fin (3 + m))).ncard := (Set.ncard_pair hne).symm
        _ ≤ ((cycleGraph (3 + m)).neighborSet v ∩ S).ncard :=
          Set.ncard_le_ncard hpair (Set.toFinite _)

/-- The even-index vertex subset `{v : Fin n | v.val % 2 = 0}` has cardinality `(n + 1) / 2`. -/
private theorem ncard_even_fin (n : ℕ) :
    ({v : Fin n | v.val % 2 = 0} : Set (Fin n)).ncard = (n + 1) / 2 := by
  induction n with
  | zero =>
    have hempty : ({v : Fin 0 | v.val % 2 = 0} : Set (Fin 0)) = ∅ := Set.eq_empty_of_isEmpty _
    simp [hempty]
  | succ n ih =>
    let f : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    have hsplit : ({v : Fin (n + 1) | v.val % 2 = 0} : Set (Fin (n + 1))) =
        f '' {v : Fin n | v.val % 2 = 0} ∪
          if n % 2 = 0 then {Fin.last n} else ∅ := by
      ext v
      constructor
      · intro hv
        by_cases hlast : v = Fin.last n
        · subst hlast
          right
          simp only [Set.mem_ofPred_eq, Fin.val_last] at hv
          simp [hv]
        · left
          obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
          exact ⟨i, hv, rfl⟩
      · rintro (⟨i, hi, rfl⟩ | hlast)
        · exact hi
        · split_ifs at hlast with hn2
          · rw [Set.mem_singleton_iff.mp hlast]
            exact hn2
          · exact False.elim hlast
    have hdisj : Disjoint (f '' {v : Fin n | v.val % 2 = 0} : Set (Fin (n + 1)))
        (if n % 2 = 0 then {Fin.last n} else ∅) := by
      rw [Set.disjoint_right]
      intro x hx ⟨i, _, hfi⟩
      split_ifs at hx with hn2
      · rw [Set.mem_singleton_iff.mp hx] at hfi
        exact Fin.castSucc_ne_last i hfi
      · exact hx
    rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ f.injective, ih]
    split_ifs with hn2
    · rw [Set.ncard_singleton]
      omega
    · rw [Set.ncard_empty]
      omega

/-- **Dreyer--Roberts Cycle Conversion Theorem**: for `3 ≤ n`, the `2`-threshold conversion number
of the cycle graph `cycleGraph n` equals `(n + 1) / 2` (i.e. `⌈n / 2⌉`). -/
theorem cycleGraph_thresholdConvNumber_two {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).thresholdConvNumber 2 = (n + 1) / 2 := by
  let _ : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · let S₀ : Set (Fin n) := {v : Fin n | v.val % 2 = 0}
    have hS₀ : (cycleGraph n).IsThresholdConvSet 2 S₀ := by
      rw [cycleGraph_isThresholdConvSet_two_iff_isIndepSet_compl hn]
      intro u hu w hw _ hadj
      simp only [S₀, Set.mem_compl_iff, Set.mem_ofPred_eq] at hu hw
      rw [cycleGraph_adj'] at hadj
      rcases hadj with h1 | h2
      · have hval : u.val = (1 + w.val) % n := by
          calc u.val = ((u - w) + w).val := congrArg Fin.val (sub_add_cancel u w).symm
            _ = ((u - w).val + w.val) % n := Fin.val_add (u - w) w
            _ = (1 + w.val) % n := by rw [h1]
        have hw_lt : w.val < n := w.isLt
        rcases lt_or_ge (1 + w.val) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hwn : 1 + w.val = n := by omega
          rw [hwn, Nat.mod_self] at hval
          omega
      · have hval : w.val = (1 + u.val) % n := by
          calc w.val = ((w - u) + u).val := congrArg Fin.val (sub_add_cancel w u).symm
            _ = ((w - u).val + u.val) % n := Fin.val_add (w - u) u
            _ = (1 + u.val) % n := by rw [h2]
        have hu_lt : u.val < n := u.isLt
        rcases lt_or_ge (1 + u.val) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hval
          omega
        · have hun : 1 + u.val = n := by omega
          rw [hun, Nat.mod_self] at hval
          omega
    exact (ncard_even_fin n) ▸ (cycleGraph n).thresholdConvNumber_le_ncard hS₀
  · rw [le_thresholdConvNumber_iff]
    intro S hS
    have hindep := (cycleGraph_isThresholdConvSet_two_iff_isIndepSet_compl hn).mp hS
    have hshift : (fun x : Fin n ↦ x + 1) '' Sᶜ ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      by_contra hx1
      have hadj : (cycleGraph n).Adj x (x + 1) := TauCeti.cycleGraph_adj_add_one hn x
      exact hindep hx hx1 hadj.ne hadj
    have hinj : Function.Injective (fun x : Fin n ↦ x + 1) := add_left_injective 1
    have hle : Sᶜ.ncard ≤ S.ncard := by
      calc Sᶜ.ncard = ((fun x : Fin n ↦ x + 1) '' Sᶜ).ncard :=
            (Set.ncard_image_of_injective _ hinj).symm
        _ ≤ S.ncard := Set.ncard_le_ncard hshift (Set.toFinite S)
    have hsum : S.ncard + Sᶜ.ncard = n := by
      simpa [Nat.card_fin] using Set.ncard_add_ncard_compl S
    omega

/-- For `3 ≤ n` and `3 ≤ k`, the cycle graph `cycleGraph n` is `k`-inconvertible. -/
theorem cycleGraph_isThresholdInconvertible {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k) :
    (cycleGraph n).IsThresholdInconvertible k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine isThresholdInconvertible_of_forall_degree_lt fun v ↦ ?_
  have hdeg : ∀ {r : ℕ} (hr : r = m + 3) (y : Fin r), (cycleGraph r).degree y = 2 := by
    rintro _ rfl y
    exact cycleGraph_degree_three_le
  rw [hdeg (by omega : 3 + m = m + 3) v]
  omega

/-- Sharpness of `3 ≤ n` in `cycleGraph_thresholdConvNumber_two`: for `n = 2`,
`(cycleGraph 2).thresholdConvNumber 2 = 2`, whereas `(2 + 1) / 2 = 1`. -/
theorem cycleGraph_two_thresholdConvNumber_two :
    (cycleGraph 2).thresholdConvNumber 2 = 2 := by
  have hinconv : (cycleGraph 2).IsThresholdInconvertible 2 := by
    refine isThresholdInconvertible_of_forall_degree_lt fun v ↦ ?_
    fin_cases v <;> decide
  simpa [IsThresholdInconvertible] using hinconv

end CycleGraph

end SimpleGraph

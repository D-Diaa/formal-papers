module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Skorokhod's Representation Theorem on Compact Metrizable Spaces

Develops finite null-frontier ball partitions and finite partition refinements on compact
pseudometric spaces, and proves Skorokhod's almost-sure representation theorem for weakly
convergent sequences of Borel probability measures on compact metrizable spaces over the unit
interval equipped with Lebesgue measure.

Given a weakly convergent sequence $\mu_n \to \mu_0$ of Borel probability measures on a compact
metrizable space $E$, the proof constructs a nested refinement tower of finite measurable partitions
$(P_k)_{k \in \mathbb{N}}$ of mesh at most $2 \cdot 2^{-k}$ whose boundaries are $\mu_0$-null,
subdivides $[0, 1]$ into corresponding ordered intervals $I(\nu, k, i)$ of Lebesgue measure
$\nu(P_{k, i})$ for each probability measure $\nu$, defines the limiting map
$Y_0 : [0, 1] \to E$ as the almost-everywhere limit of cell-representative step functions, and
realizes each $Y_n : [0, 1] \to E$ on the level-$n$ interval subdivision via atomless standard Borel
transport (`MeasureTheory.Measure.exists_measurePreserving_sum_of_nullSingleton`). By the
portmanteau theorem on $\mu_0$-continuity cells, the interval endpoints converge for every fixed
level $k$, yielding $Y_n(u) \to Y_0(u)$ for Lebesgue-almost every $u \in [0, 1]$.

## Main declarations

- `MeasureTheory.Measure.exists_fin_partition_null_frontier_ball`: every finite Borel measure on a
  nonempty compact pseudometric space admits a finite measurable partition into null-frontier sets
  contained in balls of prescribed radius `r > 0`.
- `MeasureTheory.Measure.finPartition_refine_null_frontier`: finite product refinement of two
  measurable null-frontier partitions preserves measurability, pairwise disjointness, full coverage,
  and null boundaries.
- `MeasureTheory.exists_measurePreserving_tendsto_ae_of_tendsto_probabilityMeasure`: Skorokhod's
  representation theorem for weakly convergent sequences of Borel probability measures on compact
  metrizable spaces.
- `MeasureTheory.exists_measurePreserving_tendsto_ae_bool_witness`,
  `MeasureTheory.exists_measurePreserving_tendsto_ae_unitInterval_witness`: non-vacuity witnesses
  on `Bool` (varying non-Dirac mixtures) and `unitInterval` (moving Dirac masses).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Part 1: Finite Null-Frontier Partitions and Refinements -/

namespace Measure

/-- Every finite Borel measure on a nonempty compact pseudometric space admits a finite measurable
partition into sets of zero boundary measure, each contained in a ball of radius `r > 0`. -/
theorem exists_fin_partition_null_frontier_ball
    {E : Type*} [PseudoMetricSpace E] [CompactSpace E] [Nonempty E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) :
    ∃ (m : ℕ) (A : Fin m → Set E),
      0 < m ∧
      (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Disjoint on A) ∧
      (⋃ i, A i) = Set.univ ∧
      (∀ i, ν (frontier (A i)) = 0) ∧
      (∀ i, ∃ x : E, A i ⊆ Metric.ball x r) := by
  classical
  have hcov : (Set.univ : Set E) ⊆ ⋃ x : E, Metric.ball x (r / 2) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : E ↦ Metric.ball x (r / 2)) (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty E›
    have hx₀ : x₀ ∈ ⋃ c ∈ t, Metric.ball c (r / 2) := ht (Set.mem_univ x₀)
    simp only [Set.mem_iUnion, exists_prop] at hx₀
    exact ⟨hx₀.choose, hx₀.choose_spec.1⟩
  let e := t.equivFin
  let m : ℕ := t.card
  have hm : 0 < m := Finset.card_pos.mpr ht_ne
  let c : Fin m → E := fun i ↦ (e.symm i : E)
  obtain ⟨ρ, ⟨hρ_half, hρ_r⟩, hρ⟩ :=
    ν.exists_forall_null_frontier_thickening (fun i : Fin m ↦ {c i}) (half_lt_self hr)
  simp only [Metric.thickening_singleton] at hρ
  let B : Fin m → Set E := fun i ↦ Metric.ball (c i) ρ
  have hBm : ∀ i, MeasurableSet (B i) := fun _ ↦ measurableSet_ball
  have hBu : (⋃ i, B i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : x ∈ ⋃ y ∈ t, Metric.ball y (r / 2) := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion, exists_prop] at hx
    rcases hx with ⟨y, hy, hxy⟩
    refine Set.mem_iUnion.mpr ⟨e ⟨y, hy⟩, ?_⟩
    have hcy : c (e ⟨y, hy⟩) = y := by simp [c]
    dsimp only [B]
    rw [hcy]
    exact Metric.ball_subset_ball hρ_half.le hxy
  refine ⟨m, disjointed B, hm, ?_, disjoint_disjointed B, ?_, ?_, ?_⟩
  · exact fun i ↦ disjointedRec (p := MeasurableSet) (fun _ j htj ↦ htj.diff (hBm j)) (hBm i)
  · rw [iUnion_disjointed, hBu]
  · intro i
    refine disjointedRec (p := fun s ↦ ν (frontier s) = 0) (fun s j hsj ↦ ?_) (hρ i)
    rw [Set.sdiff_eq]
    exact null_frontier_inter hsj (by rw [frontier_compl]; exact hρ j)
  · exact fun i ↦ ⟨c i, (disjointed_subset B i).trans (Metric.ball_subset_ball hρ_r.le)⟩

/-- Refining two finite measurable null-frontier partitions by pairwise intersections along
`finProdFinEquiv` preserves measurability, pairwise disjointness, full coverage, and
`ν`-null boundaries. -/
theorem finPartition_refine_null_frontier
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (ν : Measure E)
    {m n : ℕ} {A : Fin m → Set E} {B : Fin n → Set E}
    (hAm : ∀ i, MeasurableSet (A i)) (hAd : Pairwise (Disjoint on A))
    (hAu : (⋃ i, A i) = Set.univ) (hAf : ∀ i, ν (frontier (A i)) = 0)
    (hBm : ∀ j, MeasurableSet (B j)) (hBd : Pairwise (Disjoint on B))
    (hBu : (⋃ j, B j) = Set.univ) (hBf : ∀ j, ν (frontier (B j)) = 0) :
    (∀ k : Fin (m * n),
      MeasurableSet (A (finProdFinEquiv.symm k).1 ∩ B (finProdFinEquiv.symm k).2)) ∧
    Pairwise (Disjoint on fun k : Fin (m * n) ↦
      A (finProdFinEquiv.symm k).1 ∩ B (finProdFinEquiv.symm k).2) ∧
    (⋃ k : Fin (m * n),
      A (finProdFinEquiv.symm k).1 ∩ B (finProdFinEquiv.symm k).2) = Set.univ ∧
    (∀ k : Fin (m * n),
      ν (frontier (A (finProdFinEquiv.symm k).1 ∩ B (finProdFinEquiv.symm k).2)) = 0) := by
  refine ⟨fun k ↦ (hAm _).inter (hBm _), ?_, ?_, fun k ↦ null_frontier_inter (hAf _) (hBf _)⟩
  · intro k₁ k₂ hne
    change Disjoint _ _
    have hp : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      finProdFinEquiv.symm.injective.ne hne
    rcases ne_or_eq (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1 with h1 | h1
    · exact (hAd h1).mono Set.inter_subset_left Set.inter_subset_left
    · have h2 : (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 := fun h2 ↦
        hp (Prod.ext h1 h2)
      exact (hBd h2).mono Set.inter_subset_right Set.inter_subset_right
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    have hxA : x ∈ ⋃ i, A i := hAu.symm ▸ Set.mem_univ x
    have hxB : x ∈ ⋃ j, B j := hBu.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [finProdFinEquiv.symm_apply_apply]
    exact ⟨hi, hj⟩

end Measure

/-! ### Part 2: Nested Null-Frontier Towers and Interval Subdivisions -/

section SkorokhodHelpers

section TowerDefs

variable {E : Type*} (S : ℕ → ℕ) (B : ∀ k, Fin (S k) → Set E)

private def towerSize : ℕ → ℕ
  | 0 => S 0
  | k + 1 => towerSize k * S (k + 1)

private lemma towerSize_pos (hS : ∀ k, 0 < S k) (k : ℕ) : 0 < towerSize S k := by
  induction k with
  | zero => exact hS 0
  | succ k ih => exact Nat.mul_pos ih (hS (k + 1))

private def towerCell : ∀ k, Fin (towerSize S k) → Set E
  | 0, i => B 0 i
  | k + 1, idx =>
    towerCell k (finProdFinEquiv.symm idx).1 ∩ B (k + 1) (finProdFinEquiv.symm idx).2

private def towerParent (k : ℕ) : Fin (towerSize S (k + 1)) → Fin (towerSize S k) :=
  fun idx ↦ (finProdFinEquiv.symm idx).1

private def towerAnc (k : ℕ) : ∀ d : ℕ, Fin (towerSize S (k + d)) → Fin (towerSize S k)
  | 0 => id
  | d + 1 => towerAnc k d ∘ towerParent S (k + d)

private lemma towerCell_meas [MeasurableSpace E] (hBm : ∀ k i, MeasurableSet (B k i))
    (k : ℕ) (i : Fin (towerSize S k)) : MeasurableSet (towerCell S B k i) := by
  induction k with
  | zero => exact hBm 0 i
  | succ k ih => exact (ih _).inter (hBm (k + 1) _)

private lemma towerCell_disj (hBd : ∀ k, Pairwise (Disjoint on B k)) (k : ℕ) :
    Pairwise (Disjoint on towerCell S B k) := by
  induction k with
  | zero => exact hBd 0
  | succ k ih =>
    intro idx₁ idx₂ hne
    change Disjoint _ _
    have hp : finProdFinEquiv.symm idx₁ ≠ finProdFinEquiv.symm idx₂ :=
      finProdFinEquiv.symm.injective.ne hne
    rcases ne_or_eq (finProdFinEquiv.symm idx₁).1 (finProdFinEquiv.symm idx₂).1 with h1 | h1
    · exact (ih h1).mono Set.inter_subset_left Set.inter_subset_left
    · have h2 : (finProdFinEquiv.symm idx₁).2 ≠ (finProdFinEquiv.symm idx₂).2 := fun h2 ↦
        hp (Prod.ext h1 h2)
      exact (hBd (k + 1) h2).mono Set.inter_subset_right Set.inter_subset_right

private lemma towerCell_union (hBu : ∀ k, (⋃ i, B k i) = Set.univ) (k : ℕ) :
    (⋃ i, towerCell S B k i) = Set.univ := by
  induction k with
  | zero => exact hBu 0
  | succ k ih =>
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx1 : x ∈ ⋃ i, towerCell S B k i := ih.symm ▸ Set.mem_univ x
    have hx2 : x ∈ ⋃ j, B (k + 1) j := (hBu (k + 1)).symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx1
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx2
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (i, j), ?_⟩
    simp only [towerCell, finProdFinEquiv.symm_apply_apply]
    exact ⟨hi, hj⟩

private lemma towerCell_null_frontier [TopologicalSpace E] [MeasurableSpace E] (μ₀ : Measure E)
    (hBf : ∀ k i, μ₀ (frontier (B k i)) = 0) (k : ℕ) (i : Fin (towerSize S k)) :
    μ₀ (frontier (towerCell S B k i)) = 0 := by
  induction k with
  | zero => exact hBf 0 i
  | succ k ih => exact null_frontier_inter (ih _) (hBf (k + 1) _)

private lemma towerCell_in_ball [PseudoMetricSpace E]
    (hBb : ∀ k i, ∃ x : E, B k i ⊆ Metric.ball x ((1 / 2 : ℝ) ^ k))
    (k : ℕ) (i : Fin (towerSize S k)) :
    ∃ x : E, towerCell S B k i ⊆ Metric.ball x ((1 / 2 : ℝ) ^ k) := by
  cases k with
  | zero => exact hBb 0 i
  | succ k =>
    obtain ⟨x, hx⟩ := hBb (k + 1) (finProdFinEquiv.symm i).2
    exact ⟨x, Set.inter_subset_right.trans hx⟩

private lemma towerCell_subset_parent (k : ℕ) (idx : Fin (towerSize S (k + 1))) :
    towerCell S B (k + 1) idx ⊆ towerCell S B k (towerParent S k idx) :=
  Set.inter_subset_left

private lemma towerCell_subset_anc (k d : ℕ) (idx : Fin (towerSize S (k + d))) :
    towerCell S B (k + d) idx ⊆ towerCell S B k (towerAnc S k d idx) := by
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact (towerCell_subset_parent S B (k + d) idx).trans (ih _)

private lemma towerCell_eq_iUnion_children (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (k : ℕ) (i : Fin (towerSize S k)) :
    towerCell S B k i = ⋃ j : Fin (S (k + 1)), towerCell S B (k + 1) (finProdFinEquiv (i, j)) := by
  simp only [towerCell, finProdFinEquiv.symm_apply_apply]
  rw [← Set.inter_iUnion, hBu (k + 1), Set.inter_univ]

private lemma towerCell_children_disj (hBd : ∀ k, Pairwise (Disjoint on B k))
    (k : ℕ) (i : Fin (towerSize S k)) :
    Pairwise (Disjoint on fun j : Fin (S (k + 1)) ↦
      towerCell S B (k + 1) (finProdFinEquiv (i, j))) := by
  intro j₁ j₂ hne
  apply towerCell_disj S B hBd (k + 1)
  intro heq
  exact hne (congrArg Prod.snd (finProdFinEquiv.injective heq))

private noncomputable def cellRep (x₀ : E) (k : ℕ) (i : Fin (towerSize S k)) : E := by
  classical
  exact if h : (towerCell S B k i).Nonempty then h.some else x₀

private lemma cellRep_mem (x₀ : E) (k : ℕ) (i : Fin (towerSize S k))
    (h : (towerCell S B k i).Nonempty) : cellRep S B x₀ k i ∈ towerCell S B k i := by
  classical
  simp only [cellRep, h, ↓reduceDIte]
  exact h.some_mem

end TowerDefs

section IntervalSubdivision

variable {E : Type*} [MeasurableSpace E] (S : ℕ → ℕ) (B : ∀ k, Fin (S k) → Set E)

private noncomputable def cellWeight (ν : Measure E) (k : ℕ) (i : Fin (towerSize S k)) : ℝ :=
  (ν (towerCell S B k i)).toReal

private lemma cellWeight_nonneg (ν : Measure E) (k : ℕ) (i : Fin (towerSize S k)) :
    0 ≤ cellWeight S B ν k i :=
  ENNReal.toReal_nonneg

private lemma sum_cellWeight_eq_one (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) :
    ∑ i : Fin (towerSize S k), cellWeight S B ν k i = 1 := by
  have hsum : (∑ i : Fin (towerSize S k), ν (towerCell S B k i)) = 1 := by
    rw [← tsum_fintype (L := .unconditional _),
      ← measure_iUnion (towerCell_disj S B hBd k) (towerCell_meas S B hBm k),
      towerCell_union S B hBu k, measure_univ]
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin (towerSize S k))),
      ν (towerCell S B k i) ≠ ⊤ := fun _ _ ↦ measure_ne_top _ _
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hfin, ENNReal.toReal_one] at hreal
  exact hreal

private lemma sum_cellWeight_children (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsFiniteMeasure ν] (k : ℕ) (i : Fin (towerSize S k)) :
    ∑ j : Fin (S (k + 1)), cellWeight S B ν (k + 1) (finProdFinEquiv (i, j)) =
      cellWeight S B ν k i := by
  have hsum : (∑ j : Fin (S (k + 1)), ν (towerCell S B (k + 1) (finProdFinEquiv (i, j)))) =
      ν (towerCell S B k i) := by
    rw [← tsum_fintype (L := .unconditional _),
      ← measure_iUnion (towerCell_children_disj S B hBd k i)
        (fun _ ↦ towerCell_meas S B hBm (k + 1) _),
      ← towerCell_eq_iUnion_children S B hBu k i]
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin (S (k + 1)))),
      ν (towerCell S B (k + 1) (finProdFinEquiv (i, j))) ≠ ⊤ := fun _ _ ↦ measure_ne_top _ _
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_sum hfin] at hreal
  exact hreal

private noncomputable def cumEndpoint (ν : Measure E) (k m : ℕ) : ℝ :=
  ∑ i : Fin (towerSize S k), if i.1 < m then cellWeight S B ν k i else 0

private lemma cumEndpoint_zero (ν : Measure E) (k : ℕ) : cumEndpoint S B ν k 0 = 0 := by
  simp [cumEndpoint]

private lemma cumEndpoint_nonneg (ν : Measure E) (k m : ℕ) :
    0 ≤ cumEndpoint S B ν k m := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact cellWeight_nonneg S B ν k i
  · exact le_rfl

private lemma cumEndpoint_monotone (ν : Measure E) (k : ℕ) :
    Monotone (cumEndpoint S B ν k) := by
  intro m₁ m₂ hm
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_lt_of_le h1 hm) h2
  · exact cellWeight_nonneg S B ν k i
  · exact le_rfl

private lemma cumEndpoint_of_ge (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k m : ℕ) (hm : towerSize S k ≤ m) :
    cumEndpoint S B ν k m = 1 := by
  rw [cumEndpoint]
  have hlt : ∀ i : Fin (towerSize S k), i.1 < m := fun i ↦ lt_of_lt_of_le i.2 hm
  simp only [hlt, ↓reduceIte]
  exact sum_cellWeight_eq_one S B hBm hBd hBu ν k

private lemma cumEndpoint_le_one (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k m : ℕ) :
    cumEndpoint S B ν k m ≤ 1 := by
  rcases le_or_gt (towerSize S k) m with hm | hm
  · exact (cumEndpoint_of_ge S B hBm hBd hBu ν k m hm).le
  · exact (cumEndpoint_monotone S B ν k hm.le).trans
      (cumEndpoint_of_ge S B hBm hBd hBu ν k _ le_rfl).le

private lemma cumEndpoint_mem_unitInterval (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k m : ℕ) :
    cumEndpoint S B ν k m ∈ unitInterval :=
  ⟨cumEndpoint_nonneg S B ν k m, cumEndpoint_le_one S B hBm hBd hBu ν k m⟩

private lemma cumEndpoint_succ_sub (ν : Measure E) (k : ℕ) (i : Fin (towerSize S k)) :
    cumEndpoint S B ν k (i.1 + 1) - cumEndpoint S B ν k i.1 = cellWeight S B ν k i := by
  simp only [cumEndpoint, ← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin (towerSize S k),
      (if j.1 < i.1 + 1 then cellWeight S B ν k j else 0) -
        (if j.1 < i.1 then cellWeight S B ν k j else 0) =
      if j = i then cellWeight S B ν k i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · have hj_val : j.1 ≠ i.1 := fun hv ↦ hj (Fin.ext hv)
      have hiff : j.1 < i.1 + 1 ↔ j.1 < i.1 := by omega
      simp [hj, hiff]
  simp_rw [hterm]
  simp

private lemma cumEndpoint_refine (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsFiniteMeasure ν] (k m : ℕ) :
    cumEndpoint S B ν (k + 1) (m * S (k + 1)) = cumEndpoint S B ν k m := by
  classical
  rw [cumEndpoint]
  change (∑ idx : Fin (towerSize S k * S (k + 1)),
    if idx.1 < m * S (k + 1) then cellWeight S B ν (k + 1) idx else 0) = cumEndpoint S B ν k m
  rw [← Equiv.sum_comp (finProdFinEquiv (m := towerSize S k) (n := S (k + 1))),
    Fintype.sum_prod_type]
  have hcond : ∀ (i : Fin (towerSize S k)) (j : Fin (S (k + 1))),
      ((finProdFinEquiv (i, j)).1 < m * S (k + 1)) ↔ i.1 < m := by
    intro i j
    change j.1 + S (k + 1) * i.1 < m * S (k + 1) ↔ i.1 < m
    constructor
    · intro h
      by_contra him
      have hmi : m ≤ i.1 := Nat.le_of_not_lt him
      have hle : m * S (k + 1) ≤ j.1 + S (k + 1) * i.1 :=
        (Nat.mul_le_mul_right _ hmi).trans
          (by rw [Nat.mul_comm i.1]; exact Nat.le_add_left _ _)
      exact (Nat.not_lt_of_ge hle) h
    · intro him
      calc j.1 + S (k + 1) * i.1 < S (k + 1) + S (k + 1) * i.1 := Nat.add_lt_add_right j.2 _
        _ = (i.1 + 1) * S (k + 1) := by ring
        _ ≤ m * S (k + 1) := Nat.mul_le_mul_right _ him
  simp_rw [hcond]
  rw [cumEndpoint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceIte]
    exact sum_cellWeight_children S B hBm hBd hBu ν k i
  · simp [hi]

private def cellInt (ν : Measure E) (k : ℕ) (i : Fin (towerSize S k)) : Set unitInterval :=
  {u : unitInterval | cumEndpoint S B ν k i.1 ≤ u.1 ∧
    (i.1 + 1 < towerSize S k → u.1 < cumEndpoint S B ν k (i.1 + 1))}

private lemma measurableSet_cellInt (ν : Measure E) (k : ℕ) (i : Fin (towerSize S k)) :
    MeasurableSet (cellInt S B ν k i) := by
  by_cases hi : i.1 + 1 < towerSize S k
  · have hset : cellInt S B ν k i = (fun u : unitInterval ↦ u.1) ⁻¹'
        Set.Ico (cumEndpoint S B ν k i.1) (cumEndpoint S B ν k (i.1 + 1)) := by
      ext u
      simp [cellInt, hi]
    rw [hset]
    exact measurable_subtype_coe measurableSet_Ico
  · have hset : cellInt S B ν k i =
        (fun u : unitInterval ↦ u.1) ⁻¹' Set.Ici (cumEndpoint S B ν k i.1) := by
      ext u
      simp [cellInt, hi]
    rw [hset]
    exact measurable_subtype_coe measurableSet_Ici

private lemma pairwise_disjoint_cellInt (ν : Measure E) (k : ℕ) :
    Pairwise (Disjoint on cellInt S B ν k) := by
  intro i j hij
  change Disjoint (cellInt S B ν k i) (cellInt S B ν k j)
  rw [Set.disjoint_left]
  intro u hui huj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
  · have hle : cumEndpoint S B ν k (i.1 + 1) ≤ cumEndpoint S B ν k j.1 :=
      cumEndpoint_monotone S B ν k hlt
    linarith [hui.2 (lt_of_le_of_lt hlt j.2), huj.1]
  · have hle : cumEndpoint S B ν k (j.1 + 1) ≤ cumEndpoint S B ν k i.1 :=
      cumEndpoint_monotone S B ν k hlt
    linarith [huj.2 (lt_of_le_of_lt hlt i.2), hui.1]

private lemma iUnion_cellInt (hS : ∀ k, 0 < S k) (ν : Measure E) (k : ℕ) :
    (⋃ i, cellInt S B ν k i) = Set.univ := by
  refine Set.eq_univ_of_forall fun u ↦ ?_
  let T : Finset (Fin (towerSize S k)) :=
    Finset.univ.filter fun i : Fin (towerSize S k) ↦ cumEndpoint S B ν k i.1 ≤ u.1
  have hT_ne : T.Nonempty := by
    refine ⟨⟨0, towerSize_pos S hS k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [cumEndpoint_zero]
    exact u.2.1
  let i := T.max' hT_ne
  refine Set.mem_iUnion.mpr ⟨i, (Finset.mem_filter.mp (Finset.max'_mem T hT_ne)).2, fun hlt ↦ ?_⟩
  let i' : Fin (towerSize S k) := ⟨i.1 + 1, hlt⟩
  by_contra hnot
  push Not at hnot
  have hmax := Finset.le_max' T i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
  have hval : i'.1 ≤ i.1 := hmax
  dsimp [i'] at hval
  omega

private lemma volume_cellInt (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) (i : Fin (towerSize S k)) :
    (volume : Measure unitInterval) (cellInt S B ν k i) = ν (towerCell S B k i) := by
  have ha := cumEndpoint_mem_unitInterval S B hBm hBd hBu ν k i.1
  have hb := cumEndpoint_mem_unitInterval S B hBm hBd hBu ν k (i.1 + 1)
  have hdiff := cumEndpoint_succ_sub S B ν k i
  by_cases hi : i.1 + 1 < towerSize S k
  · have hset : cellInt S B ν k i =
        Set.Ico ⟨cumEndpoint S B ν k i.1, ha⟩ ⟨cumEndpoint S B ν k (i.1 + 1), hb⟩ := by
      ext u
      simp only [cellInt, hi, forall_true_left, Set.mem_Ico, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [hset, unitInterval.volume_Ico]
    change ENNReal.ofReal (cumEndpoint S B ν k (i.1 + 1) - cumEndpoint S B ν k i.1) =
      ν (towerCell S B k i)
    rw [hdiff, cellWeight, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have hge : towerSize S k ≤ i.1 + 1 := Nat.le_of_not_lt hi
    have h1 : cumEndpoint S B ν k (i.1 + 1) = 1 :=
      cumEndpoint_of_ge S B hBm hBd hBu ν k _ hge
    have hset : cellInt S B ν k i = Set.Ici ⟨cumEndpoint S B ν k i.1, ha⟩ := by
      ext u
      simp only [cellInt, hi, IsEmpty.forall_iff, and_true, Set.mem_Ici, Set.mem_ofPred_eq]
      exact Iff.rfl
    rw [hset, unitInterval.volume_Ici]
    change ENNReal.ofReal (1 - cumEndpoint S B ν k i.1) = ν (towerCell S B k i)
    rw [← h1, hdiff, cellWeight, ENNReal.ofReal_toReal (measure_ne_top _ _)]

private lemma cellInt_subset_parent (hS : ∀ k, 0 < S k) (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsFiniteMeasure ν] (k : ℕ) (idx : Fin (towerSize S (k + 1))) :
    cellInt S B ν (k + 1) idx ⊆ cellInt S B ν k (towerParent S k idx) := by
  intro u hu
  let i : Fin (towerSize S k) := towerParent S k idx
  let j : Fin (S (k + 1)) := (finProdFinEquiv.symm idx).2
  have hidx : idx = finProdFinEquiv (i, j) := (finProdFinEquiv.apply_symm_apply idx).symm
  have hval : idx.1 = j.1 + S (k + 1) * i.1 := by rw [hidx]; rfl
  have hlo : i.1 * S (k + 1) ≤ idx.1 := by rw [hval]; nlinarith
  have hhi : idx.1 + 1 ≤ (i.1 + 1) * S (k + 1) := by
    rw [hval]
    have hj : j.1 + 1 ≤ S (k + 1) := j.2
    nlinarith
  refine ⟨?_, fun hi_lt ↦ ?_⟩
  · calc cumEndpoint S B ν k i.1
        = cumEndpoint S B ν (k + 1) (i.1 * S (k + 1)) :=
          (cumEndpoint_refine S B hBm hBd hBu ν k i.1).symm
      _ ≤ cumEndpoint S B ν (k + 1) idx.1 := cumEndpoint_monotone S B ν (k + 1) hlo
      _ ≤ u.1 := hu.1
  · have hidx_lt : idx.1 + 1 < towerSize S (k + 1) :=
      lt_of_le_of_lt hhi (Nat.mul_lt_mul_of_pos_right hi_lt (hS (k + 1)))
    calc u.1 < cumEndpoint S B ν (k + 1) (idx.1 + 1) := hu.2 hidx_lt
      _ ≤ cumEndpoint S B ν (k + 1) ((i.1 + 1) * S (k + 1)) :=
          cumEndpoint_monotone S B ν (k + 1) hhi
      _ = cumEndpoint S B ν k (i.1 + 1) := cumEndpoint_refine S B hBm hBd hBu ν k (i.1 + 1)

private lemma cellInt_subset_anc (hS : ∀ k, 0 < S k) (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsFiniteMeasure ν] (k d : ℕ) (idx : Fin (towerSize S (k + d))) :
    cellInt S B ν (k + d) idx ⊆ cellInt S B ν k (towerAnc S k d idx) := by
  induction d with
  | zero => exact Subset.rfl
  | succ d ih =>
    exact (cellInt_subset_parent S B hS hBm hBd hBu ν (k + d) idx).trans (ih _)

private noncomputable def cellIdx (hS : ∀ k, 0 < S k) (ν : Measure E) (k : ℕ)
    (u : unitInterval) : Fin (towerSize S k) :=
  Classical.choose (Set.mem_iUnion.mp ((iUnion_cellInt S B hS ν k).symm ▸ Set.mem_univ u))

private lemma mem_cellInt_cellIdx (hS : ∀ k, 0 < S k) (ν : Measure E) (k : ℕ)
    (u : unitInterval) : u ∈ cellInt S B ν k (cellIdx S B hS ν k u) :=
  Classical.choose_spec (Set.mem_iUnion.mp ((iUnion_cellInt S B hS ν k).symm ▸ Set.mem_univ u))

private lemma cellIdx_eq_of_mem (hS : ∀ k, 0 < S k) (ν : Measure E) (k : ℕ)
    {u : unitInterval} {i : Fin (towerSize S k)} (hu : u ∈ cellInt S B ν k i) :
    cellIdx S B hS ν k u = i := by
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_cellInt S B ν k hne)
    (mem_cellInt_cellIdx S B hS ν k u) hu

private lemma measurable_cellIdx (hS : ∀ k, 0 < S k) (ν : Measure E) (k : ℕ) :
    Measurable (cellIdx S B hS ν k) := by
  intro s _
  have hpre : cellIdx S B hS ν k ⁻¹' s = ⋃ i ∈ s, cellInt S B ν k i := by
    ext u
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨fun hu ↦ ⟨_, hu, mem_cellInt_cellIdx S B hS ν k u⟩,
      fun ⟨i, hi, hui⟩ ↦ (cellIdx_eq_of_mem S B hS ν k hui).symm ▸ hi⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦ measurableSet_cellInt S B ν k i

private lemma towerAnc_cellIdx_eq (hS : ∀ k, 0 < S k) (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (ν : Measure E) [IsFiniteMeasure ν] (u : unitInterval) (k d : ℕ) :
    towerAnc S k d (cellIdx S B hS ν (k + d) u) = cellIdx S B hS ν k u :=
  (cellIdx_eq_of_mem S B hS ν k
    (cellInt_subset_anc S B hS hBm hBd hBu ν k d _
      (mem_cellInt_cellIdx S B hS ν (k + d) u))).symm

private noncomputable def limitEndpoints (ν₀ : Measure E) : Set unitInterval :=
  ⋃ (k : ℕ) (m : Fin (towerSize S k + 1)),
    {u : unitInterval | u.1 = cumEndpoint S B ν₀ k m.1}

private lemma measurableSet_limitEndpoints (ν₀ : Measure E) :
    MeasurableSet (limitEndpoints S B ν₀) :=
  MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun m ↦
    measurable_subtype_coe (measurableSet_singleton (cumEndpoint S B ν₀ k m.1))

private lemma volume_limitEndpoints (ν₀ : Measure E) :
    (volume : Measure unitInterval) (limitEndpoints S B ν₀) = 0 := by
  refine measure_iUnion_null fun k ↦ measure_iUnion_null fun m ↦ ?_
  have hsub : {u : unitInterval | u.1 = cumEndpoint S B ν₀ k m.1} ⊆
      ⋃ (h : cumEndpoint S B ν₀ k m.1 ∈ unitInterval),
        ({⟨cumEndpoint S B ν₀ k m.1, h⟩} : Set unitInterval) := by
    intro u hu
    refine Set.mem_iUnion.mpr ⟨hu ▸ u.2, Set.mem_singleton_iff.mpr (Subtype.ext hu)⟩
  refine measure_mono_null hsub ?_
  by_cases hmem : cumEndpoint S B ν₀ k m.1 ∈ unitInterval <;> simp [hmem]

private lemma strict_cellInt_of_not_mem_limitEndpoints (hS : ∀ k, 0 < S k)
    (hBm : ∀ k i, MeasurableSet (B k i)) (hBd : ∀ k, Pairwise (Disjoint on B k))
    (hBu : ∀ k, (⋃ i, B k i) = Set.univ) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {u : unitInterval} (hu : u ∉ limitEndpoints S B ν₀) (k : ℕ) :
    cumEndpoint S B ν₀ k (cellIdx S B hS ν₀ k u).1 < u.1 ∧
      u.1 < cumEndpoint S B ν₀ k ((cellIdx S B hS ν₀ k u).1 + 1) := by
  let i := cellIdx S B hS ν₀ k u
  have hmem := mem_cellInt_cellIdx S B hS ν₀ k u
  have hne₁ : u.1 ≠ cumEndpoint S B ν₀ k i.1 := fun heq ↦ hu <|
    Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, heq⟩⟩
  have hne₂ : u.1 ≠ cumEndpoint S B ν₀ k (i.1 + 1) := fun heq ↦ hu <|
    Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, heq⟩⟩
  refine ⟨lt_of_le_of_ne hmem.1 hne₁.symm, ?_⟩
  by_cases hlt : i.1 + 1 < towerSize S k
  · exact hmem.2 hlt
  · have hge : towerSize S k ≤ i.1 + 1 := Nat.le_of_not_lt hlt
    rw [cumEndpoint_of_ge S B hBm hBd hBu ν₀ k (i.1 + 1) hge]
    exact lt_of_le_of_ne u.2.2
      (by simpa [cumEndpoint_of_ge S B hBm hBd hBu ν₀ k (i.1 + 1) hge] using hne₂)

private lemma cell_nonempty_of_not_mem_limitEndpoints (hS : ∀ k, 0 < S k)
    (hBm : ∀ k i, MeasurableSet (B k i)) (hBd : ∀ k, Pairwise (Disjoint on B k))
    (hBu : ∀ k, (⋃ i, B k i) = Set.univ) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    {u : unitInterval} (hu : u ∉ limitEndpoints S B ν₀) (k : ℕ) :
    (towerCell S B k (cellIdx S B hS ν₀ k u)).Nonempty := by
  have hstrict := strict_cellInt_of_not_mem_limitEndpoints S B hS hBm hBd hBu ν₀ hu k
  have hpos : 0 < cellWeight S B ν₀ k (cellIdx S B hS ν₀ k u) := by
    rw [← cumEndpoint_succ_sub]
    linarith [hstrict.1, hstrict.2]
  have hne0 : ν₀ (towerCell S B k (cellIdx S B hS ν₀ k u)) ≠ 0 := by
    intro hz
    rw [cellWeight, hz, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hne0 (by simp [hemp])

end IntervalSubdivision

section CauchyApprox

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
variable (S : ℕ → ℕ) (B : ∀ k, Fin (S k) → Set E)

private lemma cauchySeq_approx (hS : ∀ k, 0 < S k) (hBm : ∀ k i, MeasurableSet (B k i))
    (hBd : ∀ k, Pairwise (Disjoint on B k)) (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (hBb : ∀ k i, ∃ x : E, B k i ⊆ Metric.ball x ((1 / 2 : ℝ) ^ k))
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (x₀ : E)
    {u : unitInterval} (hu : u ∉ limitEndpoints S B ν₀) :
    CauchySeq (fun k ↦ cellRep S B x₀ k (cellIdx S B hS ν₀ k u)) := by
  refine cauchySeq_of_le_tendsto_0' (fun k ↦ 2 * (1 / 2 : ℝ) ^ k) (fun k m hkm ↦ ?_) ?_
  · obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hkm
    have hk_mem : cellRep S B x₀ k (cellIdx S B hS ν₀ k u) ∈
        towerCell S B k (cellIdx S B hS ν₀ k u) :=
      cellRep_mem S B x₀ k _ (cell_nonempty_of_not_mem_limitEndpoints S B hS hBm hBd hBu ν₀ hu k)
    have hm_mem : cellRep S B x₀ (k + dm) (cellIdx S B hS ν₀ (k + dm) u) ∈
        towerCell S B k (cellIdx S B hS ν₀ k u) := by
      have hm := cellRep_mem S B x₀ (k + dm) _
        (cell_nonempty_of_not_mem_limitEndpoints S B hS hBm hBd hBu ν₀ hu (k + dm))
      have hsub := towerCell_subset_anc S B k dm (cellIdx S B hS ν₀ (k + dm) u)
      rw [towerAnc_cellIdx_eq S B hS hBm hBd hBu ν₀ u k dm] at hsub
      exact hsub hm
    obtain ⟨c, hc⟩ := towerCell_in_ball S B hBb k (cellIdx S B hS ν₀ k u)
    have h1 : dist (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)) c < (1 / 2 : ℝ) ^ k :=
      Metric.mem_ball.mp (hc hk_mem)
    have h2 : dist (cellRep S B x₀ (k + dm) (cellIdx S B hS ν₀ (k + dm) u)) c < (1 / 2 : ℝ) ^ k :=
      Metric.mem_ball.mp (hc hm_mem)
    exact le_trans (dist_triangle_right _ _ c) (by linarith)
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2

private lemma integral_step_eq_sum [OpensMeasurableSpace E] (hS : ∀ k, 0 < S k)
    (hBm : ∀ k i, MeasurableSet (B k i)) (hBd : ∀ k, Pairwise (Disjoint on B k))
    (hBu : ∀ k, (⋃ i, B k i) = Set.univ) (ν₀ : Measure E) [IsProbabilityMeasure ν₀]
    (x₀ : E) (k : ℕ) (f : E →ᵇ ℝ) :
    ∫ u : unitInterval, f (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)) ∂volume =
      ∑ i : Fin (towerSize S k), (ν₀.real (towerCell S B k i)) * f (cellRep S B x₀ k i) := by
  have hm : Measurable fun u : unitInterval ↦
      f (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)) :=
    f.continuous.measurable.comp
      ((measurable_from_top (f := cellRep S B x₀ k)).comp (measurable_cellIdx S B hS ν₀ k))
  have hInt : ∀ i : Fin (towerSize S k),
      IntegrableOn (fun u : unitInterval ↦ f (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)))
        (cellInt S B ν₀ k i) volume := fun _ ↦
    (Integrable.of_bound hm.aestronglyMeasurable ‖f‖
      (.of_forall fun _ ↦ f.norm_coe_le_norm _)).integrableOn
  rw [← setIntegral_univ, ← iUnion_cellInt S B hS ν₀ k,
    integral_iUnion_fintype (measurableSet_cellInt S B ν₀ k)
      (pairwise_disjoint_cellInt S B ν₀ k) hInt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : Set.EqOn (fun u : unitInterval ↦ f (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)))
      (fun _ ↦ f (cellRep S B x₀ k i)) (cellInt S B ν₀ k i) := fun u hu ↦ by
    dsimp only
    rw [cellIdx_eq_of_mem S B hS ν₀ k hu]
  rw [setIntegral_congr_fun (measurableSet_cellInt S B ν₀ k i) hcongr, setIntegral_const,
    smul_eq_mul, Measure.real, volume_cellInt S B hBm hBd hBu ν₀ k i]
  rfl

end CauchyApprox

section LimitConstruction

variable {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
variable (S : ℕ → ℕ) (B : ∀ k, Fin (S k) → Set E)

private lemma tendsto_integral_step (hS : ∀ k, 0 < S k)
    (hBm : ∀ k i, MeasurableSet (B k i)) (hBd : ∀ k, Pairwise (Disjoint on B k))
    (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (hBb : ∀ k i, ∃ x : E, B k i ⊆ Metric.ball x ((1 / 2 : ℝ) ^ k))
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (x₀ : E) (f : E →ᵇ ℝ) :
    Tendsto (fun k ↦ ∫ u : unitInterval, f (cellRep S B x₀ k (cellIdx S B hS ν₀ k u)) ∂volume)
      atTop (𝓝 (∫ x, f x ∂ν₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
      (ε / 2) (half_pos hε)
  have hpow : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow δ hδ
  refine ⟨K, fun k hk ↦ ?_⟩
  have h2k : 2 * (1 / 2 : ℝ) ^ k < δ := by
    have hdk := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdk
    exact hdk
  rw [integral_step_eq_sum S B hS hBm hBd hBu ν₀ x₀ k f]
  have hsplit : ∫ x, f x ∂ν₀ =
      ∑ i : Fin (towerSize S k), ∫ x in towerCell S B k i, f x ∂ν₀ := by
    rw [← setIntegral_univ, ← towerCell_union S B hBu k]
    exact integral_iUnion_fintype (towerCell_meas S B hBm k) (towerCell_disj S B hBd k)
      (fun _ ↦ (f.integrable ν₀).integrableOn)
  rw [Real.dist_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : Fin (towerSize S k),
      |((ν₀.real (towerCell S B k i)) * f (cellRep S B x₀ k i)) -
        ∫ x in towerCell S B k i, f x ∂ν₀| ≤ (ε / 2) * ν₀.real (towerCell S B k i) := by
    intro i
    by_cases hne : (towerCell S B k i).Nonempty
    · have hconst : ν₀.real (towerCell S B k i) * f (cellRep S B x₀ k i) =
          ∫ _ in towerCell S B k i, f (cellRep S B x₀ k i) ∂ν₀ := by
        rw [setIntegral_const, smul_eq_mul]
      rw [hconst, ← integral_sub (integrable_const (f (cellRep S B x₀ k i))).integrableOn
        (f.integrable ν₀).integrableOn, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_sub : IntegrableOn (fun x ↦ ‖f (cellRep S B x₀ k i) - f x‖)
          (towerCell S B k i) ν₀ :=
        ((integrable_const (f (cellRep S B x₀ k i))).integrableOn.sub
          (f.integrable ν₀).integrableOn).norm
      have hle : ∫ x in towerCell S B k i, ‖f (cellRep S B x₀ k i) - f x‖ ∂ν₀ ≤
          ∫ _ in towerCell S B k i, (ε / 2) ∂ν₀ := by
        refine integral_mono_ae hint_sub (integrable_const (ε / 2)).integrableOn ?_
        filter_upwards [ae_restrict_mem (towerCell_meas S B hBm k i)] with x hx
        obtain ⟨c, hc⟩ := towerCell_in_ball S B hBb k i
        have h1 : dist (cellRep S B x₀ k i) c < (1 / 2 : ℝ) ^ k :=
          Metric.mem_ball.mp (hc (cellRep_mem S B x₀ k i hne))
        have h2 : dist x c < (1 / 2 : ℝ) ^ k := Metric.mem_ball.mp (hc hx)
        exact (hfδ ((dist_triangle_right _ _ c).trans_lt (by linarith))).le
      calc ∫ x in towerCell S B k i, ‖f (cellRep S B x₀ k i) - f x‖ ∂ν₀
          ≤ ∫ _ in towerCell S B k i, (ε / 2) ∂ν₀ := hle
        _ = (ε / 2) * ν₀.real (towerCell S B k i) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  calc |∑ i : Fin (towerSize S k),
          ((ν₀.real (towerCell S B k i)) * f (cellRep S B x₀ k i) -
            ∫ x in towerCell S B k i, f x ∂ν₀)|
      ≤ ∑ i : Fin (towerSize S k),
          |(ν₀.real (towerCell S B k i)) * f (cellRep S B x₀ k i) -
            ∫ x in towerCell S B k i, f x ∂ν₀| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (towerSize S k), (ε / 2) * ν₀.real (towerCell S B k i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (ε / 2) * ∑ i : Fin (towerSize S k), ν₀.real (towerCell S B k i) :=
        (Finset.mul_sum _ _ _).symm
    _ = (ε / 2) * 1 := by
        congr 1
        simpa [Measure.real, cellWeight] using sum_cellWeight_eq_one S B hBm hBd hBu ν₀ k
    _ < ε := by linarith

private lemma limitMap_measurePreserving [CompleteSpace E] (hS : ∀ k, 0 < S k)
    (hBm : ∀ k i, MeasurableSet (B k i)) (hBd : ∀ k, Pairwise (Disjoint on B k))
    (hBu : ∀ k, (⋃ i, B k i) = Set.univ)
    (hBb : ∀ k i, ∃ x : E, B k i ⊆ Metric.ball x ((1 / 2 : ℝ) ^ k))
    (ν₀ : Measure E) [IsProbabilityMeasure ν₀] (x₀ : E) :
    ∃ Y₀ : unitInterval → E, MeasurePreserving Y₀ volume ν₀ ∧
      ∀ {u : unitInterval}, u ∉ limitEndpoints S B ν₀ →
        ∀ k : ℕ, Y₀ u ∈ closure (towerCell S B k (cellIdx S B hS ν₀ k u)) := by
  classical
  have : Nonempty E := ⟨x₀⟩
  let N₀ := limitEndpoints S B ν₀
  let s₀ : ℕ → unitInterval → E := fun k u ↦ cellRep S B x₀ k (cellIdx S B hS ν₀ k u)
  let Y₀ : unitInterval → E := fun u ↦ if u ∈ N₀ then x₀ else limUnder atTop (fun k ↦ s₀ k u)
  have hN₀_meas : MeasurableSet N₀ := measurableSet_limitEndpoints S B ν₀
  have hN₀_null : (volume : Measure unitInterval) N₀ = 0 := volume_limitEndpoints S B ν₀
  have hs₀_meas : ∀ k, Measurable (s₀ k) := fun k ↦
    (measurable_from_top (f := cellRep S B x₀ k)).comp (measurable_cellIdx S B hS ν₀ k)
  let g₀ : ℕ → unitInterval → E := fun k u ↦ if u ∈ N₀ then x₀ else s₀ k u
  have hg₀_meas : ∀ k, Measurable (g₀ k) := fun k ↦
    Measurable.ite hN₀_meas measurable_const (hs₀_meas k)
  have hg₀_lim : ∀ u : unitInterval, Tendsto (fun k ↦ g₀ k u) atTop (𝓝 (Y₀ u)) := by
    intro u
    by_cases hu : u ∈ N₀
    · simp [g₀, Y₀, hu]
    · simp only [g₀, Y₀, hu, ↓reduceIte]
      exact tendsto_nhds_limUnder
        (cauchySeq_tendsto_of_complete (cauchySeq_approx S B hS hBm hBd hBu hBb ν₀ x₀ hu))
  have hY₀_meas : Measurable Y₀ :=
    measurable_of_tendsto_metrizable hg₀_meas (tendsto_pi_nhds.mpr hg₀_lim)
  refine ⟨Y₀, ⟨hY₀_meas, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩,
    fun {u} hu k ↦ ?_⟩
  · rw [integral_map hY₀_meas.aemeasurable f.continuous.aestronglyMeasurable]
    have hdom : Tendsto (fun k ↦ ∫ u : unitInterval, f (g₀ k u) ∂volume) atTop
        (𝓝 (∫ u : unitInterval, f (Y₀ u) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun k ↦ (f.continuous.measurable.comp (hg₀_meas k)).aestronglyMeasurable)
        (integrable_const _) (fun k ↦ .of_forall fun u ↦ f.norm_coe_le_norm (g₀ k u))
        (.of_forall fun u ↦ (f.continuous.tendsto (Y₀ u)).comp (hg₀_lim u))
    have hcongr : ∀ k, ∫ u : unitInterval, f (g₀ k u) ∂volume =
        ∫ u : unitInterval, f (s₀ k u) ∂volume := by
      intro k
      refine integral_congr_ae ?_
      have hcompl : ∀ᵐ u ∂(volume : Measure unitInterval), u ∉ N₀ := by
        rw [ae_iff]
        simpa using hN₀_null
      filter_upwards [hcompl] with u hu
      simp [g₀, hu]
    simp_rw [hcongr] at hdom
    exact tendsto_nhds_unique hdom (tendsto_integral_step S B hS hBm hBd hBu hBb ν₀ x₀ f)
  · have hev_s : ∀ᶠ m in atTop, s₀ m u ∈ towerCell S B k (cellIdx S B hS ν₀ k u) := by
      rw [eventually_atTop]
      refine ⟨k, fun m hm ↦ ?_⟩
      obtain ⟨dm, rfl⟩ := Nat.exists_eq_add_of_le hm
      have hsm := cellRep_mem S B x₀ (k + dm) (cellIdx S B hS ν₀ (k + dm) u)
        (cell_nonempty_of_not_mem_limitEndpoints S B hS hBm hBd hBu ν₀ hu (k + dm))
      have hsub := towerCell_subset_anc S B k dm (cellIdx S B hS ν₀ (k + dm) u)
      rw [towerAnc_cellIdx_eq S B hS hBm hBd hBu ν₀ u k dm] at hsub
      exact hsub hsm
    have hlim_s : Tendsto (fun m ↦ s₀ m u) atTop (𝓝 (Y₀ u)) := by
      dsimp only [Y₀]
      rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
      exact tendsto_nhds_limUnder
        (cauchySeq_tendsto_of_complete (cauchySeq_approx S B hS hBm hBd hBu hBb ν₀ x₀ hu))
    exact isClosed_closure.mem_of_tendsto hlim_s (hev_s.mono fun _ h ↦ subset_closure h)

end LimitConstruction

end SkorokhodHelpers

/-! ### Part 3: Skorokhod's Representation Theorem on Compact Metrizable Spaces -/

/-- **Skorokhod's representation theorem on compact metrizable spaces.** Let `E` be a compact
metrizable space equipped with its Borel `σ`-algebra, and let `μ : ℕ → ProbabilityMeasure E`
converge weakly to `μ₀ : ProbabilityMeasure E`. Then there exist measurable maps
`Y : ℕ → unitInterval → E` and `Y₀ : unitInterval → E` pushing Lebesgue measure `volume` on
`unitInterval` forward to `μ n` and `μ₀` respectively, such that `Y n u → Y₀ u` for
Lebesgue-almost every `u ∈ unitInterval`. -/
theorem exists_measurePreserving_tendsto_ae_of_tendsto_probabilityMeasure
    {E : Type*} [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : ℕ → ProbabilityMeasure E} {μ₀ : ProbabilityMeasure E}
    (hμ : Tendsto μ atTop (𝓝 μ₀)) :
    ∃ (Y : ℕ → unitInterval → E) (Y₀ : unitInterval → E),
      (∀ n, MeasurePreserving (Y n) volume (μ n : Measure E)) ∧
      MeasurePreserving Y₀ volume (μ₀ : Measure E) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Y n u) atTop (𝓝 (Y₀ u)) := by
  classical
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have : CompleteSpace E := completeSpace_of_isComplete_univ isCompact_univ.isComplete
  have : PolishSpace E := inferInstance
  have : StandardBorelSpace E := inferInstance
  have : Nonempty E := μ₀.nonempty
  obtain ⟨x₀⟩ := ‹Nonempty E›
  let ν₀ : Measure E := (μ₀ : Measure E)
  choose S B hS hBm hBd hBu hBf hBb using fun k : ℕ ↦
    ν₀.exists_fin_partition_null_frontier_ball (r := (1 / 2 : ℝ) ^ k) (by positivity)
  let N₀ := limitEndpoints S B ν₀
  obtain ⟨Y₀, hY₀_mp, hY₀_cl⟩ := limitMap_measurePreserving S B hS hBm hBd hBu hBb ν₀ x₀
  have hY_exists : ∀ n : ℕ, ∃ Yn : unitInterval → E,
      MeasurePreserving Yn volume (μ n : Measure E) ∧
      ∀ i : Fin (towerSize S n),
        MeasurePreserving Yn (volume.restrict (cellInt S B (μ n : Measure E) n i))
          ((μ n : Measure E).restrict (towerCell S B n i)) := by
    intro n
    have hmass : ∀ i : Fin (towerSize S n),
        (volume : Measure unitInterval) (cellInt S B (μ n : Measure E) n i) =
          ((μ n : Measure E).restrict (towerCell S B n i)) Set.univ := fun i ↦ by
      rw [volume_cellInt S B hBm hBd hBu (μ n : Measure E) n i, Measure.restrict_apply_univ]
    obtain ⟨Yn, hYn_sum, hYn_cell⟩ :=
      Measure.exists_measurePreserving_sum_of_nullSingleton (volume : Measure unitInterval)
        (measurableSet_cellInt S B (μ n : Measure E) n)
        (pairwise_disjoint_cellInt S B (μ n : Measure E) n)
        (iUnion_cellInt S B hS (μ n : Measure E) n)
        (fun i ↦ (μ n : Measure E).restrict (towerCell S B n i)) hmass
    have hsum_eq : Measure.sum (fun i : Fin (towerSize S n) ↦
        (μ n : Measure E).restrict (towerCell S B n i)) = (μ n : Measure E) := by
      rw [← Measure.restrict_iUnion (towerCell_disj S B hBd n) (towerCell_meas S B hBm n),
        towerCell_union S B hBu n, Measure.restrict_univ]
    rw [hsum_eq] at hYn_sum
    exact ⟨Yn, hYn_sum, hYn_cell⟩
  choose Y hY_mp hY_cell using hY_exists
  let N₁ : Set unitInterval :=
    ⋃ (n : ℕ) (j : Fin (towerSize S n)),
      cellInt S B (μ n : Measure E) n j ∩ (Y n) ⁻¹' (towerCell S B n j)ᶜ
  have hN₁_null : (volume : Measure unitInterval) N₁ = 0 := by
    refine measure_iUnion_null fun n ↦ measure_iUnion_null fun j ↦ ?_
    have hm_compl : MeasurableSet ((towerCell S B n j)ᶜ) := (towerCell_meas S B hBm n j).compl
    have hm_pre : MeasurableSet ((Y n) ⁻¹' (towerCell S B n j)ᶜ) :=
      (hY_mp n).measurable hm_compl
    rw [Set.inter_comm, ← Measure.restrict_apply hm_pre,
      (hY_cell n j).measure_preimage hm_compl.nullMeasurableSet,
      Measure.restrict_apply hm_compl, Set.compl_inter_self, measure_empty]
  refine ⟨Y, Y₀, hY_mp, hY₀_mp, ?_⟩
  have hnull_union : (volume : Measure unitInterval) (N₀ ∪ N₁) = 0 :=
    measure_union_null (volume_limitEndpoints S B ν₀) hN₁_null
  have hae : ∀ᵐ u ∂(volume : Measure unitInterval), u ∉ N₀ ∪ N₁ := by
    rw [ae_iff]
    have hset : {u : unitInterval | ¬ u ∉ N₀ ∪ N₁} = N₀ ∪ N₁ := by
      ext u
      rw [Set.mem_ofPred_eq, not_not]
    rwa [hset]
  filter_upwards [hae] with u hu
  have hu₀ : u ∉ N₀ := fun h ↦ hu (Or.inl h)
  have hu₁ : u ∉ N₁ := fun h ↦ hu (Or.inr h)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul 2
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hpow ε hε
  have h2k : 2 * (1 / 2 : ℝ) ^ k < ε := by
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk'
    exact hk'
  let i := cellIdx S B hS ν₀ k u
  have hstrict := strict_cellInt_of_not_mem_limitEndpoints S B hS hBm hBd hBu ν₀ hu₀ k
  have hcum_tendsto : ∀ m : ℕ,
      Tendsto (fun n ↦ cumEndpoint S B (μ n : Measure E) k m) atTop
        (𝓝 (cumEndpoint S B ν₀ k m)) := fun m ↦ by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    split_ifs
    · have hmeas_j : Tendsto (fun n ↦ μ n (towerCell S B k j)) atTop
          (𝓝 (μ₀ (towerCell S B k j))) :=
        ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hμ
          (by simpa [ProbabilityMeasure.null_iff_toMeasure_null, ν₀] using
            towerCell_null_frontier S B ν₀ hBf k j)
      have hreal_j : Tendsto (fun n ↦ (μ n (towerCell S B k j) : ℝ)) atTop
          (𝓝 (μ₀ (towerCell S B k j) : ℝ)) :=
        (NNReal.continuous_coe.tendsto _).comp hmeas_j
      simpa [cellWeight, ← Measure.real_def, ProbabilityMeasure.measureReal_eq_coe_coeFn, ν₀] using
        hreal_j
    · exact tendsto_const_nhds
  obtain ⟨N, hN⟩ := ((hcum_tendsto i.1).eventually (gt_mem_nhds hstrict.1) |>.and
    ((hcum_tendsto (i.1 + 1)).eventually (lt_mem_nhds hstrict.2) |>.and
      (eventually_ge_atTop k))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hlo, hhi, hkn⟩ := hN n hn
  have hu_int : u ∈ cellInt S B (μ n : Measure E) k i := ⟨hlo.le, fun _ ↦ hhi⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  let j := cellIdx S B hS (μ (k + d) : Measure E) (k + d) u
  have huj : u ∈ cellInt S B (μ (k + d) : Measure E) (k + d) j :=
    mem_cellInt_cellIdx S B hS (μ (k + d) : Measure E) (k + d) u
  have hYn_mem_j : Y (k + d) u ∈ towerCell S B (k + d) j := by
    by_contra hnot
    exact hu₁ (Set.mem_iUnion.mpr ⟨k + d, Set.mem_iUnion.mpr ⟨j, huj, hnot⟩⟩)
  have hanc_eq : towerAnc S k d j = i :=
    (towerAnc_cellIdx_eq S B hS hBm hBd hBu (μ (k + d) : Measure E) u k d).trans
      (cellIdx_eq_of_mem S B hS (μ (k + d) : Measure E) k hu_int)
  have hYn_mem_i : Y (k + d) u ∈ towerCell S B k i := by
    have hsub := towerCell_subset_anc S B k d j
    rw [hanc_eq] at hsub
    exact hsub hYn_mem_j
  obtain ⟨c, hc⟩ := towerCell_in_ball S B hBb k i
  have hcl_sub : closure (towerCell S B k i) ⊆ Metric.closedBall c ((1 / 2 : ℝ) ^ k) :=
    (closure_mono hc).trans Metric.closure_ball_subset_closedBall
  have h1 : dist (Y (k + d) u) c < (1 / 2 : ℝ) ^ k := Metric.mem_ball.mp (hc hYn_mem_i)
  have h2 : dist (Y₀ u) c ≤ (1 / 2 : ℝ) ^ k := Metric.mem_closedBall.mp (hcl_sub (hY₀_cl hu₀ k))
  exact (dist_triangle_right _ _ c).trans_lt (by linarith)

/-! ### Part 4: Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness on `Bool`: the varying non-Dirac probability mixtures
`μ n = (1/2 + 1/(n+3)) δ_true + (1/2 - 1/(n+3)) δ_false` converge weakly to
`(1/2) δ_true + (1/2) δ_false` and admit an almost-everywhere convergent Skorokhod coupling on
`unitInterval`. -/
theorem exists_measurePreserving_tendsto_ae_bool_witness :
    let w : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
    let μ : ℕ → ProbabilityMeasure Bool := fun n ↦
      ⟨ENNReal.ofReal (1 / 2 + w n) • Measure.dirac true +
        ENNReal.ofReal (1 / 2 - w n) • Measure.dirac false,
        ⟨by
          have hw_le : w n ≤ 1 / 2 := by
            dsimp [w]
            have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            exact (one_div_le_one_div_of_le (by norm_num) h3).trans (by norm_num)
          have h1 : 0 ≤ 1 / 2 + w n := by dsimp [w]; positivity
          have h2 : 0 ≤ 1 / 2 - w n := sub_nonneg.mpr hw_le
          simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
            smul_eq_mul, mul_one]
          rw [← ENNReal.ofReal_add h1 h2]
          norm_num⟩⟩
    let μ₀ : ProbabilityMeasure Bool :=
      ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false,
        ⟨by simp [ENNReal.inv_two_add_inv_two]⟩⟩
    Tendsto μ atTop (𝓝 μ₀) ∧
    ∃ (Y : ℕ → unitInterval → Bool) (Y₀ : unitInterval → Bool),
      (∀ n, MeasurePreserving (Y n) volume (μ n : Measure Bool)) ∧
      MeasurePreserving Y₀ volume (μ₀ : Measure Bool) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Y n u) atTop (𝓝 (Y₀ u)) := by
  intro w μ μ₀
  have hw_le : ∀ n, w n ≤ 1 / 2 := fun n ↦ by
    dsimp [w]
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact (one_div_le_one_div_of_le (by norm_num) h3).trans (by norm_num)
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := h0.comp (tendsto_add_atTop_nat 2)
    simpa [w, Function.comp_def, Nat.cast_add, add_assoc, show (2 : ℝ) + 1 = 3 by norm_num] using h
  have hμ : Tendsto μ atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h_eq : ∀ n, ∫ x, f x ∂(μ n : Measure Bool) =
        (1 / 2 + w n) * f true + (1 / 2 - w n) * f false := fun n ↦ by
      have h1 : 0 ≤ 1 / 2 + w n := by dsimp [w]; positivity
      have h2 : 0 ≤ 1 / 2 - w n := sub_nonneg.mpr (hw_le n)
      have : IsFiniteMeasure (ENNReal.ofReal (1 / 2 + w n) • Measure.dirac true) :=
        ⟨by simp⟩
      have : IsFiniteMeasure (ENNReal.ofReal (1 / 2 - w n) • Measure.dirac false) :=
        ⟨by simp⟩
      have hint₁ : Integrable f (ENNReal.ofReal (1 / 2 + w n) • Measure.dirac true) :=
        f.integrable _
      have hint₂ : Integrable f (ENNReal.ofReal (1 / 2 - w n) • Measure.dirac false) :=
        f.integrable _
      dsimp only [μ, ProbabilityMeasure.coe_mk]
      rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2,
        smul_eq_mul, smul_eq_mul]
    have h_eq₀ : ∫ x, f x ∂(μ₀ : Measure Bool) = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
      have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
      have hint₁ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := f.integrable _
      have hint₂ : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := f.integrable _
      dsimp only [μ₀, ProbabilityMeasure.coe_mk]
      rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
      norm_num
    simp_rw [h_eq, h_eq₀]
    have ht1 : Tendsto (fun n ↦ (1 / 2 + w n) * f true) atTop (𝓝 ((1 / 2) * f true)) := by
      simpa using (tendsto_const_nhds.add hw_lim).mul_const (f true)
    have ht2 : Tendsto (fun n ↦ (1 / 2 - w n) * f false) atTop (𝓝 ((1 / 2) * f false)) := by
      simpa using (tendsto_const_nhds.sub hw_lim).mul_const (f false)
    exact ht1.add ht2
  exact ⟨hμ, exists_measurePreserving_tendsto_ae_of_tendsto_probabilityMeasure hμ⟩

/-- Non-vacuity witness on the infinite connected compact metric space `unitInterval`:
the moving Dirac masses `δ_{1/(n+1)}` converge weakly to `δ_0` and admit an almost-everywhere
convergent Skorokhod representation on `unitInterval`. -/
theorem exists_measurePreserving_tendsto_ae_unitInterval_witness :
    let x : ℕ → unitInterval := fun n ↦
      ⟨(1 : ℝ) / ((n : ℝ) + 1), ⟨by positivity,
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩⟩
    let μ : ℕ → ProbabilityMeasure unitInterval := fun n ↦ ⟨Measure.dirac (x n), inferInstance⟩
    let μ₀ : ProbabilityMeasure unitInterval := ⟨Measure.dirac 0, inferInstance⟩
    Tendsto μ atTop (𝓝 μ₀) ∧
    ∃ (Y : ℕ → unitInterval → unitInterval) (Y₀ : unitInterval → unitInterval),
      (∀ n, MeasurePreserving (Y n) volume (μ n : Measure unitInterval)) ∧
      MeasurePreserving Y₀ volume (μ₀ : Measure unitInterval) ∧
      ∀ᵐ u ∂(volume : Measure unitInterval), Tendsto (fun n ↦ Y n u) atTop (𝓝 (Y₀ u)) := by
  intro x μ μ₀
  have hx : Tendsto x atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]
    simpa [x] using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hμ : Tendsto μ atTop (𝓝 μ₀) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have h_eq : ∀ n, ∫ t, f t ∂(μ n : Measure unitInterval) = f (x n) := fun n ↦ by
      simp [μ]
    have h_eq₀ : ∫ t, f t ∂(μ₀ : Measure unitInterval) = f 0 := by simp [μ₀]
    simp_rw [h_eq, h_eq₀]
    exact (f.continuous.tendsto 0).comp hx
  exact ⟨hμ, exists_measurePreserving_tendsto_ae_of_tendsto_probabilityMeasure hμ⟩

end MeasureTheory

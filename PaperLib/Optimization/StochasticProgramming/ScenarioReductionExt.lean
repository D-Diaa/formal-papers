module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Finite Scenario Reduction and Fast Forward Selection

This module develops finite-support scenario reduction and the Fast Forward Selection (FFS)
algorithm of Heitsch and Römisch (*Scenario Reduction Algorithms in Stochastic Programming*,
Computational Optimization and Applications 24 (2003), 187–206) over arbitrary pseudometric spaces
and genuine discrete probability measures (`MeasureTheory.IsWeightVec`,
`MeasureTheory.finiteProbMeasure`, and `TauCeti.wassersteinEDist 1`):

1. **Nearest-selected distances and optimal weight redistribution**:
   `StochasticProgramming.nearestSelectedDist`, `StochasticProgramming.IsNearestSelected`,
   `StochasticProgramming.canonicalNearestSelected`, and
   `StochasticProgramming.redistributeWeights`, preserving the probability simplex
   (`StochasticProgramming.isWeightVec_redistributeWeights`) and recovering the Heitsch–Römisch
   mass-redistribution rule (`StochasticProgramming.redistributeWeights_eq_add_unselected`).
2. **Kantorovich reduction functional and exact Wasserstein-1 optimality**:
   `StochasticProgramming.kantorovichReductionCost`, the exact identity
   `W₁(μ, μ_Ω) = ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ)`
   (`StochasticProgramming.wassersteinEDist_one_redistribute_eq`), optimality of nearest-neighbor
   redistribution over all probability distributions supported on `Ω`
   (`StochasticProgramming.wassersteinEDist_one_redistribute_le_of_supported`), and quantitative
   Lipschitz expectation stability (`StochasticProgramming.abs_expected_sub_redistribute_le`).
3. **Fast Forward Selection (FFS)**:
   iterative distance-matrix updates (`StochasticProgramming.ffsUpdatedDist`,
   `StochasticProgramming.ffsUpdatedDist_insert`), weighted selection scores
   (`StochasticProgramming.ffsWeightedDist`), exact equivalence with one-step Kantorovich
   reduction cost (`StochasticProgramming.ffsWeightedDist_eq_kantorovichReductionCost`), greedy
   selection (`StochasticProgramming.ffsStep`, `StochasticProgramming.ffsSelect`), cardinality,
   monotonicity, step optimality, cost antitonicity, and exact collapse to zero error at full
   support.
4. **Concrete witness**: an explicit 3-scenario witness on `ℝ`
   (`StochasticProgramming.ffsSelect_fin3_witness`) verifying `ffsSelect` at `K = 1, 2, 3`,
   redistributed weights, and exact Kantorovich costs.

## Main declarations

- `StochasticProgramming.nearestSelectedDist`, `StochasticProgramming.IsNearestSelected`,
  `StochasticProgramming.canonicalNearestSelected`,
  `StochasticProgramming.isNearestSelected_canonicalNearestSelected`,
  `StochasticProgramming.canonicalNearestSelected_of_mem`.
- `StochasticProgramming.redistributeWeights`,
  `StochasticProgramming.isWeightVec_redistributeWeights`,
  `StochasticProgramming.redistributeWeights_eq_add_unselected`.
- `StochasticProgramming.kantorovichReductionCost`,
  `StochasticProgramming.kantorovichReductionCost_eq_sum_unselected`,
  `StochasticProgramming.kantorovichReductionCost_antitone`,
  `StochasticProgramming.wassersteinEDist_one_redistribute_le`,
  `StochasticProgramming.kantorovichReductionCost_le_wassersteinEDist_one`,
  `StochasticProgramming.wassersteinEDist_one_redistribute_eq`,
  `StochasticProgramming.wassersteinEDist_one_redistribute_le_of_supported`,
  `StochasticProgramming.abs_expected_sub_redistribute_le`.
- `StochasticProgramming.ffsUpdatedDist`, `StochasticProgramming.ffsUpdatedDist_insert`,
  `StochasticProgramming.ffsWeightedDist`,
  `StochasticProgramming.ffsWeightedDist_eq_kantorovichReductionCost`,
  `StochasticProgramming.ffsStep`, `StochasticProgramming.ffsSelect`,
  `StochasticProgramming.card_ffsSelect`, `StochasticProgramming.ffsSelect_mono`,
  `StochasticProgramming.ffsStep_isMin`,
  `StochasticProgramming.kantorovichReductionCost_ffsSelect_step_le`,
  `StochasticProgramming.kantorovichReductionCost_ffsSelect_antitone`,
  `StochasticProgramming.kantorovichReductionCost_ffsSelect_eq_zero_of_card_le`,
  `StochasticProgramming.ffsSelect_fin3_witness`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace StochasticProgramming

/-! ### Nearest-selected distances and optimal weight redistribution -/

section Redistribution

variable {ι X : Type*}

/-- Minimum distance from scenario `ξ j` to the nonempty selected scenario subset `Ω`. -/
noncomputable def nearestSelectedDist [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι)
    (hΩ : Ω.Nonempty) (j : ι) : ℝ :=
  Ω.inf' hΩ (fun i ↦ dist (ξ j) (ξ i))

lemma nearestSelectedDist_def [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι)
    (hΩ : Ω.Nonempty) (j : ι) :
    nearestSelectedDist ξ Ω hΩ j = Ω.inf' hΩ (fun i ↦ dist (ξ j) (ξ i)) :=
  rfl

/-- Nearest-selected distance is always nonnegative. -/
theorem nearestSelectedDist_nonneg [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι)
    (hΩ : Ω.Nonempty) (j : ι) :
    0 ≤ nearestSelectedDist ξ Ω hΩ j := by
  rw [nearestSelectedDist_def, Finset.le_inf'_iff]
  intro i _
  exact dist_nonneg

/-- Nearest-selected distance is bounded above by the distance to any selected scenario. -/
theorem nearestSelectedDist_le [PseudoMetricSpace X] (ξ : ι → X) {Ω : Finset ι}
    (hΩ : Ω.Nonempty) (j : ι) {i : ι} (hi : i ∈ Ω) :
    nearestSelectedDist ξ Ω hΩ j ≤ dist (ξ j) (ξ i) :=
  Finset.inf'_le (fun u ↦ dist (ξ j) (ξ u)) hi

/-- Any scenario already in `Ω` has zero nearest-selected distance. -/
@[simp, grind =]
theorem nearestSelectedDist_eq_zero_of_mem [PseudoMetricSpace X] (ξ : ι → X) {Ω : Finset ι}
    (hΩ : Ω.Nonempty) {j : ι} (hj : j ∈ Ω) :
    nearestSelectedDist ξ Ω hΩ j = 0 :=
  le_antisymm ((nearestSelectedDist_le ξ hΩ j hj).trans_eq (dist_self (ξ j)))
    (nearestSelectedDist_nonneg ξ Ω hΩ j)

/-- Enlarging the selected subset `Ω` monotonically decreases `nearestSelectedDist`. -/
theorem nearestSelectedDist_antitone [PseudoMetricSpace X] (ξ : ι → X) {Ω₁ Ω₂ : Finset ι}
    (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty) (hsub : Ω₁ ⊆ Ω₂) (j : ι) :
    nearestSelectedDist ξ Ω₂ h₂ j ≤ nearestSelectedDist ξ Ω₁ h₁ j := by
  rw [nearestSelectedDist_def, nearestSelectedDist_def, Finset.le_inf'_iff]
  intro i hi
  exact Finset.inf'_le (fun u ↦ dist (ξ j) (ξ u)) (hsub hi)

/-- Every scenario attains `nearestSelectedDist` at some element of `Ω`. -/
theorem exists_mem_dist_eq_nearestSelectedDist [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι)
    (hΩ : Ω.Nonempty) (j : ι) :
    ∃ i ∈ Ω, dist (ξ j) (ξ i) = nearestSelectedDist ξ Ω hΩ j := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image Ω (fun u ↦ dist (ξ j) (ξ u)) hΩ
  refine ⟨i, hi, le_antisymm ?_ (nearestSelectedDist_le ξ hΩ j hi)⟩
  rw [nearestSelectedDist_def, Finset.le_inf'_iff]
  exact hmin

/-- An assignment `assign : ι → ι` is a nearest-selected assignment into `Ω` if every scenario
maps into `Ω` and attains the minimum distance to `Ω`. -/
def IsNearestSelected [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι) (assign : ι → ι) : Prop :=
  (∀ j, assign j ∈ Ω) ∧ (∀ j, ∀ i ∈ Ω, dist (ξ j) (ξ (assign j)) ≤ dist (ξ j) (ξ i))

lemma isNearestSelected_def [PseudoMetricSpace X] (ξ : ι → X) (Ω : Finset ι) (assign : ι → ι) :
    IsNearestSelected ξ Ω assign =
      ((∀ j, assign j ∈ Ω) ∧ (∀ j, ∀ i ∈ Ω, dist (ξ j) (ξ (assign j)) ≤ dist (ξ j) (ξ i))) :=
  rfl

@[simp, grind =]
lemma isNearestSelected_iff [PseudoMetricSpace X] {ξ : ι → X} {Ω : Finset ι} {assign : ι → ι} :
    IsNearestSelected ξ Ω assign ↔
      (∀ j, assign j ∈ Ω) ∧ (∀ j, ∀ i ∈ Ω, dist (ξ j) (ξ (assign j)) ≤ dist (ξ j) (ξ i)) :=
  Iff.rfl

/-- Under a nearest-selected assignment, `dist (ξ j) (ξ (assign j))` equals
`nearestSelectedDist ξ Ω hΩ j`. -/
theorem IsNearestSelected.dist_eq [PseudoMetricSpace X] {ξ : ι → X} {Ω : Finset ι}
    {assign : ι → ι} (ha : IsNearestSelected ξ Ω assign) (hΩ : Ω.Nonempty) (j : ι) :
    dist (ξ j) (ξ (assign j)) = nearestSelectedDist ξ Ω hΩ j := by
  refine le_antisymm ?_ (nearestSelectedDist_le ξ hΩ j (ha.1 j))
  rw [nearestSelectedDist_def, Finset.le_inf'_iff]
  exact ha.2 j

/-- Canonical deterministic nearest-selected assignment with linear-order tie-breaking that
fixes every element of `Ω`. -/
noncomputable def canonicalNearestSelected [LinearOrder ι] [PseudoMetricSpace X]
    (ξ : ι → X) (Ω : Finset ι) (hΩ : Ω.Nonempty) (j : ι) : ι :=
  if j ∈ Ω then j
  else
    let mins := @Finset.filter ι
      (fun i ↦ dist (ξ j) (ξ i) = nearestSelectedDist ξ Ω hΩ j) (Classical.decPred _) Ω
    have hmins : mins.Nonempty := by
      obtain ⟨i, hi, heq⟩ := exists_mem_dist_eq_nearestSelectedDist ξ Ω hΩ j
      exact ⟨i, @Finset.mem_filter ι _ (Classical.decPred _) Ω i |>.2 ⟨hi, heq⟩⟩
    mins.min' hmins

/-- `canonicalNearestSelected` fixes every already-selected scenario `j ∈ Ω`. -/
theorem canonicalNearestSelected_of_mem [LinearOrder ι] [PseudoMetricSpace X]
    (ξ : ι → X) {Ω : Finset ι} (hΩ : Ω.Nonempty) {j : ι} (hj : j ∈ Ω) :
    canonicalNearestSelected ξ Ω hΩ j = j := by
  simp [canonicalNearestSelected, hj]

/-- `canonicalNearestSelected` is a nearest-selected assignment into `Ω`. -/
theorem isNearestSelected_canonicalNearestSelected [LinearOrder ι] [PseudoMetricSpace X]
    (ξ : ι → X) (Ω : Finset ι) (hΩ : Ω.Nonempty) :
    IsNearestSelected ξ Ω (canonicalNearestSelected ξ Ω hΩ) := by
  classical
  refine ⟨fun j ↦ ?_, fun j i hi ↦ ?_⟩
  · by_cases hj : j ∈ Ω
    · rw [canonicalNearestSelected_of_mem ξ hΩ hj]
      exact hj
    · simp only [canonicalNearestSelected, hj, ↓reduceIte]
      exact (Finset.mem_filter.1 (Finset.min'_mem _ _)).1
  · by_cases hj : j ∈ Ω
    · rw [canonicalNearestSelected_of_mem ξ hΩ hj, dist_self]
      exact dist_nonneg
    · have hmem :
          canonicalNearestSelected ξ Ω hΩ j ∈
            Ω.filter (fun u ↦ dist (ξ j) (ξ u) = nearestSelectedDist ξ Ω hΩ j) := by
        simp only [canonicalNearestSelected, hj, ↓reduceIte]
        exact Finset.min'_mem _ _
      rw [(Finset.mem_filter.1 hmem).2]
      exact nearestSelectedDist_le ξ hΩ j hi

/-- Redistributed scenario weights induced by mapping each scenario `j` to `assign j`. -/
def redistributeWeights [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (assign : ι → ι) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ assign j = i), p j

lemma redistributeWeights_def [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (assign : ι → ι) (i : ι) :
    redistributeWeights p assign i = ∑ j ∈ Finset.univ.filter (fun j ↦ assign j = i), p j :=
  rfl

/-- Redistributed weights remain nonnegative whenever `p` is nonnegative. -/
theorem redistributeWeights_nonneg [Fintype ι] [DecidableEq ι] {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (assign : ι → ι) (i : ι) :
    0 ≤ redistributeWeights p assign i :=
  Finset.sum_nonneg fun j _ ↦ hp j

/-- Redistributed weights vanish outside the target subset `Ω` whenever `assign` maps into `Ω`. -/
theorem redistributeWeights_eq_zero_of_notMem [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {Ω : Finset ι} {assign : ι → ι} (hmap : ∀ j, assign j ∈ Ω) {i : ι} (hi : i ∉ Ω) :
    redistributeWeights p assign i = 0 := by
  rw [redistributeWeights_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have heq : assign j = i := (Finset.mem_filter.1 hj).2
  exact absurd (heq ▸ hmap j) hi

/-- Total probability mass is conserved under weight redistribution. -/
theorem sum_redistributeWeights [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (assign : ι → ι) :
    ∑ i : ι, redistributeWeights p assign i = ∑ j : ι, p j := by
  simp only [redistributeWeights_def]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) p

/-- Weight redistribution preserves membership in the probability simplex `IsWeightVec`. -/
theorem isWeightVec_redistributeWeights [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (assign : ι → ι) :
    MeasureTheory.IsWeightVec (redistributeWeights p assign) :=
  ⟨redistributeWeights_nonneg hp.nonneg assign,
    (sum_redistributeWeights p assign).trans hp.sum_eq_one⟩

/-- Heitsch–Römisch mass-redistribution formula: when `assign` fixes every element of `Ω`, the
redistributed weight at `i ∈ Ω` equals `p i` plus the weights of unselected scenarios assigned
to `i`. -/
theorem redistributeWeights_eq_add_unselected [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {Ω : Finset ι} {assign : ι → ι} (hfix : ∀ k ∈ Ω, assign k = k) {i : ι} (hi : i ∈ Ω) :
    redistributeWeights p assign i =
      p i + ∑ j ∈ (Finset.univ \ Ω).filter (fun j ↦ assign j = i), p j := by
  rw [redistributeWeights_def]
  have hpart :
      Finset.univ.filter (fun j ↦ assign j = i) =
        insert i ((Finset.univ \ Ω).filter (fun j ↦ assign j = i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_sdiff]
    constructor
    · intro hji
      by_cases hjΩ : j ∈ Ω
      · left
        have := hfix j hjΩ
        exact this.symm.trans hji
      · right
        exact ⟨hjΩ, hji⟩
    · rintro (rfl | ⟨_, hji⟩)
      · exact hfix j hi
      · exact hji
  have hnotmem : i ∉ (Finset.univ \ Ω).filter (fun j ↦ assign j = i) := by
    simp [hi]
  rw [hpart, Finset.sum_insert hnotmem]

/-- The Kantorovich scenario-reduction cost `∑ j, p j * min_{i ∈ Ω} dist (ξ j) (ξ i)`. -/
noncomputable def kantorovichReductionCost [Fintype ι] [PseudoMetricSpace X] (ξ : ι → X)
    (p : ι → ℝ) (Ω : Finset ι) (hΩ : Ω.Nonempty) : ℝ :=
  ∑ j : ι, p j * nearestSelectedDist ξ Ω hΩ j

lemma kantorovichReductionCost_def [Fintype ι] [PseudoMetricSpace X] (ξ : ι → X)
    (p : ι → ℝ) (Ω : Finset ι) (hΩ : Ω.Nonempty) :
    kantorovichReductionCost ξ p Ω hΩ = ∑ j : ι, p j * nearestSelectedDist ξ Ω hΩ j :=
  rfl

/-- Only unselected scenarios `j ∈ univ \ Ω` contribute to `kantorovichReductionCost`. -/
theorem kantorovichReductionCost_eq_sum_unselected [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace X] (ξ : ι → X) (p : ι → ℝ) (Ω : Finset ι) (hΩ : Ω.Nonempty) :
    kantorovichReductionCost ξ p Ω hΩ =
      ∑ j ∈ Finset.univ \ Ω, p j * nearestSelectedDist ξ Ω hΩ j := by
  rw [kantorovichReductionCost_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hjΩ : j ∈ Ω := by
    by_contra hnot
    exact hj (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hnot⟩)
  rw [nearestSelectedDist_eq_zero_of_mem ξ hΩ hjΩ, mul_zero]

/-- `kantorovichReductionCost` is nonnegative whenever all weights are nonnegative. -/
theorem kantorovichReductionCost_nonneg [Fintype ι] [PseudoMetricSpace X] (ξ : ι → X)
    {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (Ω : Finset ι) (hΩ : Ω.Nonempty) :
    0 ≤ kantorovichReductionCost ξ p Ω hΩ :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (nearestSelectedDist_nonneg ξ Ω hΩ j)

/-- Enlarging the selected scenario set `Ω` monotonically reduces `kantorovichReductionCost`. -/
theorem kantorovichReductionCost_antitone [Fintype ι] [PseudoMetricSpace X] (ξ : ι → X)
    {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {Ω₁ Ω₂ : Finset ι} (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty)
    (hsub : Ω₁ ⊆ Ω₂) :
    kantorovichReductionCost ξ p Ω₂ h₂ ≤ kantorovichReductionCost ξ p Ω₁ h₁ := by
  rw [kantorovichReductionCost_def, kantorovichReductionCost_def]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (nearestSelectedDist_antitone ξ h₁ h₂ hsub j) (hp j)

/-- Retaining all scenarios incurs zero Kantorovich reduction cost. -/
theorem kantorovichReductionCost_univ [Fintype ι] [PseudoMetricSpace X] (ξ : ι → X) (p : ι → ℝ)
    (huniv : (Finset.univ : Finset ι).Nonempty) :
    kantorovichReductionCost ξ p Finset.univ huniv = 0 := by
  rw [kantorovichReductionCost_def]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [nearestSelectedDist_eq_zero_of_mem ξ huniv (Finset.mem_univ j), mul_zero]

/-! ### Exact Wasserstein-1 Optimal Redistribution (Heitsch–Römisch Theorem 2.1) -/

/-- Upper bound: the `1`-Wasserstein distance between `finiteProbMeasure ξ p` and its
nearest-selected redistribution is at most `ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ)`. -/
theorem wassersteinEDist_one_redistribute_le [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (ξ : ι → X) {p : ι → ℝ}
    (hp : MeasureTheory.IsWeightVec p) {Ω : Finset ι} (hΩ : Ω.Nonempty) {assign : ι → ι}
    (ha : IsNearestSelected ξ Ω assign) :
    TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure ξ p)
      (MeasureTheory.finiteProbMeasure ξ (redistributeWeights p assign)) ≤
      ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ) := by
  let W : ι → ι → ℝ := fun j i ↦ if assign j = i then p j else 0
  have hW : MeasureTheory.IsDiscreteCoupling p (redistributeWeights p assign) W := by
    refine ⟨fun j i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [W]
      split_ifs
      · exact hp.nonneg j
      · exact le_rfl
    · simp [W]
    · simp only [W, redistributeWeights_def, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hle := MeasureTheory.wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling
    one_ne_zero ENNReal.one_ne_top ξ ξ hW
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans_eq ?_
  rw [kantorovichReductionCost_def,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
      mul_nonneg (hp.nonneg j) (nearestSelectedDist_nonneg ξ Ω hΩ j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner :
      ∑ i : ι, ENNReal.ofReal (W j i) * edist (ξ j) (ξ i) =
        ENNReal.ofReal (p j) * edist (ξ j) (ξ (assign j)) := by
    rw [Finset.sum_eq_single (assign j)]
    · simp [W]
    · intro i _ hi
      simp [W, hi.symm]
    · intro habs
      exact absurd (Finset.mem_univ _) habs
  rw [hinner, edist_dist, ha.dist_eq hΩ j, ← ENNReal.ofReal_mul (hp.nonneg j)]

/-- Lower bound: for any weight vector `q` supported on `Ω`, the `1`-Wasserstein distance between
`finiteProbMeasure ξ p` and `finiteProbMeasure ξ q` is at least
`ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ)`. -/
theorem kantorovichReductionCost_le_wassersteinEDist_one [Fintype ι] [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (ξ : ι → X) {p q : ι → ℝ}
    (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q)
    {Ω : Finset ι} (hΩ : Ω.Nonempty) (hsupp : ∀ i, i ∉ Ω → q i = 0) :
    ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ) ≤
      TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure ξ p)
        (MeasureTheory.finiteProbMeasure ξ q) := by
  obtain ⟨W, hW, heq⟩ := MeasureTheory.exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
    one_ne_zero ENNReal.one_ne_top ξ ξ hp hq
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at heq
  rw [heq, kantorovichReductionCost_def,
    ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
      mul_nonneg (hp.nonneg j) (nearestSelectedDist_nonneg ξ Ω hΩ j))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hW_zero : ∀ i, i ∉ Ω → W j i = 0 := fun i hi ↦ by
    have hle_q : W j i ≤ q i := by
      rw [← hW.sum_fst i]
      exact Finset.single_le_sum (fun j' _ ↦ hW.nonneg j' i) (Finset.mem_univ j)
    exact le_antisymm (hle_q.trans_eq (hsupp i hi)) (hW.nonneg j i)
  have hsum_row : ∑ i : ι, W j i * nearestSelectedDist ξ Ω hΩ j =
      p j * nearestSelectedDist ξ Ω hΩ j := by
    rw [← Finset.sum_mul, hW.sum_snd j]
  rw [← hsum_row, ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    mul_nonneg (hW.nonneg j i) (nearestSelectedDist_nonneg ξ Ω hΩ j))]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [ENNReal.ofReal_mul (hW.nonneg j i), edist_dist]
  by_cases hi : i ∈ Ω
  · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (nearestSelectedDist_le ξ hΩ j hi)) _
  · simp [hW_zero i hi]

/-- **Heitsch–Römisch Optimal Redistribution Theorem (exact equality).** The `1`-Wasserstein
distance between `finiteProbMeasure ξ p` and its nearest-selected redistribution equals
`ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ)`. -/
theorem wassersteinEDist_one_redistribute_eq [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (ξ : ι → X) {p : ι → ℝ}
    (hp : MeasureTheory.IsWeightVec p) {Ω : Finset ι} (hΩ : Ω.Nonempty) {assign : ι → ι}
    (ha : IsNearestSelected ξ Ω assign) :
    TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure ξ p)
      (MeasureTheory.finiteProbMeasure ξ (redistributeWeights p assign)) =
      ENNReal.ofReal (kantorovichReductionCost ξ p Ω hΩ) :=
  le_antisymm (wassersteinEDist_one_redistribute_le ξ hp hΩ ha)
    (kantorovichReductionCost_le_wassersteinEDist_one ξ hp
      (isWeightVec_redistributeWeights hp assign) hΩ
      (fun _ hi ↦ redistributeWeights_eq_zero_of_notMem p ha.1 hi))

/-- **Optimality over all reduced distributions supported on `Ω`.** Nearest-selected weight
redistribution minimizes the `1`-Wasserstein distance to `finiteProbMeasure ξ p` among all
probability weight vectors supported on `Ω`. -/
theorem wassersteinEDist_one_redistribute_le_of_supported [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSingletonClass X] (ξ : ι → X)
    {p q : ι → ℝ} (hp : MeasureTheory.IsWeightVec p) (hq : MeasureTheory.IsWeightVec q)
    {Ω : Finset ι} (hΩ : Ω.Nonempty) {assign : ι → ι} (ha : IsNearestSelected ξ Ω assign)
    (hsupp : ∀ i, i ∉ Ω → q i = 0) :
    TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure ξ p)
      (MeasureTheory.finiteProbMeasure ξ (redistributeWeights p assign)) ≤
      TauCeti.wassersteinEDist 1 (MeasureTheory.finiteProbMeasure ξ p)
        (MeasureTheory.finiteProbMeasure ξ q) := by
  rw [wassersteinEDist_one_redistribute_eq ξ hp hΩ ha]
  exact kantorovichReductionCost_le_wassersteinEDist_one ξ hp hq hΩ hsupp

/-- **Lipschitz objective stability under scenario reduction.** For any `L`-Lipschitz function
`f : X → ℝ`, the difference between expectations under the original and reduced distributions is
bounded by `L * kantorovichReductionCost ξ p Ω hΩ`. -/
theorem abs_expected_sub_redistribute_le [Fintype ι] [DecidableEq ι] [PseudoMetricSpace X]
    (ξ : ι → X) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {Ω : Finset ι} (hΩ : Ω.Nonempty)
    {assign : ι → ι} (ha : IsNearestSelected ξ Ω assign) {L : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith L f) :
    |∑ j : ι, p j * f (ξ j) - ∑ i ∈ Ω, redistributeWeights p assign i * f (ξ i)| ≤
      (L : ℝ) * kantorovichReductionCost ξ p Ω hΩ := by
  have hred_sum :
      ∑ i ∈ Ω, redistributeWeights p assign i * f (ξ i) = ∑ j : ι, p j * f (ξ (assign j)) := by
    have hmul :
        ∑ i ∈ Ω, redistributeWeights p assign i * f (ξ i) =
          ∑ i ∈ Ω, ∑ j ∈ Finset.univ.filter (fun j ↦ assign j = i), p j * f (ξ (assign j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [redistributeWeights_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
    rw [hmul]
    exact Finset.sum_fiberwise_of_maps_to (fun j _ ↦ ha.1 j) (fun j ↦ p j * f (ξ (assign j)))
  rw [hred_sum, ← Finset.sum_sub_distrib, kantorovichReductionCost_def, Finset.mul_sum]
  calc
    |∑ j : ι, (p j * f (ξ j) - p j * f (ξ (assign j)))|
        ≤ ∑ j : ι, |p j * f (ξ j) - p j * f (ξ (assign j))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, (L : ℝ) * (p j * nearestSelectedDist ξ Ω hΩ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hp j), ← Real.dist_eq,
            ← ha.dist_eq hΩ j]
          have hlip : dist (f (ξ j)) (f (ξ (assign j))) ≤ (L : ℝ) * dist (ξ j) (ξ (assign j)) :=
            hf.dist_le_mul (ξ j) (ξ (assign j))
          calc
            p j * dist (f (ξ j)) (f (ξ (assign j)))
                ≤ p j * ((L : ℝ) * dist (ξ j) (ξ (assign j))) :=
                  mul_le_mul_of_nonneg_left hlip (hp j)
            _ = (L : ℝ) * (p j * dist (ξ j) (ξ (assign j))) := by ring

end Redistribution

/-! ### Fast Forward Selection (Heitsch–Römisch Algorithm 2.4) -/

section FastForwardSelection

variable {ι X : Type*}

/-- Updated distance matrix `d^{[k]}_{j, i} = min ({d j i} ∪ {d j u | u ∈ Ω})` maintained by the
Fast Forward Selection algorithm after selecting `Ω`. -/
noncomputable def ffsUpdatedDist (d : ι → ι → ℝ) (Ω : Finset ι) (j i : ι) : ℝ :=
  if hΩ : Ω.Nonempty then min (d j i) (Ω.inf' hΩ (fun u ↦ d j u)) else d j i

lemma ffsUpdatedDist_def (d : ι → ι → ℝ) (Ω : Finset ι) (j i : ι) :
    ffsUpdatedDist d Ω j i =
      if hΩ : Ω.Nonempty then min (d j i) (Ω.inf' hΩ (fun u ↦ d j u)) else d j i :=
  rfl

@[simp, grind =]
lemma ffsUpdatedDist_empty (d : ι → ι → ℝ) (j i : ι) :
    ffsUpdatedDist d ∅ j i = d j i := by
  simp [ffsUpdatedDist]

/-- Exact incremental distance-matrix update of Fast Forward Selection:
`d^{[k]}_{j,i} = min (d^{[k-1]}_{j,i}) (d^{[k-1]}_{j,l})`. -/
theorem ffsUpdatedDist_insert [DecidableEq ι] (d : ι → ι → ℝ) (Ω : Finset ι) (l j i : ι) :
    ffsUpdatedDist d (insert l Ω) j i =
      min (ffsUpdatedDist d Ω j i) (ffsUpdatedDist d Ω j l) := by
  by_cases hΩ : Ω.Nonempty
  · have hins : (insert l Ω).Nonempty := Finset.insert_nonempty l Ω
    simp only [ffsUpdatedDist, hΩ, hins, ↓reduceDIte, Finset.inf'_insert hΩ]
    set m := Ω.inf' hΩ (fun u ↦ d j u)
    have h1 : min (d j i) (min (d j l) m) = min (min (d j i) (d j l)) m :=
      (min_assoc _ _ _).symm
    have h2 : min (min (d j i) m) (min (d j l) m) = min (min (d j i) (d j l)) m := by
      rw [min_assoc, ← min_assoc m, min_comm m (d j l), min_assoc (d j l), min_self,
        ← min_assoc]
    exact h1.trans h2.symm
  · rw [Finset.not_nonempty_iff_eq_empty.1 hΩ]
    simp [ffsUpdatedDist]

/-- Weighted distance score `WD_i = ∑ j ∈ univ \ Ω, p j * ffsUpdatedDist d Ω j i` used at each
greedy step of Fast Forward Selection. -/
noncomputable def ffsWeightedDist [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (p : ι → ℝ)
    (Ω : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ \ Ω, p j * ffsUpdatedDist d Ω j i

lemma ffsWeightedDist_def [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ) (p : ι → ℝ)
    (Ω : Finset ι) (i : ι) :
    ffsWeightedDist d p Ω i = ∑ j ∈ Finset.univ \ Ω, p j * ffsUpdatedDist d Ω j i :=
  rfl

/-- **Exact marginal-cost identity.** For metric distances `d a b = dist (ξ a) (ξ b)` and any
unselected scenario `i ∉ Ω`, the FFS weighted score `ffsWeightedDist d p Ω i` equals the exact
Kantorovich reduction cost of `insert i Ω`. -/
theorem ffsWeightedDist_eq_kantorovichReductionCost [Fintype ι] [DecidableEq ι]
    [PseudoMetricSpace X] (ξ : ι → X) (p : ι → ℝ) (Ω : Finset ι) (i : ι) :
    ffsWeightedDist (fun a b ↦ dist (ξ a) (ξ b)) p Ω i =
      kantorovichReductionCost ξ p (insert i Ω) (Finset.insert_nonempty i Ω) := by
  rw [ffsWeightedDist_def, kantorovichReductionCost_def]
  have hpoint :
      ∀ j ∈ Finset.univ \ Ω,
        p j * ffsUpdatedDist (fun a b ↦ dist (ξ a) (ξ b)) Ω j i =
          p j * nearestSelectedDist ξ (insert i Ω) (Finset.insert_nonempty i Ω) j := by
    intro j _
    congr 1
    by_cases hΩ : Ω.Nonempty
    · simp only [ffsUpdatedDist, hΩ, ↓reduceDIte, nearestSelectedDist_def,
        Finset.inf'_insert hΩ]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hΩ]
      simp [ffsUpdatedDist, nearestSelectedDist_def]
  rw [Finset.sum_congr rfl hpoint]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hjΩ : j ∈ Ω := by
    by_contra hnot
    exact hj (Finset.mem_sdiff.2 ⟨Finset.mem_univ j, hnot⟩)
  rw [nearestSelectedDist_eq_zero_of_mem ξ (Finset.insert_nonempty i Ω)
    (Finset.mem_insert_of_mem hjΩ), mul_zero]

/-- One greedy step of Fast Forward Selection: if unselected scenarios remain, insert the
`LinearOrder`-canonical minimizer of `ffsWeightedDist d p Ω` over `Finset.univ \ Ω`. -/
noncomputable def ffsStep [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ)
    (Ω : Finset ι) : Finset ι :=
  let _ : DecidableEq ι := inferInstance
  let rem := Finset.univ \ Ω
  if hrem : rem.Nonempty then
    let m := rem.inf' hrem (ffsWeightedDist d p Ω)
    let _ : DecidablePred (fun i : ι ↦ ffsWeightedDist d p Ω i = m) := Classical.decPred _
    let mins := rem.filter (fun i ↦ ffsWeightedDist d p Ω i = m)
    have hmins : mins.Nonempty := by
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image rem (ffsWeightedDist d p Ω) hrem
      have heq : ffsWeightedDist d p Ω i = m :=
        le_antisymm (Finset.le_inf' _ _ hmin) (Finset.inf'_le _ hi)
      exact ⟨i, Finset.mem_filter.2 ⟨hi, heq⟩⟩
    insert (mins.min' hmins) Ω
  else Ω

/-- Scenario subset selected by `K` iterations of Fast Forward Selection starting from `∅`. -/
noncomputable def ffsSelect [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ)
    (K : ℕ) : Finset ι :=
  (ffsStep d p)^[K] ∅

@[simp]
lemma ffsSelect_zero [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) :
    ffsSelect d p 0 = ∅ :=
  rfl

lemma ffsSelect_succ [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) (K : ℕ) :
    ffsSelect d p (K + 1) = ffsStep d p (ffsSelect d p K) :=
  Function.iterate_succ_apply' (ffsStep d p) K ∅

/-- `ffsStep` always extends `Ω`. -/
theorem subset_ffsStep [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) (Ω : Finset ι) :
    Ω ⊆ ffsStep d p Ω := by
  classical
  unfold ffsStep
  dsimp only
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

/-- Whenever `Ω ≠ Finset.univ`, `ffsStep` inserts a fresh element `l ∉ Ω` minimizing
`ffsWeightedDist d p Ω` among all unselected scenarios. -/
theorem ffsStep_isMin [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) {Ω : Finset ι}
    (hrem : (Finset.univ \ Ω).Nonempty) :
    ∃ l ∉ Ω, ffsStep d p Ω = insert l Ω ∧
      ∀ i ∉ Ω, ffsWeightedDist d p Ω l ≤ ffsWeightedDist d p Ω i := by
  classical
  unfold ffsStep
  simp only [hrem, ↓reduceDIte]
  set m := (Finset.univ \ Ω).inf' hrem (ffsWeightedDist d p Ω)
  set mins := (Finset.univ \ Ω).filter (fun i ↦ ffsWeightedDist d p Ω i = m)
  have hmins : mins.Nonempty := by
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ \ Ω) (ffsWeightedDist d p Ω) hrem
    have heq : ffsWeightedDist d p Ω i = m :=
      le_antisymm (Finset.le_inf' _ _ hmin) (Finset.inf'_le _ hi)
    exact ⟨i, Finset.mem_filter.2 ⟨hi, heq⟩⟩
  refine ⟨mins.min' hmins, ?_, rfl, ?_⟩
  · have hmem := (Finset.mem_filter.1 (Finset.min'_mem mins hmins)).1
    exact (Finset.mem_sdiff.1 hmem).2
  · intro i hi
    have hmin_eq : ffsWeightedDist d p Ω (mins.min' hmins) = m :=
      (Finset.mem_filter.1 (Finset.min'_mem mins hmins)).2
    rw [hmin_eq]
    exact Finset.inf'_le (ffsWeightedDist d p Ω) (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)

/-- Cardinality of `ffsStep d p Ω`: increases by `1` whenever `Ω` is not all of `Finset.univ`. -/
theorem card_ffsStep [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) (Ω : Finset ι) :
    (ffsStep d p Ω).card = min (Ω.card + 1) (Fintype.card ι) := by
  by_cases hrem : (Finset.univ \ Ω).Nonempty
  · obtain ⟨l, hl, heq, _⟩ := ffsStep_isMin d p hrem
    have hlt : Ω.card < Fintype.card ι := by
      have hsub : Ω ⊂ Finset.univ :=
        Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, fun h ↦ by
          rw [h] at hl; exact hl (Finset.mem_univ l)⟩
      exact Finset.card_lt_card hsub
    rw [heq, Finset.card_insert_of_notMem hl, min_eq_left (Nat.succ_le_of_lt hlt)]
  · have huniv : Ω = Finset.univ := by
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
      exact Finset.Subset.antisymm (Finset.subset_univ _) hrem
    subst huniv
    have hfix : ffsStep d p Finset.univ = Finset.univ := by
      unfold ffsStep
      simp
    rw [hfix, Finset.card_univ, min_eq_right (Nat.le_succ _)]

/-- After `K` steps, Fast Forward Selection selects exactly `min K (Fintype.card ι)` scenarios. -/
theorem card_ffsSelect [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) (K : ℕ) :
    (ffsSelect d p K).card = min K (Fintype.card ι) := by
  induction K with
  | zero => simp [ffsSelect]
  | succ K ih =>
    rw [ffsSelect_succ, card_ffsStep, ih]
    omega

/-- `ffsSelect d p K` is nonempty whenever `0 < K` and `ι` is nonempty. -/
theorem ffsSelect_nonempty [Fintype ι] [LinearOrder ι] [Nonempty ι] (d : ι → ι → ℝ) (p : ι → ℝ)
    {K : ℕ} (hK : 0 < K) :
    (ffsSelect d p K).Nonempty := by
  rw [← Finset.card_pos, card_ffsSelect]
  exact lt_min hK Fintype.card_pos

/-- Fast Forward Selection produces a nested chain of scenario subsets as `K` increases. -/
theorem ffsSelect_mono [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) {K₁ K₂ : ℕ}
    (hK : K₁ ≤ K₂) :
    ffsSelect d p K₁ ⊆ ffsSelect d p K₂ := by
  induction hK with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [ffsSelect_succ]
    exact ih.trans (subset_ffsStep d p _)

/-- Once `K ≥ Fintype.card ι`, `ffsSelect d p K` recovers the full scenario set `Finset.univ`. -/
theorem ffsSelect_eq_univ [Fintype ι] [LinearOrder ι] (d : ι → ι → ℝ) (p : ι → ℝ) {K : ℕ}
    (hK : Fintype.card ι ≤ K) :
    ffsSelect d p K = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [card_ffsSelect, min_eq_right hK]

/-- **Greedy step optimality in Kantorovich distance.** At every step `k` with an unselected
scenario `i ∉ ffsSelect d p k`, `ffsSelect` achieves the minimum possible Kantorovich reduction
cost among all single-scenario extensions `insert i (ffsSelect d p k)`. -/
theorem kantorovichReductionCost_ffsSelect_step_le [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [PseudoMetricSpace X] (ξ : ι → X) (p : ι → ℝ) {k : ℕ}
    {i : ι} (hi : i ∉ ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p k) :
    kantorovichReductionCost ξ p (ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p (k + 1))
        (ffsSelect_nonempty _ _ (Nat.succ_pos k)) ≤
      kantorovichReductionCost ξ p (insert i (ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p k))
        (Finset.insert_nonempty i _) := by
  let d : ι → ι → ℝ := fun a b ↦ dist (ξ a) (ξ b)
  have hrem : (Finset.univ \ ffsSelect d p k).Nonempty :=
    ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨l, hl, heq, hmin⟩ := ffsStep_isMin d p hrem
  have hsucc : ffsSelect d p (k + 1) = insert l (ffsSelect d p k) := by
    rw [ffsSelect_succ, heq]
  have h1 :
      kantorovichReductionCost ξ p (ffsSelect d p (k + 1))
          (ffsSelect_nonempty d p (Nat.succ_pos k)) =
        kantorovichReductionCost ξ p (insert l (ffsSelect d p k)) (Finset.insert_nonempty l _) := by
    simp [kantorovichReductionCost_def, nearestSelectedDist_def, hsucc]
  rw [h1, ← ffsWeightedDist_eq_kantorovichReductionCost ξ p (ffsSelect d p k) l,
    ← ffsWeightedDist_eq_kantorovichReductionCost ξ p (ffsSelect d p k) i]
  exact hmin i hi

/-- The Kantorovich reduction cost of `ffsSelect` is antitone in the target size `K ≥ 1`. -/
theorem kantorovichReductionCost_ffsSelect_antitone [Fintype ι] [LinearOrder ι] [Nonempty ι]
    [PseudoMetricSpace X] (ξ : ι → X) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) {K₁ K₂ : ℕ}
    (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂) :
    kantorovichReductionCost ξ p (ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p K₂)
        (ffsSelect_nonempty _ _ (lt_of_lt_of_le hK₁ hK)) ≤
      kantorovichReductionCost ξ p (ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p K₁)
        (ffsSelect_nonempty _ _ hK₁) :=
  kantorovichReductionCost_antitone ξ hp _ _ (ffsSelect_mono _ _ hK)

/-- Selecting at least `Fintype.card ι` scenarios yields zero Kantorovich reduction cost. -/
theorem kantorovichReductionCost_ffsSelect_eq_zero_of_card_le [Fintype ι] [LinearOrder ι]
    [Nonempty ι] [PseudoMetricSpace X] (ξ : ι → X) (p : ι → ℝ) {K : ℕ}
    (hK : Fintype.card ι ≤ K) :
    kantorovichReductionCost ξ p (ffsSelect (fun a b ↦ dist (ξ a) (ξ b)) p K)
        (ffsSelect_nonempty _ _ (lt_of_lt_of_le Fintype.card_pos hK)) = 0 := by
  have huniv := ffsSelect_eq_univ (fun a b ↦ dist (ξ a) (ξ b)) p hK
  simp only [kantorovichReductionCost_def, nearestSelectedDist_def, huniv]
  exact Finset.sum_eq_zero fun j _ ↦ by
    have h0 : (Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun i ↦ dist (ξ j) (ξ i)) = 0 :=
      le_antisymm ((Finset.inf'_le (fun i ↦ dist (ξ j) (ξ i)) (Finset.mem_univ j)).trans_eq
        (dist_self _)) (Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg)
    rw [h0, mul_zero]

/-- Concrete three-scenario witness on `ℝ`: for points `ξ = ![0, 1, 4]` with weights
`p = ![1/4, 1/2, 1/4]`, Fast Forward Selection picks `Ω₁ = {1}` (cost `1`), then `Ω₂ = {1, 2}`
(cost `1/4`), then `Ω₃ = {0, 1, 2}` (cost `0`), with exact redistributed weights at `K = 2`. -/
theorem ffsSelect_fin3_witness :
    let ξ : Fin 3 → ℝ := ![0, 1, 4]
    let p : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
    let d : Fin 3 → Fin 3 → ℝ := fun a b ↦ dist (ξ a) (ξ b)
    let Ω₁ := ffsSelect d p 1
    let Ω₂ := ffsSelect d p 2
    let Ω₃ := ffsSelect d p 3
    Ω₁ = {1} ∧
      Ω₂ = {1, 2} ∧
      Ω₃ = Finset.univ ∧
      kantorovichReductionCost ξ p Ω₁ (ffsSelect_nonempty d p (by norm_num)) = 1 ∧
      kantorovichReductionCost ξ p Ω₂ (ffsSelect_nonempty d p (by norm_num)) = 1 / 4 ∧
      kantorovichReductionCost ξ p Ω₃ (ffsSelect_nonempty d p (by norm_num)) = 0 ∧
      redistributeWeights p (canonicalNearestSelected ξ Ω₂ (ffsSelect_nonempty d p (by norm_num)))
        = ![0, 3 / 4, 1 / 4] := by
  intro ξ p d Ω₁ Ω₂ Ω₃
  have hwd0 :
      ffsWeightedDist d p ∅ 0 = 3 / 2 ∧
      ffsWeightedDist d p ∅ 1 = 1 ∧
      ffsWeightedDist d p ∅ 2 = 5 / 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      norm_num [ffsWeightedDist, ffsUpdatedDist, d, ξ, p, Fin.sum_univ_three, Real.dist_eq]
  have hΩ1 : Ω₁ = {1} := by
    have hrem : (Finset.univ \ (∅ : Finset (Fin 3))).Nonempty := ⟨0, by simp⟩
    obtain ⟨l, _, heq, hmin⟩ := ffsStep_isMin d p hrem
    have hl1 : l = 1 := by
      fin_cases l
      · have hle : ffsWeightedDist d p ∅ 0 ≤ ffsWeightedDist d p ∅ 1 := hmin 1 (by simp)
        linarith [hwd0.1, hwd0.2.1]
      · rfl
      · have hle : ffsWeightedDist d p ∅ 2 ≤ ffsWeightedDist d p ∅ 1 := hmin 1 (by simp)
        linarith [hwd0.2.2, hwd0.2.1]
    have hstep : Ω₁ = ffsStep d p ∅ := rfl
    rw [hstep, heq, hl1]
    simp
  have hwd1 :
      ffsWeightedDist d p {1} 0 = 3 / 4 ∧
      ffsWeightedDist d p {1} 2 = 1 / 4 := by
    have hdiff : (Finset.univ \ ({1} : Finset (Fin 3))) = {0, 2} := by decide
    refine ⟨?_, ?_⟩ <;>
      norm_num [ffsWeightedDist, hdiff, ffsUpdatedDist, d, ξ, p, Real.dist_eq]
  have hΩ2 : Ω₂ = {1, 2} := by
    have hrem : (Finset.univ \ Ω₁).Nonempty := by rw [hΩ1]; exact ⟨0, by simp⟩
    obtain ⟨l, hl, heq, hmin⟩ := ffsStep_isMin d p hrem
    rw [hΩ1] at hl heq hmin
    have hl2 : l = 2 := by
      fin_cases l
      · have hle : ffsWeightedDist d p {1} 0 ≤ ffsWeightedDist d p {1} 2 := hmin 2 (by simp)
        linarith [hwd1.1, hwd1.2]
      · exact absurd (by simp) hl
      · rfl
    have hstep : Ω₂ = ffsStep d p Ω₁ := rfl
    rw [hstep, hΩ1, heq, hl2]
    ext x; fin_cases x <;> simp
  have hΩ3 : Ω₃ = Finset.univ := ffsSelect_eq_univ d p (by simp)
  have hc1 :
      kantorovichReductionCost ξ p Ω₁ (ffsSelect_nonempty d p (by norm_num)) = 1 := by
    simp only [kantorovichReductionCost_def, nearestSelectedDist_def, hΩ1]
    simp [Fin.sum_univ_three, ξ, p, Real.dist_eq]
    norm_num
  have hc2 :
      kantorovichReductionCost ξ p Ω₂ (ffsSelect_nonempty d p (by norm_num)) = 1 / 4 := by
    simp only [kantorovichReductionCost_def, nearestSelectedDist_def, hΩ2, Fin.sum_univ_three]
    norm_num [ξ, p, Real.dist_eq]
  have hc3 :
      kantorovichReductionCost ξ p Ω₃ (ffsSelect_nonempty d p (by norm_num)) = 0 :=
    kantorovichReductionCost_ffsSelect_eq_zero_of_card_le ξ p (by simp)
  have hred :
      redistributeWeights p (canonicalNearestSelected ξ Ω₂ (ffsSelect_nonempty d p (by norm_num)))
        = ![0, 3 / 4, 1 / 4] := by
    set a := canonicalNearestSelected ξ Ω₂ (ffsSelect_nonempty d p (by norm_num))
    have ha : IsNearestSelected ξ Ω₂ a :=
      isNearestSelected_canonicalNearestSelected ξ Ω₂ (ffsSelect_nonempty d p (by norm_num))
    have ha1 : a 1 = 1 := canonicalNearestSelected_of_mem ξ _ (by rw [hΩ2]; simp)
    have ha2 : a 2 = 2 := canonicalNearestSelected_of_mem ξ _ (by rw [hΩ2]; simp)
    have ha0 : a 0 = 1 := by
      have hmem : a 0 ∈ ({1, 2} : Finset (Fin 3)) := hΩ2 ▸ ha.1 0
      have hle : dist (ξ 0) (ξ (a 0)) ≤ dist (ξ 0) (ξ 1) := ha.2 0 1 (by rw [hΩ2]; simp)
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · exact h1
      · rw [Finset.mem_singleton.1 h2] at hle
        norm_num [ξ, Real.dist_eq] at hle
    have hsum_ite : ∀ i : Fin 3,
        redistributeWeights p a i = ∑ j : Fin 3, if a j = i then p j else 0 := fun i ↦ by
      rw [redistributeWeights_def, Finset.sum_filter]
    ext i
    rw [hsum_ite, Fin.sum_univ_three, ha0, ha1, ha2]
    fin_cases i <;> norm_num [p]
  exact ⟨hΩ1, hΩ2, hΩ3, hc1, hc2, hc3, hred⟩

end FastForwardSelection

end StochasticProgramming

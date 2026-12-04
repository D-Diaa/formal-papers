module

public import PaperLib.Probability.EmpiricalProcess.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.Instances.ENat

import Mathlib.Data.Finset.Powerset

/-!
# Split-Sample and $K$-Fold Resampling Foundations

Finite-sample resampling schemes based on repeated sample splits and balanced $K$-fold
partitions: combinatorial partition predicates, observation inclusion counts and split-sample
weights, the asymptotic variance-inflation factor $V_{\bar{M}, K}(\pi)$ with its exact binomial
second-moment representation, subsample empirical averages and processes with reindexing
identities, and exact one- and two-point inclusion probabilities under uniform without-replacement
subsampling.

## Main declarations

- `ProbabilityTheory.IsBalancedKFoldPartition`, `ProbabilityTheory.IsSingleSampleSplit`,
  `ProbabilityTheory.IsSplitCollection`: finite balanced $K$-fold partition, single sample split,
  and unified $(M, K, b)$ split-collection predicates, together with exact fold sizes,
  uniqueness of fold membership, and total cardinality identities.
- `ProbabilityTheory.splitInclusionCount`, `ProbabilityTheory.splitSampleWeight`,
  `ProbabilityTheory.splitSampleExactWeight`: observation inclusion counts, nominal and exact
  split-sample weights, unit-weight reduction for balanced divisible $K$-fold partitions,
  upper bounds under pairwise-disjoint folds, and sum-of-weights identities.
- `ProbabilityTheory.splitVarianceInflation`, `ProbabilityTheory.splitVarianceInflationNat`,
  `ProbabilityTheory.binomial_second_moment_eq_splitVarianceInflation`: the variance-inflation
  factor $V_{\bar{M}, K}(\pi)$, monotonicity in $M$ and $\pi$, finite-sample limit theorem, and
  exact binomial second-moment identity.
- `ProbabilityTheory.subsampleEmpiricalExpectation`, `ProbabilityTheory.subsampleEmpiricalMean`,
  `ProbabilityTheory.splitSampleAverage`, `ProbabilityTheory.splitSampleTarget`,
  `ProbabilityTheory.splitSampleEmpiricalProcess`: subsample empirical averages (bridged to
  `ProbabilityTheory.empiricalExpectation`), normalized split-sample empirical processes, and
  weighted-sum reindexing identities.
- `ProbabilityTheory.uniformSubsampleMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_uniformSubsampleMeasure`,
  `ProbabilityTheory.uniformSubsampleMeasure_real_mem`,
  `ProbabilityTheory.uniformSubsampleMeasure_real_mem_inter`: uniform probability measure on
  size-$b$ subsets and exact one- and two-point inclusion probabilities.
- `ProbabilityTheory.exists_repeatedCrossFitting_splitCollection_witness`,
  `ProbabilityTheory.exists_repeatedSingleSplit_splitCollection_witness`: non-degenerate
  balanced $3$-fold and repeated single-split existence witnesses.

## Axioms

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Finite Splits and Balanced $K$-Fold Partitions -/

section Partitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A balanced $K$-fold partition of a finite index set $\iota$: $K > 1$ pairwise disjoint folds
covering all of $\iota$ whose cardinalities lie in $\{\lfloor |\iota|/K \rfloor,
\lceil |\iota|/K \rceil\}$. -/
def IsBalancedKFoldPartition {K : ℕ} (r : Fin K → Finset ι) : Prop :=
  1 < K ∧
    Pairwise (fun j k ↦ Disjoint (r j) (r k)) ∧
    Finset.univ.biUnion r = Finset.univ ∧
    ∀ k : Fin K, Fintype.card ι / K ≤ (r k).card ∧ (r k).card ≤ (Fintype.card ι + K - 1) / K

/-- Definitional expansion of `IsBalancedKFoldPartition`. -/
theorem isBalancedKFoldPartition_def {K : ℕ} (r : Fin K → Finset ι) :
    IsBalancedKFoldPartition r =
      (1 < K ∧
        Pairwise (fun j k ↦ Disjoint (r j) (r k)) ∧
        Finset.univ.biUnion r = Finset.univ ∧
        ∀ k : Fin K,
          Fintype.card ι / K ≤ (r k).card ∧ (r k).card ≤ (Fintype.card ι + K - 1) / K) := by
  rfl

/-- Characterization of `IsBalancedKFoldPartition`. -/
theorem isBalancedKFoldPartition_iff {K : ℕ} {r : Fin K → Finset ι} :
    IsBalancedKFoldPartition r ↔
      1 < K ∧
        Pairwise (fun j k ↦ Disjoint (r j) (r k)) ∧
        Finset.univ.biUnion r = Finset.univ ∧
        ∀ k : Fin K,
          Fintype.card ι / K ≤ (r k).card ∧ (r k).card ≤ (Fintype.card ι + K - 1) / K :=
  Iff.rfl

/-- A balanced $K$-fold partition has strictly more than one fold. -/
theorem IsBalancedKFoldPartition.one_lt {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) : 1 < K :=
  hr.1

/-- The folds of a balanced $K$-fold partition are pairwise disjoint. -/
theorem IsBalancedKFoldPartition.pairwise_disjoint {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) : Pairwise (fun j k ↦ Disjoint (r j) (r k)) :=
  hr.2.1

/-- The folds of a balanced $K$-fold partition cover `Finset.univ`. -/
theorem IsBalancedKFoldPartition.biUnion_eq_univ {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) : Finset.univ.biUnion r = Finset.univ :=
  hr.2.2.1

/-- When $K$ divides $|\iota|$, every fold of a balanced $K$-fold partition has cardinality
$|\iota| / K$. -/
theorem IsBalancedKFoldPartition.card_eq_div_of_dvd {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) (hdvd : K ∣ Fintype.card ι) (k : Fin K) :
    (r k).card = Fintype.card ι / K := by
  have hK : 0 < K := lt_trans Nat.zero_lt_one hr.1
  rcases hr.2.2.2 k with ⟨hlo, hhi⟩
  rcases hdvd with ⟨q, hq⟩
  have h1 : Fintype.card ι / K = q := by
    rw [hq, Nat.mul_div_cancel_left q hK]
  have h2 : (Fintype.card ι + K - 1) / K = q := by
    have hlt : K - 1 < K := Nat.sub_lt hK Nat.zero_lt_one
    have heq : Fintype.card ι + K - 1 = K * q + (K - 1) := by omega
    rw [heq, Nat.mul_add_div hK, Nat.div_eq_of_lt hlt, add_zero]
  omega

/-- Any two folds of a balanced $K$-fold partition differ in cardinality by at most $1$. -/
theorem IsBalancedKFoldPartition.card_le_add_one {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) (j k : Fin K) :
    (r j).card ≤ (r k).card + 1 := by
  have hK : 0 < K := lt_trans Nat.zero_lt_one hr.1
  have hj := (hr.2.2.2 j).2
  have hk := (hr.2.2.2 k).1
  have hstep : (Fintype.card ι + K - 1) / K ≤ Fintype.card ι / K + 1 := by
    calc (Fintype.card ι + K - 1) / K
        ≤ (Fintype.card ι + K) / K := Nat.div_le_div_right (by omega)
      _ = Fintype.card ι / K + 1 := Nat.add_div_right _ hK
  omega

/-- Every index $i \in \iota$ belongs to a unique fold of a balanced $K$-fold partition. -/
theorem IsBalancedKFoldPartition.mem_existsUnique {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) (i : ι) :
    ∃! k : Fin K, i ∈ r k := by
  have hi : i ∈ Finset.univ.biUnion r := by
    rw [hr.biUnion_eq_univ]
    exact Finset.mem_univ i
  rcases Finset.mem_biUnion.mp hi with ⟨k, _, hik⟩
  refine ⟨k, hik, fun j hij ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hr.pairwise_disjoint hne) hij hik

/-- The cardinalities of the folds of a balanced $K$-fold partition sum to $|\iota|$. -/
theorem IsBalancedKFoldPartition.sum_card {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) :
    ∑ k : Fin K, (r k).card = Fintype.card ι := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K))) r :=
    fun j _ k _ hjk ↦ hr.pairwise_disjoint hjk
  rw [← Finset.card_biUnion hdisj, hr.biUnion_eq_univ, Finset.card_univ]

/-- When $K \le |\iota|$, every fold of a balanced $K$-fold partition is nonempty. -/
theorem IsBalancedKFoldPartition.card_pos {K : ℕ} {r : Fin K → Finset ι}
    (hr : IsBalancedKFoldPartition r) (hK : K ≤ Fintype.card ι) (k : Fin K) :
    0 < (r k).card := by
  have hpos : 0 < Fintype.card ι / K := Nat.div_pos hK (lt_trans Nat.zero_lt_one hr.1)
  exact lt_of_lt_of_le hpos (hr.2.2.2 k).1

omit [DecidableEq ι] in
/-- A single sample split of size $b$ on $\iota$: a single nonempty proper subset of cardinality
$b$ with $0 < b < |\iota|$. -/
def IsSingleSampleSplit (b : ℕ) (r : Fin 1 → Finset ι) : Prop :=
  (r 0).card = b ∧ 0 < b ∧ b < Fintype.card ι

omit [DecidableEq ι] in
/-- Definitional expansion of `IsSingleSampleSplit`. -/
theorem isSingleSampleSplit_def (b : ℕ) (r : Fin 1 → Finset ι) :
    IsSingleSampleSplit b r = ((r 0).card = b ∧ 0 < b ∧ b < Fintype.card ι) := by
  rfl

omit [DecidableEq ι] in
/-- Characterization of `IsSingleSampleSplit`. -/
theorem isSingleSampleSplit_iff {b : ℕ} {r : Fin 1 → Finset ι} :
    IsSingleSampleSplit b r ↔ (r 0).card = b ∧ 0 < b ∧ b < Fintype.card ι :=
  Iff.rfl

/-- A unified $(M, K, b)$ split collection on $\iota$: $M > 0$ repetitions of either single
sample splits of size $b$ ($K = 1$, $0 < b < |\iota|$) or balanced $K$-fold partitions
($1 < K \le |\iota|$ and $b = \lfloor |\iota| / K \rfloor$). -/
def IsSplitCollection {M K : ℕ} (b : ℕ) (R : Fin M → Fin K → Finset ι) : Prop :=
  0 < M ∧
    ((K = 1 ∧ 0 < b ∧ b < Fintype.card ι ∧ ∀ m k, (R m k).card = b) ∨
      (1 < K ∧ K ≤ Fintype.card ι ∧ b = Fintype.card ι / K ∧
        ∀ m, IsBalancedKFoldPartition (R m)))

/-- Definitional expansion of `IsSplitCollection`. -/
theorem isSplitCollection_def {M K : ℕ} (b : ℕ) (R : Fin M → Fin K → Finset ι) :
    IsSplitCollection b R =
      (0 < M ∧
        ((K = 1 ∧ 0 < b ∧ b < Fintype.card ι ∧ ∀ m k, (R m k).card = b) ∨
          (1 < K ∧ K ≤ Fintype.card ι ∧ b = Fintype.card ι / K ∧
            ∀ m, IsBalancedKFoldPartition (R m)))) := by
  rfl

/-- Characterization of `IsSplitCollection`. -/
theorem isSplitCollection_iff {M K : ℕ} {b : ℕ} {R : Fin M → Fin K → Finset ι} :
    IsSplitCollection b R ↔
      0 < M ∧
        ((K = 1 ∧ 0 < b ∧ b < Fintype.card ι ∧ ∀ m k, (R m k).card = b) ∨
          (1 < K ∧ K ≤ Fintype.card ι ∧ b = Fintype.card ι / K ∧
            ∀ m, IsBalancedKFoldPartition (R m))) :=
  Iff.rfl

/-- Every split collection has a positive number of repetitions $M$. -/
theorem IsSplitCollection.pos_M {M K b : ℕ} {R : Fin M → Fin K → Finset ι}
    (hR : IsSplitCollection b R) : 0 < M :=
  hR.1

/-- Every split collection has a positive number of folds $K$. -/
theorem IsSplitCollection.pos_K {M K b : ℕ} {R : Fin M → Fin K → Finset ι}
    (hR : IsSplitCollection b R) : 0 < K := by
  rcases hR.2 with ⟨rfl, _⟩ | ⟨hK, _⟩
  · exact Nat.zero_lt_one
  · exact lt_trans Nat.zero_lt_one hK

/-- Every split collection has a positive nominal fold size $b$. -/
theorem IsSplitCollection.pos_b {M K b : ℕ} {R : Fin M → Fin K → Finset ι}
    (hR : IsSplitCollection b R) : 0 < b := by
  rcases hR.2 with ⟨_, hb, _⟩ | ⟨hK, hKn, rfl, _⟩
  · exact hb
  · exact Nat.div_pos hKn (lt_trans Nat.zero_lt_one hK)

/-- A collection of $M > 0$ single sample splits of size $b$ forms a split collection with $K = 1$.
-/
theorem IsSplitCollection.of_singleSampleSplit {M b : ℕ} (hM : 0 < M)
    {R : Fin M → Fin 1 → Finset ι} (hR : ∀ m, IsSingleSampleSplit b (R m)) :
    IsSplitCollection b R := by
  have hm0 : Fin M := ⟨0, hM⟩
  refine ⟨hM, Or.inl ⟨rfl, (hR hm0).2.1, (hR hm0).2.2, fun m k ↦ ?_⟩⟩
  rw [Fin.eq_zero k]
  exact (hR m).1

/-- A collection of $M > 0$ balanced $K$-fold partitions with $1 < K \le |\iota|$ and
$b = \lfloor |\iota| / K \rfloor$ forms a split collection. -/
theorem IsSplitCollection.of_balancedKFoldPartition {M K b : ℕ} (hM : 0 < M) (hK : 1 < K)
    (hKn : K ≤ Fintype.card ι) (hb : b = Fintype.card ι / K)
    {R : Fin M → Fin K → Finset ι} (hR : ∀ m, IsBalancedKFoldPartition (R m)) :
    IsSplitCollection b R :=
  ⟨hM, Or.inr ⟨hK, hKn, hb, hR⟩⟩

/-- Within each repetition of a split collection, distinct folds are disjoint. -/
theorem IsSplitCollection.pairwise_disjoint {M K b : ℕ} {R : Fin M → Fin K → Finset ι}
    (hR : IsSplitCollection b R) (m : Fin M) :
    Pairwise (fun j k ↦ Disjoint (R m j) (R m k)) := by
  rcases hR.2 with ⟨rfl, _⟩ | ⟨_, _, _, hpart⟩
  · intro j k hjk
    exact (hjk (Subsingleton.elim j k)).elim
  · exact (hpart m).pairwise_disjoint

end Partitions

/-! ### Inclusion Counts and Split-Sample Weights -/

section Weights

variable {ι : Type*} [DecidableEq ι] {M K : ℕ}

/-- The number of split-fold pairs $(m, k)$ in which observation $i$ is included. -/
def splitInclusionCount (R : Fin M → Fin K → Finset ι) (i : ι) : ℕ :=
  ∑ m : Fin M, ∑ k : Fin K, if i ∈ R m k then 1 else 0

/-- Definitional expansion of `splitInclusionCount`. -/
theorem splitInclusionCount_def (R : Fin M → Fin K → Finset ι) (i : ι) :
    splitInclusionCount R i = ∑ m : Fin M, ∑ k : Fin K, if i ∈ R m k then 1 else 0 := by
  rfl

/-- If the folds within each repetition are pairwise disjoint, then every observation is included
at most $M$ times. -/
theorem splitInclusionCount_le_of_pairwise_disjoint (R : Fin M → Fin K → Finset ι)
    (hdisj : ∀ m, Pairwise fun j k ↦ Disjoint (R m j) (R m k)) (i : ι) :
    splitInclusionCount R i ≤ M := by
  rw [splitInclusionCount_def]
  have hinner : ∀ m : Fin M, (∑ k : Fin K, if i ∈ R m k then (1 : ℕ) else 0) ≤ 1 := by
    intro m
    by_cases h : ∃ k₀ : Fin K, i ∈ R m k₀
    · rcases h with ⟨k₀, hik₀⟩
      rw [Finset.sum_eq_single k₀]
      · simp [hik₀]
      · intro k _ hk
        have hnot : i ∉ R m k := fun hik ↦
          Finset.disjoint_left.mp (hdisj m hk) hik hik₀
        simp [hnot]
      · intro hk₀
        exact (hk₀ (Finset.mem_univ k₀)).elim
    · push Not at h
      simp [h]
  calc ∑ m : Fin M, ∑ k : Fin K, (if i ∈ R m k then 1 else 0)
      ≤ ∑ _m : Fin M, 1 := Finset.sum_le_sum fun m _ ↦ hinner m
    _ = M := by simp

/-- For single-fold sample splits ($K = 1$), every observation is included at most $M$ times. -/
theorem splitInclusionCount_le_of_one (R : Fin M → Fin 1 → Finset ι) (i : ι) :
    splitInclusionCount R i ≤ M :=
  splitInclusionCount_le_of_pairwise_disjoint R
    (fun _ j k hjk ↦ (hjk (Subsingleton.elim j k)).elim) i

variable [Fintype ι]

/-- The nominal split-sample weight $w_i = \frac{|\iota|}{b M K} N_i$ associated with nominal
fold size $b$. -/
def splitSampleWeight (R : Fin M → Fin K → Finset ι) (b : ℝ) (i : ι) : ℝ :=
  ((Fintype.card ι : ℝ) / (b * (M : ℝ) * (K : ℝ))) * (splitInclusionCount R i : ℝ)

/-- Definitional expansion of `splitSampleWeight`. -/
theorem splitSampleWeight_def (R : Fin M → Fin K → Finset ι) (b : ℝ) (i : ι) :
    splitSampleWeight R b i =
      ((Fintype.card ι : ℝ) / (b * (M : ℝ) * (K : ℝ))) * (splitInclusionCount R i : ℝ) := by
  rfl

/-- The exact split-sample weight
$w_i^{\mathrm{ex}} = \frac{|\iota|}{M K} \sum_{m, k} \mathbf{1}_{i \in R_{m, k}} |R_{m, k}|^{-1}$
accounting for unequal fold cardinalities. -/
def splitSampleExactWeight (R : Fin M → Fin K → Finset ι) (i : ι) : ℝ :=
  ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
    ∑ m : Fin M, ∑ k : Fin K, if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0

/-- Definitional expansion of `splitSampleExactWeight`. -/
theorem splitSampleExactWeight_def (R : Fin M → Fin K → Finset ι) (i : ι) :
    splitSampleExactWeight R i =
      ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
        ∑ m : Fin M, ∑ k : Fin K, if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0 := by
  rfl

/-- If every repetition partitions $\iota$ into pairwise disjoint folds covering `Finset.univ`,
then every observation is included exactly $M$ times. -/
theorem splitInclusionCount_eq_M_of_partition (R : Fin M → Fin K → Finset ι)
    (hdisj : ∀ m, Pairwise fun j k ↦ Disjoint (R m j) (R m k))
    (hcover : ∀ m, Finset.univ.biUnion (R m) = Finset.univ) (i : ι) :
    splitInclusionCount R i = M := by
  rw [splitInclusionCount_def]
  have hinner : ∀ m : Fin M, (∑ k : Fin K, if i ∈ R m k then (1 : ℕ) else 0) = 1 := by
    intro m
    have hi : i ∈ Finset.univ.biUnion (R m) := by
      rw [hcover m]
      exact Finset.mem_univ i
    rcases Finset.mem_biUnion.mp hi with ⟨k₀, _, hik₀⟩
    rw [Finset.sum_eq_single k₀]
    · simp [hik₀]
    · intro k _ hk
      have hnot : i ∉ R m k := fun hik ↦
        Finset.disjoint_left.mp (hdisj m hk) hik hik₀
      simp [hnot]
    · intro hk₀
      exact (hk₀ (Finset.mem_univ k₀)).elim
  simp [hinner]

/-- The nominal split-sample weight is nonnegative whenever $b \ge 0$. -/
theorem splitSampleWeight_nonneg {b : ℝ} (hb : 0 ≤ b)
    (R : Fin M → Fin K → Finset ι) (i : ι) :
    0 ≤ splitSampleWeight R b i := by
  rw [splitSampleWeight_def]
  positivity

/-- The exact split-sample weight is always nonnegative. -/
theorem splitSampleExactWeight_nonneg (R : Fin M → Fin K → Finset ι) (i : ι) :
    0 ≤ splitSampleExactWeight R i := by
  rw [splitSampleExactWeight_def]
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

/-- For balanced $K$-fold partitions when $K \mid |\iota|$ and $b = \lfloor |\iota| / K \rfloor$,
every split-sample weight equals $1$. -/
theorem splitSampleWeight_eq_one_of_balanced_dvd (hM : 0 < M) (hK : 1 < K)
    (hn : 0 < Fintype.card ι) (hdvd : K ∣ Fintype.card ι) {b : ℝ}
    (hb : b = ((Fintype.card ι / K : ℕ) : ℝ)) (R : Fin M → Fin K → Finset ι)
    (hR : ∀ m, IsBalancedKFoldPartition (R m)) (i : ι) :
    splitSampleWeight R b i = 1 := by
  have hcount : splitInclusionCount R i = M :=
    splitInclusionCount_eq_M_of_partition R
      (fun m ↦ (hR m).pairwise_disjoint) (fun m ↦ (hR m).biUnion_eq_univ) i
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans Nat.zero_lt_one hK).ne'
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hb' : b = (Fintype.card ι : ℝ) / (K : ℝ) := by
    rw [hb, Nat.cast_div hdvd hK0]
  rw [splitSampleWeight_def, hcount, hb']
  field_simp [hM0, hK0, hn0]

/-- If the folds within each repetition are pairwise disjoint with $M, K > 0$ and $b > 0$, then
every observation's nominal split-sample weight is bounded above by $(K b / |\iota|)^{-1}$. -/
theorem splitSampleWeight_le_inv_frac (hM : 0 < M) (hK : 0 < K) {b : ℝ} (hb : 0 < b)
    (R : Fin M → Fin K → Finset ι)
    (hdisj : ∀ m, Pairwise fun j k ↦ Disjoint (R m j) (R m k)) (i : ι) :
    splitSampleWeight R b i ≤ ((K : ℝ) * b / (Fintype.card ι : ℝ))⁻¹ := by
  have hle : (splitInclusionCount R i : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (splitInclusionCount_le_of_pairwise_disjoint R hdisj i)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [splitSampleWeight_def, inv_div]
  calc ((Fintype.card ι : ℝ) / (b * (M : ℝ) * (K : ℝ))) * (splitInclusionCount R i : ℝ)
      ≤ ((Fintype.card ι : ℝ) / (b * (M : ℝ) * (K : ℝ))) * (M : ℝ) := by
        gcongr
    _ = (Fintype.card ι : ℝ) / ((K : ℝ) * b) := by
        field_simp [hb.ne', hMpos.ne', hKpos.ne']

/-- The sum of inclusion counts over all observations equals the total cardinality of all folds. -/
theorem sum_splitInclusionCount (R : Fin M → Fin K → Finset ι) :
    ∑ i : ι, splitInclusionCount R i = ∑ m : Fin M, ∑ k : Fin K, (R m k).card := by
  simp_rw [splitInclusionCount_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- If every fold has cardinality $b > 0$ with $M, K > 0$, then the nominal split-sample weights
sum to $|\iota|$. -/
theorem sum_splitSampleWeight_eq_card (hM : 0 < M) (hK : 0 < K) {b : ℝ} (hb : 0 < b)
    (R : Fin M → Fin K → Finset ι) (hcard : ∀ m k, ((R m k).card : ℝ) = b) :
    ∑ i : ι, splitSampleWeight R b i = (Fintype.card ι : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : (∑ i : ι, (splitInclusionCount R i : ℝ)) = (M : ℝ) * ((K : ℝ) * b) := by
    rw [← Nat.cast_sum, sum_splitInclusionCount]
    push_cast
    simp [hcard]
  simp_rw [splitSampleWeight_def]
  rw [← Finset.mul_sum, hsum]
  field_simp [hb.ne', hM0, hK0]

/-- If every fold is nonempty with $M, K > 0$, then the exact split-sample weights sum to
$|\iota|$. -/
theorem sum_splitSampleExactWeight_eq_card (hM : 0 < M) (hK : 0 < K)
    (R : Fin M → Fin K → Finset ι) (hne : ∀ m k, (R m k).Nonempty) :
    ∑ i : ι, splitSampleExactWeight R i = (Fintype.card ι : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp_rw [splitSampleExactWeight_def]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner :
      (∑ m : Fin M, ∑ i : ι, ∑ k : Fin K,
          if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) = (M : ℝ) * (K : ℝ) := by
    have hm : ∀ m : Fin M,
        (∑ i : ι, ∑ k : Fin K, if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) = (K : ℝ) := by
      intro m
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin K,
          (∑ i : ι, if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) = 1 := by
        intro k
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hne m k).card_pos.ne')
      simp [hk]
    simp [hm]
  rw [hinner]
  field_simp [hM0, hK0]

/-- Whenever every fold has cardinality $b$, the exact split-sample weight coincides with the
nominal split-sample weight. -/
theorem splitSampleExactWeight_eq_splitSampleWeight {b : ℝ}
    (R : Fin M → Fin K → Finset ι) (hcard : ∀ m k, ((R m k).card : ℝ) = b) (i : ι) :
    splitSampleExactWeight R i = splitSampleWeight R b i := by
  rw [splitSampleExactWeight_def, splitSampleWeight_def, splitInclusionCount_def]
  push_cast
  have hterm : ∀ m k, (if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) =
      b⁻¹ * (if i ∈ R m k then (1 : ℝ) else 0) := by
    intro m k
    split_ifs <;> simp [hcard m k]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

end Weights

/-! ### Variance-Inflation Factor and Binomial Second-Moment Identity -/

section VarianceInflation

/-- The asymptotic variance-inflation factor $V_{\bar{M}, K}(\pi)$ for repeated split-sample
($K = 1$) and $K$-fold ($K > 1$) resampling, parameterized by the limiting subsample fraction
$\pi \in (0, 1]$ and limiting repetition count $\bar{M} \in \mathbb{N} \cup \{\infty\}$. -/
def splitVarianceInflation (π : ℝ) (Mbar : ℕ∞) (K : ℕ) : ℝ :=
  if K = 1 then
    match Mbar with
    | (M : ℕ) => (M : ℝ)⁻¹ * (π⁻¹ + (M : ℝ) - 1)
    | ⊤ => 1
  else 1

/-- Definitional expansion of `splitVarianceInflation`. -/
theorem splitVarianceInflation_def (π : ℝ) (Mbar : ℕ∞) (K : ℕ) :
    splitVarianceInflation π Mbar K =
      if K = 1 then
        match Mbar with
        | (M : ℕ) => (M : ℝ)⁻¹ * (π⁻¹ + (M : ℝ) - 1)
        | ⊤ => 1
      else 1 := by
  rfl

/-- The finite-sample variance-inflation factor
$V_{M, K}(b / n) = M^{-1}(n / b + M - 1)$ for $K = 1$ and $1$ for $K \neq 1$. -/
def splitVarianceInflationNat (n b M K : ℕ) : ℝ :=
  if K = 1 then (M : ℝ)⁻¹ * ((n : ℝ) / (b : ℝ) + (M : ℝ) - 1) else 1

/-- Definitional expansion of `splitVarianceInflationNat`. -/
theorem splitVarianceInflationNat_def (n b M K : ℕ) :
    splitVarianceInflationNat n b M K =
      if K = 1 then (M : ℝ)⁻¹ * ((n : ℝ) / (b : ℝ) + (M : ℝ) - 1) else 1 := by
  rfl

/-- For $K \neq 1$ (in particular all $K$-fold cross-fitting schemes with $K > 1$), the
variance-inflation factor is identically $1$. -/
@[simp] theorem splitVarianceInflation_eq_one_of_ne_one {K : ℕ} (hK : K ≠ 1)
    (π : ℝ) (Mbar : ℕ∞) :
    splitVarianceInflation π Mbar K = 1 := by
  rw [splitVarianceInflation_def, ite_eq_right]
  intro h
  exact (hK h).elim

/-- In the infinite-repetition limit $\bar{M} = \infty$, the variance-inflation factor equals $1$.
-/
@[simp] theorem splitVarianceInflation_top (π : ℝ) (K : ℕ) :
    splitVarianceInflation π ⊤ K = 1 := by
  rw [splitVarianceInflation_def]
  split_ifs <;> rfl

/-- Explicit formula for `splitVarianceInflation` at finite $M$ and $K = 1$. -/
@[simp] theorem splitVarianceInflation_coe_one (π : ℝ) (M : ℕ) :
    splitVarianceInflation π (M : ℕ) 1 = (M : ℝ)⁻¹ * (π⁻¹ + (M : ℝ) - 1) := by
  simp [splitVarianceInflation_def]

/-- For a single sample split ($M = 1, K = 1$), the variance-inflation factor equals $\pi^{-1}$. -/
@[simp] theorem splitVarianceInflation_one_one (π : ℝ) :
    splitVarianceInflation π 1 1 = π⁻¹ := by
  have h1 : (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) := rfl
  rw [h1, splitVarianceInflation_coe_one]
  norm_num

/-- Equivalent excess-variance form $V_{M, 1}(\pi) = 1 + (1 - \pi) / (\pi M)$ for $M \neq 0$ and
$\pi \neq 0$. -/
theorem splitVarianceInflation_eq_one_add {π : ℝ} (hπ : π ≠ 0) {M : ℕ} (hM : M ≠ 0) :
    splitVarianceInflation π (M : ℕ) 1 = 1 + (1 - π) / (π * (M : ℝ)) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  rw [splitVarianceInflation_coe_one]
  field_simp [hπ, hM0]
  ring

/-- The finite-sample variance-inflation factor equals `splitVarianceInflation` evaluated at
$\pi = b / n$. -/
theorem splitVarianceInflationNat_eq_splitVarianceInflation (n b M K : ℕ) :
    splitVarianceInflationNat n b M K = splitVarianceInflation ((b : ℝ) / (n : ℝ)) (M : ℕ) K := by
  rw [splitVarianceInflationNat_def, splitVarianceInflation_def]
  split_ifs with hK
  · simp [inv_div]
  · rfl

/-- For $\pi \in (0, 1]$ and $\bar{M} \neq 0$, the variance-inflation factor is at least $1$. -/
theorem one_le_splitVarianceInflation {π : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1)
    {Mbar : ℕ∞} (hM : Mbar ≠ 0) (K : ℕ) :
    1 ≤ splitVarianceInflation π Mbar K := by
  by_cases hK : K = 1
  · subst hK
    cases Mbar with
    | top => simp
    | coe M =>
      have hM0 : M ≠ 0 := by
        intro h
        exact hM (by simp [h])
      rw [splitVarianceInflation_eq_one_add hπ0.ne' hM0]
      have hnonneg : 0 ≤ (1 - π) / (π * (M : ℝ)) :=
        div_nonneg (sub_nonneg.mpr hπ1) (mul_nonneg hπ0.le (Nat.cast_nonneg M))
      linarith
  · simp [hK]

/-- For $\pi \in (0, 1)$, the single-fold variance-inflation factor is strictly decreasing in the
number of repetitions $M \ge 1$. -/
theorem splitVarianceInflation_strictAnti_M {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM : M₁ < M₂) :
    splitVarianceInflation π (M₂ : ℕ) 1 < splitVarianceInflation π (M₁ : ℕ) 1 := by
  have hM₂ : 0 < M₂ := lt_trans hM₁ hM
  rw [splitVarianceInflation_eq_one_add hπ0.ne' hM₂.ne',
    splitVarianceInflation_eq_one_add hπ0.ne' hM₁.ne']
  have hnum : 0 < 1 - π := sub_pos.mpr hπ1
  have hden₁ : 0 < π * (M₁ : ℝ) := mul_pos hπ0 (Nat.cast_pos.mpr hM₁)
  have hdenlt : π * (M₁ : ℝ) < π * (M₂ : ℝ) :=
    mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hM) hπ0
  linarith [div_lt_div_of_pos_left hnum hden₁ hdenlt]

/-- For $M > 0$, the single-fold variance-inflation factor is strictly decreasing in the subsample
fraction $\pi > 0$. -/
theorem splitVarianceInflation_strictAnti_pi {π₁ π₂ : ℝ} (hπ₁ : 0 < π₁) (hπ : π₁ < π₂)
    {M : ℕ} (hM : 0 < M) :
    splitVarianceInflation π₂ (M : ℕ) 1 < splitVarianceInflation π₁ (M : ℕ) 1 := by
  rw [splitVarianceInflation_coe_one, splitVarianceInflation_coe_one]
  have hMpos : 0 < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  have hinv : π₂⁻¹ < π₁⁻¹ := inv_strictAnti₀ hπ₁ hπ
  exact mul_lt_mul_of_pos_left (by linarith) hMpos

/-- As the number of repetitions $M \to \infty$, the single-fold variance-inflation factor
converges to $1$. -/
theorem tendsto_splitVarianceInflation_atTop {π : ℝ} (hπ : π ≠ 0) :
    Tendsto (fun M : ℕ ↦ splitVarianceInflation π (M : ℕ) 1) atTop (𝓝 1) := by
  have hinv : Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun M : ℕ ↦ (1 : ℝ) + ((1 - π) / π) * ((M : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul ((1 - π) / π))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [splitVarianceInflation_eq_one_add hπ (Nat.pos_of_ne_zero (by omega)).ne']
  ring

/-- Limit theorem for the finite-sample variance-inflation factor: if $b_n / n \to \pi > 0$ and
$M_n \to \bar{M} \in (\mathbb{N} \cup \{\infty\}) \setminus \{0\}$, then
$V_{M_n, K}(b_n / n) \to V_{\bar{M}, K}(\pi)$. -/
theorem tendsto_splitVarianceInflationNat_of_tendsto {b M : ℕ → ℕ} {π : ℝ} (hπ : 0 < π)
    {Mbar : ℕ∞} (hMbar : Mbar ≠ 0) (K : ℕ)
    (hb : Tendsto (fun n : ℕ ↦ (b n : ℝ) / (n : ℝ)) atTop (𝓝 π))
    (hM : Tendsto (fun n : ℕ ↦ (M n : ℕ∞)) atTop (𝓝 Mbar)) :
    Tendsto (fun n : ℕ ↦ splitVarianceInflationNat n (b n) (M n) K) atTop
      (𝓝 (splitVarianceInflation π Mbar K)) := by
  by_cases hK : K = 1
  · subst hK
    cases Mbar with
    | top =>
      rw [splitVarianceInflation_top]
      have hM_atTop : Tendsto (fun n : ℕ ↦ (M n : ℝ)) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro c
        rcases exists_nat_gt c with ⟨N, hN⟩
        have hev : ∀ᶠ n in atTop, (N : ℕ∞) < (M n : ℕ∞) :=
          (ENat.tendsto_nhds_top_iff_natCast_lt.mp hM) N
        rcases eventually_atTop.mp hev with ⟨n₀, hn₀⟩
        refine ⟨n₀, fun n hn ↦ ?_⟩
        have hlt : N < M n := Nat.cast_lt.mp (hn₀ n hn)
        exact le_trans hN.le (Nat.cast_le.mpr hlt.le)
      have hinvM : Tendsto (fun n : ℕ ↦ ((M n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hM_atTop
      have hinvb : Tendsto (fun n : ℕ ↦ ((b n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 π⁻¹) :=
        hb.inv₀ hπ.ne'
      have hterm : Tendsto (fun n : ℕ ↦ ((M n : ℝ))⁻¹ * (((b n : ℝ) / (n : ℝ))⁻¹ - 1) + 1)
          atTop (𝓝 (0 * (π⁻¹ - 1) + 1)) :=
        (hinvM.mul (hinvb.sub tendsto_const_nhds)).add tendsto_const_nhds
      rw [zero_mul, zero_add] at hterm
      refine hterm.congr' ?_
      have hMpos : ∀ᶠ n in atTop, (0 : ℕ∞) < (M n : ℕ∞) :=
        (ENat.tendsto_nhds_top_iff_natCast_lt.mp hM) 0
      filter_upwards [hMpos] with n hn
      have hMn : (M n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_pos.mp hn).ne'
      rw [splitVarianceInflationNat_eq_splitVarianceInflation, splitVarianceInflation_coe_one]
      field_simp [hMn]
      ring
    | coe M₀ =>
      have hM₀_ne : M₀ ≠ 0 := by
        intro h
        exact hMbar (by simp [h])
      have hM_ev : ∀ᶠ n in atTop, M n = M₀ := by
        have hmem : ({(M₀ : ℕ∞)} : Set ℕ∞) ∈ 𝓝 (M₀ : ℕ∞) :=
          (ENat.mem_nhds_natCast_iff M₀).mpr rfl
        filter_upwards [hM hmem] with n hn
        exact Nat.cast_injective (Set.mem_singleton_iff.mp hn)
      have hinvb : Tendsto (fun n : ℕ ↦ ((b n : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 π⁻¹) :=
        hb.inv₀ hπ.ne'
      have hlim : Tendsto (fun n : ℕ ↦
            (M₀ : ℝ)⁻¹ * (((b n : ℝ) / (n : ℝ))⁻¹ + (M₀ : ℝ) - 1))
          atTop (𝓝 ((M₀ : ℝ)⁻¹ * (π⁻¹ + (M₀ : ℝ) - 1))) :=
        ((hinvb.add tendsto_const_nhds).sub tendsto_const_nhds).const_mul (M₀ : ℝ)⁻¹
      rw [splitVarianceInflation_coe_one]
      refine hlim.congr' ?_
      filter_upwards [hM_ev] with n hn
      rw [splitVarianceInflationNat_eq_splitVarianceInflation, hn, splitVarianceInflation_coe_one]
  · simp [splitVarianceInflationNat_def, hK]

private lemma nat_mul_choose_succ (m j : ℕ) :
    (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j' => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j' + 1 + 1)]
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j' =>
      have h1 := ih j'
      have h2 := ih (j' + 1)
      have h3 : Nat.choose (m + 1) (j' + 1) = Nat.choose m j' + Nat.choose m (j' + 1) :=
        Nat.choose_succ_succ m j'
      calc (j' + 1 + 1) * Nat.choose (m + 1 + 1) (j' + 1 + 1)
          = (j' + 1 + 1) * (Nat.choose (m + 1) (j' + 1) + Nat.choose (m + 1) (j' + 1 + 1)) := by
            rw [Nat.choose_succ_succ (m + 1) (j' + 1)]
        _ = (j' + 1) * Nat.choose (m + 1) (j' + 1) + Nat.choose (m + 1) (j' + 1) +
              (j' + 1 + 1) * Nat.choose (m + 1) (j' + 1 + 1) := by ring
        _ = (m + 1) * Nat.choose m j' + Nat.choose (m + 1) (j' + 1) +
              (m + 1) * Nat.choose m (j' + 1) := by rw [h1, h2]
        _ = (m + 1) * (Nat.choose m j' + Nat.choose m (j' + 1)) +
              Nat.choose (m + 1) (j' + 1) := by ring
        _ = (m + 1 + 1) * Nat.choose (m + 1) (j' + 1) := by rw [← h3]; ring

private lemma sum_binomial_first_moment (π : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1),
        (j : ℝ) * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) =
      (M : ℝ) * π := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) * π ^ (j + 1) *
            (1 - π) ^ (m + 1 - (j + 1)) =
          ((m + 1 : ℕ) : ℝ) * π *
            ((Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j)) := by
      intro j _
      have hch : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j :=
        nat_mul_choose_succ m j
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
        exact_mod_cast hch
      rw [Nat.succ_sub_succ, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) * (π ^ j * π) * (1 - π) ^ (m - j)
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              (π ^ j * π * (1 - π) ^ (m - j)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) *
              (π ^ j * π * (1 - π) ^ (m - j)) := by rw [hchR]
        _ = ((m + 1 : ℕ) : ℝ) * π * ((Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ j ∈ Finset.range (m + 1),
        (Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j) = 1 := by
      calc ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j)
          = ∑ j ∈ Finset.range (m + 1), π ^ j * (1 - π) ^ (m - j) * (Nat.choose m j : ℝ) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (π + (1 - π)) ^ m := (add_pow π (1 - π) m).symm
        _ = 1 := by simp
    rw [hbin, mul_one]

private lemma sum_binomial_falling_second_moment (π : ℝ) (M : ℕ) :
    ∑ j ∈ Finset.range (M + 1),
        (j : ℝ) * ((j : ℝ) - 1) * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) =
      (M : ℝ) * ((M : ℝ) - 1) * π ^ 2 := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * (Nat.choose (m + 1) (j + 1) : ℝ) *
            π ^ (j + 1) * (1 - π) ^ (m + 1 - (j + 1)) =
          ((m + 1 : ℕ) : ℝ) * π *
            ((j : ℝ) * (Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j)) := by
      intro j _
      have hch : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j :=
        nat_mul_choose_succ m j
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
        exact_mod_cast hch
      have hsub : (((j + 1 : ℕ) : ℝ) - 1) = (j : ℝ) := by push_cast; ring
      rw [Nat.succ_sub_succ, pow_succ, hsub]
      calc ((j + 1 : ℕ) : ℝ) * (j : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) *
              (π ^ j * π) * (1 - π) ^ (m - j)
          = (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) *
              ((j : ℝ) * (π ^ j * π) * (1 - π) ^ (m - j)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) *
              ((j : ℝ) * (π ^ j * π) * (1 - π) ^ (m - j)) := by rw [hchR]
        _ = ((m + 1 : ℕ) : ℝ) * π *
              ((j : ℝ) * (Nat.choose m j : ℝ) * π ^ j * (1 - π) ^ (m - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_first_moment]
    push_cast
    ring

/-- Exact binomial second-moment identity: for $N \sim \mathrm{Binomial}(M, \pi)$ with $\pi > 0$
and $M > 0$, $\mathbb{E}[(N / (\pi M))^2] = V_{M, 1}(\pi)$. -/
theorem binomial_second_moment_eq_splitVarianceInflation {π : ℝ} (hπ : 0 < π)
    {M : ℕ} (hM : 0 < M) :
    (π * (M : ℝ))⁻¹ ^ 2 *
        ∑ j ∈ Finset.range (M + 1),
          (j : ℝ) ^ 2 * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) =
      splitVarianceInflation π (M : ℕ) 1 := by
  have hsum :
      ∑ j ∈ Finset.range (M + 1),
          (j : ℝ) ^ 2 * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) =
        (M : ℝ) * ((M : ℝ) - 1) * π ^ 2 + (M : ℝ) * π := by
    have hsplit : ∀ j ∈ Finset.range (M + 1),
        (j : ℝ) ^ 2 * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) =
          (j : ℝ) * ((j : ℝ) - 1) * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) +
            (j : ℝ) * (Nat.choose M j : ℝ) * π ^ j * (1 - π) ^ (M - j) := by
      intro j _
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_binomial_falling_second_moment, sum_binomial_first_moment]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hsum, splitVarianceInflation_coe_one]
  field_simp [hπ.ne', hM0]
  ring

end VarianceInflation

/-! ### Subsample Empirical Averages, Empirical Processes, and Reindexing -/

section EmpiricalProcesses

variable {ι α : Type*}

/-- The empirical expectation $|s|^{-1} \sum_{i \in s} f(W_i)$ of a real-valued function $f$ on a
subsample $s \subseteq \iota$ ($0$ when $s$ is empty). -/
def subsampleEmpiricalExpectation (s : Finset ι) (W : ι → α) (f : α → ℝ) : ℝ :=
  ((s.card : ℝ)⁻¹) * ∑ i ∈ s, f (W i)

/-- Definitional expansion of `subsampleEmpiricalExpectation`. -/
theorem subsampleEmpiricalExpectation_def (s : Finset ι) (W : ι → α) (f : α → ℝ) :
    subsampleEmpiricalExpectation s W f = ((s.card : ℝ)⁻¹) * ∑ i ∈ s, f (W i) := by
  rfl

/-- Bridge to `ProbabilityTheory.empiricalExpectation`: the subsample empirical expectation on
$s \subseteq \iota$ coincides with `empiricalExpectation` on the restricted sample
$i \in s \mapsto W_i$. -/
theorem subsampleEmpiricalExpectation_eq_empiricalExpectation (s : Finset ι) (W : ι → α)
    (f : α → ℝ) :
    subsampleEmpiricalExpectation s W f = empiricalExpectation (fun i : s ↦ W i.val) f := by
  rw [subsampleEmpiricalExpectation_def, empiricalExpectation_def, Fintype.card_coe]
  congr 1
  exact (Finset.sum_attach s fun i ↦ f (W i)).symm

/-- The subsample empirical expectation of the zero function vanishes. -/
@[simp] theorem subsampleEmpiricalExpectation_zero (s : Finset ι) (W : ι → α) :
    subsampleEmpiricalExpectation s W (0 : α → ℝ) = 0 := by
  simp [subsampleEmpiricalExpectation_def]

/-- The subsample empirical expectation on the empty subsample is $0$. -/
@[simp] theorem subsampleEmpiricalExpectation_empty (W : ι → α) (f : α → ℝ) :
    subsampleEmpiricalExpectation (∅ : Finset ι) W f = 0 := by
  simp [subsampleEmpiricalExpectation_def]

/-- On a nonempty subsample, the empirical expectation of a constant function is that constant. -/
@[simp] theorem subsampleEmpiricalExpectation_const {s : Finset ι} (hs : s.Nonempty)
    (W : ι → α) (c : ℝ) :
    subsampleEmpiricalExpectation s W (fun _ ↦ c) = c := by
  rw [subsampleEmpiricalExpectation_def, Finset.sum_const, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne') c

/-- Additivity of `subsampleEmpiricalExpectation` in the test function. -/
theorem subsampleEmpiricalExpectation_add (s : Finset ι) (W : ι → α) (f g : α → ℝ) :
    subsampleEmpiricalExpectation s W (fun x ↦ f x + g x) =
      subsampleEmpiricalExpectation s W f + subsampleEmpiricalExpectation s W g := by
  rw [subsampleEmpiricalExpectation_def, subsampleEmpiricalExpectation_def,
    subsampleEmpiricalExpectation_def, Finset.sum_add_distrib, mul_add]

/-- Subtractivity of `subsampleEmpiricalExpectation` in the test function. -/
theorem subsampleEmpiricalExpectation_sub (s : Finset ι) (W : ι → α) (f g : α → ℝ) :
    subsampleEmpiricalExpectation s W (fun x ↦ f x - g x) =
      subsampleEmpiricalExpectation s W f - subsampleEmpiricalExpectation s W g := by
  rw [subsampleEmpiricalExpectation_def, subsampleEmpiricalExpectation_def,
    subsampleEmpiricalExpectation_def, Finset.sum_sub_distrib, mul_sub]

/-- Scalar homogeneity of `subsampleEmpiricalExpectation` in the test function. -/
theorem subsampleEmpiricalExpectation_const_mul (s : Finset ι) (W : ι → α) (c : ℝ) (f : α → ℝ) :
    subsampleEmpiricalExpectation s W (fun x ↦ c * f x) =
      c * subsampleEmpiricalExpectation s W f := by
  rw [subsampleEmpiricalExpectation_def, subsampleEmpiricalExpectation_def, ← Finset.mul_sum]
  ring

/-- The vector-valued empirical mean $|s|^{-1} \sum_{i \in s} \psi(W_i)$ on a subsample
$s \subseteq \iota$. -/
def subsampleEmpiricalMean {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (W : ι → α) (ψ : α → E) : E :=
  ((s.card : ℝ)⁻¹) • ∑ i ∈ s, ψ (W i)

/-- Definitional expansion of `subsampleEmpiricalMean`. -/
theorem subsampleEmpiricalMean_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (W : ι → α) (ψ : α → E) :
    subsampleEmpiricalMean s W ψ = ((s.card : ℝ)⁻¹) • ∑ i ∈ s, ψ (W i) := by
  rfl

/-- The vector-valued subsample empirical mean of the zero function vanishes. -/
@[simp] theorem subsampleEmpiricalMean_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) (W : ι → α) :
    subsampleEmpiricalMean s W (0 : α → E) = 0 := by
  simp [subsampleEmpiricalMean_def]

/-- The vector-valued subsample empirical mean on the empty subsample vanishes. -/
@[simp] theorem subsampleEmpiricalMean_empty {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ι → α) (ψ : α → E) :
    subsampleEmpiricalMean (∅ : Finset ι) W ψ = 0 := by
  simp [subsampleEmpiricalMean_def]

/-- On a nonempty subsample, the vector-valued empirical mean of a constant function is that
constant. -/
@[simp] theorem subsampleEmpiricalMean_const {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (W : ι → α) (v : E) :
    subsampleEmpiricalMean s W (fun _ ↦ v) = v := by
  rw [subsampleEmpiricalMean_def, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne'), one_smul]

/-- For real-valued functions, `subsampleEmpiricalMean` coincides with
`subsampleEmpiricalExpectation`. -/
theorem subsampleEmpiricalMean_eq_subsampleEmpiricalExpectation (s : Finset ι) (W : ι → α)
    (f : α → ℝ) :
    subsampleEmpiricalMean s W f = subsampleEmpiricalExpectation s W f := by
  rw [subsampleEmpiricalMean_def, subsampleEmpiricalExpectation_def, smul_eq_mul]

/-- The split-sample average
$(M K)^{-1} \sum_{m=1}^M \sum_{k=1}^K |R_{m, k}|^{-1} \sum_{i \in R_{m, k}} f_{m, k}(W_i)$
over a collection of subsamples $R$ and fold-dependent test functions $f_{m, k}$. -/
def splitSampleAverage {M K : ℕ} (R : Fin M → Fin K → Finset ι) (W : ι → α)
    (f : Fin M → Fin K → α → ℝ) : ℝ :=
  ((M : ℝ) * (K : ℝ))⁻¹ *
    ∑ m : Fin M, ∑ k : Fin K, subsampleEmpiricalExpectation (R m k) W (f m k)

/-- Definitional expansion of `splitSampleAverage`. -/
theorem splitSampleAverage_def {M K : ℕ} (R : Fin M → Fin K → Finset ι) (W : ι → α)
    (f : Fin M → Fin K → α → ℝ) :
    splitSampleAverage R W f =
      ((M : ℝ) * (K : ℝ))⁻¹ *
        ∑ m : Fin M, ∑ k : Fin K, subsampleEmpiricalExpectation (R m k) W (f m k) := by
  rfl

/-- The population target $(M K)^{-1} \sum_{m=1}^M \sum_{k=1}^K \int f_{m, k}\, dP$ of a
split-sample average. -/
def splitSampleTarget [MeasurableSpace α] {M K : ℕ} (P : Measure α)
    (f : Fin M → Fin K → α → ℝ) : ℝ :=
  ((M : ℝ) * (K : ℝ))⁻¹ * ∑ m : Fin M, ∑ k : Fin K, ∫ w, f m k w ∂P

/-- Definitional expansion of `splitSampleTarget`. -/
theorem splitSampleTarget_def [MeasurableSpace α] {M K : ℕ} (P : Measure α)
    (f : Fin M → Fin K → α → ℝ) :
    splitSampleTarget P f =
      ((M : ℝ) * (K : ℝ))⁻¹ * ∑ m : Fin M, ∑ k : Fin K, ∫ w, f m k w ∂P := by
  rfl

/-- For a fold-independent test function $g$ with $M, K > 0$, `splitSampleTarget` equals
$\int g\, dP$. -/
theorem splitSampleTarget_const [MeasurableSpace α] {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (P : Measure α) (g : α → ℝ) :
    splitSampleTarget P (fun (_ : Fin M) (_ : Fin K) ↦ g) = ∫ w, g w ∂P := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [splitSampleTarget_def]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM0, hK0]

/-- The $\sqrt{|\iota|}$-normalized split-sample empirical process
$\sqrt{|\iota|}\bigl(\bar{f}_{R, W} - \mu_{P, f}\bigr)$. -/
def splitSampleEmpiricalProcess [Fintype ι] [MeasurableSpace α] {M K : ℕ} (P : Measure α)
    (R : Fin M → Fin K → Finset ι) (W : ι → α) (f : Fin M → Fin K → α → ℝ) : ℝ :=
  √(Fintype.card ι : ℝ) * (splitSampleAverage R W f - splitSampleTarget P f)

/-- Definitional expansion of `splitSampleEmpiricalProcess`. -/
theorem splitSampleEmpiricalProcess_def [Fintype ι] [MeasurableSpace α] {M K : ℕ} (P : Measure α)
    (R : Fin M → Fin K → Finset ι) (W : ι → α) (f : Fin M → Fin K → α → ℝ) :
    splitSampleEmpiricalProcess P R W f =
      √(Fintype.card ι : ℝ) * (splitSampleAverage R W f - splitSampleTarget P f) := by
  rfl

/-- Reindexing identity for a fold-independent test function $g$: the split-sample average equals
the $|\iota|^{-1}$-normalized weighted sum of $g(W_i)$ with exact split-sample weights. -/
theorem splitSampleAverage_const_eq_weighted_sum [Fintype ι] [DecidableEq ι] {M K : ℕ}
    (hn : 0 < Fintype.card ι) (R : Fin M → Fin K → Finset ι) (W : ι → α) (g : α → ℝ) :
    splitSampleAverage R W (fun _ _ ↦ g) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, splitSampleExactWeight R i * g (W i) := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [splitSampleAverage_def]
  simp_rw [subsampleEmpiricalExpectation_def, splitSampleExactWeight_def]
  have hrewrite :
      ∑ i : ι,
          (((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
            ∑ m : Fin M, ∑ k : Fin K,
              if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) * g (W i) =
        ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
          ∑ m : Fin M, ∑ k : Fin K,
            ((R m k).card : ℝ)⁻¹ * ∑ i ∈ R m k, g (W i) := by
    calc ∑ i : ι,
            (((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
              ∑ m : Fin M, ∑ k : Fin K,
                if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) * g (W i)
        = ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
            ∑ i : ι, (∑ m : Fin M, ∑ k : Fin K,
              if i ∈ R m k then ((R m k).card : ℝ)⁻¹ else 0) * g (W i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
            ∑ i : ι, ∑ m : Fin M, ∑ k : Fin K,
              if i ∈ R m k then ((R m k).card : ℝ)⁻¹ * g (W i) else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> ring
      _ = ((Fintype.card ι : ℝ) / ((M : ℝ) * (K : ℝ))) *
            ∑ m : Fin M, ∑ k : Fin K,
              ((R m k).card : ℝ)⁻¹ * ∑ i ∈ R m k, g (W i) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp) fun i _ ↦ rfl
  rw [hrewrite]
  rw [div_eq_mul_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]

/-- Reindexing identity for the normalized split-sample empirical process of a fold-independent
test function $g$ when all folds are nonempty and $M, K, |\iota| > 0$. -/
theorem splitSampleEmpiricalProcess_const_eq_weighted_sum [Fintype ι] [DecidableEq ι]
    [MeasurableSpace α] {M K : ℕ} (hM : 0 < M) (hK : 0 < K) (hn : 0 < Fintype.card ι)
    (P : Measure α) (R : Fin M → Fin K → Finset ι) (hne : ∀ m k, 0 < (R m k).card)
    (W : ι → α) (g : α → ℝ) :
    splitSampleEmpiricalProcess P R W (fun _ _ ↦ g) =
      (√(Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, splitSampleExactWeight R i * (g (W i) - ∫ w, g w ∂P) := by
  have hsumw : ∑ i : ι, splitSampleExactWeight R i = (Fintype.card ι : ℝ) :=
    sum_splitSampleExactWeight_eq_card hM hK R fun m k ↦ Finset.card_pos.mp (hne m k)
  have hsqrt_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsub :
      ∑ i : ι, splitSampleExactWeight R i * (g (W i) - ∫ w, g w ∂P) =
        (∑ i : ι, splitSampleExactWeight R i * g (W i)) -
          (Fintype.card ι : ℝ) * ∫ w, g w ∂P := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsumw]
  rw [splitSampleEmpiricalProcess_def, splitSampleAverage_const_eq_weighted_sum hn,
    splitSampleTarget_const hM hK, hsub]
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hsqrt_pos.ne', hn0]
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]

end EmpiricalProcesses

/-! ### Uniform Random Subsample Measure and Exact Inclusion Probabilities -/

section UniformSubsample

variable {ι : Type*}

/-- On a finite index type $\iota$, every subset of $\{s \subseteq \iota : |s| = b\}$ is
measurable under Mathlib's canonical measurable space on `Finset ι`. -/
theorem measurableSet_subsample_of_finite [Finite ι] (b : ℕ)
    (A : Set {s : Finset ι // s.card = b}) :
    MeasurableSet A := by
  classical
  have hsing : ∀ s₀ : {s : Finset ι // s.card = b}, MeasurableSet ({s₀} : Set _) := by
    intro s₀
    have heq : ({s₀} : Set {s : Finset ι // s.card = b}) =
        (⋂ a : ι, if a ∈ s₀.val then {s | a ∈ s.val} else {s | a ∉ s.val}) := by
      ext s
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Subtype.ext_iff, Finset.ext_iff]
      constructor
      · intro hs a
        have hs' : s = s₀ := Subtype.ext (Finset.ext hs)
        subst hs'
        split_ifs with ha <;> simpa using ha
      · intro h a
        have ha := h a
        split_ifs at ha with ha₀
        · exact ⟨fun _ ↦ ha₀, fun _ ↦ ha⟩
        · exact ⟨fun h1 ↦ (ha h1).elim, fun h2 ↦ (ha₀ h2).elim⟩
    rw [heq]
    refine MeasurableSet.iInter fun a ↦ ?_
    split_ifs
    · exact (measurableSet_mem_finset a).preimage measurable_subtype_coe
    · exact (measurableSet_notMem_finset a).preimage measurable_subtype_coe
  have hA : A = ⋃ s ∈ A, ({s} : Set {s : Finset ι // s.card = b}) := by
    ext s
    simp
  rw [hA]
  exact Set.Finite.measurableSet_biUnion (Set.toFinite A) fun s _ ↦ hsing s

variable [Fintype ι]

/-- The uniform probability measure on the collection $\{s \subseteq \iota : |s| = b\}$ of
size-$b$ subsamples of $\iota$, equipped with the canonical subtype measurable space induced by
`Finset.instMeasurableSpace`. -/
def uniformSubsampleMeasure (b : ℕ) : Measure {s : Finset ι // s.card = b} :=
  ((Fintype.card {s : Finset ι // s.card = b} : ℝ≥0∞)⁻¹) • Measure.count

/-- Definitional expansion of `uniformSubsampleMeasure`. -/
theorem uniformSubsampleMeasure_def (b : ℕ) :
    uniformSubsampleMeasure (ι := ι) b =
      ((Fintype.card {s : Finset ι // s.card = b} : ℝ≥0∞)⁻¹) • Measure.count := by
  rfl

/-- The number of size-$b$ subsamples of $\iota$ equals $\binom{|\iota|}{b}$. -/
theorem card_subsample_eq_choose (b : ℕ) :
    Fintype.card {s : Finset ι // s.card = b} = (Fintype.card ι).choose b := by
  let e : {s : Finset ι // s.card = b} ≃ (Finset.univ : Finset ι).powersetCard b :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun s ↦ rfl
      right_inv := fun s ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- When $b \le |\iota|$, `uniformSubsampleMeasure b` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsampleMeasure {b : ℕ} (hb : b ≤ Fintype.card ι) :
    IsProbabilityMeasure (uniformSubsampleMeasure (ι := ι) b) := by
  constructor
  rw [uniformSubsampleMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply MeasurableSet.univ, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hpos : 0 < Fintype.card {s : Finset ι // s.card = b} := by
    rw [card_subsample_eq_choose]
    exact Nat.choose_pos hb
  have hne : (Fintype.card {s : Finset ι // s.card = b} : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hpos.ne'
  have htop : (Fintype.card {s : Finset ι // s.card = b} : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simpa using ENNReal.inv_mul_cancel hne htop

private lemma uniformSubsampleMeasure_real_eq_card_div (b : ℕ)
    (A : Set {s : Finset ι // s.card = b}) [DecidablePred (· ∈ A)] :
    (uniformSubsampleMeasure (ι := ι) b).real A =
      ((Finset.univ.filter (· ∈ A)).card : ℝ) / ((Fintype.card ι).choose b : ℝ) := by
  rw [Measure.real, uniformSubsampleMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.count_apply (measurableSet_subsample_of_finite b A)]
  have henc : A.encard = ((Finset.univ.filter (· ∈ A)).card : ℕ∞) := by
    have hcoe : (↑(Finset.univ.filter (· ∈ A)) : Set {s : Finset ι // s.card = b}) = A := by
      ext s
      simp
    exact (congrArg Set.encard hcoe.symm).trans
      (Set.encard_coe_eq_coe_finsetCard (Finset.univ.filter (· ∈ A)))
  rw [henc, card_subsample_eq_choose]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- Exact one-point inclusion probability under uniform without-replacement subsampling: for
$b \le |\iota|$ and $|\iota| > 0$, $\mathbb{P}(i \in S) = b / |\iota|$. -/
theorem uniformSubsampleMeasure_real_mem {b : ℕ} (hb : b ≤ Fintype.card ι)
    (hn : 0 < Fintype.card ι) (i : ι) :
    (uniformSubsampleMeasure (ι := ι) b).real {s | i ∈ s.val} =
      (b : ℝ) / (Fintype.card ι : ℝ) := by
  classical
  rw [uniformSubsampleMeasure_real_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  cases b with
  | zero =>
    have hempty : (Finset.univ.filter fun s : {s : Finset ι // s.card = 0} ↦ i ∈ s.val) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hs0 : s.val = ∅ := Finset.card_eq_zero.mp s.2
      simp [hs0]
    simp [hempty]
  | succ b' =>
    have hcard_filter :
        (Finset.univ.filter fun s : {s : Finset ι // s.card = b' + 1} ↦ i ∈ s.val).card =
          (Fintype.card ι - 1).choose b' := by
      let S := Finset.univ.filter fun s : {s : Finset ι // s.card = b' + 1} ↦ i ∈ s.val
      let T := (Finset.univ.erase i : Finset ι).powersetCard b'
      have hbij : S.card = T.card := by
        refine Finset.card_bij (fun s _ ↦ s.val.erase i) ?_ ?_ ?_
        · intro s hs
          have hi : i ∈ s.val := (Finset.mem_filter.mp hs).2
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
          · rw [Finset.card_erase_of_mem hi, s.2]
            simp
        · intro s₁ hs₁ s₂ hs₂ heq
          have hi₁ : i ∈ s₁.val := (Finset.mem_filter.mp hs₁).2
          have hi₂ : i ∈ s₂.val := (Finset.mem_filter.mp hs₂).2
          apply Subtype.ext
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
        · intro t ht
          rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
          have hnot : i ∉ t := fun hi ↦ (Finset.mem_erase.mp (hsub hi)).1 rfl
          have hcard' : (insert i t).card = b' + 1 := by
            rw [Finset.card_insert_of_notMem hnot, hcard]
          refine ⟨⟨insert i t, hcard'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_insert_self i t⟩, Finset.erase_insert hnot⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ]
    rw [hcard_filter]
    have hchoose : (b' + 1) * (Fintype.card ι).choose (b' + 1) =
        Fintype.card ι * (Fintype.card ι - 1).choose b' := by
      have hn' : Fintype.card ι = (Fintype.card ι - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hn']
      rw [nat_mul_choose_succ, ← hn']
    have hchooseR : ((b' + 1 : ℕ) : ℝ) * ((Fintype.card ι).choose (b' + 1) : ℝ) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι - 1).choose b' : ℝ) := by
      exact_mod_cast hchoose
    have hch_ne : ((Fintype.card ι).choose (b' + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
    have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_eq_div_iff hch_ne hn_ne]
    linarith

/-- Exact two-point inclusion probability under uniform without-replacement subsampling: for
$2 \le |\iota|$, $b \le |\iota|$, and $i \neq j$,
$\mathbb{P}(i \in S \wedge j \in S) = \frac{b(b - 1)}{|\iota|(|\iota| - 1)}$. -/
theorem uniformSubsampleMeasure_real_mem_inter {b : ℕ} (hn : 2 ≤ Fintype.card ι)
    (hb : b ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) :
    (uniformSubsampleMeasure (ι := ι) b).real {s | i ∈ s.val ∧ j ∈ s.val} =
      ((b : ℝ) * ((b : ℝ) - 1)) / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  classical
  rw [uniformSubsampleMeasure_real_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  rcases b with _ | (_ | b'')
  · have hempty :
        (Finset.univ.filter fun s : {s : Finset ι // s.card = 0} ↦ i ∈ s.val ∧ j ∈ s.val) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      have hs0 : s.val = ∅ := Finset.card_eq_zero.mp s.2
      simp [hs0] at h
    simp [hempty]
  · have hempty :
        (Finset.univ.filter fun s : {s : Finset ι // s.card = 1} ↦ i ∈ s.val ∧ j ∈ s.val) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hj⟩
      have hpair : ({i, j} : Finset ι) ⊆ s.val := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hi
        · rw [Finset.mem_singleton.mp hx]; exact hj
      have h2 : 2 ≤ s.val.card := by
        calc 2 = ({i, j} : Finset ι).card := (Finset.card_pair hij).symm
          _ ≤ s.val.card := Finset.card_le_card hpair
      omega
    simp [hempty]
  · have hcard_filter :
        (Finset.univ.filter fun s : {s : Finset ι // s.card = b'' + 2} ↦
            i ∈ s.val ∧ j ∈ s.val).card =
          (Fintype.card ι - 2).choose b'' := by
      let S := Finset.univ.filter fun s : {s : Finset ι // s.card = b'' + 2} ↦
        i ∈ s.val ∧ j ∈ s.val
      let U := (Finset.univ.erase i : Finset ι).erase j
      let T := U.powersetCard b''
      have hbij : S.card = T.card := by
        refine Finset.card_bij (fun s _ ↦ (s.val.erase i).erase j) ?_ ?_ ?_
        · intro s hs
          rcases (Finset.mem_filter.mp hs).2 with ⟨hi, hj⟩
          have hj' : j ∈ s.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxj, hx'⟩
            rcases Finset.mem_erase.mp hx' with ⟨hxi, _⟩
            exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩
          · rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, s.2]
            simp
        · intro s₁ hs₁ s₂ hs₂ heq
          rcases (Finset.mem_filter.mp hs₁).2 with ⟨hi₁, hj₁⟩
          rcases (Finset.mem_filter.mp hs₂).2 with ⟨hi₂, hj₂⟩
          have hj₁' : j ∈ s₁.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₁⟩
          have hj₂' : j ∈ s₂.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj₂⟩
          apply Subtype.ext
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂,
            ← Finset.insert_erase hj₁', ← Finset.insert_erase hj₂', heq]
        · intro t ht
          rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
          have hnotj : j ∉ t := fun hj ↦ (Finset.mem_erase.mp (hsub hj)).1 rfl
          have hnoti : i ∉ t := fun hi ↦
            (Finset.mem_erase.mp (Finset.mem_erase.mp (hsub hi)).2).1 rfl
          have hnoti' : i ∉ insert j t := by
            simp [hij, hnoti]
          have hcard' : (insert i (insert j t)).card = b'' + 2 := by
            rw [Finset.card_insert_of_notMem hnoti', Finset.card_insert_of_notMem hnotj, hcard]
          refine ⟨⟨insert i (insert j t), hcard'⟩, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j t)⟩
          · rw [Finset.erase_insert hnoti', Finset.erase_insert hnotj]
      have hjU : j ∈ (Finset.univ.erase i : Finset ι) :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hjU,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.sub_sub]
    rw [hcard_filter]
    have h1 : (b'' + 2) * (Fintype.card ι).choose (b'' + 2) =
        Fintype.card ι * (Fintype.card ι - 1).choose (b'' + 1) := by
      have hn' : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
      conv_lhs => rw [hn']
      rw [nat_mul_choose_succ, ← hn']
    have h2 : (b'' + 1) * (Fintype.card ι - 1).choose (b'' + 1) =
        (Fintype.card ι - 1) * (Fintype.card ι - 2).choose b'' := by
      have hn' : Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 := by omega
      conv_lhs => rw [hn']
      rw [nat_mul_choose_succ, ← hn']
    have hchoose : (b'' + 2) * (b'' + 1) * (Fintype.card ι).choose (b'' + 2) =
        Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card ι - 2).choose b'' := by
      calc (b'' + 2) * (b'' + 1) * (Fintype.card ι).choose (b'' + 2)
          = (b'' + 1) * ((b'' + 2) * (Fintype.card ι).choose (b'' + 2)) := by ring
        _ = (b'' + 1) * (Fintype.card ι * (Fintype.card ι - 1).choose (b'' + 1)) := by rw [h1]
        _ = Fintype.card ι * ((b'' + 1) * (Fintype.card ι - 1).choose (b'' + 1)) := by ring
        _ = Fintype.card ι * ((Fintype.card ι - 1) * (Fintype.card ι - 2).choose b'') := by rw [h2]
        _ = Fintype.card ι * (Fintype.card ι - 1) * (Fintype.card ι - 2).choose b'' := by ring
    have hchooseR :
        ((b'' + 2 : ℕ) : ℝ) * (((b'' + 2 : ℕ) : ℝ) - 1) *
            ((Fintype.card ι).choose (b'' + 2) : ℝ) =
          (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
            ((Fintype.card ι - 2).choose b'' : ℝ) := by
      have h1le : 1 ≤ Fintype.card ι := by omega
      have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
        rw [Nat.cast_sub h1le]
        simp
      have hR : ((b'' + 2 : ℕ) : ℝ) * ((b'' + 1 : ℕ) : ℝ) *
            ((Fintype.card ι).choose (b'' + 2) : ℝ) =
          (Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) *
            ((Fintype.card ι - 2).choose b'' : ℝ) := by
        exact_mod_cast hchoose
      rw [hcast] at hR
      have hb1 : ((b'' + 2 : ℕ) : ℝ) - 1 = ((b'' + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hb1]
      exact hR
    have hch_ne : ((Fintype.card ι).choose (b'' + 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
    have hden_ne : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
      have h1 : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
        linarith
      exact mul_ne_zero h1.ne' h2.ne'
    rw [div_eq_div_iff hch_ne hden_ne]
    linarith

end UniformSubsample

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private def exampleThreeFoldFin6 : Fin 2 → Fin 3 → Finset (Fin 6)
  | ⟨0, _⟩, ⟨0, _⟩ => {0, 1}
  | ⟨0, _⟩, ⟨1, _⟩ => {2, 3}
  | ⟨0, _⟩, ⟨2, _⟩ => {4, 5}
  | ⟨1, _⟩, ⟨0, _⟩ => {0, 3}
  | ⟨1, _⟩, ⟨1, _⟩ => {1, 4}
  | ⟨1, _⟩, ⟨2, _⟩ => {2, 5}

private theorem isBalancedKFoldPartition_exampleThreeFoldFin6 (m : Fin 2) :
    IsBalancedKFoldPartition (exampleThreeFoldFin6 m) := by
  rw [isBalancedKFoldPartition_iff]
  fin_cases m <;> refine ⟨by decide, ?_, by decide, ?_⟩
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [exampleThreeFoldFin6]
  · intro k
    fin_cases k <;> decide
  · intro j k hjk
    fin_cases j <;> fin_cases k <;> simp_all [exampleThreeFoldFin6]
  · intro k
    fin_cases k <;> decide

private theorem isSplitCollection_exampleThreeFoldFin6 :
    IsSplitCollection 2 exampleThreeFoldFin6 :=
  IsSplitCollection.of_balancedKFoldPartition (by decide) (by decide) (by decide) (by decide)
    isBalancedKFoldPartition_exampleThreeFoldFin6

private theorem splitSampleWeight_exampleThreeFoldFin6 (i : Fin 6) :
    splitSampleWeight exampleThreeFoldFin6 2 i = 1 :=
  splitSampleWeight_eq_one_of_balanced_dvd (by decide) (by decide) (by decide) (by decide)
    (by norm_num) exampleThreeFoldFin6 isBalancedKFoldPartition_exampleThreeFoldFin6 i

private def exampleSingleSplitFin4 : Fin 3 → Fin 1 → Finset (Fin 4)
  | ⟨0, _⟩, _ => {0, 1}
  | ⟨1, _⟩, _ => {1, 2}
  | ⟨2, _⟩, _ => {2, 3}

private theorem isSingleSampleSplit_exampleSingleSplitFin4 (m : Fin 3) :
    IsSingleSampleSplit 2 (exampleSingleSplitFin4 m) := by
  rw [isSingleSampleSplit_iff]
  fin_cases m <;> decide

private theorem isSplitCollection_exampleSingleSplitFin4 :
    IsSplitCollection 2 exampleSingleSplitFin4 :=
  IsSplitCollection.of_singleSampleSplit (by decide) isSingleSampleSplit_exampleSingleSplitFin4

/-- Existence of a non-degenerate repeated cross-fitting split collection ($M = 2$, $K = 3$,
$b = 2$ on `Fin 6`) with balanced $3$-fold partitions and unit nominal split-sample weights. -/
theorem exists_repeatedCrossFitting_splitCollection_witness :
    ∃ R : Fin 2 → Fin 3 → Finset (Fin 6),
      (∀ m, IsBalancedKFoldPartition (R m)) ∧
        IsSplitCollection 2 R ∧
        ∀ i, splitSampleWeight R 2 i = 1 :=
  ⟨exampleThreeFoldFin6, isBalancedKFoldPartition_exampleThreeFoldFin6,
    isSplitCollection_exampleThreeFoldFin6, splitSampleWeight_exampleThreeFoldFin6⟩

/-- Existence of a non-degenerate repeated single-split collection ($M = 3$, $K = 1$, $b = 2$
on `Fin 4`) of valid single sample splits. -/
theorem exists_repeatedSingleSplit_splitCollection_witness :
    ∃ R : Fin 3 → Fin 1 → Finset (Fin 4),
      (∀ m, IsSingleSampleSplit 2 (R m)) ∧
        IsSplitCollection 2 R :=
  ⟨exampleSingleSplitFin4, isSingleSampleSplit_exampleSingleSplitFin4,
    isSplitCollection_exampleSingleSplitFin4⟩

/-- For $M = 3$ repeated sample splits at subsample fraction $\pi = 1/2$, the variance-inflation
factor equals $4/3 > 1$. -/
theorem splitVarianceInflation_three_one_half :
    splitVarianceInflation (1 / 2 : ℝ) (3 : ℕ) 1 = 4 / 3 ∧
      1 < splitVarianceInflation (1 / 2 : ℝ) (3 : ℕ) 1 := by
  rw [splitVarianceInflation_coe_one]
  constructor <;> norm_num

/-- Non-degenerate probability witness for `uniformSubsampleMeasure` on `Fin 4` with $b = 2$:
probability measure with one-point inclusion probability $1/2$ and two-point inclusion probability
$1/6$. -/
theorem uniformSubsampleMeasure_fin4_witness :
    IsProbabilityMeasure (uniformSubsampleMeasure (ι := Fin 4) 2) ∧
      (uniformSubsampleMeasure (ι := Fin 4) 2).real {s | (0 : Fin 4) ∈ s.val} = 1 / 2 ∧
      (uniformSubsampleMeasure (ι := Fin 4) 2).real
        {s | (0 : Fin 4) ∈ s.val ∧ (1 : Fin 4) ∈ s.val} = 1 / 6 := by
  refine ⟨isProbabilityMeasure_uniformSubsampleMeasure (by decide), ?_, ?_⟩
  · rw [uniformSubsampleMeasure_real_mem (by decide) (by decide) (0 : Fin 4)]
    norm_num
  · rw [uniformSubsampleMeasure_real_mem_inter (by decide) (by decide)
      (by decide : (0 : Fin 4) ≠ 1)]
    norm_num

end Witnesses

end ProbabilityTheory

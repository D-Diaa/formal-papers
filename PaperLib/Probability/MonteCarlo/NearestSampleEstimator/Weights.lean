module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Nearest-Sample Voronoi Partitions and Integration Weights

Deterministic nearest-sample Voronoi partitions, canonical tie-breaking minimization on `Fin K`,
exact measure integration weights, piecewise-constant nearest-sample interpolants and Bochner
integral identities, quadrature (pseudoexact) and empirical nearest-sample integration weights
(prefixed `csg` for continuous stochastic gradient estimators), and limited-memory eviction
indices for general parametric integrals $J(u) = \int_X j(u, x)\,d\mu(x)$.

## Main declarations

- `PaperLib.ProbabilityTheory.minWeightIdx`, `PaperLib.ProbabilityTheory.minWeightIdx_eq_iff`,
  `PaperLib.ProbabilityTheory.minWeightIdx_le`, `PaperLib.ProbabilityTheory.minWeightIdx_lt_of_lt`:
  canonical minimal-index argmin on `Fin K` (`[NeZero K]`), serving also as the limited-memory
  eviction index for integration weights.
- `PaperLib.ProbabilityTheory.nearestSampleIdx`, `PaperLib.ProbabilityTheory.nearestSampleIdx_def`,
  `PaperLib.ProbabilityTheory.nearestSampleIdx_eq_iff`,
  `PaperLib.ProbabilityTheory.nearestSampleIdx_le`,
  `PaperLib.ProbabilityTheory.nearestSampleIdx_lt_of_lt`,
  `PaperLib.ProbabilityTheory.measurable_nearestSampleIdx`:
  canonical tie-breaking nearest-sample index minimizing $k \mapsto \delta((u, x), (u_k, x_k))$.
- `PaperLib.ProbabilityTheory.voronoiSlice`, `PaperLib.ProbabilityTheory.voronoiSlice_def`,
  `PaperLib.ProbabilityTheory.mem_voronoiSlice_iff`,
  `PaperLib.ProbabilityTheory.pairwise_disjoint_voronoiSlice`,
  `PaperLib.ProbabilityTheory.iUnion_voronoiSlice_eq_univ`,
  `PaperLib.ProbabilityTheory.measurableSet_voronoiSlice`:
  Voronoi slices $M_k^K(u) = \{x \in X : \tau_\delta(u, x; K) = k\}$, partition identities, and
  measurability.
- `PaperLib.ProbabilityTheory.csgExactWeight`, `PaperLib.ProbabilityTheory.csgExactWeight_def`,
  `PaperLib.ProbabilityTheory.csgExactWeight_nonneg`,
  `PaperLib.ProbabilityTheory.sum_csgExactWeight_eq_one`,
  `PaperLib.ProbabilityTheory.csgInterpolant`, `PaperLib.ProbabilityTheory.csgEstimator`,
  `PaperLib.ProbabilityTheory.integrable_csgInterpolant`,
  `PaperLib.ProbabilityTheory.integral_csgInterpolant_eq_csgEstimator`:
  exact measure weights, piecewise-constant nearest-sample interpolant, nearest-sample estimator,
  and Bochner integral representation $\int_X \widehat{j}_K(u, x)\,d\mu(x) = \widehat{J}_K(u)$.
- `PaperLib.ProbabilityTheory.csgQuadratureWeight`, `PaperLib.ProbabilityTheory.csgEmpiricalWeight`,
  `PaperLib.ProbabilityTheory.csgQuadratureWeight_nonneg`,
  `PaperLib.ProbabilityTheory.sum_csgQuadratureWeight_eq_sum`,
  `PaperLib.ProbabilityTheory.sum_csgQuadratureWeight_eq_one`,
  `PaperLib.ProbabilityTheory.csgQuadratureWeight_eq_csgExactWeight_diracSum`,
  `PaperLib.ProbabilityTheory.csgEmpiricalWeight_nonneg`,
  `PaperLib.ProbabilityTheory.sum_csgEmpiricalWeight_eq_one`:
  quadrature (pseudoexact) and empirical nearest-sample weights and their discrete-measure
  representation.
- `PaperLib.ProbabilityTheory.twoAtomProbMeasure`,
  `PaperLib.ProbabilityTheory.csgExactWeight_twoAtomProbMeasure_zero`,
  `PaperLib.ProbabilityTheory.csgExactWeight_twoAtomProbMeasure_one`,
  `PaperLib.ProbabilityTheory.csgEstimator_twoAtomProbMeasure`,
  `PaperLib.ProbabilityTheory.csgExactWeight_twoAtomProbMeasure_collapsed`:
  concrete two-atom evaluation and tie-breaking examples.
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Canonical Minimal-Index Argmin and Limited-Memory Eviction Index -/

section MinIndex

variable {K : ℕ} [NeZero K]

/-- Canonical minimal-index argmin on `Fin K` (`[NeZero K]`): returns the smallest index
$k \in \mathrm{Fin}\,K$ minimizing $\alpha : \mathrm{Fin}\,K \to \mathbb{R}$. Also serves as the
limited-memory eviction index selecting the sample with minimal integration weight. -/
def minWeightIdx (α : Fin K → ℝ) : Fin K :=
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  have hne : (Finset.univ.filter fun j : Fin K ↦ α j ≤ m).Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm.le⟩⟩
  (Finset.univ.filter fun j : Fin K ↦ α j ≤ m).min' hne

/-- Characterization of `minWeightIdx`: an index $k : \mathrm{Fin}\,K$ equals `minWeightIdx α` iff
it minimizes `α` globally and strictly improves on all strictly smaller indices $j < k$. -/
theorem minWeightIdx_eq_iff (α : Fin K → ℝ) (k : Fin K) :
    minWeightIdx α = k ↔
      (∀ j : Fin K, α k ≤ α j) ∧ (∀ j : Fin K, j < k → α k < α j) := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty α
  let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ α j ≤ m
  have hne : S.Nonempty := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty α
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm.le⟩⟩
  change S.min' hne = k ↔ _
  constructor
  · rintro rfl
    have hk_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hk_le_m : α (S.min' hne) ≤ m := (Finset.mem_filter.mp hk_mem).2
    refine ⟨fun j ↦ hk_le_m.trans (Finset.inf'_le α (Finset.mem_univ j)), fun j hj ↦ ?_⟩
    by_contra hnot
    have hj_le_m : α j ≤ m := (not_lt.mp hnot).trans hk_le_m
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_le_m⟩
    exact not_le_of_gt hj (Finset.min'_le S j hj_mem)
  · rintro ⟨hk_min, hk_lt⟩
    have hk0_mem : S.min' hne ∈ S := Finset.min'_mem S hne
    have hk0_le_m : α (S.min' hne) ≤ m := (Finset.mem_filter.mp hk0_mem).2
    have hm_le_k : m ≤ α k := Finset.inf'_le α (Finset.mem_univ k)
    have hk_mem : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, Finset.le_inf' Finset.univ_nonempty α fun j _ ↦ hk_min j⟩
    have hle : S.min' hne ≤ k := Finset.min'_le S k hk_mem
    refine le_antisymm hle ?_
    by_contra hlt
    have hk0_lt : S.min' hne < k := lt_of_not_ge hlt
    have h1 : α k < α (S.min' hne) := hk_lt (S.min' hne) hk0_lt
    have h2 : α (S.min' hne) ≤ α k := hk0_le_m.trans hm_le_k
    exact not_lt_of_ge h2 h1

/-- Global optimality of `minWeightIdx`: `α (minWeightIdx α) ≤ α j` for every `j : Fin K`. -/
theorem minWeightIdx_le (α : Fin K → ℝ) (j : Fin K) :
    α (minWeightIdx α) ≤ α j :=
  ((minWeightIdx_eq_iff α (minWeightIdx α)).mp rfl).1 j

/-- Tie-breaking strictness of `minWeightIdx`: every strictly smaller index `j < minWeightIdx α`
has strictly larger value `α (minWeightIdx α) < α j`. -/
theorem minWeightIdx_lt_of_lt (α : Fin K → ℝ) {j : Fin K} (hj : j < minWeightIdx α) :
    α (minWeightIdx α) < α j :=
  ((minWeightIdx_eq_iff α (minWeightIdx α)).mp rfl).2 j hj

/-- A strict global minimizer `k : Fin K` coincides with `minWeightIdx α`. -/
theorem minWeightIdx_eq_of_strict (α : Fin K → ℝ) {k : Fin K}
    (h : ∀ j : Fin K, j ≠ k → α k < α j) : minWeightIdx α = k := by
  refine (minWeightIdx_eq_iff α k).mpr ⟨fun j ↦ ?_, fun j hj ↦ h j hj.ne⟩
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · exact (h j hjk).le

/-- On a singleton index type `Fin 1`, `minWeightIdx` is always `0`. -/
@[simp, grind =]
theorem minWeightIdx_fin_one (α : Fin 1 → ℝ) : minWeightIdx α = 0 :=
  Fin.eq_zero (minWeightIdx α)

end MinIndex

/-! ### 2. Nearest-Sample Index and Voronoi Slices -/

section Voronoi

variable {U X : Type*}

/-- Canonical tie-breaking nearest-sample index $\tau_\delta(u, x; K) : \mathrm{Fin}\,K$: the
smallest index $k \in \mathrm{Fin}\,K$ minimizing $k \mapsto \delta((u, x), (u_k, x_k))$. -/
def nearestSampleIdx (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) : Fin K :=
  minWeightIdx (fun k : Fin K ↦ δ (u, x) (uSeq k, xSeq k))

lemma nearestSampleIdx_def (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) :
    nearestSampleIdx δ K uSeq xSeq u x =
      minWeightIdx (fun k : Fin K ↦ δ (u, x) (uSeq k, xSeq k)) := by rfl

/-- Exact characterization of `nearestSampleIdx`: `nearestSampleIdx δ K uSeq xSeq u x = k` iff
`k` minimizes `j ↦ δ (u, x) (uSeq j, xSeq j)` and strictly improves on every `j < k`. -/
theorem nearestSampleIdx_eq_iff (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) (k : Fin K) :
    nearestSampleIdx δ K uSeq xSeq u x = k ↔
      (∀ j : Fin K, δ (u, x) (uSeq k, xSeq k) ≤ δ (u, x) (uSeq j, xSeq j)) ∧
        (∀ j : Fin K, j < k → δ (u, x) (uSeq k, xSeq k) < δ (u, x) (uSeq j, xSeq j)) :=
  minWeightIdx_eq_iff (fun j : Fin K ↦ δ (u, x) (uSeq j, xSeq j)) k

/-- Optimality of `nearestSampleIdx`: the selected historical sample achieves minimal cost
`δ (u, x) (uSeq ·, xSeq ·)` among all `j : Fin K`. -/
theorem nearestSampleIdx_le (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) (j : Fin K) :
    δ (u, x) (uSeq (nearestSampleIdx δ K uSeq xSeq u x),
        xSeq (nearestSampleIdx δ K uSeq xSeq u x)) ≤
      δ (u, x) (uSeq j, xSeq j) :=
  minWeightIdx_le (fun l : Fin K ↦ δ (u, x) (uSeq l, xSeq l)) j

/-- Strict tie-breaking property of `nearestSampleIdx`: any strictly smaller index
`j < nearestSampleIdx δ K uSeq xSeq u x` incurs strictly larger cost. -/
theorem nearestSampleIdx_lt_of_lt (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X)
    {j : Fin K} (hj : j < nearestSampleIdx δ K uSeq xSeq u x) :
    δ (u, x) (uSeq (nearestSampleIdx δ K uSeq xSeq u x),
        xSeq (nearestSampleIdx δ K uSeq xSeq u x)) <
      δ (u, x) (uSeq j, xSeq j) :=
  minWeightIdx_lt_of_lt (fun l : Fin K ↦ δ (u, x) (uSeq l, xSeq l)) hj

/-- A strict minimizer $k : \mathrm{Fin}\,K$ of `j ↦ δ (u, x) (uSeq j, xSeq j)` equals
`nearestSampleIdx δ K uSeq xSeq u x`. -/
theorem nearestSampleIdx_eq_of_strict (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) {k : Fin K}
    (h : ∀ j : Fin K, j ≠ k → δ (u, x) (uSeq k, xSeq k) < δ (u, x) (uSeq j, xSeq j)) :
    nearestSampleIdx δ K uSeq xSeq u x = k :=
  minWeightIdx_eq_of_strict (fun l : Fin K ↦ δ (u, x) (uSeq l, xSeq l)) h

@[simp, grind =]
theorem nearestSampleIdx_one (δ : (U × X) → (U × X) → ℝ)
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (x : X) :
    nearestSampleIdx δ 1 uSeq xSeq u x = 0 :=
  Fin.eq_zero (nearestSampleIdx δ 1 uSeq xSeq u x)

/-- The $k$-th Voronoi slice $M_k^K(u) = \{x \in X : \tau_\delta(u, x; K) = k\}$ for a query
parameter $u \in U$. -/
def voronoiSlice (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) : Set X :=
  {x : X | nearestSampleIdx δ K uSeq xSeq u x = k}

lemma voronoiSlice_def (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) :
    voronoiSlice δ K uSeq xSeq u k = {x : X | nearestSampleIdx δ K uSeq xSeq u x = k} := by rfl

@[simp, grind =]
theorem mem_voronoiSlice_iff (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) (x : X) :
    x ∈ voronoiSlice δ K uSeq xSeq u k ↔ nearestSampleIdx δ K uSeq xSeq u x = k :=
  Iff.rfl

/-- Distinct Voronoi slices are pairwise disjoint. -/
theorem pairwise_disjoint_voronoiSlice (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) :
    Pairwise (fun k₁ k₂ ↦
      Disjoint (voronoiSlice δ K uSeq xSeq u k₁) (voronoiSlice δ K uSeq xSeq u k₂)) := by
  intro k₁ k₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rw [mem_voronoiSlice_iff] at hx₁ hx₂
  exact hx₁.symm.trans hx₂

/-- The Voronoi slices cover the entire domain `X`. -/
theorem iUnion_voronoiSlice_eq_univ (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) :
    ⋃ k : Fin K, voronoiSlice δ K uSeq xSeq u k = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_voronoiSlice_iff, Set.mem_univ, iff_true]
  exact ⟨nearestSampleIdx δ K uSeq xSeq u x, rfl⟩

/-- Every Voronoi slice `voronoiSlice δ K uSeq xSeq u k` is measurable whenever
`x ↦ δ (u, x) (uSeq j, xSeq j)` is measurable for all `j : Fin K`. -/
theorem measurableSet_voronoiSlice [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ)
    [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U)
    (hδ : ∀ j : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq j, xSeq j))) (k : Fin K) :
    MeasurableSet (voronoiSlice δ K uSeq xSeq u k) := by
  have heq : voronoiSlice δ K uSeq xSeq u k =
      (⋂ j : Fin K, {x : X | δ (u, x) (uSeq k, xSeq k) ≤ δ (u, x) (uSeq j, xSeq j)}) ∩
        (⋂ j : Fin K, ⋂ (_ : j < k),
          {x : X | δ (u, x) (uSeq k, xSeq k) < δ (u, x) (uSeq j, xSeq j)}) := by
    ext x
    simp only [mem_voronoiSlice_iff, nearestSampleIdx_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [heq]
  refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ measurableSet_le (hδ k) (hδ j)) ?_
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hδ k) (hδ j)

/-- The canonical nearest-sample index `x ↦ nearestSampleIdx δ K uSeq xSeq u x` is measurable
whenever `x ↦ δ (u, x) (uSeq j, xSeq j)` is measurable for all `j : Fin K`. -/
theorem measurable_nearestSampleIdx [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ)
    [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U)
    (hδ : ∀ j : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq j, xSeq j))) :
    Measurable (fun x ↦ nearestSampleIdx δ K uSeq xSeq u x) := by
  refine measurable_to_countable' fun k ↦ ?_
  simpa [Set.preimage, voronoiSlice_def] using measurableSet_voronoiSlice δ K uSeq xSeq u hδ k

end Voronoi

/-! ### 3. Exact Nearest-Sample Weights, Interpolant, and Bochner Integral Identity -/

section ExactWeights

variable {U X E : Type*}

/-- Exact nearest-sample integration weight
$\alpha_k^{\mathrm{exact}}(u; K, \mu) = \mu_{\mathbb{R}}(M_k^K(u))$ given by the real-valued
measure of the $k$-th Voronoi slice. -/
def csgExactWeight [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) (u : U) (k : Fin K) : ℝ :=
  μ.real (voronoiSlice δ K uSeq xSeq u k)

lemma csgExactWeight_def [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) (u : U) (k : Fin K) :
    csgExactWeight δ K uSeq xSeq μ u k = μ.real (voronoiSlice δ K uSeq xSeq u k) := by rfl

/-- Exact nearest-sample integration weights are always nonnegative. -/
theorem csgExactWeight_nonneg [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) (u : U) (k : Fin K) :
    0 ≤ csgExactWeight δ K uSeq xSeq μ u k := by
  rw [csgExactWeight_def]
  exact measureReal_nonneg

/-- For a finite measure `μ` and measurable Voronoi slices, the exact nearest-sample weights sum
to `μ.real Set.univ`. -/
theorem sum_csgExactWeight_eq_measureReal_univ [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ)
    (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) [IsFiniteMeasure μ]
    (u : U) (hδ : ∀ j : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq j, xSeq j))) :
    ∑ k : Fin K, csgExactWeight δ K uSeq xSeq μ u k = μ.real Set.univ := by
  simp_rw [csgExactWeight_def]
  rw [← measureReal_iUnion_fintype (pairwise_disjoint_voronoiSlice δ K uSeq xSeq u)
    (measurableSet_voronoiSlice δ K uSeq xSeq u hδ),
    iUnion_voronoiSlice_eq_univ]

/-- For a probability measure `μ` and measurable Voronoi slices, the exact nearest-sample weights
sum to `1`. -/
theorem sum_csgExactWeight_eq_one [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ)
    (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) [IsProbabilityMeasure μ]
    (u : U) (hδ : ∀ j : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq j, xSeq j))) :
    ∑ k : Fin K, csgExactWeight δ K uSeq xSeq μ u k = 1 := by
  rw [sum_csgExactWeight_eq_measureReal_univ δ K uSeq xSeq μ u hδ, probReal_univ]

/-- Under a probability measure `μ`, every exact nearest-sample weight is at most `1`. -/
theorem csgExactWeight_le_one [MeasurableSpace X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) [IsProbabilityMeasure μ] (u : U) (k : Fin K) :
    csgExactWeight δ K uSeq xSeq μ u k ≤ 1 := by
  rw [csgExactWeight_def, ← probReal_univ (μ := μ)]
  exact measureReal_mono (Set.subset_univ _)

/-- Piecewise-constant nearest-sample interpolant $\widehat{j}_K(u, x)$ returning the value of $j$
at the canonical nearest sample $(u_{\tau}, x_{\tau})$. -/
def csgInterpolant (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (j : U → X → E) (u : U) (x : X) : E :=
  j (uSeq (nearestSampleIdx δ K uSeq xSeq u x)) (xSeq (nearestSampleIdx δ K uSeq xSeq u x))

lemma csgInterpolant_def (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (j : U → X → E) (u : U) (x : X) :
    csgInterpolant δ K uSeq xSeq j u x =
      j (uSeq (nearestSampleIdx δ K uSeq xSeq u x))
        (xSeq (nearestSampleIdx δ K uSeq xSeq u x)) := by rfl

/-- Decomposition of `csgInterpolant` as a finite sum of constant indicators on the Voronoi
slices. -/
theorem csgInterpolant_eq_sum_indicator [AddCommMonoid E] (δ : (U × X) → (U × X) → ℝ)
    (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) (j : U → X → E) (u : U) (x : X) :
    csgInterpolant δ K uSeq xSeq j u x =
      ∑ k : Fin K, (voronoiSlice δ K uSeq xSeq u k).indicator (fun _ ↦ j (uSeq k) (xSeq k)) x := by
  rw [csgInterpolant_def, Finset.sum_eq_single (nearestSampleIdx δ K uSeq xSeq u x)]
  · rw [Set.indicator_of_mem ((mem_voronoiSlice_iff δ K uSeq xSeq u _ x).mpr rfl)]
  · intro k _ hk
    rw [Set.indicator_of_notMem]
    simpa [mem_voronoiSlice_iff] using hk.symm
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Exact nearest-sample estimator
$\widehat{J}_K(u) = \sum_{k < K} \alpha_k^{\mathrm{exact}}(u; K, \mu) \cdot j(u_k, x_k)$. -/
def csgEstimator [MeasurableSpace X] [SMul ℝ E] [AddCommMonoid E]
    (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X)
    (μ : Measure X) (j : U → X → E) (u : U) : E :=
  ∑ k : Fin K, csgExactWeight δ K uSeq xSeq μ u k • j (uSeq k) (xSeq k)

lemma csgEstimator_def [MeasurableSpace X] [SMul ℝ E] [AddCommMonoid E]
    (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X)
    (μ : Measure X) (j : U → X → E) (u : U) :
    csgEstimator δ K uSeq xSeq μ j u =
      ∑ k : Fin K, csgExactWeight δ K uSeq xSeq μ u k • j (uSeq k) (xSeq k) := by rfl

private lemma integrable_indicator_voronoiSlice [MeasurableSpace X]
    [NormedAddCommGroup E] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) [IsFiniteMeasure μ] (j : U → X → E)
    (u : U) (hδ : ∀ k : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq k, xSeq k))) (k : Fin K) :
    Integrable (fun x ↦ (voronoiSlice δ K uSeq xSeq u k).indicator
      (fun _ ↦ j (uSeq k) (xSeq k)) x) μ := by
  rw [integrable_indicator_iff (measurableSet_voronoiSlice δ K uSeq xSeq u hδ k)]
  exact integrableOn_const (hs := (measure_lt_top μ _).ne)

/-- For a finite measure `μ` and measurable Voronoi slices, the piecewise-constant nearest-sample
interpolant `csgInterpolant δ K uSeq xSeq j u` is Bochner `μ`-integrable. -/
theorem integrable_csgInterpolant [MeasurableSpace X] [NormedAddCommGroup E]
    (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X)
    (μ : Measure X) [IsFiniteMeasure μ] (j : U → X → E) (u : U)
    (hδ : ∀ k : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq k, xSeq k))) :
    Integrable (csgInterpolant δ K uSeq xSeq j u) μ := by
  have hfun : csgInterpolant δ K uSeq xSeq j u = fun x ↦
      ∑ k : Fin K, (voronoiSlice δ K uSeq xSeq u k).indicator (fun _ ↦ j (uSeq k) (xSeq k)) x :=
    funext (csgInterpolant_eq_sum_indicator δ K uSeq xSeq j u)
  rw [hfun]
  exact integrable_finsetSum Finset.univ fun k _ ↦
    integrable_indicator_voronoiSlice δ K uSeq xSeq μ j u hδ k

/-- Bochner integral identity: for a finite measure `μ`, complete real normed space `E`, and
measurable Voronoi slices,
`∫ x, csgInterpolant δ K uSeq xSeq j u x ∂μ = csgEstimator δ K uSeq xSeq μ j u`. -/
theorem integral_csgInterpolant_eq_csgEstimator [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (μ : Measure X) [IsFiniteMeasure μ] (j : U → X → E)
    (u : U) (hδ : ∀ k : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq k, xSeq k))) :
    ∫ x, csgInterpolant δ K uSeq xSeq j u x ∂μ = csgEstimator δ K uSeq xSeq μ j u := by
  simp_rw [csgInterpolant_eq_sum_indicator δ K uSeq xSeq j u]
  rw [integral_finsetSum Finset.univ fun k _ ↦
    integrable_indicator_voronoiSlice δ K uSeq xSeq μ j u hδ k, csgEstimator_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const _ (measurableSet_voronoiSlice δ K uSeq xSeq u hδ k),
    csgExactWeight_def]

end ExactWeights

/-! ### 4. Quadrature (Pseudoexact) and Empirical Nearest-Sample Weights -/

section QuadratureWeights

variable {U X E : Type*}

/-- Quadrature (pseudoexact) nearest-sample integration weight obtained by summing node weights
$w_t$ over quadrature nodes `pts t` assigned to Voronoi slice `k`. -/
def csgQuadratureWeight (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ)
    (u : U) (k : Fin K) : ℝ :=
  ∑ t : Fin T, if nearestSampleIdx δ K uSeq xSeq u (pts t) = k then w t else 0

lemma csgQuadratureWeight_def (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ)
    (u : U) (k : Fin K) :
    csgQuadratureWeight δ K uSeq xSeq pts w u k =
      ∑ t : Fin T, if nearestSampleIdx δ K uSeq xSeq u (pts t) = k then w t else 0 := by rfl

/-- Quadrature nearest-sample weights are nonnegative when all node weights `w t` are
nonnegative. -/
theorem csgQuadratureWeight_nonneg (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ)
    (hw : ∀ t : Fin T, 0 ≤ w t) (u : U) (k : Fin K) :
    0 ≤ csgQuadratureWeight δ K uSeq xSeq pts w u k := by
  rw [csgQuadratureWeight_def]
  exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hw t; exact le_rfl]

/-- Total mass conservation for quadrature nearest-sample weights: summing over `k : Fin K`
recovers `∑ t : Fin T, w t`. -/
theorem sum_csgQuadratureWeight_eq_sum (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ) (u : U) :
    ∑ k : Fin K, csgQuadratureWeight δ K uSeq xSeq pts w u k = ∑ t : Fin T, w t := by
  simp_rw [csgQuadratureWeight_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- If the quadrature node weights sum to `1`, then the quadrature nearest-sample weights sum to
`1`. -/
theorem sum_csgQuadratureWeight_eq_one (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ)
    (hw : ∑ t : Fin T, w t = 1) (u : U) :
    ∑ k : Fin K, csgQuadratureWeight δ K uSeq xSeq pts w u k = 1 :=
  (sum_csgQuadratureWeight_eq_sum δ K uSeq xSeq pts w u).trans hw

/-- Discrete measure representation: for nonnegative weights `w` on a measurable space with
measurable singletons, `csgQuadratureWeight` coincides with `csgExactWeight` for the weighted
Dirac sum `∑ t : Fin T, ENNReal.ofReal (w t) • Measure.dirac (pts t)`. -/
theorem csgQuadratureWeight_eq_csgExactWeight_diracSum [MeasurableSpace X]
    [MeasurableSingletonClass X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ)
    (hw : ∀ t : Fin T, 0 ≤ w t) (u : U) (k : Fin K) :
    csgQuadratureWeight δ K uSeq xSeq pts w u k =
      csgExactWeight δ K uSeq xSeq
        (∑ t : Fin T, ENNReal.ofReal (w t) • Measure.dirac (pts t)) u k := by
  rw [csgQuadratureWeight_def, csgExactWeight_def, measureReal_def, sum_apply]
  have hfin : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      (ENNReal.ofReal (w t) • Measure.dirac (pts t)) (voronoiSlice δ K uSeq xSeq u k) ≠ ⊤ := by
    intro t _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw t),
    ← measureReal_def, Measure.dirac_real_apply]
  split_ifs with h
  · rw [Set.indicator_of_mem ((mem_voronoiSlice_iff _ _ _ _ _ _ _).mpr h), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem ((mem_voronoiSlice_iff _ _ _ _ _ _ _).not.mpr h), mul_zero]

/-- Discrete measure representation without `[MeasurableSingletonClass X]`, assuming the Voronoi
slices are measurable. -/
theorem csgQuadratureWeight_eq_csgExactWeight_diracSum_of_measurable [MeasurableSpace X]
    (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X) {T : ℕ}
    (pts : Fin T → X) (w : Fin T → ℝ) (hw : ∀ t : Fin T, 0 ≤ w t) (u : U)
    (hδ : ∀ j : Fin K, Measurable (fun x ↦ δ (u, x) (uSeq j, xSeq j))) (k : Fin K) :
    csgQuadratureWeight δ K uSeq xSeq pts w u k =
      csgExactWeight δ K uSeq xSeq
        (∑ t : Fin T, ENNReal.ofReal (w t) • Measure.dirac (pts t)) u k := by
  rw [csgQuadratureWeight_def, csgExactWeight_def, measureReal_def, sum_apply]
  have hfin : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      (ENNReal.ofReal (w t) • Measure.dirac (pts t)) (voronoiSlice δ K uSeq xSeq u k) ≠ ⊤ := by
    intro t _
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.toReal_sum hfin]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hs : MeasurableSet (voronoiSlice δ K uSeq xSeq u k) :=
    measurableSet_voronoiSlice δ K uSeq xSeq u hδ k
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw t),
    Measure.dirac_apply' _ hs]
  split_ifs with h
  · rw [Set.indicator_of_mem ((mem_voronoiSlice_iff _ _ _ _ _ _ _).mpr h), Pi.one_apply,
      ENNReal.toReal_one, mul_one]
  · rw [Set.indicator_of_notMem ((mem_voronoiSlice_iff _ _ _ _ _ _ _).not.mpr h),
      ENNReal.toReal_zero, mul_zero]

/-- Quadrature estimator identity: weighting historical evaluations `j (uSeq k) (xSeq k)` by
`csgQuadratureWeight` equals the quadrature sum of the nearest-sample interpolant `csgInterpolant`
at `pts t`. -/
theorem sum_csgQuadratureWeight_smul_eq_sum [AddCommMonoid E] [Module ℝ E]
    (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K] (uSeq : ℕ → U) (xSeq : ℕ → X)
    {T : ℕ} (pts : Fin T → X) (w : Fin T → ℝ) (j : U → X → E) (u : U) :
    ∑ k : Fin K, csgQuadratureWeight δ K uSeq xSeq pts w u k • j (uSeq k) (xSeq k) =
      ∑ t : Fin T, w t • csgInterpolant δ K uSeq xSeq j u (pts t) := by
  simp_rw [csgQuadratureWeight_def, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hite : ∀ k : Fin K,
      (if nearestSampleIdx δ K uSeq xSeq u (pts t) = k then w t else 0) •
          j (uSeq k) (xSeq k) =
        if nearestSampleIdx δ K uSeq xSeq u (pts t) = k then
          w t • j (uSeq k) (xSeq k) else 0 := by
    intro k
    split_ifs <;> simp
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true, csgInterpolant_def]

/-- Empirical nearest-sample integration weight obtained from the uniform empirical measure
$K^{-1} \sum_{t < K} \delta_{x_t}$ on the stored sample nodes. -/
def csgEmpiricalWeight (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) : ℝ :=
  csgQuadratureWeight δ K uSeq xSeq (fun t : Fin K ↦ xSeq t) (fun _ ↦ (K : ℝ)⁻¹) u k

lemma csgEmpiricalWeight_def (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) :
    csgEmpiricalWeight δ K uSeq xSeq u k =
      csgQuadratureWeight δ K uSeq xSeq (fun t : Fin K ↦ xSeq t) (fun _ ↦ (K : ℝ)⁻¹) u k := by rfl

/-- Empirical nearest-sample integration weights are always nonnegative. -/
theorem csgEmpiricalWeight_nonneg (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) :
    0 ≤ csgEmpiricalWeight δ K uSeq xSeq u k :=
  csgQuadratureWeight_nonneg δ K uSeq xSeq _ _ (fun _ ↦ by positivity) u k

/-- Empirical nearest-sample integration weights sum to `1`. -/
theorem sum_csgEmpiricalWeight_eq_one (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) :
    ∑ k : Fin K, csgEmpiricalWeight δ K uSeq xSeq u k = 1 := by
  simp_rw [csgEmpiricalWeight_def]
  refine sum_csgQuadratureWeight_eq_one δ K uSeq xSeq _ _ ?_ u
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp [hK]

/-- Empirical nearest-sample integration weights coincide with `csgExactWeight` for the empirical
probability measure `(K : ℝ)⁻¹` weighted over `xSeq`. -/
theorem csgEmpiricalWeight_eq_csgExactWeight_diracSum [MeasurableSpace X]
    [MeasurableSingletonClass X] (δ : (U × X) → (U × X) → ℝ) (K : ℕ) [NeZero K]
    (uSeq : ℕ → U) (xSeq : ℕ → X) (u : U) (k : Fin K) :
    csgEmpiricalWeight δ K uSeq xSeq u k =
      csgExactWeight δ K uSeq xSeq
        (∑ t : Fin K, ENNReal.ofReal ((K : ℝ)⁻¹) • Measure.dirac (xSeq t)) u k :=
  csgQuadratureWeight_eq_csgExactWeight_diracSum δ K uSeq xSeq _ _
    (fun _ ↦ by positivity) u k

end QuadratureWeights

/-! ### 5. Concrete Two-Atom Weight and Tie-Breaking Examples -/

section TwoAtomExamples

/-- Symmetric two-atom probability measure $\tfrac{1}{2}\delta_0 + \tfrac{1}{2}\delta_2$ on `ℝ`. -/
def twoAtomProbMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

lemma twoAtomProbMeasure_def :
    twoAtomProbMeasure = (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2 :=
  by rfl

/-- `twoAtomProbMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_twoAtomProbMeasure : IsProbabilityMeasure twoAtomProbMeasure where
  measure_univ := by
    rw [twoAtomProbMeasure_def, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, measure_univ, measure_univ]
    simp [ENNReal.inv_two_add_inv_two]

@[simp]
lemma twoAtomProbMeasure_apply (s : Set ℝ) :
    twoAtomProbMeasure s =
      (1 / 2 : ℝ≥0∞) * s.indicator 1 0 + (1 / 2 : ℝ≥0∞) * s.indicator 1 2 := by
  rw [twoAtomProbMeasure_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply, Measure.dirac_apply]

/-- Exact evaluation of `csgExactWeight` at index `0` for `twoAtomProbMeasure` with distinct sample
atoms `x₀ = 0`, `x₁ = 2`. -/
theorem csgExactWeight_twoAtomProbMeasure_zero :
    csgExactWeight (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) twoAtomProbMeasure 0 0 = 1 / 2 := by
  rw [csgExactWeight_def, measureReal_def, twoAtomProbMeasure_apply]
  have h0 : (0 : ℝ) ∈ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) 0 0 := by
    rw [mem_voronoiSlice_iff]
    refine nearestSampleIdx_eq_of_strict _ _ _ _ _ _ fun j hj ↦ ?_
    fin_cases j
    · exact False.elim (hj rfl)
    · norm_num [Prod.dist_eq]
  have h2 : (2 : ℝ) ∉ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) 0 0 := by
    rw [mem_voronoiSlice_iff, nearestSampleIdx_eq_iff]
    rintro ⟨hmin, _⟩
    have hle := hmin 1
    norm_num [Prod.dist_eq] at hle
  rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h2]
  norm_num

/-- Exact evaluation of `csgExactWeight` at index `1` for `twoAtomProbMeasure` with distinct sample
atoms `x₀ = 0`, `x₁ = 2`. -/
theorem csgExactWeight_twoAtomProbMeasure_one :
    csgExactWeight (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) twoAtomProbMeasure 0 1 = 1 / 2 := by
  rw [csgExactWeight_def, measureReal_def, twoAtomProbMeasure_apply]
  have h0 : (0 : ℝ) ∉ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) 0 1 := by
    rw [mem_voronoiSlice_iff, nearestSampleIdx_eq_iff]
    rintro ⟨hmin, _⟩
    have hle := hmin 0
    norm_num [Prod.dist_eq] at hle
  have h2 : (2 : ℝ) ∈ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) 0 1 := by
    rw [mem_voronoiSlice_iff]
    refine nearestSampleIdx_eq_of_strict _ _ _ _ _ _ fun j hj ↦ ?_
    fin_cases j
    · norm_num [Prod.dist_eq]
    · exact False.elim (hj rfl)
  rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h2]
  norm_num

/-- Exact value of the nearest-sample estimator on `twoAtomProbMeasure` for $j(u, x) = x$ with
distinct sample atoms `0` and `2`, matching $\int x\,\mathrm{d}\mu_2(x) = 1$. -/
theorem csgEstimator_twoAtomProbMeasure :
    csgEstimator (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) 2 (fun _ ↦ (0 : ℝ))
      (fun k ↦ if k = 0 then (0 : ℝ) else 2) twoAtomProbMeasure (fun _ x ↦ x) 0 = 1 := by
  rw [csgEstimator_def, Fin.sum_univ_two, csgExactWeight_twoAtomProbMeasure_zero,
    csgExactWeight_twoAtomProbMeasure_one]
  norm_num

/-- Under collapsed sample points `xSeq ≡ 0`, canonical tie-breaking assigns all mass to index
`0`, yielding weight `1` at index `0` and `0` at positive indices. -/
theorem csgExactWeight_twoAtomProbMeasure_collapsed (K : ℕ) [NeZero K] (k : Fin K) :
    csgExactWeight (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) K (fun _ ↦ (0 : ℝ))
      (fun _ ↦ (0 : ℝ)) twoAtomProbMeasure 0 k = if k = 0 then 1 else 0 := by
  have hall : ∀ x : ℝ, nearestSampleIdx (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) K
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 x = 0 := fun x ↦ by
    rw [nearestSampleIdx_eq_iff]
    refine ⟨fun _ ↦ le_rfl, fun j hj ↦ False.elim (Fin.not_lt_zero j hj)⟩
  rw [csgExactWeight_def, measureReal_def, twoAtomProbMeasure_apply]
  split_ifs with hk
  · have hmem : ∀ x : ℝ, x ∈ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) K
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 k := fun x ↦ by
      rw [mem_voronoiSlice_iff, hall x, hk]
    rw [Set.indicator_of_mem (hmem 0), Set.indicator_of_mem (hmem 2)]
    simp [ENNReal.inv_two_add_inv_two]
  · have hnot : ∀ x : ℝ, x ∉ voronoiSlice (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) K
        (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 k := fun x ↦ by
      rw [mem_voronoiSlice_iff, hall x]
      exact Ne.symm hk
    rw [Set.indicator_of_notMem (hnot 0), Set.indicator_of_notMem (hnot 2)]
    norm_num

end TwoAtomExamples

end PaperLib.ProbabilityTheory

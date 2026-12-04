module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.MeasureTheory.Integral.GelfandIntegral
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian

/-!
# Walters' Weak-Star Metrization and Jenkinson's Unique-Maximizer Theorem

This module develops two foundational theorems in ergodic optimization on compact metric Borel
spaces:

1. **Walters' weak-star metrization and separating unit-norm sequence**:
   `Dynamics.weakStarSeqDist` and `Dynamics.exists_seq_norm_eq_one_separating_probabilityMeasure`
   construct a unit-norm sequence `γ : ℕ → C(X, ℝ)` separating Borel probability measures and
   inducing a complete metric `weakStarSeqDist γ` generating the weak-star topology on
   `MeasureTheory.ProbabilityMeasure X`.
2. **Jenkinson's unique-maximizer theorem**:
   `Dynamics.exists_continuousMap_unique_maximizer_of_ergodic` and
   `Dynamics.exists_continuousMap_maximizing_set_eq_singleton_of_ergodic` prove that every ergodic
   invariant Borel probability measure $\mu$ of a continuous self-map $T : X \to X$ on a compact
   metric Borel space is uniquely maximized over all $T$-invariant Borel probability measures by
   some continuous observable $h \in C(X, \mathbb{R})$.
3. **`[Nontrivial]` witnesses**: positive and sharpness witnesses on `Bool` under `id`.

## Main declarations

* `Dynamics.weakStarSeqDist`: weighted $\ell^1$ discrepancy between probability measures along a
  sequence in $C(X, \mathbb{R})$.
* `Dynamics.exists_seq_norm_eq_one_separating_probabilityMeasure`: Walters' weak-star metrization
  and unit-norm separating sequence on `MeasureTheory.ProbabilityMeasure X`.
* `Dynamics.exists_continuousMap_unique_maximizer_of_ergodic`: Jenkinson's theorem that every
  ergodic Borel probability measure is the strict unique maximizer of a continuous observable.
* `Dynamics.exists_continuousMap_maximizing_set_eq_singleton_of_ergodic`: maximizing-set singleton
  formulation of Jenkinson's theorem.
* `Dynamics.exists_nontrivial_ergodic_unique_maximizer_bool`,
  `Dynamics.exists_nontrivial_nonergodic_not_uniquely_maximized_bool`: `[Nontrivial]` positive and
  ergodicity-sharpness witnesses on `Bool`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Dynamics

/-! ### Walters' weak-star metrization on compact metric spaces -/

section WeakStarMetric

/-- Weighted $\ell^1$ discrepancy between two Borel probability measures along a sequence
$\gamma : \mathbb{N} \to C(X, \mathbb{R})$:
$\varrho_\gamma(\mu_1, \mu_2) = \sum_{i=0}^\infty 2^{-(i+1)}
\bigl|\int \gamma_i\,\mathrm{d}\mu_1 - \int \gamma_i\,\mathrm{d}\mu_2\bigr|$. -/
noncomputable def weakStarSeqDist {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ : ℕ → C(X, ℝ)) (μ₁ μ₂ : ProbabilityMeasure X) : ℝ :=
  ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
    |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)|

/-- Definitional equality for `Dynamics.weakStarSeqDist`. -/
lemma weakStarSeqDist_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ : ℕ → C(X, ℝ)) (μ₁ μ₂ : ProbabilityMeasure X) :
    weakStarSeqDist γ μ₁ μ₂ = ∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + 1) *
      |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)| :=
  rfl

/-- Every term of `weakStarSeqDist γ μ₁ μ₂` is nonnegative, so `weakStarSeqDist γ μ₁ μ₂ ≥ 0`. -/
lemma weakStarSeqDist_nonneg {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ : ℕ → C(X, ℝ)) (μ₁ μ₂ : ProbabilityMeasure X) : 0 ≤ weakStarSeqDist γ μ₁ μ₂ :=
  tsum_nonneg fun _ ↦ by positivity

/-- `Dynamics.weakStarSeqDist` vanishes on the diagonal. -/
@[simp, grind =]
lemma weakStarSeqDist_self {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ : ℕ → C(X, ℝ)) (μ : ProbabilityMeasure X) : weakStarSeqDist γ μ μ = 0 := by
  simp [weakStarSeqDist]

/-- `Dynamics.weakStarSeqDist` is symmetric in its two measure arguments. -/
lemma weakStarSeqDist_comm {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (γ : ℕ → C(X, ℝ)) (μ₁ μ₂ : ProbabilityMeasure X) :
    weakStarSeqDist γ μ₁ μ₂ = weakStarSeqDist γ μ₂ μ₁ := by
  simp only [weakStarSeqDist, abs_sub_comm]

private lemma integrable_continuousMap_prob {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    Integrable f (μ : Measure X) :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma abs_integral_continuousMap_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ₁ μ₂ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    |∫ x, f x ∂(μ₁ : Measure X) - ∫ x, f x ∂(μ₂ : Measure X)| ≤ 2 * ‖f‖ := by
  have hbound : ∀ (ν : ProbabilityMeasure X), |∫ x, f x ∂(ν : Measure X)| ≤ ‖f‖ := fun ν ↦ by
    calc |∫ x, f x ∂(ν : Measure X)|
        ≤ ∫ x, |f x| ∂(ν : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _x, ‖f‖ ∂(ν : Measure X) :=
          integral_mono (integrable_continuousMap_prob ν f).abs (integrable_const ‖f‖)
            fun x ↦ ContinuousMap.norm_coe_le_norm f x
      _ = ‖f‖ := by simp
  calc |∫ x, f x ∂(μ₁ : Measure X) - ∫ x, f x ∂(μ₂ : Measure X)|
      ≤ |∫ x, f x ∂(μ₁ : Measure X)| + |∫ x, f x ∂(μ₂ : Measure X)| := abs_sub _ _
    _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbound μ₁) (hbound μ₂)
    _ = 2 * ‖f‖ := by ring

private lemma summable_weakStarSeqDist_term {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    (μ₁ μ₂ : ProbabilityMeasure X) :
    Summable fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1) *
      |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)| := by
  refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    (summable_geometric_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num))
  calc (2 : ℝ)⁻¹ ^ (i + 1) * |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)|
      ≤ (2 : ℝ)⁻¹ ^ (i + 1) * (2 * ‖γ i‖) := by
        gcongr
        exact abs_integral_continuousMap_sub_le μ₁ μ₂ (γ i)
    _ ≤ (2 : ℝ)⁻¹ ^ (i + 1) * 2 := by
        gcongr
        linarith [hγ i]
    _ = (2 : ℝ)⁻¹ ^ i := by
        rw [pow_succ']
        ring

/-- `Dynamics.weakStarSeqDist` satisfies the triangle inequality whenever the sequence is uniformly
bounded in supremum norm by `1`. -/
lemma weakStarSeqDist_triangle {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1)
    (μ₁ μ₂ μ₃ : ProbabilityMeasure X) :
    weakStarSeqDist γ μ₁ μ₃ ≤ weakStarSeqDist γ μ₁ μ₂ + weakStarSeqDist γ μ₂ μ₃ := by
  have h12 := summable_weakStarSeqDist_term hγ μ₁ μ₂
  have h23 := summable_weakStarSeqDist_term hγ μ₂ μ₃
  have h13 := summable_weakStarSeqDist_term hγ μ₁ μ₃
  rw [weakStarSeqDist, weakStarSeqDist, weakStarSeqDist, ← h12.tsum_add h23]
  refine h13.tsum_le_tsum (fun i ↦ ?_) (h12.add h23)
  rw [← mul_add]
  gcongr
  exact abs_sub_le _ _ _

private lemma continuous_weakStarSeqDist {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {γ : ℕ → C(X, ℝ)} (hγ : ∀ i, ‖γ i‖ ≤ 1) :
    Continuous fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      weakStarSeqDist γ p.1 p.2 := by
  refine continuous_tsum (fun i ↦ ?_)
    (summable_geometric_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num))
    fun i p ↦ ?_
  · have hcont : ∀ k : ProbabilityMeasure X × ProbabilityMeasure X → ProbabilityMeasure X,
        Continuous k → Continuous fun p ↦ ∫ x, γ i x ∂(k p : Measure X) := by
      intro k hk
      let g : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ (γ i)
      have hg : ∀ p : ProbabilityMeasure X × ProbabilityMeasure X,
          ∫ x, γ i x ∂(k p : Measure X) = ∫ x, g x ∂(k p : Measure X) := fun _ ↦ rfl
      simp_rw [hg]
      exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp hk
    exact continuous_const.mul ((continuous_abs.comp ((hcont Prod.fst continuous_fst).sub
      (hcont Prod.snd continuous_snd))))
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (2 : ℝ)⁻¹ ^ (i + 1) *
          |∫ x, γ i x ∂(p.1 : Measure X) - ∫ x, γ i x ∂(p.2 : Measure X)|
        ≤ (2 : ℝ)⁻¹ ^ (i + 1) * (2 * ‖γ i‖) := by
          gcongr
          exact abs_integral_continuousMap_sub_le p.1 p.2 (γ i)
      _ ≤ (2 : ℝ)⁻¹ ^ (i + 1) * 2 := by
          gcongr
          linarith [hγ i]
      _ = (2 : ℝ)⁻¹ ^ i := by
          rw [pow_succ']
          ring

private lemma probabilityMeasure_eq_of_forall_continuousMap_integral_eq {X : Type*}
    [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X]
    [BorelSpace X] {μ₁ μ₂ : ProbabilityMeasure X}
    (h : ∀ f : C(X, ℝ), ∫ x, f x ∂(μ₁ : Measure X) = ∫ x, f x ∂(μ₂ : Measure X)) :
    μ₁ = μ₂ := by
  have h1 : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₁) := tendsto_const_nhds
  have h2 : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have heq : ∫ x, f x ∂(μ₁ : Measure X) = ∫ x, f x ∂(μ₂ : Measure X) := h f.toContinuousMap
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- **Walters' weak-star metrization and separating unit-norm sequence**: on a nonempty compact
metric Borel space `X`, there exists a sequence `γ : ℕ → C(X, ℝ)` of unit-norm continuous
observables (`‖γ i‖ = 1` for all `i`) that separates Borel probability measures on `X` and
induces a metric `weakStarSeqDist γ` generating the weak-star topology on
`MeasureTheory.ProbabilityMeasure X`. -/
theorem exists_seq_norm_eq_one_separating_probabilityMeasure
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] :
    ∃ γ : ℕ → C(X, ℝ), (∀ i, ‖γ i‖ = 1) ∧
      (∀ μ₁ μ₂ : ProbabilityMeasure X,
        μ₁ = μ₂ ↔ ∀ i, ∫ x, γ i x ∂(μ₁ : Measure X) = ∫ x, γ i x ∂(μ₂ : Measure X)) ∧
      (∀ μ₁ μ₂ : ProbabilityMeasure X, 0 ≤ weakStarSeqDist γ μ₁ μ₂) ∧
      (∀ μ₁ μ₂ : ProbabilityMeasure X, weakStarSeqDist γ μ₁ μ₂ = 0 ↔ μ₁ = μ₂) ∧
      (∀ μ₁ μ₂ : ProbabilityMeasure X,
        weakStarSeqDist γ μ₁ μ₂ = weakStarSeqDist γ μ₂ μ₁) ∧
      (∀ μ₁ μ₂ μ₃ : ProbabilityMeasure X,
        weakStarSeqDist γ μ₁ μ₃ ≤ weakStarSeqDist γ μ₁ μ₂ + weakStarSeqDist γ μ₂ μ₃) ∧
      (∀ (l : Filter (ProbabilityMeasure X)) (μ : ProbabilityMeasure X),
        Tendsto id l (𝓝 μ) ↔ Tendsto (fun ν ↦ weakStarSeqDist γ ν μ) l (𝓝 0)) := by
  classical
  let φ : ℕ → C(X, ℝ) := denseSeq C(X, ℝ)
  have hφ_dense : DenseRange φ := denseRange_denseSeq C(X, ℝ)
  let γ : ℕ → C(X, ℝ) := fun i ↦ if φ i = 0 then (1 : C(X, ℝ)) else (‖φ i‖)⁻¹ • φ i
  have hγ_norm : ∀ i, ‖γ i‖ = 1 := fun i ↦ by
    dsimp only [γ]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hγ_le : ∀ i, ‖γ i‖ ≤ 1 := fun i ↦ (hγ_norm i).le
  have hsep : ∀ μ₁ μ₂ : ProbabilityMeasure X,
      μ₁ = μ₂ ↔ ∀ i, ∫ x, γ i x ∂(μ₁ : Measure X) = ∫ x, γ i x ∂(μ₂ : Measure X) := by
    intro μ₁ μ₂
    refine ⟨fun h i ↦ by rw [h], fun h ↦ ?_⟩
    have hφ_eq : ∀ i, ∫ x, φ i x ∂(μ₁ : Measure X) = ∫ x, φ i x ∂(μ₂ : Measure X) := fun i ↦ by
      by_cases h0 : φ i = 0
      · simp [h0]
      · have hmul : φ i = ‖φ i‖ • γ i := by
          simp [γ, h0, smul_smul]
        rw [hmul]
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, h i]
    refine probabilityMeasure_eq_of_forall_continuousMap_integral_eq fun f ↦ ?_
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hφ_dense f (ε / 2) (half_pos hε)
    rw [dist_comm] at hi
    have hdist_le : ∀ ν : ProbabilityMeasure X,
        |∫ x, f x ∂(ν : Measure X) - ∫ x, φ i x ∂(ν : Measure X)| < ε / 2 := fun ν ↦ by
      have hsub : ∫ x, f x ∂(ν : Measure X) - ∫ x, φ i x ∂(ν : Measure X) =
          ∫ x, (f x - φ i x) ∂(ν : Measure X) :=
        (integral_sub (integrable_continuousMap_prob ν f)
          (integrable_continuousMap_prob ν (φ i))).symm
      rw [hsub]
      calc |∫ x, (f x - φ i x) ∂(ν : Measure X)|
          ≤ ∫ x, |f x - φ i x| ∂(ν : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ _x, dist (φ i) f ∂(ν : Measure X) := by
            refine integral_mono ((integrable_continuousMap_prob ν f).sub
              (integrable_continuousMap_prob ν (φ i))).abs (integrable_const _) fun x ↦ ?_
            rw [abs_sub_comm]
            simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ i) (g := f) x
        _ = dist (φ i) f := by simp
        _ < ε / 2 := hi
    rw [Real.dist_eq]
    calc |∫ x, f x ∂(μ₁ : Measure X) - ∫ x, f x ∂(μ₂ : Measure X)|
        ≤ |∫ x, f x ∂(μ₁ : Measure X) - ∫ x, φ i x ∂(μ₁ : Measure X)| +
          |∫ x, φ i x ∂(μ₂ : Measure X) - ∫ x, f x ∂(μ₂ : Measure X)| := by
          rw [hφ_eq i]
          exact abs_sub_le _ _ _
      _ = |∫ x, f x ∂(μ₁ : Measure X) - ∫ x, φ i x ∂(μ₁ : Measure X)| +
          |∫ x, f x ∂(μ₂ : Measure X) - ∫ x, φ i x ∂(μ₂ : Measure X)| := by
          rw [abs_sub_comm (∫ x, φ i x ∂(μ₂ : Measure X))]
      _ ≤ ε / 2 + ε / 2 := add_le_add (hdist_le μ₁).le (hdist_le μ₂).le
      _ = ε := add_halves ε
  have hzero : ∀ μ₁ μ₂ : ProbabilityMeasure X, weakStarSeqDist γ μ₁ μ₂ = 0 ↔ μ₁ = μ₂ := by
    intro μ₁ μ₂
    refine ⟨fun h0 ↦ (hsep μ₁ μ₂).mpr fun i ↦ ?_, fun h ↦ by simp [h]⟩
    have hsum := summable_weakStarSeqDist_term hγ_le μ₁ μ₂
    have hterm_le : (2 : ℝ)⁻¹ ^ (i + 1) *
        |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)| ≤ 0 := by
      calc (2 : ℝ)⁻¹ ^ (i + 1) *
            |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)|
          ≤ weakStarSeqDist γ μ₁ μ₂ := hsum.le_tsum i fun _ _ ↦ by positivity
        _ = 0 := h0
    have hterm : (2 : ℝ)⁻¹ ^ (i + 1) *
        |∫ x, γ i x ∂(μ₁ : Measure X) - ∫ x, γ i x ∂(μ₂ : Measure X)| = 0 :=
      le_antisymm hterm_le (by positivity)
    rcases mul_eq_zero.mp hterm with hpow | habs
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  have hcont : Continuous fun p : ProbabilityMeasure X × ProbabilityMeasure X ↦
      weakStarSeqDist γ p.1 p.2 :=
    continuous_weakStarSeqDist hγ_le
  have htop : ∀ (l : Filter (ProbabilityMeasure X)) (μ : ProbabilityMeasure X),
      Tendsto id l (𝓝 μ) ↔ Tendsto (fun ν ↦ weakStarSeqDist γ ν μ) l (𝓝 0) := by
    intro l μ
    have hcont_at : Continuous fun ν ↦ weakStarSeqDist γ ν μ :=
      hcont.comp (continuous_id.prodMk continuous_const)
    refine ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩
    · have ht := (hcont_at.tendsto μ).comp hl
      simpa only [Function.comp_def, id_eq, weakStarSeqDist_self] using ht
    · rw [tendsto_nhds]
      intro U hU hμU
      by_cases hUc : Uᶜ.Nonempty
      · have hcomp : IsCompact Uᶜ := hU.isClosed_compl.isCompact
        obtain ⟨ν₀, hν₀Uc, hν₀_min⟩ := hcomp.exists_isMinOn hUc hcont_at.continuousOn
        have hν₀_ne : ν₀ ≠ μ := fun h ↦ hν₀Uc (h ▸ hμU)
        have hδ : 0 < weakStarSeqDist γ ν₀ μ :=
          lt_of_le_of_ne (weakStarSeqDist_nonneg γ ν₀ μ)
            (Ne.symm (mt (hzero ν₀ μ).mp hν₀_ne))
        filter_upwards [hl (Iio_mem_nhds hδ)] with ν hν
        by_contra hνUc
        exact absurd (hν₀_min hνUc) (not_le_of_gt hν)
      · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
        simp [hUc]
  exact ⟨γ, hγ_norm, hsep, weakStarSeqDist_nonneg γ, hzero, weakStarSeqDist_comm γ,
    weakStarSeqDist_triangle hγ_le, htop⟩

end WeakStarMetric

/-! ### Jenkinson's unique-maximizer theorem -/

section UniqueMaximizer

private noncomputable def probToWeakDualC {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) :
    WeakDual ℝ C(X, ℝ) :=
  StrongDual.toWeakDual <|
    LinearMap.mkContinuous
      { toFun := fun f : C(X, ℝ) ↦ ∫ x, f x ∂(μ : Measure X)
        map_add' := fun f g ↦
          integral_add (integrable_continuousMap_prob μ f) (integrable_continuousMap_prob μ g)
        map_smul' := fun c f ↦ by
          simp [integral_const_mul] }
      1
      fun f ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Real.norm_eq_abs]
        calc |∫ x, f x ∂(μ : Measure X)|
            ≤ ∫ x, |f x| ∂(μ : Measure X) := abs_integral_le_integral_abs
          _ ≤ ∫ _x, ‖f‖ ∂(μ : Measure X) :=
              integral_mono (integrable_continuousMap_prob μ f).abs (integrable_const ‖f‖)
                fun x ↦ ContinuousMap.norm_coe_le_norm f x
          _ = ‖f‖ := by simp

@[simp]
private lemma probToWeakDualC_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    probToWeakDualC μ f = ∫ x, f x ∂(μ : Measure X) := rfl

private lemma continuous_probToWeakDualC {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] :
    Continuous (probToWeakDualC (X := X)) := by
  refine WeakBilin.continuous_of_continuous_eval _ fun f ↦ ?_
  let g : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ f
  have hg : ∀ μ : ProbabilityMeasure X,
      (topDualPairing ℝ C(X, ℝ)) (probToWeakDualC μ) f = ∫ x, g x ∂(μ : Measure X) :=
    fun _ ↦ rfl
  simp_rw [hg]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

private lemma probToWeakDualC_injective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] :
    Function.Injective (probToWeakDualC (X := X)) := by
  intro μ₁ μ₂ h
  refine probabilityMeasure_eq_of_forall_continuousMap_integral_eq fun f ↦ ?_
  simpa only [probToWeakDualC_apply] using DFunLike.congr_fun h f

private def invProbSet {X : Type*} [MeasurableSpace X] (T : X → X) : Set (ProbabilityMeasure X) :=
  {ρ : ProbabilityMeasure X | MeasurePreserving T (ρ : Measure X) (ρ : Measure X)}

private lemma isCompact_invProbSet {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T) :
    IsCompact (invProbSet T) := by
  let Tc : C(X, X) := ⟨T, hT⟩
  have heq : invProbSet T =
      ⋂ f : C(X, ℝ), {ρ : ProbabilityMeasure X |
        ∫ x, (f.comp Tc) x ∂(ρ : Measure X) = ∫ x, f x ∂(ρ : Measure X)} := by
    ext ρ
    simp only [invProbSet, mem_iInter, mem_ofPred_eq]
    refine ⟨fun h f ↦ ?_, fun h ↦ ⟨hT.measurable, ?_⟩⟩
    · change ∫ x, f (T x) ∂(ρ : Measure X) = ∫ x, f x ∂(ρ : Measure X)
      rw [← integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable, h.map_eq]
    · have hmap_prob : IsProbabilityMeasure ((ρ : Measure X).map T) :=
        Measure.isProbabilityMeasure_of_map hT.measurable.aemeasurable
      let ρT : ProbabilityMeasure X := ⟨(ρ : Measure X).map T, hmap_prob⟩
      have h_int : ∀ f : C(X, ℝ),
          ∫ x, f x ∂(ρT : Measure X) = ∫ x, f x ∂(ρ : Measure X) := fun f ↦ by
        change ∫ x, f x ∂((ρ : Measure X).map T) = _
        rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
        exact h f
      exact congrArg (fun m : ProbabilityMeasure X ↦ (m : Measure X))
        (probabilityMeasure_eq_of_forall_continuousMap_integral_eq h_int)
  rw [heq]
  refine IsClosed.isCompact (isClosed_iInter fun f ↦ isClosed_eq ?_ ?_)
  · let g : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ (f.comp Tc)
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  · let g : X →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact X ℝ f
    exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction g

private lemma convex_image_invProbSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (T : X → X) :
    Convex ℝ (probToWeakDualC '' invProbSet T) := by
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  let m : Measure X := ENNReal.ofReal a • (μ₁ : Measure X) + ENNReal.ofReal b • (μ₂ : Measure X)
  have hm_prob : IsProbabilityMeasure m := by
    refine ⟨?_⟩
    simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hm_mp : MeasurePreserving T m m := by
    refine ⟨hμ₁.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hμ₁.measurable hs]
    simp only [m, add_apply, smul_apply, smul_eq_mul]
    rw [← Measure.map_apply hμ₁.measurable hs, ← Measure.map_apply hμ₁.measurable hs,
      hμ₁.map_eq, hμ₂.map_eq]
  let pm : ProbabilityMeasure X := ⟨m, hm_prob⟩
  refine ⟨pm, hm_mp, ?_⟩
  ext f
  change ∫ x, f x ∂m = (a • probToWeakDualC μ₁ + b • probToWeakDualC μ₂) f
  have h1 := integrable_continuousMap_prob μ₁ f
  have h2 := integrable_continuousMap_prob μ₂ f
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private lemma mem_extremePoints_image_invProbSet {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    {μ : ProbabilityMeasure X} (hμ : Ergodic T (μ : Measure X)) :
    probToWeakDualC μ ∈ (probToWeakDualC '' invProbSet T).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨⟨μ, hμ.toMeasurePreserving, rfl⟩, ?_⟩
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
  have hcomb_meas :
      ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X) =
        (μ : Measure X) := by
    let m : Measure X := ENNReal.ofReal a • (ν₁ : Measure X) + ENNReal.ofReal b • (ν₂ : Measure X)
    have hm_prob : IsProbabilityMeasure m := by
      refine ⟨?_⟩
      simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
    let pm : ProbabilityMeasure X := ⟨m, hm_prob⟩
    have hm_eq : ∀ f : C(X, ℝ), ∫ x, f x ∂(pm : Measure X) = ∫ x, f x ∂(μ : Measure X) := by
      intro f
      change ∫ x, f x ∂m = _
      have h1 := integrable_continuousMap_prob ν₁ f
      have h2 := integrable_continuousMap_prob ν₂ f
      have hval := DFunLike.congr_fun hcomb f
      change a * ∫ x, f x ∂(ν₁ : Measure X) + b * ∫ x, f x ∂(ν₂ : Measure X) =
        ∫ x, f x ∂(μ : Measure X) at hval
      rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
        (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal hb.le, smul_eq_mul, smul_eq_mul]
      exact hval
    exact congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X))
      (probabilityMeasure_eq_of_forall_continuousMap_integral_eq hm_eq (μ₁ := pm) (μ₂ := μ))
  have hext := hμ.mem_extremePoints
  rw [mem_extremePoints_iff_left] at hext
  have hν₁_eq : (ν₁ : Measure X) = (μ : Measure X) := by
    refine hext.2 (ν₁ : Measure X) ⟨hν₁, inferInstance⟩ (ν₂ : Measure X) ⟨hν₂, inferInstance⟩
      ⟨ENNReal.ofReal a, ENNReal.ofReal b, ?_, ?_, ?_, hcomb_meas⟩
    · simpa [ENNReal.ofReal_pos] using ha
    · simpa [ENNReal.ofReal_pos] using hb
    · rw [← ENNReal.ofReal_add ha.le hb.le, hab, ENNReal.ofReal_one]
  exact congrArg probToWeakDualC (ProbabilityMeasure.toMeasure_injective hν₁_eq)

private lemma tendsto_birkhoffAverage_comp_iff {X : Type*} [TopologicalSpace X] {T : X → X}
    (f : C(X, ℝ)) {x : X} {L : ℝ} (hbdd : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T f n (T x)) atTop (𝓝 L) ↔
      Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 L) := by
  obtain ⟨C, hC⟩ := hbdd
  have hdiff : Tendsto (fun n ↦ birkhoffAverage ℝ T f n (T x) - birkhoffAverage ℝ T f n x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * (2 * C)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hdiff_eq : birkhoffAverage ℝ T f n (T x) - birkhoffAverage ℝ T f n x =
          (n : ℝ)⁻¹ * (f (T^[n] x) - f x) := by
        simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, ← mul_sub]
        congr 1
        have hshift : ∀ k : ℕ,
            ∑ i ∈ Finset.range k, f (T^[i] (T x)) - ∑ i ∈ Finset.range k, f (T^[i] x) =
              f (T^[k] x) - f x := fun k ↦ by
          induction k with
          | zero => simp
          | succ m _ =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ']
            simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
            have h1 : ∑ i ∈ Finset.range m, f (T^[i] (T x)) =
                ∑ i ∈ Finset.range m, f (T (T^[i] x)) :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [← Function.iterate_succ_apply T i x, Function.iterate_succ_apply' T i x]
            rw [h1]
            ring
        exact hshift n
      rw [hdiff_eq, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      have hfc : |f (T^[n] x) - f x| ≤ 2 * C := by
        calc |f (T^[n] x) - f x| ≤ |f (T^[n] x)| + |f x| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC _) (hC _)
          _ = 2 * C := by ring
      exact mul_le_mul_of_nonneg_left hfc (inv_nonneg.mpr (Nat.cast_nonneg n))
    · have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2 * C)
      simpa only [Function.comp_def, zero_mul] using ht
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub := h.sub hdiff
    simpa only [sub_zero, sub_sub_cancel] using hsub
  · have hadd := hdiff.add h
    simpa only [zero_add, sub_add_cancel] using hadd

private lemma setIntegral_continuousMap_eq_mul_of_generic {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) {μ : ProbabilityMeasure X}
    (φ : ℕ → C(X, ℝ)) (hφ_dense : DenseRange φ)
    (G : Set X)
    (hG_def : G = {x : X | ∀ m : ℕ,
      Tendsto (fun n ↦ birkhoffAverage ℝ T (φ m) n x) atTop
        (𝓝 (∫ y, φ m y ∂(μ : Measure X)))})
    (hG_meas : MeasurableSet G) (hG_inv : T ⁻¹' G = G)
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving T (ν : Measure X) (ν : Measure X))
    (g : C(X, ℝ)) :
    ∫ x in G, g x ∂(ν : Measure X) = (ν : Measure X).real G * ∫ y, g y ∂(μ : Measure X) := by
  have hmp_res : MeasurePreserving T ((ν : Measure X).restrict G) ((ν : Measure X).restrict G) := by
    convert hν.restrict_preimage hG_meas
    exact hG_inv.symm
  have hφ_eq : ∀ m : ℕ, ∫ x in G, φ m x ∂(ν : Measure X) =
      (ν : Measure X).real G * ∫ y, φ m y ∂(μ : Measure X) := by
    intro m
    let c : ℝ := ∫ y, φ m y ∂(μ : Measure X)
    have htend : Tendsto
        (fun n ↦ ∫ x in G, birkhoffAverage ℝ T (φ m) n x ∂(ν : Measure X)) atTop
        (𝓝 (∫ _x in G, c ∂(ν : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ m‖) ?_ ?_ ?_ ?_
      · intro n
        have hcont : Continuous fun x ↦ birkhoffAverage ℝ T (φ m) n x := by
          simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
          fun_prop
        exact hcont.aestronglyMeasurable
      · exact integrableOn_const (hs := measure_ne_top _ G)
      · intro n
        refine Eventually.of_forall fun x ↦ ?_
        rw [Real.norm_eq_abs]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [birkhoffAverage]
        · calc |birkhoffAverage ℝ T (φ m) n x|
              ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, |φ m (T^[k] x)| := by
                simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, abs_mul,
                  abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                  (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
            _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, ‖φ m‖ := by
                gcongr with k _
                exact ContinuousMap.norm_coe_le_norm (φ m) _
            _ = ‖φ m‖ := by
                simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hn)]
      · filter_upwards [ae_restrict_mem hG_meas] with x hxG
        rw [hG_def] at hxG
        exact hxG m
    have hconst : ∀ n ≥ 1, ∫ x in G, birkhoffAverage ℝ T (φ m) n x ∂(ν : Measure X) =
        ∫ x in G, φ m x ∂(ν : Measure X) := by
      intro n hn
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, integral_const_mul]
      rw [integral_finsetSum]
      · have hterm : ∀ k ∈ Finset.range n,
            ∫ x in G, φ m (T^[k] x) ∂(ν : Measure X) = ∫ x in G, φ m x ∂(ν : Measure X) := by
          intro k _
          have hk := hmp_res.iterate k
          have heq : ∫ x in G, φ m (T^[k] x) ∂(ν : Measure X) =
              ∫ x, φ m x ∂(((ν : Measure X).restrict G).map T^[k]) :=
            (integral_map hk.measurable.aemeasurable (φ m).continuous.aestronglyMeasurable).symm
          rwa [hk.map_eq] at heq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
      · intro k _
        exact ((φ m).continuous.comp (hT.iterate k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.integrableOn
    have htend2 : Tendsto
        (fun n ↦ ∫ x in G, birkhoffAverage ℝ T (φ m) n x ∂(ν : Measure X)) atTop
        (𝓝 (∫ x in G, φ m x ∂(ν : Measure X))) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ (hconst n hn).symm⟩)
    have heq := tendsto_nhds_unique htend2 htend
    simpa [c, smul_eq_mul] using heq
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hφ_dense g (ε / 2) (half_pos hε)
  rw [dist_comm] at hm
  have h1 : |∫ x in G, g x ∂(ν : Measure X) - ∫ x in G, φ m x ∂(ν : Measure X)| < ε / 2 := by
    have hsub : ∫ x in G, g x ∂(ν : Measure X) - ∫ x in G, φ m x ∂(ν : Measure X) =
        ∫ x in G, (g x - φ m x) ∂(ν : Measure X) :=
      (integral_sub (integrable_continuousMap_prob ν g).integrableOn
        (integrable_continuousMap_prob ν (φ m)).integrableOn).symm
    rw [hsub]
    calc |∫ x in G, (g x - φ m x) ∂(ν : Measure X)|
        ≤ ∫ x in G, |g x - φ m x| ∂(ν : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ _x in G, dist (φ m) g ∂(ν : Measure X) := by
          refine integral_mono
            ((integrable_continuousMap_prob ν g).integrableOn.sub
              (integrable_continuousMap_prob ν (φ m)).integrableOn).abs
            (integrableOn_const (hs := measure_ne_top _ G)) fun x ↦ ?_
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ m) (g := g) x
      _ = (ν : Measure X).real G * dist (φ m) g := by simp [smul_eq_mul]
      _ ≤ 1 * dist (φ m) g := by
          gcongr
          exact measureReal_mono (subset_univ G) |>.trans_eq (by simp)
      _ < ε / 2 := by simpa using hm
  have h2 : |(ν : Measure X).real G * ∫ y, φ m y ∂(μ : Measure X) -
      (ν : Measure X).real G * ∫ y, g y ∂(μ : Measure X)| < ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hsub : ∫ y, φ m y ∂(μ : Measure X) - ∫ y, g y ∂(μ : Measure X) =
        ∫ y, (φ m y - g y) ∂(μ : Measure X) :=
      (integral_sub (integrable_continuousMap_prob μ (φ m))
        (integrable_continuousMap_prob μ g)).symm
    rw [hsub]
    calc (ν : Measure X).real G * |∫ y, (φ m y - g y) ∂(μ : Measure X)|
        ≤ 1 * ∫ y, |φ m y - g y| ∂(μ : Measure X) := by
          refine mul_le_mul (measureReal_mono (subset_univ G) |>.trans_eq (by simp))
            abs_integral_le_integral_abs (abs_nonneg _) zero_le_one
      _ ≤ ∫ _y, dist (φ m) g ∂(μ : Measure X) := by
          rw [one_mul]
          refine integral_mono ((integrable_continuousMap_prob μ (φ m)).sub
            (integrable_continuousMap_prob μ g)).abs (integrable_const _) fun y ↦ ?_
          simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := φ m) (g := g) y
      _ = dist (φ m) g := by simp
      _ < ε / 2 := hm
  rw [Real.dist_eq]
  calc |∫ x in G, g x ∂(ν : Measure X) - (ν : Measure X).real G * ∫ y, g y ∂(μ : Measure X)|
      ≤ |∫ x in G, g x ∂(ν : Measure X) - ∫ x in G, φ m x ∂(ν : Measure X)| +
        |(ν : Measure X).real G * ∫ y, φ m y ∂(μ : Measure X) -
          (ν : Measure X).real G * ∫ y, g y ∂(μ : Measure X)| := by
        rw [hφ_eq m]
        exact abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1.le h2.le
    _ = ε := add_halves ε

private lemma two_le_norm_sub_of_null {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ρ : ProbabilityMeasure X} {G : Set X}
    (hG_meas : MeasurableSet G) (hμG : (μ : Measure X) G = 1) (hρG : (ρ : Measure X) G = 0) :
    2 ≤ ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / 5) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have h1mε_pos : 0 < 1 - ε := by
    have : ε ≤ 1 / 2 := min_le_right _ _
    linarith
  have hμ_lt : ENNReal.ofReal (1 - ε) < (μ : Measure X) G := by
    rw [hμG, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  have hρGc : (ρ : Measure X) Gᶜ = 1 := by
    rw [measure_compl hG_meas (measure_ne_top _ G), hρG, tsub_zero, measure_univ]
  have hρ_lt : ENNReal.ofReal (1 - ε) < (ρ : Measure X) Gᶜ := by
    rw [hρGc, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by linarith)
  obtain ⟨K₁, hK₁G, hK₁_comp, hK₁_meas⟩ :=
    hG_meas.exists_lt_isCompact_of_ne_top (measure_ne_top _ G) hμ_lt
  obtain ⟨K₂, hK₂Gc, hK₂_comp, hK₂_meas⟩ :=
    hG_meas.compl.exists_lt_isCompact_of_ne_top (measure_ne_top _ Gᶜ) hρ_lt
  have hdisj : Disjoint K₁ K₂ :=
    disjoint_compl_right.mono hK₁G hK₂Gc
  obtain ⟨g, hg0, hg1, hg_icc⟩ :=
    exists_continuous_zero_one_of_isClosed hK₂_comp.isClosed hK₁_comp.isClosed hdisj.symm
  let f : C(X, ℝ) := (2 : ℝ) • g - 1
  have hf_norm : ‖f‖ ≤ 1 := by
    rw [ContinuousMap.norm_le _ zero_le_one]
    intro x
    obtain ⟨h0, h1⟩ := hg_icc x
    rw [Real.norm_eq_abs, abs_le]
    simp only [f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul]
    constructor <;> linarith
  have hK₁_real : 1 - ε < (μ : Measure X).real K₁ := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ K₁)).mpr
      hK₁_meas
    rwa [ENNReal.toReal_ofReal h1mε_pos.le] at hlt
  have hK₂_real : 1 - ε < (ρ : Measure X).real K₂ := by
    have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top _ K₂)).mpr
      hK₂_meas
    rwa [ENNReal.toReal_ofReal h1mε_pos.le] at hlt
  have hμ_int : 1 - 2 * ε < ∫ x, f x ∂(μ : Measure X) := by
    have hsplit := integral_add_compl hK₁_comp.measurableSet (integrable_continuousMap_prob μ f)
    have h_on_K₁ : ∫ x in K₁, f x ∂(μ : Measure X) = (μ : Measure X).real K₁ := by
      have hcon : EqOn f (fun _ ↦ 1) K₁ := fun x hx ↦ by
        simp only [f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, hg1 hx]
        norm_num
      rw [setIntegral_congr_fun hK₁_comp.measurableSet hcon, setIntegral_const, smul_eq_mul,
        mul_one]
    have h_on_K₁c : -((μ : Measure X).real K₁ᶜ) ≤ ∫ x in K₁ᶜ, f x ∂(μ : Measure X) := by
      have hlow : ∫ x in K₁ᶜ, (-1 : ℝ) ∂(μ : Measure X) ≤ ∫ x in K₁ᶜ, f x ∂(μ : Measure X) := by
        refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ K₁ᶜ))
          (integrable_continuousMap_prob μ f).integrableOn hK₁_comp.measurableSet.compl
          fun x _ ↦ ?_
        obtain ⟨h0, _⟩ := hg_icc x
        simp only [f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul]
        linarith
      simpa [setIntegral_const, smul_eq_mul] using hlow
    have hcompl : (μ : Measure X).real K₁ᶜ = 1 - (μ : Measure X).real K₁ := by
      rw [measureReal_compl hK₁_comp.measurableSet]
      simp
    linarith
  have hρ_int : ∫ x, f x ∂(ρ : Measure X) < -1 + 2 * ε := by
    have hsplit := integral_add_compl hK₂_comp.measurableSet (integrable_continuousMap_prob ρ f)
    have h_on_K₂ : ∫ x in K₂, f x ∂(ρ : Measure X) = -((ρ : Measure X).real K₂) := by
      have hcon : EqOn f (fun _ ↦ -1) K₂ := fun x hx ↦ by
        simp [f, hg0 hx]
      rw [setIntegral_congr_fun hK₂_comp.measurableSet hcon, setIntegral_const, smul_eq_mul,
        mul_neg_one]
    have h_on_K₂c : ∫ x in K₂ᶜ, f x ∂(ρ : Measure X) ≤ (ρ : Measure X).real K₂ᶜ := by
      have hhi : ∫ x in K₂ᶜ, f x ∂(ρ : Measure X) ≤ ∫ x in K₂ᶜ, (1 : ℝ) ∂(ρ : Measure X) := by
        refine setIntegral_mono_on (integrable_continuousMap_prob ρ f).integrableOn
          (integrableOn_const (hs := measure_ne_top _ K₂ᶜ)) hK₂_comp.measurableSet.compl
          fun x _ ↦ ?_
        obtain ⟨_, h1⟩ := hg_icc x
        simp only [f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul]
        linarith
      simpa [setIntegral_const, smul_eq_mul] using hhi
    have hcompl : (ρ : Measure X).real K₂ᶜ = 1 - (ρ : Measure X).real K₂ := by
      rw [measureReal_compl hK₂_comp.measurableSet]
      simp
    linarith
  have hnorm_ge : 2 - 4 * ε < ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ := by
    have hval : 2 - 4 * ε < ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ρ : Measure X) := by linarith
    have hle : ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ρ : Measure X) ≤
        ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ := by
      calc ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ρ : Measure X)
          = (WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)) f := rfl
        _ ≤ ‖(WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)) f‖ :=
            Real.le_norm_self _
        _ ≤ ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ * ‖f‖ :=
            ContinuousLinearMap.le_opNorm _ f
        _ ≤ ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ * 1 :=
            mul_le_mul_of_nonneg_left hf_norm (norm_nonneg _)
        _ = ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ := mul_one _
    exact hval.trans_le hle
  have h4ε : 4 * ε < δ := by
    have : ε ≤ δ / 5 := min_le_left _ _
    linarith
  linarith

private lemma exists_cone_decomp_of_measurePreserving {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {μ : ProbabilityMeasure X} (φ : ℕ → C(X, ℝ)) (hφ_dense : DenseRange φ)
    (G : Set X)
    (hG_def : G = {x : X | ∀ m : ℕ,
      Tendsto (fun n ↦ birkhoffAverage ℝ T (φ m) n x) atTop
        (𝓝 (∫ y, φ m y ∂(μ : Measure X)))})
    (hG_meas : MeasurableSet G) (hG_inv : T ⁻¹' G = G)
    (ν : ProbabilityMeasure X) (hν : MeasurePreserving T (ν : Measure X) (ν : Measure X)) :
    ν = μ ∨ ∃ (c : ℝ) (ρ : ProbabilityMeasure X), 0 ≤ c ∧ c < 1 ∧ ρ ∈ invProbSet T ∧
      (ρ : Measure X) G = 0 ∧
      probToWeakDualC μ - probToWeakDualC ν =
        (1 - c) • (probToWeakDualC μ - probToWeakDualC ρ) := by
  let c : ℝ := (ν : Measure X).real G
  have hc0 : 0 ≤ c := measureReal_nonneg
  have hc1 : c ≤ 1 := (measureReal_mono (subset_univ G)).trans_eq (by simp)
  rcases eq_or_lt_of_le hc1 with hc_eq | hc_lt
  · left
    refine probabilityMeasure_eq_of_forall_continuousMap_integral_eq fun g ↦ ?_
    have hGc : (ν : Measure X) Gᶜ = 0 := by
      have hG1 : (ν : Measure X) G = 1 := by
        have hc_eq' : (ν : Measure X).real G = 1 := hc_eq
        rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hc_eq'
      rw [measure_compl hG_meas (measure_ne_top _ G), hG1, measure_univ, tsub_self]
    have hres : ∫ x, g x ∂(ν : Measure X) = ∫ x in G, g x ∂(ν : Measure X) := by
      rw [← integral_add_compl hG_meas (integrable_continuousMap_prob ν g)]
      simp [Measure.restrict_eq_zero.mpr hGc]
    rw [hres, setIntegral_continuousMap_eq_mul_of_generic hT φ hφ_dense G hG_def hG_meas hG_inv ν
      hν g, show (ν : Measure X).real G = c from rfl, hc_eq, one_mul]
  · right
    have h1mc : 0 < 1 - c := sub_pos.mpr hc_lt
    have hGc_real : (ν : Measure X).real Gᶜ = 1 - c := by
      rw [measureReal_compl hG_meas]
      simp [c]
    have hGc_eq : (ν : Measure X) Gᶜ = ENNReal.ofReal (1 - c) := by
      rw [← hGc_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ Gᶜ)]
    let ρm : Measure X := (ENNReal.ofReal (1 - c))⁻¹ • (ν : Measure X).restrict Gᶜ
    have hρm_prob : IsProbabilityMeasure ρm := by
      refine ⟨?_⟩
      simp only [ρm, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, hGc_eq]
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr h1mc).ne' ENNReal.ofReal_ne_top
    have hρm_mp : MeasurePreserving T ρm ρm := by
      refine MeasurePreserving.smul_measure ?_ _
      convert hν.restrict_preimage hG_meas.compl
      rw [preimage_compl, hG_inv]
    let ρ : ProbabilityMeasure X := ⟨ρm, hρm_prob⟩
    have hρG : (ρ : Measure X) G = 0 := by
      simp [ρ, ρm, Measure.restrict_apply hG_meas]
    refine ⟨c, ρ, hc0, hc_lt, hρm_mp, hρG, ?_⟩
    ext g
    have hint_split := integral_add_compl hG_meas (integrable_continuousMap_prob ν g)
    have hint_G : ∫ x in G, g x ∂(ν : Measure X) = c * ∫ y, g y ∂(μ : Measure X) :=
      setIntegral_continuousMap_eq_mul_of_generic hT φ hφ_dense G hG_def hG_meas hG_inv ν hν g
    have hint_Gc : ∫ x in Gᶜ, g x ∂(ν : Measure X) = (1 - c) * ∫ x, g x ∂(ρ : Measure X) := by
      change _ = (1 - c) * ∫ x, g x ∂ρm
      rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal h1mc.le,
        smul_eq_mul, mul_inv_cancel_left₀ h1mc.ne']
    change ∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X) =
      (1 - c) * (∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ρ : Measure X))
    linarith

private lemma convex_and_isClosed_cone_invProbSet {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : X → X} (hT : Continuous T)
    {μ : ProbabilityMeasure X} (hμ : Ergodic T (μ : Measure X))
    (φ : ℕ → C(X, ℝ)) (hφ_dense : DenseRange φ)
    (G : Set X)
    (hG_def : G = {x : X | ∀ m : ℕ,
      Tendsto (fun n ↦ birkhoffAverage ℝ T (φ m) n x) atTop
        (𝓝 (∫ y, φ m y ∂(μ : Measure X)))})
    (hG_meas : MeasurableSet G) (hG_inv : T ⁻¹' G = G) (hμG : (μ : Measure X) G = 1)
    {K : Set (WeakDual ℝ C(X, ℝ))} (hK_eq : K = probToWeakDualC '' invProbSet T)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    let C : Set (WeakDual ℝ C(X, ℝ)) :=
      {w | ∃ (t : ℝ) (ψ : WeakDual ℝ C(X, ℝ)), 0 ≤ t ∧ ψ ∈ K ∧ w = t • (probToWeakDualC μ - ψ)}
    Convex ℝ C ∧ IsClosed C := by
  intro C
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨t₁, ψ₁, ht₁, hψ₁, rfl⟩ _ ⟨t₂, ψ₂, ht₂, hψ₂, rfl⟩ a b ha hb hab
    let s : ℝ := a * t₁ + b * t₂
    have hs : 0 ≤ s := by positivity
    rcases eq_or_lt_of_le hs with hs0 | hs_pos
    · have ha0 : a * t₁ = 0 := by nlinarith
      have hb0 : b * t₂ = 0 := by nlinarith
      refine ⟨0, probToWeakDualC μ, le_rfl,
        hK_eq ▸ ⟨μ, hμ.toMeasurePreserving, rfl⟩, ?_⟩
      rw [smul_smul, smul_smul, ha0, hb0]
      simp
    · refine ⟨s, ((a * t₁) / s) • ψ₁ + ((b * t₂) / s) • ψ₂, hs,
        hK_conv hψ₁ hψ₂ (by positivity) (by positivity) (by field_simp; ring), ?_⟩
      rw [← WeakDual.toStrongDual_inj]
      ext f
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
        WeakDual.toStrongDual_apply, smul_eq_mul]
      field_simp
      ring
  refine ⟨hC_conv, ?_⟩
  refine hC_conv.isClosed_iff_forall_isClosed_inter_closedBall.mpr fun r ↦ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have hempty : C ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        mem_empty_iff_false, iff_false, not_and]
      intro _
      linarith [norm_nonneg (WeakDual.toStrongDual w)]
    rw [hempty]
    exact isClosed_empty
  · let Sr : Set (ℝ × WeakDual ℝ C(X, ℝ)) := Set.Icc 0 (r / 2) ×ˢ K
    let Φ : ℝ × WeakDual ℝ C(X, ℝ) → WeakDual ℝ C(X, ℝ) :=
      fun p ↦ p.1 • (probToWeakDualC μ - p.2)
    have hΦ_cont : Continuous Φ := continuous_fst.smul (continuous_const.sub continuous_snd)
    have hΦSr_comp : IsCompact (Φ '' Sr) := (isCompact_Icc.prod hK_comp).image hΦ_cont
    have heq : C ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r =
        (Φ '' Sr) ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r := by
      refine Subset.antisymm ?_ ?_
      · rintro w ⟨⟨t, _, ht, hψK, rfl⟩, hw_ball⟩
        rw [hK_eq] at hψK
        rcases hψK with ⟨ν, hν, rfl⟩
        refine ⟨?_, hw_ball⟩
        simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right] at hw_ball
        rcases exists_cone_decomp_of_measurePreserving hT φ hφ_dense G hG_def hG_meas hG_inv ν hν
            with hν_eq | ⟨c, ρ, _, _, hρ_inv, hρG, hdecomp⟩
        · refine ⟨⟨0, probToWeakDualC μ⟩,
            ⟨⟨le_rfl, by linarith⟩, hK_eq ▸ ⟨μ, hμ.toMeasurePreserving, rfl⟩⟩, ?_⟩
          simp [Φ, hν_eq]
        · have h2le := two_le_norm_sub_of_null hG_meas hμG hρG
          have hs0 : 0 ≤ t * (1 - c) := mul_nonneg ht (by linarith)
          have hnorm_eq : WeakDual.toStrongDual (t • (probToWeakDualC μ - probToWeakDualC ν)) =
              (t * (1 - c)) • WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ) := by
            rw [hdecomp, smul_smul]
            rfl
          have hs_le : t * (1 - c) ≤ r / 2 := by
            have hmul : 2 * (t * (1 - c)) ≤ r := by
              calc 2 * (t * (1 - c))
                  ≤ ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ *
                      (t * (1 - c)) := mul_le_mul_of_nonneg_right h2le hs0
                _ = |t * (1 - c)| *
                      ‖WeakDual.toStrongDual (probToWeakDualC μ - probToWeakDualC ρ)‖ := by
                    rw [abs_of_nonneg hs0, mul_comm]
                _ = ‖WeakDual.toStrongDual (t • (probToWeakDualC μ - probToWeakDualC ν))‖ := by
                    rw [hnorm_eq, norm_smul, Real.norm_eq_abs]
                _ ≤ r := hw_ball
            linarith
          refine ⟨⟨t * (1 - c), probToWeakDualC ρ⟩,
            ⟨⟨hs0, hs_le⟩, hK_eq ▸ ⟨ρ, hρ_inv, rfl⟩⟩, ?_⟩
          dsimp only [Φ]
          rw [hdecomp, smul_smul]
      · rintro w ⟨⟨⟨t, ψ⟩, ⟨⟨ht0, _⟩, hψK⟩, rfl⟩, hw_ball⟩
        exact ⟨⟨t, ψ, ht0, hψK, rfl⟩, hw_ball⟩
    rw [heq]
    exact hΦSr_comp.isClosed.inter
      (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(X, ℝ)) r).isClosed

private lemma exists_continuousMap_separating_compact_subset {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {T : X → X}
    (hT : Continuous T) {μ : ProbabilityMeasure X} (hμ : Ergodic T (μ : Measure X))
    {L : Set (ProbabilityMeasure X)} (hL_comp : IsCompact L) (hL_sub : L ⊆ invProbSet T)
    (hμL : μ ∉ L) :
    ∃ h : C(X, ℝ),
      (∀ ρ ∈ invProbSet T, ∫ x, h x ∂(ρ : Measure X) ≤ ∫ x, h x ∂(μ : Measure X)) ∧
      (∀ ν ∈ L, ∫ x, h x ∂(ν : Measure X) < ∫ x, h x ∂(μ : Measure X)) := by
  rcases L.eq_empty_or_nonempty with rfl | hL_ne
  · exact ⟨0, fun _ _ ↦ by simp, fun _ h ↦ by simp at h⟩
  let φ : ℕ → C(X, ℝ) := denseSeq C(X, ℝ)
  have hφ_dense : DenseRange φ := denseRange_denseSeq C(X, ℝ)
  let G : Set X := {x : X | ∀ m : ℕ,
    Tendsto (fun n ↦ birkhoffAverage ℝ T (φ m) n x) atTop (𝓝 (∫ y, φ m y ∂(μ : Measure X)))}
  have hG_meas : MeasurableSet G := by
    dsimp only [G]
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ ?_
    have hmeas : ∀ n : ℕ, Measurable fun x ↦ birkhoffAverage ℝ T (φ m) n x := by
      intro n
      simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
      have hcont : Continuous fun x ↦
          (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (φ m) (T^[k] x) := by fun_prop
      exact hcont.measurable
    exact measurableSet_tendsto (δ := ℕ) (l := atTop) (𝓝 (∫ y, φ m y ∂(μ : Measure X))) hmeas
  have hG_inv : T ⁻¹' G = G := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, G]
    refine forall_congr' fun m ↦ tendsto_birkhoffAverage_comp_iff (φ m)
      ⟨‖φ m‖, fun y ↦ by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (φ m) y⟩
  have hμG : (μ : Measure X) G = 1 := by
    have hae : ∀ m : ℕ, ∀ᵐ x ∂(μ : Measure X),
        Tendsto (fun n ↦ birkhoffAverage ℝ T (φ m) n x) atTop
          (𝓝 (∫ y, φ m y ∂(μ : Measure X))) := fun m ↦
      hμ.ae_tendsto_birkhoffAverage_integral (integrable_continuousMap_prob μ (φ m))
    have hall : ∀ᵐ x ∂(μ : Measure X), x ∈ G := ae_all_iff.mpr hae
    have hGc : (μ : Measure X) Gᶜ = 0 := ae_iff.mp hall
    rw [← compl_compl G, measure_compl hG_meas.compl (measure_ne_top _ Gᶜ), hGc, tsub_zero,
      measure_univ]
  let K : Set (WeakDual ℝ C(X, ℝ)) := probToWeakDualC '' invProbSet T
  have hK_comp : IsCompact K := (isCompact_invProbSet hT).image continuous_probToWeakDualC
  have hK_conv : Convex ℝ K := convex_image_invProbSet T
  have hμK_ext : probToWeakDualC μ ∈ K.extremePoints ℝ := mem_extremePoints_image_invProbSet hμ
  let C : Set (WeakDual ℝ C(X, ℝ)) :=
    {w | ∃ (t : ℝ) (ψ : WeakDual ℝ C(X, ℝ)), 0 ≤ t ∧ ψ ∈ K ∧ w = t • (probToWeakDualC μ - ψ)}
  obtain ⟨hC_conv, hC_closed⟩ :=
    convex_and_isClosed_cone_invProbSet hT hμ φ hφ_dense G rfl hG_meas hG_inv hμG rfl hK_comp
      hK_conv
  let L' : Set (WeakDual ℝ C(X, ℝ)) := probToWeakDualC '' L
  have hL'_comp : IsCompact L' := hL_comp.image continuous_probToWeakDualC
  have hL'_sub : L' ⊆ K := image_mono hL_sub
  have hμL' : probToWeakDualC μ ∉ L' := by
    rintro ⟨ν, hνL, hν_eq⟩
    exact hμL ((probToWeakDualC_injective hν_eq) ▸ hνL)
  let M : Set (WeakDual ℝ C(X, ℝ)) := closure (convexHull ℝ L')
  have hM_sub : M ⊆ K := hK_comp.isClosed.closure_subset_iff.mpr (convexHull_min hL'_sub hK_conv)
  have hM_comp : IsCompact M := WeakDual.isCompact_closure_convexHull hL'_comp
  have hM_conv : Convex ℝ M := (convex_convexHull ℝ L').closure
  have hμM : probToWeakDualC μ ∉ M := by
    intro hmem
    have hM_ext : probToWeakDualC μ ∈ M.extremePoints ℝ :=
      ⟨hmem, fun x hx y hy hxy ↦ hμK_ext.2 (hM_sub hx) (hM_sub hy) hxy⟩
    have hsub := WeakDual.extremePoints_closure_convexHull_subset hL'_comp
    exact hμL' (hsub hM_ext)
  let A : Set (WeakDual ℝ C(X, ℝ)) := (fun ψ ↦ ψ - probToWeakDualC μ) '' M
  have hA_comp : IsCompact A := hM_comp.image (continuous_id.sub continuous_const)
  have hA_conv : Convex ℝ A := by
    rintro _ ⟨ψ₁, hψ₁, rfl⟩ _ ⟨ψ₂, hψ₂, rfl⟩ a b ha hb hab
    refine ⟨a • ψ₁ + b • ψ₂, hM_conv hψ₁ hψ₂ ha hb hab, ?_⟩
    rw [← WeakDual.toStrongDual_inj]
    ext f
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      WeakDual.toStrongDual_apply, smul_eq_mul]
    calc a * ψ₁ f + b * ψ₂ f - (probToWeakDualC μ) f
        = a * ψ₁ f + b * ψ₂ f - 1 * (probToWeakDualC μ) f := by rw [one_mul]
      _ = a * ψ₁ f + b * ψ₂ f - (a + b) * (probToWeakDualC μ) f := by rw [hab]
      _ = a * (ψ₁ f - (probToWeakDualC μ) f) + b * (ψ₂ f - (probToWeakDualC μ) f) := by ring
  have hdisj : Disjoint A C := by
    rw [Set.disjoint_left]
    rintro _ ⟨ψ, hψM, rfl⟩ ⟨t, ρ, ht0, hρK, heq⟩
    have hcomb : (1 + t) • probToWeakDualC μ = ψ + t • ρ := by
      rw [← WeakDual.toStrongDual_inj]
      ext f
      have hf := DFunLike.congr_fun heq f
      change ψ f - probToWeakDualC μ f = t * (probToWeakDualC μ f - ρ f) at hf
      simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
        smul_eq_mul]
      linarith
    have h1t : 0 < 1 + t := by linarith
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have hψ_eq : ψ = probToWeakDualC μ := by
        simpa using hcomb.symm
      exact hμM (hψ_eq ▸ hψM)
    · have hmem_open : probToWeakDualC μ ∈ openSegment ℝ ψ ρ := by
        refine ⟨(1 + t)⁻¹, t / (1 + t), inv_pos.mpr h1t, div_pos ht_pos h1t, ?_, ?_⟩
        · field_simp
        · rw [← WeakDual.toStrongDual_inj]
          ext f
          have hf : (1 + t) * (probToWeakDualC μ) f = ψ f + t * ρ f :=
            DFunLike.congr_fun hcomb f
          simp only [map_add, map_smul, add_apply, smul_apply, WeakDual.toStrongDual_apply,
            smul_eq_mul]
          calc (1 + t)⁻¹ * ψ f + t / (1 + t) * ρ f
              = (1 + t)⁻¹ * (ψ f + t * ρ f) := by ring
            _ = (1 + t)⁻¹ * ((1 + t) * (probToWeakDualC μ) f) := by rw [← hf]
            _ = (probToWeakDualC μ) f := by
                rw [← mul_assoc, inv_mul_cancel₀ h1t.ne', one_mul]
      have hψ_eq : ψ = probToWeakDualC μ :=
        (mem_extremePoints_iff_left.mp hμK_ext).2 ψ (hM_sub hψM) ρ hρK hmem_open
      exact hμM (hψ_eq ▸ hψM)
  obtain ⟨f, u, v, hfA, huv, hfC⟩ :=
    geometric_hahn_banach_compact_closed hA_conv hA_comp hC_conv hC_closed hdisj
  have h0C : (0 : WeakDual ℝ C(X, ℝ)) ∈ C :=
    ⟨0, probToWeakDualC μ, le_rfl, ⟨μ, hμ.toMeasurePreserving, rfl⟩, by simp⟩
  have hv_neg : v < 0 := by simpa using hfC 0 h0C
  have hfC_nonneg : ∀ w ∈ C, 0 ≤ f w := by
    intro w hw
    by_contra hw_neg
    push Not at hw_neg
    obtain ⟨n, hn⟩ := exists_nat_gt (v / f w)
    have ht_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htwC : ((n : ℝ) + 1) • w ∈ C := by
      rcases hw with ⟨t, ψ, ht, hψ, rfl⟩
      refine ⟨((n : ℝ) + 1) * t, ψ, mul_nonneg ht_pos.le ht, hψ, ?_⟩
      rw [smul_smul]
    have hlt := hfC (((n : ℝ) + 1) • w) htwC
    rw [map_smul, smul_eq_mul] at hlt
    have hbad : ((n : ℝ) + 1) * f w < v := by
      have : v / f w < (n : ℝ) + 1 := hn.trans (by linarith)
      have hmul := (div_lt_iff_of_neg hw_neg).mp this
      linarith
    linarith
  obtain ⟨h, hh⟩ := WeakDual.exists_forall_apply_eq_apply f
  refine ⟨h, fun ρ hρ ↦ ?_, fun ν hνL ↦ ?_⟩
  · have hwC : probToWeakDualC μ - probToWeakDualC ρ ∈ C :=
      ⟨1, probToWeakDualC ρ, zero_le_one, ⟨ρ, hρ, rfl⟩, (one_smul _ _).symm⟩
    have h0le := hfC_nonneg _ hwC
    rw [hh] at h0le
    change 0 ≤ ∫ x, h x ∂(μ : Measure X) - ∫ x, h x ∂(ρ : Measure X) at h0le
    linarith
  · have hmemA : probToWeakDualC ν - probToWeakDualC μ ∈ A :=
      ⟨probToWeakDualC ν, subset_closure (subset_convexHull ℝ L' ⟨ν, hνL, rfl⟩), rfl⟩
    have hlt := (hfA _ hmemA).trans (huv.trans hv_neg)
    rw [hh] at hlt
    change ∫ x, h x ∂(ν : Measure X) - ∫ x, h x ∂(μ : Measure X) < 0 at hlt
    linarith

/-- **Jenkinson's unique-maximizer theorem**: for every continuous self-map $T : X \to X$ of a
compact metric Borel space $X$ and every $T$-ergodic Borel probability measure $\mu$, there exists a
continuous observable $h \in C(X, \mathbb{R})$ that uniquely maximizes the integral over all
$T$-invariant Borel probability measures at $\mu$. -/
theorem exists_continuousMap_unique_maximizer_of_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ : ProbabilityMeasure X}
    (hμ : Ergodic T (μ : Measure X)) :
    ∃ h : C(X, ℝ), ∀ ν : ProbabilityMeasure X,
      MeasurePreserving T (ν : Measure X) (ν : Measure X) → ν ≠ μ →
        ∫ x, h x ∂(ν : Measure X) < ∫ x, h x ∂(μ : Measure X) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  obtain ⟨γ, hγ_norm, _, hϱ_nonneg, hϱ_zero, _, _, _⟩ :=
    exists_seq_norm_eq_one_separating_probabilityMeasure (X := X)
  have hϱ_cont : Continuous fun ν : ProbabilityMeasure X ↦ weakStarSeqDist γ ν μ := by
    rw [continuous_iff_continuousAt]
    intro ν
    exact continuous_weakStarSeqDist (fun i ↦ (hγ_norm i).le) |>.comp
      (continuous_id.prodMk continuous_const) |>.continuousAt
  let L : ℕ → Set (ProbabilityMeasure X) := fun n ↦
    invProbSet T ∩ {ν : ProbabilityMeasure X | 1 / ((n : ℝ) + 1) ≤ weakStarSeqDist γ ν μ}
  have hL_comp : ∀ n : ℕ, IsCompact (L n) := fun n ↦
    (isCompact_invProbSet hT).inter_right (isClosed_le continuous_const hϱ_cont)
  have hμL : ∀ n : ℕ, μ ∉ L n := fun n ⟨_, hle⟩ ↦ by
    change 1 / ((n : ℝ) + 1) ≤ weakStarSeqDist γ μ μ at hle
    rw [weakStarSeqDist_self] at hle
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hsep_n : ∀ n : ℕ, ∃ hn : C(X, ℝ),
      (∀ ρ ∈ invProbSet T, ∫ x, hn x ∂(ρ : Measure X) ≤ ∫ x, hn x ∂(μ : Measure X)) ∧
      (∀ ν ∈ L n, ∫ x, hn x ∂(ν : Measure X) < ∫ x, hn x ∂(μ : Measure X)) := fun n ↦
    exists_continuousMap_separating_compact_subset hT hμ (hL_comp n) inter_subset_left (hμL n)
  choose hn hhn_le hhn_lt using hsep_n
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n / (‖hn n‖ + 1)
  have hw_pos : ∀ n, 0 < w n := fun n ↦ by positivity
  let ht : ℕ → C(X, ℝ) := fun n ↦ w n • hn n
  have hsum : Summable ht := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num))
      fun n ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_pos n).le]
    dsimp only [w]
    rw [div_mul_eq_mul_div]
    calc (2 : ℝ)⁻¹ ^ n * ‖hn n‖ / (‖hn n‖ + 1)
        ≤ (2 : ℝ)⁻¹ ^ n * (‖hn n‖ + 1) / (‖hn n‖ + 1) := by
          gcongr
          linarith
      _ = (2 : ℝ)⁻¹ ^ n := by
          have hpos : (0 : ℝ) < ‖hn n‖ + 1 := by positivity
          exact mul_div_cancel_right₀ _ hpos.ne'
  let h : C(X, ℝ) := ∑' n : ℕ, ht n
  refine ⟨h, fun ν hν hν_ne ↦ ?_⟩
  have hϱ_pos : 0 < weakStarSeqDist γ ν μ :=
    lt_of_le_of_ne (hϱ_nonneg ν μ) (Ne.symm (mt (hϱ_zero ν μ).mp hν_ne))
  obtain ⟨n, hn_lt⟩ := exists_nat_one_div_lt hϱ_pos
  have hν_Ln : ν ∈ L n := ⟨hν, hn_lt.le⟩
  have h_eval_sum : ∀ ρ : ProbabilityMeasure X,
      Summable fun k : ℕ ↦ ∫ x, ht k x ∂(ρ : Measure X) := fun ρ ↦
    (WeakDual.toStrongDual (probToWeakDualC ρ)).summable hsum
  have h_eval_eq : ∀ ρ : ProbabilityMeasure X,
      ∫ x, h x ∂(ρ : Measure X) = ∑' k : ℕ, ∫ x, ht k x ∂(ρ : Measure X) := fun ρ ↦ by
    change (WeakDual.toStrongDual (probToWeakDualC ρ)) (∑' k : ℕ, ht k) = _
    rw [(WeakDual.toStrongDual (probToWeakDualC ρ)).map_tsum hsum]
    rfl
  rw [h_eval_eq ν, h_eval_eq μ]
  refine (h_eval_sum ν).tsum_lt_tsum (i := n) (fun k ↦ ?_) ?_ (h_eval_sum μ)
  · simp only [ht, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hhn_le k ν hν) (hw_pos k).le
  · simp only [ht, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hhn_lt n ν hν_Ln) (hw_pos n)

/-- Maximizing-set singleton corollary of Jenkinson's theorem: for any continuous self-map
$T : X \to X$ on a compact metric Borel space $X$ and any $T$-ergodic Borel probability measure
$\mu$, there exists $h \in C(X, \mathbb{R})$ whose maximizing set among $T$-invariant Borel
probability measures is precisely $\{\mu\}$. -/
theorem exists_continuousMap_maximizing_set_eq_singleton_of_ergodic
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ : ProbabilityMeasure X}
    (hμ : Ergodic T (μ : Measure X)) :
    ∃ h : C(X, ℝ),
      {ν : ProbabilityMeasure X |
        MeasurePreserving T (ν : Measure X) (ν : Measure X) ∧
          ∫ x, h x ∂(ν : Measure X) =
            sSup ((fun ρ : ProbabilityMeasure X ↦ ∫ x, h x ∂(ρ : Measure X)) ''
              {ρ : ProbabilityMeasure X |
                MeasurePreserving T (ρ : Measure X) (ρ : Measure X)})} =
        {μ} := by
  obtain ⟨h, hh⟩ := exists_continuousMap_unique_maximizer_of_ergodic hT hμ
  refine ⟨h, ?_⟩
  let S : Set ℝ :=
    (fun ρ : ProbabilityMeasure X ↦ ∫ x, h x ∂(ρ : Measure X)) ''
      {ρ : ProbabilityMeasure X | MeasurePreserving T (ρ : Measure X) (ρ : Measure X)}
  have h_ub : ∀ x ∈ S, x ≤ ∫ y, h y ∂(μ : Measure X) := by
    rintro _ ⟨ρ, hρ, rfl⟩
    rcases eq_or_ne ρ μ with rfl | hne
    · exact le_rfl
    · exact (hh ρ hρ hne).le
  have hsup : sSup S = ∫ x, h x ∂(μ : Measure X) := by
    refine le_antisymm (csSup_le ⟨_, ⟨μ, hμ.toMeasurePreserving, rfl⟩⟩ h_ub) ?_
    exact le_csSup ⟨∫ y, h y ∂(μ : Measure X), h_ub⟩ ⟨μ, hμ.toMeasurePreserving, rfl⟩
  ext ν
  simp only [mem_ofPred_eq, mem_singleton_iff]
  rw [hsup]
  refine ⟨fun ⟨hν_mp, hν_eq⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact absurd hν_eq (hh ν hν_mp hne).ne
  · rintro rfl
    exact ⟨hμ.toMeasurePreserving, rfl⟩

end UniqueMaximizer

/-! ### `[Nontrivial]` positive and ergodicity-sharpness witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for Jenkinson's unique-maximizer theorem: on `Bool` with
`T = id`, the Dirac probability measure $\delta_{\mathrm{true}}$ is ergodic and uniquely maximized
by $h(b) = \mathbf{1}_{b = \mathrm{true}}$. -/
theorem exists_nontrivial_ergodic_unique_maximizer_bool :
    ∃ (μ : ProbabilityMeasure Bool) (h : C(Bool, ℝ)),
      Nontrivial Bool ∧ Ergodic (id : Bool → Bool) (μ : Measure Bool) ∧
        (∀ ν : ProbabilityMeasure Bool,
          MeasurePreserving id (ν : Measure Bool) (ν : Measure Bool) → ν ≠ μ →
            ∫ x, h x ∂(ν : Measure Bool) < ∫ x, h x ∂(μ : Measure Bool)) := by
  let μ : ProbabilityMeasure Bool := ⟨Measure.dirac true, Measure.dirac.isProbabilityMeasure⟩
  let h : C(Bool, ℝ) := ⟨fun b ↦ if b then (1 : ℝ) else 0, continuous_of_discreteTopology⟩
  have hErg : Ergodic (id : Bool → Bool) (μ : Measure Bool) := by
    refine ⟨MeasurePreserving.id _, ⟨fun s _ _ ↦ ?_⟩⟩
    rw [eventuallyEmptyOrUniv_iff]
    by_cases htrue : true ∈ s
    · left
      rw [ae_iff]
      exact measure_mono_null (t := ({false} : Set Bool)) (fun b hb ↦ by cases b <;> simp_all)
        (by simp [μ, Measure.dirac_apply'])
    · right
      rw [ae_iff]
      exact measure_mono_null (t := ({false} : Set Bool)) (fun b hb ↦ by cases b <;> simp_all)
        (by simp [μ, Measure.dirac_apply'])
  refine ⟨μ, h, inferInstance, hErg, fun ν _ hν_ne ↦ ?_⟩
  have hint_μ : ∫ x, h x ∂(μ : Measure Bool) = 1 := by
    change ∫ x, h x ∂(Measure.dirac true) = 1
    simp [h]
  have hint_ν : ∫ x, h x ∂(ν : Measure Bool) = (ν : Measure Bool).real {true} := by
    have hcon : (fun x : Bool ↦ h x) = ({true} : Set Bool).indicator (fun _ ↦ (1 : ℝ)) := by
      ext b
      cases b <;> simp [h]
    rw [hcon, integral_indicator (measurableSet_singleton true), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_def]
  rw [hint_μ, hint_ν]
  have hne_one : (ν : Measure Bool) {true} ≠ 1 := by
    intro h1
    apply hν_ne
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have h0 : (ν : Measure Bool) {false} = 0 := by
      have hcompl := measure_compl (measurableSet_singleton true)
        (measure_ne_top (ν : Measure Bool) {true})
      have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
      rw [hc, h1, measure_univ, tsub_self] at hcompl
      exact hcompl
    simp only [μ, ProbabilityMeasure.coe_mk, Measure.dirac_apply' _ hs]
    by_cases htrue : true ∈ s
    · rw [Set.indicator_of_mem htrue, Pi.one_apply]
      have hsub : sᶜ ⊆ ({false} : Set Bool) := fun b hb ↦ by
        cases b
        · rfl
        · exact absurd htrue hb
      have hsc0 : (ν : Measure Bool) sᶜ = 0 := measure_mono_null hsub h0
      have hcs := measure_compl hs (measure_ne_top (ν : Measure Bool) s)
      rw [hsc0, measure_univ] at hcs
      have hsub_eq : (ν : Measure Bool) s = 1 - (1 - (ν : Measure Bool) s) := by
        rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
      rw [hsub_eq, ← hcs, tsub_zero]
    · rw [Set.indicator_of_notMem htrue]
      have hsub : s ⊆ ({false} : Set Bool) := fun b hb ↦ by
        cases b
        · rfl
        · exact absurd hb htrue
      exact measure_mono_null hsub h0
  have hle : (ν : Measure Bool) {true} ≤ 1 := prob_le_one
  have hlt : (ν : Measure Bool) {true} < 1 := lt_of_le_of_ne hle hne_one
  have hlt_real := ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
  simpa [measureReal_def] using hlt_real

/-- Sharpness `[Nontrivial]` witness showing ergodicity cannot be dropped from Jenkinson's
theorem: on `Bool` with `T = id`, the non-ergodic invariant probability measure
$\frac{1}{2}\delta_{\mathrm{true}} + \frac{1}{2}\delta_{\mathrm{false}}$ is not uniquely
maximized by any continuous observable $h \in C(\mathrm{Bool}, \mathbb{R})$. -/
theorem exists_nontrivial_nonergodic_not_uniquely_maximized_bool :
    ∃ μ : ProbabilityMeasure Bool,
      Nontrivial Bool ∧
        MeasurePreserving (id : Bool → Bool) (μ : Measure Bool) (μ : Measure Bool) ∧
        ¬ Ergodic (id : Bool → Bool) (μ : Measure Bool) ∧
        (∀ h : C(Bool, ℝ), ∃ ν : ProbabilityMeasure Bool,
          MeasurePreserving (id : Bool → Bool) (ν : Measure Bool) (ν : Measure Bool) ∧
            ν ≠ μ ∧ ∫ x, h x ∂(μ : Measure Bool) ≤ ∫ x, h x ∂(ν : Measure Bool)) := by
  let μ_meas : Measure Bool :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
  have hμ_prob : IsProbabilityMeasure μ_meas := by
    refine ⟨?_⟩
    simp only [μ_meas, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let μ : ProbabilityMeasure Bool := ⟨μ_meas, hμ_prob⟩
  have hnot_erg : ¬ Ergodic (id : Bool → Bool) (μ : Measure Bool) := by
    intro hE
    have hval : (μ : Measure Bool) {false} = (2 : ℝ≥0∞)⁻¹ := by
      simp [μ, μ_meas, Measure.dirac_apply']
    rcases hE.prob_eq_zero_or_one (s := {false}) (measurableSet_singleton false).nullMeasurableSet
        Filter.EventuallyEqSet.rfl with h0 | h1
    · rw [hval] at h0
      exact ENNReal.inv_ne_zero.mpr (by norm_num) h0
    · rw [hval] at h1
      have h2 : (2 : ℝ≥0∞)⁻¹ * 2 = 1 * 2 := congrArg (· * 2) h1
      rw [ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at h2
      norm_num at h2
  refine ⟨μ, inferInstance, MeasurePreserving.id _, hnot_erg, fun h ↦ ?_⟩
  have hint_μ : ∫ x, h x ∂(μ : Measure Bool) = (h true + h false) / 2 := by
    change ∫ x, h x ∂μ_meas = _
    have h1 : Integrable h (Measure.dirac true) := integrable_dirac (by simp)
    have h2 : Integrable h (Measure.dirac false) := integrable_dirac (by simp)
    rw [integral_add_measure (h1.smul_measure (by norm_num)) (h2.smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' (⇑h) true h.continuous.stronglyMeasurable,
      integral_dirac' (⇑h) false h.continuous.stronglyMeasurable]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  rcases le_or_gt (h false) (h true) with hle | hlt
  · let ν : ProbabilityMeasure Bool := ⟨Measure.dirac true, Measure.dirac.isProbabilityMeasure⟩
    refine ⟨ν, MeasurePreserving.id _, ?_, ?_⟩
    · intro heq
      have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {false}) heq
      simp only [ν, μ, μ_meas, ProbabilityMeasure.coe_mk, add_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton false),
        Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, Set.indicator_of_notMem,
        mul_zero, Set.indicator_of_mem, Pi.one_apply, mul_one, zero_add] at hval
      exact ENNReal.inv_ne_zero.mpr (by norm_num) hval.symm
    · have hint_ν : ∫ x, h x ∂(ν : Measure Bool) = h true := by
        change ∫ x, h x ∂(Measure.dirac true) = h true
        simp
      rw [hint_μ, hint_ν]
      linarith
  · let ν : ProbabilityMeasure Bool := ⟨Measure.dirac false, Measure.dirac.isProbabilityMeasure⟩
    refine ⟨ν, MeasurePreserving.id _, ?_, ?_⟩
    · intro heq
      have hval := congrArg (fun m : ProbabilityMeasure Bool ↦ (m : Measure Bool) {true}) heq
      simp only [ν, μ, μ_meas, ProbabilityMeasure.coe_mk, add_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton true),
        Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, Set.indicator_of_notMem,
        mul_zero, Set.indicator_of_mem, Pi.one_apply, mul_one, add_zero] at hval
      exact ENNReal.inv_ne_zero.mpr (by norm_num) hval.symm
    · have hint_ν : ∫ x, h x ∂(ν : Measure Bool) = h false := by
        change ∫ x, h x ∂(Measure.dirac false) = h false
        simp
      rw [hint_μ, hint_ν]
      linarith

end Witnesses

end Dynamics

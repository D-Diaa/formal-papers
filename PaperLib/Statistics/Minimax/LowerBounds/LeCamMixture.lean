module

public import PaperLib.InformationTheory.KullbackLeibler.ChiSqTensorization
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Probability.Decision.Risk.Defs
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Minimax Risk, Reduction to Testing, and Le Cam Two-Point and Convex-Hull Bounds

This module develops the foundational decision-theoretic framework for minimax estimation lower
bounds over arbitrary parameter spaces `Θ` and families of probability measures `P : Θ → Measure X`,
together with the general reduction from estimation to multi-way hypothesis testing and Le Cam's
two-point and convex-hull mixture lower bounds.

## Conventions

In `Mathlib` and `TauCeti`, `MeasureTheory.tvDist μ ν` denotes the $L^1$ total variation distance
$\int |d\mu - d\nu| = 2 \sup_A |\mu(A) - \nu(A)| \in [0, 2]$ for probability measures $\mu, \nu$.
Thus the classical probabilistic total variation distance $\mathrm{TV}(\mu, \nu) =
\sup_A |\mu(A) - \nu(A)| \in [0, 1]$ is `MeasureTheory.tvDist μ ν / 2`. All bounds below are
stated directly in terms of `tvDist μ ν / 2`, `InformationTheory.klDiv`,
`InformationTheory.hellingerAffinity`, and `InformationTheory.chiSqDiv`.

## Main declarations

* `Statistics.MinimaxBounds.metricLoss`, `Statistics.MinimaxBounds.estimatorRisk`,
  `Statistics.MinimaxBounds.maxRisk`, `Statistics.MinimaxBounds.minimaxRisk`: decision-theoretic
  minimax risk for measurable deterministic estimators over arbitrary indexed families of
  probability measures and losses `L : Θ → A → ℝ≥0∞` (including monotone pseudo-metric losses
  `Φ ∘ dist`).
* `Statistics.MinimaxBounds.randomizedRisk`, `Statistics.MinimaxBounds.randomizedMinimaxRisk`,
  `Statistics.MinimaxBounds.randomizedMinimaxRisk_le_minimaxRisk`,
  `Statistics.MinimaxBounds.randomizedMinimaxRisk_eq_probabilityTheory_minimaxRisk`: randomized
  Markov-kernel minimax risk and exact bridge to `ProbabilityTheory.minimaxRisk`.
* `Statistics.MinimaxBounds.minDistDecoder`, `Statistics.MinimaxBounds.measurable_minDistDecoder`,
  `Statistics.MinimaxBounds.reduction_to_testing`,
  `Statistics.MinimaxBounds.minimaxRisk_ge_of_testing_lower`: measurable minimum-distance decoder
  and general reduction from estimation under a $2\delta$-packing to $M$-way testing.
* `Statistics.MinimaxBounds.one_sub_half_tvDist_le_measureReal_compl_add`,
  `Statistics.MinimaxBounds.hellingerAffinity_pi`, `Statistics.MinimaxBounds.klDiv_pi`: sharp
  two-point testing inequality and finite-product tensorization for Hellinger affinity and KL
  divergence.
* `Statistics.MinimaxBounds.leCam_twoPoint_tv`, `Statistics.MinimaxBounds.leCam_twoPoint_kl`,
  `Statistics.MinimaxBounds.leCam_twoPoint_bretagnolleHuber`,
  `Statistics.MinimaxBounds.leCam_twoPoint_hellinger_product`,
  `Statistics.MinimaxBounds.leCam_twoPoint_chiSq_product`: Le Cam's two-point minimax lower bounds
  in total variation, KL-Pinsker, Bretagnolle–Huber, $n$-sample Hellinger product, and $n$-sample
  $\chi^2$ product forms.
* `Statistics.MinimaxBounds.finsetMixture`, `Statistics.MinimaxBounds.leCam_convexHull_mixture_tv`,
  `Statistics.MinimaxBounds.leCam_convexHull_mixture_chiSq`: Le Cam's two-mixture convex-hull
  minimax lower bounds for composite hypotheses in total variation and $\chi^2$-divergence forms.
* `Statistics.MinimaxBounds.exists_leCam_gaussian_witness`,
  `Statistics.MinimaxBounds.exists_leCam_mixture_bernoulli_witness`: concrete non-vacuity witnesses
  for Gaussian location estimation and two-mixture Bernoulli testing.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal

namespace Statistics.MinimaxBounds

/-! ### Decision-Theoretic Minimax Risk Framework -/

section MinimaxRiskDefs

variable {Θ X A E : Type*}

/-- Non-negative extended-real loss induced by composing a scalar loss `Φ : ℝ → ℝ` with the
pseudo-metric distance to a functional `ψ : Θ → E`. -/
noncomputable def metricLoss [PseudoMetricSpace E]
    (Φ : ℝ → ℝ) (ψ : Θ → E) (θ : Θ) (a : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Φ (dist a (ψ θ)))

theorem metricLoss_def [PseudoMetricSpace E] (Φ : ℝ → ℝ) (ψ : Θ → E) (θ : Θ) (a : E) :
    metricLoss Φ ψ θ a = ENNReal.ofReal (Φ (dist a (ψ θ))) := by rfl

@[simp]
theorem metricLoss_self [PseudoMetricSpace E] (Φ : ℝ → ℝ) (ψ : Θ → E) (θ : Θ) :
    metricLoss Φ ψ θ (ψ θ) = ENNReal.ofReal (Φ 0) := by
  simp [metricLoss_def]

theorem metricLoss_le_of_le_dist [PseudoMetricSpace E] {Φ : ℝ → ℝ}
    (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E) (θ : Θ) (a : E) {δ : ℝ}
    (hδ : 0 ≤ δ) (hdist : δ ≤ dist a (ψ θ)) :
    ENNReal.ofReal (Φ δ) ≤ metricLoss Φ ψ θ a := by
  rw [metricLoss_def]
  exact ENNReal.ofReal_le_ofReal (hΦ hδ dist_nonneg hdist)

/-- Expected loss (risk) of a deterministic estimator `T : X → A` at parameter `θ` under the
distribution `P θ`. -/
noncomputable def estimatorRisk [MeasurableSpace X]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (T : X → A) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ x, L θ (T x) ∂(P θ)

theorem estimatorRisk_def [MeasurableSpace X]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (T : X → A) (θ : Θ) :
    estimatorRisk P L T θ = ∫⁻ x, L θ (T x) ∂(P θ) := by rfl

/-- Worst-case risk of a deterministic estimator `T : X → A` over all parameters `θ : Θ`. -/
noncomputable def maxRisk [MeasurableSpace X]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (T : X → A) : ℝ≥0∞ :=
  ⨆ θ : Θ, estimatorRisk P L T θ

theorem maxRisk_def [MeasurableSpace X]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (T : X → A) :
    maxRisk P L T = ⨆ θ : Θ, estimatorRisk P L T θ := by rfl

theorem estimatorRisk_le_maxRisk [MeasurableSpace X]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (T : X → A) (θ : Θ) :
    estimatorRisk P L T θ ≤ maxRisk P L T :=
  le_iSup (estimatorRisk P L T) θ

/-- The minimax risk of an estimation problem `(P, L)`, defined as the infimum over all measurable
estimators `T : X → A` of the worst-case risk `⨆ θ, ∫⁻ x, L θ (T x) ∂(P θ)`. -/
noncomputable def minimaxRisk [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (T : X → A) (_ : Measurable T), maxRisk P L T

theorem minimaxRisk_def [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) :
    minimaxRisk P L = ⨅ (T : X → A) (_ : Measurable T), maxRisk P L T := by rfl

theorem minimaxRisk_le_maxRisk [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) {T : X → A} (hT : Measurable T) :
    minimaxRisk P L ≤ maxRisk P L T :=
  iInf₂_le T hT

theorem le_minimaxRisk_iff [MeasurableSpace X] [MeasurableSpace A]
    {P : Θ → Measure X} {L : Θ → A → ℝ≥0∞} {c : ℝ≥0∞} :
    c ≤ minimaxRisk P L ↔ ∀ T : X → A, Measurable T → c ≤ maxRisk P L T := by
  simp [minimaxRisk_def]

/-- Expected loss of a randomized estimator (Markov kernel) `κ : Kernel X A` at parameter `θ`. -/
noncomputable def randomizedRisk [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (κ : Kernel X A) (θ : Θ) : ℝ≥0∞ :=
  ∫⁻ a, L θ a ∂(κ ∘ₘ P θ)

theorem randomizedRisk_def [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) (κ : Kernel X A) (θ : Θ) :
    randomizedRisk P L κ θ = ∫⁻ a, L θ a ∂(κ ∘ₘ P θ) := by rfl

/-- Minimax risk over all randomized estimators (Markov kernels) `κ : Kernel X A`. -/
noncomputable def randomizedMinimaxRisk [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (κ : Kernel X A) (_ : IsMarkovKernel κ), ⨆ θ : Θ, randomizedRisk P L κ θ

theorem randomizedMinimaxRisk_def [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞) :
    randomizedMinimaxRisk P L =
      ⨅ (κ : Kernel X A) (_ : IsMarkovKernel κ), ⨆ θ : Θ, randomizedRisk P L κ θ := by rfl

/-- Deterministic measurable estimators are a special case of Markov kernels, so the randomized
minimax risk is always bounded above by the deterministic minimax risk when `L θ` is measurable. -/
theorem randomizedMinimaxRisk_le_minimaxRisk [MeasurableSpace X] [MeasurableSpace A]
    (P : Θ → Measure X) (L : Θ → A → ℝ≥0∞)
    (hL : ∀ θ, Measurable (L θ)) :
    randomizedMinimaxRisk P L ≤ minimaxRisk P L := by
  rw [minimaxRisk_def]
  refine le_iInf₂ fun T hT ↦ ?_
  refine iInf₂_le_of_le (Kernel.deterministic T hT) inferInstance ?_
  refine iSup_mono fun θ ↦ ?_
  rw [randomizedRisk_def, estimatorRisk_def, Measure.deterministic_comp_eq_map,
    lintegral_map (hL θ) hT]

/-- When `P : Kernel Θ X` is a Markov/measurable kernel on a measurable parameter space `Θ`,
`randomizedMinimaxRisk` coincides identically with `Mathlib`'s `ProbabilityTheory.minimaxRisk`. -/
theorem randomizedMinimaxRisk_eq_probabilityTheory_minimaxRisk
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace A]
    (P : Kernel Θ X) (L : Θ → A → ℝ≥0∞) :
    randomizedMinimaxRisk (fun θ ↦ P θ) L = ProbabilityTheory.minimaxRisk L P := by
  rw [randomizedMinimaxRisk_def, ProbabilityTheory.minimaxRisk]
  refine iInf_congr fun κ ↦ iInf_congr fun _ ↦ iSup_congr fun θ ↦ ?_
  rw [randomizedRisk_def, Kernel.comp_apply]

end MinimaxRiskDefs

/-! ### Minimum-Distance Decoder and Reduction from Estimation to Testing -/

section TestingReduction

variable {Θ X E : Type*}

private lemma exists_min_dist {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    (ψ : Fin M → E) (a : E) :
    (Finset.univ.filter fun j : Fin M ↦ ∀ k : Fin M, dist a (ψ j) ≤ dist a (ψ k)).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun k : Fin M ↦ dist a (ψ k))
    Finset.univ_nonempty
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ hj k (Finset.mem_univ _)⟩⟩

/-- Canonical minimum-distance decoder from a pseudo-metric space `E` to `Fin M`, breaking ties
in favor of the smallest index `j : Fin M`. -/
noncomputable def minDistDecoder {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    (ψ : Fin M → E) (a : E) : Fin M :=
  (Finset.univ.filter fun j : Fin M ↦ ∀ k : Fin M, dist a (ψ j) ≤ dist a (ψ k)).min'
    (exists_min_dist ψ a)

theorem minDistDecoder_le {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    (ψ : Fin M → E) (a : E) (k : Fin M) :
    dist a (ψ (minDistDecoder ψ a)) ≤ dist a (ψ k) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (exists_min_dist ψ a))).2 k

theorem minDistDecoder_eq_iff {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    (ψ : Fin M → E) (a : E) (j : Fin M) :
    minDistDecoder ψ a = j ↔
      (∀ k : Fin M, dist a (ψ j) ≤ dist a (ψ k)) ∧
      (∀ i : Fin M, i < j → dist a (ψ j) < dist a (ψ i)) := by
  set S := Finset.univ.filter fun m : Fin M ↦ ∀ k : Fin M, dist a (ψ m) ≤ dist a (ψ k)
  constructor
  · intro hj
    have hjS : j ∈ S := hj ▸ Finset.min'_mem S (exists_min_dist ψ a)
    refine ⟨(Finset.mem_filter.mp hjS).2, fun i hij ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦
      le_trans hle ((Finset.mem_filter.mp hjS).2 k)⟩
    have hmin : j ≤ i := hj ▸ Finset.min'_le S i hiS
    exact not_lt_of_ge hmin hij
  · rintro ⟨hmin, hstrict⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin⟩
    apply le_antisymm
    · exact Finset.min'_le S j hjS
    · by_contra hlt
      push Not at hlt
      have hmem := Finset.mem_filter.mp (Finset.min'_mem S (exists_min_dist ψ a))
      exact not_lt_of_ge (hmem.2 j) (hstrict _ hlt)

/-- The canonical minimum-distance decoder is always Borel measurable on any pseudo-metric space
equipped with `[OpensMeasurableSpace E]`. -/
theorem measurable_minDistDecoder {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (ψ : Fin M → E) :
    Measurable (minDistDecoder ψ) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion s.to_countable fun j _ ↦ ?_
  have hpre : minDistDecoder ψ ⁻¹' {j} =
      (⋂ k : Fin M, {a : E | dist a (ψ j) ≤ dist a (ψ k)}) ∩
      (⋂ i ∈ Finset.univ.filter (· < j), {a : E | dist a (ψ j) < dist a (ψ i)}) := by
    ext a
    simp [minDistDecoder_eq_iff]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun k ↦ ?_
    exact (isClosed_le (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet
  · refine MeasurableSet.biInter (Set.to_countable _) fun i _ ↦ ?_
    exact (isOpen_lt (continuous_id.dist continuous_const)
      (continuous_id.dist continuous_const)).measurableSet

/-- Triangle-inequality separation for the minimum-distance decoder: if the hypotheses are
`2δ`-separated, then decoding to an index `k ≠ j` forces `δ ≤ dist a (ψ j)`. -/
theorem dist_ge_of_minDistDecoder_ne {M : ℕ} [NeZero M] [PseudoMetricSpace E]
    {ψ : Fin M → E} {δ : ℝ} (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ j) (ψ k))
    {a : E} {j : Fin M} (hne : minDistDecoder ψ a ≠ j) :
    δ ≤ dist a (ψ j) := by
  set k := minDistDecoder ψ a
  have h1 : 2 * δ ≤ dist (ψ j) (ψ k) := hsep j k (Ne.symm hne)
  have h2 : dist (ψ j) (ψ k) ≤ dist (ψ j) a + dist a (ψ k) := dist_triangle _ _ _
  have h3 : dist a (ψ k) ≤ dist a (ψ j) := minDistDecoder_le ψ a j
  rw [dist_comm (ψ j) a] at h2
  linarith

/-- Pointwise Markov reduction from estimation risk to testing error probability for a
`2δ`-separated family of hypotheses. -/
theorem mul_measure_minDistDecoder_ne_le_estimatorRisk {M : ℕ} [NeZero M]
    [MeasurableSpace X] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Θ → Measure X) (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0))
    (ψ : Θ → E) (θ : Fin M → Θ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    {T : X → E} (hT : Measurable T) (j : Fin M) :
    ENNReal.ofReal (Φ δ) * P (θ j) {x | minDistDecoder (ψ ∘ θ) (T x) ≠ j} ≤
      estimatorRisk P (metricLoss Φ ψ) T (θ j) := by
  set s : Set X := {x | minDistDecoder (ψ ∘ θ) (T x) ≠ j}
  have hs : MeasurableSet s :=
    ((measurable_minDistDecoder (ψ ∘ θ)).comp hT) (MeasurableSet.of_discrete (s := {j}ᶜ))
  calc ENNReal.ofReal (Φ δ) * P (θ j) s
      = ∫⁻ _ in s, ENNReal.ofReal (Φ δ) ∂(P (θ j)) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ x in s, metricLoss Φ ψ (θ j) (T x) ∂(P (θ j)) := by
          refine setLIntegral_mono' hs fun x hx ↦ ?_
          exact metricLoss_le_of_le_dist hΦ ψ (θ j) (T x) hδ
            (dist_ge_of_minDistDecoder_ne hsep hx)
    _ ≤ ∫⁻ x, metricLoss Φ ψ (θ j) (T x) ∂(P (θ j)) := setLIntegral_le_lintegral _ _

/-- **General reduction from estimation to multi-way testing**: for any `2δ`-packing
`θ : Fin M → Θ` (`M ≥ 1`) and monotone loss `Φ ∘ dist`, the worst-case risk of any measurable
estimator `T` bounds from above `Φ(δ)` times the average testing error probability of
`minDistDecoder (ψ ∘ θ) ∘ T`. -/
theorem reduction_to_testing {M : ℕ} [NeZero M]
    [MeasurableSpace X] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Θ → Measure X) (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0))
    (ψ : Θ → E) (θ : Fin M → Θ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    {T : X → E} (hT : Measurable T) :
    ENNReal.ofReal (Φ δ) *
        ((M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, P (θ j) {x | minDistDecoder (ψ ∘ θ) (T x) ≠ j}) ≤
      maxRisk P (metricLoss Φ ψ) T := by
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMtop : (M : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top M
  calc ENNReal.ofReal (Φ δ) *
          ((M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, P (θ j) {x | minDistDecoder (ψ ∘ θ) (T x) ≠ j})
      = (M : ℝ≥0∞)⁻¹ *
          ∑ j : Fin M, ENNReal.ofReal (Φ δ) * P (θ j) {x | minDistDecoder (ψ ∘ θ) (T x) ≠ j} := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (Φ δ)) (M : ℝ≥0∞)⁻¹, mul_assoc, Finset.mul_sum]
    _ ≤ (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, maxRisk P (metricLoss Φ ψ) T := by
        refine mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ ?_) _
        exact le_trans (mul_measure_minDistDecoder_ne_le_estimatorRisk P Φ hΦ ψ θ hδ hsep hT j)
          (estimatorRisk_le_maxRisk P (metricLoss Φ ψ) T (θ j))
    _ = maxRisk P (metricLoss Φ ψ) T := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel hM0 hMtop, one_mul]

/-- Any uniform lower bound `c` on the average $M$-way testing error probability over all measurable
tests `Ψ : X → Fin M` immediately yields the minimax estimation lower bound
`Φ(δ) * c ≤ minimaxRisk P (metricLoss Φ ψ)`. -/
theorem minimaxRisk_ge_of_testing_lower {M : ℕ} [NeZero M]
    [MeasurableSpace X] [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Θ → Measure X) (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0))
    (ψ : Θ → E) (θ : Fin M → Θ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ j k : Fin M, j ≠ k → 2 * δ ≤ dist (ψ (θ j)) (ψ (θ k)))
    {c : ℝ≥0∞}
    (htest : ∀ Ψ : X → Fin M, Measurable Ψ →
      c ≤ (M : ℝ≥0∞)⁻¹ * ∑ j : Fin M, P (θ j) {x | Ψ x ≠ j}) :
    ENNReal.ofReal (Φ δ) * c ≤ minimaxRisk P (metricLoss Φ ψ) := by
  rw [le_minimaxRisk_iff]
  intro T hT
  have hΨ : Measurable (fun x ↦ minDistDecoder (ψ ∘ θ) (T x)) :=
    (measurable_minDistDecoder (ψ ∘ θ)).comp hT
  exact le_trans (mul_le_mul_right (htest _ hΨ) _)
    (reduction_to_testing P Φ hΦ ψ θ hδ hsep hT)

end TestingReduction

/-! ### Sharp Two-Point Testing Inequalities and Product Tensorization -/

section TestingAndTensorization

variable {X : Type*} [MeasurableSpace X]

/-- Sharp eventwise bound by the probabilistic total variation distance `tvDist μ ν / 2`:
for probability measures `μ, ν` and measurable `s`, `μ.real s - ν.real s ≤ tvDist μ ν / 2`. -/
theorem measureReal_sub_le_half_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ tvDist μ ν / 2 := by
  have hmass : μ Set.univ = ν Set.univ := by simp
  have hetv := etvDist_eq_two_mul_iSup_sub (μ := μ) (ν := ν) hmass
  have hsub : μ s - ν s ≤ ⨆ (A : Set X) (_ : MeasurableSet A), μ A - ν A :=
    le_iSup₂_of_le s hs le_rfl
  have hle : 2 * (μ s - ν s) ≤ etvDist μ ν := by
    rw [hetv]
    exact mul_le_mul_right hsub 2
  have htoReal : (2 * (μ s - ν s)).toReal ≤ (etvDist μ ν).toReal :=
    ENNReal.toReal_mono (etvDist_ne_top μ ν) hle
  rw [ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at htoReal
  have htv : (etvDist μ ν).toReal = tvDist μ ν := by
    rw [← ofReal_tvDist μ ν, ENNReal.toReal_ofReal tvDist_nonneg]
  rw [htv] at htoReal
  by_cases hμν : ν s ≤ μ s
  · rw [ENNReal.toReal_sub_of_le hμν (measure_ne_top μ s)] at htoReal
    change 2 * (μ.real s - ν.real s) ≤ tvDist μ ν at htoReal
    linarith
  · push Not at hμν
    have hlt : μ.real s ≤ ν.real s :=
      ENNReal.toReal_mono (measure_ne_top ν s) (le_of_lt hμν)
    have hnn : 0 ≤ tvDist μ ν := tvDist_nonneg
    linarith

/-- Sharp symmetric eventwise total variation bound `|μ.real s - ν.real s| ≤ tvDist μ ν / 2`. -/
theorem abs_measureReal_sub_le_half_tvDist (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    |μ.real s - ν.real s| ≤ tvDist μ ν / 2 := by
  rw [abs_sub_le_iff]
  refine ⟨measureReal_sub_le_half_tvDist μ ν hs, ?_⟩
  rw [tvDist_comm]
  exact measureReal_sub_le_half_tvDist ν μ hs

/-- **Le Cam's fundamental two-point testing inequality**: for any probability measures `μ, ν` and
measurable acceptance region `s`, `1 - tvDist μ ν / 2 ≤ μ.real sᶜ + ν.real s`. -/
theorem one_sub_half_tvDist_le_measureReal_compl_add (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set X} (hs : MeasurableSet s) :
    1 - tvDist μ ν / 2 ≤ μ.real sᶜ + ν.real s := by
  have hcompl : μ.real sᶜ = 1 - μ.real s := by
    rw [measureReal_def, prob_compl_eq_one_sub hs,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  have hsub := measureReal_sub_le_half_tvDist μ ν hs
  linarith

/-- Pinsker form of two-point testing: `tvDist μ ν / 2 ≤ √((klDiv μ ν).toReal / 2)`. -/
theorem half_tvDist_le_sqrt_half_klDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    tvDist μ ν / 2 ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := by
  have hsq : etvDist μ ν ^ 2 ≤ 2 * klDiv μ ν := TauCeti.etvDist_sq_le_two_mul_klDiv
  have hsqR : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin) hsq
    rw [ENNReal.toReal_pow, ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← ofReal_tvDist μ ν, ENNReal.toReal_ofReal tvDist_nonneg] at h1
    exact h1
  have hdiv : (tvDist μ ν / 2) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by nlinarith
  calc tvDist μ ν / 2
      = Real.sqrt ((tvDist μ ν / 2) ^ 2) :=
        (Real.sqrt_sq (div_nonneg tvDist_nonneg (by norm_num))).symm
    _ ≤ Real.sqrt ((klDiv μ ν).toReal / 2) := Real.sqrt_le_sqrt hdiv

/-- Hellinger affinity upper bound on the probabilistic total variation distance:
`tvDist μ ν / 2 ≤ √(1 - hellingerAffinity μ ν ^ 2)`. -/
theorem half_tvDist_le_sqrt_one_sub_sq_hellingerAffinity (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 ≤ Real.sqrt (1 - hellingerAffinity μ ν ^ 2) := by
  have hsq := tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity (μ := μ) (ν := ν)
  have hdiv : (tvDist μ ν / 2) ^ 2 ≤ 1 - hellingerAffinity μ ν ^ 2 := by nlinarith
  calc tvDist μ ν / 2
      = Real.sqrt ((tvDist μ ν / 2) ^ 2) :=
        (Real.sqrt_sq (div_nonneg tvDist_nonneg (by norm_num))).symm
    _ ≤ Real.sqrt (1 - hellingerAffinity μ ν ^ 2) := Real.sqrt_le_sqrt hdiv

private lemma exp_neg_half_renyiDiv_half {Y : Type*} [MeasurableSpace Y]
    (P Q : Measure Y) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) * (renyiDiv (1 / 2) P Q : EReal)) =
      ENNReal.ofReal (hellingerAffinity P Q) := by
  have h0 : (1 / 2 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩
  have h1 : (1 / 2 : ℝ≥0∞) ≠ 1 := by
    intro h
    have := congr_arg ENNReal.toReal h
    norm_num at this
  have htop : (1 / 2 : ℝ≥0∞) ≠ ∞ := by simp
  have h := exp_mul_renyiDiv (μ := P) (ν := Q) h0 h1 htop
  have htr : ((1 / 2 : ℝ≥0∞).toReal - 1) = -(2⁻¹ : ℝ) := by norm_num
  have htr2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [htr, htr2, ← ehellingerAffinity_def, ehellingerAffinity_eq_ofReal_hellingerAffinity] at h
  exact h

private lemma exp_neg_half_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) * ((∑ i ∈ s, f i : ℝ≥0∞) : EReal)) =
      ∏ i ∈ s, EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) * (f i : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, EReal.coe_ennreal_add]
    have hc : ((-(2⁻¹ : ℝ) : ℝ) : EReal) < 0 := by norm_cast; norm_num
    by_cases hfa : f a = ∞
    · have hsum : ((f a : EReal) + ((∑ i ∈ s, f i : ℝ≥0∞) : EReal)) = ⊤ := by
        rw [hfa]; exact EReal.top_add_of_ne_bot (EReal.coe_ennreal_ne_bot _)
      rw [hsum, hfa, EReal.coe_ennreal_top]
      have hmul : ((-(2⁻¹ : ℝ) : ℝ) : EReal) * ⊤ = ⊥ := EReal.mul_top_of_neg hc
      rw [hmul, EReal.exp_bot, zero_mul]
    · by_cases hfs : ∑ i ∈ s, f i = ∞
      · have hsum : ((f a : EReal) + ((∑ i ∈ s, f i : ℝ≥0∞) : EReal)) = ⊤ := by
          rw [hfs]; exact EReal.add_top_of_ne_bot (EReal.coe_ennreal_ne_bot _)
        rw [hsum, ← ih, hfs, EReal.coe_ennreal_top]
        have hmul : ((-(2⁻¹ : ℝ) : ℝ) : EReal) * ⊤ = ⊥ := EReal.mul_top_of_neg hc
        rw [hmul, EReal.exp_bot, mul_zero]
      · have hfa' : (f a : EReal) = ((f a).toReal : EReal) := by
          rw [← EReal.coe_ennreal_toReal hfa]
        have hfs' : ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ((∑ i ∈ s, f i).toReal : EReal) := by
          rw [← EReal.coe_ennreal_toReal hfs]
        rw [← ih, hfa', hfs']
        norm_cast
        rw [mul_add, EReal.exp_coe, EReal.exp_coe, EReal.exp_coe, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- **Multiplicative tensorization of Hellinger affinity on finite product spaces**:
for any finite family of probability measures `(μ_i)` and `(ν_i)`,
`hellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i, hellingerAffinity (μ i) (ν i)`. -/
theorem hellingerAffinity_pi.{u, v} {ι : Type u} [Fintype ι] {Y : ι → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    hellingerAffinity (Measure.pi μ) (Measure.pi ν) = ∏ i : ι, hellingerAffinity (μ i) (ν i) := by
  have hofReal :
      ENNReal.ofReal (hellingerAffinity (Measure.pi μ) (Measure.pi ν)) =
        ENNReal.ofReal (∏ i : ι, hellingerAffinity (μ i) (ν i)) := by
    calc ENNReal.ofReal (hellingerAffinity (Measure.pi μ) (Measure.pi ν))
        = EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) *
            (renyiDiv (1 / 2) (Measure.pi μ) (Measure.pi ν) : EReal)) :=
            (exp_neg_half_renyiDiv_half _ _).symm
      _ = EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) *
            ((∑ i : ι, renyiDiv (1 / 2) (μ i) (ν i) : ℝ≥0∞) : EReal)) := by
            rw [renyiDiv_pi μ ν (ENNReal.div_ne_zero.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩)]
      _ = ∏ i : ι, EReal.exp (((-(2⁻¹ : ℝ) : ℝ) : EReal) *
            (renyiDiv (1 / 2) (μ i) (ν i) : EReal)) :=
            exp_neg_half_coe_finset_sum Finset.univ _
      _ = ∏ i : ι, ENNReal.ofReal (hellingerAffinity (μ i) (ν i)) := by
            simp only [exp_neg_half_renyiDiv_half]
      _ = ENNReal.ofReal (∏ i : ι, hellingerAffinity (μ i) (ν i)) :=
            (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (Finset.prod_nonneg fun i _ ↦ hellingerAffinity_nonneg (μ i) (ν i))).mp hofReal

/-- $n$-fold i.i.d. product power identity for Hellinger affinity:
`hellingerAffinity (P^{\otimes n}) (Q^{\otimes n}) = hellingerAffinity P Q ^ n`. -/
theorem hellingerAffinity_pi_const (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    hellingerAffinity (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
      hellingerAffinity μ ν ^ n := by
  rw [hellingerAffinity_pi]
  simp

/-- **Additive tensorization of Kullback–Leibler divergence on finite product spaces**:
`klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)`. -/
theorem klDiv_pi.{u, v} {ι : Type u} [Fintype ι] {Y : ι → Type v}
    [∀ i, MeasurableSpace (Y i)] (μ ν : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : ι, klDiv (μ i) (ν i) := by
  simpa only [renyiDiv_one] using renyiDiv_pi μ ν one_ne_zero

/-- $n$-fold i.i.d. product scaling for Kullback–Leibler divergence:
`klDiv (P^{\otimes n}) (Q^{\otimes n}) = n * klDiv P Q`. -/
theorem klDiv_pi_const (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) = n * klDiv μ ν := by
  rw [klDiv_pi]
  simp

end TestingAndTensorization

/-! ### Le Cam's Convex-Hull Mixture and Two-Point Minimax Lower Bounds -/

section LeCamBounds

variable {Θ X E : Type*} [MeasurableSpace X] [PseudoMetricSpace E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Finite convex mixture of probability measures `∑ i ∈ s, w i • P i`. -/
noncomputable def finsetMixture {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (P : ι → Measure X) : Measure X :=
  ∑ i ∈ s, (w i : ℝ≥0∞) • P i

theorem finsetMixture_def {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) (P : ι → Measure X) :
    finsetMixture s w P = ∑ i ∈ s, (w i : ℝ≥0∞) • P i := by rfl

theorem finsetMixture_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) (P : ι → Measure X)
    (A : Set X) :
    finsetMixture s w P A = ∑ i ∈ s, (w i : ℝ≥0∞) * P i A := by
  simp [finsetMixture_def]

theorem isProbabilityMeasure_finsetMixture {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0)
    (hw : ∑ i ∈ s, w i = 1) (P : ι → Measure X) [∀ i, IsProbabilityMeasure (P i)] :
    IsProbabilityMeasure (finsetMixture s w P) := by
  constructor
  rw [finsetMixture_apply]
  simp only [measure_univ, mul_one]
  exact_mod_cast hw

/-- Fundamental two-mixture risk inequality: if `Θ₀, Θ₁` are finite subsets of `Θ` whose functional
images under `ψ` are `2δ`-separated, then for every measurable estimator `T`, the worst-case risk
dominates `(Φ(δ) / 2) * (Pbar₀(T ∉ S₀) + Pbar₁(T ∈ S₀))` for the open `δ`-neighborhood `S₀` of
`ψ(Θ₀)`. -/
private lemma mixture_risk_ge_of_open_sep (P : Θ → Measure X)
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    {Θ₀ Θ₁ : Finset Θ} {w₀ w₁ : Θ → ℝ≥0}
    (hw₀ : ∑ θ ∈ Θ₀, w₀ θ = 1) (hw₁ : ∑ θ ∈ Θ₁, w₁ θ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ θ₀ ∈ Θ₀, ∀ θ₁ ∈ Θ₁, 2 * δ ≤ dist (ψ θ₀) (ψ θ₁))
    {T : X → E} (hT : Measurable T) :
    let S₀ : Set E := {a : E | ∃ θ₀ ∈ Θ₀, dist a (ψ θ₀) < δ}
    MeasurableSet (T ⁻¹' S₀) ∧
      ENNReal.ofReal (Φ δ / 2) *
          (finsetMixture Θ₀ w₀ P (T ⁻¹' S₀)ᶜ + finsetMixture Θ₁ w₁ P (T ⁻¹' S₀)) ≤
        maxRisk P (metricLoss Φ ψ) T := by
  intro S₀
  have hS₀_open : IsOpen S₀ := by
    have heq : S₀ = ⋃ θ₀ ∈ Θ₀, {a : E | dist a (ψ θ₀) < δ} := by ext a; simp [S₀]
    rw [heq]
    exact isOpen_biUnion fun θ₀ _ ↦ isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hmeas : MeasurableSet (T ⁻¹' S₀) := hT hS₀_open.measurableSet
  refine ⟨hmeas, ?_⟩
  have h0 : ENNReal.ofReal (Φ δ) * finsetMixture Θ₀ w₀ P (T ⁻¹' S₀)ᶜ ≤
      maxRisk P (metricLoss Φ ψ) T := by
    rw [finsetMixture_apply, Finset.mul_sum]
    calc ∑ θ₀ ∈ Θ₀, ENNReal.ofReal (Φ δ) * ((w₀ θ₀ : ℝ≥0∞) * P θ₀ (T ⁻¹' S₀)ᶜ)
        = ∑ θ₀ ∈ Θ₀, (w₀ θ₀ : ℝ≥0∞) * (ENNReal.ofReal (Φ δ) * P θ₀ (T ⁻¹' S₀)ᶜ) := by
            refine Finset.sum_congr rfl fun θ₀ _ ↦ by ring
      _ ≤ ∑ θ₀ ∈ Θ₀, (w₀ θ₀ : ℝ≥0∞) * maxRisk P (metricLoss Φ ψ) T := by
            refine Finset.sum_le_sum fun θ₀ hθ₀ ↦ mul_le_mul_right ?_ _
            refine le_trans ?_ (estimatorRisk_le_maxRisk P (metricLoss Φ ψ) T θ₀)
            rw [estimatorRisk_def]
            calc ENNReal.ofReal (Φ δ) * P θ₀ (T ⁻¹' S₀)ᶜ
                = ∫⁻ _ in (T ⁻¹' S₀)ᶜ, ENNReal.ofReal (Φ δ) ∂(P θ₀) := by rw [setLIntegral_const]
              _ ≤ ∫⁻ x in (T ⁻¹' S₀)ᶜ, metricLoss Φ ψ θ₀ (T x) ∂(P θ₀) := by
                  refine setLIntegral_mono' hmeas.compl fun x hx ↦ ?_
                  have hge : δ ≤ dist (T x) (ψ θ₀) := by
                    by_contra hlt
                    push Not at hlt
                    exact hx ⟨θ₀, hθ₀, hlt⟩
                  exact metricLoss_le_of_le_dist hΦ ψ θ₀ (T x) hδ hge
              _ ≤ ∫⁻ x, metricLoss Φ ψ θ₀ (T x) ∂(P θ₀) := setLIntegral_le_lintegral _ _
      _ = maxRisk P (metricLoss Φ ψ) T := by
            rw [← Finset.sum_mul]
            have hw0' : (∑ θ₀ ∈ Θ₀, (w₀ θ₀ : ℝ≥0∞)) = 1 := by exact_mod_cast hw₀
            rw [hw0', one_mul]
  have h1 : ENNReal.ofReal (Φ δ) * finsetMixture Θ₁ w₁ P (T ⁻¹' S₀) ≤
      maxRisk P (metricLoss Φ ψ) T := by
    rw [finsetMixture_apply, Finset.mul_sum]
    calc ∑ θ₁ ∈ Θ₁, ENNReal.ofReal (Φ δ) * ((w₁ θ₁ : ℝ≥0∞) * P θ₁ (T ⁻¹' S₀))
        = ∑ θ₁ ∈ Θ₁, (w₁ θ₁ : ℝ≥0∞) * (ENNReal.ofReal (Φ δ) * P θ₁ (T ⁻¹' S₀)) := by
            refine Finset.sum_congr rfl fun θ₁ _ ↦ by ring
      _ ≤ ∑ θ₁ ∈ Θ₁, (w₁ θ₁ : ℝ≥0∞) * maxRisk P (metricLoss Φ ψ) T := by
            refine Finset.sum_le_sum fun θ₁ hθ₁ ↦ mul_le_mul_right ?_ _
            refine le_trans ?_ (estimatorRisk_le_maxRisk P (metricLoss Φ ψ) T θ₁)
            rw [estimatorRisk_def]
            calc ENNReal.ofReal (Φ δ) * P θ₁ (T ⁻¹' S₀)
                = ∫⁻ _ in T ⁻¹' S₀, ENNReal.ofReal (Φ δ) ∂(P θ₁) := by rw [setLIntegral_const]
              _ ≤ ∫⁻ x in T ⁻¹' S₀, metricLoss Φ ψ θ₁ (T x) ∂(P θ₁) := by
                  refine setLIntegral_mono' hmeas fun x hx ↦ ?_
                  rcases hx with ⟨θ₀, hθ₀, hlt⟩
                  have htri : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁) := hsep θ₀ hθ₀ θ₁ hθ₁
                  have htri2 := dist_triangle (ψ θ₀) (T x) (ψ θ₁)
                  rw [dist_comm (ψ θ₀) (T x)] at htri2
                  exact metricLoss_le_of_le_dist hΦ ψ θ₁ (T x) hδ (by linarith)
              _ ≤ ∫⁻ x, metricLoss Φ ψ θ₁ (T x) ∂(P θ₁) := setLIntegral_le_lintegral _ _
      _ = maxRisk P (metricLoss Φ ψ) T := by
            rw [← Finset.sum_mul]
            have hw1' : (∑ θ₁ ∈ Θ₁, (w₁ θ₁ : ℝ≥0∞)) = 1 := by exact_mod_cast hw₁
            rw [hw1', one_mul]
  have hsum : ENNReal.ofReal (Φ δ) *
      (finsetMixture Θ₀ w₀ P (T ⁻¹' S₀)ᶜ + finsetMixture Θ₁ w₁ P (T ⁻¹' S₀)) ≤
      2 * maxRisk P (metricLoss Φ ψ) T := by
    rw [mul_add, two_mul]
    exact add_le_add h0 h1
  have hhalf : ENNReal.ofReal (Φ δ / 2) = (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Φ δ) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp
  rw [hhalf, mul_assoc]
  calc (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (Φ δ) *
          (finsetMixture Θ₀ w₀ P (T ⁻¹' S₀)ᶜ + finsetMixture Θ₁ w₁ P (T ⁻¹' S₀)))
      ≤ (2 : ℝ≥0∞)⁻¹ * (2 * maxRisk P (metricLoss Φ ψ) T) := mul_le_mul_right hsum _
    _ = maxRisk P (metricLoss Φ ψ) T := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- **Le Cam's two-mixture convex-hull minimax lower bound (total variation form)**:
for two finite subsets `Θ₀, Θ₁ ⊆ Θ` with `2δ`-separated images under `ψ` and mixture probability
measures `Pbar₀ = ∑_{θ ∈ Θ₀} w₀(θ) P_θ` and `Pbar₁ = ∑_{θ ∈ Θ₁} w₁(θ) P_θ`,
`R* ≥ (Φ(δ) / 2) * (1 - tvDist(Pbar₀, Pbar₁) / 2)`. -/
theorem leCam_convexHull_mixture_tv (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (Θ₀ Θ₁ : Finset Θ) (w₀ w₁ : Θ → ℝ≥0)
    (hw₀ : ∑ θ ∈ Θ₀, w₀ θ = 1) (hw₁ : ∑ θ ∈ Θ₁, w₁ θ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ θ₀ ∈ Θ₀, ∀ θ₁ ∈ Θ₁, 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) :
    ENNReal.ofReal ((Φ δ / 2) *
        (1 - tvDist (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P) / 2)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have : IsProbabilityMeasure (finsetMixture Θ₀ w₀ P) :=
    isProbabilityMeasure_finsetMixture Θ₀ w₀ hw₀ P
  have : IsProbabilityMeasure (finsetMixture Θ₁ w₁ P) :=
    isProbabilityMeasure_finsetMixture Θ₁ w₁ hw₁ P
  rw [le_minimaxRisk_iff]
  intro T hT
  obtain ⟨hmeas, hrisk⟩ :=
    mixture_risk_ge_of_open_sep P Φ hΦ ψ hw₀ hw₁ hδ hsep hT
  have htest := one_sub_half_tvDist_le_measureReal_compl_add
    (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P) hmeas
  have hofReal :
      ENNReal.ofReal (1 - tvDist (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P) / 2) ≤
        finsetMixture Θ₀ w₀ P (T ⁻¹' {a | ∃ θ₀ ∈ Θ₀, dist a (ψ θ₀) < δ})ᶜ +
        finsetMixture Θ₁ w₁ P (T ⁻¹' {a | ∃ θ₀ ∈ Θ₀, dist a (ψ θ₀) < δ}) := by
    calc ENNReal.ofReal (1 - tvDist (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P) / 2)
        ≤ ENNReal.ofReal ((finsetMixture Θ₀ w₀ P).real _ + (finsetMixture Θ₁ w₁ P).real _) :=
          ENNReal.ofReal_le_ofReal htest
      _ = finsetMixture Θ₀ w₀ P _ + finsetMixture Θ₁ w₁ P _ := by
          rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
            measureReal_def, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [ENNReal.ofReal_mul (by positivity)]
  exact le_trans (mul_le_mul_right hofReal _) hrisk

/-- **Le Cam's two-mixture convex-hull minimax lower bound ($\chi^2$-divergence form)**:
controls the composite mixture separation directly via `chiSqDiv Pbar₀ Pbar₁`. -/
theorem leCam_convexHull_mixture_chiSq (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (Θ₀ Θ₁ : Finset Θ) (w₀ w₁ : Θ → ℝ≥0)
    (hw₀ : ∑ θ ∈ Θ₀, w₀ θ = 1) (hw₁ : ∑ θ ∈ Θ₁, w₁ θ = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : ∀ θ₀ ∈ Θ₀, ∀ θ₁ ∈ Θ₁, 2 * δ ≤ dist (ψ θ₀) (ψ θ₁))
    (hχ : chiSqDiv (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P) ≠ ∞) :
    ENNReal.ofReal ((Φ δ / 2) *
        (1 - 2⁻¹ * Real.sqrt (chiSqDiv (finsetMixture Θ₀ w₀ P) (finsetMixture Θ₁ w₁ P)).toReal)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have : IsProbabilityMeasure (finsetMixture Θ₀ w₀ P) :=
    isProbabilityMeasure_finsetMixture Θ₀ w₀ hw₀ P
  have : IsProbabilityMeasure (finsetMixture Θ₁ w₁ P) :=
    isProbabilityMeasure_finsetMixture Θ₁ w₁ hw₁ P
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (leCam_convexHull_mixture_tv P Φ hΦ ψ Θ₀ Θ₁ w₀ w₁ hw₀ hw₁ hδ hΦ0 hsep)
  have htv := half_toReal_tvDist_le_half_sqrt_chiSqDiv hχ
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Le Cam's two-point minimax lower bound (total variation form)**:
for any `θ₀, θ₁ : Θ` with `2δ ≤ dist (ψ θ₀) (ψ θ₁)`,
`R* ≥ (Φ(δ) / 2) * (1 - tvDist(P θ₀, P θ₁) / 2)`. -/
theorem leCam_twoPoint_tv (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (θ₀ θ₁ : Θ) {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) :
    ENNReal.ofReal ((Φ δ / 2) * (1 - tvDist (P θ₀) (P θ₁) / 2)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  have h := leCam_convexHull_mixture_tv P Φ hΦ ψ {θ₀} {θ₁} (fun _ ↦ 1) (fun _ ↦ 1)
    (by simp) (by simp) hδ hΦ0 (by simpa using hsep)
  simpa [finsetMixture_def] using h

/-- **Le Cam's two-point minimax lower bound (KL-Pinsker form)**:
`R* ≥ (Φ(δ) / 2) * (1 - √(D_KL(P θ₀ ‖ P θ₁) / 2))`. -/
theorem leCam_twoPoint_kl (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (θ₀ θ₁ : Θ) {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞) :
    ENNReal.ofReal ((Φ δ / 2) * (1 - Real.sqrt ((klDiv (P θ₀) (P θ₁)).toReal / 2))) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (leCam_twoPoint_tv P Φ hΦ ψ θ₀ θ₁ hδ hΦ0 hsep)
  have htv := half_tvDist_le_sqrt_half_klDiv (P θ₀) (P θ₁) hfin
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Le Cam's two-point minimax lower bound (Bretagnolle–Huber form)**:
`R* ≥ (Φ(δ) / 4) * exp(-D_KL(P θ₀ ‖ P θ₁))`, remaining strictly positive for arbitrarily large
finite Kullback–Leibler divergence. -/
theorem leCam_twoPoint_bretagnolleHuber (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (θ₀ θ₁ : Θ) {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) (hfin : klDiv (P θ₀) (P θ₁) ≠ ∞) :
    ENNReal.ofReal ((Φ δ / 4) * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal)) ≤
      minimaxRisk P (metricLoss Φ ψ) := by
  rw [le_minimaxRisk_iff]
  intro T hT
  obtain ⟨hmeas, hrisk⟩ := mixture_risk_ge_of_open_sep P Φ hΦ ψ (Θ₀ := {θ₀}) (Θ₁ := {θ₁})
    (w₀ := fun _ ↦ 1) (w₁ := fun _ ↦ 1) (by simp) (by simp) hδ (by simpa using hsep) hT
  simp only [finsetMixture_def, Finset.sum_singleton, ENNReal.coe_one, one_smul] at hrisk
  have hbh := half_mul_exp_neg_toReal_klDiv_le_measureReal_compl_add hfin hmeas
  have hofReal :
      ENNReal.ofReal (2⁻¹ * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal)) ≤
        P θ₀ (T ⁻¹' {a | ∃ θ' ∈ ({θ₀} : Finset Θ), dist a (ψ θ') < δ})ᶜ +
        P θ₁ (T ⁻¹' {a | ∃ θ' ∈ ({θ₀} : Finset Θ), dist a (ψ θ') < δ}) := by
    calc ENNReal.ofReal (2⁻¹ * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal))
        ≤ ENNReal.ofReal ((P θ₀).real _ + (P θ₁).real _) := ENNReal.ofReal_le_ofReal hbh
      _ = P θ₀ _ + P θ₁ _ := by
          rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
            measureReal_def, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hrewrite : (Φ δ / 4) * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal) =
      (Φ δ / 2) * (2⁻¹ * Real.exp (-(klDiv (P θ₀) (P θ₁)).toReal)) := by ring
  rw [hrewrite, ENNReal.ofReal_mul (by positivity)]
  exact le_trans (mul_le_mul_right hofReal _) hrisk

/-- **Le Cam's $n$-sample product Hellinger affinity minimax lower bound**:
for `n` i.i.d. observations `P_n θ = (P θ)^{\otimes n}`,
`R_n* ≥ (Φ(δ) / 2) * (1 - √(1 - α_H(P θ₀, P θ₁)^{2n}))`. -/
theorem leCam_twoPoint_hellinger_product (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (n : ℕ) (θ₀ θ₁ : Θ) {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) :
    ENNReal.ofReal ((Φ δ / 2) *
        (1 - Real.sqrt (1 - hellingerAffinity (P θ₀) (P θ₁) ^ (2 * n)))) ≤
      minimaxRisk (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) (metricLoss Φ ψ) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (leCam_twoPoint_tv (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) Φ hΦ ψ θ₀ θ₁ hδ hΦ0 hsep)
  have htv := half_tvDist_le_sqrt_one_sub_sq_hellingerAffinity
    (Measure.pi fun _ : Fin n ↦ P θ₀) (Measure.pi fun _ : Fin n ↦ P θ₁)
  rw [hellingerAffinity_pi_const, ← pow_mul, mul_comm n 2] at htv
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Le Cam's $n$-sample product $\chi^2$-divergence minimax lower bound**:
`R_n* ≥ (Φ(δ) / 2) * (1 - (1/2) √((1 + χ²(P θ₀ ‖ P θ₁))^n - 1))`. -/
theorem leCam_twoPoint_chiSq_product (P : Θ → Measure X) [∀ θ, IsProbabilityMeasure (P θ)]
    (Φ : ℝ → ℝ) (hΦ : MonotoneOn Φ (Set.Ici 0)) (ψ : Θ → E)
    (n : ℕ) (θ₀ θ₁ : Θ) {δ : ℝ} (hδ : 0 ≤ δ) (hΦ0 : 0 ≤ Φ δ)
    (hsep : 2 * δ ≤ dist (ψ θ₀) (ψ θ₁)) (hχ : chiSqDiv (P θ₀) (P θ₁) ≠ ∞) :
    ENNReal.ofReal ((Φ δ / 2) *
        (1 - 2⁻¹ * Real.sqrt ((1 + (chiSqDiv (P θ₀) (P θ₁)).toReal) ^ n - 1))) ≤
      minimaxRisk (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) (metricLoss Φ ψ) := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (leCam_twoPoint_tv (fun θ ↦ Measure.pi fun _ : Fin n ↦ P θ) Φ hΦ ψ θ₀ θ₁ hδ hΦ0 hsep)
  have hχn := chiSqDiv_pi_const_ne_top hχ n
  have htv := half_toReal_tvDist_le_half_sqrt_chiSqDiv hχn
  rw [toReal_chiSqDiv_pi_const hχ n, add_comm] at htv
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end LeCamBounds

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete 1D Gaussian location estimation witness for `leCam_twoPoint_kl` and
`leCam_twoPoint_bretagnolleHuber`: for `n ≥ 1` i.i.d. `N(θ, 1)` samples under squared-error loss,
the minimax risk is bounded below by `(16 * n)⁻¹ > 0`. -/
theorem exists_leCam_gaussian_witness (n : ℕ) (hn : 0 < n) :
    let P : ℝ → Measure (Fin n → ℝ) := fun θ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal θ 1
    let L : ℝ → ℝ → ℝ≥0∞ := metricLoss (fun r ↦ r ^ 2) id
    0 < ENNReal.ofReal (1 / (16 * (n : ℝ))) ∧
      ENNReal.ofReal (1 / (16 * (n : ℝ))) ≤ minimaxRisk P L := by
  intro P L
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨ENNReal.ofReal_pos.mpr (by positivity), ?_⟩
  set δ : ℝ := 1 / (2 * Real.sqrt n)
  have hδ : 0 ≤ δ := by positivity
  have hΦ : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Set.Ici 0) :=
    fun x hx y _ hxy ↦ sq_le_sq' (by linarith [Set.mem_Ici.mp hx]) hxy
  have hsep : 2 * δ ≤ dist (0 : ℝ) (2 * δ) := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hkl_eq : klDiv (P 0) (P (2 * δ)) = ENNReal.ofReal (1 / 2) := by
    change klDiv (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal (2 * δ) 1) = ENNReal.ofReal (1 / 2)
    rw [klDiv_pi_const, klDiv_gaussianReal_same_var 0 (2 * δ) one_ne_zero]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    simp only [δ, NNReal.coe_one]
    have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hnR)
    field_simp
    nlinarith [hsq]
  have hfin : klDiv (P 0) (P (2 * δ)) ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_ne_top
  have hbound := leCam_twoPoint_kl P (fun r ↦ r ^ 2) hΦ id 0 (2 * δ) hδ (sq_nonneg δ) hsep hfin
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbound
  rw [hkl_eq, ENNReal.toReal_ofReal (by norm_num)]
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  simp only [δ]
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hnR)
  field_simp
  nlinarith [hsq]

/-- Concrete two-mixture Bernoulli witness for `leCam_convexHull_mixture_tv` on `Bool` confirming
strict positivity of the composite convex-hull minimax lower bound. -/
theorem exists_leCam_mixture_bernoulli_witness :
    let p : Fin 3 → unitInterval := ![⟨1 / 4, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩, ⟨3 / 4, by norm_num, by norm_num⟩]
    let P : Fin 3 → Measure Bool := fun i ↦ bernoulliMeasure true false (p i)
    let ψ : Fin 3 → ℝ := fun i ↦ (p i : ℝ)
    let L : Fin 3 → ℝ → ℝ≥0∞ := metricLoss (fun r ↦ r ^ 2) ψ
    0 < minimaxRisk P L := by
  intro p P ψ L
  have hΦ : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Set.Ici 0) :=
    fun x hx y _ hxy ↦ sq_le_sq' (by linarith [Set.mem_Ici.mp hx]) hxy
  have hsep : ∀ θ₀ ∈ ({(0 : Fin 3), 2} : Finset (Fin 3)),
      ∀ θ₁ ∈ ({(1 : Fin 3)} : Finset (Fin 3)),
        2 * (1 / 8 : ℝ) ≤ dist (ψ θ₀) (ψ θ₁) := by
    intro θ₀ hθ₀ θ₁ hθ₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hθ₀ hθ₁
    subst hθ₁
    rcases hθ₀ with rfl | rfl <;>
      simp [ψ, p, Real.dist_eq] <;> norm_num
  let w₀ : Fin 3 → ℝ≥0 := fun i ↦ if i = 0 ∨ i = 2 then 2⁻¹ else 0
  let w₁ : Fin 3 → ℝ≥0 := fun _ ↦ 1
  have hw₀ : ∑ θ ∈ ({(0 : Fin 3), 2} : Finset (Fin 3)), w₀ θ = 1 := by
    rw [Finset.sum_pair (by decide)]
    simp only [w₀, true_or, or_true, ↓reduceIte]
    ext; norm_num
  have hw₁ : ∑ θ ∈ ({(1 : Fin 3)} : Finset (Fin 3)), w₁ θ = 1 := by simp [w₁]
  have hmix : finsetMixture {(0 : Fin 3), 2} w₀ P = finsetMixture {(1 : Fin 3)} w₁ P := by
    ext s hs
    simp only [finsetMixture_apply, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_singleton, w₀, w₁, true_or, or_true, ↓reduceIte, ENNReal.coe_one, one_mul, P]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
    · simp only [bernoulliMeasure_apply_of_mem_of_mem _ hs ht hf, mul_one]
      norm_cast
      ext; norm_num
    · simp only [bernoulliMeasure_apply_of_mem_of_notMem _ hs ht hf, p, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_cast
      ext; norm_num
    · simp only [bernoulliMeasure_apply_of_notMem_of_mem _ hs ht hf, p, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, unitInterval.symm]
      norm_cast
      ext; norm_num
    · simp [bernoulliMeasure_apply_of_notMem_of_notMem _ hs ht hf]
  have hbound := leCam_convexHull_mixture_tv P (fun r ↦ r ^ 2) hΦ ψ
    {(0 : Fin 3), 2} {(1 : Fin 3)} w₀ w₁ hw₀ hw₁ (δ := 1 / 8) (by norm_num) (by norm_num) hsep
  rw [hmix, tvDist_self] at hbound
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) hbound

end Witnesses

end Statistics.MinimaxBounds

module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.Basic
public import PaperLib.MeasureTheory.Geometric.MeasureDimension

import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Signed 1D Similarity IFS, Strong Exponential Separation, and Lebesgue Equivalence

This module extends one-dimensional affine similarity iterated function system theory to signed
nonzero contractions ($0 < |r_i| < 1$):
1. **Signed 1D affine similarity IFS and self-similar measures**: similarity contraction and
   hyperbolicity (`Dynamics.isContractingSimilarity_abs_affineSimIFS`,
   `Dynamics.isHyperbolicIFSWith_affineSimIFS_abs`), coding map series, equivariance, continuity,
   measurability, compactness, invariance, and uniqueness of the compact attractor
   (`Dynamics.affineSimCodingMap_seqAppendWord_abs`, `Dynamics.simCodingMap_affineSimIFS_abs`,
   `Dynamics.eq_range_affineSimCodingMap_of_iUnion_eq_abs`), existence, support, and uniqueness of
   affine self-similar probability measures
   (`Dynamics.isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs`,
   `Dynamics.eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs`), Moran upper bound
   (`Dynamics.dimH_range_affineSimCodingMap_le_similarityDim_abs`), and entropy/Lyapunov upper
   bounds (`Dynamics.measureHausdorffDim_le_min_entropy_div_lyapunov_abs`,
   `Dynamics.lowerMeasureHausdorffDim_le_min_entropy_div_lyapunov_abs`).
2. **Strong Exponential Separation Condition (SESC), affine conjugacy, and block subsystems**:
   `Dynamics.IsStronglyExpSeparated` and implication `Dynamics.IsStronglyExpSeparated.satisfiesESC`,
   affine conjugacy `Dynamics.conjTrans` with invariance `Dynamics.satisfiesESC_conjTrans_iff` and
   `Dynamics.isStronglyExpSeparated_conjTrans_iff`, block-subsystem inheritance
   `Dynamics.IsStronglyExpSeparated.of_blockSubsystem`, exact-overlap obstruction, SSC-implies-SESC
   `Dynamics.isStronglyExpSeparated_of_satisfiesSSC_abs`, and signed Cantor / overlap witnesses.
3. **Mauldin–Simon / Bárány–Simon–Solomyak restricted Lebesgue equivalence**:
  `Dynamics.restrict_volume_absolutelyContinuous_of_isAffineSelfSimilarMeasure_absolutelyContinuous`
  proved unconditionally under standard Lean axioms.

## Main declarations

- `Dynamics.isContractingSimilarity_abs_affineSimIFS`,
  `Dynamics.isHyperbolicIFSWith_affineSimIFS_abs`, `Dynamics.summable_affineSimCoding_term_abs`,
  `Dynamics.affineSimCodingMap_seqPrepend_abs`, `Dynamics.affineSimCodingMap_seqAppendWord_abs`,
  `Dynamics.tendsto_wordMap_zero_affineSimCodingMap_abs`, `Dynamics.simCodingMap_affineSimIFS_abs`,
  `Dynamics.continuous_affineSimCodingMap_abs`, `Dynamics.measurable_affineSimCodingMap_abs`,
  `Dynamics.isCompact_range_affineSimCodingMap_abs`, `Dynamics.range_affineSimCodingMap_nonempty`,
  `Dynamics.iUnion_image_range_affineSimCodingMap_abs`,
  `Dynamics.eq_range_affineSimCodingMap_of_iUnion_eq_abs`,
  `Dynamics.range_affineSimCodingMap_subset_of_mapsTo_abs`,
  `Dynamics.isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs`,
  `Dynamics.bernoulliSelfSimilarMeasure_support_abs`,
  `Dynamics.eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs`,
  `Dynamics.dimH_range_affineSimCodingMap_le_similarityDim_abs`,
  `Dynamics.measureHausdorffDim_le_min_entropy_div_lyapunov_abs`,
  `Dynamics.lowerMeasureHausdorffDim_le_min_entropy_div_lyapunov_abs`.
- `Dynamics.IsStronglyExpSeparated`, `Dynamics.IsStronglyExpSeparated.satisfiesESC`,
  `Dynamics.conjTrans`, `Dynamics.affineSimIFS_conjTrans`,
  `Dynamics.affineSimCodingMap_conjTrans_abs`, `Dynamics.satisfiesESC_conjTrans_iff`,
  `Dynamics.isStronglyExpSeparated_conjTrans_iff`,
  `Dynamics.IsStronglyExpSeparated.of_blockSubsystem`,
  `Dynamics.not_isStronglyExpSeparated_of_hasExactOverlap`,
  `Dynamics.isStronglyExpSeparated_of_satisfiesSSC_abs`,
  `Dynamics.isStronglyExpSeparated_signedCantorIFS`,
  `Dynamics.not_isStronglyExpSeparated_signedOverlap`.
- `Dynamics.restrict_volume_absolutelyContinuous_of_isAffineSelfSimilarMeasure_absolutelyContinuous`
  (restricted Lebesgue equivalence; see `PaperLib.Dynamics.IteratedFunctionSystem.Transversality`
  for derivative transversality covering).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology Function

namespace Dynamics

/-! ### Section 1: Signed 1D Affine Similarity IFS and Self-Similar Measures -/

section SignedAffineSimilarity

variable {ι : Type*}

private lemma wordMap_affineSimIFS_seqRestrict_zero (r t : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordMap (affineSimIFS r t) (seqRestrict ω n) 0 =
      ∑ k ∈ Finset.range n, t (ω k) * ∏ j ∈ Finset.range k, r (ω j) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordMap_cons, Function.comp_apply, affineSimIFS_apply, ih,
      Finset.sum_range_succ', Finset.prod_range_zero, mul_one, Finset.mul_sum]
    exact congrArg (· + t (ω 0)) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.prod_range_succ']; simp only [seqShift_apply]; ring)

private lemma abs_wordProd_eq (r : ι → ℝ) (w : Word ι) :
    |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with | nil => simp | cons _ _ ih => rw [wordProd_cons, wordProd_cons, abs_mul, ih]

private lemma wordProd_seqRestrict_eq_prod (r : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordProd r (seqRestrict ω n) = ∏ k ∈ Finset.range n, r (ω k) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih => rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']; simp [mul_comm]

private lemma ediam_wordMap_image_le (r t : ι → ℝ) (w : Word ι) {K : Set ℝ}
    (hK : Bornology.IsBounded K) :
    ediam (wordMap (affineSimIFS r t) w '' K) ≤
      ENNReal.ofReal (|wordProd r w| * Metric.diam K) := by
  refine ediam_le fun x hx y hy ↦ ?_
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  rw [edist_dist, dist_wordMap_affineSimIFS]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK ha hb) (abs_nonneg _))

/-- Each branch of `Dynamics.affineSimIFS r t` with $0 < |r_i| < 1$ is a contracting similarity
with ratio $|r_i|$. -/
theorem isContractingSimilarity_abs_affineSimIFS {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (i : ι) :
    IsContractingSimilarity |r i| (affineSimIFS r t i) :=
  isContractingSimilarity_iff.mpr ⟨hr0 i, hr1 i, fun x y ↦ by
    rw [affineSimIFS_apply, affineSimIFS_apply, Real.dist_eq, Real.dist_eq,
      show r i * x + t i - (r i * y + t i) = r i * (x - y) by ring, abs_mul]⟩

/-- A finite 1D affine similarity IFS with $0 < |r_i| < 1$ is hyperbolic. -/
theorem isHyperbolicIFSWith_affineSimIFS_abs [Fintype ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    IsHyperbolicIFSWith (Finset.univ.sup fun i ↦ Real.toNNReal |r i|) (affineSimIFS r t) :=
  isHyperbolicIFSWith_of_isContractingSimilarity (isContractingSimilarity_abs_affineSimIFS hr0 hr1)

/-- The symbolic coding series for a finite 1D affine similarity IFS with $0 < |r_i| < 1$ is
summable. -/
theorem summable_affineSimCoding_term_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) :
    Summable (fun n : ℕ ↦ t (ω n) * ∏ k ∈ Finset.range n, r (ω k)) := by
  refine Summable.of_norm ?_
  have heq : (fun n : ℕ ↦ ‖t (ω n) * ∏ k ∈ Finset.range n, r (ω k)‖) =
      fun n : ℕ ↦ |t (ω n)| * ∏ k ∈ Finset.range n, |r (ω k)| := by
    ext n; rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  rw [heq]; exact summable_affineSimCoding_term (r := fun i ↦ |r i|) (t := fun i ↦ |t i|) hr0 hr1 ω

/-- Symbolic prepend equivariance $\pi(i\omega) = f_i(\pi(\omega))$ for $0 < |r_i| < 1$. -/
theorem affineSimCodingMap_seqPrepend_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (i : ι) (ω : ℕ → ι) :
    affineSimCodingMap r t (seqPrepend i ω) = affineSimIFS r t i (affineSimCodingMap r t ω) := by
  rw [affineSimCodingMap_def,
    (summable_affineSimCoding_term_abs hr0 hr1 (seqPrepend i ω)).tsum_eq_zero_add]
  simp only [seqPrepend_zero, seqPrepend_succ, Finset.prod_range_zero, mul_one, affineSimIFS_apply]
  rw [show (∑' n : ℕ, t (ω n) * ∏ k ∈ Finset.range (n + 1), r (seqPrepend i ω k)) =
      r i * affineSimCodingMap r t ω by
    rw [affineSimCodingMap_def, ← tsum_mul_left]; congr 1; ext n
    rw [Finset.prod_range_succ']; simp only [seqPrepend_zero, seqPrepend_succ]; ring, add_comm]

/-- Finite-word equivariance $\pi(w\omega) = f_w(\pi(\omega))$ for $0 < |r_i| < 1$. -/
theorem affineSimCodingMap_seqAppendWord_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (w : Word ι) (ω : ℕ → ι) :
    affineSimCodingMap r t (seqAppendWord w ω) =
      wordMap (affineSimIFS r t) w (affineSimCodingMap r t ω) := by
  induction w with
  | nil => rfl
  | cons i u ih => simp [affineSimCodingMap_seqPrepend_abs hr0 hr1, ih]

/-- Convergence $f_{[\omega]_n}(0) \to \pi(\omega)$ for signed contractions $0 < |r_i| < 1$. -/
theorem tendsto_wordMap_zero_affineSimCodingMap_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap (affineSimIFS r t) (seqRestrict ω n) 0) atTop
      (𝓝 (affineSimCodingMap r t ω)) := by
  simp_rw [wordMap_affineSimIFS_seqRestrict_zero]
  exact (summable_affineSimCoding_term_abs hr0 hr1 ω).hasSum.tendsto_sum_nat

/-- Agreement between `Dynamics.simCodingMap (affineSimIFS r t)` and
`Dynamics.affineSimCodingMap r t` for $0 < |r_i| < 1$. -/
theorem simCodingMap_affineSimIFS_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) :
    simCodingMap (affineSimIFS r t) ω = affineSimCodingMap r t ω :=
  (tendsto_wordMap_zero_affineSimCodingMap_abs hr0 hr1 ω).limUnder_eq

/-- Continuity of `Dynamics.affineSimCodingMap` on the discrete product space for
$0 < |r_i| < 1$. -/
theorem continuous_affineSimCodingMap_abs [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    Continuous (affineSimCodingMap r t) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact continuous_iff_continuousAt.mpr fun ω ↦ (IsEmpty.false (ω 0)).elim
  · rw [show affineSimCodingMap r t = simCodingMap (affineSimIFS r t) from
      (funext (simCodingMap_affineSimIFS_abs hr0 hr1)).symm]
    exact continuous_simCodingMap (isContractingSimilarity_abs_affineSimIFS hr0 hr1)

/-- Measurability of `Dynamics.affineSimCodingMap` on the discrete product measurable space for
$0 < |r_i| < 1$. -/
theorem measurable_affineSimCodingMap_abs [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    Measurable (affineSimCodingMap r t) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · intro s _; convert MeasurableSet.empty; ext ω; exact (IsEmpty.false (ω 0)).elim
  · rw [show affineSimCodingMap r t = simCodingMap (affineSimIFS r t) from
      (funext (simCodingMap_affineSimIFS_abs hr0 hr1)).symm]
    exact measurable_simCodingMap (isContractingSimilarity_abs_affineSimIFS hr0 hr1)

/-- The range of `Dynamics.affineSimCodingMap` is compact for $0 < |r_i| < 1$. -/
theorem isCompact_range_affineSimCodingMap_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    IsCompact (Set.range (affineSimCodingMap r t)) := by
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  exact isCompact_range (continuous_affineSimCodingMap_abs hr0 hr1)

/-- When $\iota$ is nonempty, `Set.range (affineSimCodingMap r t)` is nonempty. -/
theorem range_affineSimCodingMap_nonempty [Nonempty ι] (r t : ι → ℝ) :
    (Set.range (affineSimCodingMap r t)).Nonempty := Set.range_nonempty _

/-- Self-similarity $\bigcup_i f_i(\mathrm{range}(\pi)) = \mathrm{range}(\pi)$ for
$0 < |r_i| < 1$. -/
theorem iUnion_image_range_affineSimCodingMap_abs [Finite ι] [Nonempty ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    (⋃ i : ι, affineSimIFS r t i '' Set.range (affineSimCodingMap r t)) =
      Set.range (affineSimCodingMap r t) := by
  cases nonempty_fintype ι
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1
  rw [show affineSimCodingMap r t = simCodingMap (affineSimIFS r t) from
      (funext (simCodingMap_affineSimIFS_abs hr0 hr1)).symm,
    range_simCodingMap_eq_attractor hsim, IsHyperbolicIFSWith.attractor_eq, iUnion_image_attractor]

/-- Uniqueness of the compact nonempty invariant attractor for $0 < |r_i| < 1$. -/
theorem eq_range_affineSimCodingMap_of_iUnion_eq_abs [Finite ι] [Nonempty ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) {K : Set ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hU : (⋃ i : ι, affineSimIFS r t i '' K) = K) :
    K = Set.range (affineSimCodingMap r t) := by
  cases nonempty_fintype ι
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1
  let B : TopologicalSpace.NonemptyCompacts ℝ := ⟨⟨K, hK⟩, hne⟩
  have hB := eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_of_isContractingSimilarity hsim)
    (B := B) hU
  rw [show affineSimCodingMap r t = simCodingMap (affineSimIFS r t) from
      (funext (simCodingMap_affineSimIFS_abs hr0 hr1)).symm,
    range_simCodingMap_eq_attractor hsim, IsHyperbolicIFSWith.attractor_eq]
  exact congrArg SetLike.coe hB

/-- Containment of the coded attractor in any closed nonempty forward-invariant set for
$0 < |r_i| < 1$. -/
theorem range_affineSimCodingMap_subset_of_mapsTo_abs [Finite ι] [Nonempty ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) {S : Set ℝ} (hS : IsClosed S)
    (hne : S.Nonempty) (hmap : ∀ i, Set.MapsTo (affineSimIFS r t i) S S) :
    Set.range (affineSimCodingMap r t) ⊆ S := by
  cases nonempty_fintype ι
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1
  rw [show affineSimCodingMap r t = simCodingMap (affineSimIFS r t) from
      (funext (simCodingMap_affineSimIFS_abs hr0 hr1)).symm,
    range_simCodingMap_eq_attractor hsim, IsHyperbolicIFSWith.attractor_eq]
  exact attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim) hS hne hmap

private lemma isProbabilityMeasure_discreteWeights_abs [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) :=
  ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]⟩

private lemma nonempty_of_sum_eq_one [Fintype ι] {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    Nonempty ι := by by_contra h; rw [not_nonempty_iff] at h; simp at hp1

/-- For $0 < |r_i| < 1$, `Dynamics.bernoulliSelfSimilarMeasure r t p` is an affine self-similar
probability measure. -/
theorem isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    IsAffineSelfSimilarMeasure r t p (bernoulliSelfSimilarMeasure r t p) := by
  have _ := isProbabilityMeasure_discreteWeights_abs (fun i ↦ (hp0 i).le) hp1
  have hmeas : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap_abs hr0 hr1
  have hprob : IsProbabilityMeasure (bernoulliSelfSimilarMeasure r t p) := by
    rw [bernoulliSelfSimilarMeasure_def, Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable,
      bernoulliSymMeasure_def]; infer_instance
  refine isAffineSelfSimilarMeasure_iff.mpr ⟨hprob, hp0, hp1, ?_⟩
  have h1 := bernoulliSymMeasure_eq_sum_wordsOfLength (fun i ↦ (hp0 i).le) hp1 1
  ext s hs
  rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply hmeas hs]
  conv_lhs => rw [h1]
  rw [finset_sum_measure_apply, finset_sum_measure_apply]
  have hbij : ∑ w ∈ wordsOfLengthFinset ι 1,
      (ENNReal.ofReal (wordProd p w) • (bernoulliSymMeasure p).map (seqAppendWord w))
        (affineSimCodingMap r t ⁻¹' s) =
      ∑ i : ι, (ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i))
        (affineSimCodingMap r t ⁻¹' s) := by
    refine Finset.sum_nbij
      (fun w ↦ match w with | i :: _ => i | [] => (nonempty_of_sum_eq_one hp1).some)
      (fun _ _ ↦ Finset.mem_univ _) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
      (fun i _ ↦ ⟨[i], mem_wordsOfLengthFinset_iff.mpr rfl, rfl⟩) fun w hw ↦ ?_
    · rw [Finset.mem_coe, mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw₁ hw₂
      rcases hw₁ with ⟨a, rfl⟩; rcases hw₂ with ⟨b, rfl⟩; simp_all
    · rw [mem_wordsOfLengthFinset_iff, List.length_eq_one_iff] at hw
      rcases hw with ⟨i, rfl⟩
      simp only [wordProd_cons, wordProd_nil, mul_one, smul_apply, smul_eq_mul]
      rw [show seqAppendWord [i] = seqPrepend i from funext fun ω ↦ by
        simp [seqAppendWord_cons, seqAppendWord_nil]]
  rw [hbij]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : Measurable (affineSimIFS r t i) :=
    (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous.measurable
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply hprep (hmeas hs), Measure.map_apply hf hs,
    Measure.map_apply hmeas (hf hs)]
  congr 2; ext ω; simp [affineSimCodingMap_seqPrepend_abs hr0 hr1 i ω]

/-- `Dynamics.bernoulliSelfSimilarMeasure` is supported on `Set.range (affineSimCodingMap r t)` for
$0 < |r_i| < 1$. -/
theorem bernoulliSelfSimilarMeasure_support_abs [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    bernoulliSelfSimilarMeasure r t p (Set.range (affineSimCodingMap r t))ᶜ = 0 := by
  rw [bernoulliSelfSimilarMeasure_def, Measure.map_apply (measurable_affineSimCodingMap_abs hr0 hr1)
    (isCompact_range_affineSimCodingMap_abs hr0 hr1).isClosed.measurableSet.compl,
    show affineSimCodingMap r t ⁻¹' (Set.range (affineSimCodingMap r t))ᶜ = ∅ by ext ω; simp,
    measure_empty]

private lemma measure_eq_sum_wordsOfLength_affine [Fintype ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 ≤ p i)
    {ν : Measure ℝ} (hν : ν = ∑ i : ι, ENNReal.ofReal (p i) • ν.map (affineSimIFS r t i))
    (n : ℕ) :
    ν = ∑ w ∈ wordsOfLengthFinset ι n,
      ENNReal.ofReal (wordProd p w) • ν.map (wordMap (affineSimIFS r t) w) := by
  have hS : ∀ i, Continuous (affineSimIFS r t i) :=
    fun i ↦ (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous
  induction n with
  | zero =>
    rw [wordsOfLengthFinset_zero, Finset.sum_singleton, wordProd_nil, ENNReal.ofReal_one, one_smul]
    have : (wordMap (affineSimIFS r t) ([] : Word ι) : ℝ → ℝ) = id := funext fun _ ↦ rfl
    rw [this, Measure.map_id]
  | succ n ih =>
    conv_lhs => rw [hν]
    classical
    let g : ι × Word ι → Word ι := fun q ↦ q.1 :: q.2
    have hg_inj : Set.InjOn g (((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n : Finset _) :
        Set (ι × Word ι)) := fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
    have himg : ((Finset.univ : Finset ι) ×ˢ wordsOfLengthFinset ι n).image g =
        wordsOfLengthFinset ι (n + 1) := by
      ext w; simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        mem_wordsOfLengthFinset_iff, g]
      exact ⟨fun ⟨⟨_, _⟩, hu, hweq⟩ ↦ by subst hweq; simp [hu], fun hw ↦ by
        cases w with | nil => simp at hw | cons i u => exact ⟨⟨i, u⟩, Nat.succ.inj hw, rfl⟩⟩
    rw [← himg, Finset.sum_image hg_inj, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [ih]
    ext A hA
    have hi : Measurable (affineSimIFS r t i) := (hS i).measurable
    rw [smul_apply, smul_eq_mul, Measure.map_apply hi hA, finset_sum_measure_apply,
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_wordMap hS u).measurable (hi hA),
      Measure.map_apply (continuous_wordMap hS (i :: u)).measurable hA, wordProd_cons,
      ENNReal.ofReal_mul (hp0 i), mul_assoc,
      show wordMap (affineSimIFS r t) u ⁻¹' (affineSimIFS r t i ⁻¹' A) =
        wordMap (affineSimIFS r t) (i :: u) ⁻¹' A by ext x; simp [wordMap_cons]]

/-- **Uniqueness of affine self-similar probability measures for signed contractions**: any Borel
probability measure $\mu$ on $\mathbb{R}$ satisfying `Dynamics.IsAffineSelfSimilarMeasure r t p μ`
with $0 < |r_i| < 1$ coincides with `Dynamics.bernoulliSelfSimilarMeasure r t p`. -/
theorem eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) :
    μ = bernoulliSelfSimilarMeasure r t p := by
  have _ : Nonempty ι := nonempty_of_sum_eq_one hμ.sum_eq_one
  let ν := bernoulliSelfSimilarMeasure r t p
  have hν : IsAffineSelfSimilarMeasure r t p ν :=
    isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs hr0 hr1 hμ.pos hμ.sum_eq_one
  have _ := hμ.isProbabilityMeasure; have _ := hν.isProbabilityMeasure
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ (hμ.pos i).le
  have hS : ∀ i, Continuous (affineSimIFS r t i) :=
    fun i ↦ (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous
  let ρ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|)
  have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).le.trans
    (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
  have htend_u : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      m = ∑ i : ι, ENNReal.ofReal (p i) • m.map (affineSimIFS r t i) →
      ∀ (f : ℝ → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, |f x| ≤ 1) →
      Tendsto (fun n : ℕ ↦ ∑ w ∈ wordsOfLengthFinset ι n,
        wordProd p w * f (wordMap (affineSimIFS r t) w 0)) atTop (𝓝 (∫ x, f x ∂m)) := by
    intro m _ hm f L hfL hfb
    have hf_cont : Continuous f := hfL.continuous
    have hdiff : ∀ n : ℕ, |∫ x, f x ∂m - ∑ w ∈ wordsOfLengthFinset ι n,
        wordProd p w * f (wordMap (affineSimIFS r t) w 0)| ≤
        ∫ x, min (2 : ℝ) ((L : ℝ) * ρ ^ n * |x|) ∂m := fun n ↦ by
      have hsplit : ∫ x, f x ∂m = ∑ w ∈ wordsOfLengthFinset ι n,
          wordProd p w * ∫ x, f (wordMap (affineSimIFS r t) w x) ∂m := by
        conv_lhs => rw [measure_eq_sum_wordsOfLength_affine hr0 hr1 hp0 hm n]
        rw [integral_finsetSum_measure fun w _ ↦
          (Integrable.of_bound hf_cont.aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb x)).smul_measure
            ENNReal.ofReal_ne_top]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal (wordProd_nonneg hp0 w), smul_eq_mul,
          integral_map (continuous_wordMap hS w).aemeasurable hf_cont.aestronglyMeasurable]
      rw [hsplit, ← Finset.sum_sub_distrib]
      have hint_min : Integrable (fun x : ℝ ↦ min (2 : ℝ) ((L : ℝ) * ρ ^ n * |x|)) m :=
        Integrable.of_bound (continuous_const.min
          (continuous_const.mul continuous_abs)).aestronglyMeasurable 2
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]
            exact min_le_left _ _)
      have hterm : ∀ w ∈ wordsOfLengthFinset ι n,
          |wordProd p w * ∫ x, f (wordMap (affineSimIFS r t) w x) ∂m -
            wordProd p w * f (wordMap (affineSimIFS r t) w 0)| ≤
          wordProd p w * ∫ x, min (2 : ℝ) ((L : ℝ) * ρ ^ n * |x|) ∂m := fun w hw ↦ by
        rw [← mul_sub, abs_mul, abs_of_nonneg (wordProd_nonneg hp0 w)]
        refine mul_le_mul_of_nonneg_left ?_ (wordProd_nonneg hp0 w)
        have hint_w : Integrable (fun x ↦ f (wordMap (affineSimIFS r t) w x)) m :=
          Integrable.of_bound (hf_cont.comp (continuous_wordMap hS w)).aestronglyMeasurable 1
            (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfb _)
        rw [show f (wordMap (affineSimIFS r t) w 0) =
            ∫ _, f (wordMap (affineSimIFS r t) w 0) ∂m by simp,
          ← integral_sub hint_w (integrable_const _)]
        refine abs_integral_le_integral_abs.trans
          (integral_mono (hint_w.sub (integrable_const _)).abs hint_min fun x ↦
            le_min ((abs_sub _ _).trans ((add_le_add (hfb _) (hfb _)).trans (by norm_num))) ?_)
        have h1 : |f (wordMap (affineSimIFS r t) w x) - f (wordMap (affineSimIFS r t) w 0)| ≤
            (L : ℝ) * dist (wordMap (affineSimIFS r t) w x) (wordMap (affineSimIFS r t) w 0) := by
          simpa [Real.dist_eq] using hfL.dist_le_mul _ _
        have h2 : dist (wordMap (affineSimIFS r t) w x) (wordMap (affineSimIFS r t) w 0) ≤
            ρ ^ n * |x| := by
          rw [dist_wordMap_affineSimIFS, Real.dist_eq, sub_zero, abs_wordProd_eq]
          exact mul_le_mul_of_nonneg_right ((wordProd_le_pow_sup (fun i ↦ (hr0 i).le) w).trans_eq
            (by rw [mem_wordsOfLengthFinset_iff.mp hw])) (abs_nonneg x)
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 L.coe_nonneg).trans_eq (by ring))
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq <| by
        rw [← Finset.sum_mul, sum_wordsOfLengthFinset_wordProd, hμ.sum_eq_one, one_pow, one_mul])
    have htend0 : Tendsto (fun n : ℕ ↦ ∫ x, min (2 : ℝ) ((L : ℝ) * ρ ^ n * |x|) ∂m)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂m by simp]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun _ ↦ (continuous_const.min (continuous_const.mul continuous_abs)).aestronglyMeasurable)
        (integrable_const 2) (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (by positivity))]
          exact min_le_left _ _) (Eventually.of_forall fun x ↦ ?_)
      have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
        (sup_r_lt_one hr1)).const_mul (L : ℝ)).mul_const |x|
      rw [mul_zero, zero_mul] at ht
      simpa [min_eq_right (by norm_num : (0 : ℝ) ≤ 2)] using
        (tendsto_const_nhds (x := (2 : ℝ))).min ht
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htend0 (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hdiff n)
  refine Measure.ext_of_Iic μ ν fun c ↦ ?_
  let g : ℕ → ℝ → ℝ := fun k x ↦ max 0 (min 1 (1 - (k : ℝ) * (x - c)))
  have hg_lip : ∀ k : ℕ, LipschitzWith k (g k) := fun k ↦
    ((LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show 1 - (k : ℝ) * (x - c) - (1 - (k : ℝ) * (y - c)) = -(k : ℝ) * (x - y) by ring,
        abs_mul, abs_neg, Nat.abs_cast, NNReal.coe_natCast]).const_min 1).const_max 0
  have hg_bd : ∀ k x, |g k x| ≤ 1 := fun k x ↦ abs_le.mpr
    ⟨by linarith [le_max_left (0 : ℝ) (min 1 (1 - (k : ℝ) * (x - c)))],
      max_le (by norm_num) (min_le_left _ _)⟩
  have hg_tend : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ g k x) atTop
      (𝓝 ((Iic c).indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hx : x ≤ c
    · rw [indicator_of_mem hx]; refine tendsto_const_nhds.congr fun k ↦ ?_
      dsimp [g]; rw [min_eq_left (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]),
        max_eq_right zero_le_one]
    · rw [indicator_of_notMem hx]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - c))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_gt : 1 < (k : ℝ) * (x - c) :=
        (div_lt_iff₀ (sub_pos.mpr (lt_of_not_ge hx))).mp (hN.trans_le (Nat.cast_le.mpr hk))
      dsimp [g]; exact max_eq_left ((min_le_right 1 _).trans (by linarith))
  have hg_int : ∀ (m : Measure ℝ) [IsProbabilityMeasure m],
      Tendsto (fun k : ℕ ↦ ∫ x, g k x ∂m) atTop (𝓝 (m.real (Iic c))) := fun m _ ↦ by
    rw [show m.real (Iic c) = ∫ x, (Iic c).indicator (fun _ ↦ (1 : ℝ)) x ∂m by
      simp [integral_indicator measurableSet_Iic, Measure.real_def]]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hg_lip k).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd k x)
      (Eventually.of_forall hg_tend)
  have hint_eq : ∀ k, ∫ x, g k x ∂μ = ∫ x, g k x ∂ν := fun k ↦
    tendsto_nhds_unique (htend_u μ hμ.eq_sum_map (g k) k (hg_lip k) (hg_bd k))
      (htend_u ν hν.eq_sum_map (g k) k (hg_lip k) (hg_bd k))
  have hreal_eq : μ.real (Iic c) = ν.real (Iic c) :=
    tendsto_nhds_unique (hg_int μ) (by simpa only [hint_eq] using hg_int ν)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic c)),
    ← ENNReal.ofReal_toReal (measure_ne_top ν (Iic c))]
  exact congrArg ENNReal.ofReal hreal_eq

/-- Moran upper bound $\dim_{\mathrm{H}}(\mathrm{range}(\pi)) \le s(|r|)$ for a finite nonempty 1D
affine similarity IFS with signed contractions $0 < |r_i| < 1$. -/
theorem dimH_range_affineSimCodingMap_le_similarityDim_abs [Fintype ι] [Nonempty ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) :
    dimH (Set.range (affineSimCodingMap r t)) ≤
      ENNReal.ofReal (similarityDim (fun i ↦ |r i|)) := by
  set K := Set.range (affineSimCodingMap r t)
  have hK : IsCompact K := isCompact_range_affineSimCodingMap_abs hr0 hr1
  let s : ℝ≥0 := ⟨similarityDim (fun i ↦ |r i|), similarityDim_nonneg _⟩
  have hs_sum : ∑ i : ι, |r i| ^ (s : ℝ) = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  let ρ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|)
  have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).le.trans
    (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
  have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ρ ^ n * Metric.diam K)) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 (sup_r_lt_one hr1)).mul_const
      (Metric.diam K)
    rw [zero_mul] at h1
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  let cov : ∀ n : ℕ, wordsOfLengthFinset ι n → Set ℝ :=
    fun _ w ↦ wordMap (affineSimIFS r t) w.1 '' K
  have hμH := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) K
    (fun n ↦ ENNReal.ofReal (ρ ^ n * Metric.diam K)) hr_tend cov
    (Eventually.of_forall fun n w ↦ (ediam_wordMap_image_le r t w.1 hK.isBounded).trans <|
      ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
        ((abs_wordProd_eq r w.1).trans_le ((wordProd_le_pow_sup (fun i ↦ (hr0 i).le) w.1).trans_eq
          (by rw [mem_wordsOfLengthFinset_iff.mp w.2]))) Metric.diam_nonneg)
    (Eventually.of_forall fun n x ⟨ω, hω⟩ ↦ by
      rw [← hω, ← seqAppendWord_seqRestrict_seqShift ω n,
        affineSimCodingMap_seqAppendWord_abs hr0 hr1]
      exact mem_iUnion.mpr ⟨⟨seqRestrict ω n, mem_wordsOfLengthFinset_iff.mpr
        (length_seqRestrict ω n)⟩, mem_image_of_mem _ (mem_range_self _)⟩)
  have hsum_le : ∀ n : ℕ, ∑ w : wordsOfLengthFinset ι n, ediam (cov n w) ^ (s : ℝ) ≤
      ENNReal.ofReal (Metric.diam K ^ (s : ℝ)) := fun n ↦ by
    have hterm : ∀ w : wordsOfLengthFinset ι n, ediam (cov n w) ^ (s : ℝ) ≤
        ENNReal.ofReal (wordProd (fun i ↦ |r i| ^ (s : ℝ)) w.1 * Metric.diam K ^ (s : ℝ)) := by
      intro w
      refine (ENNReal.rpow_le_rpow (ediam_wordMap_image_le r t w.1 hK.isBounded)
        s.coe_nonneg).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) Metric.diam_nonneg)
        s.coe_nonneg, Real.mul_rpow (abs_nonneg _) Metric.diam_nonneg, abs_wordProd_eq]
      congr 2; clear * - hr0
      induction w.1 with
      | nil => simp
      | cons i u ih =>
        rw [wordProd_cons, wordProd_cons,
          Real.mul_rpow (hr0 i).le (wordProd_nonneg (fun j ↦ (hr0 j).le) u), ih]
    refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans_eq ?_
    rw [Finset.univ_eq_attach, Finset.sum_attach (wordsOfLengthFinset ι n)
      (fun w ↦ ENNReal.ofReal
        (wordProd (fun i ↦ |r i| ^ (s : ℝ)) w * Metric.diam K ^ (s : ℝ))),
      ← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (wordProd_nonneg
        (fun i ↦ Real.rpow_nonneg (hr0 i).le _) w) (Real.rpow_nonneg Metric.diam_nonneg _),
      ← Finset.sum_mul, sum_wordsOfLengthFinset_wordProd, hs_sum, one_pow, one_mul]
  have hlt_top : μH[(s : ℝ)] K < ⊤ := (hμH.trans ((Filter.liminf_le_liminf
    (Eventually.of_forall hsum_le)).trans_eq (Filter.liminf_const _))).trans_lt
    ENNReal.ofReal_lt_top
  exact (dimH_le_of_hausdorffMeasure_ne_top (d := s) hlt_top.ne).trans_eq
    (ENNReal.ofReal_coe_nnreal).symm

private lemma ae_tendsto_bernoulliSymMeasure_avg [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (g : ι → ℝ) :
    ∀ᵐ ω ∂bernoulliSymMeasure p,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, g (ω k)) / (n : ℝ)) atTop
        (𝓝 (∑ i : ι, p i * g i)) := by
  let μ₀ : Measure ι := ∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i
  have _ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_discreteWeights_abs (fun i ↦ (hp0 i).le) hp1
  have _ : IsProbabilityMeasure (bernoulliSymMeasure p) := by
    rw [bernoulliSymMeasure_def]; infer_instance
  let X : ℕ → (ℕ → ι) → ℝ := fun k ω ↦ g (ω k)
  have hg : Measurable g := Measurable.of_discrete
  have hX_meas : ∀ k, Measurable (X k) := fun k ↦ hg.comp (measurable_pi_apply k)
  have hint : Integrable (X 0) (bernoulliSymMeasure p) :=
    Integrable.of_bound (hX_meas 0).aestronglyMeasurable (∑ i : ι, |g i|)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ (ω 0)))
  have hindep : Pairwise ((· ⟂ᵢ[bernoulliSymMeasure p] ·) on X) := fun j k hjk ↦ by
    rw [bernoulliSymMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ₀) (X := fun _ a ↦ g a)
      (fun _ ↦ hg)).indepFun hjk
  have hident : ∀ k, IdentDistrib (X k) (X 0) (bernoulliSymMeasure p) (bernoulliSymMeasure p) :=
    fun k ↦
      { aemeasurable_fst := (hX_meas k).aemeasurable
        aemeasurable_snd := (hX_meas 0).aemeasurable
        map_eq := by
          change (bernoulliSymMeasure p).map (g ∘ fun ω ↦ ω k) =
            (bernoulliSymMeasure p).map (g ∘ fun ω ↦ ω 0)
          rw [← Measure.map_map hg (measurable_pi_apply k),
            ← Measure.map_map hg (measurable_pi_apply 0), bernoulliSymMeasure_def,
            Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hexp : ∫ ω, X 0 ω ∂bernoulliSymMeasure p = ∑ i : ι, p i * g i := by
    change ∫ ω, g (ω 0) ∂bernoulliSymMeasure p = _
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable,
      bernoulliSymMeasure_def, Measure.infinitePi_map_eval,
      integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 i).le, smul_eq_mul,
      integral_dirac' g i hg.stronglyMeasurable]
  simpa only [hexp] using strong_law_ae_real X hint hindep hident

/-- Upper bound $\dim_{\mathrm{H}}(\mu) \le \min(1, h_p / \chi_p)$ for any affine self-similar
probability measure $\mu$ on $\mathbb{R}$ with signed contractions $0 < |r_i| < 1$. -/
theorem measureHausdorffDim_le_min_entropy_div_lyapunov_abs [Fintype ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) :
    MeasureTheory.measureHausdorffDim μ ≤
      ENNReal.ofReal (min 1 ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|))) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ : Nonempty ι := nonempty_of_sum_eq_one hμ.sum_eq_one
  have _ := hμ.isProbabilityMeasure
  set hp_ent : ℝ := -∑ i, p i * Real.log (p i)
  set χ_lyap : ℝ := -∑ i, p i * Real.log |r i|
  have hχ_pos : 0 < χ_lyap := by
    dsimp [χ_lyap]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by
      have hlog : Real.log |r i| < 0 := Real.log_neg (hr0 i) (hr1 i)
      nlinarith [hμ.pos i]) Finset.univ_nonempty
  have hhp_nn : 0 ≤ hp_ent := by
    dsimp [hp_ent]; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hle1 : p i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ (hμ.pos j).le)
      (Finset.mem_univ i)).trans_eq hμ.sum_eq_one
    nlinarith [hμ.pos i, Real.log_nonpos (hμ.pos i).le hle1]
  have hle1 : MeasureTheory.measureHausdorffDim μ ≤ ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (MeasureTheory.measureHausdorffDim_le_dimH_univ μ).trans_eq
      (by simpa using Real.dimH_of_nonempty_interior (s := (Set.univ : Set ℝ)) (by simp))
  rcases le_total 1 (hp_ent / χ_lyap) with hmin | hmin
  · simpa [min_eq_left hmin] using hle1
  rw [min_eq_right hmin,
    eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs hr0 hr1 hμ]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  let s : ℝ := hp_ent / χ_lyap + η
  have hs_gt : hp_ent / χ_lyap < s := by dsimp [s]; linarith [NNReal.coe_pos.mpr hη]
  have hs_pos : 0 < s := (div_nonneg hhp_nn hχ_pos.le).trans_lt hs_gt
  obtain ⟨ε, hε_pos, hε_χ, hε_rat⟩ : ∃ ε > 0, ε < χ_lyap ∧ (hp_ent + ε) / (χ_lyap - ε) < s := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (hp_ent + x) / (χ_lyap - x)) 0 :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by linarith)
    have h0 : (hp_ent + 0) / (χ_lyap - 0) < s := by simpa using hs_gt
    obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually (gt_mem_nhds h0))
    refine ⟨min (δ / 2) (χ_lyap / 2), by positivity,
      by linarith [min_le_right (δ / 2) (χ_lyap / 2)], hδ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (χ_lyap / 2)]
  set K := Set.range (affineSimCodingMap r t)
  have hK : IsCompact K := isCompact_range_affineSimCodingMap_abs hr0 hr1
  have hS : ∀ i, Continuous (affineSimIFS r t i) :=
    fun i ↦ (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous
  classical
  let goodWords : ∀ n : ℕ, Finset (Word ι) := fun n ↦
    (wordsOfLengthFinset ι n).filter fun w ↦
      Real.exp (-(n : ℝ) * (hp_ent + ε)) ≤ wordProd p w ∧
        |wordProd r w| ≤ Real.exp (-(n : ℝ) * (χ_lyap - ε))
  let U : ℕ → Set ℝ := fun n ↦ ⋃ w ∈ goodWords n, wordMap (affineSimIFS r t) w '' K
  let E : ℕ → Set ℝ := fun N ↦ ⋂ n ≥ N, U n
  let B : Set ℝ := ⋃ N : ℕ, E N
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      Finset.measurableSet_biUnion _ fun w _ ↦
        (hK.image (continuous_wordMap hS w)).isClosed.measurableSet
  have hμB : bernoulliSelfSimilarMeasure r t p B = 1 := by
    have hae1 := ae_tendsto_bernoulliSymMeasure_avg hμ.pos hμ.sum_eq_one
      (fun i ↦ -Real.log (p i))
    have hae2 := ae_tendsto_bernoulliSymMeasure_avg hμ.pos hμ.sum_eq_one
      (fun i ↦ -Real.log |r i|)
    have hsum1 : (∑ i : ι, p i * -Real.log (p i)) = hp_ent := by simp [hp_ent]
    have hsum2 : (∑ i : ι, p i * -Real.log |r i|) = χ_lyap := by simp [χ_lyap]
    rw [hsum1] at hae1; rw [hsum2] at hae2
    have hae_mem : ∀ᵐ ω ∂bernoulliSymMeasure p, affineSimCodingMap r t ω ∈ B := by
      filter_upwards [hae1, hae2] with ω hω1 hω2
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hω1.eventually (gt_mem_nhds (by linarith :
        hp_ent < hp_ent + ε)))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hω2.eventually (lt_mem_nhds (by linarith :
        χ_lyap - ε < χ_lyap)))
      refine mem_iUnion.mpr ⟨max 1 (max N₁ N₂), mem_iInter₂.mpr fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by
        have : 1 ≤ n := (le_max_left 1 _).trans hn; omega)
      have hw1 := (div_lt_iff₀ hn_pos).mp (hN₁ n (((le_max_left N₁ N₂).trans
        (le_max_right 1 _)).trans hn))
      have hw2 := (lt_div_iff₀ hn_pos).mp (hN₂ n (((le_max_right N₁ N₂).trans
        (le_max_right 1 _)).trans hn))
      have hlog_p : ∑ k ∈ Finset.range n, -Real.log (p (ω k)) =
          -Real.log (wordProd p (seqRestrict ω n)) := by
        rw [wordProd_seqRestrict_eq_prod, Real.log_prod fun k _ ↦ (hμ.pos (ω k)).ne',
          Finset.sum_neg_distrib]
      have hlog_r : ∑ k ∈ Finset.range n, -Real.log |r (ω k)| =
          -Real.log |wordProd r (seqRestrict ω n)| := by
        rw [abs_wordProd_eq, wordProd_seqRestrict_eq_prod,
          Real.log_prod fun k _ ↦ (hr0 (ω k)).ne', Finset.sum_neg_distrib]
      have hp_ge : Real.exp (-(n : ℝ) * (hp_ent + ε)) ≤ wordProd p (seqRestrict ω n) := by
        rw [← Real.exp_log (wordProd_pos hμ.pos (seqRestrict ω n))]
        exact Real.exp_le_exp.mpr (by linarith [hlog_p])
      have hr_le : |wordProd r (seqRestrict ω n)| ≤ Real.exp (-(n : ℝ) * (χ_lyap - ε)) := by
        rw [abs_wordProd_eq, ← Real.exp_log (wordProd_pos hr0 (seqRestrict ω n))]
        exact Real.exp_le_exp.mpr (by
          have hlog_r' : ∑ k ∈ Finset.range n, -Real.log |r (ω k)| =
              -Real.log (wordProd (fun i ↦ |r i|) (seqRestrict ω n)) := by
            rwa [abs_wordProd_eq] at hlog_r
          linarith [hlog_r'])
      have hgw : seqRestrict ω n ∈ goodWords n := Finset.mem_filter.mpr
        ⟨mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω n), hp_ge, hr_le⟩
      refine mem_biUnion hgw ?_
      have hmem_im : wordMap (affineSimIFS r t) (seqRestrict ω n)
          (affineSimCodingMap r t (seqShift^[n] ω)) ∈
          wordMap (affineSimIFS r t) (seqRestrict ω n) '' K :=
        mem_image_of_mem _ (mem_range_self _)
      rwa [← affineSimCodingMap_seqAppendWord_abs hr0 hr1, seqAppendWord_seqRestrict_seqShift]
        at hmem_im
    have _ := isProbabilityMeasure_discreteWeights_abs (fun i ↦ (hμ.pos i).le) hμ.sum_eq_one
    have _ : IsProbabilityMeasure (bernoulliSymMeasure p) := by
      rw [bernoulliSymMeasure_def]; infer_instance
    rw [bernoulliSelfSimilarMeasure_def,
      Measure.map_apply (measurable_affineSimCodingMap_abs hr0 hr1) hB_meas]
    exact prob_compl_eq_zero_iff (measurable_affineSimCodingMap_abs hr0 hr1 hB_meas) |>.mp
      (ae_iff.mp hae_mem)
  have hdimE : ∀ N : ℕ, dimH (E N) ≤ ENNReal.ofReal s := fun N ↦ by
    let snn : ℝ≥0 := ⟨s, hs_pos.le⟩
    have hr_tend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        (Real.exp (-((N + k : ℕ) : ℝ) * (χ_lyap - ε)) * Metric.diam K)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-((N + k : ℕ) : ℝ) * (χ_lyap - ε)))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have h1 : Tendsto (fun k : ℕ ↦ ((k + N : ℕ) : ℝ) * (χ_lyap - ε)) atTop atTop :=
          Tendsto.atTop_mul_const (sub_pos.mpr hε_χ)
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
        exact (tendsto_neg_atTop_atBot.comp h1).congr fun k ↦ by
          dsimp [Function.comp_def]; rw [Nat.add_comm k N, neg_mul]
      have h2 := hexp0.mul_const (Metric.diam K)
      rw [zero_mul] at h2
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h2
    let cov : ∀ k : ℕ, goodWords (N + k) → Set ℝ :=
      fun k w ↦ wordMap (affineSimIFS r t) w.1 '' K
    have hμH := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (snn : ℝ) (E N)
      (fun k ↦ ENNReal.ofReal (Real.exp (-((N + k : ℕ) : ℝ) * (χ_lyap - ε)) * Metric.diam K))
      hr_tend cov
      (Eventually.of_forall fun k w ↦ (ediam_wordMap_image_le r t w.1 hK.isBounded).trans <|
        ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_right
          (Finset.mem_filter.mp w.2).2.2 Metric.diam_nonneg)
      (Eventually.of_forall fun k x hx ↦ by
        have hxU : x ∈ U (N + k) := (mem_iInter₂.mp hx) (N + k) (Nat.le_add_right N k)
        rcases mem_iUnion₂.mp hxU with ⟨w, hw, hxw⟩
        exact mem_iUnion.mpr ⟨⟨w, hw⟩, hxw⟩)
    have hcard : ∀ n : ℕ, ((goodWords n).card : ℝ) ≤ Real.exp ((n : ℝ) * (hp_ent + ε)) := fun n ↦ by
      have h1 : ((goodWords n).card : ℝ) * Real.exp (-((n : ℝ) * (hp_ent + ε))) ≤
          ∑ w ∈ goodWords n, wordProd p w := by
        have hsum : ∑ _ ∈ goodWords n, Real.exp (-(n : ℝ) * (hp_ent + ε)) ≤
            ∑ w ∈ goodWords n, wordProd p w :=
          Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2.1
        rw [Finset.sum_const, nsmul_eq_mul, neg_mul] at hsum
        exact hsum
      have h2 : ∑ w ∈ goodWords n, wordProd p w ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun w _ _ ↦ wordProd_nonneg (fun i ↦ (hμ.pos i).le) w).trans_eq
          (by rw [sum_wordsOfLengthFinset_wordProd, hμ.sum_eq_one, one_pow])
      rw [Real.exp_neg, ← div_eq_mul_inv] at h1
      exact (div_le_one (Real.exp_pos _)).mp (h1.trans h2)
    have hsum_le : ∀ k : ℕ, ∑ w : goodWords (N + k), ediam (cov k w) ^ (snn : ℝ) ≤
        ENNReal.ofReal (Metric.diam K ^ s) := fun k ↦ by
      set n := N + k
      have hterm : ∀ w : goodWords n, ediam (cov k w) ^ (snn : ℝ) ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * (χ_lyap - ε) * s) * Metric.diam K ^ s) := fun w ↦ by
        refine (ENNReal.rpow_le_rpow ((ediam_wordMap_image_le r t w.1 hK.isBounded).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (Finset.mem_filter.mp w.2).2.2
            Metric.diam_nonneg))) snn.coe_nonneg).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.exp_pos _).le Metric.diam_nonneg)
          snn.coe_nonneg, Real.mul_rpow (Real.exp_pos _).le Metric.diam_nonneg,
          show (snn : ℝ) = s from rfl, ← Real.exp_mul]
      refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp_le : ((goodWords n).card : ℝ) * Real.exp (-(n : ℝ) * (χ_lyap - ε) * s) ≤ 1 := by
        calc ((goodWords n).card : ℝ) * Real.exp (-(n : ℝ) * (χ_lyap - ε) * s)
            ≤ Real.exp ((n : ℝ) * (hp_ent + ε)) * Real.exp (-(n : ℝ) * (χ_lyap - ε) * s) :=
              mul_le_mul_of_nonneg_right (hcard n) (Real.exp_pos _).le
          _ = Real.exp ((n : ℝ) * ((hp_ent + ε) - s * (χ_lyap - ε))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ 1 := Real.exp_le_one_iff.mpr <| mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) <|
              by linarith [(div_lt_iff₀ (sub_pos.mpr hε_χ)).mp hε_rat]
      calc ((goodWords n).card : ℝ) * (Real.exp (-(n : ℝ) * (χ_lyap - ε) * s) * Metric.diam K ^ s)
          = (((goodWords n).card : ℝ) * Real.exp (-(n : ℝ) * (χ_lyap - ε) * s)) *
              Metric.diam K ^ s := by ring
        _ ≤ 1 * Metric.diam K ^ s :=
            mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg Metric.diam_nonneg s)
        _ = Metric.diam K ^ s := one_mul _
    have hlt_top : μH[(snn : ℝ)] (E N) < ⊤ := (hμH.trans ((Filter.liminf_le_liminf
      (Eventually.of_forall hsum_le)).trans_eq (Filter.liminf_const _))).trans_lt
      ENNReal.ofReal_lt_top
    exact (dimH_le_of_hausdorffMeasure_ne_top (d := snn) hlt_top.ne).trans_eq
      (ENNReal.ofReal_coe_nnreal).symm
  have hdimB : dimH B ≤ ENNReal.ofReal s := by rw [dimH_iUnion]; exact iSup_le hdimE
  calc MeasureTheory.measureHausdorffDim (bernoulliSelfSimilarMeasure r t p)
      ≤ dimH B := MeasureTheory.measureHausdorffDim_le_of_measure_eq_one hB_meas hμB
    _ ≤ ENNReal.ofReal s := hdimB
    _ = ENNReal.ofReal (hp_ent / χ_lyap) + (η : ℝ≥0∞) := by
        dsimp [s]
        rw [ENNReal.ofReal_add (div_nonneg hhp_nn hχ_pos.le) η.coe_nonneg,
          ENNReal.ofReal_coe_nnreal]

/-- Upper bound $\underline{\dim}_{\mathrm{H}}(\mu) \le \min(1, h_p / \chi_p)$ for the lower
Hausdorff dimension of any affine self-similar probability measure $\mu$ on $\mathbb{R}$ with
signed contractions $0 < |r_i| < 1$. -/
theorem lowerMeasureHausdorffDim_le_min_entropy_div_lyapunov_abs [Fintype ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) :
    MeasureTheory.lowerMeasureHausdorffDim μ ≤
      ENNReal.ofReal (min 1 ((-∑ i, p i * Real.log (p i)) / (-∑ i, p i * Real.log |r i|))) := by
  have _ := hμ.isProbabilityMeasure
  exact ((MeasureTheory.lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim
    (IsProbabilityMeasure.ne_zero μ)).trans_eq
    (MeasureTheory.upperMeasureHausdorffDim_eq_measureHausdorffDim μ)).trans
    (measureHausdorffDim_le_min_entropy_div_lyapunov_abs hr0 hr1 hμ)

end SignedAffineSimilarity

/-! ### Section 2: Strong Exponential Separation, Affine Conjugacy, and Block Subsystems -/

section StrongExponentialSeparation

variable {ι κ : Type*}

/-- Strong Exponential Separation Condition (SESC): there exists $c > 0$ such that
$\Delta_n \ge c^n$ for all sufficiently large $n \in \mathbb{N}$. -/
def IsStronglyExpSeparated (r t : ι → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ENNReal.ofReal (c ^ n) ≤ escSeparation r t n

lemma isStronglyExpSeparated_def (r t : ι → ℝ) :
    IsStronglyExpSeparated r t =
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (c ^ n) ≤ escSeparation r t n) := rfl

@[simp, grind =]
lemma isStronglyExpSeparated_iff {r t : ι → ℝ} :
    IsStronglyExpSeparated r t ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
        ENNReal.ofReal (c ^ n) ≤ escSeparation r t n := Iff.rfl

/-- Every strongly exponentially separated 1D affine similarity IFS satisfies Hochman's
Exponential Separation Condition (`Dynamics.SatisfiesESC`). -/
theorem IsStronglyExpSeparated.satisfiesESC {r t : ι → ℝ}
    (h : IsStronglyExpSeparated r t) : SatisfiesESC r t := by
  rcases isStronglyExpSeparated_iff.mp h with ⟨c, hc, hev⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  exact satisfiesESC_iff.mpr
    ⟨c, hc, fun N ↦ ⟨max N N₀, le_max_left N N₀, hN₀ _ (le_max_right N N₀)⟩⟩

/-- Translation vector $t'_i = a t_i + (1 - r_i) b$ obtained by conjugating the affine IFS
$f_i(x) = r_i x + t_i$ by the affine map $\varphi(x) = a x + b$. -/
def conjTrans (a b : ℝ) (r t : ι → ℝ) (i : ι) : ℝ := a * t i + (1 - r i) * b

lemma conjTrans_def (a b : ℝ) (r t : ι → ℝ) :
    conjTrans a b r t = fun i ↦ a * t i + (1 - r i) * b := rfl

@[simp, grind =]
lemma conjTrans_apply (a b : ℝ) (r t : ι → ℝ) (i : ι) :
    conjTrans a b r t i = a * t i + (1 - r i) * b := rfl

/-- Branch-level affine conjugacy identity $(a \cdot + b)(f_i(x)) = f^{(a, b)}_i(a x + b)$. -/
theorem affineSimIFS_conjTrans (a b : ℝ) (r t : ι → ℝ) (i : ι) (x : ℝ) :
    (a * · + b) (affineSimIFS r t i x) = affineSimIFS r (conjTrans a b r t) i (a * x + b) := by
  simp only [affineSimIFS_apply, conjTrans_apply]; ring

/-- Finite-word affine conjugacy identity $a f_w(x) + b = f^{(a, b)}_w(a x + b)$. -/
theorem wordMap_affineSimIFS_conjTrans (a b : ℝ) (r t : ι → ℝ) (w : Word ι) (x : ℝ) :
    a * wordMap (affineSimIFS r t) w x + b =
      wordMap (affineSimIFS r (conjTrans a b r t)) w (a * x + b) := by
  induction w with
  | nil => simp
  | cons i u ih =>
    simp only [wordMap_cons, Function.comp_apply]
    rw [← ih]; exact affineSimIFS_conjTrans a b r t i (wordMap (affineSimIFS r t) u x)

private lemma wordMap_conjTrans_zero (a b : ℝ) (r t : ι → ℝ) (w : Word ι) :
    wordMap (affineSimIFS r (conjTrans a b r t)) w 0 =
      a * wordMap (affineSimIFS r t) w 0 + (1 - wordProd r w) * b := by
  have h0 := wordMap_affineSimIFS_conjTrans a b r t w 0
  rw [mul_zero, zero_add, wordMap_affineSimIFS r (conjTrans a b r t) w b] at h0
  linarith

/-- Symbolic coding map affine conjugacy identity
$(a \cdot + b)(\pi_{r, t}(\omega)) = \pi_{r, \mathrm{conjTrans}(a, b, r, t)}(\omega)$ for signed
contractions $0 < |r_i| < 1$. -/
theorem affineSimCodingMap_conjTrans_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (a b : ℝ) (ω : ℕ → ι) :
    (a * · + b) (affineSimCodingMap r t ω) =
      affineSimCodingMap r (conjTrans a b r t) ω := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (IsEmpty.false (ω 0)).elim
  cases nonempty_fintype ι
  have ht2 := tendsto_wordMap_zero_affineSimCodingMap_abs (t := conjTrans a b r t) hr0 hr1 ω
  have hprod0 : Tendsto (fun n : ℕ ↦ wordProd r (seqRestrict ω n)) atTop (𝓝 0) := by
    let ρ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|)
    have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).le.trans
      (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 (sup_r_lt_one hr1))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [sub_zero, Real.norm_eq_abs, abs_wordProd_eq]
    exact (wordProd_le_pow_sup (fun i ↦ (hr0 i).le) (seqRestrict ω n)).trans_eq
      (by rw [length_seqRestrict])
  have ht3 : Tendsto (fun n : ℕ ↦ wordMap (affineSimIFS r (conjTrans a b r t)) (seqRestrict ω n) 0)
      atTop (𝓝 (a * affineSimCodingMap r t ω + b)) := by
    simp_rw [wordMap_conjTrans_zero]
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hprod0).mul_const b
    rw [sub_zero, one_mul] at hlim
    exact ((tendsto_wordMap_zero_affineSimCodingMap_abs hr0 hr1 ω).const_mul a).add hlim
  exact tendsto_nhds_unique ht3 ht2

private lemma wordSepDist_conjTrans {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r t : ι → ℝ) (u v : Word ι) :
    wordSepDist r (conjTrans a b r t) u v = ENNReal.ofReal |a| * wordSepDist r t u v := by
  classical
  rw [wordSepDist_def, wordSepDist_def]
  split_ifs with hprod
  · rw [wordMap_conjTrans_zero, wordMap_conjTrans_zero, hprod,
      show a * wordMap (affineSimIFS r t) u 0 + (1 - wordProd r v) * b -
        (a * wordMap (affineSimIFS r t) v 0 + (1 - wordProd r v) * b) =
        a * (wordMap (affineSimIFS r t) u 0 - wordMap (affineSimIFS r t) v 0) by ring,
      abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (abs_pos.mpr ha)).ne']

private lemma le_escSeparation_conjTrans {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r t : ι → ℝ) (n : ℕ) :
    ENNReal.ofReal |a| * escSeparation r t n ≤ escSeparation r (conjTrans a b r t) n := by
  rw [escSeparation_def]
  refine le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hne ↦ ?_
  rw [wordSepDist_conjTrans ha]
  exact mul_le_mul_of_nonneg_left (escSeparation_le_wordSepDist hu hv hne) zero_le

private lemma conjTrans_inv {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r t : ι → ℝ) :
    conjTrans a⁻¹ (-a⁻¹ * b) r (conjTrans a b r t) = t := by
  ext i; simp only [conjTrans_apply]; field_simp [ha]; ring

private lemma satisfiesESC_conjTrans_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ) {r t : ι → ℝ}
    (h : SatisfiesESC r t) : SatisfiesESC r (conjTrans a b r t) := by
  rcases satisfiesESC_iff.mp h with ⟨c, hc, hN⟩
  let c' : ℝ := min 1 |a| * c
  refine satisfiesESC_iff.mpr ⟨c', mul_pos (lt_min zero_lt_one (abs_pos.mpr ha)) hc, fun N ↦ ?_⟩
  obtain ⟨n, hn, hsep⟩ := hN (max N 1)
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  refine ⟨n, (le_max_left N 1).trans hn, ?_⟩
  have hpow : c' ^ n ≤ |a| * c ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (le_min zero_le_one (abs_nonneg a)) (min_le_left 1 |a|)
        (by omega)).trans (min_le_right 1 |a|)) (pow_pos hc n).le
  have h1 : ENNReal.ofReal (c' ^ n) ≤ ENNReal.ofReal |a| * ENNReal.ofReal (c ^ n) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg a)]; exact ENNReal.ofReal_le_ofReal hpow
  exact h1.trans ((mul_le_mul_of_nonneg_left hsep zero_le).trans
    (le_escSeparation_conjTrans ha b r t n))

private lemma isStronglyExpSeparated_conjTrans_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    {r t : ι → ℝ} (h : IsStronglyExpSeparated r t) :
    IsStronglyExpSeparated r (conjTrans a b r t) := by
  rcases isStronglyExpSeparated_iff.mp h with ⟨c, hc, hev⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let c' : ℝ := min 1 |a| * c
  refine isStronglyExpSeparated_iff.mpr ⟨c', mul_pos (lt_min zero_lt_one (abs_pos.mpr ha)) hc,
    eventually_atTop.mpr ⟨max N₀ 1, fun n hn ↦ ?_⟩⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hpow : c' ^ n ≤ |a| * c ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_of_le_one (le_min zero_le_one (abs_nonneg a)) (min_le_left 1 |a|)
        (by omega)).trans (min_le_right 1 |a|)) (pow_pos hc n).le
  have h1 : ENNReal.ofReal (c' ^ n) ≤ ENNReal.ofReal |a| * ENNReal.ofReal (c ^ n) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg a)]; exact ENNReal.ofReal_le_ofReal hpow
  exact h1.trans ((mul_le_mul_of_nonneg_left (hN₀ n ((le_max_left N₀ 1).trans hn)) zero_le).trans
    (le_escSeparation_conjTrans ha b r t n))

/-- Invariance of Hochman's Exponential Separation Condition under invertible affine conjugacy
$x \mapsto a x + b$ ($a \ne 0$). -/
theorem satisfiesESC_conjTrans_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r t : ι → ℝ) :
    SatisfiesESC r (conjTrans a b r t) ↔ SatisfiesESC r t :=
  ⟨fun h ↦ conjTrans_inv ha b r t ▸ satisfiesESC_conjTrans_of_ne_zero (inv_ne_zero ha)
    (-a⁻¹ * b) h, satisfiesESC_conjTrans_of_ne_zero ha b⟩

/-- Invariance of the Strong Exponential Separation Condition under invertible affine conjugacy
$x \mapsto a x + b$ ($a \ne 0$). -/
theorem isStronglyExpSeparated_conjTrans_iff {a : ℝ} (ha : a ≠ 0) (b : ℝ) (r t : ι → ℝ) :
    IsStronglyExpSeparated r (conjTrans a b r t) ↔ IsStronglyExpSeparated r t :=
  ⟨fun h ↦ conjTrans_inv ha b r t ▸ isStronglyExpSeparated_conjTrans_of_ne_zero (inv_ne_zero ha)
    (-a⁻¹ * b) h, isStronglyExpSeparated_conjTrans_of_ne_zero ha b⟩

private def blockFlatten (e : κ → Word ι) : Word κ → Word ι
  | [] => []
  | j :: U => e j ++ blockFlatten e U

private lemma length_blockFlatten {m : ℕ} {e : κ → Word ι} (he_len : ∀ j, (e j).length = m)
    (W : Word κ) : (blockFlatten e W).length = m * W.length := by
  induction W with
  | nil => simp [blockFlatten]
  | cons j U ih =>
    simp only [blockFlatten, List.length_append, he_len j, ih, List.length_cons]; ring

private lemma injective_blockFlatten {m : ℕ} (hm : 1 ≤ m) {e : κ → Word ι}
    (he_inj : Function.Injective e) (he_len : ∀ j, (e j).length = m) :
    Function.Injective (blockFlatten e) := by
  intro W₁; induction W₁ with
  | nil =>
    intro W₂ h; cases W₂ with
    | nil => rfl
    | cons j₂ _ =>
      have hlen := congrArg List.length h
      simp only [blockFlatten, List.length_nil, List.length_append, he_len j₂] at hlen; omega
  | cons j₁ U₁ ih =>
    intro W₂ h; cases W₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [blockFlatten, List.length_nil, List.length_append, he_len j₁] at hlen; omega
    | cons j₂ U₂ =>
      simp only [blockFlatten] at h
      obtain ⟨hj, hU⟩ := List.append_inj h ((he_len j₁).trans (he_len j₂).symm)
      rw [he_inj hj, ih hU]

private lemma wordProd_blockFlatten (e : κ → Word ι) (r : ι → ℝ) (W : Word κ) :
    wordProd (fun j ↦ wordProd r (e j)) W = wordProd r (blockFlatten e W) := by
  induction W with
  | nil => simp [blockFlatten]
  | cons j U ih => simp [blockFlatten, wordProd_cons, wordProd_append, ih]

private lemma wordMap_blockFlatten (e : κ → Word ι) (r t : ι → ℝ) (W : Word κ) (x : ℝ) :
    wordMap (affineSimIFS (fun j ↦ wordProd r (e j))
      (fun j ↦ wordMap (affineSimIFS r t) (e j) 0)) W x =
      wordMap (affineSimIFS r t) (blockFlatten e W) x := by
  induction W with
  | nil => simp [blockFlatten]
  | cons j U ih =>
    simp only [wordMap_cons, Function.comp_apply, affineSimIFS_apply, ih, blockFlatten,
      wordMap_append]
    exact (wordMap_affineSimIFS r t (e j) _).symm

/-- **Block subsystem inheritance of Strong Exponential Separation**: if $(r, t)$ satisfies
`Dynamics.IsStronglyExpSeparated` and $e : \kappa \to \mathrm{Word}\,\iota$ injects $\kappa$ into
words of fixed length $m \ge 1$, then the induced block IFS with ratios $r'_j = r_{e(j)}$ and
translations $t'_j = f_{e(j)}(0)$ also satisfies `Dynamics.IsStronglyExpSeparated`. -/
theorem IsStronglyExpSeparated.of_blockSubsystem {m : ℕ} (hm : 1 ≤ m) {e : κ → Word ι}
    (he_inj : Function.Injective e) (he_len : ∀ j : κ, (e j).length = m) {r t : ι → ℝ}
    (h : IsStronglyExpSeparated r t) :
    IsStronglyExpSeparated (fun j : κ ↦ wordProd r (e j))
      (fun j : κ ↦ wordMap (affineSimIFS r t) (e j) 0) := by
  rcases isStronglyExpSeparated_iff.mp h with ⟨c, hc, hev⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  refine isStronglyExpSeparated_iff.mpr
    ⟨c ^ m, pow_pos hc m, eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩⟩
  rw [← pow_mul]
  refine (hN₀ (m * n) (hn.trans (Nat.le_mul_of_pos_left n hm))).trans ?_
  rw [escSeparation_def]
  refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun V ↦ le_iInf fun hV ↦ le_iInf fun hUV ↦ ?_
  refine (escSeparation_le_wordSepDist ((length_blockFlatten he_len U).trans (by rw [hU]))
    ((length_blockFlatten he_len V).trans (by rw [hV]))
    (fun heq ↦ hUV (injective_blockFlatten hm he_inj he_len heq))).trans_eq ?_
  classical
  simp only [wordSepDist_def, wordProd_blockFlatten, wordMap_blockFlatten]

/-- Any exact overlap precludes `Dynamics.IsStronglyExpSeparated`. -/
theorem not_isStronglyExpSeparated_of_hasExactOverlap [Nonempty ι] {r t : ι → ℝ}
    (h : HasExactOverlap r t) : ¬ IsStronglyExpSeparated r t :=
  fun hs ↦ not_satisfiesESC_of_hasExactOverlap h hs.satisfiesESC

private lemma exists_split_of_ne_length_eq {n : ℕ} {u v : Word ι}
    (hu : u.length = n) (hv : v.length = n) (hne : u ≠ v) :
    ∃ (p : Word ι) (a b : ι) (u' v' : Word ι),
      a ≠ b ∧ u = p ++ a :: u' ∧ v = p ++ b :: v' := by
  induction u generalizing v n with
  | nil => exact (hne (List.length_eq_zero_iff.mp (hv.trans hu.symm)).symm).elim
  | cons x xs ih =>
    cases v with
    | nil => simp at hu hv; omega
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        rcases n with _ | m
        · simp at hu
        · obtain ⟨p, a, b, u', v', hab, hxs, hys⟩ :=
            ih (Nat.succ.inj hu) (Nat.succ.inj hv) fun h ↦ hne (congrArg (x :: ·) h)
          exact ⟨x :: p, a, b, u', v', hab, by simp [hxs], by simp [hys]⟩
      · exact ⟨[], x, y, xs, ys, hxy, rfl, rfl⟩

/-- Positive witness: every signed 1D affine similarity IFS satisfying the Strong Separation
Condition on `Set.range (affineSimCodingMap r t)` satisfies `Dynamics.IsStronglyExpSeparated`. -/
theorem isStronglyExpSeparated_of_satisfiesSSC_abs [Finite ι] {r t : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hssc : SatisfiesSSC (affineSimIFS r t) (Set.range (affineSimCodingMap r t))) :
    IsStronglyExpSeparated r t := by
  classical
  cases nonempty_fintype ι
  set K := Set.range (affineSimCodingMap r t)
  rcases isEmpty_or_nonempty ι with _ | _
  · refine isStronglyExpSeparated_iff.mpr ⟨1, zero_lt_one, Eventually.of_forall fun n ↦ ?_⟩
    rw [escSeparation_def]
    refine le_iInf fun u ↦ le_iInf fun _ ↦ le_iInf fun v ↦ le_iInf fun _ ↦ le_iInf fun hne ↦ ?_
    cases u with
    | cons a _ => exact (IsEmpty.false a).elim
    | nil => cases v with | cons b _ => exact (IsEmpty.false b).elim | nil => exact (hne rfl).elim
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |r i|)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  have hpair : ∀ p : ι × ι, p.1 ≠ p.2 → ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ affineSimIFS r t p.1 '' K, ∀ b ∈ affineSimIFS r t p.2 '' K, δ ≤ dist a b := by
    intro p hp
    have hc : ∀ i, IsCompact (affineSimIFS r t i '' K) := fun i ↦
      hssc.isCompact.image (hsim i).continuous
    obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀⟩, hmin⟩ := ((hc p.1).prod (hc p.2)).exists_isMinOn
      ((hssc.nonempty.image _).prod (hssc.nonempty.image _)) continuous_dist.continuousOn
    exact ⟨dist a₀ b₀, dist_pos.mpr fun h ↦ Set.disjoint_left.mp (hssc.pairwise_disjoint hp) ha₀
      (h ▸ hb₀), fun a ha b hb ↦ hmin (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · choose δ hδ_pos hδ_le using fun p : {p : ι × ι // p ∈ S} ↦
      hpair p.1 (Finset.mem_filter.mp p.2).2
    let δ₀ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) δ
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).mpr fun p _ ↦ hδ_pos p
    let c : ℝ := min 1 δ₀ * r_min
    refine isStronglyExpSeparated_iff.mpr ⟨c, mul_pos (lt_min zero_lt_one hδ₀_pos) hr_min_pos,
      eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [escSeparation_def]
    refine le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hne ↦ ?_
    rw [wordSepDist_def]
    split_ifs with hprod
    · obtain ⟨p, a, b, u', v', hab, rfl, rfl⟩ := exists_split_of_ne_length_eq hu hv hne
      have hp_lt : p.length < n := by rw [List.length_append, List.length_cons] at hu; omega
      let i₀ := Classical.arbitrary ι
      let ω₀ : ℕ → ι := fun _ ↦ i₀
      have hK_mem : ∀ w : Word ι, wordMap (affineSimIFS r t) w (affineSimCodingMap r t ω₀) ∈ K :=
        fun w ↦ ⟨seqAppendWord w ω₀, affineSimCodingMap_seqAppendWord_abs hr0 hr1 w ω₀⟩
      have hpS : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      have hδ_sep : δ₀ ≤ dist (wordMap (affineSimIFS r t) (a :: u') (affineSimCodingMap r t ω₀))
          (wordMap (affineSimIFS r t) (b :: v') (affineSimCodingMap r t ω₀)) :=
        (Finset.inf'_le δ (Finset.mem_attach S ⟨(a, b), hpS⟩)).trans
          (hδ_le ⟨(a, b), hpS⟩ _ ⟨_, hK_mem u', rfl⟩ _ ⟨_, hK_mem v', rfl⟩)
      have hdist_eq :
          |wordMap (affineSimIFS r t) (p ++ a :: u') 0 -
              wordMap (affineSimIFS r t) (p ++ b :: v') 0| =
            |wordProd r p| * dist (wordMap (affineSimIFS r t) (a :: u') (affineSimCodingMap r t ω₀))
              (wordMap (affineSimIFS r t) (b :: v') (affineSimCodingMap r t ω₀)) := by
        have hfix : wordMap (affineSimIFS r t) (p ++ a :: u') (affineSimCodingMap r t ω₀) -
            wordMap (affineSimIFS r t) (p ++ b :: v') (affineSimCodingMap r t ω₀) =
            wordMap (affineSimIFS r t) (p ++ a :: u') 0 -
              wordMap (affineSimIFS r t) (p ++ b :: v') 0 := by
          rw [wordMap_affineSimIFS r t (p ++ a :: u'), wordMap_affineSimIFS r t (p ++ b :: v'),
            hprod]; ring
        rw [← hfix, ← Real.dist_eq, wordMap_append, Function.comp_apply, wordMap_append,
          Function.comp_apply, dist_wordMap_affineSimIFS]
      have hrp_ge : r_min ^ n ≤ |wordProd r p| := by
        have hr_min_le1 : r_min ≤ 1 :=
          (Finset.inf'_le (fun i ↦ |r i|) (Finset.mem_univ i₀)).trans (hr1 i₀).le
        refine (pow_le_pow_of_le_one hr_min_pos.le hr_min_le1 hp_lt.le).trans ?_
        rw [abs_wordProd_eq]; clear * - hr_min_pos
        induction p with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, pow_succ', wordProd_cons]
          exact mul_le_mul (Finset.inf'_le (fun i ↦ |r i|) (Finset.mem_univ x)) ih
            (pow_nonneg hr_min_pos.le _) (abs_nonneg _)
      have hpow_le : c ^ n ≤ |wordProd r p| * δ₀ := by
        rw [mul_pow]
        have hm : min 1 δ₀ ^ n ≤ δ₀ :=
          (pow_le_of_le_one (le_min zero_le_one hδ₀_pos.le) (min_le_left 1 δ₀)
            (by omega)).trans (min_le_right 1 δ₀)
        exact (mul_le_mul hm hrp_ge (pow_nonneg hr_min_pos.le n) hδ₀_pos.le).trans_eq (mul_comm _ _)
      refine ENNReal.ofReal_le_ofReal (hpow_le.trans ?_)
      rw [hdist_eq]; exact mul_le_mul_of_nonneg_left hδ_sep (abs_nonneg _)
    · exact le_top
  · refine isStronglyExpSeparated_iff.mpr ⟨1, zero_lt_one, eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩⟩
    rw [escSeparation_def]
    refine le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hne ↦ ?_
    obtain ⟨_, a, b, _, _, hab, _, _⟩ := exists_split_of_ne_length_eq hu hv hne
    exact (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩).elim

/-- Concrete positive witness: the signed Cantor IFS $f_0(x) = -\frac{1}{3} x + \frac{1}{3}$,
$f_1(x) = -\frac{1}{3} x + 1$ satisfies `Dynamics.IsStronglyExpSeparated`. -/
theorem isStronglyExpSeparated_signedCantorIFS :
    let r : Fin 2 → ℝ := fun _ ↦ -1 / 3
    let t : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 1
    IsStronglyExpSeparated r t := by
  intro r t
  have hr0 : ∀ i : Fin 2, 0 < |r i| := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 2, |r i| < 1 := fun _ ↦ by norm_num [r]
  have hsub : Set.range (affineSimCodingMap r t) ⊆ Set.Icc (0 : ℝ) 1 :=
    range_affineSimCodingMap_subset_of_mapsTo_abs hr0 hr1 isClosed_Icc
      ⟨0, by norm_num⟩ fun i x ⟨hx0, hx1⟩ ↦ by
        fin_cases i <;> simp only [affineSimIFS_apply, r, t] <;> norm_num <;>
          constructor <;> linarith
  refine isStronglyExpSeparated_of_satisfiesSSC_abs hr0 hr1 ⟨isCompact_range_affineSimCodingMap_abs
    hr0 hr1, Set.range_nonempty _, iUnion_image_range_affineSimCodingMap_abs hr0 hr1,
    fun i j hij ↦ ?_⟩
  dsimp only; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨hx0, hx1⟩ := hsub hx; obtain ⟨hy0, hy1⟩ := hsub hy
  simp only [affineSimIFS_apply, r, t] at hxy; fin_cases i <;> fin_cases j <;> simp_all <;> linarith

/-- Concrete negative witness: the overlapping signed IFS $f_0(x) = -\frac{1}{2} x$,
$f_1(x) = -\frac{1}{2} x$ fails `Dynamics.IsStronglyExpSeparated`. -/
theorem not_isStronglyExpSeparated_signedOverlap :
    ¬ IsStronglyExpSeparated (fun _ : Fin 2 ↦ (-1 / 2 : ℝ)) (fun _ ↦ 0) :=
  not_isStronglyExpSeparated_of_hasExactOverlap <|
    hasExactOverlap_iff.mpr ⟨1, [0], [1], le_rfl, rfl, rfl, by decide, rfl, rfl⟩

end StrongExponentialSeparation

/-! ### Section 3: Mauldin–Simon Equivalence with Restricted Lebesgue Measure -/

section MauldinSimonLebesgueEquivalence

variable {ι : Type*}

private lemma exists_delta_of_absolutelyContinuous {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (hac : μ ≪ ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ E : Set ℝ, MeasurableSet E → ν E < δ → μ E < ε := by
  by_contra! h
  have hex : ∀ k : ℕ, ∃ E : Set ℝ, MeasurableSet E ∧ ν E < (2 : ℝ≥0∞)⁻¹ ^ k ∧ ε ≤ μ E :=
    fun k ↦ h ((2 : ℝ≥0∞)⁻¹ ^ k) (ENNReal.pow_pos (by norm_num) k)
  choose E hE_meas hνE hμE using hex
  let G : ℕ → Set ℝ := fun N ↦ ⋃ k ≥ N, E k
  have hG_meas : ∀ N, MeasurableSet (G N) :=
    fun N ↦ MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hE_meas k
  let F : Set ℝ := ⋂ N : ℕ, G N
  have hνG : ∀ N : ℕ, ν (G N) ≤ (2 : ℝ≥0∞)⁻¹ ^ N * 2 := fun N ↦ by
    have hsub : G N ⊆ ⋃ j : ℕ, E (N + j) := fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
      exact mem_iUnion.mpr ⟨k - N, by rwa [Nat.add_sub_of_le hk]⟩
    calc ν (G N) ≤ ∑' j : ℕ, ν (E (N + j)) := (measure_mono hsub).trans (measure_iUnion_le _)
      _ ≤ ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (N + j) := tsum_le_tsum fun j ↦ (hνE (N + j)).le
      _ = (2 : ℝ≥0∞)⁻¹ ^ N * ∑' j : ℕ, (2 : ℝ≥0∞)⁻¹ ^ j := by
          simp_rw [pow_add]; exact ENNReal.tsum_mul_left
      _ = (2 : ℝ≥0∞)⁻¹ ^ N * 2 := by
          rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ by norm_num,
            show ((2⁻¹ : ℝ≥0∞))⁻¹ = 2 by simp]
  have hνF : ν F = 0 := by
    refine le_antisymm ?_ bot_le
    have ht : Tendsto (fun N : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ N * 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (Or.inr (by norm_num))
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall fun N ↦ (measure_mono (iInter_subset G N)).trans (hνG N))
  have hμF : μ F = 0 := hac hνF
  have htend : Tendsto (fun N : ℕ ↦ μ (G N)) atTop (𝓝 (μ F)) :=
    tendsto_measure_iInter_atTop (fun N ↦ (hG_meas N).nullMeasurableSet)
      (fun m n hmn ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hmn.trans hk, Subset.rfl⟩)
      ⟨0, measure_ne_top μ _⟩
  rw [hμF] at htend
  have hle : ∀ N : ℕ, ε ≤ μ (G N) := fun N ↦
    (hμE N).trans (measure_mono (subset_iUnion₂ (s := fun k (_ : k ≥ N) ↦ E k) N le_rfl))
  exact hε.not_ge (ge_of_tendsto' htend hle)

private lemma measure_preimage_wordMap_eq_zero [Fintype ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) {μ : Measure ℝ}
    (hμ : IsAffineSelfSimilarMeasure r t p μ) {A : Set ℝ} (hA : MeasurableSet A)
    (hμA : μ A = 0) (w : Word ι) :
    μ (wordMap (affineSimIFS r t) w ⁻¹' A) = 0 := by
  have hS : ∀ i, Continuous (affineSimIFS r t i) :=
    fun i ↦ (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous
  induction w generalizing A with
  | nil => simpa using hμA
  | cons i u ih =>
    have hstep : μ (affineSimIFS r t i ⁻¹' A) = 0 := by
      have hle : ENNReal.ofReal (p i) * μ (affineSimIFS r t i ⁻¹' A) ≤ μ A := by
        conv_rhs => rw [hμ.eq_sum_map]
        rw [finset_sum_measure_apply]
        have heq : ENNReal.ofReal (p i) * μ (affineSimIFS r t i ⁻¹' A) =
            (ENNReal.ofReal (p i) • μ.map (affineSimIFS r t i)) A := by
          rw [smul_apply, smul_eq_mul, Measure.map_apply (hS i).measurable hA]
        rw [heq]
        exact Finset.single_le_sum (f := fun j ↦ (ENNReal.ofReal (p j) •
          μ.map (affineSimIFS r t j)) A) (fun _ _ ↦ bot_le) (Finset.mem_univ i)
      rw [hμA, nonpos_iff_eq_zero, mul_eq_zero] at hle
      exact hle.resolve_left (ENNReal.ofReal_pos.mpr (hμ.pos i)).ne'
    have hpre : wordMap (affineSimIFS r t) (i :: u) ⁻¹' A =
        wordMap (affineSimIFS r t) u ⁻¹' (affineSimIFS r t i ⁻¹' A) := by
      ext x; simp [wordMap_cons]
    rw [hpre]; exact ih ((hS i).measurable hA) hstep

/-- **Mauldin–Simon / Bárány–Simon–Solomyak Lebesgue Equivalence**: if $\mu$ is an affine
self-similar probability measure for signed contractions $0 < |r_i| < 1$ on a finite nonempty
alphabet and $\mu \ll \mathrm{volume}$, then $\mathrm{volume}|_K \ll \mu$ and
$0 < \mathrm{volume}(K)$, where $K = \mathrm{range}(\pi)$. -/
theorem restrict_volume_absolutelyContinuous_of_isAffineSelfSimilarMeasure_absolutelyContinuous
    [Fintype ι] [Nonempty ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    {μ : Measure ℝ} (hμ : IsAffineSelfSimilarMeasure r t p μ) (hac : μ ≪ volume) :
    volume.restrict (Set.range (affineSimCodingMap r t)) ≪ μ ∧
      0 < volume (Set.range (affineSimCodingMap r t)) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  have _ := hμ.isProbabilityMeasure
  set K := Set.range (affineSimCodingMap r t)
  have hK : IsCompact K := isCompact_range_affineSimCodingMap_abs hr0 hr1
  have hμK_compl : μ Kᶜ = 0 := by
    rw [eq_bernoulliSelfSimilarMeasure_of_isAffineSelfSimilarMeasure_abs hr0 hr1 hμ]
    exact bernoulliSelfSimilarMeasure_support_abs hr0 hr1
  have hμK : μ K = 1 := (prob_compl_eq_zero_iff hK.isClosed.measurableSet).mp hμK_compl
  have hvolK_pos : 0 < volume K :=
    pos_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (hμK.symm.trans (hac h0))
  refine ⟨Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_, hvolK_pos⟩
  rw [Measure.restrict_apply hs]
  set A := s ∩ K
  have hA_meas : MeasurableSet A := hs.inter hK.isClosed.measurableSet
  have hμA : μ A = 0 := measure_mono_null inter_subset_left hμs
  by_contra hvolA_ne
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let J : Set ℝ := Metric.closedBall (0 : ℝ) R
  have hKJ : K ⊆ J := hKR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  have hμJ : μ J = 1 := le_antisymm prob_le_one (hμK ▸ measure_mono hKJ)
  obtain ⟨δ, hδ_pos, hδ_ac⟩ := exists_delta_of_absolutelyContinuous hac
    (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
  let δ' : ℝ≥0∞ := min δ 1
  have hδ'_pos : 0 < δ'.toReal := ENNReal.toReal_pos (lt_min hδ_pos zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1))
  let r_min : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |r i|)
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  let η : ℝ := min (1 / 2) (r_min * δ'.toReal / (8 * R))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hcomb := (ae_restrict_mem hA_meas).and (Besicovitch.ae_tendsto_measure_inter_div volume A)
  obtain ⟨x₀, hx₀A, hx₀_dens⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (s := A) hvolA_ne hcomb
  obtain ⟨ω₀, hω₀⟩ : x₀ ∈ K := hx₀A.2
  have h1_lt : ENNReal.ofReal (1 - η) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hx₀_dens.2.eventually (lt_mem_nhds h1_lt)))
  let ρ : ℝ := min (ρ₀ / 2) R
  have hρ_pos : 0 < ρ := lt_min (half_pos hρ₀_pos) hR_pos
  have hρ_ratio : ENNReal.ofReal (1 - η) <
      volume (A ∩ Metric.closedBall x₀ ρ) / volume (Metric.closedBall x₀ ρ) :=
    hρ₀_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; linarith [min_le_left (ρ₀ / 2) R])
      hρ_pos
  have hvol_ball : volume (Metric.closedBall x₀ ρ) = ENNReal.ofReal (2 * ρ) := by
    rw [Real.volume_closedBall]
  have hball_ne0 : volume (Metric.closedBall x₀ ρ) ≠ 0 := by
    rw [hvol_ball]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hball_top : volume (Metric.closedBall x₀ ρ) ≠ ⊤ := by
    rw [hvol_ball]; exact ENNReal.ofReal_ne_top
  have hvol_sdiff : volume (Metric.closedBall x₀ ρ \ A) ≤ ENNReal.ofReal (2 * η * ρ) := by
    have hgt := (ENNReal.lt_div_iff_mul_lt (Or.inl hball_ne0) (Or.inl hball_top)).mp hρ_ratio
    have hη_le12 : η ≤ 1 / 2 := min_le_left _ _
    rw [hvol_ball, ← ENNReal.ofReal_mul (by linarith)] at hgt
    have hsplit : volume (A ∩ Metric.closedBall x₀ ρ) + volume (Metric.closedBall x₀ ρ \ A) =
        ENNReal.ofReal (2 * ρ) := by
      rw [inter_comm, measure_inter_add_sdiff _ hA_meas, hvol_ball]
    have hsdiff_top : volume (Metric.closedBall x₀ ρ \ A) ≠ ⊤ :=
      ne_top_of_le_ne_top hball_top (measure_mono Set.sdiff_subset)
    have hinter_top : volume (A ∩ Metric.closedBall x₀ ρ) ≠ ⊤ :=
      ne_top_of_le_ne_top hball_top (measure_mono inter_subset_right)
    have htr := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hinter_top hsdiff_top, ENNReal.toReal_ofReal (by positivity)] at htr
    have hgt_r : (1 - η) * (2 * ρ) < (volume (A ∩ Metric.closedBall x₀ ρ)).toReal := by
      have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinter_top).mpr hgt
      rwa [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by positivity))] at h1
    rw [← ENNReal.ofReal_toReal hsdiff_top]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  let u : ℝ := ρ / (2 * R)
  have hu_pos : 0 < u := div_pos hρ_pos (by positivity)
  have hu_lt1 : u < 1 := (div_lt_one (by positivity)).mpr
    (by linarith [min_le_right (ρ₀ / 2) R])
  have hex_stop : ∃ n : ℕ, wordProd (fun i ↦ |r i|) (seqRestrict ω₀ n) ≤ u := by
    let r_max := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|)
    have hr_max0 : 0 ≤ r_max := (hr0 (Classical.arbitrary ι)).le.trans
      (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_max0 (sup_r_lt_one hr1)).eventually
        (gt_mem_nhds hu_pos))
    exact ⟨n, ((wordProd_le_pow_sup (fun i ↦ (hr0 i).le) (seqRestrict ω₀ n)).trans_eq
      (by rw [length_seqRestrict])).trans (hn n le_rfl).le⟩
  classical
  let n := Nat.find hex_stop
  have hn_spec : wordProd (fun i ↦ |r i|) (seqRestrict ω₀ n) ≤ u := Nat.find_spec hex_stop
  have hn_ne0 : n ≠ 0 := fun h0 ↦ by
    have h0' := hn_spec; rw [h0, seqRestrict_zero, wordProd_nil] at h0'; linarith
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn_ne0
  have hm_gt : u < wordProd (fun i ↦ |r i|) (seqRestrict ω₀ m) :=
    not_le.mp (Nat.find_min hex_stop (hm_eq ▸ Nat.lt_succ_self m : m < n))
  set w := seqRestrict ω₀ n
  have hw_lo : u * r_min ≤ wordProd (fun i ↦ |r i|) w := by
    have hprod_w : wordProd (fun i ↦ |r i|) w =
        wordProd (fun i ↦ |r i|) (seqRestrict ω₀ m) * |r (ω₀ m)| := by
      rw [show w = seqRestrict ω₀ (m + 1) from congrArg (seqRestrict ω₀) hm_eq,
        seqRestrict_succ_append, wordProd_append, wordProd_singleton]
    rw [hprod_w]
    exact mul_le_mul hm_gt.le (Finset.inf'_le (fun i ↦ |r i|) (Finset.mem_univ (ω₀ m)))
      hr_min_pos.le (wordProd_nonneg (fun i ↦ (hr0 i).le) _)
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1
  have hw_sub : wordMap (affineSimIFS r t) w '' J ⊆ Metric.closedBall x₀ ρ := by
    rintro _ ⟨z, hzJ, rfl⟩
    rw [Metric.mem_closedBall, ← hω₀, ← seqAppendWord_seqRestrict_seqShift ω₀ n,
      affineSimCodingMap_seqAppendWord_abs hr0 hr1, IsContractingSimilarity.dist_wordMap hsim]
    have hz_dist : dist z (affineSimCodingMap r t (seqShift^[n] ω₀)) ≤ 2 * R := by
      have hyJ : affineSimCodingMap r t (seqShift^[n] ω₀) ∈ J := hKJ (mem_range_self _)
      calc dist z (affineSimCodingMap r t (seqShift^[n] ω₀))
          ≤ dist z 0 + dist 0 (affineSimCodingMap r t (seqShift^[n] ω₀)) := dist_triangle _ 0 _
        _ ≤ R + R := add_le_add (Metric.mem_closedBall.mp hzJ)
            (by rw [dist_comm]; exact Metric.mem_closedBall.mp hyJ)
        _ = 2 * R := by ring
    calc wordProd (fun i ↦ |r i|) w * dist z (affineSimCodingMap r t (seqShift^[n] ω₀))
        ≤ u * (2 * R) := mul_le_mul hn_spec hz_dist dist_nonneg hu_pos.le
      _ = ρ := div_mul_cancel₀ ρ (by positivity)
  have himg_sdiff : wordMap (affineSimIFS r t) w '' (J \ wordMap (affineSimIFS r t) w ⁻¹' A) =
      (wordMap (affineSimIFS r t) w '' J) \ A := by
    ext y; simp only [mem_image, Set.mem_sdiff, mem_preimage]
    exact ⟨fun ⟨z, ⟨hzJ, hzA⟩, hzy⟩ ↦ ⟨⟨z, hzJ, hzy⟩, hzy ▸ hzA⟩,
      fun ⟨⟨z, hzJ, hzy⟩, hyA⟩ ↦ ⟨z, ⟨hzJ, fun hzA ↦ hyA (hzy ▸ hzA)⟩, hzy⟩⟩
  have hvol_scale := IsContractingSimilarity.volume_wordMap_image hsim w
    (J \ wordMap (affineSimIFS r t) w ⁻¹' A)
  rw [himg_sdiff] at hvol_scale
  have hprod_pos : 0 < wordProd (fun i ↦ |r i|) w := (mul_pos hu_pos hr_min_pos).trans_le hw_lo
  have hvol_prod_le : ENNReal.ofReal (wordProd (fun i ↦ |r i|) w) *
      volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A) ≤ ENNReal.ofReal (2 * η * ρ) :=
    hvol_scale.symm.trans_le ((measure_mono (sdiff_subset_sdiff_left hw_sub)).trans hvol_sdiff)
  have hJ_top : volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  have hvol_lt_δ : volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A) < δ := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_prod_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hprod_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hle_div : (volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A)).toReal ≤
        (2 * η * ρ) / (u * r_min) := by
      rw [le_div_iff₀ (mul_pos hu_pos hr_min_pos)]
      nlinarith [ENNReal.toReal_nonneg (a := volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A))]
    have hsimp_div : (2 * η * ρ) / (u * r_min) ≤ δ'.toReal / 2 := by
      have heq : (2 * η * ρ) / (u * r_min) = 4 * R * η / r_min := by
        dsimp [u]; field_simp [hR_pos.ne', hρ_pos.ne', hr_min_pos.ne']; ring
      rw [heq, div_le_iff₀ hr_min_pos]
      have hη_le : η ≤ r_min * δ'.toReal / (8 * R) := min_le_right _ _
      calc 4 * R * η ≤ 4 * R * (r_min * δ'.toReal / (8 * R)) :=
            mul_le_mul_of_nonneg_left hη_le (by positivity)
        _ = δ'.toReal / 2 * r_min := by field_simp [hR_pos.ne']; ring
    rw [← ENNReal.ofReal_toReal hJ_top]
    calc ENNReal.ofReal (volume (J \ wordMap (affineSimIFS r t) w ⁻¹' A)).toReal
        ≤ ENNReal.ofReal (δ'.toReal / 2) := ENNReal.ofReal_le_ofReal (hle_div.trans hsimp_div)
      _ < ENNReal.ofReal δ'.toReal := (ENNReal.ofReal_lt_ofReal_iff hδ'_pos).mpr (by linarith)
      _ = δ' := ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right δ 1))
      _ ≤ δ := min_le_left δ 1
  have hS_meas : Measurable (wordMap (affineSimIFS r t) w) :=
    (continuous_wordMap (fun i ↦ (hsim i).continuous) w).measurable
  have hμ_lt : μ (J \ wordMap (affineSimIFS r t) w ⁻¹' A) < 1 / 2 :=
    hδ_ac _ (Metric.isClosed_closedBall.measurableSet.diff (hS_meas hA_meas)) hvol_lt_δ
  have hpre0 : μ (wordMap (affineSimIFS r t) w ⁻¹' A) = 0 :=
    measure_preimage_wordMap_eq_zero hr0 hr1 hμ hA_meas hμA w
  have hμ_eq1 : μ (J \ wordMap (affineSimIFS r t) w ⁻¹' A) = 1 := by
    have hadd := measure_inter_add_sdiff J (hS_meas hA_meas) (μ := μ)
    rw [measure_mono_null inter_subset_right hpre0, zero_add, hμJ] at hadd; exact hadd
  rw [hμ_eq1] at hμ_lt; norm_num at hμ_lt

end MauldinSimonLebesgueEquivalence

end Dynamics

module

public import PaperLib.Dynamics.IteratedFunctionSystem.ProjectionEntropy
public import PaperLib.Dynamics.IteratedFunctionSystem.SignedSimilarity
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import PaperLib.MeasureTheory.Geometric.PlanarSlicing

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.MakerErgodic
import PaperLib.MeasureTheory.Geometric.MeasureSlicing
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Ergodic.BernoulliShift

/-!
# Exact Dimensionality of 1D Bernoulli Self-Similar Measures

This module proves Feng–Hu's theorem in one dimension: every 1D contracting Bernoulli affine
self-similar probability measure `ν = bernoulliSelfSimilarMeasure r t p` with `0 < |r i| < 1`,
`0 < p i`, and `∑ i, p i = 1` is exact dimensional, with both upper and lower Hausdorff
dimensions equal to the ratio of projection entropy to the Lyapunov exponent:
`bernoulliProjectionEntropy p (affineSimCodingMap r t) / (-∑ i, p i * Real.log |r i|)`.

The proof combines Besicovitch differentiation for the branch component measures, Maker's
dominated moving-index ergodic theorem for the conditional information ratios along shifted
symbolic orbits, Birkhoff's pointwise ergodic theorem for the symbolic entropy and Lyapunov sums,
and closed-ball bounded-ratio discretization of pointwise dimensions.

## Main declarations

- `Dynamics.isExactDimensional_bernoulliSelfSimilarMeasure`: exact dimensionality and upper/lower
  measure Hausdorff dimension formulas for `bernoulliSelfSimilarMeasure r t p`.
- `Dynamics.hasMeasureHausdorffDim_bernoulliSelfSimilarMeasure_eq_bernoulliProjectionEntropy`:
  `HasMeasureHausdorffDim` formulation of the exact dimension identity.
- `Dynamics.bernoulliProjectionEntropy_eq_lyapunov_mul_dim_of_hasMeasureHausdorffDim`:
  projection entropy equals Lyapunov exponent times Hausdorff dimension whenever the measure has
  exact Hausdorff dimension `ENNReal.ofReal d`.
- `Dynamics.exists_nontrivial_selfSimilarExactDim_pos`: separation witness on `Fin 2` comparing a
  zero-dimensional collapsed system (`t = 0`) and the middle-thirds Cantor measure of dimension
  `Real.log 2 / Real.log 3 > 0`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Dynamics

section ClosedBallAndRadius

private lemma measurable_measure_closedBall_finite {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) :
    Measurable (fun x : X ↦ μ (Metric.closedBall x r)) := by
  have heq : (fun x : X ↦ μ (Metric.closedBall x r)) =
      fun x : X ↦ ⨅ n : ℕ, μ (Metric.ball x (r + 1 / ((n : ℝ) + 1))) := by
    ext x
    let S : ℕ → Set X := fun n ↦ Metric.ball x (r + 1 / ((n : ℝ) + 1))
    have hanti : Antitone S := fun m n hmn ↦ Metric.ball_subset_ball <| by
      have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith
    have hcb : Metric.closedBall x r = ⋂ n : ℕ, S n := by
      ext z
      simp only [Metric.mem_closedBall, mem_iInter, Metric.mem_ball, S]
      constructor
      · intro hz n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hz
        have hlim : Tendsto (fun n : ℕ ↦ r + 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
          simpa [one_div] using
            (tendsto_const_nhds (x := r)).add tendsto_one_div_add_atTop_nhds_zero_nat
        exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hz n).le)
    have hmeas : ∀ n : ℕ, NullMeasurableSet (S n) μ :=
      fun _ ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet
    rw [hcb, MeasureTheory.measure_iInter_eq_iInf_measure_iInter_le hmeas
      ⟨0, measure_ne_top μ (S 0)⟩]
    refine iInf_congr fun n ↦ congrArg μ (Set.ext fun z ↦ ?_)
    simp only [Set.mem_iInter]
    exact ⟨fun hz ↦ hz n le_rfl, fun hz j hj ↦ hanti hj hz⟩
  rw [heq]
  exact Measurable.iInf fun n ↦ measurable_measure_ball μ (r + 1 / ((n : ℝ) + 1))

private lemma abs_wordProd_eq' {ι : Type*} (r : ι → ℝ) (w : Word ι) :
    |wordProd r w| = wordProd (fun i ↦ |r i|) w := by
  induction w with
  | nil => simp
  | cons _ _ ih => rw [wordProd_cons, wordProd_cons, abs_mul, ih]

private lemma wordProd_seqRestrict_eq_prod' {ι : Type*} (r : ι → ℝ) (ω : ℕ → ι) (n : ℕ) :
    wordProd r (seqRestrict ω n) = ∏ k ∈ Finset.range n, r (ω k) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']
    simp [mul_comm]

private noncomputable def exactDimRad {ι : Type*} (r : ι → ℝ) (D : ℝ)
    (ω : ℕ → ι) (n : ℕ) : ℝ :=
  D * |wordProd r (seqRestrict ω n)|

private lemma exactDimRad_zero {ι : Type*} (r : ι → ℝ) (D : ℝ) (ω : ℕ → ι) :
    exactDimRad r D ω 0 = D := by
  simp [exactDimRad]

private lemma exactDimRad_pos {ι : Type*} (r : ι → ℝ) (D : ℝ) (hD : 0 < D)
    (hr0 : ∀ i, 0 < |r i|) (ω : ℕ → ι) (n : ℕ) :
    0 < exactDimRad r D ω n := by
  rw [exactDimRad, abs_wordProd_eq']
  exact mul_pos hD (wordProd_pos hr0 _)

private lemma exactDimRad_le {ι : Type*} [Finite ι] [Nonempty ι] (r : ι → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) (n : ℕ) :
    exactDimRad r D ω n ≤ D := by
  cases nonempty_fintype ι
  rw [exactDimRad, abs_wordProd_eq']
  have hle1 : wordProd (fun i ↦ |r i|) (seqRestrict ω n) ≤ 1 := by
    have hpow := (wordProd_le_pow_sup (fun i ↦ (hr0 i).le) (seqRestrict ω n)).trans_eq
      (by rw [length_seqRestrict])
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|) :=
      (hr0 (Classical.arbitrary ι)).le.trans
        (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
    exact hpow.trans (pow_le_one₀ hsup_nn (sup_r_lt_one hr1).le)
  simpa using mul_le_mul_of_nonneg_left hle1 hD

private lemma exactDimRad_ratio_bound {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) (D : ℝ)
    (hD : 0 < D) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) (n : ℕ) :
    let c := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |r i|)
    c * exactDimRad r D ω n ≤ exactDimRad r D ω (n + 1) ∧
      exactDimRad r D ω (n + 1) ≤ exactDimRad r D ω n := by
  intro c
  have hstep : exactDimRad r D ω (n + 1) = exactDimRad r D ω n * |r (ω n)| := by
    simp only [exactDimRad, seqRestrict_succ_append, wordProd_append, wordProd_singleton,
      abs_mul]
    ring
  have hpos : 0 < exactDimRad r D ω n := exactDimRad_pos r D hD hr0 ω n
  have hc_le : c ≤ |r (ω n)| := Finset.inf'_le (fun i ↦ |r i|) (Finset.mem_univ (ω n))
  have hr_le : |r (ω n)| ≤ 1 := (hr1 (ω n)).le
  rw [hstep]
  exact ⟨(mul_le_mul_of_nonneg_right hc_le hpos.le).trans_eq (mul_comm _ _),
    mul_le_of_le_one_right hpos.le hr_le⟩

private lemma exactDimRad_tendsto_zero {ι : Type*} [Finite ι] [Nonempty ι] (r : ι → ℝ) (D : ℝ)
    (hD : 0 ≤ D) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (ω : ℕ → ι) :
    Tendsto (exactDimRad r D ω) atTop (𝓝 0) := by
  cases nonempty_fintype ι
  let ρ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |r i|)
  have hρ0 : 0 ≤ ρ := (hr0 (Classical.arbitrary ι)).le.trans
    (Finset.le_sup' (fun i ↦ |r i|) (Finset.mem_univ _))
  have ht : Tendsto (fun n : ℕ ↦ D * ρ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 (sup_r_lt_one hr1)).const_mul D
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n ↦ ?_) (fun n ↦ ?_)
  · exact mul_nonneg hD (abs_nonneg _)
  · rw [exactDimRad, abs_wordProd_eq']
    exact mul_le_mul_of_nonneg_left
      ((wordProd_le_pow_sup (fun i ↦ (hr0 i).le) (seqRestrict ω n)).trans_eq
        (by rw [length_seqRestrict])) hD

private lemma exactDimRad_succ_shift {ι : Type*} (r : ι → ℝ) (D : ℝ) (ω : ℕ → ι) (n : ℕ) :
    exactDimRad r D ω (n + 1) = |r (ω 0)| * exactDimRad r D (seqShift ω) n := by
  simp only [exactDimRad, seqRestrict_succ, wordProd_cons, abs_mul]
  ring

private lemma preimage_affineSimIFS_closedBall_exactDimRad {ι : Type*} [Finite ι]
    {r t : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (D : ℝ)
    (ω : ℕ → ι) (n : ℕ) :
    (affineSimIFS r t (ω 0)) ⁻¹'
        Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)) =
      Metric.closedBall (affineSimCodingMap r t (seqShift ω))
        (exactDimRad r D (seqShift ω) n) := by
  have hsim := isContractingSimilarity_abs_affineSimIFS (t := t) hr0 hr1 (ω 0)
  have hpi : affineSimCodingMap r t ω =
      affineSimIFS r t (ω 0) (affineSimCodingMap r t (seqShift ω)) := by
    conv_lhs => rw [← seqPrepend_zero_seqShift ω]
    exact affineSimCodingMap_seqPrepend_abs hr0 hr1 (ω 0) (seqShift ω)
  ext x
  rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, hpi, hsim.dist_eq,
    exactDimRad_succ_shift]
  exact mul_le_mul_iff_right₀ (hr0 (ω 0))

private lemma shift_eq_seqShift (ι : Type*) : TauCeti.Probability.shift ι = seqShift := rfl

end ClosedBallAndRadius

section ComponentMeasuresAndRadonNikodym

private noncomputable def branchMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (r t p : ι → ℝ) (i : ι) : Measure ℝ :=
  ENNReal.ofReal (p i) • (bernoulliSelfSimilarMeasure r t p).map (affineSimIFS r t i)

private lemma branchMeasure_eq_map_restrict {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r t p : ι → ℝ) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    branchMeasure r t p i =
      ((bernoulliSymMeasure p).restrict {ω : ℕ → ι | ω 0 = i}).map (affineSimCodingMap r t) := by
  have hπ : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap_abs hr0 hr1
  have hprep : Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) := measurable_seqAppendWord [i]
  have hS : Measurable (affineSimIFS r t i) :=
    (isContractingSimilarity_abs_affineSimIFS hr0 hr1 i).continuous.measurable
  rw [bernoulliSymMeasure_restrict_cylinderOne hp0 hp1 i,
    Measure.map_smul _ hπ.aemeasurable, Measure.map_map hπ hprep]
  have hcomp : affineSimCodingMap r t ∘ seqPrepend i =
      affineSimIFS r t i ∘ affineSimCodingMap r t :=
    funext (affineSimCodingMap_seqPrepend_abs hr0 hr1 i)
  rw [hcomp, ← Measure.map_map hS hπ, branchMeasure, bernoulliSelfSimilarMeasure_def]

private lemma branchMeasure_le_selfSimilar {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r t p : ι → ℝ) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    branchMeasure r t p i ≤ bernoulliSelfSimilarMeasure r t p := by
  have hss := isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1
  rw [Measure.le_iff']
  intro s
  conv_rhs => rw [hss.eq_sum_map]
  have hsum : (∑ j : ι, ENNReal.ofReal (p j) •
      (bernoulliSelfSimilarMeasure r t p).map (affineSimIFS r t j)) s =
      ∑ j : ι, (ENNReal.ofReal (p j) •
        (bernoulliSelfSimilarMeasure r t p).map (affineSimIFS r t j)) s := by
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a u ha ih => simp [Finset.sum_cons, ih]
  rw [hsum]
  exact Finset.single_le_sum
    (f := fun j ↦ (ENNReal.ofReal (p j) •
      (bernoulliSelfSimilarMeasure r t p).map (affineSimIFS r t j)) s)
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)

private lemma isFiniteMeasure_branchMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r t p : ι → ℝ) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    IsFiniteMeasure (branchMeasure r t p i) := by
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  exact isFiniteMeasure_of_le _ (branchMeasure_le_selfSimilar r t p hr0 hr1 hp0 hp1 i)

private lemma branchMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    let π := affineSimCodingMap r t
    let m := bernoulliSymMeasure p
    let ν := bernoulliSelfSimilarMeasure r t p
    let η := @ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
      inferInstance inferInstance inferInstance inferInstance inferInstance id π m
      (isFiniteMeasure_bernoulliSymMeasure hp0 hp1)
    branchMeasure r t p i = ν.withDensity fun y ↦ η y {ω : ℕ → ι | ω 0 = i} := by
  intro π m ν η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  have hA : MeasurableSet {ω : ℕ → ι | ω 0 = i} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  rw [branchMeasure_eq_map_restrict r t p hr0 hr1 hp0 hp1 i]
  ext E hE
  rw [withDensity_apply _ hE, Measure.map_apply hπ hE, Measure.restrict_apply (hπ hE)]
  dsimp only [ν]
  rw [bernoulliSelfSimilarMeasure_def, setLIntegral_map hE (Kernel.measurable_coe η hA) hπ,
    ProbabilityTheory.setLIntegral_preimage_condDistrib hπ measurable_id.aemeasurable hA hE,
    Set.preimage_id, Set.inter_comm]

private lemma branchMeasure_rnDeriv_ae {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (i : ι) :
    let π := affineSimCodingMap r t
    let m := bernoulliSymMeasure p
    let ν := bernoulliSelfSimilarMeasure r t p
    let η := @ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
      inferInstance inferInstance inferInstance inferInstance inferInstance id π m
      (isFiniteMeasure_bernoulliSymMeasure (fun j ↦ (hp0 j).le) hp1)
    (branchMeasure r t p i).rnDeriv ν =ᵐ[ν] fun y ↦ η y {ω : ℕ → ι | ω 0 = i} := by
  intro π m ν η
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hA : MeasurableSet {ω : ℕ → ι | ω 0 = i} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  rw [branchMeasure_eq_withDensity r t p hr0 hr1 (fun j ↦ (hp0 j).le) hp1 i]
  exact Measure.rnDeriv_withDensity ν (Kernel.measurable_coe η hA)

private lemma branchMeasure_closedBall_succ_shift {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (D : ℝ) (ω : ℕ → ι) (n : ℕ) :
    branchMeasure r t p (ω 0)
        (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1))) =
      ENNReal.ofReal (p (ω 0)) *
        bernoulliSelfSimilarMeasure r t p
          (Metric.closedBall (affineSimCodingMap r t (seqShift ω))
            (exactDimRad r D (seqShift ω) n)) := by
  have hS : Measurable (affineSimIFS r t (ω 0)) :=
    (isContractingSimilarity_abs_affineSimIFS hr0 hr1 (ω 0)).continuous.measurable
  rw [branchMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply hS Metric.isClosed_closedBall.measurableSet,
    preimage_affineSimIFS_closedBall_exactDimRad hr0 hr1 D ω n]

end ComponentMeasuresAndRadonNikodym

section MakerFunctionAndTailBound

private noncomputable def exactDimMakerFun {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (r t p : ι → ℝ) (D : ℝ) (n : ℕ) (ω : ℕ → ι) : ℝ :=
  -Real.log
    ((branchMeasure r t p (ω 0)
        (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal /
      (bernoulliSelfSimilarMeasure r t p
        (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal)

private lemma measurable_exactDimMakerFun {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r t p : ι → ℝ) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (D : ℝ) (n : ℕ) :
    Measurable (exactDimMakerFun r t p D n) := by
  classical
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hπ : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap_abs hr0 hr1
  let piece : ι → Word ι → (ℕ → ι) → ℝ := fun i w ω ↦
    ({ω' : ℕ → ι | ω' 0 = i} ∩ PiNat.wordCylinder w).indicator
      (fun ω' ↦ -Real.log
        ((branchMeasure r t p i
            (Metric.closedBall (affineSimCodingMap r t ω') (D * |wordProd r w|))).toReal /
          (bernoulliSelfSimilarMeasure r t p
            (Metric.closedBall (affineSimCodingMap r t ω') (D * |wordProd r w|))).toReal))
      ω
  have hpiece_meas (i : ι) (w : Word ι) : Measurable (piece i w) := by
    have _ := isFiniteMeasure_branchMeasure r t p hr0 hr1 hp0 hp1 i
    have hAi : MeasurableSet {ω' : ℕ → ι | ω' 0 = i} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    have hm1 : Measurable fun ω' : ℕ → ι ↦
        (branchMeasure r t p i
          (Metric.closedBall (affineSimCodingMap r t ω') (D * |wordProd r w|))).toReal :=
      ENNReal.measurable_toReal.comp
        ((measurable_measure_closedBall_finite (branchMeasure r t p i) _).comp hπ)
    have hm2 : Measurable fun ω' : ℕ → ι ↦
        (bernoulliSelfSimilarMeasure r t p
          (Metric.closedBall (affineSimCodingMap r t ω') (D * |wordProd r w|))).toReal :=
      ENNReal.measurable_toReal.comp
        ((measurable_measure_closedBall_finite (bernoulliSelfSimilarMeasure r t p) _).comp hπ)
    exact ((hm1.div hm2).log.neg).indicator (hAi.inter (PiNat.measurableSet_wordCylinder w))
  have heq : exactDimMakerFun r t p D n =
      fun ω ↦ ∑ i : ι, ∑ w ∈ wordsOfLengthFinset ι (n + 1), piece i w ω := by
    ext ω
    have hw_mem : seqRestrict ω (n + 1) ∈ wordsOfLengthFinset ι (n + 1) :=
      mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω (n + 1))
    have hω_cyl : ω ∈ PiNat.wordCylinder (seqRestrict ω (n + 1)) := by
      rw [PiNat.mem_wordCylinder_iff]
      intro k hk
      rw [length_seqRestrict] at hk
      exact (seqRestrict_getElem hk).symm
    have hsum_w (i : ι) :
        ∑ w ∈ wordsOfLengthFinset ι (n + 1), piece i w ω = piece i (seqRestrict ω (n + 1)) ω := by
      refine Finset.sum_eq_single (seqRestrict ω (n + 1)) (fun w hw hne ↦ ?_)
        (fun hnot ↦ (hnot hw_mem).elim)
      refine Set.indicator_of_notMem (fun h ↦ hne ?_) _
      have hw_len : w.length = n + 1 := mem_wordsOfLengthFinset_iff.mp hw
      have hwc := h.2
      rw [PiNat.mem_wordCylinder_iff] at hwc
      refine List.ext_getElem (by rw [hw_len, length_seqRestrict]) fun k hk1 hk2 ↦ ?_
      rw [seqRestrict_getElem (by simpa [length_seqRestrict] using hk2)]
      exact (hwc k hk1).symm
    simp_rw [hsum_w]
    rw [Finset.sum_eq_single (ω 0)
        (fun i _ hne ↦ Set.indicator_of_notMem
          (fun (h : ω ∈ {ω' : ℕ → ι | ω' 0 = i} ∩ PiNat.wordCylinder (seqRestrict ω (n + 1))) ↦
            hne h.1.symm) _)
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    rw [Set.indicator_of_mem (Set.mem_inter rfl hω_cyl)]
    rfl
  rw [heq]
  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun w _ ↦ hpiece_meas i w

private lemma exactDimMakerFun_nonneg {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (r t p : ι → ℝ) (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (D : ℝ) (n : ℕ) (ω : ℕ → ι) :
    0 ≤ exactDimMakerFun r t p D n ω := by
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  dsimp only [exactDimMakerFun]
  by_cases ha0 : (branchMeasure r t p (ω 0)
      (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal = 0
  · simp [ha0]
  by_cases hb0 : (bernoulliSelfSimilarMeasure r t p
      (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal = 0
  · simp [hb0]
  have ha_pos : 0 < (branchMeasure r t p (ω 0)
      (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha0)
  have hb_pos : 0 < (bernoulliSelfSimilarMeasure r t p
      (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1)))).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb0)
  have hab := ENNReal.toReal_mono (measure_ne_top _ _)
    ((branchMeasure_le_selfSimilar r t p hr0 hr1 hp0 hp1 (ω 0))
      (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω (n + 1))))
  exact neg_nonneg.mpr
    (Real.log_nonpos (div_pos ha_pos hb_pos).le (div_le_one_of_le₀ hab hb_pos.le))

private lemma exactDimMakerFun_exp_tail {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {D : ℝ} (hD : 0 < D) :
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℕ,
      bernoulliSymMeasure p {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < exactDimMakerFun r t p D n ω} ≤
        ENNReal.ofReal (((Fintype.card ι : ℝ) * N) * Real.exp (-(1 : ℝ) * (k : ℝ))) := by
  obtain ⟨N, hN_pos, hBes⟩ := MeasureTheory.exists_besicovitch_multiplicity ℝ
  refine ⟨N, hN_pos, fun k ↦ ?_⟩
  let m := bernoulliSymMeasure p
  let π := affineSimCodingMap r t
  let ν := bernoulliSelfSimilarMeasure r t p
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  let E : ι → Set ℝ := fun i ↦ {y : ℝ | ∃ ρ ∈ Set.Ioc 0 D,
    branchMeasure r t p i (Metric.closedBall y ρ) ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ))) * ν (Metric.closedBall y ρ)}
  have hcov : {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < exactDimMakerFun r t p D n ω} ⊆
      ⋃ i : ι, ({ω : ℕ → ι | ω 0 = i} ∩ π ⁻¹' E i) := by
    rintro ω ⟨n, hn⟩
    refine mem_iUnion.mpr ⟨ω 0, rfl, ?_⟩
    let B := Metric.closedBall (π ω) (exactDimRad r D ω (n + 1))
    have ha_nn : 0 ≤ (branchMeasure r t p (ω 0) B).toReal := ENNReal.toReal_nonneg
    have hb_nn : 0 ≤ (ν B).toReal := ENNReal.toReal_nonneg
    have hlog_neg : Real.log ((branchMeasure r t p (ω 0) B).toReal / (ν B).toReal) < -(k : ℝ) := by
      change (k : ℝ) < -Real.log ((branchMeasure r t p (ω 0) B).toReal / (ν B).toReal) at hn
      linarith
    have hlt_zero : Real.log ((branchMeasure r t p (ω 0) B).toReal / (ν B).toReal) < 0 :=
      lt_of_lt_of_le hlog_neg (neg_nonpos.mpr (Nat.cast_nonneg k))
    have hdiv_pos : 0 < (branchMeasure r t p (ω 0) B).toReal / (ν B).toReal := by
      by_contra hle
      have h0 : (branchMeasure r t p (ω 0) B).toReal / (ν B).toReal = 0 :=
        le_antisymm (not_lt.mp hle) (div_nonneg ha_nn hb_nn)
      rw [h0, Real.log_zero] at hlt_zero
      exact (lt_irrefl (0 : ℝ)) hlt_zero
    have hb_pos : 0 < (ν B).toReal := by
      by_contra hle
      have hb0 : (ν B).toReal = 0 := le_antisymm (not_lt.mp hle) hb_nn
      rw [hb0, div_zero] at hdiv_pos
      exact (lt_irrefl (0 : ℝ)) hdiv_pos
    have hratio_lt : (branchMeasure r t p (ω 0) B).toReal / (ν B).toReal <
        Real.exp (-(k : ℝ)) := by
      rwa [← Real.log_lt_iff_lt_exp hdiv_pos]
    have hreal_le : (branchMeasure r t p (ω 0) B).toReal ≤
        Real.exp (-(k : ℝ)) * (ν B).toReal := ((div_lt_iff₀ hb_pos).mp hratio_lt).le
    have _ := isFiniteMeasure_branchMeasure r t p hr0 hr1 hp0 hp1 (ω 0)
    have henn_le : branchMeasure r t p (ω 0) B ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ))) * ν B := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (branchMeasure r t p (ω 0)) B),
        ← ENNReal.ofReal_toReal (measure_ne_top ν B),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hreal_le
    refine ⟨exactDimRad r D ω (n + 1),
      ⟨exactDimRad_pos r D hD hr0 ω (n + 1),
        exactDimRad_le r D hD.le hr0 hr1 ω (n + 1)⟩, henn_le⟩
  have hterm (i : ι) : m ({ω : ℕ → ι | ω 0 = i} ∩ π ⁻¹' E i) ≤
      ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) := by
    let T := toMeasurable (branchMeasure r t p i) (E i)
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
    have hAi : MeasurableSet {ω : ℕ → ι | ω 0 = i} :=
      measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    calc m ({ω : ℕ → ι | ω 0 = i} ∩ π ⁻¹' E i)
        ≤ m (π ⁻¹' T ∩ {ω : ℕ → ι | ω 0 = i}) := measure_mono fun ω ⟨h1, h2⟩ ↦
            ⟨subset_toMeasurable _ (E i) h2, h1⟩
      _ = (m.restrict {ω : ℕ → ι | ω 0 = i}) (π ⁻¹' T) :=
            (Measure.restrict_apply (hπ hT_meas)).symm
      _ = branchMeasure r t p i T := by
            rw [← Measure.map_apply hπ hT_meas,
              branchMeasure_eq_map_restrict r t p hr0 hr1 (fun j ↦ (hp0 j).le) hp1 i]
      _ = branchMeasure r t p i (E i) := measure_toMeasurable _
      _ ≤ ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) * ν Set.univ :=
            hBes (branchMeasure r t p i) ν D (Real.exp (-(k : ℝ))) hD (Real.exp_pos _).le
      _ = ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) := by rw [measure_univ, mul_one]
  calc m {ω : ℕ → ι | ∃ n : ℕ, (k : ℝ) < exactDimMakerFun r t p D n ω}
      ≤ m (⋃ i : ι, ({ω : ℕ → ι | ω 0 = i} ∩ π ⁻¹' E i)) := measure_mono hcov
    _ ≤ ∑ i : ι, m ({ω : ℕ → ι | ω 0 = i} ∩ π ⁻¹' E i) := measure_iUnion_fintype_le m _
    _ ≤ ∑ _i : ι, ENNReal.ofReal ((N : ℝ) * Real.exp (-(k : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ENNReal.ofReal (((Fintype.card ι : ℝ) * N) * Real.exp (-(1 : ℝ) * (k : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          mul_assoc, neg_one_mul]

private lemma ae_condDistrib_cylinderOne_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    let π := affineSimCodingMap r t
    let m := bernoulliSymMeasure p
    let η := @ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
      inferInstance inferInstance inferInstance inferInstance inferInstance id π m
      (isFiniteMeasure_bernoulliSymMeasure hp0 hp1)
    ∀ᵐ ω ∂m, 0 < (η (π ω)).real {ω' : ℕ → ι | ω' 0 = ω 0} := by
  intro π m η
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  have hzero (i : ι) : m {ω : ℕ → ι | ω 0 = i ∧ η (π ω) {ω' : ℕ → ι | ω' 0 = i} = 0} = 0 := by
    let A : Set (ℕ → ι) := {ω' : ℕ → ι | ω' 0 = i}
    have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
    let Z : Set ℝ := {y : ℝ | η y A = 0}
    have hZ : MeasurableSet Z := (Kernel.measurable_coe η hA) (measurableSet_singleton 0)
    have heq : {ω : ℕ → ι | ω 0 = i ∧ η (π ω) A = 0} = π ⁻¹' Z ∩ id ⁻¹' A := by
      ext ω; simp [Z, A, and_comm]
    rw [heq, ← ProbabilityTheory.setLIntegral_preimage_condDistrib hπ measurable_id.aemeasurable
      hA hZ, ← setLIntegral_map hZ (Kernel.measurable_coe η hA) hπ]
    have hfun : Set.EqOn (fun y ↦ η y A) (fun _ ↦ (0 : ℝ≥0∞)) Z := fun y hy ↦ hy
    rw [setLIntegral_congr_fun hZ hfun, lintegral_zero]
  have hnull : m {ω : ℕ → ι | η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0} = 0} = 0 := by
    have hsub : {ω : ℕ → ι | η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0} = 0} ⊆
        ⋃ i : ι, {ω : ℕ → ι | ω 0 = i ∧ η (π ω) {ω' : ℕ → ι | ω' 0 = i} = 0} :=
      fun ω hω ↦ mem_iUnion.mpr ⟨ω 0, rfl, hω⟩
    exact measure_mono_null hsub (measure_iUnion_null fun i ↦ hzero i)
  have hae_pos : ∀ᵐ ω ∂m, η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0} ≠ 0 := by
    rw [ae_iff]
    convert hnull using 2
    ext ω
    simp
  filter_upwards [hae_pos] with ω hω
  exact ENNReal.toReal_pos hω (measure_ne_top (η (π ω)) _)

private lemma ae_tendsto_exactDimMakerFun {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) {D : ℝ} (hD : 0 < D) :
    let π := affineSimCodingMap r t
    let m := bernoulliSymMeasure p
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ exactDimMakerFun r t p D n ω) atTop
      (𝓝 (MeasureTheory.condInfoFun (MeasurableSpace.comap π inferInstance) m
        (cylinderOnePartition ι) ω)) := by
  intro π m
  let ν := bernoulliSelfSimilarMeasure r t p
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  let η := @ProbabilityTheory.condDistrib (ℕ → ι) ℝ (ℕ → ι)
    inferInstance inferInstance inferInstance inferInstance inferInstance id π m
    (isFiniteMeasure_bernoulliSymMeasure hp0_nn hp1)
  have hbes_ν : ∀ᵐ y ∂ν, ∀ i : ι,
      Tendsto
        (fun ρ : ℝ ↦ branchMeasure r t p i (Metric.closedBall y ρ) / ν (Metric.closedBall y ρ))
        (𝓝[>] 0) (𝓝 ((branchMeasure r t p i).rnDeriv ν y)) := by
    rw [ae_all_iff]
    intro i
    have _ := isFiniteMeasure_branchMeasure r t p hr0 hr1 hp0 hp1 i
    exact Besicovitch.ae_tendsto_rnDeriv (branchMeasure r t p i) ν
  have hrn_ν : ∀ᵐ y ∂ν, ∀ i : ι,
      (branchMeasure r t p i).rnDeriv ν y = η y {ω' : ℕ → ι | ω' 0 = i} :=
    ae_all_iff.mpr fun i ↦ branchMeasure_rnDeriv_ae r t p hr0 hr1 hp0 hp1 i
  have hball_pos_ν : ∀ᵐ y ∂ν, ∀ ρ : ℝ, 0 < ρ → 0 < ν (Metric.closedBall y ρ) :=
    MeasureTheory.ae_forall_pos_measure_closedBall_pos ν
  have hbes_m : ∀ᵐ ω ∂m, ∀ i : ι,
      Tendsto (fun ρ : ℝ ↦
          branchMeasure r t p i (Metric.closedBall (π ω) ρ) / ν (Metric.closedBall (π ω) ρ))
        (𝓝[>] 0) (𝓝 ((branchMeasure r t p i).rnDeriv ν (π ω))) :=
    ae_of_ae_map hπ.aemeasurable hbes_ν
  have hrn_m : ∀ᵐ ω ∂m, ∀ i : ι,
      (branchMeasure r t p i).rnDeriv ν (π ω) = η (π ω) {ω' : ℕ → ι | ω' 0 = i} :=
    ae_of_ae_map hπ.aemeasurable hrn_ν
  have hball_pos_m : ∀ᵐ ω ∂m, ∀ ρ : ℝ, 0 < ρ → 0 < ν (Metric.closedBall (π ω) ρ) :=
    ae_of_ae_map hπ.aemeasurable hball_pos_ν
  have hcond := condInfoFun_eq_neg_log_condDistrib_ae hp0_nn hp1 hπ
  have hpos := ae_condDistrib_cylinderOne_pos r t p hr0 hr1 hp0_nn hp1
  filter_upwards [hbes_m, hrn_m, hball_pos_m, hcond, hpos] with ω hbes hrt hball hcondω hposω
  have hlim_ratio : Tendsto
      (fun ρ : ℝ ↦ branchMeasure r t p (ω 0) (Metric.closedBall (π ω) ρ) /
        ν (Metric.closedBall (π ω) ρ))
      (𝓝[>] 0) (𝓝 (η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0})) := by
    rw [← hrt (ω 0)]
    exact hbes (ω 0)
  have hrad_nhds : Tendsto (fun n : ℕ ↦ exactDimRad r D ω (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((exactDimRad_tendsto_zero r D hD.le hr0 hr1 ω).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun n ↦ exactDimRad_pos r D hD hr0 ω (n + 1))
  have hlim_enn : Tendsto
      (fun n : ℕ ↦
        branchMeasure r t p (ω 0) (Metric.closedBall (π ω) (exactDimRad r D ω (n + 1))) /
          ν (Metric.closedBall (π ω) (exactDimRad r D ω (n + 1))))
      atTop (𝓝 (η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0})) :=
    hlim_ratio.comp hrad_nhds
  have hne_top : η (π ω) {ω' : ℕ → ι | ω' 0 = ω 0} ≠ ⊤ :=
    measure_ne_top (η (π ω)) _
  have hlim_toReal : Tendsto
      (fun n : ℕ ↦
        (branchMeasure r t p (ω 0) (Metric.closedBall (π ω) (exactDimRad r D ω (n + 1)))).toReal /
          (ν (Metric.closedBall (π ω) (exactDimRad r D ω (n + 1)))).toReal)
      atTop (𝓝 ((η (π ω)).real {ω' : ℕ → ι | ω' 0 = ω 0})) := by
    have ht := (ENNReal.continuousAt_toReal hne_top).tendsto.comp hlim_enn
    refine ht.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    exact ENNReal.toReal_div _ _
  have hlim_log : Tendsto (fun n : ℕ ↦ exactDimMakerFun r t p D n ω) atTop
      (𝓝 (-Real.log ((η (π ω)).real {ω' : ℕ → ι | ω' 0 = ω 0}))) :=
    (Real.continuousAt_log hposω.ne').neg.tendsto.comp hlim_toReal
  rwa [← hcondω] at hlim_log

end MakerFunctionAndTailBound

section TelescopingAndErgodicLimit

private lemma isProbabilityMeasure_discreteWeights' {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) := by
  refine ⟨?_⟩
  have hsum : (∑ i : ι, ENNReal.ofReal (p i) • Measure.dirac i) Set.univ =
      ∑ i : ι, (ENNReal.ofReal (p i) • Measure.dirac i) Set.univ := by
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons a u ha ih => simp [Finset.sum_cons, ih]
  rw [hsum]
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp0 i), hp1]

private lemma ergodic_seqShift_bernoulliSymMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    Ergodic (seqShift : (ℕ → ι) → ℕ → ι) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_discreteWeights' hp0 hp1
  rw [← shift_eq_seqShift ι, bernoulliSymMeasure_def]
  exact Measure.ergodic_shift_infinitePi_const _

private lemma ae_forall_pos_closedBall_orbit {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {D : ℝ} (hD : 0 < D) :
    ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ k n : ℕ,
      0 < bernoulliSelfSimilarMeasure r t p
        (Metric.closedBall (affineSimCodingMap r t (seqShift^[k] ω))
          (exactDimRad r D (seqShift^[k] ω) n)) := by
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have hErg := ergodic_seqShift_bernoulliSymMeasure hp0_nn hp1
  have hπ : Measurable (affineSimCodingMap r t) := measurable_affineSimCodingMap_abs hr0 hr1
  have hball_ν : ∀ᵐ y ∂(bernoulliSelfSimilarMeasure r t p), ∀ ρ : ℝ,
      0 < ρ → 0 < bernoulliSelfSimilarMeasure r t p (Metric.closedBall y ρ) :=
    MeasureTheory.ae_forall_pos_measure_closedBall_pos _
  have hball_m : ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ ρ : ℝ,
      0 < ρ → 0 < bernoulliSelfSimilarMeasure r t p (Metric.closedBall (affineSimCodingMap r t ω) ρ)
        :=
    ae_of_ae_map hπ.aemeasurable hball_ν
  have horb : ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ k : ℕ, ∀ ρ : ℝ,
      0 < ρ →
      0 < bernoulliSelfSimilarMeasure r t p
        (Metric.closedBall (affineSimCodingMap r t (seqShift^[k] ω)) ρ) :=
    ae_all_iff.mpr fun k ↦ (hErg.toMeasurePreserving.iterate k).quasiMeasurePreserving.ae hball_m
  filter_upwards [horb] with ω hω k n
  exact hω k _ (exactDimRad_pos r D hD hr0 (seqShift^[k] ω) n)

private lemma exactDim_telescope {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {D : ℝ} (hD_diam : Metric.diam (Set.range (affineSimCodingMap r t)) ≤ D)
    {ω : ℕ → ι} (hpos : ∀ k m : ℕ, 0 < bernoulliSelfSimilarMeasure r t p
      (Metric.closedBall (affineSimCodingMap r t (seqShift^[k] ω))
        (exactDimRad r D (seqShift^[k] ω) m)))
    (n : ℕ) :
    -Real.log ((bernoulliSelfSimilarMeasure r t p).real
        (Metric.closedBall (affineSimCodingMap r t ω) (exactDimRad r D ω n))) =
      (∑ k ∈ Finset.range n, (-Real.log (p (ω k)))) -
        ∑ k ∈ Finset.range n, exactDimMakerFun r t p D (n - 1 - k) (seqShift^[k] ω) := by
  let π := affineSimCodingMap r t
  let ν := bernoulliSelfSimilarMeasure r t p
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hK : IsCompact (Set.range π) := isCompact_range_affineSimCodingMap_abs hr0 hr1
  have hν_D : ν.real (Metric.closedBall (π (seqShift^[n] ω)) D) = 1 := by
    have hsub : Set.range π ⊆ Metric.closedBall (π (seqShift^[n] ω)) D := fun y hy ↦ by
      rw [Metric.mem_closedBall]
      exact (Metric.dist_le_diam_of_mem hK.isBounded hy (Set.mem_range_self _)).trans hD_diam
    have hcompl0 : ν (Metric.closedBall (π (seqShift^[n] ω)) D)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub)
        (bernoulliSelfSimilarMeasure_support_abs hr0 hr1)
    have hm1 : ν (Metric.closedBall (π (seqShift^[n] ω)) D) = 1 :=
      (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mp hcompl0
    simp [Measure.real, hm1]
  let g : ℕ → ℝ := fun k ↦
    -Real.log (ν.real (Metric.closedBall (π (seqShift^[k] ω)) (exactDimRad r D (seqShift^[k] ω) (n -
      k))))
  have hg0 : g 0 = -Real.log (ν.real (Metric.closedBall (π ω) (exactDimRad r D ω n))) := by
    simp [g]
  have hgn : g n = 0 := by
    simp [g, exactDimRad_zero, hν_D]
  have hstep : ∀ k ∈ Finset.range n,
      exactDimMakerFun r t p D (n - 1 - k) (seqShift^[k] ω) =
        (-Real.log (p (ω k))) - (g k - g (k + 1)) := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hn_k : n - k = (n - 1 - k) + 1 := by omega
    have hn_k1 : n - (k + 1) = n - 1 - k := by omega
    have hcoord : (seqShift^[k] ω) 0 = ω k := by simp
    have hshift1 : seqShift (seqShift^[k] ω) = seqShift^[k + 1] ω :=
      (Function.iterate_succ_apply' seqShift k ω).symm
    have hbr := branchMeasure_closedBall_succ_shift r t p hr0 hr1 D (seqShift^[k] ω) (n - 1 - k)
    rw [hcoord, hshift1, ← hn_k, ← hn_k1] at hbr
    have hbr_real : (branchMeasure r t p (ω k)
        (Metric.closedBall (π (seqShift^[k] ω))
          (exactDimRad r D (seqShift^[k] ω) (n - k)))).toReal =
        p (ω k) * ν.real (Metric.closedBall (π (seqShift^[k + 1] ω))
          (exactDimRad r D (seqShift^[k + 1] ω) (n - (k + 1)))) := by
      have htr := congrArg ENNReal.toReal hbr
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp0 (ω k)).le] at htr
    have ha_pos : 0 < ν.real (Metric.closedBall (π (seqShift^[k] ω))
        (exactDimRad r D (seqShift^[k] ω) (n - k))) :=
      ENNReal.toReal_pos (hpos k (n - k)).ne' (measure_ne_top ν _)
    have hb_pos : 0 < ν.real (Metric.closedBall (π (seqShift^[k + 1] ω))
        (exactDimRad r D (seqShift^[k + 1] ω) (n - (k + 1)))) :=
      ENNReal.toReal_pos (hpos (k + 1) (n - (k + 1))).ne' (measure_ne_top ν _)
    change -Real.log ((branchMeasure r t p ((seqShift^[k] ω) 0)
        (Metric.closedBall (π (seqShift^[k] ω))
          (exactDimRad r D (seqShift^[k] ω) ((n - 1 - k) + 1)))).toReal /
      (ν (Metric.closedBall (π (seqShift^[k] ω))
        (exactDimRad r D (seqShift^[k] ω) ((n - 1 - k) + 1)))).toReal) = _
    rw [hcoord, ← hn_k, hbr_real]
    dsimp only [g, Measure.real] at ha_pos hb_pos ⊢
    rw [Real.log_div (mul_pos (hp0 (ω k)) hb_pos).ne' ha_pos.ne',
      Real.log_mul (hp0 (ω k)).ne' hb_pos.ne']
    ring
  have hsum : ∑ k ∈ Finset.range n, exactDimMakerFun r t p D (n - 1 - k) (seqShift^[k] ω) =
      (∑ k ∈ Finset.range n, (-Real.log (p (ω k)))) - (g 0 - g n) := by
    rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, Finset.sum_range_sub' g n]
  rw [hgn, sub_zero] at hsum
  exact hg0.symm.trans (by linarith)

private lemma integrable_coord_zero_bernoulliSymMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (g : ι → ℝ) :
    Integrable (fun ω : ℕ → ι ↦ g (ω 0)) (bernoulliSymMeasure p) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0 hp1
  have hm : Measurable fun ω : ℕ → ι ↦ g (ω 0) :=
    Measurable.of_discrete.comp (measurable_pi_apply 0)
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ i : ι,
    |g i|) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ (ω 0))

private lemma integral_coord_zero_bernoulliSymMeasure {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (g : ι → ℝ) :
    ∫ ω : ℕ → ι, g (ω 0) ∂(bernoulliSymMeasure p) = ∑ i : ι, p i * g i := by
  have _ := isProbabilityMeasure_discreteWeights' hp0 hp1
  have hg : Measurable g := Measurable.of_discrete
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable,
    bernoulliSymMeasure_def, Measure.infinitePi_map_eval,
    integral_finsetSum_measure fun i _ ↦ (integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hp0 i), smul_eq_mul,
    integral_dirac' g i hg.stronglyMeasurable]

private lemma ae_tendsto_closedBall_dim_ratio {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (r t p : ι → ℝ)
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1) (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    let π := affineSimCodingMap r t
    let ν := bernoulliSelfSimilarMeasure r t p
    let D := Metric.diam (Set.range π) + 1
    let h_proj := bernoulliProjectionEntropy p π
    let χ := -∑ i, p i * Real.log |r i|
    ∀ᵐ ω ∂(bernoulliSymMeasure p),
      Tendsto (fun n : ℕ ↦
          Real.log (ν.real (Metric.closedBall (π ω) (exactDimRad r D ω n))) /
            Real.log (exactDimRad r D ω n))
        atTop (𝓝 (h_proj / χ)) := by
  intro π ν D h_proj χ
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hErg := ergodic_seqShift_bernoulliSymMeasure hp0_nn hp1
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  have hD_diam : Metric.diam (Set.range π) ≤ D := by dsimp [D]; linarith
  have hD_pos : 0 < D := by dsimp [D]; linarith [Metric.diam_nonneg (s := Set.range π)]
  have hχ_pos : 0 < χ := by
    dsimp [χ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)])
      Finset.univ_nonempty
  let fInf : (ℕ → ι) → ℝ :=
    MeasureTheory.condInfoFun (MeasurableSpace.comap π inferInstance)
      (bernoulliSymMeasure p) (cylinderOnePartition ι)
  have hfInf_meas : Measurable fInf := MeasureTheory.measurable_condInfoFun _
    (fun _ hA ↦ measurableSet_mem_cylinderOnePartition hA) hπ.comap_le
  have hf_meas : ∀ n : ℕ, Measurable (exactDimMakerFun r t p D n) :=
    fun n ↦ measurable_exactDimMakerFun r t p hr0 hr1 hp0 hp1 D n
  obtain ⟨N, _, htail⟩ := exactDimMakerFun_exp_tail r t p hr0 hr1 hp0 hp1 hD_pos
  let M : (ℕ → ι) → ℝ := fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (exactDimMakerFun r t p D n ω)).toReal
  have hM_int : Integrable M (bernoulliSymMeasure p) :=
    MeasureTheory.integrable_iSup_of_exp_tail_le hf_meas (by positivity) zero_lt_one htail
  have hsup_lt : ∀ᵐ ω ∂(bernoulliSymMeasure p),
      (⨆ n : ℕ, ENNReal.ofReal (exactDimMakerFun r t p D n ω)) < ⊤ :=
    MeasureTheory.ae_iSup_ofReal_lt_top_of_exp_tail_le hf_meas (by positivity) zero_lt_one htail
  have hdom : ∀ n : ℕ, ∀ᵐ ω ∂(bernoulliSymMeasure p),
      |exactDimMakerFun r t p D n ω| ≤ M ω := fun n ↦ by
    filter_upwards [hsup_lt] with ω hω
    have hnn := exactDimMakerFun_nonneg r t p hr0 hr1 hp0 hp1 D n ω
    rw [abs_of_nonneg hnn, ← ENNReal.toReal_ofReal hnn]
    exact ENNReal.toReal_mono hω.ne
      (le_iSup (fun m ↦ ENNReal.ofReal (exactDimMakerFun r t p D m ω)) n)
  have hlim_maker := MeasureTheory.ae_tendsto_makerAverage_integral_of_ergodic hErg hf_meas
    hfInf_meas hM_int hdom (ae_tendsto_exactDimMakerFun r t p hr0 hr1 hp0 hp1 hD_pos)
  have hbirk_p := hErg.ae_tendsto_birkhoffAverage_integral
    (integrable_coord_zero_bernoulliSymMeasure hp0_nn hp1 (fun i ↦ -Real.log (p i)))
  have hbirk_r := hErg.ae_tendsto_birkhoffAverage_integral
    (integrable_coord_zero_bernoulliSymMeasure hp0_nn hp1 (fun i ↦ -Real.log |r i|))
  have hint_p : ∫ ω : ℕ → ι, -Real.log (p (ω 0)) ∂(bernoulliSymMeasure p) =
      -∑ i : ι, p i * Real.log (p i) := by
    rw [integral_coord_zero_bernoulliSymMeasure hp0_nn hp1 (fun i ↦ -Real.log (p i))]
    simp [Finset.sum_neg_distrib]
  have hint_r : ∫ ω : ℕ → ι, -Real.log |r (ω 0)| ∂(bernoulliSymMeasure p) = χ := by
    rw [integral_coord_zero_bernoulliSymMeasure hp0_nn hp1 (fun i ↦ -Real.log |r i|)]
    simp only [χ, mul_neg, Finset.sum_neg_distrib]
  rw [hint_p] at hbirk_p
  rw [hint_r] at hbirk_r
  have hpos_orb := ae_forall_pos_closedBall_orbit r t p hr0 hr1 hp0 hp1 hD_pos
  filter_upwards [hlim_maker, hbirk_p, hbirk_r, hpos_orb] with ω hmkω hpω hrω hposω
  have hnum : Tendsto (fun n : ℕ ↦
      (1 / (n : ℝ)) * (-Real.log (ν.real (Metric.closedBall (π ω) (exactDimRad r D ω n)))))
      atTop (𝓝 h_proj) := by
    have hdiff := hpω.sub hmkω
    rw [show (-∑ i : ι, p i * Real.log (p i)) - ∫ ω', fInf ω' ∂(bernoulliSymMeasure p) =
        h_proj from (bernoulliProjectionEntropy_def p π).symm] at hdiff
    refine hdiff.congr fun n ↦ ?_
    rw [exactDim_telescope r t p hr0 hr1 hp0 hp1 hD_diam hposω n,
      birkhoffAverage, birkhoffSum, smul_eq_mul, one_div, mul_sub]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hden : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (-Real.log (exactDimRad r D ω n)))
      atTop (𝓝 χ) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (-Real.log D)) atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_natCast_atTop_atTop).mul_const
          (-Real.log D)
    have hadd := h0.add hrω
    rw [zero_add] at hadd
    refine hadd.congr fun n ↦ ?_
    have hlog_rad : -Real.log (exactDimRad r D ω n) =
        -Real.log D + ∑ k ∈ Finset.range n, (-Real.log |r (ω k)|) := by
      rw [exactDimRad, abs_wordProd_eq', Real.log_mul hD_pos.ne' (wordProd_pos hr0 _).ne',
        wordProd_seqRestrict_eq_prod', Real.log_prod fun k _ ↦ (hr0 (ω k)).ne',
        Finset.sum_neg_distrib, neg_add]
    rw [hlog_rad, birkhoffAverage, birkhoffSum, smul_eq_mul, one_div, mul_add]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hquot := hnum.div hden hχ_pos.ne'
  have hev_rad : ∀ᶠ n : ℕ in atTop, exactDimRad r D ω n < 1 :=
    (exactDimRad_tendsto_zero r D hD_pos.le hr0 hr1 ω).eventually (gt_mem_nhds zero_lt_one)
  refine hquot.congr' ((eventually_ge_atTop 1).and hev_rad |>.mono fun n ⟨hn1, hrad1⟩ ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_ne : Real.log (exactDimRad r D ω n) ≠ 0 :=
    (Real.log_neg (exactDimRad_pos r D hD_pos hr0 ω n) hrad1).ne
  rw [Pi.div_apply]
  dsimp only
  field_simp [hn_pos.ne', hlog_ne]

end TelescopingAndErgodicLimit

section PublicTheorems

/-- **1D Feng–Hu Exact Dimensionality Theorem**: every 1D contracting Bernoulli affine self-similar
measure `ν = bernoulliSelfSimilarMeasure r t p` (`0 < |r i| < 1`, `0 < p i`, `∑ i, p i = 1`) is
exact dimensional, with upper and lower Hausdorff dimensions both equal to
`ENNReal.ofReal (bernoulliProjectionEntropy p (affineSimCodingMap r t) / (-∑ i,
  p i * Real.log |r i|))`. -/
theorem isExactDimensional_bernoulliSelfSimilarMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r t p : ι → ℝ}
    (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    let ν := bernoulliSelfSimilarMeasure r t p
    let h_proj := bernoulliProjectionEntropy p (affineSimCodingMap r t)
    let χ := -∑ i, p i * Real.log |r i|
    MeasureTheory.IsExactDimensional ν ∧
      MeasureTheory.upperMeasureHausdorffDim ν = ENNReal.ofReal (h_proj / χ) ∧
      MeasureTheory.lowerMeasureHausdorffDim ν = ENNReal.ofReal (h_proj / χ) := by
  intro ν h_proj χ
  let π := affineSimCodingMap r t
  let D := Metric.diam (Set.range π) + 1
  have hp0_nn : ∀ i, 0 ≤ p i := fun i ↦ (hp0 i).le
  have _ := isProbabilityMeasure_bernoulliSymMeasure hp0_nn hp1
  have _ := (isAffineSelfSimilarMeasure_bernoulliSelfSimilarMeasure_abs
    (t := t) hr0 hr1 hp0 hp1).isProbabilityMeasure
  have hπ : Measurable π := measurable_affineSimCodingMap_abs hr0 hr1
  have hD_pos : 0 < D := by dsimp [D]; linarith [Metric.diam_nonneg (s := Set.range π)]
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ |r i|)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr0 i
  have hratio := ae_tendsto_closedBall_dim_ratio r t p hr0 hr1 hp0 hp1
  have hball_pos : ∀ᵐ ω ∂(bernoulliSymMeasure p), ∀ ρ : ℝ,
      0 < ρ → 0 < ν (Metric.closedBall (π ω) ρ) :=
    ae_of_ae_map hπ.aemeasurable (MeasureTheory.ae_forall_pos_measure_closedBall_pos ν)
  have hae_m : ∀ᵐ ω ∂(bernoulliSymMeasure p),
      MeasureTheory.lowerPointwiseDim ν (π ω) = ENNReal.ofReal (h_proj / χ) ∧
        MeasureTheory.upperPointwiseDim ν (π ω) = ENNReal.ofReal (h_proj / χ) := by
    filter_upwards [hratio, hball_pos] with ω hω hposω
    have hcb : Tendsto (fun n : ℕ ↦ MeasureTheory.closedBallDimRatio ν (π ω) (exactDimRad r D ω n))
        atTop (𝓝 (ENNReal.ofReal (h_proj / χ))) := by
      have ht := (ENNReal.continuous_ofReal.tendsto (h_proj / χ)).comp hω
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      exact (MeasureTheory.closedBallDimRatio_of_ne_zero_of_ne_top
        (hposω _ (exactDimRad_pos r D hD_pos hr0 ω n)).ne' (measure_ne_top ν _)).symm
    have hlo_eq := MeasureTheory.lowerPointwiseDim_eq_liminf_closedBall_of_ratio_bound ν (π ω)
      hc_pos (exactDimRad_pos r D hD_pos hr0 ω) (exactDimRad_tendsto_zero r D hD_pos.le hr0 hr1 ω)
      (exactDimRad_ratio_bound r D hD_pos hr0 hr1 ω)
    have hhi_eq := MeasureTheory.upperPointwiseDim_eq_limsup_closedBall_of_ratio_bound ν (π ω)
      hc_pos (exactDimRad_pos r D hD_pos hr0 ω) (exactDimRad_tendsto_zero r D hD_pos.le hr0 hr1 ω)
      (exactDimRad_ratio_bound r D hD_pos hr0 hr1 ω)
    exact ⟨hlo_eq.trans hcb.liminf_eq, hhi_eq.trans hcb.limsup_eq⟩
  let G : Set ℝ := {y : ℝ |
    MeasureTheory.lowerPointwiseDim ν y = ENNReal.ofReal (h_proj / χ) ∧
      MeasureTheory.upperPointwiseDim ν y = ENNReal.ofReal (h_proj / χ)}
  have hG_meas : MeasurableSet G :=
    ((MeasureTheory.measurable_lowerPointwiseDim ν) (measurableSet_singleton _)).inter
      ((MeasureTheory.measurable_upperPointwiseDim ν) (measurableSet_singleton _))
  have hae_ν : ∀ᵐ y ∂ν,
      MeasureTheory.lowerPointwiseDim ν y = ENNReal.ofReal (h_proj / χ) ∧
        MeasureTheory.upperPointwiseDim ν y = ENNReal.ofReal (h_proj / χ) :=
    (ae_map_iff hπ.aemeasurable hG_meas).mpr hae_m
  have htend_ν : ∀ᵐ y ∂ν,
      Filter.Tendsto (fun ρ ↦ MeasureTheory.pointwiseDimRatio ν y ρ) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (h_proj / χ))) := by
    filter_upwards [hae_ν] with y ⟨hlo, hhi⟩
    exact tendsto_of_le_liminf_of_limsup_le
      (by rw [← MeasureTheory.lowerPointwiseDim_def, hlo])
      (by rw [← MeasureTheory.upperPointwiseDim_def, hhi])
  exact MeasureTheory.isExactDimensional_of_ae_tendsto_pointwiseDimRatio
    (IsProbabilityMeasure.ne_zero ν) htend_ν

/-- Exact Hausdorff dimension `HasMeasureHausdorffDim` of a 1D contracting Bernoulli affine
self-similar measure equals `ENNReal.ofReal (h_proj / χ)`. -/
theorem hasMeasureHausdorffDim_bernoulliSelfSimilarMeasure_eq_bernoulliProjectionEntropy
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t p)
      (ENNReal.ofReal
        (bernoulliProjectionEntropy p (affineSimCodingMap r t) /
          (-∑ i, p i * Real.log |r i|))) := by
  have h := isExactDimensional_bernoulliSelfSimilarMeasure (t := t) hr0 hr1 hp0 hp1
  exact ⟨h.2.2, h.2.1⟩

/-- If `bernoulliSelfSimilarMeasure r t p` has exact Hausdorff dimension `ENNReal.ofReal d`
(`0 ≤ d`), then the projection entropy equals the Lyapunov exponent multiplied by `d`. -/
theorem bernoulliProjectionEntropy_eq_lyapunov_mul_dim_of_hasMeasureHausdorffDim
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r t p : ι → ℝ} (hr0 : ∀ i, 0 < |r i|) (hr1 : ∀ i, |r i| < 1)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    {d : ℝ} (hd0 : 0 ≤ d)
    (hd : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t p)
      (ENNReal.ofReal d)) :
    bernoulliProjectionEntropy p (affineSimCodingMap r t) =
      (-∑ i, p i * Real.log |r i|) * d := by
  let h_proj := bernoulliProjectionEntropy p (affineSimCodingMap r t)
  let χ := -∑ i, p i * Real.log |r i|
  have h_dim := hasMeasureHausdorffDim_bernoulliSelfSimilarMeasure_eq_bernoulliProjectionEntropy
    (t := t) hr0 hr1 hp0 hp1
  have h_eq : ENNReal.ofReal (h_proj / χ) = ENNReal.ofReal d :=
    h_dim.2.symm.trans hd.2
  have hχ_pos : 0 < χ := by
    dsimp [χ]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_pos (fun i _ ↦ by nlinarith [hp0 i, Real.log_neg (hr0 i) (hr1 i)])
      Finset.univ_nonempty
  have h_proj_nn : 0 ≤ h_proj :=
    bernoulliProjectionEntropy_nonneg (fun i ↦ (hp0 i).le) hp1
      (measurable_affineSimCodingMap_abs hr0 hr1)
  have h_ratio_eq : h_proj / χ = d :=
    (ENNReal.ofReal_eq_ofReal_iff (div_nonneg h_proj_nn hχ_pos.le) hd0).mp h_eq
  exact ((div_eq_iff hχ_pos.ne').mp h_ratio_eq).trans (mul_comm d χ)

private lemma affineSimCodingMap_oneThird_mem_Icc' (ω : ℕ → Fin 2) :
    0 ≤ affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ∧
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω ≤
        (3 / 2 : ℝ) := by
  have hr0 : ∀ i : Fin 2, (0 : ℝ) < |(1 / 3 : ℝ)| := fun _ ↦ by norm_num
  have hr1 : ∀ i : Fin 2, |(1 / 3 : ℝ)| < 1 := fun _ ↦ by norm_num
  have hsum := summable_affineSimCoding_term_abs
    (r := fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (t := fun i : Fin 2 ↦ (i : ℝ)) hr0 hr1 ω
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 3 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [affineSimCodingMap_def]
  constructor
  · refine tsum_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ by norm_num)
  · have hle : ∀ n : ℕ, ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ) ≤ (1 / 3 : ℝ) ^ n :=
      fun n ↦ by
        rw [Finset.prod_const, Finset.card_range]
        have hcast : ((ω n : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (ω n).isLt
        exact mul_le_of_le_one_left (by positivity) hcast
    calc ∑' n : ℕ, ((ω n : ℕ) : ℝ) * ∏ _k ∈ Finset.range n, (1 / 3 : ℝ)
        ≤ ∑' n : ℕ, (1 / 3 : ℝ) ^ n := hsum.tsum_le_tsum hle hgeom
      _ = (1 - (1 / 3 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
      _ = 3 / 2 := by norm_num

private lemma injective_affineSimCodingMap_oneThird' :
    Function.Injective
      (affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ))) := by
  have hr0 : ∀ i : Fin 2, (0 : ℝ) < |(1 / 3 : ℝ)| := fun _ ↦ by norm_num
  have hr1 : ∀ i : Fin 2, |(1 / 3 : ℝ)| < 1 := fun _ ↦ by norm_num
  have heq (ω : ℕ → Fin 2) :
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω =
        (1 / 3 : ℝ) * affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
          (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω) + ((ω 0 : ℕ) : ℝ) := by
    have h1 := affineSimCodingMap_seqPrepend_abs hr0 hr1
      (t := fun i : Fin 2 ↦ (i : ℝ)) (ω 0) (seqShift ω)
    rw [seqPrepend_zero_seqShift, affineSimIFS_apply] at h1
    exact h1
  have hshift_eq : ∀ ω₁ ω₂ : ℕ → Fin 2,
      affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω₁ =
        affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) ω₂ →
      ω₁ 0 = ω₂ 0 ∧
        affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ)) (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω₁) =
          affineSimCodingMap (fun _ : Fin 2 ↦ (1 / 3 : ℝ))
            (fun i : Fin 2 ↦ (i : ℝ)) (seqShift ω₂) := by
    intro ω₁ ω₂ h
    have h01 := affineSimCodingMap_oneThird_mem_Icc' (seqShift ω₁)
    have h02 := affineSimCodingMap_oneThird_mem_Icc' (seqShift ω₂)
    have e1 := heq ω₁
    have e2 := heq ω₂
    have hfirst : ω₁ 0 = ω₂ 0 := by
      rcases (by omega : ω₁ 0 = 0 ∨ ω₁ 0 = 1) with h1 | h1 <;>
        rcases (by omega : ω₂ 0 = 0 ∨ ω₂ 0 = 1) with h2 | h2
      · rw [h1, h2]
      · exfalso
        rw [h1, Fin.val_zero, Nat.cast_zero, add_zero] at e1
        rw [h2, Fin.val_one, Nat.cast_one] at e2
        linarith
      · exfalso
        rw [h1, Fin.val_one, Nat.cast_one] at e1
        rw [h2, Fin.val_zero, Nat.cast_zero, add_zero] at e2
        linarith
      · rw [h1, h2]
    refine ⟨hfirst, ?_⟩
    rw [hfirst] at e1
    linarith
  intro ω₁ ω₂ hπ
  funext n
  induction n generalizing ω₁ ω₂ with
  | zero => exact (hshift_eq ω₁ ω₂ hπ).1
  | succ n ih => exact ih (hshift_eq ω₁ ω₂ hπ).2

/-- Separation witness on `Fin 2` with `p = 1 / 2` and `r = 1 / 3`: taking `t = 0` yields an
exact-dimensional Dirac measure of Hausdorff dimension `0`, whereas `t i = i` yields the
middle-thirds Cantor self-similar measure of exact Hausdorff dimension
`Real.log 2 / Real.log 3 > 0`. -/
theorem exists_nontrivial_selfSimilarExactDim_pos :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (_ : Nontrivial ι)
      (_ : MeasurableSpace ι) (_ : DiscreteMeasurableSpace ι)
      (r t₀ t₁ p : ι → ℝ),
      (∀ i, 0 < |r i|) ∧ (∀ i, |r i| < 1) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      MeasureTheory.IsExactDimensional (bernoulliSelfSimilarMeasure r t₀ p) ∧
      MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t₀ p) 0 ∧
      MeasureTheory.IsExactDimensional (bernoulliSelfSimilarMeasure r t₁ p) ∧
      MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t₁ p)
        (ENNReal.ofReal (Real.log 2 / Real.log 3)) ∧
      0 < Real.log 2 / Real.log 3 := by
  let _ : TopologicalSpace (Fin 2) := ⊥
  have _ : DiscreteTopology (Fin 2) := ⟨rfl⟩
  have _ : BorelSpace (Fin 2) := inferInstance
  let r : Fin 2 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let t₀ : Fin 2 → ℝ := fun _ ↦ (0 : ℝ)
  let t₁ : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hr0 : ∀ i : Fin 2, 0 < |r i| := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 2, |r i| < 1 := fun _ ↦ by norm_num [r]
  have hp0 : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
  have hp0_nn : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ (hp0 i).le
  have hp1 : ∑ i : Fin 2, p i = 1 := by norm_num [p]
  have hχ : -∑ i : Fin 2, p i * Real.log |r i| = Real.log 3 := by
    simp only [r, p, Fin.sum_univ_two]
    have h13 : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [h13, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  have hπ₀ : affineSimCodingMap r t₀ = fun _ : ℕ → Fin 2 ↦ (0 : ℝ) := by
    ext ω
    simp [affineSimCodingMap_def, t₀]
  have hent₀ : bernoulliProjectionEntropy p (affineSimCodingMap r t₀) = 0 := by
    rw [hπ₀]
    exact bernoulliProjectionEntropy_const hp0_nn hp1 0
  have h0_exact := isExactDimensional_bernoulliSelfSimilarMeasure hr0 hr1 hp0 hp1 (t := t₀)
  have h0_dim : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t₀ p) 0 := by
    simpa [hent₀] using
      hasMeasureHausdorffDim_bernoulliSelfSimilarMeasure_eq_bernoulliProjectionEntropy
        hr0 hr1 hp0 hp1 (t := t₀)
  have hπ₁_cont : Continuous (affineSimCodingMap r t₁) :=
    continuous_affineSimCodingMap_abs hr0 hr1
  have hent₁ : bernoulliProjectionEntropy p (affineSimCodingMap r t₁) = Real.log 2 := by
    rw [bernoulliProjectionEntropy_eq_of_ae_injOn hp0_nn hp1 hπ₁_cont
      ⟨Set.univ, by simp, injective_affineSimCodingMap_oneThird'.injOn⟩]
    simp only [p, Fin.sum_univ_two]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
    ring
  have h1_exact := isExactDimensional_bernoulliSelfSimilarMeasure hr0 hr1 hp0 hp1 (t := t₁)
  have h1_dim : MeasureTheory.HasMeasureHausdorffDim (bernoulliSelfSimilarMeasure r t₁ p)
      (ENNReal.ofReal (Real.log 2 / Real.log 3)) := by
    have h := hasMeasureHausdorffDim_bernoulliSelfSimilarMeasure_eq_bernoulliProjectionEntropy
      hr0 hr1 hp0 hp1 (t := t₁)
    rwa [hent₁, hχ] at h
  have hpos : 0 < Real.log 2 / Real.log 3 :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))
  exact ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r, t₀, t₁, p, hr0, hr1, hp0, hp1, h0_exact.1, h0_dim, h1_exact.1, h1_dim, hpos⟩

end PublicTheorems

end Dynamics

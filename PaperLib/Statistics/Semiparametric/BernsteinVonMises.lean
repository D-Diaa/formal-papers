/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.MeasureTheory.OptimalTransport.RandomBoundedLipschitz

/-!
# Semiparametric Bernstein--von Mises, Posterior Contraction, and Convolution Decompositions

This module develops paper-independent probability-theoretic foundations for one-dimensional
semiparametric Bernstein--von Mises (BvM) theorems, posterior contraction rates, and Hájek--Le Cam
convolution decompositions over arbitrary measurable spaces and index filters, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

A family `post : ι → Ω → ProbabilityMeasure ℝ` satisfies the semiparametric BvM property at
variance `v : ℝ≥0` along `l` under `P0 : Measure Ω` when `boundedLipschitzDist (post T ω)
(centeredGaussianProb v)` converges to `0` in `P0`-measure along `l`.

## Main definitions

- `ProbabilityTheory.centeredGaussianProb`: centered real Gaussian law `N(0, v)` as a
  `ProbabilityMeasure ℝ`.
- `ProbabilityTheory.shiftProbMeasure`: translation pushforward `x ↦ x + b` on
  `ProbabilityMeasure ℝ`.
- `ProbabilityTheory.HasSemiparametricBvM`: semiparametric Bernstein--von Mises convergence in
  `P0`-measure under `MeasureTheory.boundedLipschitzDist`.
- `ProbabilityTheory.HasPosteriorContraction`: posterior contraction at rate `ε` around `θ0` under
  a discrepancy `d`.
- `ProbabilityTheory.HasConvolutionDecomposition`: Hájek--Le Cam convolution decomposition
  `μ = N(0, v) ∗ Q`.

## Main results

- Centered Gaussian identifiability: `ProbabilityTheory.centeredGaussianProb_zero`,
  `ProbabilityTheory.centeredGaussianProb_injective`,
  `ProbabilityTheory.centeredGaussianProb_eq_iff`.
- Shift stability and translation invariance of `boundedLipschitzDist`:
  `ProbabilityTheory.coe_shiftProbMeasure_centeredGaussianProb`,
  `ProbabilityTheory.boundedLipschitzDist_shiftProbMeasure_le`,
  `ProbabilityTheory.boundedLipschitzDist_shiftProbMeasure_shiftProbMeasure`.
- Semiparametric BvM transfer and uniqueness: `ProbabilityTheory.hasSemiparametricBvM_of_approx`,
  `ProbabilityTheory.hasSemiparametricBvM_of_shift_tendsto`,
  `ProbabilityTheory.hasSemiparametricBvM_shift_of_tendsto`,
  `ProbabilityTheory.hasSemiparametricBvM_of_ae_shift_tendsto`,
  `ProbabilityTheory.HasSemiparametricBvM.unique_limit`,
  `ProbabilityTheory.HasSemiparametricBvM.unique_variance`.
- Posterior contraction characterizations and monotonicity:
  `ProbabilityTheory.hasPosteriorContraction_iff_toReal_of_ne_top`,
  `ProbabilityTheory.HasPosteriorContraction.mono_filter`,
  `ProbabilityTheory.HasPosteriorContraction.mono_rate`.
- Convolution decompositions and non-vacuity/sharpness witnesses:
  `ProbabilityTheory.hasConvolutionDecomposition_centeredGaussian`,
  `ProbabilityTheory.hasConvolutionDecomposition_centeredGaussian_of_le`,
  `ProbabilityTheory.HasConvolutionDecomposition.shift`,
  `ProbabilityTheory.hasSemiparametricBvM_witness`,
  `ProbabilityTheory.not_hasSemiparametricBvM_shifted_dirac`,
  `ProbabilityTheory.hasPosteriorContraction_dirac_witness`.

## References

- P. J. Bickel and B. J. K. Kleijn, *The semiparametric Bernstein–von Mises theorem*,
  The Annals of Statistics 40 (2012), DOI `10.1214/11-aos921`.
- I. Castillo and J. Rousseau, *A Bernstein-von Mises theorem for smooth functionals in
  semiparametric models*, The Annals of Statistics 43 (2015).
- E. Giné and R. Nickl, *Mathematical Foundations of Infinite-Dimensional Statistical Models*,
  Cambridge University Press (2015), DOI `10.1017/cbo9781107337862`.
- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer (1986),
  DOI `10.1007/978-1-4612-4946-7`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  DOI `10.1017/cbo9780511802256`.

## Tags

Bernstein--von Mises, semiparametric statistics, posterior contraction, bounded-Lipschitz metric,
convolution theorem
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma integrable_of_mem_lipschitzUnitSet_real (μ : ProbabilityMeasure ℝ) {g : ℝ → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet ℝ) : Integrable g (μ : Measure ℝ) :=
  (integrable_const (1 : ℝ)).mono'
    (Metric.continuous_of_mem_lipschitzSet hg.2).measurable.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using (Metric.mem_lipschitzUnitSet_iff.mp hg).1 x)

private lemma tendsto_measure_zero_of_le_add {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {A B C : ι → Set Ω} (hsub : ∀ᶠ i in l, C i ⊆ A i ∪ B i)
    (hA : Tendsto (fun i ↦ P (A i)) l (𝓝 0))
    (hB : Tendsto (fun i ↦ P (B i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P (C i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hA.add hB)
    (Eventually.of_forall fun _ ↦ zero_le)
    (hsub.mono fun i hi ↦ (measure_mono hi).trans (measure_union_le (A i) (B i)))

private lemma tendsto_measure_zero_of_subset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {l : Filter ι} {A B : ι → Set Ω} (hsub : ∀ᶠ i in l, B i ⊆ A i)
    (hA : Tendsto (fun i ↦ P (A i)) l (𝓝 0)) :
    Tendsto (fun i ↦ P (B i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (Eventually.of_forall fun _ ↦ zero_le) (hsub.mono fun _ hi ↦ measure_mono hi)

private lemma map_add_const_conv (b : ℝ) (μ ν : Measure ℝ) [SFinite ν] :
    (μ.conv ν).map (fun x : ℝ ↦ x + b) = μ.conv (ν.map (fun x : ℝ ↦ x + b)) := by
  have hb : Measurable (fun x : ℝ ↦ x + b) := measurable_add_const b
  have h1 : (μ.conv ν).map (fun x : ℝ ↦ x + b) =
      (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + (p.2 + b)) := by
    change ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).map (fun x : ℝ ↦ x + b) = _
    rw [Measure.map_map hb measurable_add]
    congr 1; funext p; dsimp only [Function.comp_apply]; ring
  have h2 : μ.conv (ν.map (fun x : ℝ ↦ x + b)) =
      (μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 + (p.2 + b)) := by
    change (μ.prod (ν.map (fun x : ℝ ↦ x + b))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) = _
    have hprod : μ.prod (ν.map (fun x : ℝ ↦ x + b)) =
        (μ.prod ν).map (Prod.map id (fun x : ℝ ↦ x + b)) := by
      simpa [Measure.map_id] using Measure.map_prod_map μ ν measurable_id hb
    rw [hprod, Measure.map_map measurable_add (measurable_id.prodMap hb)]
    rfl
  exact h1.trans h2.symm

end Helpers

/-! ### 1. Centered Gaussian Probability Measures -/

section CenteredGaussian

/-- The centered real Gaussian probability measure `N(0, v)` as a `ProbabilityMeasure ℝ`. -/
def centeredGaussianProb (v : ℝ≥0) : ProbabilityMeasure ℝ :=
  (gaussianReal 0 v).toProbabilityMeasure

/-- Definitional unfolding of `ProbabilityTheory.centeredGaussianProb`. -/
theorem centeredGaussianProb_def (v : ℝ≥0) :
    centeredGaussianProb v = (gaussianReal 0 v).toProbabilityMeasure := by rfl

/-- Underlying measure coercion of `ProbabilityTheory.centeredGaussianProb`. -/
@[simp] theorem coe_centeredGaussianProb (v : ℝ≥0) :
    (centeredGaussianProb v : Measure ℝ) = gaussianReal 0 v := by rfl

/-- Set evaluation of `ProbabilityTheory.centeredGaussianProb`. -/
@[simp] theorem centeredGaussianProb_apply (v : ℝ≥0) (s : Set ℝ) :
    centeredGaussianProb v s = (gaussianReal 0 v s).toNNReal := by rfl

/-- At variance `0`, `ProbabilityTheory.centeredGaussianProb 0` is the Dirac mass at `0`. -/
@[simp] theorem centeredGaussianProb_zero :
    centeredGaussianProb 0 = (Measure.dirac (0 : ℝ)).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [coe_centeredGaussianProb, gaussianReal_zero_var]

/-- The map `v ↦ centeredGaussianProb v` is injective on `ℝ≥0`. -/
theorem centeredGaussianProb_injective : Function.Injective centeredGaussianProb := fun v₁ v₂ h ↦
  (gaussianReal_ext_iff.mp <| by
    simpa [coe_centeredGaussianProb] using congrArg ProbabilityMeasure.toMeasure h).2

/-- Two centered Gaussian probability measures coincide if and only if their variances coincide. -/
@[simp] theorem centeredGaussianProb_eq_iff (v₁ v₂ : ℝ≥0) :
    centeredGaussianProb v₁ = centeredGaussianProb v₂ ↔ v₁ = v₂ :=
  centeredGaussianProb_injective.eq_iff

end CenteredGaussian

/-! ### 2. Translation Pushforwards and Bounded-Lipschitz Stability -/

section ShiftProbMeasure

/-- Pushforward of a real probability measure `μ` under the translation `x ↦ x + b`. -/
def shiftProbMeasure (b : ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure ℝ :=
  μ.map (fun x : ℝ ↦ x + b)

/-- Definitional unfolding of `ProbabilityTheory.shiftProbMeasure`. -/
theorem shiftProbMeasure_def (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    shiftProbMeasure b μ = μ.map (fun x : ℝ ↦ x + b) := by rfl

/-- Underlying measure coercion of `ProbabilityTheory.shiftProbMeasure`. -/
@[simp] theorem coe_shiftProbMeasure (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    (shiftProbMeasure b μ : Measure ℝ) = (μ : Measure ℝ).map (fun x : ℝ ↦ x + b) := by rfl

/-- Measurable-set evaluation of `ProbabilityTheory.shiftProbMeasure`. -/
@[simp] theorem shiftProbMeasure_apply (b : ℝ) (μ : ProbabilityMeasure ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) : shiftProbMeasure b μ s = μ ((fun x : ℝ ↦ x + b) ⁻¹' s) :=
  ProbabilityMeasure.map_apply μ (measurable_add_const b).aemeasurable hs

/-- Shifting a probability measure by `0` leaves it unchanged. -/
@[simp] theorem shiftProbMeasure_zero (μ : ProbabilityMeasure ℝ) : shiftProbMeasure 0 μ = μ := by
  apply ProbabilityMeasure.toMeasure_injective; simp [coe_shiftProbMeasure]

/-- Composing two translations adds their shift parameters. -/
@[simp] theorem shiftProbMeasure_shiftProbMeasure (a b : ℝ) (μ : ProbabilityMeasure ℝ) :
    shiftProbMeasure a (shiftProbMeasure b μ) = shiftProbMeasure (a + b) μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_shiftProbMeasure, coe_shiftProbMeasure, coe_shiftProbMeasure,
    Measure.map_map (measurable_add_const a) (measurable_add_const b)]
  congr 1; funext x; dsimp only [Function.comp_apply]; ring

/-- Shifting `centeredGaussianProb v` by `b` yields the Gaussian measure `gaussianReal b v`. -/
theorem coe_shiftProbMeasure_centeredGaussianProb (b : ℝ) (v : ℝ≥0) :
    (shiftProbMeasure b (centeredGaussianProb v) : Measure ℝ) = gaussianReal b v := by
  rw [coe_shiftProbMeasure, coe_centeredGaussianProb, gaussianReal_map_add_const, zero_add]

/-- Shifting a Dirac probability measure translates its support point. -/
@[simp] theorem shiftProbMeasure_dirac (b x : ℝ) :
    shiftProbMeasure b (Measure.dirac x).toProbabilityMeasure =
      (Measure.dirac (x + b)).toProbabilityMeasure := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_shiftProbMeasure, Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure,
    Measure.map_dirac' (measurable_add_const b) x]

private lemma integral_shiftProbMeasure (b : ℝ) (μ : ProbabilityMeasure ℝ) {g : ℝ → ℝ}
    (hg : g ∈ Metric.lipschitzUnitSet ℝ) :
    ∫ x, g x ∂(shiftProbMeasure b μ : Measure ℝ) = ∫ x, g (x + b) ∂(μ : Measure ℝ) := by
  rw [coe_shiftProbMeasure]
  exact integral_map (measurable_add_const b).aemeasurable
    (Metric.continuous_of_mem_lipschitzSet hg.2).aestronglyMeasurable

/-- Shifting a probability measure on `ℝ` by `b` moves it by at most `|b|` in bounded-Lipschitz
distance. -/
theorem boundedLipschitzDist_shiftProbMeasure_le (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    boundedLipschitzDist (shiftProbMeasure b μ) μ ≤ |b| := by
  refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  have hgb : (fun x : ℝ ↦ g (x + b)) ∈ Metric.lipschitzUnitSet ℝ :=
    Metric.comp_isometry_mem_lipschitzUnitSet (isometry_add_right b) hg
  rw [integral_shiftProbMeasure b μ hg, ← integral_sub
    (integrable_of_mem_lipschitzUnitSet_real μ hgb) (integrable_of_mem_lipschitzUnitSet_real μ hg)]
  have hlip := (Metric.mem_lipschitzUnitSet_iff.mp hg).2
  have hle := norm_integral_le_of_norm_le_const (μ := (μ : Measure ℝ))
    (f := fun x ↦ g (x + b) - g x) (C := |b|) (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, Real.dist_eq, add_sub_cancel_left] using hlip (x + b) x)
  simpa [Real.norm_eq_abs, probReal_univ] using hle

/-- Combined upper bound `d_BL(shift b μ, μ) ≤ min 2 |b|`. -/
theorem boundedLipschitzDist_shiftProbMeasure_le_min (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    boundedLipschitzDist (shiftProbMeasure b μ) μ ≤ min 2 |b| :=
  le_min (boundedLipschitzDist_le_two _ _) (boundedLipschitzDist_shiftProbMeasure_le b μ)

/-- Symmetric shift bound `d_BL(μ, shift b μ) ≤ |b|`. -/
theorem boundedLipschitzDist_shiftProbMeasure_right_le (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    boundedLipschitzDist μ (shiftProbMeasure b μ) ≤ |b| := by
  rw [boundedLipschitzDist_comm]; exact boundedLipschitzDist_shiftProbMeasure_le b μ

/-- Combined symmetric shift bound `d_BL(μ, shift b μ) ≤ min 2 |b|`. -/
theorem boundedLipschitzDist_shiftProbMeasure_right_le_min (b : ℝ) (μ : ProbabilityMeasure ℝ) :
    boundedLipschitzDist μ (shiftProbMeasure b μ) ≤ min 2 |b| :=
  le_min (boundedLipschitzDist_le_two _ _) (boundedLipschitzDist_shiftProbMeasure_right_le b μ)

private lemma boundedLipschitzDist_shiftProbMeasure_shiftProbMeasure_le (b : ℝ)
    (μ ν : ProbabilityMeasure ℝ) :
    boundedLipschitzDist (shiftProbMeasure b μ) (shiftProbMeasure b ν) ≤
      boundedLipschitzDist μ ν := by
  refine boundedLipschitzDist_le_of_forall_abs_integral_sub_le fun g hg ↦ ?_
  rw [integral_shiftProbMeasure b μ hg, integral_shiftProbMeasure b ν hg]
  exact abs_integral_sub_le_boundedLipschitzDist μ ν
    (Metric.comp_isometry_mem_lipschitzUnitSet (isometry_add_right b) hg)

/-- Translation invariance of the bounded-Lipschitz distance on `ℝ`. -/
@[simp] theorem boundedLipschitzDist_shiftProbMeasure_shiftProbMeasure (b : ℝ)
    (μ ν : ProbabilityMeasure ℝ) :
    boundedLipschitzDist (shiftProbMeasure b μ) (shiftProbMeasure b ν) =
      boundedLipschitzDist μ ν := by
  refine le_antisymm (boundedLipschitzDist_shiftProbMeasure_shiftProbMeasure_le b μ ν) ?_
  have hback := boundedLipschitzDist_shiftProbMeasure_shiftProbMeasure_le (-b)
    (shiftProbMeasure b μ) (shiftProbMeasure b ν)
  simpa [shiftProbMeasure_shiftProbMeasure, neg_add_cancel] using hback

end ShiftProbMeasure

/-! ### 3. Semiparametric Bernstein--von Mises Property and Transfer Theorems -/

section SemiparametricBvM

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A family of random real probability measures `post : ι → Ω → ProbabilityMeasure ℝ` satisfies
the semiparametric Bernstein--von Mises property at variance `v : ℝ≥0` along filter `l` under
`P0` if `boundedLipschitzDist (post T ω) (centeredGaussianProb v) → 0` in `P0`-measure. -/
def HasSemiparametricBvM (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → ProbabilityMeasure ℝ) (v : ℝ≥0) : Prop :=
  TendstoInMeasure P0
    (fun T ω ↦ boundedLipschitzDist (post T ω) (centeredGaussianProb v)) l (fun _ ↦ (0 : ℝ))

/-- Definitional unfolding of `ProbabilityTheory.HasSemiparametricBvM`. -/
theorem hasSemiparametricBvM_def (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → ProbabilityMeasure ℝ) (v : ℝ≥0) :
    HasSemiparametricBvM P0 l post v =
      TendstoInMeasure P0
        (fun T ω ↦ boundedLipschitzDist (post T ω) (centeredGaussianProb v))
        l (fun _ ↦ (0 : ℝ)) := by rfl

/-- Equivalence unfolding of `ProbabilityTheory.HasSemiparametricBvM`. -/
theorem hasSemiparametricBvM_iff (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → ProbabilityMeasure ℝ) (v : ℝ≥0) :
    HasSemiparametricBvM P0 l post v ↔
      TendstoInMeasure P0
        (fun T ω ↦ boundedLipschitzDist (post T ω) (centeredGaussianProb v))
        l (fun _ ↦ (0 : ℝ)) := by exact Iff.rfl

/-- Explicit `ε`-tail characterization of `ProbabilityTheory.HasSemiparametricBvM`. -/
theorem hasSemiparametricBvM_iff_forall_pos (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → ProbabilityMeasure ℝ) (v : ℝ≥0) :
    HasSemiparametricBvM P0 l post v ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun T ↦ P0 {ω | ε ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v)})
          l (𝓝 0) := by
  rw [hasSemiparametricBvM_iff, tendstoInMeasure_iff_dist]
  refine forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  have hset : ∀ T : ι,
      {ω | ε ≤ dist (boundedLipschitzDist (post T ω) (centeredGaussianProb v)) (0 : ℝ)} =
        {ω | ε ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v)} := fun T ↦ by
    ext ω; simp [abs_of_nonneg (boundedLipschitzDist_nonneg _ _)]
  simp_rw [hset]

/-- Monotonicity of `ProbabilityTheory.HasSemiparametricBvM` with respect to finer filters. -/
theorem HasSemiparametricBvM.mono_filter {P0 : Measure Ω} {l l' : Filter ι}
    {post : ι → Ω → ProbabilityMeasure ℝ} {v : ℝ≥0} (hll' : l' ≤ l)
    (h : HasSemiparametricBvM P0 l post v) : HasSemiparametricBvM P0 l' post v :=
  TendstoInMeasure.mono hll' h

/-- Reindexing `ProbabilityTheory.HasSemiparametricBvM` along a filter-convergent map. -/
theorem HasSemiparametricBvM.comp {κ : Type*} {P0 : Measure Ω} {l : Filter ι} {m : Filter κ}
    {ns : κ → ι} {post : ι → Ω → ProbabilityMeasure ℝ} {v : ℝ≥0}
    (h : HasSemiparametricBvM P0 l post v) (hns : Tendsto ns m l) :
    HasSemiparametricBvM P0 m (fun k ω ↦ post (ns k) ω) v := TendstoInMeasure.comp h hns

/-- The constant family `centeredGaussianProb v` satisfies `HasSemiparametricBvM` at `v`. -/
theorem hasSemiparametricBvM_const (P0 : Measure Ω) (l : Filter ι) (v : ℝ≥0) :
    HasSemiparametricBvM P0 l (fun _ _ ↦ centeredGaussianProb v) v := by
  rw [hasSemiparametricBvM_iff_forall_pos]
  intro ε hε
  have hempty : {_ω : Ω | ε ≤ (0 : ℝ)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ not_le.mpr hε h
  simpa [boundedLipschitzDist_self, hempty] using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := l))

/-- Approximation transfer: if `post` is asymptotically close to `approx` in bounded-Lipschitz
distance in `P0`-measure and `approx` satisfies `HasSemiparametricBvM` at `v`, then so does
`post`. -/
theorem hasSemiparametricBvM_of_approx {P0 : Measure Ω} {l : Filter ι}
    {post approx : ι → Ω → ProbabilityMeasure ℝ} {v : ℝ≥0}
    (happrox : TendstoInMeasure P0
      (fun T ω ↦ boundedLipschitzDist (post T ω) (approx T ω)) l (fun _ ↦ (0 : ℝ)))
    (hbvm : HasSemiparametricBvM P0 l approx v) : HasSemiparametricBvM P0 l post v := by
  rw [hasSemiparametricBvM_iff_forall_pos] at hbvm ⊢
  rw [tendstoInMeasure_iff_dist] at happrox
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 : Tendsto
      (fun T ↦ P0 {ω | ε / 2 ≤ boundedLipschitzDist (post T ω) (approx T ω)}) l (𝓝 0) :=
    (happrox (ε / 2) hε2).congr fun T ↦ congrArg P0 <| by
      ext ω; simp [abs_of_nonneg (boundedLipschitzDist_nonneg _ _)]
  refine tendsto_measure_zero_of_le_add (Eventually.of_forall fun T ω hω ↦ ?_) h1 (hbvm (ε / 2) hε2)
  change ε ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v) at hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  linarith [boundedLipschitzDist_triangle (post T ω) (approx T ω) (centeredGaussianProb v)]

/-- Vanishing-bias transfer: if `shiftProbMeasure (-(b T ω)) (post T ω)` satisfies
`HasSemiparametricBvM` at `v` and `b → 0` in `P0`-measure, then `post` satisfies
`HasSemiparametricBvM` at `v`. -/
theorem hasSemiparametricBvM_of_shift_tendsto {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → ProbabilityMeasure ℝ} {b : ι → Ω → ℝ} {v : ℝ≥0}
    (hbvm : HasSemiparametricBvM P0 l
      (fun T ω ↦ shiftProbMeasure (-(b T ω)) (post T ω)) v)
    (hb : TendstoInMeasure P0 b l (fun _ ↦ (0 : ℝ))) : HasSemiparametricBvM P0 l post v := by
  refine hasSemiparametricBvM_of_approx ?_ hbvm
  rw [tendstoInMeasure_iff_dist] at hb ⊢
  intro ε hε
  refine tendsto_measure_zero_of_subset (Eventually.of_forall fun T ω hω ↦ ?_) (hb ε hε)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
  rw [abs_of_nonneg (boundedLipschitzDist_nonneg _ _)] at hω
  exact hω.trans <| by
    simpa [abs_neg] using boundedLipschitzDist_shiftProbMeasure_right_le (-(b T ω)) (post T ω)

/-- Forward vanishing-shift stability: shifting a BvM posterior by a bias tending to `0` in
`P0`-measure preserves `HasSemiparametricBvM`. -/
theorem hasSemiparametricBvM_shift_of_tendsto {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → ProbabilityMeasure ℝ} {b : ι → Ω → ℝ} {v : ℝ≥0}
    (hbvm : HasSemiparametricBvM P0 l post v)
    (hb : TendstoInMeasure P0 b l (fun _ ↦ (0 : ℝ))) :
    HasSemiparametricBvM P0 l (fun T ω ↦ shiftProbMeasure (b T ω) (post T ω)) v :=
  hasSemiparametricBvM_of_shift_tendsto
    (by simpa [shiftProbMeasure_shiftProbMeasure, neg_add_cancel] using hbvm) hb

/-- Almost-everywhere dominated bias transfer: if `shiftProbMeasure (-(b T ω)) (post T ω)`
satisfies `HasSemiparametricBvM` at `v` and eventually `|b T ω| ≤ r T` holds `P0`-a.e. with
`r T → 0`, then `post` satisfies `HasSemiparametricBvM` at `v`. -/
theorem hasSemiparametricBvM_of_ae_shift_tendsto {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → ProbabilityMeasure ℝ} {b : ι → Ω → ℝ} {r : ι → ℝ} {v : ℝ≥0}
    (hbvm : HasSemiparametricBvM P0 l
      (fun T ω ↦ shiftProbMeasure (-(b T ω)) (post T ω)) v)
    (hle : ∀ᶠ T in l, ∀ᵐ ω ∂P0, |b T ω| ≤ r T) (hr : Tendsto r l (𝓝 0)) :
    HasSemiparametricBvM P0 l post v := by
  refine hasSemiparametricBvM_of_shift_tendsto hbvm ?_
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hle, hr.eventually (gt_mem_nhds hε)] with T hT hrT
  symm
  have hae : ∀ᵐ ω ∂P0, ¬(ε ≤ dist (b T ω) (0 : ℝ)) := by
    filter_upwards [hT] with ω hω
    simpa [Real.dist_eq, sub_zero, not_le] using hω.trans_lt hrT
  simpa only [not_not] using ae_iff.mp hae

/-- Uniformly bounded bias transfer: specialization of `hasSemiparametricBvM_of_ae_shift_tendsto`
for a pointwise bound `∀ᶠ T in l, ∀ ω, |b T ω| ≤ r T`. -/
theorem hasSemiparametricBvM_of_bound_shift_tendsto {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → ProbabilityMeasure ℝ} {b : ι → Ω → ℝ} {r : ι → ℝ} {v : ℝ≥0}
    (hbvm : HasSemiparametricBvM P0 l
      (fun T ω ↦ shiftProbMeasure (-(b T ω)) (post T ω)) v)
    (hle : ∀ᶠ T in l, ∀ ω, |b T ω| ≤ r T) (hr : Tendsto r l (𝓝 0)) :
    HasSemiparametricBvM P0 l post v :=
  hasSemiparametricBvM_of_ae_shift_tendsto hbvm (hle.mono fun _ hT ↦ Eventually.of_forall hT) hr

/-- Uniqueness of the centered Gaussian limit in `HasSemiparametricBvM` over any non-null measure
space and non-trivial filter. -/
theorem HasSemiparametricBvM.unique_limit {P0 : Measure Ω} {l : Filter ι} [l.NeBot]
    {post : ι → Ω → ProbabilityMeasure ℝ} {v₁ v₂ : ℝ≥0} (hP0 : P0 Set.univ ≠ 0)
    (h₁ : HasSemiparametricBvM P0 l post v₁) (h₂ : HasSemiparametricBvM P0 l post v₂) :
    centeredGaussianProb v₁ = centeredGaussianProb v₂ := by
  by_contra hne
  set d := boundedLipschitzDist (centeredGaussianProb v₁) (centeredGaussianProb v₂)
  have hd_pos : 0 < d := lt_of_le_of_ne (boundedLipschitzDist_nonneg _ _)
    (Ne.symm (mt (boundedLipschitzDist_eq_zero_iff _ _).mp hne))
  have ht₁ := (hasSemiparametricBvM_iff_forall_pos P0 l post v₁).mp h₁ (d / 2) (half_pos hd_pos)
  have ht₂ := (hasSemiparametricBvM_iff_forall_pos P0 l post v₂).mp h₂ (d / 2) (half_pos hd_pos)
  have hsum : Tendsto
      (fun T ↦ P0 {ω | d / 2 ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v₁)} +
        P0 {ω | d / 2 ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v₂)}) l (𝓝 0) := by
    simpa using ht₁.add ht₂
  obtain ⟨T, hT⟩ := (hsum.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hP0))).exists
  have hcov : (Set.univ : Set Ω) ⊆
      {ω | d / 2 ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v₁)} ∪
        {ω | d / 2 ≤ boundedLipschitzDist (post T ω) (centeredGaussianProb v₂)} := by
    intro ω _
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri := boundedLipschitzDist_triangle (centeredGaussianProb v₁) (post T ω)
      (centeredGaussianProb v₂)
    rw [boundedLipschitzDist_comm (centeredGaussianProb v₁) (post T ω)] at htri
    linarith
  exact not_lt_of_ge ((measure_mono hcov).trans (measure_union_le _ _)) hT

/-- Uniqueness of the limiting Gaussian variance in `HasSemiparametricBvM`. -/
theorem HasSemiparametricBvM.unique_variance {P0 : Measure Ω} {l : Filter ι} [l.NeBot]
    {post : ι → Ω → ProbabilityMeasure ℝ} {v₁ v₂ : ℝ≥0} (hP0 : P0 Set.univ ≠ 0)
    (h₁ : HasSemiparametricBvM P0 l post v₁) (h₂ : HasSemiparametricBvM P0 l post v₂) :
    v₁ = v₂ :=
  centeredGaussianProb_injective (h₁.unique_limit hP0 h₂)

end SemiparametricBvM

/-! ### 4. Posterior Contraction Rates -/

section PosteriorContraction

variable {Ω Θ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]

/-- Posterior contraction at rate `ε : ι → ℝ` around `θ0 : Θ` under discrepancy `d : Θ → Θ → ℝ`
and `P0`: for every `δ > 0`, `P0 {ω | ENNReal.ofReal δ ≤ post T ω {θ | ε T ≤ d θ θ0}} → 0`
along `l` (stated directly in `ℝ≥0∞` so infinite measures never collapse via `.toReal`). -/
def HasPosteriorContraction (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → Measure Θ) (d : Θ → Θ → ℝ) (θ0 : Θ) (ε : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    Tendsto (fun T ↦ P0 {ω | ENNReal.ofReal δ ≤ post T ω {θ | ε T ≤ d θ θ0}}) l (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.HasPosteriorContraction`. -/
theorem hasPosteriorContraction_def (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → Measure Θ) (d : Θ → Θ → ℝ) (θ0 : Θ) (ε : ι → ℝ) :
    HasPosteriorContraction P0 l post d θ0 ε =
      (∀ δ : ℝ, 0 < δ →
        Tendsto (fun T ↦ P0 {ω | ENNReal.ofReal δ ≤ post T ω {θ | ε T ≤ d θ θ0}}) l (𝓝 0)) := by
  rfl

/-- Equivalence unfolding of `ProbabilityTheory.HasPosteriorContraction`. -/
theorem hasPosteriorContraction_iff (P0 : Measure Ω) (l : Filter ι)
    (post : ι → Ω → Measure Θ) (d : Θ → Θ → ℝ) (θ0 : Θ) (ε : ι → ℝ) :
    HasPosteriorContraction P0 l post d θ0 ε ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun T ↦ P0 {ω | ENNReal.ofReal δ ≤ post T ω {θ | ε T ≤ d θ θ0}}) l (𝓝 0) := by
  exact Iff.rfl

/-- Equivalence between `HasPosteriorContraction` and `.toReal`-tail convergence when exterior
posterior mass is finite almost everywhere along `l`. -/
theorem hasPosteriorContraction_iff_toReal_of_ne_top {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → Measure Θ} {d : Θ → Θ → ℝ} {θ0 : Θ} {ε : ι → ℝ}
    (hfin : ∀ᶠ T in l, ∀ᵐ ω ∂P0, post T ω {θ | ε T ≤ d θ θ0} ≠ ⊤) :
    HasPosteriorContraction P0 l post d θ0 ε ↔
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun T ↦ P0 {ω | δ ≤ (post T ω {θ | ε T ≤ d θ θ0}).toReal}) l (𝓝 0) := by
  rw [hasPosteriorContraction_iff]
  refine forall_congr' fun δ ↦ imp_congr_right fun _ ↦ tendsto_congr' ?_
  filter_upwards [hfin] with T hT
  refine measure_congr ?_
  filter_upwards [hT] with ω hω
  exact ENNReal.ofReal_le_iff_le_toReal hω

/-- Monotonicity of `ProbabilityTheory.HasPosteriorContraction` with respect to finer filters. -/
theorem HasPosteriorContraction.mono_filter {P0 : Measure Ω} {l l' : Filter ι}
    {post : ι → Ω → Measure Θ} {d : Θ → Θ → ℝ} {θ0 : Θ} {ε : ι → ℝ} (hll' : l' ≤ l)
    (h : HasPosteriorContraction P0 l post d θ0 ε) :
    HasPosteriorContraction P0 l' post d θ0 ε :=
  fun δ hδ ↦ (h δ hδ).mono_left hll'

/-- Unconditional rate monotonicity of posterior contraction: if `post` contracts at rate `ε`
and `ε T ≤ ε' T` eventually along `l`, then `post` contracts at rate `ε'`. -/
theorem HasPosteriorContraction.mono_rate {P0 : Measure Ω} {l : Filter ι}
    {post : ι → Ω → Measure Θ} {d : Θ → Θ → ℝ} {θ0 : Θ} {ε ε' : ι → ℝ}
    (h : HasPosteriorContraction P0 l post d θ0 ε)
    (hε : ∀ᶠ T in l, ε T ≤ ε' T) :
    HasPosteriorContraction P0 l post d θ0 ε' := by
  rw [hasPosteriorContraction_iff] at h ⊢
  intro δ hδ
  refine tendsto_measure_zero_of_subset ?_ (h δ hδ)
  filter_upwards [hε] with T hεT ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsub : {θ | ε' T ≤ d θ θ0} ⊆ {θ | ε T ≤ d θ θ0} := fun θ hθ ↦ hεT.trans hθ
  exact hω.trans (measure_mono hsub)

end PosteriorContraction

/-! ### 5. Hájek--Le Cam Convolution Decomposition -/

section ConvolutionDecomposition

/-- A real probability measure `μ` admits a Hájek--Le Cam convolution decomposition at efficient
variance `v : ℝ≥0` if `μ = N(0, v) ∗ Q` for some real probability measure `Q`. -/
def HasConvolutionDecomposition (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) : Prop :=
  ∃ Q : ProbabilityMeasure ℝ, (μ : Measure ℝ) = (gaussianReal 0 v).conv (Q : Measure ℝ)

/-- Definitional unfolding of `ProbabilityTheory.HasConvolutionDecomposition`. -/
theorem hasConvolutionDecomposition_def (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    HasConvolutionDecomposition μ v =
      (∃ Q : ProbabilityMeasure ℝ,
        (μ : Measure ℝ) = (gaussianReal 0 v).conv (Q : Measure ℝ)) := by rfl

/-- Equivalence unfolding of `ProbabilityTheory.HasConvolutionDecomposition`. -/
theorem hasConvolutionDecomposition_iff (μ : ProbabilityMeasure ℝ) (v : ℝ≥0) :
    HasConvolutionDecomposition μ v ↔
      ∃ Q : ProbabilityMeasure ℝ,
        (μ : Measure ℝ) = (gaussianReal 0 v).conv (Q : Measure ℝ) := by exact Iff.rfl

/-- Every centered Gaussian probability measure `N(0, v)` trivially decomposes as
`N(0, v) ∗ δ_0`. -/
theorem hasConvolutionDecomposition_centeredGaussian (v : ℝ≥0) :
    HasConvolutionDecomposition (centeredGaussianProb v) v := by
  refine ⟨(Measure.dirac (0 : ℝ)).toProbabilityMeasure, ?_⟩
  rw [coe_centeredGaussianProb, Measure.coe_toProbabilityMeasure, Measure.conv_dirac_zero]

/-- Variance monotonicity of Gaussian convolution decompositions: whenever `v₁ ≤ v₂`, the
centered Gaussian `N(0, v₂)` decomposes as `N(0, v₁) ∗ N(0, v₂ - v₁)`. -/
theorem hasConvolutionDecomposition_centeredGaussian_of_le {v₁ v₂ : ℝ≥0} (h : v₁ ≤ v₂) :
    HasConvolutionDecomposition (centeredGaussianProb v₂) v₁ := by
  refine ⟨centeredGaussianProb (v₂ - v₁), ?_⟩
  rw [coe_centeredGaussianProb, coe_centeredGaussianProb, gaussianReal_conv_gaussianReal,
    zero_add, add_tsub_cancel_of_le h]

/-- Translation preserves Hájek--Le Cam convolution decompositions by absorbing the shift into the
noise factor `Q`. -/
theorem HasConvolutionDecomposition.shift (b : ℝ) {μ : ProbabilityMeasure ℝ} {v : ℝ≥0}
    (h : HasConvolutionDecomposition μ v) :
    HasConvolutionDecomposition (shiftProbMeasure b μ) v := by
  rcases h with ⟨Q, hQ⟩
  refine ⟨shiftProbMeasure b Q, ?_⟩
  rw [coe_shiftProbMeasure, coe_shiftProbMeasure, hQ, map_add_const_conv]

end ConvolutionDecomposition

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `HasSemiparametricBvM`: shifting `centeredGaussianProb v` by
`1 / (n + 1)` yields a non-constant sequence converging to `centeredGaussianProb v`. -/
theorem hasSemiparametricBvM_witness (v : ℝ≥0) :
    HasSemiparametricBvM (Measure.dirac (0 : ℝ)) atTop
      (fun (n : ℕ) (_ : ℝ) ↦ shiftProbMeasure (1 / ((n : ℝ) + 1)) (centeredGaussianProb v)) v :=
  hasSemiparametricBvM_of_bound_shift_tendsto
    (b := fun (n : ℕ) (_ : ℝ) ↦ (1 : ℝ) / ((n : ℝ) + 1)) (r := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
    (by simpa [shiftProbMeasure_shiftProbMeasure, neg_add_cancel] using
      hasSemiparametricBvM_const (Measure.dirac (0 : ℝ)) atTop v)
    (Eventually.of_forall fun n _ ↦ by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))])
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Sharpness witness: a non-vanishing unit shift of `centeredGaussianProb 0` fails
`HasSemiparametricBvM` at variance `0` over any non-null measure space and non-trivial filter. -/
theorem not_hasSemiparametricBvM_shifted_dirac {Ω ι : Type*} [MeasurableSpace Ω]
    (P0 : Measure Ω) (hP0 : P0 Set.univ ≠ 0) (l : Filter ι) [l.NeBot] :
    ¬ HasSemiparametricBvM P0 l
        (fun _ _ ↦ shiftProbMeasure 1 (centeredGaussianProb 0)) 0 := by
  intro h
  have hd : boundedLipschitzDist (shiftProbMeasure 1 (centeredGaussianProb 0))
      (centeredGaussianProb 0) = 1 := by
    rw [centeredGaussianProb_zero, shiftProbMeasure_dirac, zero_add,
      boundedLipschitzDist_dirac_dirac]
    norm_num [Real.dist_eq]
  have ht := (hasSemiparametricBvM_iff_forall_pos P0 l _ 0).mp h (1 / 2) (by norm_num)
  have hfull : {_ω : Ω | (1 / 2 : ℝ) ≤
      boundedLipschitzDist (shiftProbMeasure 1 (centeredGaussianProb 0))
        (centeredGaussianProb 0)} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ by rw [Set.mem_ofPred_eq, hd]; norm_num
  simp_rw [hfull] at ht
  exact lt_irrefl _ (ht.eventually (Iio_mem_nhds (pos_iff_ne_zero.mpr hP0))).exists.choose_spec

/-- Concrete non-vacuity witness for `HasPosteriorContraction`: Dirac posteriors centered at
`θ0 + 1 / (n + 2)` contract around `θ0` at rate `1 / (n + 1)` under the Euclidean distance. -/
theorem hasPosteriorContraction_dirac_witness (θ0 : ℝ) :
    HasPosteriorContraction (Measure.dirac (0 : ℝ)) atTop
      (fun (n : ℕ) (_ : ℝ) ↦ Measure.dirac (θ0 + 1 / ((n : ℝ) + 2)))
      dist θ0 (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
  rw [hasPosteriorContraction_iff]
  intro δ hδ
  have hzero : ∀ n : ℕ, Measure.dirac (0 : ℝ)
      {_ω : ℝ | ENNReal.ofReal δ ≤ Measure.dirac (θ0 + 1 / ((n : ℝ) + 2))
        {θ : ℝ | 1 / ((n : ℝ) + 1) ≤ dist θ θ0}} = 0 := fun n ↦ by
    have hnotmem : θ0 + 1 / ((n : ℝ) + 2) ∉ {θ : ℝ | 1 / ((n : ℝ) + 1) ≤ dist θ θ0} := by
      rw [Set.mem_ofPred_eq, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2)), not_le]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hmass : Measure.dirac (θ0 + 1 / ((n : ℝ) + 2))
        {θ : ℝ | 1 / ((n : ℝ) + 1) ≤ dist θ θ0} = 0 := by
      rw [Measure.dirac_apply' _ (by measurability), Set.indicator_of_notMem hnotmem]
    have hempty : {_ω : ℝ | ENNReal.ofReal δ ≤ Measure.dirac (θ0 + 1 / ((n : ℝ) + 2))
        {θ : ℝ | 1 / ((n : ℝ) + 1) ≤ dist θ θ0}} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ by
        rw [Set.mem_ofPred_eq, hmass] at h
        exact not_lt_of_ge h (ENNReal.ofReal_pos.mpr hδ)
    rw [hempty, measure_empty]
  simp_rw [hzero]
  exact tendsto_const_nhds

end Witnesses

end ProbabilityTheory

end

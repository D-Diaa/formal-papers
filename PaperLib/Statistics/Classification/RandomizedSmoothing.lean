/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.ClopperPearson.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Randomized Smoothing and Certified Robustness

Isotropic Gaussian randomized smoothing for multi-class classifiers on finite-dimensional real inner
product spaces, proving the Gaussian Half-Space Neyman–Pearson Lemma, the
Cohen–Rosenfeld–Kolter (2019) $\ell_2$-certified robustness radii, exact finite-sample
Clopper–Pearson Monte Carlo certification soundness, and planar half-space tightness witnesses.

Given a measurable base classifier `f : E → 𝒴`, a smoothing standard deviation `σ : ℝ`, and an
input `x : E`, the smoothed classifier `PaperLib.Statistics.randomizedSmooth f σ x` selects a class
maximizing `PaperLib.Statistics.smoothClassProb f σ x c :=`
`(PaperLib.Statistics.gaussianPerturb E x σ).real {y | f y = c}`.
When `0 < σ` and `p_A ≤ smoothClassProb f σ x c_A`, `smoothClassProb f σ x c ≤ p_B` for all
`c ≠ c_A` with `0 < p_B < p_A < 1`, the smoothed prediction remains `c_A` on the entire open
$\ell_2$-ball of radius `(σ / 2) * (gaussianQuantile p_A - gaussianQuantile p_B)`, and on radius
`σ * gaussianQuantile p_A` when `1 / 2 < p_A < 1`.

## Main declarations

- `PaperLib.Statistics.gaussianPerturb`, `PaperLib.Statistics.gaussianPerturb_def`,
  `PaperLib.Statistics.isProbabilityMeasure_gaussianPerturb`,
  `PaperLib.Statistics.isGaussian_gaussianPerturb`, `PaperLib.Statistics.gaussianPerturb_zero`,
  `PaperLib.Statistics.gaussianPerturb_eq_multivariateGaussian`:
  isotropic Gaussian perturbation law `(stdGaussian E).map (fun δ ↦ x + σ • δ)`.
- `PaperLib.Statistics.smoothClassProb`, `PaperLib.Statistics.smoothClassProb_def`,
  `PaperLib.Statistics.smoothClassProb_nonneg`, `PaperLib.Statistics.smoothClassProb_le_one`,
  `PaperLib.Statistics.smoothClassProb_eq_stdGaussian_map`,
  `PaperLib.Statistics.sum_smoothClassProb_eq_one`, `PaperLib.Statistics.randomizedSmooth`,
  `PaperLib.Statistics.randomizedSmooth_def`,
  `PaperLib.Statistics.le_smoothClassProb_randomizedSmooth`,
  `PaperLib.Statistics.randomizedSmooth_eq_of_lt`,
  `PaperLib.Statistics.randomizedSmooth_eq_of_gt_half`: smoothed class probabilities and
  majority-vote classifier.
- `PaperLib.Statistics.gaussianQuantile`, `PaperLib.Statistics.gaussianQuantile_def`,
  `PaperLib.Statistics.gaussianQuantile_half`, `PaperLib.Statistics.cdf_gaussianQuantile`,
  `PaperLib.Statistics.gaussianQuantile_cdf`, `PaperLib.Statistics.strictMonoOn_gaussianQuantile`,
  `PaperLib.Statistics.gaussianQuantile_one_sub`,
  `PaperLib.Statistics.gaussianQuantile_pos_of_gt_half`: standard Gaussian quantile function `Φ⁻¹`
  and inversion / symmetry / monotonicity API.
- `PaperLib.Statistics.measureReal_stdGaussian_map_add_ge_halfSpace`,
  `PaperLib.Statistics.measureReal_stdGaussian_map_add_le_halfSpace`,
  `PaperLib.Statistics.smoothClassProb_add_ge_cdf`,
  `PaperLib.Statistics.smoothClassProb_add_le_cdf`: Gaussian Half-Space Neyman–Pearson Lemma and
  shifted class-probability bounds.
- `PaperLib.Statistics.cohen_certifiedRadius`, `PaperLib.Statistics.cohen_certifiedRadius_binary`,
  `PaperLib.Statistics.cohen_certifiedRadius_of_eq_one`: Cohen–Rosenfeld–Kolter certified
  $\ell_2$-radius theorems under standard Lean axioms.
- `PaperLib.Statistics.smoothClassProb_clopperPearsonLower_coverage`,
  `PaperLib.Statistics.cohen_certifiedRadius_clopperPearson`,
  `PaperLib.Statistics.cohen_certifiedRadius_clopperPearson_of_gt_half`: exact finite-sample
  Clopper–Pearson lower-bound coverage and Monte Carlo certification soundness for i.i.d. standard
  Gaussian samples.
- `PaperLib.Statistics.smoothClassProb_halfSpace_fin2_one`,
  `PaperLib.Statistics.smoothClassProb_halfSpace_fin2_zero`,
  `PaperLib.Statistics.randomizedSmooth_halfSpace_fin2_certified`,
  `PaperLib.Statistics.randomizedSmooth_halfSpace_fin2_sharpness`: concrete 2-dimensional
  half-space classifier evaluations, positive certified radius, and exact tightness witness.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Statistics Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Statistics

/-! ### Gaussian perturbation measure -/

section GaussianPerturbDef

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The isotropic Gaussian perturbation measure around `x : E` at scale `σ : ℝ`, defined as the
pushforward of `ProbabilityTheory.stdGaussian E` under `δ ↦ x + σ • δ`. -/
noncomputable def gaussianPerturb (x : E) (σ : ℝ) : Measure E :=
  (ProbabilityTheory.stdGaussian E).map (fun δ ↦ x + σ • δ)

/-- Definitional unfolding of `gaussianPerturb`. -/
theorem gaussianPerturb_def (x : E) (σ : ℝ) :
    gaussianPerturb E x σ = (ProbabilityTheory.stdGaussian E).map (fun δ ↦ x + σ • δ) := by
  rfl

/-- At zero noise scale `σ = 0`, the Gaussian perturbation measure collapses to `Measure.dirac x`.
-/
@[simp]
theorem gaussianPerturb_zero (x : E) : gaussianPerturb E x 0 = Measure.dirac x := by
  rw [gaussianPerturb_def]
  simp_rw [zero_smul, add_zero]
  simp [Measure.map_const]

/-- Every isotropic Gaussian perturbation measure is a probability measure. -/
instance isProbabilityMeasure_gaussianPerturb (x : E) (σ : ℝ) :
    IsProbabilityMeasure (gaussianPerturb E x σ) := by
  rw [gaussianPerturb_def]
  infer_instance

end GaussianPerturbDef

section GaussianPerturbProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every isotropic Gaussian perturbation measure is a Gaussian measure. -/
instance isGaussian_gaussianPerturb (x : E) (σ : ℝ) : IsGaussian (gaussianPerturb E x σ) := by
  have hcomp : (fun δ : E ↦ x + σ • δ) =
      (fun y : E ↦ x + y) ∘ ⇑(σ • ContinuousLinearMap.id ℝ E) := rfl
  rw [gaussianPerturb_def, hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  infer_instance

/-- On `EuclideanSpace ℝ ι`, `gaussianPerturb` coincides with the multivariate Gaussian law with
mean `x` and isotropic covariance `σ ^ 2 • 1`. Valid for every `σ : ℝ`, and in particular for
`0 ≤ σ`. -/
theorem gaussianPerturb_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianPerturb (EuclideanSpace ℝ ι) x σ =
      multivariateGaussian x (σ ^ 2 • (1 : Matrix ι ι ℝ)) := by
  rw [gaussianPerturb_def, ← multivariateGaussian_zero_one,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one x σ]
  simp

end GaussianPerturbProps

/-! ### Smoothed class probabilities and smoothed classifier -/

section SmoothClassifier

variable {E 𝒴 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The smoothed class probability assigned to class `c : 𝒴` at input `x : E` under Gaussian
noise of scale `σ : ℝ` applied to a base classifier `f : E → 𝒴`. -/
noncomputable def smoothClassProb (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) : ℝ :=
  (gaussianPerturb E x σ).real {y | f y = c}

/-- Definitional unfolding of `smoothClassProb`. -/
theorem smoothClassProb_def (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) :
    smoothClassProb f σ x c = (gaussianPerturb E x σ).real {y | f y = c} := by
  rfl

/-- Smoothed class probabilities are nonnegative. -/
theorem smoothClassProb_nonneg (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) :
    0 ≤ smoothClassProb f σ x c := by
  rw [smoothClassProb_def]
  exact measureReal_nonneg

/-- Smoothed class probabilities are at most `1`. -/
theorem smoothClassProb_le_one (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) :
    smoothClassProb f σ x c ≤ 1 := by
  rw [smoothClassProb_def]
  exact measureReal_le_one

/-- Smoothed class probabilities lie in `[0, 1]`. -/
theorem smoothClassProb_mem_Icc (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) :
    smoothClassProb f σ x c ∈ Icc 0 1 :=
  ⟨smoothClassProb_nonneg f σ x c, smoothClassProb_le_one f σ x c⟩

/-- Under `[Fintype 𝒴]` and measurability of all class fibers, the smoothed class probabilities
sum to `1`. -/
theorem sum_smoothClassProb_eq_one [Fintype 𝒴] {f : E → 𝒴}
    (hf : ∀ c, MeasurableSet {y | f y = c}) (σ : ℝ) (x : E) :
    ∑ c : 𝒴, smoothClassProb f σ x c = 1 := by
  have hdisj : Pairwise (Function.onFun Disjoint fun c : 𝒴 ↦ {y | f y = c}) := by
    intro a b hab
    rw [Function.onFun, Set.disjoint_left]
    intro y ha hb
    exact hab (ha.symm.trans hb)
  have huniv : (⋃ c : 𝒴, {y | f y = c}) = univ := by
    ext y
    simp
  simp_rw [smoothClassProb_def]
  rw [← measureReal_iUnion_fintype hdisj hf, huniv, probReal_univ]

/-- The Gaussian-smoothed classifier associated to `f : E → 𝒴` at noise scale `σ : ℝ`, choosing a
class maximizing `smoothClassProb f σ x`. -/
noncomputable def randomizedSmooth [Fintype 𝒴] [Nonempty 𝒴]
    (f : E → 𝒴) (σ : ℝ) (x : E) : 𝒴 :=
  Classical.choose
    (Finset.exists_max_image Finset.univ (smoothClassProb f σ x) Finset.univ_nonempty)

/-- Definitional unfolding of `randomizedSmooth`. -/
theorem randomizedSmooth_def [Fintype 𝒴] [Nonempty 𝒴]
    (f : E → 𝒴) (σ : ℝ) (x : E) :
    randomizedSmooth f σ x =
      Classical.choose
        (Finset.exists_max_image Finset.univ (smoothClassProb f σ x) Finset.univ_nonempty) := by
  rfl

/-- The class returned by `randomizedSmooth` achieves at least the smoothed probability of every
class `c`. -/
theorem le_smoothClassProb_randomizedSmooth [Fintype 𝒴] [Nonempty 𝒴]
    (f : E → 𝒴) (σ : ℝ) (x : E) (c : 𝒴) :
    smoothClassProb f σ x c ≤ smoothClassProb f σ x (randomizedSmooth f σ x) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (smoothClassProb f σ x) Finset.univ_nonempty)).2
    c (Finset.mem_univ c)

/-- If class `c_A` strictly exceeds every other class in smoothed probability, then
`randomizedSmooth` returns `c_A`. -/
theorem randomizedSmooth_eq_of_lt [Fintype 𝒴] [Nonempty 𝒴]
    {f : E → 𝒴} {σ : ℝ} {x : E} {c_A : 𝒴}
    (hmax : ∀ c ≠ c_A, smoothClassProb f σ x c < smoothClassProb f σ x c_A) :
    randomizedSmooth f σ x = c_A := by
  by_contra hne
  exact not_le.mpr (hmax _ hne) (le_smoothClassProb_randomizedSmooth f σ x c_A)

/-- If class `c_A` has smoothed probability strictly exceeding `1 / 2` and all class fibers are
measurable, then `randomizedSmooth` returns `c_A`. -/
theorem randomizedSmooth_eq_of_gt_half [Fintype 𝒴] [Nonempty 𝒴]
    {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c}) {σ : ℝ} {x : E} {c_A : 𝒴}
    (hgt : 1 / 2 < smoothClassProb f σ x c_A) :
    randomizedSmooth f σ x = c_A := by
  classical
  refine randomizedSmooth_eq_of_lt fun c hne ↦ ?_
  have hsum_le : smoothClassProb f σ x c + smoothClassProb f σ x c_A ≤
      ∑ y : 𝒴, smoothClassProb f σ x y := by
    have hmem : c ∈ (Finset.univ : Finset 𝒴).erase c_A :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c⟩
    calc
      smoothClassProb f σ x c + smoothClassProb f σ x c_A
          ≤ (∑ y ∈ (Finset.univ : Finset 𝒴).erase c_A, smoothClassProb f σ x y) +
              smoothClassProb f σ x c_A := by
            gcongr
            exact Finset.single_le_sum (fun y _ ↦ smoothClassProb_nonneg f σ x y) hmem
      _ = ∑ y : 𝒴, smoothClassProb f σ x y :=
          Finset.sum_erase_add Finset.univ (smoothClassProb f σ x) (Finset.mem_univ c_A)
  rw [sum_smoothClassProb_eq_one hf σ x] at hsum_le
  linarith

variable [BorelSpace E]

/-- At `σ = 0`, the smoothed class probability of `c` at `x` is the indicator of `f x = c`. -/
@[simp]
theorem smoothClassProb_zero [DecidableEq 𝒴] (f : E → 𝒴) (x : E) (c : 𝒴) :
    smoothClassProb f 0 x c = if f x = c then 1 else 0 := by
  rw [smoothClassProb_def, gaussianPerturb_zero, measureReal_def]
  split_ifs with h
  · rw [Measure.dirac_apply_of_mem h, ENNReal.toReal_one]
  · have hsub : {y : E | f y = c} ⊆ {x}ᶜ := fun y hy hxy ↦ h (hxy ▸ hy)
    have hzero : Measure.dirac x {y : E | f y = c} = 0 := measure_mono_null hsub (by simp)
    rw [hzero, ENNReal.toReal_zero]

/-- Rewriting `smoothClassProb` as the standard Gaussian measure of the shifted fiber, provided the
target fiber `{y | f y = c}` is measurable. -/
theorem smoothClassProb_eq_stdGaussian_map {f : E → 𝒴} {c : 𝒴}
    (hf : MeasurableSet {y | f y = c}) (σ : ℝ) (x : E) :
    smoothClassProb f σ x c = (stdGaussian E).real {δ | f (x + σ • δ) = c} := by
  rw [smoothClassProb_def, gaussianPerturb_def, map_measureReal_apply (by fun_prop) hf]
  rfl

/-- For nonzero noise scale `σ`, evaluating `smoothClassProb` at the shifted point `x + Δ` equals
evaluating the translated standard Gaussian `(stdGaussian E).map (· + σ⁻¹ • Δ)` on the base fiber
`{δ | f (x + σ • δ) = c}`. -/
private lemma smoothClassProb_add_eq_stdGaussian_map_add {f : E → 𝒴} {c : 𝒴}
    (hf : MeasurableSet {y | f y = c}) {σ : ℝ} (hσ : σ ≠ 0) (x Δ : E) :
    smoothClassProb f σ (x + Δ) c =
      ((stdGaussian E).map (· + σ⁻¹ • Δ)).real {δ | f (x + σ • δ) = c} := by
  have hfib : MeasurableSet {δ : E | f (x + σ • δ) = c} :=
    (by fun_prop : Continuous fun δ : E ↦ x + σ • δ).measurable hf
  rw [smoothClassProb_eq_stdGaussian_map hf σ (x + Δ), map_measureReal_apply (by fun_prop) hfib]
  congr 1
  ext δ
  simp only [mem_preimage, mem_ofPred_eq, smul_add, smul_smul, mul_inv_cancel₀ hσ, one_smul]
  rw [← add_assoc, add_right_comm x (σ • δ) Δ]

end SmoothClassifier

/-! ### Standard Gaussian quantile function -/

section GaussianQuantile

/-- The standard Gaussian quantile function `Φ⁻¹(p) := (gaussianReal 0 1).quantile p`.
For `p ∈ (0, 1)`, this is the unique real number `x` with `cdf (gaussianReal 0 1) x = p`. -/
noncomputable def gaussianQuantile (p : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).quantile p

/-- Definitional unfolding of `gaussianQuantile`. -/
theorem gaussianQuantile_def (p : ℝ) :
    gaussianQuantile p = (ProbabilityTheory.gaussianReal 0 1).quantile p := by
  rfl

/-- Closed-form expression for `gaussianQuantile` on `(0, 1)` via `Real.erfInv`. -/
theorem gaussianQuantile_eq_erfInv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    gaussianQuantile p = √2 * Real.erfInv (2 * p - 1) := by
  rw [gaussianQuantile_def]
  exact TauCeti.Probability.quantile_gaussianReal_zero_one hp

/-- The median of the standard Gaussian distribution is `0`. -/
@[simp]
theorem gaussianQuantile_inv_two : gaussianQuantile (2⁻¹ : ℝ) = 0 := by
  rw [gaussianQuantile_eq_erfInv (by norm_num)]
  norm_num [Real.erfInv_zero]

/-- The median `gaussianQuantile (1 / 2)` of the standard Gaussian distribution is `0`. -/
theorem gaussianQuantile_half : gaussianQuantile (1 / 2) = 0 := by
  rw [one_div]
  exact gaussianQuantile_inv_two

/-- For `p ∈ (0, 1)`, `gaussianQuantile` is a right inverse of `cdf (gaussianReal 0 1)`. -/
@[simp]
theorem cdf_gaussianQuantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cdf (gaussianReal 0 1) (gaussianQuantile p) = p := by
  have h2 : 2 * p - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rw [gaussianQuantile_eq_erfInv hp, TauCeti.Probability.cdf_gaussianReal_zero_one,
    mul_div_cancel_left₀ _ (by positivity), Real.erf_erfInv h2]
  ring

/-- For every `x : ℝ`, `gaussianQuantile` is a left inverse of `cdf (gaussianReal 0 1)`. -/
@[simp]
theorem gaussianQuantile_cdf (x : ℝ) :
    gaussianQuantile (cdf (gaussianReal 0 1) x) = x := by
  have hp : cdf (gaussianReal 0 1) x ∈ Ioo (0 : ℝ) 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩
  rw [gaussianQuantile_eq_erfInv hp, TauCeti.Probability.cdf_gaussianReal_zero_one]
  have harg : 2 * ((1 + TauCeti.Real.erf (x / √2)) / 2) - 1 = TauCeti.Real.erf (x / √2) := by
    ring
  rw [harg, Real.erfInv_erf, mul_div_cancel₀ _ (by positivity)]

/-- `gaussianQuantile` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_gaussianQuantile : StrictMonoOn gaussianQuantile (Ioo (0 : ℝ) 1) := by
  intro p hp q hq hpq
  rw [gaussianQuantile_eq_erfInv hp, gaussianQuantile_eq_erfInv hq]
  have hp' : 2 * p - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hq' : 2 * q - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_erfInv hp' hq' (by linarith)) (by positivity)

/-- `gaussianQuantile` is continuous on `(0, 1)`. -/
theorem continuousOn_gaussianQuantile : ContinuousOn gaussianQuantile (Ioo (0 : ℝ) 1) :=
  Measure.continuousOn_quantile (gaussianReal 0 1)
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)

/-- Reflection symmetry of the standard Gaussian quantile: `Φ⁻¹(1 - p) = -Φ⁻¹(p)` for all
`p : ℝ`. -/
theorem gaussianQuantile_one_sub (p : ℝ) : gaussianQuantile (1 - p) = -gaussianQuantile p := by
  have hzero_at_one : gaussianQuantile 1 = 0 := by
    have hempty : {x : ℝ | (1 : ℝ) ≤ cdf (gaussianReal 0 1) x} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        not_le.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x) hx
    rw [gaussianQuantile_def, Measure.quantile_def, hempty, Real.sInf_empty]
  rcases lt_trichotomy p 0 with hp0 | rfl | hp0
  · simp_rw [gaussianQuantile_def]
    rw [Measure.quantile_of_one_lt _ (by linarith),
      Measure.quantile_of_nonpos _ hp0.le, neg_zero]
  · rw [sub_zero, hzero_at_one, gaussianQuantile_def, Measure.quantile_of_nonpos _ le_rfl, neg_zero]
  · rcases lt_trichotomy p 1 with hp1 | rfl | hp1
    · have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
      have hp' : 1 - p ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp1, sub_lt_self 1 hp0⟩
      rw [gaussianQuantile_eq_erfInv hp', gaussianQuantile_eq_erfInv hp,
        show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, Real.erfInv_neg, mul_neg]
    · rw [sub_self, hzero_at_one, neg_zero, gaussianQuantile_def,
        Measure.quantile_of_nonpos _ le_rfl]
    · simp_rw [gaussianQuantile_def]
      rw [Measure.quantile_of_nonpos _ (by linarith),
        Measure.quantile_of_one_lt _ hp1, neg_zero]

/-- Galois characterization of `gaussianQuantile` on `(0, 1)`. -/
theorem gaussianQuantile_le_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    gaussianQuantile p ≤ x ↔ p ≤ cdf (gaussianReal 0 1) x :=
  Measure.quantile_le_iff (gaussianReal 0 1) hp.1 hp.2

/-- Strict upper Galois characterization of `gaussianQuantile` on `(0, 1)`. -/
theorem lt_gaussianQuantile_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    x < gaussianQuantile p ↔ cdf (gaussianReal 0 1) x < p :=
  Measure.lt_quantile_iff (gaussianReal 0 1) hp.1 hp.2

/-- Strict lower characterization of `gaussianQuantile` on `(0, 1)`. -/
theorem gaussianQuantile_lt_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    gaussianQuantile p < x ↔ p < cdf (gaussianReal 0 1) x := by
  conv_rhs => rw [← cdf_gaussianQuantile hp]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.symm

/-- Upper inequality characterization of `gaussianQuantile` on `(0, 1)`. -/
theorem le_gaussianQuantile_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    x ≤ gaussianQuantile p ↔ cdf (gaussianReal 0 1) x ≤ p := by
  conv_rhs => rw [← cdf_gaussianQuantile hp]
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.symm

/-- Positivity of `gaussianQuantile p` is equivalent to `p ∈ (1 / 2, 1)`. -/
theorem gaussianQuantile_pos_iff {p : ℝ} :
    0 < gaussianQuantile p ↔ p ∈ Ioo (1 / 2 : ℝ) 1 := by
  by_cases hp : p ∈ Ioo (0 : ℝ) 1
  · rw [lt_gaussianQuantile_iff hp, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact ⟨fun h ↦ ⟨h, hp.2⟩, fun h ↦ h.1⟩
  · constructor
    · intro hpos
      exfalso
      rcases le_or_gt p 0 with h0 | h0
      · rw [gaussianQuantile_def, Measure.quantile_of_nonpos _ h0] at hpos
        exact lt_irrefl 0 hpos
      · have h1 : 1 ≤ p := by
          by_contra hlt
          exact hp ⟨h0, not_le.mp hlt⟩
        rcases eq_or_lt_of_le h1 with rfl | hgt
        · have hq1 : gaussianQuantile 1 = 0 := by
            have := gaussianQuantile_one_sub 0
            rw [sub_zero] at this
            rw [this, gaussianQuantile_def, Measure.quantile_of_nonpos _ le_rfl, neg_zero]
          linarith
        · rw [gaussianQuantile_def, Measure.quantile_of_one_lt _ hgt] at hpos
          exact lt_irrefl 0 hpos
    · intro h
      exact absurd ⟨by linarith [h.1], h.2⟩ hp

/-- For `1 / 2 < p < 1`, the standard Gaussian quantile `gaussianQuantile p` is strictly
positive. -/
theorem gaussianQuantile_pos_of_gt_half {p : ℝ} (hp0 : 1 / 2 < p) (hp1 : p < 1) :
    0 < gaussianQuantile p :=
  gaussianQuantile_pos_iff.mpr ⟨hp0, hp1⟩

end GaussianQuantile

/-! ### Gaussian Half-Space Neyman–Pearson Lemma -/

section NeymanPearson

/-- Generic Neyman–Pearson comparison for `μ.withDensity g`: if `μ S ≤ μ T` and `g` is bounded
above by `c` on `S \ T` and below by `c` on `T \ S`, then
`(μ.withDensity g) S ≤ (μ.withDensity g) T`. -/
private lemma withDensity_le_of_le_on_compl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {g : α → ℝ≥0∞} {S T : Set α}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hμ : μ S ≤ μ T) {c : ℝ≥0∞}
    (hST : ∀ x ∈ S \ T, g x ≤ c) (hTS : ∀ x ∈ T \ S, c ≤ g x) :
    (μ.withDensity g) S ≤ (μ.withDensity g) T := by
  have hsplit (ρ : Measure α) {U V : Set α} (hU : MeasurableSet U) (hV : MeasurableSet V) :
      ρ U = ρ (U \ V) + ρ (U ∩ V) := by
    have hdisj : Disjoint (U \ V) (U ∩ V) := disjoint_sdiff_self_left.mono_right inter_subset_right
    rw [← measure_union hdisj (hU.inter hV), sdiff_union_inter]
  have hμ_diff : μ (S \ T) ≤ μ (T \ S) := by
    rw [hsplit μ hS hT, hsplit μ hT hS, inter_comm T S] at hμ
    exact ENNReal.le_of_add_le_add_right (measure_ne_top μ (S ∩ T)) hμ
  have hdens_diff : (μ.withDensity g) (S \ T) ≤ (μ.withDensity g) (T \ S) := by
    rw [withDensity_apply g (hS.diff hT), withDensity_apply g (hT.diff hS)]
    calc
      ∫⁻ x in S \ T, g x ∂μ
          ≤ ∫⁻ _ in S \ T, c ∂μ := setLIntegral_mono_ae' (hS.diff hT)
            (ae_of_all _ fun x hx ↦ hST x hx)
      _ = c * μ (S \ T) := setLIntegral_const (S \ T) c
      _ ≤ c * μ (T \ S) := mul_le_mul_right hμ_diff c
      _ = ∫⁻ _ in T \ S, c ∂μ := (setLIntegral_const (T \ S) c).symm
      _ ≤ ∫⁻ x in T \ S, g x ∂μ := setLIntegral_mono_ae' (hT.diff hS)
            (ae_of_all _ fun x hx ↦ hTS x hx)
  rw [hsplit (μ.withDensity g) hS hT, hsplit (μ.withDensity g) hT hS, inter_comm T S]
  exact add_le_add_left hdens_diff _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pushing `stdGaussian E` forward by translation `· + Δ` produces a measure with exponential
tilt density `y ↦ exp (⟪y, Δ⟫ - ‖Δ‖ ^ 2 / 2)` with respect to `stdGaussian E`. -/
private lemma stdGaussian_map_add_eq_withDensity (Δ : E) :
    (stdGaussian E).map (· + Δ) =
      (stdGaussian E).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (⟪y, Δ⟫ - ‖Δ‖ ^ 2 / 2)) := by
  let c : ℝ := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hc : 0 ≤ c := by positivity
  have h1 : (stdGaussian E).map (· + Δ) =
      volume.withDensity fun y ↦ ENNReal.ofReal (c * Real.exp (-‖y - Δ‖ ^ 2 / 2)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    exact Measure.map_add_right_withDensity (volume : Measure E) _ Δ
  have h2 : (stdGaussian E).withDensity
        (fun y ↦ ENNReal.ofReal (Real.exp (⟪y, Δ⟫ - ‖Δ‖ ^ 2 / 2))) =
      volume.withDensity
        ((fun y ↦ ENNReal.ofReal (c * Real.exp (-‖y‖ ^ 2 / 2))) *
          fun y ↦ ENNReal.ofReal (Real.exp (⟪y, Δ⟫ - ‖Δ‖ ^ 2 / 2))) := by
    conv_lhs => rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    rw [← withDensity_mul (volume : Measure E) (by fun_prop) (by fun_prop)]
  rw [h1, h2]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg _)),
    mul_assoc, ← Real.exp_add]
  congr 3
  have hnorm : ‖y - Δ‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, Δ⟫ + ‖Δ‖ ^ 2 := norm_sub_sq_real y Δ
  linarith

/-- Unit-direction inner product pushforward of `stdGaussian E` equals `gaussianReal 0 1`. -/
private lemma map_inner_stdGaussian_eq_gaussianReal {u : E} (hu : ‖u‖ = 1) :
    (stdGaussian E).map (fun z : E ↦ ⟪z, u⟫) = gaussianReal 0 1 := by
  have hL : (fun z : E ↦ ⟪z, u⟫) = ⇑(innerSL ℝ u) := by
    ext z
    simpa [innerSL_apply_apply] using (real_inner_comm z u).symm
  rw [hL, IsGaussian.map_eq_gaussianReal (innerSL ℝ u), integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hu]
  simp

/-- For nonzero `Δ : E`, the `stdGaussian E` measure of the lower half-space
`{z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t}` equals `cdf (gaussianReal 0 1) t`. -/
theorem measureReal_stdGaussian_halfSpace_le {Δ : E} (hΔ : Δ ≠ 0) (t : ℝ) :
    (stdGaussian E).real {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} = cdf (gaussianReal 0 1) t := by
  have hn : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  let u : E := ‖Δ‖⁻¹ • Δ
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, hn.ne']
  have hset : {z : E | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} = (fun z : E ↦ ⟪z, u⟫) ⁻¹' Iic t := by
    ext z
    simp only [u, real_inner_smul_right, mem_ofPred_eq, mem_preimage, mem_Iic]
    rw [inv_mul_le_iff₀ hn]
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_eq_gaussianReal hu, ← cdf_eq_real]

/-- For nonzero `Δ : E`, the shifted Gaussian measure `(stdGaussian E).map (· + Δ)` of the lower
half-space `{z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t}` equals `cdf (gaussianReal 0 1) (t - ‖Δ‖)`. -/
theorem measureReal_stdGaussian_map_add_halfSpace_le {Δ : E} (hΔ : Δ ≠ 0) (t : ℝ) :
    ((stdGaussian E).map (· + Δ)).real {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} =
      cdf (gaussianReal 0 1) (t - ‖Δ‖) := by
  have hm : MeasurableSet {z : E | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [map_measureReal_apply (by fun_prop) hm]
  have hset : (· + Δ) ⁻¹' {z : E | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} =
      {z : E | ⟪z, Δ⟫ ≤ ‖Δ‖ * (t - ‖Δ‖)} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_stdGaussian_halfSpace_le hΔ]

/-- For nonzero `Δ : E`, the `stdGaussian E` measure of the upper half-space
`{z | ‖Δ‖ * s ≤ ⟪z, Δ⟫}` equals `cdf (gaussianReal 0 1) (-s)`. -/
theorem measureReal_stdGaussian_halfSpace_ge {Δ : E} (hΔ : Δ ≠ 0) (s : ℝ) :
    (stdGaussian E).real {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫} = cdf (gaussianReal 0 1) (-s) := by
  have hn : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ
  let u : E := -(‖Δ‖⁻¹ • Δ)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_neg, norm_smul, hn.ne']
  have hset : {z : E | ‖Δ‖ * s ≤ ⟪z, Δ⟫} = (fun z : E ↦ ⟪z, u⟫) ⁻¹' Iic (-s) := by
    ext z
    simp only [u, inner_neg_right, real_inner_smul_right, mem_ofPred_eq, mem_preimage, mem_Iic,
      neg_le_neg_iff]
    rw [le_inv_mul_iff₀ hn, mul_comm]
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_eq_gaussianReal hu, ← cdf_eq_real]

/-- For nonzero `Δ : E`, the shifted Gaussian measure `(stdGaussian E).map (· + Δ)` of the upper
half-space `{z | ‖Δ‖ * s ≤ ⟪z, Δ⟫}` equals `cdf (gaussianReal 0 1) (‖Δ‖ - s)`. -/
theorem measureReal_stdGaussian_map_add_halfSpace_ge {Δ : E} (hΔ : Δ ≠ 0) (s : ℝ) :
    ((stdGaussian E).map (· + Δ)).real {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫} =
      cdf (gaussianReal 0 1) (‖Δ‖ - s) := by
  have hm : MeasurableSet {z : E | ‖Δ‖ * s ≤ ⟪z, Δ⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [map_measureReal_apply (by fun_prop) hm]
  have hset : (· + Δ) ⁻¹' {z : E | ‖Δ‖ * s ≤ ⟪z, Δ⟫} =
      {z : E | ‖Δ‖ * (s - ‖Δ‖) ≤ ⟪z, Δ⟫} := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, inner_add_left, real_inner_self_eq_norm_sq]
    constructor <;> intro h <;> linarith
  rw [hset, measureReal_stdGaussian_halfSpace_ge hΔ, neg_sub]

/-- **Gaussian Half-Space Neyman–Pearson Lemma (Lower Bound)**: if `A` is measurable and has
standard Gaussian measure at least that of the lower half-space `H := {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t}`,
then under the shifted Gaussian `(stdGaussian E).map (· + Δ)`, `A` also has measure at least `H`. -/
theorem measureReal_stdGaussian_map_add_ge_halfSpace {A : Set E} (hA : MeasurableSet A)
    (Δ : E) (t : ℝ)
    (hHA : (stdGaussian E).real {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} ≤ (stdGaussian E).real A) :
    ((stdGaussian E).map (· + Δ)).real {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t} ≤
      ((stdGaussian E).map (· + Δ)).real A := by
  let H : Set E := {z | ⟪z, Δ⟫ ≤ ‖Δ‖ * t}
  have hH : MeasurableSet H := measurableSet_le (by fun_prop) measurable_const
  have hHA_enn : stdGaussian E H ≤ stdGaussian E A :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hHA
  refine ENNReal.toReal_mono (measure_ne_top ((stdGaussian E).map (· + Δ)) A) ?_
  rw [stdGaussian_map_add_eq_withDensity Δ]
  refine withDensity_le_of_le_on_compl hH hA hHA_enn
    (c := ENNReal.ofReal (Real.exp (‖Δ‖ * t - ‖Δ‖ ^ 2 / 2))) ?_ ?_
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hx.1 _))
  · intro x hx
    have hlt : ‖Δ‖ * t < ⟪x, Δ⟫ := not_le.mp hx.2
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hlt.le _))

/-- **Gaussian Half-Space Neyman–Pearson Lemma (Upper Bound)**: if `B` is measurable and has
standard Gaussian measure at most that of the upper half-space `H := {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫}`,
then under the shifted Gaussian `(stdGaussian E).map (· + Δ)`, `B` also has measure at most `H`. -/
theorem measureReal_stdGaussian_map_add_le_halfSpace {B : Set E} (hB : MeasurableSet B)
    (Δ : E) (s : ℝ)
    (hBH : (stdGaussian E).real B ≤ (stdGaussian E).real {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫}) :
    ((stdGaussian E).map (· + Δ)).real B ≤
      ((stdGaussian E).map (· + Δ)).real {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫} := by
  let H : Set E := {z | ‖Δ‖ * s ≤ ⟪z, Δ⟫}
  have hH : MeasurableSet H := measurableSet_le measurable_const (by fun_prop)
  have hBH_enn : stdGaussian E B ≤ stdGaussian E H :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hBH
  refine ENNReal.toReal_mono (measure_ne_top ((stdGaussian E).map (· + Δ)) H) ?_
  rw [stdGaussian_map_add_eq_withDensity Δ]
  refine withDensity_le_of_le_on_compl hB hH hBH_enn
    (c := ENNReal.ofReal (Real.exp (‖Δ‖ * s - ‖Δ‖ ^ 2 / 2))) ?_ ?_
  · intro x hx
    have hlt : ⟪x, Δ⟫ < ‖Δ‖ * s := not_le.mp hx.2
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hlt.le _))
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_right hx.1 _))

/-- **Shifted Class-Probability Lower Bound**: if `0 < σ`, `p ∈ (0, 1)`, `{y | f y = c}` is
measurable, and `p ≤ smoothClassProb f σ x c`, then for every `Δ : E`,
`Φ (Φ⁻¹(p) - ‖Δ‖ / σ) ≤ smoothClassProb f σ (x + Δ) c`. -/
theorem smoothClassProb_add_ge_cdf {𝒴 : Type*} {f : E → 𝒴} {c : 𝒴}
    (hf : MeasurableSet {y | f y = c}) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : E} (hp : p ≤ smoothClassProb f σ x c) (Δ : E) :
    cdf (gaussianReal 0 1) (gaussianQuantile p - ‖Δ‖ / σ) ≤ smoothClassProb f σ (x + Δ) c := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simpa [cdf_gaussianQuantile ⟨hp0, hp1⟩] using hp
  have hΔ' : σ⁻¹ • Δ ≠ 0 := smul_ne_zero (inv_ne_zero hσ.ne') hΔ
  have hnorm : ‖σ⁻¹ • Δ‖ = ‖Δ‖ / σ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), div_eq_inv_mul]
  have hfib : MeasurableSet {δ : E | f (x + σ • δ) = c} :=
    (by fun_prop : Continuous fun δ : E ↦ x + σ • δ).measurable hf
  have hHA : (stdGaussian E).real {z | ⟪z, σ⁻¹ • Δ⟫ ≤ ‖σ⁻¹ • Δ‖ * gaussianQuantile p} ≤
      (stdGaussian E).real {δ | f (x + σ • δ) = c} := by
    rw [measureReal_stdGaussian_halfSpace_le hΔ', cdf_gaussianQuantile ⟨hp0, hp1⟩,
      ← smoothClassProb_eq_stdGaussian_map hf σ x]
    exact hp
  have hnp := measureReal_stdGaussian_map_add_ge_halfSpace hfib (σ⁻¹ • Δ) (gaussianQuantile p) hHA
  rw [measureReal_stdGaussian_map_add_halfSpace_le hΔ', hnorm,
    ← smoothClassProb_add_eq_stdGaussian_map_add hf hσ.ne' x Δ] at hnp
  exact hnp

/-- **Shifted Class-Probability Upper Bound**: if `0 < σ`, `p ∈ (0, 1)`, `{y | f y = c}` is
measurable, and `smoothClassProb f σ x c ≤ p`, then for every `Δ : E`,
`smoothClassProb f σ (x + Δ) c ≤ Φ (Φ⁻¹(p) + ‖Δ‖ / σ)`. -/
theorem smoothClassProb_add_le_cdf {𝒴 : Type*} {f : E → 𝒴} {c : 𝒴}
    (hf : MeasurableSet {y | f y = c}) {σ : ℝ} (hσ : 0 < σ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : E} (hp : smoothClassProb f σ x c ≤ p) (Δ : E) :
    smoothClassProb f σ (x + Δ) c ≤ cdf (gaussianReal 0 1) (gaussianQuantile p + ‖Δ‖ / σ) := by
  by_cases hΔ : Δ = 0
  · subst hΔ
    simpa [cdf_gaussianQuantile ⟨hp0, hp1⟩] using hp
  have hΔ' : σ⁻¹ • Δ ≠ 0 := smul_ne_zero (inv_ne_zero hσ.ne') hΔ
  have hnorm : ‖σ⁻¹ • Δ‖ = ‖Δ‖ / σ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), div_eq_inv_mul]
  have hfib : MeasurableSet {δ : E | f (x + σ • δ) = c} :=
    (by fun_prop : Continuous fun δ : E ↦ x + σ • δ).measurable hf
  have hBH : (stdGaussian E).real {δ | f (x + σ • δ) = c} ≤
      (stdGaussian E).real {z | ‖σ⁻¹ • Δ‖ * (-gaussianQuantile p) ≤ ⟪z, σ⁻¹ • Δ⟫} := by
    rw [measureReal_stdGaussian_halfSpace_ge hΔ', neg_neg, cdf_gaussianQuantile ⟨hp0, hp1⟩,
      ← smoothClassProb_eq_stdGaussian_map hf σ x]
    exact hp
  have hnp :=
    measureReal_stdGaussian_map_add_le_halfSpace hfib (σ⁻¹ • Δ) (-gaussianQuantile p) hBH
  rw [measureReal_stdGaussian_map_add_halfSpace_ge hΔ', sub_neg_eq_add, hnorm, add_comm,
    ← smoothClassProb_add_eq_stdGaussian_map_add hf hσ.ne' x Δ] at hnp
  exact hnp

end NeymanPearson

/-! ### Cohen–Rosenfeld–Kolter (2019) Certified Radius Theorems -/

section CertifiedRadius

variable {E 𝒴 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Fintype 𝒴] [Nonempty 𝒴]

/-- **Multi-Class Certified $\ell_2$-Radius (Cohen–Rosenfeld–Kolter)**: if `0 < σ`,
`0 < p_B < p_A < 1`, all class fibers are measurable, `p_A ≤ smoothClassProb f σ x c_A`, and
`smoothClassProb f σ x c ≤ p_B` for every `c ≠ c_A`, then the smoothed classifier returns `c_A`
at `x + Δ` for every perturbation `Δ` with
`‖Δ‖ < (σ / 2) * (gaussianQuantile p_A - gaussianQuantile p_B)`. -/
theorem cohen_certifiedRadius {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c})
    {σ p_A p_B : ℝ} (hσ : 0 < σ) (hpB0 : 0 < p_B) (hpBA : p_B < p_A) (hpA1 : p_A < 1)
    {x : E} {c_A : 𝒴} (hA : p_A ≤ smoothClassProb f σ x c_A)
    (hB : ∀ c ≠ c_A, smoothClassProb f σ x c ≤ p_B) {Δ : E}
    (hΔ : ‖Δ‖ < (σ / 2) * (gaussianQuantile p_A - gaussianQuantile p_B)) :
    randomizedSmooth f σ (x + Δ) = c_A := by
  refine randomizedSmooth_eq_of_lt fun c hne ↦ ?_
  have hpA0 : 0 < p_A := hpB0.trans hpBA
  have hpB1 : p_B < 1 := hpBA.trans hpA1
  have hupper := smoothClassProb_add_le_cdf (hf c) hσ hpB0 hpB1 (hB c hne) Δ
  have hlower := smoothClassProb_add_ge_cdf (hf c_A) hσ hpA0 hpA1 hA Δ
  have hgap : gaussianQuantile p_B + ‖Δ‖ / σ < gaussianQuantile p_A - ‖Δ‖ / σ := by
    have hdiv : ‖Δ‖ / σ < (gaussianQuantile p_A - gaussianQuantile p_B) / 2 := by
      rw [div_lt_iff₀ hσ]
      linarith
    linarith
  exact hupper.trans_lt
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hgap).trans_le hlower)

/-- **Binary / Majority Certified $\ell_2$-Radius (Cohen–Rosenfeld–Kolter)**: if `0 < σ`,
`1 / 2 < p_A < 1`, all class fibers are measurable, and `p_A ≤ smoothClassProb f σ x c_A`, then
`randomizedSmooth f σ (x + Δ) = c_A` for every `Δ` with `‖Δ‖ < σ * gaussianQuantile p_A`. -/
theorem cohen_certifiedRadius_binary {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c})
    {σ p_A : ℝ} (hσ : 0 < σ) (hpA0 : 1 / 2 < p_A) (hpA1 : p_A < 1) {x : E} {c_A : 𝒴}
    (hA : p_A ≤ smoothClassProb f σ x c_A) {Δ : E}
    (hΔ : ‖Δ‖ < σ * gaussianQuantile p_A) :
    randomizedSmooth f σ (x + Δ) = c_A := by
  refine randomizedSmooth_eq_of_gt_half hf ?_
  have hp0 : 0 < p_A := by linarith
  have hpos : 0 < gaussianQuantile p_A - ‖Δ‖ / σ := by
    have hdiv : ‖Δ‖ / σ < gaussianQuantile p_A := (div_lt_iff₀ hσ).mpr (by linarith)
    linarith
  have hcdf_half : 1 / 2 < cdf (gaussianReal 0 1) (gaussianQuantile p_A - ‖Δ‖ / σ) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hpos
  exact hcdf_half.trans_le (smoothClassProb_add_ge_cdf (hf c_A) hσ hp0 hpA1 hA Δ)

/-- **Certainty Certified Radius**: if `0 < σ`, all class fibers are measurable, and
`smoothClassProb f σ x c_A = 1`, then `randomizedSmooth f σ (x + Δ) = c_A` for every `Δ : E`. -/
theorem cohen_certifiedRadius_of_eq_one {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c})
    {σ : ℝ} (hσ : 0 < σ) {x : E} {c_A : 𝒴} (hA : smoothClassProb f σ x c_A = 1) (Δ : E) :
    randomizedSmooth f σ (x + Δ) = c_A := by
  let r : ℝ := ‖Δ‖ / σ + 1
  have hr : 0 < r := by positivity
  let p_A : ℝ := cdf (gaussianReal 0 1) r
  have hpA0 : 1 / 2 < p_A := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hr
  have hpA1 : p_A < 1 := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero r
  have hΔ : ‖Δ‖ < σ * gaussianQuantile p_A := by
    rw [gaussianQuantile_cdf]
    calc
      ‖Δ‖ < ‖Δ‖ + σ := lt_add_of_pos_right ‖Δ‖ hσ
      _ = σ * (‖Δ‖ / σ + 1) := by field_simp [hσ.ne']
  exact cohen_certifiedRadius_binary hf hσ hpA0 hpA1 (hA ▸ hpA1.le) hΔ

end CertifiedRadius

/-! ### Clopper–Pearson Finite-Sample Monte Carlo Certification Soundness -/

section MonteCarloSoundness

variable {E 𝒴 Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}

/-- Auxiliary Bernoulli-sum binomial law for i.i.d. standard Gaussian hit indicators. -/
private lemma hasLaw_hitCount_binomial [DecidableEq 𝒴] {f : E → 𝒴} {c_A : 𝒴}
    (hf : MeasurableSet {y | f y = c_A}) (σ : ℝ) (x : E) {n₁ : ℕ} {Z : Fin n₁ → Ω → E}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian E) P) (hindep : iIndepFun Z P) :
    let p : unitInterval := ⟨smoothClassProb f σ x c_A, smoothClassProb_mem_Icc f σ x c_A⟩
    HasLaw (fun ω ↦ ∑ i : Fin n₁, if f (x + σ • Z i ω) = c_A then (1 : ℕ) else 0)
      Bin(n₁, p) P := by
  intro p
  let g : E → ℕ := fun δ ↦ if f (x + σ • δ) = c_A then 1 else 0
  have hfib : MeasurableSet {δ : E | f (x + σ • δ) = c_A} :=
    (by fun_prop : Continuous fun δ : E ↦ x + σ • δ).measurable hf
  have hg_meas : Measurable g := Measurable.ite hfib measurable_const measurable_const
  have hg_law (i : Fin n₁) : HasLaw (fun ω ↦ g (Z i ω)) Ber((1 : ℕ), 0, p) P := by
    have hmap : HasLaw g ((stdGaussian E).map g) (stdGaussian E) :=
      ⟨hg_meas.aemeasurable, rfl⟩
    have hcomp : HasLaw (fun ω ↦ g (Z i ω)) ((stdGaussian E).map g) P := hmap.comp (hZ i)
    have hEq : (stdGaussian E).map g = Ber((1 : ℕ), 0, p) := by
      refine Measure.ext_of_singleton fun k ↦ ?_
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change ((stdGaussian E).map g).real {k} = Ber((1 : ℕ), 0, p).real {k}
      rw [map_measureReal_apply hg_meas (measurableSet_singleton k)]
      by_cases hk1 : k = 1
      · subst hk1
        have hpre : g ⁻¹' {1} = {δ : E | f (x + σ • δ) = c_A} := by
          ext δ
          simp [g]
        rw [hpre, bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl
          (by simp), ← smoothClassProb_eq_stdGaussian_map hf σ x]
      · by_cases hk0 : k = 0
        · subst hk0
          have hpre : g ⁻¹' {0} = {δ : E | f (x + σ • δ) = c_A}ᶜ := by
            ext δ
            simp [g]
          rw [hpre, bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton 0)
            (by simp [eq_comm]) rfl, measureReal_compl hfib, probReal_univ,
            ← smoothClassProb_eq_stdGaussian_map hf σ x]
        · have hpre : g ⁻¹' {k} = ∅ := by
            ext δ
            simp only [g, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
            split_ifs <;> simp [hk1, hk0, eq_comm]
          rw [hpre, measureReal_empty,
            bernoulliMeasure_real_apply_of_notMem_of_notMem p (measurableSet_singleton k)
              (by simpa [eq_comm] using hk1) (by simpa [eq_comm] using hk0)]
    rwa [hEq] at hcomp
  have hg_indep : iIndepFun (fun i ω ↦ g (Z i ω)) P :=
    hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  simpa [g, Fintype.card_fin] using
    TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hg_indep hg_law

/-- **Finite-Sample Clopper–Pearson Lower Coverage for Smoothed Class Probability**: given `n₁`
i.i.d. standard Gaussian samples `Z i ~ stdGaussian E` under `P` and `α ∈ (0, 1)`, the
Clopper–Pearson lower bound computed from the hit count
`K ω := ∑ i, if f (x + σ • Z i ω) = c_A then 1 else 0` lower-bounds `smoothClassProb f σ x c_A`
with `P`-probability at least `1 - α`. -/
theorem smoothClassProb_clopperPearsonLower_coverage [DecidableEq 𝒴] {f : E → 𝒴} {c_A : 𝒴}
    (hf : MeasurableSet {y | f y = c_A}) (σ : ℝ) (x : E) (n₁ : ℕ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) {Z : Fin n₁ → Ω → E}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian E) P) (hindep : iIndepFun Z P) :
    let K : Ω → ℕ := fun ω ↦ ∑ i, if f (x + σ • Z i ω) = c_A then (1 : ℕ) else 0
    1 - α ≤ P.real {ω | clopperPearsonLower (K ω) n₁ α ≤ smoothClassProb f σ x c_A} := by
  intro K
  let p : unitInterval := ⟨smoothClassProb f σ x c_A, smoothClassProb_mem_Icc f σ x c_A⟩
  have hK : HasLaw K Bin(n₁, p) P := hasLaw_hitCount_binomial hf σ x hZ hindep
  have hset : {ω | clopperPearsonLower (K ω) n₁ α ≤ smoothClassProb f σ x c_A} =
      K ⁻¹' {k : ℕ | clopperPearsonLower k n₁ α ≤ (p : ℝ)} := rfl
  rw [hset, ← map_measureReal_apply_of_aemeasurable hK.aemeasurable .of_discrete, hK.map_eq]
  exact clopperPearsonLower_coverage n₁ p hα

/-- **Finite-Sample Clopper–Pearson Randomized Smoothing Soundness**: given `0 < σ`, measurable
class fibers, `α ∈ (0, 1)`, and `n₁` i.i.d. standard Gaussian samples `Z : Fin n₁ → Ω → E`, with
`P`-probability at least `1 - α` over the Monte Carlo draw `ω`, whenever the Clopper–Pearson lower
bound `p̲ := clopperPearsonLower (K ω) n₁ α` satisfies `1 / 2 < p̲ < 1`, the smoothed classifier
`randomizedSmooth f σ (x + Δ)` certifies `c_A` for all perturbations `Δ` with
`‖Δ‖ < σ * gaussianQuantile p̲`. -/
theorem cohen_certifiedRadius_clopperPearson [Fintype 𝒴] [Nonempty 𝒴] [DecidableEq 𝒴]
    {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c}) {σ : ℝ} (hσ : 0 < σ) (x : E) (c_A : 𝒴)
    (n₁ : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {Z : Fin n₁ → Ω → E}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian E) P) (hindep : iIndepFun Z P) :
    let K : Ω → ℕ := fun ω ↦ ∑ i, if f (x + σ • Z i ω) = c_A then (1 : ℕ) else 0
    1 - α ≤ P.real {ω |
      1 / 2 < clopperPearsonLower (K ω) n₁ α →
      clopperPearsonLower (K ω) n₁ α < 1 →
      ∀ Δ : E, ‖Δ‖ < σ * gaussianQuantile (clopperPearsonLower (K ω) n₁ α) →
        randomizedSmooth f σ (x + Δ) = c_A} := by
  intro K
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcov := smoothClassProb_clopperPearsonLower_coverage (hf c_A) σ x n₁ hα hZ hindep
  let S : Set Ω := {ω | clopperPearsonLower (K ω) n₁ α ≤ smoothClassProb f σ x c_A}
  let T : Set Ω := {ω |
    1 / 2 < clopperPearsonLower (K ω) n₁ α →
    clopperPearsonLower (K ω) n₁ α < 1 →
    ∀ Δ : E, ‖Δ‖ < σ * gaussianQuantile (clopperPearsonLower (K ω) n₁ α) →
      randomizedSmooth f σ (x + Δ) = c_A}
  have hST : S ⊆ T := by
    intro ω hω hp0 hp1 Δ hΔ
    exact cohen_certifiedRadius_binary hf hσ hp0 hp1 hω hΔ
  exact hcov.trans (measureReal_mono hST)

/-- Variant of `cohen_certifiedRadius_clopperPearson` discharging the automatic upper bound
`clopperPearsonLower (K ω) n₁ α < 1` from `K ω ≤ n₁` and `α ∈ (0, 1)`. -/
theorem cohen_certifiedRadius_clopperPearson_of_gt_half [Fintype 𝒴] [Nonempty 𝒴] [DecidableEq 𝒴]
    {f : E → 𝒴} (hf : ∀ c, MeasurableSet {y | f y = c}) {σ : ℝ} (hσ : 0 < σ) (x : E) (c_A : 𝒴)
    (n₁ : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {Z : Fin n₁ → Ω → E}
    (hZ : ∀ i, HasLaw (Z i) (stdGaussian E) P) (hindep : iIndepFun Z P) :
    let K : Ω → ℕ := fun ω ↦ ∑ i, if f (x + σ • Z i ω) = c_A then (1 : ℕ) else 0
    1 - α ≤ P.real {ω |
      1 / 2 < clopperPearsonLower (K ω) n₁ α →
      ∀ Δ : E, ‖Δ‖ < σ * gaussianQuantile (clopperPearsonLower (K ω) n₁ α) →
        randomizedSmooth f σ (x + Δ) = c_A} := by
  intro K
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmain := cohen_certifiedRadius_clopperPearson hf hσ x c_A n₁ hα hZ hindep
  refine hmain.trans (measureReal_mono fun ω hω hp0 Δ hΔ ↦ hω hp0 ?_ Δ hΔ)
  change clopperPearsonLower (K ω) n₁ α < 1
  rcases Nat.eq_zero_or_pos (K ω) with hk0 | hkpos
  · rw [hk0, clopperPearsonLower_zero]
    exact zero_lt_one
  · have hK_le : K ω ≤ n₁ := by
      calc
        K ω ≤ ∑ _i : Fin n₁, 1 := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> omega
        _ = n₁ := by simp
    exact (clopperPearsonLower_mem_Ioo hkpos hK_le hα).2

end MonteCarloSoundness

/-! ### Nontrivial concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma measurableSet_halfSpace_fin2 (c : Fin 2) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin 2) | (if 0 ≤ y 0 then (1 : Fin 2) else 0) = c} := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  fin_cases c <;> dsimp
  · have heq : {y : EuclideanSpace ℝ (Fin 2) | (if 0 ≤ y 0 then (1 : Fin 2) else 0) = 0} =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' Iio 0 := by
      ext y
      simp [ite_eq_right_iff]
    rw [heq]
    exact measurableSet_Iio.preimage hcont.measurable
  · have heq : {y : EuclideanSpace ℝ (Fin 2) | (if 0 ≤ y 0 then (1 : Fin 2) else 0) = 1} =
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ⁻¹' Ici 0 := by
      ext y
      simp
    rw [heq]
    exact measurableSet_Ici.preimage hcont.measurable

/-- Exact smoothed probability of class `1` for the planar half-space classifier
`fun y ↦ if 0 ≤ y 0 then 1 else 0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem smoothClassProb_halfSpace_fin2_one {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun y ↦ if 0 ≤ y 0 then 1 else 0
    smoothClassProb f σ x 1 = cdf (gaussianReal 0 1) (x 0 / σ) := by
  intro f
  let u : EuclideanSpace ℝ (Fin 2) := -(EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hu : ‖u‖ = 1 := by
    simp [u, norm_neg]
  have hpre : {δ : EuclideanSpace ℝ (Fin 2) | f (x + σ • δ) = 1} =
      (fun δ : EuclideanSpace ℝ (Fin 2) ↦ ⟪δ, u⟫) ⁻¹' Iic (x 0 / σ) := by
    ext δ
    have hinner : ⟪δ, u⟫ = -(δ 0) := by
      simp [u, inner_neg_right, EuclideanSpace.inner_single_right]
    simp only [f, mem_ofPred_eq, mem_preimage, mem_Iic, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hinner]
    constructor
    · intro h
      have h0 : 0 ≤ x 0 + σ * δ 0 := by
        by_contra hlt
        simp [hlt] at h
      rw [neg_le, ← neg_div, div_le_iff₀' hσ]
      linarith
    · intro h
      have h0 : 0 ≤ x 0 + σ * δ 0 := by
        have hneg : -(x 0 / σ) ≤ δ 0 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hneg hσ.le
        rw [mul_neg, mul_div_cancel₀ _ hσ.ne'] at hmul
        linarith
      simp [h0]
  rw [smoothClassProb_eq_stdGaussian_map (measurableSet_halfSpace_fin2 1) σ x, hpre,
    ← map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_inner_stdGaussian_eq_gaussianReal hu, ← cdf_eq_real]

/-- Exact smoothed probability of class `0` for the planar half-space classifier
`fun y ↦ if 0 ≤ y 0 then 1 else 0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem smoothClassProb_halfSpace_fin2_zero {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun y ↦ if 0 ≤ y 0 then 1 else 0
    smoothClassProb f σ x 0 = cdf (gaussianReal 0 1) (-(x 0 / σ)) := by
  intro f
  have hsum := sum_smoothClassProb_eq_one measurableSet_halfSpace_fin2 σ x
  rw [Fin.sum_univ_two] at hsum
  have h1 := smoothClassProb_halfSpace_fin2_one hσ x
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  linarith

/-- Concrete certification witness in `EuclideanSpace ℝ (Fin 2)` at `σ = 1` and
`x = EuclideanSpace.basisFun (Fin 2) ℝ 0`: the smoothed classifier achieves positive certified
radius `1 * gaussianQuantile p_A = 1`, and predicts class `1` on the entire unit open ball
`‖Δ‖ < 1`. -/
theorem randomizedSmooth_halfSpace_fin2_certified :
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun y ↦ if 0 ≤ y 0 then 1 else 0
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let p_A : ℝ := smoothClassProb f 1 x 1
    p_A = cdf (gaussianReal 0 1) 1 ∧
      1 * gaussianQuantile p_A = 1 ∧
      0 < 1 * gaussianQuantile p_A ∧
      ∀ Δ : EuclideanSpace ℝ (Fin 2), ‖Δ‖ < 1 → randomizedSmooth f 1 (x + Δ) = 1 := by
  intro f x p_A
  have hx0 : x 0 = 1 := by simp [x]
  have hpA : p_A = cdf (gaussianReal 0 1) 1 := by
    dsimp [p_A]
    rw [smoothClassProb_halfSpace_fin2_one one_pos x, hx0, div_one]
  have hrad : 1 * gaussianQuantile p_A = 1 := by
    rw [one_mul, hpA, gaussianQuantile_cdf]
  refine ⟨hpA, hrad, by linarith, fun Δ hΔ ↦ ?_⟩
  have hpA0 : 1 / 2 < p_A := by
    rw [hpA, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero one_pos
  have hpA1 : p_A < 1 := by
    rw [hpA]
    exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 1
  exact cohen_certifiedRadius_binary measurableSet_halfSpace_fin2 one_pos hpA0 hpA1 le_rfl
    (by simpa [hrad] using hΔ)

/-- Exact sharpness witness in `EuclideanSpace ℝ (Fin 2)`: beyond the certified radius `1`, for
every `r > 1` the perturbation `Δ = -(r • e₀)` satisfies `‖Δ‖ = r > 1` and flips the smoothed
prediction from `1` to `0`. -/
theorem randomizedSmooth_halfSpace_fin2_sharpness {r : ℝ} (hr : 1 < r) :
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 := fun y ↦ if 0 ≤ y 0 then 1 else 0
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let Δ : EuclideanSpace ℝ (Fin 2) := -(r • EuclideanSpace.basisFun (Fin 2) ℝ 0)
    ‖Δ‖ = r ∧ 1 * gaussianQuantile (smoothClassProb f 1 x 1) < ‖Δ‖ ∧
      randomizedSmooth f 1 (x + Δ) = 0 := by
  intro f x Δ
  have hnorm : ‖Δ‖ = r := by
    simp [Δ, norm_neg, norm_smul, abs_of_pos (zero_lt_one.trans hr)]
  have hrad : 1 * gaussianQuantile (smoothClassProb f 1 x 1) = 1 :=
    (randomizedSmooth_halfSpace_fin2_certified).2.1
  have hflip : randomizedSmooth f 1 (x + Δ) = 0 := by
    refine randomizedSmooth_eq_of_gt_half measurableSet_halfSpace_fin2 ?_
    have hcoord : (x + Δ) 0 = 1 - r := by
      simp [x, Δ, sub_eq_add_neg]
    rw [smoothClassProb_halfSpace_fin2_zero one_pos (x + Δ), hcoord, div_one, neg_sub,
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (sub_pos.mpr hr)
  exact ⟨hnorm, by linarith, hflip⟩

end Witnesses

end PaperLib.Statistics

module

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.GaussianProcess.Calibration

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Multivariate Isotonic Limit Gaussian Processes and Product-Min-Sum Kernels

This module develops invariance, scaling, $L^2$-indicator positive semidefiniteness, and two-sided
Brownian representation infrastructure for multivariate isotonic limit Gaussian processes:

1. **Centered Gaussian Process Linear Pullback and Symmetry**:
   Pushforward identity `ProbabilityTheory.map_smul_comp_gaussianProcessLaw` (and centered case
   `ProbabilityTheory.map_smul_comp_gaussianProcessLaw_zero`) along coordinate reindexing and
   scalar multiplication, yielding sign-flip invariance
   (`ProbabilityTheory.map_neg_gaussianProcessLaw_zero`) and kernel-preserving reindexing invariance
   (`ProbabilityTheory.map_comp_gaussianProcessLaw_zero`).
2. **Product-Min-Sum Kernels via $L^2$ Box Indicators**:
   * `ProbabilityTheory.tildeMinSumProdKernel`: the full $d$-dimensional product-min-sum kernel
     `∏ k, (min (p.1 k) (q.1 k) + min (p.2 k) (q.2 k))`, proved positive semidefinite
     (`ProbabilityTheory.isCovarianceKernel_tildeMinSumProdKernel`) as the Gram kernel of $L^2$ box
     indicators `[-p.1, p.2]`, realizing the canonical process law
     `ProbabilityTheory.tildeIsotonicGPLaw`, together with coordinatewise scaling self-similarity
     and swap / negated-swap symmetries.
   * `ProbabilityTheory.minSumProdSliceKernel`: the $s$-active product-min-sum kernel coupled with a
     finite slice measure `ν` on $[0, 1]^{d-s}$ via `ProbabilityTheory.sliceRect` and
     `ProbabilityTheory.sliceMass`, proved positive semidefinite for every finite measure `ν` via a
     product $L^2$ indicator embedding
     (`ProbabilityTheory.isCovarianceKernel_minSumProdSliceKernel`), with active-coordinate scaling
     and specialization at `s = d` to a scaled full kernel.
3. **Univariate Two-Sided Brownian Representation**:
   Realization of `ProbabilityTheory.tildeIsotonicGPLaw 1` as the law of
   `(w₁, w₂) ↦ fun p ↦ w₁ (p.2 0) ± w₂ (p.1 0)` under the product of two independent copies of
   `ProbabilityTheory.BrownianReal.canonicalLaw` (`ProbabilityTheory.twoSidedBrownianLaw`).

## Main declarations

* `ProbabilityTheory.isCovarianceKernel_smul_comp`,
  `ProbabilityTheory.map_smul_comp_gaussianProcessLaw`,
  `ProbabilityTheory.map_smul_comp_gaussianProcessLaw_zero`,
  `ProbabilityTheory.map_neg_gaussianProcessLaw_zero`,
  `ProbabilityTheory.map_comp_gaussianProcessLaw_zero`.
* `ProbabilityTheory.tildeMinSumProdKernel`, `ProbabilityTheory.tildeMinSumProdKernel_def`,
  `ProbabilityTheory.tildeMinSumProdKernel_apply`,
  `ProbabilityTheory.isCovarianceKernel_tildeMinSumProdKernel`,
  `ProbabilityTheory.tildeIsotonicGPLaw`, `ProbabilityTheory.tildeIsotonicGPLaw_def`,
  `ProbabilityTheory.tildeIsotonicGPLaw_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureTildeIsotonicGPLaw`,
  `ProbabilityTheory.isMeanCovGaussianProcess_tildeIsotonicGPLaw`,
  `ProbabilityTheory.tildeMinSumProdKernel_scale`,
  `ProbabilityTheory.map_scale_tildeIsotonicGPLaw`,
  `ProbabilityTheory.tildeMinSumProdKernel_swap`,
  `ProbabilityTheory.map_swap_tildeIsotonicGPLaw`,
  `ProbabilityTheory.map_neg_swap_tildeIsotonicGPLaw`.
* `ProbabilityTheory.sliceRect`, `ProbabilityTheory.sliceRect_def`,
  `ProbabilityTheory.sliceRect_apply`, `ProbabilityTheory.measurableSet_sliceRect`,
  `ProbabilityTheory.sliceRect_inter`, `ProbabilityTheory.sliceRect_eq_univ_of_le`,
  `ProbabilityTheory.sliceMass`, `ProbabilityTheory.sliceMass_def`,
  `ProbabilityTheory.sliceMass_apply`, `ProbabilityTheory.sliceMass_nonneg`,
  `ProbabilityTheory.minSumProdSliceKernel`, `ProbabilityTheory.minSumProdSliceKernel_def`,
  `ProbabilityTheory.minSumProdSliceKernel_apply`,
  `ProbabilityTheory.isCovarianceKernel_minSumProdSliceKernel`,
  `ProbabilityTheory.minSumProdSliceGPLaw`, `ProbabilityTheory.minSumProdSliceGPLaw_def`,
  `ProbabilityTheory.minSumProdSliceGPLaw_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureMinSumProdSliceGPLaw`,
  `ProbabilityTheory.isMeanCovGaussianProcess_minSumProdSliceGPLaw`,
  `ProbabilityTheory.minSumProdSliceKernel_scale`,
  `ProbabilityTheory.map_scale_minSumProdSliceGPLaw`,
  `ProbabilityTheory.minSumProdSliceKernel_self_measure`,
  `ProbabilityTheory.minSumProdSliceGPLaw_self_measure`,
  `ProbabilityTheory.minSumProdSliceKernel_self`,
  `ProbabilityTheory.minSumProdSliceGPLaw_self`.
* `ProbabilityTheory.twoSidedBrownianLaw`, `ProbabilityTheory.twoSidedBrownianLaw_def`,
  `ProbabilityTheory.twoSidedBrownianLaw_apply`,
  `ProbabilityTheory.instIsProbabilityMeasureTwoSidedBrownianLaw`,
  `ProbabilityTheory.map_twoSidedBrownianLaw_add`,
  `ProbabilityTheory.map_twoSidedBrownianLaw_sub`.
-/

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. General centered Gaussian process linear pullback and symmetry -/

section CenteredGPScaling

variable {T S : Type*}

/-- Pulling back a covariance kernel along `φ : S → T` and scaling by `c ^ 2` produces a
covariance kernel on `S`. -/
theorem isCovarianceKernel_smul_comp {K : T → T → ℝ} (hK : IsCovarianceKernel K) (c : ℝ)
    (φ : S → T) : IsCovarianceKernel (fun s₁ s₂ ↦ c ^ 2 * K (φ s₁) (φ s₂)) :=
  (hK.comp φ).smul (sq_nonneg c)

/-- Pushing `gaussianProcessLaw m K hK` forward along `(ω, s) ↦ c * ω (φ s)` yields
`gaussianProcessLaw m' K' hK'` whenever `m' s = c * m (φ s)` and
`K' s₁ s₂ = c ^ 2 * K (φ s₁) (φ s₂)`. -/
theorem map_smul_comp_gaussianProcessLaw {m : T → ℝ} {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (c : ℝ) (φ : S → T) {m' : S → ℝ} (hm'_eq : ∀ s, m' s = c * m (φ s)) {K' : S → S → ℝ}
    (hK'_eq : ∀ s₁ s₂, K' s₁ s₂ = c ^ 2 * K (φ s₁) (φ s₂)) (hK' : IsCovarianceKernel K') :
    (gaussianProcessLaw m K hK).map (fun ω s ↦ c * ω (φ s)) = gaussianProcessLaw m' K' hK' := by
  classical
  let P := gaussianProcessLaw m K hK
  let X : S → (T → ℝ) → ℝ := fun s ω ↦ c * ω (φ s)
  have hX_meas : ∀ s, Measurable (X s) :=
    fun s ↦ measurable_const.mul (measurable_pi_apply (φ s))
  have hX_gp : IsGaussianProcess X P := by
    refine ⟨fun I ↦ ?_⟩
    let J : Finset T := I.image φ
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      { toFun x i := c * x ⟨φ i.1, Finset.mem_image_of_mem φ i.2⟩
        map_add' x y := by ext i; simp [mul_add]
        map_smul' r x := by ext i; simp [mul_left_comm]
        cont := continuous_pi fun i ↦ continuous_const.mul (continuous_apply _) }
    have hcomp : (fun ω ↦ I.restrict (X · ω)) = L ∘ J.restrict := by
      ext ω i
      rfl
    rw [hcomp]
    exact (hasLaw_restrict_gaussianProcessLaw m K hK J).hasGaussianLaw.map L
  have hm : ∀ s, ∫ ω, X s ω ∂P = m' s := fun s ↦ by
    dsimp only [X, P]
    rw [integral_const_mul, integral_eval_gaussianProcessLaw, hm'_eq s]
  have hcov : ∀ s₁ s₂, cov[X s₁, X s₂; P] = K' s₁ s₂ := fun s₁ s₂ ↦ by
    dsimp only [X, P]
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eval_gaussianProcessLaw,
      hK'_eq s₁ s₂]
    ring
  obtain ⟨hK'_ex, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp hm hcov
  simpa only [Subsingleton.elim hK'_ex hK'] using hmap

/-- Centered-process specialization of `map_smul_comp_gaussianProcessLaw`: pushing
`gaussianProcessLaw 0 K hK` forward along `(ω, s) ↦ c * ω (φ s)` yields
`gaussianProcessLaw 0 K' hK'` whenever `K' s₁ s₂ = c ^ 2 * K (φ s₁) (φ s₂)`. -/
theorem map_smul_comp_gaussianProcessLaw_zero {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    (c : ℝ) (φ : S → T) {K' : S → S → ℝ}
    (hK'_eq : ∀ s₁ s₂, K' s₁ s₂ = c ^ 2 * K (φ s₁) (φ s₂)) (hK' : IsCovarianceKernel K') :
    (gaussianProcessLaw 0 K hK).map (fun ω s ↦ c * ω (φ s)) = gaussianProcessLaw 0 K' hK' :=
  map_smul_comp_gaussianProcessLaw hK c φ (fun _ ↦ by simp) hK'_eq hK'

/-- Sign-flip invariance of centered Gaussian processes: `ω ↦ -ω` preserves
`gaussianProcessLaw 0 K hK`. -/
theorem map_neg_gaussianProcessLaw_zero {K : T → T → ℝ} (hK : IsCovarianceKernel K) :
    (gaussianProcessLaw 0 K hK).map (fun ω t ↦ -ω t) = gaussianProcessLaw 0 K hK := by
  simpa using map_smul_comp_gaussianProcessLaw_zero hK (-1) id
    (fun s₁ s₂ ↦ by simp) hK

/-- Kernel-preserving reindexing invariance of centered Gaussian processes: if
`∀ s₁ s₂, K (φ s₁) (φ s₂) = K s₁ s₂`, then `ω ↦ ω ∘ φ` preserves `gaussianProcessLaw 0 K hK`. -/
theorem map_comp_gaussianProcessLaw_zero {K : T → T → ℝ} (hK : IsCovarianceKernel K)
    {φ : T → T} (hφ : ∀ s₁ s₂, K (φ s₁) (φ s₂) = K s₁ s₂) :
    (gaussianProcessLaw 0 K hK).map (fun ω s ↦ ω (φ s)) = gaussianProcessLaw 0 K hK := by
  simpa using map_smul_comp_gaussianProcessLaw_zero hK 1 φ
    (fun s₁ s₂ ↦ by simp [hφ s₁ s₂]) hK

end CenteredGPScaling

/-! ### 2. Product-min-sum kernels via $L^2$ box indicators -/

section MinSumProdKernels

private lemma measurableSet_box (d : ℕ) (p : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    MeasurableSet (Set.univ.pi fun k : Fin d ↦ Set.Icc (-(p.1 k : ℝ)) (p.2 k : ℝ)) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma volume_box_eq (d : ℕ) (a b : Fin d → ℝ≥0) :
    (volume : Measure (Fin d → ℝ)) (Set.univ.pi fun k : Fin d ↦ Set.Icc (-(a k : ℝ)) (b k : ℝ)) =
      ∏ k : Fin d, ENNReal.ofReal ((a k : ℝ) + (b k : ℝ)) := by
  rw [volume_pi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Real.volume_Icc, sub_neg_eq_add, add_comm]

private lemma volume_box_ne_top (d : ℕ) (p : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    (volume : Measure (Fin d → ℝ))
      (Set.univ.pi fun k : Fin d ↦ Set.Icc (-(p.1 k : ℝ)) (p.2 k : ℝ)) ≠ ∞ := by
  rw [volume_box_eq]
  exact ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)

private lemma box_inter_box (d : ℕ) (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    (Set.univ.pi fun k : Fin d ↦ Set.Icc (-(p.1 k : ℝ)) (p.2 k : ℝ)) ∩
        (Set.univ.pi fun k : Fin d ↦ Set.Icc (-(q.1 k : ℝ)) (q.2 k : ℝ)) =
      Set.univ.pi fun k : Fin d ↦
        Set.Icc (-(min (p.1 k) (q.1 k) : ℝ)) (min (p.2 k) (q.2 k) : ℝ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]
  constructor
  · intro ⟨h₁, h₂⟩ k
    refine ⟨?_, le_min (h₁ k).2 (h₂ k).2⟩
    rcases min_choice (p.1 k : ℝ) (q.1 k : ℝ) with hmin | hmin <;> rw [hmin]
    · exact (h₁ k).1
    · exact (h₂ k).1
  · intro h
    refine ⟨fun k ↦ ⟨le_trans (neg_le_neg (min_le_left _ _)) (h k).1, ?_⟩,
        fun k ↦ ⟨le_trans (neg_le_neg (min_le_right _ _)) (h k).1, ?_⟩⟩
    · exact le_trans (h k).2 (min_le_left _ _)
    · exact le_trans (h k).2 (min_le_right _ _)

/-- The $d$-dimensional product-min-sum covariance kernel on `(Fin d → ℝ≥0) × (Fin d → ℝ≥0)`,
defined by `∏ k, (min (p.1 k) (q.1 k) + min (p.2 k) (q.2 k))`. -/
noncomputable def tildeMinSumProdKernel (d : ℕ)
    (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) : ℝ :=
  ∏ k : Fin d, (min (p.1 k : ℝ) (q.1 k : ℝ) + min (p.2 k : ℝ) (q.2 k : ℝ))

/-- Definitional expansion of `ProbabilityTheory.tildeMinSumProdKernel`. -/
theorem tildeMinSumProdKernel_def (d : ℕ) :
    tildeMinSumProdKernel d =
      fun p q ↦ ∏ k : Fin d, (min (p.1 k : ℝ) (q.1 k : ℝ) + min (p.2 k : ℝ) (q.2 k : ℝ)) := by
  rfl

/-- Evaluation of `ProbabilityTheory.tildeMinSumProdKernel`. -/
@[simp, grind =]
theorem tildeMinSumProdKernel_apply (d : ℕ) (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    tildeMinSumProdKernel d p q =
      ∏ k : Fin d, (min (p.1 k : ℝ) (q.1 k : ℝ) + min (p.2 k : ℝ) (q.2 k : ℝ)) := by
  rfl

/-- Positive semidefiniteness of `tildeMinSumProdKernel d`, proved by embedding each pair `(u, v)`
as the $L^2(\mathbb{R}^d)$ indicator of the box `∏ k, [-u k, v k]`. -/
theorem isCovarianceKernel_tildeMinSumProdKernel (d : ℕ) :
    IsCovarianceKernel (tildeMinSumProdKernel d) := by
  let φ : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → Lp ℝ 2 (volume : Measure (Fin d → ℝ)) := fun p ↦
    indicatorConstLp 2 (measurableSet_box d p) (volume_box_ne_top d p) (1 : ℝ)
  have hinner : tildeMinSumProdKernel d = fun p q ↦ ⟪φ p, φ q⟫ := by
    ext p q
    rw [tildeMinSumProdKernel_apply,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (measurableSet_box d p) (measurableSet_box d q)
        (volume_box_ne_top d p) (volume_box_ne_top d q),
      box_inter_box]
    simp_rw [← NNReal.coe_min]
    rw [Measure.real, volume_box_eq, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [ENNReal.toReal_ofReal (by positivity), NNReal.coe_min, NNReal.coe_min]
  exact hinner ▸ isCovarianceKernel_inner φ

/-- Canonical centered Gaussian process law on `(Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ` with
covariance kernel `tildeMinSumProdKernel d`. -/
noncomputable def tildeIsotonicGPLaw (d : ℕ) :
    Measure ((Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ) :=
  gaussianProcessLaw 0 (tildeMinSumProdKernel d) (isCovarianceKernel_tildeMinSumProdKernel d)

/-- Definitional expansion of `ProbabilityTheory.tildeIsotonicGPLaw`. -/
theorem tildeIsotonicGPLaw_def :
    tildeIsotonicGPLaw = fun d ↦
      gaussianProcessLaw 0 (tildeMinSumProdKernel d)
        (isCovarianceKernel_tildeMinSumProdKernel d) := by
  rfl

/-- Unfolding identity for `ProbabilityTheory.tildeIsotonicGPLaw`. -/
@[simp, grind =]
theorem tildeIsotonicGPLaw_apply (d : ℕ) :
    tildeIsotonicGPLaw d =
      gaussianProcessLaw 0 (tildeMinSumProdKernel d)
        (isCovarianceKernel_tildeMinSumProdKernel d) := by
  rfl

/-- `tildeIsotonicGPLaw d` is a probability measure. -/
instance instIsProbabilityMeasureTildeIsotonicGPLaw (d : ℕ) :
    IsProbabilityMeasure (tildeIsotonicGPLaw d) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- The coordinate evaluation process under `tildeIsotonicGPLaw d` is a centered Gaussian process
with covariance kernel `tildeMinSumProdKernel d`. -/
theorem isMeanCovGaussianProcess_tildeIsotonicGPLaw (d : ℕ) :
    IsMeanCovGaussianProcess
      (fun p (ω : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ) ↦ ω p)
      0 (tildeMinSumProdKernel d) (tildeIsotonicGPLaw d) :=
  isMeanCovGaussianProcess_gaussianProcessLaw 0 (isCovarianceKernel_tildeMinSumProdKernel d)

/-- Coordinatewise scaling identity for `tildeMinSumProdKernel`. -/
theorem tildeMinSumProdKernel_scale (d : ℕ) (t : Fin d → ℝ≥0)
    (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    tildeMinSumProdKernel d (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k)
        (fun k ↦ t k * q.1 k, fun k ↦ t k * q.2 k) =
      (∏ k : Fin d, (t k : ℝ)) * tildeMinSumProdKernel d p q := by
  simp only [tildeMinSumProdKernel_apply, NNReal.coe_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_add, ← mul_min_of_nonneg _ _ (NNReal.coe_nonneg _),
    ← mul_min_of_nonneg _ _ (NNReal.coe_nonneg _)]

/-- Scaling self-similarity of `tildeIsotonicGPLaw d`: rescaling arguments coordinatewise by
`t : Fin d → ℝ≥0` has the same law as multiplying paths by `√(∏ k, (t k : ℝ))`. -/
theorem map_scale_tildeIsotonicGPLaw (d : ℕ) (t : Fin d → ℝ≥0) :
    (tildeIsotonicGPLaw d).map (fun ω (u, v) ↦ ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
      (tildeIsotonicGPLaw d).map (fun ω p ↦ √(∏ k : Fin d, (t k : ℝ)) * ω p) := by
  let c : ℝ := √(∏ k : Fin d, (t k : ℝ))
  have hc_sq : c ^ 2 = ∏ k : Fin d, (t k : ℝ) :=
    Real.sq_sqrt (Finset.prod_nonneg fun k _ ↦ (t k).2)
  let K' : ((Fin d → ℝ≥0) × (Fin d → ℝ≥0)) → ((Fin d → ℝ≥0) × (Fin d → ℝ≥0)) → ℝ :=
    fun p q ↦ c ^ 2 * tildeMinSumProdKernel d p q
  have hK' : IsCovarianceKernel K' :=
    (isCovarianceKernel_tildeMinSumProdKernel d).smul (sq_nonneg c)
  have hlhs :
      (tildeIsotonicGPLaw d).map (fun ω (u, v) ↦ ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
        gaussianProcessLaw 0 K' hK' := by
    have hfun :
        (fun (ω : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ)
            ((u, v) : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) ↦
          ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
          fun ω p ↦ (1 : ℝ) * ω (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k) := by
      ext ω ⟨u, v⟩
      simp
    rw [tildeIsotonicGPLaw_apply, hfun]
    exact map_smul_comp_gaussianProcessLaw_zero (isCovarianceKernel_tildeMinSumProdKernel d) 1
      (fun p ↦ (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k))
      (fun p q ↦ by
        dsimp only [K']
        rw [hc_sq, tildeMinSumProdKernel_scale, one_pow, one_mul]) hK'
  have hrhs :
      (tildeIsotonicGPLaw d).map (fun ω p ↦ c * ω p) = gaussianProcessLaw 0 K' hK' := by
    rw [tildeIsotonicGPLaw_apply]
    exact map_smul_comp_gaussianProcessLaw_zero (isCovarianceKernel_tildeMinSumProdKernel d) c id
      (fun _ _ ↦ rfl) hK'
  exact hlhs.trans hrhs.symm

/-- Symmetry of `tildeMinSumProdKernel` under swapping the two components of `(u, v)`. -/
theorem tildeMinSumProdKernel_swap (d : ℕ) (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    tildeMinSumProdKernel d p.swap q.swap = tildeMinSumProdKernel d p q := by
  simp only [tildeMinSumProdKernel_apply, Prod.fst_swap, Prod.snd_swap]
  exact Finset.prod_congr rfl fun k _ ↦ add_comm _ _

/-- Swap invariance of `tildeIsotonicGPLaw d` under `ω ↦ fun p ↦ ω p.swap`. -/
theorem map_swap_tildeIsotonicGPLaw (d : ℕ) :
    (tildeIsotonicGPLaw d).map (fun ω p ↦ ω p.swap) = tildeIsotonicGPLaw d :=
  map_comp_gaussianProcessLaw_zero (isCovarianceKernel_tildeMinSumProdKernel d)
    (tildeMinSumProdKernel_swap d)

/-- Negated-swap invariance of `tildeIsotonicGPLaw d` under `ω ↦ fun p ↦ -ω p.swap`. -/
theorem map_neg_swap_tildeIsotonicGPLaw (d : ℕ) :
    (tildeIsotonicGPLaw d).map (fun ω p ↦ -ω p.swap) = tildeIsotonicGPLaw d := by
  have hfun : (fun (ω : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ)
      (p : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) ↦ -ω p.swap) =
      fun ω p ↦ (-1 : ℝ) * ω p.swap := by
    ext ω p
    simp
  rw [tildeIsotonicGPLaw_apply, hfun]
  exact map_smul_comp_gaussianProcessLaw_zero (isCovarianceKernel_tildeMinSumProdKernel d) (-1)
    Prod.swap (fun p q ↦ by rw [tildeMinSumProdKernel_swap, neg_sq, one_pow, one_mul])
    (isCovarianceKernel_tildeMinSumProdKernel d)

/-- Slice rectangle on the inactive coordinates `{k : Fin d // s ≤ k.1} → ℝ`, intersecting
`∏ k, [x₀ k - u k, x₀ k + v k]` with the unit cube `[0, 1]`. -/
noncomputable def sliceRect (s d : ℕ) (x₀ : Fin d → ℝ) (u v : Fin d → ℝ≥0) :
    Set ({k : Fin d // s ≤ k.1} → ℝ) :=
  Set.univ.pi fun k ↦
    Set.Icc (x₀ k.1 - (u k.1 : ℝ)) (x₀ k.1 + (v k.1 : ℝ)) ∩ Set.Icc 0 1

/-- Definitional expansion of `ProbabilityTheory.sliceRect`. -/
theorem sliceRect_def (s d : ℕ) (x₀ : Fin d → ℝ) :
    sliceRect s d x₀ = fun u v ↦ Set.univ.pi fun k ↦
      Set.Icc (x₀ k.1 - (u k.1 : ℝ)) (x₀ k.1 + (v k.1 : ℝ)) ∩ Set.Icc 0 1 := by
  rfl

/-- Evaluation of `ProbabilityTheory.sliceRect`. -/
@[simp, grind =]
theorem sliceRect_apply (s d : ℕ) (x₀ : Fin d → ℝ) (u v : Fin d → ℝ≥0) :
    sliceRect s d x₀ u v = Set.univ.pi fun k ↦
      Set.Icc (x₀ k.1 - (u k.1 : ℝ)) (x₀ k.1 + (v k.1 : ℝ)) ∩ Set.Icc 0 1 := by
  rfl

/-- Every `sliceRect s d x₀ u v` is measurable in `{k : Fin d // s ≤ k.1} → ℝ`. -/
theorem measurableSet_sliceRect (s d : ℕ) (x₀ : Fin d → ℝ) (u v : Fin d → ℝ≥0) :
    MeasurableSet (sliceRect s d x₀ u v) := by
  rw [sliceRect_apply]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.inter measurableSet_Icc

/-- Intersection stability of `sliceRect`: intersecting two slice rectangles takes the
coordinatewise infima of the lower and upper radii `u ⊓ u'` and `v ⊓ v'`. -/
theorem sliceRect_inter (s d : ℕ) (x₀ : Fin d → ℝ) (u v u' v' : Fin d → ℝ≥0) :
    sliceRect s d x₀ u v ∩ sliceRect s d x₀ u' v' = sliceRect s d x₀ (u ⊓ u') (v ⊓ v') := by
  ext y
  simp only [sliceRect_apply, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc, Pi.inf_apply, NNReal.coe_min]
  constructor
  · intro ⟨h₁, h₂⟩ k
    refine ⟨⟨?_, ?_⟩, (h₁ k).2⟩
    · rcases min_choice (u k.1 : ℝ) (u' k.1 : ℝ) with hmin | hmin <;> rw [hmin]
      · exact (h₁ k).1.1
      · exact (h₂ k).1.1
    · rcases min_choice (v k.1 : ℝ) (v' k.1 : ℝ) with hmin | hmin <;> rw [hmin]
      · exact (h₁ k).1.2
      · exact (h₂ k).1.2
  · intro h
    refine ⟨fun k ↦ ⟨⟨?_, ?_⟩, (h k).2⟩, fun k ↦ ⟨⟨?_, ?_⟩, (h k).2⟩⟩
    · exact le_trans (sub_le_sub_left (min_le_left _ _) _) (h k).1.1
    · exact le_trans (h k).1.2 (add_le_add_right (min_le_left _ _) _)
    · exact le_trans (sub_le_sub_left (min_le_right _ _) _) (h k).1.1
    · exact le_trans (h k).1.2 (add_le_add_right (min_le_right _ _) _)

/-- When `d ≤ s`, the inactive index type `{k : Fin d // s ≤ k.1}` is empty, so `sliceRect`
equals `Set.univ`. -/
theorem sliceRect_eq_univ_of_le {s d : ℕ} (hs : d ≤ s) (x₀ : Fin d → ℝ) (u v : Fin d → ℝ≥0) :
    sliceRect s d x₀ u v = Set.univ := by
  ext y
  simp only [sliceRect_apply, Set.mem_pi, Set.mem_univ, iff_true]
  rintro ⟨k, hk⟩ _
  exact absurd (hs.trans hk) (Nat.not_le.mpr k.2)

/-- Total `ν`-mass of `sliceRect s d x₀ u v`. -/
noncomputable def sliceMass (s d : ℕ) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) (u v : Fin d → ℝ≥0) : ℝ :=
  ν.real (sliceRect s d x₀ u v)

/-- Definitional expansion of `ProbabilityTheory.sliceMass`. -/
theorem sliceMass_def (s d : ℕ) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) :
    sliceMass s d x₀ ν = fun u v ↦ ν.real (sliceRect s d x₀ u v) := by
  rfl

/-- Evaluation of `ProbabilityTheory.sliceMass`. -/
@[simp, grind =]
theorem sliceMass_apply (s d : ℕ) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) (u v : Fin d → ℝ≥0) :
    sliceMass s d x₀ ν u v = ν.real (sliceRect s d x₀ u v) := by
  rfl

/-- Nonnegativity of `sliceMass`. -/
theorem sliceMass_nonneg (s d : ℕ) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) (u v : Fin d → ℝ≥0) :
    0 ≤ sliceMass s d x₀ ν u v :=
  MeasureTheory.measureReal_nonneg

/-- The $s$-active, $(d - s)$-slice-measure product-min-sum kernel for `hs : s ≤ d`, anchor
`x₀ : Fin d → ℝ`, and slice measure `ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)`. -/
noncomputable def minSumProdSliceKernel (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ))
    (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) : ℝ :=
  (∏ k : Fin s,
    (min (p.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
        (q.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ) +
      min (p.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
        (q.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ))) *
    sliceMass s d x₀ ν (p.1 ⊓ q.1) (p.2 ⊓ q.2)

/-- Definitional expansion of `ProbabilityTheory.minSumProdSliceKernel`. -/
theorem minSumProdSliceKernel_def (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) :
    minSumProdSliceKernel s d hs x₀ ν = fun p q ↦
      (∏ k : Fin s,
        (min (p.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
            (q.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ) +
          min (p.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
            (q.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ))) *
        sliceMass s d x₀ ν (p.1 ⊓ q.1) (p.2 ⊓ q.2) := by
  rfl

/-- Evaluation of `ProbabilityTheory.minSumProdSliceKernel`. -/
@[simp, grind =]
theorem minSumProdSliceKernel_apply (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ))
    (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    minSumProdSliceKernel s d hs x₀ ν p q =
      (∏ k : Fin s,
        (min (p.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
            (q.1 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ) +
          min (p.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)
            (q.2 ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ))) *
        sliceMass s d x₀ ν (p.1 ⊓ q.1) (p.2 ⊓ q.2) := by
  rfl

/-- Positive semidefiniteness of `minSumProdSliceKernel` for any finite slice measure `ν`, proved
via a product $L^2(\mathrm{vol}_{\mathbb{R}^s} \otimes \nu)$ indicator embedding. -/
theorem isCovarianceKernel_minSumProdSliceKernel (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] :
    IsCovarianceKernel (minSumProdSliceKernel s d hs x₀ ν) := by
  let proj : (Fin d → ℝ≥0) → (Fin s → ℝ≥0) := fun u k ↦ u ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩
  let A : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → Set (Fin s → ℝ) := fun p ↦
    Set.univ.pi fun k : Fin s ↦ Set.Icc (-(proj p.1 k : ℝ)) (proj p.2 k : ℝ)
  let R : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → Set ({k : Fin d // s ≤ k.1} → ℝ) := fun p ↦
    sliceRect s d x₀ p.1 p.2
  let S : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) →
      Set ((Fin s → ℝ) × ({k : Fin d // s ≤ k.1} → ℝ)) :=
    fun p ↦ A p ×ˢ R p
  let μ : Measure ((Fin s → ℝ) × ({k : Fin d // s ≤ k.1} → ℝ)) :=
    (volume : Measure (Fin s → ℝ)).prod ν
  have hS_meas (p) : MeasurableSet (S p) :=
    (measurableSet_box s (proj p.1, proj p.2)).prod (measurableSet_sliceRect s d x₀ p.1 p.2)
  have hS_ne_top (p) : μ (S p) ≠ ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_box_ne_top s (proj p.1, proj p.2)) (measure_ne_top ν (R p))
  let φ : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → Lp ℝ 2 μ := fun p ↦
    indicatorConstLp 2 (hS_meas p) (hS_ne_top p) (1 : ℝ)
  have hinner : minSumProdSliceKernel s d hs x₀ ν = fun p q ↦ ⟪φ p, φ q⟫ := by
    ext p q
    rw [minSumProdSliceKernel_apply,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
        (hS_meas p) (hS_meas q) (hS_ne_top p) (hS_ne_top q)]
    have hprod_inter : S p ∩ S q = (A p ∩ A q) ×ˢ (R p ∩ R q) := Set.prod_inter_prod
    rw [hprod_inter, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
    congr 1
    · have hAA : A p ∩ A q = Set.univ.pi fun k : Fin s ↦
          Set.Icc (-(min (proj p.1 k) (proj q.1 k) : ℝ))
            (min (proj p.2 k) (proj q.2 k) : ℝ) :=
        box_inter_box s (proj p.1, proj p.2) (proj q.1, proj q.2)
      rw [hAA]
      simp_rw [← NNReal.coe_min]
      rw [volume_box_eq, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_ofReal (by positivity), NNReal.coe_min, NNReal.coe_min]
    · dsimp only [R]
      rw [sliceRect_inter, sliceMass_apply, Measure.real]
  exact hinner ▸ isCovarianceKernel_inner φ

/-- Canonical centered Gaussian process law associated with `minSumProdSliceKernel`. -/
noncomputable def minSumProdSliceGPLaw (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] :
    Measure ((Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ) :=
  gaussianProcessLaw 0 (minSumProdSliceKernel s d hs x₀ ν)
    (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν)

/-- Definitional expansion of `ProbabilityTheory.minSumProdSliceGPLaw`. -/
theorem minSumProdSliceGPLaw_def (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ) :
    @minSumProdSliceGPLaw s d hs x₀ = fun ν [IsFiniteMeasure ν] ↦
      gaussianProcessLaw 0 (minSumProdSliceKernel s d hs x₀ ν)
        (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν) := by
  rfl

/-- Unfolding identity for `ProbabilityTheory.minSumProdSliceGPLaw`. -/
@[simp, grind =]
theorem minSumProdSliceGPLaw_apply (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] :
    minSumProdSliceGPLaw s d hs x₀ ν =
      gaussianProcessLaw 0 (minSumProdSliceKernel s d hs x₀ ν)
        (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν) := by
  rfl

/-- `minSumProdSliceGPLaw s d hs x₀ ν` is a probability measure. -/
instance instIsProbabilityMeasureMinSumProdSliceGPLaw (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (minSumProdSliceGPLaw s d hs x₀ ν) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- The coordinate evaluation process under `minSumProdSliceGPLaw s d hs x₀ ν` is a centered
Gaussian process with covariance kernel `minSumProdSliceKernel s d hs x₀ ν`. -/
theorem isMeanCovGaussianProcess_minSumProdSliceGPLaw (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] :
    IsMeanCovGaussianProcess
      (fun p (ω : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ) ↦ ω p)
      0 (minSumProdSliceKernel s d hs x₀ ν) (minSumProdSliceGPLaw s d hs x₀ ν) :=
  isMeanCovGaussianProcess_gaussianProcessLaw 0
    (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν)

/-- Scaling identity on the first `s` active coordinates for `minSumProdSliceKernel`: when `t k = 1`
for all `s ≤ k.1`, scaling leaves `sliceMass` unchanged and multiplies the kernel by
`∏ k : Fin s, (t ⟨k.1, ...⟩ : ℝ)`. -/
theorem minSumProdSliceKernel_scale (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) {t : Fin d → ℝ≥0}
    (ht : ∀ k : Fin d, s ≤ k.1 → t k = 1) (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    minSumProdSliceKernel s d hs x₀ ν
        (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k)
        (fun k ↦ t k * q.1 k, fun k ↦ t k * q.2 k) =
      (∏ k : Fin s, (t ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)) *
        minSumProdSliceKernel s d hs x₀ ν p q := by
  have hrect : sliceRect s d x₀ ((fun k ↦ t k * p.1 k) ⊓ (fun k ↦ t k * q.1 k))
      ((fun k ↦ t k * p.2 k) ⊓ (fun k ↦ t k * q.2 k)) =
      sliceRect s d x₀ (p.1 ⊓ q.1) (p.2 ⊓ q.2) := by
    simp only [sliceRect_apply]
    congr 1
    ext k y
    simp only [Pi.inf_apply, ht k.1 k.2, one_mul]
  rw [minSumProdSliceKernel_apply, minSumProdSliceKernel_apply, sliceMass_apply, sliceMass_apply,
    hrect, ← mul_assoc]
  congr 1
  simp only [NNReal.coe_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_add, ← mul_min_of_nonneg _ _ (NNReal.coe_nonneg _),
    ← mul_min_of_nonneg _ _ (NNReal.coe_nonneg _)]

/-- Scaling self-similarity of `minSumProdSliceGPLaw` on the first `s` active coordinates when
`t k = 1` for all `s ≤ k.1`. -/
theorem map_scale_minSumProdSliceGPLaw (s d : ℕ) (hs : s ≤ d) (x₀ : Fin d → ℝ)
    (ν : Measure ({k : Fin d // s ≤ k.1} → ℝ)) [IsFiniteMeasure ν] {t : Fin d → ℝ≥0}
    (ht : ∀ k : Fin d, s ≤ k.1 → t k = 1) :
    (minSumProdSliceGPLaw s d hs x₀ ν).map
        (fun ω (u, v) ↦ ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
      (minSumProdSliceGPLaw s d hs x₀ ν).map
        (fun ω p ↦ √(∏ k : Fin s, (t ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ)) * ω p) := by
  let c : ℝ := √(∏ k : Fin s, (t ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ))
  have hc_sq : c ^ 2 = ∏ k : Fin s, (t ⟨k.1, Nat.lt_of_lt_of_le k.2 hs⟩ : ℝ) :=
    Real.sq_sqrt (Finset.prod_nonneg fun k _ ↦ (t _).2)
  let K' : ((Fin d → ℝ≥0) × (Fin d → ℝ≥0)) → ((Fin d → ℝ≥0) × (Fin d → ℝ≥0)) → ℝ :=
    fun p q ↦ c ^ 2 * minSumProdSliceKernel s d hs x₀ ν p q
  have hK' : IsCovarianceKernel K' :=
    (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν).smul (sq_nonneg c)
  have hlhs :
      (minSumProdSliceGPLaw s d hs x₀ ν).map
          (fun ω (u, v) ↦ ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
        gaussianProcessLaw 0 K' hK' := by
    have hfun :
        (fun (ω : (Fin d → ℝ≥0) × (Fin d → ℝ≥0) → ℝ)
            ((u, v) : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) ↦
          ω (fun k ↦ t k * u k, fun k ↦ t k * v k)) =
          fun ω p ↦ (1 : ℝ) * ω (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k) := by
      ext ω ⟨u, v⟩
      simp
    rw [minSumProdSliceGPLaw_apply, hfun]
    exact map_smul_comp_gaussianProcessLaw_zero
      (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν) 1
      (fun p ↦ (fun k ↦ t k * p.1 k, fun k ↦ t k * p.2 k))
      (fun p q ↦ by
        dsimp only [K']
        rw [hc_sq, minSumProdSliceKernel_scale s d hs x₀ ν ht, one_pow, one_mul]) hK'
  have hrhs :
      (minSumProdSliceGPLaw s d hs x₀ ν).map (fun ω p ↦ c * ω p) =
        gaussianProcessLaw 0 K' hK' := by
    rw [minSumProdSliceGPLaw_apply]
    exact map_smul_comp_gaussianProcessLaw_zero
      (isCovarianceKernel_minSumProdSliceKernel s d hs x₀ ν) c id
      (fun _ _ ↦ rfl) hK'
  exact hlhs.trans hrhs.symm

/-- Specialization of `minSumProdSliceKernel` at `s = d` for `ν = ENNReal.ofReal c • dirac 0`
(`0 ≤ c`), recovering `c * tildeMinSumProdKernel d`. -/
theorem minSumProdSliceKernel_self (d : ℕ) (x₀ : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (p q : (Fin d → ℝ≥0) × (Fin d → ℝ≥0)) :
    minSumProdSliceKernel d d le_rfl x₀
        (ENNReal.ofReal c • Measure.dirac (default : {k : Fin d // d ≤ k.1} → ℝ)) p q =
      c * tildeMinSumProdKernel d p q := by
  rw [minSumProdSliceKernel_apply, sliceMass_apply, sliceRect_eq_univ_of_le le_rfl,
    Measure.real, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.toReal_ofReal hc, mul_comm]
  rfl

/-- Law-level specialization of `minSumProdSliceGPLaw` at `s = d` for
`ν = ENNReal.ofReal c • dirac default` (`0 ≤ c`), matching the pushforward of `tildeIsotonicGPLaw d`
by `ω ↦ √c * ω`. -/
theorem minSumProdSliceGPLaw_self (d : ℕ) (x₀ : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    @minSumProdSliceGPLaw d d le_rfl x₀
        (ENNReal.ofReal c • Measure.dirac (default : {k : Fin d // d ≤ k.1} → ℝ)) ⟨by simp⟩ =
      (tildeIsotonicGPLaw d).map (fun ω p ↦ √c * ω p) := by
  let ν : Measure ({k : Fin d // d ≤ k.1} → ℝ) :=
    ENNReal.ofReal c • Measure.dirac (default : {k : Fin d // d ≤ k.1} → ℝ)
  have _ : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  rw [minSumProdSliceGPLaw_apply, tildeIsotonicGPLaw_apply]
  refine (map_smul_comp_gaussianProcessLaw_zero (isCovarianceKernel_tildeMinSumProdKernel d) (√c) id
    (fun p q ↦ ?_)
    (isCovarianceKernel_minSumProdSliceKernel d d le_rfl x₀ ν)).symm
  rw [Real.sq_sqrt hc, minSumProdSliceKernel_self d x₀ hc]
  rfl

end MinSumProdKernels

/-! ### 3. Univariate two-sided Brownian motion representation and nontriviality witness -/

section TwoSidedBrownian

/-- Product law of two independent canonical real pre-Brownian motions on
`(ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)`. -/
noncomputable def twoSidedBrownianLaw : Measure ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
  BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw

/-- Definitional expansion of `ProbabilityTheory.twoSidedBrownianLaw`. -/
theorem twoSidedBrownianLaw_def :
    twoSidedBrownianLaw = BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw := by
  rfl

/-- Set evaluation identity for `ProbabilityTheory.twoSidedBrownianLaw`. -/
@[simp, grind =]
theorem twoSidedBrownianLaw_apply (S : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ))) :
    twoSidedBrownianLaw S = (BrownianReal.canonicalLaw.prod BrownianReal.canonicalLaw) S := by
  rfl

/-- `twoSidedBrownianLaw` is a probability measure. -/
instance instIsProbabilityMeasureTwoSidedBrownianLaw :
    IsProbabilityMeasure twoSidedBrownianLaw :=
  Measure.prod.instIsProbabilityMeasure _ _

private lemma map_twoSidedBrownianLaw_signed {ε : ℝ} (hε : ε ^ 2 = 1) :
    twoSidedBrownianLaw.map
        (fun (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (p : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) ↦
          w.1 (p.2 0) + ε * w.2 (p.1 0)) =
      tildeIsotonicGPLaw 1 := by
  classical
  let P : Measure (ℝ≥0 → ℝ) := BrownianReal.canonicalLaw
  let X : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0) → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ :=
    fun p w ↦ w.1 (p.2 0) + ε * w.2 (p.1 0)
  have hP_gp : IsGaussianProcess (fun t (w : ℝ≥0 → ℝ) ↦ w t) P := by
    change IsGaussianProcess (fun t (w : ℝ≥0 → ℝ) ↦ w t) BrownianReal.canonicalLaw
    rw [BrownianReal.canonicalLaw_eq_gaussianProcessLaw]
    exact isGaussianProcess_eval_gaussianProcessLaw 0 _ isCovarianceKernel_min
  have hP_eval (t : ℝ≥0) : HasGaussianLaw (fun w : ℝ≥0 → ℝ ↦ w t) P :=
    (hP_gp.hasGaussianLaw {t}).eval ⟨t, Finset.mem_singleton_self t⟩
  have hX_meas : ∀ p, Measurable (X p) := fun p ↦
    ((measurable_pi_apply (p.2 0)).comp measurable_fst).add
      (measurable_const.mul ((measurable_pi_apply (p.1 0)).comp measurable_snd))
  have hX_gp : IsGaussianProcess X (P.prod P) := by
    refine ⟨fun I ↦ ?_⟩
    let J₁ : Finset ℝ≥0 := I.image fun p ↦ p.2 0
    let J₂ : Finset ℝ≥0 := I.image fun p ↦ p.1 0
    have hY₁ : HasGaussianLaw (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ J₁.restrict w.1) (P.prod P) := by
      have hgauss : HasGaussianLaw J₁.restrict P := hP_gp.hasGaussianLaw J₁
      refine ⟨(Finset.measurable_restrict J₁ |>.comp measurable_fst).aemeasurable, ?_⟩
      change IsGaussian ((P.prod P).map (J₁.restrict ∘ Prod.fst))
      rw [← Measure.map_map (Finset.measurable_restrict J₁) measurable_fst,
        (measurePreserving_fst (μ := P) (ν := P)).map_eq]
      exact hgauss.isGaussian_map
    have hY₂ : HasGaussianLaw (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ J₂.restrict w.2) (P.prod P) := by
      have hgauss : HasGaussianLaw J₂.restrict P := hP_gp.hasGaussianLaw J₂
      refine ⟨(Finset.measurable_restrict J₂ |>.comp measurable_snd).aemeasurable, ?_⟩
      change IsGaussian ((P.prod P).map (J₂.restrict ∘ Prod.snd))
      rw [← Measure.map_map (Finset.measurable_restrict J₂) measurable_snd,
        (measurePreserving_snd (μ := P) (ν := P)).map_eq]
      exact hgauss.isGaussian_map
    have hind : (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ J₁.restrict w.1) ⟂ᵢ[P.prod P]
        (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ J₂.restrict w.2) :=
      indepFun_prod (Finset.measurable_restrict J₁) (Finset.measurable_restrict J₂)
    have hjoint : HasGaussianLaw
        (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ (J₁.restrict w.1, J₂.restrict w.2)) (P.prod P) :=
      hind.hasGaussianLaw hY₁ hY₂
    let L : ((J₁ → ℝ) × (J₂ → ℝ)) →L[ℝ] (I → ℝ) :=
      { toFun uv p :=
          uv.1 ⟨p.1.2 0, Finset.mem_image_of_mem _ p.2⟩ +
            ε * uv.2 ⟨p.1.1 0, Finset.mem_image_of_mem _ p.2⟩
        map_add' u v := by ext p; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
        map_smul' r u := by
          ext p
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring
        cont := continuous_pi fun p ↦
          ((continuous_apply _).comp continuous_fst).add
            (continuous_const.mul ((continuous_apply _).comp continuous_snd)) }
    have hcomp : (fun w ↦ I.restrict (X · w)) =
        L ∘ fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ (J₁.restrict w.1, J₂.restrict w.2) := by
      ext w p
      rfl
    rw [hcomp]
    exact hjoint.map L
  have hmean_eval (t : ℝ≥0) : ∫ w₁ : ℝ≥0 → ℝ, w₁ t ∂P = 0 := by
    change ∫ w₁, w₁ t ∂BrownianReal.canonicalLaw = 0
    rw [BrownianReal.canonicalLaw_eq_gaussianProcessLaw, integral_eval_gaussianProcessLaw]
    rfl
  have hcov_eval (s t : ℝ≥0) :
      cov[fun w₁ : ℝ≥0 → ℝ ↦ w₁ s, fun w₁ ↦ w₁ t; P] = min (s : ℝ) (t : ℝ) := by
    change cov[fun w₁ : ℝ≥0 → ℝ ↦ w₁ s, fun w₁ ↦ w₁ t; BrownianReal.canonicalLaw] =
      min (s : ℝ) (t : ℝ)
    rw [BrownianReal.canonicalLaw_eq_gaussianProcessLaw, covariance_eval_gaussianProcessLaw]
  have hm : ∀ p, ∫ w, X p w ∂(P.prod P) = (0 : ((Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0) → ℝ)) p := by
    intro p
    have hint₁ : Integrable (fun w₁ : ℝ≥0 → ℝ ↦ w₁ (p.2 0)) P := (hP_eval (p.2 0)).integrable
    have hint₂ : Integrable (fun w₂ : ℝ≥0 → ℝ ↦ ε * w₂ (p.1 0)) P :=
      (hP_eval (p.1 0)).integrable.const_mul ε
    have hf₁ : Integrable (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (p.2 0)) (P.prod P) :=
      (measurePreserving_fst (μ := P) (ν := P)).integrable_comp_of_integrable hint₁
    have hf₂ : Integrable (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (p.1 0)) (P.prod P) :=
      (measurePreserving_snd (μ := P) (ν := P)).integrable_comp_of_integrable hint₂
    simp only [X, Pi.zero_apply, integral_add hf₁ hf₂]
    have h1 : (∫ w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ), w.1 (p.2 0) ∂(P.prod P)) = 0 := by
      rw [integral_prod _ hf₁]
      simp [integral_const, probReal_univ, hmean_eval]
    have h2 : (∫ w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ), ε * w.2 (p.1 0) ∂(P.prod P)) = 0 := by
      rw [integral_prod_symm _ hf₂]
      simp [integral_const, probReal_univ, integral_const_mul, hmean_eval]
    rw [h1, h2, add_zero]
  have hcov : ∀ p q, cov[X p, X q; P.prod P] = tildeMinSumProdKernel 1 p q := by
    intro p q
    have hmem₁ (r : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) :
        MemLp (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (r.2 0)) 2 (P.prod P) :=
      (hP_eval (r.2 0)).memLp_two.comp_measurePreserving measurePreserving_fst
    have hmem₂ (r : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) :
        MemLp (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (r.1 0)) 2 (P.prod P) :=
      ((hP_eval (r.1 0)).memLp_two.const_mul ε).comp_measurePreserving measurePreserving_snd
    have hcross (u v : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) :
        cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (u.2 0),
          fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (v.1 0); P.prod P] = 0 := by
      have hind : (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (u.2 0)) ⟂ᵢ[P.prod P]
          (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (v.1 0)) :=
        indepFun_prod (measurable_pi_apply (u.2 0))
          (measurable_const.mul (measurable_pi_apply (v.1 0)))
      exact hind.covariance_eq_zero (hmem₁ u) (hmem₂ v)
    have hcross' (u v : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) :
        cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (u.1 0),
          fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (v.2 0); P.prod P] = 0 := by
      rw [covariance_comm]
      exact hcross v u
    have hc11 : cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (p.2 0),
        fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (q.2 0); P.prod P] =
        min (p.2 0 : ℝ) (q.2 0 : ℝ) := by
      have hs : AEStronglyMeasurable (fun w₁ : ℝ≥0 → ℝ ↦ w₁ (p.2 0)) ((P.prod P).map Prod.fst) :=
        (measurable_pi_apply _).aestronglyMeasurable
      have ht : AEStronglyMeasurable (fun w₁ : ℝ≥0 → ℝ ↦ w₁ (q.2 0)) ((P.prod P).map Prod.fst) :=
        (measurable_pi_apply _).aestronglyMeasurable
      rw [← covariance_map_fun hs ht measurable_fst.aemeasurable,
        (measurePreserving_fst (μ := P) (ν := P)).map_eq, hcov_eval]
    have hc22 : cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (p.1 0),
        fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (q.1 0); P.prod P] =
        min (p.1 0 : ℝ) (q.1 0 : ℝ) := by
      rw [covariance_const_mul_left, covariance_const_mul_right]
      have hs : AEStronglyMeasurable (fun w₂ : ℝ≥0 → ℝ ↦ w₂ (p.1 0)) ((P.prod P).map Prod.snd) :=
        (measurable_pi_apply _).aestronglyMeasurable
      have ht : AEStronglyMeasurable (fun w₂ : ℝ≥0 → ℝ ↦ w₂ (q.1 0)) ((P.prod P).map Prod.snd) :=
        (measurable_pi_apply _).aestronglyMeasurable
      rw [← covariance_map_fun hs ht measurable_snd.aemeasurable,
        (measurePreserving_snd (μ := P) (ν := P)).map_eq, hcov_eval]
      calc ε * (ε * min (p.1 0 : ℝ) (q.1 0 : ℝ))
          = ε ^ 2 * min (p.1 0 : ℝ) (q.1 0 : ℝ) := by ring
        _ = min (p.1 0 : ℝ) (q.1 0 : ℝ) := by rw [hε, one_mul]
    have hsplit : cov[X p, X q; P.prod P] =
        cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (p.2 0),
          fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (q.2 0); P.prod P] +
        cov[fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (p.1 0),
          fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (q.1 0); P.prod P] := by
      change cov[(fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (p.2 0)) +
          (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (p.1 0)),
          (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ w.1 (q.2 0)) +
          (fun w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ ε * w.2 (q.1 0)); P.prod P] = _
      rw [covariance_add_left (hmem₁ p) (hmem₂ p) ((hmem₁ q).add (hmem₂ q)),
        covariance_add_right (hmem₁ p) (hmem₁ q) (hmem₂ q),
        covariance_add_right (hmem₂ p) (hmem₁ q) (hmem₂ q),
        hcross p q, hcross' p q, add_zero, zero_add]
    rw [hsplit, hc11, hc22, tildeMinSumProdKernel_apply, Fin.prod_univ_one, add_comm]
  obtain ⟨hK', hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hX_meas hX_gp hm hcov
  rw [twoSidedBrownianLaw_def, tildeIsotonicGPLaw_apply]
  simpa only [Subsingleton.elim hK' (isCovarianceKernel_tildeMinSumProdKernel 1)] using hmap

/-- Sum of two independent canonical real pre-Brownian motions `(w₁, w₂) ↦ fun p ↦ w₁ (p.2 0) +
w₂ (p.1 0)` has law `tildeIsotonicGPLaw 1`. -/
theorem map_twoSidedBrownianLaw_add :
    twoSidedBrownianLaw.map
        (fun (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (p : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) ↦
          w.1 (p.2 0) + w.2 (p.1 0)) =
      tildeIsotonicGPLaw 1 := by
  simpa using map_twoSidedBrownianLaw_signed (ε := 1) (by norm_num)

/-- Difference of two independent canonical real pre-Brownian motions `(w₁, w₂) ↦ fun p ↦
w₁ (p.2 0) - w₂ (p.1 0)` has law `tildeIsotonicGPLaw 1`. -/
theorem map_twoSidedBrownianLaw_sub :
    twoSidedBrownianLaw.map
        (fun (w : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (p : (Fin 1 → ℝ≥0) × (Fin 1 → ℝ≥0)) ↦
          w.1 (p.2 0) - w.2 (p.1 0)) =
      tildeIsotonicGPLaw 1 := by
  simpa [sub_eq_add_neg] using map_twoSidedBrownianLaw_signed (ε := -1) (by norm_num)

/-- Concrete `d = 2` nontriviality witness for `tildeMinSumProdKernel` and `tildeIsotonicGPLaw`:
distinct index pairs `p ≠ q` have strictly positive off-diagonal covariance `2`, variance `6`,
zero mean, and canonical mean-covariance Gaussian process realization. -/
theorem exists_tildeIsotonicGPLaw_witness :
    ∃ p q : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0),
      p ≠ q ∧
      tildeMinSumProdKernel 2 p q = 2 ∧
      tildeMinSumProdKernel 2 p p = 6 ∧
      IsProbabilityMeasure (tildeIsotonicGPLaw 2) ∧
      IsMeanCovGaussianProcess
        (fun r (ω : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) → ℝ) ↦ ω r)
        0 (tildeMinSumProdKernel 2) (tildeIsotonicGPLaw 2) ∧
      (∀ r, ∫ ω, ω r ∂tildeIsotonicGPLaw 2 = 0) ∧
      cov[fun ω ↦ ω p, fun ω ↦ ω q; tildeIsotonicGPLaw 2] = 2 ∧
      Var[fun ω ↦ ω p; tildeIsotonicGPLaw 2] = 6 := by
  let p : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) := (![1, 2], ![1, 1])
  let q : (Fin 2 → ℝ≥0) × (Fin 2 → ℝ≥0) := (![2, 1], ![1, 0])
  have hpq : p ≠ q := fun h ↦ by
    have h0 : p.1 0 = q.1 0 := congrArg (fun x ↦ x.1 0) h
    norm_num [p, q] at h0
  have hKpq : tildeMinSumProdKernel 2 p q = 2 := by
    simp only [tildeMinSumProdKernel_apply, Fin.prod_univ_two, p, q]
    norm_num
  have hKpp : tildeMinSumProdKernel 2 p p = 6 := by
    simp only [tildeMinSumProdKernel_apply, Fin.prod_univ_two, p]
    norm_num
  refine ⟨p, q, hpq, hKpq, hKpp, instIsProbabilityMeasureTildeIsotonicGPLaw 2,
    isMeanCovGaussianProcess_tildeIsotonicGPLaw 2, ?_, ?_, ?_⟩
  · intro r
    rw [tildeIsotonicGPLaw_apply, integral_eval_gaussianProcessLaw]
    rfl
  · rw [tildeIsotonicGPLaw_apply, covariance_eval_gaussianProcessLaw, hKpq]
  · rw [tildeIsotonicGPLaw_apply, variance_eval_gaussianProcessLaw, hKpp]

end TwoSidedBrownian

end ProbabilityTheory

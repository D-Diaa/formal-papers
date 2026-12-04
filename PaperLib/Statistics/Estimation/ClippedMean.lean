/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance

/-!
# Euclidean-Ball Clipped Heavy-Tailed Mean Estimation

This module develops the analytic and probabilistic theory of Euclidean $\ell_2$-ball clipping
for heavy-tailed mean estimation and differentially private mean release, following Barber and
Duchi (2014).

## Main definitions

- `Statistics.l2Clip`: radial clipping onto the closed norm ball of radius `C`.
- `Statistics.clippedMean`: empirical mean of clipped observations.
- `Statistics.gaussianClippedMean`: isotropic multivariate Gaussian mechanism centered at the
  clipped sample mean.

## Main results

- `Statistics.l2Clip_eq_convexProj_closedBall`: identification of `l2Clip C` with the Hilbert-space
  metric projection `PaperLib.Optimization.convexProj (Metric.closedBall 0 C)`.
- `Statistics.lipschitzWith_one_l2Clip`: non-expansiveness of Euclidean-ball clipping on any real
  inner product space.
- `Statistics.norm_clippedMean_sub_le_of_adjacent`: $\ell_2$-sensitivity bound `2 * C / s` for the
  clipped sample mean on adjacent datasets.
- `Statistics.integral_norm_sq_multivariateGaussian_zero_smul_one`: exact second moment
  `d * σ ^ 2` of the centered isotropic multivariate Gaussian distribution.
- `Statistics.norm_l2Clip_sub_le_rpow_div`, `Statistics.norm_integral_l2Clip_sub_le_rpow_div`,
  `Statistics.norm_integral_clippedMean_sub_le`,
  `Statistics.norm_integral_noisyClippedMean_sub_le`: Barber–Duchi $k$-th moment clipping bias
  bounds.
- `Statistics.integral_norm_l2Clip_sub_mean_sq_le`,
  `Statistics.integral_norm_clippedMean_sub_mean_sq_le`,
  `Statistics.integral_norm_noisyClippedMean_sub_mean_sq_le`: variance contraction under radial
  clipping and variance bounds for the clipped and noisy clipped sample means.
- `Statistics.l2Clip_fin2_witness` and `Statistics.exists_clippedMean_expected_dist_to_mean_gt`:
  concrete non-vacuity and sharpness witnesses.
-/

public section

namespace Statistics

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators ENNReal NNReal

/-! ### Section 1: Euclidean $\ell_2$-Ball Clipping Operator -/

section L2Clip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial clipping of a vector `z` onto the closed norm ball of radius `C` centered at `0`,
defined via the canonical closed-ball radial projection `TauCeti.projClosedBall 0 C z`. -/
noncomputable def l2Clip (C : ℝ) (z : E) : E :=
  TauCeti.projClosedBall (0 : E) C z

/-- Definitional unfolding of `l2Clip` to `TauCeti.projClosedBall`. -/
lemma l2Clip_def (C : ℝ) (z : E) :
    l2Clip C z = TauCeti.projClosedBall (0 : E) C z := by rfl

/-- Explicit piecewise formula for `l2Clip`: leaves `z` unchanged if `‖z‖ ≤ C` and rescales `z`
to norm `C` otherwise. -/
lemma l2Clip_eq_ite (C : ℝ) (z : E) :
    l2Clip C z = if ‖z‖ ≤ C then z else (C / ‖z‖) • z := by
  simp [l2Clip_def, TauCeti.projClosedBall_def]

/-- Clipping leaves vectors inside the closed ball of radius `C` unchanged. -/
@[simp, grind =]
lemma l2Clip_of_norm_le {C : ℝ} {z : E} (hz : ‖z‖ ≤ C) : l2Clip C z = z := by
  rw [l2Clip_def]
  exact TauCeti.projClosedBall_of_norm_sub_le (by simpa using hz)

/-- Clipping rescales vectors outside the closed ball of radius `C` to radius `C`. -/
lemma l2Clip_of_norm_gt {C : ℝ} {z : E} (hz : C < ‖z‖) :
    l2Clip C z = (C / ‖z‖) • z := by
  rw [l2Clip_def, TauCeti.projClosedBall_of_lt_norm_sub (by simpa using hz)]
  simp

/-- Clipping fixes the zero vector for every threshold `C`. -/
@[simp, grind =]
lemma l2Clip_zero (C : ℝ) : l2Clip C (0 : E) = 0 := by
  rw [l2Clip_def]
  exact TauCeti.projClosedBall_center (0 : E) C

/-- The clipped vector has norm at most `C` whenever `0 ≤ C`. -/
theorem norm_l2Clip_le {C : ℝ} (hC : 0 ≤ C) (z : E) : ‖l2Clip C z‖ ≤ C := by
  simpa [l2Clip_def] using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) hC z

/-- Clipping does not increase norm when `0 ≤ C`. -/
theorem norm_l2Clip_le_norm {C : ℝ} (hC : 0 ≤ C) (z : E) : ‖l2Clip C z‖ ≤ ‖z‖ := by
  by_cases hz : ‖z‖ ≤ C
  · simp [l2Clip_of_norm_le hz]
  · exact (norm_l2Clip_le hC z).trans (not_le.mp hz).le

/-- Exact formula for the clipping error `‖l2Clip C z - z‖`. -/
theorem norm_l2Clip_sub_self {C : ℝ} (hC : 0 ≤ C) (z : E) :
    ‖l2Clip C z - z‖ = max 0 (‖z‖ - C) := by
  by_cases hz : ‖z‖ ≤ C
  · rw [l2Clip_of_norm_le hz, sub_self, norm_zero, max_eq_left (sub_nonpos.mpr hz)]
  · have hgt : C < ‖z‖ := not_le.mp hz
    have hpos : 0 < ‖z‖ := lt_of_le_of_lt hC hgt
    rw [l2Clip_of_norm_gt hgt, max_eq_right (sub_nonneg.mpr hgt.le)]
    have hrew : (C / ‖z‖) • z - z = ((C - ‖z‖) / ‖z‖) • z := by
      rw [sub_div, div_self hpos.ne', sub_smul, one_smul]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
      abs_of_neg (sub_neg.mpr hgt), neg_sub, div_mul_cancel₀ _ hpos.ne']

/-- Clipping is continuous on any real normed space for `0 ≤ C`. -/
theorem continuous_l2Clip {C : ℝ} (hC : 0 ≤ C) : Continuous (l2Clip C : E → E) := by
  have hfun : (l2Clip C : E → E) = TauCeti.projClosedBall (0 : E) C := funext (l2Clip_def C)
  rw [hfun]
  exact TauCeti.continuous_projClosedBall (0 : E) hC

/-- Clipping is Borel-measurable on any real normed space for every threshold `C`. -/
theorem measurable_l2Clip [MeasurableSpace E] [BorelSpace E] (C : ℝ) :
    Measurable (l2Clip C : E → E) := by
  have hfun : (l2Clip C : E → E) = TauCeti.projClosedBall (0 : E) C := funext (l2Clip_def C)
  rw [hfun]
  exact TauCeti.measurable_projClosedBall (0 : E) C

/-- Composition with `l2Clip C` is integrable on any finite measure space. -/
theorem integrable_l2Clip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {C : ℝ} (hC : 0 ≤ C) {X : Ω → E} (hX : AEStronglyMeasurable X P) :
    Integrable (fun ω ↦ l2Clip C (X ω)) P :=
  Integrable.of_bound ((continuous_l2Clip hC).comp_aestronglyMeasurable hX) C
    (Filter.Eventually.of_forall fun ω ↦ norm_l2Clip_le hC (X ω))

/-- Composition with `l2Clip C` lies in `L^2` on any finite measure space. -/
theorem memLp_two_l2Clip {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {C : ℝ} (hC : 0 ≤ C) {X : Ω → E} (hX : AEStronglyMeasurable X P) :
    MemLp (fun ω ↦ l2Clip C (X ω)) 2 P :=
  MemLp.of_bound ((continuous_l2Clip hC).comp_aestronglyMeasurable hX) C
    (Filter.Eventually.of_forall fun ω ↦ norm_l2Clip_le hC (X ω))

end L2Clip

section L2ClipHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational inequality characterizing `l2Clip C z` as the nearest point in the closed ball
of radius `C` on any real inner product space. -/
theorem inner_sub_l2Clip_le_zero {C : ℝ} (z : H) {y : H} (hy : ‖y‖ ≤ C) :
    ⟪z - l2Clip C z, y - l2Clip C z⟫_ℝ ≤ 0 := by
  rw [l2Clip_def]
  exact TauCeti.inner_sub_projClosedBall_nonpos (0 : H) C z
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)

/-- On a complete real inner product space, `l2Clip C` coincides with the Euclidean convex
projection onto the closed ball of radius `C` centered at `0`. -/
theorem l2Clip_eq_convexProj_closedBall [CompleteSpace H] {C : ℝ} (hC : 0 ≤ C) (z : H) :
    l2Clip C z = PaperLib.Optimization.convexProj (Metric.closedBall (0 : H) C) z := by
  have hne : (Metric.closedBall (0 : H) C).Nonempty := ⟨0, Metric.mem_closedBall_self hC⟩
  have hcl : IsClosed (Metric.closedBall (0 : H) C) := Metric.isClosed_closedBall
  have hcvx : Convex ℝ (Metric.closedBall (0 : H) C) := convex_closedBall 0 C
  rw [PaperLib.Optimization.eq_convexProj_iff_inner_le_zero hne hcl hcvx]
  refine ⟨?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using norm_l2Clip_le hC z
  · intro y hy
    have hy' : ‖y‖ ≤ C := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact inner_sub_l2Clip_le_zero z hy'

/-- Euclidean-ball clipping is non-expansive on any real inner product space. -/
theorem norm_l2Clip_sub_le {C : ℝ} (hC : 0 ≤ C) (x y : H) :
    ‖l2Clip C x - l2Clip C y‖ ≤ ‖x - y‖ := by
  simp only [l2Clip_def]
  exact TauCeti.norm_projClosedBall_sub_projClosedBall_le (0 : H) hC x y

/-- Euclidean-ball clipping is `1`-Lipschitz on any real inner product space. -/
theorem lipschitzWith_one_l2Clip {C : ℝ} (hC : 0 ≤ C) :
    LipschitzWith 1 (l2Clip C : H → H) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm] using norm_l2Clip_sub_le hC x y

end L2ClipHilbert

/-! ### Section 2: Clipped Sample Mean and $\ell_2$-Sensitivity -/

section ClippedMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Empirical mean of `s` vectors after Euclidean-ball clipping at threshold `C`. -/
noncomputable def clippedMean {s : ℕ} (C : ℝ) (z : Fin s → E) : E :=
  (s : ℝ)⁻¹ • ∑ i : Fin s, l2Clip C (z i)

/-- Definitional unfolding of `clippedMean`. -/
lemma clippedMean_def {s : ℕ} (C : ℝ) (z : Fin s → E) :
    clippedMean C z = (s : ℝ)⁻¹ • ∑ i : Fin s, l2Clip C (z i) := by rfl

/-- The clipped sample mean lies in the closed norm ball of radius `C`. -/
theorem norm_clippedMean_le {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) (z : Fin s → E) :
    ‖clippedMean C z‖ ≤ C := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [clippedMean_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hspos.le)]
  have hsum : ‖∑ i : Fin s, l2Clip C (z i)‖ ≤ ∑ i : Fin s, ‖l2Clip C (z i)‖ :=
    norm_sum_le _ _
  have hbound : ∑ i : Fin s, ‖l2Clip C (z i)‖ ≤ ∑ _i : Fin s, C :=
    Finset.sum_le_sum fun i _ ↦ norm_l2Clip_le hC (z i)
  have hcard : ∑ _i : Fin s, C = (s : ℝ) * C := by simp
  calc (s : ℝ)⁻¹ * ‖∑ i : Fin s, l2Clip C (z i)‖
      ≤ (s : ℝ)⁻¹ * ((s : ℝ) * C) :=
        mul_le_mul_of_nonneg_left (hsum.trans (hbound.trans_eq hcard)) (inv_nonneg.mpr hspos.le)
    _ = C := inv_mul_cancel_left₀ hspos.ne' C

/-- $\ell_2$-sensitivity of the clipped sample mean on adjacent datasets differing in at most
one coordinate. -/
theorem norm_clippedMean_sub_le_of_adjacent {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C)
    {z z' : Fin s → E} (hadj : InformationTheory.AdjacentDatasets z z') :
    ‖clippedMean C z - clippedMean C z'‖ ≤ 2 * C / (s : ℝ) := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  obtain ⟨i₀, hi₀⟩ := (InformationTheory.adjacentDatasets_iff z z').mp hadj
  rw [clippedMean_def, clippedMean_def, ← smul_sub, ← Finset.sum_sub_distrib]
  have hsingle :
      ∑ i : Fin s, (l2Clip C (z i) - l2Clip C (z' i)) = l2Clip C (z i₀) - l2Clip C (z' i₀) := by
    refine Finset.sum_eq_single i₀ ?_ (fun h ↦ absurd (Finset.mem_univ i₀) h)
    intro i _ hi
    rw [hi₀ i hi, sub_self]
  rw [hsingle, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hspos.le)]
  have hdiff : ‖l2Clip C (z i₀) - l2Clip C (z' i₀)‖ ≤ 2 * C := by
    calc ‖l2Clip C (z i₀) - l2Clip C (z' i₀)‖
        ≤ ‖l2Clip C (z i₀)‖ + ‖l2Clip C (z' i₀)‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (norm_l2Clip_le hC _) (norm_l2Clip_le hC _)
      _ = 2 * C := by ring
  calc (s : ℝ)⁻¹ * ‖l2Clip C (z i₀) - l2Clip C (z' i₀)‖
      ≤ (s : ℝ)⁻¹ * (2 * C) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hspos.le)
    _ = 2 * C / (s : ℝ) := by rw [div_eq_inv_mul]

/-- Isotropic multivariate Gaussian mechanism centered at the clipped sample mean with
coordinate noise standard deviation `σ`. -/
noncomputable def gaussianClippedMean {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (C σ : ℝ) (z : Fin s → EuclideanSpace ℝ ι) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (clippedMean C z) ((σ ^ 2) • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `gaussianClippedMean`. -/
lemma gaussianClippedMean_def {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (C σ : ℝ) (z : Fin s → EuclideanSpace ℝ ι) :
    gaussianClippedMean C σ z =
      ProbabilityTheory.multivariateGaussian (clippedMean C z) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) :=
  by rfl

/-- `gaussianClippedMean C σ z` is a probability measure. -/
instance isProbabilityMeasure_gaussianClippedMean {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ℕ}
    (C σ : ℝ) (z : Fin s → EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (gaussianClippedMean C σ z) := by
  rw [gaussianClippedMean_def]
  infer_instance

end ClippedMean

/-! ### Section 3: Second Moment of the Isotropic Multivariate Gaussian -/

section IsotropicGaussian

/-- Exact second moment of the centered isotropic multivariate Gaussian distribution
`N(0, σ² I)` on `EuclideanSpace ℝ ι`. -/
theorem integral_norm_sq_multivariateGaussian_zero_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂(ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
      ((σ ^ 2) • (1 : Matrix ι ι ℝ))) = (Fintype.card ι : ℝ) * σ ^ 2 := by
  set μ : Measure (EuclideanSpace ℝ ι) :=
    ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ))
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmem : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 μ :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hcoord_int : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x i‖ ^ 2) μ := by
    intro i
    have hle : ∀ x : EuclideanSpace ℝ ι, ‖‖x i‖ ^ 2‖ ≤ ‖x‖ ^ 2 := by
      intro x
      rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
    refine hmem.norm.integrable_sq.mono' ?_ (Filter.Eventually.of_forall hle)
    exact ((continuous_norm.comp (EuclideanSpace.proj i).continuous).pow 2).aestronglyMeasurable
  have hcoord_eq : ∀ i : ι, ∫ x : EuclideanSpace ℝ ι, ‖x i‖ ^ 2 ∂μ = σ ^ 2 := by
    intro i
    have hmean : ∫ x : EuclideanSpace ℝ ι, x i ∂μ = 0 := by
      have hcomm :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).integral_comp_comm
          (hmem.integrable one_le_two)
      have hid : ∫ x : EuclideanSpace ℝ ι, x ∂μ = 0 :=
        ProbabilityTheory.integral_id_multivariateGaussian
      simpa [hid] using hcomm
    have hvar : Var[fun x : EuclideanSpace ℝ ι ↦ x i; μ] = σ ^ 2 := by
      simpa [Matrix.smul_apply, Matrix.one_apply_eq] using
        ProbabilityTheory.variance_eval_multivariateGaussian hS i
    have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i) μ :=
      (EuclideanSpace.proj i).continuous.measurable.aemeasurable
    have hveq : Var[fun x : EuclideanSpace ℝ ι ↦ x i; μ] =
        ∫ x : EuclideanSpace ℝ ι, (x i - ∫ y, y i ∂μ) ^ 2 ∂μ :=
      ProbabilityTheory.variance_eq_integral hmeas
    rw [hmean] at hveq
    have hsq : (fun x : EuclideanSpace ℝ ι ↦ ‖x i‖ ^ 2) = fun x ↦ (x i - 0) ^ 2 := by
      ext x
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, ← hveq, hvar]
  calc ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂μ
      = ∫ x : EuclideanSpace ℝ ι, ∑ i : ι, ‖x i‖ ^ 2 ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          exact EuclideanSpace.norm_sq_eq x
    _ = ∑ i : ι, ∫ x : EuclideanSpace ℝ ι, ‖x i‖ ^ 2 ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i
    _ = ∑ _i : ι, σ ^ 2 := Finset.sum_congr rfl fun i _ ↦ hcoord_eq i
    _ = (Fintype.card ι : ℝ) * σ ^ 2 := by simp

end IsotropicGaussian

/-! ### Section 4: Barber–Duchi Clipping Bias Bounds -/

section ClippingBias

private lemma one_add_mul_sub_one_le_rpow {t k : ℝ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    1 + k * (t - 1) ≤ t ^ k := by
  let f : ℝ → ℝ := fun u ↦ u ^ k - 1 - k * (u - 1)
  have hderiv : ∀ u ∈ Set.Ici (1 : ℝ), HasDerivAt f (k * u ^ (k - 1) - k) u := by
    intro u hu
    have hupos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ k) (k * u ^ (k - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hupos.ne')
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ k - 1) (k * u ^ (k - 1)) u := h1.sub_const 1
    have h3 : HasDerivAt (fun x : ℝ ↦ k * (x - 1)) k u := by
      simpa using ((hasDerivAt_id u).sub_const 1).const_mul k
    exact h2.sub h3
  have hmono : MonotoneOn f (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu ↦
        (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu1 : 1 ≤ u := interior_subset hu
      rw [(hderiv u hu1).deriv]
      have hrpow : (1 : ℝ) ≤ u ^ (k - 1) := Real.one_le_rpow hu1 (sub_nonneg.mpr hk)
      nlinarith
  have hle : f 1 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [f, Real.one_rpow, sub_self, mul_zero] at hle
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise Barber–Duchi clipping error bound for any `k ≥ 2` and `C > 0`. -/
theorem norm_l2Clip_sub_le_rpow_div {C k : ℝ} (hC : 0 < C) (hk : 2 ≤ k) (z : E) :
    ‖l2Clip C z - z‖ ≤ ‖z‖ ^ k / ((k - 1) * C ^ (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  have hden : 0 < (k - 1) * C ^ (k - 1) := mul_pos hk1 (Real.rpow_pos_of_pos hC _)
  by_cases hz : ‖z‖ ≤ C
  · rw [l2Clip_of_norm_le hz, sub_self, norm_zero]
    exact div_nonneg (Real.rpow_nonneg (norm_nonneg z) k) hden.le
  · have hgt : C < ‖z‖ := not_le.mp hz
    rw [norm_l2Clip_sub_self hC.le z, max_eq_right (sub_nonneg.mpr hgt.le)]
    set t : ℝ := ‖z‖ / C
    have ht : 1 ≤ t := (one_le_div hC).mpr hgt.le
    have hbern : 1 + k * (t - 1) ≤ t ^ k := one_add_mul_sub_one_le_rpow ht (by linarith)
    have hstep : (k - 1) * (t - 1) ≤ t ^ k := by nlinarith
    have hz_eq : ‖z‖ = t * C := by simp [t, div_mul_cancel₀ _ hC.ne']
    have hpow : ‖z‖ ^ k = t ^ k * C ^ k := by
      rw [hz_eq, Real.mul_rpow (by linarith) hC.le]
    have hCpow : C ^ k = C * C ^ (k - 1) := by
      rw [← Real.rpow_one_add' hC.le (by linarith)]
      ring_nf
    rw [le_div_iff₀ hden, hpow, hCpow]
    have hsub : ‖z‖ - C = C * (t - 1) := by rw [hz_eq]; ring
    rw [hsub]
    have hCpos : 0 < C * C ^ (k - 1) := mul_pos hC (Real.rpow_pos_of_pos hC _)
    have hmul : (k - 1) * (t - 1) * (C * C ^ (k - 1)) ≤ t ^ k * (C * C ^ (k - 1)) :=
      mul_le_mul_of_nonneg_right hstep hCpos.le
    linarith

/-- Expected norm of the clipping error bounded in terms of the `k`-th moment. -/
theorem integral_norm_l2Clip_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C k rPow : ℝ} (hC : 0 < C) (hk : 2 ≤ k) {X : Ω → E}
    (hXk : Integrable (fun ω ↦ ‖X ω‖ ^ k) P)
    (hdiff : Integrable (fun ω ↦ ‖l2Clip C (X ω) - X ω‖) P)
    (hbound : ∫ ω, ‖X ω‖ ^ k ∂P ≤ rPow) :
    ∫ ω, ‖l2Clip C (X ω) - X ω‖ ∂P ≤ rPow / ((k - 1) * C ^ (k - 1)) := by
  have hk1 : 0 < k - 1 := by linarith
  have hden : 0 < (k - 1) * C ^ (k - 1) := mul_pos hk1 (Real.rpow_pos_of_pos hC _)
  calc ∫ ω, ‖l2Clip C (X ω) - X ω‖ ∂P
      ≤ ∫ ω, ‖X ω‖ ^ k / ((k - 1) * C ^ (k - 1)) ∂P :=
        integral_mono hdiff (hXk.div_const _) fun ω ↦
          norm_l2Clip_sub_le_rpow_div hC hk (X ω)
    _ = (∫ ω, ‖X ω‖ ^ k ∂P) / ((k - 1) * C ^ (k - 1)) := integral_div _ _
    _ ≤ rPow / ((k - 1) * C ^ (k - 1)) :=
        div_le_div_of_nonneg_right hbound hden.le

/-- Jensen / triangle inequality bound for the clipping bias of a single random vector. -/
theorem norm_integral_l2Clip_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {C : ℝ} {X : Ω → E} (hclip : Integrable (fun ω ↦ l2Clip C (X ω)) P) (hX : Integrable X P) :
    ‖∫ ω, l2Clip C (X ω) ∂P - ∫ ω, X ω ∂P‖ ≤ ∫ ω, ‖l2Clip C (X ω) - X ω‖ ∂P := by
  rw [← integral_sub hclip hX]
  exact norm_integral_le_integral_norm _

/-- Combined Barber–Duchi clipping bias bound for a single random vector with bounded `k`-th
moment. -/
theorem norm_integral_l2Clip_sub_le_rpow_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C k rPow : ℝ} (hC : 0 < C) (hk : 2 ≤ k) {X : Ω → E}
    (hX : Integrable X P) (hXk : Integrable (fun ω ↦ ‖X ω‖ ^ k) P)
    (hbound : ∫ ω, ‖X ω‖ ^ k ∂P ≤ rPow) :
    ‖∫ ω, l2Clip C (X ω) ∂P - ∫ ω, X ω ∂P‖ ≤ rPow / ((k - 1) * C ^ (k - 1)) := by
  have hclip : Integrable (fun ω ↦ l2Clip C (X ω)) P :=
    integrable_l2Clip hC.le hX.aestronglyMeasurable
  exact (norm_integral_l2Clip_sub_le hclip hX).trans
    (integral_norm_l2Clip_sub_le hC hk hXk (hclip.sub hX).norm hbound)

/-- Expected distance between the clipped sample mean and the unclipped sample mean is bounded
by `rPow / ((k - 1) * C ^ (k - 1))`. -/
theorem integral_norm_clippedMean_sub_sampleMean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {C k rPow : ℝ}
    (hC : 0 < C) (hk : 2 ≤ k) {z : Fin s → Ω → E}
    (hz : ∀ i, Integrable (z i) P)
    (hzk : ∀ i, Integrable (fun ω ↦ ‖z i ω‖ ^ k) P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ k ∂P ≤ rPow) :
    ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω‖ ∂P ≤
      rPow / ((k - 1) * C ^ (k - 1)) := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hclip : ∀ i, Integrable (fun ω ↦ l2Clip C (z i ω)) P := fun i ↦
    integrable_l2Clip hC.le (hz i).aestronglyMeasurable
  have hdiff_i : ∀ i, Integrable (fun ω ↦ ‖l2Clip C (z i ω) - z i ω‖) P := fun i ↦
    ((hclip i).sub (hz i)).norm
  have hcm : Integrable (fun ω ↦ clippedMean C (fun i ↦ z i ω)) P := by
    have heq : (fun ω ↦ clippedMean C (fun i ↦ z i ω)) =
        (s : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin s, l2Clip C (z i ω) := by
      ext ω; simp [clippedMean_def]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hclip i).smul (s : ℝ)⁻¹
  have hsm : Integrable (fun ω ↦ (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hz i).smul (s : ℝ)⁻¹
  have hpt : ∀ ω, ‖clippedMean C (fun i ↦ z i ω) - (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω‖ ≤
      (s : ℝ)⁻¹ * ∑ i : Fin s, ‖l2Clip C (z i ω) - z i ω‖ := by
    intro ω
    rw [clippedMean_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hspos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hspos.le)
  calc ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω‖ ∂P
      ≤ ∫ ω, (s : ℝ)⁻¹ * ∑ i : Fin s, ‖l2Clip C (z i ω) - z i ω‖ ∂P :=
        integral_mono (hcm.sub hsm).norm
          ((integrable_finsetSum Finset.univ fun i _ ↦ hdiff_i i).const_mul _) hpt
    _ = (s : ℝ)⁻¹ * ∑ i : Fin s, ∫ ω, ‖l2Clip C (z i ω) - z i ω‖ ∂P := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hdiff_i i]
    _ ≤ (s : ℝ)⁻¹ * ∑ _i : Fin s, (rPow / ((k - 1) * C ^ (k - 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hspos.le)
        exact Finset.sum_le_sum fun i _ ↦
          integral_norm_l2Clip_sub_le hC hk (hzk i) (hdiff_i i) (hbound i)
    _ = rPow / ((k - 1) * C ^ (k - 1)) := by
        simp [inv_mul_cancel_left₀ hspos.ne']

/-- Bias of the clipped sample mean bounded by expected distance to the unclipped sample mean. -/
theorem norm_integral_clippedMean_sub_le_integral_norm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C)
    {z : Fin s → Ω → E} {ν : E} (hz : ∀ i, Integrable (z i) P)
    (hmean : ∀ i, ∫ ω, z i ω ∂P = ν) :
    ‖(∫ ω, clippedMean C (fun i ↦ z i ω) ∂P) - ν‖ ≤
      ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω‖ ∂P := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hclip : ∀ i, Integrable (fun ω ↦ l2Clip C (z i ω)) P := fun i ↦
    integrable_l2Clip hC (hz i).aestronglyMeasurable
  have hcm : Integrable (fun ω ↦ clippedMean C (fun i ↦ z i ω)) P := by
    have heq : (fun ω ↦ clippedMean C (fun i ↦ z i ω)) =
        (s : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin s, l2Clip C (z i ω) := by
      ext ω; simp [clippedMean_def]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ hclip i).smul (s : ℝ)⁻¹
  have hsm : Integrable (fun ω ↦ (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hz i).smul (s : ℝ)⁻¹
  have hν : ∫ ω, (s : ℝ)⁻¹ • ∑ i : Fin s, z i ω ∂P = ν := by
    rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ hz i]
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
  rw [← hν, ← integral_sub hcm hsm]
  exact norm_integral_le_integral_norm _

/-- Barber–Duchi bias bound for the clipped sample mean of `s` samples with common mean `ν`
and bounded `k`-th moment. -/
theorem norm_integral_clippedMean_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {C k rPow : ℝ} (hC : 0 < C) (hk : 2 ≤ k)
    {z : Fin s → Ω → E} {ν : E} (hz : ∀ i, Integrable (z i) P)
    (hmean : ∀ i, ∫ ω, z i ω ∂P = ν)
    (hzk : ∀ i, Integrable (fun ω ↦ ‖z i ω‖ ^ k) P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ k ∂P ≤ rPow) :
    ‖(∫ ω, clippedMean C (fun i ↦ z i ω) ∂P) - ν‖ ≤ rPow / ((k - 1) * C ^ (k - 1)) :=
  (norm_integral_clippedMean_sub_le_integral_norm hs hC.le hz hmean).trans
    (integral_norm_clippedMean_sub_sampleMean_le hs hC hk hz hzk hbound)

/-- Additive zero-mean noise does not change the bias of the clipped sample mean. -/
theorem norm_integral_noisyClippedMean_sub_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : ℕ} {C : ℝ} (hC : 0 ≤ C) {z : Fin s → Ω → E} {N : Ω → E} {ν : E}
    (hz : ∀ i, AEStronglyMeasurable (z i) P) (hN : Integrable N P) (hN0 : ∫ ω, N ω ∂P = 0) :
    ‖(∫ ω, (clippedMean C (fun i ↦ z i ω) + N ω) ∂P) - ν‖ =
      ‖(∫ ω, clippedMean C (fun i ↦ z i ω) ∂P) - ν‖ := by
  have hcm : Integrable (fun ω ↦ clippedMean C (fun i ↦ z i ω)) P := by
    have heq : (fun ω ↦ clippedMean C (fun i ↦ z i ω)) =
        (s : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin s, l2Clip C (z i ω) := by
      ext ω; simp [clippedMean_def]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ integrable_l2Clip hC (hz i)).smul (s : ℝ)⁻¹
  rw [integral_add hcm hN, hN0, add_zero]

/-- Barber–Duchi bias bound for the noisy clipped sample mean with additive zero-mean noise. -/
theorem norm_integral_noisyClippedMean_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {C k rPow : ℝ} (hC : 0 < C) (hk : 2 ≤ k)
    {z : Fin s → Ω → E} {N : Ω → E} {ν : E}
    (hz : ∀ i, Integrable (z i) P)
    (hmean : ∀ i, ∫ ω, z i ω ∂P = ν)
    (hzk : ∀ i, Integrable (fun ω ↦ ‖z i ω‖ ^ k) P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ k ∂P ≤ rPow)
    (hN : Integrable N P) (hN0 : ∫ ω, N ω ∂P = 0) :
    ‖(∫ ω, (clippedMean C (fun i ↦ z i ω) + N ω) ∂P) - ν‖ ≤
      rPow / ((k - 1) * C ^ (k - 1)) := by
  rw [norm_integral_noisyClippedMean_sub_eq hC.le (fun i ↦ (hz i).aestronglyMeasurable) hN hN0]
  exact norm_integral_clippedMean_sub_le hs hC hk hz hmean hzk hbound

end ClippingBias

/-! ### Section 5: Variance Contraction and Noisy Clipped Mean Variance Bound -/

section VarianceContraction

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parallel-axis identity for the Hilbert-space variance `E‖Y - E[Y]‖² = E‖Y‖² - ‖E[Y]‖²`. -/
theorem integral_norm_sub_mean_sq_eq_sub_norm_sq [IsProbabilityMeasure P] {Y : Ω → H}
    (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P = (∫ ω, ‖Y ω‖ ^ 2 ∂P) - ‖∫ ω', Y ω' ∂P‖ ^ 2 := by
  set μ : H := ∫ ω', Y ω' ∂P
  have hYint : Integrable Y P := hY.integrable one_le_two
  have hsq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.norm.integrable_sq
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪Y ω, μ⟫_ℝ) P := by
    have h1 : Integrable (fun ω ↦ ⟪μ, Y ω⟫_ℝ) P :=
      (innerSL ℝ μ).integrable_comp hYint
    have h2 : (fun ω ↦ 2 * ⟪Y ω, μ⟫_ℝ) = fun ω ↦ 2 * ⟪μ, Y ω⟫_ℝ := by
      ext ω; rw [real_inner_comm]
    rw [h2]
    exact h1.const_mul 2
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, μ⟫_ℝ) P := hsq.sub hinner_int
  have hconst : Integrable (fun _ : Ω ↦ ‖μ‖ ^ 2) P := integrable_const _
  have hexp : ∀ ω, ‖Y ω - μ‖ ^ 2 = ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, μ⟫_ℝ + ‖μ‖ ^ 2 := fun ω ↦
    norm_sub_sq_real (Y ω) μ
  calc ∫ ω, ‖Y ω - μ‖ ^ 2 ∂P
      = ∫ ω, (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, μ⟫_ℝ + ‖μ‖ ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexp)
    _ = (∫ ω, ‖Y ω‖ ^ 2 ∂P) - (∫ ω, 2 * ⟪Y ω, μ⟫_ℝ ∂P) + ∫ _ω, ‖μ‖ ^ 2 ∂P := by
          rw [integral_add hsub hconst, integral_sub hsq hinner_int]
    _ = (∫ ω, ‖Y ω‖ ^ 2 ∂P) - 2 * ⟪μ, μ⟫_ℝ + ‖μ‖ ^ 2 := by
          rw [integral_const_mul, integral_const]
          have hin : ∫ ω, ⟪Y ω, μ⟫_ℝ ∂P = ⟪μ, μ⟫_ℝ := by
            have : (fun ω ↦ ⟪Y ω, μ⟫_ℝ) = fun ω ↦ ⟪μ, Y ω⟫_ℝ := by
              ext ω; rw [real_inner_comm]
            rw [this, integral_inner hYint μ]
          simp [hin]
    _ = (∫ ω, ‖Y ω‖ ^ 2 ∂P) - ‖μ‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma integrable_norm_sub_sq_prod [IsProbabilityMeasure P] {Y : Ω → H}
    (hY : MemLp Y 2 P) :
    Integrable (fun p : Ω × Ω ↦ ‖Y p.1 - Y p.2‖ ^ 2) (P.prod P) := by
  have hsq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.norm.integrable_sq
  have h1 : Integrable (fun p : Ω × Ω ↦ ‖Y p.1‖ ^ 2) (P.prod P) := hsq.comp_fst P
  have h2 : Integrable (fun p : Ω × Ω ↦ ‖Y p.2‖ ^ 2) (P.prod P) := hsq.comp_snd P
  have hdom : Integrable (fun p : Ω × Ω ↦ 2 * ‖Y p.1‖ ^ 2 + 2 * ‖Y p.2‖ ^ 2) (P.prod P) :=
    (h1.const_mul 2).add (h2.const_mul 2)
  have hmeas : AEStronglyMeasurable (fun p : Ω × Ω ↦ ‖Y p.1 - Y p.2‖ ^ 2) (P.prod P) :=
    (((hY.aestronglyMeasurable.comp_fst).sub (hY.aestronglyMeasurable.comp_snd)).norm).pow 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have htri : ‖Y p.1 - Y p.2‖ ≤ ‖Y p.1‖ + ‖Y p.2‖ := norm_sub_le _ _
  nlinarith [norm_nonneg (Y p.1 - Y p.2), sq_nonneg (‖Y p.1‖ - ‖Y p.2‖)]

/-- Symmetrization identity `E‖Y - E[Y]‖² = (1 / 2) E‖Y₁ - Y₂‖²` for an independent copy pair
`(Y₁, Y₂)` on the product probability space `P.prod P`. -/
theorem integral_norm_sub_mean_sq_eq_half_prod [IsProbabilityMeasure P] {Y : Ω → H}
    (hY : MemLp Y 2 P) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P =
      (1 / 2 : ℝ) * ∫ p : Ω × Ω, ‖Y p.1 - Y p.2‖ ^ 2 ∂(P.prod P) := by
  set μ : H := ∫ ω', Y ω' ∂P
  have hYint : Integrable Y P := hY.integrable one_le_two
  have hsq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := hY.norm.integrable_sq
  have h1 : Integrable (fun p : Ω × Ω ↦ ‖Y p.1‖ ^ 2) (P.prod P) := hsq.comp_fst P
  have h2 : Integrable (fun p : Ω × Ω ↦ ‖Y p.2‖ ^ 2) (P.prod P) := hsq.comp_snd P
  have hinner : Integrable (fun p : Ω × Ω ↦ ⟪Y p.1, Y p.2⟫_ℝ) (P.prod P) := by
    have hdom : Integrable (fun p : Ω × Ω ↦ ‖Y p.1‖ * ‖Y p.2‖) (P.prod P) :=
      hYint.norm.mul_prod hYint.norm
    have hmeas : AEStronglyMeasurable (fun p : Ω × Ω ↦ ⟪Y p.1, Y p.2⟫_ℝ) (P.prod P) :=
      continuous_inner.comp_aestronglyMeasurable
        ((hY.aestronglyMeasurable.comp_fst).prodMk (hY.aestronglyMeasurable.comp_snd))
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (Y p.1) (Y p.2)
  have hsub : Integrable (fun p : Ω × Ω ↦ ‖Y p.1‖ ^ 2 - 2 * ⟪Y p.1, Y p.2⟫_ℝ) (P.prod P) :=
    h1.sub (hinner.const_mul 2)
  have hprod_eval :
      ∫ p : Ω × Ω, ‖Y p.1 - Y p.2‖ ^ 2 ∂(P.prod P) =
        2 * (∫ ω, ‖Y ω‖ ^ 2 ∂P) - 2 * ‖μ‖ ^ 2 := by
    have hexp : ∀ p : Ω × Ω, ‖Y p.1 - Y p.2‖ ^ 2 =
        ‖Y p.1‖ ^ 2 - 2 * ⟪Y p.1, Y p.2⟫_ℝ + ‖Y p.2‖ ^ 2 := fun p ↦ norm_sub_sq_real _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_add hsub h2, integral_sub h1 (hinner.const_mul 2),
      integral_const_mul]
    have hint1 : ∫ p : Ω × Ω, ‖Y p.1‖ ^ 2 ∂(P.prod P) = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
      rw [integral_prod _ h1]
      simp
    have hint2 : ∫ p : Ω × Ω, ‖Y p.2‖ ^ 2 ∂(P.prod P) = ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
      rw [integral_prod _ h2]
      simp
    have hint3 : ∫ p : Ω × Ω, ⟪Y p.1, Y p.2⟫_ℝ ∂(P.prod P) = ‖μ‖ ^ 2 := by
      rw [integral_prod _ hinner]
      have hslice : (fun ω₁ ↦ ∫ ω₂, ⟪Y ω₁, Y ω₂⟫_ℝ ∂P) = fun ω₁ ↦ ⟪Y ω₁, μ⟫_ℝ := by
        ext ω₁
        exact integral_inner hYint (Y ω₁)
      rw [hslice]
      have hcomm : (fun ω₁ ↦ ⟪Y ω₁, μ⟫_ℝ) = fun ω₁ ↦ ⟪μ, Y ω₁⟫_ℝ := by
        ext ω₁; rw [real_inner_comm]
      rw [hcomm, integral_inner hYint μ, real_inner_self_eq_norm_sq]
    rw [hint1, hint2, hint3]
    ring
  rw [integral_norm_sub_mean_sq_eq_sub_norm_sq hY, hprod_eval]
  ring

/-- Barber–Duchi variance contraction: Euclidean-ball clipping does not increase the
variance `E‖· - E[·]‖²` of any square-integrable Hilbert-space random vector. -/
theorem integral_norm_l2Clip_sub_mean_sq_le [IsProbabilityMeasure P] {C : ℝ} (hC : 0 ≤ C)
    {X : Ω → H} (hX : MemLp X 2 P) :
    ∫ ω, ‖l2Clip C (X ω) - ∫ ω', l2Clip C (X ω') ∂P‖ ^ 2 ∂P ≤
      ∫ ω, ‖X ω - ∫ ω', X ω' ∂P‖ ^ 2 ∂P := by
  have hclip : MemLp (fun ω ↦ l2Clip C (X ω)) 2 P :=
    memLp_two_l2Clip hC hX.aestronglyMeasurable
  rw [integral_norm_sub_mean_sq_eq_half_prod hclip, integral_norm_sub_mean_sq_eq_half_prod hX]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (integrable_norm_sub_sq_prod hclip) (integrable_norm_sub_sq_prod hX)
    fun p ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_l2Clip_sub_le hC (X p.1) (X p.2)) 2

/-- Clipped variance is bounded above by the raw second moment `E‖X‖²`. -/
theorem integral_norm_l2Clip_sub_mean_sq_le_second_moment [IsProbabilityMeasure P] {C : ℝ}
    (hC : 0 ≤ C) {X : Ω → H} (hX : MemLp X 2 P) :
    ∫ ω, ‖l2Clip C (X ω) - ∫ ω', l2Clip C (X ω') ∂P‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω‖ ^ 2 ∂P := by
  refine (integral_norm_l2Clip_sub_mean_sq_le hC hX).trans ?_
  rw [integral_norm_sub_mean_sq_eq_sub_norm_sq hX]
  linarith [sq_nonneg ‖∫ ω', X ω' ∂P‖]

omit [CompleteSpace H] in
private lemma integrable_inner_of_memLp_two {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) P :=
    continuous_inner.comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hY.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ (‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2) / 2) P :=
    (hX.norm.integrable_sq.add hY.norm.integrable_sq).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫_ℝ| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm (X ω) (Y ω)
  nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖)]

omit [CompleteSpace H] in
private lemma integral_norm_sum_sq_of_uncorrelated {ι : Type*} [Fintype ι] {W : ι → Ω → H}
    (hW : ∀ i, MemLp (W i) 2 P)
    (horth : ∀ i j, i ≠ j → ∫ ω, ⟪W i ω, W j ω⟫_ℝ ∂P = 0) :
    ∫ ω, ‖∑ i : ι, W i ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖W i ω‖ ^ 2 ∂P := by
  have hinner : ∀ i j, Integrable (fun ω ↦ ⟪W i ω, W j ω⟫_ℝ) P := fun i j ↦
    integrable_inner_of_memLp_two (hW i) (hW j)
  have hexp : ∀ ω, ‖∑ i : ι, W i ω‖ ^ 2 = ∑ i : ι, ∑ j : ι, ⟪W i ω, W j ω⟫_ℝ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact inner_sum _ _ _
  calc ∫ ω, ‖∑ i : ι, W i ω‖ ^ 2 ∂P
      = ∫ ω, ∑ i : ι, ∑ j : ι, ⟪W i ω, W j ω⟫_ℝ ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexp)
    _ = ∑ i : ι, ∑ j : ι, ∫ ω, ⟪W i ω, W j ω⟫_ℝ ∂P := by
          rw [integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦ hinner i j]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact integral_finsetSum Finset.univ fun j _ ↦ hinner i j
    _ = ∑ i : ι, ∫ ω, ‖W i ω‖ ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            exact real_inner_self_eq_norm_sq (W i ω)
          · intro j _ hji
            exact horth i j hji.symm
          · intro hi
            exact absurd (Finset.mem_univ i) hi

/-- Variance bound for the clipped sample mean when the centered clipped observations are
pairwise uncorrelated in `H`. -/
theorem integral_norm_clippedMean_sub_mean_sq_le_of_uncorrelated [IsProbabilityMeasure P]
    {s : ℕ} (hs : 0 < s) {C r2 : ℝ} (hC : 0 ≤ C) {z : Fin s → Ω → H}
    (hz : ∀ i, MemLp (z i) 2 P)
    (horth : ∀ i j, i ≠ j →
      ∫ ω, ⟪l2Clip C (z i ω) - ∫ ω', l2Clip C (z i ω') ∂P,
        l2Clip C (z j ω) - ∫ ω', l2Clip C (z j ω') ∂P⟫_ℝ ∂P = 0)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ 2 ∂P ≤ r2) :
    ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P‖ ^ 2 ∂P ≤
      r2 / (s : ℝ) := by
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hclip : ∀ i, MemLp (fun ω ↦ l2Clip C (z i ω)) 2 P := fun i ↦
    memLp_two_l2Clip hC (hz i).aestronglyMeasurable
  let W : Fin s → Ω → H := fun i ω ↦ l2Clip C (z i ω) - ∫ ω', l2Clip C (z i ω') ∂P
  have hW : ∀ i, MemLp (W i) 2 P := fun i ↦ (hclip i).sub (memLp_const _)
  have hmean_cm :
      ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P =
        (s : ℝ)⁻¹ • ∑ i : Fin s, ∫ ω', l2Clip C (z i ω') ∂P := by
    simp only [clippedMean_def]
    rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ (hclip i).integrable one_le_two]
  have hrew : ∀ ω,
      ‖clippedMean C (fun i ↦ z i ω) - ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P‖ ^ 2 =
        ((s : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin s, W i ω‖ ^ 2 := by
    intro ω
    rw [clippedMean_def, hmean_cm, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hspos.le), mul_pow, inv_pow]
  calc ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P‖ ^ 2 ∂P
      = ∫ ω, ((s : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin s, W i ω‖ ^ 2 ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hrew)
    _ = ((s : ℝ) ^ 2)⁻¹ * ∫ ω, ‖∑ i : Fin s, W i ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ = ((s : ℝ) ^ 2)⁻¹ * ∑ i : Fin s, ∫ ω, ‖W i ω‖ ^ 2 ∂P := by
          rw [integral_norm_sum_sq_of_uncorrelated hW horth]
    _ ≤ ((s : ℝ) ^ 2)⁻¹ * ∑ _i : Fin s, r2 := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
          exact Finset.sum_le_sum fun i _ ↦
            (integral_norm_l2Clip_sub_mean_sq_le_second_moment hC (hz i)).trans (hbound i)
    _ = r2 / (s : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hspos.ne']

/-- Variance bound `r₂ / s` for the clipped sample mean of independent observations with
second moment at most `r₂`. -/
theorem integral_norm_clippedMean_sub_mean_sq_le [MeasurableSpace H] [BorelSpace H]
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {C r2 : ℝ} (hC : 0 ≤ C) {z : Fin s → Ω → H}
    (hindep : ProbabilityTheory.iIndepFun z P)
    (hz : ∀ i, MemLp (z i) 2 P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ 2 ∂P ≤ r2) :
    ∫ ω, ‖clippedMean C (fun i ↦ z i ω) - ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P‖ ^ 2 ∂P ≤
      r2 / (s : ℝ) := by
  refine integral_norm_clippedMean_sub_mean_sq_le_of_uncorrelated hs hC hz ?_ hbound
  intro i j hij
  set μi : H := ∫ ω', l2Clip C (z i ω') ∂P
  set μj : H := ∫ ω', l2Clip C (z j ω') ∂P
  have hind_ij : IndepFun (fun ω ↦ l2Clip C (z i ω) - μi) (fun ω ↦ l2Clip C (z j ω) - μj) P :=
    (hindep.indepFun hij).comp
      ((measurable_l2Clip C).sub_const μi) ((measurable_l2Clip C).sub_const μj)
  have hci : Integrable (fun ω ↦ l2Clip C (z i ω)) P :=
    integrable_l2Clip hC (hz i).aestronglyMeasurable
  have hcj : Integrable (fun ω ↦ l2Clip C (z j ω)) P :=
    integrable_l2Clip hC (hz j).aestronglyMeasurable
  have hbilin :=
    hind_ij.integral_bilin (hci.sub (integrable_const μi)) (hcj.sub (integrable_const μj))
      (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
  have hzero_i : ∫ ω, (l2Clip C (z i ω) - μi) ∂P = 0 := by
    rw [integral_sub hci (integrable_const μi), integral_const]
    simp [μi]
  simp only [innerSL_apply_apply ℝ, hzero_i, inner_zero_left] at hbilin
  exact hbilin

omit [CompleteSpace H] in
/-- Adding zero-mean noise does not change the target mean in the variance integral of the noisy
clipped sample mean. -/
theorem integral_norm_noisyClippedMean_sub_mean_sq_eq [IsFiniteMeasure P] {s : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {z : Fin s → Ω → H} {N : Ω → H}
    (hz : ∀ i, AEStronglyMeasurable (z i) P) (hN : Integrable N P) (hN0 : ∫ ω, N ω ∂P = 0) :
    ∫ ω, ‖(clippedMean C (fun i ↦ z i ω) + N ω) -
        ∫ ω', (clippedMean C (fun i ↦ z i ω') + N ω') ∂P‖ ^ 2 ∂P =
      ∫ ω, ‖(clippedMean C (fun i ↦ z i ω) + N ω) -
        ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P‖ ^ 2 ∂P := by
  have hcm : Integrable (fun ω ↦ clippedMean C (fun i ↦ z i ω)) P := by
    have heq : (fun ω ↦ clippedMean C (fun i ↦ z i ω)) =
        (s : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin s, l2Clip C (z i ω) := by
      ext ω; simp [clippedMean_def]
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ integrable_l2Clip hC (hz i)).smul (s : ℝ)⁻¹
  rw [integral_add hcm hN, hN0, add_zero]

/-- Variance bound `noiseVar + r₂ / s` for the noisy clipped sample mean with independent
zero-mean additive noise `N`. -/
theorem integral_norm_noisyClippedMean_sub_mean_sq_le [MeasurableSpace H] [BorelSpace H]
    [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s) {C r2 noiseVar : ℝ} (hC : 0 ≤ C)
    {z : Fin s → Ω → H} {N : Ω → H}
    (hindep : ProbabilityTheory.iIndepFun z P)
    (hnoise_indep : IndepFun (fun ω ↦ clippedMean C (fun i ↦ z i ω)) N P)
    (hz : ∀ i, MemLp (z i) 2 P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ 2 ∂P ≤ r2)
    (hN : MemLp N 2 P) (hN0 : ∫ ω, N ω ∂P = 0) (hNvar : ∫ ω, ‖N ω‖ ^ 2 ∂P ≤ noiseVar) :
    ∫ ω, ‖(clippedMean C (fun i ↦ z i ω) + N ω) -
        ∫ ω', (clippedMean C (fun i ↦ z i ω') + N ω') ∂P‖ ^ 2 ∂P ≤
      noiseVar + r2 / (s : ℝ) := by
  have hclip : ∀ i, MemLp (fun ω ↦ l2Clip C (z i ω)) 2 P := fun i ↦
    memLp_two_l2Clip hC (hz i).aestronglyMeasurable
  have hcm_lp : MemLp (fun ω ↦ clippedMean C (fun i ↦ z i ω)) 2 P := by
    have heq : (fun ω ↦ clippedMean C (fun i ↦ z i ω)) =
        (s : ℝ)⁻¹ • fun ω ↦ ∑ i : Fin s, l2Clip C (z i ω) := by
      ext ω; simp [clippedMean_def]
    rw [heq]
    exact (memLp_finsetSum Finset.univ fun i _ ↦ hclip i).const_smul (s : ℝ)⁻¹
  set μM : H := ∫ ω', clippedMean C (fun i ↦ z i ω') ∂P
  let M : Ω → H := fun ω ↦ clippedMean C (fun i ↦ z i ω) - μM
  have hM_lp : MemLp M 2 P := hcm_lp.sub (memLp_const μM)
  have hMN_indep : IndepFun M N P :=
    hnoise_indep.comp (measurable_id.sub_const μM) measurable_id
  have hcross : ∫ ω, ⟪M ω, N ω⟫_ℝ ∂P = 0 := by
    have hbilin :=
      hMN_indep.integral_bilin (hM_lp.integrable one_le_two) (hN.integrable one_le_two)
        (innerSL ℝ : H →L[ℝ] H →L[ℝ] ℝ)
    simp only [innerSL_apply_apply ℝ, hN0, inner_zero_right] at hbilin
    exact hbilin
  rw [integral_norm_noisyClippedMean_sub_mean_sq_eq hC
    (fun i ↦ (hz i).aestronglyMeasurable) (hN.integrable one_le_two) hN0]
  have hinner_int : Integrable (fun ω ↦ 2 * ⟪M ω, N ω⟫_ℝ) P :=
    (integrable_inner_of_memLp_two hM_lp hN).const_mul 2
  have hadd1 : Integrable (fun ω ↦ ‖M ω‖ ^ 2 + 2 * ⟪M ω, N ω⟫_ℝ) P :=
    hM_lp.norm.integrable_sq.add hinner_int
  have hexp : ∀ ω,
      ‖(clippedMean C (fun i ↦ z i ω) + N ω) - μM‖ ^ 2 =
        ‖M ω‖ ^ 2 + 2 * ⟪M ω, N ω⟫_ℝ + ‖N ω‖ ^ 2 := by
    intro ω
    have hrew : (clippedMean C (fun i ↦ z i ω) + N ω) - μM = M ω + N ω := by
      simp [M]; abel
    rw [hrew, norm_add_sq_real]
  calc ∫ ω, ‖(clippedMean C (fun i ↦ z i ω) + N ω) - μM‖ ^ 2 ∂P
      = ∫ ω, (‖M ω‖ ^ 2 + 2 * ⟪M ω, N ω⟫_ℝ + ‖N ω‖ ^ 2) ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall hexp)
    _ = (∫ ω, ‖M ω‖ ^ 2 ∂P) + (∫ ω, 2 * ⟪M ω, N ω⟫_ℝ ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P := by
          rw [integral_add hadd1 hN.norm.integrable_sq,
            integral_add hM_lp.norm.integrable_sq hinner_int]
    _ = (∫ ω, ‖M ω‖ ^ 2 ∂P) + ∫ ω, ‖N ω‖ ^ 2 ∂P := by
          rw [integral_const_mul, hcross, mul_zero, add_zero]
    _ ≤ r2 / (s : ℝ) + noiseVar :=
          add_le_add (integral_norm_clippedMean_sub_mean_sq_le hs hC hindep hz hbound) hNvar
    _ = noiseVar + r2 / (s : ℝ) := add_comm _ _

/-- Specialization of the noisy clipped mean variance bound to isotropic multivariate Gaussian
noise `N ~ N(0, σ² I)` on `EuclideanSpace ℝ ι`, giving the bound `d * σ² + r₂ / s`. -/
theorem integral_norm_noisyClippedMean_sub_mean_sq_le_of_map_gaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] {s : ℕ} (hs : 0 < s)
    {C r2 σ : ℝ} (hC : 0 ≤ C) {z : Fin s → Ω → EuclideanSpace ℝ ι}
    {N : Ω → EuclideanSpace ℝ ι}
    (hindep : ProbabilityTheory.iIndepFun z P)
    (hnoise_indep : IndepFun (fun ω ↦ clippedMean C (fun i ↦ z i ω)) N P)
    (hz : ∀ i, MemLp (z i) 2 P)
    (hbound : ∀ i, ∫ ω, ‖z i ω‖ ^ 2 ∂P ≤ r2)
    (hN_meas : AEMeasurable N P)
    (hN_law : P.map N =
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ι)
        ((σ ^ 2) • (1 : Matrix ι ι ℝ))) :
    ∫ ω, ‖(clippedMean C (fun i ↦ z i ω) + N ω) -
        ∫ ω', (clippedMean C (fun i ↦ z i ω') + N ω') ∂P‖ ^ 2 ∂P ≤
      (Fintype.card ι : ℝ) * σ ^ 2 + r2 / (s : ℝ) := by
  have hgauss_lp : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2 (P.map N) := by
    rw [hN_law]
    exact ProbabilityTheory.IsGaussian.memLp_two_id
  have hN_lp : MemLp N 2 P := (memLp_map_measure_iff hgauss_lp.aestronglyMeasurable hN_meas).mp
    hgauss_lp
  have hN0 : ∫ ω, N ω ∂P = 0 := by
    have hmap := integral_map hN_meas (aestronglyMeasurable_id (μ := P.map N))
    dsimp only [id_eq] at hmap
    rw [hN_law, ProbabilityTheory.integral_id_multivariateGaussian] at hmap
    exact hmap.symm
  have hNvar : ∫ ω, ‖N ω‖ ^ 2 ∂P = (Fintype.card ι : ℝ) * σ ^ 2 := by
    have hmap := integral_map hN_meas
      ((continuous_norm.pow 2).aestronglyMeasurable (μ := P.map N))
    dsimp only [Pi.pow_apply] at hmap
    rw [hN_law, integral_norm_sq_multivariateGaussian_zero_smul_one σ] at hmap
    exact hmap.symm
  exact integral_norm_noisyClippedMean_sub_mean_sq_le hs hC hindep hnoise_indep hz hbound
    hN_lp hN0 hNvar.le

end VarianceContraction

/-! ### Section 6: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `l2Clip` on `EuclideanSpace ℝ (Fin 2)`: clipping `(3, 4)`
to radius `1` produces `(3 / 5, 4 / 5)`. -/
theorem l2Clip_fin2_witness :
    l2Clip (1 : ℝ) (WithLp.toLp 2 ![3, 4] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![3 / 5, 4 / 5] := by
  set z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
  have hnorm_sq : ‖z‖ ^ 2 = 25 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [z, Fin.sum_univ_two]
    norm_num
  have hnorm : ‖z‖ = 5 := by
    have h5 : (5 : ℝ) ^ 2 = 25 := by norm_num
    nlinarith [norm_nonneg z]
  rw [l2Clip_of_norm_gt (by rw [hnorm]; norm_num)]
  ext i
  fin_cases i <;> simp [z, hnorm] <;> norm_num

/-- Sharpness witness distinguishing bias `‖E[ν̂] - ν‖` from expected distance `E‖ν̂ - ν‖`:
for `d = 1`, `s = 1`, `k = 2`, `C = 10`, and a Rademacher sample `±1` on `Bool`, the clipped
mean is unbiased (`‖E[ν̂] - ν‖ = 0`) and has `r^(2) = 1`, yet
`E‖ν̂ - ν‖ = 1 > 1 / 10 = r^(2) / ((k - 1) * C ^ (k - 1))`. -/
theorem exists_clippedMean_expected_dist_to_mean_gt :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (z : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1)),
      (∀ i, ∫ ω, z i ω ∂P = (0 : EuclideanSpace ℝ (Fin 1))) ∧
      (∀ i, ∫ ω, ‖z i ω‖ ^ (2 : ℝ) ∂P = 1) ∧
      ‖(∫ ω, clippedMean (10 : ℝ) (fun i ↦ z i ω) ∂P) - 0‖ = 0 ∧
      (1 : ℝ) / (((2 : ℝ) - 1) * (10 : ℝ) ^ ((2 : ℝ) - 1)) <
        ∫ ω, ‖clippedMean (10 : ℝ) (fun i ↦ z i ω) - 0‖ ∂P := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hPprob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_div_cancel (by simp) (by simp)]
  let x : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦
    EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1)
  let z : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x
  have hxnorm : ∀ b : Bool, ‖x b‖ = 1 := by
    intro b
    cases b <;> simp [x]
  have hclip_eq : ∀ b : Bool, clippedMean (10 : ℝ) (fun i ↦ z i b) = x b := by
    intro b
    simp only [clippedMean_def, Nat.cast_one, inv_one, one_smul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, z]
    exact l2Clip_of_norm_le (by rw [hxnorm b]; norm_num)
  have hint_P : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (f : Bool → F), ∫ b, f b ∂P = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
    intro F _ _ _ f
    have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have _ : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := Integrable.of_finite
    have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := Integrable.of_finite
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  refine ⟨P, hPprob, z, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hint_P (z i)]
    ext j
    fin_cases j
    simp [z, x]
  · intro i
    rw [hint_P (fun b ↦ ‖z i b‖ ^ (2 : ℝ))]
    simp [z, hxnorm]
    norm_num
  · have heq : (fun b ↦ clippedMean (10 : ℝ) (fun i ↦ z i b)) = x := funext hclip_eq
    rw [heq, hint_P x]
    have h0 : (1 / 2 : ℝ) • x true + (1 / 2 : ℝ) • x false = 0 := by
      ext j
      fin_cases j
      simp [x]
    rw [h0, sub_self, norm_zero]
  · have heq : (fun b ↦ ‖clippedMean (10 : ℝ) (fun i ↦ z i b) - 0‖) = fun _ ↦ (1 : ℝ) := by
      ext b
      rw [hclip_eq b, sub_zero, hxnorm b]
    rw [heq, hint_P (fun _ ↦ (1 : ℝ))]
    norm_num

end Witnesses

end Statistics

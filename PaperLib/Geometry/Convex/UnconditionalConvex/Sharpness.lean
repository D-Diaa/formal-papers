module

public import PaperLib.Geometry.Convex.UnconditionalConvex.CentralLimit

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharpness and Counterexamples for Unconditional Convex Bodies and Normal Approximation

This module formalizes the geometric negative witness and the directional-dispersion sharpness and
square-covariance counterexample results for quantitative normal approximation on unconditional
convex bodies and sign-flip invariant probability measures:
- **Tilted planar ellipse** (`\label{prop:uc-unconditional-properties}`(v)):
  `PaperLib.Convex.tiltedEllipse` is a centrally symmetric compact convex body with nonempty
  interior in `ℝ²` that is not unconditional.
- **Hypercube coordinate-direction sharpness** (`\label{rem:uc-clt-sharpness}`(i)): on the unit
  hypercube `Convex.unitHypercube n` (`[-1/2, 1/2]^n`), distinct coordinate squares have zero
  covariance (`PaperLib.Convex.covariance_coord_sq_unitHypercube_eq_zero`),
  `L_{Q_n} = 1 / (2 * √3)` (`PaperLib.Convex.isotropicConstant_unitHypercube`), and along the first
  standard basis vector `e₀` one has `‖e₀‖ = 1`, `‖e₀‖_3 ^ (3 / 2) = 1`, and a strictly positive
  `n`-independent Kolmogorov distance lower bound `1 - Φ(√3) > 0` between `⟪X, e₀⟫` and
  `N(0, L_{Q_n}^2)` (`PaperLib.Convex.le_sSup_abs_measureReal_inner_unitHypercube_coord_sub_cdf`).
- **Gaussian scale-mixture counterexample without `cov(X_i^2, X_j^2) ≤ 0`**
  (`\label{rem:uc-clt-sharpness}`(ii)): `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n`,
  the equal mixture of `N(0, (1/2) I_n)` and `N(0, (3/2) I_n)` on `EuclideanSpace ℝ (Fin n)`, is a
  sign-flip invariant probability measure with `E[X_i^2] = 1` and `E[X_i^4] = 15 / 4 ≤ 6`, yet
  satisfies `cov(X_i^2, X_j^2) = 1 / 4 > 0` for `i ≠ j` and has unit-direction marginal CDF
  `(1 / 2) * Φ(√2 * t) + (1 / 2) * Φ(√(2 / 3) * t)` at strictly positive `n`-independent Kolmogorov
  distance from `Φ` even along the main diagonal where `‖θ_diag‖_3 ^ (3 / 2) = n ^ (-1 / 4)`.

## Main declarations

- **Tilted planar ellipse**: `PaperLib.Convex.tiltedEllipse`, `PaperLib.Convex.tiltedEllipse_def`,
  `PaperLib.Convex.mem_tiltedEllipse_iff`, `PaperLib.Convex.neg_tiltedEllipse_eq_self`,
  `PaperLib.Convex.convex_tiltedEllipse`,
  `PaperLib.Convex.isCenteredSymmetricConvexBody_tiltedEllipse`,
  `PaperLib.Convex.not_isUnconditional_tiltedEllipse`.
- **Hypercube sharpness**: `PaperLib.Convex.covariance_coord_sq_unitHypercube_eq_zero`,
  `PaperLib.Convex.isotropicConstant_unitHypercube`,
  `PaperLib.Convex.le_sSup_abs_measureReal_inner_unitHypercube_coord_sub_cdf`.
- **Gaussian scale-mixture counterexample**:
  `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture_def`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.measurePreserving_signFlip_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.integrable_coord_pow_four_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.integral_coord_sq_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.integral_coord_pow_four_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.covariance_coord_sq_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.measureReal_inner_le_twoPointGaussianScaleMixture`,
  `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture_kolmogorov_gap_pos`,
  `PaperLib.ProbabilityTheory.le_sSup_abs_measureReal_inner_twoPointGaussianScaleMixture_sub_cdf`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### 1. Tilted Planar Ellipse Negative Witness -/

namespace PaperLib.Convex

open _root_.Convex

/-- The tilted planar ellipse `{(x₀, x₁) ∈ ℝ² | (x₀ + x₁)² + 4 (x₀ - x₁)² ≤ 1}`, serving as a
centrally symmetric convex body benchmark that fails to be unconditional. -/
def tiltedEllipse : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | (x 0 + x 1) ^ 2 + 4 * (x 0 - x 1) ^ 2 ≤ 1}

/-- Definitional unfolding of `PaperLib.Convex.tiltedEllipse`. -/
theorem tiltedEllipse_def :
    tiltedEllipse =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 + x 1) ^ 2 + 4 * (x 0 - x 1) ^ 2 ≤ 1} := by rfl

@[simp, grind =]
theorem mem_tiltedEllipse_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ tiltedEllipse ↔ (x 0 + x 1) ^ 2 + 4 * (x 0 - x 1) ^ 2 ≤ 1 := by rfl

/-- Origin-symmetry of the tilted planar ellipse (`-E_tilt = E_tilt`). -/
theorem neg_tiltedEllipse_eq_self : -tiltedEllipse = tiltedEllipse := by
  ext x; simp only [mem_neg, mem_tiltedEllipse_iff, PiLp.neg_apply]
  constructor <;> intro h <;> linarith [show (-x 0 + -x 1) ^ 2 + 4 * (-x 0 - -x 1) ^ 2 =
    (x 0 + x 1) ^ 2 + 4 * (x 0 - x 1) ^ 2 by ring]

/-- Convexity of `PaperLib.Convex.tiltedEllipse`. -/
theorem convex_tiltedEllipse : Convex ℝ tiltedEllipse := by
  intro x hx y hy a b ha hb hab
  simp only [mem_tiltedEllipse_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  have hb_eq : b = 1 - a := by linarith
  have h1 : (a * x 0 + b * y 0 + (a * x 1 + b * y 1)) ^ 2 ≤
      a * (x 0 + x 1) ^ 2 + b * (y 0 + y 1) ^ 2 := by
    have hdiff : a * (x 0 + x 1) ^ 2 + b * (y 0 + y 1) ^ 2 -
        (a * x 0 + b * y 0 + (a * x 1 + b * y 1)) ^ 2 =
        a * b * ((x 0 + x 1) - (y 0 + y 1)) ^ 2 := by rw [hb_eq]; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg ((x 0 + x 1) - (y 0 + y 1))]
  have h2 : (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2 ≤
      a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 := by
    have hdiff : a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
        (a * x 0 + b * y 0 - (a * x 1 + b * y 1)) ^ 2 =
        a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by rw [hb_eq]; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg ((x 0 - x 1) - (y 0 - y 1))]
  nlinarith

/-- The tilted planar ellipse `PaperLib.Convex.tiltedEllipse` is a centered symmetric convex
body. -/
theorem isCenteredSymmetricConvexBody_tiltedEllipse :
    IsCenteredSymmetricConvexBody tiltedEllipse := by
  refine (isCenteredSymmetricConvexBody_iff tiltedEllipse).mpr
    ⟨convex_tiltedEllipse, ?_, ?_, ?_, ?_⟩
  · exact isClosed_le
      ((((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous).pow 2).add
        (continuous_const.mul
          (((EuclideanSpace.proj 0).continuous.sub (EuclideanSpace.proj 1).continuous).pow 2)))
      continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 1)).subset
      fun x hx ↦ ?_
    rw [mem_tiltedEllipse_iff] at hx
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_one]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]
  · refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq_lt : ‖x‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx.le 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs] at hsq_lt
    rw [mem_tiltedEllipse_iff]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]
  · intro x hx
    rw [← neg_tiltedEllipse_eq_self]
    exact neg_mem_neg.mpr hx

/-- Negative witness: the origin-symmetric planar convex body `PaperLib.Convex.tiltedEllipse` is
**not** unconditional, witnessed by `(1/2, 1/2) ∈ tiltedEllipse` and
`(1/2, -1/2) ∉ tiltedEllipse`. -/
theorem not_isUnconditional_tiltedEllipse : ¬ IsUnconditional tiltedEllipse := by
  intro hunc
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hx : x ∈ tiltedEllipse := by rw [mem_tiltedEllipse_iff]; norm_num [x]
  have hflip := (isUnconditional_iff.mp hunc) (![false, true]) hx
  rw [mem_tiltedEllipse_iff] at hflip
  simp only [EuclideanSpace.signFlip_apply, x, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte] at hflip
  norm_num at hflip

/-! ### 2. Hypercube Coordinate-Direction Sharpness (`\label{rem:uc-clt-sharpness}`(i)) -/

/-- Distinct coordinate squares on `Convex.unitHypercube n` have vanishing covariance under
`Convex.uniformBodyMeasure (Convex.unitHypercube n)`. -/
theorem covariance_coord_sq_unitHypercube_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
      (uniformBodyMeasure (unitHypercube n)) = 0 := by
  have hK : IsConvexBody (unitHypercube n) := unitHypercube_def n ▸ isConvexBody_unitHypercube n
  have hiso : IsIsotropic (unitHypercube n) := unitHypercube_def n ▸ isIsotropic_unitHypercube n
  have hlc : IsLogConcaveMeasure (uniformBodyMeasure (unitHypercube n)) :=
    isLogConcaveMeasure_uniformBodyMeasure hK.convex hK.isCompact hK.nonempty_interior
  have hprob : IsProbabilityMeasure (uniformBodyMeasure (unitHypercube n)) :=
    hlc.isProbabilityMeasure
  have hLp (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (x k) ^ 2) 2
      (uniformBodyMeasure (unitHypercube n)) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    refine (hlc.integrable_norm_pow 4).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    change ‖((x k) ^ 2) ^ 2‖ ≤ ‖x‖ ^ 4
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ((x k) ^ 2) ^ 2)]
    have h4 : ((x k) ^ 2) ^ 2 = |x k| ^ 4 := by
      calc ((x k) ^ 2) ^ 2 = (|x k| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |x k| ^ 4 := by ring
    rw [h4]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x k) 4
  rw [covariance_eq_sub (hLp i) (hLp j)]
  have hprod_int (S : Finset (Fin n)) :
      ∫ x, (∏ k ∈ S, (x k) ^ 2) ∂(uniformBodyMeasure (unitHypercube n)) =
        (1 / 12 : ℝ) ^ S.card := by
    rw [integral_uniformBodyMeasure_eq, (isIsotropic_iff.mp hiso).1, inv_one, one_smul,
      ← integral_indicator hK.measurableSet, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    let g : Fin n → ℝ → ℝ := fun k t ↦
      (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u ↦ if k ∈ S then u ^ 2 else 1) t
    have hcomp (y : Fin n → ℝ) :
        (unitHypercube n).indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ k ∈ S, (x k) ^ 2)
          (WithLp.toLp 2 y) = ∏ k : Fin n, g k (y k) := by
      by_cases hy : ∀ k : Fin n, |y k| ≤ 1 / 2
      · rw [indicator_of_mem (by rw [mem_unitHypercube_iff]; exact hy)]
        have hg_mem (k : Fin n) : g k (y k) = if k ∈ S then (y k) ^ 2 else 1 :=
          let ⟨hlo, hhi⟩ := abs_le.mp (hy k)
          indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith, hhi⟩) _
        simp_rw [hg_mem, Finset.prod_ite_mem, Finset.univ_inter]
      · rw [indicator_of_notMem (by rw [mem_unitHypercube_iff]; exact hy)]
        push Not at hy; obtain ⟨k₀, hk₀⟩ := hy
        have hk₀_not : y k₀ ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦ by
          obtain ⟨hlo, hhi⟩ := Set.mem_Icc.mp hmem; exact hk₀.not_ge (abs_le.mpr ⟨by linarith, hhi⟩)
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (indicator_of_notMem hk₀_not _)).symm
    simp_rw [hcomp]; rw [integral_fintype_prod_volume_eq_prod]
    have hfac (k : Fin n) : ∫ t : ℝ, g k t = if k ∈ S then 1 / 12 else 1 := by
      by_cases hk : k ∈ S
      · rw [ite_eq_left hk, show g k = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u : ℝ ↦ u ^ 2) by
            ext t; simp [g, hk],
          integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
        norm_num
      · rw [ite_eq_right hk, show g k = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) by
            ext t; simp [g, hk],
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by norm_num)]
        norm_num
    simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hi_val : ∫ x, (x i) ^ 2 ∂(uniformBodyMeasure (unitHypercube n)) = 1 / 12 := by
    simpa using hprod_int {i}
  have hj_val : ∫ x, (x j) ^ 2 ∂(uniformBodyMeasure (unitHypercube n)) = 1 / 12 := by
    simpa using hprod_int {j}
  have hij_val : ∫ x, (x i) ^ 2 * (x j) ^ 2 ∂(uniformBodyMeasure (unitHypercube n)) =
      (1 / 12 : ℝ) ^ 2 := by
    have hpair := hprod_int {i, j}
    simp_rw [Finset.prod_insert (Finset.notMem_singleton.mpr hij), Finset.prod_singleton] at hpair
    rwa [Finset.card_pair hij] at hpair
  change (∫ x, (x i) ^ 2 * (x j) ^ 2 ∂(uniformBodyMeasure (unitHypercube n))) -
      (∫ x, (x i) ^ 2 ∂(uniformBodyMeasure (unitHypercube n))) *
        (∫ x, (x j) ^ 2 ∂(uniformBodyMeasure (unitHypercube n))) = 0
  rw [hij_val, hi_val, hj_val]; ring

/-- In every positive dimension `n ≥ 1`, the isotropic constant of `Convex.unitHypercube n` equals
`1 / (2 * √3)` (`L_{Q_n}^2 = 1 / 12`). -/
theorem isotropicConstant_unitHypercube {n : ℕ} (hn : 1 ≤ n) :
    isotropicConstant (unitHypercube n) = 1 / (2 * √3) := by
  have hK : IsConvexBody (unitHypercube n) := unitHypercube_def n ▸ isConvexBody_unitHypercube n
  have hiso : IsIsotropic (unitHypercube n) := unitHypercube_def n ▸ isIsotropic_unitHypercube n
  let i₀ : Fin n := ⟨0, hn⟩
  have hsq : (isotropicConstant (unitHypercube n)) ^ 2 = (1 / (2 * √3)) ^ 2 := by
    rw [← IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq hK.isCompact hiso i₀]
    have hvol : ∫ x in unitHypercube n, (x i₀) ^ 2 = 1 / 12 := by
      rw [← integral_indicator hK.measurableSet,
        ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
          (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
      let g : Fin n → ℝ → ℝ := fun j t ↦
        (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u ↦ if j = i₀ then u ^ 2 else 1) t
      have hcomp (y : Fin n → ℝ) :
          (unitHypercube n).indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i₀) ^ 2)
            (WithLp.toLp 2 y) = ∏ j : Fin n, g j (y j) := by
        by_cases hy : ∀ j : Fin n, |y j| ≤ 1 / 2
        · rw [indicator_of_mem (by rw [mem_unitHypercube_iff]; exact hy)]
          have hg_mem (j : Fin n) : g j (y j) = if j = i₀ then (y j) ^ 2 else 1 :=
            let ⟨hlo, hhi⟩ := abs_le.mp (hy j)
            indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith, hhi⟩) _
          simp_rw [hg_mem]; simp
        · rw [indicator_of_notMem (by rw [mem_unitHypercube_iff]; exact hy)]
          push Not at hy; obtain ⟨j₀, hj₀⟩ := hy
          have hj₀_not : y j₀ ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦
            let ⟨hlo, hhi⟩ := Set.mem_Icc.mp hmem; hj₀.not_ge (abs_le.mpr ⟨by linarith, hhi⟩)
          exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀_not _)).symm
      simp_rw [hcomp]; rw [integral_fintype_prod_volume_eq_prod]
      have hfac_ne (j : Fin n) (hji : j ≠ i₀) : ∫ t : ℝ, g j t = 1 := by
        rw [show g j = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) by
              ext t; simp [g, hji],
          integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by norm_num)]; norm_num
      have hfac_eq : ∫ t : ℝ, g i₀ t = 1 / 12 := by
        rw [show g i₀ = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u : ℝ ↦ u ^ 2) by
              ext t; simp [g],
          integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
        norm_num
      rw [Finset.prod_eq_single i₀ (fun j _ hji ↦ hfac_ne j hji)
        (fun hi ↦ (hi (Finset.mem_univ i₀)).elim), hfac_eq]
    rw [hvol, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hL_nn : 0 ≤ isotropicConstant (unitHypercube n) :=
    (inv_four_sqrt_pi_exp_le_isotropicConstant
      (by rw [finrank_euclideanSpace_fin]; omega) hK.isCompact hK.nonempty_interior).trans'
      (by positivity)
  nlinarith [show (0 : ℝ) ≤ 1 / (2 * √3) by positivity]

/-- **Coordinate-direction sharpness on the isotropic hypercube**: in every dimension `n ≥ 1`, along
the first standard basis vector `e₀ = EuclideanSpace.single 0 1`, one has `‖e₀‖ = 1`,
`‖e₀‖_3 ^ (3 / 2) = 1`, `(uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ 1 / 2} = 1`,
and the Kolmogorov distance between `⟪X, e₀⟫` and `N(0, L_{Q_n}^2)` is bounded below by the strictly
positive `n`-independent constant `1 - cdf (gaussianReal 0 1) √3 > 0`. -/
theorem le_sSup_abs_measureReal_inner_unitHypercube_coord_sub_cdf {n : ℕ} (hn : 1 ≤ n) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    ‖e₀‖ = 1 ∧ ‖WithLp.toLp 3 (WithLp.ofLp e₀)‖ ^ (3 / 2 : ℝ) = 1 ∧
      (uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ 1 / 2} = 1 ∧
      0 < 1 - cdf (gaussianReal 0 1) √3 ∧
      1 - cdf (gaussianReal 0 1) √3 ≤
        sSup (Set.range fun t : ℝ ↦
          |(uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ t} -
            cdf (gaussianReal 0 ⟨(isotropicConstant (unitHypercube n)) ^ 2, sq_nonneg _⟩) t|) := by
  intro e₀
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hn⟩]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg e₀]
  have he₀_lp3 : ‖WithLp.toLp 3 (WithLp.ofLp e₀)‖ ^ (3 / 2 : ℝ) = 1 := by
    rw [PiLp.norm_eq_sum (by norm_num : 0 < (3 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have hsum : (∑ i : Fin n, |e₀ i| ^ 3) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [e₀]
      · intro j _ hj; simp [e₀, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum, Real.one_rpow, Real.one_rpow]
  have hK : IsConvexBody (unitHypercube n) := unitHypercube_def n ▸ isConvexBody_unitHypercube n
  have hiso : IsIsotropic (unitHypercube n) := unitHypercube_def n ▸ isIsotropic_unitHypercube n
  have hprob : IsProbabilityMeasure (uniformBodyMeasure (unitHypercube n)) :=
    (isLogConcaveMeasure_uniformBodyMeasure hK.convex hK.isCompact
      hK.nonempty_interior).isProbabilityMeasure
  have hinner_eq (x : EuclideanSpace ℝ (Fin n)) : ⟪x, e₀⟫ = x ⟨0, hn⟩ := by
    simp [e₀, EuclideanSpace.inner_single_right]
  have hsub : unitHypercube n ⊆ {x : EuclideanSpace ℝ (Fin n) | ⟪x, e₀⟫ ≤ 1 / 2} := fun x hx ↦ by
    rw [Set.mem_ofPred_eq, hinner_eq]
    exact (le_abs_self _).trans ((mem_unitHypercube_iff.mp hx) ⟨0, hn⟩)
  have hmeas_one : (uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ 1 / 2} = 1 := by
    have hK_one : (uniformBodyMeasure (unitHypercube n)).real (unitHypercube n) = 1 := by
      rw [measureReal_def, uniformBodyMeasure_def, smul_apply,
        Measure.restrict_apply_self, smul_eq_mul,
        ENNReal.inv_mul_cancel (by
          have hv := (isIsotropic_iff.mp hiso).1
          intro h0; simp [Measure.real, h0] at hv) hK.volume_ne_top, ENNReal.toReal_one]
    have hmono := measureReal_mono (μ := uniformBodyMeasure (unitHypercube n)) hsub
    rw [hK_one] at hmono
    exact le_antisymm
      (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)) hmono
  have hgap_pos : 0 < 1 - cdf (gaussianReal 0 1) √3 :=
    sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero √3)
  refine ⟨he₀_norm, he₀_lp3, hmeas_one, hgap_pos, ?_⟩
  set vK : ℝ≥0 := ⟨(isotropicConstant (unitHypercube n)) ^ 2, sq_nonneg _⟩
  have hbba : BddAbove (Set.range fun t : ℝ ↦
      |(uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ t} -
        cdf (gaussianReal 0 vK) t|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h0 : 0 ≤ (uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ t} :=
      measureReal_nonneg
    have h1 : (uniformBodyMeasure (unitHypercube n)).real {x | ⟪x, e₀⟫ ≤ t} ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hc0 : 0 ≤ cdf (gaussianReal 0 vK) t := cdf_nonneg _ t
    have hc1 : cdf (gaussianReal 0 vK) t ≤ 1 := cdf_le_one _ t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hL : isotropicConstant (unitHypercube n) = 1 / (2 * √3) := isotropicConstant_unitHypercube hn
  have hL_pos : 0 < isotropicConstant (unitHypercube n) := by rw [hL]; positivity
  have hcdf_half : cdf (gaussianReal 0 vK) (1 / 2) = cdf (gaussianReal 0 1) √3 := by
    rw [PaperLib.ProbabilityTheory.cdf_gaussianReal_zero_eq_cdf_std hL_pos (1 / 2), hL]
    congr 1; field_simp
  refine le_csSup_of_le hbba (Set.mem_range_self (1 / 2 : ℝ)) ?_
  rw [hmeas_one, hcdf_half, abs_of_pos hgap_pos]

/-- Active `[Nontrivial]` planar witness on `Convex.unitHypercube 2`: the unit square
`[-1/2, 1/2]^2 ⊆ EuclideanSpace ℝ (Fin 2)` is an unconditional isotropic convex body with vanishing
off-diagonal square covariances and satisfies the quantitative central limit bound along every unit
direction (including the explicit diagonal unit vector of `ℓ_3` dispersion `2 ^ (-1 / 4)`). -/
private theorem unitHypercube_two_centralLimit_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      IsConvexBody (unitHypercube 2) ∧ IsUnconditional (unitHypercube 2) ∧
      IsIsotropic (unitHypercube 2) ∧
      (∀ ⦃i j : Fin 2⦄, i ≠ j → covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
        (uniformBodyMeasure (unitHypercube 2)) = 0) ∧
      (∃ θ₀ : EuclideanSpace ℝ (Fin 2),
        ‖θ₀‖ = 1 ∧ ‖WithLp.toLp 3 (WithLp.ofLp θ₀)‖ ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      ∀ {θ : EuclideanSpace ℝ (Fin 2)}, ‖θ‖ = 1 →
        sSup (Set.range fun t : ℝ ↦
            |(uniformBodyMeasure (unitHypercube 2)).real {x | ⟪x, θ⟫ ≤ t} -
              cdf (gaussianReal 0 ⟨(isotropicConstant (unitHypercube 2)) ^ 2, sq_nonneg _⟩) t|) ≤
          214 * ‖WithLp.toLp 3 (WithLp.ofLp θ)‖ ^ (3 / 2 : ℝ) := by
  have hK : IsConvexBody (unitHypercube 2) := unitHypercube_def 2 ▸ isConvexBody_unitHypercube 2
  have hunc : IsUnconditional (unitHypercube 2) :=
    unitHypercube_def 2 ▸ isUnconditional_unitHypercube 2
  have hiso : IsIsotropic (unitHypercube 2) := unitHypercube_def 2 ▸ isIsotropic_unitHypercube 2
  obtain ⟨hθ₀_norm, hθ₀_lp3⟩ := norm_const_inv_sqrt_and_toLp_three_rpow (n := 2) (by omega)
  exact ⟨inferInstance, hK, hunc, hiso,
    fun _ _ hij ↦ covariance_coord_sq_unitHypercube_eq_zero hij,
    ⟨_, hθ₀_norm, by simpa using hθ₀_lp3⟩,
    fun hθ ↦ sSup_abs_measureReal_inner_uniformBodyMeasure_sub_cdf_le hK hunc hiso
      (fun _ _ hij ↦ (covariance_coord_sq_unitHypercube_eq_zero hij).le) hθ⟩

end PaperLib.Convex

/-! ### 3. Gaussian Scale-Mixture Counterexample (`\label{rem:uc-clt-sharpness}`(ii)) -/

namespace PaperLib.ProbabilityTheory

private def halfVar : ℝ≥0 := ⟨1 / 2, by norm_num⟩

private lemma coe_halfVar : (halfVar : ℝ) = 1 / 2 := rfl

private lemma halfVar_ne_zero : halfVar ≠ 0 := by
  intro h; have hc := congrArg NNReal.toReal h; norm_num [coe_halfVar] at hc

private def threeHalvesVar : ℝ≥0 := ⟨3 / 2, by norm_num⟩

private lemma coe_threeHalvesVar : (threeHalvesVar : ℝ) = 3 / 2 := rfl

private lemma threeHalvesVar_ne_zero : threeHalvesVar ≠ 0 := by
  intro h; have hc := congrArg NNReal.toReal h; norm_num [coe_threeHalvesVar] at hc

private def gaussianScaleComponent (v : ℝ≥0) (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))

private instance isProbabilityMeasure_gaussianScaleComponent (v : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (gaussianScaleComponent v n) :=
  (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable).mpr inferInstance

/-- The **two-point sign-flip invariant Gaussian scale mixture**
`μ_n = (1 / 2) • γ_{n, 1 / 2} + (1 / 2) • γ_{n, 3 / 2}` on `EuclideanSpace ℝ (Fin n)`, representing
the law of `X = R Z` where `Z ∼ N(0, I_n)` and `R ∈ {√(1/2), √(3/2)}` independently with equal
probabilities `1 / 2`. -/
def twoPointGaussianScaleMixture (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (1 / 2 : ℝ≥0∞) •
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨1 / 2, by norm_num⟩).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)) +
    (1 / 2 : ℝ≥0∞) •
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨3 / 2, by norm_num⟩).map
        (MeasurableEquiv.toLp 2 (Fin n → ℝ))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture`. -/
theorem twoPointGaussianScaleMixture_def (n : ℕ) :
    twoPointGaussianScaleMixture n =
      (1 / 2 : ℝ≥0∞) •
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨1 / 2, by norm_num⟩).map
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)) +
        (1 / 2 : ℝ≥0∞) •
          (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨3 / 2, by norm_num⟩).map
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)) := by rfl

private lemma twoPointGaussianScaleMixture_eq_components (n : ℕ) :
    twoPointGaussianScaleMixture n =
      (1 / 2 : ℝ≥0∞) • gaussianScaleComponent halfVar n +
        (1 / 2 : ℝ≥0∞) • gaussianScaleComponent threeHalvesVar n := rfl

/-- `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n` is a probability measure for every
`n : ℕ`. -/
instance isProbabilityMeasure_twoPointGaussianScaleMixture (n : ℕ) :
    IsProbabilityMeasure (twoPointGaussianScaleMixture n) := by
  refine ⟨?_⟩
  rw [twoPointGaussianScaleMixture_eq_components, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma measurePreserving_signFlip_gaussianScaleComponent (v : ℝ≥0) {n : ℕ}
    (ε : Fin n → Bool) :
    MeasurePreserving (EuclideanSpace.signFlip ε)
      (gaussianScaleComponent v n) (gaussianScaleComponent v n) := by
  refine ⟨(EuclideanSpace.signFlip ε).continuous.measurable, ?_⟩
  dsimp only [gaussianScaleComponent]
  let f : Fin n → ℝ → ℝ := fun i r ↦ if ε i then -r else r
  have hf_meas (i : Fin n) : Measurable (f i) := by
    by_cases hε : ε i
    · simp only [f, hε, ↓reduceIte]; exact measurable_neg
    · simp only [f, hε, Bool.false_eq_true, ↓reduceIte]; exact measurable_id
  have hf_prob (i : Fin n) : IsProbabilityMeasure ((gaussianReal 0 v).map (f i)) :=
    (Measure.isProbabilityMeasure_map_iff (hf_meas i).aemeasurable).mpr inferInstance
  have hf_sigma (i : Fin n) : SigmaFinite ((gaussianReal 0 v).map (f i)) :=
    have := hf_prob i; inferInstance
  have hpi_meas : Measurable (fun y : Fin n → ℝ ↦ fun i ↦ f i (y i)) :=
    Measurable.of_eval fun i ↦ (hf_meas i).comp (measurable_pi_apply i)
  rw [Measure.map_map (EuclideanSpace.signFlip ε).continuous.measurable
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable]
  have hcomp : (EuclideanSpace.signFlip ε) ∘ (MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)) ∘ (fun y : Fin n → ℝ ↦ fun i ↦ f i (y i)) := by
    ext y i; simp [f, EuclideanSpace.signFlip_apply]
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hpi_meas,
    @Measure.pi_map_pi _ _ _ _ _ _ _ f hf_sigma (fun i ↦ (hf_meas i).aemeasurable)]
  congr 2; ext i
  by_cases hε : ε i
  · simp [f, hε, gaussianReal_map_neg]
  · simp [f, hε]

/-- `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n` is invariant under every coordinate
sign reflection `PaperLib.EuclideanSpace.signFlip ε`. -/
theorem measurePreserving_signFlip_twoPointGaussianScaleMixture {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (EuclideanSpace.signFlip ε)
      (twoPointGaussianScaleMixture n) (twoPointGaussianScaleMixture n) := by
  refine ⟨(EuclideanSpace.signFlip ε).continuous.measurable, ?_⟩
  have hm := (EuclideanSpace.signFlip ε).continuous.measurable
  rw [twoPointGaussianScaleMixture_eq_components, Measure.map_add _ _ hm,
    Measure.map_smul, Measure.map_smul,
    (measurePreserving_signFlip_gaussianScaleComponent halfVar ε).map_eq,
    (measurePreserving_signFlip_gaussianScaleComponent threeHalvesVar ε).map_eq]
  all_goals exact hm.aemeasurable

private lemma half_ennreal_ne_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by norm_num

private lemma integrable_and_integral_twoPointGaussianScaleMixture {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : Integrable f (gaussianScaleComponent halfVar n))
    (h2 : Integrable f (gaussianScaleComponent threeHalvesVar n)) :
    Integrable f (twoPointGaussianScaleMixture n) ∧
      ∫ x, f x ∂(twoPointGaussianScaleMixture n) =
        (1 / 2 : ℝ) * (∫ x, f x ∂(gaussianScaleComponent halfVar n)) +
          (1 / 2 : ℝ) * (∫ x, f x ∂(gaussianScaleComponent threeHalvesVar n)) := by
  rw [twoPointGaussianScaleMixture_eq_components]
  have hs1 : Integrable f ((1 / 2 : ℝ≥0∞) • gaussianScaleComponent halfVar n) :=
    h1.smul_measure half_ennreal_ne_top
  have hs2 : Integrable f ((1 / 2 : ℝ≥0∞) • gaussianScaleComponent threeHalvesVar n) :=
    h2.smul_measure half_ennreal_ne_top
  refine ⟨hs1.add_measure hs2, ?_⟩
  rw [integral_add_measure hs1 hs2, integral_smul_measure, integral_smul_measure]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf, smul_eq_mul, smul_eq_mul]

private lemma map_eval_gaussianScaleComponent (v : ℝ≥0) {n : ℕ} (i : Fin n) :
    (gaussianScaleComponent v n).map (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) =
      gaussianReal 0 v := by
  dsimp only [gaussianScaleComponent]
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  rw [Measure.map_map hproj_meas (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable,
    show ((fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ∘ MeasurableEquiv.toLp 2 (Fin n → ℝ)) =
      Function.eval i from rfl]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 v) i).map_eq

private lemma integrable_coord_pow_gaussianScaleComponent (v : ℝ≥0) {n : ℕ} (k : ℕ) (i : Fin n) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ k) (gaussianScaleComponent v n) := by
  have hid : MemLp id (k : ℝ≥0∞) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (k : ℝ≥0∞) ENNReal.coe_ne_top
  have hpow : Integrable (fun t : ℝ ↦ t ^ k) (gaussianReal 0 v) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine (hid.integrable_norm_pow hk.ne').mono' (continuous_pow k).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      simp [Real.norm_eq_abs]
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  exact (integrable_map_measure (continuous_pow k).aestronglyMeasurable
    hproj_meas.aemeasurable).mp ((map_eval_gaussianScaleComponent v i) ▸ hpow)

private lemma integral_coord_sq_gaussianScaleComponent (v : ℝ≥0) {n : ℕ} (i : Fin n) :
    ∫ x, (x i) ^ 2 ∂(gaussianScaleComponent v n) = v := by
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hmap := integral_map (μ := gaussianScaleComponent v n) hproj_meas.aemeasurable
    (f := fun t : ℝ ↦ t ^ 2) (continuous_pow 2).aestronglyMeasurable
  rw [map_eval_gaussianScaleComponent v i, TauCeti.Probability.integral_sq_gaussianReal] at hmap
  exact hmap.symm.trans (by ring)

private lemma integral_coord_pow_four_gaussianScaleComponent (v : ℝ≥0) {n : ℕ} (i : Fin n) :
    ∫ x, (x i) ^ 4 ∂(gaussianScaleComponent v n) = 3 * (v : ℝ) ^ 2 := by
  have hproj_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hmap := integral_map (μ := gaussianScaleComponent v n) hproj_meas.aemeasurable
    (f := fun t : ℝ ↦ t ^ 4) (continuous_pow 4).aestronglyMeasurable
  rw [map_eval_gaussianScaleComponent v i] at hmap
  exact hmap.symm.trans (by simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v)

/-- Every fourth coordinate power `x ↦ (x i) ^ 4` is integrable under
`PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n`. -/
theorem integrable_coord_pow_four_twoPointGaussianScaleMixture {n : ℕ} (i : Fin n) :
    Integrable (fun x ↦ (x i) ^ 4) (twoPointGaussianScaleMixture n) :=
  (integrable_and_integral_twoPointGaussianScaleMixture
    (integrable_coord_pow_gaussianScaleComponent halfVar 4 i)
    (integrable_coord_pow_gaussianScaleComponent threeHalvesVar 4 i)).1

/-- Under `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n`, every coordinate has unit
second moment `∫ x, (x i) ^ 2 ∂(twoPointGaussianScaleMixture n) = 1`. -/
theorem integral_coord_sq_twoPointGaussianScaleMixture {n : ℕ} (i : Fin n) :
    ∫ x, (x i) ^ 2 ∂(twoPointGaussianScaleMixture n) = 1 := by
  rw [(integrable_and_integral_twoPointGaussianScaleMixture
    (integrable_coord_pow_gaussianScaleComponent halfVar 2 i)
    (integrable_coord_pow_gaussianScaleComponent threeHalvesVar 2 i)).2,
    integral_coord_sq_gaussianScaleComponent, integral_coord_sq_gaussianScaleComponent,
    coe_halfVar, coe_threeHalvesVar]
  norm_num

/-- Under `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n`, every coordinate has fourth
moment `15 / 4` (in particular `≤ 6`). -/
theorem integral_coord_pow_four_twoPointGaussianScaleMixture {n : ℕ} (i : Fin n) :
    ∫ x, (x i) ^ 4 ∂(twoPointGaussianScaleMixture n) = 15 / 4 := by
  rw [(integrable_and_integral_twoPointGaussianScaleMixture
    (integrable_coord_pow_gaussianScaleComponent halfVar 4 i)
    (integrable_coord_pow_gaussianScaleComponent threeHalvesVar 4 i)).2,
    integral_coord_pow_four_gaussianScaleComponent, integral_coord_pow_four_gaussianScaleComponent,
    coe_halfVar, coe_threeHalvesVar]
  norm_num

private lemma integral_coord_sq_mul_gaussianScaleComponent (v : ℝ≥0) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    ∫ x, (x i) ^ 2 * (x j) ^ 2 ∂(gaussianScaleComponent v n) = (v : ℝ) ^ 2 := by
  dsimp only [gaussianScaleComponent]
  have hmeas_prod : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2 * (x j) ^ 2)
      ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 v).map (MeasurableEquiv.toLp 2 (Fin n → ℝ))) :=
    (((EuclideanSpace.proj i).continuous.pow 2).mul
      ((EuclideanSpace.proj j).continuous.pow 2)).aestronglyMeasurable
  rw [integral_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable hmeas_prod]
  let g : Fin n → ℝ → ℝ := fun k t ↦ if k ∈ ({i, j} : Finset (Fin n)) then t ^ 2 else 1
  have hprod (y : Fin n → ℝ) :
      (y i) ^ 2 * (y j) ^ 2 = ∏ k : Fin n, g k (y k) := by
    calc (y i) ^ 2 * (y j) ^ 2 = ∏ k ∈ ({i, j} : Finset (Fin n)), (y k) ^ 2 := by
          rw [Finset.prod_pair hij]
      _ = ∏ k : Fin n, g k (y k) := by
          dsimp only [g]; rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp only [MeasurableEquiv.toLp_apply, WithLp.ofLp_toLp]
  simp_rw [hprod]
  rw [integral_fintype_prod_eq_prod]
  have hfac (k : Fin n) :
      ∫ t, g k t ∂(gaussianReal 0 v) = if k ∈ ({i, j} : Finset (Fin n)) then (v : ℝ) else 1 := by
    by_cases hk : k ∈ ({i, j} : Finset (Fin n))
    · simp only [g, hk, ↓reduceIte]
      rw [TauCeti.Probability.integral_sq_gaussianReal]; ring
    · simp only [g, hk, ↓reduceIte, integral_const, probReal_univ, one_smul]
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]
  simp [Finset.card_pair hij, sq]

/-- Distinct coordinate squares under `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n`
have strictly positive covariance `1 / 4`. -/
theorem covariance_coord_sq_twoPointGaussianScaleMixture {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    covariance (fun x ↦ (x i) ^ 2) (fun x ↦ (x j) ^ 2)
      (twoPointGaussianScaleMixture n) = 1 / 4 := by
  have hLp (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (x k) ^ 2) 2
      (twoPointGaussianScaleMixture n) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((integrable_coord_pow_four_twoPointGaussianScaleMixture k).congr
        (ae_of_all _ fun _ ↦ by dsimp only; ring))
  have hLp_c (v : ℝ≥0) (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ (x k) ^ 2) 2
      (gaussianScaleComponent v n) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((integrable_coord_pow_gaussianScaleComponent v 4 k).congr
        (ae_of_all _ fun _ ↦ by dsimp only; ring))
  rw [covariance_eq_sub (hLp i) (hLp j), integral_coord_sq_twoPointGaussianScaleMixture i,
    integral_coord_sq_twoPointGaussianScaleMixture j]
  have hprod_eq := (integrable_and_integral_twoPointGaussianScaleMixture
    ((hLp_c halfVar i).integrable_mul (hLp_c halfVar j))
    ((hLp_c threeHalvesVar i).integrable_mul (hLp_c threeHalvesVar j))).2
  simp only [Pi.mul_apply] at hprod_eq
  change (∫ x, (x i) ^ 2 * (x j) ^ 2 ∂twoPointGaussianScaleMixture n) - 1 * 1 = 1 / 4
  rw [hprod_eq, integral_coord_sq_mul_gaussianScaleComponent halfVar hij,
    integral_coord_sq_mul_gaussianScaleComponent threeHalvesVar hij,
    coe_halfVar, coe_threeHalvesVar]
  norm_num

private lemma map_inner_gaussianScaleComponent (v : ℝ≥0) {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    (gaussianScaleComponent v n).map (fun x ↦ ⟪x, θ⟫) = gaussianReal 0 v := by
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫) :=
    (continuous_id.inner continuous_const).measurable
  have : IsProbabilityMeasure ((gaussianScaleComponent v n).map (fun x ↦ ⟪x, θ⟫)) :=
    (Measure.isProbabilityMeasure_map_iff hinner_meas.aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_apply_real, charFun_gaussianReal,
    integral_map hinner_meas.aemeasurable (by fun_prop)]
  dsimp only [gaussianScaleComponent]
  rw [integral_map (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.aemeasurable (by fun_prop)]
  let φ : Fin n → ℝ → ℂ := fun i r ↦ Complex.exp (((u * θ i : ℝ) : ℂ) * (r : ℂ) * Complex.I)
  have hexp (y : Fin n → ℝ) :
      Complex.exp ((u : ℂ) * (⟪MeasurableEquiv.toLp 2 (Fin n → ℝ) y, θ⟫ : ℝ) * Complex.I) =
        ∏ i : Fin n, φ i (y i) := by
    have hinner : ⟪MeasurableEquiv.toLp 2 (Fin n → ℝ) y, θ⟫ = ∑ i : Fin n, θ i * y i := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [φ]; push_cast; ring_nf
  simp_rw [hexp]
  rw [integral_fintype_prod_eq_prod (f := φ)]
  have hfac (i : Fin n) :
      (∫ r : ℝ, φ i r ∂gaussianReal 0 v) =
        Complex.exp (((-(v : ℝ) * (u * θ i) ^ 2 / 2 : ℝ) : ℂ)) := by
    dsimp only [φ]; rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  have hsum_θ : ∑ i : Fin n, (θ i) ^ 2 = 1 := (EuclideanSpace.unit_sphere_lp_bounds hθ).1
  rw [← Complex.ofReal_sum]
  have hreal_sum : ∑ i : Fin n, (-(v : ℝ) * (u * θ i) ^ 2 / 2) = -(v : ℝ) * u ^ 2 / 2 := by
    calc ∑ i : Fin n, (-(v : ℝ) * (u * θ i) ^ 2 / 2)
        = (-(v : ℝ) * u ^ 2 / 2) * ∑ i : Fin n, (θ i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = -(v : ℝ) * u ^ 2 / 2 := by rw [hsum_θ, mul_one]
  rw [hreal_sum]; push_cast; ring

/-- Every unit-direction marginal `x ↦ ⟪x, θ⟫` (`‖θ‖ = 1`) of
`PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n` has cumulative distribution function
`(1 / 2) * Φ(√2 * t) + (1 / 2) * Φ(√(2 / 3) * t)`. -/
theorem measureReal_inner_le_twoPointGaussianScaleMixture {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) (t : ℝ) :
    (twoPointGaussianScaleMixture n).real {x | ⟪x, θ⟫ ≤ t} =
      (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (√2 * t) +
        (1 / 2 : ℝ) * cdf (gaussianReal 0 1) (√(2 / 3) * t) := by
  have hinner_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hpre : {x : EuclideanSpace ℝ (Fin n) | ⟪x, θ⟫ ≤ t} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, θ⟫) ⁻¹' Iic t := rfl
  have hcomp_val (v : ℝ≥0) (hv : v ≠ 0) :
      (gaussianScaleComponent v n).real {x | ⟪x, θ⟫ ≤ t} =
        cdf (gaussianReal 0 1) (t / √(v : ℝ)) := by
    rw [hpre, measureReal_def, ← Measure.map_apply hinner_meas measurableSet_Iic,
      map_inner_gaussianScaleComponent v hθ, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv t, sub_zero]
  rw [measureReal_def, twoPointGaussianScaleMixture_eq_components, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top half_ennreal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top half_ennreal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, show ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 by norm_num,
    ← measureReal_def, ← measureReal_def,
    hcomp_val halfVar halfVar_ne_zero, hcomp_val threeHalvesVar threeHalvesVar_ne_zero]
  have h1 : t / √(halfVar : ℝ) = √2 * t := by
    rw [coe_halfVar, Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp
  have h2 : t / √(threeHalvesVar : ℝ) = √(2 / 3) * t := by
    rw [coe_threeHalvesVar, Real.sqrt_div (by norm_num), Real.sqrt_div zero_le_two]; field_simp
  rw [h1, h2]

/-- Strictly positive `n`-independent gap at `t = 3` between the standard Gaussian CDF `Φ(3)` and
the scale-mixture CDF `(1 / 2) * Φ(3 * √2) + (1 / 2) * Φ(√6)`, proved via strict concavity of
`v ↦ Φ(3 / √v)` on `[1 / 2, 3 / 2]`. -/
theorem twoPointGaussianScaleMixture_kolmogorov_gap_pos :
    0 < cdf (gaussianReal 0 1) 3 -
      ((1 / 2 : ℝ) * cdf (gaussianReal 0 1) (3 * √2) +
        (1 / 2 : ℝ) * cdf (gaussianReal 0 1) √6) := by
  let g : ℝ → ℝ := fun v ↦ cdf (gaussianReal 0 1) (3 / √v)
  let C : ℝ := -(3 / 2 : ℝ) * (√(2 * Real.pi))⁻¹
  let q : ℝ → ℝ := fun v ↦ v ^ (-(3 / 2 : ℝ)) * Real.exp (-9 / (2 * v))
  let g' : ℝ → ℝ := fun v ↦ C * q v
  have hg_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt g (g' v) v := by
    have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv
    have hd_div : HasDerivAt (fun r : ℝ ↦ 3 / √r) (-(3 / √v) / (2 * v)) v := by
      have hd_mul :=
        (((Real.hasDerivAt_sqrt hv.ne').inv hsqrt_pos.ne').const_mul 3).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ (div_eq_mul_inv 3 √r).symm)
      refine hd_mul.congr_deriv ?_
      rw [Real.sq_sqrt hv.le]; field_simp [hv.ne', hsqrt_pos.ne']
    refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (3 / √v)).comp v
      hd_div).congr_deriv ?_
    dsimp only [g', C, q]
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp_eq : -(3 / √v) ^ 2 / 2 = -9 / (2 * v) := by
      rw [div_pow, Real.sq_sqrt hv.le]; ring
    have hrpow_eq : v ^ (-(3 / 2 : ℝ)) = 1 / (v * √v) := by
      rw [Real.rpow_neg hv.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hv, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    rw [hexp_eq, hrpow_eq]; field_simp [hv.ne', hsqrt_pos.ne']
  have hg'_deriv {v : ℝ} (hv : 0 < v) :
      HasDerivAt g' (C * (q v * ((9 - 3 * v) / (2 * v ^ 2)))) v := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * v ^ (-(5 / 2 : ℝ))) v := by
      simpa [show (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) by norm_num] using
        Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hv.ne')
    have h2v_ne : 2 * v ≠ 0 := mul_ne_zero two_ne_zero hv.ne'
    have hd_inner : HasDerivAt (fun r : ℝ ↦ -9 / (2 * r)) (9 / (2 * v ^ 2)) v := by
      have h1 := (((hasDerivAt_id' v).const_mul (2 : ℝ)).inv h2v_ne).const_mul (-9 : ℝ)
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦
        (div_eq_mul_inv (-9) (2 * r)).symm)).congr_deriv ?_
      field_simp [hv.ne']
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-9 / (2 * r)))
        (Real.exp (-9 / (2 * v)) * (9 / (2 * v ^ 2))) v := hd_inner.exp
    refine ((hd1.mul hd2).const_mul C).congr_deriv ?_
    dsimp only [q]
    have hrpow5 : v ^ (-(5 / 2 : ℝ)) = v ^ (-(3 / 2 : ℝ)) * v⁻¹ := by
      rw [show -(5 / 2 : ℝ) = -(3 / 2 : ℝ) + -1 by norm_num, Real.rpow_add hv, Real.rpow_neg_one]
    rw [hrpow5]; field_simp [hv.ne']; ring
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (1 / 2 : ℝ) < 1)
    (fun v hv ↦ (hg_deriv (by linarith [hv.1])).continuousAt.continuousWithinAt)
    (fun v hv ↦ hg_deriv (by linarith [hv.1]))
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (1 : ℝ) < 3 / 2)
    (fun v hv ↦ (hg_deriv (by linarith [hv.1])).continuousAt.continuousWithinAt)
    (fun v hv ↦ hg_deriv (by linarith [hv.1]))
  have hξ_lt : ξ₁ < ξ₂ := hξ₁_mem.2.trans hξ₂_mem.1
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope g'
    (fun v ↦ C * (q v * ((9 - 3 * v) / (2 * v ^ 2)))) hξ_lt
    (fun v hv ↦ (hg'_deriv (by linarith [hξ₁_mem.1, hv.1])).continuousAt.continuousWithinAt)
    (fun v hv ↦ hg'_deriv (by linarith [hξ₁_mem.1, hv.1]))
  have hη_pos : 0 < η := by linarith [hξ₁_mem.1, hη_mem.1]
  have hη_hi : η < 3 / 2 := hη_mem.2.trans hξ₂_mem.2
  have hC_neg : C < 0 := mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hq_pos : 0 < q η := mul_pos (Real.rpow_pos_of_pos hη_pos _) (Real.exp_pos _)
  have hfac_pos : 0 < (9 - 3 * η) / (2 * η ^ 2) := div_pos (by linarith) (by positivity)
  have hg''_neg : C * (q η * ((9 - 3 * η) / (2 * η ^ 2))) < 0 :=
    mul_neg_of_neg_of_pos hC_neg (mul_pos hq_pos hfac_pos)
  have hg'_strict : g' ξ₂ < g' ξ₁ := by
    have hslope_neg : (g' ξ₂ - g' ξ₁) / (ξ₂ - ξ₁) < 0 := hη_eq ▸ hg''_neg
    have hsub_neg := mul_neg_of_neg_of_pos hslope_neg (sub_pos.mpr hξ_lt)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hξ_lt.ne')] at hsub_neg
    linarith
  have hmid : (1 / 2 : ℝ) * g (1 / 2) + (1 / 2 : ℝ) * g (3 / 2) < g 1 := by
    have h1 : g 1 - g (1 / 2) = (1 / 2 : ℝ) * g' ξ₁ := by
      have hmul := congrArg (· * (1 - 1 / 2 : ℝ)) hξ₁_eq.symm
      rw [div_mul_cancel₀ _ (by norm_num)] at hmul; linarith
    have h2 : g (3 / 2) - g 1 = (1 / 2 : ℝ) * g' ξ₂ := by
      have hmul := congrArg (· * (3 / 2 - 1 : ℝ)) hξ₂_eq.symm
      rw [div_mul_cancel₀ _ (by norm_num)] at hmul; linarith
    linarith
  have hg1 : g 1 = cdf (gaussianReal 0 1) 3 := by simp [g]
  have hg_half : g (1 / 2) = cdf (gaussianReal 0 1) (3 * √2) := by
    dsimp only [g]; congr 1
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
  have hg_three_halves : g (3 / 2) = cdf (gaussianReal 0 1) √6 := by
    dsimp only [g]; congr 1
    have hsq : (3 / √(3 / 2 : ℝ)) ^ 2 = 6 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr hsq.symm |>.symm
  rw [hg1, hg_half, hg_three_halves] at hmid
  linarith

/-- **Failure of normal approximation without nonpositive square covariances**: for every `n : ℕ`
and every unit vector `θ : EuclideanSpace ℝ (Fin n)` (`‖θ‖ = 1`), the Kolmogorov distance between
the marginal of `PaperLib.ProbabilityTheory.twoPointGaussianScaleMixture n` along `θ` and
`gaussianReal 0 1` is bounded below by the strictly positive `n`-independent constant of
`twoPointGaussianScaleMixture_kolmogorov_gap_pos` (in particular along `θ_diag`, where
`‖θ_diag‖_3 ^ (3 / 2) = n ^ (-1 / 4) → 0`). -/
theorem le_sSup_abs_measureReal_inner_twoPointGaussianScaleMixture_sub_cdf {n : ℕ}
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : ‖θ‖ = 1) :
    cdf (gaussianReal 0 1) 3 -
        ((1 / 2 : ℝ) * cdf (gaussianReal 0 1) (3 * √2) +
          (1 / 2 : ℝ) * cdf (gaussianReal 0 1) √6) ≤
      sSup (Set.range fun t : ℝ ↦
        |(twoPointGaussianScaleMixture n).real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 1) t|) := by
  have hbba : BddAbove (Set.range fun t : ℝ ↦
      |(twoPointGaussianScaleMixture n).real {x | ⟪x, θ⟫ ≤ t} - cdf (gaussianReal 0 1) t|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h0 : 0 ≤ (twoPointGaussianScaleMixture n).real {x | ⟪x, θ⟫ ≤ t} := measureReal_nonneg
    have h1 : (twoPointGaussianScaleMixture n).real {x | ⟪x, θ⟫ ≤ t} ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hc0 : 0 ≤ cdf (gaussianReal 0 1) t := cdf_nonneg (gaussianReal 0 1) t
    have hc1 : cdf (gaussianReal 0 1) t ≤ 1 := cdf_le_one (gaussianReal 0 1) t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine le_csSup_of_le hbba (Set.mem_range_self (3 : ℝ)) ?_
  rw [measureReal_inner_le_twoPointGaussianScaleMixture hθ 3, mul_comm √2 3]
  have hsqrt6 : √(2 / 3 : ℝ) * 3 = √6 := by
    have hsq : (√(2 / 3 : ℝ) * 3) ^ 2 = 6 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr hsq.symm).symm
  rw [hsqrt6, abs_sub_comm]
  exact le_abs_self _

end PaperLib.ProbabilityTheory

end

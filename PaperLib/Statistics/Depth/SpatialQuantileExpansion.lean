/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Depth.SpatialQuantile
public import TauCeti.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import PaperLib.Statistics.Depth.ExtremeSpatialQuantile

/-!
# Third-Moment Second-Order Radial Asymptotic Expansion of Extreme Geometric Quantiles

This module establishes the second-order radial asymptotic expansion of Chaudhuri's multivariate
geometric (spatial) quantiles `μ.geometricQuantile (α • u)` as `α → 1⁻` under a finite third
moment (`MemLp id 3 μ`), proved unconditionally under standard Lean axioms (Girard and Stupfler,
2017, *REVSTAT* 15(1), 107–139, Proposition 6.3):

1. **Centered third-moment radial expansion**: when `∫ x, x ∂μ = 0`,
   `‖q_α‖ * (‖q_α‖ ^ 2 * (1 - α) - (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫))` converges as `α → 1⁻` to
   `∫ x, ⟪x, u⟫ * ‖x - ⟪x, u⟫ • u‖ ^ 2 ∂μ`.
2. **General third-moment radial expansion**: for general mean `m = ∫ x, x ∂μ`, the limit equals
   `∫ x, ⟪x, u⟫ * ‖x - ⟪x, u⟫ • u‖ ^ 2 ∂μ - ⟪2 • (Σ u) + ⟪m, u⟫ • m, m - ⟪m, u⟫ • u⟫`.

## Main results

* `MeasureTheory.Measure.tendsto_norm_mul_sub_first_order_geometricQuantile_of_integral_eq_zero`:
  centered third-moment second-order radial expansion of extreme geometric quantiles.
* `MeasureTheory.Measure.tendsto_norm_mul_sub_first_order_geometricQuantile`:
  general third-moment second-order radial expansion of extreme geometric quantiles.

## References

* P. Chaudhuri, *On a geometric notion of quantiles for multivariate data*, J. Amer. Statist.
  Assoc. **91** (1996), no. 434, 862–872, `doi:10.1080/01621459.1996.10476954`.
* S. Girard and G. Stupfler, *Intriguing properties of extreme geometric quantiles*, REVSTAT
  **15** (2017), no. 1, 107–139, `doi:10.57805/revstat.v15i1.206`, Proposition 6.3.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace MeasureTheory.Measure

/-! ### 1. Algebraic Taylor Remainder and Orthogonal Projection Helpers -/

section Helpers

private lemma sqrt_one_add_ge_half {s : ℝ} (hs : -(3 / 4 : ℝ) ≤ s) :
    (1 / 2 : ℝ) ≤ Real.sqrt (1 + s) := by
  have h1 : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt (by linarith)
  rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1

private lemma inv_sqrt_one_add_sub_third_order_bound {s : ℝ} (hs : -(3 / 4 : ℝ) ≤ s) :
    |(Real.sqrt (1 + s))⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8 - 5 * s ^ 3 / 16)| ≤ 3 * s ^ 4 := by
  set t := Real.sqrt (1 + s); have ht_ge := sqrt_one_add_ge_half hs
  have ht_pos : 0 < t := by linarith
  have hs_eq : s = t ^ 2 - 1 := by linarith [Real.sq_sqrt (show 0 ≤ 1 + s by linarith)]
  have hnonneg : 0 ≤ (5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) / (16 * t * (t + 1) ^ 4) := by
    positivity
  rw [show t⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8 - 5 * s ^ 3 / 16) =
      s ^ 4 * ((5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) / (16 * t * (t + 1) ^ 4)) by
      rw [hs_eq]; field_simp [ht_pos.ne', (show t + 1 ≠ 0 by linarith)]; ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 4), abs_of_nonneg hnonneg]
  have hfac : (5 * t ^ 3 + 20 * t ^ 2 + 29 * t + 16) / (16 * t * (t + 1) ^ 4) ≤ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 0 ≤ 48 * (t - 1 / 2) * (t + 1) ^ 4 := by positivity
    nlinarith [sq_nonneg t, sq_nonneg (t - 1 / 2)]
  nlinarith [show 0 ≤ s ^ 4 by positivity]

private lemma radial_shift_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q x : E} (hq : q ≠ 0) (hx : ‖x‖ ≤ ‖q‖ / 2) :
    -(3 / 4 : ℝ) ≤ -2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2 ∧
      |-2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2| ≤ 3 * (‖x‖ / ‖q‖) ∧
      spatialSign (q - x) =
        (Real.sqrt (1 + (-2 * ⟪spatialSign q, x⟫_ℝ / ‖q‖ + ‖x‖ ^ 2 / ‖q‖ ^ 2)))⁻¹ •
          (spatialSign q - ‖q‖⁻¹ • x) := by
  set r := ‖q‖; set w := spatialSign q; set s := -2 * ⟪w, x⟫_ℝ / r + ‖x‖ ^ 2 / r ^ 2
  have hr : 0 < r := norm_pos_iff.mpr hq; have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero hq
  have hq_eq : q = r • w := by
    dsimp [w, r]; rw [spatialSign_apply_of_ne_zero hq, smul_inv_smul₀ hr.ne']
  have h1s : 1 + s = ‖q - x‖ ^ 2 / r ^ 2 := by
    have hnorm_sq : ‖q - x‖ ^ 2 = r ^ 2 - 2 * r * ⟪w, x⟫_ℝ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, hq_eq, norm_smul, Real.norm_of_nonneg hr.le, hw_norm, inner_smul_left,
        RCLike.conj_to_real]; dsimp [r]; ring
    dsimp [s]; rw [hnorm_sq]; field_simp [hr.ne']; ring
  have hqx_ge : r / 2 ≤ ‖q - x‖ := by
    have htri := norm_sub_le x (x - q)
    rw [sub_sub_cancel, norm_sub_rev x q, add_comm] at htri; dsimp [r]; linarith
  refine ⟨?_, ?_, ?_⟩
  · have hsq_ge : (1 / 4 : ℝ) ≤ 1 + s := by
      rw [h1s, le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [norm_nonneg (q - x)]
    linarith
  · have hinner_abs : |⟪w, x⟫_ℝ| ≤ ‖x‖ := by simpa [hw_norm] using abs_real_inner_le_norm w x
    have hdiv_le : ‖x‖ / r ≤ 1 / 2 :=
      (div_le_iff₀ hr).mpr (by simpa [r, div_eq_mul_inv, mul_comm] using hx)
    dsimp [s]
    calc |-2 * ⟪w, x⟫_ℝ / r + ‖x‖ ^ 2 / r ^ 2| ≤
        |-2 * ⟪w, x⟫_ℝ / r| + |‖x‖ ^ 2 / r ^ 2| := abs_add_le _ _
      _ = 2 * |⟪w, x⟫_ℝ| / r + (‖x‖ / r) ^ 2 := by
          rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hr,
            abs_of_nonneg (by positivity : 0 ≤ ‖x‖ ^ 2 / r ^ 2), div_pow]
      _ ≤ 2 * (‖x‖ / r) + (‖x‖ / r) * (‖x‖ / r) := by rw [sq, mul_div_assoc]; gcongr
      _ ≤ 2 * (‖x‖ / r) + (1 / 2) * (‖x‖ / r) := by gcongr
      _ ≤ 3 * (‖x‖ / r) := by linarith [show 0 ≤ ‖x‖ / r by positivity]
  · rw [spatialSign_apply_of_ne_zero (norm_ne_zero_iff.mp (by linarith)), h1s,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le, inv_div,
      div_eq_mul_inv]
    change ‖q - x‖⁻¹ • (q - x) = (r * ‖q - x‖⁻¹) • (w - r⁻¹ • x)
    calc ‖q - x‖⁻¹ • (q - x) = ‖q - x‖⁻¹ • (r • (w - r⁻¹ • x)) := by
          congr 1
          rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, ← hq_eq]
      _ = (r * ‖q - x‖⁻¹) • (w - r⁻¹ • x) := by
          rw [smul_smul, mul_comm]

private noncomputable def orthProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ u).smulRight u

private lemma orthProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u z : E) : orthProj u z = z - ⟪z, u⟫_ℝ • u := by simp [orthProj, real_inner_comm]

private lemma inner_orthProj_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ⟪orthProj u z, u⟫_ℝ = 0 := by
  rw [orthProj_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hu]; ring

private lemma norm_orthProj_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ‖orthProj u z‖ ^ 2 = ‖z‖ ^ 2 - ⟪z, u⟫_ℝ ^ 2 := by
  rw [orthProj_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
    inner_smul_right]; ring

private lemma norm_orthProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (z : E) : ‖orthProj u z‖ ≤ ‖z‖ := by
  have hsq : ‖orthProj u z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [norm_orthProj_sq hu]; linarith [sq_nonneg ⟪z, u⟫_ℝ]
  nlinarith [norm_nonneg (orthProj u z), norm_nonneg z]

private lemma inner_orthProj_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (x y : E) : ⟪orthProj u x, y⟫_ℝ = ⟪orthProj u x, orthProj u y⟫_ℝ := by
  conv_rhs => rw [orthProj_apply u y]
  rw [inner_sub_right, inner_smul_right, inner_orthProj_self hu, mul_zero, sub_zero]

private lemma covMatrix_map_sub_const {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (m : EuclideanSpace ℝ ι) :
    TauCeti.covMatrix (μ.map (fun x ↦ x - m)) = TauCeti.covMatrix μ := by
  ext i j
  have hi : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hj : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j) 2 μ := by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      h2.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj j)
  rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply]
  change ProbabilityTheory.covariance (EuclideanSpace.proj i) (EuclideanSpace.proj j)
      (μ.map (fun x ↦ x - m)) =
    ProbabilityTheory.covariance (EuclideanSpace.proj i) (EuclideanSpace.proj j) μ
  rw [ProbabilityTheory.covariance_map
      ((EuclideanSpace.proj i).continuous.aestronglyMeasurable)
      ((EuclideanSpace.proj j).continuous.aestronglyMeasurable)
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ ι ↦ x - m).aemeasurable]
  exact (covariance_sub_const_left (hi.integrable one_le_two) (m i)).trans
    (covariance_sub_const_right (hj.integrable one_le_two) (m j))

private lemma integral_norm_orthProj_sq_of_integral_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    ∫ x, ‖orthProj u x‖ ^ 2 ∂μ =
      Matrix.trace (TauCeti.covMatrix μ) - ⟪(TauCeti.covMatrix μ).toEuclideanLin u, u⟫_ℝ := by
  have hinner_lp := h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSLFlip ℝ u)
  have hinner_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫_ℝ ^ 2) μ := by
    have h := (memLp_two_iff_integrable_sq_norm hinner_lp.aestronglyMeasurable).mp hinner_lp
    simp only [Real.norm_eq_abs, sq_abs, id_eq] at h
    exact h
  have hcov : ∫ x, ⟪x, u⟫_ℝ ^ 2 ∂μ = ⟪(TauCeti.covMatrix μ).toEuclideanLin u, u⟫_ℝ := by
    have hbilin := TauCeti.covarianceBilin_eq_covMatrix μ h2 u u
    rw [covarianceBilin_apply h2, real_inner_comm] at hbilin
    simpa only [id_eq, hm0, sub_zero, real_inner_comm u _, ← sq] using hbilin
  have hnorm_sq : ∫ x : EuclideanSpace ℝ ι, ‖x‖ ^ 2 ∂μ = Matrix.trace (TauCeti.covMatrix μ) := by
    have h2' := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix μ h2 0
    simpa [hm0] using h2'
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ := by
    simpa only [id_eq] using (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id : AEStronglyMeasurable id μ)).mp h2
  simp_rw [norm_orthProj_sq hu]
  rw [integral_sub hnorm_int hinner_sq, hnorm_sq, hcov]

private lemma integral_inner_smul_orthProj_of_integral_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hm0 : ∫ x, x ∂μ = 0) (u : EuclideanSpace ℝ ι) :
    ∫ x, ⟪u, x⟫_ℝ • orthProj u x ∂μ = orthProj u ((TauCeti.covMatrix μ).toEuclideanLin u) := by
  have hvec_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x⟫_ℝ • x) μ :=
    ((h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ u)).smul h2).integrable le_rfl
  have hvec_eq : ∫ x, ⟪u, x⟫_ℝ • x ∂μ = (TauCeti.covMatrix μ).toEuclideanLin u := by
    refine ext_inner_right ℝ fun y ↦ ?_
    have hcomm := (innerSLFlip ℝ y).integral_comp_comm hvec_int
    change ∫ x, ⟪⟪u, x⟫_ℝ • x, y⟫_ℝ ∂μ = ⟪∫ x, ⟪u, x⟫_ℝ • x ∂μ, y⟫_ℝ at hcomm
    simp_rw [inner_smul_left, RCLike.conj_to_real] at hcomm
    have hbilin : ∫ x, ⟪u, x⟫_ℝ * ⟪x, y⟫_ℝ ∂μ =
        ⟪u, (TauCeti.covMatrix μ).toEuclideanLin y⟫_ℝ := by
      have h0 := TauCeti.covarianceBilin_eq_covMatrix μ h2 u y
      rw [covarianceBilin_apply h2] at h0
      simp only [id_eq, hm0, sub_zero] at h0
      refine Eq.trans ?_ h0
      congr 1 with x
      rw [real_inner_comm x y]
    rw [← hcomm, hbilin]
    exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ) u y).symm
  rw [← show (fun x : EuclideanSpace ℝ ι ↦ orthProj u (⟪u, x⟫_ℝ • x)) =
      fun x ↦ ⟪u, x⟫_ℝ • orthProj u x from funext fun x ↦ (orthProj u).map_smul _ x,
    (orthProj u).integral_comp_comm hvec_int, hvec_eq]

private lemma integrable_spatialSign_sub_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsFiniteMeasure μ] (q : E) :
    Integrable (fun y : E ↦ spatialSign (q - y)) μ := by
  rw [show (fun y : E ↦ spatialSign (q - y)) = fun y ↦ -spatialSign (y - q) from
    funext fun y ↦ by rw [← neg_sub y, spatialSign_neg]]
  exact (μ.integrable_spatialSign_sub q).neg

private lemma integrable_inner_sq_of_memLp_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} (h2 : MemLp id 2 μ) (w : E) :
    Integrable (fun y : E ↦ ⟪w, y⟫_ℝ ^ 2) μ := by
  have hlp := h2.continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ w)
  have h := (memLp_two_iff_integrable_sq_norm hlp.aestronglyMeasurable).mp hlp
  simp only [Real.norm_eq_abs, sq_abs, id_eq] at h
  exact h

private lemma integrable_norm_sq_of_memLp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} (h2 : MemLp id 2 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  simpa only [id_eq] using
    (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_id : AEStronglyMeasurable id μ)).mp h2

private lemma integrable_norm_cube_of_memLp {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h3 : MemLp id 3 μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 3) μ := by
  have h := h3.integrable_norm_rpow (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma abs_norm_sq_sub_inner_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w y : E} (hw : ‖w‖ = 1) :
    |‖y‖ ^ 2 - ⟪w, y⟫_ℝ ^ 2| ≤ 2 * ‖y‖ ^ 2 := by
  have hcs : |⟪w, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw] using abs_real_inner_le_norm w y
  have hsq : ⟪w, y⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith [abs_nonneg ⟪w, y⟫_ℝ, norm_nonneg y, sq_abs ⟪w, y⟫_ℝ]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖y‖, sq_nonneg ⟪w, y⟫_ℝ]

private lemma integrable_inner_mul_norm_orthProj_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {ν : Measure E} (h3 : MemLp id 3 ν)
    {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    Integrable (fun y : E ↦ ⟪y, u₀⟫_ℝ * ‖orthProj u₀ y‖ ^ 2) ν := by
  refine (integrable_norm_cube_of_memLp h3).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖orthProj u₀ y‖)]
  have hcs : |⟪y, u₀⟫_ℝ| ≤ ‖y‖ := by simpa [hu₀] using abs_real_inner_le_norm y u₀
  have hp : ‖orthProj u₀ y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith [norm_orthProj_le hu₀ y, norm_nonneg (orthProj u₀ y), norm_nonneg y]
  exact (mul_le_mul hcs hp (sq_nonneg _) (norm_nonneg _)).trans (by ring_nf; rfl)

private lemma isProbabilityMeasure_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (m : E) :
    IsProbabilityMeasure (μ.map (fun x ↦ x - m)) :=
  ⟨by
    have hm : Measurable (fun x : E ↦ x - m) :=
      continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma nullSingletonClass_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [NullSingletonClass μ] (m : E) :
    NullSingletonClass (μ.map (fun x ↦ x - m)) :=
  ⟨fun z ↦ by
    have hm : Measurable (fun x : E ↦ x - m) :=
      continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
    rw [Measure.map_apply hm (measurableSet_singleton z),
      show (fun x : E ↦ x - m) ⁻¹' {z} = {z + m} by ext x; simp [sub_eq_iff_eq_add]]
    exact measure_singleton (z + m)⟩

private lemma notSupportedOnLine_map_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : μ.NotSupportedOnLine) (m : E) :
    (μ.map (fun x ↦ x - m)).NotSupportedOnLine := by
  rw [show μ.map (fun x ↦ x - m) =
      μ.map (fun x ↦ (1 : ℝ) • LinearIsometryEquiv.refl ℝ E x + (-m)) by
    congr 1; ext x; simp [sub_eq_add_neg]]
  exact hμ.map_affine_isometry zero_lt_one (LinearIsometryEquiv.refl ℝ E) (-m)

private lemma memLp_map_sub {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hp : MemLp id p μ) (m : E) : MemLp id p (μ.map (fun x ↦ x - m)) := by
  have hm : AEMeasurable (fun x : E ↦ x - m) μ :=
    (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m)).measurable.aemeasurable
  rw [memLp_map_measure_iff
    (aestronglyMeasurable_id : AEStronglyMeasurable id (μ.map (fun x ↦ x - m))) hm]
  simpa [Function.comp_def, Pi.sub_def] using hp.sub (memLp_const m)

private lemma integral_map_sub_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (h1 : Integrable id μ) :
    ∫ x, x ∂(μ.map (fun x ↦ x - ∫ y, y ∂μ)) = 0 := by
  set m := ∫ y, y ∂μ
  have h1' : Integrable (fun x : E ↦ x) μ := h1
  have hm : AEMeasurable (fun x : E ↦ x - m) μ :=
    (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m)).measurable.aemeasurable
  rw [show (∫ x, x ∂(μ.map (fun x ↦ x - m))) = ∫ x, id x ∂(μ.map (fun x ↦ x - m)) from rfl,
    integral_map hm (aestronglyMeasurable_id : AEStronglyMeasurable id (μ.map (fun x ↦ x - m)))]
  simp only [id_eq]
  rw [integral_sub h1' (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]

private lemma geometricQuantile_eq_geometricQuantile_map_sub_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (m v : E) (hv : ‖v‖ < 1) :
    μ.geometricQuantile v = (μ.map (fun x ↦ x - m)).geometricQuantile v + m := by
  let μ₀ := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hm_add : Measurable (fun x : E ↦ x + m) :=
    continuous_id.add (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
  have hm_sub : Measurable (fun x : E ↦ x - m) :=
    continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m) |>.measurable
  conv_lhs =>
    rw [show μ = μ₀.map (fun x ↦ x + m) by
      rw [Measure.map_map hm_add hm_sub,
        show ((fun x : E ↦ x + m) ∘ fun x ↦ x - m) = id from funext fun x ↦ sub_add_cancel x m,
        Measure.map_id]]
  exact μ₀.geometricQuantile_map_add_right hμ₀_line m v hv

private lemma tendsto_norm_ratio_map_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : μ.NotSupportedOnLine)
    (m : E) (u : Metric.sphere (0 : E) 1) :
    Tendsto
      (fun α : ℝ ↦ ‖μ.geometricQuantile (α • (u : E))‖ /
        ‖(μ.map (fun x ↦ x - m)).geometricQuantile (α • (u : E))‖)
      (𝓝[<] 1) (𝓝 1) := by
  let u₀ : E := (u : E); have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  let μ₀ := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hsign0 := μ₀.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ₀_line u
  have h1 : Tendsto
      (fun α : ℝ ↦ ‖spatialSign (μ₀.geometricQuantile (α • u₀)) +
        ‖μ₀.geometricQuantile (α • u₀)‖⁻¹ • m‖)
      (𝓝[<] 1) (𝓝 ‖u₀ + (0 : ℝ) • m‖) :=
    (hsign0.add ((tendsto_inv_atTop_zero.comp hnorm0).smul tendsto_const_nhds)).norm
  rw [zero_smul, add_zero, hu₀] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1, Ioo_mem_nhdsLT zero_lt_one] with α hr1 hα01
  have hv_lt : ‖α • u₀‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hα01.1.le, hu₀, mul_one]; exact hα01.2
  set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖; have hr0_pos : 0 < r0 := by linarith
  have hq0_eq : q0 = r0 • spatialSign q0 := by
    rw [spatialSign_apply_of_ne_zero (norm_ne_zero_iff.mp hr0_pos.ne'), smul_inv_smul₀ hr0_pos.ne']
  rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀) hv_lt]
  change ‖spatialSign q0 + r0⁻¹ • m‖ = ‖q0 + m‖ / r0
  rw [div_eq_inv_mul]
  calc
    ‖spatialSign q0 + r0⁻¹ • m‖ = ‖r0⁻¹ • (q0 + m)‖ := by
      conv_rhs => rw [smul_add, hq0_eq, inv_smul_smul₀ hr0_pos.ne']
    _ = r0⁻¹ * ‖q0 + m‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0_pos.le)]

private lemma tendsto_of_eventually_sub_le {α : Type*} [NormedAddCommGroup α]
    {f g : ℕ → α} {b : ℕ → ℝ} {L : α}
    (hg : Tendsto g atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ᶠ k in atTop, ‖f k - g k‖ ≤ b k) :
    Tendsto f atTop (𝓝 L) := by
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hb)).add hg

private lemma norm_smul_unit_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) : ‖α • u₀‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg hα0, hu₀, mul_one]; exact hα1

private lemma norm_smul_spatialSign_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q : E} (hq : q ≠ 0) : ‖q‖ • spatialSign q = q := by
  rw [spatialSign_apply_of_ne_zero hq, smul_inv_smul₀ (norm_ne_zero_iff.mpr hq)]

private lemma tendsto_nhdsLT_one_of_eventually_ge {α : Type*} [TopologicalSpace α]
    {f : ℝ → α} {r : ℝ → ℝ} {L : α} (hr : Tendsto r (𝓝[<] 1) atTop) (B : ℝ)
    (hseq : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝[<] 1) →
      (∀ k, B ≤ r (a k) ∧ a k ∈ Ioo 0 1) → Tendsto (fun k ↦ f (a k)) atTop (𝓝 L)) :
    Tendsto f (𝓝[<] 1) (𝓝 L) := by
  rw [Filter.tendsto_iff_seq_tendsto]; intro a ha
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (hr.comp ha) B).and (ha (Ioo_mem_nhdsLT zero_lt_one)))
  rw [← tendsto_add_atTop_iff_nat N]
  exact hseq (fun k ↦ a (k + N)) (ha.comp (tendsto_add_atTop_nat N))
    fun k ↦ hN (k + N) (Nat.le_add_left N k)

private lemma tendsto_integral_of_radial_truncation {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E)
    {p : ℕ} (hp : Integrable (fun y : E ↦ ‖y‖ ^ p) μ)
    {r : ℕ → ℝ} (hr_ge : ∀ k, 2 ≤ r k) (hr : Tendsto r atTop atTop)
    {f lead : ℕ → E → ℝ} {lim : E → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) μ)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hsmall : ∀ k y, ‖y‖ ≤ r k / 2 → |f k y - lead k y| ≤ c₁ * (‖y‖ ^ (p + 1) / r k))
    (hlead_bd : ∀ k y, |lead k y| ≤ c₂ * ‖y‖ ^ p)
    (hlarge : ∀ k y, r k / 2 < ‖y‖ → |f k y| ≤ c₂ * ‖y‖ ^ p)
    (hpt : ∀ y, Tendsto (fun k ↦ lead k y) atTop (𝓝 (lim y))) :
    Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, lim x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y : E ↦ (c₁ / 2 + c₂) * ‖y‖ ^ p)
    hf_meas (hp.const_mul (c₁ / 2 + c₂))
    (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  · rw [Real.norm_eq_abs]
    by_cases hy : ‖y‖ ≤ r k / 2
    · have hy_div : ‖y‖ / r k ≤ 1 / 2 := (div_le_iff₀ (by linarith [hr_ge k])).mpr
        (by simpa [div_eq_mul_inv, mul_comm] using hy)
      have hrem : c₁ * (‖y‖ ^ (p + 1) / r k) ≤ (c₁ / 2) * ‖y‖ ^ p := by
        rw [show ‖y‖ ^ (p + 1) / r k = (‖y‖ / r k) * ‖y‖ ^ p by ring,
          show c₁ / 2 = c₁ * (1 / 2) by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hy_div hc₁)
          (pow_nonneg (norm_nonneg y) p)
      have htri := abs_sub_abs_le_abs_sub (f k y) (lead k y)
      have := hsmall k y hy; have := hlead_bd k y
      rw [add_mul]; linarith
    · have := hlarge k y (not_le.mp hy)
      have h0 : 0 ≤ (c₁ / 2) * ‖y‖ ^ p :=
        mul_nonneg (div_nonneg hc₁ zero_le_two) (pow_nonneg (norm_nonneg y) p)
      rw [add_mul]; linarith
  · have hrem_zero : Tendsto (fun k ↦ c₁ * (‖y‖ ^ (p + 1) / r k)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hr))
    refine tendsto_of_eventually_sub_le (hpt y) hrem_zero ?_
    filter_upwards [tendsto_atTop.mp hr (2 * ‖y‖ + 1)] with k hk
    rw [Real.norm_eq_abs]; exact hsmall k y (by linarith)

private lemma integral_spatialSign_sub_geometricQuantile {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) :
    ∫ x, spatialSign (μ.geometricQuantile (α • u₀) - x) ∂μ = α • u₀ := by
  have hspec := μ.spatialSignExpectation_geometricQuantile hμ (norm_smul_unit_lt_one hα0.le hα1 hu₀)
  rw [spatialSignExpectation_apply] at hspec
  rw [show (fun x : E ↦ spatialSign (μ.geometricQuantile (α • u₀) - x)) =
      fun x ↦ -spatialSign (x - μ.geometricQuantile (α • u₀)) from
    funext fun x ↦ by rw [← neg_sub x, spatialSign_neg], integral_neg, hspec, neg_neg]

private lemma integral_one_sub_inner_spatialSign_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {u₀ : E} (hu₀ : ‖u₀‖ = 1) (w : E) :
    ∫ x, (1 - ⟪w, spatialSign (μ.geometricQuantile (α • u₀) - x)⟫_ℝ) ∂μ =
      1 - α * ⟪w, u₀⟫_ℝ := by
  set q := μ.geometricQuantile (α • u₀)
  have hsign_int := integrable_spatialSign_sub_left μ q
  have hcomm := (innerSL ℝ w).integral_comp_comm hsign_int
  have hinner_int : Integrable (fun x : E ↦ ⟪w, spatialSign (q - x)⟫_ℝ) μ := by
    simpa only [innerSL_apply_apply] using (innerSL ℝ w).integrable_comp hsign_int
  simp only [innerSL_apply_apply] at hcomm
  rw [integral_sub (integrable_const (1 : ℝ)) hinner_int,
    integral_const, probReal_univ, smul_eq_mul, mul_one, hcomm,
    integral_spatialSign_sub_geometricQuantile hμ hα0 hα1 hu₀,
    inner_smul_right, real_inner_comm]

end Helpers

end MeasureTheory.Measure

public section

namespace MeasureTheory.Measure

/-! ### 2. Third-Moment Second-Order Radial Asymptotic Expansion -/

section ThirdMoment

private lemma third_order_poly_bound {t a b s R : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (ha : |a| ≤ t) (hb : b = t ^ 2)
    (hs : |s| ≤ 3 * t) (hR : |R| ≤ 3 * s ^ 4) :
    |-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b +
      (15 / 8) * a ^ 2 * b ^ 2 - (5 / 16) * a * b ^ 3 - R * (1 - a)| ≤ 503 * t ^ 4 := by
  have ha0 := abs_nonneg a; have ht1 : t ≤ 1 := by linarith
  have ht2 := sq_nonneg t; have ht4 : 0 ≤ t ^ 4 := by positivity
  have ha2 : a ^ 2 ≤ t ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ ha0 ha 2
  have ha3 : |a| ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ ha0 ha 3
  have ha4 : a ^ 4 ≤ t ^ 4 := by
    rw [show a ^ 4 = |a| ^ 4 by rw [pow_abs, abs_pow, Even.pow_abs (by decide : Even 4)]]
    exact pow_le_pow_left₀ ha0 ha 4
  have h1a : |1 - a| ≤ 2 := by rw [abs_le]; have := abs_le.mp ha; constructor <;> linarith
  have hs4 : s ^ 4 ≤ 81 * t ^ 4 := by
    rw [show s ^ 4 = |s| ^ 4 by rw [pow_abs, abs_pow, Even.pow_abs (by decide : Even 4)]]
    linarith [pow_le_pow_left₀ (abs_nonneg s) hs 4, show (3 * t) ^ 4 = 81 * t ^ 4 by ring]
  have hR' : |R * (1 - a)| ≤ 486 * t ^ 4 := by
    rw [abs_mul]; exact (mul_le_mul hR h1a (abs_nonneg _) (by positivity)).trans (by linarith)
  have hb0 : 0 ≤ b := by rw [hb]; exact sq_nonneg t
  have htri : |-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b +
      (15 / 8) * a ^ 2 * b ^ 2 - (5 / 16) * a * b ^ 3 - R * (1 - a)| ≤
      (3 / 8) * b ^ 2 + (9 / 4) * (a ^ 2 * b) + (3 / 2) * (|a| * b ^ 2) +
        (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 + (15 / 4) * (|a| ^ 3 * b) +
        (15 / 8) * (a ^ 2 * b ^ 2) + (5 / 16) * (|a| * b ^ 3) + |R * (1 - a)| := by
    have h1 := abs_sub (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b +
      (15 / 8) * a ^ 2 * b ^ 2 - (5 / 16) * a * b ^ 3) (R * (1 - a))
    have h2 := abs_sub (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b +
      (15 / 8) * a ^ 2 * b ^ 2) ((5 / 16) * a * b ^ 3)
    have h3 := abs_add_le (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b) ((15 / 8) * a ^ 2 * b ^ 2)
    have h4 := abs_sub (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4) ((15 / 4) * a ^ 3 * b)
    have h5 := abs_add_le (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
      (5 / 16) * b ^ 3) ((5 / 2) * a ^ 4)
    have h6 := abs_add_le (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2)
      ((5 / 16) * b ^ 3)
    have h7 := abs_sub (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b) ((3 / 2) * a * b ^ 2)
    have h8 := abs_add_le (-(3 / 8) * b ^ 2) ((9 / 4) * a ^ 2 * b)
    simp only [neg_mul, abs_neg, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg a),
      abs_of_nonneg (sq_nonneg b), abs_of_nonneg hb0,
      abs_of_nonneg (by positivity : 0 ≤ b ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ a ^ 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 5 / 16),
      abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2), abs_of_pos (by norm_num : (0 : ℝ) < 15 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 15 / 8)] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    linarith
  have hm1 : a ^ 2 * b ≤ t ^ 4 := by
    rw [hb, ← show t ^ 2 * t ^ 2 = t ^ 4 by ring]; exact mul_le_mul_of_nonneg_right ha2 ht2
  have hm2 : |a| * b ^ 2 ≤ t ^ 4 :=
    (mul_le_mul_of_nonneg_right ha (sq_nonneg b)).trans
      (by
        rw [hb, show t * (t ^ 2) ^ 2 = t ^ 5 by ring]
        exact pow_le_pow_of_le_one ht0 ht1 (by omega))
  have hm3 : b ^ 3 ≤ t ^ 4 := by
    rw [hb, show (t ^ 2) ^ 3 = t ^ 6 by ring]; exact pow_le_pow_of_le_one ht0 ht1 (by omega)
  have hm4 : |a| ^ 3 * b ≤ t ^ 4 :=
    (mul_le_mul_of_nonneg_right ha3 hb0).trans
      (by
        rw [hb, show t ^ 3 * t ^ 2 = t ^ 5 by ring]
        exact pow_le_pow_of_le_one ht0 ht1 (by omega))
  have hm5 : a ^ 2 * b ^ 2 ≤ t ^ 4 :=
    (mul_le_mul_of_nonneg_right ha2 (sq_nonneg b)).trans
      (by
        rw [hb, show t ^ 2 * (t ^ 2) ^ 2 = t ^ 6 by ring]
        exact pow_le_pow_of_le_one ht0 ht1 (by omega))
  have hm6 : |a| * b ^ 3 ≤ t ^ 4 :=
    (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ b ^ 3)).trans
      (by
        rw [hb, show t * (t ^ 2) ^ 3 = t ^ 7 by ring]
        exact pow_le_pow_of_le_one ht0 ht1 (by omega))
  have hb2 : b ^ 2 = t ^ 4 := by rw [hb]; ring
  linarith [hm1, hm2, hm3, hm4, hm5, hm6, hb2, ha4, hR']

private lemma third_order_radial_integrand_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {q y : E} (hq : q ≠ 0) (hy : ‖y‖ ≤ ‖q‖ / 2) :
    |‖q‖ ^ 3 * (1 - ⟪spatialSign q, spatialSign (q - y)⟫_ℝ) -
        ((‖q‖ / 2) * (‖y‖ ^ 2 - ⟪spatialSign q, y⟫_ℝ ^ 2) +
          ⟪spatialSign q, y⟫_ℝ * (‖y‖ ^ 2 - ⟪spatialSign q, y⟫_ℝ ^ 2))| ≤
      503 * (‖y‖ ^ 4 / ‖q‖) := by
  set r := ‖q‖; set w := spatialSign q; have hr_pos : 0 < r := norm_pos_iff.mpr hq
  have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero hq
  obtain ⟨hs_ge, hs_abs, hsign⟩ := radial_shift_expansion hq hy
  set s := -2 * ⟪w, y⟫_ℝ / r + ‖y‖ ^ 2 / r ^ 2
  set R₄ := (Real.sqrt (1 + s))⁻¹ - (1 - s / 2 + 3 * s ^ 2 / 8 - 5 * s ^ 3 / 16)
  set a := ⟪w, y⟫_ℝ / r; set b := ‖y‖ ^ 2 / r ^ 2
  have hinner_val : ⟪w, spatialSign (q - y)⟫_ℝ =
      (1 - s / 2 + 3 * s ^ 2 / 8 - 5 * s ^ 3 / 16 + R₄) * (1 - a) := by
    rw [hsign, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
      hw_norm, one_pow, inner_smul_right]; dsimp [R₄, a]; ring
  have hpoly : r ^ 3 * (1 - (1 - s / 2 + 3 * s ^ 2 / 8 - 5 * s ^ 3 / 16 + R₄) * (1 - a)) -
      ((r / 2) * (‖y‖ ^ 2 - ⟪w, y⟫_ℝ ^ 2) + ⟪w, y⟫_ℝ * (‖y‖ ^ 2 - ⟪w, y⟫_ℝ ^ 2)) =
      r ^ 3 * (-(3 / 8) * b ^ 2 + (9 / 4) * a ^ 2 * b - (3 / 2) * a * b ^ 2 +
        (5 / 16) * b ^ 3 + (5 / 2) * a ^ 4 - (15 / 4) * a ^ 3 * b +
        (15 / 8) * a ^ 2 * b ^ 2 - (5 / 16) * a * b ^ 3 - R₄ * (1 - a)) := by
    rw [show s = -2 * a + b by dsimp [s, a, b]; ring]; dsimp [a, b]; field_simp [hr_pos.ne']; ring
  rw [hinner_val, hpoly, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r ^ 3)]
  have ha_abs : |a| ≤ ‖y‖ / r := by
    dsimp [a]; rw [abs_div, abs_of_pos hr_pos]
    exact div_le_div_of_nonneg_right
      (by simpa [hw_norm] using abs_real_inner_le_norm w y) hr_pos.le
  have hy_div : ‖y‖ / r ≤ 1 / 2 :=
    (div_le_iff₀ hr_pos).mpr (by simpa [r, div_eq_mul_inv, mul_comm] using hy)
  have hbd := third_order_poly_bound (by positivity) hy_div
    ha_abs (div_pow ‖y‖ r 2).symm hs_abs (inv_sqrt_one_add_sub_third_order_bound hs_ge)
  have hrhs : r ^ 3 * (503 * (‖y‖ / r) ^ 4) = 503 * (‖y‖ ^ 4 / r) := by
    field_simp [hr_pos.ne']
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq hrhs

/-- **Centered Girard–Stupfler (2017, Proposition 6.3) third-moment radial asymptotic expansion**:
when `∫ x, x ∂μ = 0`, `‖q_α‖ * (‖q_α‖ ^ 2 * (1 - α) - (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫))` converges as
`α → 1⁻` to `∫ x, ⟪x, u⟫ * ‖x - ⟪x, u⟫ • u‖ ^ 2 ∂μ`. -/
theorem tendsto_norm_mul_sub_first_order_geometricQuantile_of_integral_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h3 : MemLp id 3 μ) (hm0 : ∫ x, x ∂μ = 0)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))
        let cov := TauCeti.covMatrix μ
        ‖q‖ * (‖q‖ ^ 2 * (1 - α) - (1 / 2) * (Matrix.trace cov -
          ⟪cov.toEuclideanLin (u : EuclideanSpace ℝ ι), (u : EuclideanSpace ℝ ι)⟫_ℝ)))
      (𝓝[<] 1)
      (𝓝 (∫ x, ⟪x, (u : EuclideanSpace ℝ ι)⟫_ℝ *
        ‖x - ⟪x, (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)‖ ^ 2 ∂μ)) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  have h2 : MemLp id 2 μ := h3.mono_exponent (by norm_num)
  have hnorm_sq_int := integrable_norm_sq_of_memLp h2
  have hnorm_cube_int := integrable_norm_cube_of_memLp h3
  have hnorm_nhds := μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u
  have hsign_nhds := μ.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ u
  -- Step 1: apply radial-truncation dominated convergence to the third-order residual
  have hmain_exp : Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀); let w := spatialSign q
        let cov := TauCeti.covMatrix μ
        ‖q‖ ^ 3 * (1 - α * ⟪w, u₀⟫_ℝ) -
          (‖q‖ / 2) * (Matrix.trace cov - ⟪cov.toEuclideanLin w, w⟫_ℝ))
      (𝓝[<] 1) (𝓝 (∫ x, ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 ∂μ)) := by
    refine tendsto_nhdsLT_one_of_eventually_ge hnorm_nhds 2 fun a ha ha_prop ↦ ?_
    let q : ℕ → E := fun k ↦ μ.geometricQuantile (a k • u₀)
    let r : ℕ → ℝ := fun k ↦ ‖q k‖; let w : ℕ → E := fun k ↦ spatialSign (q k)
    have hr_ge : ∀ k, 2 ≤ r k := fun k ↦ (ha_prop k).1
    have hα_01 : ∀ k, 0 < a k ∧ a k < 1 := fun k ↦ (ha_prop k).2
    have hq_ne : ∀ k, q k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by linarith [hr_ge k])
    have hw_norm : ∀ k, ‖w k‖ = 1 := fun k ↦ norm_spatialSign_of_ne_zero (hq_ne k)
    have hr_sub : Tendsto r atTop atTop := hnorm_nhds.comp ha
    have hw_sub : Tendsto w atTop (𝓝 u₀) := hsign_nhds.comp ha
    let f : ℕ → E → ℝ := fun k y ↦
      r k ^ 3 * (1 - ⟪w k, spatialSign (q k - y)⟫_ℝ) - (r k / 2) * (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2)
    have hf_dom : Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop
        (𝓝 (∫ x, ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 ∂μ)) := by
      refine tendsto_integral_of_radial_truncation μ hnorm_cube_int hr_ge hr_sub
        (fun k ↦ ((((integrable_const (1 : ℝ)).sub ((innerSL ℝ (w k)).integrable_comp
          (integrable_spatialSign_sub_left μ (q k)))).const_mul (r k ^ 3)).sub
          ((hnorm_sq_int.sub (integrable_inner_sq_of_memLp_two h2 (w k))).const_mul
            (r k / 2))).aestronglyMeasurable)
        (by norm_num : (0 : ℝ) ≤ 503)
        (fun k y hy ↦ by
          rw [show f k y - ⟪w k, y⟫_ℝ * (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2) =
            r k ^ 3 * (1 - ⟪w k, spatialSign (q k - y)⟫_ℝ) -
              ((r k / 2) * (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2) +
                ⟪w k, y⟫_ℝ * (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2)) by dsimp [f]; ring]
          exact third_order_radial_integrand_bound (hq_ne k) hy)
        (fun k y ↦ by
          have hcs : |⟪w k, y⟫_ℝ| ≤ ‖y‖ := by simpa [hw_norm k] using abs_real_inner_le_norm (w k) y
          have h2_le := abs_norm_sq_sub_inner_sq_le (y := y) (hw_norm k)
          rw [abs_mul]
          calc |⟪w k, y⟫_ℝ| * |‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2|
              ≤ ‖y‖ * (2 * ‖y‖ ^ 2) := mul_le_mul hcs h2_le (abs_nonneg _) (norm_nonneg _)
            _ = 18 * ‖y‖ ^ 3 - 16 * ‖y‖ ^ 3 := by ring
            _ ≤ 18 * ‖y‖ ^ 3 := by nlinarith [pow_nonneg (norm_nonneg y) 3])
        (fun k y hy ↦ by
          dsimp [f]
          have h2_le := abs_norm_sq_sub_inner_sq_le (y := y) (hw_norm k)
          have hcs' : |⟪w k, spatialSign (q k - y)⟫_ℝ| ≤ 1 := by
            simpa [hw_norm k] using
              (abs_real_inner_le_norm (w k) (spatialSign (q k - y))).trans
                (mul_le_of_le_one_right (norm_nonneg _) (norm_spatialSign_le_one _))
          have hsp : |1 - ⟪w k, spatialSign (q k - y)⟫_ℝ| ≤ 2 := by
            rw [abs_le] at hcs' ⊢; constructor <;> linarith
          have hr_lt : r k ≤ 2 * ‖y‖ := by linarith
          have hr3 : r k ^ 3 ≤ 8 * ‖y‖ ^ 3 := by
            calc r k ^ 3 ≤ (2 * ‖y‖) ^ 3 := pow_le_pow_left₀ (by linarith [hr_ge k]) hr_lt 3
              _ = 8 * ‖y‖ ^ 3 := by ring
          have h1 : |r k ^ 3 * (1 - ⟪w k, spatialSign (q k - y)⟫_ℝ)| ≤ 16 * ‖y‖ ^ 3 := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            calc r k ^ 3 * |1 - ⟪w k, spatialSign (q k - y)⟫_ℝ|
                ≤ (8 * ‖y‖ ^ 3) * 2 := mul_le_mul hr3 hsp (abs_nonneg _) (by positivity)
              _ = 16 * ‖y‖ ^ 3 := by ring
          have h2' : |(r k / 2) * (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2)| ≤ 2 * ‖y‖ ^ 3 := by
            rw [abs_mul, abs_of_nonneg (by linarith [hr_ge k])]
            calc (r k / 2) * |‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2|
                ≤ ‖y‖ * (2 * ‖y‖ ^ 2) :=
                  mul_le_mul (by linarith) h2_le (abs_nonneg _) (norm_nonneg _)
              _ = 2 * ‖y‖ ^ 3 := by ring
          exact (abs_sub _ _).trans (by nlinarith [show 0 ≤ ‖y‖ ^ 3 by positivity]))
        (fun y ↦ by
          have h1 := (hw_sub.inner
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y))).mul
            ((tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖y‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2))).sub
              ((hw_sub.inner
                (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ y) atTop (𝓝 y))).pow 2))
          rw [norm_orthProj_sq hu₀ y]
          simpa only [real_inner_comm y u₀] using h1)
    -- Step 2: evaluate the truncated integral via spatial-sign optimality and covariance projection
    refine hf_dom.congr fun k ↦ ?_
    dsimp [f]
    have hinner_int : Integrable (fun y : E ↦ ⟪w k, spatialSign (q k - y)⟫_ℝ) μ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (w k)).integrable_comp (integrable_spatialSign_sub_left μ (q k))
    have hproj_cov : Matrix.trace (TauCeti.covMatrix μ) -
        ⟪(TauCeti.covMatrix μ).toEuclideanLin (w k), w k⟫_ℝ =
        ∫ y, (‖y‖ ^ 2 - ⟪w k, y⟫_ℝ ^ 2) ∂μ := by
      rw [← integral_norm_orthProj_sq_of_integral_eq_zero h2 hm0 (hw_norm k)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only
        rw [norm_orthProj_sq (hw_norm k), real_inner_comm y (w k)])
    have hsub := integral_sub
      (((integrable_const (1 : ℝ)).sub hinner_int).const_mul (r k ^ 3))
      ((hnorm_sq_int.sub (integrable_inner_sq_of_memLp_two h2 (w k))).const_mul (r k / 2))
    simp only [Pi.sub_apply] at hsub
    rw [hsub, integral_const_mul, integral_const_mul,
      integral_one_sub_inner_spatialSign_sub hμ (hα_01 k).1 (hα_01 k).2 hu₀ (w k), hproj_cov]
  -- Step 3: subtract the two vanishing second-order directional correction terms
  have hdir := μ.tendsto_norm_mul_geometricQuantile_sub_dir_of_integral_eq_zero hμ h2 hm0 u
  have hcorr1 : Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀)
        (α / 2) * ‖q‖⁻¹ * ‖‖q‖ • (q - ‖q‖ • u₀)‖ ^ 2)
      (𝓝[<] 1) (𝓝 0) := by
    simpa using (((tendsto_nhdsWithin_iff.mp tendsto_id).1.div_const 2).mul
      (tendsto_inv_atTop_zero.comp hnorm_nhds)).mul ((hdir.norm).pow 2)
  have hcorr2 : Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • u₀); let w := spatialSign q
        let cov := TauCeti.covMatrix μ
        (1 / 2) * ⟪cov.toEuclideanLin (u₀ + w), -(‖q‖⁻¹ • (‖q‖ • (q - ‖q‖ • u₀)))⟫_ℝ)
      (𝓝[<] 1) (𝓝 0) := by
    have hvec1 := ((LinearMap.continuous_of_finiteDimensional
      (TauCeti.covMatrix μ).toEuclideanLin).tendsto (u₀ + u₀)).comp
      (tendsto_const_nhds.add hsign_nhds)
    have hvec2 : Tendsto
        (fun α : ℝ ↦ -(‖μ.geometricQuantile (α • u₀)‖⁻¹ •
          (‖μ.geometricQuantile (α • u₀)‖ •
            (μ.geometricQuantile (α • u₀) - ‖μ.geometricQuantile (α • u₀)‖ • u₀))))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hnorm_nhds).smul hdir).neg
    have hprod :=
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) (𝓝[<] 1) (𝓝 (1 / 2))).mul
        (hvec1.inner hvec2)
    simpa only [Function.comp_apply, inner_zero_right, mul_zero] using hprod
  have htot := (hmain_exp.sub hcorr1).add hcorr2
  simp only [sub_zero, add_zero, orthProj_apply] at htot
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr (TauCeti.isHermitian_covMatrix μ)
  refine htot.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm_nhds 1] with α hr1
  dsimp only; set q := μ.geometricQuantile (α • u₀); set r := ‖q‖; set w := spatialSign q
  set cov := TauCeti.covMatrix μ; have hr_pos : 0 < r := by linarith
  have hq_ne : q ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  have hw_norm : ‖w‖ = 1 := norm_spatialSign_of_ne_zero hq_ne
  have hq_eq := norm_smul_spatialSign_of_ne_zero hq_ne
  have hdiff_sq : ‖r • (q - r • u₀)‖ ^ 2 = 2 * r ^ 4 * (1 - ⟪w, u₀⟫_ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, ← hq_eq, ← smul_sub,
      norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow, norm_sub_sq_real, hw_norm, hu₀]; ring
  have hterm1 : (α / 2) * r⁻¹ * ‖r • (q - r • u₀)‖ ^ 2 = α * r ^ 3 * (1 - ⟪w, u₀⟫_ℝ) := by
    rw [hdiff_sq]; field_simp [hr_pos.ne']
  have hterm2 : (1 / 2) * ⟪cov.toEuclideanLin (u₀ + w), -(r⁻¹ • (r • (q - r • u₀)))⟫_ℝ =
      (r / 2) * (⟪cov.toEuclideanLin u₀, u₀⟫_ℝ - ⟪cov.toEuclideanLin w, w⟫_ℝ) := by
    rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul, neg_sub, ← hq_eq, ← smul_sub,
      inner_smul_right, map_add, inner_add_left, inner_sub_right, inner_sub_right,
      hsymm w u₀, real_inner_comm w (cov.toEuclideanLin u₀)]; ring
  rw [hterm1, hterm2]; ring

private lemma integral_inner_mul_norm_orthProj_sq_shift {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] (h3 : MemLp id 3 μ)
    {u₀ : EuclideanSpace ℝ ι} (hu₀ : ‖u₀‖ = 1) :
    ∫ x, ⟪x - ∫ y, y ∂μ, u₀⟫_ℝ * ‖orthProj u₀ (x - ∫ y, y ∂μ)‖ ^ 2 ∂μ +
      ⟪∫ y, y ∂μ, u₀⟫_ℝ *
        (Matrix.trace (TauCeti.covMatrix μ) - ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ) =
      ∫ x, ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 ∂μ -
        ⟪(2 : ℝ) • (TauCeti.covMatrix μ).toEuclideanLin u₀ +
          ⟪∫ y, y ∂μ, u₀⟫_ℝ • (∫ y, y ∂μ), orthProj u₀ (∫ y, y ∂μ)⟫_ℝ := by
  let E := EuclideanSpace ℝ ι; let m : E := ∫ y, y ∂μ
  change ∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ +
      ⟪m, u₀⟫_ℝ *
        (Matrix.trace (TauCeti.covMatrix μ) - ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ) =
      ∫ x, ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 ∂μ -
        ⟪(2 : ℝ) • (TauCeti.covMatrix μ).toEuclideanLin u₀ + ⟪m, u₀⟫_ℝ • m, orthProj u₀ m⟫_ℝ
  let μ₀ : Measure E := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have h2 : MemLp id 2 μ := h3.mono_exponent (by norm_num)
  have hμ₀_mem2 : MemLp id 2 μ₀ := memLp_map_sub h2 m
  have hμ₀_mean : ∫ y, y ∂μ₀ = 0 := integral_map_sub_self μ (h2.integrable one_le_two)
  have hx_int : Integrable (fun x : E ↦ x) μ := h2.integrable one_le_two
  have hcov_shift := covMatrix_map_sub_const μ h2 m
  have hmeas_shift : AEMeasurable (fun x : E ↦ x - m) μ :=
    (continuous_id.sub (continuous_const : Continuous fun _ : E ↦ m)).measurable.aemeasurable
  -- Step 1: express trace-covariance and cross-covariance terms as shifted integrals
  have hcov_trace : Matrix.trace (TauCeti.covMatrix μ) -
      ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ =
      ∫ x, ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ := by
    have h1 := integral_norm_orthProj_sq_of_integral_eq_zero hμ₀_mem2 hμ₀_mean hu₀
    rw [hcov_shift] at h1
    rw [← h1]
    exact integral_map hmeas_shift
      (by fun_prop : Continuous fun y : E ↦ ‖orthProj u₀ y‖ ^ 2).aestronglyMeasurable
  have hcov_cross : ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, orthProj u₀ m⟫_ℝ =
      ∫ x, ⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ ∂μ := by
    have hvec := integral_inner_smul_orthProj_of_integral_eq_zero hμ₀_mem2 hμ₀_mean u₀
    rw [hcov_shift] at hvec
    have hcomm := (innerSLFlip ℝ (orthProj u₀ m)).integral_comp_comm
      (((hμ₀_mem2.continuousLinearMap_comp (𝕜 := ℝ) (innerSL ℝ u₀)).smul
        (hμ₀_mem2.continuousLinearMap_comp (𝕜 := ℝ) (orthProj u₀))).integrable le_rfl)
    have hcomm' : ∫ x : EuclideanSpace ℝ ι,
        ⟪u₀, x⟫_ℝ * ⟪(orthProj u₀) x, (orthProj u₀) m⟫_ℝ ∂μ₀ =
        ⟪∫ x : EuclideanSpace ℝ ι, ⟪u₀, x⟫_ℝ • (orthProj u₀) x ∂μ₀, (orthProj u₀) m⟫_ℝ := by
      refine Eq.trans ?_ (hcomm.trans rfl)
      congr 1 with x
      change ⟪u₀, x⟫_ℝ * ⟪(orthProj u₀) x, (orthProj u₀) m⟫_ℝ =
        ⟪⟪u₀, x⟫_ℝ • (orthProj u₀) x, (orthProj u₀) m⟫_ℝ
      rw [inner_smul_left, RCLike.conj_to_real]
    have hproj_symm : ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, orthProj u₀ m⟫_ℝ =
        ⟪orthProj u₀ ((TauCeti.covMatrix μ).toEuclideanLin u₀), orthProj u₀ m⟫_ℝ := by
      rw [real_inner_comm, inner_orthProj_left hu₀, real_inner_comm]
    rw [hproj_symm, ← hvec, ← hcomm']
    refine (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)).trans
      (integral_map hmeas_shift
        (by fun_prop : Continuous fun y : E ↦
          ⟪y, u₀⟫_ℝ * ⟪orthProj u₀ y, orthProj u₀ m⟫_ℝ).aestronglyMeasurable)
    rw [real_inner_comm u₀ y]
  have hinner_m : ⟪(2 : ℝ) • (TauCeti.covMatrix μ).toEuclideanLin u₀ +
      ⟪m, u₀⟫_ℝ • m, orthProj u₀ m⟫_ℝ =
      2 * ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, orthProj u₀ m⟫_ℝ +
        ⟪m, u₀⟫_ℝ * ‖orthProj u₀ m‖ ^ 2 := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, show ⟪m, orthProj u₀ m⟫_ℝ = ‖orthProj u₀ m‖ ^ 2 by
        rw [real_inner_comm, inner_orthProj_left (E := E) hu₀, real_inner_self_eq_norm_sq]]
  -- Step 2: establish integrability and vanishing first moments of the centered terms
  have hInt_cube : Integrable (fun x : E ↦ ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2) μ :=
    integrable_inner_mul_norm_orthProj_sq h3 hu₀
  have hInt_sub : Integrable (fun x : E ↦ ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2) μ :=
    (integrable_inner_mul_norm_orthProj_sq (memLp_map_sub h3 m) hu₀).comp_aemeasurable
      hmeas_shift
  have hInt_sq : Integrable (fun x : E ↦ ‖orthProj u₀ (x - m)‖ ^ 2) μ := by
    change Integrable ((fun y : E ↦ ‖orthProj u₀ y‖ ^ 2) ∘ fun x ↦ x - m) μ
    refine ((integrable_norm_sq_of_memLp hμ₀_mem2).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y ↦ ?_)).comp_aemeasurable hmeas_shift
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_orthProj_le hu₀ y, norm_nonneg (orthProj u₀ y), norm_nonneg y]
  have hInt_cr : Integrable
      (fun x : E ↦ ⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ) μ := by
    change Integrable ((fun y : E ↦ ⟪y, u₀⟫_ℝ * ⟪orthProj u₀ y, orthProj u₀ m⟫_ℝ) ∘
      fun x ↦ x - m) μ
    refine (((integrable_norm_sq_of_memLp hμ₀_mem2).const_mul ‖orthProj u₀ m‖).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun y ↦ ?_)).comp_aemeasurable hmeas_shift
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |⟪y, u₀⟫_ℝ| ≤ ‖y‖ := by simpa [hu₀] using abs_real_inner_le_norm y u₀
    have h2 : |⟪orthProj u₀ y, orthProj u₀ m⟫_ℝ| ≤ ‖y‖ * ‖orthProj u₀ m‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_orthProj_le hu₀ y) (norm_nonneg _))
    exact (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)).trans (by ring_nf; rfl)
  have hsub_int : Integrable (fun x : E ↦ x - m) μ := hx_int.sub (integrable_const m)
  have hsub_zero : ∫ x : E, (x - m) ∂μ = 0 := by
    rw [integral_sub hx_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hL1 : Integrable (fun x : E ↦ ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ) μ :=
    ((innerSLFlip ℝ (orthProj u₀ m)).comp (orthProj u₀)).integrable_comp hsub_int
  have hL2 : Integrable (fun x : E ↦ ⟪x - m, u₀⟫_ℝ) μ := (innerSLFlip ℝ u₀).integrable_comp hsub_int
  have hV1 : ∫ x, ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ ∂μ = 0 := by
    have hc := ((innerSLFlip ℝ (orthProj u₀ m)).comp (orthProj u₀)).integral_comp_comm hsub_int
    exact hc.trans (by simp [hsub_zero])
  have hV2 : ∫ x, ⟪x - m, u₀⟫_ℝ ∂μ = 0 := by
    have hc := (innerSLFlip ℝ u₀).integral_comp_comm hsub_int
    exact hc.trans (by simp [hsub_zero])
  -- Step 3: combine via pointwise expansion of the third-moment integrand
  have hpt : ∀ x : E,
      ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 -
        (⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
          ⟪m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
          2 * (⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ)) =
      (2 * ⟪m, u₀⟫_ℝ) * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ +
        ‖orthProj u₀ m‖ ^ 2 * ⟪x - m, u₀⟫_ℝ + ⟪m, u₀⟫_ℝ * ‖orthProj u₀ m‖ ^ 2 := fun x ↦ by
    have hx1 : ⟪x, u₀⟫_ℝ = ⟪x - m, u₀⟫_ℝ + ⟪m, u₀⟫_ℝ := by rw [inner_sub_left]; ring
    have hx2 : ‖orthProj u₀ x‖ ^ 2 =
        ‖orthProj u₀ (x - m)‖ ^ 2 + 2 * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ +
          ‖orthProj u₀ m‖ ^ 2 := by
      have hp : orthProj u₀ x = orthProj u₀ (x - m) + orthProj u₀ m := by
        rw [← map_add, sub_add_cancel]
      rw [hp, norm_add_sq_real]
    rw [hx1, hx2]; ring
  have hcomb : ∫ x, ⟪x, u₀⟫_ℝ * ‖orthProj u₀ x‖ ^ 2 ∂μ -
      (∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ +
        ⟪m, u₀⟫_ℝ * ∫ x, ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ +
        2 * ∫ x, ⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ ∂μ) =
      ⟪m, u₀⟫_ℝ * ‖orthProj u₀ m‖ ^ 2 := by
    have hsum_int : Integrable (fun x : E ↦
        ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
          ⟪m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
          2 * (⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ)) μ :=
      (hInt_sub.add (hInt_sq.const_mul _)).add (hInt_cr.const_mul _)
    have h12 : ∫ x, (⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
        ⟪m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2) ∂μ =
        ∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ +
        ⟪m, u₀⟫_ℝ * ∫ x, ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ := by
      have ha := integral_add hInt_sub (hInt_sq.const_mul ⟪m, u₀⟫_ℝ)
      rw [← integral_const_mul]; exact ha
    have h123 : ∫ x, (⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
        ⟪m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
        2 * (⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ)) ∂μ =
        ∫ x, (⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 +
          ⟪m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2) ∂μ +
        2 * ∫ x, ⟪x - m, u₀⟫_ℝ * ⟪orthProj u₀ (x - m), orthProj u₀ m⟫_ℝ ∂μ := by
      have ha := integral_add (hInt_sub.add (hInt_sq.const_mul ⟪m, u₀⟫_ℝ)) (hInt_cr.const_mul 2)
      simp only [Pi.add_apply] at ha
      rw [← integral_const_mul]; exact ha
    have hsub := integral_sub hInt_cube hsum_int
    have ha1 := integral_add ((hL1.const_mul (2 * ⟪m, u₀⟫_ℝ)).add
      (hL2.const_mul (‖orthProj u₀ m‖ ^ 2))) (integrable_const (⟪m, u₀⟫_ℝ * ‖orthProj u₀ m‖ ^ 2))
    have ha2 := integral_add (hL1.const_mul (2 * ⟪m, u₀⟫_ℝ)) (hL2.const_mul (‖orthProj u₀ m‖ ^ 2))
    simp only [Pi.add_apply] at ha1 ha2
    rw [← h12, ← h123, ← hsub, integral_congr_ae (Filter.Eventually.of_forall hpt),
      ha1, ha2, integral_const_mul, integral_const_mul, hV1, hV2,
      integral_const, probReal_univ, one_smul]; ring
  rw [hcov_trace, hinner_m, hcov_cross]; linarith [hcomb]

/-- **Girard–Stupfler (2017, Proposition 6.3) third-moment radial asymptotic expansion**:
for any singleton-null probability measure `μ` on `EuclideanSpace ℝ ι` not supported on any line
and having a finite third moment,
`‖q_α‖ * (‖q_α‖ ^ 2 * (1 - α) - (1 / 2) * (tr(Σ) - ⟪Σ u, u⟫))` converges as `α → 1⁻` to
`∫ x, ⟪x, u⟫ * ‖P⊥ x‖ ^ 2 ∂μ - ⟪2 • (Σ u) + ⟪m, u⟫ • m, P⊥ m⟫`. -/
theorem tendsto_norm_mul_sub_first_order_geometricQuantile
    {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ.NotSupportedOnLine)
    (h3 : MemLp id 3 μ) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Tendsto
      (fun α : ℝ ↦
        let q := μ.geometricQuantile (α • (u : EuclideanSpace ℝ ι))
        let cov := TauCeti.covMatrix μ
        ‖q‖ * (‖q‖ ^ 2 * (1 - α) - (1 / 2) * (Matrix.trace cov -
          ⟪cov.toEuclideanLin (u : EuclideanSpace ℝ ι), (u : EuclideanSpace ℝ ι)⟫_ℝ)))
      (𝓝[<] 1)
      (𝓝 (∫ x, ⟪x, (u : EuclideanSpace ℝ ι)⟫_ℝ *
        ‖x - ⟪x, (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)‖ ^ 2 ∂μ -
        ⟪(2 : ℝ) • (TauCeti.covMatrix μ).toEuclideanLin (u : EuclideanSpace ℝ ι) +
          ⟪∫ x, x ∂μ, (u : EuclideanSpace ℝ ι)⟫_ℝ • (∫ x, x ∂μ),
          (∫ x, x ∂μ) -
            ⟪∫ x, x ∂μ, (u : EuclideanSpace ℝ ι)⟫_ℝ • (u : EuclideanSpace ℝ ι)⟫_ℝ)) := by
  let E := EuclideanSpace ℝ ι; let u₀ : E := (u : E)
  have hu₀ : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp u.2; have : Nontrivial E := hμ.nontrivial
  -- Step 1: pass to the centered measure `μ₀ = (x ↦ x - m) # μ`
  let m : E := ∫ x, x ∂μ; let μ₀ : Measure E := μ.map (fun x ↦ x - m)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_map_sub μ m
  have hμ₀_null : NullSingletonClass μ₀ := nullSingletonClass_map_sub μ m
  have hμ₀_line : μ₀.NotSupportedOnLine := notSupportedOnLine_map_sub hμ m
  have h2 : MemLp id 2 μ := h3.mono_exponent (by norm_num)
  have hμ₀_mem2 : MemLp id 2 μ₀ := memLp_map_sub h2 m
  have hμ₀_mem3 : MemLp id 3 μ₀ := memLp_map_sub h3 m
  have hμ₀_mean : ∫ x, x ∂μ₀ = 0 := integral_map_sub_self μ (h2.integrable one_le_two)
  have hcov_shift := covMatrix_map_sub_const μ h2 m
  let C : ℝ := (1 / 2) * (Matrix.trace (TauCeti.covMatrix μ) -
    ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ)
  -- Step 2: apply the centered third-moment expansion and first-order radial rates
  have hcent3 := tendsto_norm_mul_sub_first_order_geometricQuantile_of_integral_eq_zero
    hμ₀_line hμ₀_mem3 hμ₀_mean u
  rw [hcov_shift] at hcent3
  have hint_shift : ∫ y, ⟪y, u₀⟫_ℝ * ‖y - ⟪y, u₀⟫_ℝ • u₀‖ ^ 2 ∂μ₀ =
      ∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ :=
    (integral_map (by fun_prop : Measurable fun x : E ↦ x - m).aemeasurable
      (by fun_prop : Continuous fun y : E ↦
        ⟪y, u₀⟫_ℝ * ‖y - ⟪y, u₀⟫_ℝ • u₀‖ ^ 2).aestronglyMeasurable).trans
      (by simp only [orthProj_apply]; rfl)
  rw [hint_shift] at hcent3
  have hmain2 := μ.tendsto_norm_sq_mul_one_sub_geometricQuantile hμ h2 u
  have hcent2 := μ₀.tendsto_norm_sq_mul_one_sub_geometricQuantile hμ₀_line hμ₀_mem2 u
  rw [hcov_shift] at hcent2
  have hnorm0 := μ₀.tendsto_norm_geometricQuantile_nhdsLT_one hμ₀_line u
  have hsign0 := μ₀.tendsto_spatialSign_geometricQuantile_nhdsLT_one hμ₀_line u
  have hnorm_main := μ.tendsto_norm_geometricQuantile_nhdsLT_one hμ u
  have hratio := tendsto_norm_ratio_map_sub hμ m u
  have ht1 : Tendsto
      (fun α : ℝ ↦ (‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖) *
        (‖μ₀.geometricQuantile (α • u₀)‖ * (‖μ₀.geometricQuantile (α • u₀)‖ ^ 2 * (1 - α) - C)))
      (𝓝[<] 1) (𝓝 (1 * ∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ)) := hratio.mul hcent3
  rw [one_mul] at ht1
  have ht2a : Tendsto
      (fun α : ℝ ↦ 2 * (‖μ.geometricQuantile (α • u₀)‖ / ‖μ₀.geometricQuantile (α • u₀)‖) *
        ⟪spatialSign (μ₀.geometricQuantile (α • u₀)), m⟫_ℝ *
        (‖μ₀.geometricQuantile (α • u₀)‖ ^ 2 * (1 - α)))
      (𝓝[<] 1) (𝓝 (2 * 1 * ⟪u₀, m⟫_ℝ * C)) :=
    (((tendsto_const_nhds.mul hratio).mul (hsign0.inner tendsto_const_nhds)).mul hcent2)
  have ht2b : Tendsto
      (fun α : ℝ ↦ ‖m‖ ^ 2 * ‖μ.geometricQuantile (α • u₀)‖⁻¹ *
        (‖μ.geometricQuantile (α • u₀)‖ ^ 2 * (1 - α)))
      (𝓝[<] 1) (𝓝 (‖m‖ ^ 2 * 0 * C)) :=
    ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm_main)).mul hmain2)
  have ht_all := ht1.add (ht2a.add ht2b)
  have hlim_eq : ∫ x, ⟪x - m, u₀⟫_ℝ * ‖orthProj u₀ (x - m)‖ ^ 2 ∂μ +
      (2 * 1 * ⟪u₀, m⟫_ℝ * C + ‖m‖ ^ 2 * 0 * C) =
      ∫ x, ⟪x, u₀⟫_ℝ * ‖x - ⟪x, u₀⟫_ℝ • u₀‖ ^ 2 ∂μ -
        ⟪(2 : ℝ) • (TauCeti.covMatrix μ).toEuclideanLin u₀ +
          ⟪m, u₀⟫_ℝ • m, m - ⟪m, u₀⟫_ℝ • u₀⟫_ℝ := by
    have h0 := integral_inner_mul_norm_orthProj_sq_shift h3 hu₀
    simp only [orthProj_apply] at h0
    have h1 : 2 * 1 * ⟪u₀, m⟫_ℝ * C + ‖m‖ ^ 2 * 0 * C =
        ⟪m, u₀⟫_ℝ * (Matrix.trace (TauCeti.covMatrix μ) -
          ⟪(TauCeti.covMatrix μ).toEuclideanLin u₀, u₀⟫_ℝ) := by
      dsimp [C]; rw [real_inner_comm u₀ m]; ring
    simp only [orthProj_apply]; rw [h1, h0]
  rw [hlim_eq] at ht_all
  -- Step 3: equate the decomposed sum with `r * (r ^ 2 * (1 - α) - C)` via `r² - r₀²`
  refine ht_all.congr' ?_
  filter_upwards [tendsto_atTop.mp hnorm0 1, tendsto_atTop.mp hnorm_main 1,
    Ioo_mem_nhdsLT zero_lt_one] with α hr0 hr1 hα01
  dsimp only; have hr_main_pos : 0 < ‖μ.geometricQuantile (α • u₀)‖ := by linarith
  rw [geometricQuantile_eq_geometricQuantile_map_sub_add hμ m (α • u₀)
    (norm_smul_unit_lt_one hα01.1.le hα01.2 hu₀)] at hr_main_pos ⊢
  set q0 := μ₀.geometricQuantile (α • u₀); set r0 := ‖q0‖; set r := ‖q0 + m‖
  have hr0_pos : 0 < r0 := by dsimp [r0, q0]; linarith
  have hinner : ⟪q0, m⟫_ℝ = r0 * ⟪spatialSign q0, m⟫_ℝ := by
    conv_lhs => rw [← norm_smul_spatialSign_of_ne_zero (norm_ne_zero_iff.mp hr0_pos.ne')]
    rw [inner_smul_left, RCLike.conj_to_real]
  have hsq : r ^ 2 - r0 ^ 2 = 2 * r0 * ⟪spatialSign q0, m⟫_ℝ + ‖m‖ ^ 2 := by
    dsimp [r, r0]; rw [norm_add_sq_real]; dsimp [r0] at hinner; rw [hinner]; ring
  calc
    (r / r0) * (r0 * (r0 ^ 2 * (1 - α) - C)) +
        (2 * (r / r0) * ⟪spatialSign q0, m⟫_ℝ * (r0 ^ 2 * (1 - α)) +
          ‖m‖ ^ 2 * r⁻¹ * (r ^ 2 * (1 - α))) =
        r * (r0 ^ 2 * (1 - α) - C) +
          r * (2 * r0 * ⟪spatialSign q0, m⟫_ℝ + ‖m‖ ^ 2) * (1 - α) := by
      field_simp [hr0_pos.ne', hr_main_pos.ne']
    _ = r * (r0 ^ 2 * (1 - α) - C) + r * (r ^ 2 - r0 ^ 2) * (1 - α) := by rw [hsq]
    _ = r * (r ^ 2 * (1 - α) - C) := by ring

end ThirdMoment

end MeasureTheory.Measure

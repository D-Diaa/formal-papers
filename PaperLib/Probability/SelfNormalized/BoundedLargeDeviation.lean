module

public import PaperLib.Probability.SelfNormalized.BoundedTiltMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Self-Normalized Moderate Deviations for Bounded-Support Increments (Large Deviations)

This module proves the large-deviation regime (`6 ≤ x`) of the Jing–Shao–Wang (2003) /
Shao–Zhou (2016) bounded-support self-normalized moderate deviation estimate on
`(Fin n → ℝ, Measure.pi (fun _ ↦ μ))` via quadratic exponential tilting:

- `ProbabilityTheory.bounded_selfNorm_moderate_deviation_large_x`: for a probability measure `μ`
  supported on `[-(1 + x)⁻¹, (1 + x)⁻¹]` with nearly normalized moments controlled by
  `R ≤ exp (-32)`,
  `|(Measure.pi (fun _ : Fin n ↦ μ)).real {y | x * √(∑ y i ^ 2) ≤ ∑ y i} - gaussianQ x|` is at
  most `350000 * R * gaussianQ x`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

private lemma exp_neg_32_le_inv_2048_ld : Real.exp (-32) ≤ 1 / 2048 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h11 : (2048 : ℝ) ≤ Real.exp 32 := by
    calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h2 11
      _ = Real.exp 11 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 32 := Real.exp_le_exp.mpr (by norm_num)
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h11

/-! ### Main term and half-sample tilted gap bounds (`6 ≤ x`) -/

private lemma large_x_main_term_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 6 ≤ x) (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bd : ∀ u, |φ u| ≤ 3 / 2)
    (hZn_diff : |(∫ u, Real.exp (φ u) ∂μ) ^ n - 1| ≤ 28 * R)
    (hnmφ_diff : |(n : ℝ) * (μ.withDensity fun u ↦ ENNReal.ofReal
        (Real.exp (φ u) / ∫ v, Real.exp (φ v) ∂μ))[φ] - x ^ 2 / 2| ≤ 47 * R)
    (hnvar_diff : |(n : ℝ) * Var[φ; μ.withDensity fun u ↦ ENNReal.ofReal
        (Real.exp (φ u) / ∫ v, Real.exp (φ v) ∂μ)] - x ^ 2| ≤ 74 * R)
    (hmom3_ν : (n : ℝ) * (∫ u, |φ u - (μ.withDensity fun u ↦ ENNReal.ofReal
        (Real.exp (φ u) / ∫ v, Real.exp (φ v) ∂μ))[φ]| ^ 3
          ∂(μ.withDensity fun u ↦ ENNReal.ofReal
            (Real.exp (φ u) / ∫ v, Real.exp (φ v) ∂μ))) ≤ 112 * R) :
    |(Measure.pi (fun _ : Fin n ↦ μ)).real {y : Fin n → ℝ | x ^ 2 / 2 ≤ ∑ i, φ (y i)} -
        gaussianQ x| ≤ 25000 * R * gaussianQ x := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_ld
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  set Z := ∫ u, Real.exp (φ u) ∂μ
  set ν := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  set Pμ := Measure.pi (fun _ : Fin n ↦ μ)
  set Pν := Measure.pi (fun _ : Fin n ↦ ν)
  set mφ := ν[φ]
  set σ := Real.sqrt ((n : ℝ) * Var[φ; ν])
  have hx2_ge36 : (36 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
  have hnvar_ge : x ^ 2 / 2 ≤ (n : ℝ) * Var[φ; ν] := by
    have h1 := (abs_le.mp hnvar_diff).1
    linarith only [h1, hx2_ge36, hR_2048]
  have hvar_pos : 0 < Var[φ; ν] := by nlinarith only [hnvar_ge, hx2_ge36, hn_pos]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by nlinarith only [hnvar_ge, hx2_ge36])
  have hσ_ge_half : x / 2 ≤ σ := by
    have h1 : (x / 2) ^ 2 ≤ (n : ℝ) * Var[φ; ν] := by nlinarith only [hnvar_ge, hx2_ge36]
    exact (Real.sqrt_sq (by linarith only [hx_pos])).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hσ_sub : |σ - x| ≤ 74 * R / x := by
    have hsq : σ ^ 2 - x ^ 2 = (n : ℝ) * Var[φ; ν] - x ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith only [hnvar_ge, hx2_ge36])]
    have hfac : |σ - x| * (σ + x) = |σ ^ 2 - x ^ 2| := by
      have h1 : σ ^ 2 - x ^ 2 = (σ - x) * (σ + x) := by ring
      have hpos : 0 < σ + x := by linarith only [hσ_pos, hx_pos]
      rw [h1, abs_mul, abs_of_pos hpos]
    have h1 : |σ - x| * x ≤ 74 * R := by
      have h2 := (abs_le.mp hnvar_diff).2
      have h3 : |σ ^ 2 - x ^ 2| ≤ 74 * R := by rw [hsq]; exact hnvar_diff
      nlinarith only [hfac, h3, abs_nonneg (σ - x), hσ_pos]
    exact (le_div_iff₀ hx_pos).mpr h1
  -- Rewrite `Pμ.real {W_n ≥ x^2 / 2}` via `pi_measureReal_eq_expTilted`
  have hA_meas : MeasurableSet {y : Fin n → ℝ | x ^ 2 / 2 ≤ ∑ i, φ (y i)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i))
  have hchange := pi_measureReal_eq_expTilted (μ := μ) n hφ_meas hφ_bd hA_meas
  -- Push forward under standardization `U y = (∑ φ(y i) - n * mφ) / σ`
  let U : (Fin n → ℝ) → ℝ := fun y ↦ (∑ i, φ (y i) - (n : ℝ) * mφ) / σ
  have hU_meas : Measurable U :=
    ((Finset.measurable_sum _ fun i _ ↦
      hφ_meas.comp (measurable_pi_apply i)).sub_const _).div_const σ
  let νU : Measure ℝ := Pν.map U
  have hprob_νU : IsProbabilityMeasure νU :=
    ⟨by rw [Measure.map_apply hU_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set u₀ := (x ^ 2 / 2 - (n : ℝ) * mφ) / σ
  have hint_push : ∫ y in {y : Fin n → ℝ | x ^ 2 / 2 ≤ ∑ i, φ (y i)},
      Real.exp (-(∑ i, φ (y i))) ∂Pν =
      Real.exp (-(n : ℝ) * mφ) * ∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂νU := by
    have hpre : U ⁻¹' Set.Ici u₀ = {y : Fin n → ℝ | x ^ 2 / 2 ≤ ∑ i, φ (y i)} := by
      ext y; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, U, u₀,
        div_le_div_iff_of_pos_right hσ_pos]
      constructor <;> intro h <;> linarith only [h]
    have hpush : ∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂(Pν.map U) =
        ∫ y in U ⁻¹' Set.Ici u₀, Real.exp (-σ * U y) ∂Pν :=
      setIntegral_map measurableSet_Ici
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        hU_meas.aemeasurable
    rw [hpre] at hpush
    rw [hpush, ← integral_const_mul]
    refine setIntegral_congr_fun hA_meas fun y _ ↦ ?_
    rw [← Real.exp_add]; congr 1
    simp only [U]; field_simp [hσ_pos.ne']; ring
  -- Apply `abs_integral_exp_neg_mul_Ici_sub_gaussian_le` to `νU`
  set Δ := 27 * ((n : ℝ) * ∫ u, |φ u - mφ| ^ 3 ∂ν) / σ ^ 3
  have hbe_νU : ∀ t : ℝ, |νU.real (Set.Iic t) - cdf (gaussianReal 0 1) t| ≤ Δ := fun t ↦ by
    have h1 : νU.real (Set.Iic t) = Pν.real {y : Fin n → ℝ | U y ≤ t} := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hU_meas measurableSet_Iic]; rfl
    rw [h1]
    exact pi_map_cdf_sub_gaussian_le (ν := ν) hn hφ_meas (Eventually.of_forall hφ_bd) hvar_pos t
  have hexp_cmp := abs_integral_exp_neg_mul_Ici_sub_gaussian_le (ν := νU) hσ_pos u₀ hbe_νU
  -- Multiply by `exp (-n * mφ)`
  have hI_cmp : |Real.exp (-(n : ℝ) * mφ) * (∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂νU) -
      Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) * gaussianQ (σ + u₀)| ≤
      2 * Real.exp (-x ^ 2 / 2) * Δ := by
    have hlhs : Real.exp (-(n : ℝ) * mφ) * (∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂νU) -
        Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) * gaussianQ (σ + u₀) =
        Real.exp (-(n : ℝ) * mφ) *
          ((∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂νU) -
            Real.exp (σ ^ 2 / 2) * gaussianQ (σ + u₀)) := by
      have hexp_eq : Real.exp (-(n : ℝ) * mφ) * Real.exp (σ ^ 2 / 2) =
          Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_sub, ← mul_assoc, hexp_eq]
    have hrhs : Real.exp (-(n : ℝ) * mφ) * (2 * Real.exp (-σ * u₀) * Δ) =
        2 * Real.exp (-x ^ 2 / 2) * Δ := by
      have hexp : Real.exp (-(n : ℝ) * mφ) * Real.exp (-σ * u₀) = Real.exp (-x ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        simp only [u₀]; field_simp [hσ_pos.ne']; ring
      calc Real.exp (-(n : ℝ) * mφ) * (2 * Real.exp (-σ * u₀) * Δ)
          = 2 * (Real.exp (-(n : ℝ) * mφ) * Real.exp (-σ * u₀)) * Δ := by ring
        _ = 2 * Real.exp (-x ^ 2 / 2) * Δ := by rw [hexp]
    rw [hlhs, abs_mul, abs_of_pos (Real.exp_pos _), ← hrhs]
    exact mul_le_mul_of_nonneg_left hexp_cmp (Real.exp_nonneg _)
  -- Bound the Berry–Esseen error term `2 * exp (-x^2 / 2) * Δ ≤ 7000 * R * gaussianQ x`
  have hx_ratio : (1 + x) / x ^ 3 ≤ 1 / 30 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : x ^ 3 - 30 * (1 + x) = x * (x ^ 2 - 30) - 30 := by ring
    nlinarith only [hx, hx2_ge36, h1]
  have hbe_err : 2 * Real.exp (-x ^ 2 / 2) * Δ ≤ 7000 * R * gaussianQ x := by
    have hΔ_le : Δ ≤ 24192 * R / x ^ 3 := by
      have hσ3 : x ^ 3 / 8 ≤ σ ^ 3 := by
        calc x ^ 3 / 8 = (x / 2) ^ 3 := by ring
          _ ≤ σ ^ 3 := pow_le_pow_left₀ (by linarith only [hx_pos]) hσ_ge_half 3
      calc Δ = 27 * ((n : ℝ) * ∫ u, |φ u - mφ| ^ 3 ∂ν) / σ ^ 3 := rfl
        _ ≤ (27 * (112 * R)) / (x ^ 3 / 8) :=
            div_le_div₀ (by positivity) (by linarith only [hmom3_ν]) (by positivity) hσ3
        _ = 24192 * R / x ^ 3 := by ring
    have hexp_q := exp_neg_sq_div_two_le_mul_gaussianQ hx_pos.le
    have hq_nn : 0 ≤ gaussianQ x := gaussianQ_nonneg x
    have h3q_nn : 0 ≤ 2 * (3 * (1 + x) * gaussianQ x) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hx])) hq_nn)
    have hΔ_nn : 0 ≤ Δ := by
      have : 0 ≤ ∫ u, |φ u - mφ| ^ 3 ∂ν :=
        integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
      exact div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hn_pos.le this))
        (pow_nonneg hσ_pos.le 3)
    calc 2 * Real.exp (-x ^ 2 / 2) * Δ
        ≤ 2 * (3 * (1 + x) * gaussianQ x) * (24192 * R / x ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_q (by norm_num)) hΔ_le hΔ_nn h3q_nn
      _ = 145152 * ((1 + x) / x ^ 3) * R * gaussianQ x := by ring
      _ ≤ 145152 * (1 / 30) * R * gaussianQ x := by
          have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le hq_nn
          nlinarith only [hx_ratio, hRq_nn]
      _ ≤ 7000 * R * gaussianQ x := by nlinarith only [hR0, hq_nn]
  -- Bound `|exp (σ^2 / 2 - n * mφ) * gaussianQ (σ + u₀) - gaussianQ x| ≤ 2000 * R * gaussianQ x`
  have hexp_fac : |Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) - 1| ≤ 168 * R := by
    have harg : |σ ^ 2 / 2 - (n : ℝ) * mφ| ≤ 84 * R := by
      have hsq : σ ^ 2 = (n : ℝ) * Var[φ; ν] :=
        Real.sq_sqrt (by nlinarith only [hnvar_ge, hx2_ge36])
      have hsplit : σ ^ 2 / 2 - (n : ℝ) * mφ =
          ((n : ℝ) * Var[φ; ν] - x ^ 2) / 2 - ((n : ℝ) * mφ - x ^ 2 / 2) := by rw [hsq]; ring
      rw [hsplit]
      have ha := abs_sub (((n : ℝ) * Var[φ; ν] - x ^ 2) / 2) ((n : ℝ) * mφ - x ^ 2 / 2)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
      linarith only [ha, hnvar_diff, hnmφ_diff]
    have h1 : |σ ^ 2 / 2 - (n : ℝ) * mφ| ≤ 1 := harg.trans (by linarith only [hR_2048])
    exact (abs_exp_sub_one_le_two_mul h1).trans (by linarith only [harg])
  have hQ_shift : |gaussianQ (σ + u₀) - gaussianQ x| ≤ 1344 * R * gaussianQ x := by
    have hshift : |(σ + u₀) - x| ≤ 168 * R / x := by
      have hsplit : (σ + u₀) - x = (σ - x) + (x ^ 2 / 2 - (n : ℝ) * mφ) / σ := by
        simp only [u₀]; ring
      rw [hsplit]
      have ha := abs_add_le (σ - x) ((x ^ 2 / 2 - (n : ℝ) * mφ) / σ)
      rw [abs_div, abs_of_pos hσ_pos] at ha
      have hcomm : |x ^ 2 / 2 - (n : ℝ) * mφ| = |(n : ℝ) * mφ - x ^ 2 / 2| := abs_sub_comm _ _
      rw [hcomm] at ha
      have h2 : |(n : ℝ) * mφ - x ^ 2 / 2| / σ ≤ 94 * R / x := by
        calc |(n : ℝ) * mφ - x ^ 2 / 2| / σ ≤ (47 * R) / (x / 2) :=
              div_le_div₀ (by positivity) hnmφ_diff (by positivity) hσ_ge_half
          _ = 94 * R / x := by ring
      have hsum : 74 * R / x + 94 * R / x = 168 * R / x := by ring
      linarith only [ha, hσ_sub, h2, hsum]
    have hq := abs_gaussianQ_sub_le_mul_gaussianQ (x := x) (y := σ + u₀) (δ := 168 * R)
      (by linarith only [hx]) (by positivity) (by linarith only [hR_2048]) hshift
    have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
    nlinarith only [hq, hRq_nn]
  -- Combine all three errors with `Z ^ n`
  set I := Real.exp (-(n : ℝ) * mφ) * ∫ u in Set.Ici u₀, Real.exp (-σ * u) ∂νU
  have hI_diff : |I - gaussianQ x| ≤ 9000 * R * gaussianQ x := by
    have hmid : |Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) * gaussianQ (σ + u₀) - gaussianQ x| ≤
        2000 * R * gaussianQ x := by
      have hsplit : Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) * gaussianQ (σ + u₀) - gaussianQ x =
          (Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) - 1) * gaussianQ (σ + u₀) +
            (gaussianQ (σ + u₀) - gaussianQ x) := by ring
      rw [hsplit]
      have ha := abs_add_le ((Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) - 1) * gaussianQ (σ + u₀))
        (gaussianQ (σ + u₀) - gaussianQ x)
      rw [abs_mul, abs_of_pos (gaussianQ_pos _)] at ha
      have hQ_le2 : gaussianQ (σ + u₀) ≤ 2 * gaussianQ x := by
        have h1 := (abs_le.mp hQ_shift).2
        have h2 : 1344 * R ≤ 1 := by linarith only [hR_2048]
        nlinarith only [h1, h2, gaussianQ_nonneg x]
      have hprod : |Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) - 1| * gaussianQ (σ + u₀) ≤
          336 * R * gaussianQ x := by
        calc |Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) - 1| * gaussianQ (σ + u₀)
            ≤ (168 * R) * (2 * gaussianQ x) :=
              mul_le_mul hexp_fac hQ_le2 (gaussianQ_nonneg _) (by positivity)
          _ = 336 * R * gaussianQ x := by ring
      have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
      nlinarith only [ha, hprod, hQ_shift, hRq_nn]
    have htri :=
      abs_sub_le I (Real.exp (σ ^ 2 / 2 - (n : ℝ) * mφ) * gaussianQ (σ + u₀)) (gaussianQ x)
    linarith only [htri, hI_cmp, hbe_err, hmid]
  have hP_eq : Pμ.real {y : Fin n → ℝ | x ^ 2 / 2 ≤ ∑ i, φ (y i)} = Z ^ n * I := by
    rw [hchange, hint_push]
  rw [hP_eq]
  have hsplit : Z ^ n * I - gaussianQ x =
      Z ^ n * (I - gaussianQ x) + (Z ^ n - 1) * gaussianQ x := by ring
  rw [hsplit]
  have ha := abs_add_le (Z ^ n * (I - gaussianQ x)) ((Z ^ n - 1) * gaussianQ x)
  rw [abs_mul, abs_mul, abs_of_pos (gaussianQ_pos x)] at ha
  have hZn_le2 : |Z ^ n| ≤ 2 := by
    have h1 := (abs_le.mp hZn_diff).1
    have h2 := (abs_le.mp hZn_diff).2
    exact abs_le.mpr ⟨by linarith only [h1, hR_2048], by linarith only [h2, hR_2048]⟩
  have hprod1 : |Z ^ n| * |I - gaussianQ x| ≤ 2 * (9000 * R * gaussianQ x) :=
    mul_le_mul hZn_le2 hI_diff (abs_nonneg _) (by norm_num)
  have hprod2 : |Z ^ n - 1| * gaussianQ x ≤ 28 * R * gaussianQ x :=
    mul_le_mul_of_nonneg_right hZn_diff (gaussianQ_nonneg x)
  have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
  nlinarith only [ha, hprod1, hprod2, hRq_nn]

private lemma large_x_half_gap_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n k1 k2 : ℕ} (hn : 1 ≤ n) (hk2 : 1 ≤ k2) (hk1_le : k1 ≤ n) (hk2_le : k2 ≤ n)
    (hk2_third : (n : ℝ) / 3 ≤ (k2 : ℝ)) {x R : ℝ} (hx : 6 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hcube : (1 + x) ^ 6 ≤ 32 * (n : ℝ) * R ^ 2)
    (hν_supp : ∀ᵐ u ∂ν, |u| ≤ (1 + x)⁻¹)
    (hν_m2 : |(n : ℝ) * (∫ u, u ^ 2 ∂ν) - 1| ≤ 34 * R / (1 + x) ^ 2)
    (hν_m4 : (n : ℝ) * (∫ u, u ^ 4 ∂ν) ≤ 8 * R / (1 + x) ^ 4)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bd : ∀ u, |φ u| ≤ 3 / 2)
    (hvar_pos : 0 < Var[φ; ν]) (hnvar_ge : x ^ 2 / 2 ≤ (n : ℝ) * Var[φ; ν])
    (hmom3_ν : (n : ℝ) * (∫ u, |φ u - ν[φ]| ^ 3 ∂ν) ≤ 112 * R) :
    let P1 := Measure.pi (fun _ : Fin k1 ↦ ν)
    let P2 := Measure.pi (fun _ : Fin k2 ↦ ν)
    let A1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ ∑ i, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)
    let D1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ (x ^ 2 / 2) * A1 y1 ^ 2
    let E : Set ((Fin k1 → ℝ) × (Fin k2 → ℝ)) :=
      {p | |A1 p.1| ≤ 1 / 8 ∧ 0 < D1 p.1 ∧
        x ^ 2 / 2 - 2 * D1 p.1 ≤ ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) ∧
        ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) < x ^ 2 / 2}
    ∫ p in E, Real.exp (-(∑ i, φ (p.1 i) + ∑ j, φ (p.2 j))) ∂(P1.prod P2) ≤
      75000 * R * gaussianQ x := by
  intro P1 P2 A1 D1 E
  have hx_pos : 0 < x := by linarith only [hx]
  have hx2_ge36 : (36 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
  let W1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ ∑ i, φ (y1 i)
  let W2 : (Fin k2 → ℝ) → ℝ := fun y2 ↦ ∑ j, φ (y2 j)
  have hA1_meas : Measurable A1 :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub_const _
  have hD1_meas : Measurable D1 := measurable_const.mul (hA1_meas.pow_const 2)
  have hW1_meas : Measurable W1 :=
    Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i)
  have hW2_meas : Measurable W2 :=
    Finset.measurable_sum _ fun j _ ↦ hφ_meas.comp (measurable_pi_apply j)
  have hE_meas : MeasurableSet E := by
    have h1 : MeasurableSet {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | |A1 p.1| ≤ 1 / 8} :=
      measurableSet_le (continuous_abs.measurable.comp (hA1_meas.comp measurable_fst))
        measurable_const
    have h2 : MeasurableSet {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | 0 < D1 p.1} :=
      measurableSet_lt measurable_const (hD1_meas.comp measurable_fst)
    have h3 : MeasurableSet
        {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | x ^ 2 / 2 - 2 * D1 p.1 ≤ W1 p.1 + W2 p.2} :=
      measurableSet_le
        (measurable_const.sub (measurable_const.mul (hD1_meas.comp measurable_fst)))
        ((hW1_meas.comp measurable_fst).add (hW2_meas.comp measurable_snd))
    have h4 : MeasurableSet {p : (Fin k1 → ℝ) × (Fin k2 → ℝ) | W1 p.1 + W2 p.2 < x ^ 2 / 2} :=
      measurableSet_lt ((hW1_meas.comp measurable_fst).add (hW2_meas.comp measurable_snd))
        measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  -- Pointwise upper bound on `E`: `exp (-(W1 + W2)) ≤ exp (-x^2/2) * exp (2 * D1)`
  have hF_int : Integrable
      (E.indicator fun p : (Fin k1 → ℝ) × (Fin k2 → ℝ) ↦
        Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) (P1.prod P2) := by
    have hmeas : Measurable (fun p : (Fin k1 → ℝ) × (Fin k2 → ℝ) ↦
        Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) :=
      measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hD1_meas.comp measurable_fst)))
    refine Integrable.of_bound (hmeas.indicator hE_meas).aestronglyMeasurable
      (Real.exp (-x ^ 2 / 2) * Real.exp (x ^ 2 / 64)) (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      have hA : |A1 p.1| ≤ 1 / 8 := hp.1
      have hAsq : A1 p.1 ^ 2 ≤ 1 / 64 := by
        rw [← sq_abs]
        calc |A1 p.1| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA 2
          _ = 1 / 64 := by norm_num
      dsimp only [D1]; nlinarith only [hAsq, sq_nonneg x]
    · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
  have hlhs_int : Integrable
      (E.indicator fun p : (Fin k1 → ℝ) × (Fin k2 → ℝ) ↦ Real.exp (-(W1 p.1 + W2 p.2)))
      (P1.prod P2) := by
    refine Integrable.of_bound
      ((Real.continuous_exp.measurable.comp
        ((hW1_meas.comp measurable_fst).add (hW2_meas.comp measurable_snd)).neg).indicator
          hE_meas).aestronglyMeasurable
      (Real.exp (((k1 : ℝ) + (k2 : ℝ)) * (3 / 2))) (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ E
    · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine Real.exp_le_exp.mpr ?_
      have hb1 : -(∑ i : Fin k1, φ (p.1 i)) ≤ (k1 : ℝ) * (3 / 2) := by
        have h1 : |∑ i : Fin k1, φ (p.1 i)| ≤ (k1 : ℝ) * (3 / 2) := by
          calc |∑ i : Fin k1, φ (p.1 i)| ≤ ∑ i : Fin k1, |φ (p.1 i)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin k1, (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hφ_bd (p.1 i)
            _ = (k1 : ℝ) * (3 / 2) := by simp
        linarith only [(abs_le.mp h1).1]
      have hb2 : -(∑ j : Fin k2, φ (p.2 j)) ≤ (k2 : ℝ) * (3 / 2) := by
        have h1 : |∑ j : Fin k2, φ (p.2 j)| ≤ (k2 : ℝ) * (3 / 2) := by
          calc |∑ j : Fin k2, φ (p.2 j)| ≤ ∑ j : Fin k2, |φ (p.2 j)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k2, (3 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hφ_bd (p.2 j)
            _ = (k2 : ℝ) * (3 / 2) := by simp
        linarith only [(abs_le.mp h1).1]
      dsimp only [W1, W2]; linarith only [hb1, hb2]
    · rw [Set.indicator_of_notMem hp, norm_zero]; positivity
  have hstep1 : ∫ p in E, Real.exp (-(W1 p.1 + W2 p.2)) ∂(P1.prod P2) ≤
      Real.exp (-x ^ 2 / 2) *
        ∫ y1, (Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E}) ∂P1 := by
    rw [← integral_indicator hE_meas]
    have hmono : ∫ p, E.indicator (fun p ↦ Real.exp (-(W1 p.1 + W2 p.2))) p ∂(P1.prod P2) ≤
        ∫ p, E.indicator (fun p ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) p
          ∂(P1.prod P2) :=
      integral_mono hlhs_int hF_int fun p ↦ by
        by_cases hp : p ∈ E
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith only [hp.2.2.1])
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    refine hmono.trans_eq ?_
    rw [integral_prod _ hF_int, ← integral_const_mul]
    congr 1; ext y1
    have hsec_meas : MeasurableSet {y2 | (y1, y2) ∈ E} :=
      hE_meas.preimage (measurable_const.prodMk measurable_id)
    have hind : (fun y2 ↦ E.indicator
        (fun p ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) (y1, y2)) =
        {y2 | (y1, y2) ∈ E}.indicator (fun _ ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 y1)) := by
      ext y2; by_cases h : (y1, y2) ∈ E <;> simp [h]
    rw [hind, integral_indicator hsec_meas, setIntegral_const, smul_eq_mul]; ring
  -- Inner Berry–Esseen bound + `sq_mul_exp_abs_div_eight_le`
  set σ2 := Real.sqrt ((k2 : ℝ) * Var[φ; ν])
  have hσ2_ge : x / 3 ≤ σ2 := by
    have hk_var : (n : ℝ) * Var[φ; ν] / 3 ≤ (k2 : ℝ) * Var[φ; ν] := by
      nlinarith only [hk2_third, hvar_pos]
    have h1 : (x / 3) ^ 2 ≤ (k2 : ℝ) * Var[φ; ν] := by
      nlinarith only [hnvar_ge, hk_var, hx2_ge36]
    exact (Real.sqrt_sq (by linarith only [hx_pos])).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hinner_pt : ∀ y1 : Fin k1 → ℝ,
      Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E} ≤
        (780 / x ^ 3) * (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) +
        (164000 * R / x ^ 3) *
          (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1)) :=
    fun y1 ↦ by
      set u := x ^ 2 * A1 y1
      have hexp_sum_ge2 :
          2 ≤ Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) := by
        have h1 := Real.add_one_le_exp ((x ^ 2 / 4) * A1 y1)
        have h2 := Real.add_one_le_exp (-(x ^ 2 / 4) * A1 y1)
        linarith only [h1, h2]
      by_cases hcond : |A1 y1| ≤ 1 / 8 ∧ 0 < D1 y1
      · obtain ⟨hA, hD⟩ := hcond
        have hsec_eq : {y2 | (y1, y2) ∈ E} =
            {y2 : Fin k2 → ℝ | x ^ 2 / 2 - 2 * D1 y1 - W1 y1 ≤ ∑ j, φ (y2 j) ∧
              ∑ j, φ (y2 j) < (x ^ 2 / 2 - 2 * D1 y1 - W1 y1) + 2 * D1 y1} := by
          ext y2; simp only [E, Set.mem_ofPred_eq, hA, hD, true_and]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith only [h1, h2]
        rw [hsec_eq]
        have hbe := pi_map_interval_prob_le (ν := ν) hk2 hφ_meas (Eventually.of_forall hφ_bd)
          hvar_pos (by linarith only [hD] : 0 < 2 * D1 y1) (x ^ 2 / 2 - 2 * D1 y1 - W1 y1)
        have hterm1 : 2 * D1 y1 / σ2 ≤ 3 * u ^ 2 / x ^ 3 := by
          calc 2 * D1 y1 / σ2 ≤ (2 * D1 y1) / (x / 3) :=
                div_le_div_of_nonneg_left (by linarith only [hD]) (by linarith only [hx_pos])
                  hσ2_ge
            _ = 3 * u ^ 2 / x ^ 3 := by simp only [D1, u]; field_simp [hx_pos.ne']
        have hterm2 :
            54 * ((k2 : ℝ) * ∫ w, |φ w - ν[φ]| ^ 3 ∂ν) / σ2 ^ 3 ≤ 164000 * R / x ^ 3 := by
          have hk2_m : (k2 : ℝ) * ∫ w, |φ w - ν[φ]| ^ 3 ∂ν ≤ 112 * R := by
            have hnn : 0 ≤ ∫ w, |φ w - ν[φ]| ^ 3 ∂ν :=
              integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
            have hle : (k2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2_le
            exact (mul_le_mul_of_nonneg_right hle hnn).trans hmom3_ν
          have hσ3 : x ^ 3 / 27 ≤ σ2 ^ 3 := by
            calc x ^ 3 / 27 = (x / 3) ^ 3 := by ring
              _ ≤ σ2 ^ 3 := pow_le_pow_left₀ (by linarith only [hx_pos]) hσ2_ge 3
          calc 54 * ((k2 : ℝ) * ∫ w, |φ w - ν[φ]| ^ 3 ∂ν) / σ2 ^ 3
              ≤ (54 * (112 * R)) / (x ^ 3 / 27) :=
                div_le_div₀ (by positivity) (by linarith only [hk2_m]) (by positivity) hσ3
            _ = 163296 * R / x ^ 3 := by ring
            _ ≤ 164000 * R / x ^ 3 :=
                div_le_div_of_nonneg_right (by linarith only [hR0]) (by positivity)
        have h2D_le : 2 * D1 y1 ≤ |u| / 8 := by
          have hu_abs : |u| = x ^ 2 * |A1 y1| := by
            simp only [u, abs_mul, abs_of_pos (sq_pos_of_pos hx_pos)]
          have hD_eq : 2 * D1 y1 = |u| * |A1 y1| := by
            simp only [D1, hu_abs]; rw [← sq_abs (A1 y1)]; ring
          rw [hD_eq]
          nlinarith only [hA, abs_nonneg u]
        have hexp_2D : Real.exp (2 * D1 y1) ≤ Real.exp (|u| / 8) := Real.exp_le_exp.mpr h2D_le
        have hexp_2D_sum : Real.exp (2 * D1 y1) ≤
            Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) := by
          have h1 : |u| / 8 ≤ |u| / 4 := by linarith only [abs_nonneg u]
          have h2 : Real.exp (|u| / 4) ≤ Real.exp (u / 4) + Real.exp (-u / 4) := by
            rcases le_total 0 u with hu | hu
            · rw [abs_of_nonneg hu]; linarith only [Real.exp_pos (-u / 4)]
            · rw [abs_of_nonpos hu]; linarith only [Real.exp_pos (u / 4)]
          have h3 : u / 4 = (x ^ 2 / 4) * A1 y1 ∧ -u / 4 = -(x ^ 2 / 4) * A1 y1 := by
            simp only [u]; constructor <;> ring
          rw [h3.1, h3.2] at h2
          exact hexp_2D.trans ((Real.exp_le_exp.mpr h1).trans h2)
        have hsq_exp := sq_mul_exp_abs_div_eight_le u
        have hu4 : u / 4 = (x ^ 2 / 4) * A1 y1 ∧ -u / 4 = -(x ^ 2 / 4) * A1 y1 := by
          simp only [u]; constructor <;> ring
        rw [hu4.1, hu4.2] at hsq_exp
        calc Real.exp (2 * D1 y1) * P2.real {y2 : Fin k2 → ℝ |
              x ^ 2 / 2 - 2 * D1 y1 - W1 y1 ≤ ∑ j, φ (y2 j) ∧
              ∑ j, φ (y2 j) < (x ^ 2 / 2 - 2 * D1 y1 - W1 y1) + 2 * D1 y1}
            ≤ Real.exp (2 * D1 y1) * (3 * u ^ 2 / x ^ 3 + 164000 * R / x ^ 3) :=
              mul_le_mul_of_nonneg_left (hbe.trans (add_le_add hterm1 hterm2)) (Real.exp_nonneg _)
          _ = (3 / x ^ 3) * (u ^ 2 * Real.exp (2 * D1 y1)) +
              (164000 * R / x ^ 3) * Real.exp (2 * D1 y1) := by ring
          _ ≤ (3 / x ^ 3) * (u ^ 2 * Real.exp (|u| / 8)) +
              (164000 * R / x ^ 3) *
                (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1)) :=
              add_le_add
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_2D (sq_nonneg u))
                  (by positivity))
                (mul_le_mul_of_nonneg_left hexp_2D_sum (by positivity))
          _ ≤ (780 / x ^ 3) *
                (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) +
              (164000 * R / x ^ 3) *
                (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1)) := by
              have h1 : (3 / x ^ 3) * (u ^ 2 * Real.exp (|u| / 8)) ≤
                  (780 / x ^ 3) *
                    (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) := by
                calc (3 / x ^ 3) * (u ^ 2 * Real.exp (|u| / 8))
                    ≤ (3 / x ^ 3) * (260 * (Real.exp ((x ^ 2 / 4) * A1 y1) +
                        Real.exp (-(x ^ 2 / 4) * A1 y1) - 2)) :=
                      mul_le_mul_of_nonneg_left hsq_exp (by positivity)
                  _ = (780 / x ^ 3) * (Real.exp ((x ^ 2 / 4) * A1 y1) +
                        Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) := by ring
              linarith only [h1]
      · have hempty : {y2 | (y1, y2) ∈ E} = ∅ := by
          ext y2; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro ⟨hA, hD, _, _⟩; exact hcond ⟨hA, hD⟩
        rw [hempty, measureReal_empty, mul_zero]
        exact add_nonneg (mul_nonneg (by positivity) (by linarith only [hexp_sum_ge2]))
          (mul_nonneg (by positivity) (by positivity))
  -- Integrability and outer MGF integration over `P1`
  have hlhs_outer_int :
      Integrable (fun y1 ↦ Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E}) P1 := by
    have h1 := hF_int.integral_prod_left
    have h2 : Integrable (fun y1 ↦ Real.exp (-x ^ 2 / 2) *
        (Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E})) P1 := by
      refine h1.congr (Eventually.of_forall fun y1 ↦ ?_)
      change ∫ y2, E.indicator
        (fun p ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) (y1, y2) ∂P2 = _
      have hsec_meas : MeasurableSet {y2 | (y1, y2) ∈ E} :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      have hind : (fun y2 ↦ E.indicator
          (fun p ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 p.1)) (y1, y2)) =
          {y2 | (y1, y2) ∈ E}.indicator (fun _ ↦ Real.exp (-x ^ 2 / 2) * Real.exp (2 * D1 y1)) := by
        ext y2; by_cases h : (y1, y2) ∈ E <;> simp [h]
      rw [hind, integral_indicator hsec_meas, setIntegral_const, smul_eq_mul]; ring
    have h3 := h2.const_mul (Real.exp (x ^ 2 / 2))
    refine h3.congr (Eventually.of_forall fun y1 ↦ ?_)
    have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero]
    calc Real.exp (x ^ 2 / 2) *
            (Real.exp (-x ^ 2 / 2) * (Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E}))
        = (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) *
            (Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E}) := by ring
      _ = Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E} := by rw [hcancel, one_mul]
  have hexp_A1_int : ∀ s : ℝ, Integrable (fun y1 : Fin k1 → ℝ ↦ Real.exp (s * A1 y1)) P1 :=
    fun s ↦ by
      have hall : ∀ᵐ y1 ∂P1, ∀ i : Fin k1, |y1 i| ≤ (1 + x)⁻¹ :=
        ae_all_iff.mpr fun i ↦
          (MeasureTheory.measurePreserving_eval (fun _ : Fin k1 ↦ ν) i).quasiMeasurePreserving.ae
            hν_supp
      set M := |s| * ((k1 : ℝ) * (1 + x)⁻¹ ^ 2 + (k1 : ℝ) / (n : ℝ))
      exact Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul hA1_meas)).aestronglyMeasurable
        (Real.exp M) (hall.mono fun y1 hy1 ↦ by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
          refine Real.exp_le_exp.mpr ?_
          have hA_bd : |A1 y1| ≤ (k1 : ℝ) * (1 + x)⁻¹ ^ 2 + (k1 : ℝ) / (n : ℝ) := by
            calc |A1 y1| ≤ |∑ i : Fin k1, y1 i ^ 2| + |(k1 : ℝ) / (n : ℝ)| := abs_sub _ _
              _ ≤ (∑ _i : Fin k1, (1 + x)⁻¹ ^ 2) + (k1 : ℝ) / (n : ℝ) := by
                  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
                    abs_of_nonneg (by positivity)]
                  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hy1 i) 2
              _ = (k1 : ℝ) * (1 + x)⁻¹ ^ 2 + (k1 : ℝ) / (n : ℝ) := by simp
          exact (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hA_bd (abs_nonneg _)))
  have hpos_mgf := large_x_tilted_sqSum_mgf_le hn hk1_le hx hR0 hR_le hcube
    (s := x ^ 2 / 4) (by rw [abs_of_pos (by positivity)]) hν_supp hν_m2 hν_m4
  have hneg_mgf := large_x_tilted_sqSum_mgf_le hn hk1_le hx hR0 hR_le hcube
    (s := -(x ^ 2 / 4)) (by rw [abs_neg, abs_of_pos (by positivity)]) hν_supp hν_m2 hν_m4
  have hsum_int : Integrable
      (fun y1 ↦ Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1)) P1 :=
    (hexp_A1_int (x ^ 2 / 4)).add (hexp_A1_int (-(x ^ 2 / 4)))
  have hsub_int : Integrable
      (fun y1 ↦ Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) P1 :=
    hsum_int.sub (integrable_const (2 : ℝ))
  have hrhs_int : Integrable
      (fun y1 ↦
        (780 / x ^ 3) * (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) +
        (164000 * R / x ^ 3) *
          (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1))) P1 :=
    (hsub_int.const_mul (780 / x ^ 3)).add (hsum_int.const_mul (164000 * R / x ^ 3))
  have houter_le : ∫ y1, (Real.exp (2 * D1 y1) * P2.real {y2 | (y1, y2) ∈ E}) ∂P1 ≤
      550000 * R / x ^ 3 := by
    have hmono := integral_mono hlhs_outer_int hrhs_int hinner_pt
    have heval : ∫ y1,
        ((780 / x ^ 3) * (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2) +
          (164000 * R / x ^ 3) *
            (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1))) ∂P1 =
        (780 / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
          (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) - 2) +
        (164000 * R / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
          (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1)) := by
      have ha1 := integral_add (hsub_int.const_mul (780 / x ^ 3))
        (hsum_int.const_mul (164000 * R / x ^ 3))
      have ha2 : ∫ y1, (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1) - 2)
          ∂P1 = (∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
            (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) - 2 := by
        rw [integral_sub hsum_int (integrable_const (2 : ℝ)),
          integral_add (hexp_A1_int (x ^ 2 / 4)) (hexp_A1_int (-(x ^ 2 / 4))),
          integral_const, probReal_univ, one_smul]
      have ha3 : ∫ y1, (Real.exp ((x ^ 2 / 4) * A1 y1) + Real.exp (-(x ^ 2 / 4) * A1 y1)) ∂P1 =
          (∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
            (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) :=
        integral_add (hexp_A1_int (x ^ 2 / 4)) (hexp_A1_int (-(x ^ 2 / 4)))
      rw [ha1, integral_const_mul, integral_const_mul, ha2, ha3]
    have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_ld
    have hsum_bd : (∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
        (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) ≤ 2 + 44 * R := by
      linarith only [hpos_mgf, hneg_mgf]
    have hsum_le3 : (∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
        (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) ≤ 3 := by
      linarith only [hsum_bd, hR_2048]
    rw [heval] at hmono
    have h1 : (780 / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
        (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) - 2) ≤ 34320 * R / x ^ 3 := by
      calc (780 / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
            (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1) - 2)
          ≤ (780 / x ^ 3) * (44 * R) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsum_bd]) (by positivity)
        _ = 34320 * R / x ^ 3 := by ring
    have h2 : (164000 * R / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
        (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1)) ≤ 492000 * R / x ^ 3 := by
      calc (164000 * R / x ^ 3) * ((∫ y1, Real.exp ((x ^ 2 / 4) * A1 y1) ∂P1) +
            (∫ y1, Real.exp (-(x ^ 2 / 4) * A1 y1) ∂P1))
          ≤ (164000 * R / x ^ 3) * 3 := mul_le_mul_of_nonneg_left hsum_le3 (by positivity)
        _ = 492000 * R / x ^ 3 := by ring
    have h3 : 34320 * R / x ^ 3 + 492000 * R / x ^ 3 ≤ 550000 * R / x ^ 3 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith only [hR0]) (by positivity)
    linarith only [hmono, h1, h2, h3]
  have hx_ratio : (1 + x) / x ^ 3 ≤ 1 / 30 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : x ^ 3 - 30 * (1 + x) = x * (x ^ 2 - 30) - 30 := by ring
    nlinarith only [hx, hx2_ge36, h1]
  have hexp_q := exp_neg_sq_div_two_le_mul_gaussianQ hx_pos.le
  calc ∫ p in E, Real.exp (-(W1 p.1 + W2 p.2)) ∂(P1.prod P2)
      ≤ Real.exp (-x ^ 2 / 2) * (550000 * R / x ^ 3) :=
        hstep1.trans (mul_le_mul_of_nonneg_left houter_le (Real.exp_nonneg _))
    _ ≤ (3 * (1 + x) * gaussianQ x) * (550000 * R / x ^ 3) :=
        mul_le_mul_of_nonneg_right hexp_q (by positivity)
    _ = 1650000 * ((1 + x) / x ^ 3) * R * gaussianQ x := by ring
    _ ≤ 1650000 * (1 / 30) * R * gaussianQ x := by
        have hq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
        nlinarith only [hx_ratio, hq_nn]
    _ ≤ 75000 * R * gaussianQ x := by
        have hq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
        nlinarith only [hq_nn]

private lemma large_x_sqSum_half_bad_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n k1 k2 : ℕ} (hn : 1 ≤ n) (hmn_eq : k1 + k2 = n) {x R : ℝ} (hx : 6 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    let split : (Fin n → ℝ) → (Fin k1 → ℝ) × (Fin k2 → ℝ) :=
      fun y ↦ (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨k1 + j.1, by omega⟩)
    let A1 : (Fin k1 → ℝ) → ℝ := fun y1 ↦ ∑ i, y1 i ^ 2 - (k1 : ℝ) / (n : ℝ)
    let A2 : (Fin k2 → ℝ) → ℝ := fun y2 ↦ ∑ j, y2 j ^ 2 - (k2 : ℝ) / (n : ℝ)
    (Measure.pi (fun _ : Fin n ↦ μ)).real
      ({y | 1 / 8 < |A1 (split y).1|} ∪ {y | 1 / 8 < |A2 (split y).2|}) ≤
        20200 * R * gaussianQ x := by
  intro split A1 A2
  let Pμ := Measure.pi (fun _ : Fin n ↦ μ)
  have hk1_le : k1 ≤ n := by omega
  have hk2_le : k2 ≤ n := by omega
  have hsplit_meas : Measurable split :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hmp_μ := measurePreserving_finSplit (μ := μ) hmn_eq
  have h1_le : Pμ.real {y | 1 / 8 < |A1 (split y).1|} ≤ 10100 * R * gaussianQ x := by
    have hmp1 : MeasurePreserving (fun y : Fin n → ℝ ↦ (split y).1) Pμ
        (Measure.pi (fun _ : Fin k1 ↦ μ)) :=
      (MeasureTheory.measurePreserving_fst).comp hmp_μ
    have hlow_m : MeasurableSet {y1 : Fin k1 → ℝ | ∑ i, y1 i ^ 2 ≤ (k1 : ℝ) / n - 1 / 8} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
        measurable_const
    have hup_m : MeasurableSet {y1 : Fin k1 → ℝ | (k1 : ℝ) / n + 1 / 8 ≤ ∑ i, y1 i ^ 2} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2)
    have hsub : {y | 1 / 8 < |A1 (split y).1|} ⊆
        (fun y ↦ (split y).1) ⁻¹'
          ({y1 | ∑ i, y1 i ^ 2 ≤ (k1 : ℝ) / n - 1 / 8} ∪
            {y1 | (k1 : ℝ) / n + 1 / 8 ≤ ∑ i, y1 i ^ 2}) := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, A1] at hy
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
      rcases lt_abs.mp hy with h | h
      · exact Or.inr (by linarith only [h])
      · exact Or.inl (by linarith only [h])
    have hpush : Pμ.real ((fun y ↦ (split y).1) ⁻¹'
        ({y1 | ∑ i, y1 i ^ 2 ≤ (k1 : ℝ) / n - 1 / 8} ∪
          {y1 | (k1 : ℝ) / n + 1 / 8 ≤ ∑ i, y1 i ^ 2})) =
        (Measure.pi (fun _ : Fin k1 ↦ μ)).real
          ({y1 | ∑ i, y1 i ^ 2 ≤ (k1 : ℝ) / n - 1 / 8} ∪
            {y1 | (k1 : ℝ) / n + 1 / 8 ≤ ∑ i, y1 i ^ 2}) := by
      rw [Measure.real_def, Measure.real_def, ← hmp1.map_eq,
        Measure.map_apply hmp1.measurable (hlow_m.union hup_m)]
    have hlow := bounded_selfNorm_sqSum_lower_tail_le hn hk1_le (by linarith only [hx])
      hR0 hR_le (δ := 1 / 8) le_rfl hsupp hm2 hm3
    have hup := bounded_selfNorm_sqSum_upper_tail_le hn hk1_le hx hR0 hR_le hsupp hm2 hm3
    calc Pμ.real {y | 1 / 8 < |A1 (split y).1|}
        ≤ (Measure.pi (fun _ : Fin k1 ↦ μ)).real
            ({y1 | ∑ i, y1 i ^ 2 ≤ (k1 : ℝ) / n - 1 / 8} ∪
              {y1 | (k1 : ℝ) / n + 1 / 8 ≤ ∑ i, y1 i ^ 2}) :=
          (measureReal_mono hsub).trans_eq hpush
      _ ≤ _ + _ := measureReal_union_le _ _
      _ ≤ 10000 * R * gaussianQ x + 100 * R * gaussianQ x := add_le_add hlow hup
      _ = 10100 * R * gaussianQ x := by ring
  have h2_le : Pμ.real {y | 1 / 8 < |A2 (split y).2|} ≤ 10100 * R * gaussianQ x := by
    have hmp2 : MeasurePreserving (fun y : Fin n → ℝ ↦ (split y).2) Pμ
        (Measure.pi (fun _ : Fin k2 ↦ μ)) :=
      (MeasureTheory.measurePreserving_snd).comp hmp_μ
    have hlow_m : MeasurableSet {y2 : Fin k2 → ℝ | ∑ j, y2 j ^ 2 ≤ (k2 : ℝ) / n - 1 / 8} :=
      measurableSet_le (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
        measurable_const
    have hup_m : MeasurableSet {y2 : Fin k2 → ℝ | (k2 : ℝ) / n + 1 / 8 ≤ ∑ j, y2 j ^ 2} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2)
    have hsub : {y | 1 / 8 < |A2 (split y).2|} ⊆
        (fun y ↦ (split y).2) ⁻¹'
          ({y2 | ∑ j, y2 j ^ 2 ≤ (k2 : ℝ) / n - 1 / 8} ∪
            {y2 | (k2 : ℝ) / n + 1 / 8 ≤ ∑ j, y2 j ^ 2}) := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, A2] at hy
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq]
      rcases lt_abs.mp hy with h | h
      · exact Or.inr (by linarith only [h])
      · exact Or.inl (by linarith only [h])
    have hpush : Pμ.real ((fun y ↦ (split y).2) ⁻¹'
        ({y2 | ∑ j, y2 j ^ 2 ≤ (k2 : ℝ) / n - 1 / 8} ∪
          {y2 | (k2 : ℝ) / n + 1 / 8 ≤ ∑ j, y2 j ^ 2})) =
        (Measure.pi (fun _ : Fin k2 ↦ μ)).real
          ({y2 | ∑ j, y2 j ^ 2 ≤ (k2 : ℝ) / n - 1 / 8} ∪
            {y2 | (k2 : ℝ) / n + 1 / 8 ≤ ∑ j, y2 j ^ 2}) := by
      rw [Measure.real_def, Measure.real_def, ← hmp2.map_eq,
        Measure.map_apply hmp2.measurable (hlow_m.union hup_m)]
    have hlow := bounded_selfNorm_sqSum_lower_tail_le hn hk2_le (by linarith only [hx])
      hR0 hR_le (δ := 1 / 8) le_rfl hsupp hm2 hm3
    have hup := bounded_selfNorm_sqSum_upper_tail_le hn hk2_le hx hR0 hR_le hsupp hm2 hm3
    calc Pμ.real {y | 1 / 8 < |A2 (split y).2|}
        ≤ (Measure.pi (fun _ : Fin k2 ↦ μ)).real
            ({y2 | ∑ j, y2 j ^ 2 ≤ (k2 : ℝ) / n - 1 / 8} ∪
              {y2 | (k2 : ℝ) / n + 1 / 8 ≤ ∑ j, y2 j ^ 2}) :=
          (measureReal_mono hsub).trans_eq hpush
      _ ≤ _ + _ := measureReal_union_le _ _
      _ ≤ 10000 * R * gaussianQ x + 100 * R * gaussianQ x := add_le_add hlow hup
      _ = 10100 * R * gaussianQ x := by ring
  exact (measureReal_union_le _ _).trans (by linarith only [h1_le, h2_le])

/-! ### Large-deviation bounded moderate deviation theorem (`6 ≤ x`) -/

public section

/-- **Bounded-support self-normalized moderate deviation in the large-deviation regime
(`6 ≤ x`)**: for a probability measure `μ` supported on `[-(1 + x)⁻¹, (1 + x)⁻¹]` with
nearly normalized moments controlled by `R ≤ exp (-32)`,
`|(Measure.pi (fun _ : Fin n ↦ μ)).real {y | x * √(∑ y i ^ 2) ≤ ∑ y i} - gaussianQ x|` is
at most `350000 * R * gaussianQ x`. -/
theorem bounded_selfNorm_moderate_deviation_large_x {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) {x R : ℝ} (hx : 6 ≤ x)
    (hR0 : 0 < R) (hR_le : R ≤ Real.exp (-32))
    (hsupp : ∀ᵐ u ∂μ, |u| ≤ (1 + x)⁻¹)
    (hm1 : (n : ℝ) * |∫ u, u ∂μ| ≤ 2 * R / (1 + x))
    (hm2 : |(n : ℝ) * (∫ u, u ^ 2 ∂μ) - 1| ≤ 2 * R / (1 + x) ^ 2)
    (hm3 : (n : ℝ) * (∫ u, |u| ^ 3 ∂μ) ≤ 2 * R / (1 + x) ^ 3) :
    |(Measure.pi (fun _ : Fin n ↦ μ)).real
        {y : Fin n → ℝ | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i} - gaussianQ x| ≤
      350000 * R * gaussianQ x := by
  have hR_2048 : R ≤ 1 / 2048 := hR_le.trans exp_neg_32_le_inv_2048_ld
  obtain ⟨hcube, hn128⟩ :=
    bounded_sampleSize_cube_bound hn (by linarith only [hx]) hR0 hR_le hsupp hm2 hm3
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hx_pos : 0 < x := by linarith only [hx]
  have hx2_ge36 : (36 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
  set a := (1 + x)⁻¹
  let φ : ℝ → ℝ := fun u ↦ if |u| ≤ a then x * u - (x ^ 2 / 2) * u ^ 2 else 0
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      ((measurable_const.mul measurable_id).sub (measurable_const.mul (measurable_id.pow_const 2)))
      measurable_const
  have hφ_bd : ∀ u : ℝ, |φ u| ≤ 3 / 2 := fun u ↦ by
    dsimp only [φ]
    split_ifs with hu
    · have hxu : |x * u| ≤ 1 := by
        rw [abs_mul, abs_of_pos hx_pos]
        calc x * |u| ≤ x * a := mul_le_mul_of_nonneg_left hu hx_pos.le
          _ = x / (1 + x) := by simp [a, div_eq_mul_inv]
          _ ≤ 1 := by rw [div_le_one (by linarith only [hx])]; linarith only [hx]
      have hsq : |(x * u) ^ 2 / 2| = |x * u| ^ 2 / 2 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have heq : x * u - (x ^ 2 / 2) * u ^ 2 = (x * u) - (x * u) ^ 2 / 2 := by ring
      rw [heq]
      have ha := abs_sub (x * u) ((x * u) ^ 2 / 2)
      rw [hsq] at ha
      nlinarith only [ha, hxu, abs_nonneg (x * u)]
    · norm_num
  obtain ⟨hZ_diff, hZn_diff⟩ := large_x_tilt_partition_bounds hn hx hR0 hR_le hsupp hm1 hm3
  obtain ⟨hnmφ_diff, hnvar_diff, hmom3_ν⟩ :=
    large_x_tilt_phi_moment_bounds hn hx hR0 hR_le hcube hsupp hm1 hm2 hm3 hZ_diff
  obtain ⟨hν_m2, hν_m4⟩ :=
    large_x_tilt_coord_moment_bounds hn hx hR0 hR_le hcube hsupp hm2 hm3 hZ_diff
  set Z := ∫ u, Real.exp (φ u) ∂μ
  set ν := μ.withDensity fun u ↦ ENNReal.ofReal (Real.exp (φ u) / Z)
  have hprob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_expTilted hφ_meas hφ_bd
  have hν_supp : ∀ᵐ u ∂ν, |u| ≤ a := withDensity_absolutelyContinuous μ _ hsupp
  have hnvar_ge : x ^ 2 / 2 ≤ (n : ℝ) * Var[φ; ν] := by
    linarith only [(abs_le.mp hnvar_diff).1, hx2_ge36, hR_2048]
  have hvar_pos : 0 < Var[φ; ν] := by nlinarith only [hnvar_ge, hx2_ge36, hn_pos]
  have hZn_le2 : Z ^ n ≤ 2 := by linarith only [(abs_le.mp hZn_diff).2, hR_2048]
  let Pμ := Measure.pi (fun _ : Fin n ↦ μ)
  let Pν := Measure.pi (fun _ : Fin n ↦ ν)
  -- Main term `P_μ(W_n ≥ x^2 / 2)`
  have hmain := large_x_main_term_le hn hx hR0 hR_le hφ_meas hφ_bd
    hZn_diff hnmφ_diff hnvar_diff hmom3_ν
  -- Support event `S_supp := {y | ∀ i, |y i| ≤ a}` has `P_μ`-measure `1`
  let S_supp : Set (Fin n → ℝ) := {y | ∀ i : Fin n, |y i| ≤ a}
  have hS_supp_ae : ∀ᵐ y ∂Pμ, y ∈ S_supp :=
    ae_all_iff.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae hsupp
  have hS_supp_compl : Pμ.real S_suppᶜ = 0 := by
    have h0 : Pμ S_suppᶜ = 0 := ae_iff.mp hS_supp_ae
    simp [Measure.real_def, h0]
  -- Inclusion `{W_n ≥ x^2 / 2} ∩ S_supp ⊆ {S_n ≥ x V_n}`
  let A_sn : Set (Fin n → ℝ) := {y | x * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ i, y i}
  let A_W : Set (Fin n → ℝ) := {y | x ^ 2 / 2 ≤ ∑ i, φ (y i)}
  have hW_eq_on_supp :
      ∀ y ∈ S_supp, ∑ i, φ (y i) = x * (∑ i, y i) - (x ^ 2 / 2) * (∑ i, y i ^ 2) :=
    fun y hy ↦ by
      have hterm : ∀ i : Fin n, φ (y i) = x * y i - (x ^ 2 / 2) * y i ^ 2 := fun i ↦ by
        dsimp only [φ]
        have hi : |y i| ≤ a := hy i
        split_ifs
        rfl
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsub_on_supp : A_W ∩ S_supp ⊆ A_sn := fun y ⟨hW, hsy⟩ ↦ by
    simp only [A_sn, Set.mem_ofPred_eq]
    simp only [A_W, Set.mem_ofPred_eq] at hW
    rw [hW_eq_on_supp y hsy] at hW
    have hv_nn : 0 ≤ ∑ i : Fin n, y i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hamgm : Real.sqrt (∑ i, y i ^ 2) ≤ ((∑ i, y i ^ 2) + 1) / 2 := by
      have := sq_nonneg (Real.sqrt (∑ i, y i ^ 2) - 1)
      rw [sub_sq, Real.sq_sqrt hv_nn] at this; linarith only [this]
    nlinarith only [hW, hamgm, hx_pos]
  -- Gap event `G := (A_sn ∩ S_supp) \ A_W`
  let G : Set (Fin n → ℝ) := (A_sn ∩ S_supp) \ A_W
  have hprob_diff : Pμ.real A_sn - Pμ.real A_W ≤ Pμ.real G ∧
      0 ≤ Pμ.real A_sn - Pμ.real A_W := by
    have hAW_eq : Pμ.real (A_W ∩ S_supp) = Pμ.real A_W := by
      have hsub : A_W \ (A_W ∩ S_supp) ⊆ S_suppᶜ := fun _ ⟨_, h⟩ hs ↦ h ⟨‹_›, hs⟩
      have h1 : Pμ.real (A_W \ (A_W ∩ S_supp)) ≤ 0 :=
        (measureReal_mono hsub).trans hS_supp_compl.le
      have h2 : Pμ.real A_W ≤ Pμ.real (A_W ∩ S_supp) + Pμ.real (A_W \ (A_W ∩ S_supp)) := by
        calc Pμ.real A_W ≤ Pμ.real ((A_W ∩ S_supp) ∪ (A_W \ (A_W ∩ S_supp))) :=
              measureReal_mono fun y hy ↦ by
                by_cases h : y ∈ S_supp
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, fun hc ↦ h hc.2⟩
          _ ≤ Pμ.real (A_W ∩ S_supp) + Pμ.real (A_W \ (A_W ∩ S_supp)) := measureReal_union_le _ _
      exact le_antisymm (measureReal_mono Set.inter_subset_left) (by linarith only [h1, h2])
    have hAsn_le : Pμ.real A_sn ≤ Pμ.real (A_sn ∩ S_supp) := by
      have hsub : A_sn \ (A_sn ∩ S_supp) ⊆ S_suppᶜ := fun _ ⟨_, h⟩ hs ↦ h ⟨‹_›, hs⟩
      have h1 : Pμ.real (A_sn \ (A_sn ∩ S_supp)) ≤ 0 :=
        (measureReal_mono hsub).trans hS_supp_compl.le
      have h2 : Pμ.real A_sn ≤ Pμ.real (A_sn ∩ S_supp) + Pμ.real (A_sn \ (A_sn ∩ S_supp)) := by
        calc Pμ.real A_sn ≤ Pμ.real ((A_sn ∩ S_supp) ∪ (A_sn \ (A_sn ∩ S_supp))) :=
              measureReal_mono fun y hy ↦ by
                by_cases h : y ∈ S_supp
                · exact Or.inl ⟨hy, h⟩
                · exact Or.inr ⟨hy, fun hc ↦ h hc.2⟩
          _ ≤ Pμ.real (A_sn ∩ S_supp) + Pμ.real (A_sn \ (A_sn ∩ S_supp)) :=
              measureReal_union_le _ _
      linarith only [h1, h2]
    have hsub2 : A_sn ∩ S_supp ⊆ (A_W ∩ S_supp) ∪ G := fun y hy ↦ by
      by_cases hW : y ∈ A_W
      · exact Or.inl ⟨hW, hy.2⟩
      · exact Or.inr ⟨hy, hW⟩
    have hle1 : Pμ.real (A_sn ∩ S_supp) ≤ Pμ.real (A_W ∩ S_supp) + Pμ.real G :=
      (measureReal_mono hsub2).trans (measureReal_union_le _ _)
    have hge : Pμ.real A_W ≤ Pμ.real A_sn :=
      hAW_eq.symm.trans_le (measureReal_mono hsub_on_supp)
    exact ⟨by linarith only [hAsn_le, hle1, hAW_eq], by linarith only [hge]⟩
  -- Half-sample decomposition for `P_μ.real G`
  let m1_n : ℕ := n / 2
  let m2_n : ℕ := n - m1_n
  have hmn_eq : m1_n + m2_n = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hm1_ge : 1 ≤ m1_n := by omega
  have hm2_ge : 1 ≤ m2_n := by omega
  have hm1_le_n : m1_n ≤ n := by omega
  have hm2_le_n : m2_n ≤ n := by omega
  have hm1_third : (n : ℝ) / 3 ≤ (m1_n : ℝ) := by
    have : (n : ℝ) ≤ 3 * (m1_n : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m1_n)
    linarith only [this]
  have hm2_third : (n : ℝ) / 3 ≤ (m2_n : ℝ) := by
    have : (n : ℝ) ≤ 3 * (m2_n : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m2_n)
    linarith only [this]
  let split : (Fin n → ℝ) → (Fin m1_n → ℝ) × (Fin m2_n → ℝ) :=
    fun y ↦ (fun i ↦ y ⟨i.1, by omega⟩, fun j ↦ y ⟨m1_n + j.1, by omega⟩)
  have hsplit_meas : Measurable split :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have hsum_split : ∀ (g : ℝ → ℝ) (y : Fin n → ℝ),
      ∑ i : Fin n, g (y i) =
        (∑ i : Fin m1_n, g ((split y).1 i)) + (∑ j : Fin m2_n, g ((split y).2 j)) := fun g y ↦ by
    let e : Fin (m1_n + m2_n) ≃ Fin n := finCongr hmn_eq
    rw [← Equiv.sum_comp e (fun i ↦ g (y i)), Fin.sum_univ_add]; rfl
  let A1 : (Fin m1_n → ℝ) → ℝ := fun y1 ↦ ∑ i, y1 i ^ 2 - (m1_n : ℝ) / (n : ℝ)
  let A2 : (Fin m2_n → ℝ) → ℝ := fun y2 ↦ ∑ j, y2 j ^ 2 - (m2_n : ℝ) / (n : ℝ)
  let D1 : (Fin m1_n → ℝ) → ℝ := fun y1 ↦ (x ^ 2 / 2) * A1 y1 ^ 2
  let D2 : (Fin m2_n → ℝ) → ℝ := fun y2 ↦ (x ^ 2 / 2) * A2 y2 ^ 2
  let Bbad : Set (Fin n → ℝ) :=
    {y | 1 / 8 < |A1 (split y).1|} ∪ {y | 1 / 8 < |A2 (split y).2|}
  let E1 : Set ((Fin m1_n → ℝ) × (Fin m2_n → ℝ)) :=
    {p | |A1 p.1| ≤ 1 / 8 ∧ 0 < D1 p.1 ∧
      x ^ 2 / 2 - 2 * D1 p.1 ≤ ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) ∧
      ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) < x ^ 2 / 2}
  let E2 : Set ((Fin m1_n → ℝ) × (Fin m2_n → ℝ)) :=
    {p | |A2 p.2| ≤ 1 / 8 ∧ 0 < D2 p.2 ∧
      x ^ 2 / 2 - 2 * D2 p.2 ≤ ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) ∧
      ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) < x ^ 2 / 2}
  have hG_sub : G ⊆ Bbad ∪ split ⁻¹' E1 ∪ split ⁻¹' E2 := by
    intro y ⟨⟨hS, hsy⟩, hnotW⟩
    by_cases hbad : y ∈ Bbad
    · exact Or.inl (Or.inl hbad)
    · have hA1 : |A1 (split y).1| ≤ 1 / 8 := by
        by_contra hc; exact hbad (Or.inl (lt_of_not_ge hc))
      have hA2 : |A2 (split y).2| ≤ 1 / 8 := by
        by_contra hc; exact hbad (Or.inr (lt_of_not_ge hc))
      simp only [A_sn, Set.mem_ofPred_eq] at hS
      simp only [A_W, Set.mem_ofPred_eq, not_le] at hnotW
      set V2 := ∑ i : Fin n, y i ^ 2
      have hV2_split : V2 - 1 = A1 (split y).1 + A2 (split y).2 := by
        have hsum := hsum_split (fun u ↦ u ^ 2) y
        have hmn_r : (m1_n : ℝ) / (n : ℝ) + (m2_n : ℝ) / (n : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, hmn_eq, div_self hn_pos.ne']
        dsimp only [V2, A1, A2]; linarith only [hsum, hmn_r]
      have hV2_ge : (3 : ℝ) / 4 ≤ V2 := by
        linarith only [(abs_le.mp hA1).1, (abs_le.mp hA2).1, hV2_split]
      have hV_ge : (1 : ℝ) / 2 ≤ Real.sqrt V2 := by
        have : ((1 : ℝ) / 2) ^ 2 ≤ V2 := by linarith only [hV2_ge]
        exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.trans_le (Real.sqrt_le_sqrt this)
      have hW_eq := hW_eq_on_supp y hsy
      have hW_split : ∑ i, φ (y i) = (∑ i, φ ((split y).1 i)) + (∑ j, φ ((split y).2 j)) :=
        hsum_split φ y
      have hdiff_le : x ^ 2 / 2 - ∑ i, φ (y i) ≤ D1 (split y).1 + D2 (split y).2 := by
        have hsq : (Real.sqrt V2) ^ 2 = V2 := Real.sq_sqrt (by linarith only [hV2_ge])
        have h1 : x ^ 2 / 2 - ∑ i, φ (y i) ≤ (x ^ 2 / 2) * (Real.sqrt V2 - 1) ^ 2 := by
          have hident : (x ^ 2 / 2) * (Real.sqrt V2 - 1) ^ 2 =
              x ^ 2 * (1 + V2) / 2 - x ^ 2 * Real.sqrt V2 := by rw [sub_sq, hsq]; ring
          have hxS : x ^ 2 * Real.sqrt V2 ≤ x * ∑ i, y i := by nlinarith only [hS, hx_pos]
          linarith only [hW_eq, hxS, hident]
        have h2 : (Real.sqrt V2 - 1) ^ 2 * (Real.sqrt V2 + 1) ^ 2 = (V2 - 1) ^ 2 := by
          calc (Real.sqrt V2 - 1) ^ 2 * (Real.sqrt V2 + 1) ^ 2
              = ((Real.sqrt V2) ^ 2 - 1) ^ 2 := by ring
            _ = (V2 - 1) ^ 2 := by rw [hsq]
        have h3 : (Real.sqrt V2 - 1) ^ 2 ≤ (V2 - 1) ^ 2 / 2 := by
          have : (2 : ℝ) ≤ (Real.sqrt V2 + 1) ^ 2 := by nlinarith only [hV_ge]
          nlinarith only [sq_nonneg (Real.sqrt V2 - 1), h2, this]
        have h4 : (V2 - 1) ^ 2 / 2 ≤ A1 (split y).1 ^ 2 + A2 (split y).2 ^ 2 := by
          rw [hV2_split]
          have hsq_diff := sq_nonneg (A1 (split y).1 - A2 (split y).2)
          have hid : A1 (split y).1 ^ 2 + A2 (split y).2 ^ 2 -
              (A1 (split y).1 + A2 (split y).2) ^ 2 / 2 =
              (A1 (split y).1 - A2 (split y).2) ^ 2 / 2 := by ring
          linarith only [hsq_diff, hid]
        dsimp only [D1, D2]
        nlinarith only [h1, h3, h4, sq_nonneg x]
      rcases le_total (D2 (split y).2) (D1 (split y).1) with h12 | h21
      · exact Or.inl (Or.inr ⟨hA1, by linarith only [hnotW, hdiff_le, h12],
          by linarith only [hdiff_le, hW_split, h12], by linarith only [hnotW, hW_split]⟩)
      · exact Or.inr ⟨hA2, by linarith only [hnotW, hdiff_le, h21],
          by linarith only [hdiff_le, hW_split, h21], by linarith only [hnotW, hW_split]⟩
  -- Bound `Pμ.real Bbad ≤ 20200 * R * gaussianQ x` via Bennett bounds
  have hBbad_le : Pμ.real Bbad ≤ 20200 * R * gaussianQ x :=
    large_x_sqSum_half_bad_le hn hmn_eq hx hR0 hR_le hsupp hm2 hm3
  -- Bound `Pμ.real (split ⁻¹' E1)` and `Pμ.real (split ⁻¹' E2)` via `large_x_half_gap_le`
  have hA1_m : Measurable A1 :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).pow_const 2).sub_const _
  have hA2_m : Measurable A2 :=
    (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).pow_const 2).sub_const _
  have hD1_m : Measurable D1 := measurable_const.mul (hA1_m.pow_const 2)
  have hD2_m : Measurable D2 := measurable_const.mul (hA2_m.pow_const 2)
  have hW1_m : Measurable (fun y1 : Fin m1_n → ℝ ↦ ∑ i, φ (y1 i)) :=
    Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp (measurable_pi_apply i)
  have hW2_m : Measurable (fun y2 : Fin m2_n → ℝ ↦ ∑ j, φ (y2 j)) :=
    Finset.measurable_sum _ fun j _ ↦ hφ_meas.comp (measurable_pi_apply j)
  have hE1_meas : MeasurableSet E1 := by
    have h1 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | |A1 p.1| ≤ 1 / 8} :=
      measurableSet_le (continuous_abs.measurable.comp (hA1_m.comp measurable_fst))
        measurable_const
    have h2 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | 0 < D1 p.1} :=
      measurableSet_lt measurable_const (hD1_m.comp measurable_fst)
    have h3 : MeasurableSet
        {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) |
          x ^ 2 / 2 - 2 * D1 p.1 ≤ ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j)} :=
      measurableSet_le
        (measurable_const.sub (measurable_const.mul (hD1_m.comp measurable_fst)))
        ((hW1_m.comp measurable_fst).add (hW2_m.comp measurable_snd))
    have h4 : MeasurableSet
        {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) < x ^ 2 / 2} :=
      measurableSet_lt ((hW1_m.comp measurable_fst).add (hW2_m.comp measurable_snd))
        measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hE2_meas : MeasurableSet E2 := by
    have h1 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | |A2 p.2| ≤ 1 / 8} :=
      measurableSet_le (continuous_abs.measurable.comp (hA2_m.comp measurable_snd))
        measurable_const
    have h2 : MeasurableSet {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | 0 < D2 p.2} :=
      measurableSet_lt measurable_const (hD2_m.comp measurable_snd)
    have h3 : MeasurableSet
        {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) |
          x ^ 2 / 2 - 2 * D2 p.2 ≤ ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j)} :=
      measurableSet_le
        (measurable_const.sub (measurable_const.mul (hD2_m.comp measurable_snd)))
        ((hW1_m.comp measurable_fst).add (hW2_m.comp measurable_snd))
    have h4 : MeasurableSet
        {p : (Fin m1_n → ℝ) × (Fin m2_n → ℝ) | ∑ i, φ (p.1 i) + ∑ j, φ (p.2 j) < x ^ 2 / 2} :=
      measurableSet_lt ((hW1_m.comp measurable_fst).add (hW2_m.comp measurable_snd))
        measurable_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hmp_ν : MeasurePreserving split Pν
      ((Measure.pi (fun _ : Fin m1_n ↦ ν)).prod (Measure.pi (fun _ : Fin m2_n ↦ ν))) :=
    measurePreserving_finSplit (μ := ν) hmn_eq
  have hE1_prob : Pμ.real (split ⁻¹' E1) ≤ 150000 * R * gaussianQ x := by
    rw [pi_measureReal_eq_expTilted n hφ_meas hφ_bd (hE1_meas.preimage hsplit_meas)]
    have hpush : ∫ y in split ⁻¹' E1, Real.exp (-(∑ i, φ (y i))) ∂Pν =
        ∫ p in E1, Real.exp (-(∑ i, φ (p.1 i) + ∑ j, φ (p.2 j)))
          ∂((Measure.pi (fun _ : Fin m1_n ↦ ν)).prod (Measure.pi (fun _ : Fin m2_n ↦ ν))) := by
      have hm : ∫ p in E1, Real.exp (-(∑ i, φ (p.1 i) + ∑ j, φ (p.2 j))) ∂(Pν.map split) =
          ∫ y in split ⁻¹' E1, Real.exp (-(∑ i, φ ((split y).1 i) + ∑ j, φ ((split y).2 j)))
            ∂Pν :=
        setIntegral_map hE1_meas
          (Real.continuous_exp.measurable.comp
            (((hW1_m.comp measurable_fst).add (hW2_m.comp measurable_snd)).neg)
            |>.aestronglyMeasurable)
          hsplit_meas.aemeasurable
      rw [hmp_ν.map_eq] at hm
      rw [hm]
      refine setIntegral_congr_fun (hE1_meas.preimage hsplit_meas) fun y _ ↦ ?_
      rw [hsum_split φ y]
    rw [hpush]
    have hgap1 := large_x_half_gap_le hn hm2_ge hm1_le_n hm2_le_n hm2_third hx hR0 hR_le hcube
      hν_supp hν_m2 hν_m4 hφ_meas hφ_bd hvar_pos hnvar_ge hmom3_ν
    have hnn : 0 ≤ ∫ p in E1, Real.exp (-(∑ i, φ (p.1 i) + ∑ j, φ (p.2 j)))
        ∂((Measure.pi (fun _ : Fin m1_n ↦ ν)).prod (Measure.pi (fun _ : Fin m2_n ↦ ν))) :=
      setIntegral_nonneg hE1_meas fun _ _ ↦ Real.exp_nonneg _
    calc Z ^ n * ∫ p in E1, Real.exp (-(∑ i, φ (p.1 i) + ∑ j, φ (p.2 j)))
          ∂((Measure.pi (fun _ : Fin m1_n ↦ ν)).prod (Measure.pi (fun _ : Fin m2_n ↦ ν)))
        ≤ 2 * (75000 * R * gaussianQ x) := mul_le_mul hZn_le2 hgap1 hnn (by norm_num)
      _ = 150000 * R * gaussianQ x := by ring
  have hE2_prob : Pμ.real (split ⁻¹' E2) ≤ 150000 * R * gaussianQ x := by
    rw [pi_measureReal_eq_expTilted n hφ_meas hφ_bd (hE2_meas.preimage hsplit_meas)]
    let E2_swap : Set ((Fin m2_n → ℝ) × (Fin m1_n → ℝ)) :=
      {p | |A2 p.1| ≤ 1 / 8 ∧ 0 < D2 p.1 ∧
        x ^ 2 / 2 - 2 * D2 p.1 ≤ ∑ j, φ (p.1 j) + ∑ i, φ (p.2 i) ∧
        ∑ j, φ (p.1 j) + ∑ i, φ (p.2 i) < x ^ 2 / 2}
    have hE2_swap_meas : MeasurableSet E2_swap := by
      have h1 : MeasurableSet {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | |A2 p.1| ≤ 1 / 8} :=
        measurableSet_le (continuous_abs.measurable.comp (hA2_m.comp measurable_fst))
          measurable_const
      have h2 : MeasurableSet {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | 0 < D2 p.1} :=
        measurableSet_lt measurable_const (hD2_m.comp measurable_fst)
      have h3 : MeasurableSet
          {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) |
            x ^ 2 / 2 - 2 * D2 p.1 ≤ ∑ j, φ (p.1 j) + ∑ i, φ (p.2 i)} :=
        measurableSet_le
          (measurable_const.sub (measurable_const.mul (hD2_m.comp measurable_fst)))
          ((hW2_m.comp measurable_fst).add (hW1_m.comp measurable_snd))
      have h4 : MeasurableSet
          {p : (Fin m2_n → ℝ) × (Fin m1_n → ℝ) | ∑ j, φ (p.1 j) + ∑ i, φ (p.2 i) < x ^ 2 / 2} :=
        measurableSet_lt ((hW2_m.comp measurable_fst).add (hW1_m.comp measurable_snd))
          measurable_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hmp_swap : MeasurePreserving (Prod.swap ∘ split) Pν
        ((Measure.pi (fun _ : Fin m2_n ↦ ν)).prod (Measure.pi (fun _ : Fin m1_n ↦ ν))) :=
      ⟨measurable_swap.comp hsplit_meas, by
        rw [← Measure.map_map measurable_swap hsplit_meas, hmp_ν.map_eq, Measure.prod_swap]⟩
    have hpre_eq : (Prod.swap ∘ split) ⁻¹' E2_swap = split ⁻¹' E2 := by
      ext y; simp only [Set.mem_preimage, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
        E2_swap, E2, Set.mem_ofPred_eq, add_comm]
    have hpush : ∫ y in split ⁻¹' E2, Real.exp (-(∑ i, φ (y i))) ∂Pν =
        ∫ p in E2_swap, Real.exp (-(∑ j, φ (p.1 j) + ∑ i, φ (p.2 i)))
          ∂((Measure.pi (fun _ : Fin m2_n ↦ ν)).prod (Measure.pi (fun _ : Fin m1_n ↦ ν))) := by
      have hm : ∫ p in E2_swap, Real.exp (-(∑ j, φ (p.1 j) + ∑ i, φ (p.2 i)))
            ∂(Pν.map (Prod.swap ∘ split)) =
          ∫ y in (Prod.swap ∘ split) ⁻¹' E2_swap,
            Real.exp (-(∑ j, φ (((Prod.swap ∘ split) y).1 j) +
              ∑ i, φ (((Prod.swap ∘ split) y).2 i))) ∂Pν :=
        setIntegral_map hE2_swap_meas
          (Real.continuous_exp.measurable.comp
            (((hW2_m.comp measurable_fst).add (hW1_m.comp measurable_snd)).neg)
            |>.aestronglyMeasurable)
          (measurable_swap.comp hsplit_meas).aemeasurable
      rw [hmp_swap.map_eq, hpre_eq] at hm
      rw [hm]
      refine setIntegral_congr_fun (hE2_meas.preimage hsplit_meas) fun y _ ↦ ?_
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [hsum_split φ y, add_comm]
    rw [hpush]
    have hgap2 := large_x_half_gap_le hn hm1_ge hm2_le_n hm1_le_n hm1_third hx hR0 hR_le hcube
      hν_supp hν_m2 hν_m4 hφ_meas hφ_bd hvar_pos hnvar_ge hmom3_ν
    have hnn : 0 ≤ ∫ p in E2_swap, Real.exp (-(∑ j, φ (p.1 j) + ∑ i, φ (p.2 i)))
        ∂((Measure.pi (fun _ : Fin m2_n ↦ ν)).prod (Measure.pi (fun _ : Fin m1_n ↦ ν))) :=
      setIntegral_nonneg hE2_swap_meas fun _ _ ↦ Real.exp_nonneg _
    calc Z ^ n * ∫ p in E2_swap, Real.exp (-(∑ j, φ (p.1 j) + ∑ i, φ (p.2 i)))
          ∂((Measure.pi (fun _ : Fin m2_n ↦ ν)).prod (Measure.pi (fun _ : Fin m1_n ↦ ν)))
        ≤ 2 * (75000 * R * gaussianQ x) := mul_le_mul hZn_le2 hgap2 hnn (by norm_num)
      _ = 150000 * R * gaussianQ x := by ring
  have hG_le : Pμ.real G ≤ 320200 * R * gaussianQ x := by
    calc Pμ.real G ≤ Pμ.real (Bbad ∪ split ⁻¹' E1 ∪ split ⁻¹' E2) := measureReal_mono hG_sub
      _ ≤ Pμ.real (Bbad ∪ split ⁻¹' E1) + Pμ.real (split ⁻¹' E2) := measureReal_union_le _ _
      _ ≤ (Pμ.real Bbad + Pμ.real (split ⁻¹' E1)) + Pμ.real (split ⁻¹' E2) :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ 20200 * R * gaussianQ x + 150000 * R * gaussianQ x + 150000 * R * gaussianQ x := by
          linarith only [hBbad_le, hE1_prob, hE2_prob]
      _ = 320200 * R * gaussianQ x := by ring
  have htri : |Pμ.real A_sn - gaussianQ x| ≤
      |Pμ.real A_W - gaussianQ x| + |Pμ.real A_sn - Pμ.real A_W| := by
    have h := abs_add_le (Pμ.real A_W - gaussianQ x) (Pμ.real A_sn - Pμ.real A_W)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  rw [abs_of_nonneg hprob_diff.2] at htri
  have hRq_nn : 0 ≤ R * gaussianQ x := mul_nonneg hR0.le (gaussianQ_nonneg x)
  nlinarith only [htri, hmain, hprob_diff.1, hG_le, hRq_nn]

end

end ProbabilityTheory

module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import PaperLib.Probability.GaussianTail.SzarekWerner
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Shift Neyman–Pearson Testing and Randomized Hit-Count Lower Bounds

This module develops two sharp lower-bound tools for Gaussian shift experiments and randomized
sample-count mixtures:

1. **Standard normal lower-tail envelope and univariate/multivariate Neyman–Pearson shift bounds**:
   - explicit algebraic upper envelope
     `cdf (gaussianReal 0 1) x ≤ 1 - 1 / √(2 * π * (1 + x)^2 * exp (x^2))` on `[0, ∞)` and
     reciprocal lower-tail bound
     `1 / √(2 * π * (1 - x)^2 * exp (x^2)) ≤ cdf (gaussianReal 0 1) x` on `(-∞, 0]` via Birnbaum's
     Mills-ratio inequality;
   - exact Neyman–Pearson likelihood-ratio dominance for univariate and `n`-fold independent
     coordinatewise Gaussian shift experiments `⨂_{i < n} N(m₀_i, v)` vs.
     `⨂_{i < n} N(m₀_i + δ_i, v)`, proving that any `[0, 1]`-valued test `ψ` of size `α ∈ (0, 1/4]`
     under `P₀` has power bounded above by `Φ(Φ⁻¹(α) + ‖δ‖₂ / √v)`, which is at most `11 / 12`
     whenever `∑ i, δ_i ^ 2 ≤ (5 / 8) * v * log (max e (1 / (5 * α)))`.
2. **Randomized hit-count Gaussian mixture testing lower bound**:
   - for `n` i.i.d. observations `(X_i, Y_i)` on `𝒳 × ℝ` with common covariate marginal `μ`,
     cell `H ⊆ 𝒳` of mass `p = μ.real H` satisfying `8 ≤ n * p`, and conditional laws `κ₀, κ₁`
     agreeing outside `H` while shifting from `N(t x, v)` to `N(t x + Δ, v)` on `H` with
     `(16 / 5) * n * p * Δ ^ 2 ≤ v * log (max e (1 / (5 * α)))`, any test `ψ` of size
     `α ∈ (0, 1 / 4]` under `(μ ⊗ₘ κ₀)^n` has power at most `19 / 20` under `(μ ⊗ₘ κ₁)^n`
     (Type II error at least `1 / 20`).

## Main declarations

- `InformationTheory.inv_sqrt_le_gaussianQ`,
  `InformationTheory.cdf_gaussianReal_zero_one_le_one_sub_inv_sqrt`,
  `InformationTheory.inv_sqrt_le_cdf_gaussianReal_zero_one_of_nonpos`: algebraic Gaussian tail and
  CDF bounds.
- `InformationTheory.cdf_quantile_add_le_eleven_twelfths`: quantile shift bound
  `Φ(Φ⁻¹(α) + d) ≤ 11 / 12` for `α ∈ (0, 1 / 4]` and `d ≤ √((5 / 8) * log (max e (1 / (5 * α))))`.
- `InformationTheory.integral_test_gaussianReal_shift_le_cdf`,
  `InformationTheory.integral_test_gaussianReal_shift_le_eleven_twelfths`: univariate Gaussian
  Neyman–Pearson power bounds.
- `InformationTheory.integral_test_pi_gaussianReal_shift_le_cdf`,
  `InformationTheory.integral_test_pi_gaussianReal_shift_le_eleven_twelfths`: multivariate product
  Gaussian Neyman–Pearson power bounds.
- `InformationTheory.measureReal_sum_indicator_gt_two_mul_le`,
  `InformationTheory.integral_test_pi_compProd_gaussianReal_cell_shift_le`: binomial cell-hit upper
  tail bound and randomized cell-shift testing bound `≤ 19 / 20`.
- `InformationTheory.exists_gaussianReal_shift_test_saturation`: exact Neyman–Pearson saturation
  witness.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Part 1: Birnbaum standard normal tail envelope and quantile shift bound -/

section TailAndQuantileBounds

/-- Algebraic lower bound on the standard Gaussian upper tail for `u ≥ 0`:
`1 / √(2 * π * (1 + u) ^ 2 * exp (u ^ 2)) ≤ gaussianQ u`. -/
theorem inv_sqrt_le_gaussianQ {u : ℝ} (hu : 0 ≤ u) :
    1 / Real.sqrt (2 * Real.pi * (1 + u) ^ 2 * Real.exp (u ^ 2)) ≤ gaussianQ u := by
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ u
  refine le_trans ?_ hbirn.le
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsqrt_le : Real.sqrt (u ^ 2 + 4) + u ≤ 2 * (1 + u) := by
    have hsq : u ^ 2 + 4 ≤ (u + 2) ^ 2 := by nlinarith
    have hs : Real.sqrt (u ^ 2 + 4) ≤ u + 2 :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hden_eq : Real.sqrt (2 * Real.pi * (1 + u) ^ 2 * Real.exp (u ^ 2)) =
      Real.sqrt (2 * Real.pi) * (1 + u) * Real.exp (u ^ 2 / 2) := by
    have hexp_sq : Real.exp (u ^ 2) = (Real.exp (u ^ 2 / 2)) ^ 2 := by
      rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by linarith), hexp_sq, Real.sqrt_sq (Real.exp_nonneg _)]
  rw [hden_eq, one_div]
  have h1 : 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2))) / (2 * (1 + u)) =
      (Real.sqrt (2 * Real.pi) * (1 + u) * Real.exp (u ^ 2 / 2))⁻¹ := by
    rw [Real.exp_neg]
    field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne',
      (by linarith : (1 + u) ≠ 0), (Real.exp_pos (u ^ 2 / 2)).ne']
  rw [← h1]
  exact div_le_div_of_nonneg_left (by positivity)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hu) hsqrt_le

/-- Standard normal CDF upper bound on `[0, ∞)`:
`cdf (gaussianReal 0 1) x ≤ 1 - 1 / √(2 * π * (1 + x) ^ 2 * exp (x ^ 2))`. -/
theorem cdf_gaussianReal_zero_one_le_one_sub_inv_sqrt {x : ℝ} (hx : 0 ≤ x) :
    cdf (gaussianReal 0 1) x ≤
      1 - 1 / Real.sqrt (2 * Real.pi * (1 + x) ^ 2 * Real.exp (x ^ 2)) := by
  have hQ := inv_sqrt_le_gaussianQ hx
  linarith [gaussianQ_eq_one_sub_cdf x]

/-- Standard normal CDF lower-tail bound on `(-∞, 0]`:
`1 / √(2 * π * (1 - x) ^ 2 * exp (x ^ 2)) ≤ cdf (gaussianReal 0 1) x`. -/
theorem inv_sqrt_le_cdf_gaussianReal_zero_one_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    1 / Real.sqrt (2 * Real.pi * (1 - x) ^ 2 * Real.exp (x ^ 2)) ≤
      cdf (gaussianReal 0 1) x := by
  have hQ := inv_sqrt_le_gaussianQ (neg_nonneg.mpr hx)
  rw [gaussianQ_eq_cdf_neg, neg_neg, show 1 + -x = 1 - x by ring, neg_sq] at hQ
  exact hQ

/-- Universal exponential-quadratic dominance `(√(2 * π) / 5) * (1 + u) * exp (u ^ 2 / 2) ≤
exp ((8 / 5) * u ^ 2)` for all `u ≥ 0`. -/
private lemma sqrt_two_pi_div_five_mul_le_exp {u : ℝ} (hu : 0 ≤ u) :
    (Real.sqrt (2 * Real.pi) / 5) * (1 + u) * Real.exp (u ^ 2 / 2) ≤
      Real.exp ((8 / 5 : ℝ) * u ^ 2) := by
  have h1u : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpi_c : Real.sqrt (2 * Real.pi) / 5 ≤ Real.exp (-1 / 2 : ℝ) := by
    have hs : Real.sqrt (2 * Real.pi) / 5 < 51 / 100 := by
      linarith [Real.sqrt_two_pi_lt]
    have he : (51 / 100 : ℝ) < Real.expNegTaylorPoly 4 (1 / 2) := by
      rw [Real.expNegTaylorPoly_def]
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hex := he.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 2 (t := 1 / 2) (by norm_num))
    simpa [neg_div] using (hs.trans hex).le
  calc (Real.sqrt (2 * Real.pi) / 5) * (1 + u) * Real.exp (u ^ 2 / 2)
      ≤ Real.exp (-1 / 2 : ℝ) * Real.exp u * Real.exp (u ^ 2 / 2) := by
        gcongr
    _ = Real.exp (-1 / 2 + u + u ^ 2 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((8 / 5 : ℝ) * u ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith [sq_nonneg ((11 / 10 : ℝ) * u - 5 / 11)]

/-- Quantile shift bound: for every `α ∈ (0, 1 / 4]` and `d : ℝ` satisfying
`d ≤ √((5 / 8) * log (max (exp 1) (1 / (5 * α))))`, we have
`cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + d) ≤ 11 / 12`. -/
theorem cdf_quantile_add_le_eleven_twelfths {α d : ℝ} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hd : d ≤ Real.sqrt ((5 / 8 : ℝ) * Real.log (max (Real.exp 1) (1 / (5 * α))))) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + d) ≤ 11 / 12 := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hα0, by linarith⟩
  set z := (gaussianReal 0 1).quantile α
  have hz_neg : z < 0 := quantile_gaussianReal_zero_one_lt_zero ⟨hα0, by linarith⟩
  have hcdf_z : cdf (gaussianReal 0 1) z = α := by
    have hq := gaussianQ_quantile_gaussianReal hα01
    linarith [gaussianQ_eq_one_sub_cdf z]
  have hcdf_neg35 : 1 / 4 < cdf (gaussianReal 0 1) (-3 / 5) := by
    have hQ := gaussianQ_eq_half_sub_intervalIntegral (3 / 5)
    have hint_le : ∫ u in (0 : ℝ)..(3 / 5), Real.exp (-u ^ 2 / 2) ≤ 3 / 5 := by
      have h1 := Real.integral_le_gaussianTailTaylorPoly_odd 0 (x := 3 / 5) (by norm_num)
      rw [Real.gaussianTailTaylorPoly_def] at h1
      simpa [Finset.sum_range_one] using h1
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(3 / 5), Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
      linarith [Real.inv_sqrt_two_pi_lt]
    have hmul_lt : (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in (0 : ℝ)..(3 / 5), Real.exp (-u ^ 2 / 2) ≤ (2 / 5 : ℝ) * (3 / 5) :=
      mul_le_mul hinv_lt.le hint_le hint_nn (by norm_num)
    have hneg_eq : cdf (gaussianReal 0 1) (-3 / 5) = gaussianQ (3 / 5) := by
      rw [show (-3 / 5 : ℝ) = -(3 / 5 : ℝ) by ring, ← gaussianQ_eq_cdf_neg]
    rw [hneg_eq, hQ]
    linarith
  have hz_lt : z < -3 / 5 := by
    by_contra hge; push Not at hge
    have hle := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hge
    linarith [hcdf_z]
  have hcdf_pos15 : cdf (gaussianReal 0 1) (1 / 5) ≤ 11 / 12 := by
    have hQ := gaussianQ_eq_half_sub_intervalIntegral (1 / 5)
    have hint_le : ∫ u in (0 : ℝ)..(1 / 5), Real.exp (-u ^ 2 / 2) ≤ 1 / 5 := by
      have h1 := Real.integral_le_gaussianTailTaylorPoly_odd 0 (x := 1 / 5) (by norm_num)
      rw [Real.gaussianTailTaylorPoly_def] at h1
      simpa [Finset.sum_range_one] using h1
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 5), Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
    have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 2 / 5 := by
      linarith [Real.inv_sqrt_two_pi_lt]
    have hmul_le : (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in (0 : ℝ)..(1 / 5), Real.exp (-u ^ 2 / 2) ≤ (2 / 5 : ℝ) * (1 / 5) :=
      mul_le_mul hinv_lt.le hint_le hint_nn (by norm_num)
    have hcdf_eq : cdf (gaussianReal 0 1) (1 / 5) = 1 - gaussianQ (1 / 5) := by
      linarith [gaussianQ_eq_one_sub_cdf (1 / 5)]
    rw [hcdf_eq, hQ]
    linarith
  suffices hzd : z + d ≤ 1 / 5 from
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hzd).trans hcdf_pos15
  rcases le_total (1 / (5 * α)) (Real.exp 1) with hsmall | hlarge
  · rw [max_eq_left hsmall, Real.log_exp, mul_one] at hd
    have hs58 : Real.sqrt (5 / 8 : ℝ) ≤ 4 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  · rw [max_eq_right hlarge] at hd
    set u := -z
    have hu_pos : 0 < u := neg_pos.mpr hz_neg
    have htail := inv_sqrt_le_cdf_gaussianReal_zero_one_of_nonpos hz_neg.le
    rw [hcdf_z, show 1 - z = 1 + u by dsimp [u]; ring,
      show z ^ 2 = u ^ 2 by dsimp [u]; ring] at htail
    have hden_eq : Real.sqrt (2 * Real.pi * (1 + u) ^ 2 * Real.exp (u ^ 2)) =
        Real.sqrt (2 * Real.pi) * (1 + u) * Real.exp (u ^ 2 / 2) := by
      have hexp_sq : Real.exp (u ^ 2) = (Real.exp (u ^ 2 / 2)) ^ 2 := by
        rw [pow_two (Real.exp _), ← Real.exp_add]; congr 1; ring
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by linarith), hexp_sq, Real.sqrt_sq (Real.exp_nonneg _)]
    rw [hden_eq] at htail
    have hrec : 1 / (5 * α) ≤ (Real.sqrt (2 * Real.pi) / 5) * (1 + u) * Real.exp (u ^ 2 / 2) := by
      have hmul := (div_le_iff₀ (by positivity : 0 < Real.sqrt (2 * Real.pi) * (1 + u) *
        Real.exp (u ^ 2 / 2))).mp htail
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_le := hrec.trans (sqrt_two_pi_div_five_mul_le_exp hu_pos.le)
    have hlog_le : Real.log (1 / (5 * α)) ≤ (8 / 5 : ℝ) * u ^ 2 :=
      (Real.log_le_log (by positivity) hexp_le).trans_eq (Real.log_exp _)
    have hd_le_u : d ≤ u := by
      refine hd.trans ?_
      calc Real.sqrt ((5 / 8 : ℝ) * Real.log (1 / (5 * α)))
          ≤ Real.sqrt ((5 / 8 : ℝ) * ((8 / 5 : ℝ) * u ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
        _ = u := by
            rw [show (5 / 8 : ℝ) * ((8 / 5 : ℝ) * u ^ 2) = u ^ 2 by ring,
              Real.sqrt_sq hu_pos.le]
    have : z + d ≤ 0 := by dsimp [u] at hd_le_u; linarith
    linarith

end TailAndQuantileBounds

/-! ### Part 2: Univariate and product Gaussian Neyman–Pearson shift bounds -/

section NeymanPearsonGaussian

/-- **Univariate Gaussian shift Neyman–Pearson inequality**: for `v ≠ 0`, `Δ ≥ 0`, `α ∈ (0, 1)`, and
any measurable `[0, 1]`-valued test `ψ : ℝ → ℝ` with `∫ y, ψ y ∂(gaussianReal t v) ≤ α`, we have
`∫ y, ψ y ∂(gaussianReal (t + Δ) v) ≤
  cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + Δ / √v)`. -/
theorem integral_test_gaussianReal_shift_le_cdf {t Δ α : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hΔ : 0 ≤ Δ) (hα : α ∈ Ioo (0 : ℝ) 1) {ψ : ℝ → ℝ} (hψ_m : Measurable ψ)
    (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hsize : ∫ y, ψ y ∂gaussianReal t v ≤ α) :
    ∫ y, ψ y ∂gaussianReal (t + Δ) v ≤
      cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + Δ / Real.sqrt (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · simp only [add_zero, zero_div]
    have hcdf_z : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α) = α := by
      have hq := gaussianQ_quantile_gaussianReal hα
      linarith [gaussianQ_eq_one_sub_cdf ((gaussianReal 0 1).quantile α)]
    exact hsize.trans_eq hcdf_z.symm
  set z := (gaussianReal 0 1).quantile α
  set c := t - Real.sqrt (v : ℝ) * z
  set H : Set ℝ := Ioi c
  have hH_m : MeasurableSet H := measurableSet_Ioi
  have hP0_H : (gaussianReal t v).real H = α := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf t hv c,
      show (t - c) / Real.sqrt (v : ℝ) = z by
        dsimp [c]; field_simp [hsv_pos.ne']; ring]
    have hq := gaussianQ_quantile_gaussianReal hα
    linarith [gaussianQ_eq_one_sub_cdf z]
  have hP1_H : (gaussianReal (t + Δ) v).real H =
      cdf (gaussianReal 0 1) (z + Δ / Real.sqrt (v : ℝ)) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (t + Δ) hv c]
    congr 1
    dsimp [c]; field_simp [hsv_pos.ne']; ring
  let L : ℝ := Real.exp (Δ * (c - t - Δ / 2) / (v : ℝ))
  have hL_nn : 0 ≤ L := Real.exp_nonneg _
  have hnp_pt : ∀ y : ℝ,
      gaussianPDFReal (t + Δ) v y * (ψ y - H.indicator 1 y) ≤
        L * (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) := fun y ↦ by
    have hratio : gaussianPDFReal (t + Δ) v y =
        Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) * gaussianPDFReal t v y := by
      rw [gaussianPDFReal, gaussianPDFReal]
      have hex : -(y - (t + Δ)) ^ 2 / (2 * (v : ℝ)) =
          Δ * (y - t - Δ / 2) / (v : ℝ) + -(y - t) ^ 2 / (2 * (v : ℝ)) := by
        field_simp [hv_pos.ne']; ring
      rw [hex, Real.exp_add]; ring
    rw [hratio]
    by_cases hy : y ∈ H
    · have hy_gt : c < y := hy
      have hexp_ge : L ≤ Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) := by
        dsimp [L]; refine Real.exp_le_exp.mpr ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le)
          hv_pos.le
      have hnonpos : gaussianPDFReal t v y * (ψ y - H.indicator 1 y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (gaussianPDFReal_nonneg t v y)
          (by simp [Set.indicator_of_mem hy, hψ1 y])
      calc Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) * gaussianPDFReal t v y *
              (ψ y - H.indicator 1 y)
          = Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) *
              (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) := by ring
        _ ≤ L * (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) :=
            mul_le_mul_of_nonpos_right hexp_ge hnonpos
    · have hy_le : y ≤ c := not_lt.mp hy
      have hexp_le : Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) ≤ L := by
        dsimp [L]; refine Real.exp_le_exp.mpr ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hΔ_pos.le)
          hv_pos.le
      have hnonneg : 0 ≤ gaussianPDFReal t v y * (ψ y - H.indicator 1 y) :=
        mul_nonneg (gaussianPDFReal_nonneg t v y) (by simp [Set.indicator_of_notMem hy, hψ0 y])
      calc Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) * gaussianPDFReal t v y *
              (ψ y - H.indicator 1 y)
          = Real.exp (Δ * (y - t - Δ / 2) / (v : ℝ)) *
              (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) := by ring
        _ ≤ L * (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) :=
            mul_le_mul_of_nonneg_right hexp_le hnonneg
  have hint_bdd (m : ℝ) : Integrable ψ (gaussianReal m v) :=
    (integrable_const (1 : ℝ)).mono' hψ_m.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hψ0 y)]; exact hψ1 y)
  have hint_ind (m : ℝ) : Integrable (H.indicator (1 : ℝ → ℝ)) (gaussianReal m v) :=
    (integrable_const 1).indicator hH_m
  have hdiff1 : ∫ y, ψ y ∂gaussianReal (t + Δ) v - (gaussianReal (t + Δ) v).real H =
      ∫ y, gaussianPDFReal (t + Δ) v y * (ψ y - H.indicator 1 y) := by
    have hi : ∫ y, H.indicator (1 : ℝ → ℝ) y ∂gaussianReal (t + Δ) v =
        (gaussianReal (t + Δ) v).real H := integral_indicator_one hH_m
    rw [← hi, ← integral_sub (hint_bdd (t + Δ)) (hint_ind (t + Δ)),
      integral_gaussianReal_eq_integral_smul hv]
    simp [smul_eq_mul]
  have hdiff0 : L * (∫ y, ψ y ∂gaussianReal t v - (gaussianReal t v).real H) =
      ∫ y, L * (gaussianPDFReal t v y * (ψ y - H.indicator 1 y)) := by
    have hi : ∫ y, H.indicator (1 : ℝ → ℝ) y ∂gaussianReal t v = (gaussianReal t v).real H :=
      integral_indicator_one hH_m
    rw [← hi, ← integral_sub (hint_bdd t) (hint_ind t),
      integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
    simp [smul_eq_mul]
  have hint_pdf (m : ℝ) :
      Integrable (fun y ↦ gaussianPDFReal m v y * (ψ y - H.indicator 1 y)) := by
    refine ((integrable_gaussianPDFReal m v).const_mul 1).mono'
      ((measurable_gaussianPDFReal m v).mul
        (hψ_m.sub (measurable_const.indicator hH_m))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg m v y), one_mul]
    refine mul_le_of_le_one_right (gaussianPDFReal_nonneg m v y) (abs_le.mpr ⟨?_, ?_⟩)
    · by_cases hy : y ∈ H <;> simp [hy] <;> linarith [hψ0 y]
    · by_cases hy : y ∈ H <;> simp [hy] <;> linarith [hψ1 y]
  have hle_int := integral_mono (hint_pdf (t + Δ)) ((hint_pdf t).const_mul L) hnp_pt
  rw [← hdiff1, ← hdiff0, hP0_H, hP1_H] at hle_int
  have hL_nonpos : L * (∫ y, ψ y ∂gaussianReal t v - α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hL_nn (by linarith)
  linarith

/-- Univariate Gaussian shift `11 / 12` power bound for `α ∈ (0, 1 / 4]`. -/
theorem integral_test_gaussianReal_shift_le_eleven_twelfths {t Δ α : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hΔ0 : 0 ≤ Δ) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hΔ : Δ ≤ Real.sqrt ((v : ℝ) * (5 / 8 : ℝ) * Real.log (max (Real.exp 1) (1 / (5 * α)))))
    {ψ : ℝ → ℝ} (hψ_m : Measurable ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hsize : ∫ y, ψ y ∂gaussianReal t v ≤ α) :
    ∫ y, ψ y ∂gaussianReal (t + Δ) v ≤ 11 / 12 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  refine (integral_test_gaussianReal_shift_le_cdf hv hΔ0 ⟨hα0, by linarith⟩ hψ_m hψ0 hψ1
    hsize).trans
    (cdf_quantile_add_le_eleven_twelfths hα0 hα4 ?_)
  rw [div_le_iff₀ hsv_pos, mul_comm _ (Real.sqrt (v : ℝ)), ← Real.sqrt_mul hv_pos.le]
  exact hΔ.trans_eq (by congr 1; ring)

/-- Exact law of a linear combination `y ↦ ∑ i, w i * y i` under
`Measure.pi (fun i ↦ gaussianReal (m i) v)`. -/
private lemma map_sum_mul_pi_gaussianReal {n : ℕ} (m w : Fin n → ℝ) (v : ℝ≥0) :
    (Measure.pi fun i : Fin n ↦ gaussianReal (m i) v).map (fun y : Fin n → ℝ ↦ ∑ i, w i * y i) =
      gaussianReal (∑ i, w i * m i)
        (⟨∑ i, (w i) ^ 2, Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)⟩ * v) := by
  induction n with
  | zero =>
    have hvar0 : NNReal.mk (∑ i : Fin 0, (w i) ^ 2)
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) * v = 0 := by ext; simp
    change (Measure.pi fun i : Fin 0 ↦ gaussianReal (m i) v).map (fun y ↦ ∑ i, w i * y i) =
      gaussianReal (∑ i, w i * m i)
        (NNReal.mk (∑ i : Fin 0, (w i) ^ 2) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i)) * v)
    rw [hvar0]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, gaussianReal_zero_var]
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs]
    by_cases h0 : (0 : ℝ) ∈ s
    · have hp : (fun _ : Fin 0 → ℝ ↦ (0 : ℝ)) ⁻¹' s = Set.univ := by ext; simp [h0]
      simp [hp, h0]
    · have hp : (fun _ : Fin 0 → ℝ ↦ (0 : ℝ)) ⁻¹' s = ∅ := by ext; simp [h0]
      simp [hp, h0]
  | succ k ih =>
    set P := Measure.pi fun i : Fin (k + 1) ↦ gaussianReal (m i) v
    let X₀ : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ w 0 * y 0
    let X_tail : (Fin (k + 1) → ℝ) → ℝ := fun y ↦ ∑ j : Fin k, w j.succ * y j.succ
    have hX_tail_m : Measurable X_tail :=
      Finset.measurable_fun_sum _ fun j _ ↦
        measurable_const.mul (measurable_pi_apply j.succ)
    have hfun : (fun y : Fin (k + 1) → ℝ ↦ ∑ i, w i * y i) = X₀ + X_tail := by
      ext y; simp [X₀, X_tail, Fin.sum_univ_succ]
    have hlaw₀ : HasLaw X₀ (gaussianReal (w 0 * m 0) (⟨w 0 ^ 2, sq_nonneg _⟩ * v)) P := by
      have heval : HasLaw (Function.eval (0 : Fin (k + 1))) (gaussianReal (m 0) v) P :=
        ⟨(measurable_pi_apply 0).aemeasurable,
          (measurePreserving_eval (fun i : Fin (k + 1) ↦ gaussianReal (m i) v) 0).map_eq⟩
      exact gaussianReal_const_mul heval (w 0)
    have hlaw_tail : HasLaw X_tail
        (gaussianReal (∑ j : Fin k, w j.succ * m j.succ)
          (⟨∑ j : Fin k, w j.succ ^ 2, Finset.sum_nonneg fun j _ ↦ sq_nonneg _⟩ * v)) P := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp_e : MeasurePreserving e P
          ((gaussianReal (m 0) v).prod (Measure.pi fun j : Fin k ↦ gaussianReal (m j.succ) v)) :=
        measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ gaussianReal (m i) v) 0
      have hmp_snd : MeasurePreserving Prod.snd
          ((gaussianReal (m 0) v).prod (Measure.pi fun j : Fin k ↦ gaussianReal (m j.succ) v))
          (Measure.pi fun j : Fin k ↦ gaussianReal (m j.succ) v) :=
        ⟨measurable_snd, by simp [Measure.map_snd_prod]⟩
      have hmp_tail : MeasurePreserving (Prod.snd ∘ e) P
          (Measure.pi fun j : Fin k ↦ gaussianReal (m j.succ) v) :=
        hmp_snd.comp hmp_e
      refine ⟨hX_tail_m.aemeasurable, ?_⟩
      have hcomp : X_tail = (fun z : Fin k → ℝ ↦ ∑ j, w j.succ * z j) ∘ (Prod.snd ∘ e) := rfl
      have hsum_m : Measurable (fun z : Fin k → ℝ ↦ ∑ j, w j.succ * z j) :=
        Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
      rw [hcomp, ← Measure.map_map hsum_m (measurable_snd.comp e.measurable), hmp_tail.map_eq,
        ih (fun j ↦ m j.succ) (fun j ↦ w j.succ)]
    have hindep : IndepFun X₀ X_tail P := by
      have hi : iIndepFun (fun i : Fin (k + 1) ↦ Function.eval i) P :=
        iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
      have hdisj : Disjoint ({0} : Finset (Fin (k + 1)))
          (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩) := by
        simp
      have hgrp := hi.indepFun_finset ({0} : Finset (Fin (k + 1)))
        (Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩) hdisj
        (fun i ↦ measurable_pi_apply i)
      let f₀ : (∀ _i : ({0} : Finset (Fin (k + 1))), ℝ) → ℝ :=
        fun g ↦ w 0 * g ⟨0, Finset.mem_singleton_self 0⟩
      let f_t : (∀ _i : Finset.univ.map ⟨Fin.succ, Fin.succ_injective k⟩, ℝ) → ℝ :=
        fun g ↦ ∑ j : Fin k, w j.succ * g ⟨j.succ, Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      have hf₀_m : Measurable f₀ :=
        measurable_const.mul (measurable_pi_apply _)
      have hf_t_m : Measurable f_t :=
        Finset.measurable_fun_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply _)
      exact hgrp.comp hf₀_m hf_t_m
    rw [hfun, gaussianReal_add_gaussianReal_of_indepFun hindep hlaw₀ hlaw_tail]
    congr 1
    · rw [Fin.sum_univ_succ]
    · ext
      change w 0 ^ 2 * (v : ℝ) + (∑ j : Fin k, w j.succ ^ 2) * (v : ℝ) =
        (∑ i : Fin (k + 1), w i ^ 2) * (v : ℝ)
      rw [Fin.sum_univ_succ, add_mul]

/-- Product measure representation of `Measure.pi (fun i ↦ gaussianReal (m i) v)` for `v ≠ 0`:
equals `volume.withDensity (fun y ↦ ∏ i, gaussianPDF (m i) v (y i))`. -/
private lemma pi_gaussianReal_eq_withDensity {n : ℕ} (m : Fin n → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun i : Fin n ↦ gaussianReal (m i) v) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y ↦ ENNReal.ofReal (∏ i, gaussianPDFReal (m i) v (y i))) := by
  have h1 : (fun i : Fin n ↦ gaussianReal (m i) v) =
      fun i ↦ (volume : Measure ℝ).withDensity (gaussianPDF (m i) v) :=
    funext fun i ↦ gaussianReal_of_var_ne_zero (m i) hv
  have hsf : ∀ i : Fin n, SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (m i) v)) :=
    fun i ↦ by rw [← gaussianReal_of_var_ne_zero (m i) hv]; infer_instance
  rw [h1, TauCeti.pi_withDensity (fun _ : Fin n ↦ (volume : Measure ℝ))
    (fun i ↦ measurable_gaussianPDF (m i) v)]
  have hvol : (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) = volume := rfl
  rw [hvol]
  refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp [gaussianPDF]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _]

/-- Integral of a function under `Measure.pi (fun i ↦ gaussianReal (m i) v)`
expressed against the product Gaussian PDF over `(Fin n → ℝ)` (`v ≠ 0`). -/
private lemma integral_pi_gaussianReal_eq_integral_prod_pdf {n : ℕ} (m : Fin n → ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) (f : (Fin n → ℝ) → ℝ) :
    ∫ y, f y ∂(Measure.pi fun i : Fin n ↦ gaussianReal (m i) v) =
      ∫ y : Fin n → ℝ, (∏ i, gaussianPDFReal (m i) v (y i)) * f y := by
  have hdens_m : Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (∏ i, gaussianPDFReal (m i) v (y i))) :=
    (Finset.measurable_fun_prod _ fun i _ ↦
      (measurable_gaussianPDFReal (m i) v).comp (measurable_pi_apply i)).ennreal_ofReal
  rw [pi_gaussianReal_eq_withDensity m hv,
    integral_withDensity_eq_integral_toReal_smul hdens_m
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hnn : 0 ≤ ∏ i, gaussianPDFReal (m i) v (y i) :=
    Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _
  simp [ENNReal.toReal_ofReal hnn, smul_eq_mul]

/-- **Multivariate product Gaussian shift Neyman–Pearson inequality**: for `v ≠ 0`, any baseline
mean vector `m₀ : Fin n → ℝ`, any shift vector `δ : Fin n → ℝ`, `α ∈ (0, 1)`, and any measurable
`[0, 1]`-valued test `ψ : (Fin n → ℝ) → ℝ` with
`∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i) v) ≤ α`, we have
`∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i + δ i) v) ≤
  cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + √(∑ i, δ i ^ 2) / √v)`. -/
theorem integral_test_pi_gaussianReal_shift_le_cdf {n : ℕ} (m₀ δ : Fin n → ℝ) {α : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hα : α ∈ Ioo (0 : ℝ) 1) {ψ : (Fin n → ℝ) → ℝ}
    (hψ_m : Measurable ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hsize : ∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i) v) ≤ α) :
    ∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i + δ i) v) ≤
      cdf (gaussianReal 0 1)
        ((gaussianReal 0 1).quantile α + Real.sqrt (∑ i, δ i ^ 2) / Real.sqrt (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  set s := Real.sqrt (∑ i, δ i ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  rcases hs_nn.eq_or_lt with hs0 | hs_pos
  · have hδ0 : ∀ i, δ i = 0 := fun i ↦ by
      have hsum0 : ∑ j, δ j ^ 2 = 0 := by
        have hsq := congrArg (· ^ 2) hs0.symm
        rwa [zero_pow two_ne_zero, Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)] at hsq
      have hi0 : δ i ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (δ j)) (Finset.mem_univ i)).trans_eq hsum0
      exact sq_eq_zero_iff.mp (le_antisymm hi0 (sq_nonneg _))
    have hmeas_eq : (Measure.pi fun i ↦ gaussianReal (m₀ i + δ i) v) =
        Measure.pi fun i ↦ gaussianReal (m₀ i) v := by
      congr 1; ext i; simp [hδ0 i]
    rw [hmeas_eq, ← hs0, zero_div, add_zero]
    have hcdf_z : cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α) = α := by
      have hq := gaussianQ_quantile_gaussianReal hα
      linarith [gaussianQ_eq_one_sub_cdf ((gaussianReal 0 1).quantile α)]
    exact hsize.trans_eq hcdf_z.symm
  have hs_sq : s ^ 2 = ∑ i, δ i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  set z := (gaussianReal 0 1).quantile α
  let T : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i, δ i * (y i - m₀ i)
  have hT_eq : ∀ y, T y = (∑ i, δ i * y i) - ∑ i, δ i * m₀ i := fun y ↦ by
    dsimp [T]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  let vT : ℝ≥0 := ⟨∑ i, δ i ^ 2, Finset.sum_nonneg fun i _ ↦ sq_nonneg _⟩ * v
  have hvT_coe : (vT : ℝ) = s ^ 2 * (v : ℝ) := by
    change (∑ i, δ i ^ 2) * (v : ℝ) = s ^ 2 * (v : ℝ)
    rw [hs_sq]
  have hvT_ne : vT ≠ 0 := by
    intro h0; have : (vT : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hvT_coe] at this; exact (mul_pos (sq_pos_of_pos hs_pos) hv_pos).ne' this
  have hsqrt_vT : Real.sqrt (vT : ℝ) = s * Real.sqrt (v : ℝ) := by
    rw [hvT_coe, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
  have hlaw_T (m : Fin n → ℝ) :
      (Measure.pi fun i ↦ gaussianReal (m i) v).map T =
        gaussianReal (∑ i, δ i * (m i - m₀ i)) vT := by
    have hcomp : T = (fun u ↦ u - ∑ i, δ i * m₀ i) ∘ (fun y : Fin n → ℝ ↦ ∑ i, δ i * y i) :=
      funext hT_eq
    have hsum_m : Measurable (fun y : Fin n → ℝ ↦ ∑ i, δ i * y i) :=
      Finset.measurable_fun_sum _ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
    rw [hcomp, ← Measure.map_map (by fun_prop) hsum_m, map_sum_mul_pi_gaussianReal m δ v,
      gaussianReal_map_sub_const]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  set c := -(s * Real.sqrt (v : ℝ) * z)
  set H : Set (Fin n → ℝ) := {y | c < T y}
  have hT_meas : Measurable T :=
    Finset.measurable_fun_sum _ fun i _ ↦
      measurable_const.mul ((measurable_pi_apply i).sub measurable_const)
  have hH_m : MeasurableSet H := measurableSet_lt measurable_const hT_meas
  have hP0_H : (Measure.pi fun i ↦ gaussianReal (m₀ i) v).real H = α := by
    have hpre : H = T ⁻¹' Ioi c := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hT_meas measurableSet_Ioi,
      ← measureReal_def, hlaw_T m₀]
    simp only [sub_self, mul_zero, Finset.sum_const_zero]
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hvT_ne c, hsqrt_vT,
      show (0 - c) / (s * Real.sqrt (v : ℝ)) = z by
        dsimp [c]; field_simp [hs_pos.ne', hsv_pos.ne']; ring]
    have hq := gaussianQ_quantile_gaussianReal hα
    linarith [gaussianQ_eq_one_sub_cdf z]
  have hP1_H : (Measure.pi fun i ↦ gaussianReal (m₀ i + δ i) v).real H =
      cdf (gaussianReal 0 1) (z + s / Real.sqrt (v : ℝ)) := by
    have hpre : H = T ⁻¹' Ioi c := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hT_meas measurableSet_Ioi,
      ← measureReal_def, hlaw_T (fun i ↦ m₀ i + δ i)]
    have hmean1 : (∑ i, δ i * (m₀ i + δ i - m₀ i)) = s ^ 2 := by
      rw [hs_sq]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmean1, TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (s ^ 2) hvT_ne c,
      hsqrt_vT]
    congr 1
    dsimp [c]; field_simp [hs_pos.ne', hsv_pos.ne']; ring
  let L : ℝ := Real.exp ((c - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ))
  have hL_nn : 0 ≤ L := Real.exp_nonneg _
  have hcoord_shift : ∀ (m : Fin n → ℝ) (y : Fin n → ℝ),
      (∏ i, gaussianPDFReal (m i + δ i) v (y i)) =
        Real.exp (((∑ i, δ i * (y i - m i)) - (1 / 2 : ℝ) * ∑ i, δ i ^ 2) / (v : ℝ)) *
          ∏ i, gaussianPDFReal (m i) v (y i) := fun m y ↦ by
    have hcoord : ∀ i : Fin n,
        gaussianPDFReal (m i + δ i) v (y i) =
          Real.exp ((δ i * (y i - m i) - (1 / 2 : ℝ) * δ i ^ 2) / (v : ℝ)) *
            gaussianPDFReal (m i) v (y i) := fun i ↦ by
      rw [gaussianPDFReal, gaussianPDFReal]
      have hex : -(y i - (m i + δ i)) ^ 2 / (2 * (v : ℝ)) =
          (δ i * (y i - m i) - (1 / 2 : ℝ) * δ i ^ 2) / (v : ℝ) +
            -(y i - m i) ^ 2 / (2 * (v : ℝ)) := by
        field_simp [hv_pos.ne']; ring
      rw [hex, Real.exp_add]; ring
    simp_rw [hcoord, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnp_pt : ∀ y : Fin n → ℝ,
      (∏ i, gaussianPDFReal (m₀ i + δ i) v (y i)) * (ψ y - H.indicator 1 y) ≤
        L * ((∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)) := fun y ↦ by
    rw [hcoord_shift m₀ y, ← hs_sq]
    have hpdf_nn : 0 ≤ ∏ i, gaussianPDFReal (m₀ i) v (y i) :=
      Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _
    by_cases hy : y ∈ H
    · have hy_gt : c < T y := hy
      have hexp_ge : L ≤ Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) := by
        dsimp [L]; exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hv_pos.le)
      have hnonpos : (∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpdf_nn (by simp [Set.indicator_of_mem hy, hψ1 y])
      calc Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) *
              (∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)
          = Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) *
              ((∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)) := by ring
        _ ≤ L * ((∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)) :=
            mul_le_mul_of_nonpos_right hexp_ge hnonpos
    · have hy_le : T y ≤ c := not_lt.mp hy
      have hexp_le : Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) ≤ L := by
        dsimp [L]; exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hv_pos.le)
      have hnonneg : 0 ≤ (∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y) :=
        mul_nonneg hpdf_nn (by simp [Set.indicator_of_notMem hy, hψ0 y])
      calc Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) *
              (∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)
          = Real.exp ((T y - (1 / 2 : ℝ) * s ^ 2) / (v : ℝ)) *
              ((∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)) := by ring
        _ ≤ L * ((∏ i, gaussianPDFReal (m₀ i) v (y i)) * (ψ y - H.indicator 1 y)) :=
            mul_le_mul_of_nonneg_right hexp_le hnonneg
  have hint_P (m : Fin n → ℝ) : Integrable ψ (Measure.pi fun i ↦ gaussianReal (m i) v) :=
    (integrable_const (1 : ℝ)).mono' hψ_m.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hψ0 y)]; exact hψ1 y)
  have hint_H (m : Fin n → ℝ) :
      Integrable (H.indicator (1 : (Fin n → ℝ) → ℝ)) (Measure.pi fun i ↦ gaussianReal (m i) v) :=
    (integrable_const 1).indicator hH_m
  have hdiff_eq (m : Fin n → ℝ) :
      ∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m i) v) -
          (Measure.pi fun i ↦ gaussianReal (m i) v).real H =
        ∫ y : Fin n → ℝ, (∏ i, gaussianPDFReal (m i) v (y i)) * (ψ y - H.indicator 1 y) := by
    have hi : ∫ y, H.indicator (1 : (Fin n → ℝ) → ℝ) y ∂(Measure.pi fun i ↦ gaussianReal (m i) v) =
        (Measure.pi fun i ↦ gaussianReal (m i) v).real H := integral_indicator_one hH_m
    rw [← hi, ← integral_sub (hint_P m) (hint_H m)]
    exact integral_pi_gaussianReal_eq_integral_prod_pdf m hv (fun y ↦ ψ y - H.indicator 1 y)
  have hprod_int (m : Fin n → ℝ) :
      Integrable (fun y : Fin n → ℝ ↦
        (∏ i, gaussianPDFReal (m i) v (y i)) * (ψ y - H.indicator 1 y)) := by
    have h1 : Integrable (fun y : Fin n → ℝ ↦ ψ y - H.indicator 1 y)
        (Measure.pi fun i ↦ gaussianReal (m i) v) := (hint_P m).sub (hint_H m)
    let w_nn : (Fin n → ℝ) → ℝ≥0 :=
      fun y ↦ ⟨∏ i, gaussianPDFReal (m i) v (y i),
        Finset.prod_nonneg fun i _ ↦ gaussianPDFReal_nonneg _ _ _⟩
    have hw_m : Measurable w_nn :=
      (Finset.measurable_fun_prod _ fun i _ ↦
        (measurable_gaussianPDFReal (m i) v).comp (measurable_pi_apply i)).subtype_mk
    have hwd_nn : (Measure.pi fun i ↦ gaussianReal (m i) v) =
        (volume : Measure (Fin n → ℝ)).withDensity (fun y ↦ (w_nn y : ℝ≥0∞)) := by
      rw [pi_gaussianReal_eq_withDensity m hv]
      refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
      exact ENNReal.ofReal_eq_coe_nnreal _
    rw [hwd_nn, integrable_withDensity_iff_integrable_smul₀ hw_m.aemeasurable] at h1
    exact h1.congr (Eventually.of_forall fun y ↦ NNReal.smul_def _ _)
  have hle_int := integral_mono (hprod_int (fun i ↦ m₀ i + δ i))
    ((hprod_int m₀).const_mul L) hnp_pt
  rw [integral_const_mul, ← hdiff_eq (fun i ↦ m₀ i + δ i), ← hdiff_eq m₀,
    hP0_H, hP1_H] at hle_int
  have hL_nonpos : L * (∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i) v) - α) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hL_nn (by linarith)
  linarith

/-- Multivariate product Gaussian shift `11 / 12` power bound for `α ∈ (0, 1 / 4]`. -/
theorem integral_test_pi_gaussianReal_shift_le_eleven_twelfths {n : ℕ} (m₀ δ : Fin n → ℝ) {α : ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hδ : ∑ i, δ i ^ 2 ≤ (v : ℝ) * (5 / 8 : ℝ) * Real.log (max (Real.exp 1) (1 / (5 * α))))
    {ψ : (Fin n → ℝ) → ℝ} (hψ_m : Measurable ψ) (hψ0 : ∀ y, 0 ≤ ψ y) (hψ1 : ∀ y, ψ y ≤ 1)
    (hsize : ∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i) v) ≤ α) :
    ∫ y, ψ y ∂(Measure.pi fun i ↦ gaussianReal (m₀ i + δ i) v) ≤ 11 / 12 := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  refine (integral_test_pi_gaussianReal_shift_le_cdf m₀ δ hv ⟨hα0, by linarith⟩ hψ_m hψ0 hψ1
    hsize).trans
    (cdf_quantile_add_le_eleven_twelfths hα0 hα4 ?_)
  rw [div_le_iff₀ hsv_pos, mul_comm _ (Real.sqrt (v : ℝ)), ← Real.sqrt_mul hv_pos.le]
  exact (Real.sqrt_le_sqrt hδ).trans_eq (by congr 1; ring)

/-- Exact saturation witness for `integral_test_gaussianReal_shift_le_cdf` by the Neyman–Pearson
half-line indicator test `H = Ioi (t - √v * Φ⁻¹(α))`. -/
theorem exists_gaussianReal_shift_test_saturation (t Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ, Measurable ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∀ y, ψ y ≤ 1) ∧
      ∫ y, ψ y ∂gaussianReal t v = α ∧
      ∫ y, ψ y ∂gaussianReal (t + Δ) v =
        cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile α + Δ / Real.sqrt (v : ℝ)) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsv_pos : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv_pos
  let z := (gaussianReal 0 1).quantile α
  let c := t - Real.sqrt (v : ℝ) * z
  let ψ : ℝ → ℝ := (Ioi c).indicator 1
  refine ⟨ψ, measurable_const.indicator measurableSet_Ioi,
    fun y ↦ by by_cases hy : y ∈ Ioi c <;> simp [ψ, hy],
    fun y ↦ by by_cases hy : y ∈ Ioi c <;> simp [ψ, hy], ?_, ?_⟩
  · rw [integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf t hv c,
      show (t - c) / Real.sqrt (v : ℝ) = z by dsimp [c]; field_simp [hsv_pos.ne']; ring]
    have hq := gaussianQ_quantile_gaussianReal hα
    linarith [gaussianQ_eq_one_sub_cdf z]
  · rw [integral_indicator_one measurableSet_Ioi,
      TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf (t + Δ) hv c]
    congr 1
    dsimp [c]; field_simp [hsv_pos.ne']; ring

end NeymanPearsonGaussian

/-! ### Part 3: Binomial cell-hit upper tail and randomized cell-shift testing bound -/

section CellShiftTesting

/-- Multiplicative Chernoff upper-tail bound at `2 * n * p` for independent cell hits:
for any probability measure `μ` on `𝒳`, measurable cell `H : Set 𝒳` with `8 ≤ n * μ.real H`,
`(Measure.pi fun _ : Fin n ↦ μ).real {x | 2 * n * μ.real H < ∑ i, H.indicator 1 (x i)} ≤ 1 / 20`. -/
theorem measureReal_sum_indicator_gt_two_mul_le {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] {H : Set 𝒳} (hH : MeasurableSet H)
    {n : ℕ} (hnp : 8 ≤ (n : ℝ) * μ.real H) :
    (Measure.pi fun _ : Fin n ↦ μ).real
      {x : Fin n → 𝒳 | 2 * (n : ℝ) * μ.real H < ∑ i : Fin n, H.indicator (1 : 𝒳 → ℝ) (x i)} ≤
      1 / 20 := by
  set p := μ.real H
  set P := Measure.pi fun _ : Fin n ↦ μ
  have hp_nn : 0 ≤ p := measureReal_nonneg
  let g : 𝒳 → ℝ := fun z ↦ 1 + H.indicator (1 : 𝒳 → ℝ) z
  have hg_pow2 : ∀ z : 𝒳, g z = (2 : ℝ) ^ (H.indicator (1 : 𝒳 → ℝ) z) := fun z ↦ by
    by_cases hz : z ∈ H
    · simp [g, hz]; norm_num
    · simp [g, hz]
  have hg_nn : ∀ z : 𝒳, 0 ≤ g z := fun z ↦ by rw [hg_pow2]; positivity
  have hg_le2 : ∀ z : 𝒳, g z ≤ 2 := fun z ↦ by
    by_cases hz : z ∈ H
    · simp [g, hz]; norm_num
    · simp [g, hz]
  have hg_m : Measurable g :=
    measurable_const.add (measurable_const.indicator hH)
  have hg_exp : ∫ z, g z ∂μ = 1 + p := by
    have hadd := integral_add (integrable_const (1 : ℝ))
      ((integrable_const (1 : ℝ)).indicator hH) (μ := μ)
    dsimp [g]
    rw [show (∫ z, (1 : ℝ) + H.indicator (1 : 𝒳 → ℝ) z ∂μ) =
        (∫ _, (1 : ℝ) ∂μ) + ∫ z, H.indicator (1 : 𝒳 → ℝ) z ∂μ from hadd,
      integral_const, probReal_univ, one_smul, integral_indicator_one hH]
  have hprod_exp : ∫ x : Fin n → 𝒳, (∏ i : Fin n, g (x i)) ∂P = (1 + p) ^ n := by
    dsimp [P]
    clear hnp
    induction n with
    | zero =>
      have : Unique (Fin 0 → 𝒳) := inferInstance
      rw [integral_unique]; simp
    | succ k ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝒳) 0
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ)
          (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
      have hcomp := hmp.integral_comp'
        (g := fun q : 𝒳 × (Fin k → 𝒳) ↦ g q.1 * ∏ j : Fin k, g (q.2 j))
      have hlhs_eq : (∫ x : Fin (k + 1) → 𝒳, ∏ i : Fin (k + 1), g (x i)
          ∂Measure.pi fun _ ↦ μ) =
          ∫ x : Fin (k + 1) → 𝒳, (g (e x).1 * ∏ j : Fin k, g ((e x).2 j))
            ∂Measure.pi fun _ ↦ μ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        change (∏ i : Fin (k + 1), g (x i)) = g (e x).1 * ∏ j : Fin k, g ((e x).2 j)
        rw [Fin.prod_univ_succ]; rfl
      rw [hlhs_eq, hcomp,
        integral_prod_mul (f := g) (g := fun z : Fin k → 𝒳 ↦ ∏ j : Fin k, g (z j)),
        hg_exp, ih, pow_succ']
  let E : Set (Fin n → 𝒳) :=
    {x : Fin n → 𝒳 | 2 * (n : ℝ) * p < ∑ i : Fin n, H.indicator (1 : 𝒳 → ℝ) (x i)}
  have hE_m : MeasurableSet E :=
    measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_const.indicator hH).comp (measurable_pi_apply i))
  have hmarkov : (4 : ℝ) ^ ((n : ℝ) * p) * P.real E ≤ (1 + p) ^ n := by
    have hpt : ∀ x : Fin n → 𝒳,
        (4 : ℝ) ^ ((n : ℝ) * p) * E.indicator 1 x ≤ ∏ i : Fin n, g (x i) := fun x ↦ by
      have hprod_eq : ∀ s : Finset (Fin n),
          ∏ i ∈ s, g (x i) = (2 : ℝ) ^ (∑ i ∈ s, H.indicator (1 : 𝒳 → ℝ) (x i)) := fun s ↦ by
        simp_rw [hg_pow2]
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.rpow_add two_pos, ihs]
      rw [hprod_eq Finset.univ]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one,
          show (4 : ℝ) ^ ((n : ℝ) * p) = (2 : ℝ) ^ (2 * (n : ℝ) * p) by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
            congr 1; ring]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hx.le
      · rw [Set.indicator_of_notMem hx, mul_zero]; positivity
    have hprod_bound : ∀ (s : Finset (Fin n)) (x : Fin n → 𝒳),
        ∏ i ∈ s, g (x i) ≤ (2 : ℝ) ^ s.card := fun s x ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        exact mul_le_mul (hg_le2 (x a)) ihs
          (Finset.prod_nonneg fun i _ ↦ hg_nn (x i)) zero_le_two
    have hprod_int : Integrable (fun x : Fin n → 𝒳 ↦ ∏ i : Fin n, g (x i)) P := by
      refine (integrable_const ((2 : ℝ) ^ n)).mono'
        (Finset.measurable_fun_prod _ fun i _ ↦
          hg_m.comp (measurable_pi_apply i)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      have hnn : 0 ≤ ∏ i : Fin n, g (x i) := Finset.prod_nonneg fun i _ ↦ hg_nn (x i)
      rw [Real.norm_of_nonneg hnn]
      simpa using hprod_bound Finset.univ x
    have hint_le := integral_mono (((integrable_const 1).indicator hE_m).const_mul _) hprod_int hpt
    rwa [integral_const_mul, integral_indicator_one hE_m, hprod_exp] at hint_le
  have h1p : (1 + p) ^ n ≤ Real.exp ((n : ℝ) * p) := by
    calc (1 + p) ^ n ≤ (Real.exp p) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp p]) n
      _ = Real.exp ((n : ℝ) * p) := by rw [← Real.exp_nat_mul]
  have he_lt : Real.exp 1 < 11 / 4 := by
    have hl := Real.expNegTaylorPoly_even_lt_exp_neg 4 (t := 1) one_pos
    rw [Real.expNegTaylorPoly_def] at hl
    have hl_num : (11 / 30 : ℝ) < Real.exp (-1 : ℝ) := by
      have hval : (11 / 30 : ℝ) <
          ∑ j ∈ Finset.range (2 * 4), (-1 : ℝ) ^ j / (j.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact hval.trans hl
    have hm := mul_lt_mul_of_pos_left hl_num (Real.exp_pos 1)
    have he1 : Real.exp 1 * Real.exp (-1 : ℝ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hratio_le : Real.exp ((n : ℝ) * p) / (4 : ℝ) ^ ((n : ℝ) * p) ≤ 1 / 20 := by
    have heq : Real.exp ((n : ℝ) * p) / (4 : ℝ) ^ ((n : ℝ) * p) =
        (Real.exp 1 / 4) ^ ((n : ℝ) * p) := by
      rw [Real.div_rpow (Real.exp_nonneg 1) (by norm_num), ← Real.exp_mul, one_mul]
    rw [heq]
    calc (Real.exp 1 / 4) ^ ((n : ℝ) * p)
        ≤ (Real.exp 1 / 4) ^ (8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hnp
      _ ≤ ((11 / 4 : ℝ) / 4) ^ (8 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 20 := by
          rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
  have hdiv : P.real E ≤ Real.exp ((n : ℝ) * p) / (4 : ℝ) ^ ((n : ℝ) * p) :=
    (le_div_iff₀' (by positivity)).mpr (hmarkov.trans h1p)
  exact hdiv.trans hratio_le

/-- Product-sample disintegration of `Measure.pi (fun _ : Fin n ↦ μ ⊗ₘ κ)` via the product Markov
kernel `x ↦ Measure.pi (fun i ↦ κ (x i))` composed with the coordinatewise pairing equivalence
`(Fin n → 𝒳) × (Fin n → ℝ) ≃ᵐ (Fin n → 𝒳 × ℝ)`. -/
private def piPairEquiv (𝒳 : Type*) [MeasurableSpace 𝒳] (n : ℕ) :
    ((Fin n → 𝒳) × (Fin n → ℝ)) ≃ᵐ (Fin n → 𝒳 × ℝ) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun z ↦ funext fun i ↦ Prod.eta (z i)
  measurable_toFun := Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))

private def piKernel {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] :
    (n : ℕ) → Kernel (Fin n → 𝒳) (Fin n → ℝ)
  | 0 => Kernel.const (Fin 0 → 𝒳) (Measure.pi fun i : Fin 0 ↦ κ (Fin.elim0 i))
  | k + 1 =>
      ((κ.comap (fun x : Fin (k + 1) → 𝒳 ↦ x 0) (measurable_pi_apply 0)) ×ₖ
        ((piKernel κ k).comap Fin.tail
          (Measurable.of_eval fun j ↦ measurable_pi_apply j.succ))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm

private instance instIsMarkovKernelPiKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] : ∀ n, IsMarkovKernel (piKernel κ n)
  | 0 => by unfold piKernel; infer_instance
  | k + 1 => by
      have := instIsMarkovKernelPiKernel κ k
      unfold piKernel
      exact Kernel.IsMarkovKernel.map _
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0).symm.measurable

private lemma piKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳] (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] :
    ∀ (n : ℕ) (x : Fin n → 𝒳), piKernel κ n x = Measure.pi fun i ↦ κ (x i)
  | 0, _ => by
      simp only [piKernel, Kernel.const_apply]
      congr 1; ext i; exact Fin.elim0 i
  | k + 1, x => by
      have := instIsMarkovKernelPiKernel κ k
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e (Measure.pi fun i : Fin (k + 1) ↦ κ (x i))
          ((κ (x 0)).prod (Measure.pi fun j : Fin k ↦ κ (x j.succ))) :=
        measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) ↦ κ (x i)) 0
      rw [piKernel, Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, Kernel.comap_apply,
        Kernel.comap_apply, piKernel_apply κ k (Fin.tail x)]
      change ((κ (x 0)).prod (Measure.pi fun j : Fin k ↦ κ (x j.succ))).map e.symm = _
      rw [← hmp.map_eq, Measure.map_map e.symm.measurable e.measurable]
      simp

private lemma lintegral_pi_prod {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (f : Fin n → 𝒳 → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin n → 𝒳, (∏ i : Fin n, f i (x i)) ∂(Measure.pi fun _ ↦ μ) =
        ∏ i : Fin n, ∫⁻ z, f i z ∂μ
  | 0, _, _ => by
      have : Unique (Fin 0 → 𝒳) := inferInstance
      simp [lintegral_unique]
  | k + 1, f, hf => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝒳) 0
      have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) ↦ μ)
          (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) 0
      let g_tail : (Fin k → 𝒳) → ℝ≥0∞ := fun y ↦ ∏ j : Fin k, f j.succ (y j)
      have hg_tail_m : Measurable g_tail :=
        Finset.measurable_fun_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
      have hlhs : ∫⁻ x : Fin (k + 1) → 𝒳, (∏ i : Fin (k + 1), f i (x i)) ∂(Measure.pi fun _ ↦ μ) =
          ∫⁻ x : Fin (k + 1) → 𝒳, (f 0 (e x).1 * g_tail (e x).2)
            ∂(Measure.pi fun _ ↦ μ) := by
        refine lintegral_congr fun x ↦ ?_
        rw [Fin.prod_univ_succ]; rfl
      have hcomp := hmp.lintegral_comp
        (f := fun q : 𝒳 × (Fin k → 𝒳) ↦ f 0 q.1 * g_tail q.2)
        (((hf 0).comp measurable_fst).mul (hg_tail_m.comp measurable_snd))
      have hmul := lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ : Fin k ↦ μ)
        (hf 0).aemeasurable hg_tail_m.aemeasurable
      rw [hlhs, hcomp, hmul,
        lintegral_pi_prod μ k (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
        Fin.prod_univ_succ]

private lemma map_piPairEquiv_compProd {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] (n : ℕ) :
    ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ piKernel κ n).map (piPairEquiv 𝒳 n) =
      Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ := by
  have := instIsMarkovKernelPiKernel κ n
  have hsf : ∀ _ : Fin n, SigmaFinite (μ ⊗ₘ κ) := fun _ ↦ inferInstance
  symm
  refine Measure.pi_eq (μ := fun _ : Fin n ↦ μ ⊗ₘ κ) fun s hs ↦ ?_
  rw [Measure.map_apply (piPairEquiv 𝒳 n).measurable (MeasurableSet.univ_pi hs)]
  have hmeas_pre : MeasurableSet ((piPairEquiv 𝒳 n) ⁻¹' Set.univ.pi s) :=
    (piPairEquiv 𝒳 n).measurable (MeasurableSet.univ_pi hs)
  rw [Measure.compProd_apply hmeas_pre]
  have hsec : ∀ x : Fin n → 𝒳,
      piKernel κ n x (Prod.mk x ⁻¹' ((piPairEquiv 𝒳 n) ⁻¹' Set.univ.pi s)) =
        ∏ i : Fin n, κ (x i) (Prod.mk (x i) ⁻¹' s i) := fun x ↦ by
    rw [piKernel_apply]
    have hbox : Prod.mk x ⁻¹' ((piPairEquiv 𝒳 n) ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i := by
      ext y; simp [piPairEquiv]
    rw [hbox, Measure.pi_pi]
  simp_rw [hsec]
  rw [lintegral_pi_prod μ n (fun i z ↦ κ z (Prod.mk z ⁻¹' s i))
    (fun i ↦ Kernel.measurable_kernel_prodMk_left (hs i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.compProd_apply (hs i)]

private lemma integral_pi_compProd_eq {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳)
    [IsProbabilityMeasure μ] (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] {n : ℕ}
    {ψ : (Fin n → 𝒳 × ℝ) → ℝ} (hψ_m : Measurable ψ) {B : ℝ} (hψ_bdd : ∀ z, |ψ z| ≤ B) :
    ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ) =
      ∫ x : Fin n → 𝒳,
        (∫ y : Fin n → ℝ, ψ (fun i ↦ (x i, y i)) ∂Measure.pi fun i ↦ κ (x i))
        ∂Measure.pi fun _ ↦ μ := by
  have := instIsMarkovKernelPiKernel κ n
  rw [← map_piPairEquiv_compProd μ κ n,
    integral_map (piPairEquiv 𝒳 n).measurable.aemeasurable hψ_m.aestronglyMeasurable]
  have hint : Integrable (fun p : (Fin n → 𝒳) × (Fin n → ℝ) ↦ ψ (piPairEquiv 𝒳 n p))
      ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ piKernel κ n) :=
    (integrable_const B).mono' (hψ_m.comp (piPairEquiv 𝒳 n).measurable).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simp [Real.norm_eq_abs, hψ_bdd])
  rw [Measure.integral_compProd hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [piKernel_apply]
  rfl

/-- **Randomized cell-hit Gaussian shift testing bound**: let `μ` be a probability measure on `𝒳`,
`H : Set 𝒳` a measurable cell with `8 ≤ n * μ.real H`, `v ≠ 0` a common noise variance, and
`κ₀, κ₁ : Kernel 𝒳 ℝ` Markov kernels agreeing off `H` (`∀ x ∉ H, κ₁ x = κ₀ x`) while satisfying
`κ₀ x = gaussianReal (t x) v` and `κ₁ x = gaussianReal (t x + Δ) v` on `H`, where `t : 𝒳 → ℝ` and
`Δ : ℝ` satisfies `(16 / 5) * n * μ.real H * Δ ^ 2 ≤ v * log (max e (1 / (5 * α)))`. Then for any
`α ∈ (0, 1 / 4]` and any measurable `[0, 1]`-valued test `ψ : (Fin n → 𝒳 × ℝ) → ℝ` of size at most
`α` under `(μ ⊗ₘ κ₀)^n`, its power under `(μ ⊗ₘ κ₁)^n` is at most `19 / 20`. -/
theorem integral_test_pi_compProd_gaussianReal_cell_shift_le
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {H : Set 𝒳} (hH : MeasurableSet H) {n : ℕ} (hnp : 8 ≤ (n : ℝ) * μ.real H)
    (κ₀ κ₁ : Kernel 𝒳 ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (t : 𝒳 → ℝ) {Δ α : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hα0 : 0 < α) (hα4 : α ≤ 1 / 4)
    (hoff : ∀ x ∉ H, κ₁ x = κ₀ x)
    (hH₀ : ∀ x ∈ H, κ₀ x = gaussianReal (t x) v)
    (hH₁ : ∀ x ∈ H, κ₁ x = gaussianReal (t x + Δ) v)
    (hΔ : (16 / 5 : ℝ) * (n : ℝ) * μ.real H * Δ ^ 2 ≤
      (v : ℝ) * Real.log (max (Real.exp 1) (1 / (5 * α))))
    {ψ : (Fin n → 𝒳 × ℝ) → ℝ} (hψ_m : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψ1 : ∀ z, ψ z ≤ 1)
    (hsize : ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀) ≤ α) :
    ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁) ≤ 19 / 20 := by
  classical
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hψ_bdd : ∀ z, |ψ z| ≤ 1 := fun z ↦ by
    rw [abs_of_nonneg (hψ0 z)]; exact hψ1 z
  set PX := Measure.pi fun _ : Fin n ↦ μ
  let f₀ : (Fin n → 𝒳) → ℝ :=
    fun x ↦ ∫ y : Fin n → ℝ, ψ (fun i ↦ (x i, y i)) ∂Measure.pi fun i ↦ κ₀ (x i)
  let f₁ : (Fin n → 𝒳) → ℝ :=
    fun x ↦ ∫ y : Fin n → ℝ, ψ (fun i ↦ (x i, y i)) ∂Measure.pi fun i ↦ κ₁ (x i)
  have hf_meas (κ : Kernel 𝒳 ℝ) [IsMarkovKernel κ] :
      Measurable (fun x : Fin n → 𝒳 ↦
        ∫ y : Fin n → ℝ, ψ (fun i ↦ (x i, y i)) ∂Measure.pi fun i ↦ κ (x i)) := by
    have := instIsMarkovKernelPiKernel κ n
    have heq : (fun x : Fin n → 𝒳 ↦
        ∫ y : Fin n → ℝ, ψ (fun i ↦ (x i, y i)) ∂Measure.pi fun i ↦ κ (x i)) =
        fun x ↦ ∫ y, ψ (piPairEquiv 𝒳 n (x, y)) ∂piKernel κ n x := by
      ext x; rw [piKernel_apply]; rfl
    rw [heq]
    exact StronglyMeasurable.measurable
      (StronglyMeasurable.integral_kernel_prod_right' (κ := piKernel κ n)
        (hψ_m.comp (piPairEquiv 𝒳 n).measurable).stronglyMeasurable)
  have hf₀_m : Measurable f₀ := hf_meas κ₀
  have hf₁_m : Measurable f₁ := hf_meas κ₁
  have hpair_m : ∀ x : Fin n → 𝒳, Measurable (fun y : Fin n → ℝ ↦ (fun i ↦ (x i, y i))) :=
    fun _ ↦ Measurable.of_eval fun i ↦ measurable_const.prodMk (measurable_pi_apply i)
  have hf₁_le_one : ∀ x, f₁ x ≤ 1 := fun x ↦ by
    dsimp [f₁]
    have hint : Integrable (fun y : Fin n → ℝ ↦ ψ (fun i ↦ (x i, y i)))
        (Measure.pi fun i ↦ κ₁ (x i)) :=
      (integrable_const 1).mono' (hψ_m.comp (hpair_m x)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψ1 _)
    exact (integral_mono hint (integrable_const 1) fun _ ↦ hψ1 _).trans_eq (by simp)
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun _ ↦ integral_nonneg fun _ ↦ hψ0 _
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun _ ↦ integral_nonneg fun _ ↦ hψ0 _
  let M : ℝ := max (Real.exp 1) (1 / (5 * α))
  have hM_ge_e : Real.exp 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := (Real.exp_pos 1).trans_le hM_ge_e
  let L : ℝ := Real.exp ((5 / 16 : ℝ) * Real.log M)
  have hL_pos : 0 < L := Real.exp_pos _
  have hL_mul_α : L * α ≤ 7 / 20 := by
    rcases le_total (1 / (5 * α)) (Real.exp 1) with hsmall | hlarge
    · have hM_eq : M = Real.exp 1 := max_eq_left hsmall
      have hL_le : L ≤ 7 / 5 := by
        dsimp [L]; rw [hM_eq, Real.log_exp, mul_one]
        have ht := Real.expNegTaylorPoly_even_lt_exp_neg 2 (t := 5 / 16) (by norm_num)
        rw [Real.expNegTaylorPoly_def] at ht
        have ht_num : (43 / 59 : ℝ) < Real.exp (-(5 / 16 : ℝ)) := by
          have hval : (43 / 59 : ℝ) <
              ∑ j ∈ Finset.range (2 * 2), (-(5 / 16 : ℝ)) ^ j / (j.factorial : ℝ) := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          exact hval.trans ht
        have hm := mul_lt_mul_of_pos_left ht_num (Real.exp_pos (5 / 16 : ℝ))
        have he1 : Real.exp (5 / 16 : ℝ) * Real.exp (-(5 / 16 : ℝ)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      nlinarith
    · have hM_eq : M = 1 / (5 * α) := max_eq_right hlarge
      have h5α_lt1 : 5 * α ≤ 1 := by
        have h1 : 1 < 1 / (5 * α) :=
          (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).trans_le hlarge
        have hpos5 : 0 < 5 * α := by positivity
        exact ((one_lt_div hpos5).mp h1).le
      have hL_le_inv : L * (5 * α) ≤ 1 := by
        have h5α_pos : 0 < 5 * α := by positivity
        set lg := Real.log (5 * α)
        have hlg_nonpos : lg ≤ 0 := Real.log_nonpos h5α_pos.le h5α_lt1
        have hLM : L = Real.exp (-(5 / 16 : ℝ) * lg) := by
          dsimp [L, lg]; rw [hM_eq, one_div, Real.log_inv]; ring_nf
        have hexp_5α : 5 * α = Real.exp lg := (Real.exp_log h5α_pos).symm
        rw [hLM, hexp_5α, ← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by linarith)
      linarith
  let E : Set (Fin n → 𝒳) :=
    {x : Fin n → 𝒳 | 2 * (n : ℝ) * μ.real H < ∑ i : Fin n, H.indicator (1 : 𝒳 → ℝ) (x i)}
  have hE_m : MeasurableSet E :=
    measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦
        (measurable_const.indicator hH).comp (measurable_pi_apply i))
  have hPX_E : PX.real E ≤ 1 / 20 := measureReal_sum_indicator_gt_two_mul_le μ hH hnp
  have hfiber : ∀ x ∈ Eᶜ, f₁ x ≤ 1 / 2 + L * f₀ x := fun x hxE ↦ by
    have hNx_le : ∑ i : Fin n, H.indicator (1 : 𝒳 → ℝ) (x i) ≤ 2 * (n : ℝ) * μ.real H :=
      not_lt.mp hxE
    let δx : Fin n → ℝ := fun i ↦ if x i ∈ H then Δ else 0
    let rx : Fin n → ℝ → ℝ := fun i u ↦ (δx i * (u - t (x i)) - δx i ^ 2 / 2) / (v : ℝ)
    have hrx_m : ∀ i : Fin n, Measurable (rx i) := fun i ↦ by dsimp [rx]; fun_prop
    have hwd_coord : ∀ i : Fin n,
        κ₁ (x i) = (κ₀ (x i)).withDensity (fun u ↦ ENNReal.ofReal (Real.exp (rx i u))) := fun i ↦ by
      by_cases hxi : x i ∈ H
      · rw [hH₀ (x i) hxi, hH₁ (x i) hxi,
          gaussianReal_of_var_ne_zero (t (x i)) hv,
          gaussianReal_of_var_ne_zero (t (x i) + Δ) hv,
          ← withDensity_mul (volume : Measure ℝ) (measurable_gaussianPDF (t (x i)) v)
            (g := fun u ↦ ENNReal.ofReal (Real.exp (rx i u)))
            (Real.continuous_exp.measurable.comp (hrx_m i)).ennreal_ofReal]
        refine withDensity_congr_ae (Eventually.of_forall fun u ↦ ?_)
        have hδxi : δx i = Δ := ite_eq_left hxi
        change ENNReal.ofReal (gaussianPDFReal (t (x i) + Δ) v u) =
          ENNReal.ofReal (gaussianPDFReal (t (x i)) v u) * ENNReal.ofReal (Real.exp (rx i u))
        dsimp [rx]
        rw [hδxi, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        congr 1
        rw [gaussianPDFReal, gaussianPDFReal]
        have hex : -(u - (t (x i) + Δ)) ^ 2 / (2 * (v : ℝ)) =
            -(u - t (x i)) ^ 2 / (2 * (v : ℝ)) + (Δ * (u - t (x i)) - Δ ^ 2 / 2) / (v : ℝ) := by
          field_simp [hv_pos.ne']; ring
        rw [hex, Real.exp_add]; ring
      · have hrx0 : ∀ u, rx i u = 0 := fun u ↦ by simp [rx, δx, hxi]
        simp_rw [hrx0, Real.exp_zero, ENNReal.ofReal_one]
        rw [hoff (x i) hxi]
        exact withDensity_one.symm
    have hsf : ∀ i : Fin n,
        SigmaFinite ((κ₀ (x i)).withDensity (fun u ↦ ENNReal.ofReal (Real.exp (rx i u)))) :=
      fun i ↦ by rw [← hwd_coord i]; infer_instance
    set Q₀ := Measure.pi fun i ↦ κ₀ (x i)
    set Q₁ := Measure.pi fun i ↦ κ₁ (x i)
    let R : (Fin n → ℝ) → ℝ := fun y ↦ Real.exp (∑ i, rx i (y i))
    have hR_m : Measurable R :=
      Real.continuous_exp.measurable.comp
        (Finset.measurable_fun_sum _ fun i _ ↦ (hrx_m i).comp (measurable_pi_apply i))
    have hwd_pi : Q₁ = Q₀.withDensity (fun y : Fin n → ℝ ↦ ENNReal.ofReal (R y)) := by
      have h1 := TauCeti.pi_withDensity (fun i ↦ κ₀ (x i))
        (f := fun i u ↦ ENNReal.ofReal (Real.exp (rx i u)))
        (fun i ↦ (Real.continuous_exp.measurable.comp (hrx_m i)).ennreal_ofReal)
      simp_rw [← hwd_coord] at h1
      change Measure.pi (fun i ↦ κ₁ (x i)) = _
      rw [h1]
      refine withDensity_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp [R]
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    let A : Set (Fin n → ℝ) := {y | L < R y}
    have hA_m : MeasurableSet A := measurableSet_lt measurable_const hR_m
    let gψ : (Fin n → ℝ) → ℝ := fun y ↦ ψ (fun i ↦ (x i, y i))
    have hgψ_m : Measurable gψ := hψ_m.comp (hpair_m x)
    have hgψ_int1 : Integrable gψ Q₁ :=
      (integrable_const 1).mono' hgψ_m.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψ1 _)
    have hgψ_int0 : Integrable gψ Q₀ :=
      (integrable_const 1).mono' hgψ_m.aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψ1 _)
    have hsplit1 : f₁ x = (∫ y in A, gψ y ∂Q₁) + ∫ y in Aᶜ, gψ y ∂Q₁ :=
      (integral_add_compl hA_m hgψ_int1).symm
    have hpartA : ∫ y in A, gψ y ∂Q₁ ≤ Q₁.real A := by
      rw [← integral_indicator hA_m]
      refine (integral_mono (hgψ_int1.indicator hA_m) ((integrable_const 1).indicator hA_m)
        fun y ↦ ?_).trans_eq (integral_indicator_one hA_m)
      by_cases hy : y ∈ A
      · simp only [Set.indicator_of_mem hy]
        exact hψ1 _
      · simp [hy]
    have hpartAc : ∫ y in Aᶜ, gψ y ∂Q₁ ≤ L * f₀ x := by
      rw [← integral_indicator hA_m.compl]
      have hwd_int : ∫ y, Aᶜ.indicator gψ y ∂Q₁ = ∫ y, R y * Aᶜ.indicator gψ y ∂Q₀ := by
        rw [hwd_pi, integral_withDensity_eq_integral_toReal_smul
          hR_m.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        have hR_nn : 0 ≤ R y := by dsimp [R]; positivity
        simp [ENNReal.toReal_ofReal hR_nn, smul_eq_mul]
      rw [hwd_int]
      have hR_ind_int : Integrable (fun y ↦ R y * Aᶜ.indicator gψ y) Q₀ := by
        refine (hgψ_int0.const_mul L).mono'
          (hR_m.mul (hgψ_m.indicator hA_m.compl)).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ Aᶜ
        · have hyL : R y ≤ L := not_lt.mp hy
          rw [Set.indicator_of_mem hy, Real.norm_of_nonneg
            (mul_nonneg (by dsimp [R]; positivity) (hψ0 _))]
          exact mul_le_mul_of_nonneg_right hyL (hψ0 _)
        · rw [Set.indicator_of_notMem hy, mul_zero, norm_zero]
          exact mul_nonneg hL_pos.le (hψ0 _)
      refine (integral_mono hR_ind_int (hgψ_int0.const_mul L) fun y ↦ ?_).trans_eq
        (integral_const_mul L gψ)
      by_cases hy : y ∈ Aᶜ
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (not_lt.mp hy) (hψ0 _)
      · rw [Set.indicator_of_notMem hy, mul_zero]
        exact mul_nonneg hL_pos.le (hψ0 _)
    have hQ1A_le : Q₁.real A ≤ 1 / 2 := by
      let Zx : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i, (δx i / (v : ℝ)) * (y i - (t (x i) + Δ))
      have hsum_rx : ∀ y, ∑ i, rx i (y i) =
          Zx y + ((∑ i, H.indicator (1 : 𝒳 → ℝ) (x i)) * Δ ^ 2) / (2 * (v : ℝ)) := fun y ↦ by
        have hterm : ∀ i : Fin n, rx i (y i) =
            (δx i / (v : ℝ)) * (y i - (t (x i) + Δ)) +
              (H.indicator (1 : 𝒳 → ℝ) (x i) * Δ ^ 2) / (2 * (v : ℝ)) := fun i ↦ by
          dsimp [rx]
          by_cases hxi : x i ∈ H
          · have hδxi : δx i = Δ := ite_eq_left hxi
            rw [hδxi, Set.indicator_of_mem hxi, Pi.one_apply]
            field_simp [hv_pos.ne']; ring
          · have hδxi : δx i = 0 := ite_eq_right hxi
            rw [hδxi, Set.indicator_of_notMem hxi]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
        rfl
      have hdrift_le : ((∑ i, H.indicator (1 : 𝒳 → ℝ) (x i)) * Δ ^ 2) / (2 * (v : ℝ)) ≤
          (5 / 16 : ℝ) * Real.log M := by
        rw [div_le_iff₀ (by positivity)]
        calc (∑ i, H.indicator (1 : 𝒳 → ℝ) (x i)) * Δ ^ 2
            ≤ (2 * (n : ℝ) * μ.real H) * Δ ^ 2 :=
              mul_le_mul_of_nonneg_right hNx_le (sq_nonneg Δ)
          _ = (5 / 8 : ℝ) * ((16 / 5 : ℝ) * (n : ℝ) * μ.real H * Δ ^ 2) := by ring
          _ ≤ (5 / 8 : ℝ) * ((v : ℝ) * Real.log M) :=
              mul_le_mul_of_nonneg_left hΔ (by norm_num)
          _ = (5 / 16 : ℝ) * Real.log M * (2 * (v : ℝ)) := by ring
      have hA_sub : A ⊆ {y | 0 < Zx y} := fun y hy ↦ by
        have hgt : Real.exp ((5 / 16 : ℝ) * Real.log M) < Real.exp (∑ i, rx i (y i)) := hy
        have hlt_exp := Real.exp_lt_exp.mp hgt
        rw [hsum_rx y] at hlt_exp
        change 0 < Zx y
        linarith
      let refl_coord : Fin n → ℝ → ℝ :=
        fun i u ↦ if x i ∈ H then 2 * (t (x i) + Δ) - u else u
      let refl_x : (Fin n → ℝ) → (Fin n → ℝ) := fun y i ↦ refl_coord i (y i)
      have hrefl_coord_m : ∀ i : Fin n, Measurable (refl_coord i) := fun i ↦ by
        by_cases hxi : x i ∈ H
        · have heq : refl_coord i = fun u ↦ 2 * (t (x i) + Δ) - u :=
            funext fun u ↦ ite_eq_left hxi
          rw [heq]; fun_prop
        · have heq : refl_coord i = id := funext fun u ↦ ite_eq_right hxi
          rw [heq]; exact measurable_id
      have hrefl_m : Measurable refl_x :=
        Measurable.of_eval fun i ↦ (hrefl_coord_m i).comp (measurable_pi_apply i)
      have hrefl_mp_coord : ∀ i : Fin n, MeasurePreserving (refl_coord i) (κ₁ (x i)) (κ₁ (x i)) :=
          fun i ↦ by
        by_cases hxi : x i ∈ H
        · have heq : refl_coord i = fun u ↦ 2 * (t (x i) + Δ) - u :=
            funext fun u ↦ ite_eq_left hxi
          rw [heq, hH₁ (x i) hxi]
          refine ⟨by fun_prop, ?_⟩
          have hfn : (fun u : ℝ ↦ 2 * (t (x i) + Δ) - u) =
              (fun u ↦ 2 * (t (x i) + Δ) + u) ∘ Neg.neg := by ext u; simp [sub_eq_add_neg]
          rw [hfn, ← Measure.map_map (by fun_prop) (by fun_prop),
            gaussianReal_map_neg, gaussianReal_map_const_add]
          congr 1; ring
        · have heq : refl_coord i = id := funext fun u ↦ ite_eq_right hxi
          rw [heq]
          exact MeasurePreserving.id _
      have hrefl_mp : MeasurePreserving refl_x Q₁ Q₁ := by
        refine ⟨hrefl_m, ?_⟩
        symm
        refine Measure.pi_eq fun s hs ↦ ?_
        rw [Measure.map_apply hrefl_m (MeasurableSet.univ_pi hs)]
        have hpre_box : refl_x ⁻¹' Set.univ.pi s =
            Set.univ.pi fun i ↦ refl_coord i ⁻¹' s i := by ext y; simp [refl_x]
        rw [hpre_box, Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦
          (hrefl_mp_coord i).measure_preimage (hs i).nullMeasurableSet
      have hZx_refl : ∀ y, Zx (refl_x y) = -Zx y := fun y ↦ by
        dsimp [Zx, refl_x]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x i ∈ H
        · have hδ : δx i = Δ := ite_eq_left hxi
          have hr : refl_coord i (y i) = 2 * (t (x i) + Δ) - y i := ite_eq_left hxi
          rw [hδ, hr]; ring
        · have hδ : δx i = 0 := ite_eq_right hxi
          rw [hδ]; ring
      have hZx_m : Measurable Zx :=
        Finset.measurable_fun_sum _ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).sub measurable_const)
      have hpos_m : MeasurableSet {y | 0 < Zx y} := measurableSet_lt measurable_const hZx_m
      have hneg_m : MeasurableSet {y | Zx y < 0} := measurableSet_lt hZx_m measurable_const
      have heq_prob : Q₁.real {y | Zx y < 0} = Q₁.real {y | 0 < Zx y} := by
        have hpre_eq : refl_x ⁻¹' {y | 0 < Zx y} = {y | Zx y < 0} := by
          ext y; simp [hZx_refl]
        rw [← hpre_eq, measureReal_def, hrefl_mp.measure_preimage hpos_m.nullMeasurableSet,
          ← measureReal_def]
      have hdisj : Disjoint {y | 0 < Zx y} {y | Zx y < 0} :=
        Set.disjoint_left.mpr fun y h1 h2 ↦ by
          have h1' : 0 < Zx y := h1
          have h2' : Zx y < 0 := h2
          linarith
      have hsum_le1 : Q₁.real {y | 0 < Zx y} + Q₁.real {y | Zx y < 0} ≤ 1 := by
        rw [← measureReal_union hdisj hneg_m]
        exact (measureReal_mono (Set.subset_univ _) (measure_ne_top Q₁ _)).trans_eq probReal_univ
      have hpos_le : Q₁.real {y | 0 < Zx y} ≤ 1 / 2 := by linarith
      exact (measureReal_mono hA_sub (measure_ne_top Q₁ _)).trans hpos_le
    linarith
  rw [integral_pi_compProd_eq μ κ₁ hψ_m hψ_bdd]
  change ∫ x, f₁ x ∂PX ≤ 19 / 20
  have hf₀_int : Integrable f₀ PX :=
    (integrable_const 1).mono' hf₀_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hf₀_nn x)]
        have hint : Integrable (fun y : Fin n → ℝ ↦ ψ (fun i ↦ (x i, y i)))
            (Measure.pi fun i ↦ κ₀ (x i)) :=
          (integrable_const 1).mono' (hψ_m.comp (hpair_m x)).aestronglyMeasurable
            (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (hψ0 _)]; exact hψ1 _)
        exact (integral_mono hint (integrable_const 1) fun _ ↦ hψ1 _).trans_eq (by simp))
  have hf₁_int : Integrable f₁ PX :=
    (integrable_const 1).mono' hf₁_m.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hf₁_nn x)]; exact hf₁_le_one x)
  have hf₀_exp : ∫ x, f₀ x ∂PX ≤ α := by
    rwa [← integral_pi_compProd_eq μ κ₀ hψ_m hψ_bdd]
  let gE : (Fin n → 𝒳) → ℝ := E.indicator (1 : (Fin n → 𝒳) → ℝ)
  let gH : (Fin n → 𝒳) → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let gL : (Fin n → 𝒳) → ℝ := fun x ↦ L * f₀ x
  have hgE_int : Integrable gE PX := (integrable_const (1 : ℝ)).indicator hE_m
  have hgH_int : Integrable gH PX := integrable_const (1 / 2 : ℝ)
  have hgL_int : Integrable gL PX := hf₀_int.const_mul L
  have hpt_all : ∀ x, f₁ x ≤ ((gE + gH) + gL) x := fun x ↦ by
    dsimp [gE, gH, gL]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have h1 := hf₁_le_one x
      have h2 := mul_nonneg hL_pos.le (hf₀_nn x)
      linarith
    · rw [Set.indicator_of_notMem hx, zero_add]
      exact hfiber x hx
  have hint_le := integral_mono hf₁_int ((hgE_int.add hgH_int).add hgL_int) hpt_all
  have h1 : ∫ x, ((gE + gH) + gL) x ∂PX = ∫ x, (gE + gH) x ∂PX + ∫ x, gL x ∂PX :=
    integral_add (hgE_int.add hgH_int) hgL_int
  have h2 : ∫ x, (gE + gH) x ∂PX = ∫ x, gE x ∂PX + ∫ x, gH x ∂PX :=
    integral_add hgE_int hgH_int
  rw [h1, h2] at hint_le
  have hE_val : ∫ x, gE x ∂PX = PX.real E := integral_indicator_one hE_m
  have hH_val : ∫ x, gH x ∂PX = 1 / 2 := by
    dsimp [gH]; rw [integral_const, probReal_univ, one_smul]
  have hL_val : ∫ x, gL x ∂PX = L * ∫ x, f₀ x ∂PX := integral_const_mul L f₀
  rw [hE_val, hH_val, hL_val] at hint_le
  have hLf₀ : L * ∫ x, f₀ x ∂PX ≤ L * α := mul_le_mul_of_nonneg_left hf₀_exp hL_pos.le
  linarith

end CellShiftTesting

end InformationTheory


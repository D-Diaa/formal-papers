module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Arctangent Resolvent Integrals, Double-Exponential Towers, and Shifted Even-Harmonic Blocks

Reusable real and complex analytical estimates for arctangent resolvent integrals, dyadic shell
bounds, double-exponential tower scales, shifted even-harmonic block extraction, quadratic
trigonometric Taylor bounds, and Riemann--Lebesgue sine decay.

## Main declarations

* `Real.hasDerivAt_arctan_div`, `Real.hasDerivAt_mul_arctan_div`,
  `Real.hasDerivAt_inv_mul_arctan_div`, `Real.intervalIntegral_sq_div_sq_add_sq`,
  `Real.integrableOn_Ico_sq_div_sq_add_sq`, `Real.setIntegral_Ico_sq_div_sq_add_sq`,
  `Real.setIntegral_Ioc_sq_div_sq_add_sq`, `Real.integrableOn_Ioi_one_div_sq_add_sq`,
  `Real.setIntegral_Ioi_one_div_sq_add_sq`, `Real.setIntegral_Ioi_zero_one_div_sq_add_sq`,
  `Real.setIntegral_Ioi_zero_div_sq_add_sq`: derivatives and finite/improper resolvent integrals.
* `Real.arctan_sub_arctan_le_sub_of_le`, `Real.pi_div_two_sub_arctan_le_inv`,
  `Real.pi_div_two_sub_arctan_le_one_div`, `Real.arctan_sub_arctan_nonneg`,
  `Real.arctan_sub_arctan_le_of_nonneg`, `Real.arctan_sub_arctan_le_pi_div_two`,
  `Real.arctan_one_sub_arctan_one_half_pos`,
  `Real.arctan_two_sub_arctan_one_eq_arctan_one_sub_arctan_inv_two`,
  `Real.arctan_one_sub_arctan_one_half_le_arctan_two_sub_arctan_one`,
  `Real.arctan_div_sub_arctan_max_ge_arctan_two_sub_arctan_one`,
  `Real.arctan_div_sub_arctan_max_ge_arctan_one_sub_arctan_one_half_of_half_le`,
  `Real.arctan_div_sub_arctan_max_ge_arctan_one_sub_arctan_one_half`: arctangent difference and
  dyadic shell lower bounds.
* `Real.doubleExpTower`, `Real.doubleExpTower_def`, `Real.doubleExpTower_apply`,
  `Real.doubleExpTower_zero`, `Real.doubleExpTower_pos`, `Real.one_lt_doubleExpTower`,
  `Real.self_le_doubleExpTower`, `Real.log_doubleExpTower`, `Real.log_doubleExpTower_pos`,
  `Real.log_log_doubleExpTower`, `Real.doubleExpTower_add`, `Real.doubleExpTower_add_one`,
  `Real.log_doubleExpTower_add`, `Real.log_doubleExpTower_add_one`,
  `Real.strictMono_doubleExpTower`, `Real.doubleExpTower_lt_doubleExpTower_iff`,
  `Real.doubleExpTower_le_doubleExpTower_iff`, `Real.tendsto_doubleExpTower_atTop`,
  `Real.doubleExpTowerInv`, `Real.doubleExpTowerInv_def`, `Real.doubleExpTowerInv_apply`,
  `Real.doubleExpTower_doubleExpTowerInv`, `Real.doubleExpTowerInv_doubleExpTower`,
  `Real.doubleExpTowerInv_add_one_lt_of_rpow_lt`, `Real.doubleExpTower_two_one`,
  `Real.doubleExpTowerInv_two_four`: double-exponential tower and two-sided inverse.
* `Real.setIntegral_Ico_one_div_mul_log`, `Real.setIntegral_Ico_doubleExpTower_one_div_mul_log`,
  `Real.add_nat_le_of_add_one_le`, `Real.one_div_log_doubleExpTower_add_half_le_geom`,
  `Real.summable_one_div_log_doubleExpTower_add_half`,
  `Real.tsum_one_div_log_doubleExpTower_add_half_le`,
  `Real.sum_one_div_log_doubleExpTower_add_half_le`,
  `Real.doubleExpTower_add_three_fourths_div_le_rpow`,
  `Real.div_doubleExpTower_add_half_le_rpow`, `Real.exp_one_lt_four`,
  `Real.log_mul_rpow_log_log_le_rpow`, `Real.exists_pos_log_mul_rpow_log_log_le_rpow`,
  `Real.add_one_mul_log_doubleExpTower_sub_le`,
  `Real.integrableOn_Ioi_one_div_mul_log_mul_rpow_log_log`,
  `Real.integrableOn_Ici_one_div_abs_mul_log_mul_rpow_log_log`,
  `Real.integrableOn_one_div_abs_mul_log_mul_rpow_log_log`: shell integrals, tower ratio bounds,
  iterated-logarithm domination, and 1D tail integrability.
* `Real.evenHarmonicPartialSum`, `Real.evenHarmonicPartialSum_def`,
  `Real.evenHarmonicPartialSum_apply`, `Real.evenHarmonicPartialSum_zero`,
  `Real.evenHarmonicPartialSum_succ`, `Real.evenHarmonicPartialSum_eq_sum_range`,
  `Real.evenHarmonicPartialSum_succ_le`, `Real.not_summable_one_div_add_two_mul_succ`,
  `Real.tendsto_evenHarmonicPartialSum_atTop`, `Real.exists_one_le_evenHarmonicPartialSum`,
  `Real.evenHarmonicBlockLen`, `Real.evenHarmonicBlockLen_def`,
  `Real.one_le_evenHarmonicBlockLen`, `Real.one_le_sum_Icc_evenHarmonicBlockLen`,
  `Real.sum_Icc_evenHarmonicBlockLen_le_two`, `Real.exists_even_harmonic_block_sum_mem_Icc`,
  `Real.evenHarmonicPartialSum_zero_one`, `Real.one_lt_evenHarmonicBlockLen_zero`: shifted
  even-harmonic partial sums and `[1, 2]`-block extraction.
* `Real.sq_div_four_le_one_sub_cos`, `Real.one_sub_cos_add_abs_sin_le_sq_div_two_add_abs`,
  `Complex.norm_one_sub_exp_I_mul_ofReal_le_min`,
  `Complex.norm_one_sub_exp_I_mul_ofReal_le_sq_div_two_add_abs`,
  `Real.tendsto_integral_sin_mul_cocompact`, `Real.exists_pos_abs_integral_sin_mul_le_one`:
  trigonometric Taylor bounds and Riemann--Lebesgue sine decay.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped FourierTransform

namespace Real

/-! ### Finite and improper arctangent resolvent integrals -/

section ArctanResolventIntegrals

/-- For `r ≠ 0`, the derivative of `t ↦ arctan (t / r)` at `η` is `r / (η ^ 2 + r ^ 2)`. -/
theorem hasDerivAt_arctan_div {r : ℝ} (hr : r ≠ 0) (η : ℝ) :
    HasDerivAt (fun t ↦ arctan (t / r)) (r / (η ^ 2 + r ^ 2)) η := by
  have hden : 0 < η ^ 2 + r ^ 2 := by positivity
  have hd : HasDerivAt (arctan ∘ fun t ↦ t / r) (1 / (1 + (η / r) ^ 2) * (1 / r)) η :=
    (hasDerivAt_arctan (η / r)).comp η ((hasDerivAt_id' η).div_const r)
  change HasDerivAt (arctan ∘ fun t ↦ t / r) _ η
  convert hd using 1
  field_simp [hr, hden.ne']
  ring

/-- For `r ≠ 0`, the derivative of `t ↦ r * arctan (t / r)` at `η` is `r ^ 2 / (η ^ 2 + r ^ 2)`. -/
theorem hasDerivAt_mul_arctan_div {r : ℝ} (hr : r ≠ 0) (η : ℝ) :
    HasDerivAt (fun t ↦ r * arctan (t / r)) (r ^ 2 / (η ^ 2 + r ^ 2)) η := by
  convert (hasDerivAt_arctan_div hr η).const_mul r using 1
  ring

/-- For `r ≠ 0`, the derivative of `t ↦ r⁻¹ * arctan (t / r)` at `η` is `1 / (η ^ 2 + r ^ 2)`. -/
theorem hasDerivAt_inv_mul_arctan_div {r : ℝ} (hr : r ≠ 0) (η : ℝ) :
    HasDerivAt (fun t ↦ r⁻¹ * arctan (t / r)) (1 / (η ^ 2 + r ^ 2)) η := by
  convert (hasDerivAt_arctan_div hr η).const_mul r⁻¹ using 1
  field_simp [hr]

private lemma continuous_sq_div_sq_add_sq {r : ℝ} (hr : r ≠ 0) :
    Continuous (fun η : ℝ ↦ r ^ 2 / (η ^ 2 + r ^ 2)) :=
  continuous_const.div ((continuous_pow 2).add continuous_const) fun η ↦ by positivity

/-- For `r ≠ 0`, `∫ η in a..b, r ^ 2 / (η ^ 2 + r ^ 2) = r * (arctan (b / r) - arctan (a / r))`. -/
theorem intervalIntegral_sq_div_sq_add_sq {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    ∫ η in a..b, r ^ 2 / (η ^ 2 + r ^ 2) = r * (arctan (b / r) - arctan (a / r)) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun η _ ↦ hasDerivAt_mul_arctan_div hr η)
    ((continuous_sq_div_sq_add_sq hr).intervalIntegrable a b)]
  ring

/-- For `r ≠ 0`, `η ↦ r ^ 2 / (η ^ 2 + r ^ 2)` is Lebesgue integrable on `Set.Ico a b`. -/
theorem integrableOn_Ico_sq_div_sq_add_sq {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    IntegrableOn (fun η ↦ r ^ 2 / (η ^ 2 + r ^ 2)) (Ico a b) volume :=
  ((continuous_sq_div_sq_add_sq hr).integrableOn_Icc (a := a) (b := b)).mono_set Ico_subset_Icc_self

/-- For `r ≠ 0` and `a ≤ b`, the integral of `r ^ 2 / (η ^ 2 + r ^ 2)` over `Set.Ico a b` equals
`r * (arctan (b / r) - arctan (a / r))`. -/
theorem setIntegral_Ico_sq_div_sq_add_sq {r a b : ℝ} (hr : r ≠ 0) (hab : a ≤ b) :
    ∫ η in Ico a b, r ^ 2 / (η ^ 2 + r ^ 2) = r * (arctan (b / r) - arctan (a / r)) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral_sq_div_sq_add_sq hr]

/-- For `r ≠ 0` and `a ≤ b`, the integral of `r ^ 2 / (η ^ 2 + r ^ 2)` over `Set.Ioc a b` equals
`r * (arctan (b / r) - arctan (a / r))`. -/
theorem setIntegral_Ioc_sq_div_sq_add_sq {r a b : ℝ} (hr : r ≠ 0) (hab : a ≤ b) :
    ∫ η in Ioc a b, r ^ 2 / (η ^ 2 + r ^ 2) = r * (arctan (b / r) - arctan (a / r)) := by
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral_sq_div_sq_add_sq hr]

private lemma tendsto_inv_mul_arctan_div_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun η ↦ r⁻¹ * arctan (η / r)) atTop (𝓝 (π / 2 / r)) := by
  have h1 : Tendsto (fun η : ℝ ↦ arctan (η / r)) atTop (𝓝 (π / 2)) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const hr)
  simpa [div_eq_inv_mul, mul_comm] using h1.const_mul r⁻¹

/-- For `0 < r`, `η ↦ 1 / (η ^ 2 + r ^ 2)` is Lebesgue integrable on `Set.Ioi a`. -/
theorem integrableOn_Ioi_one_div_sq_add_sq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (fun η ↦ 1 / (η ^ 2 + r ^ 2)) (Ioi a) volume :=
  integrableOn_Ioi_deriv_of_nonneg' (fun η _ ↦ hasDerivAt_inv_mul_arctan_div hr.ne' η)
    (fun η _ ↦ by positivity) (tendsto_inv_mul_arctan_div_atTop hr)

/-- For `0 < r`, `∫ η in Ioi a, 1 / (η ^ 2 + r ^ 2) = (π / 2 - arctan (a / r)) / r`. -/
theorem setIntegral_Ioi_one_div_sq_add_sq {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ η in Ioi a, 1 / (η ^ 2 + r ^ 2) = (π / 2 - arctan (a / r)) / r := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun η _ ↦ hasDerivAt_inv_mul_arctan_div hr.ne' η)
    (integrableOn_Ioi_one_div_sq_add_sq hr a) (tendsto_inv_mul_arctan_div_atTop hr)]
  ring

/-- For `0 < r`, `∫ η in Ioi 0, 1 / (η ^ 2 + r ^ 2) = π / (2 * r)`. -/
theorem setIntegral_Ioi_zero_one_div_sq_add_sq {r : ℝ} (hr : 0 < r) :
    ∫ η in Ioi 0, 1 / (η ^ 2 + r ^ 2) = π / (2 * r) := by
  rw [setIntegral_Ioi_one_div_sq_add_sq hr 0]; simp [div_div]

/-- For `0 < r`, `∫ η in Ioi 0, r / (η ^ 2 + r ^ 2) = π / 2`. -/
theorem setIntegral_Ioi_zero_div_sq_add_sq {r : ℝ} (hr : 0 < r) :
    ∫ η in Ioi 0, r / (η ^ 2 + r ^ 2) = π / 2 := by
  have hcongr : (fun η : ℝ ↦ r / (η ^ 2 + r ^ 2)) = fun η ↦ r * (1 / (η ^ 2 + r ^ 2)) := by
    ext η; ring
  rw [hcongr, integral_const_mul, setIntegral_Ioi_zero_one_div_sq_add_sq hr]
  field_simp [hr.ne']

end ArctanResolventIntegrals

/-! ### Arctangent difference bounds and dyadic shell lower bounds -/

section ArctanShellBounds

/-- For `x ≤ y`, `arctan y - arctan x ≤ y - x`. -/
theorem arctan_sub_arctan_le_sub_of_le {x y : ℝ} (hxy : x ≤ y) :
    arctan y - arctan x ≤ y - x := by
  have hmono : Monotone (fun t : ℝ ↦ t - arctan t) := by
    refine monotone_of_deriv_nonneg (differentiable_id.sub differentiable_arctan) fun t ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ s - arctan s) (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (hasDerivAt_arctan t)
    rw [hd.deriv, sub_nonneg]
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  linarith [hmono hxy]

/-- For `0 < x`, `π / 2 - arctan x ≤ x⁻¹`. -/
theorem pi_div_two_sub_arctan_le_inv {x : ℝ} (hx : 0 < x) : π / 2 - arctan x ≤ x⁻¹ := by
  rw [← arctan_inv_of_pos hx]; exact arctan_le_self (inv_nonneg.mpr hx.le)

/-- For `0 < x`, `π / 2 - arctan x ≤ 1 / x`. -/
theorem pi_div_two_sub_arctan_le_one_div {x : ℝ} (hx : 0 < x) : π / 2 - arctan x ≤ 1 / x := by
  simpa [one_div] using pi_div_two_sub_arctan_le_inv hx

/-- For `x ≤ y`, `0 ≤ arctan y - arctan x`. -/
theorem arctan_sub_arctan_nonneg {x y : ℝ} (hxy : x ≤ y) : 0 ≤ arctan y - arctan x :=
  sub_nonneg.mpr (arctan_mono hxy)

/-- For `0 ≤ x` and `0 ≤ y`, `arctan y - arctan x ≤ y`. -/
theorem arctan_sub_arctan_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    arctan y - arctan x ≤ y := by
  linarith [arctan_le_self hy, arctan_nonneg.mpr hx]

/-- For `0 ≤ x` and any `y : ℝ`, `arctan y - arctan x ≤ π / 2`. -/
theorem arctan_sub_arctan_le_pi_div_two {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    arctan y - arctan x ≤ π / 2 := by
  linarith [arctan_lt_pi_div_two y, arctan_nonneg.mpr hx]

/-- The dyadic shell constant `arctan 1 - arctan (1 / 2)` is strictly positive. -/
theorem arctan_one_sub_arctan_one_half_pos : 0 < arctan 1 - arctan (1 / 2) :=
  sub_pos.mpr (arctan_strictMono (by norm_num))

/-- Exact reflection symmetry `arctan 2 - arctan 1 = arctan 1 - arctan 2⁻¹`. -/
theorem arctan_two_sub_arctan_one_eq_arctan_one_sub_arctan_inv_two :
    arctan 2 - arctan 1 = arctan 1 - arctan (2⁻¹ : ℝ) := by
  rw [arctan_inv_of_pos (by norm_num : (0 : ℝ) < 2), arctan_one]; ring

/-- Comparison `arctan 1 - arctan (1 / 2) ≤ arctan 2 - arctan 1`. -/
theorem arctan_one_sub_arctan_one_half_le_arctan_two_sub_arctan_one :
    arctan 1 - arctan (1 / 2) ≤ arctan 2 - arctan 1 := by
  rw [arctan_two_sub_arctan_one_eq_arctan_one_sub_arctan_inv_two, one_div]

/-- Lower-half dyadic shell bound for `0 < B`, `M₁ ≤ B ≤ M₂ / 2`, and `α ≤ 1`. -/
theorem arctan_div_sub_arctan_max_ge_arctan_two_sub_arctan_one {M₁ M₂ B α : ℝ}
    (hB : 0 < B) (hM₁B : M₁ ≤ B) (hBM₂ : B ≤ M₂ / 2) (hα : α ≤ 1) :
    arctan 2 - arctan 1 ≤ arctan (M₂ / B) - arctan (max (M₁ / B) α) := by
  have h1 : (2 : ℝ) ≤ M₂ / B := (le_div_iff₀ hB).mpr (by linarith)
  have h2 : max (M₁ / B) α ≤ 1 := max_le ((div_le_one hB).mpr hM₁B) hα
  linarith [arctan_mono h1, arctan_mono h2]

/-- Upper-half dyadic shell bound for `0 < B`, `4 * M₁ ≤ M₂`, `M₂ / 2 ≤ B ≤ M₂`, `α ≤ 1 / 2`. -/
theorem arctan_div_sub_arctan_max_ge_arctan_one_sub_arctan_one_half_of_half_le {M₁ M₂ B α : ℝ}
    (hB : 0 < B) (h4 : 4 * M₁ ≤ M₂) (hhalf : M₂ / 2 ≤ B) (hBM₂ : B ≤ M₂) (hα : α ≤ 1 / 2) :
    arctan 1 - arctan (1 / 2) ≤ arctan (M₂ / B) - arctan (max (M₁ / B) α) := by
  have h1 : (1 : ℝ) ≤ M₂ / B := (one_le_div hB).mpr hBM₂
  have h2 : max (M₁ / B) α ≤ 1 / 2 :=
    max_le ((div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)) hα
  linarith [arctan_mono h1, arctan_mono h2]

/-- Combined dyadic shell bound for `0 < M₁`, `4 * M₁ ≤ M₂`, `M₁ ≤ B ≤ M₂`, `α ≤ 1 / 2`. -/
theorem arctan_div_sub_arctan_max_ge_arctan_one_sub_arctan_one_half {M₁ M₂ B α : ℝ}
    (hM₁ : 0 < M₁) (h4 : 4 * M₁ ≤ M₂) (hM₁B : M₁ ≤ B) (hBM₂ : B ≤ M₂) (hα : α ≤ 1 / 2) :
    arctan 1 - arctan (1 / 2) ≤ arctan (M₂ / B) - arctan (max (M₁ / B) α) := by
  have hB : 0 < B := hM₁.trans_le hM₁B
  rcases le_total B (M₂ / 2) with hle | hge
  · exact arctan_one_sub_arctan_one_half_le_arctan_two_sub_arctan_one.trans
      (arctan_div_sub_arctan_max_ge_arctan_two_sub_arctan_one hB hM₁B hle (by linarith))
  · exact arctan_div_sub_arctan_max_ge_arctan_one_sub_arctan_one_half_of_half_le
      hB h4 hge hBM₂ hα

end ArctanShellBounds

/-! ### Double-exponential tower and its inverse -/

section DoubleExpTower

/-- The double-exponential tower `doubleExpTower ς x = ς ^ (ς ^ x)`. -/
noncomputable def doubleExpTower (ς x : ℝ) : ℝ := ς ^ (ς ^ x)

theorem doubleExpTower_def (ς : ℝ) : doubleExpTower ς = fun x ↦ ς ^ (ς ^ x) := rfl

theorem doubleExpTower_apply (ς x : ℝ) : doubleExpTower ς x = ς ^ (ς ^ x) := rfl

@[simp, grind =]
theorem doubleExpTower_zero (ς : ℝ) : doubleExpTower ς 0 = ς := by
  simp [doubleExpTower]

/-- Positivity of `doubleExpTower ς x` for `0 < ς`. -/
theorem doubleExpTower_pos {ς : ℝ} (hς : 0 < ς) (x : ℝ) : 0 < doubleExpTower ς x :=
  rpow_pos_of_pos hς _

/-- For `1 < ς`, `1 < doubleExpTower ς x`. -/
theorem one_lt_doubleExpTower {ς : ℝ} (hς : 1 < ς) (x : ℝ) : 1 < doubleExpTower ς x :=
  one_lt_rpow hς (rpow_pos_of_pos (zero_lt_one.trans hς) x)

/-- For `1 < ς` and `0 ≤ x`, `ς ≤ doubleExpTower ς x`. -/
theorem self_le_doubleExpTower {ς x : ℝ} (hς : 1 < ς) (hx : 0 ≤ x) :
    ς ≤ doubleExpTower ς x := by
  simpa [doubleExpTower] using rpow_le_rpow_of_exponent_le hς.le (one_le_rpow hς.le hx)

/-- Logarithm of the double-exponential tower: `log (doubleExpTower ς x) = ς ^ x * log ς`. -/
theorem log_doubleExpTower {ς : ℝ} (hς : 0 < ς) (x : ℝ) :
    log (doubleExpTower ς x) = ς ^ x * log ς := by
  rw [doubleExpTower_apply, log_rpow hς]

/-- Positivity of `log (doubleExpTower ς x)` for `1 < ς`. -/
theorem log_doubleExpTower_pos {ς : ℝ} (hς : 1 < ς) (x : ℝ) :
    0 < log (doubleExpTower ς x) := by
  rw [log_doubleExpTower (zero_lt_one.trans hς) x]
  exact mul_pos (rpow_pos_of_pos (zero_lt_one.trans hς) x) (log_pos hς)

/-- Iterated logarithm: `log (log (doubleExpTower ς x)) = x * log ς + log (log ς)`. -/
theorem log_log_doubleExpTower {ς : ℝ} (hς : 1 < ς) (x : ℝ) :
    log (log (doubleExpTower ς x)) = x * log ς + log (log ς) := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  rw [log_doubleExpTower hς₀ x, log_mul (rpow_pos_of_pos hς₀ x).ne' (log_pos hς).ne',
    log_rpow hς₀]

/-- Additive shift: `doubleExpTower ς (x + y) = (doubleExpTower ς x) ^ (ς ^ y)`. -/
theorem doubleExpTower_add {ς : ℝ} (hς : 0 < ς) (x y : ℝ) :
    doubleExpTower ς (x + y) = (doubleExpTower ς x) ^ (ς ^ y) := by
  rw [doubleExpTower_apply, doubleExpTower_apply, rpow_add hς, rpow_mul hς.le]

/-- Unit shift: `doubleExpTower ς (x + 1) = (doubleExpTower ς x) ^ ς`. -/
theorem doubleExpTower_add_one {ς : ℝ} (hς : 0 < ς) (x : ℝ) :
    doubleExpTower ς (x + 1) = (doubleExpTower ς x) ^ ς := by
  simpa using doubleExpTower_add hς x 1

/-- Additive shift of the logarithm of `doubleExpTower`. -/
theorem log_doubleExpTower_add {ς : ℝ} (hς : 0 < ς) (x y : ℝ) :
    log (doubleExpTower ς (x + y)) = ς ^ y * log (doubleExpTower ς x) := by
  rw [doubleExpTower_add hς x y, log_rpow (doubleExpTower_pos hς x)]

/-- Unit shift of the logarithm of `doubleExpTower`. -/
theorem log_doubleExpTower_add_one {ς : ℝ} (hς : 0 < ς) (x : ℝ) :
    log (doubleExpTower ς (x + 1)) = ς * log (doubleExpTower ς x) := by
  simpa using log_doubleExpTower_add hς x 1

/-- For `1 < ς`, `doubleExpTower ς` is strictly increasing on `ℝ`. -/
theorem strictMono_doubleExpTower {ς : ℝ} (hς : 1 < ς) : StrictMono (doubleExpTower ς) :=
  fun _ _ hxy ↦ rpow_lt_rpow_of_exponent_lt hς (rpow_lt_rpow_of_exponent_lt hς hxy)

@[simp]
theorem doubleExpTower_lt_doubleExpTower_iff {ς x y : ℝ} (hς : 1 < ς) :
    doubleExpTower ς x < doubleExpTower ς y ↔ x < y :=
  (strictMono_doubleExpTower hς).lt_iff_lt

@[simp]
theorem doubleExpTower_le_doubleExpTower_iff {ς x y : ℝ} (hς : 1 < ς) :
    doubleExpTower ς x ≤ doubleExpTower ς y ↔ x ≤ y :=
  (strictMono_doubleExpTower hς).le_iff_le

/-- For `1 < ς`, `doubleExpTower ς x → +∞` as `x → +∞`. -/
theorem tendsto_doubleExpTower_atTop {ς : ℝ} (hς : 1 < ς) :
    Tendsto (doubleExpTower ς) atTop atTop :=
  (tendsto_rpow_atTop_of_base_gt_one ς hς).comp (tendsto_rpow_atTop_of_base_gt_one ς hς)

/-- Inverse of the double-exponential tower:
`doubleExpTowerInv ς y = log (log y / log ς) / log ς`. -/
noncomputable def doubleExpTowerInv (ς y : ℝ) : ℝ := log (log y / log ς) / log ς

theorem doubleExpTowerInv_def (ς : ℝ) :
    doubleExpTowerInv ς = fun y ↦ log (log y / log ς) / log ς := rfl

theorem doubleExpTowerInv_apply (ς y : ℝ) :
    doubleExpTowerInv ς y = log (log y / log ς) / log ς := rfl

@[simp]
theorem doubleExpTower_doubleExpTowerInv {ς y : ℝ} (hς : 1 < ς) (hy : 1 < y) :
    doubleExpTower ς (doubleExpTowerInv ς y) = y := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hlogς : 0 < log ς := log_pos hς
  have hinner : ς ^ doubleExpTowerInv ς y = log y / log ς := by
    rw [doubleExpTowerInv_apply, rpow_def_of_pos hς₀, mul_div_cancel₀ _ hlogς.ne',
      exp_log (div_pos (log_pos hy) hlogς)]
  rw [doubleExpTower_apply, hinner, rpow_def_of_pos hς₀, mul_div_cancel₀ _ hlogς.ne',
    exp_log (zero_lt_one.trans hy)]

@[simp]
theorem doubleExpTowerInv_doubleExpTower {ς : ℝ} (hς : 1 < ς) (x : ℝ) :
    doubleExpTowerInv ς (doubleExpTower ς x) = x := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hlogς : 0 < log ς := log_pos hς
  rw [doubleExpTowerInv_apply, log_doubleExpTower hς₀ x, mul_div_cancel_right₀ _ hlogς.ne',
    log_rpow hς₀, mul_div_cancel_right₀ _ hlogς.ne']

/-- Power-gap separation: if `1 < ς`, `1 < y₁`, and `y₁ ^ ς < y₂`, then
`doubleExpTowerInv ς y₁ + 1 < doubleExpTowerInv ς y₂`. -/
theorem doubleExpTowerInv_add_one_lt_of_rpow_lt {ς y₁ y₂ : ℝ} (hς : 1 < ς) (hy₁ : 1 < y₁)
    (h : y₁ ^ ς < y₂) : doubleExpTowerInv ς y₁ + 1 < doubleExpTowerInv ς y₂ := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hy₂ : 1 < y₂ := (one_lt_rpow hy₁ hς₀).trans h
  rw [← doubleExpTower_lt_doubleExpTower_iff hς, doubleExpTower_add_one hς₀,
    doubleExpTower_doubleExpTowerInv hς hy₁, doubleExpTower_doubleExpTowerInv hς hy₂]
  exact h

/-- Concrete evaluation witness: `doubleExpTower 2 1 = 4`. -/
theorem doubleExpTower_two_one : doubleExpTower 2 1 = 4 := by
  rw [doubleExpTower_apply, rpow_one]; norm_num

/-- Concrete inverse witness: `doubleExpTowerInv 2 4 = 1`. -/
theorem doubleExpTowerInv_two_four : doubleExpTowerInv 2 4 = 1 := by
  rw [← doubleExpTower_two_one]; exact doubleExpTowerInv_doubleExpTower (by norm_num) 1

end DoubleExpTower

/-! ### Logarithmic shell integrals, separated tower bounds, and iterated-log domination -/

section DoubleExpTowerShells

/-- For `1 < a ≤ b`, `∫ x in Ico a b, 1 / (x * log x) = log (log b) - log (log a)`. -/
theorem setIntegral_Ico_one_div_mul_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ x in Ico a b, 1 / (x * log x) = log (log b) - log (log a) := by
  have hmem : ∀ x ∈ uIcc a b, 1 < x := fun x hx ↦ by
    rw [uIcc_of_le hab] at hx; exact ha.trans_le hx.1
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ log (log t)) (1 / (x * log x)) x := fun x hx ↦ by
    have hx1 : 1 < x := hmem x hx
    convert ((hasDerivAt_id' x).log (zero_lt_one.trans hx1).ne').log (log_pos hx1).ne' using 1
    rw [div_div]
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (x * log x)) (uIcc a b) :=
    continuousOn_const.div
      (continuousOn_id.mul (continuousOn_log.mono fun x hx ↦ (zero_lt_one.trans (hmem x hx)).ne'))
      fun x hx ↦ mul_ne_zero (zero_lt_one.trans (hmem x hx)).ne' (log_pos (hmem x hx)).ne'
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

/-- For `1 < ς` and `a ≤ b`,
`∫ x in Ico (doubleExpTower ς a) (doubleExpTower ς b), 1 / (x * log x) = (b - a) * log ς`. -/
theorem setIntegral_Ico_doubleExpTower_one_div_mul_log {ς a b : ℝ} (hς : 1 < ς) (hab : a ≤ b) :
    ∫ x in Ico (doubleExpTower ς a) (doubleExpTower ς b), 1 / (x * log x) =
      (b - a) * log ς := by
  rw [setIntegral_Ico_one_div_mul_log (one_lt_doubleExpTower hς a)
    ((doubleExpTower_le_doubleExpTower_iff hς).mpr hab),
    log_log_doubleExpTower hς b, log_log_doubleExpTower hς a]
  ring

/-- Any sequence with unit gaps `x k + 1 ≤ x (k + 1)` satisfies `x 0 + k ≤ x k`. -/
theorem add_nat_le_of_add_one_le {x : ℕ → ℝ} (hx : ∀ k, x k + 1 ≤ x (k + 1)) (k : ℕ) :
    x 0 + (k : ℝ) ≤ x k := by
  induction k with
  | zero => simp
  | succ k ih => push_cast; linarith [hx k]

/-- Geometric domination of reciprocal tower logarithms under unit-separated exponents. -/
theorem one_div_log_doubleExpTower_add_half_le_geom {ς : ℝ} (hς : 1 < ς) {x : ℕ → ℝ}
    (hx : ∀ k, x k + 1 ≤ x (k + 1)) (k : ℕ) :
    1 / log (doubleExpTower ς (x k + 1 / 2)) ≤
      (1 / (ς ^ (x 0 + 1 / 2) * log ς)) * (1 / ς) ^ k := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hlogς : 0 < log ς := log_pos hς
  have hpow : ς ^ (x 0 + 1 / 2) * ς ^ k ≤ ς ^ (x k + 1 / 2) := by
    rw [← rpow_natCast ς k, ← rpow_add hς₀]
    exact rpow_le_rpow_of_exponent_le hς.le (by linarith [add_nat_le_of_add_one_le hx k])
  have hden : ς ^ (x 0 + 1 / 2) * log ς * ς ^ k ≤ log (doubleExpTower ς (x k + 1 / 2)) := by
    rw [log_doubleExpTower hς₀]; nlinarith [hpow]
  calc
    1 / log (doubleExpTower ς (x k + 1 / 2))
        ≤ 1 / (ς ^ (x 0 + 1 / 2) * log ς * ς ^ k) :=
      one_div_le_one_div_of_le (by positivity) hden
    _ = (1 / (ς ^ (x 0 + 1 / 2) * log ς)) * (1 / ς) ^ k := by rw [one_div_pow]; ring

/-- Summability of `k ↦ 1 / log (doubleExpTower ς (x k + 1 / 2))` under unit separation. -/
theorem summable_one_div_log_doubleExpTower_add_half {ς : ℝ} (hς : 1 < ς) {x : ℕ → ℝ}
    (hx : ∀ k, x k + 1 ≤ x (k + 1)) :
    Summable (fun k ↦ 1 / log (doubleExpTower ς (x k + 1 / 2))) :=
  ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (zero_lt_one.trans hς)).mpr hς)).mul_left _).of_nonneg_of_le
    (fun k ↦ by positivity [log_doubleExpTower_pos hς (x k + 1 / 2)])
    (one_div_log_doubleExpTower_add_half_le_geom hς hx)

/-- Series upper bound for `∑' k, 1 / log (doubleExpTower ς (x k + 1 / 2))`. -/
theorem tsum_one_div_log_doubleExpTower_add_half_le {ς : ℝ} (hς : 1 < ς) {x : ℕ → ℝ}
    (hx : ∀ k, x k + 1 ≤ x (k + 1)) :
    ∑' k, 1 / log (doubleExpTower ς (x k + 1 / 2)) ≤
      1 / (ς ^ (x 0 + 1 / 2) * log ς * (1 - 1 / ς)) := by
  have hlt : 1 / ς < 1 := (div_lt_one (zero_lt_one.trans hς)).mpr hς
  have hgeom : Summable (fun k : ℕ ↦ (1 / ς) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hlt
  calc
    ∑' k, 1 / log (doubleExpTower ς (x k + 1 / 2))
        ≤ ∑' k, (1 / (ς ^ (x 0 + 1 / 2) * log ς)) * (1 / ς) ^ k :=
      Summable.tsum_le_tsum (one_div_log_doubleExpTower_add_half_le_geom hς hx)
        (summable_one_div_log_doubleExpTower_add_half hς hx) (hgeom.mul_left _)
    _ = (1 / (ς ^ (x 0 + 1 / 2) * log ς)) * (1 - 1 / ς)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]
    _ = 1 / (ς ^ (x 0 + 1 / 2) * log ς * (1 - 1 / ς)) := by rw [← div_eq_mul_inv, div_div]

/-- Finite-sum upper bound for `∑ k ∈ s, 1 / log (doubleExpTower ς (x k + 1 / 2))`. -/
theorem sum_one_div_log_doubleExpTower_add_half_le {ς : ℝ} (hς : 1 < ς) {x : ℕ → ℝ}
    (hx : ∀ k, x k + 1 ≤ x (k + 1)) (s : Finset ℕ) :
    ∑ k ∈ s, 1 / log (doubleExpTower ς (x k + 1 / 2)) ≤
      1 / (ς ^ (x 0 + 1 / 2) * log ς * (1 - 1 / ς)) :=
  ((summable_one_div_log_doubleExpTower_add_half hς hx).sum_le_tsum s fun k _ ↦
    by positivity [log_doubleExpTower_pos hς (x k + 1 / 2)]).trans
    (tsum_one_div_log_doubleExpTower_add_half_le hς hx)

/-- Lower-shell power-ratio bound under `1 < ς`, `x₀ + 1 ≤ x₁`, and `doubleExpTower ς x₁ ≤ B`. -/
theorem doubleExpTower_add_three_fourths_div_le_rpow {ς x₀ x₁ B : ℝ} (hς : 1 < ς)
    (hx : x₀ + 1 ≤ x₁) (hB : doubleExpTower ς x₁ ≤ B) :
    doubleExpTower ς (x₀ + 3 / 4) / B ≤ B ^ (-(1 - ς ^ (-(1 / 4 : ℝ)))) := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hB₀ : 0 < B := (doubleExpTower_pos hς₀ x₁).trans_le hB
  have hnum : doubleExpTower ς (x₀ + 3 / 4) ≤ B ^ (ς ^ (-(1 / 4 : ℝ))) :=
    calc
      doubleExpTower ς (x₀ + 3 / 4)
          ≤ doubleExpTower ς (x₁ + -(1 / 4 : ℝ)) :=
        (doubleExpTower_le_doubleExpTower_iff hς).mpr (by linarith)
      _ = (doubleExpTower ς x₁) ^ (ς ^ (-(1 / 4 : ℝ))) := doubleExpTower_add hς₀ x₁ _
      _ ≤ B ^ (ς ^ (-(1 / 4 : ℝ))) :=
        rpow_le_rpow (doubleExpTower_pos hς₀ x₁).le hB (rpow_nonneg hς₀.le _)
  calc
    doubleExpTower ς (x₀ + 3 / 4) / B
        ≤ B ^ (ς ^ (-(1 / 4 : ℝ))) / B := div_le_div_of_nonneg_right hnum hB₀.le
    _ = B ^ (ς ^ (-(1 / 4 : ℝ)) - 1) := by rw [rpow_sub hB₀, rpow_one]
    _ = B ^ (-(1 - ς ^ (-(1 / 4 : ℝ)))) := by ring_nf

/-- Upper-shell power-ratio bound under `1 < ς`, `x₁ + 1 ≤ x₂`, `0 < B`, and
`B ≤ doubleExpTower ς (x₁ + 1)`. -/
theorem div_doubleExpTower_add_half_le_rpow {ς x₁ x₂ B : ℝ} (hς : 1 < ς)
    (hx : x₁ + 1 ≤ x₂) (hB₀ : 0 < B) (hB : B ≤ doubleExpTower ς (x₁ + 1)) :
    B / doubleExpTower ς (x₂ + 1 / 2) ≤ B ^ (-(ς ^ (1 / 2 : ℝ) - 1)) := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hden : B ^ (ς ^ (1 / 2 : ℝ)) ≤ doubleExpTower ς (x₂ + 1 / 2) :=
    calc
      B ^ (ς ^ (1 / 2 : ℝ))
          ≤ (doubleExpTower ς (x₁ + 1)) ^ (ς ^ (1 / 2 : ℝ)) :=
        rpow_le_rpow hB₀.le hB (rpow_nonneg hς₀.le _)
      _ = doubleExpTower ς (x₁ + 1 + 1 / 2) := (doubleExpTower_add hς₀ (x₁ + 1) (1 / 2)).symm
      _ ≤ doubleExpTower ς (x₂ + 1 / 2) :=
        (doubleExpTower_le_doubleExpTower_iff hς).mpr (by linarith)
  calc
    B / doubleExpTower ς (x₂ + 1 / 2)
        ≤ B / B ^ (ς ^ (1 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left hB₀.le (rpow_pos_of_pos hB₀ _) hden
    _ = B ^ (1 - ς ^ (1 / 2 : ℝ)) := by rw [rpow_sub hB₀, rpow_one]
    _ = B ^ (-(ς ^ (1 / 2 : ℝ) - 1)) := by ring_nf

/-- Numerical bound `exp 1 < 4`. -/
theorem exp_one_lt_four : exp 1 < 4 := by
  linarith [exp_one_lt_d9]

/-- Explicit polynomial domination of `log (2 + B) * (log (log (2 + B))) ^ (1 + δ)` by `B ^ p`
for `0 < p`, `0 < δ`, and `2 ≤ B`. -/
theorem log_mul_rpow_log_log_le_rpow {p δ B : ℝ} (hp : 0 < p) (hδ : 0 < δ) (hB : 2 ≤ B) :
    log (2 + B) * (log (log (2 + B))) ^ (1 + δ) ≤
      ((2 + δ) / p) ^ (2 + δ) * 2 ^ p * B ^ p := by
  have hB2_pos : 0 < 2 + B := by linarith
  have hlog_gt_one : 1 < log (2 + B) := by
    rw [lt_log_iff_exp_lt hB2_pos]; linarith [exp_one_lt_four]
  have hlog_pos : 0 < log (2 + B) := zero_lt_one.trans hlog_gt_one
  have hloglog_pos : 0 < log (log (2 + B)) := log_pos hlog_gt_one
  have hstep1 : log (2 + B) * (log (log (2 + B))) ^ (1 + δ) ≤ (log (2 + B)) ^ (2 + δ) :=
    calc
      log (2 + B) * (log (log (2 + B))) ^ (1 + δ)
          ≤ log (2 + B) * (log (2 + B)) ^ (1 + δ) :=
        mul_le_mul_of_nonneg_left
          (rpow_le_rpow hloglog_pos.le (by linarith [log_le_sub_one_of_pos hlog_pos]) (by linarith))
          hlog_pos.le
      _ = (log (2 + B)) ^ (1 : ℝ) * (log (2 + B)) ^ (1 + δ) := by rw [rpow_one]
      _ = (log (2 + B)) ^ (2 + δ) := by rw [← rpow_add hlog_pos]; ring_nf
  have hlog_rpow : log (2 + B) ≤ ((2 + δ) / p) * (2 + B) ^ (p / (2 + δ)) := by
    have hle : p / (2 + δ) * log (2 + B) ≤ (2 + B) ^ (p / (2 + δ)) := by
      rw [← log_rpow hB2_pos]
      linarith [log_le_sub_one_of_pos (rpow_pos_of_pos hB2_pos (p / (2 + δ)))]
    calc
      log (2 + B) = ((2 + δ) / p) * (p / (2 + δ) * log (2 + B)) := by
        field_simp [hp.ne', (show 2 + δ ≠ 0 by linarith)]
      _ ≤ ((2 + δ) / p) * (2 + B) ^ (p / (2 + δ)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
  have hstep2 : (log (2 + B)) ^ (2 + δ) ≤ ((2 + δ) / p) ^ (2 + δ) * (2 + B) ^ p :=
    calc
      (log (2 + B)) ^ (2 + δ)
          ≤ (((2 + δ) / p) * (2 + B) ^ (p / (2 + δ))) ^ (2 + δ) :=
        rpow_le_rpow hlog_pos.le hlog_rpow (by linarith)
      _ = ((2 + δ) / p) ^ (2 + δ) * ((2 + B) ^ (p / (2 + δ))) ^ (2 + δ) :=
        mul_rpow (by positivity) (rpow_nonneg hB2_pos.le _)
      _ = ((2 + δ) / p) ^ (2 + δ) * (2 + B) ^ p := by
        rw [← rpow_mul hB2_pos.le, div_mul_cancel₀ _ (by linarith)]
  have hstep3 : (2 + B) ^ p ≤ 2 ^ p * B ^ p := by
    rw [← mul_rpow (by positivity) (by linarith)]
    exact rpow_le_rpow hB2_pos.le (by linarith) hp.le
  calc
    log (2 + B) * (log (log (2 + B))) ^ (1 + δ)
        ≤ ((2 + δ) / p) ^ (2 + δ) * (2 + B) ^ p := hstep1.trans hstep2
    _ ≤ ((2 + δ) / p) ^ (2 + δ) * (2 ^ p * B ^ p) :=
      mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = ((2 + δ) / p) ^ (2 + δ) * 2 ^ p * B ^ p := by ring

/-- Existential uniform polynomial domination of `log (2 + B) * (log (log (2 + B))) ^ (1 + δ)` by
`B ^ p` for `2 ≤ B`. -/
theorem exists_pos_log_mul_rpow_log_log_le_rpow {p δ : ℝ} (hp : 0 < p) (hδ : 0 < δ) :
    ∃ C > 0, ∀ B : ℝ, 2 ≤ B →
      log (2 + B) * (log (log (2 + B))) ^ (1 + δ) ≤ C * B ^ p :=
  ⟨((2 + δ) / p) ^ (2 + δ) * 2 ^ p, by positivity, fun _ hB ↦
    log_mul_rpow_log_log_le_rpow hp hδ hB⟩

/-- Shell growth estimate relating `(x + 1) * (log (N_{x+1}) - log (N_x))` to
`(2 * ς / log ς) * log B * log (log B)`. -/
theorem add_one_mul_log_doubleExpTower_sub_le {ς x B : ℝ} (hς : 1 < ς) (hx₀ : -1 ≤ x)
    (hx : 1 - 2 * log (log ς) / log ς ≤ x) (hB : doubleExpTower ς x ≤ B) :
    (x + 1) * (log (doubleExpTower ς (x + 1)) - log (doubleExpTower ς x)) ≤
      (2 * ς / log ς) * log B * log (log B) := by
  have hς₀ : 0 < ς := zero_lt_one.trans hς
  have hlogς : 0 < log ς := log_pos hς
  have hlogN_pos : 0 < log (doubleExpTower ς x) := log_doubleExpTower_pos hς x
  have hlogN_le : log (doubleExpTower ς x) ≤ log B := log_le_log (doubleExpTower_pos hς₀ x) hB
  have hdiff_nonneg : 0 ≤ log (doubleExpTower ς (x + 1)) - log (doubleExpTower ς x) := by
    rw [log_doubleExpTower_add_one hς₀ x]; nlinarith
  have hdiff_le : log (doubleExpTower ς (x + 1)) - log (doubleExpTower ς x) ≤ ς * log B := by
    rw [log_doubleExpTower_add_one hς₀ x]; nlinarith
  have hx_le : x + 1 ≤ (2 / log ς) * log (log B) := by
    have hmul : log ς - 2 * log (log ς) ≤ x * log ς := by
      have h := mul_le_mul_of_nonneg_right hx hlogς.le
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ hlogς.ne'] at h
    have h1 : x + 1 ≤ (2 / log ς) * (x * log ς + log (log ς)) := by
      rw [show (2 / log ς) * (x * log ς + log (log ς)) =
        (2 * (x * log ς + log (log ς))) / log ς by ring, le_div_iff₀ hlogς]
      linarith
    calc
      x + 1 ≤ (2 / log ς) * (x * log ς + log (log ς)) := h1
      _ = (2 / log ς) * log (log (doubleExpTower ς x)) := by rw [log_log_doubleExpTower hς x]
      _ ≤ (2 / log ς) * log (log B) :=
        mul_le_mul_of_nonneg_left (log_le_log hlogN_pos hlogN_le) (by positivity)
  calc
    (x + 1) * (log (doubleExpTower ς (x + 1)) - log (doubleExpTower ς x))
        ≤ ((2 / log ς) * log (log B)) * (ς * log B) :=
      mul_le_mul hx_le hdiff_le hdiff_nonneg ((by linarith : 0 ≤ x + 1).trans hx_le)
    _ = (2 * ς / log ς) * log B * log (log B) := by ring

/-- For `0 < δ`, the 1D iterated-logarithmic tail
`z ↦ 1 / (z * log (2 + z) * (log (log (2 + z))) ^ (1 + δ))` is integrable on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_div_mul_log_mul_rpow_log_log {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z : ℝ ↦ 1 / (z * log (2 + z) * (log (log (2 + z))) ^ (1 + δ)))
      (Ioi 1) volume := by
  let F : ℝ → ℝ := fun z ↦ -(1 / δ) * (log (log (2 + z))) ^ (-δ)
  let g : ℝ → ℝ := fun z ↦ 1 / ((2 + z) * log (2 + z) * (log (log (2 + z))) ^ (1 + δ))
  have hlog_gt_one : ∀ z ∈ Ici (1 : ℝ), 1 < log (2 + z) := fun z hz ↦ by
    have hz1 : 1 ≤ z := hz
    rw [lt_log_iff_exp_lt (by linarith)]; linarith [exp_one_lt_d9]
  have hderiv : ∀ z ∈ Ici (1 : ℝ), HasDerivAt F (g z) z := fun z hz ↦ by
    have h2z : 0 < 2 + z := by linarith [show 1 ≤ z from hz]
    have hl1 : 1 < log (2 + z) := hlog_gt_one z hz
    have hl_pos : 0 < log (2 + z) := zero_lt_one.trans hl1
    have hll_pos : 0 < log (log (2 + z)) := log_pos hl1
    have h3 := (((hasDerivAt_id' z).const_add 2).log h2z.ne').log hl_pos.ne'
    have h4 := h3.rpow_const (p := -δ) (Or.inl hll_pos.ne')
    convert h4.const_mul (-(1 / δ)) using 1
    have hrpow : (log (log (2 + z))) ^ (-δ - 1) = ((log (log (2 + z))) ^ (1 + δ))⁻¹ := by
      rw [← rpow_neg hll_pos.le]; ring_nf
    dsimp [g]; rw [hrpow]
    field_simp [hδ.ne', h2z.ne', hl_pos.ne', (rpow_pos_of_pos hll_pos (1 + δ)).ne']
  have htendsto : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun z : ℝ ↦ log (log (2 + z))) atTop atTop :=
      tendsto_log_atTop.comp
        (tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 2 tendsto_id))
    simpa [F] using ((tendsto_rpow_neg_atTop hδ).comp h1).const_mul (-(1 / δ))
  have hg_int : IntegrableOn g (Ioi 1) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun z hz ↦ by
      have h2z : 0 < 2 + z := by linarith [show 1 < z from hz]
      have hl_pos : 0 < log (2 + z) := zero_lt_one.trans (hlog_gt_one z (le_of_lt hz))
      have hll_pos : 0 < log (log (2 + z)) := log_pos (hlog_gt_one z (le_of_lt hz))
      positivity) htendsto
  refine (hg_int.const_mul 3).mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine measurable_const.div ((measurable_id.mul
      (Real.measurable_log.comp (measurable_const.add measurable_id))).mul ?_)
    exact (Real.measurable_log.comp
      (Real.measurable_log.comp (measurable_const.add measurable_id))).pow_const (1 + δ)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz1 : 1 < z := hz
    have h2z : 0 < 2 + z := by linarith
    have hl_pos : 0 < log (2 + z) := zero_lt_one.trans (hlog_gt_one z hz1.le)
    have hll_pos : 0 < log (log (2 + z)) := log_pos (hlog_gt_one z hz1.le)
    have hfac : 0 < log (2 + z) * (log (log (2 + z))) ^ (1 + δ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ 1 / (z * log (2 + z) * (log (log (2 + z))) ^ (1 + δ)))]
    rw [show 3 * g z = 3 / ((2 + z) * log (2 + z) * (log (log (2 + z))) ^ (1 + δ)) by
      dsimp [g]; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- For `0 < δ`, `z ↦ 1 / (|z| * log (2 + |z|) * (log (log (2 + |z|))) ^ (1 + δ))` is integrable
on `[1, ∞)`. -/
theorem integrableOn_Ici_one_div_abs_mul_log_mul_rpow_log_log {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z : ℝ ↦ 1 / (|z| * log (2 + |z|) * (log (log (2 + |z|))) ^ (1 + δ)))
      (Ici 1) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine (integrableOn_Ioi_one_div_mul_log_mul_rpow_log_log hδ).congr_fun (fun z hz ↦ ?_)
    measurableSet_Ioi
  rw [abs_of_pos (zero_lt_one.trans hz)]

/-- For `0 < δ`, `z ↦ 1 / (|z| * log (2 + |z|) * (log (log (2 + |z|))) ^ (1 + δ))` is integrable
on `{z : ℝ | 1 ≤ |z|}`. -/
theorem integrableOn_one_div_abs_mul_log_mul_rpow_log_log {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun z : ℝ ↦ 1 / (|z| * log (2 + |z|) * (log (log (2 + |z|))) ^ (1 + δ)))
      {z : ℝ | 1 ≤ |z|} volume := by
  let f : ℝ → ℝ := fun z ↦ 1 / (|z| * log (2 + |z|) * (log (log (2 + |z|))) ^ (1 + δ))
  have hset : {z : ℝ | 1 ≤ |z|} = Ici (1 : ℝ) ∪ Iic (-1 : ℝ) := by ext z; simp [le_abs, le_neg]
  rw [hset]
  have hpos : IntegrableOn f (Ici 1) volume :=
    integrableOn_Ici_one_div_abs_mul_log_mul_rpow_log_log hδ
  have hneg : IntegrableOn f (Iic (-1)) volume := by
    have hcomp : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Ici (1 : ℝ)) volume :=
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hpos
    have hpre : Neg.neg ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := by ext z; simp [le_neg]
    have hfeven : f ∘ Neg.neg = f := by ext z; simp [f]
    rwa [hpre, hfeven] at hcomp
  exact hpos.union hneg

end DoubleExpTowerShells

/-! ### Shifted even-harmonic partial sums and `[1, 2]`-block extraction -/

section EvenHarmonicBlocks

/-- The `k`-th partial sum of the shifted even-harmonic series `∑_{l=1}^k 1 / (p + 2l)`. -/
noncomputable def evenHarmonicPartialSum (p k : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 k, 1 / ((p : ℝ) + 2 * (l : ℝ))

theorem evenHarmonicPartialSum_def (p : ℕ) :
    evenHarmonicPartialSum p = fun k : ℕ ↦ ∑ l ∈ Finset.Icc 1 k, 1 / ((p : ℝ) + 2 * (l : ℝ)) :=
  rfl

theorem evenHarmonicPartialSum_apply (p k : ℕ) :
    evenHarmonicPartialSum p k = ∑ l ∈ Finset.Icc 1 k, 1 / ((p : ℝ) + 2 * (l : ℝ)) := rfl

@[simp, grind =]
theorem evenHarmonicPartialSum_zero (p : ℕ) : evenHarmonicPartialSum p 0 = 0 := by
  simp [evenHarmonicPartialSum]

/-- Successor recurrence for `evenHarmonicPartialSum`. -/
theorem evenHarmonicPartialSum_succ (p k : ℕ) :
    evenHarmonicPartialSum p (k + 1) =
      evenHarmonicPartialSum p k + 1 / ((p : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) := by
  rw [evenHarmonicPartialSum_apply, evenHarmonicPartialSum_apply,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

/-- Indexing `evenHarmonicPartialSum p k` over `Finset.range k`. -/
theorem evenHarmonicPartialSum_eq_sum_range (p k : ℕ) :
    evenHarmonicPartialSum p k =
      ∑ i ∈ Finset.range k, 1 / ((p : ℝ) + 2 * ((i + 1 : ℕ) : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [evenHarmonicPartialSum_succ, ih, Finset.sum_range_succ]

/-- Step-size bound: each increment of `evenHarmonicPartialSum` is at most `1 / 2`. -/
theorem evenHarmonicPartialSum_succ_le (p k : ℕ) :
    evenHarmonicPartialSum p (k + 1) ≤ evenHarmonicPartialSum p k + 1 / 2 := by
  rw [evenHarmonicPartialSum_succ]
  have hterm : 1 / ((p : ℝ) + 2 * ((k + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
  linarith

/-- The shifted even-harmonic series `∑ 1 / (p + 2(i + 1))` diverges for every `p : ℕ`. -/
theorem not_summable_one_div_add_two_mul_succ (p : ℕ) :
    ¬ Summable (fun i : ℕ ↦ 1 / ((p : ℝ) + 2 * ((i + 1 : ℕ) : ℝ))) := by
  intro hsum
  have hshift : Summable (fun i : ℕ ↦ ((i + (p + 1) : ℕ) : ℝ)⁻¹) := by
    refine (hsum.mul_left 2).of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_)
    have hle : (p : ℝ) + 2 * ((i + 1 : ℕ) : ℝ) ≤ 2 * ((i + (p + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    calc
      (((i + (p + 1) : ℕ) : ℝ)⁻¹) = 2 * (1 / (2 * ((i + (p + 1) : ℕ) : ℝ))) := by ring
      _ ≤ 2 * (1 / ((p : ℝ) + 2 * ((i + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hle) (by norm_num)
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (p + 1)).mp hshift)

/-- The shifted even-harmonic partial sums diverge to `+∞`. -/
theorem tendsto_evenHarmonicPartialSum_atTop (p : ℕ) :
    Tendsto (evenHarmonicPartialSum p) atTop atTop := by
  have heq : evenHarmonicPartialSum p =
      fun k ↦ ∑ i ∈ Finset.range k, 1 / ((p : ℝ) + 2 * ((i + 1 : ℕ) : ℝ)) :=
    funext (evenHarmonicPartialSum_eq_sum_range p)
  rw [heq]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ ↦ by positivity)).mp
    (not_summable_one_div_add_two_mul_succ p)

/-- For every `p : ℕ`, some partial sum `evenHarmonicPartialSum p k` is at least `1`. -/
theorem exists_one_le_evenHarmonicPartialSum (p : ℕ) :
    ∃ k : ℕ, 1 ≤ evenHarmonicPartialSum p k :=
  ((tendsto_evenHarmonicPartialSum_atTop p).eventually_ge_atTop 1).exists

/-- The minimal length `k` such that `∑_{l=1}^k 1 / (p + 2l) ≥ 1`. -/
noncomputable def evenHarmonicBlockLen (p : ℕ) : ℕ :=
  Nat.find (exists_one_le_evenHarmonicPartialSum p)

theorem evenHarmonicBlockLen_def (p : ℕ) :
    evenHarmonicBlockLen p = Nat.find (exists_one_le_evenHarmonicPartialSum p) := rfl

/-- The minimal block length is always at least `1`. -/
theorem one_le_evenHarmonicBlockLen (p : ℕ) : 1 ≤ evenHarmonicBlockLen p := by
  by_contra h
  have h0 : evenHarmonicBlockLen p = 0 := by omega
  have hspec : 1 ≤ evenHarmonicPartialSum p (evenHarmonicBlockLen p) :=
    Nat.find_spec (exists_one_le_evenHarmonicPartialSum p)
  rw [h0, evenHarmonicPartialSum_zero] at hspec; linarith

/-- Lower bound: the minimal block sum is at least `1`. -/
theorem one_le_sum_Icc_evenHarmonicBlockLen (p : ℕ) :
    1 ≤ ∑ l ∈ Finset.Icc 1 (evenHarmonicBlockLen p), 1 / ((p : ℝ) + 2 * (l : ℝ)) :=
  Nat.find_spec (exists_one_le_evenHarmonicPartialSum p)

/-- Upper bound: the minimal block sum is at most `2`. -/
theorem sum_Icc_evenHarmonicBlockLen_le_two (p : ℕ) :
    ∑ l ∈ Finset.Icc 1 (evenHarmonicBlockLen p), 1 / ((p : ℝ) + 2 * (l : ℝ)) ≤ 2 := by
  have hk1 : 1 ≤ evenHarmonicBlockLen p := one_le_evenHarmonicBlockLen p
  have hlt : evenHarmonicPartialSum p (evenHarmonicBlockLen p - 1) < 1 := by
    have hnot : ¬ (1 ≤ evenHarmonicPartialSum p (evenHarmonicBlockLen p - 1)) := by
      refine Nat.find_min (exists_one_le_evenHarmonicPartialSum p) ?_
      rw [← evenHarmonicBlockLen_def]; omega
    linarith
  have hstep := evenHarmonicPartialSum_succ_le p (evenHarmonicBlockLen p - 1)
  rw [Nat.sub_add_cancel hk1, evenHarmonicPartialSum_apply] at hstep; linarith

/-- Existence of a block length `k ≥ 1` whose shifted even-harmonic sum lies in `[1, 2]`. -/
theorem exists_even_harmonic_block_sum_mem_Icc (p : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∑ l ∈ Finset.Icc 1 k, 1 / ((p : ℝ) + 2 * (l : ℝ))) ∈ Icc (1 : ℝ) 2 :=
  ⟨evenHarmonicBlockLen p, one_le_evenHarmonicBlockLen p,
    one_le_sum_Icc_evenHarmonicBlockLen p, sum_Icc_evenHarmonicBlockLen_le_two p⟩

/-- Concrete evaluation witness: `evenHarmonicPartialSum 0 1 = 1 / 2`. -/
theorem evenHarmonicPartialSum_zero_one : evenHarmonicPartialSum 0 1 = 1 / 2 := by
  simp [evenHarmonicPartialSum]

/-- Concrete witness: `1 < evenHarmonicBlockLen 0`. -/
theorem one_lt_evenHarmonicBlockLen_zero : 1 < evenHarmonicBlockLen 0 := by
  by_contra h
  have h1 : evenHarmonicBlockLen 0 = 1 :=
    le_antisymm (Nat.le_of_not_lt h) (one_le_evenHarmonicBlockLen 0)
  have hge : 1 ≤ evenHarmonicPartialSum 0 (evenHarmonicBlockLen 0) :=
    one_le_sum_Icc_evenHarmonicBlockLen 0
  rw [h1, evenHarmonicPartialSum_zero_one] at hge; linarith

end EvenHarmonicBlocks

/-! ### Trigonometric Taylor bounds and Riemann--Lebesgue sine decay -/

section TrigAndRiemannLebesgue

/-- Quadratic lower bound `u ^ 2 / 4 ≤ 1 - cos u` for `|u| ≤ 1`. -/
theorem sq_div_four_le_one_sub_cos {u : ℝ} (hu : |u| ≤ 1) : u ^ 2 / 4 ≤ 1 - cos u := by
  wlog hu0 : 0 ≤ u generalizing u
  · simpa [cos_neg] using this (u := -u) (by rwa [abs_neg]) (by linarith)
  have hu1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
  have hsin : u / 2 - (u / 2) ^ 3 / 6 ≤ sin (u / 2) := sin_ge_sub_cube (by linarith)
  have hlin : (3 / 4 : ℝ) * (u / 2) ≤ sin (u / 2) := by
    have hsq : (u / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  have hsq_sin : ((3 / 4 : ℝ) * (u / 2)) ^ 2 ≤ sin (u / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  rw [sin_sq_eq_half_sub, mul_div_cancel₀ u two_ne_zero] at hsq_sin
  nlinarith

/-- Combined upper bound `(1 - cos u) + |sin u| ≤ u ^ 2 / 2 + |u|` for all `u : ℝ`. -/
theorem one_sub_cos_add_abs_sin_le_sq_div_two_add_abs (u : ℝ) :
    (1 - cos u) + |sin u| ≤ u ^ 2 / 2 + |u| := by
  linarith [one_sub_sq_div_two_le_cos (x := u), abs_sin_le_abs (x := u)]

/-- Riemann--Lebesgue sine decay: for any integrable `f : ℝ → ℝ`,
`∫ x, sin (z * x) * f x → 0` as `|z| → ∞`. -/
theorem tendsto_integral_sin_mul_cocompact {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun z : ℝ ↦ ∫ x : ℝ, sin (z * x) * f x) (cocompact ℝ) (𝓝 0) := by
  have hrl : Tendsto (fun w : ℝ ↦ ∫ x : ℝ, 𝐞 (-(x * w)) • (f x : ℂ)) (cocompact ℝ) (𝓝 0) :=
    Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (f x : ℂ))
  let φ : ℝ ≃ₜ ℝ :=
    Homeomorph.mulRight₀ (-(2 * π)⁻¹) (neg_ne_zero.mpr (inv_ne_zero (by positivity)))
  have hφ : Tendsto (fun z : ℝ ↦ -z / (2 * π)) (cocompact ℝ) (cocompact ℝ) := by
    have heq : (fun z : ℝ ↦ -z / (2 * π)) = fun z ↦ φ z := by ext z; simp [φ, div_eq_mul_inv]
    rw [heq]; exact φ.toCocompactMap.cocompact_tendsto'
  have him : Tendsto (fun z : ℝ ↦ Complex.im (∫ x : ℝ, 𝐞 (-(x * (-z / (2 * π)))) • (f x : ℂ)))
      (cocompact ℝ) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_im] using
      (Complex.continuous_im.tendsto 0).comp (hrl.comp hφ)
  refine him.congr fun z ↦ ?_
  have hfun : (fun x : ℝ ↦ 𝐞 (-(x * (-z / (2 * π)))) • (f x : ℂ)) =
      fun x : ℝ ↦ Complex.exp (↑(z * x) * Complex.I) * (f x : ℂ) := by
    ext x
    have harg : (2 * π * (-(x * (-z / (2 * π)))) : ℝ) = z * x := by field_simp [pi_ne_zero]
    simp [Circle.smul_def, Real.fourierChar_apply, harg]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (↑(z * x) * Complex.I) * (f x : ℂ)) volume := by
    refine hf.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (↑(z * x) * Complex.I)).aestronglyMeasurable).mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [hfun, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im]

/-- Uniform Riemann--Lebesgue threshold: for any integrable `f : ℝ → ℝ`, there exists `M > 0`
such that `|∫ x, sin (z * x) * f x| ≤ 1` whenever `M ≤ |z|`. -/
theorem exists_pos_abs_integral_sin_mul_le_one {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∃ M > 0, ∀ z : ℝ, M ≤ |z| → |∫ x : ℝ, sin (z * x) * f x| ≤ 1 := by
  have hev : ∀ᶠ z : ℝ in cocompact ℝ, |∫ x : ℝ, sin (z * x) * f x| < 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp (tendsto_integral_sin_mul_cocompact hf)) 1 zero_lt_one]
      with z hz
    simpa [Real.dist_eq] using hz
  rw [← Metric.cobounded_eq_cocompact, Filter.hasBasis_cobounded_norm.eventually_iff] at hev
  obtain ⟨R, -, hR⟩ := hev
  refine ⟨max R 1, by positivity, fun z hz ↦ (hR ?_).le⟩
  change R ≤ ‖z‖
  rw [Real.norm_eq_abs]
  exact (le_max_left R 1).trans hz

end TrigAndRiemannLebesgue

end Real

namespace Complex

/-! ### Complex unit-circle phase-difference bounds -/

/-- For every real `u`, `‖1 - exp (I * u)‖ ≤ min 2 |u|`. -/
theorem norm_one_sub_exp_I_mul_ofReal_le_min (u : ℝ) :
    ‖(1 : ℂ) - exp (I * (u : ℂ))‖ ≤ min 2 |u| := by
  refine le_min ?_ ?_
  · calc
      ‖(1 : ℂ) - exp (I * (u : ℂ))‖ ≤ ‖(1 : ℂ)‖ + ‖exp (I * (u : ℂ))‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_one, mul_comm, Complex.norm_exp_ofReal_mul_I]
      _ = 2 := by norm_num
  · have hsq : ‖(1 : ℂ) - exp (I * (u : ℂ))‖ ^ 2 = 2 * (1 - Real.cos u) := by
      rw [← Complex.normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im,
        mul_comm I (u : ℂ), exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      nlinarith [Real.sin_sq_add_cos_sq u]
    have hle : ‖(1 : ℂ) - exp (I * (u : ℂ))‖ ^ 2 ≤ |u| ^ 2 := by
      rw [hsq, sq_abs]; linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    nlinarith [norm_nonneg ((1 : ℂ) - exp (I * (u : ℂ))), abs_nonneg u]

/-- For every real `u`, `‖1 - exp (I * u)‖ ≤ u ^ 2 / 2 + |u|`. -/
theorem norm_one_sub_exp_I_mul_ofReal_le_sq_div_two_add_abs (u : ℝ) :
    ‖(1 : ℂ) - exp (I * (u : ℂ))‖ ≤ u ^ 2 / 2 + |u| :=
  (norm_one_sub_exp_I_mul_ofReal_le_min u).trans ((min_le_right _ _).trans (by nlinarith))

end Complex

module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.KullbackLeibler.Transport

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Weighted Pinsker, Bolley–Villani Transport–Entropy, and Gaussian-Convolution Bounds

This module develops quadratic Wasserstein–entropy inequalities under exponential-moment
integrability, quadratic-growth continuity along `W₂`, and multivariate Gaussian-convolution
relative-entropy bounds:

1. **Pointwise generator and exponential-moment bounds**: rational, linear, and Young-type bounds on
   `InformationTheory.klFun`, plus exponential and logarithmic tail estimates.
2. **Bolley–Villani quadratic Wasserstein–entropy inequality**: `bolleyVillaniScale`, the maximal
   coupling bound on `TauCeti.wassersteinEDist 2 μ ν ^ 2`, and control of `W₂(μ, ν)` under
   exponential-moment integrability (F. Bolley and C. Villani, *Ann. Fac. Sci. Toulouse Math.*
   (6) 14(3):331–352, 2005).
3. **Quadratic-growth continuity along `W₂`**: increment and expectation bounds for `C¹` observables
   with linearly growing gradient (Y. Polyanskiy and Y. Wu, *IEEE Trans. Inform. Theory*
   62(7):3992–4002, 2016).
4. **Gaussian-convolution relative-entropy bounds**: positive definiteness of
   `TauCeti.covMatrix μ + T • 1`, additive convolution via Markov kernel composition, symmetric KL
   bounds against `multivariateGaussian 0 (T • 1)`, and log-determinant / spectral bounds against
   `multivariateGaussian m (TauCeti.covMatrix μ + T • 1)` (Polyanskiy–Wu, 2016).
5. **Rademacher calibration**: two-point perturbation of `rademacherMeasure` refuting replacement of
   the prefactor `2` in `bolleyVillaniScale` by `1`.

## Main declarations

* `InformationTheory.three_mul_sq_sub_one_le_mul_klFun`,
  `InformationTheory.mul_abs_sub_one_le_klFun_add_exp`,
  `InformationTheory.mul_log_inv_le_rpow_three_fourths`.
* `InformationTheory.bolleyVillaniScale`, `InformationTheory.bolleyVillaniScale_pos`,
  `InformationTheory.wassersteinEDist_two_sq_le_two_mul_lintegral_edist_sq`,
  `InformationTheory.wassersteinEDist_two_le_bolleyVillani_of_integrable_exp`,
  `InformationTheory.toReal_wassersteinEDist_two_le_bolleyVillani`.
* `InformationTheory.abs_sub_le_quadratic_of_fderiv_le`,
  `InformationTheory.wassersteinEDist_two_ne_top_of_memLp_two`,
  `InformationTheory.abs_integral_sub_le_mul_wasserstein_two_of_fderiv_le`.
* `InformationTheory.posDef_covMatrix_add_smul_one`,
  `InformationTheory.map_add_prod_multivariateGaussian_zero`,
  `InformationTheory.klDiv_conv_multivariateGaussian_zero_le`,
  `InformationTheory.klDiv_multivariateGaussian_zero_conv_le`,
  `InformationTheory.klDiv_conv_multivariateGaussian_le`,
  `InformationTheory.log_det_covMatrix_add_smul_div_pow_eq_sum_log`,
  `InformationTheory.toReal_klDiv_conv_multivariateGaussian_le_sum_log`.
* `InformationTheory.bolleyVillaniScale_rademacherMeasure`,
  `InformationTheory.bolleyVillaniRademacherPerturbation`,
  `InformationTheory.not_toReal_wassersteinEDist_two_le_half_bolleyVillani`,
  `InformationTheory.exists_toReal_wassersteinEDist_two_gt_half_bolleyVillani`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### 1. Pointwise relative-entropy generator and exponential-moment bounds -/

section RealBounds

/-- Rational lower bound for the relative-entropy generator: for every `u ≥ 0`,
`3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klFun u`. -/
theorem three_mul_sq_sub_one_le_mul_klFun {u : ℝ} (hu : 0 ≤ u) :
    3 * (u - 1) ^ 2 ≤ (2 * u + 4) * klFun u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [klFun_zero]; norm_num
  · let g : ℝ → ℝ := fun t ↦ (2 * t + 4) * klFun t - 3 * (t - 1) ^ 2
    let g' : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
    have hg_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt g (g' t) t := fun {t} ht ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s + 4) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
      have h3 : HasDerivAt (fun s : ℝ ↦ 3 * (s - 1) ^ 2) (3 * (2 * (t - 1) * 1)) t := by
        simpa using (((hasDerivAt_id t).sub_const 1).pow 2).const_mul 3
      convert (h1.mul (hasDerivAt_klFun ht.ne')).sub h3 using 1; rw [klFun_apply]; ring
    have hg'_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt g' (4 * (Real.log t + t⁻¹ - 1)) t :=
      fun {t} ht ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 4 * s + 4) 4 t := by
          simpa using ((hasDerivAt_id t).const_mul 4).add_const 4
        have h3 : HasDerivAt (fun s : ℝ ↦ 8 * (s - 1)) 8 t := by
          simpa using ((hasDerivAt_id t).sub_const 1).const_mul 8
        convert (h1.mul (Real.hasDerivAt_log ht.ne')).sub h3 using 1
        have := ht.ne'; field_simp; ring
    have hg'_mono : MonotoneOn g' (Ioi 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
        (fun t ht ↦ (hg'_deriv ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg'_deriv (by simpa [interior_Ioi] using ht)).hasDerivWithinAt) fun t ht ↦ ?_
      have ht_pos : 0 < t := by simpa [interior_Ioi] using ht
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at hlog; linarith
    have hg1 : g 1 = 0 := by simp [g, klFun_one]
    have hg'1 : g' 1 = 0 := by simp [g']
    suffices 0 ≤ g u by dsimp [g] at this; linarith
    rcases le_total 1 u with h1u | hu1
    · have hmono : MonotoneOn g (Icc 1 u) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 u)
          (fun t ht ↦ (hg_deriv (lt_of_lt_of_le zero_lt_one ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_deriv (lt_of_lt_of_le zero_lt_one
            (interior_subset ht).1)).hasDerivWithinAt) fun t ht ↦ ?_
        rw [← hg'1]
        exact hg'_mono zero_lt_one (lt_of_lt_of_le zero_lt_one (interior_subset ht).1)
          (interior_subset ht).1
      simpa [hg1] using hmono (left_mem_Icc.mpr h1u) (right_mem_Icc.mpr h1u) h1u
    · have hanti : AntitoneOn g (Icc u 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u 1)
          (fun t ht ↦ (hg_deriv (lt_of_lt_of_le hu_pos ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_deriv (lt_of_lt_of_le hu_pos
            (interior_subset ht).1)).hasDerivWithinAt) fun t ht ↦ ?_
        rw [← hg'1]
        exact hg'_mono (lt_of_lt_of_le hu_pos (interior_subset ht).1) zero_lt_one
          (interior_subset ht).2
      simpa [hg1] using hanti (left_mem_Icc.mpr hu1) (right_mem_Icc.mpr hu1) hu1

/-- Quadratic lower bound for `klFun` on `[0, 2]`: `(u - 1) ^ 2 ≤ (8 / 3) * klFun u`. -/
theorem sq_sub_one_le_eight_div_three_klFun_of_le_two {u : ℝ} (hu₀ : 0 ≤ u) (hu₂ : u ≤ 2) :
    (u - 1) ^ 2 ≤ (8 / 3) * klFun u := by
  nlinarith [three_mul_sq_sub_one_le_mul_klFun hu₀, klFun_nonneg hu₀]

/-- Linear lower bound for `klFun` on `[2, ∞)`: `(2 * log 2 - 1) * (u - 1) ≤ klFun u`. -/
theorem two_log_two_sub_one_mul_sub_one_le_klFun_of_two_le {u : ℝ} (hu : 2 ≤ u) :
    (2 * Real.log 2 - 1) * (u - 1) ≤ klFun u := by
  have hu1 : 1 ≤ u - 1 := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hcomb : (1 - (u - 1)⁻¹) * (1 : ℝ) + (u - 1)⁻¹ * u = 2 := by
    have := hu1_pos.ne'; field_simp; ring
  have hcvx := convexOn_klFun.2 (zero_le_one' ℝ) (by linarith : (0 : ℝ) ≤ u)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu1)) (inv_nonneg.mpr hu1_pos.le) (by ring)
  simp only [smul_eq_mul, hcomb, klFun_one, mul_zero, zero_add] at hcvx
  rw [show klFun 2 = 2 * Real.log 2 - 1 by rw [klFun_apply]; ring] at hcvx
  calc (2 * Real.log 2 - 1) * (u - 1)
      ≤ (u - 1)⁻¹ * klFun u * (u - 1) := mul_le_mul_of_nonneg_right hcvx hu1_pos.le
    _ = klFun u * ((u - 1)⁻¹ * (u - 1)) := by ring
    _ = klFun u := by rw [inv_mul_cancel₀ hu1_pos.ne', mul_one]

/-- Young-type inequality pairing `|u - 1|` with `klFun` and the exponential function: for every
`u ≥ 0` and every `x : ℝ`, `x * |u - 1| ≤ klFun u + exp x`. -/
theorem mul_abs_sub_one_le_klFun_add_exp {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    x * |u - 1| ≤ klFun u + Real.exp x := by
  have hkl : 0 ≤ klFun u := klFun_nonneg hu
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rcases le_or_gt x 0 with hx | hx
  · linarith [mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg (u - 1))]
  · rcases le_or_gt u 1 with hu1 | hu1
    · rw [abs_of_nonpos (by linarith)]; linarith [show x * (1 - u) ≤ x by nlinarith,
        Real.add_one_le_exp x]
    · rw [abs_of_pos (by linarith)]
      have hu_pos : 0 < u := lt_trans zero_lt_one hu1
      set r : ℝ := u * Real.exp (-x)
      have hr_pos : 0 < r := mul_pos hu_pos (Real.exp_pos _)
      have hu_eq : u = Real.exp x * r := by
        dsimp [r]; rw [mul_comm u, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          one_mul]
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
      rw [Real.log_inv] at hlog_inv
      have hr_bound : r * (1 - Real.log r) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith) hr_pos.le).trans_eq (mul_inv_cancel₀ hr_pos.ne')
      have hprod : u * (1 - Real.log r) ≤ Real.exp x := by
        rw [hu_eq, mul_assoc]; simpa using mul_le_mul_of_nonneg_left hr_bound hexp.le
      rw [klFun_apply, hu_eq, Real.log_mul hexp.ne' hr_pos.ne', Real.log_exp]
      rw [← hu_eq]; linarith

/-- Quadratic lower bound on `exp w - 1` for nonnegative arguments: `w ^ 2 ≤ exp w - 1`. -/
theorem sq_le_exp_sub_one_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    w ^ 2 ≤ Real.exp w - 1 := by
  have hsum := Real.sum_le_exp_of_nonneg hw 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_one, pow_zero, div_one, zero_add,
    pow_one, Nat.cast_ofNat] at hsum
  have hident : 1 + w + w ^ 2 / 2 + w ^ 3 / 6 - (1 + w ^ 2) =
      w * ((w - 3 / 2) ^ 2 / 6 + 5 / 8) := by ring
  linarith [show 0 ≤ w * ((w - 3 / 2) ^ 2 / 6 + 5 / 8) by positivity]

/-- Sublinear logarithmic bound `H * log (1 / H) ≤ (4 / exp 1) * H ^ (3 / 4)` for `0 < H`. -/
theorem mul_log_inv_le_rpow_three_fourths {H : ℝ} (hH : 0 < H) :
    H * Real.log (1 / H) ≤ (4 / Real.exp 1) * H ^ ((3 : ℝ) / 4) := by
  set y : ℝ := H ^ (-(1 : ℝ) / 4)
  have hy : 0 < y := Real.rpow_pos_of_pos hH _
  have hy4 : y ^ (4 : ℕ) = 1 / H := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le,
      show -(1 : ℝ) / 4 * (4 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  have hlogy : Real.log y ≤ y / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith
  have hHy : H * y = H ^ ((3 : ℝ) / 4) := by
    dsimp [y]; nth_rw 1 [← Real.rpow_one H]
    rw [← Real.rpow_add hH, show (1 : ℝ) + -(1 : ℝ) / 4 = 3 / 4 by norm_num]
  calc H * Real.log (1 / H)
      = 4 * H * Real.log y := by rw [← hy4, Real.log_pow]; ring
    _ ≤ 4 * H * (y / Real.exp 1) := mul_le_mul_of_nonneg_left hlogy (by positivity)
    _ = (4 / Real.exp 1) * H ^ ((3 : ℝ) / 4) := by rw [← hHy]; ring

end RealBounds

/-! ### 2. Bolley–Villani quadratic Wasserstein–entropy inequality -/

section BolleyVillaniScale

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Exponential-moment scale `2 * √((1 / α) * (3 / 2 + log ∫ exp(α * dist(x, x₀)²) dν))` in the
Bolley–Villani quadratic Wasserstein–entropy inequality. -/
def bolleyVillaniScale (ν : Measure X) (x₀ : X) (α : ℝ) : ℝ :=
  2 * Real.sqrt ((1 / α) * (3 / 2 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂ν)))

/-- Definitional unfolding of `InformationTheory.bolleyVillaniScale`. -/
theorem bolleyVillaniScale_def (ν : Measure X) (x₀ : X) (α : ℝ) :
    bolleyVillaniScale ν x₀ α =
      2 * Real.sqrt ((1 / α) * (3 / 2 + Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂ν))) := by
  rfl

/-- `bolleyVillaniScale ν x₀ α` is always nonnegative. -/
@[simp]
theorem bolleyVillaniScale_nonneg (ν : Measure X) (x₀ : X) (α : ℝ) :
    0 ≤ bolleyVillaniScale ν x₀ α :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)

/-- When `0 < α`, `ν` is a probability measure, and `x ↦ exp (α * dist x x₀ ^ 2)` is `ν`-integrable,
`bolleyVillaniScale ν x₀ α` is strictly positive. -/
theorem bolleyVillaniScale_pos {ν : Measure X} [IsProbabilityMeasure ν] (x₀ : X) {α : ℝ}
    (hα : 0 < α) (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) ν) :
    0 < bolleyVillaniScale ν x₀ α := by
  have h1 : 1 ≤ ∫ x, Real.exp (α * dist x x₀ ^ 2) ∂ν := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (α * dist x x₀ ^ 2) ∂ν :=
          integral_mono (integrable_const 1) hexp fun _ ↦ Real.one_le_exp (by positivity)
  have hlog : 0 ≤ Real.log (∫ x, Real.exp (α * dist x x₀ ^ 2) ∂ν) := Real.log_nonneg h1
  rw [bolleyVillaniScale_def]
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos (one_div_pos.mpr hα) (by linarith)))

end BolleyVillaniScale

section BolleyVillaniHelpers

private lemma fifty_two_div_five_exp_one_le_six_mul_two_rpow :
    52 / (5 * Real.exp 1) ≤ 6 * (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
  have h1 : 52 / (5 * Real.exp 1) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Real.exp_one_gt_d9]
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 3 / 2 :=
    (Real.rpow_le_rpow zero_le_two (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ (4 : ℕ))
      (by norm_num)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two ((1 : ℝ) / 4)) h2pow
  rw [← Real.rpow_neg zero_le_two, ← neg_div] at hinv; linarith

variable {X : Type*} [MeasurableSpace X]

private lemma integral_ite_le_two_mul_abs_sub_one_le {ν : Measure X}
    {u w : X → ℝ} (hu_meas : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hkl_int : Integrable (fun x ↦ klFun (u x)) ν) {H : ℝ}
    (hH_eq : ∫ x, klFun (u x) ∂ν = H) (hH_pos : 0 < H)
    (hw_meas : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hw_sq_int : Integrable (fun x ↦ w x ^ 2) ν) (hw_sq_le : ∫ x, w x ^ 2 ∂ν ≤ 1) :
    Integrable (fun x ↦ if u x ≤ 2 then w x * |u x - 1| else 0) ν ∧
      ∫ x, (if u x ≤ 2 then w x * |u x - 1| else 0) ∂ν ≤ 3 * Real.sqrt (H / 2) := by
  let g₁ : X → ℝ := fun x ↦ if u x ≤ 2 then w x * |u x - 1| else 0
  have hg₁_meas : Measurable g₁ :=
    Measurable.ite (measurableSet_le hu_meas measurable_const)
      (hw_meas.mul (continuous_abs.measurable.comp (hu_meas.sub measurable_const))) measurable_const
  set c₁ : ℝ := Real.sqrt (3 / (8 * H))
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  have hg₁_pt : ∀ x, g₁ x ≤ (1 / (2 * c₁)) * w x ^ 2 + (4 * c₁ / 3) * klFun (u x) := fun x ↦ by
    have hklx : 0 ≤ klFun (u x) := klFun_nonneg (hu0 x)
    dsimp [g₁]; split_ifs with hle2
    · have hsq_u := sq_sub_one_le_eight_div_three_klFun_of_le_two (hu0 x) hle2
      have hdiff : (1 / (2 * c₁)) * w x ^ 2 + (c₁ / 2) * |u x - 1| ^ 2 - w x * |u x - 1| =
          (w x - c₁ * |u x - 1|) ^ 2 / (2 * c₁) := by have := hc₁_pos.ne'; field_simp; ring
      have hyoung : w x * |u x - 1| ≤ (1 / (2 * c₁)) * w x ^ 2 + (c₁ / 2) * (u x - 1) ^ 2 := by
        rw [← sq_abs (u x - 1)]
        linarith [div_nonneg (sq_nonneg (w x - c₁ * |u x - 1|)) (by positivity : 0 ≤ 2 * c₁)]
      nlinarith
    · positivity
  have ha_int := hw_sq_int.const_mul (1 / (2 * c₁))
  have hb_int := hkl_int.const_mul (4 * c₁ / 3)
  have hg₁_int : Integrable g₁ ν := (ha_int.add hb_int).mono' hg₁_meas.aestronglyMeasurable
    (.of_forall fun x ↦ by
      have hg₁_0 : 0 ≤ g₁ x := by
        dsimp [g₁]; split_ifs <;> [exact mul_nonneg (hw0 x) (abs_nonneg _); exact le_rfl]
      rw [Real.norm_eq_abs, abs_of_nonneg hg₁_0]; exact hg₁_pt x)
  refine ⟨hg₁_int, ?_⟩
  have hsum_c : (1 / (2 * c₁)) * 1 + (4 * c₁ / 3) * H ≤ 3 * Real.sqrt (H / 2) := by
    have hc_sq : c₁ ^ 2 = 3 / (8 * H) := Real.sq_sqrt (by positivity)
    have hlhs_sq : ((1 / (2 * c₁)) * 1 + (4 * c₁ / 3) * H) ^ 2 = 8 * H / 3 := by
      have := hc₁_pos.ne'
      calc ((1 / (2 * c₁)) * 1 + (4 * c₁ / 3) * H) ^ 2
          = 1 / (4 * c₁ ^ 2) + 4 * H / 3 + c₁ ^ 2 * (16 * H ^ 2 / 9) := by field_simp; ring
        _ = 8 * H / 3 := by rw [hc_sq]; field_simp; ring
    have hrhs_sq : (3 * Real.sqrt (H / 2)) ^ 2 = 9 * H / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / (2 * c₁)) * 1 + (4 * c₁ / 3) * H),
      ← Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt (H / 2))]
    exact Real.sqrt_le_sqrt (by linarith)
  calc ∫ x, g₁ x ∂ν
      ≤ ∫ x, ((1 / (2 * c₁)) * w x ^ 2 + (4 * c₁ / 3) * klFun (u x)) ∂ν :=
        integral_mono hg₁_int (ha_int.add hb_int) hg₁_pt
    _ = (1 / (2 * c₁)) * (∫ x, w x ^ 2 ∂ν) + (4 * c₁ / 3) * H := by
        rw [integral_add ha_int hb_int, integral_const_mul, integral_const_mul, hH_eq]
    _ ≤ (1 / (2 * c₁)) * 1 + (4 * c₁ / 3) * H := by gcongr
    _ ≤ 3 * Real.sqrt (H / 2) := hsum_c

private lemma integral_ite_gt_two_mul_abs_sub_one_le {ν : Measure X}
    {u v : X → ℝ} (hu_meas : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hkl_int : Integrable (fun x ↦ klFun (u x)) ν) {H : ℝ}
    (hH_eq : ∫ x, klFun (u x) ∂ν = H) (hH_pos : 0 < H)
    (hv_meas : Measurable v) (hexp : Integrable (fun x ↦ Real.exp (v x)) ν)
    {M : ℝ} (hM_eq : ∫ x, Real.exp (v x) ∂ν = M) (hM_pos : 0 < M) :
    let ℓ := Real.log M
    let w := fun x ↦ max (v x - ℓ) 0
    Integrable (fun x ↦ if u x ≤ 2 then 0 else w x * |u x - 1|) ν ∧
      ∫ x, (if u x ≤ 2 then 0 else w x * |u x - 1|) ∂ν ≤
        3 * H + 6 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) := by
  intro ℓ w
  have hexp_neg_ℓ : Real.exp (-ℓ) = M⁻¹ := by dsimp [ℓ]; rw [Real.exp_neg, Real.exp_log hM_pos]
  let h₂ : X → ℝ := fun x ↦ if u x ≤ 2 then 0 else u x - 1
  let g₂ : X → ℝ := fun x ↦ if u x ≤ 2 then 0 else w x * |u x - 1|
  have hw_meas : Measurable w := (hv_meas.sub measurable_const).max measurable_const
  have hh₂_meas : Measurable h₂ :=
    Measurable.ite (measurableSet_le hu_meas measurable_const) measurable_const
      (hu_meas.sub measurable_const)
  have hg₂_meas : Measurable g₂ :=
    Measurable.ite (measurableSet_le hu_meas measurable_const) measurable_const
      (hw_meas.mul (continuous_abs.measurable.comp (hu_meas.sub measurable_const)))
  have hh₂_pt : ∀ x, h₂ x ≤ (13 / 5) * klFun (u x) := fun x ↦ by
    have hklx : 0 ≤ klFun (u x) := klFun_nonneg (hu0 x)
    dsimp [h₂]; split_ifs with hle2
    · positivity
    · push Not at hle2
      nlinarith [two_log_two_sub_one_mul_sub_one_le_klFun_of_two_le hle2.le, Real.log_two_gt_d9]
  have hh₂_int : Integrable h₂ ν := (hkl_int.const_mul (13 / 5)).mono'
    hh₂_meas.aestronglyMeasurable (.of_forall fun x ↦ by
      have hh₂_0 : 0 ≤ h₂ x := by
        dsimp [h₂]; split_ifs with h <;> [exact le_rfl; linarith [not_le.mp h]]
      rw [Real.norm_eq_abs, abs_of_nonneg hh₂_0]; exact hh₂_pt x)
  have hh₂_le : ∫ x, h₂ x ∂ν ≤ (13 / 5) * H :=
    (integral_mono hh₂_int (hkl_int.const_mul _) hh₂_pt).trans_eq
      (by rw [integral_const_mul, hH_eq])
  have hg₂_for_L : ∀ {L₂ : ℝ}, 0 ≤ L₂ → Integrable g₂ ν ∧
      ∫ x, g₂ x ∂ν ≤ (13 / 5) * H * L₂ + H + Real.exp (-L₂) := fun {L₂} hL₂ ↦ by
    have hpt : ∀ x, g₂ x ≤
        (L₂ * h₂ x + klFun (u x)) + (Real.exp (-L₂) * M⁻¹) * Real.exp (v x) := fun x ↦ by
      have hklx : 0 ≤ klFun (u x) := klFun_nonneg (hu0 x)
      have hexpv : 0 ≤ (Real.exp (-L₂) * M⁻¹) * Real.exp (v x) := by positivity
      dsimp [g₂, h₂]; split_ifs with hle2
      · simp only [mul_zero, zero_add]; positivity
      · push Not at hle2
        have hu1_pos : 0 < u x - 1 := by linarith
        rcases le_or_gt (w x) L₂ with hwL | hwL
        · rw [abs_of_pos hu1_pos]; linarith [mul_le_mul_of_nonneg_right hwL hu1_pos.le]
        · have hw_pos : 0 < w x := lt_of_le_of_lt hL₂ hwL
          have hw_eq : w x = v x - ℓ := by
            dsimp [w] at hw_pos ⊢; by_contra hne
            rw [max_eq_right (le_of_not_gt fun hgt ↦ hne (max_eq_left hgt.le))] at hw_pos
            exact lt_irrefl 0 hw_pos
          have hyoung := mul_abs_sub_one_le_klFun_add_exp (hu0 x) (w x - L₂)
          have hexp_split : Real.exp (w x - L₂) =
              (Real.exp (-L₂) * M⁻¹) * Real.exp (v x) := by
            rw [hw_eq, show v x - ℓ - L₂ = -L₂ + -ℓ + v x by ring, Real.exp_add, Real.exp_add,
              hexp_neg_ℓ]
          rw [abs_of_pos hu1_pos] at hyoung ⊢; linarith
    have ha_int := hh₂_int.const_mul L₂
    have ha2_int : Integrable (fun x ↦ L₂ * h₂ x + klFun (u x)) ν := ha_int.add hkl_int
    have hb_int := hexp.const_mul (Real.exp (-L₂) * M⁻¹)
    have hg₂_i : Integrable g₂ ν := (ha2_int.add hb_int).mono' hg₂_meas.aestronglyMeasurable
      (.of_forall fun x ↦ by
        have hg₂_0 : 0 ≤ g₂ x := by
          dsimp [g₂]; split_ifs
          · exact le_rfl
          · exact mul_nonneg (le_max_right _ _) (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hg₂_0]; exact hpt x)
    refine ⟨hg₂_i, ?_⟩
    calc ∫ x, g₂ x ∂ν
        ≤ ∫ x, ((L₂ * h₂ x + klFun (u x)) + (Real.exp (-L₂) * M⁻¹) * Real.exp (v x)) ∂ν :=
          integral_mono hg₂_i (ha2_int.add hb_int) hpt
      _ = L₂ * (∫ x, h₂ x ∂ν) + H + (Real.exp (-L₂) * M⁻¹) * M := by
          rw [integral_add ha2_int hb_int, integral_add ha_int hkl_int,
            integral_const_mul, integral_const_mul, hH_eq, hM_eq]
      _ ≤ L₂ * ((13 / 5) * H) + H + Real.exp (-L₂) := by
          rw [mul_assoc, inv_mul_cancel₀ hM_pos.ne', mul_one]; gcongr
      _ = (13 / 5) * H * L₂ + H + Real.exp (-L₂) := by ring
  refine ⟨(hg₂_for_L le_rfl).1, ?_⟩
  rcases le_or_gt 1 H with h1H | hH1
  · have hb0 := (hg₂_for_L (L₂ := 0) le_rfl).2
    simp only [mul_zero, zero_add, neg_zero, Real.exp_zero] at hb0
    linarith [show 0 ≤ 6 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) by positivity]
  · have hbL :=
      (hg₂_for_L (L₂ := Real.log (1 / H)) (Real.log_nonneg (one_le_one_div hH_pos hH1.le))).2
    have hexp_L : Real.exp (-Real.log (1 / H)) = H := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    have hlog_b := mul_log_inv_le_rpow_three_fourths hH_pos
    have hrpow_id : (2 : ℝ) ^ (-(1 : ℝ) / 4) * H ^ ((3 : ℝ) / 4) =
        Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow hH_pos.le zero_le_two,
        div_eq_mul_inv (H ^ ((1 : ℝ) / 4)), ← Real.rpow_neg zero_le_two, ← neg_div,
        show H ^ ((3 : ℝ) / 4) = H ^ ((1 : ℝ) / 2) * H ^ ((1 : ℝ) / 4) by
          rw [← Real.rpow_add hH_pos]; norm_num]; ring
    have hconst := fifty_two_div_five_exp_one_le_six_mul_two_rpow
    calc ∫ x, g₂ x ∂ν
        ≤ (13 / 5) * (H * Real.log (1 / H)) + 2 * H := by rw [hexp_L] at hbL; linarith
      _ ≤ (13 / 5) * ((4 / Real.exp 1) * H ^ ((3 : ℝ) / 4)) + 2 * H := by gcongr
      _ = (52 / (5 * Real.exp 1)) * H ^ ((3 : ℝ) / 4) + 2 * H := by ring
      _ ≤ (6 * (2 : ℝ) ^ (-(1 : ℝ) / 4)) * H ^ ((3 : ℝ) / 4) + 2 * H := by gcongr
      _ = 6 * ((2 : ℝ) ^ (-(1 : ℝ) / 4) * H ^ ((3 : ℝ) / 4)) + 2 * H := by ring
      _ = 6 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) + 2 * H := by rw [hrpow_id]; ring
      _ ≤ 3 * H + 6 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) := by linarith

private lemma integral_mul_abs_sub_one_le_bolleyVillani {ν : Measure X}
    [IsProbabilityMeasure ν] {u v : X → ℝ} (hu_meas : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hu_int : Integrable u ν) (hu_mean : ∫ x, u x ∂ν = 1)
    (hkl_int : Integrable (fun x ↦ klFun (u x)) ν) {H : ℝ}
    (hH_eq : ∫ x, klFun (u x) ∂ν = H) (hH_pos : 0 < H)
    (hv_meas : Measurable v) (hv0 : ∀ x, 0 ≤ v x)
    (hexp : Integrable (fun x ↦ Real.exp (v x)) ν) :
    Integrable (fun x ↦ v x * |u x - 1|) ν ∧
      ∫ x, v x * |u x - 1| ∂ν ≤
        (3 + 2 * Real.log (∫ x, Real.exp (v x) ∂ν)) *
          (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4)) ^ 2 := by
  set M : ℝ := ∫ x, Real.exp (v x) ∂ν
  have hM1 : 1 ≤ M := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
      _ ≤ ∫ x, Real.exp (v x) ∂ν :=
          integral_mono (integrable_const 1) hexp fun x ↦ Real.one_le_exp (hv0 x)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  set ℓ : ℝ := Real.log M; have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hM1
  have hexp_neg_ℓ : Real.exp (-ℓ) = M⁻¹ := by dsimp [ℓ]; rw [Real.exp_neg, Real.exp_log hM_pos]
  have habs_int : Integrable (fun x ↦ |u x - 1|) ν := (hu_int.sub (integrable_const 1)).abs
  have habs_le : ∫ x, |u x - 1| ∂ν ≤ 2 * Real.sqrt (H / 2) := by
    set c : ℝ := Real.sqrt (2 / H)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hpt : ∀ x, |u x - 1| ≤ (c / 2) * klFun (u x) + (u x + 2) / (3 * c) := fun x ↦ by
      have hklx : 0 ≤ klFun (u x) := klFun_nonneg (hu0 x)
      have h3 := three_mul_sq_sub_one_le_mul_klFun (hu0 x)
      have hdiff : ((c / 2) * klFun (u x) + (u x + 2) / (3 * c)) ^ 2 -
          ((2 * u x + 4) / 3) * klFun (u x) =
          ((c / 2) * klFun (u x) - (u x + 2) / (3 * c)) ^ 2 := by
        have := hc_pos.ne'; field_simp; ring
      have hsq : (u x - 1) ^ 2 ≤ ((c / 2) * klFun (u x) + (u x + 2) / (3 * c)) ^ 2 := by
        nlinarith [sq_nonneg ((c / 2) * klFun (u x) - (u x + 2) / (3 * c))]
      have hrhs0 : 0 ≤ (c / 2) * klFun (u x) + (u x + 2) / (3 * c) := by
        have := hu0 x; positivity
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hrhs0] using Real.sqrt_le_sqrt hsq
    have ha_int := hkl_int.const_mul (c / 2)
    have hb_int := Integrable.div_const (f := fun x ↦ u x + 2)
      (hu_int.add (integrable_const 2)) (3 * c)
    have hmul_c : (c / 2) * H + 1 / c = 2 * Real.sqrt (H / 2) := by
      have hc_sq : c ^ 2 = 2 / H := Real.sq_sqrt (by positivity)
      have hlhs_sq : ((c / 2) * H + 1 / c) ^ 2 = 2 * H := by
        have := hc_pos.ne'
        calc ((c / 2) * H + 1 / c) ^ 2 = c ^ 2 * (H ^ 2 / 4) + H + 1 / c ^ 2 := by field_simp; ring
          _ = 2 * H := by rw [hc_sq]; field_simp; ring
      have hrhs_sq : (2 * Real.sqrt (H / 2)) ^ 2 = 2 * H := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (c / 2) * H + 1 / c), hlhs_sq, ← hrhs_sq,
        Real.sqrt_sq (by positivity)]
    calc ∫ x, |u x - 1| ∂ν
        ≤ ∫ x, ((c / 2) * klFun (u x) + (u x + 2) / (3 * c)) ∂ν :=
          integral_mono habs_int (ha_int.add hb_int) hpt
      _ = (c / 2) * H + 1 / c := by
          rw [integral_add ha_int hb_int, integral_const_mul, hH_eq, integral_div,
            integral_add hu_int (integrable_const (2 : ℝ)), hu_mean, integral_const, probReal_univ,
            one_smul]
          have := hc_pos.ne'; field_simp; ring
      _ = 2 * Real.sqrt (H / 2) := hmul_c
  let v₁ : X → ℝ := fun x ↦ min (v x) ℓ
  let w : X → ℝ := fun x ↦ max (v x - ℓ) 0
  have hv₁_meas : Measurable v₁ := hv_meas.min measurable_const
  have hw_meas : Measurable w := (hv_meas.sub measurable_const).max measurable_const
  have hv_decomp : ∀ x, v x = v₁ x + w x := fun x ↦ by
    dsimp [v₁, w]; rcases le_total (v x) ℓ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [min_eq_right h, max_eq_left (by linarith), add_sub_cancel]
  have hv₁_int : Integrable (fun x ↦ v₁ x * |u x - 1|) ν :=
    (habs_int.const_mul ℓ).mono'
      (hv₁_meas.mul (continuous_abs.measurable.comp
        (hu_meas.sub measurable_const))).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min (hv0 x) hℓ0) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
  have hv₁_bound : ∫ x, v₁ x * |u x - 1| ∂ν ≤ 2 * ℓ * Real.sqrt (H / 2) := by
    calc ∫ x, v₁ x * |u x - 1| ∂ν
        ≤ ∫ x, ℓ * |u x - 1| ∂ν := integral_mono hv₁_int (habs_int.const_mul ℓ)
            fun _ ↦ mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      _ = ℓ * ∫ x, |u x - 1| ∂ν := integral_const_mul _ _
      _ ≤ 2 * ℓ * Real.sqrt (H / 2) := by linarith [mul_le_mul_of_nonneg_left habs_le hℓ0]
  have hw_sq_pt : ∀ x, w x ^ 2 ≤ M⁻¹ * Real.exp (v x) := fun x ↦ by
    dsimp [w]; rcases le_or_gt (v x - ℓ) 0 with h | h
    · rw [max_eq_right h, zero_pow two_ne_zero]; positivity
    · rw [max_eq_left h.le]
      have h2 : Real.exp (v x - ℓ) = M⁻¹ * Real.exp (v x) := by
        rw [sub_eq_add_neg, Real.exp_add, hexp_neg_ℓ, mul_comm]
      linarith [sq_le_exp_sub_one_of_nonneg h.le]
  have hw_sq_int : Integrable (fun x ↦ w x ^ 2) ν :=
    (hexp.const_mul M⁻¹).mono' (hw_meas.pow_const 2).aestronglyMeasurable (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hw_sq_pt x)
  have hw_sq_le : ∫ x, w x ^ 2 ∂ν ≤ 1 :=
    (integral_mono hw_sq_int (hexp.const_mul M⁻¹) hw_sq_pt).trans_eq
      (by rw [integral_const_mul, inv_mul_cancel₀ hM_pos.ne'])
  obtain ⟨hg₁_int, hg₁_bound⟩ := integral_ite_le_two_mul_abs_sub_one_le hu_meas hu0 hkl_int
    hH_eq hH_pos hw_meas (fun _ ↦ le_max_right _ _) hw_sq_int hw_sq_le
  obtain ⟨hg₂_int, hg₂_bound⟩ := integral_ite_gt_two_mul_abs_sub_one_le hu_meas hu0 hkl_int
    hH_eq hH_pos hv_meas hexp rfl hM_pos
  let g₁ : X → ℝ := fun x ↦ if u x ≤ 2 then w x * |u x - 1| else 0
  let g₂ : X → ℝ := fun x ↦ if u x ≤ 2 then 0 else w x * |u x - 1|
  have hv_abs_eq : (fun x ↦ v x * |u x - 1|) =
      fun x ↦ v₁ x * |u x - 1| + (g₁ x + g₂ x) := funext fun x ↦ by
    rw [hv_decomp x, add_mul]; dsimp [g₁, g₂]; split_ifs <;> ring
  have hg₁₂_int : Integrable (fun x ↦ g₁ x + g₂ x) ν := hg₁_int.add hg₂_int
  refine ⟨by rw [hv_abs_eq]; exact hv₁_int.add hg₁₂_int, ?_⟩
  have hrpow_sq : ((H / 2) ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = Real.sqrt (H / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]; norm_num
  have hint_sum : ∫ x, v x * |u x - 1| ∂ν =
      (∫ x, v₁ x * |u x - 1| ∂ν) + ((∫ x, g₁ x ∂ν) + ∫ x, g₂ x ∂ν) := by
    rw [hv_abs_eq, integral_add hv₁_int hg₁₂_int, integral_add hg₁_int hg₂_int]
  have hexpand : (3 + 2 * ℓ) * (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4)) ^ 2 =
      2 * ℓ * Real.sqrt (H / 2) + 3 * Real.sqrt (H / 2) +
        (3 * H + 6 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4)) +
        (2 * ℓ * H + 4 * ℓ * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4)) := by
    calc (3 + 2 * ℓ) * (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4)) ^ 2
        = (3 + 2 * ℓ) * (Real.sqrt H ^ 2 + 2 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) +
            ((H / 2) ^ ((1 : ℝ) / 4)) ^ 2) := by ring
      _ = (3 + 2 * ℓ) * (H + 2 * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) +
            Real.sqrt (H / 2)) := by rw [Real.sq_sqrt hH_pos.le, hrpow_sq]
      _ = _ := by ring
  linarith [show 0 ≤ 2 * ℓ * H + 4 * ℓ * Real.sqrt H * (H / 2) ^ ((1 : ℝ) / 4) by positivity]

end BolleyVillaniHelpers

section BolleyVillaniInequality

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Maximal-coupling quadratic Wasserstein bound**: for Borel probability measures `μ ≪ ν` on a
second-countable pseudometric space `X` and any basepoint `x₀ : X`,
`TauCeti.wassersteinEDist 2 μ ν ^ 2` is at most
`2 * ∫⁻ x, edist x x₀ ^ 2 * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν`. -/
theorem wassersteinEDist_two_sq_le_two_mul_lintegral_edist_sq {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) (x₀ : X) :
    TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤
      2 * ∫⁻ x, edist x x₀ ^ 2 * ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
  let r : X → ℝ≥0∞ := μ.rnDeriv ν
  let w : X → ℝ≥0∞ := fun x ↦ min (r x) 1
  let a : X → ℝ≥0∞ := fun x ↦ r x - w x
  let b : X → ℝ≥0∞ := fun x ↦ 1 - w x
  have hr_meas : Measurable r := μ.measurable_rnDeriv ν
  have hw_meas : Measurable w := hr_meas.min measurable_const
  have ha_meas : Measurable a := hr_meas.sub hw_meas
  have hb_meas : Measurable b := measurable_const.sub hw_meas
  let γ : Measure X := ν.withDensity w
  let μ_rem : Measure X := ν.withDensity a
  let ν_rem : Measure X := ν.withDensity b
  have hγμ : γ + μ_rem = μ := by
    dsimp [γ, μ_rem]; rw [← withDensity_add_left hw_meas a,
      show w + a = r from funext fun _ ↦ add_tsub_cancel_of_le (min_le_left _ _)]
    exact Measure.withDensity_rnDeriv_eq μ ν hμν
  have hγν : γ + ν_rem = ν := by
    dsimp [γ, ν_rem]; rw [← withDensity_add_left hw_meas b,
      show w + b = 1 from funext fun _ ↦ add_tsub_cancel_of_le (min_le_right _ _), withDensity_one]
  have : IsFiniteMeasure γ :=
    isFiniteMeasure_of_le ν (hγν ▸ Measure.le_intro fun _ _ _ ↦ le_self_add)
  have : IsFiniteMeasure μ_rem :=
    isFiniteMeasure_of_le μ (hγμ ▸ Measure.le_intro fun _ _ _ ↦ le_add_self)
  have : IsFiniteMeasure ν_rem :=
    isFiniteMeasure_of_le ν (hγν ▸ Measure.le_intro fun _ _ _ ↦ le_add_self)
  have hmass_eq : μ_rem univ = ν_rem univ := by
    have h1 : (γ + μ_rem) univ = (γ + ν_rem) univ := by rw [hγμ, hγν, measure_univ, measure_univ]
    rw [add_apply, add_apply] at h1
    exact (ENNReal.add_right_inj (measure_ne_top γ univ)).mp h1
  let ρ : Measure (X × X) := (μ_rem univ)⁻¹ • (μ_rem.prod ν_rem)
  have h_rem : TauCeti.IsCoupling ρ μ_rem ν_rem := TauCeti.isCoupling_inv_smul_prod hmass_eq
  let π : Measure (X × X) := γ.diagonalCoupling + ρ
  have hπ_coup : TauCeti.IsCoupling π μ ν := by
    have h := (Measure.isCoupling_diagonalCoupling γ).add h_rem; rwa [hγμ, hγν] at h
  have hw_rpow := TauCeti.wassersteinEDist_rpow_le_lintegral (X := X) measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top hπ_coup
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two,
    show (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) = fun z ↦ edist z.1 z.2 ^ (2 : ℕ) from
      funext fun _ ↦ ENNReal.rpow_two _] at hw_rpow
  have hdiag_zero : ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ.diagonalCoupling = 0 := by
    rw [← (Measure.measurePreserving_diagonal γ).lintegral_comp
      (measurable_edist.pow_const 2)]; simp
  have htri : ∀ z : X × X, edist z.1 z.2 ^ 2 ≤
      2 * edist z.1 x₀ ^ 2 + 2 * edist z.2 x₀ ^ 2 := fun z ↦ by
    have hreal : dist z.1 z.2 ^ 2 ≤ 2 * dist z.1 x₀ ^ 2 + 2 * dist z.2 x₀ ^ 2 := by
      have hd := dist_triangle_right z.1 z.2 x₀
      nlinarith [dist_nonneg (x := z.1) (y := z.2), sq_nonneg (dist z.1 x₀ - dist z.2 x₀)]
    have h := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow dist_nonneg 2, ENNReal.ofReal_pow dist_nonneg 2,
      ENNReal.ofReal_pow dist_nonneg 2, ← edist_dist, ← edist_dist, ← edist_dist] at h
  have hsec_meas : Measurable (fun x : X ↦ edist x x₀ ^ 2) :=
    (measurable_edist.comp (measurable_id.prodMk measurable_const)).pow_const 2
  have hab_ae : ∀ᵐ x ∂ν, a x + b x = ENNReal.ofReal |(r x).toReal - 1| := by
    filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx_lt
    have hx_ne : r x ≠ ∞ := hx_lt.ne
    dsimp [a, b, w]; rcases le_or_gt (r x) 1 with hle | hgt
    · have htr : (r x).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
      rw [min_eq_left hle, tsub_self, zero_add, abs_of_nonpos (by linarith), neg_sub,
        ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal hx_ne]
    · have htr : 1 ≤ (r x).toReal := by simpa using ENNReal.toReal_mono hx_ne hgt.le
      rw [min_eq_right hgt.le, tsub_self, add_zero, abs_of_nonneg (by linarith),
        ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_toReal hx_ne]
  calc TauCeti.wassersteinEDist 2 μ ν ^ 2
      ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := hw_rpow
    _ = ∫⁻ z, edist z.1 z.2 ^ 2 ∂ρ := by dsimp [π]; rw [lintegral_add_measure, hdiag_zero, zero_add]
    _ ≤ ∫⁻ z, (2 * edist z.1 x₀ ^ 2 + 2 * edist z.2 x₀ ^ 2) ∂ρ := lintegral_mono htri
    _ = 2 * ∫⁻ x, edist x x₀ ^ 2 ∂μ_rem + 2 * ∫⁻ y, edist y x₀ ^ 2 ∂ν_rem := by
        rw [lintegral_add_left (by fun_prop : Measurable fun z : X × X ↦ 2 * edist z.1 x₀ ^ 2),
          lintegral_const_mul 2 (by fun_prop : Measurable fun z : X × X ↦ edist z.1 x₀ ^ 2),
          lintegral_const_mul 2 (by fun_prop : Measurable fun z : X × X ↦ edist z.2 x₀ ^ 2),
          h_rem.lintegral_comp_fst hsec_meas.aemeasurable,
          h_rem.lintegral_comp_snd hsec_meas.aemeasurable]
    _ = 2 * ∫⁻ x, edist x x₀ ^ 2 * (a x + b x) ∂ν := by
        dsimp [μ_rem, ν_rem]
        rw [← mul_add,
          lintegral_withDensity_eq_lintegral_mul₀ ha_meas.aemeasurable hsec_meas.aemeasurable,
          lintegral_withDensity_eq_lintegral_mul₀ hb_meas.aemeasurable hsec_meas.aemeasurable,
          ← lintegral_add_left (ha_meas.mul hsec_meas)]
        congr 1; exact lintegral_congr fun _ ↦ by dsimp; ring
    _ = 2 * ∫⁻ x, edist x x₀ ^ 2 * ENNReal.ofReal |(r x).toReal - 1| ∂ν := by
        congr 1; refine lintegral_congr_ae ?_; filter_upwards [hab_ae] with x hx; rw [hx]

/-- **Bolley–Villani quadratic Wasserstein–entropy inequality** (`ℝ≥0∞` form): if `μ` and `ν` are
Borel probability measures on a second-countable pseudometric space `X` with `klDiv μ ν ≠ ∞`,
`0 < α`, and `Integrable (fun x ↦ exp (α * dist x x₀ ^ 2)) ν`, then `TauCeti.wassersteinEDist 2 μ ν`
is bounded above by `bolleyVillaniScale ν x₀ α` times
`√(klDiv μ ν).toReal + ((klDiv μ ν).toReal / 2) ^ (1 / 4)` in `ℝ≥0∞`. -/
theorem wassersteinEDist_two_le_bolleyVillani_of_integrable_exp {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞) {x₀ : X} {α : ℝ}
    (hα : 0 < α) (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) ν) :
    TauCeti.wassersteinEDist 2 μ ν ≤
      ENNReal.ofReal (bolleyVillaniScale ν x₀ α *
        (Real.sqrt (klDiv μ ν).toReal + ((klDiv μ ν).toReal / 2) ^ ((1 : ℝ) / 4))) := by
  set H : ℝ := (klDiv μ ν).toReal
  rcases ENNReal.toReal_nonneg.eq_or_lt with hH0 | hH_pos
  · have hkl0 : klDiv μ ν = 0 :=
      (ENNReal.toReal_eq_zero_iff (klDiv μ ν)).mp hH0.symm |>.resolve_right hkl
    rw [klDiv_eq_zero_iff.mp hkl0, TauCeti.wassersteinEDist_self_of_measurable_edist
      measurable_edist]; exact _root_.zero_le
  · obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
    let u : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
    let v : X → ℝ := fun x ↦ α * dist x x₀ ^ 2
    have hu_meas : Measurable u := (μ.measurable_rnDeriv ν).ennreal_toReal
    have hv_meas : Measurable v :=
      ((continuous_id.dist continuous_const).pow 2 |>.const_mul α).measurable
    have hu_mean : ∫ x, u x ∂ν = 1 := by simp [u, Measure.integral_toReal_rnDeriv hμν]
    have hkl_int : Integrable (fun x ↦ klFun (u x)) ν :=
      (integrable_klFun_rnDeriv_iff hμν).mpr hllr
    have hH_eq : ∫ x, klFun (u x) ∂ν = H := by
      rw [integral_klFun_rnDeriv hμν hllr, ← toReal_klDiv hμν hllr]
    obtain ⟨hv_abs_int, hv_abs_bound⟩ := integral_mul_abs_sub_one_le_bolleyVillani hu_meas
      (fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv hu_mean hkl_int hH_eq
      hH_pos hv_meas (fun _ ↦ by positivity) hexp
    set ℓ : ℝ := Real.log (∫ x, Real.exp (v x) ∂ν)
    have hM1 : 1 ≤ ∫ x, Real.exp (v x) ∂ν := by
      calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ν := by simp
        _ ≤ ∫ x, Real.exp (v x) ∂ν :=
            integral_mono (integrable_const 1) hexp fun _ ↦ Real.one_le_exp (by positivity)
    have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hM1
    have hbv0 : 0 ≤ bolleyVillaniScale ν x₀ α := bolleyVillaniScale_nonneg ν x₀ α
    set R : ℝ := bolleyVillaniScale ν x₀ α * (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4))
    have hR_nonneg : 0 ≤ R := by positivity
    have hscale_sq : bolleyVillaniScale ν x₀ α ^ 2 = (2 / α) * (3 + 2 * ℓ) := by
      rw [bolleyVillaniScale_def, mul_pow,
        Real.sq_sqrt (mul_nonneg (one_div_nonneg.mpr hα.le) (by linarith))]; dsimp [ℓ, v]; ring
    have hlin_eq : 2 * ∫⁻ x, edist x x₀ ^ 2 * ENNReal.ofReal |u x - 1| ∂ν =
        ENNReal.ofReal ((2 / α) * ∫ x, v x * |u x - 1| ∂ν) := by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hv_abs_int.const_mul (2 / α))
        (.of_forall fun _ ↦ by positivity), ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
      refine lintegral_congr fun x ↦ ?_
      rw [← show (2 : ℝ) * dist x x₀ ^ 2 * |u x - 1| = (2 / α) * (v x * |u x - 1|) by
        dsimp [v]; have := hα.ne'; field_simp, edist_dist, ← ENNReal.ofReal_pow dist_nonneg 2,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        mul_assoc]
    have hsq_le : TauCeti.wassersteinEDist 2 μ ν ^ 2 ≤ ENNReal.ofReal R ^ 2 := by
      calc TauCeti.wassersteinEDist 2 μ ν ^ 2
          ≤ 2 * ∫⁻ x, edist x x₀ ^ 2 * ENNReal.ofReal |u x - 1| ∂ν :=
            wassersteinEDist_two_sq_le_two_mul_lintegral_edist_sq hμν x₀
        _ = ENNReal.ofReal ((2 / α) * ∫ x, v x * |u x - 1| ∂ν) := hlin_eq
        _ ≤ ENNReal.ofReal ((2 / α) *
              ((3 + 2 * ℓ) * (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4)) ^ 2)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv_abs_bound (by positivity))
        _ = ENNReal.ofReal (R ^ 2) := by congr 1; dsimp [R]; rw [mul_pow, hscale_sq, mul_assoc]
        _ = ENNReal.ofReal R ^ 2 := ENNReal.ofReal_pow hR_nonneg 2
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hsq_le
    by_contra! hlt; exact not_lt_of_ge hsq_le (ENNReal.rpow_lt_rpow hlt zero_lt_two)

/-- Under `klDiv μ ν ≠ ∞` and quadratic exponential-moment integrability of `ν`, the
`2`-Wasserstein distance `TauCeti.wassersteinEDist 2 μ ν` is finite. -/
theorem wassersteinEDist_two_ne_top_of_klDiv_ne_top_of_integrable_exp {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞) {x₀ : X} {α : ℝ}
    (hα : 0 < α) (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
  ((wassersteinEDist_two_le_bolleyVillani_of_integrable_exp hkl hα hexp).trans_lt
    ENNReal.ofReal_lt_top).ne

/-- **Bolley–Villani quadratic Wasserstein–entropy inequality** (real-valued form): when
`klDiv μ ν ≠ ∞`, `0 < α`, and `Integrable (fun x ↦ exp (α * dist x x₀ ^ 2)) ν`,
`(TauCeti.wassersteinEDist 2 μ ν).toReal` is bounded by
`bolleyVillaniScale ν x₀ α * (√(klDiv μ ν).toReal + ((klDiv μ ν).toReal / 2) ^ (1 / 4))`. -/
theorem toReal_wassersteinEDist_two_le_bolleyVillani {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hkl : klDiv μ ν ≠ ∞) {x₀ : X} {α : ℝ}
    (hα : 0 < α) (hexp : Integrable (fun x ↦ Real.exp (α * dist x x₀ ^ 2)) ν) :
    (TauCeti.wassersteinEDist 2 μ ν).toReal ≤
      bolleyVillaniScale ν x₀ α *
        (Real.sqrt (klDiv μ ν).toReal + ((klDiv μ ν).toReal / 2) ^ ((1 : ℝ) / 4)) := by
  have hbv0 : 0 ≤ bolleyVillaniScale ν x₀ α := bolleyVillaniScale_nonneg ν x₀ α
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (wassersteinEDist_two_le_bolleyVillani_of_integrable_exp hkl hα hexp)

end BolleyVillaniInequality

/-! ### 3. Quadratic-growth continuity along the `2`-Wasserstein distance -/

section QuadraticGrowthIncrement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise increment bound for `C¹` observables with linearly growing gradient: if
`ContDiff ℝ 1 f` and `‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂` with `0 ≤ C₁`, then
`|f x - f y| ≤ ((C₁ / 2) * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖` for all `x, y : E`. -/
theorem abs_sub_le_quadratic_of_fderiv_le {f : E → ℝ} (hf : ContDiff ℝ 1 f) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂) (x y : E) :
    |f x - f y| ≤ ((C₁ / 2) * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖ := by
  let γ : ℝ → E := fun t ↦ y + t • (x - y)
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hf_diff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hf'_cont : Continuous (fun t : ℝ ↦ (fderiv ℝ f (γ t)) (x - y)) :=
    ((hf.continuous_fderiv one_ne_zero).comp hγ_cont).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ (hf_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t))
    (hf'_cont.intervalIntegrable 0 1)
  simp only [Function.comp_apply, γ, zero_smul, add_zero, one_smul, add_sub_cancel] at hftc
  let B : ℝ → ℝ := fun t ↦ (C₁ * ((1 - t) * ‖y‖ + t * ‖x‖) + C₂) * ‖x - y‖
  let F : ℝ → ℝ := fun t ↦ (C₁ * ((t - t ^ 2 / 2) * ‖y‖ + (t ^ 2 / 2) * ‖x‖) + C₂ * t) * ‖x - y‖
  have hB_cont : Continuous B := by fun_prop
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (B t) t := fun t _ ↦ by
    have ht1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hinner : HasDerivAt
        (fun s : ℝ ↦ C₁ * ((s - s ^ 2 / 2) * ‖y‖ + (s ^ 2 / 2) * ‖x‖) + C₂ * s)
        (C₁ * ((1 - t) * ‖y‖ + t * ‖x‖) + C₂) t := by
      convert ((((ht1.sub ht2).mul_const ‖y‖).add (ht2.mul_const ‖x‖)).const_mul C₁).add
        (ht1.const_mul C₂) using 1; ring
    exact hinner.mul_const ‖x - y‖
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ‖(fderiv ℝ f (γ t)) (x - y)‖ ≤ B t := fun t ht ↦ by
    have hnorm_γ : ‖γ t‖ ≤ (1 - t) * ‖y‖ + t * ‖x‖ := by
      rw [show γ t = (1 - t) • y + t • x by dsimp [γ]; rw [sub_smul, one_smul, smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
        Real.norm_of_nonneg ht.1]
    calc ‖(fderiv ℝ f (γ t)) (x - y)‖
        ≤ ‖fderiv ℝ f (γ t)‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C₁ * ‖γ t‖ + C₂) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hgrad (γ t)) (norm_nonneg _)
      _ ≤ B t := mul_le_mul_of_nonneg_right
          (by linarith [mul_le_mul_of_nonneg_left hnorm_γ hC₁]) (norm_nonneg _)
  calc |f x - f y|
      = ‖∫ t in (0 : ℝ)..1, (fderiv ℝ f (γ t)) (x - y)‖ := by rw [hftc, Real.norm_eq_abs]
    _ ≤ ∫ t in (0 : ℝ)..1, ‖(fderiv ℝ f (γ t)) (x - y)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, B t := intervalIntegral.integral_mono_on zero_le_one
          (hf'_cont.norm.intervalIntegrable 0 1) (hB_cont.intervalIntegrable 0 1) hpt
    _ = F 1 - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
          (hB_cont.intervalIntegrable 0 1)
    _ = ((C₁ / 2) * (‖x‖ + ‖y‖) + C₂) * ‖x - y‖ := by dsimp [F]; ring

end QuadraticGrowthIncrement

section FiniteSecondMomentWasserstein

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    {g h : Ω → ℝ} (hgh : Integrable (fun z ↦ g z * h z) π)
    (hg2 : Integrable (fun z ↦ g z ^ 2) π) (hh2 : Integrable (fun z ↦ h z ^ 2) π) :
    ∫ z, g z * h z ∂π ≤ Real.sqrt (∫ z, g z ^ 2 ∂π) * Real.sqrt (∫ z, h z ^ 2 ∂π) := by
  set Ig : ℝ := ∫ z, g z ^ 2 ∂π; set Ih : ℝ := ∫ z, h z ^ 2 ∂π
  have hIg0 : 0 ≤ Ig := integral_nonneg fun z ↦ sq_nonneg (g z)
  have hIh0 : 0 ≤ Ih := integral_nonneg fun z ↦ sq_nonneg (h z)
  rcases hIg0.eq_or_lt with hIg_eq | hIg_pos
  · have hg_ae :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hg2).mp hIg_eq.symm
    rw [integral_congr_ae (g := fun _ ↦ 0) (hg_ae.mono fun z hz ↦ by
      rw [Pi.zero_apply] at hz; rw [sq_eq_zero_iff.mp hz, zero_mul]),
      integral_zero, ← hIg_eq, Real.sqrt_zero, zero_mul]
  · rcases hIh0.eq_or_lt with hIh_eq | hIh_pos
    · have hh_ae :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hh2).mp hIh_eq.symm
      rw [integral_congr_ae (g := fun _ ↦ 0) (hh_ae.mono fun z hz ↦ by
        rw [Pi.zero_apply] at hz; rw [sq_eq_zero_iff.mp hz, mul_zero]),
        integral_zero, ← hIh_eq, Real.sqrt_zero, mul_zero]
    · set sg : ℝ := Real.sqrt Ig; set sh : ℝ := Real.sqrt Ih
      have hsg_pos : 0 < sg := Real.sqrt_pos.mpr hIg_pos
      have hsh_pos : 0 < sh := Real.sqrt_pos.mpr hIh_pos
      have hpt : ∀ z, g z * h z ≤ (sh / (2 * sg)) * g z ^ 2 + (sg / (2 * sh)) * h z ^ 2 :=
        fun z ↦ by
          have hdiff : (sh / (2 * sg)) * g z ^ 2 + (sg / (2 * sh)) * h z ^ 2 - g z * h z =
              (sh * g z - sg * h z) ^ 2 / (2 * sg * sh) := by
            have := hsg_pos.ne'; have := hsh_pos.ne'; field_simp; ring
          linarith [div_nonneg (sq_nonneg (sh * g z - sg * h z)) (by positivity : 0 ≤ 2 * sg * sh)]
      have ha_int := hg2.const_mul (sh / (2 * sg)); have hb_int := hh2.const_mul (sg / (2 * sh))
      calc ∫ z, g z * h z ∂π
          ≤ ∫ z, ((sh / (2 * sg)) * g z ^ 2 + (sg / (2 * sh)) * h z ^ 2) ∂π :=
            integral_mono hgh (ha_int.add hb_int) hpt
        _ = (sh / (2 * sg)) * Ig + (sg / (2 * sh)) * Ih := by
            rw [integral_add ha_int hb_int, integral_const_mul, integral_const_mul]
        _ = sg * sh := by
            rw [← Real.sq_sqrt hIg0, ← Real.sq_sqrt hIh0]
            have := hsg_pos.ne'; have := hsh_pos.ne'; field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private lemma hasFiniteMoment_two_of_memLp_id {μ : Measure E} (hμ : MemLp id 2 μ) :
    TauCeti.HasFiniteMoment 2 μ :=
  TauCeti.hasFiniteMoment_def.mpr ⟨0,
    (memLp_congr_eNorm aestronglyMeasurable_id measurable_edist_right.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])).mp hμ⟩

/-- Any two Borel probability measures `μ, ν` on `E` with `MemLp id 2 μ` and `MemLp id 2 ν` lie at
finite `2`-Wasserstein distance. -/
theorem wassersteinEDist_two_ne_top_of_memLp_two {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_two_of_memLp_id hμ)).mp (hasFiniteMoment_two_of_memLp_id hν)

end FiniteSecondMomentWasserstein

section QuadraticWassersteinContinuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Every `C¹` observable `f : E → ℝ` with linearly growing gradient
`‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂` (`0 ≤ C₁`) is integrable under any finite Borel measure `μ`
satisfying `MemLp id 2 μ`. -/
theorem integrable_of_contDiff_fderiv_le_of_memLp_two {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂) :
    Integrable f μ := by
  have hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ
  have hdom : Integrable (fun x : E ↦ |f 0| + (C₁ / 2) * ‖x‖ ^ 2 + C₂ * ‖x‖) μ :=
    ((integrable_const |f 0|).add (hnorm_sq.const_mul (C₁ / 2))).add
      ((hμ.integrable one_le_two).norm.const_mul C₂)
  refine hdom.mono' hf.continuous.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have hinc := abs_sub_le_quadratic_of_fderiv_le hf hC₁ hgrad x 0
  simp only [norm_zero, add_zero, sub_zero] at hinc
  rw [Real.norm_eq_abs]; nlinarith [show |f x| ≤ |f 0| + |f x - f 0| by
    simpa [add_sub_cancel] using abs_add_le (f 0) (f x - f 0)]

/-- **Quadratic-growth continuity along `W₂`**: for Borel probability measures `μ, ν` on `E` with
`MemLp id 2 μ` and `MemLp id 2 ν`, and any `C¹` function `f : E → ℝ` satisfying
`‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂` (`0 ≤ C₁`),
`|∫ f dμ - ∫ f dν| ≤ (C₁ * √(max (∫ ‖x‖² dμ) (∫ ‖y‖² dν)) + C₂) * (wassersteinEDist 2 μ ν).toReal`.
-/
theorem abs_integral_sub_le_mul_wasserstein_two_of_fderiv_le {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hgrad : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁ * ‖x‖ + C₂) :
    |∫ x, f x ∂μ - ∫ y, f y ∂ν| ≤
      (C₁ * Real.sqrt (max (∫ x, ‖x‖ ^ 2 ∂μ) (∫ y, ‖y‖ ^ 2 ∂ν)) + C₂) *
        (TauCeti.wassersteinEDist 2 μ ν).toReal := by
  have hC₂ : 0 ≤ C₂ := by simpa using (norm_nonneg _).trans (hgrad 0)
  have hfμ := integrable_of_contDiff_fderiv_le_of_memLp_two hμ hf hC₁ hgrad
  have hfν := integrable_of_contDiff_fderiv_le_of_memLp_two hν hf hC₁ hgrad
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ
  have hν_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hν
  set M₂ : ℝ := max (∫ x, ‖x‖ ^ 2 ∂μ) (∫ y, ‖y‖ ^ 2 ∂ν)
  have hM₂_nonneg : 0 ≤ M₂ := le_max_of_le_left (integral_nonneg fun x ↦ sq_nonneg ‖x‖)
  set σ : ℝ := Real.sqrt M₂; set K : ℝ := C₁ * σ + C₂
  have hK_nonneg : 0 ≤ K := by positivity
  set Δ : ℝ := |∫ x, f x ∂μ - ∫ y, f y ∂ν|
  have hπ_bound : ∀ (π : Measure (E × E)), TauCeti.IsCoupling π μ ν →
      ENNReal.ofReal Δ ≤
        ENNReal.ofReal K * eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π := fun π hπ ↦ by
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hdiff_sq : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hπ.fst_eq.symm ▸ hasFiniteMoment_two_of_memLp_id hμ)
        (hπ.snd_eq.symm ▸ hasFiniteMoment_two_of_memLp_id hν)
    have hf1 : Integrable (fun z : E × E ↦ f z.1) π :=
      hπ.measurePreserving_fst.integrable_comp_of_integrable hfμ
    have hf2 : Integrable (fun z : E × E ↦ f z.2) π :=
      hπ.measurePreserving_snd.integrable_comp_of_integrable hfν
    have h2sq1 : Integrable (fun z : E × E ↦ 2 * ‖z.1‖ ^ 2) π :=
      (hπ.measurePreserving_fst.integrable_comp_of_integrable hμ_sq).const_mul 2
    have h2sq2 : Integrable (fun z : E × E ↦ 2 * ‖z.2‖ ^ 2) π :=
      (hπ.measurePreserving_snd.integrable_comp_of_integrable hν_sq).const_mul 2
    have hsum_sq : Integrable (fun z : E × E ↦ (‖z.1‖ + ‖z.2‖) ^ 2) π :=
      (h2sq1.add h2sq2).mono' (by fun_prop) (.of_forall fun z ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖z.1‖ + ‖z.2‖))]
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])
    have hprod_int : Integrable (fun z : E × E ↦ (‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖) π :=
      (hsum_sq.add hdiff_sq).mono' (by fun_prop) (.of_forall fun z ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity :
          0 ≤ (‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖)]
        nlinarith [sq_nonneg ((‖z.1‖ + ‖z.2‖) - ‖z.1 - z.2‖)])
    have hnorm_diff_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π :=
      ((integrable_const (1 : ℝ)).add hdiff_sq).mono' (by fun_prop) (.of_forall fun z ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (z.1 - z.2))]
        nlinarith [sq_nonneg (‖z.1 - z.2‖ - 1)])
    set Wπ : ℝ := Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π)
    have hsum_sq_le : ∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂π ≤ 4 * σ ^ 2 := by
      calc ∫ z, (‖z.1‖ + ‖z.2‖) ^ 2 ∂π
          ≤ ∫ z, (2 * ‖z.1‖ ^ 2 + 2 * ‖z.2‖ ^ 2) ∂π :=
            integral_mono hsum_sq (h2sq1.add h2sq2) fun z ↦ by nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
        _ = 2 * (∫ x, ‖x‖ ^ 2 ∂μ) + 2 * ∫ y, ‖y‖ ^ 2 ∂ν := by
            rw [integral_add h2sq1 h2sq2, integral_const_mul, integral_const_mul,
              hπ.integral_comp_fst hμ_sq.aestronglyMeasurable,
              hπ.integral_comp_snd hν_sq.aestronglyMeasurable]
        _ ≤ 2 * M₂ + 2 * M₂ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
        _ = 4 * σ ^ 2 := by rw [Real.sq_sqrt hM₂_nonneg]; ring
    have hcs1 : ∫ z, (‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖ ∂π ≤ 2 * σ * Wπ :=
      (integral_mul_le_sqrt_mul_sqrt hprod_int hsum_sq hdiff_sq).trans
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hsum_sq_le).trans_eq (by
          rw [show (4 * σ ^ 2 : ℝ) = (2 * σ) ^ 2 by ring,
            Real.sqrt_sq (mul_nonneg zero_le_two (Real.sqrt_nonneg _))])) (Real.sqrt_nonneg _))
    have hcs2 : ∫ z, ‖z.1 - z.2‖ ∂π ≤ Wπ := by
      simpa using integral_mul_le_sqrt_mul_sqrt (π := π) (g := fun _ ↦ (1 : ℝ))
        (h := fun z : E × E ↦ ‖z.1 - z.2‖) (by simpa using hnorm_diff_int) (by simp) hdiff_sq
    have hΔ_le : Δ ≤ K * Wπ := by
      have ha_int := hprod_int.const_mul (C₁ / 2); have hb_int := hnorm_diff_int.const_mul C₂
      have heq : (fun z : E × E ↦ ((C₁ / 2) * (‖z.1‖ + ‖z.2‖) + C₂) * ‖z.1 - z.2‖) =
          fun z ↦ (C₁ / 2) * ((‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖) + C₂ * ‖z.1 - z.2‖ :=
        funext fun _ ↦ by ring
      calc Δ = |∫ z, (f z.1 - f z.2) ∂π| := by
            dsimp [Δ]; rw [← hπ.integral_comp_fst hfμ.aestronglyMeasurable,
              ← hπ.integral_comp_snd hfν.aestronglyMeasurable, ← integral_sub hf1 hf2]
        _ ≤ ∫ z, |f z.1 - f z.2| ∂π := abs_integral_le_integral_abs
        _ ≤ ∫ z, (((C₁ / 2) * (‖z.1‖ + ‖z.2‖) + C₂) * ‖z.1 - z.2‖) ∂π :=
            integral_mono (hf1.sub hf2).abs (by rw [heq]; exact ha_int.add hb_int)
              fun z ↦ abs_sub_le_quadratic_of_fderiv_le hf hC₁ hgrad z.1 z.2
        _ = (C₁ / 2) * (∫ z, (‖z.1‖ + ‖z.2‖) * ‖z.1 - z.2‖ ∂π) +
              C₂ * ∫ z, ‖z.1 - z.2‖ ∂π := by
            rw [heq, integral_add ha_int hb_int, integral_const_mul, integral_const_mul]
        _ ≤ (C₁ / 2) * (2 * σ * Wπ) + C₂ * Wπ := add_le_add
            (mul_le_mul_of_nonneg_left hcs1 (by positivity)) (mul_le_mul_of_nonneg_left hcs2 hC₂)
        _ = K * Wπ := by dsimp [K]; ring
    have heLp : ENNReal.ofReal Wπ = eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π :=
      ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0) (by
        dsimp only; rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
          TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
            measurable_edist.aemeasurable, ENNReal.toReal_ofNat, ENNReal.rpow_two,
          show (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) = fun z ↦ edist z.1 z.2 ^ (2 : ℕ) from
            funext fun _ ↦ ENNReal.rpow_two _,
          TauCeti.lintegral_edist_sq_eq_ofReal_integral hdiff_sq,
          ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2,
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)])
    rw [← heLp, ← ENNReal.ofReal_mul hK_nonneg]; exact ENNReal.ofReal_le_ofReal hΔ_le
  have hW_fin := wassersteinEDist_two_ne_top_of_memLp_two hμ hν
  have hofReal_le : ENNReal.ofReal Δ ≤ ENNReal.ofReal K * TauCeti.wassersteinEDist 2 μ ν := by
    rcases hK_nonneg.eq_or_lt with hK0 | hK_pos
    · simpa [← hK0] using hπ_bound (μ.prod ν) (TauCeti.isCoupling_prod μ ν)
    · have hc0 : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.mpr hK_pos).ne'
      have hdiv : ENNReal.ofReal (Δ / K) ≤ TauCeti.wassersteinEDist 2 μ ν :=
        TauCeti.le_wassersteinEDist fun π hπ ↦ (ENNReal.mul_le_mul_iff_right hc0
          ENNReal.ofReal_ne_top).mp (by
            rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']; exact hπ_bound π hπ)
      rw [show ENNReal.ofReal Δ = ENNReal.ofReal K * ENNReal.ofReal (Δ / K) by
        rw [← ENNReal.ofReal_mul hK_pos.le, mul_div_cancel₀ _ hK_pos.ne']]
      exact mul_le_mul_right hdiv _
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK_nonneg, Δ, K, σ, M₂] using
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW_fin)).mp
      hofReal_le

end QuadraticWassersteinContinuity

/-! ### 4. Multivariate Gaussian-convolution relative-entropy bounds -/

section GaussianConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding `T • 1` (`0 < T`) to the covariance matrix `TauCeti.covMatrix μ` of any finite
square-integrable measure `μ` on `EuclideanSpace ℝ ι` yields a positive-definite matrix. -/
theorem posDef_covMatrix_add_smul_one {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    (TauCeti.covMatrix μ + T • 1).PosDef :=
  Matrix.PosDef.posSemidef_add (TauCeti.posSemidef_covMatrix μ hμ) (Matrix.PosDef.one.smul hT)

private lemma map_const_add_multivariateGaussian_zero (x : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    (multivariateGaussian 0 S).map (fun y ↦ x + y) = multivariateGaussian x S := by
  by_cases hS : S.PosSemidef
  · apply IsGaussian.ext
    · rw [integral_map (measurable_const_add x).aemeasurable aestronglyMeasurable_id]
      have hid0 : Integrable (fun y : EuclideanSpace ℝ ι ↦ y) (multivariateGaussian 0 S) :=
        (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).integrable one_le_two
      dsimp only [id_eq]
      rw [integral_add (integrable_const x) hid0, integral_const, probReal_univ, one_smul,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian, add_zero]
    · rw [covarianceBilin_map_const_add]; ext u v
      rw [covarianceBilin_multivariateGaussian hS, covarianceBilin_multivariateGaussian hS]
  · rw [multivariateGaussian_of_not_posSemidef 0 hS, multivariateGaussian_of_not_posSemidef x hS,
      Measure.map_dirac' (measurable_const_add x), add_zero]

/-- **Additive convolution bridge**: for any measure `μ` on `EuclideanSpace ℝ ι` and matrix
`S : Matrix ι ι ℝ`, pushing `μ.prod (multivariateGaussian 0 S)` forward under addition `(p.1 + p.2)`
agrees with `μ.bind (fun x ↦ multivariateGaussian x S)`. -/
theorem map_add_prod_multivariateGaussian_zero (μ : Measure (EuclideanSpace ℝ ι))
    (S : Matrix ι ι ℝ) :
    (μ.prod (multivariateGaussian 0 S)).map (fun p ↦ p.1 + p.2) =
      μ.bind (fun x ↦ multivariateGaussian x S) := by
  have hmeas_k : Measurable (fun x : EuclideanSpace ℝ ι ↦ multivariateGaussian x S) :=
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)
  ext s hs
  rw [Measure.map_apply measurable_add hs, Measure.prod_apply (hs.preimage measurable_add),
    Measure.bind_apply hs hmeas_k.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [← map_const_add_multivariateGaussian_zero x S,
    Measure.map_apply (measurable_const_add x) hs]; rfl

private def gaussianShiftKernel (S : Matrix ι ι ℝ) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
  ⟨fun x ↦ multivariateGaussian x S,
    measurable_multivariateGaussian.comp (measurable_id.prodMk measurable_const)⟩

private instance instIsMarkovKernelGaussianShiftKernel (S : Matrix ι ι ℝ) :
    IsMarkovKernel (gaussianShiftKernel S) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian x S))⟩

private lemma inner_inv_smul_one (x : EuclideanSpace ℝ ι) {T : ℝ} (hT : T ≠ 0) :
    2⁻¹ * ⟪x, (T • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin x⟫ = ‖x‖ ^ 2 / (2 * T) := by
  have hinv : (T • (1 : Matrix ι ι ℝ))⁻¹ = T⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hT,
        one_smul])
  have hlin : (T⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin x = T⁻¹ • x := by ext i; simp
  rw [hinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

/-- **Centered-Gaussian forward convolution bound**: for any probability measure `μ` on
`EuclideanSpace ℝ ι` with `MemLp id 2 μ` and any `T > 0`,
`klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1)) (multivariateGaussian 0 (T • 1))` is at most
`ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂μ) / (2 * T))`. -/
theorem klDiv_conv_multivariateGaussian_zero_le {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1)) (multivariateGaussian 0 (T • 1)) ≤
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂μ) / (2 * T)) := by
  have hS : (T • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hT
  have hnorm_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ
  have hcomp := klDiv_comp_same_le_lintegral (μ := μ) (κ := gaussianShiftKernel (T • 1))
    (η := Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (T • 1)))
  rw [Measure.const_comp, measure_univ, one_smul] at hcomp
  refine hcomp.trans_eq ?_
  have hpt : ∀ x, klDiv (gaussianShiftKernel (T • 1) x)
      (Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (T • 1)) x) =
      ENNReal.ofReal (‖x‖ ^ 2 / (2 * T)) := fun x ↦ by
    change klDiv (multivariateGaussian x (T • 1)) (multivariateGaussian 0 (T • 1)) = _
    rw [klDiv_multivariateGaussian_same_cov x 0 hS, zero_sub, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, inner_inv_smul_one x hT.ne']
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hnorm_sq.div_const (2 * T))
    (.of_forall fun _ ↦ by positivity), integral_div]

/-- **Centered-Gaussian reverse convolution bound**: for any probability measure `μ` on
`EuclideanSpace ℝ ι` with `MemLp id 2 μ` and any `T > 0`,
`klDiv (multivariateGaussian 0 (T • 1)) (μ.bind fun x ↦ multivariateGaussian x (T • 1))` is at most
`ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂μ) / (2 * T))`. -/
theorem klDiv_multivariateGaussian_zero_conv_le {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    klDiv (multivariateGaussian 0 (T • 1)) (μ.bind fun x ↦ multivariateGaussian x (T • 1)) ≤
      ENNReal.ofReal ((∫ x, ‖x‖ ^ 2 ∂μ) / (2 * T)) := by
  have hS : (T • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hT
  have hnorm_sq : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hμ
  have hcomp := klDiv_comp_same_le_lintegral (μ := μ)
    (κ := Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (T • 1)))
    (η := gaussianShiftKernel (T • 1))
  rw [Measure.const_comp, measure_univ, one_smul] at hcomp
  refine hcomp.trans_eq ?_
  have hpt : ∀ x, klDiv (Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian 0 (T • 1)) x)
      (gaussianShiftKernel (T • 1) x) = ENNReal.ofReal (‖x‖ ^ 2 / (2 * T)) := fun x ↦ by
    change klDiv (multivariateGaussian 0 (T • 1)) (multivariateGaussian x (T • 1)) = _
    rw [klDiv_multivariateGaussian_same_cov 0 x hS, sub_zero, inner_inv_smul_one x hT.ne']
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hnorm_sq.div_const (2 * T))
    (.of_forall fun _ ↦ by positivity), integral_div]

/-- **Moment-matched Gaussian-convolution relative-entropy bound** (`ℝ≥0∞` form): for any
probability measure `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ` and `T > 0`,
`klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))` against
`multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ + T • 1)` is bounded above by
`ENNReal.ofReal ((1 / 2) * log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι))`. -/
theorem klDiv_conv_multivariateGaussian_le {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))
        (multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ + T • 1)) ≤
      ENNReal.ofReal ((1 / 2) *
        Real.log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι)) := by
  set m := ∫ x, x ∂μ; set S₀ := TauCeti.covMatrix μ
  have hS₁ : (T • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul hT
  have hS₂ : (S₀ + T • 1).PosDef := posDef_covMatrix_add_smul_one hμ hT
  have hcomp := klDiv_comp_same_le_lintegral (μ := μ) (κ := gaussianShiftKernel (T • 1))
    (η := Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian m (S₀ + T • 1)))
  rw [Measure.const_comp, measure_univ, one_smul] at hcomp
  refine hcomp.trans_eq ?_
  let q : EuclideanSpace ℝ ι → ℝ := fun x ↦
    (klDiv (multivariateGaussian x (T • 1)) (multivariateGaussian m (S₀ + T • 1))).toReal
  have hdet₁ : (T • (1 : Matrix ι ι ℝ)).det = T ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  set c₀ : ℝ := Real.log ((S₀ + T • 1).det / T ^ Fintype.card ι) -
    (Fintype.card ι : ℝ) + ((S₀ + T • 1)⁻¹ * (T • 1)).trace
  have hq_eq : q = fun x ↦ 2⁻¹ * (c₀ + ⟪x - m, (S₀ + T • 1)⁻¹.toEuclideanLin (x - m)⟫) :=
    funext fun x ↦ by
      dsimp [q, c₀]; rw [toReal_klDiv_multivariateGaussian x m hS₁ hS₂, hdet₁]
      rw [show m - x = -(x - m) by abel, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hquad_int := integrable_inner_toEuclideanLin_sub_of_memLp_two hμ (S₀ + T • 1)⁻¹ m
  have hq_int : Integrable q μ := by
    rw [hq_eq]; exact ((integrable_const c₀).add hquad_int).const_mul 2⁻¹
  have hpt : ∀ x, klDiv (gaussianShiftKernel (T • 1) x)
      (Kernel.const (EuclideanSpace ℝ ι) (multivariateGaussian m (S₀ + T • 1)) x) =
      ENNReal.ofReal (q x) := fun x ↦
    (ENNReal.ofReal_toReal (klDiv_multivariateGaussian_ne_top hS₁ hS₂)).symm
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hq_int (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  congr 1
  rw [hq_eq, integral_const_mul, integral_add (integrable_const c₀) hquad_int,
    integral_const, probReal_univ, one_smul,
    integral_inner_toEuclideanLin_sub_eq_trace_add hμ hS₂.inv.isHermitian m,
    show (∫ y, y ∂μ) - m = 0 from sub_self m, map_zero, inner_zero_right, add_zero]
  have htrace : ((S₀ + T • 1)⁻¹ * (T • 1)).trace + ((S₀ + T • 1)⁻¹ * S₀).trace =
      (Fintype.card ι : ℝ) := by
    rw [← Matrix.trace_add, ← mul_add, add_comm (T • (1 : Matrix ι ι ℝ)) S₀,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne'), Matrix.trace_one]
  dsimp [c₀]; linarith

/-- Finiteness of relative entropy between the Gaussian convolution
`μ.bind fun x ↦ multivariateGaussian x (T • 1)` and its moment-matched multivariate Gaussian
reference (`0 < T`). -/
theorem klDiv_conv_multivariateGaussian_ne_top {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))
      (multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ + T • 1)) ≠ ∞ :=
  ((klDiv_conv_multivariateGaussian_le hμ hT).trans_lt ENNReal.ofReal_lt_top).ne

/-- Spectral log-determinant identity for the regularized covariance matrix
`TauCeti.covMatrix μ + T • 1`, expressing `log ((S₀ + T • 1).det / T ^ card ι)` as the sum of
`log (((isHermitian_covMatrix μ).eigenvalues i + T) / T)`. -/
theorem log_det_covMatrix_add_smul_div_pow_eq_sum_log {μ : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    Real.log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι) =
      ∑ i : ι, Real.log (((TauCeti.isHermitian_covMatrix μ).eigenvalues i + T) / T) := by
  set A := TauCeti.covMatrix μ
  have hA_herm : A.IsHermitian := TauCeti.isHermitian_covMatrix μ
  have hA_psd : A.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ
  set U := hA_herm.eigenvectorUnitary
  have hdiag_add : Matrix.diagonal (RCLike.ofReal ∘ hA_herm.eigenvalues) +
      T • (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun i ↦ hA_herm.eigenvalues i + T) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hconj : A + T • (1 : Matrix ι ι ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) U
        (Matrix.diagonal (fun i ↦ hA_herm.eigenvalues i + T)) := by
    rw [← hdiag_add, map_add, map_smul, map_one, ← hA_herm.spectral_theorem]
  have hU_mul : (U : Matrix ι ι ℝ) * star (U : Matrix ι ι ℝ) = 1 := (Unitary.mem_iff.mp U.2).2
  have hdet_eq : (A + T • (1 : Matrix ι ι ℝ)).det = ∏ i : ι, (hA_herm.eigenvalues i + T) := by
    rw [hconj, Unitary.conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm, ← Matrix.det_mul, hU_mul, Matrix.det_one, one_mul, Matrix.det_diagonal]
  rw [hdet_eq, show T ^ Fintype.card ι = ∏ _i : ι, T by simp, ← Finset.prod_div_distrib,
    Real.log_prod fun i _ ↦ (div_pos (by linarith [hA_psd.eigenvalues_nonneg i]) hT).ne']

/-- **Moment-matched Gaussian-convolution relative-entropy bound** (real-valued log-determinant
form): for any probability measure `μ` on `EuclideanSpace ℝ ι` with `MemLp id 2 μ` and `T > 0`,
`klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))` against its moment-matched Gaussian has
`.toReal` bounded by `(1 / 2) * log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι)`. -/
theorem toReal_klDiv_conv_multivariateGaussian_le {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    (klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))
        (multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ + T • 1))).toReal ≤
      (1 / 2) * Real.log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι) := by
  have hrhs_nonneg : 0 ≤ (1 / 2) *
      Real.log ((TauCeti.covMatrix μ + T • 1).det / T ^ Fintype.card ι) := by
    rw [log_det_covMatrix_add_smul_div_pow_eq_sum_log hμ hT]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Real.log_nonneg ?_)
    have heig := (TauCeti.posSemidef_covMatrix μ hμ).eigenvalues_nonneg i
    rw [le_div_iff₀ hT]; linarith
  exact ENNReal.toReal_le_of_le_ofReal hrhs_nonneg (klDiv_conv_multivariateGaussian_le hμ hT)

/-- **Moment-matched Gaussian-convolution relative-entropy bound** (eigenvalue-sum form):
for `MemLp id 2 μ` and `T > 0`, the relative entropy of the Gaussian convolution against its
moment-matched Gaussian has `.toReal` at most
`(1 / 2) * ∑ i, log (((isHermitian_covMatrix μ).eigenvalues i + T) / T)`. -/
theorem toReal_klDiv_conv_multivariateGaussian_le_sum_log {μ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) {T : ℝ} (hT : 0 < T) :
    (klDiv (μ.bind fun x ↦ multivariateGaussian x (T • 1))
        (multivariateGaussian (∫ x, x ∂μ) (TauCeti.covMatrix μ + T • 1))).toReal ≤
      (1 / 2) * ∑ i : ι, Real.log (((TauCeti.isHermitian_covMatrix μ).eigenvalues i + T) / T) := by
  rw [← log_det_covMatrix_add_smul_div_pow_eq_sum_log hμ hT]
  exact toReal_klDiv_conv_multivariateGaussian_le hμ hT

end GaussianConvolution

/-! ### 5. Leading-factor calibration on the symmetric Rademacher law -/

section RademacherCalibration

/-- At basepoint `x₀ = 0` and precision `α = 1`, `bolleyVillaniScale rademacherMeasure 0 1` equals
`2 * √(5 / 2)`. -/
@[simp, grind =]
theorem bolleyVillaniScale_rademacherMeasure :
    bolleyVillaniScale rademacherMeasure 0 1 = 2 * Real.sqrt (5 / 2) := by
  have hint : ∫ x, Real.exp (1 * dist x (0 : ℝ) ^ 2) ∂rademacherMeasure = Real.exp 1 := by
    rw [rademacherMeasure_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
        ((integrable_dirac (by simp)).smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    simp only [Real.dist_eq, sub_zero, abs_one, abs_neg, one_pow, mul_one, NNReal.smul_def,
      smul_eq_mul, NNReal.coe_inv, NNReal.coe_ofNat]; ring
  rw [bolleyVillaniScale_def, hint, Real.log_exp]; congr 2; norm_num

/-- Asymmetric two-point perturbation `(49 / 100) • δ₋₁ + (51 / 100) • δ₁` of
`rademacherMeasure` on `ℝ`, witnessing that the leading factor `2` in `bolleyVillaniScale` cannot
be halved to `1`. -/
def bolleyVillaniRademacherPerturbation : Measure ℝ :=
  (49 / 100 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (51 / 100 : ℝ≥0) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `InformationTheory.bolleyVillaniRademacherPerturbation`. -/
theorem bolleyVillaniRademacherPerturbation_def :
    bolleyVillaniRademacherPerturbation =
      (49 / 100 : ℝ≥0) • Measure.dirac (-1 : ℝ) + (51 / 100 : ℝ≥0) • Measure.dirac (1 : ℝ) := by
  rfl

/-- `bolleyVillaniRademacherPerturbation` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureBolleyVillaniRademacherPerturbation :
    IsProbabilityMeasure bolleyVillaniRademacherPerturbation where
  measure_univ := by
    have hsum : (49 / 100 : ℝ≥0) + (51 / 100 : ℝ≥0) = 1 := by ext; norm_num
    rw [bolleyVillaniRademacherPerturbation_def, add_apply, smul_apply, smul_apply,
      measure_univ, measure_univ, ← add_smul, hsum, one_smul]

private lemma bolleyVillaniRademacherPerturbation_singleton_one :
    bolleyVillaniRademacherPerturbation {1} = ENNReal.ofReal (51 / 100) := by
  rw [bolleyVillaniRademacherPerturbation_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, indicator_of_notMem (by norm_num),
    indicator_of_mem (mem_singleton 1)]
  simp only [ENNReal.smul_def, smul_eq_mul, Pi.one_apply, mul_zero, zero_add, mul_one,
    ← ENNReal.ofReal_coe_nnreal]; norm_num

private lemma bolleyVillaniRademacherPerturbation_singleton_neg_one :
    bolleyVillaniRademacherPerturbation {-1} = ENNReal.ofReal (49 / 100) := by
  rw [bolleyVillaniRademacherPerturbation_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, indicator_of_mem (mem_singleton (-1)),
    indicator_of_notMem (by norm_num)]
  simp only [ENNReal.smul_def, smul_eq_mul, Pi.one_apply, mul_one, mul_zero, add_zero,
    ← ENNReal.ofReal_coe_nnreal]; norm_num

private lemma klDiv_bolleyVillaniRademacherPerturbation_ne_top_and_le :
    klDiv bolleyVillaniRademacherPerturbation rademacherMeasure ≠ ∞ ∧
      (klDiv bolleyVillaniRademacherPerturbation rademacherMeasure).toReal ≤ 9 / 40000 := by
  have hac : bolleyVillaniRademacherPerturbation ≪ rademacherMeasure := fun s hs ↦ by
    have hν0 : rademacherMeasure (s ∩ {1, -1}) = 0 := measure_mono_null inter_subset_left hs
    rw [rademacherMeasure_apply
      ((Set.Finite.subset (by simp) inter_subset_right).measurableSet)] at hν0
    have h1 : (1 : ℝ) ∉ s := fun h1s ↦ by
      have hmem : (1 : ℝ) ∈ s ∩ {1, -1} := ⟨h1s, Or.inl rfl⟩; simp [hmem] at hν0
    have hm1 : (-1 : ℝ) ∉ s := fun hm1s ↦ by
      have hmem : (-1 : ℝ) ∈ s ∩ {1, -1} := ⟨hm1s, Or.inr rfl⟩; simp [hmem] at hν0
    rw [bolleyVillaniRademacherPerturbation_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply, Measure.dirac_apply, indicator_of_notMem hm1, indicator_of_notMem h1]
    simp
  let f := llr bolleyVillaniRademacherPerturbation rademacherMeasure
  have hllr_int : Integrable f bolleyVillaniRademacherPerturbation := by
    rw [bolleyVillaniRademacherPerturbation_def]
    exact ((integrable_dirac (by simp)).smul_measure_nnreal).add_measure
      ((integrable_dirac (by simp)).smul_measure_nnreal)
  refine ⟨klDiv_ne_top hac hllr_int, ?_⟩
  have hν1 := rademacherMeasure_singleton_one; have hνm1 := rademacherMeasure_singleton_neg_one
  have hllr_one : f 1 = Real.log (1 + 1 / 50) := by
    dsimp [f]; rw [Measure.llr_eq_log_real_div_real_singleton _ _ 1 (by simp [hν1])
      (by simp [hν1]), Measure.real, Measure.real,
      bolleyVillaniRademacherPerturbation_singleton_one, hν1]; congr 1; norm_num
  have hllr_neg : f (-1) = Real.log (1 - 1 / 50) := by
    dsimp [f]; rw [Measure.llr_eq_log_real_div_real_singleton _ _ (-1) (by simp [hνm1])
      (by simp [hνm1]), Measure.real, Measure.real,
      bolleyVillaniRademacherPerturbation_singleton_neg_one, hνm1]; congr 1; norm_num
  have hkl_val : (klDiv bolleyVillaniRademacherPerturbation rademacherMeasure).toReal =
      (1 / 2) * ((1 - 1 / 50) * Real.log (1 - 1 / 50) +
        (1 + 1 / 50) * Real.log (1 + 1 / 50)) := by
    rw [toReal_klDiv hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right]
    change ∫ x, f x ∂bolleyVillaniRademacherPerturbation = _
    rw [bolleyVillaniRademacherPerturbation_def,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
        ((integrable_dirac (by simp)).smul_measure_nnreal),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac, hllr_neg, hllr_one]
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_div, NNReal.coe_ofNat]; ring
  let q : ℝ → ℝ := fun s ↦ (9 / 8) * s ^ 2 -
    ((1 - s) * Real.log (1 - s) + (1 + s) * Real.log (1 + s))
  have hq_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 5),
      HasDerivAt q ((9 / 4) * s - (Real.log (1 + s) - Real.log (1 - s))) s := fun s hs ↦ by
    have hd0 : HasDerivAt (fun t : ℝ ↦ (9 / 8) * t ^ 2) ((9 / 8) * (2 * s * 1)) s := by
      simpa using (((hasDerivAt_id s).pow 2).const_mul (9 / 8))
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 s := by
      simpa using (hasDerivAt_id s).const_add 1
    convert hd0.sub ((hsub.mul (hsub.log (by linarith [hs.2]))).add
      (hadd.mul (hadd.log (by linarith [hs.1])))) using 1
    have : 1 - s ≠ 0 := by linarith [hs.2]
    have : 1 + s ≠ 0 := by linarith [hs.1]
    field_simp; ring
  have hq_mono : MonotoneOn q (Icc 0 (1 / 5)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 5))
      (fun s hs ↦ (hq_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hq_deriv s (interior_subset hs)).hasDerivWithinAt) fun s hs ↦ ?_
    have hs_mem := interior_subset hs
    have h1s_pos : 0 < 1 - s := by linarith [hs_mem.2]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1s_pos); rw [Real.log_inv] at h
    have hinv : (1 - s)⁻¹ - 1 ≤ (5 / 4) * s := by
      rw [show (1 - s)⁻¹ - 1 = s / (1 - s) by have := h1s_pos.ne'; field_simp; ring,
        div_le_iff₀ h1s_pos]; nlinarith [hs_mem.1, hs_mem.2]
    linarith [Real.log_le_sub_one_of_pos (by linarith [hs_mem.1] : 0 < 1 + s)]
  have hq_eval : 0 ≤ q (1 / 50) := by
    simpa [q] using hq_mono (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 5))
      (by norm_num : (1 / 50 : ℝ) ∈ Icc 0 (1 / 5)) (by norm_num)
  dsimp [q] at hq_eval; rw [hkl_val]; linarith

private lemma one_fifth_le_toReal_wassersteinEDist_rademacherPerturbation :
    (1 / 5 : ℝ) ≤
      (TauCeti.wassersteinEDist 2 bolleyVillaniRademacherPerturbation
        rademacherMeasure).toReal := by
  have hbdd : ∀ (ρ : Measure ℝ), IsProbabilityMeasure ρ → ρ (univ \ ({-1, 1} : Set ℝ)) = 0 →
      TauCeti.HasFiniteMoment 2 ρ := fun ρ _ hρ ↦
    hasFiniteMoment_of_measure_diff_eq_zero_of_dist_le (D := 2) hρ
      (fun x hx y hy ↦ by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]) 2
  have hmeas_d : MeasurableSet (univ \ ({-1, 1} : Set ℝ)) :=
    MeasurableSet.univ.diff ((measurableSet_singleton (-1)).union (measurableSet_singleton 1))
  have hfin : TauCeti.wassersteinEDist 2 bolleyVillaniRademacherPerturbation
      rademacherMeasure ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hbdd _ inferInstance (by rw [bolleyVillaniRademacherPerturbation_def]; simp))).mp
      (hbdd _ inferInstance (by rw [rademacherMeasure_apply hmeas_d]; simp))
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp (TauCeti.le_wassersteinEDist fun π hπ ↦ ?_)
  have hmeas_c : MeasurableSet (({-1, 1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton (-1)).union (measurableSet_singleton 1)).compl
  have hν_c : rademacherMeasure (({-1, 1} : Set ℝ)ᶜ) = 0 := by
    rw [rademacherMeasure_apply hmeas_c]; simp
  have hsub : ({(1 : ℝ)} ×ˢ (univ : Set ℝ)) ⊆
      (({(1 : ℝ)} ×ˢ {(1 : ℝ)}) ∪ ({((1 : ℝ), (-1 : ℝ))} : Set (ℝ × ℝ))) ∪
        ((univ : Set ℝ) ×ˢ (({-1, 1} : Set ℝ)ᶜ)) := by
    rintro ⟨x, y⟩ ⟨hx, -⟩; simp only [mem_singleton_iff] at hx; subst hx
    by_cases hy1 : y = 1
    · exact Or.inl (Or.inl ⟨rfl, hy1⟩)
    · by_cases hym1 : y = -1
      · exact Or.inl (Or.inr (Prod.ext rfl hym1))
      · exact Or.inr ⟨trivial, by simp [hy1, hym1]⟩
  have hν1 : rademacherMeasure {1} = ENNReal.ofReal (50 / 100) := by
    rw [rademacherMeasure_singleton_one, show (50 / 100 : ℝ) = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hineq_mass : ENNReal.ofReal (51 / 100) ≤ ENNReal.ofReal (50 / 100) + π {(1, -1)} := by
    calc ENNReal.ofReal (51 / 100)
        = π ({(1 : ℝ)} ×ˢ univ) := bolleyVillaniRademacherPerturbation_singleton_one.symm.trans
            (hπ.measure_prod_univ (measurableSet_singleton 1)).symm
      _ ≤ (π ({(1 : ℝ)} ×ˢ {(1 : ℝ)}) + π {(1, -1)}) + π (univ ×ˢ (({-1, 1} : Set ℝ)ᶜ)) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add_left (measure_union_le _ _) _))
      _ ≤ ENNReal.ofReal (50 / 100) + π {(1, -1)} := by
          rw [(hπ.measure_univ_prod hmeas_c).trans hν_c, add_zero, ← hν1]
          exact add_le_add_left ((measure_mono (Set.prod_mono (subset_univ _) Subset.rfl)).trans_eq
            (hπ.measure_univ_prod (measurableSet_singleton 1))) _
  have hπ_atom : ENNReal.ofReal (1 / 100) ≤ π {(1, -1)} := by
    by_cases htop : π {(1, -1)} = ∞
    · rw [htop]; exact le_top
    · have h51 : (51 / 100 : ℝ) ≤ 50 / 100 + (π {(1, -1)}).toReal :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hineq_mass.trans_eq (by
          rw [ENNReal.ofReal_add (by norm_num) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]))
      rw [← ENNReal.ofReal_toReal htop]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hcost_sq : ENNReal.ofReal (1 / 5) ^ (2 : ℝ) ≤
      eLpNorm (fun z : ℝ × ℝ ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp,
      TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      show (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) = fun z ↦ edist z.1 z.2 ^ (2 : ℕ) from
        funext fun _ ↦ ENNReal.rpow_two _,
      ← ENNReal.ofReal_pow (by norm_num) 2]
    calc ENNReal.ofReal ((1 / 5 : ℝ) ^ 2)
        = ENNReal.ofReal 4 * ENNReal.ofReal (1 / 100) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
      _ ≤ ENNReal.ofReal 4 * π {(1, -1)} := mul_le_mul_right hπ_atom _
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ 2 ∂π := by
          refine (mul_meas_ge_le_lintegral₀
            (measurable_edist.aemeasurable.pow_const 2) (ENNReal.ofReal 4)).trans' ?_
          refine mul_le_mul_right (measure_mono fun z hz ↦ ?_) _
          rw [mem_singleton_iff.mp hz]; change ENNReal.ofReal 4 ≤ edist (1 : ℝ) (-1) ^ 2
          rw [edist_dist, Real.dist_eq, show |(1 : ℝ) - -1| = 2 by norm_num,
            ← ENNReal.ofReal_pow zero_le_two 2]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  by_contra! hlt; exact not_lt_of_ge hcost_sq (ENNReal.rpow_lt_rpow hlt zero_lt_two)

/-- **Leading-factor sharpness on the Rademacher law**: for
`μ = bolleyVillaniRademacherPerturbation` (`= (49 / 100) • δ₋₁ + (51 / 100) • δ₁`) and
`rademacherMeasure` at `x₀ = 0, α = 1`, replacing `bolleyVillaniScale` by half its value strictly
violates the quadratic Wasserstein–entropy bound. -/
theorem not_toReal_wassersteinEDist_two_le_half_bolleyVillani :
    (bolleyVillaniScale rademacherMeasure 0 1 / 2) *
        (Real.sqrt (klDiv bolleyVillaniRademacherPerturbation rademacherMeasure).toReal +
          ((klDiv bolleyVillaniRademacherPerturbation rademacherMeasure).toReal / 2) ^
            ((1 : ℝ) / 4)) <
      (TauCeti.wassersteinEDist 2 bolleyVillaniRademacherPerturbation
        rademacherMeasure).toReal := by
  have hH_le := klDiv_bolleyVillaniRademacherPerturbation_ne_top_and_le.2
  set H : ℝ := (klDiv bolleyVillaniRademacherPerturbation rademacherMeasure).toReal
  have hsqrtH : Real.sqrt H ≤ 3 / 200 :=
    (Real.sqrt_le_sqrt hH_le).trans_eq
      (by rw [show (9 / 40000 : ℝ) = (3 / 200 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hrpowH : (H / 2) ^ ((1 : ℝ) / 4) ≤ 11 / 100 :=
    (Real.rpow_le_rpow (by positivity) (by linarith : H / 2 ≤ (11 / 100 : ℝ) ^ (4 : ℕ))
      (by norm_num)).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num)
  have hscale_le : bolleyVillaniScale rademacherMeasure 0 1 / 2 ≤ 19 / 12 := by
    rw [bolleyVillaniScale_rademacherMeasure, mul_div_cancel_left₀ _ two_ne_zero,
      show (19 / 12 : ℝ) = Real.sqrt ((19 / 12 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc (bolleyVillaniScale rademacherMeasure 0 1 / 2) *
          (Real.sqrt H + (H / 2) ^ ((1 : ℝ) / 4))
      ≤ (19 / 12) * (3 / 200 + 11 / 100) :=
        mul_le_mul hscale_le (add_le_add hsqrtH hrpowH) (by positivity) (by norm_num)
    _ < 1 / 5 := by norm_num
    _ ≤ (TauCeti.wassersteinEDist 2
          bolleyVillaniRademacherPerturbation rademacherMeasure).toReal :=
        one_fifth_le_toReal_wassersteinEDist_rademacherPerturbation

/-- Existential witness that the prefactor `2` in `bolleyVillaniScale` cannot be halved on
`rademacherMeasure` at `x₀ = 0, α = 1`. -/
theorem exists_toReal_wassersteinEDist_two_gt_half_bolleyVillani :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ klDiv μ rademacherMeasure ≠ ∞ ∧
      (bolleyVillaniScale rademacherMeasure 0 1 / 2) *
          (Real.sqrt (klDiv μ rademacherMeasure).toReal +
            ((klDiv μ rademacherMeasure).toReal / 2) ^ ((1 : ℝ) / 4)) <
        (TauCeti.wassersteinEDist 2 μ rademacherMeasure).toReal :=
  ⟨bolleyVillaniRademacherPerturbation, inferInstance,
    klDiv_bolleyVillaniRademacherPerturbation_ne_top_and_le.1,
    not_toReal_wassersteinEDist_two_le_half_bolleyVillani⟩

end RademacherCalibration

end InformationTheory

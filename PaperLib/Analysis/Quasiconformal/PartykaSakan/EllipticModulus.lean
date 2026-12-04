/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete elliptic integrals, Landen's transformation, and the Hersch--Pfluger distortion bound

This module develops the real-analytic estimates on the Grötzsch modulus
`μ(k) = (π / 2) * K'(k) / K(k)` needed for the boundary distortion of planar
quasiconformal mappings of the unit disk:

1. Exact equality between the two elliptic side integrals of a Schwarz--Christoffel rectangle:
   `completeEllipticK' k = completeEllipticK √(1 - k ^ 2)` for `0 < k < 1`.
2. **Landen's transformation**: for `0 < k < 1` and `k₁ = 2 * √k / (1 + k)`,
   `completeEllipticK k₁ = (1 + k) * completeEllipticK k` and
   `grotzschModulus k = 2 * grotzschModulus k₁`.
3. Elementary asymptotic bounds on `completeEllipticK` and `completeEllipticK'` as `k → 0⁺`,
   yielding `grotzschModulus r + log r = lim_{n → ∞} (2⁻¹ ^ n * log (4 / h^[n] r) + log r)`
   under the descending Landen iteration `h(s) = (s / (1 + √(1 - s ^ 2))) ^ 2`.
4. Monotonicity and upper bound of `r ↦ grotzschModulus r + log r` on `(0, 1)`, and the
   resulting **Hersch--Pfluger distortion inequality**
   `r₂ ≤ 4 ^ (1 - K⁻¹) * r₁ ^ K⁻¹` whenever `grotzschModulus r₁ ≤ K * grotzschModulus r₂`.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS, 2006.
* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed.,
  Springer Grundlehren **126**, 1973, Ch. II, §2.
* G. D. Anderson, M. K. Vamanamurthy, and M. Vuorinen, *Conformal Invariants, Inequalities,
  and Quasiconformal Maps*, Wiley, 1997, Ch. 5 & Ch. 10.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace PaperLib

/-! ## Definitions of complete elliptic integrals and the Grötzsch modulus -/

/-- Complete elliptic integral of the first kind `K(k) = ∫₀¹ dx / √((1 - x²)(1 - k²x²))`. -/
def completeEllipticK (k : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))

/-- Complementary complete elliptic integral `K'(k) = ∫₁^{1/k} dx / √((x² - 1)(1 - k²x²))`. -/
def completeEllipticK' (k : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..k⁻¹, 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))

/-- The Grötzsch ring modulus `μ(k) = (π / 2) * K'(k) / K(k)` for `0 < k < 1`. -/
def grotzschModulus (k : ℝ) : ℝ :=
  (π / 2) * completeEllipticK' k / completeEllipticK k

/-- Unfolding identity for `completeEllipticK`. -/
theorem completeEllipticK_def (k : ℝ) :
    completeEllipticK k = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by rfl

/-- Unfolding identity for `completeEllipticK'`. -/
theorem completeEllipticK'_def (k : ℝ) :
    completeEllipticK' k = ∫ x in (1 : ℝ)..k⁻¹, 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2)) := by rfl

/-- Unfolding identity for `grotzschModulus`. -/
theorem grotzschModulus_def (k : ℝ) :
    grotzschModulus k = (π / 2) * completeEllipticK' k / completeEllipticK k := by rfl

/-- The descending Landen map `h(r) = (r / (1 + √(1 - r²)))²` on `(0, 1)`. -/
def landenStep (r : ℝ) : ℝ :=
  (r / (1 + √(1 - r ^ 2))) ^ 2

/-! ## Integrability and positivity of `completeEllipticK` -/

private lemma intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun x : ℝ ↦ 1 / √(1 - x ^ 2)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
      (a := (0 : ℝ)) (b := 1)
    simpa [sub_zero] using (h.comp_sub_left 1).symm
  refine h1.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  have hle : 1 - x ≤ (1 - x) * (1 + x) := by nlinarith [hx.1, hx.2]
  have hsq : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hsq]
  rcases eq_or_lt_of_le h1x with h0 | hpos
  · simp [← h0]
  · rw [one_div, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt hle)

private lemma integral_inv_sqrt_one_sub_sq_zero_one :
    ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 2) = π / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    Real.continuous_arcsin.continuousOn
    (fun x hx ↦ by
      have h1 : x ≠ -1 := by linarith [hx.1]
      have h2 : x ≠ 1 := by linarith [hx.2]
      exact Real.hasDerivAt_arcsin h1 h2)
    intervalIntegrable_inv_sqrt_one_sub_sq
  simpa [Real.arcsin_one, Real.arcsin_zero] using h

/-- At modulus `k = 0`, the complete elliptic integral of the first kind equals `π / 2`. -/
@[simp]
theorem completeEllipticK_zero : completeEllipticK 0 = π / 2 := by
  simpa [completeEllipticK] using integral_inv_sqrt_one_sub_sq_zero_one

/-- The descending Landen step fixes `0`. -/
@[simp]
theorem landenStep_zero : landenStep 0 = 0 := by
  simp [landenStep]

private lemma intervalIntegrable_completeEllipticK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) volume 0 1 := by
  have hk' : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  refine (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul (1 / √(1 - k ^ 2))).mono_fun'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le zero_le_one] at hx
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hkx : 1 - k ^ 2 ≤ 1 - k ^ 2 * x ^ 2 := by nlinarith [hx.1, hx.2, sq_nonneg k]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sqrt_mul h1x]
  rcases eq_or_lt_of_le h1x with h0 | hpos
  · simp [← h0]
  · rw [one_div, mul_inv, mul_comm, one_div, one_div]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ hk' (Real.sqrt_le_sqrt hkx)) (by positivity)

private lemma intervalIntegrable_completeEllipticK' {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) volume 1 k⁻¹ := by
  have h1 : 1 < k⁻¹ := (one_lt_inv₀ hk0).mpr hk1
  have hmid : 1 < (1 + k⁻¹) / 2 := by linarith
  have hmid2 : (1 + k⁻¹) / 2 < k⁻¹ := by linarith
  set m := (1 + k⁻¹) / 2
  have hleft : IntervalIntegrable
      (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) volume 1 m := by
    have hbase : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ (-(1 / 2 : ℝ))) volume 1 m := by
      have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := (0 : ℝ)) (b := m - 1)
      simpa using h.comp_sub_right 1
    have hcm : 0 < 1 - k ^ 2 * m ^ 2 := by
      have hkm : k * m < 1 := by
        calc k * m < k * k⁻¹ := mul_lt_mul_of_pos_left hmid2 hk0
          _ = 1 := mul_inv_cancel₀ hk0.ne'
      nlinarith [mul_pos hk0 (by linarith : 0 < m)]
    refine (hbase.const_mul (1 / √(1 - k ^ 2 * m ^ 2))).mono_fun'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hmid.le] at hx
    have hx1 : 0 < x - 1 := by linarith [hx.1]
    have hle1 : x - 1 ≤ x ^ 2 - 1 := by nlinarith [hx.1]
    have hle2 : 1 - k ^ 2 * m ^ 2 ≤ 1 - k ^ 2 * x ^ 2 := by
      have hxm : x ^ 2 ≤ m ^ 2 := by nlinarith [hx.1, hx.2]
      nlinarith [mul_le_mul_of_nonneg_left hxm (sq_nonneg k)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.sqrt_mul (by linarith), one_div, mul_inv, one_div,
      Real.rpow_neg hx1.le, ← Real.sqrt_eq_rpow, mul_comm (√(1 - k ^ 2 * m ^ 2))⁻¹]
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hx1) (Real.sqrt_le_sqrt hle1))
      (inv_anti₀ (Real.sqrt_pos.mpr hcm) (Real.sqrt_le_sqrt hle2))
      (by positivity) (by positivity)
  have hright : IntervalIntegrable
      (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) volume m k⁻¹ := by
    have hbase : IntervalIntegrable (fun x : ℝ ↦ (k⁻¹ - x) ^ (-(1 / 2 : ℝ))) volume m k⁻¹ := by
      have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
        (a := (0 : ℝ)) (b := k⁻¹ - m)
      simpa using (h.comp_sub_left k⁻¹).symm
    have hcm : 0 < (m ^ 2 - 1) * k ^ 2 :=
      mul_pos (by nlinarith) (sq_pos_of_pos hk0)
    refine (hbase.const_mul (1 / √((m ^ 2 - 1) * k ^ 2))).mono_fun'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hmid2.le] at hx
    have hkx : 0 ≤ k⁻¹ - x := by linarith [hx.2]
    have hfact : 1 - k ^ 2 * x ^ 2 = k ^ 2 * (k⁻¹ - x) * (k⁻¹ + x) := by
      field_simp [hk0.ne']; ring
    have hge : k ^ 2 * (k⁻¹ - x) ≤ 1 - k ^ 2 * x ^ 2 := by
      rw [hfact]
      have h1x : 1 ≤ k⁻¹ + x := by linarith [hx.1, hmid]
      have hnn : 0 ≤ k ^ 2 * (k⁻¹ - x) := by positivity
      nlinarith
    have hxm : m ^ 2 - 1 ≤ x ^ 2 - 1 := by nlinarith [hx.1, hmid]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rcases eq_or_lt_of_le hkx with h0 | hpos
    · have hx_eq : x = k⁻¹ := by linarith
      rw [hx_eq, inv_pow, mul_inv_cancel₀ (sq_pos_of_pos hk0).ne', sub_self, mul_zero,
        Real.sqrt_zero, div_zero, sub_self, Real.zero_rpow (by norm_num), mul_zero]
    · rw [one_div, one_div, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow,
        ← mul_inv, ← Real.sqrt_mul hcm.le]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos hcm hpos))
        (Real.sqrt_le_sqrt (by
          have hx1 : 0 ≤ x ^ 2 - 1 := by nlinarith [hx.1, hmid]
          have h1' : (m ^ 2 - 1) * (k ^ 2 * (k⁻¹ - x)) ≤ (x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2) :=
            mul_le_mul hxm hge (by positivity) hx1
          linarith))
  exact hleft.trans hright

/-- Elementary lower bound `π / 2 ≤ K(k)` for `0 < k < 1`. -/
theorem pi_div_two_le_completeEllipticK {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    π / 2 ≤ completeEllipticK k := by
  rw [completeEllipticK, ← integral_inv_sqrt_one_sub_sq_zero_one]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one
    intervalIntegrable_inv_sqrt_one_sub_sq (intervalIntegrable_completeEllipticK hk0 hk1) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hkx1 : 1 - k ^ 2 * x ^ 2 ≤ 1 := by nlinarith [sq_nonneg (k * x)]
  have hkx0 : 0 < 1 - k ^ 2 * x ^ 2 := by nlinarith [hx.1, hx.2, sq_nonneg k]
  rw [Real.sqrt_mul h1x.le, one_div, one_div]
  refine inv_anti₀ (mul_pos (Real.sqrt_pos.mpr h1x) (Real.sqrt_pos.mpr hkx0)) ?_
  calc √(1 - x ^ 2) * √(1 - k ^ 2 * x ^ 2)
      ≤ √(1 - x ^ 2) * 1 := by
        gcongr
        simpa using Real.sqrt_le_sqrt hkx1
    _ = √(1 - x ^ 2) := mul_one _

/-- Elementary upper bound `K(k) ≤ (π / 2) / √(1 - k²)` for `0 < k < 1`. -/
theorem completeEllipticK_le_pi_div_two_sqrt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    completeEllipticK k ≤ π / 2 / √(1 - k ^ 2) := by
  have hk' : 0 < √(1 - k ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  rw [completeEllipticK, div_eq_mul_inv, mul_comm, ← integral_inv_sqrt_one_sub_sq_zero_one,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_ae_restrict zero_le_one
    (intervalIntegrable_completeEllipticK hk0 hk1)
    (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul _) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hkx : 1 - k ^ 2 ≤ 1 - k ^ 2 * x ^ 2 := by nlinarith [hx.1, hx.2, sq_nonneg k]
  rw [Real.sqrt_mul h1x.le, one_div, one_div, mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hk' (Real.sqrt_le_sqrt hkx)) (by positivity)

theorem completeEllipticK_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < completeEllipticK k :=
  lt_of_lt_of_le (by positivity) (pi_div_two_le_completeEllipticK hk0 hk1)

/-! ## Relation `K'(k) = K(√(1 - k²))` -/

/-- The complementary elliptic integral equals `K(√(1 - k²))` for `0 < k < 1`. -/
theorem completeEllipticK'_eq_completeEllipticK_sqrt {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    completeEllipticK' k = completeEllipticK √(1 - k ^ 2) := by
  set k' := √(1 - k ^ 2)
  have hk'sq : k' ^ 2 = 1 - k ^ 2 := Real.sq_sqrt (by nlinarith)
  have hk'0 : 0 < k' := Real.sqrt_pos.mpr (by nlinarith)
  have hk'1 : k' < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  have h1k : 1 < k⁻¹ := (one_lt_inv₀ hk0).mpr hk1
  let φ : ℝ → ℝ := fun t ↦ 1 / √(1 - k' ^ 2 * t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ k' ^ 2 * t / (1 - k' ^ 2 * t ^ 2) ^ (3 / 2 : ℝ)
  have hsub : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      ∫ x in φ ε..φ (1 - ε), 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2)) =
        ∫ t in ε..(1 - ε), 1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2)) := by
    intro ε hε
    have hab : ε ≤ 1 - ε := by linarith [hε.2]
    have hden_pos : ∀ t ∈ Icc ε (1 - ε), 0 < 1 - k' ^ 2 * t ^ 2 := fun t ht ↦ by
      have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by linarith [hε.1])
      nlinarith [sq_nonneg k', sq_nonneg t]
    have hderiv : ∀ t ∈ uIcc ε (1 - ε), HasDerivAt φ (φ' t) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have hd : 0 < 1 - k' ^ 2 * t ^ 2 := hden_pos t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - k' ^ 2 * s ^ 2) (-(2 * k' ^ 2 * t)) t := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow 2 t).const_mul (k' ^ 2)).const_sub 1
      have h2 := HasDerivAt.rpow_const h1 (p := -(1 / 2 : ℝ)) (Or.inl hd.ne')
      have heq : φ =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - k' ^ 2 * s ^ 2) ^ (-(1 / 2 : ℝ)) := by
        have hcont_t : ContinuousAt (fun s : ℝ ↦ 1 - k' ^ 2 * s ^ 2) t :=
          continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))
        filter_upwards [hcont_t.eventually (isOpen_Ioi.mem_nhds hd)] with s hs
        have hs' : 0 ≤ 1 - k' ^ 2 * s ^ 2 := le_of_lt hs
        simp only [φ, one_div]
        rw [Real.rpow_neg hs', Real.sqrt_eq_rpow, one_div]
      refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
      have hpow : (1 - k' ^ 2 * t ^ 2) ^ (-(1 / 2 : ℝ) - 1) =
          ((1 - k' ^ 2 * t ^ 2) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hd.le]
      rw [hpow]
      simp only [φ']
      ring
    have hφ'_cont : ContinuousOn φ' (uIcc ε (1 - ε)) := by
      rw [uIcc_of_le hab]
      refine ContinuousOn.div (by fun_prop)
        (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (hden_pos t ht).ne')
        fun t ht ↦ (Real.rpow_pos_of_pos (hden_pos t ht) _).ne'
    have hf_cont : ContinuousOn (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2)))
        (φ '' uIcc ε (1 - ε)) := by
      rw [uIcc_of_le hab]
      rintro x ⟨t, ht, rfl⟩
      have hdt := hden_pos t ht
      have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by linarith [hε.1])
      have h1 : 0 < (φ t) ^ 2 - 1 := by
        simp only [φ, one_div, inv_pow, Real.sq_sqrt hdt.le]
        rw [sub_pos, one_lt_inv₀ hdt]
        nlinarith [sq_pos_of_pos hk'0, sq_pos_of_pos ht0]
      have h2 : 0 < 1 - k ^ 2 * (φ t) ^ 2 := by
        simp only [φ, one_div, inv_pow, Real.sq_sqrt hdt.le]
        rw [sub_pos, mul_inv_lt_iff₀ hdt]
        have ht2 : t ^ 2 < 1 := by nlinarith
        have : k' ^ 2 * t ^ 2 < k' ^ 2 := by nlinarith [sq_pos_of_pos hk'0]
        nlinarith [hk'sq]
      exact (ContinuousAt.div continuousAt_const
        (((continuousAt_id.pow 2).sub continuousAt_const).mul
          (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))).sqrt
        (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne').continuousWithinAt
    have hφ_cont : ContinuousOn φ (uIcc ε (1 - ε)) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_comp_mul_deriv'' hφ_cont
      (fun t ht ↦ (hderiv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt) hφ'_cont hf_cont]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    have hdt := hden_pos t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (by linarith [hε.1])
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hφsq : (φ t) ^ 2 = (1 - k' ^ 2 * t ^ 2)⁻¹ := by
      simp only [φ, one_div, inv_pow, Real.sq_sqrt hdt.le]
    have hx1 : (φ t) ^ 2 - 1 = k' ^ 2 * t ^ 2 / (1 - k' ^ 2 * t ^ 2) := by
      rw [hφsq]; field_simp [hdt.ne']; ring
    have hxk : 1 - k ^ 2 * (φ t) ^ 2 = k' ^ 2 * (1 - t ^ 2) / (1 - k' ^ 2 * t ^ 2) := by
      rw [hφsq]; field_simp [hdt.ne']; nlinarith [hk'sq]
    have hprod : ((φ t) ^ 2 - 1) * (1 - k ^ 2 * (φ t) ^ 2) =
        (k' ^ 2 * t) ^ 2 * (1 - t ^ 2) / (1 - k' ^ 2 * t ^ 2) ^ 2 := by
      rw [hx1, hxk]; field_simp [hdt.ne']
    have hsqrt : √(((φ t) ^ 2 - 1) * (1 - k ^ 2 * (φ t) ^ 2)) =
        k' ^ 2 * t * √(1 - t ^ 2) / (1 - k' ^ 2 * t ^ 2) := by
      rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity), Real.sqrt_sq hdt.le]
    have hrpow : (1 - k' ^ 2 * t ^ 2) ^ (3 / 2 : ℝ) =
        (1 - k' ^ 2 * t ^ 2) * √(1 - k' ^ 2 * t ^ 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hdt, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    dsimp only [Function.comp_apply]
    rw [hsqrt, show φ' t = k' ^ 2 * t / ((1 - k' ^ 2 * t ^ 2) * √(1 - k' ^ 2 * t ^ 2)) by
      simp only [φ', hrpow], Real.sqrt_mul h1t.le]
    have hne1 : k' ^ 2 * t ≠ 0 := by positivity
    have hne2 : √(1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
    have hne3 : √(1 - k' ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdt).ne'
    have hne4 : 1 - k' ^ 2 * t ^ 2 ≠ 0 := hdt.ne'
    field_simp
  have hφ0 : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt φ 0 := by
      refine ContinuousAt.div continuousAt_const
        ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).sqrt) ?_
      simp
    simpa [φ] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hφ1 : Tendsto (fun ε ↦ φ (1 - ε)) (𝓝[>] 0) (𝓝 k⁻¹) := by
    have hsub1 : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    have hc : ContinuousAt φ 1 := by
      refine ContinuousAt.div continuousAt_const
        ((continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))).sqrt) ?_
      rw [one_pow, mul_one, hk'sq, sub_sub_cancel, Real.sqrt_sq hk0.le]
      exact hk0.ne'
    have hval : φ 1 = k⁻¹ := by
      simp only [φ, one_pow, mul_one, hk'sq, sub_sub_cancel, Real.sqrt_sq hk0.le, one_div]
    exact hval ▸ hc.tendsto.comp hsub1
  have hLHS : Tendsto (fun ε ↦ ∫ x in φ ε..φ (1 - ε),
      1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) (𝓝[>] 0) (𝓝 (completeEllipticK' k)) := by
    have hint := intervalIntegrable_completeEllipticK' hk0 hk1
    have hcont : ContinuousOn
        (fun x ↦ ∫ t in (1 : ℝ)..x, 1 / √((t ^ 2 - 1) * (1 - k ^ 2 * t ^ 2))) (Icc 1 k⁻¹) := by
      have hintIcc : IntegrableOn
          (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) (uIcc 1 k⁻¹) volume := by
        rw [uIcc_of_le h1k.le]
        exact hint.1.congr_set_ae Ioc_ae_eq_Icc.symm
      simpa [uIcc_of_le h1k.le] using
        intervalIntegral.continuousOn_primitive_interval (a := (1 : ℝ)) (b := k⁻¹) hintIcc
    have hmem_l : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ ε ∈ Icc 1 k⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hd : 0 < 1 - k' ^ 2 * ε ^ 2 := by nlinarith [hε.1, hε.2, sq_nonneg k']
      have hle1 : 1 - k' ^ 2 * ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg (k' * ε)]
      have hge : k ^ 2 ≤ 1 - k' ^ 2 * ε ^ 2 := by
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        nlinarith [hk'sq, mul_le_mul_of_nonneg_left hε2 (sq_nonneg k')]
      refine ⟨?_, ?_⟩
      · simp only [φ, one_div, one_le_inv₀ (Real.sqrt_pos.mpr hd)]
        simpa using Real.sqrt_le_sqrt hle1
      · simp only [φ, one_div]
        rw [inv_le_inv₀ (Real.sqrt_pos.mpr hd) hk0, ← Real.sqrt_sq hk0.le]
        exact Real.sqrt_le_sqrt hge
    have hmem_r : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (1 - ε) ∈ Icc 1 k⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hd : 0 < 1 - k' ^ 2 * (1 - ε) ^ 2 := by nlinarith [hε.1, hε.2, sq_nonneg k']
      have hle1 : 1 - k' ^ 2 * (1 - ε) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (k' * (1 - ε))]
      have hge : k ^ 2 ≤ 1 - k' ^ 2 * (1 - ε) ^ 2 := by
        have hε2 : (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        nlinarith [hk'sq, mul_le_mul_of_nonneg_left hε2 (sq_nonneg k')]
      refine ⟨?_, ?_⟩
      · simp only [φ, one_div, one_le_inv₀ (Real.sqrt_pos.mpr hd)]
        simpa using Real.sqrt_le_sqrt hle1
      · simp only [φ, one_div]
        rw [inv_le_inv₀ (Real.sqrt_pos.mpr hd) hk0, ← Real.sqrt_sq hk0.le]
        exact Real.sqrt_le_sqrt hge
    have hφ0' : Tendsto φ (𝓝[>] 0) (𝓝[Icc 1 k⁻¹] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ0 hmem_l
    have hφ1' : Tendsto (fun ε ↦ φ (1 - ε)) (𝓝[>] 0) (𝓝[Icc 1 k⁻¹] k⁻¹) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ1 hmem_r
    have hsplit : (fun ε ↦ ∫ x in φ ε..φ (1 - ε),
        1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) =ᶠ[𝓝[>] 0]
        fun ε ↦ (∫ x in (1 : ℝ)..φ (1 - ε), 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) -
          (∫ x in (1 : ℝ)..φ ε, 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) := by
      filter_upwards [hmem_l, hmem_r] with ε hl hr
      have hint1 : IntervalIntegrable
          (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) volume 1 (φ ε) :=
        hint.mono_set (by rw [uIcc_of_le hl.1, uIcc_of_le h1k.le]; exact Icc_subset_Icc_right hl.2)
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) volume (φ ε) (φ (1 - ε)) :=
        hint.mono_set (by
          rw [uIcc_of_le h1k.le]
          exact uIcc_subset_Icc hl hr)
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    refine Filter.Tendsto.congr' hsplit.symm ?_
    have ht1 := (hcont k⁻¹ ⟨h1k.le, le_rfl⟩).tendsto.comp hφ1'
    have ht0 := (hcont 1 ⟨le_rfl, h1k.le⟩).tendsto.comp hφ0'
    simpa [completeEllipticK'] using ht1.sub ht0
  have hRHS : Tendsto (fun ε ↦ ∫ t in ε..(1 - ε),
      1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2))) (𝓝[>] 0) (𝓝 (completeEllipticK k')) := by
    have hint := intervalIntegrable_completeEllipticK hk'0 hk'1
    have hcont : ContinuousOn
        (fun x ↦ ∫ t in (0 : ℝ)..x, 1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2))) (Icc 0 1) := by
      have hintIcc : IntegrableOn
          (fun x : ℝ ↦ 1 / √((1 - x ^ 2) * (1 - k' ^ 2 * x ^ 2))) (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact hint.1.congr_set_ae Ioc_ae_eq_Icc.symm
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hintIcc
    have h0' : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using ⟨hε.1.le, hε.2.le⟩)
    have h1_nhds : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
    have h1' : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] 0) (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1_nhds
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε using
          ⟨by linarith [hε.2], by linarith [hε.1]⟩)
    have hsplit : (fun ε ↦ ∫ t in ε..(1 - ε),
        1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2))) =ᶠ[𝓝[>] 0]
        fun ε ↦ (∫ t in (0 : ℝ)..(1 - ε), 1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2))) -
          (∫ t in (0 : ℝ)..ε, 1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have hint1 := hint.mono_set (by
        rw [uIcc_of_le hε.1.le, uIcc_of_le zero_le_one]
        exact Icc_subset_Icc_right (by linarith [hε.2]))
      have hint2 := hint.mono_set (by
        rw [uIcc_of_le (by linarith [hε.2] : ε ≤ 1 - ε), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc hε.1.le (by linarith [hε.1]))
      linarith [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    refine Filter.Tendsto.congr' hsplit.symm ?_
    have ht1 := (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h1'
    have ht0 := (hcont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h0'
    simpa [completeEllipticK] using ht1.sub ht0
  have heq : (fun ε ↦ ∫ x in φ ε..φ (1 - ε), 1 / √((x ^ 2 - 1) * (1 - k ^ 2 * x ^ 2))) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ t in ε..(1 - ε), 1 / √((1 - t ^ 2) * (1 - k' ^ 2 * t ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε using hsub ε hε
  exact tendsto_nhds_unique hLHS (hRHS.congr' heq.symm)

theorem completeEllipticK'_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < completeEllipticK' k := by
  rw [completeEllipticK'_eq_completeEllipticK_sqrt hk0 hk1]
  refine completeEllipticK_pos (Real.sqrt_pos.mpr (by nlinarith)) ?_
  calc √(1 - k ^ 2) < √1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
    _ = 1 := Real.sqrt_one

theorem grotzschModulus_pos {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    0 < grotzschModulus k := by
  unfold grotzschModulus
  have h1 := completeEllipticK_pos hk0 hk1
  have h2 := completeEllipticK'_pos hk0 hk1
  positivity

/-! ## Landen's transformation -/

/-- **Landen's transformation** for the complete elliptic integral of the first kind:
for `0 < k < 1`, `K(2√k / (1 + k)) = (1 + k) K(k)`. -/
theorem completeEllipticK_landen {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    completeEllipticK (2 * √k / (1 + k)) = (1 + k) * completeEllipticK k := by
  set k₁ := 2 * √k / (1 + k)
  have hk₁0 : 0 < k₁ := by positivity
  have hk₁1 : k₁ < 1 := by
    rw [div_lt_one (by linarith)]
    have : 0 < (1 - √k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by
      have : √k < 1 := by simpa using Real.sqrt_lt_sqrt hk0.le hk1
      linarith))
    nlinarith [Real.sq_sqrt hk0.le]
  let u : ℝ → ℝ := fun x ↦ (1 + k) * x / (1 + k * x ^ 2)
  let u' : ℝ → ℝ := fun x ↦ (1 + k) * (1 - k * x ^ 2) / (1 + k * x ^ 2) ^ 2
  have hsub : ∀ b ∈ Ioo (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..u b, 1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2)) =
        (1 + k) * ∫ x in (0 : ℝ)..b, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by
    intro b hb
    have hden_pos : ∀ x ∈ Icc (0 : ℝ) b, 0 < 1 + k * x ^ 2 := fun x _ ↦ by positivity
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) b, HasDerivAt u (u' x) x := by
      intro x hx
      rw [uIcc_of_le hb.1.le] at hx
      have hnum : HasDerivAt (fun s : ℝ ↦ (1 + k) * s) (1 + k) x := by
        simpa using (hasDerivAt_id x).const_mul (1 + k)
      have hden : HasDerivAt (fun s : ℝ ↦ 1 + k * s ^ 2) (2 * k * x) x := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow 2 x).const_mul k).const_add 1
      refine (hnum.div hden (hden_pos x hx).ne').congr_deriv ?_
      simp only [u']; ring
    have hu'_cont : ContinuousOn u' (uIcc 0 b) := by
      rw [uIcc_of_le hb.1.le]
      exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
        (sq_pos_of_pos (hden_pos x hx)).ne'
    have hf_cont : ContinuousOn (fun y : ℝ ↦ 1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2)))
        (u '' uIcc 0 b) := by
      rw [uIcc_of_le hb.1.le]
      rintro y ⟨x, hx, rfl⟩
      have hdx := hden_pos x hx
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hb.2
      have h1u : 0 < 1 - (u x) ^ 2 := by
        have h : 1 - (u x) ^ 2 = (1 - x ^ 2) * (1 - k ^ 2 * x ^ 2) / (1 + k * x ^ 2) ^ 2 := by
          simp only [u]; field_simp [hdx.ne']; ring
        rw [h]
        have h1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
        have h2 : 0 < 1 - k ^ 2 * x ^ 2 := by nlinarith [hx.1, sq_nonneg k]
        positivity
      have hku : 0 < 1 - k₁ ^ 2 * (u x) ^ 2 := by
        have h : 1 - k₁ ^ 2 * (u x) ^ 2 = (1 - k * x ^ 2) ^ 2 / (1 + k * x ^ 2) ^ 2 := by
          simp only [u, k₁]
          have hsq : (2 * √k / (1 + k)) ^ 2 = 4 * k / (1 + k) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; norm_num
          rw [hsq]
          have h1k : 1 + k ≠ 0 := by linarith
          field_simp [hdx.ne']; ring
        rw [h]
        have hpos : 0 < 1 - k * x ^ 2 := by nlinarith [hx.1]
        positivity
      exact (ContinuousAt.div continuousAt_const
        (((continuousAt_const.sub (continuousAt_id.pow 2)).mul
          (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))).sqrt)
        (Real.sqrt_pos.mpr (mul_pos h1u hku)).ne').continuousWithinAt
    have hu0 : u 0 = 0 := by simp [u]
    have hu_cont : ContinuousOn u (uIcc 0 b) :=
      fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    have hcomp := intervalIntegral.integral_comp_mul_deriv''
      (f := u) (f' := u')
      (g := fun y : ℝ ↦ 1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2)))
      hu_cont (fun x hx ↦ (hderiv x (Ioo_subset_Icc_self hx)).hasDerivWithinAt) hu'_cont hf_cont
    rw [hu0] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul (1 + k)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hb.1.le] at hx
    have hdx := hden_pos x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hb.2
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1]
    have hkx : 0 < 1 - k ^ 2 * x ^ 2 := by nlinarith [hx.1, sq_nonneg k]
    have h1kx : 0 < 1 - k * x ^ 2 := by nlinarith [hx.1]
    have h1u : 1 - (u x) ^ 2 = (1 - x ^ 2) * (1 - k ^ 2 * x ^ 2) / (1 + k * x ^ 2) ^ 2 := by
      simp only [u]; field_simp [hdx.ne']; ring
    have hku : 1 - k₁ ^ 2 * (u x) ^ 2 = (1 - k * x ^ 2) ^ 2 / (1 + k * x ^ 2) ^ 2 := by
      simp only [u, k₁]
      have hsq : (2 * √k / (1 + k)) ^ 2 = 4 * k / (1 + k) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; norm_num
      rw [hsq]
      have h1k : 1 + k ≠ 0 := by linarith
      field_simp [hdx.ne']; ring
    have hprod : (1 - (u x) ^ 2) * (1 - k₁ ^ 2 * (u x) ^ 2) =
        ((1 - k * x ^ 2) / (1 + k * x ^ 2) ^ 2) ^ 2 * ((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by
      rw [h1u, hku]; ring
    dsimp only [Function.comp_apply]
    rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    simp only [u']
    have hne1 : 1 - k * x ^ 2 ≠ 0 := h1kx.ne'
    have hne2 : 1 + k * x ^ 2 ≠ 0 := hdx.ne'
    have hne3 : √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) ≠ 0 :=
      (Real.sqrt_pos.mpr (mul_pos h1x hkx)).ne'
    field_simp
  have hu1 : Tendsto u (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt u 1 := ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
    have hval : u 1 = 1 := by simp only [u, mul_one, one_pow]; exact div_self (by linarith)
    simpa [hval] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  have humem : ∀ᶠ b in 𝓝[<] (1 : ℝ), u b ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
    have hb0 : 0 < b := hb.1
    have hdb : 0 < 1 + k * b ^ 2 := by positivity
    refine ⟨by simp only [u]; positivity, ?_⟩
    simp only [u]
    rw [div_le_one hdb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.le)
      (by nlinarith [hb.1, hb.2, hk0, hk1] : 0 ≤ 1 - k * b)]
  have hLHS : Tendsto (fun b ↦ ∫ y in (0 : ℝ)..u b,
      1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2))) (𝓝[<] 1) (𝓝 (completeEllipticK k₁)) := by
    have hcont : ContinuousOn
        (fun x ↦ ∫ y in (0 : ℝ)..x, 1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2))) (Icc 0 1) := by
      have hintIcc : IntegrableOn
          (fun x : ℝ ↦ 1 / √((1 - x ^ 2) * (1 - k₁ ^ 2 * x ^ 2))) (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact (intervalIntegrable_completeEllipticK hk₁0 hk₁1).1.congr_set_ae Ioc_ae_eq_Icc.symm
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hintIcc
    exact (hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu1 humem)
  have hRHS : Tendsto (fun b ↦ (1 + k) * ∫ x in (0 : ℝ)..b,
      1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) (𝓝[<] 1) (𝓝 ((1 + k) * completeEllipticK k)) := by
    have hcont : ContinuousOn
        (fun x ↦ ∫ t in (0 : ℝ)..x, 1 / √((1 - t ^ 2) * (1 - k ^ 2 * t ^ 2))) (Icc 0 1) := by
      have hintIcc : IntegrableOn
          (fun x : ℝ ↦ 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2))) (uIcc 0 1) volume := by
        rw [uIcc_of_le zero_le_one]
        exact (intervalIntegrable_completeEllipticK hk0 hk1).1.congr_set_ae Ioc_ae_eq_Icc.symm
      simpa [uIcc_of_le zero_le_one] using
        intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := 1) hintIcc
    have hmem : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb using ⟨hb.1.le, hb.2.le⟩
    exact tendsto_const_nhds.mul ((hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) hmem))
  have heq : (fun b ↦ ∫ y in (0 : ℝ)..u b, 1 / √((1 - y ^ 2) * (1 - k₁ ^ 2 * y ^ 2))) =ᶠ[𝓝[<] 1]
      fun b ↦ (1 + k) * ∫ x in (0 : ℝ)..b, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb using hsub b hb
  exact tendsto_nhds_unique hLHS (hRHS.congr' heq.symm)

/-- **Landen's transformation for the Grötzsch modulus**:
for `0 < k < 1`, `μ(k) = 2 * μ(2√k / (1 + k))`. -/
theorem grotzschModulus_eq_two_mul_landen {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    grotzschModulus k = 2 * grotzschModulus (2 * √k / (1 + k)) := by
  set k₁ := 2 * √k / (1 + k)
  set k₁' := (1 - k) / (1 + k)
  have hk₁0 : 0 < k₁ := by positivity
  have hk₁1 : k₁ < 1 := by
    rw [div_lt_one (by linarith)]
    have : 0 < (1 - √k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by
      have : √k < 1 := by simpa using Real.sqrt_lt_sqrt hk0.le hk1
      linarith))
    nlinarith [Real.sq_sqrt hk0.le]
  have hk₁'0 : 0 < k₁' := div_pos (by linarith) (by linarith)
  have hk₁'1 : k₁' < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1k : 1 + k ≠ 0 := by linarith
  have hsqrt_k₁ : √(1 - k₁ ^ 2) = k₁' := by
    have hsq : 1 - k₁ ^ 2 = k₁' ^ 2 := by
      simp only [k₁, k₁']
      have h : (2 * √k / (1 + k)) ^ 2 = 4 * k / (1 + k) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hk0.le]; norm_num
      rw [h]; field_simp [h1k]; ring
    rw [hsq, Real.sqrt_sq hk₁'0.le]
  have hdual : 2 * √k₁' / (1 + k₁') = √(1 - k ^ 2) := by
    have h1 : 1 + k₁' = 2 / (1 + k) := by
      simp only [k₁']; field_simp [h1k]; ring
    rw [h1]
    have h2 : 2 * √k₁' / (2 / (1 + k)) = (1 + k) * √k₁' := by
      field_simp [h1k]
    rw [h2, show (1 + k) * √k₁' = √((1 + k) ^ 2 * k₁') by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]]
    congr 1
    simp only [k₁']; field_simp [h1k]; ring
  have hK1 : completeEllipticK k₁ = (1 + k) * completeEllipticK k :=
    completeEllipticK_landen hk0 hk1
  have hK1' : completeEllipticK' k = (2 / (1 + k)) * completeEllipticK' k₁ := by
    rw [completeEllipticK'_eq_completeEllipticK_sqrt hk0 hk1,
      completeEllipticK'_eq_completeEllipticK_sqrt hk₁0 hk₁1, hsqrt_k₁, ← hdual,
      completeEllipticK_landen hk₁'0 hk₁'1]
    congr 1
    simp only [k₁']; field_simp [h1k]; ring
  have hKpos : completeEllipticK k ≠ 0 := (completeEllipticK_pos hk0 hk1).ne'
  unfold grotzschModulus
  rw [hK1, hK1']
  field_simp

/-- Relation between the Schwarz--Christoffel parameter `tan(a/2)²` and `sin a`:
`μ(tan(a/2)²) = 2 * μ(sin a)` for `a ∈ (0, π / 2)`. -/
theorem grotzschModulus_tan_half_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < π / 2) :
    grotzschModulus (Real.tan (a / 2) ^ 2) = 2 * grotzschModulus (Real.sin a) := by
  have ha20 : 0 < a / 2 := by linarith
  have ha21 : a / 2 < π / 4 := by linarith
  have htan0 : 0 < Real.tan (a / 2) := Real.tan_pos_of_pos_of_lt_pi_div_two ha20 (by linarith)
  have htan1 : Real.tan (a / 2) < 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha21
  have hk0 : 0 < Real.tan (a / 2) ^ 2 := sq_pos_of_pos htan0
  have hk1 : Real.tan (a / 2) ^ 2 < 1 := by nlinarith
  have hlanden : 2 * √(Real.tan (a / 2) ^ 2) / (1 + Real.tan (a / 2) ^ 2) = Real.sin a := by
    rw [Real.sqrt_sq htan0.le, Real.tan_eq_sin_div_cos]
    have hcos : Real.cos (a / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have hpy : Real.cos (a / 2) ^ 2 + Real.sin (a / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (a / 2)
    have hsin : Real.sin a = 2 * Real.sin (a / 2) * Real.cos (a / 2) := by
      have := Real.sin_two_mul (a / 2)
      rwa [show 2 * (a / 2) = a by ring] at this
    rw [hsin]
    field_simp [hcos]
    rw [hpy]
    ring
  rw [← hlanden]
  exact grotzschModulus_eq_two_mul_landen hk0 hk1

/-! ## Elementary asymptotics of `K'(r)` and the Landen iteration -/

private lemma intervalIntegrable_inv_sqrt_sq_sub_one {b : ℝ} (hb : 1 < b) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / √(x ^ 2 - 1)) volume 1 b := by
  have hbase : IntervalIntegrable (fun x : ℝ ↦ (x - 1) ^ (-(1 / 2 : ℝ))) volume 1 b := by
    have h := intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)
      (a := (0 : ℝ)) (b := b - 1)
    simpa using h.comp_sub_right 1
  refine hbase.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le hb.le] at hx
  have hx1 : 0 < x - 1 := by linarith [hx.1]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, Real.rpow_neg hx1.le,
    ← Real.sqrt_eq_rpow]
  exact inv_anti₀ (Real.sqrt_pos.mpr hx1) (Real.sqrt_le_sqrt (by nlinarith [hx.1]))

private lemma integral_inv_sqrt_sq_sub_one {b : ℝ} (hb : 1 < b) :
    ∫ x in (1 : ℝ)..b, 1 / √(x ^ 2 - 1) = Real.log (b + √(b ^ 2 - 1)) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (x + √(x ^ 2 - 1))
  have hg_deriv : ∀ x ∈ Ioo (1 : ℝ) b, HasDerivAt g (1 / √(x ^ 2 - 1)) x := by
    intro x hx
    have hx1 : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
    have hsqrt : HasDerivAt (fun s : ℝ ↦ √(s ^ 2 - 1)) (x / √(x ^ 2 - 1)) x := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).sub_const 1
      have h2 := HasDerivAt.rpow_const h1 (p := (1 / 2 : ℝ)) (Or.inl hx1.ne')
      have heq : (fun s : ℝ ↦ √(s ^ 2 - 1)) =ᶠ[𝓝 x] fun s : ℝ ↦ (s ^ 2 - 1) ^ (1 / 2 : ℝ) := by
        filter_upwards with s
        rw [Real.sqrt_eq_rpow]
      refine (h2.congr_of_eventuallyEq heq).congr_deriv ?_
      have hpow : (x ^ 2 - 1) ^ ((1 / 2 : ℝ) - 1) = (√(x ^ 2 - 1))⁻¹ := by
        rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hx1.le,
          ← Real.sqrt_eq_rpow]
      rw [hpow]
      ring
    have hsum : HasDerivAt (fun s : ℝ ↦ s + √(s ^ 2 - 1)) (1 + x / √(x ^ 2 - 1)) x :=
      (hasDerivAt_id x).add hsqrt
    have hpos : 0 < x + √(x ^ 2 - 1) := by linarith [hx.1, Real.sqrt_nonneg (x ^ 2 - 1)]
    refine (hsum.log hpos.ne').congr_deriv ?_
    have hsne : √(x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hx1).ne'
    have hne : x + √(x ^ 2 - 1) ≠ 0 := hpos.ne'
    field_simp
    ring
  have hg_cont : ContinuousOn g (Icc 1 b) := by
    refine ContinuousOn.log (by fun_prop) fun x hx ↦ ?_
    have : 0 < x + √(x ^ 2 - 1) := by linarith [hx.1, Real.sqrt_nonneg (x ^ 2 - 1)]
    exact this.ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hg_cont hg_deriv
    (intervalIntegrable_inv_sqrt_sq_sub_one hb)
  simpa [g] using h

private lemma log_le_completeEllipticK' {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log ((1 + √(1 - r ^ 2)) / r) ≤ completeEllipticK' r := by
  have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hlog : Real.log ((1 + √(1 - r ^ 2)) / r) = Real.log (r⁻¹ + √(r⁻¹ ^ 2 - 1)) := by
    congr 1
    have hsq : r⁻¹ ^ 2 - 1 = (1 - r ^ 2) / r ^ 2 := by field_simp [hr0.ne']
    rw [hsq, Real.sqrt_div (by nlinarith), Real.sqrt_sq hr0.le]
    field_simp [hr0.ne']
  rw [hlog, ← integral_inv_sqrt_sq_sub_one h1r, completeEllipticK']
  refine intervalIntegral.integral_mono_ae_restrict h1r.le
    (intervalIntegrable_inv_sqrt_sq_sub_one h1r)
    (intervalIntegrable_completeEllipticK' hr0 hr1) ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx1 : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
  have hpos : 0 < 1 - r ^ 2 * x ^ 2 := by
    have : r * x < 1 := by
      calc r * x < r * r⁻¹ := mul_lt_mul_of_pos_left hx.2 hr0
        _ = 1 := mul_inv_cancel₀ hr0.ne'
    nlinarith [mul_pos hr0 (by linarith [hx.1] : 0 < x)]
  rw [Real.sqrt_mul hx1.le, one_div, one_div]
  refine inv_anti₀ (mul_pos (Real.sqrt_pos.mpr hx1) (Real.sqrt_pos.mpr hpos)) ?_
  calc √(x ^ 2 - 1) * √(1 - r ^ 2 * x ^ 2)
      ≤ √(x ^ 2 - 1) * 1 := by
        gcongr
        simpa using Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r * x)] : 1 - r ^ 2 * x ^ 2 ≤ 1)
    _ = √(x ^ 2 - 1) := mul_one _

private lemma completeEllipticK'_le_log_div_sqrt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    completeEllipticK' r ≤ Real.log (4 / r) / √(1 - r) := by
  have h1r : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  set m := (√r)⁻¹
  have hm1 : 1 < m := (one_lt_inv₀ (Real.sqrt_pos.mpr hr0)).mpr
    (by simpa using Real.sqrt_lt_sqrt hr0.le hr1)
  have hmr : m < r⁻¹ := by
    rw [inv_lt_inv₀ (Real.sqrt_pos.mpr hr0) hr0]
    have : r ^ 2 < r := by nlinarith
    calc r = √(r ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ < √r := Real.sqrt_lt_sqrt (sq_nonneg r) this
  have hint := intervalIntegrable_completeEllipticK' hr0 hr1
  have hintL : IntervalIntegrable (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)))
      volume 1 m :=
    hint.mono_set (by rw [uIcc_of_le hm1.le, uIcc_of_le h1r.le]; exact Icc_subset_Icc_right hmr.le)
  have hintR : IntervalIntegrable (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)))
      volume m r⁻¹ :=
    hint.mono_set (by rw [uIcc_of_le hmr.le, uIcc_of_le h1r.le]; exact Icc_subset_Icc_left hm1.le)
  have hsplit : completeEllipticK' r =
      (∫ x in (1 : ℝ)..m, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2))) +
        ∫ x in m..r⁻¹, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals hintL hintR).symm
  have hL : ∫ x in (1 : ℝ)..m, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) ≤
      Real.log (2 / √r) / √(1 - r) := by
    have hmono : ∫ x in (1 : ℝ)..m, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) ≤
        (1 / √(1 - r)) * ∫ x in (1 : ℝ)..m, 1 / √(x ^ 2 - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hm1.le hintL
        ((intervalIntegrable_inv_sqrt_sq_sub_one hm1).const_mul _) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < x ^ 2 - 1 := by nlinarith [hx.1]
      have hrx : 1 - r ≤ 1 - r ^ 2 * x ^ 2 := by
        have hx2 : x ^ 2 ≤ r⁻¹ := by
          have : x ^ 2 ≤ m ^ 2 := by nlinarith [hx.1, hx.2]
          simpa [m, inv_pow, Real.sq_sqrt hr0.le] using this
        have : r ^ 2 * x ^ 2 ≤ r := by
          calc r ^ 2 * x ^ 2 ≤ r ^ 2 * r⁻¹ := mul_le_mul_of_nonneg_left hx2 (sq_nonneg r)
            _ = r := by field_simp [hr0.ne']
        linarith
      rw [Real.sqrt_mul hx1.le, one_div, one_div, one_div, mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hrx)) (by positivity)
    rw [integral_inv_sqrt_sq_sub_one hm1] at hmono
    refine hmono.trans ?_
    rw [one_div_mul_eq_div]
    gcongr
    have : √(m ^ 2 - 1) ≤ m := by
      calc √(m ^ 2 - 1) ≤ √(m ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = m := Real.sqrt_sq (by positivity)
    have h2m : 2 * m = 2 / √r := by simp [m, div_eq_mul_inv]
    linarith
  have hR : ∫ x in m..r⁻¹, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) ≤
      Real.log (2 / √r) / √(1 - r) := by
    have hsymm : ∫ x in m..r⁻¹, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) =
        ∫ y in (1 : ℝ)..m, 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)) := by
      let ψ : ℝ → ℝ := fun y ↦ (r * y)⁻¹
      have hsub : ∀ ε ∈ Ioo (0 : ℝ) (m - 1),
          ∫ x in ψ (1 + ε)..m, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)) =
            -(∫ y in (1 + ε)..m, 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2))) := by
        intro ε hε
        have hab : 1 + ε ≤ m := by linarith [hε.2]
        have hψm : ψ m = m := by
          simp only [ψ, m]
          rw [mul_inv_rev, inv_inv]
          have : √r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
          field_simp [hr0.ne']
          exact Real.sq_sqrt hr0.le
        have hderiv : ∀ y ∈ uIcc (1 + ε) m, HasDerivAt ψ (-(r * y ^ 2)⁻¹) y := by
          intro y hy
          rw [uIcc_of_le hab] at hy
          have hy0 : 0 < y := by linarith [hy.1, hε.1]
          have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r y := by
            simpa using (hasDerivAt_id y).const_mul r
          refine (h1.inv (mul_pos hr0 hy0).ne').congr_deriv ?_
          field_simp [hr0.ne', hy0.ne']
        have hψ'_cont : ContinuousOn (fun y : ℝ ↦ -(r * y ^ 2)⁻¹) (uIcc (1 + ε) m) := by
          rw [uIcc_of_le hab]
          refine ContinuousOn.neg (ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ ?_)
          have hy0 : 0 < y := by linarith [hy.1, hε.1]
          positivity
        have hf_cont : ContinuousOn (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)))
            (ψ '' uIcc (1 + ε) m) := by
          rw [uIcc_of_le hab]
          rintro x ⟨y, hy, rfl⟩
          have hy1 : 1 < y := by linarith [hy.1, hε.1]
          have hy0 : 0 < y := by linarith
          have hry : r * y < 1 := by
            calc r * y ≤ r * m := mul_le_mul_of_nonneg_left hy.2 hr0.le
              _ = √r := by simp [m]; field_simp [hr0.ne']; exact (Real.sq_sqrt hr0.le).symm
              _ < 1 := by simpa using Real.sqrt_lt_sqrt hr0.le hr1
          have h1 : 0 < (ψ y) ^ 2 - 1 := by
            simp only [ψ, inv_pow, sub_pos, one_lt_inv₀ (sq_pos_of_pos (mul_pos hr0 hy0))]
            nlinarith [mul_pos hr0 hy0]
          have h2 : 0 < 1 - r ^ 2 * (ψ y) ^ 2 := by
            have hsimp : r ^ 2 * (ψ y) ^ 2 = (y ^ 2)⁻¹ := by
              simp only [ψ]; field_simp [hr0.ne', hy0.ne']
            rw [hsimp, sub_pos]
            exact (inv_lt_one₀ (sq_pos_of_pos hy0)).mpr (by nlinarith)
          exact (ContinuousAt.div continuousAt_const
            (((continuousAt_id.pow 2).sub continuousAt_const).mul
              (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2)))).sqrt
            (Real.sqrt_pos.mpr (mul_pos h1 h2)).ne').continuousWithinAt
        have hψ_cont : ContinuousOn ψ (uIcc (1 + ε) m) :=
          fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt
        have hcomp := intervalIntegral.integral_comp_mul_deriv''
          (f := ψ) (f' := fun y ↦ -(r * y ^ 2)⁻¹)
          (g := fun x ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)))
          hψ_cont (fun y hy ↦ (hderiv y (Ioo_subset_Icc_self hy)).hasDerivWithinAt) hψ'_cont hf_cont
        rw [hψm] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le hab] at hy
        have hy1 : 1 < y := by linarith [hy.1, hε.1]
        have hy0 : 0 < y := by linarith
        have hrx : 0 < 1 - r ^ 2 * y ^ 2 := by
          have : y ^ 2 ≤ m ^ 2 := by nlinarith [hy.1, hy.2, hm1]
          have : r ^ 2 * y ^ 2 ≤ r := by
            calc r ^ 2 * y ^ 2 ≤ r ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left this (sq_nonneg r)
              _ = r := by simp [m, inv_pow, Real.sq_sqrt hr0.le]; field_simp [hr0.ne']
          linarith
        have hprod : ((ψ y) ^ 2 - 1) * (1 - r ^ 2 * (ψ y) ^ 2) =
            ((r * y ^ 2)⁻¹) ^ 2 * ((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)) := by
          simp only [ψ]; field_simp [hr0.ne', hy0.ne']
        dsimp only [Function.comp_apply]
        rw [hprod, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        have hne1 : r * y ^ 2 ≠ 0 := by positivity
        have hne2 : √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)) ≠ 0 :=
          (Real.sqrt_pos.mpr (mul_pos (by nlinarith) hrx)).ne'
        field_simp
      have hψ0 : Tendsto (fun ε : ℝ ↦ ψ (1 + ε)) (𝓝[>] 0) (𝓝 r⁻¹) := by
        have hc : ContinuousAt (fun ε : ℝ ↦ ψ (1 + ε)) 0 := by
          refine ContinuousAt.inv₀ (continuousAt_const.mul (continuousAt_const.add continuousAt_id))
            (by simp [hr0.ne'])
        simpa [ψ] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hmemR : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ψ (1 + ε) ∈ Icc m r⁻¹ := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hm1)] with ε hε
        have h1e : 1 + ε ≤ m := by linarith [hε.2]
        refine ⟨?_, ?_⟩
        · have : r * (1 + ε) ≤ √r := by
            calc r * (1 + ε) ≤ r * m := mul_le_mul_of_nonneg_left h1e hr0.le
              _ = √r := by simp [m]; field_simp [hr0.ne']; exact (Real.sq_sqrt hr0.le).symm
          exact inv_anti₀ (mul_pos hr0 (by linarith [hε.1])) this
        · exact inv_anti₀ hr0 (by nlinarith [hε.1])
      have hcontR : ContinuousOn
          (fun x ↦ ∫ t in m..x, 1 / √((t ^ 2 - 1) * (1 - r ^ 2 * t ^ 2))) (Icc m r⁻¹) := by
        have hintIcc : IntegrableOn
            (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2))) (uIcc m r⁻¹) volume := by
          rw [uIcc_of_le hmr.le]
          exact hintR.1.congr_set_ae Ioc_ae_eq_Icc.symm
        simpa [uIcc_of_le hmr.le] using
          intervalIntegral.continuousOn_primitive_interval (a := m) (b := r⁻¹) hintIcc
      have hcontL : ContinuousOn
          (fun x ↦ ∫ t in (1 : ℝ)..x, 1 / √((t ^ 2 - 1) * (1 - r ^ 2 * t ^ 2))) (Icc 1 m) := by
        have hintIcc : IntegrableOn
            (fun x : ℝ ↦ 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2))) (uIcc 1 m) volume := by
          rw [uIcc_of_le hm1.le]
          exact hintL.1.congr_set_ae Ioc_ae_eq_Icc.symm
        simpa [uIcc_of_le hm1.le] using
          intervalIntegral.continuousOn_primitive_interval (a := (1 : ℝ)) (b := m) hintIcc
      have hLHS : Tendsto (fun ε ↦ ∫ x in m..ψ (1 + ε),
          1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2))) (𝓝[>] 0)
          (𝓝 (∫ x in m..r⁻¹, 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2)))) :=
        (hcontR r⁻¹ ⟨hmr.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hψ0 hmemR)
      have hRHS : Tendsto (fun ε ↦ ∫ y in (1 + ε)..m,
          1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2))) (𝓝[>] 0)
          (𝓝 (∫ y in (1 : ℝ)..m, 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)))) := by
        have hsplitL : (fun ε ↦ ∫ y in (1 + ε)..m,
            1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2))) =ᶠ[𝓝[>] 0]
            fun ε ↦ (∫ y in (1 : ℝ)..m, 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2))) -
              ∫ y in (1 : ℝ)..(1 + ε), 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)) := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hm1)] with ε hε
          have h1 := hintL.mono_set (by
            rw [uIcc_of_le (by linarith [hε.1] : (1 : ℝ) ≤ 1 + ε), uIcc_of_le hm1.le]
            exact Icc_subset_Icc_right (by linarith [hε.2]))
          have h2 := hintL.mono_set (by
            rw [uIcc_of_le (by linarith [hε.2] : 1 + ε ≤ m), uIcc_of_le hm1.le]
            exact Icc_subset_Icc_left (by linarith [hε.1]))
          linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
        refine Filter.Tendsto.congr' hsplitL.symm ?_
        have h1e_nhds : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] 0) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds)
        have h1e : Tendsto (fun ε : ℝ ↦ 1 + ε) (𝓝[>] 0) (𝓝[Icc 1 m] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1e_nhds
            (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hm1)] with ε hε using
              ⟨by linarith [hε.1], by linarith [hε.2]⟩)
        simpa using tendsto_const_nhds.sub ((hcontL 1 ⟨le_rfl, hm1.le⟩).tendsto.comp h1e)
      have heq : (fun ε ↦ ∫ x in m..ψ (1 + ε), 1 / √((x ^ 2 - 1) * (1 - r ^ 2 * x ^ 2))) =ᶠ[𝓝[>] 0]
          fun ε ↦ ∫ y in (1 + ε)..m, 1 / √((y ^ 2 - 1) * (1 - r ^ 2 * y ^ 2)) := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hm1)] with ε hε
        rw [intervalIntegral.integral_symm, hsub ε hε, neg_neg]
      exact tendsto_nhds_unique hLHS (hRHS.congr' heq.symm)
    rw [hsymm]
    exact hL
  rw [hsplit]
  have hlog : Real.log (2 / √r) + Real.log (2 / √r) = Real.log (4 / r) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    rw [div_mul_div_comm, Real.mul_self_sqrt hr0.le]
    norm_num
  linarith [show Real.log (2 / √r) / √(1 - r) + Real.log (2 / √r) / √(1 - r) =
      Real.log (4 / r) / √(1 - r) by rw [← add_div, hlog]]

/-! ## Properties of the descending Landen iteration and Hersch--Pfluger bound -/

private lemma landenStep_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    landenStep r ∈ Ioo (0 : ℝ) 1 := by
  have hden : 1 < 1 + √(1 - r ^ 2) := by
    have : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    linarith
  refine ⟨by unfold landenStep; positivity, ?_⟩
  unfold landenStep
  have h1 : r / (1 + √(1 - r ^ 2)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith [div_pos hr0 (by linarith : 0 < 1 + √(1 - r ^ 2))]

private lemma landenStep_le_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    landenStep r ≤ r ^ 2 := by
  unfold landenStep
  have hden : 1 ≤ 1 + √(1 - r ^ 2) := by linarith [Real.sqrt_nonneg (1 - r ^ 2)]
  have hdiv : r / (1 + √(1 - r ^ 2)) ≤ r := div_le_self hr0.le hden
  nlinarith [div_pos hr0 (by linarith : 0 < 1 + √(1 - r ^ 2))]

private lemma landenStep_mono {r s : ℝ} (hr0 : 0 < r) (hrs : r ≤ s) :
    landenStep r ≤ landenStep s := by
  unfold landenStep
  have hden_s : 0 < 1 + √(1 - s ^ 2) := by positivity
  have hsq : 1 - s ^ 2 ≤ 1 - r ^ 2 := by nlinarith
  have hle : r / (1 + √(1 - r ^ 2)) ≤ s / (1 + √(1 - s ^ 2)) :=
    div_le_div₀ (by linarith) hrs hden_s (by linarith [Real.sqrt_le_sqrt hsq])
  exact pow_le_pow_left₀ (by positivity) hle 2

private lemma grotzschModulus_landenStep {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    grotzschModulus (landenStep r) = 2 * grotzschModulus r := by
  have hm := landenStep_mem_Ioo hr0 hr1
  have hinv : 2 * √(landenStep r) / (1 + landenStep r) = r := by
    have hden : 0 < 1 + √(1 - r ^ 2) := by positivity
    rw [landenStep, Real.sqrt_sq (by positivity)]
    have hsq : (1 + √(1 - r ^ 2)) ^ 2 + r ^ 2 = 2 * (1 + √(1 - r ^ 2)) := by
      nlinarith [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - r ^ 2)]
    field_simp [hden.ne']
    nlinarith [hsq]
  have h := grotzschModulus_eq_two_mul_landen hm.1 hm.2
  rwa [hinv] at h

private lemma landenStep_iter_mem_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    landenStep^[n] r ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact ⟨hr0, hr1⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact landenStep_mem_Ioo ih.1 ih.2

private lemma landenStep_iter_le_pow {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    landenStep^[n] r ≤ r ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    exact (landenStep_le_sq hm.1 hm.2).trans (pow_le_pow_left₀ hm.1.le ih 2)

private lemma grotzschModulus_landenStep_iter {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    grotzschModulus (landenStep^[n] r) = 2 ^ n * grotzschModulus r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    rw [Function.iterate_succ_apply', grotzschModulus_landenStep hm.1 hm.2, ih, pow_succ]
    ring

private lemma tendsto_two_inv_pow_mul_log_four_div_landenStep {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * Real.log (4 / landenStep^[n] r)) atTop
      (𝓝 (grotzschModulus r)) := by
  have hrn_zero : Tendsto (fun n : ℕ ↦ landenStep^[n] r) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (landenStep_iter_mem_Ioo hr0 hr1 n).1.le)
      (landenStep_iter_le_pow hr0 hr1) ?_
    have h1 : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℕ) ^ n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ Nat.le_of_lt (Nat.lt_two_pow_self (n := n))) tendsto_id
    exact h1.comp h2
  have hlow : ∀ n : ℕ,
      (2⁻¹ : ℝ) ^ n * (√(1 - (landenStep^[n] r) ^ 2) *
        Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r)) ≤
      grotzschModulus r := by
    intro n
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    have hK' := log_le_completeEllipticK' hm.1 hm.2
    have hK := completeEllipticK_le_pi_div_two_sqrt hm.1 hm.2
    have hKp := completeEllipticK_pos hm.1 hm.2
    have hsq : 0 < √(1 - (landenStep^[n] r) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hm.1, hm.2])
    have hmu : √(1 - (landenStep^[n] r) ^ 2) *
        Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) ≤
        grotzschModulus (landenStep^[n] r) := by
      unfold grotzschModulus
      rw [le_div_iff₀ hKp]
      have hlog_pos : 0 ≤ Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) :=
        Real.log_nonneg ((one_le_div hm.1).mpr (by linarith [hm.2, hsq]))
      calc √(1 - (landenStep^[n] r) ^ 2) *
            Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) *
            completeEllipticK (landenStep^[n] r)
          ≤ √(1 - (landenStep^[n] r) ^ 2) *
            Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) *
            (π / 2 / √(1 - (landenStep^[n] r) ^ 2)) := by gcongr
        _ = (π / 2) * Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) := by
            field_simp [hsq.ne']
        _ ≤ (π / 2) * completeEllipticK' (landenStep^[n] r) := by gcongr
    have hstep := mul_le_mul_of_nonneg_left hmu (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n)
    rw [grotzschModulus_landenStep_iter hr0 hr1 n] at hstep
    have hcancel : (2⁻¹ : ℝ) ^ n * (2 ^ n * grotzschModulus r) = grotzschModulus r := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    linarith
  have hup : ∀ n : ℕ,
      grotzschModulus r ≤
      (2⁻¹ : ℝ) ^ n * (Real.log (4 / landenStep^[n] r) / √(1 - landenStep^[n] r)) := by
    intro n
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    have hK' := completeEllipticK'_le_log_div_sqrt hm.1 hm.2
    have hK := pi_div_two_le_completeEllipticK hm.1 hm.2
    have hKp := completeEllipticK_pos hm.1 hm.2
    have hmu : grotzschModulus (landenStep^[n] r) ≤
        Real.log (4 / landenStep^[n] r) / √(1 - landenStep^[n] r) := by
      unfold grotzschModulus
      rw [div_le_iff₀ hKp]
      calc (π / 2) * completeEllipticK' (landenStep^[n] r)
          ≤ (π / 2) * (Real.log (4 / landenStep^[n] r) / √(1 - landenStep^[n] r)) := by gcongr
        _ ≤ completeEllipticK (landenStep^[n] r) *
            (Real.log (4 / landenStep^[n] r) / √(1 - landenStep^[n] r)) := by
            gcongr
            exact div_nonneg (Real.log_nonneg ((one_le_div hm.1).mpr (by linarith [hm.2])))
              (Real.sqrt_nonneg _)
        _ = Real.log (4 / landenStep^[n] r) / √(1 - landenStep^[n] r) *
            completeEllipticK (landenStep^[n] r) := mul_comm _ _
    have hstep := mul_le_mul_of_nonneg_left hmu (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ n)
    rw [grotzschModulus_landenStep_iter hr0 hr1 n] at hstep
    have hcancel : (2⁻¹ : ℝ) ^ n * (2 ^ n * grotzschModulus r) = grotzschModulus r := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n ↦ √(1 - landenStep^[n] r) * grotzschModulus r)
    (h := fun n ↦ grotzschModulus r / √(1 - (landenStep^[n] r) ^ 2) +
      (2⁻¹ : ℝ) ^ n * Real.log (4 / (1 + √(1 - (landenStep^[n] r) ^ 2)))) ?_ ?_ ?_ ?_
  · have h1 : Tendsto (fun n ↦ √(1 - landenStep^[n] r)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub hrn_zero
      simpa using this.sqrt
    simpa using h1.mul tendsto_const_nhds
  · have h1 : Tendsto (fun n ↦ √(1 - (landenStep^[n] r) ^ 2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hrn_zero.pow 2)
      simpa using this.sqrt
    have h2 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 : Tendsto (fun n ↦ Real.log (4 / (1 + √(1 - (landenStep^[n] r) ^ 2)))) atTop
        (𝓝 (Real.log 2)) := by
      have hden : Tendsto (fun n ↦ 4 / (1 + √(1 - (landenStep^[n] r) ^ 2))) atTop (𝓝 2) := by
        have h := Tendsto.div (tendsto_const_nhds (x := (4 : ℝ)))
          ((tendsto_const_nhds (x := (1 : ℝ))).add h1) (by norm_num)
        simpa [Pi.div_def, show (4 : ℝ) / (1 + 1) = 2 by norm_num] using h
      exact (Real.continuousAt_log two_ne_zero).tendsto.comp hden
    simpa using (tendsto_const_nhds.div h1 one_ne_zero).add (h2.mul h3)
  · intro n
    dsimp only
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    have hsq : 0 < √(1 - landenStep^[n] r) := Real.sqrt_pos.mpr (by linarith [hm.2])
    have hu := hup n
    rw [mul_div_assoc', le_div_iff₀ hsq, mul_comm] at hu
    exact hu
  · intro n
    dsimp only
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    have hsq : 0 < √(1 - (landenStep^[n] r) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hm.1, hm.2])
    have hden_pos : 0 < 1 + √(1 - (landenStep^[n] r) ^ 2) := by positivity
    have hl := hlow n
    have hsplit : Real.log (4 / landenStep^[n] r) =
        Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r) +
          Real.log (4 / (1 + √(1 - (landenStep^[n] r) ^ 2))) := by
      rw [← Real.log_mul (div_pos hden_pos hm.1).ne' (div_pos (by norm_num) hden_pos).ne']
      congr 1
      field_simp [hden_pos.ne', hm.1.ne']
    rw [hsplit, mul_add]
    gcongr
    rw [le_div_iff₀ hsq]
    linarith [show (2⁻¹ : ℝ) ^ n * Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) /
        landenStep^[n] r) * √(1 - (landenStep^[n] r) ^ 2) =
      (2⁻¹ : ℝ) ^ n * (√(1 - (landenStep^[n] r) ^ 2) *
        Real.log ((1 + √(1 - (landenStep^[n] r) ^ 2)) / landenStep^[n] r)) by ring]

private lemma landen_partial_step {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    (2⁻¹ : ℝ) ^ (n + 1) * Real.log (4 / landenStep^[n + 1] r) + Real.log r =
      ((2⁻¹ : ℝ) ^ n * Real.log (4 / landenStep^[n] r) + Real.log r) -
        (2⁻¹ : ℝ) ^ n * Real.log (2 / (1 + √(1 - (landenStep^[n] r) ^ 2))) := by
  have hm := landenStep_iter_mem_Ioo hr0 hr1 n
  set s := landenStep^[n] r
  have hden : 0 < 1 + √(1 - s ^ 2) := by positivity
  have hnext : 4 / landenStep^[n + 1] r =
      (4 / s) ^ 2 / (2 / (1 + √(1 - s ^ 2))) ^ 2 := by
    rw [Function.iterate_succ_apply', landenStep]
    change 4 / (s / (1 + √(1 - s ^ 2))) ^ 2 = (4 / s) ^ 2 / (2 / (1 + √(1 - s ^ 2))) ^ 2
    field_simp [hm.1.ne', hden.ne']
    ring
  rw [hnext, Real.log_div (pow_pos (div_pos (by norm_num) hm.1) 2).ne'
    (pow_pos (div_pos (by norm_num) hden) 2).ne',
    Real.log_pow, Real.log_pow, pow_succ]
  push_cast
  ring

/-- Upper bound `μ(r) + log r ≤ log 4` on `(0, 1)`. -/
theorem grotzschModulus_add_log_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    grotzschModulus r + Real.log r ≤ Real.log 4 := by
  have ht := (tendsto_two_inv_pow_mul_log_four_div_landenStep hr0 hr1).add
    (tendsto_const_nhds (x := Real.log r))
  refine le_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  induction n with
  | zero =>
    simp [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hr0.ne']
  | succ n ih =>
    rw [landen_partial_step hr0 hr1 n]
    have hm := landenStep_iter_mem_Ioo hr0 hr1 n
    have hlog_nonneg : 0 ≤ Real.log (2 / (1 + √(1 - (landenStep^[n] r) ^ 2))) := by
      refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
      have hsq_le : 1 - (landenStep^[n] r) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (landenStep^[n] r)]
      have hrt : √(1 - (landenStep^[n] r) ^ 2) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt hsq_le
      linarith
    have hnonneg : 0 ≤ (2⁻¹ : ℝ) ^ n * Real.log (2 / (1 + √(1 - (landenStep^[n] r) ^ 2))) :=
      mul_nonneg (by positivity) hlog_nonneg
    linarith

/-- Monotonicity: `r ↦ μ(r) + log r` is antitone on `(0, 1)`. -/
theorem antitoneOn_grotzschModulus_add_log :
    AntitoneOn (fun r ↦ grotzschModulus r + Real.log r) (Ioo 0 1) := by
  intro r hr s hs hrs
  have htr := (tendsto_two_inv_pow_mul_log_four_div_landenStep hr.1 hr.2).add
    (tendsto_const_nhds (x := Real.log r))
  have hts := (tendsto_two_inv_pow_mul_log_four_div_landenStep hs.1 hs.2).add
    (tendsto_const_nhds (x := Real.log s))
  refine le_of_tendsto_of_tendsto hts htr (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  have hiter : ∀ k : ℕ, landenStep^[k] r ≤ landenStep^[k] s := by
    intro k
    induction k with
    | zero => exact hrs
    | succ k ih =>
      have hmr := landenStep_iter_mem_Ioo hr.1 hr.2 k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact landenStep_mono hmr.1 ih
  induction n with
  | zero =>
    simp [Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hr.1.ne',
      Real.log_div (by norm_num : (4 : ℝ) ≠ 0) hs.1.ne']
  | succ n ih =>
    rw [landen_partial_step hr.1 hr.2 n, landen_partial_step hs.1 hs.2 n]
    have hmr := landenStep_iter_mem_Ioo hr.1 hr.2 n
    have hms := landenStep_iter_mem_Ioo hs.1 hs.2 n
    have hle := hiter n
    have hterm : Real.log (2 / (1 + √(1 - (landenStep^[n] r) ^ 2))) ≤
        Real.log (2 / (1 + √(1 - (landenStep^[n] s) ^ 2))) := by
      refine Real.log_le_log (by positivity) ?_
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hsq : 1 - (landenStep^[n] s) ^ 2 ≤ 1 - (landenStep^[n] r) ^ 2 := by
        nlinarith [hmr.1, hms.1]
      linarith [Real.sqrt_le_sqrt hsq]
    have hmul : (2⁻¹ : ℝ) ^ n * Real.log (2 / (1 + √(1 - (landenStep^[n] r) ^ 2))) ≤
        (2⁻¹ : ℝ) ^ n * Real.log (2 / (1 + √(1 - (landenStep^[n] s) ^ 2))) :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    linarith

/-- **Hersch--Pfluger distortion inequality**: if `0 < r₁, r₂ < 1`, `1 ≤ K`, and
`μ(r₁) ≤ K * μ(r₂)`, then `r₂ ≤ 4 ^ (1 - K⁻¹) * r₁ ^ K⁻¹`. -/
theorem herschPfluger_le {r₁ r₂ K : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (hK : 1 ≤ K)
    (hmu : grotzschModulus r₁ ≤ K * grotzschModulus r₂) :
    r₂ ≤ 4 ^ (1 - K⁻¹) * r₁ ^ K⁻¹ := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKinv_le : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK
  rcases le_or_gt r₂ r₁ with hle | hlt
  · calc r₂ ≤ r₁ := hle
      _ = r₁ ^ (1 : ℝ) := (Real.rpow_one r₁).symm
      _ ≤ r₁ ^ K⁻¹ := Real.rpow_le_rpow_of_exponent_ge hr₁0 hr₁1.le hKinv_le
      _ = 1 * r₁ ^ K⁻¹ := (one_mul _).symm
      _ ≤ 4 ^ (1 - K⁻¹) * r₁ ^ K⁻¹ := by
        gcongr
        exact Real.one_le_rpow (by norm_num) (by linarith)
  · have hanti := antitoneOn_grotzschModulus_add_log ⟨hr₁0, hr₁1⟩ ⟨hr₂0, hr₂1⟩ hlt.le
    have htop := grotzschModulus_add_log_le hr₁0 hr₁1
    have hmu2 : K⁻¹ * grotzschModulus r₁ ≤ grotzschModulus r₂ := by
      rw [inv_mul_le_iff₀ hKpos]
      exact hmu
    have hlog : Real.log r₂ ≤ (1 - K⁻¹) * Real.log 4 + K⁻¹ * Real.log r₁ := by
      have h1 : Real.log r₂ - Real.log r₁ ≤ grotzschModulus r₁ - grotzschModulus r₂ := by
        linarith
      have h2 : grotzschModulus r₁ - grotzschModulus r₂ ≤ (1 - K⁻¹) * grotzschModulus r₁ := by
        linarith
      have h3 : (1 - K⁻¹) * grotzschModulus r₁ ≤ (1 - K⁻¹) * (Real.log 4 - Real.log r₁) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hrhs_pos : 0 < 4 ^ (1 - K⁻¹) * r₁ ^ K⁻¹ := by positivity
    rw [← Real.log_le_log_iff hr₂0 hrhs_pos, Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_rpow hr₁0]
    exact hlog

end PaperLib

end

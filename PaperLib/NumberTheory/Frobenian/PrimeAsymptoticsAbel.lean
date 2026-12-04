module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Abel Partial Summation for Prime-Logarithm Asymptotics

This module extracts the two Abel-summation transfers from effective prime-logarithm asymptotics
(`∑_{p ≤ x} ρ(p) log p = m x + O(x exp(-c₁ √(log x)))`) to prime-counting asymptotics and
Mertens harmonic sums:

* `NumberTheory.abel_primeCounting_of_primeLog_sub_le`:
  `∑_{p ≤ x} ρ(p) = m ∫_2^x (log t)⁻¹ dt + O(x exp(-c √(log x)))` for `x ≥ 2`, by Abel
  partial summation against `(log t)⁻¹`.
* `NumberTheory.abel_mertensSum_of_primeLog_sub_le`:
  `∑_{p ≤ x} ρ(p) / p = m log(log x) + C_ρ + O((log x)⁻¹)` for `x ≥ 2`, with `C_ρ.im = 0`
  whenever `ρ` is real-valued on primes and `m` satisfies that implication, by Abel partial
  summation against `(t log t)⁻¹`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set
open scoped BigOperators

namespace NumberTheory

/-- **Abel partial summation for Frobenian prime counting**: if
`∑_{p ≤ x} ρ(p) log p = m x + O(x exp(-c₁ √(log x)))` for `x ≥ 2`, then there exist `c > 0`
and `C > 0` such that `‖∑_{p ≤ x} ρ(p) - m ∫_2^x (log t)⁻¹ dt‖ ≤ C x exp(-c √(log x))`
for all `x ≥ 2`. -/
theorem abel_primeCounting_of_primeLog_sub_le (ρ : ℕ → ℂ) (m : ℂ) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hlog : ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p * (Real.log p : ℂ)) -
        m * (x : ℂ)‖ ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p) -
        m * ((∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ : ℝ) : ℂ)‖ ≤
        C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  classical
  set c : ℝ := min (c₁ / Real.sqrt 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  set K_lin : ℝ := C₁ / (Real.log 2) ^ 2
  set C : ℝ :=
    2 * ‖m‖ / Real.log 2 + C₁ / Real.log 2 + K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := by positivity
  refine ⟨c, C, hc_pos, hC_pos, fun x hx ↦ ?_⟩
  let a : ℕ → ℂ := fun n ↦ if n.Prime then ρ n * (Real.log n : ℂ) else 0
  let ϑ : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k
  let R : ℝ → ℂ := fun t ↦ ϑ t - m * (t : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have hϑ_eq (t : ℝ) :
      ϑ t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, ρ p * (Real.log p : ℂ) := by
    dsimp only [ϑ, a]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hn⟩, hp⟩ ↦ ⟨⟨hp.pos, hn⟩, hp⟩,
        fun ⟨⟨_, hn⟩, hp⟩ ↦ ⟨⟨Nat.zero_le _, hn⟩, hp⟩⟩)
      fun _ _ ↦ rfl
  have hR_bd : ∀ t : ℝ, 2 ≤ t → ‖R t‖ ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)) :=
    fun t ht ↦ by simpa only [R, hϑ_eq t] using hlog t ht
  let f : ℝ → ℂ := fun t ↦ (((Real.log t)⁻¹ : ℝ) : ℂ)
  have hf_hasDeriv : ∀ t : ℝ, 1 < t →
      HasDerivAt f ((-(t⁻¹ / Real.log t ^ 2) : ℝ) : ℂ) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hd_real : HasDerivAt (fun s : ℝ ↦ (Real.log s)⁻¹) (-(t⁻¹ / Real.log t ^ 2)) t :=
      ((Real.hasDerivAt_log ht0).inv hlog0).congr_deriv (by field_simp [ht0, hlog0])
    exact hd_real.ofReal_comp
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t :=
    fun t ht ↦ (hf_hasDeriv t (by linarith [ht.1])).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc 2 x, deriv f t = ((-(t⁻¹ / Real.log t ^ 2) : ℝ) : ℂ) :=
    fun t ht ↦ (hf_hasDeriv t (by linarith [ht.1])).deriv
  have hg_cont :
      ContinuousOn (fun t : ℝ ↦ ((-(t⁻¹ / Real.log t ^ 2) : ℝ) : ℂ)) (Set.Icc 2 x) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      ContinuousOn.neg ((continuousOn_id.inv₀ (fun t ht ↦
          (by linarith [ht.1] : (0 : ℝ) < t).ne')).div
        ((Real.continuousOn_log.mono (fun t ht ↦
          mt Set.mem_singleton_iff.mp (by linarith [ht.1]))).pow 2)
        (fun t ht ↦ pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'))
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) :=
    hg_cont.integrableOn_Icc.congr_fun (fun t ht ↦ (hderiv_eq t ht).symm) measurableSet_Icc
  have hAbel := sum_mul_eq_sub_integral_mul₁ a ha0 ha1 x hf_diff hf_int
  have hsum_LHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (f k) * a k =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p := by
    have h01 : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (f k) * a k =
        ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, (f k) * a k := by
      have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊x⌋₊ :=
        Finset.Icc_subset_Icc (by norm_num) le_rfl
      symm
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      have hk01 : k = 0 ∨ k = 1 := by simp only [Finset.mem_Icc] at hk hnot; omega
      rcases hk01 with rfl | rfl <;> simp [ha0, ha1]
    rw [h01, ← Finset.sum_filter_of_ne (p := Nat.Prime) (fun k hk hne ↦ by
      by_contra hnp; simp [a, hnp] at hne)]
    refine Finset.sum_congr (by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hp, hpr⟩ ↦ ⟨⟨hpr.pos, hp.2⟩, hpr⟩,
        fun ⟨hp, hpr⟩ ↦ ⟨⟨hpr.two_le, hp.2⟩, hpr⟩⟩)
      fun p hp ↦ ?_
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hlogp : (Real.log p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
    dsimp only [f, a]
    simp only [hp_pr, ↓reduceIte]
    rw [Complex.ofReal_inv, mul_left_comm, inv_mul_cancel₀ hlogp, mul_one]
  have hint_ϑ : IntegrableOn (fun t ↦ deriv f t * ϑ t) (Set.Icc 2 x) :=
    integrableOn_mul_sum_Icc a (by norm_num : (0 : ℝ) ≤ 2) hf_int
  have hIbP_inv_log_sq : ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ ^ 2 =
      (∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) - x / Real.log x + 2 / Real.log 2 := by
    have hcont1 : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹) (Set.Icc 2 x) :=
      (Real.continuousOn_log.mono (fun t ht ↦
        mt Set.mem_singleton_iff.mp (by linarith [ht.1]))).inv₀
        (fun t ht ↦ (Real.log_pos (by linarith [ht.1])).ne')
    have hcont2 : ContinuousOn (fun t : ℝ ↦ (Real.log t)⁻¹ ^ 2) (Set.Icc 2 x) := hcont1.pow 2
    have hd : ∀ t ∈ Set.uIcc 2 x,
        HasDerivAt (fun s : ℝ ↦ s / Real.log s) ((Real.log t)⁻¹ - (Real.log t)⁻¹ ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ((hasDerivAt_id' t).div (Real.hasDerivAt_log ht0) hlog0).congr_deriv
        (by field_simp [ht0, hlog0])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcont1.sub hcont2).intervalIntegrable_of_Icc hx)
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc hx)
      (hcont2.intervalIntegrable_of_Icc hx)] at hftc
    linarith
  have hmain_int : ∫ t in Set.Ioc 2 x, deriv f t * (m * (t : ℂ)) =
      m * (-(((∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ : ℝ) : ℂ)) +
        (x : ℂ) / (Real.log x : ℂ) - (2 : ℂ) / (Real.log 2 : ℂ)) := by
    have heq : Set.EqOn (fun t ↦ deriv f t * (m * (t : ℂ)))
        (fun t ↦ (-m) * (((Real.log t)⁻¹ ^ 2 : ℝ) : ℂ)) (Set.Ioc 2 x) := fun t ht ↦ by
      dsimp only
      rw [hderiv_eq t (Set.Ioc_subset_Icc_self ht)]
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_pow, Complex.ofReal_inv]
      field_simp [ht0]
    rw [setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
      ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_ofReal, hIbP_inv_log_sq]
    rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div]
    norm_num; ring
  have hR_int : IntegrableOn (fun t ↦ deriv f t * R t) (Set.Ioc 2 x) := by
    have hmain_cont : ContinuousOn (fun t ↦ deriv f t * (m * (t : ℂ))) (Set.Icc 2 x) :=
      (hg_cont.congr (fun t ht ↦ hderiv_eq t ht)).mul
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
    exact ((hint_ϑ.mono_set Ioc_subset_Icc_self).sub
      (hmain_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).congr_fun
      (fun t _ ↦ by rw [Pi.sub_apply]; dsimp only [R]; ring) measurableSet_Ioc
  have hIoc_ϑ : ∫ t in Set.Ioc 2 x, deriv f t * ϑ t =
      (∫ t in Set.Ioc 2 x, deriv f t * (m * (t : ℂ))) +
        ∫ t in Set.Ioc 2 x, deriv f t * R t := by
    have hmain_cont : ContinuousOn (fun t ↦ deriv f t * (m * (t : ℂ))) (Set.Icc 2 x) :=
      (hg_cont.congr (fun t ht ↦ hderiv_eq t ht)).mul
        (continuous_const.mul Complex.continuous_ofReal).continuousOn
    have hmain_intOn : IntegrableOn (fun t ↦ deriv f t * (m * (t : ℂ))) (Set.Ioc 2 x) :=
      hmain_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integral_add hmain_intOn hR_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [R]; ring
  have hdecomp : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p) -
        m * ((∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ : ℝ) : ℂ) =
      m * ((2 : ℂ) / (Real.log 2 : ℂ)) + (R x / (Real.log x : ℂ)) -
        ∫ t in Set.Ioc 2 x, deriv f t * R t := by
    rw [← hsum_LHS, hAbel, hIoc_ϑ, hmain_int]
    have hx_log0 : (Real.log x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
    dsimp only [f, R, ϑ]
    rw [Complex.ofReal_inv]
    field_simp [hx_log0]; ring
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlog2_pos hlogx_ge
  have hlogx_nn : 0 ≤ Real.log x := hlogx_pos.le
  have h1_le_exp : 1 ≤ Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    nth_rw 1 [← Real.exp_log hx_pos]
    rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    nlinarith [sq_nonneg (Real.sqrt (Real.log x) - c), Real.sq_sqrt hlogx_nn]
  have hsqrt_le : Real.sqrt x ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hlog2_gt : (1 / 4 : ℝ) < Real.log x := by linarith [Real.log_two_gt_d9]
    have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (Real.log x) := by
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hhalf]
      exact Real.sqrt_lt_sqrt (by norm_num) hlog2_gt
    have hcexp : c * Real.sqrt (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
      have hc4 : c ≤ 1 / 4 := min_le_right _ _
      have h1 : c * Real.sqrt (Real.log x) ≤ (1 / 4) * Real.sqrt (Real.log x) :=
        mul_le_mul_of_nonneg_right hc4 (Real.sqrt_nonneg _)
      have h2 : (1 / 4 : ℝ) * Real.sqrt (Real.log x) ≤
          (1 / 2) * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by
        nlinarith [Real.sqrt_nonneg (Real.log x)]
      rw [Real.mul_self_sqrt hlogx_nn] at h2
      exact h1.trans h2
    calc Real.sqrt x = Real.exp (Real.log x / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]; ring_nf
      _ = Real.exp (Real.log x) * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by rw [Real.exp_log hx_pos]
      _ ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hcexp])) hx_pos.le
  have hexp_c1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hc_le : c ≤ c₁ := by
      have h1 : c ≤ c₁ / Real.sqrt 2 := min_le_left _ _
      have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact h1.trans (div_le_self hc₁.le h2)
    exact Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
  have hT1 : ‖m * ((2 : ℂ) / (Real.log 2 : ℂ))‖ ≤
      (2 * ‖m‖ / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    have hnorm : ‖m * ((2 : ℂ) / (Real.log 2 : ℂ))‖ = 2 * ‖m‖ / Real.log 2 := by
      rw [norm_mul, norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg hlog2_pos.le]
      ring
    rw [hnorm]
    have h1_sqrt : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have h1_le' : 1 ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
      h1_sqrt.trans hsqrt_le
    calc 2 * ‖m‖ / Real.log 2 = (2 * ‖m‖ / Real.log 2) * 1 := (mul_one _).symm
      _ ≤ (2 * ‖m‖ / Real.log 2) * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by gcongr
      _ = _ := by ring
  have hT2 : ‖R x / (Real.log x : ℂ)‖ ≤
      (C₁ / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogx_nn]
    calc ‖R x‖ / Real.log x ≤ (C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) / Real.log 2 :=
          div_le_div₀ (by positivity) (hR_bd x hx) hlog2_pos hlogx_ge
      _ ≤ (C₁ * x * Real.exp (-c * Real.sqrt (Real.log x))) / Real.log 2 := by gcongr
      _ = (C₁ / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
  have hT3 : ‖∫ t in Set.Ioc 2 x, deriv f t * R t‖ ≤
      (K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2)) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [← intervalIntegral.integral_of_le hx]
    have hR_int' : IntervalIntegrable (fun t ↦ deriv f t * R t) volume 2 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hR_int
    have hpt_bd : ∀ t ∈ Set.Icc 2 x, ‖deriv f t * R t‖ ≤ K_lin := fun t ht ↦ by
      have ht0_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [hderiv_eq t ht, norm_mul, Complex.norm_real, norm_neg,
        Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁.le)
          (Real.sqrt_nonneg _))
      have hRt : ‖R t‖ ≤ C₁ * t := by
        simpa only [mul_one] using
          (hR_bd t ht.1).trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
      have hlogt : (Real.log 2) ^ 2 ≤ Real.log t ^ 2 :=
        pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log (by norm_num) ht.1) 2
      calc (t⁻¹ / Real.log t ^ 2) * ‖R t‖
          ≤ (t⁻¹ / (Real.log 2) ^ 2) * (C₁ * t) := by
            refine mul_le_mul ?_ hRt (norm_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hlogt
        _ = K_lin := by
            dsimp only [K_lin]; field_simp [ht0_pos.ne', hlog2_pos.ne']
    by_cases h4 : 4 ≤ x
    · set sx : ℝ := Real.sqrt x
      have hsx2 : 2 ≤ sx := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have hsxx : sx ≤ x := by
        nlinarith [Real.sqrt_nonneg x, Real.mul_self_sqrt hx_pos.le]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := sx)
        (hR_int'.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hsx2 hsxx)))
        (hR_int'.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hsx2 hsxx)))]
      have hlo_int : ‖∫ t in (2 : ℝ)..sx, deriv f t * R t‖ ≤
          K_lin * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        have h1 : ‖∫ t in (2 : ℝ)..sx, deriv f t * R t‖ ≤ K_lin * (sx - 2) := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ)) (b := sx)
            (C := K_lin) fun t ht ↦ by
            rw [Set.uIoc_of_le hsx2] at ht
            exact hpt_bd t ⟨ht.1.le, ht.2.trans hsxx⟩
          rwa [abs_of_nonneg (sub_nonneg.mpr hsx2)] at hb
        have h2 : K_lin * (sx - 2) ≤ K_lin * sx := by
          have : 0 ≤ K_lin := by positivity
          nlinarith
        exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq
          (by ring))
      have hhi_int : ‖∫ t in sx..x, deriv f t * R t‖ ≤
          K_lin * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        have hpt_hi : ∀ t ∈ Set.Ioc sx x,
            ‖deriv f t * R t‖ ≤ K_lin * Real.exp (-c * Real.sqrt (Real.log x)) := fun t ht ↦ by
          have ht2 : 2 ≤ t := hsx2.trans ht.1.le
          have ht0_pos : 0 < t := by linarith
          have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
          have hlogt_sx : Real.log sx ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
          have hlogsx_eq : Real.log sx = Real.log x / 2 := by
            dsimp only [sx]; rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]; ring
          have hsqrt_t : Real.sqrt (Real.log x) / Real.sqrt 2 ≤ Real.sqrt (Real.log t) := by
            rw [← Real.sqrt_div hlogx_nn 2, ← hlogsx_eq]
            exact Real.sqrt_le_sqrt hlogt_sx
          have hexp_t : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤
              Real.exp (-c * Real.sqrt (Real.log x)) := by
            refine Real.exp_le_exp.mpr ?_
            have hc_s2 : c ≤ c₁ / Real.sqrt 2 := min_le_left _ _
            have hmul : c * Real.sqrt (Real.log x) ≤ (c₁ / Real.sqrt 2) * Real.sqrt (Real.log x) :=
              mul_le_mul_of_nonneg_right hc_s2 (Real.sqrt_nonneg _)
            have hmul2 : (c₁ / Real.sqrt 2) * Real.sqrt (Real.log x) =
                c₁ * (Real.sqrt (Real.log x) / Real.sqrt 2) := by ring
            have hmul3 :
                c₁ * (Real.sqrt (Real.log x) / Real.sqrt 2) ≤ c₁ * Real.sqrt (Real.log t) :=
              mul_le_mul_of_nonneg_left hsqrt_t hc₁.le
            linarith
          rw [hderiv_eq t ⟨ht2, ht.2⟩, norm_mul, Complex.norm_real, norm_neg,
            Real.norm_of_nonneg (by positivity)]
          have hlogt2 : (Real.log 2) ^ 2 ≤ Real.log t ^ 2 :=
            pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log (by norm_num) ht2) 2
          calc (t⁻¹ / Real.log t ^ 2) * ‖R t‖
              ≤ (t⁻¹ / (Real.log 2) ^ 2) * (C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t))) := by
                exact mul_le_mul
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogt2)
                  (hR_bd t ht2) (norm_nonneg _) (by positivity)
            _ ≤ (t⁻¹ / (Real.log 2) ^ 2) * (C₁ * t * Real.exp (-c * Real.sqrt (Real.log x))) := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_t (by positivity)) (by positivity)
            _ = K_lin * Real.exp (-c * Real.sqrt (Real.log x)) := by
                dsimp only [K_lin]; field_simp [ht0_pos.ne', hlog2_pos.ne']
        have h1 : ‖∫ t in sx..x, deriv f t * R t‖ ≤
            (K_lin * Real.exp (-c * Real.sqrt (Real.log x))) * (x - sx) := by
          have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := sx) (b := x)
            (C := K_lin * Real.exp (-c * Real.sqrt (Real.log x))) fun t ht ↦ by
            rw [Set.uIoc_of_le hsxx] at ht; exact hpt_hi t ht
          rwa [abs_of_nonneg (sub_nonneg.mpr hsxx)] at hb
        have h2 : x - sx ≤ x := by linarith [show 0 ≤ sx by positivity]
        calc ‖∫ t in sx..x, deriv f t * R t‖
            ≤ (K_lin * Real.exp (-c * Real.sqrt (Real.log x))) * (x - sx) := h1
          _ ≤ (K_lin * Real.exp (-c * Real.sqrt (Real.log x))) * x :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = K_lin * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
      have h1e : 1 ≤ Real.exp (c ^ 2 / 2) := Real.one_le_exp (by positivity)
      calc ‖(∫ t in (2 : ℝ)..sx, deriv f t * R t) + ∫ t in sx..x, deriv f t * R t‖
          ≤ ‖∫ t in (2 : ℝ)..sx, deriv f t * R t‖ +
              ‖∫ t in sx..x, deriv f t * R t‖ := norm_add_le _ _
        _ ≤ K_lin * x * Real.exp (-c * Real.sqrt (Real.log x)) +
              K_lin * x * Real.exp (-c * Real.sqrt (Real.log x)) := add_le_add hlo_int hhi_int
        _ = (2 * K_lin * 1) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
        _ ≤ (K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2)) * x *
              Real.exp (-c * Real.sqrt (Real.log x)) := by
            have hK0 : 0 ≤ K_lin := by positivity
            have hsum_c : 2 * K_lin * 1 ≤ K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2) := by
              nlinarith
            gcongr
    · push Not at h4
      have h1 : ‖∫ t in (2 : ℝ)..x, deriv f t * R t‖ ≤ K_lin * (x - 2) := by
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (2 : ℝ)) (b := x)
          (C := K_lin) fun t ht ↦ by
          rw [Set.uIoc_of_le hx] at ht
          exact hpt_bd t ⟨ht.1.le, ht.2⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr hx)] at hb
      have h2 : K_lin * (x - 2) ≤ 2 * K_lin := by nlinarith [show 0 ≤ K_lin by positivity]
      calc _ ≤ 2 * K_lin := h1.trans h2
        _ ≤ (2 * K_lin) * (Real.exp (c ^ 2 / 2) * x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            le_mul_of_one_le_right (by positivity) h1_le_exp
        _ ≤ (K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2)) * x *
              Real.exp (-c * Real.sqrt (Real.log x)) := by
            nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-c * Real.sqrt (Real.log x))).le,
              show 0 ≤ K_lin by positivity]
  rw [hdecomp]
  calc ‖m * ((2 : ℂ) / (Real.log 2 : ℂ)) + (R x / (Real.log x : ℂ)) -
          ∫ t in Set.Ioc 2 x, deriv f t * R t‖
      ≤ ‖m * ((2 : ℂ) / (Real.log 2 : ℂ))‖ + ‖R x / (Real.log x : ℂ)‖ +
          ‖∫ t in Set.Ioc 2 x, deriv f t * R t‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * ‖m‖ / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          (C₁ / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          (K_lin + 2 * K_lin * Real.exp (c ^ 2 / 2)) * x *
            Real.exp (-c * Real.sqrt (Real.log x)) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
        dsimp only [C]
        nlinarith [mul_nonneg hx_pos.le (Real.exp_pos (-c * Real.sqrt (Real.log x))).le]

/-- **Abel partial summation for Frobenian Mertens harmonic sums**: if
`∑_{p ≤ x} ρ(p) log p = m x + O(x exp(-c₁ √(log x)))` for `x ≥ 2`, and `ρ` being real-valued on
primes implies `m.im = 0`, then there exist `C_ρ : ℂ` and `M > 0` (with `C_ρ.im = 0` whenever
`ρ` is real-valued on primes) such that
`‖∑_{p ≤ x} ρ(p) / p - (m log(log x) + C_ρ)‖ ≤ M / log x` for all `x ≥ 2`. -/
theorem abel_mertensSum_of_primeLog_sub_le (ρ : ℕ → ℂ) (m : ℂ)
    (hm_im : (∀ p : ℕ, p.Prime → (ρ p).im = 0) → m.im = 0) {c₁ C₁ : ℝ}
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁)
    (hlog : ∀ x : ℝ, 2 ≤ x →
      ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p * (Real.log p : ℂ)) -
        m * (x : ℂ)‖ ≤ C₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x))) :
    ∃ (C_ρ : ℂ) (M : ℝ), 0 < M ∧
      ((∀ p : ℕ, p.Prime → (ρ p).im = 0) → C_ρ.im = 0) ∧
      ∀ x : ℝ, 2 ≤ x →
        ‖(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ)) -
          (m * (Real.log (Real.log x) : ℂ) + C_ρ)‖ ≤ M / Real.log x := by
  classical
  let a : ℕ → ℂ := fun n ↦ if n.Prime then ρ n * (Real.log n : ℂ) else 0
  let ϑ : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, a k
  let R : ℝ → ℂ := fun t ↦ ϑ t - m * (t : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have hϑ_eq (t : ℝ) :
      ϑ t = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, ρ p * (Real.log p : ℂ) := by
    dsimp only [ϑ, a]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hn⟩, hp⟩ ↦ ⟨⟨hp.pos, hn⟩, hp⟩,
        fun ⟨⟨_, hn⟩, hp⟩ ↦ ⟨⟨Nat.zero_le _, hn⟩, hp⟩⟩)
      fun _ _ ↦ rfl
  have hR_bd : ∀ t : ℝ, 2 ≤ t → ‖R t‖ ≤ C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t)) :=
    fun t ht ↦ by simpa only [R, hϑ_eq t] using hlog t ht
  let f : ℝ → ℂ := fun t ↦ (((t * Real.log t)⁻¹ : ℝ) : ℂ)
  have hf_hasDeriv : ∀ t : ℝ, 1 < t →
      HasDerivAt f ((-(1 + Real.log t) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) t := fun t ht ↦ by
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos ht).ne'
    have hd_prod : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have hmul0 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlog0
    have hd_real : HasDerivAt (fun s : ℝ ↦ (s * Real.log s)⁻¹)
        (-(1 + Real.log t) / (t ^ 2 * Real.log t ^ 2)) t :=
      (hd_prod.inv hmul0).congr_deriv (by field_simp [ht0, hlog0]; ring)
    exact hd_real.ofReal_comp
  have hderiv_eq : ∀ t : ℝ, 1 < t →
      deriv f t = ((-(1 + Real.log t) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ) :=
    fun t ht ↦ (hf_hasDeriv t ht).deriv
  have hg_cont : ContinuousOn
      (fun t : ℝ ↦ ((-(1 + Real.log t) / (t ^ 2 * Real.log t ^ 2) : ℝ) : ℂ)) (Set.Ioi 1) :=
    Complex.continuous_ofReal.comp_continuousOn <|
      (ContinuousOn.neg (continuousOn_const.add (Real.continuousOn_log.mono
        (fun t ht ↦ mt Set.mem_singleton_iff.mp (by linarith [Set.mem_Ioi.mp ht]))))).div
        ((continuousOn_id.pow 2).mul
          ((Real.continuousOn_log.mono (fun t ht ↦
            mt Set.mem_singleton_iff.mp (by linarith [Set.mem_Ioi.mp ht]))).pow 2))
        (fun t ht ↦ mul_ne_zero (pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp ht]))
          (pow_ne_zero 2 (Real.log_pos (Set.mem_Ioi.mp ht)).ne'))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K_dom : ℝ := C₁ * (4 / c₁ ^ 2) * (1 + (Real.log 2)⁻¹)
  have hK_dom_nn : 0 ≤ K_dom := by positivity
  let tailIntegrand : ℝ → ℂ := fun t ↦ (-deriv f t) * R t
  have htail_meas : AEStronglyMeasurable tailIntegrand (volume.restrict (Set.Ioi 2)) := by
    have hR_meas : Measurable R := by
      have hϑ_meas : Measurable ϑ :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ ∑ k ∈ Finset.Icc 0 n, a k)).comp
          Nat.measurable_floor
      exact hϑ_meas.sub (measurable_const.mul Complex.continuous_ofReal.measurable)
    have hdf_meas : AEStronglyMeasurable (fun t : ℝ ↦ -deriv f t) (volume.restrict (Set.Ioi 2)) :=
      ((hg_cont.mono (Set.Ioi_subset_Ioi (by norm_num : (1 : ℝ) ≤ 2))).neg.congr fun t ht ↦ by
        simp [hderiv_eq t (lt_trans one_lt_two (Set.mem_Ioi.mp ht))]).aestronglyMeasurable
        measurableSet_Ioi
    exact hdf_meas.mul hR_meas.aestronglyMeasurable
  have htail_pt : ∀ t : ℝ, 2 < t →
      ‖tailIntegrand t‖ ≤ K_dom * (t⁻¹ / Real.log t ^ 2) := fun t ht ↦ by
    have ht1 : 1 < t := lt_trans one_lt_two ht
    have ht0 : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos ht1
    have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.le
    have h1_log : 1 + Real.log t ≤ (1 + (Real.log 2)⁻¹) * Real.log t := by
      have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log t := by
        rw [← div_eq_inv_mul, one_le_div hlog2_pos]
        exact hlogt_ge
      linarith
    have hexp_inv_log : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤ (4 / c₁ ^ 2) / Real.log t := by
      have hlin : (c₁ / 2) * Real.sqrt (Real.log t) ≤
          Real.exp ((c₁ / 2) * Real.sqrt (Real.log t)) := by
        linarith [Real.add_one_le_exp ((c₁ / 2) * Real.sqrt (Real.log t))]
      have hsq : ((c₁ / 2) * Real.sqrt (Real.log t)) ^ 2 ≤
          (Real.exp ((c₁ / 2) * Real.sqrt (Real.log t))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      have hsq1 : ((c₁ / 2) * Real.sqrt (Real.log t)) ^ 2 = (c₁ ^ 2 / 4) * Real.log t := by
        rw [mul_pow, Real.sq_sqrt hlogt_pos.le]; ring
      have hsq2 : (Real.exp ((c₁ / 2) * Real.sqrt (Real.log t))) ^ 2 =
          Real.exp (c₁ * Real.sqrt (Real.log t)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hsq1, hsq2] at hsq
      rw [show -c₁ * Real.sqrt (Real.log t) = -(c₁ * Real.sqrt (Real.log t)) by ring,
        Real.exp_neg]
      calc (Real.exp (c₁ * Real.sqrt (Real.log t)))⁻¹
          ≤ ((c₁ ^ 2 / 4) * Real.log t)⁻¹ := inv_anti₀ (by positivity) hsq
        _ = (4 / c₁ ^ 2) / Real.log t := by field_simp [hc₁.ne', hlogt_pos.ne']
    dsimp only [tailIntegrand]
    rw [norm_mul, norm_neg, hderiv_eq t ht1, Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
    calc ((1 + Real.log t) / (t ^ 2 * Real.log t ^ 2)) * ‖R t‖
        ≤ (((1 + (Real.log 2)⁻¹) * Real.log t) / (t ^ 2 * Real.log t ^ 2)) *
            (C₁ * t * ((4 / c₁ ^ 2) / Real.log t)) := by
          gcongr; exact (hR_bd t ht.le).trans (by gcongr)
      _ = K_dom * (t⁻¹ / Real.log t ^ 2) := by
          dsimp only [K_dom]; field_simp [ht0.ne', hlogt_pos.ne']
  have htail_int : IntegrableOn tailIntegrand (Set.Ioi 2) := by
    refine ((integrableOn_inv_div_log_sq_Ioi one_lt_two).const_mul K_dom).mono' htail_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact htail_pt t (Set.mem_Ioi.mp ht)
  set C_ρ : ℂ := m * (((Real.log 2)⁻¹ - Real.log (Real.log 2) : ℝ) : ℂ) +
    ∫ t in Set.Ioi 2, tailIntegrand t
  set M : ℝ := C₁ + K_dom + 1
  refine ⟨C_ρ, M, by positivity, ?_, fun x hx ↦ ?_⟩
  · intro hreal
    have hm_im' : m.im = 0 := hm_im hreal
    have ha_im : ∀ k : ℕ, (a k).im = 0 := fun k ↦ by
      dsimp only [a]
      split_ifs with hk
      · rw [Complex.mul_im, hreal k hk, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      · simp
    have hR_im : ∀ t : ℝ, (R t).im = 0 := fun t ↦ by
      dsimp only [R, ϑ]
      rw [Complex.sub_im, Complex.im_sum, Finset.sum_eq_zero (fun k _ ↦ ha_im k),
        Complex.mul_im, hm_im', Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero]
    have htail_im : ∀ t : ℝ, 2 < t → (tailIntegrand t).im = 0 := fun t ht ↦ by
      dsimp only [tailIntegrand]
      rw [hderiv_eq t (lt_trans one_lt_two ht), Complex.mul_im, Complex.neg_im,
        Complex.ofReal_im, neg_zero, zero_mul, hR_im t, mul_zero, add_zero]
    have hint_im : (∫ t in Set.Ioi 2, tailIntegrand t).im = 0 := by
      have hcomm := Complex.imCLM.integral_comp_comm htail_int
      change Complex.imCLM (∫ t in Set.Ioi 2, tailIntegrand t) = 0
      rw [← hcomm]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ htail_im t (Set.mem_Ioi.mp ht)
    dsimp only [C_ρ]
    rw [Complex.add_im, Complex.mul_im, hm_im', Complex.ofReal_im, mul_zero, zero_mul, add_zero,
      hint_im, add_zero]
  · have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t :=
      fun t ht ↦ (hf_hasDeriv t (by linarith [ht.1])).differentiableAt
    have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) :=
      (hg_cont.mono fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1])).integrableOn_Icc.congr_fun
        (fun t ht ↦ (hderiv_eq t (by linarith [ht.1])).symm) measurableSet_Icc
    have hAbel := sum_mul_eq_sub_integral_mul₁ a ha0 ha1 x hf_diff hf_int
    have hsum_LHS : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (f k) * a k =
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ) := by
      have h01 : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (f k) * a k =
          ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, (f k) * a k := by
        have hsub : Finset.Icc 2 ⌊x⌋₊ ⊆ Finset.Icc 0 ⌊x⌋₊ :=
          Finset.Icc_subset_Icc (by norm_num) le_rfl
        symm
        refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
        have hk01 : k = 0 ∨ k = 1 := by simp only [Finset.mem_Icc] at hk hnot; omega
        rcases hk01 with rfl | rfl <;> simp [ha0, ha1]
      rw [h01, ← Finset.sum_filter_of_ne (p := Nat.Prime) (fun k hk hne ↦ by
        by_contra hnp; simp [a, hnp] at hne)]
      refine Finset.sum_congr (by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨hp, hpr⟩ ↦ ⟨⟨hpr.pos, hp.2⟩, hpr⟩,
          fun ⟨hp, hpr⟩ ↦ ⟨⟨hpr.two_le, hp.2⟩, hpr⟩⟩)
        fun p hp ↦ ?_
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
      have hlogp : (Real.log p : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp_pr.one_lt)).ne'
      dsimp only [f, a]
      simp only [hp_pr, ↓reduceIte]
      rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp [hp0, hlogp]
    have hmain_int : -(∫ t in Set.Ioc 2 x, deriv f t * (m * (t : ℂ))) =
        m * ((Real.log (Real.log x) : ℂ) - (Real.log (Real.log 2) : ℂ) +
          ((Real.log 2 : ℂ)⁻¹ - (Real.log x : ℂ)⁻¹)) := by
      have heq : Set.EqOn (fun t ↦ -(deriv f t * (m * (t : ℂ))))
          (fun t ↦ m * (((t⁻¹ / Real.log t + t⁻¹ / Real.log t ^ 2 : ℝ) : ℂ))) (Set.Ioc 2 x) :=
        fun t ht ↦ by
        dsimp only
        have ht1 : 1 < t := lt_trans one_lt_two ht.1
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hlog0 : (Real.log t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos ht1).ne'
        rw [hderiv_eq t ht1, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
          Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow,
          Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_inv,
          Complex.ofReal_pow]
        field_simp [ht0, hlog0]; ring
      rw [← integral_neg, setIntegral_congr_fun measurableSet_Ioc heq, integral_const_mul,
        ← intervalIntegral.integral_of_le hx, intervalIntegral.integral_ofReal]
      have hcont1 : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t) (Set.Icc 2 x) :=
        (continuousOn_id.inv₀ (fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne')).div
          (Real.continuousOn_log.mono (fun t ht ↦
            mt Set.mem_singleton_iff.mp (by linarith [ht.1])))
          (fun t ht ↦ (Real.log_pos (by linarith [ht.1])).ne')
      have hcont2 : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Icc 2 x) :=
        (continuousOn_id.inv₀ (fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne')).div
          ((Real.continuousOn_log.mono (fun t ht ↦
            mt Set.mem_singleton_iff.mp (by linarith [ht.1]))).pow 2)
          (fun t ht ↦ pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      rw [intervalIntegral.integral_add (hcont1.intervalIntegrable_of_Icc hx)
        (hcont2.intervalIntegrable_of_Icc hx),
        integral_inv_div_log one_lt_two (by linarith),
        integral_inv_div_log_sq one_lt_two (by linarith)]
      rw [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_inv,
        Complex.ofReal_inv]
    have hIoc_ϑ : -(∫ t in Set.Ioc 2 x, deriv f t * ϑ t) =
        -(∫ t in Set.Ioc 2 x, deriv f t * (m * (t : ℂ))) +
          ∫ t in Set.Ioc 2 x, tailIntegrand t := by
      have hint_ϑ : IntegrableOn (fun t ↦ deriv f t * ϑ t) (Set.Ioc 2 x) :=
        (integrableOn_mul_sum_Icc a (by norm_num : (0 : ℝ) ≤ 2) hf_int).mono_set
          Ioc_subset_Icc_self
      have hint_main : IntegrableOn (fun t ↦ deriv f t * (m * (t : ℂ))) (Set.Ioc 2 x) :=
        ((hg_cont.mono (fun t ht ↦ Set.mem_Ioi.mpr (by linarith [ht.1]))).congr
          (fun t ht ↦ hderiv_eq t (by linarith [ht.1]))).mul
          (continuous_const.mul Complex.continuous_ofReal).continuousOn |>.integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
      have hint_tail_Ioc : IntegrableOn tailIntegrand (Set.Ioc 2 x) :=
        htail_int.mono_set Ioc_subset_Ioi_self
      have hadd : (∫ t in Set.Ioc 2 x, -(deriv f t * (m * (t : ℂ)))) +
            ∫ t in Set.Ioc 2 x, tailIntegrand t =
          ∫ t in Set.Ioc 2 x, (-(deriv f t * (m * (t : ℂ))) + tailIntegrand t) :=
        (integral_add hint_main.neg hint_tail_Ioc).symm
      rw [← integral_neg, ← integral_neg, hadd]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      dsimp only [tailIntegrand, R]; ring
    have htail_split : ∫ t in Set.Ioi 2, tailIntegrand t =
        (∫ t in Set.Ioc 2 x, tailIntegrand t) + ∫ t in Set.Ioi x, tailIntegrand t := by
      have hdisj : Disjoint (Set.Ioc 2 x) (Set.Ioi x) := by
        rw [Set.disjoint_iff]; intro t ⟨ht1, ht2⟩; exact absurd ht1.2 (not_le.mpr ht2)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hx, setIntegral_union hdisj measurableSet_Ioi
        (htail_int.mono_set Ioc_subset_Ioi_self)
        (htail_int.mono_set (Set.Ioi_subset_Ioi hx))]
    have hdecomp : (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, ρ p / (p : ℂ)) -
          (m * (Real.log (Real.log x) : ℂ) + C_ρ) =
        R x / ((x * Real.log x : ℝ) : ℂ) - ∫ t in Set.Ioi x, tailIntegrand t := by
      have hAbel' : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * a k =
          f x * ϑ x - ∫ t in Set.Ioc 2 x, deriv f t * ϑ t := hAbel
      rw [← hsum_LHS, hAbel', sub_eq_add_neg (f x * ϑ x), hIoc_ϑ, hmain_int]
      have hx_pos : (0 : ℝ) < x := by linarith
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hlogx0 : (Real.log x : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.log_pos (by linarith)).ne'
      dsimp only [C_ρ, f, R, ϑ]
      rw [htail_split, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub,
        Complex.ofReal_inv]
      field_simp [hx0, hlogx0]; ring
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have h1_bd : ‖R x / ((x * Real.log x : ℝ) : ℂ)‖ ≤ C₁ / Real.log x := by
      have hx_pos : 0 < x := by linarith
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
      calc ‖R x‖ / (x * Real.log x)
          ≤ (C₁ * x * 1) / (x * Real.log x) := by
            gcongr; exact (hR_bd x hx).trans (by gcongr)
        _ = C₁ / Real.log x := by field_simp [hx_pos.ne', hlogx_pos.ne']
    have h2_bd : ‖∫ t in Set.Ioi x, tailIntegrand t‖ ≤ K_dom / Real.log x := by
      have hsub_int : IntegrableOn tailIntegrand (Set.Ioi x) :=
        htail_int.mono_set (Set.Ioi_subset_Ioi hx)
      have hdom_int : IntegrableOn (fun t ↦ K_dom * (t⁻¹ / Real.log t ^ 2)) (Set.Ioi x) :=
        (integrableOn_inv_div_log_sq_Ioi (by linarith : 1 < x)).const_mul K_dom
      calc ‖∫ t in Set.Ioi x, tailIntegrand t‖
          ≤ ∫ t in Set.Ioi x, ‖tailIntegrand t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioi x, K_dom * (t⁻¹ / Real.log t ^ 2) :=
            setIntegral_mono_on hsub_int.norm hdom_int measurableSet_Ioi fun t ht ↦
              htail_pt t (lt_of_le_of_lt hx (Set.mem_Ioi.mp ht))
        _ = K_dom * ∫ t in Set.Ioi x, t⁻¹ / Real.log t ^ 2 := integral_const_mul _ _
        _ = K_dom * (Real.log x)⁻¹ := by rw [integral_inv_div_log_sq_Ioi (by linarith)]
        _ = K_dom / Real.log x := div_eq_mul_inv _ _
    rw [hdecomp]
    calc ‖R x / ((x * Real.log x : ℝ) : ℂ) - ∫ t in Set.Ioi x, tailIntegrand t‖
        ≤ ‖R x / ((x * Real.log x : ℝ) : ℂ)‖ + ‖∫ t in Set.Ioi x, tailIntegrand t‖ :=
          norm_sub_le _ _
      _ ≤ C₁ / Real.log x + K_dom / Real.log x := add_le_add h1_bd h2_bd
      _ = (C₁ + K_dom) / Real.log x := (add_div _ _ _).symm
      _ ≤ M / Real.log x := by
          refine div_le_div_of_nonneg_right ?_ hlogx_pos.le
          dsimp only [M]; linarith

end NumberTheory

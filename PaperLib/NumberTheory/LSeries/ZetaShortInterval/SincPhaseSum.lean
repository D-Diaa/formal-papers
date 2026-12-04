module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincMertens
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincPhaseBound

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Oscillatory Sinc-Phase Prime Sum via Abel Summation

This module proves the uniform $O(a^2)$ Abel-summation comparison between the prime sum
$D_{a, X}(v) = \sum_{p \le X} \varphi_v(a \log p) / p$ and the continuous oscillatory integral
$\int_{a \log 2}^{a \log X} \varphi_v(y)\,dy/y$ uniformly over
$(v, X) \in [-1, 1] \times [e^{1/a}, \infty)$.

## Main declarations

- `RiemannZeta.exists_abs_sum_sincPhaseKernel_sub_integral_le`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 2. Abel Summation of the Oscillatory Prime Sum $D_{a, X}(v)$ -/

private lemma spBlock_sum_err {a v X : ℝ} (ha : 0 < a) {K : ℕ}
    (uk : ℕ → ℝ) (huk_def : ∀ k, uk k =
      if k = 0 then 2 else if k ≤ K then Real.exp ((k : ℝ) * Real.pi / a) else X)
    (hK_def : K = ⌊a * Real.log X / Real.pi⌋₊)
    (huk_ge2 : ∀ k : ℕ, 2 ≤ uk k) (huk_mono : ∀ k : ℕ, uk k ≤ uk (k + 1))
    (ψ ψ' : ℕ → ℝ → ℝ)
    (hψ_def : ∀ k t, ψ k t = (-1 : ℝ) ^ k *
      (Real.cos (v * (a * Real.log t)) - Real.sin (a * Real.log t) / (a * Real.log t)))
    (hψ_deriv : ∀ k : ℕ, ∀ t : ℝ, 2 ≤ t → HasDerivAt (ψ k) (ψ' k t) t)
    (hψ'_cont : ∀ k : ℕ, ∀ u w : ℝ, 2 ≤ u → u ≤ w → ContinuousOn (ψ' k) (Set.Icc u w))
    (hψ_eq_open : ∀ k : ℕ, k ≤ K → ∀ t : ℝ, uk k < t → t < uk (k + 1) →
      ψ k t = sincPhaseKernel v (a * Real.log t)) :
    ∀ k : ℕ, k ≤ K →
      |(∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
        ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
          ψ k (uk (k + 1)) * (EulerProduct.mertensSecondSum (uk (k + 1)) -
            (Real.log (Real.log (uk (k + 1))) + EulerProduct.meisselMertensConstant)) -
          ψ k (uk k) * (EulerProduct.mertensSecondSum (uk k) -
            (Real.log (Real.log (uk k)) + EulerProduct.meisselMertensConstant)) -
          ∫ t in (uk k)..(uk (k + 1)), ψ' k t * (EulerProduct.mertensSecondSum t -
            (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)))| ≤
      if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  intro k hkK
  set u := uk k
  set w := uk (k + 1)
  have hu2 : 2 ≤ u := huk_ge2 k
  have huw : u ≤ w := huk_mono k
  have habel := prime_sum_Ioc_abel_err hu2 huw
    (fun t ht ↦ hψ_deriv k t (hu2.trans ht.1)) (hψ'_cont k u w hu2 huw)
  have hint_eq : (∫ t in u..w, ψ k t / (t * Real.log t)) =
      ∫ y in (a * Real.log u)..(a * Real.log w), sincPhaseKernel v y / y := by
    have h1 : (∫ t in u..w, ψ k t / (t * Real.log t)) =
        ∫ y in (a * Real.log u)..(a * Real.log w),
          ((-1 : ℝ) ^ k * (Real.cos (v * y) - Real.sin y / y)) / y := by
      have hh : ContinuousOn (fun y : ℝ ↦ (-1 : ℝ) ^ k * (Real.cos (v * y) - Real.sin y / y))
          (Set.Icc (a * Real.log u) (a * Real.log w)) :=
        continuousOn_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)
          |>.continuousOn).sub (Real.continuous_sin.continuousOn.div continuousOn_id
            fun y (hy : y ∈ Set.Icc _ _) ↦
              ((mul_pos ha (Real.log_pos (one_lt_two.trans_le hu2))).trans_le hy.1).ne'))
      simp_rw [hψ_def]
      exact integral_comp_mul_log_div ha (one_lt_two.trans_le hu2) huw hh
    rw [h1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (a * Real.log w))] with y hy hyI
    have hlog_le : a * Real.log u ≤ a * Real.log w :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_two.trans_le hu2) huw) ha.le
    rw [Set.uIoc_of_le hlog_le] at hyI
    have hy_lt : y < a * Real.log w := lt_of_le_of_ne hyI.2 (by simpa using hy)
    set t : ℝ := Real.exp (y / a)
    have ht_log : a * Real.log t = y := by
      dsimp only [t]; rw [Real.log_exp, mul_div_cancel₀ _ ha.ne']
    have ht_lo : u < t := by
      rw [← Real.exp_log (zero_lt_two.trans_le hu2)]
      exact Real.exp_lt_exp.mpr ((lt_div_iff₀ ha).mpr (by linarith [hyI.1]))
    have ht_hi : t < w := by
      rw [← Real.exp_log (zero_lt_two.trans_le (hu2.trans huw))]
      exact Real.exp_lt_exp.mpr ((div_lt_iff₀ ha).mpr (by linarith))
    have heq := hψ_eq_open k hkK t ht_lo ht_hi
    rw [hψ_def] at heq
    rw [ht_log] at heq
    rw [heq]
  rw [hint_eq] at habel
  have hdiff_sum : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
        if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
      (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊, if p.Prime then ψ k p / (p : ℝ) else 0) =
      ∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
        if p.Prime ∧ (p : ℝ) = w then (sincPhaseKernel v (a * Real.log p) - ψ k p) / (p : ℝ)
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_lo : u < (p : ℝ) :=
      (Nat.floor_lt (zero_le_two.trans hu2)).mp (Finset.mem_Ioc.mp hp).1
    have hp_hi : (p : ℝ) ≤ w :=
      (Nat.le_floor_iff (zero_le_two.trans (hu2.trans huw))).mp (Finset.mem_Ioc.mp hp).2
    by_cases hpr : p.Prime
    · by_cases hpw : (p : ℝ) = w
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hpr).elim, ite_eq_left_iff.mpr fun h ↦ (h hpr).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ⟨hpr, hpw⟩).elim, sub_div]
      · have hlt : (p : ℝ) < w := lt_of_le_of_ne hp_hi hpw
        rw [ite_eq_left_iff.mpr fun h ↦ (h hpr).elim, ite_eq_left_iff.mpr fun h ↦ (h hpr).elim,
          ite_eq_right_iff.mpr fun h ↦ (hpw h.2).elim, hψ_eq_open k hkK p hp_lo hlt, sub_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpr h).elim, ite_eq_right_iff.mpr fun h ↦ (hpr h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hpr h.1).elim, sub_self]
  have hdiff_eq : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
        if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
      ((∫ y in (a * Real.log u)..(a * Real.log w), sincPhaseKernel v y / y) +
        ψ k w * E w - ψ k u * E u - ∫ t in u..w, ψ' k t * E t) =
      ∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
        if p.Prime ∧ (p : ℝ) = w then (sincPhaseKernel v (a * Real.log p) - ψ k p) / (p : ℝ)
        else 0 := by
    rw [← hdiff_sum]; dsimp only [E, L]; linarith
  rw [hdiff_eq]
  have hw_eq : w = if k < K then Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else X := by
    dsimp only [w]; rw [huk_def]
    rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
    by_cases hk : k < K
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (Nat.succ_le_of_lt hk)).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hk (Nat.lt_of_succ_le h)).elim]
  have hbd_2w : |∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
      if p.Prime ∧ (p : ℝ) = w then (sincPhaseKernel v (a * Real.log p) - ψ k p) / (p : ℝ)
      else 0| ≤ 2 / w := by
    by_cases hex : ∃ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊, p.Prime ∧ (p : ℝ) = w
    · rcases hex with ⟨p₀, hp₀_mem, hp₀_pr, hp₀_w⟩
      have hsingle : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
            if p.Prime ∧ (p : ℝ) = w then (sincPhaseKernel v (a * Real.log p) - ψ k p) / (p : ℝ)
            else 0) =
          (sincPhaseKernel v (a * Real.log p₀) - ψ k p₀) / (p₀ : ℝ) := by
        rw [Finset.sum_eq_single p₀]
        · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hp₀_pr, hp₀_w⟩).elim]
        · intro p _ hpne
          rw [ite_eq_right_iff.mpr fun h ↦ (hpne (Nat.cast_injective (h.2.trans hp₀_w.symm))).elim]
        · intro h; exact (h hp₀_mem).elim
      rw [hsingle, hp₀_w]
      have hw0 : 0 < w := zero_lt_two.trans_le (hu2.trans huw)
      have hφ_sub : |sincPhaseKernel v (a * Real.log p₀) - ψ k p₀| ≤ 2 := by
        rw [sincPhaseKernel_def]
        rw [hψ_def]
        have hsin_eq : |Real.sin (a * Real.log p₀)| =
            (-1 : ℝ) ^ k * Real.sin (a * Real.log p₀) := by
          have hy_hi : a * Real.log p₀ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
            rw [hp₀_w, hw_eq]; split_ifs with hk
            · rw [Real.log_exp, mul_div_cancel₀ _ ha.ne']
            · have hk_eq : k = K := by omega
              subst hk_eq
              have hfl := (div_lt_iff₀ Real.pi_pos).mp
                (Nat.lt_floor_add_one (a * Real.log X / Real.pi))
              rw [← hK_def] at hfl; push_cast; linarith
          have hy_lo : (k : ℝ) * Real.pi ≤ a * Real.log p₀ := by
            rcases eq_or_ne k 0 with rfl | hk0
            · simp only [Nat.cast_zero, zero_mul]
              exact mul_nonneg ha.le
                (Real.log_nonneg (one_le_two.trans (hp₀_w.symm ▸ hu2.trans huw)))
            · have huk_eq : uk k = Real.exp ((k : ℝ) * Real.pi / a) := by
                rw [huk_def]
                rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
                  ite_eq_left_iff.mpr fun h ↦ (h hkK).elim]
              have hle : Real.exp ((k : ℝ) * Real.pi / a) ≤ p₀ := by
                rw [← huk_eq, hp₀_w]; exact huw
              have h1 := Real.log_le_log (Real.exp_pos _) hle
              rw [Real.log_exp] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 ha.le
              rwa [mul_div_cancel₀ _ ha.ne'] at h2
          have h1 : Real.sin (a * Real.log p₀ - (k : ℝ) * Real.pi) ≥ 0 :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by push_cast at hy_hi; linarith)
          have h2 : Real.sin (a * Real.log p₀) =
              (-1 : ℝ) ^ k * Real.sin (a * Real.log p₀ - (k : ℝ) * Real.pi) := by
            have h := Real.sin_add_nat_mul_pi (a * Real.log p₀ - (k : ℝ) * Real.pi) k
            rwa [sub_add_cancel] at h
          rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h1,
            ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        rw [hsin_eq, show sinSign (a * Real.log p₀) * Real.cos (v * (a * Real.log p₀)) -
            (-1 : ℝ) ^ k * Real.sin (a * Real.log p₀) / (a * Real.log p₀) -
            (-1 : ℝ) ^ k * (Real.cos (v * (a * Real.log p₀)) -
              Real.sin (a * Real.log p₀) / (a * Real.log p₀)) =
            (sinSign (a * Real.log p₀) - (-1 : ℝ) ^ k) * Real.cos (v * (a * Real.log p₀)) by ring,
          abs_mul]
        have h1 : |sinSign (a * Real.log p₀) - (-1 : ℝ) ^ k| ≤ 2 :=
          (abs_sub _ _).trans (by rw [abs_sinSign, abs_pow, abs_neg, abs_one, one_pow]; norm_num)
        exact (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
          (mul_one 2)
      rw [abs_div, abs_of_pos hw0, ← hp₀_w]
      exact div_le_div_of_nonneg_right hφ_sub (by linarith [hp₀_w])
    · push Not at hex
      have h0 : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊w⌋₊,
          if p.Prime ∧ (p : ℝ) = w then (sincPhaseKernel v (a * Real.log p) - ψ k p) / (p : ℝ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ (hex p hp h.1 h.2).elim]
      rw [h0, abs_zero]
      exact div_nonneg (by norm_num) (zero_le_two.trans (hu2.trans huw))
  refine hbd_2w.trans_eq ?_
  rw [hw_eq]; split_ifs <;> rfl

private lemma spBlock_int0_bound {a v C₂ : ℝ} (ha : 0 < a) (hv_le : |v| ≤ 1) (hC₂ : 0 < C₂)
    (uk : ℕ → ℝ) (huk0 : uk 0 = 2) (huk_ge2 : ∀ k : ℕ, 2 ≤ uk k)
    (huk_mono : ∀ k : ℕ, uk k ≤ uk (k + 1))
    (ψ' : ℕ → ℝ → ℝ)
    (hψ'_def : ∀ k t, ψ' k t = (-1 : ℝ) ^ k * (-v * Real.sin (v * (a * Real.log t)) -
      ((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2) * (a / t))
    (hψ'_cont : ∀ k : ℕ, ∀ u w : ℝ, 2 ≤ u → u ≤ w → ContinuousOn (ψ' k) (Set.Icc u w))
    (hE_bd : ∀ t : ℝ, 2 ≤ t → |EulerProduct.mertensSecondSum t -
      (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)| ≤ C₂ / Real.log t ^ 3) :
    |∫ t in (uk 0)..(uk 1), ψ' 0 t * (EulerProduct.mertensSecondSum t -
      (Real.log (Real.log t) + EulerProduct.meisselMertensConstant))| ≤
      (4 / 3) * C₂ / Real.log 2 * a ^ 2 := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  have hu2 : 2 ≤ uk 0 := huk_ge2 0
  have huw : uk 0 ≤ uk 1 := huk_mono 0
  have hlog_c : ContinuousOn Real.log (Set.Icc (uk 0) (uk 1)) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc _ _) ↦
      (zero_lt_two.trans_le (hu2.trans ht.1)).ne'
  have hM_int : IntervalIntegrable (fun t : ℝ ↦ ψ' 0 t * E t) volume (uk 0) (uk 1) := by
    have hL_c : ContinuousOn L (Set.Icc (uk 0) (uk 1)) :=
      (Real.continuousOn_log.comp hlog_c fun t (ht : t ∈ Set.Icc _ _) ↦
        (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))).ne').add continuousOn_const
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ ψ' 0 t * EulerProduct.mertensSecondSum t) volume (uk 0) (uk 1) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huw]
      let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
      have h := integrableOn_mul_sum_Icc c (m := 0) (zero_le_two.trans hu2)
        (hψ'_cont 0 (uk 0) (uk 1) hu2 huw).integrableOn_Icc
      refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
      dsimp only; congr 1
      rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ by simp only [c, one_div]
    have h2 : IntervalIntegrable (fun t : ℝ ↦ ψ' 0 t * L t) volume (uk 0) (uk 1) :=
      ((hψ'_cont 0 (uk 0) (uk 1) hu2 huw).mul hL_c).intervalIntegrable_of_Icc huw
    exact (h1.sub h2).congr fun t _ ↦ by dsimp only [E]; ring
  have hdom_int : IntervalIntegrable
      (fun t : ℝ ↦ ((4 / 3) * C₂ * a ^ 2) * (t * Real.log t ^ 2)⁻¹) volume (uk 0) (uk 1) :=
    (continuousOn_const.mul (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c.pow 2))
      fun t (ht : t ∈ Set.Icc _ _) ↦
        (mul_pos (zero_lt_two.trans_le (hu2.trans ht.1))
          (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))))).ne')
      ).intervalIntegrable_of_Icc huw
  calc |∫ t in (uk 0)..(uk 1), ψ' 0 t * E t|
      ≤ ∫ t in (uk 0)..(uk 1), |ψ' 0 t * E t| := intervalIntegral.abs_integral_le_integral_abs huw
    _ ≤ ∫ t in (uk 0)..(uk 1), ((4 / 3) * C₂ * a ^ 2) * (t * Real.log t ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on huw hM_int.abs hdom_int fun t ht ↦ ?_
        have ht2 : 2 ≤ t := hu2.trans ht.1
        have ht0 : 0 < t := zero_lt_two.trans_le ht2
        have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht2)
        have hy0 : 0 < a * Real.log t := mul_pos ha hlt
        have hsin_v : |-v * Real.sin (v * (a * Real.log t))| ≤ a * Real.log t := by
          rw [abs_mul, abs_neg]
          have h1 : |Real.sin (v * (a * Real.log t))| ≤ |v| * (a * Real.log t) := by
            calc |Real.sin (v * (a * Real.log t))| ≤ |v * (a * Real.log t)| :=
                  Real.abs_sin_le_abs
              _ = |v| * (a * Real.log t) := by rw [abs_mul, abs_of_pos hy0]
          calc |v| * |Real.sin (v * (a * Real.log t))|
              ≤ 1 * (1 * (a * Real.log t)) :=
                mul_le_mul hv_le (h1.trans (by nlinarith)) (abs_nonneg _) zero_le_one
            _ = a * Real.log t := by ring
        have hsinc_d : |((a * Real.log t) * Real.cos (a * Real.log t) -
            Real.sin (a * Real.log t)) / (a * Real.log t) ^ 2| ≤ a * Real.log t / 3 :=
          (abs_sinc_deriv_le hy0).trans (min_le_left _ _)
        have hψ0'_bd : |ψ' 0 t| ≤ (4 / 3) * a ^ 2 * Real.log t / t := by
          rw [hψ'_def]
          rw [pow_zero, one_mul, abs_mul, abs_of_pos (div_pos ha ht0)]
          have htri := (abs_sub _ _).trans (add_le_add hsin_v hsinc_d)
          calc _ ≤ (a * Real.log t + a * Real.log t / 3) * (a / t) :=
                mul_le_mul_of_nonneg_right htri (div_pos ha ht0).le
            _ = (4 / 3) * a ^ 2 * Real.log t / t := by ring
        rw [abs_mul]
        calc |ψ' 0 t| * |E t|
            ≤ ((4 / 3) * a ^ 2 * Real.log t / t) * (C₂ / Real.log t ^ 3) :=
              mul_le_mul hψ0'_bd (hE_bd t ht2) (abs_nonneg _) (by positivity)
          _ = ((4 / 3) * C₂ * a ^ 2) * (t * Real.log t ^ 2)⁻¹ := by
              field_simp [ht0.ne', hlt.ne']
    _ = ((4 / 3) * C₂ * a ^ 2) * ∫ t in (uk 0)..(uk 1), (t * Real.log t ^ 2)⁻¹ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ ((4 / 3) * C₂ * a ^ 2) * (Real.log 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hd : ∀ t ∈ Set.uIcc (uk 0) (uk 1),
            HasDerivAt (fun x : ℝ ↦ -(Real.log x)⁻¹) ((t * Real.log t ^ 2)⁻¹) t := by
          intro t ht; rw [Set.uIcc_of_le huw] at ht
          have ht0 : 0 < t := zero_lt_two.trans_le (hu2.trans ht.1)
          have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))
          refine ((Real.hasDerivAt_log ht0.ne').inv hlt.ne').neg.congr_deriv ?_
          field_simp [ht0.ne', hlt.ne']
        have hi : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) volume (uk 0) (uk 1) :=
          (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c.pow 2))
            fun t (ht : t ∈ Set.Icc _ _) ↦
              (mul_pos (zero_lt_two.trans_le (hu2.trans ht.1))
                (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))))).ne'
            ).intervalIntegrable_of_Icc huw
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, huk0]
        linarith [inv_nonneg.mpr (Real.log_nonneg (one_le_two.trans (huk_ge2 1)))]
    _ = (4 / 3) * C₂ / Real.log 2 * a ^ 2 := by ring

private lemma spBlock_int_tail_bound {a v X C₂ : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    (hv_le : |v| ≤ 1) (hC₂ : 0 < C₂) {K : ℕ}
    (uk : ℕ → ℝ) (huk_def : ∀ k, uk k =
      if k = 0 then 2 else if k ≤ K then Real.exp ((k : ℝ) * Real.pi / a) else X)
    (huk_top : uk (K + 1) = X) (huk_ge2 : ∀ k : ℕ, 2 ≤ uk k) (huk_leX : ∀ k : ℕ, uk k ≤ X)
    (huk_mono : ∀ k : ℕ, uk k ≤ uk (k + 1))
    (ψ' : ℕ → ℝ → ℝ)
    (hψ'_def : ∀ k t, ψ' k t = (-1 : ℝ) ^ k * (-v * Real.sin (v * (a * Real.log t)) -
      ((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2) * (a / t))
    (hψ'_cont : ∀ k : ℕ, ∀ u w : ℝ, 2 ≤ u → u ≤ w → ContinuousOn (ψ' k) (Set.Icc u w))
    (hE_bd : ∀ t : ℝ, 2 ≤ t → |EulerProduct.mertensSecondSum t -
      (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)| ≤ C₂ / Real.log t ^ 3) :
    |∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t *
      (EulerProduct.mertensSecondSum t -
        (Real.log (Real.log t) + EulerProduct.meisselMertensConstant))| ≤
      3 * C₂ / (2 * Real.pi ^ 2) * a ^ 2 := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  by_cases hK0 : K = 0
  · subst hK0
    simp only [zero_add, le_refl, Finset.Ico_eq_empty_of_le, Finset.sum_empty, abs_zero]
    positivity
  · have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    have hstep : ∀ k ∈ Finset.Ico 1 (K + 1),
        |∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t| ≤
          3 * C₂ * a * ∫ t in (uk k)..(uk (k + 1)), (t * Real.log t ^ 3)⁻¹ := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      set u := uk k
      set w := uk (k + 1)
      have hu2 : 2 ≤ u := huk_ge2 k
      have huw : u ≤ w := huk_mono k
      have hlog_c : ContinuousOn Real.log (Set.Icc u w) :=
        Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u w) ↦
          (zero_lt_two.trans_le (hu2.trans ht.1)).ne'
      have hM_int : IntervalIntegrable (fun t : ℝ ↦ ψ' k t * E t) volume u w := by
        have hL_c : ContinuousOn L (Set.Icc u w) :=
          (Real.continuousOn_log.comp hlog_c fun t (ht : t ∈ Set.Icc u w) ↦
            (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))).ne').add continuousOn_const
        have h1 : IntervalIntegrable
            (fun t : ℝ ↦ ψ' k t * EulerProduct.mertensSecondSum t) volume u w := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huw]
          let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
          have h := integrableOn_mul_sum_Icc c (m := 0) (zero_le_two.trans hu2)
            (hψ'_cont k u w hu2 huw).integrableOn_Icc
          refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
          dsimp only; congr 1
          rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ by simp only [c, one_div]
        have h2 : IntervalIntegrable (fun t : ℝ ↦ ψ' k t * L t) volume u w :=
          ((hψ'_cont k u w hu2 huw).mul hL_c).intervalIntegrable_of_Icc huw
        exact (h1.sub h2).congr fun t _ ↦ by dsimp only [E]; ring
      have hdom_int : IntervalIntegrable
          (fun t : ℝ ↦ 3 * C₂ * a * (t * Real.log t ^ 3)⁻¹) volume u w :=
        (continuousOn_const.mul (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c.pow 3))
          fun t (ht : t ∈ Set.Icc u w) ↦
            (mul_pos (zero_lt_two.trans_le (hu2.trans ht.1))
              (pow_pos (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))) 3)).ne')
          ).intervalIntegrable_of_Icc huw
      calc |∫ t in u..w, ψ' k t * E t|
          ≤ ∫ t in u..w, |ψ' k t * E t| := intervalIntegral.abs_integral_le_integral_abs huw
        _ ≤ ∫ t in u..w, 3 * C₂ * a * (t * Real.log t ^ 3)⁻¹ := by
            refine intervalIntegral.integral_mono_on huw hM_int.abs hdom_int fun t ht ↦ ?_
            have ht2 : 2 ≤ t := hu2.trans ht.1
            have ht0 : 0 < t := zero_lt_two.trans_le ht2
            have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht2)
            have hy_ge1 : 1 ≤ a * Real.log t := by
              have huk_eq : u = Real.exp ((k : ℝ) * Real.pi / a) := by
                dsimp only [u]; rw [huk_def]
                rw [ite_eq_right_iff.mpr fun h ↦ (by omega),
                  ite_eq_left_iff.mpr fun h ↦ (h hkK).elim]
              have hle : Real.exp ((k : ℝ) * Real.pi / a) ≤ t := by
                rw [← huk_eq]; exact ht.1
              have h1 := Real.log_le_log (Real.exp_pos _) hle
              rw [Real.log_exp] at h1
              have h2 := mul_le_mul_of_nonneg_left h1 ha.le
              rw [mul_div_cancel₀ _ ha.ne'] at h2
              have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
              nlinarith [Real.two_le_pi]
            have hsinc_d : |((a * Real.log t) * Real.cos (a * Real.log t) -
                Real.sin (a * Real.log t)) / (a * Real.log t) ^ 2| ≤ 2 := by
              calc _ ≤ 2 / (a * Real.log t) :=
                    (abs_sinc_deriv_le (zero_lt_one.trans_le hy_ge1)).trans (min_le_right _ _)
                _ ≤ 2 / 1 := div_le_div_of_nonneg_left zero_le_two zero_lt_one hy_ge1
                _ = 2 := div_one 2
            have hψ'_bd : |ψ' k t| ≤ 3 * (a / t) := by
              rw [hψ'_def]
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_pos (div_pos ha ht0)]
              have h1 : |-v * Real.sin (v * (a * Real.log t))| ≤ 1 := by
                rw [abs_mul, abs_neg]
                exact (mul_le_mul hv_le (Real.abs_sin_le_one _) (abs_nonneg _)
                  zero_le_one).trans_eq
                  (mul_one 1)
              have htri := (abs_sub _ _).trans (add_le_add h1 hsinc_d)
              exact mul_le_mul_of_nonneg_right (by linarith) (div_pos ha ht0).le
            rw [abs_mul]
            calc |ψ' k t| * |E t|
                ≤ (3 * (a / t)) * (C₂ / Real.log t ^ 3) :=
                  mul_le_mul hψ'_bd (hE_bd t ht2) (abs_nonneg _) (by positivity)
              _ = 3 * C₂ * a * (t * Real.log t ^ 3)⁻¹ := by
                  field_simp [ht0.ne', hlt.ne']
        _ = 3 * C₂ * a * ∫ t in u..w, (t * Real.log t ^ 3)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
    have htele3 : ∀ m : ℕ, 1 ≤ m → m ≤ K + 1 →
        (∑ k ∈ Finset.Ico 1 m, ∫ t in (uk k)..(uk (k + 1)), (t * Real.log t ^ 3)⁻¹) =
          ∫ t in (uk 1)..(uk m), (t * Real.log t ^ 3)⁻¹ := by
      have hi3 : ∀ u w : ℝ, 2 ≤ u → u ≤ w →
          IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 3)⁻¹) volume u w := fun u w hu huw ↦
        (continuousOn_inv₀.comp (continuousOn_id.mul
          ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u w) ↦
            (zero_lt_two.trans_le (hu.trans ht.1)).ne').pow 3))
          fun t (ht : t ∈ Set.Icc u w) ↦
            (mul_pos (zero_lt_two.trans_le (hu.trans ht.1))
              (pow_pos (Real.log_pos (one_lt_two.trans_le (hu.trans ht.1))) 3)).ne'
          ).intervalIntegrable_of_Icc huw
      intro m hm1 hmK
      induction m with
      | zero => omega
      | succ r ih =>
        rcases eq_or_ne r 0 with rfl | hr0
        · simp
        · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
          rw [Finset.sum_Ico_succ_top hr1, ih hr1 (by omega)]
          have hu1r : uk 1 ≤ uk r := monotone_nat_of_le_succ huk_mono hr1
          exact intervalIntegral.integral_add_adjacent_intervals
            (hi3 (uk 1) (uk r) (huk_ge2 1) hu1r)
            (hi3 (uk r) (uk (r + 1)) (huk_ge2 r) (huk_mono r))
    have hu1_eq : uk 1 = Real.exp (Real.pi / a) := by
      rw [huk_def]
      rw [ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hK1).elim]
      simp
    have hu1X : uk 1 ≤ X := huk_leX 1
    have hint_eval : (∫ t in (uk 1)..X, (t * Real.log t ^ 3)⁻¹) ≤ a ^ 2 / (2 * Real.pi ^ 2) := by
      have hd : ∀ t ∈ Set.uIcc (uk 1) X,
          HasDerivAt (fun x : ℝ ↦ -((2 * Real.log x ^ 2)⁻¹)) ((t * Real.log t ^ 3)⁻¹) t := by
        intro t ht; rw [Set.uIcc_of_le hu1X] at ht
        have ht0 : 0 < t := zero_lt_two.trans_le ((huk_ge2 1).trans ht.1)
        have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ((huk_ge2 1).trans ht.1))
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x ^ 2) (4 * Real.log t / t) t := by
          refine ((HasDerivAt.pow (Real.hasDerivAt_log ht0.ne') 2).const_mul 2).congr_deriv ?_
          field_simp [ht0.ne']; norm_num
        refine (h1.inv (by positivity)).neg.congr_deriv ?_
        field_simp [ht0.ne', hlt.ne']; norm_num
      have hi : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 3)⁻¹) volume (uk 1) X :=
        (continuousOn_inv₀.comp (continuousOn_id.mul
          ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (uk 1) X) ↦
            (zero_lt_two.trans_le ((huk_ge2 1).trans ht.1)).ne').pow 3))
          fun t (ht : t ∈ Set.Icc (uk 1) X) ↦
            (mul_pos (zero_lt_two.trans_le ((huk_ge2 1).trans ht.1))
              (pow_pos (Real.log_pos (one_lt_two.trans_le ((huk_ge2 1).trans ht.1))) 3)).ne'
          ).intervalIntegrable_of_Icc hu1X
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hu1_eq, Real.log_exp]
      have hpos : 0 ≤ (2 * Real.log X ^ 2)⁻¹ := by positivity
      have heq : ((2 * (Real.pi / a) ^ 2)⁻¹ : ℝ) = a ^ 2 / (2 * Real.pi ^ 2) := by
        field_simp [ha.ne', Real.pi_pos.ne']
      linarith
    calc |∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t|
        ≤ ∑ k ∈ Finset.Ico 1 (K + 1), |∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico 1 (K + 1),
            3 * C₂ * a * ∫ t in (uk k)..(uk (k + 1)), (t * Real.log t ^ 3)⁻¹ :=
          Finset.sum_le_sum hstep
      _ = 3 * C₂ * a * ∫ t in (uk 1)..X, (t * Real.log t ^ 3)⁻¹ := by
          rw [← Finset.mul_sum, htele3 (K + 1) (by omega) le_rfl, huk_top]
      _ ≤ 3 * C₂ * a * (a ^ 2 / (2 * Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_eval (by positivity)
      _ ≤ 3 * C₂ / (2 * Real.pi ^ 2) * a ^ 2 := by
          have ha3 : a ^ 3 ≤ a ^ 2 := by nlinarith
          calc 3 * C₂ * a * (a ^ 2 / (2 * Real.pi ^ 2)) =
                (3 * C₂ / (2 * Real.pi ^ 2)) * a ^ 3 := by ring
            _ ≤ (3 * C₂ / (2 * Real.pi ^ 2)) * a ^ 2 :=
                mul_le_mul_of_nonneg_left ha3 (by positivity)

private lemma spBlock_mis_bound {a X : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    (hX : Real.exp (1 / a) ≤ X) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X) ≤ 8 * a ^ 2 := by
  rw [Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ (lt_irrefl K h).elim]
  have hX_bd : 2 / X ≤ 4 * a ^ 2 := by
    have h1 : (1 / a) ^ 2 / 2 ≤ Real.exp (1 / a) := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / a by positivity) 3
      simp [Finset.sum_range_succ] at h
      have hnn : 0 ≤ a⁻¹ := by positivity
      rw [one_div, inv_pow]; linarith
    calc 2 / X ≤ 2 / Real.exp (1 / a) := div_le_div_of_nonneg_left zero_le_two (Real.exp_pos _) hX
      _ ≤ 2 / ((1 / a) ^ 2 / 2) := div_le_div_of_nonneg_left zero_le_two (by positivity) h1
      _ = 4 * a ^ 2 := by field_simp [ha.ne']; norm_num
  have hgeom_bd : (∑ k ∈ Finset.range K,
      if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X) ≤ 4 * a ^ 2 := by
    have heq : (∑ k ∈ Finset.range K,
          if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X) =
        ∑ k ∈ Finset.range K, 2 * (Real.exp (-(Real.pi / a))) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mp hk)).elim,
        ← Real.exp_nat_mul, show ((k + 1 : ℕ) : ℝ) * -(Real.pi / a) =
          -(((k + 1 : ℕ) : ℝ) * Real.pi / a) by ring, Real.exp_neg, div_eq_mul_inv]
    rw [heq]
    set q : ℝ := Real.exp (-(Real.pi / a))
    have hq0 : 0 < q := Real.exp_pos _
    have hq_le : q ≤ 1 / 2 := by
      dsimp only [q]
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) zero_lt_two]
      have h1 : (2 : ℝ) ≤ Real.pi / a := (le_div_iff₀ ha).mpr (by linarith [Real.two_le_pi])
      linarith [Real.add_one_le_exp (Real.pi / a)]
    have hq_a2 : q ≤ a ^ 2 := by
      dsimp only [q]; rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
      have h1 : (Real.pi / a) ^ 2 / 2 ≤ Real.exp (Real.pi / a) := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ Real.pi / a by positivity) 3
        simp [Finset.sum_range_succ] at h
        have hnn : 0 ≤ Real.pi / a := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
      have h3 : (1 / a ^ 2 : ℝ) ≤ Real.exp (Real.pi / a) := by
        calc (1 / a ^ 2 : ℝ) = (1 / a ^ 2) * 1 := (mul_one _).symm
          _ ≤ (1 / a ^ 2) * (Real.pi ^ 2 / 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (Real.pi / a) ^ 2 / 2 := by ring
          _ ≤ Real.exp (Real.pi / a) := h1
      have := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
      rwa [one_div_mul_cancel (sq_pos_of_pos ha).ne'] at this
    have hsum_g : HasSum (fun k : ℕ ↦ 2 * q ^ (k + 1)) (2 * (q * (1 - q)⁻¹)) :=
      ((hasSum_geometric_of_lt_one hq0.le (by linarith)).mul_left q).mul_left 2
        |>.congr_fun fun k ↦ by ring
    calc (∑ k ∈ Finset.range K, 2 * q ^ (k + 1))
        ≤ 2 * (q * (1 - q)⁻¹) :=
          hsum_g.tsum_eq ▸ hsum_g.summable.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
      _ ≤ 2 * (q * 2) := by
          apply mul_le_mul_of_nonneg_left _ zero_le_two
          apply mul_le_mul_of_nonneg_left _ hq0.le
          rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
      _ = 4 * q := by ring
      _ ≤ 4 * a ^ 2 := by linarith
  linarith

theorem exists_abs_sum_sincPhaseKernel_sub_integral_le :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ a : ℝ, 0 < a → a ≤ 1 / 2 → ∀ v ∈ Set.Icc (-1 : ℝ) 1,
      ∀ X : ℝ, Real.exp (1 / a) ≤ X →
        |(∑ p ∈ Nat.primesLE ⌊X⌋₊, sincPhaseKernel v (a * Real.log p) / (p : ℝ)) -
          ∫ y in (a * Real.log 2)..(a * Real.log X), sincPhaseKernel v y / y| ≤ C_D * a ^ 2 := by
  obtain ⟨C₂, hC₂, hM₂⟩ := EulerProduct.exists_abs_mertensSecondSum_sub_log_log_sub_le_cube
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  set E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  have hE_bd : ∀ t : ℝ, 2 ≤ t → |E t| ≤ C₂ / Real.log t ^ 3 := fun t ht ↦ by
    dsimp only [E, L]; simpa [sub_sub] using hM₂ t ht
  have hsum_inv_cube : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 3) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective Nat.succ_injective
  set Z3 : ℝ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 3
  have hZ3_nn : 0 ≤ Z3 := tsum_nonneg fun _ ↦ by positivity
  set C_D : ℝ := (2 / 3) * Real.log 2 ^ 2 * |L 2| + (4 / 3) * C₂ / Real.log 2 +
      2 * C₂ + (2 * C₂ / Real.pi ^ 3) * Z3 + 3 * C₂ / (2 * Real.pi ^ 2) + 8
  refine ⟨C_D, by positivity, fun a ha ha_half v hv X hX ↦ ?_⟩
  have hv_le : |v| ≤ 1 := abs_le.mpr hv
  have hX_ge2 : (2 : ℝ) ≤ X := by
    have h1 : (2 : ℝ) ≤ Real.exp (1 / a) := by
      have h2a : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
      have h2e : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      exact h2e.trans (Real.exp_le_exp.mpr h2a)
    exact h1.trans hX
  have ha_log2_lt_pi : a * Real.log 2 < Real.pi := by
    have := Real.log_two_lt_d9; nlinarith [Real.two_le_pi]
  -- Define knot sequence clipped to [2, X]: u_0 = 2, u_k = min X (exp(k * π / a)) for k ≥ 1
  set K : ℕ := ⌊a * Real.log X / Real.pi⌋₊
  let uk : ℕ → ℝ := fun k ↦
    if k = 0 then 2 else if k ≤ K then Real.exp ((k : ℝ) * Real.pi / a) else X
  have huk_ge2 : ∀ k : ℕ, 2 ≤ uk k := by
    intro k; dsimp only [uk]; split_ifs with hk1 hk2
    · exact le_rfl
    · have h1 : Real.log 2 ≤ (k : ℝ) * Real.pi / a := by
        have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk1)
        rw [le_div_iff₀ ha]; nlinarith [Real.pi_pos]
      rw [← Real.exp_log zero_lt_two]; exact Real.exp_le_exp.mpr h1
    · exact hX_ge2
  have huk_leX : ∀ k : ℕ, uk k ≤ X := by
    intro k; dsimp only [uk]; split_ifs with hk1 hk2
    · exact hX_ge2
    · have hk_le : (k : ℝ) ≤ a * Real.log X / Real.pi :=
        (Nat.cast_le.mpr hk2).trans (Nat.floor_le (by
          have := Real.log_nonneg (one_le_two.trans hX_ge2); positivity))
      have h1 : (k : ℝ) * Real.pi / a ≤ Real.log X := by
        rw [div_le_iff₀ ha]
        have := (le_div_iff₀ Real.pi_pos).mp hk_le
        linarith
      rw [← Real.exp_log (zero_lt_two.trans_le hX_ge2)]
      exact Real.exp_le_exp.mpr h1
    · exact le_rfl
  have huk_mono : ∀ k : ℕ, uk k ≤ uk (k + 1) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · dsimp only [uk]
      simp only [↓reduceIte, Nat.succ_ne_zero]
      split_ifs with h1
      · have : Real.log 2 ≤ (1 : ℝ) * Real.pi / a := by
          rw [le_div_iff₀ ha]; nlinarith [Real.pi_pos]
        rw [← Real.exp_log zero_lt_two]; exact Real.exp_le_exp.mpr (by simpa using this)
      · exact hX_ge2
    · by_cases hk1 : k + 1 ≤ K
      · have hkK : k ≤ K := by omega
        dsimp only [uk]
        rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hkK).elim,
          ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hk1).elim]
        exact Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (by push_cast; linarith [Real.pi_pos]) ha.le)
      · dsimp only [uk]
        rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim]
        exact huk_leX k
  -- Smooth branch ψ_k(t) = (-1)^k (cos(v a log t) - sin(a log t)/(a log t)) on [uk k, uk (k+1)]
  let ψ : ℕ → ℝ → ℝ := fun k t ↦
    (-1 : ℝ) ^ k * (Real.cos (v * (a * Real.log t)) - Real.sin (a * Real.log t) / (a * Real.log t))
  let ψ' : ℕ → ℝ → ℝ := fun k t ↦
    (-1 : ℝ) ^ k * (-v * Real.sin (v * (a * Real.log t)) -
      ((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2) * (a / t)
  have hψ_deriv : ∀ k : ℕ, ∀ t : ℝ, 2 ≤ t → HasDerivAt (ψ k) (ψ' k t) t := by
    intro k t ht
    have ht1 : 1 < t := one_lt_two.trans_le ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have hy0 : 0 < a * Real.log t := mul_pos ha hlog
    have hg : HasDerivAt (fun x : ℝ ↦ a * Real.log x) (a / t) t :=
      ((Real.hasDerivAt_log ht0.ne').const_mul a).congr_deriv (by ring)
    have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (v * (a * Real.log x)))
        (-Real.sin (v * (a * Real.log t)) * (v * (a / t))) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ v * (a * Real.log x)) (v * (a / t)) t := hg.const_mul v
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (v * (a * Real.log t))).comp t h1
    have hsinc : HasDerivAt (fun x : ℝ ↦ Real.sin (a * Real.log x) / (a * Real.log x))
        (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
          (a * Real.log t) ^ 2 * (a / t)) t := by
      have hf : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
          (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
            (a * Real.log t) ^ 2) (a * Real.log t) := by
        refine ((Real.hasDerivAt_sin (a * Real.log t)).div (hasDerivAt_id (a * Real.log t))
          hy0.ne').congr_deriv ?_
        dsimp only [id_eq]; ring
      simpa [Function.comp_def] using hf.comp t hg
    refine ((hcos.sub hsinc).const_mul ((-1 : ℝ) ^ k)).congr_deriv ?_
    dsimp only [ψ']; ring
  have hψ'_cont : ∀ k : ℕ, ∀ u w : ℝ, 2 ≤ u → u ≤ w → ContinuousOn (ψ' k) (Set.Icc u w) := by
    intro k u w hu _
    have hlog_c : ContinuousOn Real.log (Set.Icc u w) :=
      Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u w) ↦
        (zero_lt_two.trans_le (hu.trans ht.1)).ne'
    have hay : ContinuousOn (fun t : ℝ ↦ a * Real.log t) (Set.Icc u w) :=
      continuousOn_const.mul hlog_c
    have hnum : ContinuousOn (fun t : ℝ ↦
        (a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) (Set.Icc u w) :=
      (hay.mul (Real.continuous_cos.comp_continuousOn hay)).sub
        (Real.continuous_sin.comp_continuousOn hay)
    have h1 : ContinuousOn (fun t : ℝ ↦ -v * Real.sin (v * (a * Real.log t)) -
        ((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
          (a * Real.log t) ^ 2) (Set.Icc u w) :=
      (continuousOn_const.mul
        (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hay))).sub
        (hnum.div (hay.pow 2) fun t (ht : t ∈ Set.Icc u w) ↦
          (sq_pos_of_pos (mul_pos ha (Real.log_pos (one_lt_two.trans_le (hu.trans ht.1))))).ne')
    exact (continuousOn_const.mul h1).mul
      (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc u w) ↦
        (zero_lt_two.trans_le (hu.trans ht.1)).ne')
  -- On (uk k, uk (k+1)), ψ k t = sincPhaseKernel v (a * log t)
  have hψ_eq_open : ∀ k : ℕ, k ≤ K → ∀ t : ℝ, uk k < t → t < uk (k + 1) →
      ψ k t = sincPhaseKernel v (a * Real.log t) := by
    intro k hkK t hlo hhi
    have ht2 : 2 ≤ t := (huk_ge2 k).trans hlo.le
    have hy_lo : (k : ℝ) * Real.pi < a * Real.log t := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Nat.cast_zero, zero_mul]
        exact mul_pos ha (Real.log_pos (one_lt_two.trans_le ht2))
      · have huk_eq : uk k = Real.exp ((k : ℝ) * Real.pi / a) := by
          dsimp only [uk]
          rw [ite_eq_right_iff.mpr fun h ↦ (hk0 h).elim, ite_eq_left_iff.mpr fun h ↦ (h hkK).elim]
        rw [huk_eq] at hlo
        have h1 := Real.log_lt_log (Real.exp_pos _) hlo
        rw [Real.log_exp] at h1
        have h2 := mul_lt_mul_of_pos_left h1 ha
        rwa [mul_div_cancel₀ _ ha.ne'] at h2
    have hy_hi : a * Real.log t < ((k + 1 : ℕ) : ℝ) * Real.pi := by
      by_cases hk1 : k + 1 ≤ K
      · have huk_eq : uk (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) := by
          dsimp only [uk]
          rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hk1).elim]
        rw [huk_eq] at hhi
        have h1 := Real.log_lt_log (zero_lt_two.trans_le ht2) hhi
        rw [Real.log_exp] at h1
        have h2 := mul_lt_mul_of_pos_left h1 ha
        rwa [mul_div_cancel₀ _ ha.ne'] at h2
      · have hk_eq : k = K := by omega
        subst hk_eq
        have hX_eq : uk (K + 1) = X := by
          dsimp only [uk]
          rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero K h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hk1 h).elim]
        rw [hX_eq] at hhi
        have h1 : a * Real.log t < a * Real.log X :=
          mul_lt_mul_of_pos_left (Real.log_lt_log (zero_lt_two.trans_le ht2) hhi) ha
        have h2 : a * Real.log X < ((K + 1 : ℕ) : ℝ) * Real.pi := by
          have := (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (a * Real.log X / Real.pi))
          push_cast; linarith
        exact h1.trans h2
    have hsin_abs : |Real.sin (a * Real.log t)| = (-1 : ℝ) ^ k * Real.sin (a * Real.log t) := by
      have h1 : Real.sin (a * Real.log t - (k : ℝ) * Real.pi) ≥ 0 :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by push_cast at hy_hi; linarith)
      have h2 : Real.sin (a * Real.log t) =
          (-1 : ℝ) ^ k * Real.sin (a * Real.log t - (k : ℝ) * Real.pi) := by
        have h := Real.sin_add_nat_mul_pi (a * Real.log t - (k : ℝ) * Real.pi) k
        rwa [sub_add_cancel] at h
      rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h1,
        ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [sincPhaseKernel_def, sinSign_eq_neg_one_pow hy_lo hy_hi, hsin_abs]
    dsimp only [ψ]; ring
  -- Boundary mismatch at integer p = uk (k + 1) when k ≤ K
  have hsum_k : ∀ k : ℕ, k ≤ K →
      |(∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
        ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
          ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
          ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t)| ≤
      if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X :=
    spBlock_sum_err ha uk (fun _ ↦ rfl) rfl huk_ge2 huk_mono ψ ψ' (fun _ _ ↦ rfl)
      hψ_deriv hψ'_cont hψ_eq_open
  -- Sum over k ∈ range (K + 1) and telescope!
  have hsum_tele : ∀ m : ℕ, m ≤ K + 1 →
      (∑ p ∈ Finset.Ioc 2 ⌊uk m⌋₊,
        if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) =
      ∑ k ∈ Finset.range m, ∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
        if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0 := by
    intro m hm
    induction m with
    | zero => simp [uk]
    | succ r ih =>
      have hr : r ≤ K + 1 := by omega
      have h2r : 2 ≤ ⌊uk r⌋₊ := Nat.le_floor (huk_ge2 r)
      have hrr : ⌊uk r⌋₊ ≤ ⌊uk (r + 1)⌋₊ := Nat.floor_mono (huk_mono r)
      have hu : Finset.Ioc 2 ⌊uk (r + 1)⌋₊ =
          Finset.Ioc 2 ⌊uk r⌋₊ ∪ Finset.Ioc ⌊uk r⌋₊ ⌊uk (r + 1)⌋₊ := by
        ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hd : Disjoint (Finset.Ioc 2 ⌊uk r⌋₊) (Finset.Ioc ⌊uk r⌋₊ ⌊uk (r + 1)⌋₊) :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_Ioc] at h1 h2; omega
      rw [hu, Finset.sum_union hd, ih hr, Finset.sum_range_succ]
  have hint_tele : ∀ m : ℕ, m ≤ K + 1 →
      (∑ k ∈ Finset.range m,
        ∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) =
      ∫ y in (a * Real.log 2)..(a * Real.log (uk m)), sincPhaseKernel v y / y := by
    intro m hm
    induction m with
    | zero => simp [uk]
    | succ r ih =>
      have hr : r ≤ K + 1 := by omega
      have h1 : a * Real.log 2 ≤ a * Real.log (uk r) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two (huk_ge2 r)) ha.le
      have h2 : a * Real.log (uk r) ≤ a * Real.log (uk (r + 1)) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_log (zero_lt_two.trans_le (huk_ge2 r)) (huk_mono r)) ha.le
      rw [Finset.sum_range_succ, ih hr]
      exact intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_sincPhaseKernel_div hv_le (mul_pos ha hlog2).le h1)
        (intervalIntegrable_sincPhaseKernel_div hv_le ((mul_pos ha hlog2).le.trans h1) h2)
  have hprimesLE_split : (∑ p ∈ Nat.primesLE ⌊X⌋₊, sincPhaseKernel v (a * Real.log p) / (p : ℝ)) =
      ψ 0 2 * EulerProduct.mertensSecondSum 2 +
        ∑ p ∈ Finset.Ioc 2 ⌊uk (K + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0 := by
    have huk_top : uk (K + 1) = X := by
      dsimp only [uk]
      rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero K h).elim,
        ite_eq_right_iff.mpr fun h ↦ (by omega)]
    rw [huk_top, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter,
      EulerProduct.mertensSecondSum_two]
    have h2X : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX_ge2
    have hIcc : Finset.Icc 0 ⌊X⌋₊ = {0, 1, 2} ∪ Finset.Ioc 2 ⌊X⌋₊ := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc]; omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ioc 2 ⌊X⌋₊) :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at h1 h2; omega
    rw [hIcc, Finset.sum_union hdisj]
    congr 1
    simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, ↓reduceIte, zero_add, Nat.cast_ofNat]
    have hψ0_2 : ψ 0 2 = sincPhaseKernel v (a * Real.log 2) := by
      rw [sincPhaseKernel_def, sinSign_of_mem_Icc_zero_pi (mul_pos ha hlog2).le ha_log2_lt_pi.le,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_pos ha hlog2).le ha_log2_lt_pi.le)]
      dsimp only [ψ]; ring
    rw [hψ0_2]; ring
  -- Bound the boundary terms, derivative integrals, and integer-knot mismatches!
  have huk_top : uk (K + 1) = X := by
    dsimp only [uk]
    rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero K h).elim,
      ite_eq_right_iff.mpr fun h ↦ (by omega)]
  have hbd_sum_id : (∑ k ∈ Finset.range (K + 1),
        (ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k))) =
      ψ K X * E X - ψ 0 2 * E 2 +
        ∑ k ∈ Finset.range K, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1)) := by
    have hgen : ∀ m : ℕ,
        (∑ k ∈ Finset.range (m + 1),
          (ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k))) =
        ψ m (uk (m + 1)) * E (uk (m + 1)) - ψ 0 (uk 0) * E (uk 0) +
          ∑ k ∈ Finset.range m, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ r ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
    simpa [uk, huk_top] using hgen K
  -- Individual bounds:
  -- (a) |ψ 0 2 * L 2| ≤ (2/3) (log 2)^2 |L 2| * a^2
  have hb_L2 : |ψ 0 2 * L 2| ≤ (2 / 3) * Real.log 2 ^ 2 * |L 2| * a ^ 2 := by
    have hy0 : 0 < a * Real.log 2 := mul_pos ha hlog2
    have hψ0_bd : |ψ 0 2| ≤ (2 / 3) * (a * Real.log 2) ^ 2 := by
      dsimp only [ψ]; simp only [pow_zero, one_mul]
      have h1 : |Real.cos (v * (a * Real.log 2)) - 1| ≤ (a * Real.log 2) ^ 2 / 2 := by
        rw [abs_sub_comm]
        have h := abs_one_sub_cos_le (v * (a * Real.log 2))
        have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
        nlinarith [sq_nonneg (a * Real.log 2)]
      have h2 : |1 - Real.sin (a * Real.log 2) / (a * Real.log 2)| ≤ (a * Real.log 2) ^ 2 / 6 := by
        have hss := zero_le_sub_sin_le_cube hy0.le
        rw [abs_of_nonneg (by rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]),
          (show 1 - Real.sin (a * Real.log 2) / (a * Real.log 2) =
            (a * Real.log 2 - Real.sin (a * Real.log 2)) / (a * Real.log 2) by
            field_simp [hy0.ne'])]
        calc _ ≤ ((a * Real.log 2) ^ 3 / 6) / (a * Real.log 2) :=
              div_le_div_of_nonneg_right hss.2 hy0.le
          _ = (a * Real.log 2) ^ 2 / 6 := by field_simp [hy0.ne']
      have htri : |Real.cos (v * (a * Real.log 2)) - Real.sin (a * Real.log 2) / (a * Real.log 2)| ≤
          |Real.cos (v * (a * Real.log 2)) - 1| +
            |1 - Real.sin (a * Real.log 2) / (a * Real.log 2)| := by
        have heq : Real.cos (v * (a * Real.log 2)) - Real.sin (a * Real.log 2) / (a * Real.log 2) =
            (Real.cos (v * (a * Real.log 2)) - 1) +
              (1 - Real.sin (a * Real.log 2) / (a * Real.log 2)) := by ring
        rw [heq]; exact abs_add_le _ _
      linarith
    rw [abs_mul]
    calc |ψ 0 2| * |L 2| ≤ ((2 / 3) * (a * Real.log 2) ^ 2) * |L 2| :=
          mul_le_mul_of_nonneg_right hψ0_bd (abs_nonneg _)
      _ = (2 / 3) * Real.log 2 ^ 2 * |L 2| * a ^ 2 := by ring
  -- (b) |ψ K X * E X| ≤ 2 C₂ a^3 ≤ 2 C₂ a^2
  have hb_EX : |ψ K X * E X| ≤ 2 * C₂ * a ^ 2 := by
    have hy0 : 0 < a * Real.log X := mul_pos ha (Real.log_pos (one_lt_two.trans_le hX_ge2))
    have hψK : |ψ K X| ≤ 2 := by
      dsimp only [ψ]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hs : |Real.sin (a * Real.log X) / (a * Real.log X)| ≤ 1 := by
        rw [abs_div, abs_of_pos hy0, div_le_one hy0]
        simpa [abs_of_pos hy0] using Real.abs_sin_le_abs (x := a * Real.log X)
      exact (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (v * (a * Real.log X))])
    have hlogX_ge : 1 / a ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
    have hEX : |E X| ≤ C₂ * a ^ 3 := by
      calc |E X| ≤ C₂ / Real.log X ^ 3 := hE_bd X hX_ge2
        _ ≤ C₂ / (1 / a) ^ 3 :=
            div_le_div_of_nonneg_left hC₂.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hlogX_ge 3)
        _ = C₂ * a ^ 3 := by field_simp [ha.ne']
    rw [abs_mul]
    have ha3 : a ^ 3 ≤ a ^ 2 := by nlinarith
    calc |ψ K X| * |E X| ≤ 2 * (C₂ * a ^ 3) := mul_le_mul hψK hEX (abs_nonneg _) zero_le_two
      _ ≤ 2 * C₂ * a ^ 2 := by nlinarith
  -- (c) Jump sum ∑_{k < K} |(ψ k - ψ (k+1)) (uk (k+1)) * E (uk (k+1))| ≤ (2 C₂ / π^3) Z3 * a^2
  have hb_jumps : |∑ k ∈ Finset.range K,
      (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1))| ≤
      (2 * C₂ / Real.pi ^ 3) * Z3 * a ^ 2 := by
    calc _ ≤ ∑ k ∈ Finset.range K,
          |(ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, (2 * C₂ * a ^ 3 / Real.pi ^ 3) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
          have huk_eq : uk (k + 1) = Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) := by
            dsimp only [uk]
            rw [ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hkK).elim]
          have hlog_uk : Real.log (uk (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.pi / a := by
            rw [huk_eq, Real.log_exp]
          have ha_log : a * Real.log (uk (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
            rw [hlog_uk, mul_div_cancel₀ _ ha.ne']
          have hψ_diff : |ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))| ≤ 2 := by
            dsimp only [ψ]
            rw [ha_log, Real.sin_nat_mul_pi, zero_div, sub_zero,
              show (-1 : ℝ) ^ k * Real.cos (v * (((k + 1 : ℕ) : ℝ) * Real.pi)) -
                (-1 : ℝ) ^ (k + 1) * Real.cos (v * (((k + 1 : ℕ) : ℝ) * Real.pi)) =
                2 * (-1 : ℝ) ^ k * Real.cos (v * (((k + 1 : ℕ) : ℝ) * Real.pi)) by
                rw [pow_succ]; ring,
              abs_mul, abs_mul, abs_of_pos two_pos, abs_pow, abs_neg, abs_one, one_pow, mul_one]
            nlinarith [Real.abs_cos_le_one (v * (((k + 1 : ℕ) : ℝ) * Real.pi))]
          have hE_k : |E (uk (k + 1))| ≤
              C₂ * a ^ 3 / Real.pi ^ 3 * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := by
            have h := hE_bd (uk (k + 1)) (huk_ge2 (k + 1))
            rw [hlog_uk] at h
            refine h.trans_eq ?_
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [ha.ne', hpi, hk1]
          rw [abs_mul]
          calc _ ≤ 2 * (C₂ * a ^ 3 / Real.pi ^ 3 * (1 / ((k + 1 : ℕ) : ℝ) ^ 3)) :=
                mul_le_mul hψ_diff hE_k (abs_nonneg _) zero_le_two
            _ = (2 * C₂ * a ^ 3 / Real.pi ^ 3) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := by ring
      _ = (2 * C₂ * a ^ 3 / Real.pi ^ 3) *
            ∑ k ∈ Finset.range K, 1 / ((k + 1 : ℕ) : ℝ) ^ 3 := by rw [← Finset.mul_sum]
      _ ≤ (2 * C₂ * a ^ 3 / Real.pi ^ 3) * Z3 :=
          mul_le_mul_of_nonneg_left
            (hsum_inv_cube.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity) (by positivity)
      _ ≤ (2 * C₂ / Real.pi ^ 3) * Z3 * a ^ 2 := by
          have ha3 : a ^ 3 ≤ a ^ 2 := by nlinarith
          have hnn : 0 ≤ (2 * C₂ / Real.pi ^ 3) * Z3 := by positivity
          calc (2 * C₂ * a ^ 3 / Real.pi ^ 3) * Z3 =
              ((2 * C₂ / Real.pi ^ 3) * Z3) * a ^ 3 := by ring
            _ ≤ ((2 * C₂ / Real.pi ^ 3) * Z3) * a ^ 2 := mul_le_mul_of_nonneg_left ha3 hnn
  -- (d) Integral error: k = 0 gives ≤ (4/3) C₂ / log 2 * a^2; k ≥ 1 gives ≤ 3 C₂ / (2 π^2) * a^3
  have hb_int0 : |∫ t in (uk 0)..(uk 1), ψ' 0 t * E t| ≤ (4 / 3) * C₂ / Real.log 2 * a ^ 2 :=
    spBlock_int0_bound ha hv_le hC₂ uk rfl huk_ge2 huk_mono ψ' (fun _ _ ↦ rfl) hψ'_cont hE_bd
  have hb_int_tail : |∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t| ≤
      3 * C₂ / (2 * Real.pi ^ 2) * a ^ 2 :=
    spBlock_int_tail_bound ha ha_half hv_le hC₂ uk (fun _ ↦ rfl) huk_top huk_ge2 huk_leX
      huk_mono ψ' (fun _ _ ↦ rfl) hψ'_cont hE_bd
  have hb_mis : (∑ k ∈ Finset.range (K + 1),
      if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X) ≤ 8 * a ^ 2 :=
    spBlock_mis_bound ha ha_half hX K
  -- Assemble the full identity!
  have hdiff_full : (∑ p ∈ Nat.primesLE ⌊X⌋₊, sincPhaseKernel v (a * Real.log p) / (p : ℝ)) -
      (∫ y in (a * Real.log 2)..(a * Real.log X), sincPhaseKernel v y / y) =
      (∑ k ∈ Finset.range (K + 1),
        ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
          ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
            ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
            ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) +
      ψ 0 2 * L 2 + ψ K X * E X +
      (∑ k ∈ Finset.range K, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1))) -
      (∫ t in (uk 0)..(uk 1), ψ' 0 t * E t) -
      (∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t) := by
    have hsplit_int : (∑ k ∈ Finset.range (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t) =
        (∫ t in (uk 0)..(uk 1), ψ' 0 t * E t) +
          ∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t := by
      have hu : Finset.range (K + 1) = insert 0 (Finset.Ico 1 (K + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hu, Finset.sum_insert (by simp)]
    have hsum_all := hsum_tele (K + 1) le_rfl
    have hint_all := hint_tele (K + 1) le_rfl
    rw [huk_top] at hint_all
    have hsum_exp : (∑ k ∈ Finset.range (K + 1),
          ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
              if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
            ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
              ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
              ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) =
        (∑ k ∈ Finset.range (K + 1),
          ∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
        (∑ k ∈ Finset.range (K + 1),
          ∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) -
        (∑ k ∈ Finset.range (K + 1),
          (ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k))) +
        (∑ k ∈ Finset.range (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t) := by
      have hsub1 : ∀ f₁ f₂ f₃ f₄ : ℕ → ℝ,
          (∑ k ∈ Finset.range (K + 1), (f₁ k - (f₂ k + f₃ k - f₄ k))) =
          (∑ k ∈ Finset.range (K + 1), f₁ k) - (∑ k ∈ Finset.range (K + 1), f₂ k) -
            (∑ k ∈ Finset.range (K + 1), f₃ k) + (∑ k ∈ Finset.range (K + 1), f₄ k) := by
        intro f₁ f₂ f₃ f₄
        simp_rw [show ∀ k, f₁ k - (f₂ k + f₃ k - f₄ k) = f₁ k - f₂ k - f₃ k + f₄ k by intro; ring,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simpa only [add_sub_assoc] using hsub1
        (fun k ↦ ∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0)
        (fun k ↦ ∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y)
        (fun k ↦ ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k))
        (fun k ↦ ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t)
    rw [hsum_exp, ← hsum_all, hint_all, hbd_sum_id, hsplit_int, hprimesLE_split]
    dsimp only [E, L]; ring
  rw [hdiff_full]
  have hb_mis_sum : |∑ k ∈ Finset.range (K + 1),
      ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
        ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
          ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
          ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))| ≤ 8 * a ^ 2 := by
    calc _ ≤ ∑ k ∈ Finset.range (K + 1),
          |(∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
              if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
            ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
              ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
              ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1),
            if k < K then 2 / Real.exp (((k + 1 : ℕ) : ℝ) * Real.pi / a) else 2 / X :=
          Finset.sum_le_sum fun k hk ↦ hsum_k k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      _ ≤ 8 * a ^ 2 := hb_mis
  have h1 := abs_sub
    (((∑ k ∈ Finset.range (K + 1),
        ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
          ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
            ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
            ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) +
      ψ 0 2 * L 2 + ψ K X * E X +
      (∑ k ∈ Finset.range K, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1))) -
      (∫ t in (uk 0)..(uk 1), ψ' 0 t * E t)))
    (∑ k ∈ Finset.Ico 1 (K + 1), ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t)
  have h2 := abs_sub
    (((∑ k ∈ Finset.range (K + 1),
        ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
          ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
            ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
            ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) +
      ψ 0 2 * L 2 + ψ K X * E X +
      (∑ k ∈ Finset.range K, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1)))))
    (∫ t in (uk 0)..(uk 1), ψ' 0 t * E t)
  have h3 := abs_add_le
    (((∑ k ∈ Finset.range (K + 1),
        ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
          ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
            ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
            ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) +
      ψ 0 2 * L 2 + ψ K X * E X))
    (∑ k ∈ Finset.range K, (ψ k (uk (k + 1)) - ψ (k + 1) (uk (k + 1))) * E (uk (k + 1)))
  have h4 := abs_add_le
    (((∑ k ∈ Finset.range (K + 1),
        ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
            if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
          ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
            ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
            ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t))) + ψ 0 2 * L 2))
    (ψ K X * E X)
  have h5 := abs_add_le
    (∑ k ∈ Finset.range (K + 1),
      ((∑ p ∈ Finset.Ioc ⌊uk k⌋₊ ⌊uk (k + 1)⌋₊,
          if p.Prime then sincPhaseKernel v (a * Real.log p) / (p : ℝ) else 0) -
        ((∫ y in (a * Real.log (uk k))..(a * Real.log (uk (k + 1))), sincPhaseKernel v y / y) +
          ψ k (uk (k + 1)) * E (uk (k + 1)) - ψ k (uk k) * E (uk k) -
          ∫ t in (uk k)..(uk (k + 1)), ψ' k t * E t)))
    (ψ 0 2 * L 2)
  dsimp only [C_D]
  linarith [hb_mis_sum, hb_L2, hb_EX, hb_jumps, hb_int0, hb_int_tail]

end RiemannZeta

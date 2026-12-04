module

public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.MertensCubic
public import PaperLib.NumberTheory.LSeries.ZetaShortInterval.SincDirichlet

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation

/-!
# Sinc–Mertens Prime-Sum Asymptotics and Prime-Reciprocal Abel Summation

This module establishes the reusable prime-reciprocal Abel summation formula against the
cubic-logarithmic Mertens error (`EulerProduct.exists_abs_mertensSecondSum_sub_log_log_sub_le_cube`)
and proves the Sinc–Mertens prime-sum asymptotic:
$$\sum_{p} \frac{|\sin(a \log p)|}{p \, a \log p} + \sum_{p} d_p
  = \gamma - \log\frac{a}{2} + O(a^2) \qquad (0 < a \le 1 / 2).$$

## Main declarations

- `RiemannZeta.prime_sum_Ioc_abel`, `RiemannZeta.prime_sum_Ioc_abel_err`
- `RiemannZeta.integral_comp_mul_log_div`
- `RiemannZeta.summable_prime_one_div_mul_log`, `RiemannZeta.summable_prime_abs_sinc`
- `RiemannZeta.exists_abs_tsum_prime_abs_sinc_add_defect_sub_le`
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Interval Real Topology

namespace RiemannZeta

/-! ### 1. Prime-Reciprocal Abel Summation and Log Change of Variables -/

/-- Abel summation for prime-reciprocal sums over $(u, v]$ ($2 \le u \le v$) against
`EulerProduct.mertensSecondSum`. -/
theorem prime_sum_Ioc_abel {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Icc u v)) :
    (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, if p.Prime then f p / (p : ℝ) else 0) =
      f v * EulerProduct.mertensSecondSum v - f u * EulerProduct.mertensSecondSum u -
        ∫ t in u..v, f' t * EulerProduct.mertensSecondSum t := by
  let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = EulerProduct.mertensSecondSum t := by
    intro t
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, one_div]
  have hf_int : IntegrableOn (deriv f) (Set.Icc u v) :=
    hf'.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (zero_le_two.trans hu) huv
    (fun t ht ↦ (hf t ht).differentiableAt) hf_int
  have hlhs : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f k * c k) =
      ∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, if p.Prime then f p / (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c]; split_ifs <;> [exact (div_eq_mul_inv _ _).symm; exact mul_zero _]
  rw [hlhs, hc_sum v, hc_sum u] at habel
  rw [habel, intervalIntegral.integral_of_le huv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [(hf t ⟨ht.1.le, ht.2⟩).deriv, hc_sum t]

/-- Abel summation over $(u, v]$ ($2 \le u \le v$) with the smooth Mertens main term
$L(t) = \log\log t + B$ integrated by parts, isolating the remainder $E(t) = M_2(t) - L(t)$. -/
theorem prime_sum_Ioc_abel_err {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Set.Icc u v)) :
    (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, if p.Prime then f p / (p : ℝ) else 0) =
      (∫ t in u..v, f t / (t * Real.log t)) +
        f v * (EulerProduct.mertensSecondSum v -
          (Real.log (Real.log v) + EulerProduct.meisselMertensConstant)) -
        f u * (EulerProduct.mertensSecondSum u -
          (Real.log (Real.log u) + EulerProduct.meisselMertensConstant)) -
        ∫ t in u..v, f' t * (EulerProduct.mertensSecondSum t -
          (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)) := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  have hL_deriv : ∀ t ∈ Set.uIcc u v, HasDerivAt L ((t * Real.log t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht1 : 1 < t := one_lt_two.trans_le (hu.trans ht.1)
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have h1 := ((Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log ht0.ne')).add_const
      EulerProduct.meisselMertensConstant
    refine h1.congr_deriv ?_
    have : t ≠ 0 := ht0.ne'; have : Real.log t ≠ 0 := hlog.ne'; field_simp
  have hlog_c : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u v) ↦
      (zero_lt_two.trans_le (hu.trans ht.1)).ne'
  have hL_c : ContinuousOn L (Set.Icc u v) :=
    (Real.continuousOn_log.comp hlog_c fun t (ht : t ∈ Set.Icc u v) ↦
      (Real.log_pos (one_lt_two.trans_le (hu.trans ht.1))).ne').add continuousOn_const
  have hL'_int : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t)⁻¹) volume u v :=
    ((continuousOn_inv₀.comp (continuousOn_id.mul hlog_c) fun t (ht : t ∈ Set.Icc u v) ↦
      (mul_pos (zero_lt_two.trans_le (hu.trans ht.1))
        (Real.log_pos (one_lt_two.trans_le (hu.trans ht.1)))).ne')).intervalIntegrable_of_Icc huv
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := L) (u' := f') (v' := fun t ↦ (t * Real.log t)⁻¹)
    (fun t ht ↦ hf t (by rwa [Set.uIcc_of_le huv] at ht))
    hL_deriv (hf'.intervalIntegrable_of_Icc huv) hL'_int
  have hM_int : IntervalIntegrable
      (fun t : ℝ ↦ f' t * EulerProduct.mertensSecondSum t) volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
    let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
    have h := integrableOn_mul_sum_Icc c (m := 0) (zero_le_two.trans hu) hf'.integrableOn_Icc
    refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
    dsimp only
    congr 1
    rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, one_div]
  have hfL_int : IntervalIntegrable (fun t : ℝ ↦ f' t * L t) volume u v :=
    (hf'.mul hL_c).intervalIntegrable_of_Icc huv
  have hsplit : (∫ t in u..v, f' t * (EulerProduct.mertensSecondSum t - L t)) =
      (∫ t in u..v, f' t * EulerProduct.mertensSecondSum t) - ∫ t in u..v, f' t * L t := by
    rw [← intervalIntegral.integral_sub hM_int hfL_int]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hcomm : (∫ t in u..v, f' t * L t) = ∫ t in u..v, L t * f' t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hdiv_eq : (∫ t in u..v, f t * (t * Real.log t)⁻¹) =
      ∫ t in u..v, f t / (t * Real.log t) :=
    intervalIntegral.integral_congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
  have habel := prime_sum_Ioc_abel hu huv hf hf'
  dsimp only [L] at hibp hsplit hcomm
  linarith

/-- Change of variables $y = a \log t$ on $[u, v]$ ($a > 0$, $1 < u \le v$). -/
theorem integral_comp_mul_log_div {a u v : ℝ} (ha : 0 < a) (hu : 1 < u) (huv : u ≤ v)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc (a * Real.log u) (a * Real.log v))) :
    ∫ t in u..v, h (a * Real.log t) / (t * Real.log t) =
      ∫ y in (a * Real.log u)..(a * Real.log v), h y / y := by
  have hlog_u : 0 < Real.log u := Real.log_pos hu
  have hg_deriv : ∀ t ∈ Set.uIcc u v, HasDerivAt (fun x : ℝ ↦ a * Real.log x) (a / t) t := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := (zero_lt_one.trans hu).trans_le ht.1
    exact ((Real.hasDerivAt_log ht0.ne').const_mul a).congr_deriv (by ring)
  have hg'_cont : ContinuousOn (fun t : ℝ ↦ a / t) (Set.uIcc u v) :=
    continuousOn_const.div continuousOn_id fun t ht ↦ by
      rw [Set.uIcc_of_le huv] at ht
      exact ((zero_lt_one.trans hu).trans_le ht.1).ne'
  have hh_div : ContinuousOn (fun y : ℝ ↦ h y / y) (Set.Icc (a * Real.log u) (a * Real.log v)) :=
    hh.div continuousOn_id fun y (hy : y ∈ Set.Icc _ _) ↦
      ((mul_pos ha hlog_u).trans_le hy.1).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun t ↦ a * Real.log t) (f' := fun t ↦ a / t) (g := fun y ↦ h y / y)
    (a := u) (b := v) hg_deriv hg'_cont
    (hh_div.mono fun y hy ↦ by
      rcases hy with ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le huv] at ht
      exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hu) ht.1) ha.le,
        mul_le_mul_of_nonneg_left (Real.log_le_log ((zero_lt_one.trans hu).trans_le ht.1) ht.2)
          ha.le⟩)
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le huv] at ht
  have ht0 : 0 < t := (zero_lt_one.trans hu).trans_le ht.1
  have hlt : 0 < Real.log t := Real.log_pos (hu.trans_le ht.1)
  simp only [Function.comp_apply]
  field_simp [ha.ne', ht0.ne', hlt.ne']

/-! ### 2. Summability of $\sum_p \frac{1}{p \log p}$ and the sinc prime series -/

/-- The prime series $\sum_{p} \frac{1}{p \log p}$ is summable. -/
theorem summable_prime_one_div_mul_log :
    Summable (fun p : ℕ ↦ if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0) := by
  obtain ⟨C₂, hC₂, hM₂⟩ := EulerProduct.exists_abs_mertensSecondSum_sub_log_log_sub_le_cube
  set K : ℝ := |EulerProduct.meisselMertensConstant| + C₂ / Real.log 2 ^ 3
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK_nn : 0 ≤ K := by positivity
  have hM_ub : ∀ t : ℝ, 2 ≤ t →
      EulerProduct.mertensSecondSum t ≤ Real.log (Real.log t) + K := by
    intro t ht
    have h1 := (abs_le.mp (hM₂ t ht)).2
    have hlogt : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht
    have h2 : C₂ / Real.log t ^ 3 ≤ C₂ / Real.log 2 ^ 3 :=
      div_le_div_of_nonneg_left hC₂.le (pow_pos hlog2 3) (pow_le_pow_left₀ hlog2.le hlogt 3)
    have h3 : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
      le_abs_self _
    dsimp only [K]; linarith
  have hB : ∃ B : ℝ, ∀ N : ℕ,
      (∑ p ∈ Finset.range N, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0) ≤ B := by
    refine ⟨1 / (2 * Real.log 2) + (Real.log (Real.log 2) + 1) / Real.log 2 +
        (2 * K + 1) / Real.log 2, fun N ↦ ?_⟩
    by_cases hN : N ≤ 3
    · have hsub : (∑ p ∈ Finset.range N, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0) ≤
          ∑ p ∈ Finset.range 3, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN) fun p _ _ ↦ by
          split_ifs with hp
          · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p)
              (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
          · exact le_rfl
      have h3 : (∑ p ∈ Finset.range 3, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0) =
          1 / (2 * Real.log 2) := by
        simp [Finset.sum_range_succ, Nat.prime_two]
      have hll : Real.log (Real.log 2) + 1 ≥ 0 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        have h2 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
          Real.log_le_log (by norm_num) h1
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h2
        have := Real.log_two_lt_d9; linarith
      have hnn1 : 0 ≤ (Real.log (Real.log 2) + 1) / Real.log 2 := div_nonneg hll hlog2.le
      have hnn2 : 0 ≤ (2 * K + 1) / Real.log 2 := by positivity
      linarith
    · push Not at hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      have hsplit : (∑ p ∈ Finset.range N, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0) ≤
          1 / (2 * Real.log 2) +
            ∑ p ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊(N : ℝ)⌋₊,
              if p.Prime then (Real.log (p : ℝ))⁻¹ / (p : ℝ) else 0 := by
        have h2eq : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
        have hNeq : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
        rw [h2eq, hNeq]
        have hsub : Finset.range N ⊆ Finset.range 3 ∪ Finset.Ioc 2 N := fun k hk ↦ by
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc] at hk ⊢; omega
        have hdisj : Disjoint (Finset.range 3) (Finset.Ioc 2 N) :=
          Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2; omega
        calc (∑ p ∈ Finset.range N, if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0)
            ≤ ∑ p ∈ Finset.range 3 ∪ Finset.Ioc 2 N,
                if p.Prime then 1 / ((p : ℝ) * Real.log p) else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ by
                split_ifs with hp
                · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p)
                    (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
                · exact le_rfl
          _ = 1 / (2 * Real.log 2) +
                ∑ p ∈ Finset.Ioc 2 N, if p.Prime then (Real.log (p : ℝ))⁻¹ / (p : ℝ) else 0 := by
              rw [Finset.sum_union hdisj]
              congr 1
              · simp [Finset.sum_range_succ, Nat.prime_two]
              · refine Finset.sum_congr rfl fun p _ ↦ ?_
                split_ifs <;> [ring; rfl]
      have hlog_c : ContinuousOn Real.log (Set.Icc (2 : ℝ) N) :=
        Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (2 : ℝ) N) ↦
          (zero_lt_two.trans_le ht.1).ne'
      have hf_deriv : ∀ t ∈ Set.Icc (2 : ℝ) N,
          HasDerivAt (fun x : ℝ ↦ (Real.log x)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
        intro t ht
        have ht0 : 0 < t := zero_lt_two.trans_le ht.1
        have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht.1)
        refine ((Real.hasDerivAt_log ht0.ne').inv hlt.ne').congr_deriv ?_
        field_simp [ht0.ne', hlt.ne']
      have hf'_c : ContinuousOn (fun t : ℝ ↦ -(t * Real.log t ^ 2)⁻¹) (Set.Icc (2 : ℝ) N) :=
        (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c.pow 2))
          fun t (ht : t ∈ Set.Icc (2 : ℝ) N) ↦
            (mul_pos (zero_lt_two.trans_le ht.1)
              (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne').neg
      have habel := prime_sum_Ioc_abel (u := 2) (v := N) le_rfl hN2 hf_deriv hf'_c
      have hneg_int : -(∫ t in (2 : ℝ)..N, -(t * Real.log t ^ 2)⁻¹ *
          EulerProduct.mertensSecondSum t) =
          ∫ t in (2 : ℝ)..N, EulerProduct.mertensSecondSum t / (t * Real.log t ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (one_lt_two.trans_le hN2)
      have hM_int : IntervalIntegrable
          (fun t : ℝ ↦ EulerProduct.mertensSecondSum t / (t * Real.log t ^ 2)) volume 2 N := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hN2]
        let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
        have h := integrableOn_mul_sum_Icc c (m := 0) zero_le_two hf'_c.neg.integrableOn_Icc
        refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
        dsimp only [Pi.neg_apply]
        have hc_eq : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = EulerProduct.mertensSecondSum t := by
          rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ ↦ by simp only [c, one_div]
        rw [hc_eq]; ring
      have hub_c : ContinuousOn (fun t : ℝ ↦ (Real.log (Real.log t) + K) / (t * Real.log t ^ 2))
          (Set.Icc (2 : ℝ) N) :=
        ((Real.continuousOn_log.comp hlog_c fun t (ht : t ∈ Set.Icc (2 : ℝ) N) ↦
          (Real.log_pos (one_lt_two.trans_le ht.1)).ne').add continuousOn_const).div
          (continuousOn_id.mul (hlog_c.pow 2)) fun t (ht : t ∈ Set.Icc (2 : ℝ) N) ↦
            (mul_pos (zero_lt_two.trans_le ht.1)
              (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne'
      have hint_ub : (∫ t in (2 : ℝ)..N, EulerProduct.mertensSecondSum t / (t * Real.log t ^ 2)) ≤
          (Real.log (Real.log 2) + 1) / Real.log 2 + K / Real.log 2 := by
        have hmono := intervalIntegral.integral_mono_on hN2 hM_int
          (hub_c.intervalIntegrable_of_Icc hN2) fun t ht ↦
            div_le_div_of_nonneg_right (hM_ub t ht.1)
              (mul_nonneg (zero_le_two.trans ht.1) (sq_nonneg _))
        have hd_ant : ∀ t ∈ Set.uIcc (2 : ℝ) N,
            HasDerivAt (fun x : ℝ ↦ -((Real.log (Real.log x) + 1 + K) / Real.log x))
              ((Real.log (Real.log t) + K) / (t * Real.log t ^ 2)) t := by
          intro t ht
          rw [Set.uIcc_of_le hN2] at ht
          have ht0 : 0 < t := zero_lt_two.trans_le ht.1
          have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht.1)
          have hnum : HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x) + 1 + K)
              ((t * Real.log t)⁻¹) t := by
            have h1 := ((Real.hasDerivAt_log hlt.ne').comp t (Real.hasDerivAt_log ht0.ne'))
            refine ((h1.add_const 1).add_const K).congr_deriv ?_
            field_simp [ht0.ne', hlt.ne']
          refine ((hnum.div (Real.hasDerivAt_log ht0.ne') hlt.ne').neg).congr_deriv ?_
          field_simp [ht0.ne', hlt.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant
          (hub_c.intervalIntegrable_of_Icc hN2)] at hmono
        have hpos_end : 0 ≤ (Real.log (Real.log (N : ℝ)) + 1 + K) / Real.log (N : ℝ) := by
          have hllN : 0 ≤ Real.log (Real.log (N : ℝ)) + 1 := by
            have h1 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
              have hlt : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hN2
              have := Real.log_two_gt_d9; linarith
            have h2 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
              Real.log_le_log (by norm_num) h1
            rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h2
            have := Real.log_two_lt_d9; linarith
          exact div_nonneg (by linarith) hlogN.le
        have heq_rhs : -((Real.log (Real.log (N : ℝ)) + 1 + K) / Real.log (N : ℝ)) -
            -((Real.log (Real.log 2) + 1 + K) / Real.log 2) =
            (Real.log (Real.log 2) + 1) / Real.log 2 + K / Real.log 2 -
              (Real.log (Real.log (N : ℝ)) + 1 + K) / Real.log (N : ℝ) := by ring
        linarith
      have htop_ub : (Real.log (N : ℝ))⁻¹ * EulerProduct.mertensSecondSum N ≤
          1 / Real.log 2 + K / Real.log 2 := by
        have h1 : EulerProduct.mertensSecondSum N ≤ Real.log (N : ℝ) + K := by
          have hll : Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) :=
            (Real.log_le_sub_one_of_pos hlogN).trans (by linarith)
          linarith [hM_ub N hN2]
        have h2 : (Real.log (N : ℝ))⁻¹ * EulerProduct.mertensSecondSum N ≤
            1 + K / Real.log (N : ℝ) := by
          calc (Real.log (N : ℝ))⁻¹ * EulerProduct.mertensSecondSum N
              ≤ (Real.log (N : ℝ))⁻¹ * (Real.log (N : ℝ) + K) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlogN.le)
            _ = 1 + K / Real.log (N : ℝ) := by field_simp [hlogN.ne']
        have h3 : (1 : ℝ) ≤ 1 / Real.log 2 := by
          rw [le_div_iff₀ hlog2, one_mul]; have := Real.log_two_lt_d9; linarith
        have h4 : K / Real.log (N : ℝ) ≤ K / Real.log 2 :=
          div_le_div_of_nonneg_left hK_nn hlog2 (Real.log_le_log zero_lt_two hN2)
        linarith
      have hM2_nn : 0 ≤ (Real.log 2)⁻¹ * EulerProduct.mertensSecondSum 2 :=
        mul_nonneg (inv_nonneg.mpr hlog2.le) (EulerProduct.mertensSecondSum_nonneg 2)
      have hK_split : (2 * K + 1) / Real.log 2 =
          K / Real.log 2 + K / Real.log 2 + 1 / Real.log 2 := by ring
      linarith
  obtain ⟨B, hB⟩ := hB
  exact summable_of_sum_range_le (fun p ↦ by
    split_ifs with hp
    · exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p)
        (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
    · exact le_rfl) hB

/-- For every $a > 0$, the prime series $\sum_{p} \frac{|\sin(a \log p)|}{p \, a \log p}$ is
summable. -/
theorem summable_prime_abs_sinc {a : ℝ} (ha : 0 < a) :
    Summable (fun p : ℕ ↦
      if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) := by
  refine (summable_prime_one_div_mul_log.mul_left a⁻¹).of_nonneg_of_le (fun p ↦ by
    split_ifs with hp
    · exact div_nonneg (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg p)
        (mul_nonneg ha.le (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))))
    · exact le_rfl) (fun p ↦ by
    split_ifs with hp
    · have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      calc |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p))
          ≤ 1 / ((p : ℝ) * (a * Real.log p)) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
        _ = a⁻¹ * (1 / ((p : ℝ) * Real.log p)) := by field_simp [ha.ne', hp0.ne', hlp.ne']
    · simp)

/-! ### 3. Sinc–Mertens Prime-Sum Asymptotic -/

private lemma hasDerivAt_sinc_mul_log {a t : ℝ} (ha : 0 < a) (ht : 1 < t) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (a * Real.log x) / (a * Real.log x))
      (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2 * (a / t)) t := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hy0 : 0 < a * Real.log t := mul_pos ha (Real.log_pos ht)
  have hg : HasDerivAt (fun x : ℝ ↦ a * Real.log x) (a / t) t :=
    ((Real.hasDerivAt_log ht0.ne').const_mul a).congr_deriv (by ring)
  have hf : HasDerivAt (fun y : ℝ ↦ Real.sin y / y)
      ((a * Real.log t * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2) (a * Real.log t) := by
    refine ((Real.hasDerivAt_sin (a * Real.log t)).div (hasDerivAt_id (a * Real.log t))
      hy0.ne').congr_deriv ?_
    dsimp only [id_eq]; ring
  simpa [Function.comp_def] using hf.comp t hg

private lemma sinc_prime_tail_bound {C₂ a : ℝ} (hC₂ : 0 < C₂) (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    (hE_bd : ∀ t : ℝ, 2 ≤ t →
      |EulerProduct.mertensSecondSum t -
        (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)| ≤
        C₂ / Real.log t ^ 3) :
    |(∑' p : ℕ, if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) -
      (∑ p ∈ Finset.Icc 0 ⌊Real.exp (1 / a)⌋₊,
        if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) -
      ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) -
        (|Real.sin (a * Real.log (Real.exp (1 / a)))| / (a * Real.log (Real.exp (1 / a)))) *
          (EulerProduct.mertensSecondSum (Real.exp (1 / a)) -
            (Real.log (Real.log (Real.exp (1 / a))) + EulerProduct.meisselMertensConstant)))| ≤
      C₂ * a ^ 3 := by
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  let X : ℝ := Real.exp (1 / a)
  have hlogX : Real.log X = 1 / a := Real.log_exp (1 / a)
  have h2a_ge : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hX_ge_e2 : Real.exp 2 ≤ X := Real.exp_le_exp.mpr h2a_ge
  have hX_ge2 : (2 : ℝ) ≤ X := by linarith [Real.add_one_le_exp (2 : ℝ)]
  let term : ℕ → ℝ := fun p ↦
    if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0
  let g₂ : ℝ → ℝ := fun t ↦ |Real.sin (a * Real.log t)| / (a * Real.log t)
  -- Step 4: Knot sequence x_k = exp(k * π / a) for k ≥ 1, with t_0 = X and t_k = x_k
  let tk : ℕ → ℝ := fun k ↦ if k = 0 then X else Real.exp ((k : ℝ) * Real.pi / a)
  have htk_ge : ∀ k : ℕ, 2 ≤ tk k := by
    intro k; dsimp only [tk]; split_ifs with hk
    · exact hX_ge2
    · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
      have h1 : 1 / a ≤ (k : ℝ) * Real.pi / a :=
        div_le_div_of_nonneg_right (by nlinarith [Real.two_le_pi]) ha.le
      exact hX_ge2.trans (Real.exp_le_exp.mpr h1)
  have htk_mono : ∀ k : ℕ, tk k ≤ tk (k + 1) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · dsimp only [tk, X]
      simp only [↓reduceIte, Nat.succ_ne_zero, zero_add, Nat.cast_one, one_mul]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) ha.le)
    · dsimp only [tk]
      rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim,
        ite_eq_right_iff.mpr fun h ↦ (Nat.succ_ne_zero k h).elim]
      exact Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (by push_cast; linarith [Real.pi_pos]) ha.le)
  have htk_log : ∀ k : ℕ, 1 ≤ k → a * Real.log (tk k) = (k : ℝ) * Real.pi := by
    intro k hk; dsimp only [tk]
    rw [ite_eq_right_iff.mpr (by omega), Real.log_exp, mul_div_cancel₀ _ ha.ne']
  have hg₂_knot : ∀ k : ℕ, 1 ≤ k → g₂ (tk k) = 0 := by
    intro k hk; dsimp only [g₂]; rw [htk_log k hk, Real.sin_nat_mul_pi, abs_zero, zero_div]
  -- Step 5: Abel summation on each knot interval [tk k, tk (k + 1)]
  have hknot_step : ∀ k : ℕ,
      (∑ p ∈ Finset.Ioc ⌊tk k⌋₊ ⌊tk (k + 1)⌋₊, term p) =
        (∫ y in (a * Real.log (tk k))..(a * Real.log (tk (k + 1))), |Real.sin y| / y ^ 2) -
          (if k = 0 then g₂ X * E X else 0) -
          ∫ t in (tk k)..(tk (k + 1)),
            ((-1 : ℝ) ^ k *
              (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
                (a * Real.log t) ^ 2 * (a / t))) * E t := by
    intro k
    set u := tk k
    set v := tk (k + 1)
    have hu2 : 2 ≤ u := htk_ge k
    have huv : u ≤ v := htk_mono k
    let fk : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k * (Real.sin (a * Real.log t) / (a * Real.log t))
    let fk' : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k *
      (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2 * (a / t))
    have hfk_eq : ∀ t ∈ Set.Icc u v, fk t = g₂ t := by
      intro t ht
      have hlog_u : a * Real.log u ≤ a * Real.log t :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_two.trans_le hu2) ht.1) ha.le
      have hlog_v : a * Real.log t ≤ a * Real.log v :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_two.trans_le (hu2.trans ht.1)) ht.2)
          ha.le
      have hlo : (k : ℝ) * Real.pi ≤ a * Real.log t := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [Nat.cast_zero, zero_mul]
          exact mul_nonneg ha.le (Real.log_nonneg (one_le_two.trans (hu2.trans ht.1)))
        · rwa [← htk_log k (Nat.one_le_iff_ne_zero.mpr hk0)]
      have hhi : a * Real.log t ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        rwa [← htk_log (k + 1) (Nat.succ_pos k)]
      have hsin_abs : |Real.sin (a * Real.log t)| = (-1 : ℝ) ^ k * Real.sin (a * Real.log t) := by
        have h1 : Real.sin (a * Real.log t - (k : ℝ) * Real.pi) ≥ 0 :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by push_cast at hhi; linarith)
        have h2 : Real.sin (a * Real.log t) =
            (-1 : ℝ) ^ k * Real.sin (a * Real.log t - (k : ℝ) * Real.pi) := by
          have h := Real.sin_add_nat_mul_pi (a * Real.log t - (k : ℝ) * Real.pi) k
          rwa [sub_add_cancel] at h
        rw [h2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg h1,
          ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      dsimp only [fk, g₂]; rw [hsin_abs, mul_div_assoc]
    have hfk_deriv : ∀ t ∈ Set.Icc u v, HasDerivAt fk (fk' t) t := fun t ht ↦
      (hasDerivAt_sinc_mul_log ha (one_lt_two.trans_le (hu2.trans ht.1))).const_mul ((-1 : ℝ) ^ k)
    have hlog_ck : ContinuousOn Real.log (Set.Icc u v) :=
      Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u v) ↦
        (zero_lt_two.trans_le (hu2.trans ht.1)).ne'
    have hfk'_c : ContinuousOn fk' (Set.Icc u v) := by
      have hay : ContinuousOn (fun t : ℝ ↦ a * Real.log t) (Set.Icc u v) :=
        continuousOn_const.mul hlog_ck
      have hnum : ContinuousOn (fun t : ℝ ↦
          (a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) (Set.Icc u v) :=
        (hay.mul (Real.continuous_cos.comp_continuousOn hay)).sub
          (Real.continuous_sin.comp_continuousOn hay)
      exact continuousOn_const.mul ((hnum.div (hay.pow 2) fun t (ht : t ∈ Set.Icc u v) ↦
        (sq_pos_of_pos (mul_pos ha (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))))).ne').mul
        (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc u v) ↦
          (zero_lt_two.trans_le (hu2.trans ht.1)).ne'))
    have habel := prime_sum_Ioc_abel_err hu2 huv hfk_deriv hfk'_c
    have hsum_eq : (∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, term p) =
        ∑ p ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, if p.Prime then fk p / (p : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [term]; split_ifs with hpr
      · have hp_mem : (p : ℝ) ∈ Set.Icc u v := by
          have h1 : ⌊u⌋₊ < p := (Finset.mem_Ioc.mp hp).1
          have h2 : p ≤ ⌊v⌋₊ := (Finset.mem_Ioc.mp hp).2
          exact ⟨(Nat.floor_lt (zero_le_two.trans hu2)).mp h1 |>.le,
            (Nat.le_floor_iff (zero_le_two.trans (hu2.trans huv))).mp h2⟩
        rw [hfk_eq p hp_mem]; dsimp only [g₂]; ring
      · rfl
    have hint_eq : (∫ t in u..v, fk t / (t * Real.log t)) =
        ∫ y in (a * Real.log u)..(a * Real.log v), |Real.sin y| / y ^ 2 := by
      have h1 : (∫ t in u..v, fk t / (t * Real.log t)) =
          ∫ t in u..v, g₂ t / (t * Real.log t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [Set.uIcc_of_le huv] at ht; rw [hfk_eq t ht]
      have h2 := integral_comp_mul_log_div ha (one_lt_two.trans_le hu2) huv
        (h := fun y ↦ |Real.sin y| / y)
        (Real.continuous_sin.abs.continuousOn.div continuousOn_id fun y (hy : y ∈ Set.Icc _ _) ↦
          ((mul_pos ha (Real.log_pos (one_lt_two.trans_le hu2))).trans_le hy.1).ne')
      rw [h1, h2]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    have hfv : fk v = 0 := by
      rw [hfk_eq v ⟨huv, le_rfl⟩]; exact hg₂_knot (k + 1) (Nat.succ_pos k)
    have hfu : fk u * E u = if k = 0 then g₂ X * E X else 0 := by
      rw [hfk_eq u ⟨le_rfl, huv⟩]
      split_ifs with hk
      · subst hk; rfl
      · rw [hg₂_knot k (Nat.one_le_iff_ne_zero.mpr hk), zero_mul]
    rw [hsum_eq, habel, hint_eq, hfv, zero_mul, add_zero]
    dsimp only [E, L] at hfu ⊢
    rw [hfu]
  -- Step 6: Sum knot steps for k = 0 .. N - 1, bound the error uniformly, and pass N → ∞
  have herr_k : ∀ k : ℕ,
      |∫ t in (tk k)..(tk (k + 1)),
        ((-1 : ℝ) ^ k *
          (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
            (a * Real.log t) ^ 2 * (a / t))) * E t| ≤
      2 * C₂ * a * ∫ t in (tk k)..(tk (k + 1)), (t * Real.log t ^ 3)⁻¹ := by
    intro k
    set u := tk k
    set v := tk (k + 1)
    have hu2 : 2 ≤ u := htk_ge k
    have huv : u ≤ v := htk_mono k
    have hlog_ck : ContinuousOn Real.log (Set.Icc u v) :=
      Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u v) ↦
        (zero_lt_two.trans_le (hu2.trans ht.1)).ne'
    let fk' : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ k *
      (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
        (a * Real.log t) ^ 2 * (a / t))
    have hfk'_c : ContinuousOn fk' (Set.Icc u v) := by
      have hay : ContinuousOn (fun t : ℝ ↦ a * Real.log t) (Set.Icc u v) :=
        continuousOn_const.mul hlog_ck
      have hnum : ContinuousOn (fun t : ℝ ↦
          (a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) (Set.Icc u v) :=
        (hay.mul (Real.continuous_cos.comp_continuousOn hay)).sub
          (Real.continuous_sin.comp_continuousOn hay)
      exact continuousOn_const.mul ((hnum.div (hay.pow 2) fun t (ht : t ∈ Set.Icc u v) ↦
        (sq_pos_of_pos (mul_pos ha (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))))).ne').mul
        (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc u v) ↦
          (zero_lt_two.trans_le (hu2.trans ht.1)).ne'))
    have hM_int : IntervalIntegrable (fun t : ℝ ↦ fk' t * E t) volume u v := by
      have hL_c : ContinuousOn L (Set.Icc u v) :=
        (Real.continuousOn_log.comp hlog_ck fun t (ht : t ∈ Set.Icc u v) ↦
          (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))).ne').add continuousOn_const
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ fk' t * EulerProduct.mertensSecondSum t) volume u v := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
        let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
        have h := integrableOn_mul_sum_Icc c (m := 0) (zero_le_two.trans hu2)
          hfk'_c.integrableOn_Icc
        refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
        dsimp only; congr 1
        rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ by simp only [c, one_div]
      have h2 : IntervalIntegrable (fun t : ℝ ↦ fk' t * L t) volume u v :=
        (hfk'_c.mul hL_c).intervalIntegrable_of_Icc huv
      exact (h1.sub h2).congr fun t _ ↦ by dsimp only [E]; ring
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ 2 * C₂ * a * (t * Real.log t ^ 3)⁻¹) volume u v :=
      (continuousOn_const.mul (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_ck.pow 3))
        fun t (ht : t ∈ Set.Icc u v) ↦
          (mul_pos (zero_lt_two.trans_le (hu2.trans ht.1))
            (pow_pos (Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))) 3)).ne')
        ).intervalIntegrable_of_Icc huv
    calc |∫ t in u..v, fk' t * E t|
        ≤ ∫ t in u..v, |fk' t * E t| := intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ t in u..v, 2 * C₂ * a * (t * Real.log t ^ 3)⁻¹ := by
          refine intervalIntegral.integral_mono_on huv hM_int.abs hdom_int fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_two.trans_le (hu2.trans ht.1)
          have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le (hu2.trans ht.1))
          have hy_ge1 : 1 ≤ a * Real.log t := by
            have hX_le : X ≤ t := by
              have : X ≤ u := by
                dsimp only [u, tk]; split_ifs with hk
                · exact le_rfl
                · have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk)
                  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
                    (by nlinarith [Real.two_le_pi]) ha.le)
              exact this.trans ht.1
            have := Real.log_le_log (Real.exp_pos _) hX_le
            rw [hlogX] at this
            have := mul_le_mul_of_nonneg_left this ha.le
            rwa [mul_one_div_cancel ha.ne'] at this
          have hsinc_d : |(a * Real.log t * Real.cos (a * Real.log t) -
              Real.sin (a * Real.log t)) / (a * Real.log t) ^ 2| ≤ 2 := by
            calc _ ≤ 2 / (a * Real.log t) :=
                  (abs_sinc_deriv_le (zero_lt_one.trans_le hy_ge1)).trans (min_le_right _ _)
              _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hy_ge1
              _ = 2 := div_one 2
          have hfk_bd : |fk' t| ≤ 2 * (a / t) := by
            dsimp only [fk']
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
              abs_of_pos (div_pos ha ht0)]
            exact mul_le_mul_of_nonneg_right hsinc_d (div_pos ha ht0).le
          rw [abs_mul]
          calc |fk' t| * |E t|
              ≤ (2 * (a / t)) * (C₂ / Real.log t ^ 3) :=
                mul_le_mul hfk_bd (hE_bd t (hu2.trans ht.1)) (abs_nonneg _) (by positivity)
            _ = 2 * C₂ * a * (t * Real.log t ^ 3)⁻¹ := by
                field_simp [ht0.ne', hlt.ne']
      _ = 2 * C₂ * a * ∫ t in u..v, (t * Real.log t ^ 3)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
  have htele_all : ∀ N : ℕ, 1 ≤ N →
      (∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊, term p) =
        ∑ k ∈ Finset.range N, ∑ p ∈ Finset.Ioc ⌊tk k⌋₊ ⌊tk (k + 1)⌋₊, term p := by
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [tk]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hle1 : ⌊X⌋₊ ≤ ⌊tk m⌋₊ := Nat.floor_mono (by
          dsimp only [tk]; rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
          have hm1r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by nlinarith [Real.two_le_pi]) ha.le))
        have hle2 : ⌊tk m⌋₊ ≤ ⌊tk (m + 1)⌋₊ := Nat.floor_mono (htk_mono m)
        have hu : Finset.Ioc ⌊X⌋₊ ⌊tk (m + 1)⌋₊ =
            Finset.Ioc ⌊X⌋₊ ⌊tk m⌋₊ ∪ Finset.Ioc ⌊tk m⌋₊ ⌊tk (m + 1)⌋₊ := by
          ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Ioc ⌊X⌋₊ ⌊tk m⌋₊) (Finset.Ioc ⌊tk m⌋₊ ⌊tk (m + 1)⌋₊) :=
          Finset.disjoint_left.mpr fun p h1 h2 ↦ by
            simp only [Finset.mem_Ioc] at h1 h2; omega
        rw [hu, Finset.sum_union hd, ih hm1, Finset.sum_range_succ]
  have hint_tele_all : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N,
        ∫ y in (a * Real.log (tk k))..(a * Real.log (tk (k + 1))), |Real.sin y| / y ^ 2) =
        ∫ y in (1 : ℝ)..((N : ℝ) * Real.pi), |Real.sin y| / y ^ 2 := by
    have hi : ∀ u v : ℝ, 1 ≤ u → u ≤ v →
        IntervalIntegrable (fun y : ℝ ↦ |Real.sin y| / y ^ 2) volume u v := fun u v hu huv ↦
      (Real.continuous_sin.abs.continuousOn.div (continuousOn_id.pow 2)
        fun y (hy : y ∈ Set.Icc u v) ↦
          (sq_pos_of_pos (zero_lt_one.trans_le (hu.trans hy.1))).ne').intervalIntegrable_of_Icc
        huv
    have ha_log_ge : ∀ k : ℕ, 1 ≤ a * Real.log (tk k) := fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · dsimp only [tk]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hlogX,
          mul_one_div_cancel ha.ne']
      · rw [htk_log k (Nat.one_le_iff_ne_zero.mpr hk0)]
        have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hk0)
        nlinarith [Real.two_le_pi]
    have ha_log_mono : ∀ k : ℕ, a * Real.log (tk k) ≤ a * Real.log (tk (k + 1)) := fun k ↦
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (zero_lt_two.trans_le (htk_ge k)) (htk_mono k)) ha.le
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul]
        rw [show tk 0 = X from rfl, hlogX, mul_one_div_cancel ha.ne', htk_log 1 le_rfl,
          Nat.cast_one, one_mul]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [Finset.sum_range_succ, ih hm1, htk_log m hm1, htk_log (m + 1) (Nat.succ_pos m)]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hi 1 _ le_rfl (by rw [← htk_log m hm1]; exact ha_log_ge m))
          (hi _ _ (by rw [← htk_log m hm1]; exact ha_log_ge m)
            (by rw [← htk_log m hm1, ← htk_log (m + 1) (Nat.succ_pos m)]; exact ha_log_mono m))
  have herr_tele_all : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N,
        ∫ t in (tk k)..(tk (k + 1)), (t * Real.log t ^ 3)⁻¹) =
        ∫ t in X..(tk N), (t * Real.log t ^ 3)⁻¹ := by
    have hi : ∀ u v : ℝ, 2 ≤ u → u ≤ v →
        IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 3)⁻¹) volume u v := fun u v hu huv ↦
      (continuousOn_inv₀.comp (continuousOn_id.mul
        ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc u v) ↦
          (zero_lt_two.trans_le (hu.trans ht.1)).ne').pow 3))
        fun t (ht : t ∈ Set.Icc u v) ↦
          (mul_pos (zero_lt_two.trans_le (hu.trans ht.1))
            (pow_pos (Real.log_pos (one_lt_two.trans_le (hu.trans ht.1))) 3)).ne'
        ).intervalIntegrable_of_Icc huv
    intro N hN
    induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [tk]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hX_le_m : X ≤ tk m := by
          dsimp only [tk]; rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim]
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm1
          exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
            (by nlinarith [Real.two_le_pi]) ha.le)
        rw [Finset.sum_range_succ, ih hm1]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hi X (tk m) hX_ge2 hX_le_m) (hi (tk m) (tk (m + 1)) (htk_ge m) (htk_mono m))
  have hS2_bd : ∀ N : ℕ, 1 ≤ N →
      |(∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊, term p) -
        ((∫ y in (1 : ℝ)..((N : ℝ) * Real.pi), |Real.sin y| / y ^ 2) - g₂ X * E X)| ≤
      C₂ * a ^ 3 := by
    intro N hN
    have htele := htele_all N hN
    have hint_tele := hint_tele_all N hN
    have herr_tele := herr_tele_all N hN
    have hbd_tele : (∑ k ∈ Finset.range N, if k = 0 then g₂ X * E X else 0) = g₂ X * E X := by
      rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr hN)).elim]
    have hdiff_eq : (∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊, term p) -
        ((∫ y in (1 : ℝ)..((N : ℝ) * Real.pi), |Real.sin y| / y ^ 2) - g₂ X * E X) =
        -(∑ k ∈ Finset.range N,
          ∫ t in (tk k)..(tk (k + 1)),
            ((-1 : ℝ) ^ k *
              (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
                (a * Real.log t) ^ 2 * (a / t))) * E t) := by
      rw [htele]
      simp_rw [hknot_step, Finset.sum_sub_distrib, hint_tele, hbd_tele]
      ring
    rw [hdiff_eq, abs_neg]
    have hX_le_N : X ≤ tk N := by
      dsimp only [tk]; rw [ite_eq_right_iff.mpr (by omega)]
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (by nlinarith [Real.two_le_pi]) ha.le)
    have hint_eval : (∫ t in X..(tk N), (t * Real.log t ^ 3)⁻¹) ≤ a ^ 2 / 2 := by
      have hd : ∀ t ∈ Set.uIcc X (tk N),
          HasDerivAt (fun x : ℝ ↦ -((2 * Real.log x ^ 2)⁻¹)) ((t * Real.log t ^ 3)⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le hX_le_N] at ht
        have ht0 : 0 < t := zero_lt_two.trans_le (hX_ge2.trans ht.1)
        have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le (hX_ge2.trans ht.1))
        have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x ^ 2) (4 * Real.log t / t) t := by
          refine ((HasDerivAt.pow (Real.hasDerivAt_log ht0.ne') 2).const_mul 2).congr_deriv ?_
          field_simp [ht0.ne']; ring
        refine (h1.inv (by positivity)).neg.congr_deriv ?_
        field_simp [ht0.ne', hlt.ne']; ring
      have hi : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 3)⁻¹) volume X (tk N) :=
        (continuousOn_inv₀.comp (continuousOn_id.mul
          ((Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc X (tk N)) ↦
            (zero_lt_two.trans_le (hX_ge2.trans ht.1)).ne').pow 3))
          fun t (ht : t ∈ Set.Icc X (tk N)) ↦
            (mul_pos (zero_lt_two.trans_le (hX_ge2.trans ht.1))
              (pow_pos (Real.log_pos (one_lt_two.trans_le (hX_ge2.trans ht.1))) 3)).ne'
          ).intervalIntegrable_of_Icc hX_le_N
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, hlogX]
      have hpos : 0 ≤ (2 * Real.log (tk N) ^ 2)⁻¹ := by positivity
      have heq : ((2 * (1 / a) ^ 2)⁻¹ : ℝ) = a ^ 2 / 2 := by field_simp [ha.ne']
      linarith
    calc |∑ k ∈ Finset.range N,
            ∫ t in (tk k)..(tk (k + 1)),
              ((-1 : ℝ) ^ k *
                (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
                  (a * Real.log t) ^ 2 * (a / t))) * E t|
        ≤ ∑ k ∈ Finset.range N,
            |∫ t in (tk k)..(tk (k + 1)),
              ((-1 : ℝ) ^ k *
                (((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
                  (a * Real.log t) ^ 2 * (a / t))) * E t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N,
            2 * C₂ * a * ∫ t in (tk k)..(tk (k + 1)), (t * Real.log t ^ 3)⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ herr_k k
      _ = 2 * C₂ * a * ∫ t in X..(tk N), (t * Real.log t ^ 3)⁻¹ := by
          rw [← Finset.mul_sum, herr_tele]
      _ ≤ 2 * C₂ * a * (a ^ 2 / 2) := mul_le_mul_of_nonneg_left hint_eval (by positivity)
      _ = C₂ * a ^ 3 := by ring
  -- Step 7: Pass N → ∞ to relate tsum term to ∫_1^∞ |sin y| / y^2 dy
  have hS2_lim : |((∑' p : ℕ, term p) - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p)) -
      ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) - g₂ X * E X)| ≤ C₂ * a ^ 3 := by
    have htk_top : Tendsto (fun N : ℕ ↦ ⌊tk N⌋₊ + 1) atTop atTop := by
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.pi / a) atTop atTop :=
        (Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop).atTop_div_const ha
      have h2 : Tendsto tk atTop atTop := by
        refine (Real.tendsto_exp_atTop.comp h1).congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        dsimp only [tk, Function.comp_def]; rw [ite_eq_right_iff.mpr (by omega)]
      exact (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp h2)
    have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ p ∈ Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊, term p) atTop
        (𝓝 ((∑' p : ℕ, term p) - ∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p)) := by
      have hfull := (summable_prime_abs_sinc ha).hasSum.tendsto_sum_nat.comp htk_top
      have hsub := hfull.sub (tendsto_const_nhds (x := ∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p))
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hle : ⌊X⌋₊ ≤ ⌊tk N⌋₊ := Nat.floor_mono (by
        dsimp only [tk]; rw [ite_eq_right_iff.mpr (by omega)]
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by nlinarith [Real.two_le_pi]) ha.le))
      have hu : Finset.range (⌊tk N⌋₊ + 1) = Finset.Icc 0 ⌊X⌋₊ ∪ Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊ := by
        ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        omega
      have hd : Disjoint (Finset.Icc 0 ⌊X⌋₊) (Finset.Ioc ⌊X⌋₊ ⌊tk N⌋₊) :=
        Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      dsimp only [Function.comp_def]
      rw [hu, Finset.sum_union hd, add_sub_cancel_left]
    have hint_tail : IntegrableOn (fun y : ℝ ↦ |Real.sin y| / y ^ 2) (Set.Ioi 1) volume := by
      refine (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one).mono'
        ((Real.continuous_sin.abs.measurable.div (measurable_id.pow_const 2)
          ).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := zero_lt_one.trans hy
      rw [Real.norm_eq_abs, abs_div, abs_abs, abs_of_pos (sq_pos_of_pos hy0),
        show y ^ (-2 : ℝ) = (y ^ 2)⁻¹ by rw [Real.rpow_neg hy0.le]; norm_cast]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one y) (sq_nonneg y)).trans_eq (one_div _)
    have hint_lim : Tendsto (fun N : ℕ ↦
        (∫ y in (1 : ℝ)..((N : ℝ) * Real.pi), |Real.sin y| / y ^ 2) - g₂ X * E X) atTop
        (𝓝 ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) - g₂ X * E X)) :=
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (1 : ℝ))
        hint_tail tendsto_id).comp
        (Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop)).sub tendsto_const_nhds
    exact le_of_tendsto ((hsum_lim.sub hint_lim).abs)
      (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hS2_bd N hN)
  exact hS2_lim

private lemma sinc_prime_head_bound {C₂ a : ℝ} (hC₂ : 0 < C₂) (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    (hE_bd : ∀ t : ℝ, 2 ≤ t →
      |EulerProduct.mertensSecondSum t -
        (Real.log (Real.log t) + EulerProduct.meisselMertensConstant)| ≤
        C₂ / Real.log t ^ 3) :
    |EulerProduct.mertensSecondSum (Real.exp (1 / a)) -
      (∑ p ∈ Finset.Icc 0 ⌊Real.exp (1 / a)⌋₊,
        if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) -
      ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) +
        (1 - Real.sin (a * Real.log (Real.exp (1 / a))) / (a * Real.log (Real.exp (1 / a)))) *
          (EulerProduct.mertensSecondSum (Real.exp (1 / a)) -
            (Real.log (Real.log (Real.exp (1 / a))) + EulerProduct.meisselMertensConstant)))| ≤
      ((Real.log 2 ^ 2 / 6) * |Real.log (Real.log 2) + EulerProduct.meisselMertensConstant| +
        Real.log 2 ^ 2 / 12 + C₂ / (3 * Real.log 2)) * a ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  let X : ℝ := Real.exp (1 / a)
  have hlogX : Real.log X = 1 / a := Real.log_exp (1 / a)
  have h2a_ge : (2 : ℝ) ≤ 1 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hX_ge_e2 : Real.exp 2 ≤ X := Real.exp_le_exp.mpr h2a_ge
  have hX_ge2 : (2 : ℝ) ≤ X := by linarith [Real.add_one_le_exp (2 : ℝ)]
  let term : ℕ → ℝ := fun p ↦
    if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0
  let g₁ : ℝ → ℝ := fun t ↦ 1 - Real.sin (a * Real.log t) / (a * Real.log t)
  have hsum_le_X : EulerProduct.mertensSecondSum X -
      (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) =
      g₁ 2 * EulerProduct.mertensSecondSum 2 +
        ∑ p ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊X⌋₊, if p.Prime then g₁ p / (p : ℝ) else 0 := by
    have h2eq : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [h2eq, EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero,
      Finset.sum_filter, ← Finset.sum_sub_distrib, EulerProduct.mertensSecondSum_two]
    have hIcc : Finset.Icc 0 ⌊X⌋₊ = {0, 1, 2} ∪ Finset.Ioc 2 ⌊X⌋₊ := by
      have h2X : 2 ≤ ⌊X⌋₊ := Nat.le_floor hX_ge2
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ioc]; omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ioc 2 ⌊X⌋₊) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc] at hk1 hk2; omega
    rw [hIcc, Finset.sum_union hdisj]
    have h012 : (∑ k ∈ ({0, 1, 2} : Finset ℕ),
        ((if k.Prime then 1 / (k : ℝ) else 0) - term k)) = g₁ 2 * (1 / 2) := by
      simp only [Finset.sum_insert (by simp : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by simp : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
        Nat.not_prime_zero, Nat.not_prime_one, Nat.prime_two, ↓reduceIte, term, sub_zero, zero_add]
      have ha2_pos : 0 < a * Real.log 2 := mul_pos ha hlog2
      have ha2_le : a * Real.log 2 ≤ Real.pi := by
        have := Real.log_two_lt_d9; nlinarith [Real.two_le_pi]
      rw [Nat.cast_ofNat, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ha2_pos.le ha2_le)]
      dsimp only [g₁]; field_simp [ha2_pos.ne']
    rw [h012]; congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [term]; split_ifs with hpr
    · have hp_le : (p : ℝ) ≤ X := (Nat.le_floor_iff (zero_le_two.trans hX_ge2)).mp
        (Finset.mem_Ioc.mp hp).2
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpr.one_lt)
      have hy_pos : 0 < a * Real.log p := mul_pos ha hlp
      have hy_le : a * Real.log p ≤ 1 := by
        have := Real.log_le_log hp_pos hp_le
        rw [hlogX] at this
        have := mul_le_mul_of_nonneg_left this ha.le
        rwa [mul_one_div_cancel ha.ne'] at this
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy_pos.le
        (hy_le.trans (by linarith [Real.two_le_pi])))]
      dsimp only [g₁]; field_simp [hp_pos.ne', hy_pos.ne']
    · simp
  have hlog_c1 : ContinuousOn Real.log (Set.Icc (2 : ℝ) X) :=
    Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
      (zero_lt_two.trans_le ht.1).ne'
  let g₁' : ℝ → ℝ := fun t ↦
    -(((a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t)) /
      (a * Real.log t) ^ 2 * (a / t))
  have hg₁_deriv : ∀ t ∈ Set.Icc (2 : ℝ) X, HasDerivAt g₁ (g₁' t) t := fun t ht ↦
    (hasDerivAt_sinc_mul_log ha (one_lt_two.trans_le ht.1)).const_sub 1
  have hg₁'_c : ContinuousOn g₁' (Set.Icc (2 : ℝ) X) := by
    have hay : ContinuousOn (fun t : ℝ ↦ a * Real.log t) (Set.Icc (2 : ℝ) X) :=
      continuousOn_const.mul hlog_c1
    have hnum : ContinuousOn (fun t : ℝ ↦
        (a * Real.log t) * Real.cos (a * Real.log t) - Real.sin (a * Real.log t))
        (Set.Icc (2 : ℝ) X) :=
      (hay.mul (Real.continuous_cos.comp_continuousOn hay)).sub
        (Real.continuous_sin.comp_continuousOn hay)
    exact ((hnum.div (hay.pow 2) fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
      (sq_pos_of_pos (mul_pos ha (Real.log_pos (one_lt_two.trans_le ht.1)))).ne').mul
      (continuousOn_const.div continuousOn_id fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
        (zero_lt_two.trans_le ht.1).ne')).neg
  have habel_1 := prime_sum_Ioc_abel_err le_rfl hX_ge2 hg₁_deriv hg₁'_c
  have hS1_eq : EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) =
      g₁ 2 * L 2 + (∫ y in (a * Real.log 2)..1, (1 - Real.sin y / y) / y) +
        g₁ X * E X - ∫ t in (2 : ℝ)..X, g₁' t * E t := by
    have hsub1 : (∫ t in (2 : ℝ)..X, g₁ t / (t * Real.log t)) =
        ∫ y in (a * Real.log 2)..1, (1 - Real.sin y / y) / y := by
      have hh : ContinuousOn (fun y : ℝ ↦ 1 - Real.sin y / y)
          (Set.Icc (a * Real.log 2) (a * Real.log X)) :=
        continuousOn_const.sub (Real.continuous_sin.continuousOn.div continuousOn_id
          fun y (hy : y ∈ Set.Icc _ _) ↦ ((mul_pos ha hlog2).trans_le hy.1).ne')
      have h := integral_comp_mul_log_div ha one_lt_two hX_ge2 hh
      rwa [hlogX, mul_one_div_cancel ha.ne'] at h
    dsimp only [E, L] at habel_1 ⊢
    rw [hsum_le_X, habel_1, hsub1]; ring
  have hg₁2_bd : |g₁ 2 * L 2| ≤ (Real.log 2 ^ 2 / 6) * |L 2| * a ^ 2 := by
    have hy0 : 0 < a * Real.log 2 := mul_pos ha hlog2
    have h1 : |g₁ 2| ≤ (a * Real.log 2) ^ 2 / 6 := by
      dsimp only [g₁]
      have hss := zero_le_sub_sin_le_cube hy0.le
      have hnn : 0 ≤ 1 - Real.sin (a * Real.log 2) / (a * Real.log 2) := by
        rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]
      rw [abs_of_nonneg hnn]
      rw [(show 1 - Real.sin (a * Real.log 2) / (a * Real.log 2) =
          (a * Real.log 2 - Real.sin (a * Real.log 2)) / (a * Real.log 2) by
        field_simp [hy0.ne'])]
      calc (a * Real.log 2 - Real.sin (a * Real.log 2)) / (a * Real.log 2)
          ≤ ((a * Real.log 2) ^ 3 / 6) / (a * Real.log 2) :=
            div_le_div_of_nonneg_right hss.2 hy0.le
        _ = (a * Real.log 2) ^ 2 / 6 := by field_simp [hy0.ne']
    rw [abs_mul]
    calc |g₁ 2| * |L 2| ≤ ((a * Real.log 2) ^ 2 / 6) * |L 2| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (Real.log 2 ^ 2 / 6) * |L 2| * a ^ 2 := by ring
  have hhead_int_bd : |∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y| ≤
      (Real.log 2 ^ 2 / 12) * a ^ 2 := by
    have ha2_pos : 0 < a * Real.log 2 := mul_pos ha hlog2
    have hi : IntervalIntegrable (fun y : ℝ ↦ (1 - Real.sin y / y) / y)
        volume 0 (a * Real.log 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha2_pos.le]
      refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 6)).integrableOn_Ioc).mono'
        (((measurable_const.sub (Real.continuous_sin.measurable.div measurable_id)).div
          measurable_id).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      have hss := zero_le_sub_sin_le_cube hy0.le
      have hnn : 0 ≤ (1 - Real.sin y / y) / y :=
        div_nonneg (by rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]) hy0.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn,
        (show (1 - Real.sin y / y) / y = (y - Real.sin y) / y ^ 2 by field_simp [hy0.ne'])]
      calc (y - Real.sin y) / y ^ 2 ≤ (y ^ 3 / 6) / y ^ 2 :=
            div_le_div_of_nonneg_right hss.2 (sq_nonneg y)
        _ = y / 6 := by field_simp [hy0.ne']
    calc |∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y|
        ≤ ∫ y in (0 : ℝ)..(a * Real.log 2), |(1 - Real.sin y / y) / y| :=
          intervalIntegral.abs_integral_le_integral_abs ha2_pos.le
      _ ≤ ∫ y in (0 : ℝ)..(a * Real.log 2), y / 6 := by
          refine intervalIntegral.integral_mono_ae_restrict ha2_pos.le hi.abs
            ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy hy0'
          have hy0 : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm (by simpa using hy0'))
          have hss := zero_le_sub_sin_le_cube hy0.le
          have hnn : 0 ≤ (1 - Real.sin y / y) / y :=
            div_nonneg (by rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]) hy0.le
          rw [abs_of_nonneg hnn,
            (show (1 - Real.sin y / y) / y = (y - Real.sin y) / y ^ 2 by field_simp [hy0.ne'])]
          calc (y - Real.sin y) / y ^ 2 ≤ (y ^ 3 / 6) / y ^ 2 :=
                div_le_div_of_nonneg_right hss.2 (sq_nonneg y)
            _ = y / 6 := by field_simp [hy0.ne']
      _ = (Real.log 2 ^ 2 / 12) * a ^ 2 := by
          have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (a * Real.log 2),
              HasDerivAt (fun x : ℝ ↦ x ^ 2 / 12) (y / 6) y := fun y _ ↦
            ((HasDerivAt.pow (hasDerivAt_id y) 2).div_const 12).congr_deriv (by simp; ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((by fun_prop : Continuous _).intervalIntegrable _ _)]
          ring
  have hg₁_err_bd : |∫ t in (2 : ℝ)..X, g₁' t * E t| ≤ (C₂ / (3 * Real.log 2)) * a ^ 2 := by
    have hM_int : IntervalIntegrable (fun t : ℝ ↦ g₁' t * E t) volume 2 X := by
      have hL_c : ContinuousOn L (Set.Icc (2 : ℝ) X) :=
        (Real.continuousOn_log.comp hlog_c1 fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
          (Real.log_pos (one_lt_two.trans_le ht.1)).ne').add continuousOn_const
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ g₁' t * EulerProduct.mertensSecondSum t) volume 2 X := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX_ge2]
        let c : ℕ → ℝ := fun n ↦ if n.Prime then (n : ℝ)⁻¹ else 0
        have h := integrableOn_mul_sum_Icc c (m := 0) zero_le_two hg₁'_c.integrableOn_Icc
        refine (h.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
        dsimp only
        congr 1
        rw [EulerProduct.mertensSecondSum_eq, Nat.primesLE_eq_filter_Icc_zero, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ by simp only [c, one_div]
      have h2 : IntervalIntegrable (fun t : ℝ ↦ g₁' t * L t) volume 2 X :=
        (hg₁'_c.mul hL_c).intervalIntegrable_of_Icc hX_ge2
      exact (h1.sub h2).congr fun t _ ↦ by dsimp only [E]; ring
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ (C₂ * a ^ 2 / 3) * (t * Real.log t ^ 2)⁻¹) volume 2 X :=
      (continuousOn_const.mul (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c1.pow 2))
        fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
          (mul_pos (zero_lt_two.trans_le ht.1)
            (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne')
        ).intervalIntegrable_of_Icc hX_ge2
    calc |∫ t in (2 : ℝ)..X, g₁' t * E t|
        ≤ ∫ t in (2 : ℝ)..X, |g₁' t * E t| := intervalIntegral.abs_integral_le_integral_abs hX_ge2
      _ ≤ ∫ t in (2 : ℝ)..X, (C₂ * a ^ 2 / 3) * (t * Real.log t ^ 2)⁻¹ := by
          refine intervalIntegral.integral_mono_on hX_ge2 hM_int.abs hdom_int fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_two.trans_le ht.1
          have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht.1)
          have hsinc_d : |(a * Real.log t * Real.cos (a * Real.log t) -
              Real.sin (a * Real.log t)) / (a * Real.log t) ^ 2| ≤ a * Real.log t / 3 :=
            (abs_sinc_deriv_le (mul_pos ha hlt)).trans (min_le_left _ _)
          have hg₁'_bd : |g₁' t| ≤ a ^ 2 * Real.log t / (3 * t) := by
            dsimp only [g₁']
            rw [abs_neg, abs_mul, abs_of_pos (div_pos ha ht0)]
            calc _ ≤ (a * Real.log t / 3) * (a / t) :=
                  mul_le_mul_of_nonneg_right hsinc_d (div_pos ha ht0).le
              _ = a ^ 2 * Real.log t / (3 * t) := by ring
          rw [abs_mul]
          calc |g₁' t| * |E t|
              ≤ (a ^ 2 * Real.log t / (3 * t)) * (C₂ / Real.log t ^ 3) :=
                mul_le_mul hg₁'_bd (hE_bd t ht.1) (abs_nonneg _) (by positivity)
            _ = (C₂ * a ^ 2 / 3) * (t * Real.log t ^ 2)⁻¹ := by field_simp [ht0.ne', hlt.ne']
      _ = (C₂ * a ^ 2 / 3) * ∫ t in (2 : ℝ)..X, (t * Real.log t ^ 2)⁻¹ :=
          intervalIntegral.integral_const_mul _ _
      _ = (C₂ * a ^ 2 / 3) * ((Real.log 2)⁻¹ - (Real.log X)⁻¹) := by
          congr 1
          have hd : ∀ t ∈ Set.uIcc (2 : ℝ) X,
              HasDerivAt (fun x : ℝ ↦ -(Real.log x)⁻¹) ((t * Real.log t ^ 2)⁻¹) t := by
            intro t ht
            rw [Set.uIcc_of_le hX_ge2] at ht
            have ht0 : 0 < t := zero_lt_two.trans_le ht.1
            have hlt : 0 < Real.log t := Real.log_pos (one_lt_two.trans_le ht.1)
            refine ((Real.hasDerivAt_log ht0.ne').inv hlt.ne').neg.congr_deriv ?_
            field_simp [ht0.ne', hlt.ne']
          have hi : IntervalIntegrable (fun t : ℝ ↦ (t * Real.log t ^ 2)⁻¹) volume 2 X :=
            (continuousOn_inv₀.comp (continuousOn_id.mul (hlog_c1.pow 2))
              fun t (ht : t ∈ Set.Icc (2 : ℝ) X) ↦
                (mul_pos (zero_lt_two.trans_le ht.1)
                  (sq_pos_of_pos (Real.log_pos (one_lt_two.trans_le ht.1)))).ne'
              ).intervalIntegrable_of_Icc hX_ge2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]; ring
      _ ≤ (C₂ * a ^ 2 / 3) * (Real.log 2)⁻¹ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [inv_nonneg.mpr (Real.log_nonneg (one_le_two.trans hX_ge2))]
      _ = (C₂ / (3 * Real.log 2)) * a ^ 2 := by ring
  -- Combine all terms using integral_one_sub_sinc_sub_integral_abs_sin_div_sq = -log 2
  have hsplit_01 : (∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) =
      (∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y) +
      ∫ y in (a * Real.log 2)..1, (1 - Real.sin y / y) / y := by
    have ha2_pos : 0 < a * Real.log 2 := mul_pos ha hlog2
    have ha2_le1 : a * Real.log 2 ≤ 1 := by nlinarith [Real.log_two_lt_d9]
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ (1 - Real.sin y / y) / y)
        volume 0 (a * Real.log 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha2_pos.le]
      refine ((by fun_prop : Continuous (fun y : ℝ ↦ y / 6)).integrableOn_Ioc).mono'
        (((measurable_const.sub (Real.continuous_sin.measurable.div measurable_id)).div
          measurable_id).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := hy.1
      have hss := zero_le_sub_sin_le_cube hy0.le
      have hnn : 0 ≤ (1 - Real.sin y / y) / y :=
        div_nonneg (by rw [sub_nonneg, div_le_one hy0]; linarith [hss.1]) hy0.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn,
        (show (1 - Real.sin y / y) / y = (y - Real.sin y) / y ^ 2 by field_simp [hy0.ne'])]
      calc (y - Real.sin y) / y ^ 2 ≤ (y ^ 3 / 6) / y ^ 2 :=
            div_le_div_of_nonneg_right hss.2 (sq_nonneg y)
        _ = y / 6 := by field_simp [hy0.ne']
    have hi2 : IntervalIntegrable (fun y : ℝ ↦ (1 - Real.sin y / y) / y)
        volume (a * Real.log 2) 1 :=
      ((continuousOn_const.sub (Real.continuous_sin.continuousOn.div continuousOn_id
        fun y (hy : y ∈ Set.Icc _ _) ↦ (ha2_pos.trans_le hy.1).ne')).div continuousOn_id
        fun y (hy : y ∈ Set.Icc _ _) ↦ (ha2_pos.trans_le hy.1).ne').intervalIntegrable_of_Icc
        ha2_le1
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hid : EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) + g₁ X * E X) =
      g₁ 2 * L 2 - (∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y) -
        ∫ t in (2 : ℝ)..X, g₁' t * E t := by
    linarith [hS1_eq, hsplit_01]
  change |EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) + g₁ X * E X)| ≤ _
  rw [hid]
  have h1 := abs_sub (g₁ 2 * L 2 - ∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y)
    (∫ t in (2 : ℝ)..X, g₁' t * E t)
  have h2 := abs_sub (g₁ 2 * L 2) (∫ y in (0 : ℝ)..(a * Real.log 2), (1 - Real.sin y / y) / y)
  dsimp only [L] at hg₁2_bd ⊢
  linarith [hg₁2_bd, hhead_int_bd, hg₁_err_bd]

/-- **Sinc–Mertens prime-sum asymptotic** (`\label{prop:lseries-sinc-mertens}`): there exists an
absolute constant $C > 0$ such that for every $a \in (0, 1 / 2]$,
$$\left|\sum_{p} \frac{|\sin(a \log p)|}{p \, a \log p} + \sum_{p} d_p
  - \left(\gamma - \log\frac{a}{2}\right)\right| \le C a^2.$$ -/
theorem exists_abs_tsum_prime_abs_sinc_add_defect_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a ≤ 1 / 2 →
      |(∑' p : ℕ, if p.Prime then
            |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0) +
          (∑' p : ℕ, EulerProduct.primeLogDefect p) -
          (Real.eulerMascheroniConstant - Real.log (a / 2))| ≤ C * a ^ 2 := by
  obtain ⟨C₂, hC₂, hM₂⟩ := EulerProduct.exists_abs_mertensSecondSum_sub_log_log_sub_le_cube
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.log t) + EulerProduct.meisselMertensConstant
  let E : ℝ → ℝ := fun t ↦ EulerProduct.mertensSecondSum t - L t
  have hE_bd : ∀ t : ℝ, 2 ≤ t → |E t| ≤ C₂ / Real.log t ^ 3 := fun t ht ↦ by
    dsimp only [E, L]; simpa [sub_sub] using hM₂ t ht
  let C_head : ℝ := (Real.log 2 ^ 2 / 6) * |L 2| + Real.log 2 ^ 2 / 12 + C₂ / (3 * Real.log 2)
  refine ⟨C₂ + C_head, by dsimp only [C_head]; positivity, fun a ha ha_half ↦ ?_⟩
  let X : ℝ := Real.exp (1 / a)
  have hlogX : Real.log X = 1 / a := Real.log_exp (1 / a)
  let term : ℕ → ℝ := fun p ↦
    if p.Prime then |Real.sin (a * Real.log p)| / ((p : ℝ) * (a * Real.log p)) else 0
  let g₁ : ℝ → ℝ := fun t ↦ 1 - Real.sin (a * Real.log t) / (a * Real.log t)
  let g₂ : ℝ → ℝ := fun t ↦ |Real.sin (a * Real.log t)| / (a * Real.log t)
  have hM2_X : EulerProduct.mertensSecondSum X + (∑' p : ℕ, EulerProduct.primeLogDefect p) =
      Real.eulerMascheroniConstant - Real.log a + E X := by
    have hllX : Real.log (Real.log X) = -Real.log a := by rw [hlogX, one_div, Real.log_inv]
    have hB := EulerProduct.meisselMertensConstant_add_tsum_primeLogDefect
    dsimp only [E, L]; linarith
  have hS1_bd : |EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) + g₁ X * E X)| ≤ C_head * a ^ 2 :=
    sinc_prime_head_bound hC₂ ha ha_half hE_bd
  have hS2_bd : |(∑' p : ℕ, term p) - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) - g₂ X * E X)| ≤ C₂ * a ^ 3 :=
    sinc_prime_tail_bound hC₂ ha ha_half hE_bd
  have hg12_X : g₁ X + g₂ X = 1 := by
    dsimp only [g₁, g₂]; rw [hlogX, mul_one_div_cancel ha.ne', div_one,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi zero_le_one
        (by linarith [Real.two_le_pi]))]
    ring
  have hEX_cancel : g₁ X * E X + g₂ X * E X = E X := by rw [← add_mul, hg12_X, one_mul]
  have hlog_div : Real.log (a / 2) = Real.log a - Real.log 2 := Real.log_div ha.ne' two_ne_zero
  have hDW := integral_one_sub_sinc_sub_integral_abs_sin_div_sq
  have hid : (∑' p : ℕ, term p) + (∑' p : ℕ, EulerProduct.primeLogDefect p) -
      (Real.eulerMascheroniConstant - Real.log (a / 2)) =
      ((∑' p : ℕ, term p) - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
        ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) - g₂ X * E X)) -
      (EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
        ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) + g₁ X * E X)) := by
    linarith [hM2_X, hEX_cancel, hlog_div, hDW]
  change |(∑' p : ℕ, term p) + (∑' p : ℕ, EulerProduct.primeLogDefect p) -
      (Real.eulerMascheroniConstant - Real.log (a / 2))| ≤ _
  rw [hid]
  have htri := abs_sub
    ((∑' p : ℕ, term p) - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in Set.Ioi (1 : ℝ), |Real.sin y| / y ^ 2) - g₂ X * E X))
    (EulerProduct.mertensSecondSum X - (∑ p ∈ Finset.Icc 0 ⌊X⌋₊, term p) -
      ((∫ y in (0 : ℝ)..1, (1 - Real.sin y / y) / y) + g₁ X * E X))
  have ha3 : a ^ 3 ≤ a ^ 2 := by nlinarith
  nlinarith [htri, hS1_bd, hS2_bd]

end RiemannZeta

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.NumberTheory.Pretentious.Basic
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PaperLib.NumberTheory.Pretentious.HalaszTheorem
import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear

/-!
# Matomäki–Radziwiłł Reduction Lemmas

This module provides the reduction glue between `Pretentious.shortIntervalVariance` (for
`1`-bounded completely multiplicative functions) and fixed-length short-interval $L^2$ averages
(both integral and discrete) for general `1`-bounded multiplicative functions.

## Main results

- `PaperLib.Pretentious.exists_completelyMultiplicative_factorization_tail`: powerful-number
  Dirichlet factorization `h * f_cm = f` with $D^{-1/4}$ tail decay on `∑_{D < d ≤ N} ‖h d‖ / d`.
- `PaperLib.Pretentious.distanceSq_le_add_of_le`: pretentious distance scale-shift bound.
- `PaperLib.Pretentious.exists_norm_shortIntervalAvg_le_of_distance_ge`: large-interval Halász
  bound on `Pretentious.shortIntervalAvg f x (Δ * x)`.
- `PaperLib.Pretentious.integral_shortIntervalAvg_sq_le_of_variance`: bridge from
  `Pretentious.shortIntervalVariance` to fixed-length short-interval $L^2$ integral averages.
- `PaperLib.Pretentious.exists_integral_shortIntervalAvg_sq_le_of_completelyMultiplicative` and
  `PaperLib.Pretentious.integral_shortIntervalAvg_sq_le_of_completelyMultiplicative`: transfer
  from completely multiplicative to general multiplicative functions via `h * g_cm = g`.
- `PaperLib.Pretentious.sum_shortIntervalAvg_sq_le_integral`: discrete-to-integral short-interval
  $L^2$ comparison on `Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊`.
-/

open Complex Real MeasureTheory Set Filter
open scoped BigOperators

namespace PaperLib.Pretentious

public section

noncomputable section

/-! ### 1. Powerful-number factorization with tail decay -/

/-- Euler-product upper bound for nonnegative multiplicative functions over `S`-smooth integers. -/
private lemma sum_smooth_le_euler_prod {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ S), g d ≤
        ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ ∅) ⊆ {1} := fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
        Nat.primeFactors_eq_empty, Finset.mem_singleton] at hd ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hg0 n).trans_eq (by simp [hg1])
  | @insert p S hpS ih =>
    intro hpr; have hp : p.Prime := hpr p (Finset.mem_insert_self p S)
    set T₁ := (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ insert p S)
    set T₀ := (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ S)
    have hmaps : ∀ d ∈ T₁, d.factorization p ∈ Finset.range (N + 1) := fun d hd ↦ by
      have hd_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)).trans
        ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)).trans hd_m.2)
    rw [Finset.prod_insert hpS, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.sum_le_sum (g := fun k ↦ g (p ^ k) * ∑ m ∈ T₀, g m) fun k _ ↦ ?_).trans ?_
    · set Fk := T₁.filter (fun d : ℕ ↦ d.factorization p = k)
      have heq_f : ∑ d ∈ Fk, g d = g (p ^ k) * ∑ d ∈ Fk, g (d / p ^ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_f := Finset.mem_filter.mp hd
        have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_f.1).1).1; omega
        have hfac : p ^ k * (d / p ^ k) = d := hd_f.2 ▸ Nat.ordProj_mul_ordCompl_eq_self d p
        conv_lhs => rw [← hfac]
        exact hg_mul ((hd_f.2 ▸ Nat.coprime_ordCompl hp hd0).pow_left k)
      rw [heq_f]; refine mul_le_mul_of_nonneg_left ?_ (hg0 _)
      have hsub_img : Fk.image (fun d ↦ d / p ^ k) ⊆ T₀ := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
        have hd_f := Finset.mem_filter.mp hd; have hd_t := Finset.mem_filter.mp hd_f.1
        have hd_m := Finset.mem_Icc.mp hd_t.1; have hd0 : d ≠ 0 := by omega
        have hfac : p ^ k * (d / p ^ k) = d := hd_f.2 ▸ Nat.ordProj_mul_ordCompl_eq_self d p
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
            rw [h0, mul_zero] at hfac; omega, (Nat.div_le_self d _).trans hd_m.2⟩, fun q hq ↦ ?_⟩
        have hqd : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
          (Nat.dvd_of_mem_primeFactors hq).trans ⟨p ^ k, by rw [mul_comm, hfac]⟩, hd0⟩
        have hq_ne : q ≠ p := by
          rintro rfl
          exact hp.not_dvd_one ((hd_f.2 ▸ Nat.coprime_ordCompl hp hd0).gcd_eq_one ▸
            Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hq))
        exact (Finset.mem_insert.mp (hd_t.2 hqd)).resolve_left hq_ne
      rw [← Finset.sum_image fun d₁ hd₁ d₂ hd₂ heq ↦ by
        have h1 : p ^ k * (d₁ / p ^ k) = d₁ :=
          (Finset.mem_filter.mp hd₁).2 ▸ Nat.ordProj_mul_ordCompl_eq_self d₁ p
        have h2 : p ^ k * (d₂ / p ^ k) = d₂ :=
          (Finset.mem_filter.mp hd₂).2 ▸ Nat.ordProj_mul_ordCompl_eq_self d₂ p
        rw [← h1, ← h2, heq]]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun n _ _ ↦ hg0 n
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (ih fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
        (Finset.sum_nonneg fun _ _ ↦ hg0 _)

/-- Absolute constant `exp (6 * ζ(3/2))` bounding the `3/4`-moment of the powerful factor `h`. -/
private def factorTailConst : ℝ :=
  Real.exp (6 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)

private lemma factorTailConst_pos : 0 < factorTailConst := Real.exp_pos _

private lemma exists_completelyMultiplicative_factorization_abs {f : ArithmeticFunction ℂ}
    (hf_mult : f.IsMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (f_cm h : ArithmeticFunction ℂ),
      f_cm.IsCompletelyMultiplicative ∧ (∀ n, ‖f_cm n‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → f_cm p = f p) ∧ h * f_cm = f ∧
      (∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖h d‖ / (d : ℝ) ≤ factorTailConst) ∧
      (∀ D N : ℕ, 1 ≤ D →
        ∑ d ∈ Finset.Ioc D N, ‖h d‖ / (d : ℝ) ≤ factorTailConst * (D : ℝ) ^ (-(1 / 4 : ℝ))) := by
  classical
  have hfac_zero : ∀ {n p : ℕ}, p ∉ n.primeFactors → n.factorization p = 0 := fun hp ↦
    Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
  let f_cm : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else ∏ p ∈ n.primeFactors, f p ^ (n.factorization p), by simp⟩
  let h : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else
      ∏ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) - f p * f (p ^ (n.factorization p - 1))), by simp⟩
  have hfcm_cm : f_cm.IsCompletelyMultiplicative := by
    rw [ArithmeticFunction.isCompletelyMultiplicative_iff]
    refine ⟨by simp [f_cm], fun m n ↦ ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0; · simp [f_cm]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [f_cm]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [f_cm, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hmn0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hm0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim)]
    rw [Nat.primeFactors_mul hm0 hn0,
      show ∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ ((m * n).factorization p) =
          (∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ (m.factorization p)) *
            ∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ (n.factorization p) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, pow_add]]
    congr 1
    · exact (Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
        rw [hfac_zero hp, pow_zero]).symm
    · exact (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
        rw [hfac_zero hp, pow_zero]).symm
  have hfcm_bdd : ∀ n, ‖f_cm n‖ ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f_cm]
    · simp only [f_cm, ArithmeticFunction.coe_mk,
        ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim), norm_prod, norm_pow]
      exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (fun p _ ↦ pow_le_one₀ (norm_nonneg _) (hf p))
  have hfcm_prime : ∀ p : ℕ, p.Prime → f_cm p = f p := fun p hp ↦ by
    simp [f_cm, hp.ne_zero, Nat.Prime.primeFactors hp, hp.factorization_self]
  have hh_mult : h.IsMultiplicative := by
    refine ⟨by simp [h], fun {m n} hcop ↦ ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0; · simp [h]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [h]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [h, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hmn0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hm0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim)]
    rw [Nat.primeFactors_mul hm0 hn0, Finset.prod_union hcop.disjoint_primeFactors]
    congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply]
      first
      | rw [hfac_zero (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp), add_zero]
      | rw [hfac_zero (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp), zero_add]
  have hh_ppow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      h (p ^ k) = f (p ^ k) - f p * f (p ^ (k - 1)) := fun {p k} hp hk ↦ by
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [h, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim),
      Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]
  have hconv : h * f_cm = f := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (h * f_cm) (hh_mult.mul hfcm_cm.isMultiplicative) f hf_mult]
    intro p k hp; induction k with
    | zero => simp [hh_mult.map_one, hfcm_cm.map_one, hf_mult.map_one]
    | succ k ih =>
      have hsum_ppow : ∀ m : ℕ, (h * f_cm) (p ^ m) =
          ∑ i ∈ Finset.range (m + 1), h (p ^ i) * f p ^ (m - i) := fun m ↦ by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e ↦ h d * f_cm e),
          Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Function.Embedding.coeFn_mk,
          Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, hfcm_cm.map_pow,
          hfcm_prime p hp]
      rw [hsum_ppow (k + 1), Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hh_ppow hp (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
      have hprev : ∑ i ∈ Finset.range (k + 1), h (p ^ i) * f p ^ (k + 1 - i) =
          (∑ i ∈ Finset.range (k + 1), h (p ^ i) * f p ^ (k - i)) * f p := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring
      rw [hprev, ← hsum_ppow k, ih]; ring
  have hrpow : ∀ N : ℕ,
      ∑ d ∈ Finset.Icc 1 N, ‖h d‖ / (d : ℝ) ^ (3 / 4 : ℝ) ≤ factorTailConst := fun N ↦ by
    let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
    let g : ℕ → ℝ := fun d ↦ ‖h d‖ / (d : ℝ) ^ (3 / 4 : ℝ)
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hg1 : g 1 = 1 := by simp [g, hh_mult.map_one]
    have hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := fun hcop ↦ by
      simp only [g, hh_mult.map_mul_of_coprime hcop.gcd_eq_one, norm_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]
    have hfilt_eq : (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ P) = Finset.Icc 1 N := by
      refine Finset.filter_true_of_mem fun d hd p hp ↦ ?_
      have hd1 := (Finset.mem_Icc.mp hd).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans
          (Finset.mem_Icc.mp hd).2⟩, Nat.prime_of_mem_primeFactors hp⟩
    have heuler := hfilt_eq ▸
      sum_smooth_le_euler_prod hg0 hg1 hg_mul N P fun p hp ↦ (Finset.mem_filter.mp hp).2
    have h2pow : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) := by
      by_contra hlt; push Not at hlt
      have h4 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul zero_le_two] at h4
      norm_num at h4
    have hfactor_le : ∀ p ∈ P,
        ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤ Real.exp (6 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hgp0 : g (p ^ 0) = 1 := by simpa only [pow_zero] using hg1
      have hgp1 : g (p ^ 1) = 0 := by
        change ‖h (p ^ 1)‖ / ((p ^ 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) = 0
        rw [hh_ppow hpr le_rfl, pow_one, Nat.sub_self, pow_zero, hf_mult.map_one, mul_one,
          sub_self, norm_zero, zero_div]
      set r : ℝ := ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹
      have hr_nn : 0 ≤ r := by positivity
      have hr_le : r ≤ 2 / 3 := (inv_anti₀ (by norm_num) (h2pow.trans (Real.rpow_le_rpow
        zero_le_two hp2 (by norm_num)))).trans_eq (by norm_num)
      have hsum_le : ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤
          1 + 6 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        have hpos6 : 0 ≤ 6 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
        rcases Nat.lt_or_ge N 2 with hN2 | hN2
        · interval_cases N
          · rw [Finset.sum_range_one, hgp0]; linarith
          · rw [Finset.sum_range_succ, Finset.sum_range_one, hgp0, hgp1, add_zero]; linarith
        · have hsp : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hgp0, hgp1, zero_add]
          have hle_geom : ∑ k ∈ Finset.Icc 2 N, g (p ^ k) ≤
              (2 * r ^ 2) * ∑ j ∈ Finset.range (N - 1), r ^ j := by
            rw [Finset.mul_sum, show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by rfl,
              Finset.sum_Ico_eq_sum_range, show N + 1 - 2 = N - 1 by omega]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hnorm : ‖h (p ^ (2 + j))‖ ≤ 2 := by
              rw [hh_ppow hpr (by omega)]
              refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
              linarith [hf (p ^ (2 + j)),
                (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (hf (p ^ (2 + j - 1)))]
            have hden : (((p ^ (2 + j) : ℕ) : ℝ) ^ (3 / 4 : ℝ))⁻¹ = r ^ 2 * r ^ j := by
              dsimp only [r]
              rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_pos.le,
                mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast, ← inv_pow, pow_add]
            calc g (p ^ (2 + j)) = ‖h (p ^ (2 + j))‖ * (r ^ 2 * r ^ j) := by
                  dsimp only [g]; rw [div_eq_mul_inv, hden]
              _ ≤ 2 * (r ^ 2 * r ^ j) := mul_le_mul_of_nonneg_right hnorm (by positivity)
              _ = 2 * r ^ 2 * r ^ j := by ring
          have hgeom : ∑ j ∈ Finset.range (N - 1), r ^ j ≤ 3 := by
            rw [geom_sum_eq (by linarith : r ≠ 1),
              show (r ^ (N - 1) - 1) / (r - 1) = (1 - r ^ (N - 1)) / (1 - r) by
                rw [← neg_div_neg_eq]; congr 1 <;> ring,
              div_le_iff₀ (by linarith : 0 < 1 - r)]
            linarith [pow_nonneg hr_nn (N - 1)]
          have hr2 : r ^ 2 = ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            dsimp only [r]
            rw [inv_pow, ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) 2,
              ← Real.rpow_mul hp_pos.le]; norm_num
          have htail := hle_geom.trans (mul_le_mul_of_nonneg_left hgeom (by positivity))
          rw [hr2] at htail; linarith
      exact hsum_le.trans (by linarith [Real.add_one_le_exp (6 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹)])
    have hsum_exp : ∑ p ∈ P, 6 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
        6 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Real.summable_nat_rpow_inv.mpr
        (by norm_num)).sum_le_tsum P fun n _ ↦ by positivity) (by norm_num)
    exact heuler.trans <| (Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg0 _) hfactor_le).trans <|
        (Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.mpr hsum_exp)
  refine ⟨f_cm, h, hfcm_cm, hfcm_bdd, hfcm_prime, hconv, fun N ↦ ?_, fun D N hD ↦ ?_⟩
  · refine (Finset.sum_le_sum fun d hd ↦ ?_).trans (hrpow N)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hd).1
    refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
    exact (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  · have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hsub : Finset.Ioc D N ⊆ Finset.Icc 1 N := fun d hd ↦ by
      have hd' := Finset.mem_Ioc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, hd'.2⟩
    calc ∑ d ∈ Finset.Ioc D N, ‖h d‖ / (d : ℝ)
        ≤ ∑ d ∈ Finset.Ioc D N, (D : ℝ) ^ (-(1 / 4 : ℝ)) * (‖h d‖ / (d : ℝ) ^ (3 / 4 : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_gt : (D : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Finset.mem_Ioc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := hD_pos.trans hd_gt
          rw [Real.rpow_neg hD_pos.le, mul_div_assoc', inv_mul_eq_div, div_div]
          refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
          calc (D : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ)
              ≤ (d : ℝ) ^ (1 / 4 : ℝ) * (d : ℝ) ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hD_pos.le hd_gt.le (by norm_num)) (Real.rpow_nonneg hd_pos.le _)
            _ = (d : ℝ) := by rw [← Real.rpow_add hd_pos]; norm_num
      _ = (D : ℝ) ^ (-(1 / 4 : ℝ)) * ∑ d ∈ Finset.Ioc D N, ‖h d‖ / (d : ℝ) ^ (3 / 4 : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ factorTailConst * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ ↦ by positivity).trans (hrpow N)) (by positivity)

/-- **Powerful-number convolution factorization with tail decay**: every `1`-bounded multiplicative
arithmetic function `f` factors as `h * f_cm = f` where `f_cm` is `1`-bounded completely
multiplicative agreeing with `f` on primes, and `h` satisfies both `∑_{1 ≤ d ≤ N} ‖h d‖ / d ≤ C_h`
and the $D^{-1/4}$ tail bound `∑_{D < d ≤ N} ‖h d‖ / d ≤ C_h * D^{-1/4}`. -/
theorem exists_completelyMultiplicative_factorization_tail {f : ArithmeticFunction ℂ}
    (hf_mult : f.IsMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (f_cm h : ArithmeticFunction ℂ) (C_h : ℝ),
      0 < C_h ∧
      f_cm.IsCompletelyMultiplicative ∧
      (∀ n, ‖f_cm n‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → f_cm p = f p) ∧
      h * f_cm = f ∧
      (∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖h d‖ / (d : ℝ) ≤ C_h) ∧
      (∀ D N : ℕ, 1 ≤ D →
        ∑ d ∈ Finset.Ioc D N, ‖h d‖ / (d : ℝ) ≤ C_h * (D : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨f_cm, h, h1, h2, h3, h4, h5, h6⟩ :=
    exists_completelyMultiplicative_factorization_abs hf_mult hf
  exact ⟨f_cm, h, factorTailConst, factorTailConst_pos, h1, h2, h3, h4, h5, h6⟩

/-! ### 2. Pretentious distance scale-shift bound -/

/-- **Pretentious distance scale-shift bound**: for `1`-bounded `f, g : ℕ → ℂ` and `2 ≤ Y ≤ X`,
`distanceSq f g X ≤ distanceSq f g Y + 2 * (log (log X / log Y) + 45)`. -/
theorem distanceSq_le_add_of_le {f g : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ n, ‖g n‖ ≤ 1)
    {Y X : ℝ} (hY : 2 ≤ Y) (hYX : Y ≤ X) :
    Pretentious.distanceSq f g X ≤
      Pretentious.distanceSq f g Y + 2 * (Real.log (Real.log X / Real.log Y) + 45) := by
  have hsplit : Pretentious.distanceSq f g X =
      Pretentious.distanceSq f g Y + Pretentious.distanceSqOn f g Y X := by
    rw [Pretentious.distanceSq_def, Pretentious.distanceSq_def, Pretentious.distanceSqOn_def,
      Pretentious.distanceSqOn_def, Pretentious.distanceSqOn_def,
      ← Pretentious.primesInRange_union_primesInRange (by linarith : (0 : ℝ) ≤ Y) hYX,
      Finset.sum_union (Pretentious.disjoint_primesInRange 0 Y X)]
  have htail : Pretentious.distanceSqOn f g Y X ≤
      2 * ∑ p ∈ Pretentious.primesInRange Y X, (1 : ℝ) / (p : ℝ) := by
    rw [Pretentious.distanceSqOn_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Pretentious.mem_primesInRange.mp hp).1.pos
    have hre : -(1 : ℝ) ≤ (f p * starRingEnd ℂ (g p)).re := by
      have h1 : |(f p * starRingEnd ℂ (g p)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, Complex.norm_conj]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (hg p))
      linarith [(abs_le.mp h1).1]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) hp_pos.le
  have hmm := Pretentious.abs_sum_inv_primesInRange_sub_log_log_le hY hYX
  have hlogY_gt : (2 / 3 : ℝ) < Real.log Y :=
    (show (2 / 3 : ℝ) < Real.log 2 by linarith [Real.log_two_gt_d9]).trans_le
      (Real.log_le_log zero_lt_two hY)
  have hlogX_pos : 0 < Real.log X :=
    (by linarith : (0 : ℝ) < 2 / 3).trans (hlogY_gt.trans_le (Real.log_le_log (by linarith) hYX))
  have h30 : 30 / Real.log Y ≤ 45 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hsum_le : ∑ p ∈ Pretentious.primesInRange Y X, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log X / Real.log Y) + 45 := by
    rw [Real.log_div hlogX_pos.ne' (by linarith)]; linarith [(abs_le.mp hmm).2]
  linarith

/-! ### 3. Large-interval Halász bound -/

/-- **Large-interval Halász bound**: for every `ε > 0` and `Δ ∈ (0, 1/2]`, if a `1`-bounded
completely multiplicative `f` has `distance f (archTwist t) X ≥ B` for all `|t| ≤ B * X`, then
`‖shortIntervalAvg f x (Δ * x)‖ ≤ ε` uniformly for `x ∈ [X, 2X]`. -/
theorem exists_norm_shortIntervalAvg_le_of_distance_ge :
    ∀ (ε Δ : ℝ), 0 < ε → 0 < Δ → Δ ≤ 1 / 2 →
      ∃ (B X₀ : ℝ), 1 ≤ B ∧ 10 ≤ X₀ ∧
        ∀ (f : ArithmeticFunction ℂ), f.IsCompletelyMultiplicative → (∀ n, ‖f n‖ ≤ 1) →
        ∀ (X : ℝ), X₀ ≤ X →
          (∀ t : ℝ, |t| ≤ B * X → B ≤ Pretentious.distance f (Pretentious.archTwist t) X) →
          ∀ x ∈ Set.Icc X (2 * X), ‖Pretentious.shortIntervalAvg f x (Δ * x)‖ ≤ ε := by
  obtain ⟨C, hC, hHMT⟩ := Pretentious.exists_halasz_montgomery_tenenbaum
  intro ε Δ hε hΔ0 hΔ
  set δ₀ : ℝ := Δ * ε / (9 * C); have hδ₀ : 0 < δ₀ := by positivity
  set T : ℝ := max 1 (1 / δ₀); have hT1 : 1 ≤ T := le_max_left _ _
  set B : ℝ := max (max 1 T) (4 / δ₀)
  have hB1 : 1 ≤ B := (le_max_left 1 T).trans (le_max_left (max 1 T) (4 / δ₀))
  set X₀ : ℝ := max 10 (Real.exp ((2 / δ₀) ^ 2))
  refine ⟨B, X₀, hB1, le_max_left _ _, fun f hf_cm hf X hX hdist x hx ↦ ?_⟩
  have hX10 : 10 ≤ X := (le_max_left 10 _).trans hX
  have hx_pos : 0 < x := by linarith [hx.1]
  have hpoint : ∀ y : ℝ, X ≤ y → ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y ≤ Δ * ε / 3 := by
    intro y hy
    obtain ⟨t₀, ht₀, _, hbd⟩ := hHMT hf_cm hf (by linarith : 3 ≤ y) hT1
    set M : ℝ := Pretentious.distanceSq f (Pretentious.archTwist t₀) y
    have ht₀_abs : |t₀| ≤ B * X := by
      have h1 : |t₀| ≤ T := abs_le.mpr ht₀
      have hTB : T ≤ B := (le_max_right 1 T).trans (le_max_left _ _); nlinarith
    have harch_bd : ∀ n : ℕ, ‖Pretentious.archTwist t₀ n‖ ≤ 1 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rw [Pretentious.norm_archTwist_of_ne_zero t₀ hn0]
    have hM_ge : B ^ 2 ≤ M := by
      have hsq : B ^ 2 ≤ Pretentious.distanceSq f (Pretentious.archTwist t₀) X := by
        rw [Pretentious.distanceSq_def,
          ← Pretentious.sq_distanceOn (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p)]
        exact pow_le_pow_left₀ (by linarith) (hdist t₀ ht₀_abs) 2
      exact hsq.trans (Pretentious.distanceSqOn_mono le_rfl hy
        (fun p _ ↦ hf p) (fun p _ ↦ harch_bd p))
    have hM_ge_B : B ≤ M := by nlinarith
    have hM_pos : 0 < M := by linarith
    have hterm1 : (1 + M) * Real.exp (-M) ≤ δ₀ := by
      have hprod : (1 + M) * (M / 2) ≤ 2 * Real.exp M := by
        have h1 : 1 + M ≤ 2 * Real.exp (M / 2) := by linarith [Real.add_one_le_exp (M / 2)]
        have h2 : M / 2 ≤ Real.exp (M / 2) := by linarith [Real.add_one_le_exp (M / 2)]
        have h := mul_le_mul h1 h2 (by positivity) (by positivity)
        rwa [show 2 * Real.exp (M / 2) * Real.exp (M / 2) = 2 * Real.exp M by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring] at h
      have hdiv : (1 + M) * Real.exp (-M) ≤ 4 / M := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos M) hM_pos]; linarith
      exact hdiv.trans ((div_le_iff₀ hM_pos).mpr (by
        have := (div_le_iff₀ hδ₀).mp ((le_max_right _ _).trans hM_ge_B); linarith))
    have hterm2 : 1 / T ≤ δ₀ := by
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ₀).mp (le_max_right 1 (1 / δ₀)); linarith
    have hterm3 : Real.log (Real.log y) / Real.log y ≤ δ₀ := by
      have hlogy_ge : (2 / δ₀) ^ 2 ≤ Real.log y := by
        rw [← Real.log_exp ((2 / δ₀) ^ 2)]
        exact Real.log_le_log (Real.exp_pos _) (((le_max_right 10 _).trans hX).trans hy)
      set u : ℝ := Real.log y
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hlogy_ge
      have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hsqrt_ge : 2 / δ₀ ≤ Real.sqrt u := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / δ₀)]; exact Real.sqrt_le_sqrt hlogy_ge
      have hlogu : Real.log u ≤ 2 * Real.sqrt u := by
        have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u :=
          (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
        rw [Real.log_sqrt hu_pos.le] at h1; linarith
      calc Real.log u / u
          ≤ (2 * Real.sqrt u) / u := div_le_div_of_nonneg_right hlogu hu_pos.le
        _ = (2 * Real.sqrt u) / (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu_pos.le]
        _ = 2 / Real.sqrt u := mul_div_mul_right 2 (Real.sqrt u) hsqrt_pos.ne'
        _ ≤ δ₀ := by
            rw [div_le_iff₀ hsqrt_pos]
            have := (div_le_iff₀ hδ₀).mp hsqrt_ge; linarith
    calc ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, f n‖ / y
        ≤ C * ((1 + M) * Real.exp (-M) + 1 / T + Real.log (Real.log y) / Real.log y) := hbd
      _ ≤ C * (δ₀ + δ₀ + δ₀) := by gcongr
      _ = Δ * ε / 3 := by dsimp only [δ₀]; field_simp [hC.ne']; ring
  have h1 := hpoint x hx.1
  have h2 := hpoint (x + Δ * x) (by nlinarith [hx.1])
  have hsub_eq : (Finset.Icc 1 ⌊x + Δ * x⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)) =
      Finset.Icc 1 ⌊x + Δ * x⌋₊ \ Finset.Icc 1 ⌊x⌋₊ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hgt⟩ ↦ ⟨⟨h1, h2⟩, fun ⟨_, hle⟩ ↦
        not_lt_of_ge hle ((Nat.floor_lt hx_pos.le).mpr hgt)⟩,
      fun ⟨⟨h1, h2⟩, hnot⟩ ↦ ⟨⟨h1, h2⟩, (Nat.floor_lt hx_pos.le).mp
        (by by_contra hle; exact hnot ⟨h1, Nat.le_of_not_lt hle⟩)⟩⟩
  have hsub_fin : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊x + Δ * x⌋₊ := fun n hn ↦ by
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans (Nat.floor_mono (by nlinarith))⟩
  rw [Pretentious.shortIntervalAvg_def, hsub_eq, Finset.sum_sdiff_eq_sub hsub_fin,
    norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have htri : ‖(∑ n ∈ Finset.Icc 1 ⌊x + Δ * x⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖ ≤
      (x + Δ * x) * (Δ * ε / 3) + x * (Δ * ε / 3) :=
    (norm_sub_le _ _).trans (add_le_add
      (((div_le_iff₀ (by positivity)).mp h2).trans_eq (mul_comm _ _))
      (((div_le_iff₀ hx_pos).mp h1).trans_eq (mul_comm _ _)))
  calc 1 / (Δ * x) * ‖(∑ n ∈ Finset.Icc 1 ⌊x + Δ * x⌋₊, f n) - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n‖
      ≤ 1 / (Δ * x) * ((x + Δ * x) * (Δ * ε / 3) + x * (Δ * ε / 3)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = (2 + Δ) / 3 * ε := by field_simp [hΔ0.ne', hx_pos.ne']; ring
    _ ≤ ε := by nlinarith

/-! ### 4. Measurability, integrability, and bridge from `shortIntervalVariance` -/

private lemma sum_Icc_filter_eq_sum_indicator {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    {a b H : ℝ} (ha : 0 ≤ a) (hH : 0 < H) {x : ℝ} (hx : x ∈ Set.Ioc a b) {N : ℕ}
    (hN : ⌊b + H⌋₊ ≤ N) :
    ∑ n ∈ (Finset.Icc 1 ⌊x + H⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ)), f n =
      ∑ n ∈ Finset.Icc 1 N, (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ f n) x := by
  classical
  simp_rw [Set.indicator_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hgt⟩
    have hn_le : (n : ℝ) ≤ x + H :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith [hx.1]))
    exact ⟨⟨h1, (h2.trans (Nat.floor_mono (by linarith [hx.2]))).trans hN⟩, by linarith, hgt⟩
  · rintro ⟨⟨h1, _⟩, hlo, hhi⟩
    exact ⟨⟨h1, (Nat.le_floor_iff (by linarith [hx.1])).mpr (by linarith)⟩, hhi⟩

private lemma shortIntervalAvg_eq_sum_indicator (f : ℕ → ℂ) {a b H : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    Pretentious.shortIntervalAvg f x H =
      (1 / (H : ℂ)) * ∑ n ∈ Finset.Icc 1 ⌊b + H⌋₊,
        (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ f n) x := by
  rw [Pretentious.shortIntervalAvg_def, sum_Icc_filter_eq_sum_indicator f ha hH hx le_rfl]

private lemma aestronglyMeasurable_shortIntervalAvg (f : ℕ → ℂ) {a b H : ℝ}
    (ha : 0 ≤ a) (hH : 0 < H) :
    AEStronglyMeasurable (fun x : ℝ ↦ Pretentious.shortIntervalAvg f x H)
      (volume.restrict (Set.Ioc a b)) := by
  have hg_meas : Measurable (fun x : ℝ ↦ (1 / (H : ℂ)) * ∑ n ∈ Finset.Icc 1 ⌊b + H⌋₊,
      (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ f n) x) :=
    measurable_const.mul (Finset.measurable_sum _ fun n _ ↦
      measurable_const.indicator measurableSet_Ico)
  exact hg_meas.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
      (shortIntervalAvg_eq_sum_indicator f ha hH hx).symm)

private lemma integrableOn_norm_shortIntervalAvg_sq {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {a b H : ℝ} (ha : 0 ≤ a) (hH : 0 < H) :
    IntegrableOn (fun x : ℝ ↦ ‖Pretentious.shortIntervalAvg f x H‖ ^ 2) (Set.Ioc a b) volume := by
  refine Integrable.mono' (g := fun _ : ℝ ↦ ((H + 1) / H) ^ 2)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ((aestronglyMeasurable_shortIntervalAvg f ha hH).norm.pow 2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (Pretentious.norm_shortIntervalAvg_le hf (ha.trans hx.1.le) hH) 2

private lemma integrableOn_norm_shortIntervalAvg {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {a b H : ℝ} (ha : 0 ≤ a) (hH : 0 < H) :
    IntegrableOn (fun x : ℝ ↦ ‖Pretentious.shortIntervalAvg f x H‖) (Set.Ioc a b) volume := by
  refine Integrable.mono' (g := fun _ : ℝ ↦ (H + 1) / H)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (aestronglyMeasurable_shortIntervalAvg f ha hH).norm
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact Pretentious.norm_shortIntervalAvg_le hf (ha.trans hx.1.le) hH

private lemma shortIntervalLogSum_eq_sum_indicator (f : ℕ → ℂ) {a b δ : ℝ}
    (ha : 0 < a) {x : ℝ} (hx : x ∈ Set.Ioc a b) :
    Pretentious.shortIntervalLogSum f x δ =
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * b⌋₊,
        (Set.Ico ((n : ℝ) / Real.exp δ) (n : ℝ)).indicator (fun _ ↦ f n / (n : ℂ)) x := by
  classical
  rw [Pretentious.shortIntervalLogSum_def]; simp_rw [Set.indicator_apply, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_Ico]
  have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
  have hx_pos : 0 < x := ha.trans hx.1
  constructor
  · rintro ⟨⟨h1, h2⟩, hgt⟩
    have hn_le : (n : ℝ) ≤ Real.exp δ * x :=
      (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
    exact ⟨⟨h1, h2.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hx.2 hexp_pos.le))⟩,
      (div_le_iff₀ hexp_pos).mpr (by linarith), hgt⟩
  · rintro ⟨⟨h1, _⟩, hlo, hhi⟩
    have hle : (n : ℝ) ≤ Real.exp δ * x := by have := (div_le_iff₀ hexp_pos).mp hlo; linarith
    exact ⟨⟨h1, (Nat.le_floor_iff (by positivity)).mpr hle⟩, hhi⟩

private lemma integrableOn_logDiff_sq {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {a b δ Δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hΔ : 0 < Δ) :
    IntegrableOn (fun x : ℝ ↦
        ‖(1 / (δ : ℂ)) * Pretentious.shortIntervalLogSum f x δ -
          (1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ‖ ^ 2)
      (Set.Ioc a b) volume := by
  have hmeas_log : ∀ {h : ℝ},
      AEStronglyMeasurable (fun x : ℝ ↦ Pretentious.shortIntervalLogSum f x h)
        (volume.restrict (Set.Ioc a b)) := fun {h} ↦
    (Finset.measurable_sum (Finset.Icc 1 ⌊Real.exp h * b⌋₊) fun n _ ↦
      measurable_const.indicator measurableSet_Ico).aestronglyMeasurable.congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
        (shortIntervalLogSum_eq_sum_indicator f ha hx).symm)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
      (1 / (δ : ℂ)) * Pretentious.shortIntervalLogSum f x δ -
        (1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ)
      (volume.restrict (Set.Ioc a b)) :=
    (aestronglyMeasurable_const.mul (hmeas_log (h := δ))).sub
      (aestronglyMeasurable_const.mul (hmeas_log (h := Δ)))
  set B : ℝ := (1 / δ) * (Real.exp δ * b / a) + (1 / Δ) * (Real.exp Δ * b / a)
  refine Integrable.mono' (g := fun _ : ℝ ↦ B ^ 2)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hmeas.norm.pow 2) ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
  have hx_pos : 0 < x := ha.trans hx.1
  have hb_pos : 0 < b := hx_pos.trans_le hx.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hlog_bd : ∀ {h : ℝ}, 0 < h →
      ‖Pretentious.shortIntervalLogSum f x h‖ ≤ Real.exp h * b / a := fun {h} hh ↦ by
    refine (Pretentious.norm_shortIntervalLogSum_le hf hx_pos hh.le).trans ?_
    have hfl : (⌊Real.exp h * x⌋₊ : ℝ) ≤ Real.exp h * b :=
      (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos h).le)
    have hfl0 : (0 : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
    exact div_le_div₀ (by positivity) (by linarith) ha hx.1.le
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_le_mul_of_nonneg_left (hlog_bd hδ) (by positivity)
  · rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    exact mul_le_mul_of_nonneg_left (hlog_bd hΔ) (by positivity)

private lemma norm_shortIntervalAvg_sub_shortIntervalAvg_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {x h₁ h₂ : ℝ} (hx : 0 ≤ x) (hh₁ : 1 ≤ h₁) (hh₁₂ : h₁ ≤ h₂) :
    ‖Pretentious.shortIntervalAvg f x h₁ - Pretentious.shortIntervalAvg f x h₂‖ ≤
      3 * (h₂ - h₁) / h₁ + 1 / h₁ := by
  have hh₁_pos : 0 < h₁ := by linarith
  have hh₂_pos : 0 < h₂ := by linarith
  set S₁ := (Finset.Icc 1 ⌊x + h₁⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
  set S₂ := (Finset.Icc 1 ⌊x + h₂⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
  have hS_sub : S₁ ⊆ S₂ := fun n hn ↦ by
    have hn' := Finset.mem_filter.mp hn; have h1 := Finset.mem_Icc.mp hn'.1
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨h1.1, h1.2.trans (Nat.floor_mono (by linarith))⟩, hn'.2⟩
  have hrew : Pretentious.shortIntervalAvg f x h₁ - Pretentious.shortIntervalAvg f x h₂ =
      ((1 / (h₁ : ℂ)) - (1 / (h₂ : ℂ))) * (∑ n ∈ S₁, f n) -
        (1 / (h₂ : ℂ)) * (∑ n ∈ S₂ \ S₁, f n) := by
    rw [Pretentious.shortIntervalAvg_def, Pretentious.shortIntervalAvg_def,
      (Finset.sum_sdiff hS_sub).symm.trans (add_comm _ _)]; ring
  have hcard1 : (S₁.card : ℝ) ≤ h₁ + 1 := by
    have hsub : S₁ ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + h₁⌋₊ := fun n hn ↦ by
      have hn' := Finset.mem_filter.mp hn
      exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hx).mpr hn'.2, (Finset.mem_Icc.mp hn'.1).2⟩
    have h1 : (S₁.card : ℝ) ≤ ((Finset.Ioc ⌊x⌋₊ ⌊x + h₁⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))] at h1
    linarith [Nat.floor_le (by linarith : 0 ≤ x + h₁), Nat.lt_floor_add_one x]
  have hcard_diff : ((S₂ \ S₁).card : ℝ) ≤ h₂ - h₁ + 1 := by
    have hsub : S₂ \ S₁ ⊆ Finset.Ioc ⌊x + h₁⌋₊ ⌊x + h₂⌋₊ := fun n hn ↦ by
      have hn' := Finset.mem_sdiff.mp hn; have h2 := Finset.mem_filter.mp hn'.1
      refine Finset.mem_Ioc.mpr ⟨?_, (Finset.mem_Icc.mp h2.1).2⟩
      by_contra hle; push Not at hle
      exact hn'.2
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2.1).1, hle⟩, h2.2⟩)
    have h1 : ((S₂ \ S₁).card : ℝ) ≤ ((Finset.Ioc ⌊x + h₁⌋₊ ⌊x + h₂⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))] at h1
    linarith [Nat.floor_le (by linarith : 0 ≤ x + h₂), Nat.lt_floor_add_one (x + h₁)]
  have hsum_bd : ∀ T : Finset ℕ, ‖∑ n ∈ T, f n‖ ≤ (T.card : ℝ) := fun T ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hf n).trans_eq (by simp))
  rw [hrew]
  have hdiff_nn : 0 ≤ 1 / h₁ - 1 / h₂ := sub_nonneg.mpr (one_div_le_one_div_of_le hh₁_pos hh₁₂)
  have h1 : ‖((1 / (h₁ : ℂ)) - (1 / (h₂ : ℂ))) * ∑ n ∈ S₁, f n‖ ≤
      (h₂ - h₁) / (h₁ * h₂) * (h₁ + 1) := by
    rw [norm_mul, show (1 / (h₁ : ℂ)) - (1 / (h₂ : ℂ)) = ((1 / h₁ - 1 / h₂ : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hdiff_nn,
      show 1 / h₁ - 1 / h₂ = (h₂ - h₁) / (h₁ * h₂) by field_simp [hh₁_pos.ne', hh₂_pos.ne']]
    exact mul_le_mul_of_nonneg_left ((hsum_bd S₁).trans hcard1) (by positivity)
  have h2 : ‖(1 / (h₂ : ℂ)) * ∑ n ∈ S₂ \ S₁, f n‖ ≤ (1 / h₂) * (h₂ - h₁ + 1) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hh₂_pos.le]
    exact mul_le_mul_of_nonneg_left ((hsum_bd (S₂ \ S₁)).trans hcard_diff) (by positivity)
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hcomb : (h₂ - h₁) / (h₁ * h₂) * (h₁ + 1) + (1 / h₂) * (h₂ - h₁ + 1) =
      ((h₂ - h₁) * (2 * h₁ + 1) + h₁) / (h₁ * h₂) := by
    field_simp [hh₁_pos.ne', hh₂_pos.ne']; ring
  rw [hcomb, show 3 * (h₂ - h₁) / h₁ + 1 / h₁ = (3 * (h₂ - h₁) + 1) / h₁ by ring,
    div_le_div_iff₀ (mul_pos hh₁_pos hh₂_pos) hh₁_pos]
  have hnonneg : 0 ≤ (3 * h₁ * h₂ - 2 * h₁ ^ 2) * (h₂ - h₁) :=
    mul_nonneg (by nlinarith) (sub_nonneg.mpr hh₁₂)
  linarith

private lemma exp_sub_one_le_add_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ u + u ^ 2 := by
  have h := Real.exp_bound' hu0 hu1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, div_one, zero_add] at h
  nlinarith [sq_nonneg u]

private lemma variance_pointwise_sq_bound {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {X H Δ η₂ Yk x : ℝ} {K_s : ℕ}
    (hX : 10 ≤ X) (hH : 2 ≤ H) (hHX : 4 * H ≤ X)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (hK_s : 1 ≤ K_s) (hHΔ : H / X ≤ Δ)
    (hYk_ge : X ≤ Yk) (hx_lo : Yk < x) (hx_hi : x ≤ Yk + X / (K_s : ℝ))
    (hlong_x : ‖Pretentious.shortIntervalAvg f x (Δ * x)‖ ≤ η₂) :
    ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤
      2 * ‖(1 / ((H / Yk : ℝ) : ℂ)) * Pretentious.shortIntervalLogSum f x (H / Yk) -
        (1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ‖ ^ 2 +
      2 * (3 * (1 / (K_s : ℝ)) + 2 * (1 / H) + 24 * (H / X) + 12 * Δ + η₂) ^ 2 := by
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hK_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hK_s
  have hYk_pos : 0 < Yk := by linarith
  have hx_X : X ≤ x := hYk_ge.trans hx_lo.le
  have hx_pos : 0 < x := by linarith
  set δk : ℝ := H / Yk
  have hδk_pos : 0 < δk := div_pos hH_pos hYk_pos
  have hδk_le : δk ≤ H / X := div_le_div_of_nonneg_left hH_pos.le hX_pos hYk_ge
  have hδk_le14 : δk ≤ 1 / 4 := hδk_le.trans (by rw [div_le_iff₀ hX_pos]; linarith)
  set hk_x : ℝ := (Real.exp δk - 1) * x
  set hΔ_x : ℝ := (Real.exp Δ - 1) * x
  have hexp_δk_ge : δk ≤ Real.exp δk - 1 := by linarith [Real.add_one_le_exp δk]
  have hexp_δk_le : Real.exp δk - 1 ≤ δk + δk ^ 2 := exp_sub_one_le_add_sq hδk_pos.le (by linarith)
  have hexp_Δ_ge : Δ ≤ Real.exp Δ - 1 := by linarith [Real.add_one_le_exp Δ]
  have hexp_Δ_le : Real.exp Δ - 1 ≤ Δ + Δ ^ 2 := exp_sub_one_le_add_sq hΔ0.le (by linarith)
  have hH_le_hk : H ≤ hk_x := by
    calc H = δk * Yk := (div_mul_cancel₀ H hYk_pos.ne').symm
      _ ≤ (Real.exp δk - 1) * x := mul_le_mul hexp_δk_ge hx_lo.le hYk_pos.le (by linarith)
  have hhk_diff : hk_x - H ≤ H * (1 / (K_s : ℝ) + 2 * (H / X)) := by
    have h1 : hk_x ≤ (δk + δk ^ 2) * (Yk + X / (K_s : ℝ)) :=
      mul_le_mul hexp_δk_le hx_hi hx_pos.le (by positivity)
    have h2 : δk * Yk = H := div_mul_cancel₀ H hYk_pos.ne'
    have h3 : δk * (X / (K_s : ℝ)) ≤ H * (1 / (K_s : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hδk_le (by positivity : 0 ≤ X / (K_s : ℝ))
      rwa [show (H / X) * (X / (K_s : ℝ)) = H * (1 / (K_s : ℝ)) by
        field_simp [hX_pos.ne', hK_pos.ne']] at this
    have h4 : δk ^ 2 * Yk ≤ H * (H / X) := by
      rw [sq, mul_assoc, h2, mul_comm]; exact mul_le_mul_of_nonneg_left hδk_le hH_pos.le
    have h5 : δk ^ 2 * (X / (K_s : ℝ)) ≤ H * (H / X) :=
      (mul_le_mul_of_nonneg_left
        ((div_le_self hX_pos.le (Nat.one_le_cast.mpr hK_s)).trans hYk_ge) (sq_nonneg δk)).trans h4
    linarith [show (δk + δk ^ 2) * (Yk + X / (K_s : ℝ)) =
      δk * Yk + δk * (X / (K_s : ℝ)) + δk ^ 2 * Yk + δk ^ 2 * (X / (K_s : ℝ)) by ring]
  have hhk_le : hk_x ≤ 4 * H := by
    have hK1 : 1 / (K_s : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hK_s) hK_pos.le
    have hHX4 : H / X ≤ 1 / 4 := (div_le_iff₀ hX_pos).mpr (by linarith)
    nlinarith
  have hb1 : ‖Pretentious.shortIntervalAvg f x H - Pretentious.shortIntervalAvg f x hk_x‖ ≤
      3 * (1 / (K_s : ℝ)) + 6 * (H / X) + 1 / H := by
    refine (norm_shortIntervalAvg_sub_shortIntervalAvg_le hf hx_pos.le (by linarith)
      hH_le_hk).trans ?_
    have hdiv : 3 * (hk_x - H) / H ≤ 3 * (1 / (K_s : ℝ) + 2 * (H / X)) := by
      rw [div_le_iff₀ hH_pos]; linarith
    linarith
  have hb2 : ‖Pretentious.shortIntervalAvg f x hk_x -
        (1 / (δk : ℂ)) * Pretentious.shortIntervalLogSum f x δk‖ ≤ 18 * (H / X) := by
    have hlog_eq : Real.log (1 + hk_x / x) = δk := by
      rw [show 1 + hk_x / x = Real.exp δk by dsimp only [hk_x]; field_simp [hx_pos.ne']; ring,
        Real.log_exp]
    have h := Pretentious.norm_shortIntervalAvg_sub_shortIntervalLogSum_le hf (h := hk_x)
      hx_pos (by linarith)
    rw [hlog_eq] at h
    refine h.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hx_pos)]
    have hprod : (hk_x + 1) * (2 * x + hk_x) ≤ (5 * H) * (3 * x) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h3 : 15 * H * x ≤ 18 * (H / X) * x ^ 2 := by
      rw [show 18 * (H / X) * x ^ 2 = (18 * H * x) * (x / X) by field_simp [hX_pos.ne']]
      nlinarith [(one_le_div hX_pos).mpr hx_X, mul_pos hH_pos hx_pos]
    linarith
  have hΔx_ge : H ≤ Δ * x := by
    have := mul_le_mul_of_nonneg_right hHΔ hx_pos.le
    have hHx : H ≤ H / X * x := by rw [div_mul_eq_mul_div, le_div_iff₀ hX_pos]; nlinarith
    linarith
  have hΔx_le_hΔ : Δ * x ≤ hΔ_x := mul_le_mul_of_nonneg_right hexp_Δ_ge hx_pos.le
  have hb3 : ‖(1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ -
        Pretentious.shortIntervalAvg f x hΔ_x‖ ≤ 9 * Δ := by
    rw [norm_sub_rev]
    have hlog_eq : Real.log (1 + hΔ_x / x) = Δ := by
      rw [show 1 + hΔ_x / x = Real.exp Δ by dsimp only [hΔ_x]; field_simp [hx_pos.ne']; ring,
        Real.log_exp]
    have h := Pretentious.norm_shortIntervalAvg_sub_shortIntervalLogSum_le hf (h := hΔ_x)
      hx_pos (by linarith)
    rw [hlog_eq] at h
    refine h.trans ?_
    rw [div_le_iff₀ (sq_pos_of_pos hx_pos)]
    have hΔx_le : hΔ_x ≤ 2 * Δ * x :=
      (mul_le_mul_of_nonneg_right (by nlinarith : Real.exp Δ - 1 ≤ 2 * Δ) hx_pos.le).trans_eq
        (by ring)
    have hprod : (hΔ_x + 1) * (2 * x + hΔ_x) ≤ (3 * Δ * x) * (3 * x) :=
      mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)
    linarith
  have hb4 : ‖Pretentious.shortIntervalAvg f x hΔ_x -
        Pretentious.shortIntervalAvg f x (Δ * x)‖ ≤ 3 * Δ + 1 / H := by
    rw [norm_sub_rev]
    refine (norm_shortIntervalAvg_sub_shortIntervalAvg_le hf hx_pos.le (by linarith)
      hΔx_le_hΔ).trans ?_
    have hdiff : hΔ_x - Δ * x ≤ Δ ^ 2 * x := by
      have := mul_le_mul_of_nonneg_right hexp_Δ_le hx_pos.le; linarith
    have h1 : 3 * (hΔ_x - Δ * x) / (Δ * x) ≤ 3 * Δ := by
      rw [div_le_iff₀ (mul_pos hΔ0 hx_pos)]; linarith
    have h2 : 1 / (Δ * x) ≤ 1 / H := one_div_le_one_div_of_le hH_pos hΔx_ge
    linarith
  set V : ℂ := (1 / (δk : ℂ)) * Pretentious.shortIntervalLogSum f x δk -
    (1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ
  set E_det : ℝ := 3 * (1 / (K_s : ℝ)) + 2 * (1 / H) + 24 * (H / X) + 12 * Δ + η₂
  have hdecomp : Pretentious.shortIntervalAvg f x H =
      (Pretentious.shortIntervalAvg f x H - Pretentious.shortIntervalAvg f x hk_x) +
      (Pretentious.shortIntervalAvg f x hk_x -
        (1 / (δk : ℂ)) * Pretentious.shortIntervalLogSum f x δk) + V +
      ((1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ -
        Pretentious.shortIntervalAvg f x hΔ_x) +
      (Pretentious.shortIntervalAvg f x hΔ_x - Pretentious.shortIntervalAvg f x (Δ * x)) +
      Pretentious.shortIntervalAvg f x (Δ * x) := by dsimp only [V]; ring
  have htri : ‖Pretentious.shortIntervalAvg f x H‖ ≤ ‖V‖ + E_det := by
    rw [hdecomp]
    refine (norm_add_le _ _).trans <| (add_le_add ((norm_add_le _ _).trans <| add_le_add
      ((norm_add_le _ _).trans <| add_le_add ((norm_add_le _ _).trans <|
        add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl) le_rfl).trans ?_
    dsimp only [E_det]; linarith
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  linarith [sq_nonneg (‖V‖ - E_det)]

/-- **Bridge from `shortIntervalVariance` to fixed-length `L²` integral average**: for `1`-bounded
`f`, splitting `(X, 2X]` into `K_s` subintervals and comparing `shortIntervalAvg f x H` against
`shortIntervalAvg f x (Δ * x)` via `shortIntervalVariance` yields an explicit fixed-length `L²`
bound. -/
theorem integral_shortIntervalAvg_sq_le_of_variance
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {X H Δ η₁ η₂ : ℝ} (K_s : ℕ)
    (hX : 10 ≤ X) (hH : 2 ≤ H) (hHX : 4 * H ≤ X)
    (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 1 / 2) (hK_s : 1 ≤ K_s)
    (hHΔ : H / X ≤ Δ)
    (hvar : ∀ k ∈ Finset.range K_s,
      Pretentious.shortIntervalVariance f X (H / (X + (k : ℝ) * X / (K_s : ℝ))) Δ ≤ η₁)
    (hlong : ∀ x ∈ Set.Icc X (2 * X), ‖Pretentious.shortIntervalAvg f x (Δ * x)‖ ≤ η₂) :
    (1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤
      6000 * ((1 / (K_s : ℝ)) ^ 2 + (1 / H) ^ 2 + (H / X) ^ 2 +
        Δ ^ 2 + (K_s : ℝ) * η₁ + η₂ ^ 2) := by
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  have hK_pos : (0 : ℝ) < (K_s : ℝ) := Nat.cast_pos.mpr hK_s
  set a : ℕ → ℝ := fun k ↦ X + (k : ℝ) * X / (K_s : ℝ)
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    dsimp only [a]; rw [Nat.cast_succ, add_mul, one_mul, add_div]
    linarith [show 0 ≤ X / (K_s : ℝ) by positivity]
  have ha0 : a 0 = X := by simp [a]
  have haK : a K_s = 2 * X := by dsimp only [a]; field_simp [hK_pos.ne']; ring
  have hint_all := integrableOn_norm_shortIntervalAvg_sq hf (a := X) (b := 2 * X) hX_pos.le hH_pos
  have hpart : ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 =
      ∑ k ∈ Finset.range K_s,
        ∫ x in Set.Ioc (a k) (a (k + 1)), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X), ← haK, ← ha0,
      ← intervalIntegral.sum_integral_adjacent_intervals (f := fun x ↦
        ‖Pretentious.shortIntervalAvg f x H‖ ^ 2) (a := a) (n := K_s)]
    · refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_of_le (ha_mono k)
    · intro k hk
      have hak_ge : X ≤ a k := by
        dsimp only [a]; linarith [show 0 ≤ (k : ℝ) * X / (K_s : ℝ) by positivity]
      have hak1_le : a (k + 1) ≤ 2 * X := by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K_s : ℝ) := Nat.cast_le.mpr hk
        have hle : ((k + 1 : ℕ) : ℝ) * X / (K_s : ℝ) ≤ X := by rw [div_le_iff₀ hK_pos]; nlinarith
        dsimp only [a]; linarith
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (ha_mono k)).mpr
        (hint_all.mono_set (Set.Ioc_subset_Ioc hak_ge hak1_le))
  set E_det : ℝ := 3 * (1 / (K_s : ℝ)) + 2 * (1 / H) + 24 * (H / X) + 12 * Δ + η₂
  have hE_det_sq : E_det ^ 2 ≤
      5 * (9 * (1 / (K_s : ℝ)) ^ 2 + 4 * (1 / H) ^ 2 + 576 * (H / X) ^ 2 +
        144 * Δ ^ 2 + η₂ ^ 2) := by
    dsimp only [E_det]
    linarith [sq_nonneg (3 * (1 / (K_s : ℝ)) - 2 * (1 / H)),
      sq_nonneg (3 * (1 / (K_s : ℝ)) - 24 * (H / X)),
      sq_nonneg (3 * (1 / (K_s : ℝ)) - 12 * Δ), sq_nonneg (3 * (1 / (K_s : ℝ)) - η₂),
      sq_nonneg (2 * (1 / H) - 24 * (H / X)), sq_nonneg (2 * (1 / H) - 12 * Δ),
      sq_nonneg (2 * (1 / H) - η₂), sq_nonneg (24 * (H / X) - 12 * Δ),
      sq_nonneg (24 * (H / X) - η₂), sq_nonneg (12 * Δ - η₂)]
  have hpiece : ∀ k ∈ Finset.range K_s,
      ∫ x in Set.Ioc (a k) (a (k + 1)), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤
        4 * X * η₁ + (X / (K_s : ℝ)) * (2 * E_det ^ 2) := by
    intro k hk
    set Yk : ℝ := a k; set δk : ℝ := H / Yk
    set W : ℝ → ℝ := fun x ↦ ‖(1 / (δk : ℂ)) * Pretentious.shortIntervalLogSum f x δk -
      (1 / (Δ : ℂ)) * Pretentious.shortIntervalLogSum f x Δ‖ ^ 2
    have hYk_ge : X ≤ Yk := by
      dsimp only [Yk, a]; linarith [show 0 ≤ (k : ℝ) * X / (K_s : ℝ) by positivity]
    have hak1_le : a (k + 1) ≤ 2 * X := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (K_s : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk)
      have hle : ((k + 1 : ℕ) : ℝ) * X / (K_s : ℝ) ≤ X := by rw [div_le_iff₀ hK_pos]; nlinarith
      dsimp only [a]; linarith
    have hδk_pos : 0 < δk := div_pos hH_pos (by linarith)
    have hpt : ∀ x ∈ Set.Ioc Yk (a (k + 1)),
        ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤ 2 * W x + 2 * E_det ^ 2 := by
      intro x hx
      have hx_le_Yk : x ≤ Yk + X / (K_s : ℝ) := by
        have := hx.2; dsimp only [Yk, a] at this ⊢
        rw [Nat.cast_succ, add_mul, one_mul, add_div] at this; linarith
      exact variance_pointwise_sq_bound hf hX hH hHX hΔ0 hΔ hK_s hHΔ hYk_ge hx.1 hx_le_Yk
        (hlong x ⟨hYk_ge.trans hx.1.le, hx.2.trans hak1_le⟩)
    have hint_k := hint_all.mono_set (Set.Ioc_subset_Ioc hYk_ge hak1_le)
    have hint_V : IntegrableOn W (Set.Ioc X (2 * X)) volume :=
      integrableOn_logDiff_sq hf (a := X) (b := 2 * X) hX_pos hδk_pos hΔ0
    have hint_Vk : IntegrableOn (fun x ↦ 2 * W x) (Set.Ioc Yk (a (k + 1))) volume :=
      (hint_V.mono_set (Set.Ioc_subset_Ioc hYk_ge hak1_le)).const_mul 2
    have hV_int : ∫ x in Set.Ioc Yk (a (k + 1)), W x ≤ 2 * X * η₁ := by
      have hmono := setIntegral_mono_set hint_V (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc hYk_ge hak1_le))
      have hdiv_int : IntegrableOn (fun x : ℝ ↦ W x / x) (Set.Ioc X (2 * X)) volume := by
        refine Integrable.mono' (g := fun x : ℝ ↦ X⁻¹ * W x) (hint_V.const_mul _)
          (hint_V.1.mul measurable_id.inv.aestronglyMeasurable)
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hx.1])), div_eq_mul_inv,
          mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hX_pos hx.1.le) (sq_nonneg _)
      have h2X : ∫ x in Set.Ioc X (2 * X), W x ≤
          2 * X * Pretentious.shortIntervalVariance f X δk Δ := by
        rw [Pretentious.shortIntervalVariance_def, ← MeasureTheory.integral_const_mul]
        refine setIntegral_mono_on hint_V (hdiv_int.const_mul (2 * X)) measurableSet_Ioc
          fun x hx ↦ ?_
        rw [mul_div_assoc', le_div_iff₀ (by linarith [hx.1]), mul_comm _ x]
        exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
      exact hmono.trans (h2X.trans (mul_le_mul_of_nonneg_left (hvar k hk) (by positivity)))
    have hvol : volume.real (Set.Ioc Yk (a (k + 1))) = X / (K_s : ℝ) := by
      rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [ha_mono k])]
      dsimp only [Yk, a]; rw [Nat.cast_succ]; ring
    have hadd_int : IntegrableOn (fun x ↦ 2 * W x + 2 * E_det ^ 2)
        (Set.Ioc Yk (a (k + 1))) volume :=
      hint_Vk.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    calc ∫ x in Set.Ioc Yk (a (k + 1)), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2
        ≤ ∫ x in Set.Ioc Yk (a (k + 1)), (2 * W x + 2 * E_det ^ 2) :=
          setIntegral_mono_on hint_k hadd_int measurableSet_Ioc hpt
      _ = 2 * (∫ x in Set.Ioc Yk (a (k + 1)), W x) + (X / (K_s : ℝ)) * (2 * E_det ^ 2) := by
          rw [integral_add hint_Vk (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
            MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
      _ ≤ 4 * X * η₁ + (X / (K_s : ℝ)) * (2 * E_det ^ 2) := by linarith
  have hsum_bd : ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2 ≤
      4 * X * (K_s : ℝ) * η₁ + X * (2 * E_det ^ 2) := by
    rw [hpart]
    calc ∑ k ∈ Finset.range K_s,
          ∫ x in Set.Ioc (a k) (a (k + 1)), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2
        ≤ ∑ _k ∈ Finset.range K_s, (4 * X * η₁ + (X / (K_s : ℝ)) * (2 * E_det ^ 2)) :=
          Finset.sum_le_sum hpiece
      _ = 4 * X * (K_s : ℝ) * η₁ + X * (2 * E_det ^ 2) := by simp; field_simp [hK_pos.ne']
  have hη₁_nn : 0 ≤ η₁ :=
    (Pretentious.shortIntervalVariance_nonneg f hX_pos.le _ Δ).trans
      (hvar 0 (Finset.mem_range.mpr hK_s))
  calc (1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg f x H‖ ^ 2
      ≤ (1 / X) * (4 * X * (K_s : ℝ) * η₁ + X * (2 * E_det ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = 4 * ((K_s : ℝ) * η₁) + 2 * E_det ^ 2 := by field_simp [hX_pos.ne']
    _ ≤ 6000 * ((1 / (K_s : ℝ)) ^ 2 + (1 / H) ^ 2 + (H / X) ^ 2 +
          Δ ^ 2 + (K_s : ℝ) * η₁ + η₂ ^ 2) := by
        linarith [sq_nonneg (1 / (K_s : ℝ)), sq_nonneg (1 / H), sq_nonneg (H / X),
          sq_nonneg Δ, sq_nonneg η₂, mul_nonneg hK_pos.le hη₁_nn]

/-! ### 5. Transfer from completely multiplicative to general multiplicative functions -/

private lemma avg_integral_le_sqrt_avg_sq {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hφ_int : IntegrableOn φ (Set.Ioc a b) volume)
    (hφ_sq_int : IntegrableOn (fun x ↦ φ x ^ 2) (Set.Ioc a b) volume) :
    (1 / (b - a)) * ∫ x in Set.Ioc a b, φ x ≤
      Real.sqrt ((1 / (b - a)) * ∫ x in Set.Ioc a b, φ x ^ 2) := by
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  set c : ℝ := (1 / (b - a)) * ∫ x in Set.Ioc a b, φ x
  have hvol : volume.real (Set.Ioc a b) = b - a := by
    rw [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal hL_pos.le]
  have hquad_nn : 0 ≤ ∫ x in Set.Ioc a b, (φ x - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hsub_int : IntegrableOn (fun x : ℝ ↦ φ x ^ 2 - 2 * c * φ x) (Set.Ioc a b) volume :=
    hφ_sq_int.sub (hφ_int.const_mul (2 * c))
  have hexp : ∫ x in Set.Ioc a b, (φ x - c) ^ 2 =
      (∫ x in Set.Ioc a b, φ x ^ 2) - 2 * c * (∫ x in Set.Ioc a b, φ x) + c ^ 2 * (b - a) := by
    have h1 : (fun x : ℝ ↦ (φ x - c) ^ 2) = fun x ↦ (φ x ^ 2 - 2 * c * φ x) + c ^ 2 := by
      ext x; ring
    rw [h1, integral_add hsub_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      integral_sub hφ_sq_int (hφ_int.const_mul (2 * c)), MeasureTheory.integral_const_mul,
      setIntegral_const, smul_eq_mul, hvol, mul_comm (b - a)]
  have hcs : c ^ 2 ≤ (1 / (b - a)) * ∫ x in Set.Ioc a b, φ x ^ 2 := by
    have hI : ∫ x in Set.Ioc a b, φ x = (b - a) * c := by dsimp only [c]; field_simp [hL_pos.ne']
    rw [hexp, hI] at hquad_nn
    rw [one_div, le_inv_mul_iff₀ hL_pos]; nlinarith
  exact Real.le_sqrt_of_sq_le hcs

/-- **Universal transfer from completely multiplicative to general multiplicative functions**:
there exists an absolute constant `C > 0` such that if every completely multiplicative `g_cm`
agreeing with `g` on primes has small short-interval `L²` average at scales `(X/d, H/d)` for
`1 ≤ d ≤ D`, then `g` has small short-interval `L²` average at scale `(X, H)`. -/
theorem exists_integral_shortIntervalAvg_sq_le_of_completelyMultiplicative :
    ∃ C : ℝ, 0 < C ∧
      ∀ {g : ArithmeticFunction ℂ}, g.IsMultiplicative → (∀ n, ‖g n‖ ≤ 1) →
      ∀ {X H : ℝ} (D : ℕ), 4 * (D : ℝ) ≤ X → 2 * (D : ℝ) ≤ H → H ≤ X → 1 ≤ D →
      ∀ {η : ℝ}, 0 ≤ η →
      (∀ (g_cm : ArithmeticFunction ℂ), g_cm.IsCompletelyMultiplicative →
        (∀ n, ‖g_cm n‖ ≤ 1) → (∀ p : ℕ, p.Prime → g_cm p = g p) →
        ∀ d ∈ Finset.Icc 1 D,
          (1 / (X / (d : ℝ))) *
            ∫ y in Set.Ioc (X / (d : ℝ)) (2 * (X / (d : ℝ))),
              ‖Pretentious.shortIntervalAvg g_cm y (H / (d : ℝ))‖ ^ 2 ≤ η) →
      (1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤
        C * ((D : ℝ) ^ (-(1 / 4 : ℝ)) + Real.sqrt η) := by
  refine ⟨6 * factorTailConst, by linarith [factorTailConst_pos], ?_⟩
  intro g hg_mult hg_bd X H D hX hH hHX hD η hη hcm
  classical
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  obtain ⟨g_cm, h, hgcm_cm, hgcm_bd, hgcm_prime, hconv, hsum_h_abs, htail_h_abs⟩ :=
    exists_completelyMultiplicative_factorization_abs hg_mult hg_bd
  have hsq_le_two : ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤
      2 * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (integrableOn_norm_shortIntervalAvg_sq hg_bd hX_pos.le hH_pos)
      ((integrableOn_norm_shortIntervalAvg hg_bd hX_pos.le hH_pos).const_mul 2)
      measurableSet_Ioc fun x hx ↦ ?_
    have hbd2 : ‖Pretentious.shortIntervalAvg g x H‖ ≤ 2 :=
      (Pretentious.norm_shortIntervalAvg_le hg_bd (hX_pos.le.trans hx.1.le) hH_pos).trans
        (by rw [div_le_iff₀ hH_pos]; linarith [show (1 : ℝ) ≤ (D : ℝ) from Nat.one_le_cast.mpr hD])
    nlinarith [norm_nonneg (Pretentious.shortIntervalAvg g x H)]
  set Nmax : ℕ := ⌊3 * X⌋₊
  set tailWeight : ℕ → ℝ := fun n ↦ ∑ d ∈ n.divisors.filter (fun d ↦ D < d), ‖h d‖
  set Main : ℝ → ℝ := fun x ↦ ∑ d ∈ Finset.Icc 1 D,
    (‖h d‖ / (d : ℝ)) * ‖Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ))‖
  set Tail : ℝ → ℝ := fun x ↦ (1 / H) * ∑ n ∈ Finset.Icc 1 Nmax,
    (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ tailWeight n) x
  have hpt_decomp : ∀ x ∈ Set.Ioc X (2 * X),
      ‖Pretentious.shortIntervalAvg g x H‖ ≤ Main x + Tail x := by
    intro x hx
    set Sx := (Finset.Icc 1 ⌊x + H⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
    have hsplit_sum : ∑ n ∈ Sx, g n =
        (∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ D), h d * g_cm (n / d)) +
        (∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ D < d), h d * g_cm (n / d)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← hconv, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun d e ↦ h d * g_cm e),
        ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d ↦ d ≤ D)]
      congr 1; exact Finset.sum_congr (by ext d; simp [not_le]) fun _ _ ↦ rfl
    have hmain_eq : (1 / (H : ℂ)) *
        (∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ D), h d * g_cm (n / d)) =
        ∑ d ∈ Finset.Icc 1 D, (h d / (d : ℂ)) *
          Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ)) := by
      have hswap : ∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ D), h d * g_cm (n / d) =
          ∑ d ∈ Finset.Icc 1 D, h d *
            ∑ m ∈ (Finset.Icc 1 ⌊x / (d : ℝ) + H / (d : ℝ)⌋₊).filter
              (fun m : ℕ ↦ x / (d : ℝ) < (m : ℝ)), g_cm m := by
        have hstep1 : ∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ d ≤ D), h d * g_cm (n / d) =
            ∑ n ∈ Sx, ∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ d ∣ n), h d * g_cm (n / d) := by
          refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1; omega
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
          exact ⟨fun ⟨⟨hdvd, _⟩, hle⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0), hle⟩,
              hdvd⟩, fun ⟨⟨_, hle⟩, hdvd⟩ ↦ ⟨⟨hdvd, hn0⟩, hle⟩⟩
        have hstep2 : ∑ n ∈ Sx, ∑ d ∈ (Finset.Icc 1 D).filter (fun d ↦ d ∣ n),
              h d * g_cm (n / d) =
            ∑ d ∈ Finset.Icc 1 D, ∑ n ∈ Sx.filter (fun n ↦ d ∣ n), h d * g_cm (n / d) := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [hstep1, hstep2]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
        rw [Finset.mul_sum]
        have hx_pos : 0 < x := hX_pos.trans hx.1
        refine Finset.sum_bij (fun n _ ↦ n / d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro n hn
          have hn' := Finset.mem_filter.mp hn; have hns := Finset.mem_filter.mp hn'.1
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn'.2
          have hcast : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
              have := (Finset.mem_Icc.mp hns.1).1; rw [h0, mul_zero] at hmul; omega,
            (Nat.le_floor_iff (by positivity)).mpr ?_⟩,
            by rw [div_lt_iff₀ hd_rpos, mul_comm]; linarith [hns.2]⟩
          have hn_le : (n : ℝ) ≤ x + H :=
            (Nat.cast_le.mpr (Finset.mem_Icc.mp hns.1).2).trans (Nat.floor_le (by linarith))
          rw [← add_div, le_div_iff₀ hd_rpos, mul_comm]; linarith
        · intro n₁ hn₁ n₂ hn₂ heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
        · intro m hm
          have hm' := Finset.mem_filter.mp hm; have hmi := Finset.mem_Icc.mp hm'.1
          refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hmi.1, (Nat.le_floor_iff (by linarith)).mpr ?_⟩,
            by rw [Nat.cast_mul]; have := (div_lt_iff₀ hd_rpos).mp hm'.2; linarith⟩,
            dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd_pos⟩
          have hm_le : (m : ℝ) ≤ x / (d : ℝ) + H / (d : ℝ) :=
            (Nat.cast_le.mpr hmi.2).trans (Nat.floor_le (by positivity))
          rw [← add_div, le_div_iff₀ hd_rpos] at hm_le; rw [Nat.cast_mul]; linarith
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hd).1; omega)
      have hH_ne : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH_pos.ne'
      rw [Pretentious.shortIntervalAvg_def, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hd_ne, hH_ne]
    have htail_le : ‖(1 / (H : ℂ)) *
        ∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ D < d), h d * g_cm (n / d)‖ ≤ Tail x := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hH_pos.le]
      dsimp only [Tail]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ‖∑ n ∈ Sx, ∑ d ∈ n.divisors.filter (fun d ↦ D < d), h d * g_cm (n / d)‖ ≤
          ∑ n ∈ Sx, tailWeight n :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ by
            rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hgcm_bd _)))
      exact h1.trans_eq (sum_Icc_filter_eq_sum_indicator tailWeight hX_pos.le hH_pos hx
        (Nat.floor_mono (by linarith)))
    rw [Pretentious.shortIntervalAvg_def, hsplit_sum, mul_add, hmain_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ htail_le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [norm_mul, norm_div, Complex.norm_natCast]
  have hMain_int : ∀ d ∈ Finset.Icc 1 D,
      IntegrableOn (fun x : ℝ ↦ (‖h d‖ / (d : ℝ)) *
        ‖Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ))‖)
        (Set.Ioc X (2 * X)) volume := fun d hd ↦ by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦
        ‖Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ))‖)
        (volume.restrict (Set.Ioc X (2 * X))) := by
      have hg_meas : Measurable (fun x : ℝ ↦ ‖(1 / ((H / (d : ℝ) : ℝ) : ℂ)) *
          ∑ m ∈ Finset.Icc 1 ⌊2 * (X / (d : ℝ)) + H / (d : ℝ)⌋₊,
          (Set.Ico ((m : ℝ) - H / (d : ℝ)) (m : ℝ)).indicator (fun _ ↦ g_cm m) (x / (d : ℝ))‖) :=
        (measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
          (measurable_const.indicator measurableSet_Ico).comp (measurable_id.div_const _))).norm
      refine hg_meas.aestronglyMeasurable.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ ?_)
      dsimp only; congr 1
      exact (shortIntervalAvg_eq_sum_indicator g_cm (a := X / (d : ℝ)) (b := 2 * (X / (d : ℝ)))
        (H := H / (d : ℝ)) (by positivity) (by positivity)
        ⟨div_lt_div_of_pos_right hx.1 hd_pos,
          (div_le_div_of_nonneg_right hx.2 hd_pos.le).trans_eq (mul_div_assoc _ _ _)⟩).symm
    exact (Integrable.mono' (g := fun _ : ℝ ↦ (H / (d : ℝ) + 1) / (H / (d : ℝ)))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact Pretentious.norm_shortIntervalAvg_le hgcm_bd
          (div_nonneg (hX_pos.le.trans hx.1.le) hd_pos.le) (by positivity))).const_mul _
  have hTail_int : IntegrableOn Tail (Set.Ioc X (2 * X)) volume :=
    (integrable_finsetSum _ fun n _ ↦
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico).const_mul _
  have hint_Main_le : (1 / X) * ∫ x in Set.Ioc X (2 * X), Main x ≤
      factorTailConst * Real.sqrt η := by
    rw [integral_finsetSum _ hMain_int, Finset.mul_sum]
    calc ∑ d ∈ Finset.Icc 1 D, (1 / X) * ∫ x in Set.Ioc X (2 * X),
          (‖h d‖ / (d : ℝ)) * ‖Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ))‖
        ≤ ∑ d ∈ Finset.Icc 1 D, (‖h d‖ / (d : ℝ)) * Real.sqrt η := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [MeasureTheory.integral_const_mul, ← mul_assoc, mul_comm (1 / X), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hchg : (1 / X) * ∫ x in Set.Ioc X (2 * X),
              ‖Pretentious.shortIntervalAvg g_cm (x / (d : ℝ)) (H / (d : ℝ))‖ =
              (1 / (X / (d : ℝ))) * ∫ y in Set.Ioc (X / (d : ℝ)) (2 * (X / (d : ℝ))),
                ‖Pretentious.shortIntervalAvg g_cm y (H / (d : ℝ))‖ := by
            rw [← intervalIntegral.integral_of_le (by linarith : X ≤ 2 * X),
              intervalIntegral.integral_comp_div
                (f := fun y ↦ ‖Pretentious.shortIntervalAvg g_cm y (H / (d : ℝ))‖) hd_pos.ne',
              smul_eq_mul, show 2 * X / (d : ℝ) = 2 * (X / (d : ℝ)) by ring,
              intervalIntegral.integral_of_le (by linarith [div_pos hX_pos hd_pos])]
            field_simp [hX_pos.ne', hd_pos.ne']
          rw [hchg]
          have hcs := avg_integral_le_sqrt_avg_sq (a := X / (d : ℝ)) (b := 2 * (X / (d : ℝ)))
            (by linarith [div_pos hX_pos hd_pos])
            (integrableOn_norm_shortIntervalAvg hgcm_bd (H := H / (d : ℝ)) (by positivity)
              (by positivity))
            (integrableOn_norm_shortIntervalAvg_sq hgcm_bd (H := H / (d : ℝ)) (by positivity)
              (by positivity))
          rw [show 2 * (X / (d : ℝ)) - X / (d : ℝ) = X / (d : ℝ) by ring] at hcs
          exact hcs.trans (Real.sqrt_le_sqrt (hcm g_cm hgcm_cm hgcm_bd hgcm_prime d hd))
      _ = (∑ d ∈ Finset.Icc 1 D, ‖h d‖ / (d : ℝ)) * Real.sqrt η := (Finset.sum_mul _ _ _).symm
      _ ≤ factorTailConst * Real.sqrt η :=
          mul_le_mul_of_nonneg_right (hsum_h_abs D) (Real.sqrt_nonneg _)
  have hint_Tail_le : (1 / X) * ∫ x in Set.Ioc X (2 * X), Tail x ≤
      3 * factorTailConst * (D : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h1 : ∫ x in Set.Ioc X (2 * X), Tail x ≤ ∑ n ∈ Finset.Icc 1 Nmax, tailWeight n := by
      dsimp only [Tail]
      rw [MeasureTheory.integral_const_mul,
        integral_finsetSum _ fun n _ ↦
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ico]
      have hterm : ∀ n ∈ Finset.Icc 1 Nmax,
          ∫ x in Set.Ioc X (2 * X),
            (Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ tailWeight n) x ≤
            H * tailWeight n := fun n _ ↦ by
        have hw_nn : 0 ≤ tailWeight n := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have hint_all_n : Integrable
            ((Set.Ico ((n : ℝ) - H) (n : ℝ)).indicator (fun _ ↦ tailWeight n)) volume :=
          (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
        exact (setIntegral_le_integral hint_all_n (Eventually.of_forall fun _ ↦
          Set.indicator_nonneg (fun _ _ ↦ hw_nn) _)).trans_eq <| by
            rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, Measure.real_def,
              Real.volume_Ico, sub_sub_cancel, ENNReal.toReal_ofReal hH_pos.le]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans_eq <| by
        rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hH_pos.ne', one_mul]
    have h2 : ∑ n ∈ Finset.Icc 1 Nmax, tailWeight n ≤
        3 * X * ∑ d ∈ Finset.Ioc D Nmax, ‖h d‖ / (d : ℝ) := by
      have hswap : ∑ n ∈ Finset.Icc 1 Nmax, tailWeight n =
          ∑ d ∈ Finset.Ioc D Nmax, (((Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n)).card : ℝ) *
            ‖h d‖ := by
        have hrew : ∀ n ∈ Finset.Icc 1 Nmax,
            tailWeight n = ∑ d ∈ (Finset.Ioc D Nmax).filter (fun d ↦ d ∣ n), ‖h d‖ := fun n hn ↦ by
          dsimp only [tailWeight]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          have hn' := Finset.mem_Icc.mp hn
          ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc]
          exact ⟨fun ⟨⟨hdvd, _⟩, hgt⟩ ↦ ⟨⟨hgt, (Nat.le_of_dvd (by omega) hdvd).trans hn'.2⟩, hdvd⟩,
            fun ⟨⟨hgt, _⟩, hdvd⟩ ↦ ⟨⟨hdvd, by omega⟩, hgt⟩⟩
        have hstep2 : ∑ n ∈ Finset.Icc 1 Nmax,
              ∑ d ∈ (Finset.Ioc D Nmax).filter (fun d ↦ d ∣ n), ‖h d‖ =
            ∑ d ∈ Finset.Ioc D Nmax, ∑ n ∈ (Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n), ‖h d‖ := by
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [Finset.sum_congr rfl hrew, hstep2]
        exact Finset.sum_congr rfl fun d _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : 0 < d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hcard : (((Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ 3 * X / (d : ℝ) := by
        have hinj : Set.InjOn (fun n : ℕ ↦ n / d)
            (((Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n)) : Set ℕ) := fun a ha b hb heq ↦ by
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, heq]
        have hsub : ((Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n)).image (fun n ↦ n / d) ⊆
            Finset.Icc 1 (Nmax / d) := fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
          have hn' := Finset.mem_filter.mp hn; have hni := Finset.mem_Icc.mp hn'.1
          refine Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.div_le_div_right hni.2⟩
          have := Nat.mul_div_cancel' hn'.2; rw [h0, mul_zero] at this; omega
        have hc1 : ((Finset.Icc 1 Nmax).filter (fun n ↦ d ∣ n)).card ≤ Nmax / d := by
          rw [← Finset.card_image_of_injOn hinj]; exact (Finset.card_le_card hsub).trans (by simp)
        exact ((Nat.cast_le.mpr hc1).trans Nat.cast_div_le).trans
          (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (Nat.cast_nonneg d))
      exact (mul_le_mul_of_nonneg_right hcard (norm_nonneg _)).trans_eq (by ring)
    calc (1 / X) * ∫ x in Set.Ioc X (2 * X), Tail x
        ≤ (1 / X) * (3 * X * ∑ d ∈ Finset.Ioc D Nmax, ‖h d‖ / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 3 * ∑ d ∈ Finset.Ioc D Nmax, ‖h d‖ / (d : ℝ) := by field_simp [hX_pos.ne']
      _ ≤ 3 * factorTailConst * (D : ℝ) ^ (-(1 / 4 : ℝ)) :=
          (mul_le_mul_of_nonneg_left (htail_h_abs D Nmax hD) (by norm_num)).trans_eq (by ring)
  have hint_g_le : ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ≤
      (∫ x in Set.Ioc X (2 * X), Main x) + ∫ x in Set.Ioc X (2 * X), Tail x := by
    rw [← integral_add (integrable_finsetSum _ hMain_int) hTail_int]
    exact setIntegral_mono_on (integrableOn_norm_shortIntervalAvg hg_bd hX_pos.le hH_pos)
      ((integrable_finsetSum _ hMain_int).add hTail_int) measurableSet_Ioc hpt_decomp
  have hfinal := mul_le_mul_of_nonneg_left (hsq_le_two.trans
    (mul_le_mul_of_nonneg_left hint_g_le zero_le_two)) (by positivity : (0 : ℝ) ≤ 1 / X)
  have hsqrt_nn : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hD_rpow_nn : 0 ≤ (D : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  nlinarith [factorTailConst_pos]

/-- Transfer from completely multiplicative to general multiplicative functions (pointwise form). -/
theorem integral_shortIntervalAvg_sq_le_of_completelyMultiplicative
    {g : ArithmeticFunction ℂ} (hg_mult : g.IsMultiplicative) (hg_bd : ∀ n, ‖g n‖ ≤ 1)
    {X H : ℝ} (D : ℕ) (hX : 4 * (D : ℝ) ≤ X) (hH : 2 * (D : ℝ) ≤ H) (hHX : H ≤ X) (hD : 1 ≤ D)
    {η : ℝ} (hη : 0 ≤ η)
    (hcm : ∀ (g_cm : ArithmeticFunction ℂ), g_cm.IsCompletelyMultiplicative →
      (∀ n, ‖g_cm n‖ ≤ 1) → (∀ p : ℕ, p.Prime → g_cm p = g p) →
      ∀ d ∈ Finset.Icc 1 D,
        (1 / (X / (d : ℝ))) *
          ∫ y in Set.Ioc (X / (d : ℝ)) (2 * (X / (d : ℝ))),
            ‖Pretentious.shortIntervalAvg g_cm y (H / (d : ℝ))‖ ^ 2 ≤ η) :
    ∃ C : ℝ, 0 < C ∧
      (1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤
        C * ((D : ℝ) ^ (-(1 / 4 : ℝ)) + Real.sqrt η) := by
  obtain ⟨C, hC, hmain⟩ := exists_integral_shortIntervalAvg_sq_le_of_completelyMultiplicative
  exact ⟨C, hC, hmain hg_mult hg_bd D hX hH hHX hD hη hcm⟩

/-! ### 6. Discrete-to-integral short-interval `L²` comparison -/

/-- **Discrete-to-integral short-interval `L²` comparison**: for any `1`-bounded `g : ℕ → ℂ`,
`10 ≤ X`, and `4 ≤ H ≤ X`, the discrete short-interval `L²` average over `Finset.Ioc ⌊X⌋₊ ⌊2*X⌋₊`
is bounded by `4` times the continuous `L²` average plus `64 / H^2 + 64 / X`. -/
theorem sum_shortIntervalAvg_sq_le_integral {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    {X H : ℝ} (hX : 10 ≤ X) (hH : 4 ≤ H) (hHX : H ≤ X) :
    (1 / X) * ∑ m ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
        ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤
      4 * ((1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
        64 / H ^ 2 + 64 / X := by
  have _ := hHX
  have hX_pos : 0 < X := by linarith
  have hH_pos : 0 < H := by linarith
  set M₁ : ℕ := ⌊X⌋₊; set M₂ : ℕ := ⌊2 * X⌋₊
  have hM₁_lt_M₂ : M₁ < M₂ := by
    have h1 : (M₁ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have h2 : 2 * X < (M₂ : ℝ) + 1 := Nat.lt_floor_add_one (2 * X)
    exact_mod_cast (by linarith : (M₁ : ℝ) < (M₂ : ℝ))
  have hsplit_set : Finset.Ioc M₁ M₂ = insert M₂ (Finset.Ioc M₁ (M₂ - 1)) := by
    ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hM₂_not_mem : M₂ ∉ Finset.Ioc M₁ (M₂ - 1) := by simp; omega
  have hint_all := integrableOn_norm_shortIntervalAvg_sq hg (a := X) (b := 2 * X) hX_pos.le hH_pos
  have hpt_unit : ∀ m ∈ Finset.Ioc M₁ (M₂ - 1),
      ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤
        2 * (∫ x in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
          ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) + 8 / H ^ 2 := by
    intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hm_gt : X < (m : ℝ) := (Nat.floor_lt hX_pos.le).mp hm'.1
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * X :=
      (Nat.cast_le.mpr (by omega : m + 1 ≤ M₂)).trans (Nat.floor_le (by linarith))
    have hsub : Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Ioc X (2 * X) :=
      Set.Ioc_subset_Ioc hm_gt.le hm1_le
    have hdiff : ∀ x ∈ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤
          2 * ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 + 8 / H ^ 2 := by
      intro x hx
      have hx_le : x ≤ (m : ℝ) + 1 := by simpa [Nat.cast_succ] using hx.2
      set Sm := (Finset.Icc 1 ⌊(m : ℝ) + H⌋₊).filter (fun n : ℕ ↦ (m : ℝ) < (n : ℝ))
      set Sx := (Finset.Icc 1 ⌊x + H⌋₊).filter (fun n : ℕ ↦ x < (n : ℝ))
      have hdiff1 : Sm \ Sx ⊆ {m + 1} := fun n hn ↦ by
        have hn' := Finset.mem_sdiff.mp hn; have h1 := Finset.mem_filter.mp hn'.1
        have hle_fl : n ≤ ⌊x + H⌋₊ :=
          (Finset.mem_Icc.mp h1.1).2.trans (Nat.floor_mono (by linarith [hx.1]))
        have hnot_gt : ¬ (x < (n : ℝ)) := fun hgt ↦ hn'.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1.1).1, hle_fl⟩, hgt⟩)
        have hgt_m : m < n := Nat.cast_lt.mp h1.2
        have hle_m1 : n ≤ m + 1 := by
          exact_mod_cast (show (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by rw [Nat.cast_succ]; linarith)
        exact Finset.mem_singleton.mpr (by omega)
      have hdiff2 : Sx \ Sm ⊆ {⌊(m : ℝ) + H⌋₊ + 1} := fun n hn ↦ by
        have hn' := Finset.mem_sdiff.mp hn; have h1 := Finset.mem_filter.mp hn'.1
        have hgt_m : (m : ℝ) < (n : ℝ) := hx.1.trans h1.2
        have hnot_le : ¬ (n ≤ ⌊(m : ℝ) + H⌋₊) := fun hle ↦ hn'.2 (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1.1).1, hle⟩, hgt_m⟩)
        have hle_fl : n ≤ ⌊(m : ℝ) + H⌋₊ + 1 :=
          (Finset.mem_Icc.mp h1.1).2.trans ((Nat.floor_mono
            (by linarith : x + H ≤ (m : ℝ) + H + 1)).trans_eq (Nat.floor_add_one (by positivity)))
        exact Finset.mem_singleton.mpr (by omega)
      have hsum_diff : ‖(∑ n ∈ Sm, g n) - ∑ n ∈ Sx, g n‖ ≤ 2 := by
        have heq : (∑ n ∈ Sm, g n) - ∑ n ∈ Sx, g n =
            (∑ n ∈ Sm \ Sx, g n) - ∑ n ∈ Sx \ Sm, g n := by
          have h1 := Finset.sum_sdiff (s₁ := Sm ∩ Sx) (s₂ := Sm) Finset.inter_subset_left (f := g)
          have h2 := Finset.sum_sdiff (s₁ := Sx ∩ Sm) (s₂ := Sx) Finset.inter_subset_left (f := g)
          rw [Finset.sdiff_inter_self_left] at h1 h2; rw [Finset.inter_comm] at h2
          linear_combination h2 - h1
        rw [heq]
        have hcard_bd : ∀ {T : Finset ℕ} {k : ℕ}, T ⊆ {k} → ‖∑ n ∈ T, g n‖ ≤ 1 := fun hsub ↦
          (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hg n).trans (by
            simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)))
        exact (norm_sub_le _ _).trans (by linarith [hcard_bd hdiff1, hcard_bd hdiff2])
      have havg_diff : ‖Pretentious.shortIntervalAvg g (m : ℝ) H -
            Pretentious.shortIntervalAvg g x H‖ ≤ 2 / H := by
        rw [Pretentious.shortIntervalAvg_def, Pretentious.shortIntervalAvg_def, ← mul_sub,
          norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hH_pos.le,
          one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hsum_diff hH_pos.le
      have htri : ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ≤
          ‖Pretentious.shortIntervalAvg g x H‖ + 2 / H := by
        have := norm_add_le (Pretentious.shortIntervalAvg g (m : ℝ) H -
          Pretentious.shortIntervalAvg g x H) (Pretentious.shortIntervalAvg g x H)
        rw [sub_add_cancel] at this; linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2H : 2 * (2 / H) ^ 2 = 8 / H ^ 2 := by ring
      linarith [sq_nonneg (‖Pretentious.shortIntervalAvg g x H‖ - 2 / H)]
    have hvol : volume.real (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) = 1 := by
      rw [Measure.real_def, Real.volume_Ioc, Nat.cast_succ, add_sub_cancel_left,
        ENNReal.toReal_ofReal zero_le_one]
    have h2_int : IntegrableOn (fun x : ℝ ↦ 2 * ‖Pretentious.shortIntervalAvg g x H‖ ^ 2)
        (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume := (hint_all.mono_set hsub).const_mul 2
    have hadd_int : IntegrableOn (fun x : ℝ ↦
        2 * ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 + 8 / H ^ 2)
        (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume :=
      h2_int.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hle := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hadd_int measurableSet_Ioc hdiff
    rwa [setIntegral_const, smul_eq_mul, hvol, one_mul,
      integral_add h2_int (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, hvol, one_mul] at hle
  have hsum_int : ∑ m ∈ Finset.Ioc M₁ (M₂ - 1),
      ∫ x in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 ≤
      ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 := by
    rw [show Finset.Ioc M₁ (M₂ - 1) = Finset.Ico (M₁ + 1) M₂ by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ ↦ (k : ℝ))
      (f := fun x ↦ ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) (by omega : M₁ + 1 ≤ M₂)
      (fun k hk ↦ by
        have hk' := Set.mem_Ico.mp hk
        have hk_gt : X < (k : ℝ) := (Nat.floor_lt hX_pos.le).mp (by omega)
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * X :=
          (Nat.cast_le.mpr (by omega : k + 1 ≤ M₂)).trans (Nat.floor_le (by linarith))
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (by rw [Nat.cast_succ]; linarith)).mpr
          (hint_all.mono_set (Set.Ioc_subset_Ioc hk_gt.le hk1_le)))
    have hrew : ∑ k ∈ Finset.Ico (M₁ + 1) M₂,
        ∫ x in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 =
        ∫ x in Set.Ioc ((M₁ + 1 : ℕ) : ℝ) (M₂ : ℝ), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 := by
      rw [← intervalIntegral.integral_of_le (Nat.cast_le.mpr (by omega : M₁ + 1 ≤ M₂)), ← hadj]
      exact Finset.sum_congr rfl fun k _ ↦
        (intervalIntegral.integral_of_le (by rw [Nat.cast_succ]; linarith)).symm
    rw [hrew]
    exact setIntegral_mono_set hint_all (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (Set.Ioc_subset_Ioc
        (by have := Nat.lt_floor_add_one X; rw [Nat.cast_succ]; linarith)
        (Nat.floor_le (by linarith))))
  have hcard_le : ((Finset.Ioc M₁ (M₂ - 1)).card : ℝ) ≤ 2 * X := by
    rw [Nat.card_Ioc]
    calc ((M₂ - 1 - M₁ : ℕ) : ℝ) ≤ ((M₂ - M₁ : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      _ = (M₂ : ℝ) - (M₁ : ℝ) := Nat.cast_sub hM₁_lt_M₂.le
      _ ≤ 2 * X := by linarith [Nat.floor_le (by linarith : 0 ≤ 2 * X), Nat.lt_floor_add_one X]
  have hend : ‖Pretentious.shortIntervalAvg g (M₂ : ℝ) H‖ ^ 2 ≤ 4 := by
    have h1 : ‖Pretentious.shortIntervalAvg g (M₂ : ℝ) H‖ ≤ 2 :=
      (Pretentious.norm_shortIntervalAvg_le hg (Nat.cast_nonneg _) hH_pos).trans
        (by rw [div_le_iff₀ hH_pos]; linarith)
    nlinarith [norm_nonneg (Pretentious.shortIntervalAvg g (M₂ : ℝ) H)]
  have hsum_all : ∑ m ∈ Finset.Ioc M₁ M₂, ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤
      2 * (∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
        (2 * X) * (8 / H ^ 2) + 4 := by
    rw [hsplit_set, Finset.sum_insert hM₂_not_mem]
    have hbody : ∑ m ∈ Finset.Ioc M₁ (M₂ - 1), ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2 ≤
        2 * (∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
          (2 * X) * (8 / H ^ 2) :=
      (Finset.sum_le_sum hpt_unit).trans <| by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hsum_int zero_le_two)
          (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    linarith
  have hint_nn : 0 ≤ ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  calc (1 / X) * ∑ m ∈ Finset.Ioc M₁ M₂, ‖Pretentious.shortIntervalAvg g (m : ℝ) H‖ ^ 2
      ≤ (1 / X) * (2 * (∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
          (2 * X) * (8 / H ^ 2) + 4) := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = 2 * ((1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
          16 / H ^ 2 + 4 / X := by field_simp [hX_pos.ne']; ring
    _ ≤ 4 * ((1 / X) * ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2) +
          64 / H ^ 2 + 64 / X := by
        have h1 : 0 ≤ (1 / X) *
            ∫ x in Set.Ioc X (2 * X), ‖Pretentious.shortIntervalAvg g x H‖ ^ 2 := by positivity
        have h2 : 16 / H ^ 2 ≤ 64 / H ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg H)
        have h3 : 4 / X ≤ 64 / X := div_le_div_of_nonneg_right (by norm_num) hX_pos.le
        linarith

end

end

end PaperLib.Pretentious

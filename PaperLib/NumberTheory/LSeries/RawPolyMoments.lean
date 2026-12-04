/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.DirichletPolyMoments

import all PaperLib.NumberTheory.LSeries.DirichletPolyMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import PaperLib.NumberTheory.Analytic.DirichletMoment
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.SumPrimePow

/-!
# Uniform Even Moments and Cauchy Tails of Prime-Power Cosine Polynomials

This module establishes uniform `2q`-th moment bounds for shifted prime-power cosine polynomials
`b + selbergRawPoly M t` across all cutoffs `M ≥ 2`, together with the `O(V / (Real.log N) ^ 2)`
mean-square tail bound for `selbergRawPoly M t - selbergRawPoly N t` (`2 ≤ N ≤ M`).

## Main results

- `PaperLib.LSeries.exists_shifted_selbergRawPoly_uniform_even_moment`: uniform `O_{b, q}(V)`
  even-moment bound for `b + selbergRawPoly M t` on `[V, 2 * V]` when `M ^ (2 * q) ≤ V`.
- `PaperLib.LSeries.exists_selbergRawPoly_diff_sq_moment_le`: uniform `O(V / (Real.log N) ^ 2)`
  mean-square tail bound for `selbergRawPoly M t - selbergRawPoly N t` when `M ^ 2 ≤ V`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, Theorem 9.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §14.24.
-/

public section

open ArithmeticFunction Complex Finset MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

private noncomputable def selbergRawCoeff (n : ℕ) : ℝ :=
  if 2 ≤ n then
    (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
      ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))
  else 0

private lemma selbergRawCoeff_nonneg (n : ℕ) : 0 ≤ selbergRawCoeff n := by
  dsimp [selbergRawCoeff]; split_ifs <;> positivity

private lemma selbergRawCoeff_le_two (n : ℕ) : selbergRawCoeff n ≤ 2 := by
  dsimp [selbergRawCoeff]
  split_ifs with hn
  · have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hsqrt_ge : 1 ≤ Real.sqrt (n : ℝ) :=
      Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
    calc (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
          ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))
        ≤ 1 * Real.log (n : ℝ) / ((Real.log (n : ℝ)) ^ 2 * 1) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
          · exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
              ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg
              zero_le_one
          · exact mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
      _ = 1 / Real.log (n : ℝ) := by field_simp [hlog_pos.ne']
      _ ≤ 1 / (1 / 2) := one_div_le_one_div_of_le (by norm_num) hlog_ge
      _ = 2 := by norm_num
  · norm_num

private lemma selbergRawCoeff_two_pos : 0 < selbergRawCoeff 2 := by
  dsimp [selbergRawCoeff]
  rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  positivity

private lemma hasSum_zeta_three_halves :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) (riemannZeta (3 / 2)).re := by
  simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 3 / 2) (by norm_num)

private lemma hasSum_zeta_two :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 : ℝ))) (riemannZeta 2).re := by
  simpa using TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (s := 2) (by norm_num)

private lemma sum_primes_gt_inv_mul_log_sq_le {N M : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ N < p),
        (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
      84 / (Real.log (N : ℝ)) ^ 2 := by
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_ge : 1 / 2 ≤ Real.log (N : ℝ) :=
    half_le_log_two.trans (Real.log_le_log zero_lt_two hN_ge2)
  let S_blk : ℕ → Finset ℕ := fun k ↦
    (Nat.primesBelow (⌊((N : ℝ) ^ (2 ^ (k + 1)))⌋₊ + 1)).filter
      (fun p : ℕ ↦ (N : ℝ) ^ (2 ^ k) < (p : ℝ))
  have hcov : (Nat.primesLE M).filter (fun p ↦ N < p) ⊆
      (Finset.range (M + 1)).biUnion S_blk := by
    intro p hp
    obtain ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
    have hp_pr := Nat.prime_of_mem_primesLE hp_mem
    have hp_le := Nat.le_of_mem_primesLE hp_mem
    let A := (Finset.range (M + 2)).filter (fun k : ℕ ↦ (p : ℝ) ≤ (N : ℝ) ^ (2 ^ k))
    have hA_ne : A.Nonempty := ⟨M + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have h1 : p < 2 ^ (M + 1) :=
        (Nat.lt_of_le_of_lt hp_le (Nat.lt_succ_self M)).trans (Nat.lt_pow_self one_lt_two)
      have h2 : (2 : ℝ) ^ (M + 1) ≤ (N : ℝ) ^ (2 ^ (M + 1)) := by
        calc (2 : ℝ) ^ (M + 1) ≤ (2 : ℝ) ^ (2 ^ (M + 1)) :=
              pow_le_pow_right₀ (by norm_num) (Nat.lt_pow_self one_lt_two).le
          _ ≤ (N : ℝ) ^ (2 ^ (M + 1)) := pow_le_pow_left₀ (by norm_num) hN_ge2 _
      exact (by exact_mod_cast h1.le : (p : ℝ) ≤ (2 : ℝ) ^ (M + 1)).trans h2⟩⟩
    let k₁ := A.min' hA_ne
    have hk₁_mem := A.min'_mem hA_ne
    obtain ⟨hk₁_lt, hk₁_le⟩ := Finset.mem_filter.mp hk₁_mem
    have hk₁_pos : 1 ≤ k₁ := by
      rcases Nat.eq_zero_or_pos k₁ with h0 | hpos
      · exfalso
        change (p : ℝ) ≤ (N : ℝ) ^ (2 ^ k₁) at hk₁_le
        rw [h0, pow_zero, pow_one] at hk₁_le
        exact not_lt_of_ge hk₁_le (by exact_mod_cast hp_gt)
      · exact hpos
    let k := k₁ - 1
    have hk_range : k ∈ Finset.range (M + 1) :=
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₁_lt; omega)
    have hk_not : k ∉ A := fun h ↦ by
      have := A.min'_le k h; omega
    have hk_gt : (N : ℝ) ^ (2 ^ k) < (p : ℝ) := by
      by_contra hle; push Not at hle
      exact hk_not (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk₁_lt; omega), hle⟩)
    have hk_succ : k + 1 = k₁ := Nat.sub_add_cancel hk₁_pos
    rw [Finset.mem_biUnion]
    refine ⟨k, hk_range, Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp_pr⟩, hk_gt⟩⟩
    rw [hk_succ]
    exact Nat.lt_succ_of_le (Nat.le_floor hk₁_le)
  have hblk_bd : ∀ k : ℕ,
      ∑ p ∈ S_blk k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
        62 * (1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2 := fun k ↦ by
    set x_k : ℝ := (N : ℝ) ^ (2 ^ k)
    have hx_k_ge2 : 2 ≤ x_k := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_pow k 2 (by norm_num))
        _ ≤ (N : ℝ) ^ (2 ^ k) := pow_le_pow_left₀ (by norm_num) hN_ge2 _
    have hx_k_sq : x_k ^ 2 = (N : ℝ) ^ (2 ^ (k + 1)) := by
      dsimp [x_k]; rw [← pow_mul, pow_succ]
    have hlog_xk : Real.log x_k = (2 : ℝ) ^ k * Real.log (N : ℝ) := by
      dsimp [x_k]; rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    have hlog_xk_ge : 1 / 2 ≤ Real.log x_k := by
      rw [hlog_xk]
      calc (1 / 2 : ℝ) = 1 * (1 / 2) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ k * Real.log (N : ℝ) :=
          mul_le_mul (one_le_pow₀ (by norm_num)) hlogN_ge (by norm_num) (by positivity)
    calc ∑ p ∈ S_blk k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)
        ≤ ∑ p ∈ S_blk k, ((1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2) * ((1 : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hp_gt : x_k < (p : ℝ) := (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          have hlogp_gt : Real.log x_k < Real.log (p : ℝ) :=
            Real.log_lt_log (by linarith) hp_gt
          have hsq_ge : (4 : ℝ) ^ k * (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (p : ℝ)) ^ 2 := by
            have h1 : (2 : ℝ) ^ k * Real.log (N : ℝ) ≤ Real.log (p : ℝ) := by
              rw [← hlog_xk]; exact hlogp_gt.le
            calc (4 : ℝ) ^ k * (Real.log (N : ℝ)) ^ 2
                = ((2 : ℝ) ^ k * Real.log (N : ℝ)) ^ 2 := by
                  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
              _ ≤ (Real.log (p : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          rw [show (1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) =
            (1 : ℝ) / ((p : ℝ) * ((4 : ℝ) ^ k * (Real.log (N : ℝ)) ^ 2)) by
              rw [one_div_pow]; field_simp]
          exact one_div_le_one_div_of_le (by positivity)
            (mul_le_mul_of_nonneg_left hsq_ge hp_pos.le)
      _ = ((1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2) * ∑ p ∈ S_blk k, (1 : ℝ) / (p : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2) * 62 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hioc := AnalyticNumberTheory.sum_inv_primes_Ioc_le hx_k_ge2
            (by nlinarith : x_k ≤ x_k ^ 2)
          rw [hx_k_sq] at hioc
          have hl2 : Real.log (Real.log ((N : ℝ) ^ (2 ^ (k + 1))) / Real.log x_k) =
              Real.log 2 := by
            rw [← hx_k_sq, Real.log_pow, Nat.cast_ofNat,
              mul_div_cancel_right₀ _ (by linarith : Real.log x_k ≠ 0)]
          have hlog2_lt : Real.log 2 ≤ 1 :=
            (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
          have h30 : 30 / Real.log x_k ≤ 60 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          dsimp [S_blk, x_k] at hioc ⊢
          linarith
      _ = 62 * (1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2 := by ring
  have hbiU_le : ∀ T_idx : Finset ℕ,
      ∑ p ∈ T_idx.biUnion S_blk, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
        ∑ k ∈ T_idx, ∑ p ∈ S_blk k, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
    intro T_idx
    induction T_idx using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.cons_eq_insert, Finset.biUnion_insert, Finset.sum_insert has]
      have hun := Finset.sum_union_inter (s₁ := S_blk a) (s₂ := s.biUnion S_blk)
        (f := fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2))
      have hint_nn : 0 ≤ ∑ p ∈ S_blk a ∩ s.biUnion S_blk,
          (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
  calc ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ N < p),
        (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)
      ≤ ∑ p ∈ (Finset.range (M + 1)).biUnion S_blk,
          (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ k ∈ Finset.range (M + 1), ∑ p ∈ S_blk k,
          (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) :=
        hbiU_le (Finset.range (M + 1))
    _ ≤ ∑ k ∈ Finset.range (M + 1), 62 * (1 / 4 : ℝ) ^ k / (Real.log (N : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hblk_bd k
    _ = (62 / (Real.log (N : ℝ)) ^ 2) * ∑ k ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (62 / (Real.log (N : ℝ)) ^ 2) * (4 / 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) (M + 1)]
        have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (M + 1) := by positivity
        have hgeom_eq : ((1 / 4 : ℝ) ^ (M + 1) - 1) / (1 / 4 - 1) =
            (4 / 3) * (1 - (1 / 4 : ℝ) ^ (M + 1)) := by ring
        linarith
    _ ≤ 84 / (Real.log (N : ℝ)) ^ 2 := by
        rw [mul_comm, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

private lemma cpow_prime_sq_neg_I_mul {p : ℕ} (hp : 0 < p) (t : ℝ) :
    ((p ^ 2 : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ))) =
      (p : ℂ) ^ (-(Complex.I * ((2 * t : ℝ) : ℂ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  rw [show ((p ^ 2 : ℕ) : ℂ) = (((p ^ 2 : ℕ) : ℝ) : ℂ) from (Complex.ofReal_natCast _).symm,
    show (p : ℂ) = ((p : ℝ) : ℂ) from (Complex.ofReal_natCast _).symm,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp2_pos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
    ← Complex.ofReal_log hp2_pos.le, ← Complex.ofReal_log hp_pos.le,
    Nat.cast_pow, Real.log_pow]
  congr 1
  push_cast
  ring

private lemma primePow_sum_eq_three_parts {g : ℕ → ℂ} (hg1 : g 1 = 0)
    (hgnp : ∀ n, ¬IsPrimePow n → g n = 0) (M : ℕ) :
    ∑ n ∈ Finset.Icc 2 M, g n =
      (∑ p ∈ Nat.primesLE M, g p) +
        (∑ p ∈ Nat.primesLE M, if 2 ≤ p.log M then g (p ^ 2) else 0) +
        ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M), g (p ^ m) := by
  have hsplit_m :
      (∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 2 (p.log M), g (p ^ m)) =
        (∑ p ∈ Nat.primesLE M, if 2 ≤ p.log M then g (p ^ 2) else 0) +
          ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M), g (p ^ m) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h2 : 2 ≤ p.log M
    · have hins : Finset.Icc 2 (p.log M) = insert 2 (Finset.Icc 3 (p.log M)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      simp only [h2, ↓reduceIte]
      rw [hins, Finset.sum_insert (by simp)]
    · have hemp2 : Finset.Icc 2 (p.log M) = ∅ := Finset.Icc_eq_empty (by omega)
      have hemp3 : Finset.Icc 3 (p.log M) = ∅ := Finset.Icc_eq_empty (by omega)
      simp [h2, hemp2, hemp3]
  rw [primePow_sum_eq_primes_add_higher hg1 hgnp M, hsplit_m, add_assoc]

/-- **Uniform even-moment bound for shifted `selbergRawPoly`**: for every shift `b : ℝ` and every
`q : ℕ`, there exists `C > 0` such that for all `2 ≤ M` and all `(M : ℝ) ^ (2 * q) ≤ V`,
`∫ t in V..(2 * V), |b + selbergRawPoly M t| ^ (2 * q) ≤ C * V`. -/
theorem exists_shifted_selbergRawPoly_uniform_even_moment (b : ℝ) (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M : ℕ} {V : ℝ}, 2 ≤ M → (M : ℝ) ^ (2 * q) ≤ V →
      (∫ t in V..(2 * V), |b + selbergRawPoly M t| ^ (2 * q)) ≤ C * V := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · refine ⟨2, by positivity, fun {M V} _ hMV ↦ ?_⟩
    have hV : 1 ≤ V := le_trans (by simp) hMV
    simp only [mul_zero, pow_zero, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hhas32 := hasSum_zeta_three_halves
  have hhas2 := hasSum_zeta_two
  let Z32 : ℝ := max 1 (riemannZeta (3 / 2)).re
  let Z2 : ℝ := max 1 (riemannZeta 2).re
  have hZ32_pos : 0 < Z32 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hZ2_pos : 0 < Z2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Z_const : ℝ := |b| + 8 * Z32 + 1
  let S_pr1 : ℝ := 4 + 84 / (Real.log 2) ^ 2
  let S_pr2 : ℝ := 4 * Z2
  let C_tot : ℝ := (4 : ℝ) ^ (2 * q) *
    (9 * (q.factorial : ℝ) * S_pr1 ^ q + 6 * (q.factorial : ℝ) * S_pr2 ^ q +
      Z_const ^ (2 * q)) + 1
  refine ⟨C_tot, by positivity, fun {M V} hM hMV ↦ ?_⟩
  have hM_pos : 0 < M := by omega
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hMV
  have hMq_le_V : (M : ℝ) ^ q ≤ V :=
    (pow_le_pow_right₀ hM_ge1 (by omega : q ≤ 2 * q)).trans hMV
  let S₁ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE M, (selbergRawCoeff p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let c₂ : ℕ → ℂ := fun p ↦
    if 2 ≤ p.log M then (selbergRawCoeff (p ^ 2) : ℂ) else 0
  let P₂ : ℝ → ℂ := fun θ ↦
    ∑ p ∈ Nat.primesLE M, c₂ p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))
  let S₃ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
      (selbergRawCoeff (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hpt : ∀ t : ℝ, |b + selbergRawPoly M t| ≤ ‖S₁ t‖ + ‖P₂ (2 * t)‖ + Z_const := fun t ↦ by
    have hre : selbergRawPoly M t = (S₁ t + P₂ (2 * t) + S₃ t).re := by
      have h1 : selbergRawPoly M t =
          (∑ n ∈ Finset.Icc 2 M, (selbergRawCoeff n : ℂ) *
            (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
        rw [selbergRawPoly_def, Complex.re_sum]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn2 := (Finset.mem_Icc.mp hn).1
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          re_natCast_cpow_neg_I_mul (by omega), selbergRawCoeff]
        simp [hn2]
      rw [h1, primePow_sum_eq_three_parts (by simp [selbergRawCoeff])
        (fun n hnp ↦ by simp [selbergRawCoeff,
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) M]
      congr 2
      congr 1
      dsimp only [P₂, c₂]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos := (Nat.prime_of_mem_primesLE hp).pos
      split_ifs
      · rw [cpow_prime_sq_neg_I_mul hp_pos t]
      · simp
    have hS₃_le : ‖S₃ t‖ ≤ 8 * Z32 := by
      dsimp only [S₃]
      calc ‖∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
              (selbergRawCoeff (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
          ≤ ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
              2 * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
            have hm3 := (Finset.mem_Icc.mp hm).1
            rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos m), mul_one,
              Complex.norm_real, Real.norm_of_nonneg (selbergRawCoeff_nonneg _)]
            have hpm2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
              (Nat.le_self_pow (by omega : m ≠ 0) p)
            dsimp [selbergRawCoeff]
            simp only [hpm2, ↓reduceIte]
            have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
              rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
            have hlog_ge : (1 / 2 : ℝ) ≤ Real.log ((p ^ m : ℕ) : ℝ) :=
              half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hpm2))
            have hlog_pos : 0 < Real.log ((p ^ m : ℕ) : ℝ) := by linarith
            rw [hsqp]
            calc (1 / Real.pi) * ArithmeticFunction.vonMangoldt (p ^ m) /
                  ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m)
                ≤ 1 * Real.log ((p ^ m : ℕ) : ℝ) /
                    ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m) := by
                  refine div_le_div_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                    ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg
                    zero_le_one
              _ = (1 / Real.log ((p ^ m : ℕ) : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
                  field_simp [hlog_pos.ne', (pow_pos (Real.sqrt_pos.mpr hp_pos) m).ne']
              _ ≤ 2 * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlog_ge
        _ ≤ ∑ p ∈ Nat.primesLE M, 8 * (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hp_pr.pos
            rw [← Finset.mul_sum, hp1, Real.rpow_neg hp_pos.le,
              show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
              ← Real.sqrt_eq_rpow]
            calc 2 * ∑ m ∈ Finset.Icc 3 (p.log M), (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m
                ≤ 2 * (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                  mul_le_mul_of_nonneg_left (sum_Icc_three_inv_sqrt_pow_le hp_pr.two_le)
                    (by norm_num)
              _ = 8 * ((p : ℝ) * Real.sqrt (p : ℝ))⁻¹ := by ring
        _ = 8 * ∑ p ∈ Nat.primesLE M, (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * Z32 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE M) := by
              intro x hx y hy hxy
              dsimp only at hxy
              have := (Nat.prime_of_mem_primesLE hx).pos
              have := (Nat.prime_of_mem_primesLE hy).pos
              omega
            have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) hinj
            rw [← himg]
            exact (hhas32.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
              (hhas32.tsum_eq.le.trans (le_max_right _ _))
    rw [hre]
    have h1 := abs_add_le b (S₁ t + P₂ (2 * t) + S₃ t).re
    have h2 := Complex.abs_re_le_norm (S₁ t + P₂ (2 * t) + S₃ t)
    have h3 := norm_add_le (S₁ t + P₂ (2 * t)) (S₃ t)
    have h4 := norm_add_le (S₁ t) (P₂ (2 * t))
    dsimp only [Z_const]; linarith
  have hS₁_int : (∫ t in V..(2 * V), ‖S₁ t‖ ^ (2 * q)) ≤
      9 * (q.factorial : ℝ) * S_pr1 ^ q * V := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE M) (q := q) (M := M)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hM_pos (fun p ↦ (selbergRawCoeff p : ℂ))
      (a := V) (b := 2 * V) (by linarith)
    have hcsq : ∑ p ∈ Nat.primesLE M, ‖(selbergRawCoeff p : ℂ)‖ ^ 2 ≤ S_pr1 := by
      have hsplit2 : Nat.primesLE M =
          (Nat.primesLE M).filter (fun p ↦ p ≤ 2) ∪
            (Nat.primesLE M).filter (fun p ↦ 2 < p) := by
        ext p
        by_cases hp2 : p ≤ 2
        · simp [hp2, not_lt_of_ge hp2]
        · have hp2' : 2 < p := by omega
          simp [hp2, hp2']
      have hdisj : Disjoint ((Nat.primesLE M).filter (fun p ↦ p ≤ 2))
          ((Nat.primesLE M).filter (fun p ↦ 2 < p)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [hsplit2, Finset.sum_union hdisj]
      have hle2 : ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ p ≤ 2),
          ‖(selbergRawCoeff p : ℂ)‖ ^ 2 ≤ 4 := by
        have hsub : (Nat.primesLE M).filter (fun p ↦ p ≤ 2) ⊆ {2} := by
          intro p hp
          obtain ⟨hpm, hp2⟩ := Finset.mem_filter.mp hp
          have := (Nat.prime_of_mem_primesLE hpm).two_le
          exact Finset.mem_singleton.mpr (by omega)
        calc _ ≤ ∑ p ∈ ({2} : Finset ℕ), ‖(selbergRawCoeff p : ℂ)‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
          _ = selbergRawCoeff 2 ^ 2 := by simp [Complex.norm_real]
          _ ≤ 2 ^ 2 := pow_le_pow_left₀ (selbergRawCoeff_nonneg 2) (selbergRawCoeff_le_two 2) 2
          _ = 4 := by norm_num
      have hgt2 : ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ 2 < p),
          ‖(selbergRawCoeff p : ℂ)‖ ^ 2 ≤ 84 / (Real.log 2) ^ 2 := by
        calc _ ≤ ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ 2 < p),
              (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp_pr := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
              have hlogp : 0 < Real.log (p : ℝ) :=
                Real.log_pos (by exact_mod_cast hp_pr.one_lt)
              rw [Complex.norm_real, Real.norm_of_nonneg (selbergRawCoeff_nonneg p)]
              dsimp [selbergRawCoeff]
              simp only [hp_pr.two_le, ↓reduceIte]
              rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
              have h1 : (1 / Real.pi) * Real.log (p : ℝ) /
                  ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) ≤
                  1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
                calc _ ≤ 1 * Real.log (p : ℝ) /
                        ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := by
                      gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
                  _ = 1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
                      field_simp [hlogp.ne', (Real.sqrt_pos.mpr hp_pos).ne']
              calc _ ≤ (1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) h1 2
                _ = (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
                    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
          _ ≤ 84 / (Real.log (2 : ℝ)) ^ 2 := sum_primes_gt_inv_mul_log_sq_le le_rfl
      dsimp [S_pr1]; exact add_le_add hle2 hgt2
    calc (∫ t in V..(2 * V), ‖S₁ t‖ ^ (2 * q))
        ≤ (2 * V - V + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) * S_pr1 ^ q := by
          refine hm.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcsq q)
            (mul_nonneg (add_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _)))
      _ ≤ (9 * V) * (q.factorial : ℝ) * S_pr1 ^ q := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (by positivity)
          have hpi_bd : 2 * Real.pi * (M : ℝ) ^ q ≤ 8 * V :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hMq_le_V (by positivity) (by norm_num)
          linarith
      _ = 9 * (q.factorial : ℝ) * S_pr1 ^ q * V := by ring
  have hP₂_int : (∫ t in V..(2 * V), ‖P₂ (2 * t)‖ ^ (2 * q)) ≤
      6 * (q.factorial : ℝ) * S_pr2 ^ q * V := by
    rw [intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ ‖P₂ θ‖ ^ (2 * q)) two_ne_zero,
      smul_eq_mul, show (2 : ℝ) * (2 * V) = 4 * V by ring]
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE M) (q := q) (M := M)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hM_pos c₂
      (a := 2 * V) (b := 4 * V) (by linarith)
    have hcsq2 : ∑ p ∈ Nat.primesLE M, ‖c₂ p‖ ^ 2 ≤ S_pr2 := by
      calc ∑ p ∈ Nat.primesLE M, ‖c₂ p‖ ^ 2
          ≤ ∑ p ∈ Nat.primesLE M, 4 * (((p - 1 : ℕ) : ℝ) + 1) ^ (-(2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hp_pr.pos
            rw [hp1, Real.rpow_neg hp_pos.le, Real.rpow_two]
            dsimp [c₂]
            split_ifs
            · rw [Complex.norm_real, Real.norm_of_nonneg (selbergRawCoeff_nonneg _)]
              have hpm2 : 2 ≤ p ^ 2 := by nlinarith [hp_pr.two_le]
              dsimp [selbergRawCoeff]
              simp only [hpm2, ↓reduceIte]
              have hsq2 : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
                rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
              have hlog2p : (1 / 2 : ℝ) ≤ Real.log ((p ^ 2 : ℕ) : ℝ) :=
                half_le_log_two.trans (Real.log_le_log zero_lt_two (by exact_mod_cast hpm2))
              have hlog2p_pos : 0 < Real.log ((p ^ 2 : ℕ) : ℝ) := by linarith
              rw [hsq2]
              have h1 : (1 / Real.pi) * ArithmeticFunction.vonMangoldt (p ^ 2) /
                  ((Real.log ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (p : ℝ)) ≤ 2 / (p : ℝ) := by
                calc _ ≤ 1 * Real.log ((p ^ 2 : ℕ) : ℝ) /
                        ((Real.log ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (p : ℝ)) := by
                      refine div_le_div_of_nonneg_right ?_ (by positivity)
                      exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                        ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg
                        zero_le_one
                  _ = (1 / Real.log ((p ^ 2 : ℕ) : ℝ)) * (1 / (p : ℝ)) := by
                      field_simp [hlog2p_pos.ne', hp_pos.ne']
                  _ ≤ 2 * (1 / (p : ℝ)) := by
                      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlog2p
                  _ = 2 / (p : ℝ) := by ring
              calc _ ≤ (2 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
                _ = 4 * ((p : ℝ) ^ 2)⁻¹ := by rw [div_pow]; ring
            · rw [norm_zero, zero_pow two_ne_zero]; positivity
        _ = 4 * ∑ p ∈ Nat.primesLE M, (((p - 1 : ℕ) : ℝ) + 1) ^ (-(2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * Z2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE M) := by
              intro x hx y hy hxy
              dsimp only at hxy
              have := (Nat.prime_of_mem_primesLE hx).pos
              have := (Nat.prime_of_mem_primesLE hy).pos
              omega
            have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(2 : ℝ))) hinj
            rw [← himg]
            exact (hhas2.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
              (hhas2.tsum_eq.le.trans (le_max_right _ _))
    calc (2 : ℝ)⁻¹ * (∫ θ in (2 * V)..(4 * V), ‖P₂ θ‖ ^ (2 * q))
        ≤ (2 : ℝ)⁻¹ * ((4 * V - 2 * V + 2 * Real.pi * (M : ℝ) ^ q) * (q.factorial : ℝ) *
            S_pr2 ^ q) := by
          refine mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcsq2 q)
            (mul_nonneg (add_nonneg (by linarith) (by positivity)) (Nat.cast_nonneg _))))
            (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * ((12 * V) * (q.factorial : ℝ) * S_pr2 ^ q) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
              (by positivity)) (by positivity)
          have hpi_bd : 2 * Real.pi * (M : ℝ) ^ q ≤ 8 * V :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hMq_le_V (by positivity) (by norm_num)
          linarith
      _ = 6 * (q.factorial : ℝ) * S_pr2 ^ q * V := by ring
  have hcS₁_pow : Continuous (fun t : ℝ ↦ ‖S₁ t‖ ^ (2 * q)) :=
    ((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).norm).pow (2 * q)
  have hcP₂_pow : Continuous (fun t : ℝ ↦ ‖P₂ (2 * t)‖ ^ (2 * q)) :=
    (((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).comp (by fun_prop)).norm).pow (2 * q)
  have hcLHS : Continuous (fun t : ℝ ↦ |b + selbergRawPoly M t| ^ (2 * q)) :=
    ((continuous_const.add (continuous_selbergRawPoly M)).abs).pow (2 * q)
  have hpt_pow : ∀ t : ℝ, |b + selbergRawPoly M t| ^ (2 * q) ≤
      (4 : ℝ) ^ (2 * q) * (‖S₁ t‖ ^ (2 * q) + ‖P₂ (2 * t)‖ ^ (2 * q) + Z_const ^ (2 * q)) :=
    fun t ↦ by
      have h1 := (pow_le_pow_left₀ (abs_nonneg _) (hpt t) (2 * q)).trans
        (add_pow_le_two_pow_mul (by positivity) (by positivity) (2 * q))
      have h2 := add_pow_le_two_pow_mul (norm_nonneg (S₁ t)) (norm_nonneg (P₂ (2 * t))) (2 * q)
      have h22 : (2 : ℝ) ^ (2 * q) * (2 : ℝ) ^ (2 * q) = (4 : ℝ) ^ (2 * q) := by
        rw [← mul_pow]; norm_num
      calc |b + selbergRawPoly M t| ^ (2 * q)
          ≤ (2 : ℝ) ^ (2 * q) * ((‖S₁ t‖ + ‖P₂ (2 * t)‖) ^ (2 * q) + Z_const ^ (2 * q)) := h1
        _ ≤ (2 : ℝ) ^ (2 * q) *
              ((2 : ℝ) ^ (2 * q) * (‖S₁ t‖ ^ (2 * q) + ‖P₂ (2 * t)‖ ^ (2 * q)) +
                (2 : ℝ) ^ (2 * q) * Z_const ^ (2 * q)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) (by positivity)
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        _ = (4 : ℝ) ^ (2 * q) *
              (‖S₁ t‖ ^ (2 * q) + ‖P₂ (2 * t)‖ ^ (2 * q) + Z_const ^ (2 * q)) := by
            rw [← mul_add, ← mul_assoc, h22]
  have hcS₁P₂ : Continuous (fun t : ℝ ↦ ‖S₁ t‖ ^ (2 * q) + ‖P₂ (2 * t)‖ ^ (2 * q)) :=
    hcS₁_pow.add hcP₂_pow
  have hcRHS : Continuous
      (fun t : ℝ ↦ ‖S₁ t‖ ^ (2 * q) + ‖P₂ (2 * t)‖ ^ (2 * q) + Z_const ^ (2 * q)) :=
    hcS₁P₂.add continuous_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith : V ≤ 2 * V)
    (hcLHS.intervalIntegrable (μ := volume) V (2 * V))
    ((hcRHS.const_mul ((4 : ℝ) ^ (2 * q))).intervalIntegrable (μ := volume) V (2 * V))
    fun t _ ↦ hpt_pow t
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcS₁P₂.intervalIntegrable (μ := volume) V (2 * V))
      intervalIntegrable_const,
    intervalIntegral.integral_add (hcS₁_pow.intervalIntegrable (μ := volume) V (2 * V))
      (hcP₂_pow.intervalIntegrable (μ := volume) V (2 * V)),
    intervalIntegral.integral_const, smul_eq_mul] at hint
  calc (∫ t in V..(2 * V), |b + selbergRawPoly M t| ^ (2 * q))
      ≤ (4 : ℝ) ^ (2 * q) *
          (9 * (q.factorial : ℝ) * S_pr1 ^ q * V +
            6 * (q.factorial : ℝ) * S_pr2 ^ q * V +
            (2 * V - V) * Z_const ^ (2 * q)) :=
        hint.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hS₁_int hP₂_int) le_rfl) (by positivity))
    _ ≤ C_tot * V := by
        dsimp [C_tot]
        nlinarith

/-- **Mean-square tail bound for `selbergRawPoly M t - selbergRawPoly N t`**: there exists `C > 0`
such that for all `2 ≤ N ≤ M` and all `(M : ℝ) ^ 2 ≤ V`,
`∫ t in V..(2 * V), |selbergRawPoly M t - selbergRawPoly N t| ^ 2 ≤ C * V / (Real.log N) ^ 2`. -/
theorem exists_selbergRawPoly_diff_sq_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N M : ℕ} {V : ℝ}, 2 ≤ N → N ≤ M → (M : ℝ) ^ 2 ≤ V →
      (∫ t in V..(2 * V), |selbergRawPoly M t - selbergRawPoly N t| ^ 2) ≤
        C * V / (Real.log (N : ℝ)) ^ 2 := by
  have hhas32 := hasSum_zeta_three_halves
  have hhas2 := hasSum_zeta_two
  let Z32 : ℝ := max 1 (riemannZeta (3 / 2)).re
  let Z2 : ℝ := max 1 (riemannZeta 2).re
  have hZ32_pos : 0 < Z32 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hZ2_pos : 0 < Z2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C_diff : ℝ := 16 * (9 * 84 + 6 * Z2 + (4 * Z32) ^ 2) + 1
  refine ⟨C_diff, by positivity, fun {N M V} hN hNM hMV ↦ ?_⟩
  have hM_pos : 0 < M := by omega
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hM_le_V : (M : ℝ) ≤ V := (by nlinarith : (M : ℝ) ≤ (M : ℝ) ^ 2).trans hMV
  have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hMV
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let δ_c : ℕ → ℝ := fun n ↦ if N < n ∧ n ≤ M then selbergRawCoeff n else 0
  let D₁ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE M, (δ_c p : ℂ) * (p : ℂ) ^ (-(Complex.I * (t : ℂ)))
  let c₂ : ℕ → ℂ := fun p ↦ if 2 ≤ p.log M then (δ_c (p ^ 2) : ℂ) else 0
  let D₂ : ℝ → ℂ := fun θ ↦
    ∑ p ∈ Nat.primesLE M, c₂ p * (p : ℂ) ^ (-(Complex.I * (θ : ℂ)))
  let D₃ : ℝ → ℂ := fun t ↦
    ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
      (δ_c (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))
  have hpt : ∀ t : ℝ, |selbergRawPoly M t - selbergRawPoly N t| ≤
      ‖D₁ t‖ + ‖D₂ (2 * t)‖ + 4 * Z32 / Real.log (N : ℝ) := fun t ↦ by
    have hdiff_sum : selbergRawPoly M t - selbergRawPoly N t =
        (∑ n ∈ Finset.Icc 2 M, (δ_c n : ℂ) * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
      rw [selbergRawPoly_def, selbergRawPoly_def, Complex.re_sum]
      have hsub_N : ∑ n ∈ Finset.Icc 2 N,
            ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
              ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) * Real.cos (t * Real.log (n : ℝ)) =
          ∑ n ∈ Finset.Icc 2 M,
            if n ≤ N then
              ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) * Real.cos (t * Real.log (n : ℝ))
            else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext n; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [hsub_N, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      obtain ⟨hn2, hnM⟩ := Finset.mem_Icc.mp hn
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        re_natCast_cpow_neg_I_mul (by omega)]
      dsimp [δ_c, selbergRawCoeff]
      by_cases hle : n ≤ N
      · have hnot : ¬(N < n ∧ n ≤ M) := by omega
        simp [hle, hnot]
      · have hgt : N < n ∧ n ≤ M := ⟨by omega, hnM⟩
        simp [hle, hgt, hn2]
    have hre : selbergRawPoly M t - selbergRawPoly N t = (D₁ t + D₂ (2 * t) + D₃ t).re := by
      rw [hdiff_sum, primePow_sum_eq_three_parts (by simp [δ_c, selbergRawCoeff])
        (fun n hnp ↦ by simp [δ_c, selbergRawCoeff,
          ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]) M]
      congr 2; congr 1
      dsimp only [D₂, c₂]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pos := (Nat.prime_of_mem_primesLE hp).pos
      split_ifs
      · rw [cpow_prime_sq_neg_I_mul hp_pos t]
      · simp
    have hD₃_le : ‖D₃ t‖ ≤ 4 * Z32 / Real.log (N : ℝ) := by
      dsimp only [D₃]
      calc ‖∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
              (δ_c (p ^ m) : ℂ) * ((p ^ m : ℕ) : ℂ) ^ (-(Complex.I * (t : ℂ)))‖
          ≤ ∑ p ∈ Nat.primesLE M, ∑ m ∈ Finset.Icc 3 (p.log M),
              (1 / Real.log (N : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
            have hm3 := (Finset.mem_Icc.mp hm).1
            rw [norm_mul, norm_natCast_cpow_neg_I_mul (pow_pos hp_pr.pos m), mul_one,
              Complex.norm_real]
            dsimp [δ_c]
            split_ifs with hact
            · rw [abs_of_nonneg (selbergRawCoeff_nonneg _)]
              have hpm2 : 2 ≤ p ^ m := le_trans hp_pr.two_le
                (Nat.le_self_pow (by omega : m ≠ 0) p)
              have hlog_gt : Real.log (N : ℝ) < Real.log ((p ^ m : ℕ) : ℝ) :=
                Real.log_lt_log hN_pos (by exact_mod_cast hact.1)
              have hsqp : Real.sqrt ((p ^ m : ℕ) : ℝ) = (Real.sqrt (p : ℝ)) ^ m := by
                rw [Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
              dsimp [selbergRawCoeff]
              simp only [hpm2, ↓reduceIte, hsqp]
              calc (1 / Real.pi) * ArithmeticFunction.vonMangoldt (p ^ m) /
                    ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m)
                  ≤ 1 * Real.log ((p ^ m : ℕ) : ℝ) /
                      ((Real.log ((p ^ m : ℕ) : ℝ)) ^ 2 * (Real.sqrt (p : ℝ)) ^ m) := by
                    refine div_le_div_of_nonneg_right ?_ (by positivity)
                    exact mul_le_mul (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                      ArithmeticFunction.vonMangoldt_le_log ArithmeticFunction.vonMangoldt_nonneg
                      zero_le_one
                _ = (1 / Real.log ((p ^ m : ℕ) : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) := by
                    field_simp [(hlogN.trans hlog_gt).ne',
                      (pow_pos (Real.sqrt_pos.mpr hp_pos) m).ne']
                _ ≤ (1 / Real.log (N : ℝ)) * ((1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m) :=
                    mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlogN hlog_gt.le)
                      (by positivity)
            · rw [abs_zero]; positivity
        _ ≤ ∑ p ∈ Nat.primesLE M,
              (4 / Real.log (N : ℝ)) * (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hp_pr.pos
            rw [← Finset.mul_sum, hp1, Real.rpow_neg hp_pos.le,
              show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hp_pos, Real.rpow_one,
              ← Real.sqrt_eq_rpow]
            calc (1 / Real.log (N : ℝ)) *
                  ∑ m ∈ Finset.Icc 3 (p.log M), (1 : ℝ) / (Real.sqrt (p : ℝ)) ^ m
                ≤ (1 / Real.log (N : ℝ)) * (4 / ((p : ℝ) * Real.sqrt (p : ℝ))) :=
                  mul_le_mul_of_nonneg_left (sum_Icc_three_inv_sqrt_pow_le hp_pr.two_le)
                    (by positivity)
              _ = (4 / Real.log (N : ℝ)) * ((p : ℝ) * Real.sqrt (p : ℝ))⁻¹ := by ring
        _ = (4 / Real.log (N : ℝ)) *
              ∑ p ∈ Nat.primesLE M, (((p - 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (4 / Real.log (N : ℝ)) * Z32 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE M) := by
              intro x hx y hy hxy
              dsimp only at hxy
              have := (Nat.prime_of_mem_primesLE hx).pos
              have := (Nat.prime_of_mem_primesLE hy).pos
              omega
            have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) hinj
            rw [← himg]
            exact (hhas32.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
              (hhas32.tsum_eq.le.trans (le_max_right _ _))
        _ = 4 * Z32 / Real.log (N : ℝ) := by ring
    rw [hre]
    have h1 := Complex.abs_re_le_norm (D₁ t + D₂ (2 * t) + D₃ t)
    have h2 := norm_add_le (D₁ t + D₂ (2 * t)) (D₃ t)
    have h3 := norm_add_le (D₁ t) (D₂ (2 * t))
    linarith
  have hD₁_int : (∫ t in V..(2 * V), ‖D₁ t‖ ^ 2) ≤ 9 * 84 * V / (Real.log (N : ℝ)) ^ 2 := by
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE M) (q := 1) (M := M)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hM_pos (fun p ↦ (δ_c p : ℂ))
      (a := V) (b := 2 * V) (by linarith)
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hm
    have hcsq : ∑ p ∈ Nat.primesLE M, ‖(δ_c p : ℂ)‖ ^ 2 ≤ 84 / (Real.log (N : ℝ)) ^ 2 := by
      have hflt : ∑ p ∈ Nat.primesLE M, ‖(δ_c p : ℂ)‖ ^ 2 =
          ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ N < p), ‖(δ_c p : ℂ)‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs with hgt
        · rfl
        · simp [δ_c, hgt]
      rw [hflt]
      calc _ ≤ ∑ p ∈ (Nat.primesLE M).filter (fun p ↦ N < p),
            (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
            have hp_pr := Nat.prime_of_mem_primesLE hp_mem
            have hp_le := Nat.le_of_mem_primesLE hp_mem
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
            dsimp [δ_c]
            simp only [hp_gt, hp_le, and_self, ↓reduceIte, Complex.norm_real,
              Real.norm_of_nonneg (selbergRawCoeff_nonneg p)]
            dsimp [selbergRawCoeff]
            simp only [hp_pr.two_le, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
            have h1 : (1 / Real.pi) * Real.log (p : ℝ) /
                ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) ≤
                1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
              calc _ ≤ 1 * Real.log (p : ℝ) / ((Real.log (p : ℝ)) ^ 2 * Real.sqrt (p : ℝ)) := by
                    gcongr; rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
                _ = 1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ)) := by
                    field_simp [hlogp.ne', (Real.sqrt_pos.mpr hp_pos).ne']
            calc _ ≤ (1 / (Real.log (p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) h1 2
              _ = (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
                  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hp_pos.le]; ring
        _ ≤ 84 / (Real.log (N : ℝ)) ^ 2 := sum_primes_gt_inv_mul_log_sq_le hN
    calc (∫ t in V..(2 * V), ‖D₁ t‖ ^ 2)
        ≤ (2 * V - V + 2 * Real.pi * (M : ℝ)) * (84 / (Real.log (N : ℝ)) ^ 2) :=
          hm.trans (mul_le_mul_of_nonneg_left hcsq
            (add_nonneg (sub_nonneg.mpr (by linarith)) (by positivity)))
      _ ≤ (9 * V) * (84 / (Real.log (N : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hpi_bd : 2 * Real.pi * (M : ℝ) ≤ 8 * V :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hM_le_V (Nat.cast_nonneg _) (by norm_num)
          linarith
      _ = 9 * 84 * V / (Real.log (N : ℝ)) ^ 2 := by ring
  have hD₂_int : (∫ t in V..(2 * V), ‖D₂ (2 * t)‖ ^ 2) ≤
      6 * Z2 * V / (Real.log (N : ℝ)) ^ 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ ‖D₂ θ‖ ^ 2) two_ne_zero, smul_eq_mul,
      show (2 : ℝ) * (2 * V) = 4 * V by ring]
    have hm := AnalyticNumberTheory.intervalIntegral_norm_sum_prime_cpow_pow_two_mul_le
      (s := Nat.primesLE M) (q := 1) (M := M)
      (fun p hp ↦ Nat.prime_of_mem_primesLE hp)
      (fun p hp ↦ Nat.le_of_mem_primesLE hp) hM_pos c₂
      (a := 2 * V) (b := 4 * V) (by linarith)
    simp only [mul_one, pow_one, Nat.factorial_one, Nat.cast_one] at hm
    have hcsq2 : ∑ p ∈ Nat.primesLE M, ‖c₂ p‖ ^ 2 ≤ Z2 / (Real.log (N : ℝ)) ^ 2 := by
      calc ∑ p ∈ Nat.primesLE M, ‖c₂ p‖ ^ 2
          ≤ ∑ p ∈ Nat.primesLE M,
              (1 / (Real.log (N : ℝ)) ^ 2) * (((p - 1 : ℕ) : ℝ) + 1) ^ (-(2 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_pr := Nat.prime_of_mem_primesLE hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
            have hp1 : (((p - 1 : ℕ) : ℝ) + 1) = (p : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel hp_pr.pos
            rw [hp1, Real.rpow_neg hp_pos.le, Real.rpow_two]
            dsimp [c₂, δ_c]
            by_cases hL2 : 2 ≤ p.log M
            · simp only [hL2, ↓reduceIte]
              split_ifs with hact
              · rw [Complex.norm_real, Real.norm_of_nonneg (selbergRawCoeff_nonneg _)]
                have hpm2 : 2 ≤ p ^ 2 := by nlinarith [hp_pr.two_le]
                have hlog_gt : Real.log (N : ℝ) < Real.log ((p ^ 2 : ℕ) : ℝ) :=
                  Real.log_lt_log hN_pos (by exact_mod_cast hact.1)
                have hsq2 : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
                  rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
                dsimp [selbergRawCoeff]
                simp only [hpm2, ↓reduceIte, hsq2]
                have h1 : (1 / Real.pi) * ArithmeticFunction.vonMangoldt (p ^ 2) /
                    ((Real.log ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (p : ℝ)) ≤
                    (1 / Real.log (N : ℝ)) * (1 / (p : ℝ)) := by
                  calc _ ≤ 1 * Real.log ((p ^ 2 : ℕ) : ℝ) /
                          ((Real.log ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (p : ℝ)) := by
                        refine div_le_div_of_nonneg_right ?_ (by positivity)
                        exact mul_le_mul
                          (by rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi])
                          ArithmeticFunction.vonMangoldt_le_log
                          ArithmeticFunction.vonMangoldt_nonneg zero_le_one
                    _ = (1 / Real.log ((p ^ 2 : ℕ) : ℝ)) * (1 / (p : ℝ)) := by
                        field_simp [(hlogN.trans hlog_gt).ne', hp_pos.ne']
                    _ ≤ (1 / Real.log (N : ℝ)) * (1 / (p : ℝ)) :=
                        mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hlogN hlog_gt.le)
                          (by positivity)
                calc _ ≤ ((1 / Real.log (N : ℝ)) * (1 / (p : ℝ))) ^ 2 :=
                      pow_le_pow_left₀ (by positivity) h1 2
                  _ = (1 / (Real.log (N : ℝ)) ^ 2) * ((p : ℝ) ^ 2)⁻¹ := by
                      rw [mul_pow, one_div_pow, one_div_pow]; ring
              · simp only [Complex.ofReal_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                  not_false_eq_true, zero_pow]
                positivity
            · simp only [hL2, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
        _ = (1 / (Real.log (N : ℝ)) ^ 2) *
              ∑ p ∈ Nat.primesLE M, (((p - 1 : ℕ) : ℝ) + 1) ^ (-(2 : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (Real.log (N : ℝ)) ^ 2) * Z2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj : Set.InjOn (fun p : ℕ ↦ p - 1) (Nat.primesLE M) := by
              intro x hx y hy hxy
              dsimp only at hxy
              have := (Nat.prime_of_mem_primesLE hx).pos
              have := (Nat.prime_of_mem_primesLE hy).pos
              omega
            have himg := Finset.sum_image (f := fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(2 : ℝ))) hinj
            rw [← himg]
            exact (hhas2.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans
              (hhas2.tsum_eq.le.trans (le_max_right _ _))
        _ = Z2 / (Real.log (N : ℝ)) ^ 2 := by ring
    calc (2 : ℝ)⁻¹ * (∫ θ in (2 * V)..(4 * V), ‖D₂ θ‖ ^ 2)
        ≤ (2 : ℝ)⁻¹ * ((4 * V - 2 * V + 2 * Real.pi * (M : ℝ)) *
            (Z2 / (Real.log (N : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (hm.trans (mul_le_mul_of_nonneg_left hcsq2
              (add_nonneg (sub_nonneg.mpr (by linarith)) (by positivity))))
            (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * ((12 * V) * (Z2 / (Real.log (N : ℝ)) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          have hpi_bd : 2 * Real.pi * (M : ℝ) ≤ 8 * V :=
            mul_le_mul (by linarith [Real.pi_lt_four]) hM_le_V (Nat.cast_nonneg _) (by norm_num)
          linarith
      _ = 6 * Z2 * V / (Real.log (N : ℝ)) ^ 2 := by ring
  have hcD₁_pow : Continuous (fun t : ℝ ↦ ‖D₁ t‖ ^ 2) :=
    ((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).norm).pow 2
  have hcD₂_pow : Continuous (fun t : ℝ ↦ ‖D₂ (2 * t)‖ ^ 2) :=
    (((continuous_finsetSum _ fun p hp ↦
      continuous_const.mul (continuous_natCast_cpow_neg_I_mul
        (Nat.prime_of_mem_primesLE hp).pos)).comp (by fun_prop)).norm).pow 2
  have hcLHS : Continuous (fun t : ℝ ↦ |selbergRawPoly M t - selbergRawPoly N t| ^ 2) :=
    (((continuous_selbergRawPoly M).sub (continuous_selbergRawPoly N)).abs).pow 2
  have hpt_sq : ∀ t : ℝ, |selbergRawPoly M t - selbergRawPoly N t| ^ 2 ≤
      16 * (‖D₁ t‖ ^ 2 + ‖D₂ (2 * t)‖ ^ 2 + (4 * Z32 / Real.log (N : ℝ)) ^ 2) := fun t ↦ by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt t) 2
    nlinarith [sq_nonneg (‖D₁ t‖ - ‖D₂ (2 * t)‖),
      sq_nonneg (‖D₁ t‖ - 4 * Z32 / Real.log (N : ℝ)),
      sq_nonneg (‖D₂ (2 * t)‖ - 4 * Z32 / Real.log (N : ℝ))]
  have hcD₁D₂ : Continuous (fun t : ℝ ↦ ‖D₁ t‖ ^ 2 + ‖D₂ (2 * t)‖ ^ 2) :=
    hcD₁_pow.add hcD₂_pow
  have hcRHS_D : Continuous
      (fun t : ℝ ↦ ‖D₁ t‖ ^ 2 + ‖D₂ (2 * t)‖ ^ 2 + (4 * Z32 / Real.log (N : ℝ)) ^ 2) :=
    hcD₁D₂.add continuous_const
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by linarith : V ≤ 2 * V)
    (hcLHS.intervalIntegrable (μ := volume) V (2 * V))
    ((hcRHS_D.const_mul 16).intervalIntegrable (μ := volume) V (2 * V))
    fun t _ ↦ hpt_sq t
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hcD₁D₂.intervalIntegrable (μ := volume) V (2 * V))
      intervalIntegrable_const,
    intervalIntegral.integral_add (hcD₁_pow.intervalIntegrable (μ := volume) V (2 * V))
      (hcD₂_pow.intervalIntegrable (μ := volume) V (2 * V)),
    intervalIntegral.integral_const, smul_eq_mul] at hint
  calc (∫ t in V..(2 * V), |selbergRawPoly M t - selbergRawPoly N t| ^ 2)
      ≤ 16 * (9 * 84 * V / (Real.log (N : ℝ)) ^ 2 +
          6 * Z2 * V / (Real.log (N : ℝ)) ^ 2 +
          (2 * V - V) * (4 * Z32 / Real.log (N : ℝ)) ^ 2) :=
        hint.trans (mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hD₁_int hD₂_int) le_rfl) (by norm_num))
    _ = 16 * (9 * 84 + 6 * Z2 + (4 * Z32) ^ 2) * V / (Real.log (N : ℝ)) ^ 2 := by
        rw [div_pow]; ring
    _ ≤ C_diff * V / (Real.log (N : ℝ)) ^ 2 := by
        dsimp [C_diff]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith

end PaperLib.LSeries

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.LSeries.DirichletPolyMoments

import all PaperLib.NumberTheory.LSeries.RawPolyMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limiting Mean-Value Constants and Dyadic Asymptotics for Shifted `selbergRawPoly`

This module establishes the existence, strict positivity, and `O(U / Real.log U)` dyadic asymptotic
of the limiting `2l`-th moment constant of shifted prime-power cosine polynomials
`b + selbergRawPoly ⌊U ^ η⌋₊ t`.

## Main results

- `PaperLib.LSeries.exists_shifted_selbergRawPoly_moment_asymptotic`: for every shift `b : ℝ`,
  every `1 ≤ l`, and every `0 < η ≤ 1 / (8 * l)`, there exist `M_inf > 0` and `C > 0` such that
  `|(∫ t in U..(2 * U), |b + selbergRawPoly ⌊U ^ η⌋₊ t| ^ (2 * l)) - M_inf * U| ≤ C * U / log U`
  for all `100 ≤ U`.

## References

- A. Selberg, *Contributions to the theory of the Riemann zeta-function*, Arch. Math. Naturv. B
  **48** (1946), no. 5, 89–155, Theorem 9.
- E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Oxford University Press,
  1986, §14.24.
-/

public section

open ArithmeticFunction Complex Filter Finset MeasureTheory Real Set Topology
open scoped Interval

namespace PaperLib.LSeries

private noncomputable def rawHalfCoeff (b : ℝ) (n : ℕ) : ℝ :=
  if n = 1 then b / 2 else selbergRawCoeff n / 2

private def rawIdxSet (N : ℕ) : Finset (Bool × ℕ) :=
  ({false, true} : Finset Bool) ×ˢ Finset.Icc 1 N

private def rawTupSet (l N : ℕ) : Finset (Fin (2 * l) → Bool × ℕ) :=
  Fintype.piFinset fun _ : Fin (2 * l) ↦ rawIdxSet N

private def rawProdPos {l : ℕ} (w : Fin (2 * l) → Bool × ℕ) : ℕ :=
  ∏ i : Fin (2 * l), if (w i).1 then (w i).2 else 1

private def rawProdNeg {l : ℕ} (w : Fin (2 * l) → Bool × ℕ) : ℕ :=
  ∏ i : Fin (2 * l), if (w i).1 then 1 else (w i).2

private noncomputable def rawTupCoeff (b : ℝ) {l : ℕ} (w : Fin (2 * l) → Bool × ℕ) : ℝ :=
  ∏ i : Fin (2 * l), rawHalfCoeff b (w i).2

private noncomputable def rawDiagMoment (b : ℝ) (l N : ℕ) : ℝ :=
  ∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w = rawProdNeg w), rawTupCoeff b w

private lemma abs_integral_shifted_rawPoly_sub_rawDiagMoment_le (b : ℝ) (l : ℕ) {N : ℕ}
    (hN : 1 ≤ N) {U₁ U₂ : ℝ} (_hU : U₁ ≤ U₂) :
    |(∫ t in U₁..U₂, |b + selbergRawPoly N t| ^ (2 * l)) -
        rawDiagMoment b l N * (U₂ - U₁)| ≤
      2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l) := by
  have hexp_base : ∀ t : ℝ, ((b + selbergRawPoly N t : ℝ) : ℂ) =
      ∑ u ∈ rawIdxSet N, (rawHalfCoeff b u.2 : ℂ) *
        Complex.exp ((if u.1 then (1 : ℂ) else -1) *
          (Complex.I * (t : ℂ) * (Real.log (u.2 : ℝ) : ℂ))) := fun t ↦ by
    dsimp only [rawIdxSet]
    rw [Finset.sum_product]
    have hbool : ({false, true} : Finset Bool) = insert false {true} := rfl
    rw [hbool, Finset.sum_insert (by decide), Finset.sum_singleton]
    have hins1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), selbergRawPoly_def]
    simp only [Nat.cast_one, Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one, rawHalfCoeff, ↓reduceIte, Bool.false_eq_true]
    have hcos_sum :
        (∑ x ∈ Finset.Icc 2 N,
          ((if x = 1 then b / 2 else selbergRawCoeff x / 2 : ℝ) : ℂ) *
            Complex.exp ((-1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (x : ℝ) : ℂ)))) +
        (∑ x ∈ Finset.Icc 2 N,
          ((if x = 1 then b / 2 else selbergRawCoeff x / 2 : ℝ) : ℂ) *
            Complex.exp ((1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (x : ℝ) : ℂ)))) =
        ∑ x ∈ Finset.Icc 2 N,
          (((1 / Real.pi) * ArithmeticFunction.vonMangoldt x /
              ((Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) *
              Real.cos (t * Real.log (x : ℝ)) : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 := (Finset.mem_Icc.mp hn).1
      have hne1 : n ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, selbergRawCoeff, hn2]
      have hcos_c :
          Complex.exp ((-1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) +
            Complex.exp ((1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ))) =
          2 * (Real.cos (t * Real.log (n : ℝ)) : ℂ) := by
        rw [Complex.ofReal_cos, Complex.cos]
        have he1 : (-1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
            -((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have he2 : (1 : ℂ) * (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) =
            ((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [he1, he2]; ring
      rw [← mul_add, hcos_c]
      push_cast; ring
    have hb_half : ((b / 2 : ℝ) : ℂ) + ((b / 2 : ℝ) : ℂ) = (b : ℂ) := by push_cast; ring
    rw [Complex.ofReal_add, Complex.ofReal_sum]
    linear_combination -hb_half - hcos_sum
  have hexp_pow : ∀ t : ℝ, (((|b + selbergRawPoly N t| ^ (2 * l) : ℝ) : ℂ)) =
      ∑ w ∈ rawTupSet l N, (rawTupCoeff b w : ℂ) *
        Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ)) : ℂ)) := fun t ↦ by
    have habs_even : |b + selbergRawPoly N t| ^ (2 * l) = (b + selbergRawPoly N t) ^ (2 * l) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [habs_even, Complex.ofReal_pow, hexp_base t, Finset.sum_pow', rawTupSet]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_mem : ∀ i : Fin (2 * l), w i ∈ rawIdxSet N := Fintype.mem_piFinset.mp hw
    have hw_pos : ∀ i : Fin (2 * l), 1 ≤ (w i).2 := fun i ↦
      (Finset.mem_Icc.mp (Finset.mem_product.mp (hw_mem i)).2).1
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hcoeff : (∏ i : Fin (2 * l), (rawHalfCoeff b (w i).2 : ℂ)) = (rawTupCoeff b w : ℂ) := by
      dsimp [rawTupCoeff]; push_cast; rfl
    rw [hcoeff]
    congr 2
    have hlog_pos : Real.log (rawProdPos w : ℝ) =
        ∑ i : Fin (2 * l), if (w i).1 then Real.log ((w i).2 : ℝ) else 0 := by
      dsimp [rawProdPos]
      rw [Nat.cast_prod, Real.log_prod (fun i _ ↦
        Nat.cast_ne_zero.mpr (by split_ifs <;> linarith [hw_pos i]))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hlog_neg : Real.log (rawProdNeg w : ℝ) =
        ∑ i : Fin (2 * l), if (w i).1 then 0 else Real.log ((w i).2 : ℝ) := by
      dsimp [rawProdNeg]
      rw [Nat.cast_prod, Real.log_prod (fun i _ ↦
        Nat.cast_ne_zero.mpr (by split_ifs <;> linarith [hw_pos i]))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hlog_pos, hlog_neg, ← Complex.ofReal_sub, ← Finset.sum_sub_distrib, Complex.ofReal_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases (w i).1
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, Complex.ofReal_neg]
      ring
    · simp only [↓reduceIte, sub_zero]
      ring
  have hint_eq : (((∫ t in U₁..U₂, |b + selbergRawPoly N t| ^ (2 * l) : ℝ) : ℂ)) =
      ((rawDiagMoment b l N * (U₂ - U₁) : ℝ) : ℂ) +
        ∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w),
          (rawTupCoeff b w : ℂ) *
            ∫ t in U₁..U₂, Complex.exp (Complex.I * (t : ℂ) *
              ((Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ)) : ℂ)) := by
    have hc_pow : Continuous (fun t : ℝ ↦ |b + selbergRawPoly N t| ^ (2 * l)) :=
      ((continuous_const.add (continuous_selbergRawPoly N)).abs).pow (2 * l)
    have hclm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hc_pow.intervalIntegrable (μ := volume) U₁ U₂)
    dsimp only [Complex.ofRealCLM_apply] at hclm
    rw [← hclm, intervalIntegral.integral_congr fun t _ ↦ hexp_pow t,
      intervalIntegral.integral_finsetSum
        fun w _ ↦ (by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _]
    have hpart : rawTupSet l N =
        (rawTupSet l N).filter (fun w ↦ rawProdPos w = rawProdNeg w) ∪
          (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((rawTupSet l N).filter (fun w ↦ rawProdPos w = rawProdNeg w))
        ((rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    conv_lhs => rw [hpart, Finset.sum_union hdisj]
    congr 1
    · dsimp [rawDiagMoment]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have heq := (Finset.mem_filter.mp hw).2
      simp only [heq, sub_self, mul_zero, Complex.exp_zero, intervalIntegral.integral_const]
      rw [Complex.real_smul]
      push_cast; ring
    · refine Finset.sum_congr rfl fun w _ ↦ intervalIntegral.integral_const_mul _ _
  have hoff_bd : ∀ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w),
      ‖∫ t in U₁..U₂, Complex.exp (Complex.I * (t : ℂ) *
          ((Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ)) : ℂ))‖ ≤
        2 * (N : ℝ) ^ (2 * l) := by
    intro w hw
    obtain ⟨hw_in, hw_ne⟩ := Finset.mem_filter.mp hw
    have hw_mem : ∀ i : Fin (2 * l), w i ∈ rawIdxSet N := Fintype.mem_piFinset.mp hw_in
    have hP_pos : 1 ≤ rawProdPos w ∧ rawProdPos w ≤ N ^ (2 * l) := by
      dsimp [rawProdPos]
      refine ⟨Finset.one_le_prod fun i _ ↦ ?_, ?_⟩
      · split_ifs
        · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hw_mem i)).2).1
        · exact le_rfl
      · calc ∏ i : Fin (2 * l), (if (w i).1 then (w i).2 else 1)
            ≤ ∏ _i : Fin (2 * l), N := Finset.prod_le_prod fun i _ ↦ by
              split_ifs
              · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hw_mem i)).2).2
              · exact hN
          _ = N ^ (2 * l) := by simp
    have hN_pos' : 1 ≤ rawProdNeg w ∧ rawProdNeg w ≤ N ^ (2 * l) := by
      dsimp [rawProdNeg]
      refine ⟨Finset.one_le_prod fun i _ ↦ ?_, ?_⟩
      · split_ifs
        · exact le_rfl
        · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hw_mem i)).2).1
      · calc ∏ i : Fin (2 * l), (if (w i).1 then 1 else (w i).2)
            ≤ ∏ _i : Fin (2 * l), N := Finset.prod_le_prod fun i _ ↦ by
              split_ifs
              · exact hN
              · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (hw_mem i)).2).2
          _ = N ^ (2 * l) := by simp
    set ω : ℝ := Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ)
    have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (2 * l) :=
      pow_pos (by exact_mod_cast (by omega : 0 < N)) (2 * l)
    have hω_lb : 1 / (N : ℝ) ^ (2 * l) ≤ |ω| := by
      rcases lt_or_gt_of_ne hw_ne with hlt | hgt
      · have hA_pos : (0 : ℝ) < (rawProdNeg w : ℝ) := by exact_mod_cast hN_pos'.1
        have hB_pos : (0 : ℝ) < (rawProdPos w : ℝ) := by exact_mod_cast hP_pos.1
        have hAB : (rawProdPos w : ℝ) + 1 ≤ (rawProdNeg w : ℝ) := by exact_mod_cast hlt
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hA_pos hB_pos)
        rw [inv_div, Real.log_div hA_pos.ne' hB_pos.ne'] at hlog
        have hdiff_pos : 0 ≤ Real.log (rawProdNeg w : ℝ) - Real.log (rawProdPos w : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hB_pos (by linarith))
        have habs : |ω| = Real.log (rawProdNeg w : ℝ) - Real.log (rawProdPos w : ℝ) := by
          dsimp [ω]; rw [abs_sub_comm, abs_of_nonneg hdiff_pos]
        rw [habs]
        calc 1 / (N : ℝ) ^ (2 * l)
            ≤ 1 / (rawProdNeg w : ℝ) :=
              one_div_le_one_div_of_le hA_pos (by exact_mod_cast hN_pos'.2)
          _ ≤ ((rawProdNeg w : ℝ) - (rawProdPos w : ℝ)) / (rawProdNeg w : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hA_pos.le
          _ = 1 - (rawProdPos w : ℝ) / (rawProdNeg w : ℝ) := by field_simp [hA_pos.ne']
          _ ≤ Real.log (rawProdNeg w : ℝ) - Real.log (rawProdPos w : ℝ) := hlog
      · have hA_pos : (0 : ℝ) < (rawProdPos w : ℝ) := by exact_mod_cast hP_pos.1
        have hB_pos : (0 : ℝ) < (rawProdNeg w : ℝ) := by exact_mod_cast hN_pos'.1
        have hAB : (rawProdNeg w : ℝ) + 1 ≤ (rawProdPos w : ℝ) := by exact_mod_cast hgt
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hA_pos hB_pos)
        rw [inv_div, Real.log_div hA_pos.ne' hB_pos.ne'] at hlog
        have hdiff_pos : 0 ≤ Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hB_pos (by linarith))
        have habs : |ω| = Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ) := by
          dsimp [ω]; exact abs_of_nonneg hdiff_pos
        rw [habs]
        calc 1 / (N : ℝ) ^ (2 * l)
            ≤ 1 / (rawProdPos w : ℝ) :=
              one_div_le_one_div_of_le hA_pos (by exact_mod_cast hP_pos.2)
          _ ≤ ((rawProdPos w : ℝ) - (rawProdNeg w : ℝ)) / (rawProdPos w : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hA_pos.le
          _ = 1 - (rawProdNeg w : ℝ) / (rawProdPos w : ℝ) := by field_simp [hA_pos.ne']
          _ ≤ Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ) := hlog
    have hω_pos : 0 < |ω| := lt_of_lt_of_le (by positivity) hω_lb
    have hω_c_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mp hω_pos)
    let F : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ)) / (Complex.I * (ω : ℂ))
    have hF_deriv : ∀ t ∈ Set.uIcc U₁ U₂,
        HasDerivAt F (Complex.exp (Complex.I * (t : ℂ) * (ω : ℂ))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (ω : ℂ))
          (Complex.I * (ω : ℂ)) t := by
        simpa [mul_assoc, mul_comm (ω : ℂ)] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ)))
      refine (hlin.cexp.div_const (Complex.I * (ω : ℂ))).congr_deriv ?_
      field_simp [Complex.I_ne_zero, hω_c_ne]
    rw [← Complex.ofReal_sub,
      show Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ) = ω from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hF_norm : ∀ t : ℝ, ‖F t‖ = 1 / |ω| := fun t ↦ by
      dsimp [F]
      rw [norm_div, Complex.norm_exp,
        show (Complex.I * (t : ℂ) * (ω : ℂ)).re = 0 by
          rw [mul_assoc, Complex.I_mul_re, ← Complex.ofReal_mul, Complex.ofReal_im, neg_zero],
        Real.exp_zero, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖F U₂ - F U₁‖ ≤ ‖F U₂‖ + ‖F U₁‖ := norm_sub_le _ _
      _ = 2 * (1 / |ω|) := by rw [hF_norm, hF_norm]; ring
      _ ≤ 2 * (N : ℝ) ^ (2 * l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          simpa [one_div_one_div] using one_div_le_one_div_of_le (by positivity) hω_lb
  have hsum_coeff : ∑ w ∈ rawTupSet l N, |rawTupCoeff b w| ≤ (|b| + 4 * (N : ℝ)) ^ (2 * l) := by
    have hbase_le : ∑ u ∈ rawIdxSet N, |rawHalfCoeff b u.2| ≤ |b| + 4 * (N : ℝ) := by
      dsimp [rawIdxSet]
      rw [Finset.sum_product]
      have hbool : ({false, true} : Finset Bool) = insert false {true} := rfl
      rw [hbool, Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only
      have hins1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins1, Finset.sum_insert (by simp)]
      have h1_val : |rawHalfCoeff b 1| = |b| / 2 := by
        simp only [rawHalfCoeff, ↓reduceIte, abs_div]
        norm_num
      have h2_le : ∑ x ∈ Finset.Icc 2 N, |rawHalfCoeff b x| ≤ (N : ℝ) := by
        calc ∑ x ∈ Finset.Icc 2 N, |rawHalfCoeff b x|
            ≤ ∑ _x ∈ Finset.Icc 2 N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hne1 : n ≠ 1 := by linarith [(Finset.mem_Icc.mp hn).1]
              dsimp [rawHalfCoeff]
              simp only [hne1, ↓reduceIte]
              rw [abs_of_nonneg (div_nonneg (selbergRawCoeff_nonneg n) zero_le_two)]
              linarith [selbergRawCoeff_le_two n]
          _ ≤ (N : ℝ) := by
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
              exact_mod_cast (by omega : N + 1 - 2 ≤ N)
      linarith [h1_val, h2_le, Nat.cast_nonneg (α := ℝ) N]
    have hpow_le := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hbase_le (2 * l)
    rw [Finset.sum_pow'] at hpow_le
    rw [rawTupSet]
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hpow_le
    dsimp [rawTupCoeff]
    exact (Finset.abs_prod _ _).le
  have hdiff_c : (((∫ t in U₁..U₂, |b + selbergRawPoly N t| ^ (2 * l)) -
        rawDiagMoment b l N * (U₂ - U₁) : ℝ) : ℂ) =
      ∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w),
        (rawTupCoeff b w : ℂ) *
          ∫ t in U₁..U₂, Complex.exp (Complex.I * (t : ℂ) *
            ((Real.log (rawProdPos w : ℝ) - Real.log (rawProdNeg w : ℝ)) : ℂ)) := by
    rw [Complex.ofReal_sub]; linear_combination hint_eq
  have hnorm_eq := congrArg norm hdiff_c
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_eq
  rw [hnorm_eq]
  calc ‖∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w), _‖
      ≤ ∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w),
          |rawTupCoeff b w| * (2 * (N : ℝ) ^ (2 * l)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hoff_bd w hw) (abs_nonneg _)
    _ = (∑ w ∈ (rawTupSet l N).filter (fun w ↦ rawProdPos w ≠ rawProdNeg w),
          |rawTupCoeff b w|) * (2 * (N : ℝ) ^ (2 * l)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ w ∈ rawTupSet l N, |rawTupCoeff b w|) * (2 * (N : ℝ) ^ (2 * l)) :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ abs_nonneg _)) (by positivity)
    _ ≤ (|b| + 4 * (N : ℝ)) ^ (2 * l) * (2 * (N : ℝ) ^ (2 * l)) :=
        mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
    _ = 2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l) := by ring

private lemma rawDiagMoment_lower_bound (b : ℝ) {l N : ℕ} (hl : 1 ≤ l) (hN : 2 ≤ N) :
    (1 / 2 : ℝ) * (selbergRawCoeff 2 / 4) ^ (2 * l) ≤ rawDiagMoment b l N := by
  set c : ℝ := selbergRawCoeff 2 / 4
  have hc_pos : 0 < c := by dsimp [c]; linarith [selbergRawCoeff_two_pos]
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  have hpow_elem : ∀ y : ℝ, c ^ (2 * l - 1) * |y| ≤ |y| ^ (2 * l) + c ^ (2 * l) := fun y ↦ by
    have hsplit : 2 * l - 1 + 1 = 2 * l := by omega
    rcases le_total |y| c with hyc | hcy
    · have h1 : c ^ (2 * l - 1) * |y| ≤ c ^ (2 * l - 1) * c :=
        mul_le_mul_of_nonneg_left hyc (by positivity)
      rw [← pow_succ, hsplit] at h1
      linarith [pow_nonneg (abs_nonneg y) (2 * l)]
    · have h1 : c ^ (2 * l - 1) * |y| ≤ |y| ^ (2 * l - 1) * |y| :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc_pos.le hcy (2 * l - 1)) (abs_nonneg y)
      rw [← pow_succ, hsplit] at h1
      linarith [pow_nonneg hc_pos.le (2 * l)]
  let E_proj : ℝ := |b| / Real.log 2 + selbergRawCoeff 2 / (4 * Real.log 2) +
    ∑ n ∈ Finset.Icc 3 N, selbergRawCoeff n *
      (1 / (Real.log (n : ℝ) + Real.log 2) + 1 / (Real.log (n : ℝ) - Real.log 2))
  have hE_proj_nn : 0 ≤ E_proj := by
    dsimp [E_proj]
    refine add_nonneg (add_nonneg (by positivity)
      (div_nonneg selbergRawCoeff_two_pos.le (by positivity))) (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
    have hlog_gt : Real.log (2 : ℝ) < Real.log (n : ℝ) :=
      Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
    exact mul_nonneg (selbergRawCoeff_nonneg n)
      (add_nonneg (by positivity) (div_nonneg zero_le_one (by linarith)))
  have hproj_int : ∀ V : ℝ, 0 < V →
      (selbergRawCoeff 2 / 2) * V - E_proj ≤
        ∫ t in (0 : ℝ)..V, (b + selbergRawPoly N t) * Real.cos (t * Real.log 2) := by
    intro V hV
    have hcos_antideriv : ∀ ω : ℝ, ω ≠ 0 →
        |∫ t in (0 : ℝ)..V, Real.cos (t * ω)| ≤ 1 / |ω| := fun ω hω ↦ by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) V,
          HasDerivAt (fun x : ℝ ↦ Real.sin (x * ω) / ω) (Real.cos (t * ω)) t := by
        intro t _
        refine ((((hasDerivAt_id' t).mul_const ω).sin).div_const ω).congr_deriv ?_
        field_simp [hω]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous (fun t : ℝ ↦ Real.cos (t * ω))).intervalIntegrable _ _)]
      simp only [zero_mul, Real.sin_zero, zero_div, sub_zero, abs_div]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg ω)
    have hexpand : ∀ t : ℝ, (b + selbergRawPoly N t) * Real.cos (t * Real.log 2) =
        b * Real.cos (t * Real.log 2) +
          selbergRawCoeff 2 * ((1 + Real.cos (t * (2 * Real.log 2))) / 2) +
          ∑ n ∈ Finset.Icc 3 N, selbergRawCoeff n *
            ((Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
              Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2) := fun t ↦ by
      rw [selbergRawPoly_def]
      have hins2 : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins2, Finset.sum_insert (by simp), add_mul, add_mul, Finset.sum_mul]
      have hc2 : ((1 / Real.pi) * ArithmeticFunction.vonMangoldt 2 /
            ((Real.log (2 : ℝ)) ^ 2 * Real.sqrt (2 : ℝ))) *
          Real.cos (t * Real.log (2 : ℝ)) * Real.cos (t * Real.log 2) =
          selbergRawCoeff 2 * ((1 + Real.cos (t * (2 * Real.log 2))) / 2) := by
        have hsq : Real.cos (t * Real.log 2) * Real.cos (t * Real.log 2) =
            (1 + Real.cos (t * (2 * Real.log 2))) / 2 := by
          have := Real.cos_two_mul (t * Real.log 2)
          rw [show 2 * (t * Real.log 2) = t * (2 * Real.log 2) by ring] at this
          linarith [sq (Real.cos (t * Real.log 2))]
        dsimp [selbergRawCoeff]
        rw [mul_assoc, hsq]
      have hrest : ∑ n ∈ Finset.Icc 3 N,
            ((1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
              ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ))) *
              Real.cos (t * Real.log (n : ℝ)) * Real.cos (t * Real.log 2) =
          ∑ n ∈ Finset.Icc 3 N, selbergRawCoeff n *
            ((Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
              Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn2 : 2 ≤ n := by linarith [(Finset.mem_Icc.mp hn).1]
        have hprod : Real.cos (t * Real.log (n : ℝ)) * Real.cos (t * Real.log 2) =
            (Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
              Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2 := by
          have h1 := Real.cos_add (t * Real.log (n : ℝ)) (t * Real.log 2)
          have h2 := Real.cos_sub (t * Real.log (n : ℝ)) (t * Real.log 2)
          rw [← mul_add] at h1
          rw [← mul_sub] at h2
          linarith
        dsimp [selbergRawCoeff]
        simp only [hn2, ↓reduceIte, mul_assoc, hprod]
      push_cast
      rw [hc2, hrest, add_assoc]
    have hc_p1 : Continuous (fun t : ℝ ↦ b * Real.cos (t * Real.log 2)) := by fun_prop
    have hc_p2 : Continuous
        (fun t : ℝ ↦ selbergRawCoeff 2 * ((1 + Real.cos (t * (2 * Real.log 2))) / 2)) := by
      fun_prop
    have hc_p12 : Continuous (fun t : ℝ ↦ b * Real.cos (t * Real.log 2) +
        selbergRawCoeff 2 * ((1 + Real.cos (t * (2 * Real.log 2))) / 2)) := hc_p1.add hc_p2
    have hc_pterm : ∀ n : ℕ, Continuous (fun t : ℝ ↦ selbergRawCoeff n *
        ((Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
          Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2)) := fun _ ↦ by fun_prop
    have hc_psum : Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 3 N, selbergRawCoeff n *
        ((Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
          Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2)) :=
      continuous_finsetSum _ fun n _ ↦ hc_pterm n
    rw [intervalIntegral.integral_congr fun t _ ↦ hexpand t,
      intervalIntegral.integral_add (hc_p12.intervalIntegrable _ _)
        (hc_psum.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc_p1.intervalIntegrable _ _)
        (hc_p2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun n _ ↦ (hc_pterm n).intervalIntegrable _ _]
    have hb_bd : |b * ∫ t in (0 : ℝ)..V, Real.cos (t * Real.log 2)| ≤ |b| / Real.log 2 := by
      calc |b * ∫ t in (0 : ℝ)..V, Real.cos (t * Real.log 2)|
          = |b| * |∫ t in (0 : ℝ)..V, Real.cos (t * Real.log 2)| := abs_mul _ _
        _ ≤ |b| * (1 / |Real.log 2|) :=
            mul_le_mul_of_nonneg_left (hcos_antideriv _ hlog2.ne') (abs_nonneg b)
        _ = |b| / Real.log 2 := by rw [abs_of_pos hlog2]; ring
    have h2_eq : ∫ t in (0 : ℝ)..V, (1 + Real.cos (t * (2 * Real.log 2))) / 2 =
        V / 2 + (1 / 2) * ∫ t in (0 : ℝ)..V, Real.cos (t * (2 * Real.log 2)) := by
      have hlin : (fun t : ℝ ↦ (1 + Real.cos (t * (2 * Real.log 2))) / 2) =
          fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (t * (2 * Real.log 2)) := by
        ext t; ring
      rw [hlin, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    rw [h2_eq]
    have h2_err : |selbergRawCoeff 2 * ((1 / 2) * ∫ t in (0 : ℝ)..V,
        Real.cos (t * (2 * Real.log 2)))| ≤ selbergRawCoeff 2 / (4 * Real.log 2) := by
      rw [abs_mul, abs_mul, abs_of_pos selbergRawCoeff_two_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc selbergRawCoeff 2 * ((1 / 2) * |∫ t in (0 : ℝ)..V, Real.cos (t * (2 * Real.log 2))|)
          ≤ selbergRawCoeff 2 * ((1 / 2) * (1 / |2 * Real.log 2|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (hcos_antideriv _ (by positivity)) (by norm_num)) selbergRawCoeff_two_pos.le
        _ = selbergRawCoeff 2 / (4 * Real.log 2) := by
            rw [abs_of_pos (by positivity : 0 < 2 * Real.log 2)]; ring
    have hrest_err : |∑ n ∈ Finset.Icc 3 N, ∫ t in (0 : ℝ)..V,
        selbergRawCoeff n * ((Real.cos (t * (Real.log (n : ℝ) + Real.log 2)) +
          Real.cos (t * (Real.log (n : ℝ) - Real.log 2))) / 2)| ≤
        ∑ n ∈ Finset.Icc 3 N, selbergRawCoeff n *
          (1 / (Real.log (n : ℝ) + Real.log 2) + 1 / (Real.log (n : ℝ) - Real.log 2)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_gt : Real.log (2 : ℝ) < Real.log (n : ℝ) :=
        Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
      have hω1 : 0 < Real.log (n : ℝ) + Real.log 2 := by linarith
      have hω2 : 0 < Real.log (n : ℝ) - Real.log 2 := by linarith
      rw [intervalIntegral.integral_const_mul,
        show (fun a : ℝ ↦ (Real.cos (a * (Real.log (n : ℝ) + Real.log 2)) +
          Real.cos (a * (Real.log (n : ℝ) - Real.log 2))) / 2) =
          fun a : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (a * (Real.log (n : ℝ) + Real.log 2)) +
            Real.cos (a * (Real.log (n : ℝ) - Real.log 2))) by ext; ring,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        abs_mul, abs_mul, abs_of_nonneg (selbergRawCoeff_nonneg n),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc selbergRawCoeff n * ((1 / 2) * |(_ + _)|)
          ≤ selbergRawCoeff n * (1 * (|∫ t in (0 : ℝ)..V,
              Real.cos (t * (Real.log (n : ℝ) + Real.log 2))| +
            |∫ t in (0 : ℝ)..V, Real.cos (t * (Real.log (n : ℝ) - Real.log 2))|)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by norm_num) (abs_add_le _ _) (abs_nonneg _) zero_le_one)
              (selbergRawCoeff_nonneg n)
        _ ≤ selbergRawCoeff n *
              (1 / |Real.log (n : ℝ) + Real.log 2| + 1 / |Real.log (n : ℝ) - Real.log 2|) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left
              (add_le_add (hcos_antideriv _ hω1.ne') (hcos_antideriv _ hω2.ne'))
              (selbergRawCoeff_nonneg n)
        _ = selbergRawCoeff n *
              (1 / (Real.log (n : ℝ) + Real.log 2) + 1 / (Real.log (n : ℝ) - Real.log 2)) := by
            rw [abs_of_pos hω1, abs_of_pos hω2]
    have h1 := (abs_le.mp hb_bd).1
    have h2 := (abs_le.mp h2_err).1
    have h3 := (abs_le.mp hrest_err).1
    dsimp [E_proj]
    linarith
  let E_off : ℝ := 2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l)
  have hE_off_nn : 0 ≤ E_off := by dsimp [E_off]; positivity
  let V : ℝ := max 1 ((4 * E_off + 4 * c ^ (2 * l - 1) * E_proj) / c ^ (2 * l))
  have hV_pos : 0 < V := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1 := (abs_le.mp (abs_integral_shifted_rawPoly_sub_rawDiagMoment_le b l
    (by omega : 1 ≤ N) hV_pos.le)).2
  rw [sub_zero] at h1
  have h2 := hproj_int V hV_pos
  have hc_abs_pow : Continuous (fun t : ℝ ↦ |b + selbergRawPoly N t| ^ (2 * l)) :=
    ((continuous_const.add (continuous_selbergRawPoly N)).abs).pow (2 * l)
  have hc_abs_add : Continuous (fun t : ℝ ↦ |b + selbergRawPoly N t| ^ (2 * l) + c ^ (2 * l)) :=
    hc_abs_pow.add continuous_const
  have hc_lhs_proj : Continuous
      (fun t : ℝ ↦ (b + selbergRawPoly N t) * Real.cos (t * Real.log 2)) :=
    (continuous_const.add (continuous_selbergRawPoly N)).mul (by fun_prop)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hV_pos.le
    ((hc_lhs_proj.const_mul (c ^ (2 * l - 1))).intervalIntegrable (μ := volume) 0 V)
    (hc_abs_add.intervalIntegrable (μ := volume) 0 V)
    fun t _ ↦ by
      have hcos_le : (b + selbergRawPoly N t) * Real.cos (t * Real.log 2) ≤
          |b + selbergRawPoly N t| := by
        calc (b + selbergRawPoly N t) * Real.cos (t * Real.log 2)
            ≤ |(b + selbergRawPoly N t) * Real.cos (t * Real.log 2)| := le_abs_self _
          _ = |b + selbergRawPoly N t| * |Real.cos (t * Real.log 2)| := abs_mul _ _
          _ ≤ |b + selbergRawPoly N t| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
          _ = |b + selbergRawPoly N t| := mul_one _
      exact (mul_le_mul_of_nonneg_left hcos_le (by positivity)).trans
        (hpow_elem (b + selbergRawPoly N t))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc_abs_pow.intervalIntegrable (μ := volume) 0 V)
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have hV_err : 4 * E_off + 4 * c ^ (2 * l - 1) * E_proj ≤ c ^ (2 * l) * V := by
    have hmax : (4 * E_off + 4 * c ^ (2 * l - 1) * E_proj) / c ^ (2 * l) ≤ V := le_max_right _ _
    have hm := (div_le_iff₀ (pow_pos hc_pos (2 * l))).mp hmax
    linarith
  have hc_ident : c ^ (2 * l - 1) * (selbergRawCoeff 2 / 2) = 2 * c ^ (2 * l) := by
    have hsplit : 2 * l - 1 + 1 = 2 * l := by omega
    have hsc : selbergRawCoeff 2 / 2 = 2 * c := by dsimp [c]; ring
    rw [hsc, mul_comm _ (2 * c), mul_assoc, ← pow_succ', hsplit]
  have hcomb : 2 * c ^ (2 * l) * V - c ^ (2 * l - 1) * E_proj ≤
      rawDiagMoment b l N * V + E_off + c ^ (2 * l) * V := by
    have h2m := mul_le_mul_of_nonneg_left h2 (pow_nonneg hc_pos.le (2 * l - 1))
    rw [mul_sub, ← mul_assoc, hc_ident] at h2m
    dsimp [E_off] at h1 ⊢
    linarith
  have hV_ineq : (1 / 2 : ℝ) * c ^ (2 * l) * V ≤ rawDiagMoment b l N * V := by
    have hcV_nn : 0 ≤ c ^ (2 * l) * V := by positivity
    linarith
  exact le_of_mul_le_mul_right hV_ineq hV_pos

/-- **Limiting even-moment constant and dyadic `[U, 2U]` asymptotic for shifted `selbergRawPoly`**:
for every shift `b : ℝ`, every `1 ≤ l`, and every `0 < η ≤ 1 / (8 * l)`, there exist `M_inf > 0`
and `C > 0` such that for all `100 ≤ U`,
`|(∫ t in U..(2 * U), |b + selbergRawPoly ⌊U ^ η⌋₊ t| ^ (2 * l)) - M_inf * U| ≤
  C * U / Real.log U`. -/
theorem exists_shifted_selbergRawPoly_moment_asymptotic (b : ℝ) {l : ℕ} (hl : 1 ≤ l) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / (8 * (l : ℝ))) :
    ∃ M_inf C : ℝ, 0 < M_inf ∧ 0 < C ∧ ∀ U : ℝ, 100 ≤ U →
      |(∫ t in U..(2 * U), |b + selbergRawPoly ⌊U ^ η⌋₊ t| ^ (2 * l)) - M_inf * U| ≤
        C * U / Real.log U := by
  obtain ⟨C_mom, hC_mom, hmom⟩ :=
    exists_shifted_selbergRawPoly_uniform_even_moment b (2 * l - 1)
  obtain ⟨C_dsq, hC_dsq, hdsq⟩ := exists_selbergRawPoly_diff_sq_moment_le
  let C_cau : ℝ := (2 * l : ℝ) * (C_dsq / 2 + (2 : ℝ) ^ (4 * l) * C_mom) + 2
  have hcau_diff : ∀ {N M : ℕ}, 2 ≤ N → N ≤ M →
      |rawDiagMoment b l M - rawDiagMoment b l N| ≤ C_cau / Real.log (N : ℝ) := by
    intro N M hN hNM
    have hM2 : 2 ≤ M := hN.trans hNM
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    let E_M : ℝ := 2 * (|b| + 4 * (M : ℝ)) ^ (2 * l) * (M : ℝ) ^ (2 * l)
    let E_N : ℝ := 2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l)
    let V : ℝ := max ((M : ℝ) ^ (4 * l)) ((E_M + E_N + 1) * Real.log (N : ℝ))
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have hV_ge_M4l : (M : ℝ) ^ (4 * l) ≤ V := le_max_left _ _
    have hV_pos : 0 < V := lt_of_lt_of_le (by positivity) hV_ge_M4l
    have hV_ge_M2 : (M : ℝ) ^ 2 ≤ V :=
      (pow_le_pow_right₀ hM_ge1 (by omega : 2 ≤ 4 * l)).trans hV_ge_M4l
    have hV_ge_Mm : (M : ℝ) ^ (2 * (2 * l - 1)) ≤ V :=
      (pow_le_pow_right₀ hM_ge1 (by omega : 2 * (2 * l - 1) ≤ 4 * l)).trans hV_ge_M4l
    have hV_ge_Nm : (N : ℝ) ^ (2 * (2 * l - 1)) ≤ V :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNM) _).trans hV_ge_Mm
    have hoff_M := abs_integral_shifted_rawPoly_sub_rawDiagMoment_le b l (N := M) (by omega)
      (by linarith : V ≤ 2 * V)
    have hoff_N := abs_integral_shifted_rawPoly_sub_rawDiagMoment_le b l (N := N) (by omega)
      (by linarith : V ≤ 2 * V)
    rw [show 2 * V - V = V by ring] at hoff_M hoff_N
    have hpow_diff_pt : ∀ x y : ℝ,
        |(|x| ^ (2 * l) - |y| ^ (2 * l))| ≤
          (2 * l : ℝ) * |x - y| * (|x| ^ (2 * l - 1) + |y| ^ (2 * l - 1)) := fun x y ↦ by
      have hmvt_nat : ∀ (n : ℕ) (u v : ℝ), 0 ≤ u → u ≤ v →
          v ^ n - u ^ n ≤ (n : ℝ) * (v - u) * v ^ (n - 1) := by
        intro n u v hu huv
        induction n with
        | zero => simp
        | succ k ih =>
          rcases k with _ | k
          · simp
          · have hv : 0 ≤ v := hu.trans huv
            have hsplit : v ^ (k + 2) - u ^ (k + 2) =
                v * (v ^ (k + 1) - u ^ (k + 1)) + (v - u) * u ^ (k + 1) := by ring
            have h1 : v * (v ^ (k + 1) - u ^ (k + 1)) ≤
                v * (((k + 1 : ℕ) : ℝ) * (v - u) * v ^ k) :=
              mul_le_mul_of_nonneg_left ih hv
            have h2 : (v - u) * u ^ (k + 1) ≤ (v - u) * v ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv (k + 1)) (sub_nonneg.mpr huv)
            rw [hsplit, Nat.add_sub_cancel]
            push_cast at h1 ⊢
            calc v * (v ^ (k + 1) - u ^ (k + 1)) + (v - u) * u ^ (k + 1)
                ≤ v * (((k : ℝ) + 1) * (v - u) * v ^ k) + (v - u) * v ^ (k + 1) :=
                  add_le_add h1 h2
              _ = ((k : ℝ) + 1 + 1) * (v - u) * v ^ (k + 1) := by rw [pow_succ]; ring
      have hmvt : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
          v ^ (2 * l) - u ^ (2 * l) ≤
            (2 * l : ℝ) * (v - u) * (u ^ (2 * l - 1) + v ^ (2 * l - 1)) := by
        intro u v hu huv
        have h1 := hmvt_nat (2 * l) u v hu huv
        push_cast at h1
        calc v ^ (2 * l) - u ^ (2 * l)
            ≤ (2 * l : ℝ) * (v - u) * v ^ (2 * l - 1) := h1
          _ ≤ (2 * l : ℝ) * (v - u) * (u ^ (2 * l - 1) + v ^ (2 * l - 1)) :=
              mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hu (2 * l - 1)])
                (mul_nonneg (by positivity) (sub_nonneg.mpr huv))
      rcases le_total |x| |y| with hxy | hyx
      · rw [abs_sub_comm (|x| ^ _),
        abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hxy _))]
        exact (hmvt |x| |y| (abs_nonneg _) hxy).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (by linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y]) (by positivity))
            (by positivity))
      · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hyx _))]
        have hm := hmvt |y| |x| (abs_nonneg _) hyx
        rw [add_comm (|y| ^ _) (|x| ^ _)] at hm
        exact hm.trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub x y) (by positivity))
            (by positivity))
    let L : ℝ := Real.log (N : ℝ)
    have hL_pos : 0 < L := hlogN
    let f_M : ℝ → ℝ := fun t ↦ b + selbergRawPoly M t
    let f_N : ℝ → ℝ := fun t ↦ b + selbergRawPoly N t
    have hpt_amgm : ∀ t : ℝ,
        |(|f_M t| ^ (2 * l) - |f_N t| ^ (2 * l))| ≤
          (2 * l : ℝ) * ((L / 2) * |selbergRawPoly M t - selbergRawPoly N t| ^ 2 +
            (2 : ℝ) ^ (4 * l - 1) * (1 / L) *
              (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1)))) := fun t ↦ by
      have hsub : f_M t - f_N t = selbergRawPoly M t - selbergRawPoly N t := by
        dsimp [f_M, f_N]; ring
      have h1 := hpow_diff_pt (f_M t) (f_N t)
      rw [hsub] at h1
      set A : ℝ := |selbergRawPoly M t - selbergRawPoly N t|
      set B : ℝ := |f_M t| ^ (2 * l - 1) + |f_N t| ^ (2 * l - 1)
      have ham : A * B ≤ (L / 2) * A ^ 2 + (1 / (2 * L)) * B ^ 2 := by
        have h2L : 0 < 2 * L := by positivity
        have hmul_le : 2 * L * (A * B) ≤ L ^ 2 * A ^ 2 + B ^ 2 := by
          nlinarith [sq_nonneg (L * A - B)]
        calc A * B = (2 * L * (A * B)) / (2 * L) := by field_simp [hL_pos.ne']
          _ ≤ (L ^ 2 * A ^ 2 + B ^ 2) / (2 * L) := div_le_div_of_nonneg_right hmul_le h2L.le
          _ = (L / 2) * A ^ 2 + (1 / (2 * L)) * B ^ 2 := by field_simp [hL_pos.ne']
      have hB2 : B ^ 2 ≤ 2 * (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1))) := by
        have hsq_sub := sq_nonneg (|f_M t| ^ (2 * l - 1) - |f_N t| ^ (2 * l - 1))
        have hp1 : (|f_M t| ^ (2 * l - 1)) ^ 2 = |f_M t| ^ (2 * (2 * l - 1)) := by
          rw [← pow_mul, mul_comm (2 * l - 1) 2]
        have hp2 : (|f_N t| ^ (2 * l - 1)) ^ 2 = |f_N t| ^ (2 * (2 * l - 1)) := by
          rw [← pow_mul, mul_comm (2 * l - 1) 2]
        dsimp [B]
        nlinarith [hp1, hp2]
      have h2_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (4 * l - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (4 * l - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hB_term : (1 / (2 * L)) * B ^ 2 ≤
          (2 : ℝ) ^ (4 * l - 1) * (1 / L) *
            (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1))) := by
        calc (1 / (2 * L)) * B ^ 2
            ≤ (1 / (2 * L)) *
                (2 * (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1)))) :=
              mul_le_mul_of_nonneg_left hB2 (by positivity)
          _ = 1 * (1 / L) * (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1))) := by
              field_simp [hL_pos.ne']
          _ ≤ (2 : ℝ) ^ (4 * l - 1) * (1 / L) *
                (|f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [h2_pow]) (by positivity))
                (by positivity)
      exact h1.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (ham.trans (add_le_add le_rfl hB_term)) (by positivity))
    have hcfM : Continuous f_M := continuous_const.add (continuous_selbergRawPoly M)
    have hcfN : Continuous f_N := continuous_const.add (continuous_selbergRawPoly N)
    have hcfM_pow : Continuous (fun t : ℝ ↦ |f_M t| ^ (2 * l)) := (hcfM.abs).pow (2 * l)
    have hcfN_pow : Continuous (fun t : ℝ ↦ |f_N t| ^ (2 * l)) := (hcfN.abs).pow (2 * l)
    have hcfM_m : Continuous (fun t : ℝ ↦ |f_M t| ^ (2 * (2 * l - 1))) :=
      (hcfM.abs).pow (2 * (2 * l - 1))
    have hcfN_m : Continuous (fun t : ℝ ↦ |f_N t| ^ (2 * (2 * l - 1))) :=
      (hcfN.abs).pow (2 * (2 * l - 1))
    have hc_diff_pow : Continuous (fun t : ℝ ↦ |f_M t| ^ (2 * l) - |f_N t| ^ (2 * l)) :=
      hcfM_pow.sub hcfN_pow
    have hc_rhs1 : Continuous (fun t : ℝ ↦ |selbergRawPoly M t - selbergRawPoly N t| ^ 2) :=
      (((continuous_selbergRawPoly M).sub (continuous_selbergRawPoly N)).abs).pow 2
    have hc_rhs2 : Continuous (fun t : ℝ ↦
        |f_M t| ^ (2 * (2 * l - 1)) + |f_N t| ^ (2 * (2 * l - 1))) :=
      hcfM_m.add hcfN_m
    have hint_diff : |(∫ t in V..(2 * V), |f_M t| ^ (2 * l)) -
          (∫ t in V..(2 * V), |f_N t| ^ (2 * l))| ≤
        (2 * l : ℝ) * (C_dsq / 2 + (2 : ℝ) ^ (4 * l) * C_mom) * V / L := by
      rw [← intervalIntegral.integral_sub (hcfM_pow.intervalIntegrable (μ := volume) _ _)
        (hcfN_pow.intervalIntegrable (μ := volume) _ _)]
      have habs_int := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith : V ≤ 2 * V) (f := fun t : ℝ ↦ |f_M t| ^ (2 * l) - |f_N t| ^ (2 * l))
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : V ≤ 2 * V)
        (hc_diff_pow.abs.intervalIntegrable (μ := volume) V (2 * V))
        ((((hc_rhs1.const_mul (L / 2)).add
          (hc_rhs2.const_mul ((2 : ℝ) ^ (4 * l - 1) * (1 / L)))).const_mul
            (2 * l : ℝ)).intervalIntegrable (μ := volume) V (2 * V))
        fun t _ ↦ by dsimp only [Pi.add_apply]; exact hpt_amgm t
      rw [intervalIntegral.integral_const_mul] at hmono
      dsimp only [Pi.add_apply] at hmono
      rw [intervalIntegral.integral_add ((hc_rhs1.const_mul _).intervalIntegrable (μ := volume) _ _)
          ((hc_rhs2.const_mul _).intervalIntegrable (μ := volume) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hcfM_m.intervalIntegrable (μ := volume) _ _)
          (hcfN_m.intervalIntegrable (μ := volume) _ _)] at hmono
      have hdsq_V := hdsq hN hNM hV_ge_M2
      have hmom_M := hmom hM2 hV_ge_Mm
      have hmom_N := hmom hN hV_ge_Nm
      have hpow_2 : (2 : ℝ) ^ (4 * l - 1) * 2 = (2 : ℝ) ^ (4 * l) := by
        rw [← pow_succ, show 4 * l - 1 + 1 = 4 * l by omega]
      calc |(∫ t in V..(2 * V), |f_M t| ^ (2 * l) - |f_N t| ^ (2 * l))|
          ≤ (2 * l : ℝ) * ((L / 2) * (C_dsq * V / L ^ 2) +
              (2 : ℝ) ^ (4 * l - 1) * (1 / L) * (C_mom * V + C_mom * V)) :=
            (habs_int.trans hmono).trans (mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdsq_V (by positivity))
                (mul_le_mul_of_nonneg_left (add_le_add hmom_M hmom_N) (by positivity)))
              (by positivity))
        _ = (2 * l : ℝ) * (C_dsq / 2 + (2 : ℝ) ^ (4 * l) * C_mom) * V / L := by
            rw [← hpow_2]; field_simp [hL_pos.ne']; ring
    have hV_lb : (E_M + E_N) * L ≤ V := by
      have : (E_M + E_N + 1) * L ≤ V := le_max_right _ _
      linarith
    have htot_V : |rawDiagMoment b l M - rawDiagMoment b l N| * V ≤ (C_cau / L) * V := by
      set d_M : ℝ := (∫ t in V..(2 * V), |f_M t| ^ (2 * l)) - rawDiagMoment b l M * V
      set d_N : ℝ := (∫ t in V..(2 * V), |f_N t| ^ (2 * l)) - rawDiagMoment b l N * V
      set d_MN : ℝ := (∫ t in V..(2 * V), |f_M t| ^ (2 * l)) -
        (∫ t in V..(2 * V), |f_N t| ^ (2 * l))
      have htri : |rawDiagMoment b l M * V - rawDiagMoment b l N * V| ≤
          |d_M| + |d_N| + |d_MN| := by
        have h_id : rawDiagMoment b l M * V - rawDiagMoment b l N * V = (-d_M + d_N) + d_MN := by
          dsimp [d_M, d_N, d_MN]; ring
        rw [h_id]
        exact (abs_add_le (-d_M + d_N) d_MN).trans
          (add_le_add ((abs_add_le (-d_M) d_N).trans (by rw [abs_neg])) le_rfl)
      have habs_V : |rawDiagMoment b l M * V - rawDiagMoment b l N * V| =
          |rawDiagMoment b l M - rawDiagMoment b l N| * V := by
        rw [← sub_mul, abs_mul, abs_of_pos hV_pos]
      rw [← habs_V]
      have hEM_EN : E_M + E_N ≤ V / L := (le_div_iff₀ hL_pos).mpr hV_lb
      dsimp [d_M, d_N, d_MN, E_M, E_N, f_M, f_N] at hoff_M hoff_N htri hint_diff ⊢
      calc |rawDiagMoment b l M * V - rawDiagMoment b l N * V|
          ≤ E_M + E_N + (2 * l : ℝ) * (C_dsq / 2 + (2 : ℝ) ^ (4 * l) * C_mom) * V / L :=
            htri.trans (add_le_add (add_le_add hoff_M hoff_N) hint_diff)
        _ ≤ V / L + (2 * l : ℝ) * (C_dsq / 2 + (2 : ℝ) ^ (4 * l) * C_mom) * V / L :=
            add_le_add hEM_EN le_rfl
        _ ≤ (C_cau / L) * V := by
            dsimp [C_cau]
            rw [← add_div, div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ hL_pos.le
            linarith
    exact le_of_mul_le_mul_right htot_V hV_pos
  have hcau_seq : CauchySeq (fun n : ℕ ↦ rawDiagMoment b l (n + 2)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend0 : Tendsto (fun n : ℕ ↦ C_cau / Real.log ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
    obtain ⟨K, hK⟩ := (htend0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact (hcau_diff (by omega) (by omega)).trans_lt (hK m hm)
    · exact (hcau_diff (by omega) (by omega)).trans_lt (hK n hn)
  obtain ⟨M_inf, hM_tend⟩ := cauchySeq_tendsto_of_complete hcau_seq
  have hM_pos : 0 < M_inf := by
    have hlb : (1 / 2 : ℝ) * (selbergRawCoeff 2 / 4) ^ (2 * l) ≤ M_inf :=
      ge_of_tendsto' hM_tend fun n ↦ rawDiagMoment_lower_bound b hl (by omega)
    exact lt_of_lt_of_le
      (mul_pos (by norm_num) (pow_pos (div_pos selbergRawCoeff_two_pos (by norm_num)) (2 * l))) hlb
  have hM_rate : ∀ {N : ℕ}, 2 ≤ N →
      |rawDiagMoment b l N - M_inf| ≤ C_cau / Real.log (N : ℝ) := by
    intro N hN
    have ht_dist : Tendsto (fun m : ℕ ↦ |rawDiagMoment b l (m + 2) - rawDiagMoment b l N|)
        atTop (𝓝 |M_inf - rawDiagMoment b l N|) :=
      (hM_tend.sub_const _).abs
    rw [abs_sub_comm]
    refine le_of_tendsto ht_dist ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact hcau_diff hN (by omega)
  let U₀ : ℝ := max 100 (Real.exp (2 / η))
  let C_small : ℝ := (2 * (|b| + 4 * U₀) ^ (2 * l) * U₀ ^ (2 * l) +
    (|b| + 4 * U₀) ^ (2 * l) * U₀ + M_inf * U₀) * Real.log U₀
  let C_big : ℝ := 2 * (|b| + 4) ^ (2 * l) + 2 * C_cau / η + 1
  let C_fin : ℝ := max C_small C_big + 1
  refine ⟨M_inf, C_fin, hM_pos, by positivity, fun U hU ↦ ?_⟩
  have hU_pos : 0 < U := by linarith
  have hlogU : 0 < Real.log U := Real.log_pos (by linarith)
  by_cases hU_big : U₀ ≤ U
  · have hexp_le : Real.exp (2 / η) ≤ U := (le_max_right 100 _).trans hU_big
    have hlog_Uη : 2 ≤ η * Real.log U := by
      have := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp, div_le_iff₀ hη0] at this
      linarith
    have hUη_ge4 : 4 ≤ U ^ η := by
      rw [Real.rpow_def_of_pos hU_pos]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ zero_le_two he1 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (Real.log U * η) := Real.exp_le_exp.mpr (by linarith)
    set N : ℕ := ⌊U ^ η⌋₊
    have hN_ge4 : 4 ≤ N := Nat.le_floor hUη_ge4
    have hN_le : (N : ℝ) ≤ U ^ η := Nat.floor_le (by positivity)
    have hN_gt : U ^ η / 2 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (U ^ η)
      linarith
    have hlogN_ge : (η / 2) * Real.log U ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hN_gt
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hU_pos] at h1
      have hlog2_lt : Real.log 2 ≤ 1 :=
        (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
      linarith
    have hoff := abs_integral_shifted_rawPoly_sub_rawDiagMoment_le b l (by omega : 1 ≤ N)
      (by linarith : U ≤ 2 * U)
    rw [show 2 * U - U = U by ring] at hoff
    have hrate := hM_rate (N := N) (by omega)
    have hoff_U : 2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l) ≤
        2 * (|b| + 4) ^ (2 * l) * U / Real.log U := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      have hbN : |b| + 4 * (N : ℝ) ≤ (|b| + 4) * (N : ℝ) := by nlinarith [abs_nonneg b, hN1]
      have hN4l : (N : ℝ) ^ (4 * l) ≤ U ^ (1 / 2 : ℝ) := by
        calc (N : ℝ) ^ (4 * l) ≤ (U ^ η) ^ (4 * l) := pow_le_pow_left₀ (by positivity) hN_le _
          _ = U ^ (η * (4 * l : ℕ)) := (Real.rpow_mul_natCast hU_pos.le η (4 * l)).symm
          _ ≤ U ^ (1 / 2 : ℝ) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
              have := (le_div_iff₀ (by positivity : 0 < 8 * (l : ℝ))).mp hη1
              push_cast; linarith
      have hsqrt_U : U ^ (1 / 2 : ℝ) * Real.log U ≤ U := by
        have hsq : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by
          rw [← Real.rpow_add hU_pos]; norm_num
        have hy_ge : 10 ≤ U ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          calc (10 : ℝ) = Real.sqrt (10 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt U := Real.sqrt_le_sqrt (by linarith)
        have hly := Real.log_le_sub_one_of_pos (by linarith : 0 < U ^ (1 / 2 : ℝ) / 2)
        rw [Real.log_div (by linarith) two_ne_zero, Real.log_rpow hU_pos] at hly
        have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
        have hlogU_le : Real.log U ≤ U ^ (1 / 2 : ℝ) := by linarith
        calc U ^ (1 / 2 : ℝ) * Real.log U ≤ U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hlogU_le (by positivity)
          _ = U := hsq
      calc 2 * (|b| + 4 * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l)
          ≤ 2 * ((|b| + 4) * (N : ℝ)) ^ (2 * l) * (N : ℝ) ^ (2 * l) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbN _) zero_le_two)
              (by positivity)
        _ = 2 * (|b| + 4) ^ (2 * l) * (N : ℝ) ^ (4 * l) := by
            rw [mul_pow, show 4 * l = 2 * l + 2 * l by ring, pow_add]; ring
        _ ≤ 2 * (|b| + 4) ^ (2 * l) * U ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hN4l (by positivity)
        _ ≤ 2 * (|b| + 4) ^ (2 * l) * (U / Real.log U) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ hlogU).mpr hsqrt_U) (by positivity)
        _ = 2 * (|b| + 4) ^ (2 * l) * U / Real.log U := by ring
    have hrate_U : |rawDiagMoment b l N - M_inf| * U ≤ (2 * C_cau / η) * U / Real.log U := by
      calc |rawDiagMoment b l N - M_inf| * U
          ≤ (C_cau / Real.log (N : ℝ)) * U := mul_le_mul_of_nonneg_right hrate hU_pos.le
        _ ≤ (C_cau / ((η / 2) * Real.log U)) * U :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hlogN_ge) hU_pos.le
        _ = (2 * C_cau / η) * U / Real.log U := by field_simp [hη0.ne', hlogU.ne']
    have htri : |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) - M_inf * U| ≤
        |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) - rawDiagMoment b l N * U| +
          |rawDiagMoment b l N - M_inf| * U := by
      calc |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) - M_inf * U|
          = |((∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) -
              rawDiagMoment b l N * U) + (rawDiagMoment b l N - M_inf) * U| := by congr 1; ring
        _ ≤ |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) -
              rawDiagMoment b l N * U| + |(rawDiagMoment b l N - M_inf) * U| := abs_add_le _ _
        _ = |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) -
              rawDiagMoment b l N * U| + |rawDiagMoment b l N - M_inf| * U := by
            rw [abs_mul, abs_of_pos hU_pos]
    calc |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) - M_inf * U|
        ≤ 2 * (|b| + 4) ^ (2 * l) * U / Real.log U + (2 * C_cau / η) * U / Real.log U :=
          htri.trans (add_le_add (hoff.trans hoff_U) hrate_U)
      _ ≤ C_big * U / Real.log U := by
          dsimp [C_big]
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ hlogU.le
          nlinarith
      _ ≤ C_fin * U / Real.log U := by
          refine div_le_div_of_nonneg_right ?_ hlogU.le
          have : C_big ≤ C_fin := (le_max_right _ _).trans (by linarith)
          nlinarith
  · push Not at hU_big
    set N : ℕ := ⌊U ^ η⌋₊
    have hUη_le_U : U ^ η ≤ U₀ := by
      have h1 : U ^ η ≤ U ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith)
          (hη1.trans (by
            have : (1 : ℝ) ≤ 8 * (l : ℝ) := by
              have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
              linarith
            exact div_le_one_of_le₀ this (by positivity)))
      rw [Real.rpow_one] at h1
      exact h1.trans hU_big.le
    have hN_le_U₀ : (N : ℝ) ≤ U₀ := (Nat.floor_le (by positivity)).trans hUη_le_U
    have hpt_bd : ∀ t : ℝ, |b + selbergRawPoly N t| ≤ |b| + 4 * U₀ := fun t ↦ by
      rw [selbergRawPoly_def]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      calc |∑ n ∈ Finset.Icc 2 N, _|
          ≤ ∑ n ∈ Finset.Icc 2 N, (2 : ℝ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
            have hn2 := (Finset.mem_Icc.mp hn).1
            have hrc : (1 / Real.pi) * ArithmeticFunction.vonMangoldt n /
                ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (n : ℝ)) = selbergRawCoeff n := by
              dsimp [selbergRawCoeff]; simp [hn2]
            rw [hrc, abs_mul, abs_of_nonneg (selbergRawCoeff_nonneg n)]
            exact (mul_le_of_le_one_right (selbergRawCoeff_nonneg n)
              (Real.abs_cos_le_one _)).trans (selbergRawCoeff_le_two n)
        _ ≤ 4 * U₀ := by
            simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
            have : ((N + 1 - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (by omega : N + 1 - 2 ≤ N)
            linarith [hN_le_U₀]
    have hint_bd : |∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)| ≤
        (|b| + 4 * U₀) ^ (2 * l) * U₀ := by
      have hc : Continuous (fun t : ℝ ↦ |b + selbergRawPoly N t| ^ (2 * l)) :=
        ((continuous_const.add (continuous_selbergRawPoly N)).abs).pow (2 * l)
      have hnn : 0 ≤ ∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l) :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      rw [abs_of_nonneg hnn]
      calc (∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l))
          ≤ ∫ _t in U..(2 * U), (|b| + 4 * U₀) ^ (2 * l) :=
            intervalIntegral.integral_mono_on (μ := volume) (by linarith)
              (hc.intervalIntegrable (μ := volume) _ _)
              intervalIntegrable_const fun t _ ↦
                pow_le_pow_left₀ (abs_nonneg _) (hpt_bd t) (2 * l)
        _ = (2 * U - U) * (|b| + 4 * U₀) ^ (2 * l) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ (|b| + 4 * U₀) ^ (2 * l) * U₀ := by
            nlinarith [pow_nonneg (by linarith [abs_nonneg b] : 0 ≤ |b| + 4 * U₀) (2 * l)]
    have hlog_le : Real.log U ≤ Real.log U₀ := Real.log_le_log hU_pos hU_big.le
    calc |(∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)) - M_inf * U|
        ≤ |∫ t in U..(2 * U), |b + selbergRawPoly N t| ^ (2 * l)| + M_inf * U :=
          (abs_sub _ _).trans (by rw [abs_of_pos (mul_pos hM_pos hU_pos)])
      _ ≤ (|b| + 4 * U₀) ^ (2 * l) * U₀ + M_inf * U₀ :=
          add_le_add hint_bd (mul_le_mul_of_nonneg_left hU_big.le hM_pos.le)
      _ ≤ C_small / Real.log U₀ := by
          dsimp [C_small]
          rw [mul_div_cancel_right₀ _ (Real.log_pos (lt_of_lt_of_le (by norm_num)
            (le_max_left 100 _))).ne']
          have hpos_extra : 0 ≤ 2 * (|b| + 4 * U₀) ^ (2 * l) * U₀ ^ (2 * l) :=
            mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (by linarith [abs_nonneg b]) (2 * l)))
              (pow_nonneg (by linarith : 0 ≤ U₀) (2 * l))
          linarith
      _ ≤ C_small * U / Real.log U := by
          have hC_sm_nn : 0 ≤ C_small := by
            dsimp [C_small]
            exact mul_nonneg (by positivity)
              (Real.log_nonneg (le_trans (by norm_num) (le_max_left 100 _)))
          calc C_small / Real.log U₀ ≤ C_small / Real.log U :=
                div_le_div_of_nonneg_left hC_sm_nn hlogU hlog_le
            _ ≤ C_small * U / Real.log U := by
                refine div_le_div_of_nonneg_right ?_ hlogU.le
                nlinarith
      _ ≤ C_fin * U / Real.log U := by
          refine div_le_div_of_nonneg_right ?_ hlogU.le
          have : C_small ≤ C_fin := (le_max_left _ _).trans (by linarith)
          nlinarith

end PaperLib.LSeries

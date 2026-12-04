module

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Combinatorics.SimpleGraph.EquitableColoring
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Combinatorics.Hall.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Alon–Füredi Spanning Subgraph Containment in `G(V, p)`

This module establishes the **Alon–Füredi spanning subgraph theorem** (1992) for the binomial
Erdős–Rényi random graph `G(V, p)` (`SimpleGraph.binomialRandom V p`) over any finite vertex
type `V`:

1. **Spanning subgraph probability bounds**: if `H : SimpleGraph V` has maximum degree `≤ d`,
   `(d ^ 2 + 1) ^ 2 < Fintype.card V`, and
   `10 * Real.log (Fintype.card V / (d ^ 2 + 1)) / (Fintype.card V / (d ^ 2 + 1)) < (p : ℝ) ^ d`,
   then `(G(V, p)).real {G : SimpleGraph V | ¬ (H ⊑ G)} < (Fintype.card V : ℝ)⁻¹` and equivalently
   `1 - (Fintype.card V : ℝ)⁻¹ < (G(V, p)).real {G : SimpleGraph V | H ⊑ G}`.
2. **Proof architecture**: `d = 0` forces `H = ⊥`; for `1 ≤ d`, convexity of `x ↦ exp (x / 10)` on
   `[2, 35]` yields `36 ≤ Fintype.card V / (d ^ 2 + 1)`,
   `SimpleGraph.exists_distance_two_equitable_partition` splits `V` into `2 * d ^ 2 + 1` balanced
   distance-2 independent classes, and sequential round-by-round matching across disjoint edge
   blocks via `ProbabilityTheory.indepFun_inter_setBernoulli` and Hall's marriage theorem
   (`Finset.all_card_le_biUnion_card_iff_exists_injective`) bounds the failure probability below
   `(Fintype.card V : ℝ)⁻¹`.

## Main declarations

* `SimpleGraph.binomialRandom_real_not_isContained_lt_inv`: Alon–Füredi upper bound on the
  non-containment probability `(G(V, p)).real {G | ¬ (H ⊑ G)} < (Fintype.card V : ℝ)⁻¹`.
* `SimpleGraph.one_sub_inv_lt_binomialRandom_real_isContained`: equivalent Alon–Füredi lower bound
  `1 - (Fintype.card V : ℝ)⁻¹ < (G(V, p)).real {G | H ⊑ G}`.
-/

namespace SimpleGraph

open MeasureTheory ProbabilityTheory Real unitInterval
open scoped Finset ProbabilityTheory

/-! ### 1. Elementary Threshold and Counting Inequalities -/

section ArithmeticBounds

private lemma thirty_six_le_of_ten_mul_log_div_lt_one {m : ℕ} (hm2 : 2 ≤ m)
    (hlog : (10 : ℝ) * Real.log (m : ℝ) / (m : ℝ) < 1) : 36 ≤ m := by
  by_contra! hlt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le : (m : ℝ) ≤ 35 := by exact_mod_cast (by omega : m ≤ 35)
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hlt_exp : (m : ℝ) < Real.exp ((m : ℝ) / 10) :=
    (Real.exp_log hm_pos).symm.trans_lt
      (Real.exp_lt_exp.mpr (by linarith [(div_lt_one hm_pos).mp hlog]))
  have he : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp ((2 : ℝ) / 10) < 2 := by
    refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show (10 : ℕ) * ((2 : ℝ) / 10) = (2 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 2 ≠ 0),
      show (272 / 100 : ℝ) ^ 2 < (2 : ℝ) ^ 10 by norm_num]
  have hexp35 : Real.exp ((35 : ℝ) / 10) < 35 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((35 : ℝ) / 10) = (7 : ℕ) * (1 : ℝ) by norm_num,
      Real.exp_nat_mul]
    linarith [pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num : 7 ≠ 0),
      show (272 / 100 : ℝ) ^ 7 < (35 : ℝ) ^ 2 by norm_num]
  let a : ℝ := (35 - (m : ℝ)) / 33; let b : ℝ := ((m : ℝ) - 2) / 33
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ ((2 : ℝ) / 10)) (Set.mem_univ ((35 : ℝ) / 10))
    ha hb (by dsimp [a, b]; ring)
  simp only [smul_eq_mul,
    show a * ((2 : ℝ) / 10) + b * ((35 : ℝ) / 10) = (m : ℝ) / 10 by dsimp [a, b]; ring] at hconv
  have hlin : a * Real.exp ((2 : ℝ) / 10) + b * Real.exp ((35 : ℝ) / 10) < a * 2 + b * 35 := by
    by_cases ha0 : a = 0
    · rw [ha0, show b = 1 by dsimp [a, b] at ha0 ⊢; linarith]; linarith
    · linarith [mul_lt_mul_of_pos_left hexp2 (lt_of_le_of_ne ha (Ne.symm ha0)),
        mul_le_mul_of_nonneg_left hexp35.le hb]
  linarith [show a * 2 + b * 35 = (m : ℝ) by dsimp [a, b]; ring]

private lemma add_one_pow_twenty_le {m : ℕ} (hm : 36 ≤ m) :
    ((m : ℝ) + 1) ^ 20 ≤ (m : ℝ) ^ 21 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hstep : ((m : ℝ) + 1) / (m : ℝ) ≤ 37 / 36 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith [show (36 : ℝ) ≤ m by exact_mod_cast hm]
  have hle : (((m : ℝ) + 1) / (m : ℝ)) ^ 20 ≤ (m : ℝ) :=
    ((pow_le_pow_left₀ (by positivity) hstep 20).trans
      (by norm_num : (37 / 36 : ℝ) ^ 20 ≤ 36)).trans (by exact_mod_cast hm)
  rw [div_pow, div_le_iff₀ (pow_pos hm_pos 20)] at hle; simpa [pow_succ'] using hle

private lemma hundred_mul_quadratic_ge {m M j : ℕ} (hm : 36 ≤ m) (hM : m / 2 ≤ M)
    (hj2 : 2 ≤ j) (hj_le : j ≤ (M + 1) / 2) :
    (21 * j + 45) * m ≤ 100 * j * (M - j + 1) := by
  have h2M : m ≤ 2 * M + 1 := by omega
  have h2j : 2 * j ≤ M + 1 := by omega
  by_cases hj10 : j ≤ 9
  · interval_cases j <;> omega
  · have hja : 10 ≤ j := by omega
    have hMsub : j ≤ M := by omega
    zify [hMsub] at *
    nlinarith

private lemma choose_cast_le_pow (M k : ℕ) : (M.choose k : ℝ) ≤ (M : ℝ) ^ k := by
  have hnat : M.choose k ≤ M ^ k := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow M k)
  exact_mod_cast hnat

private lemma hall_union_term_one_lt {m M : ℕ} {q : ℝ} (hm : 36 ≤ m) (hM_lo : m / 2 ≤ M)
    (hM_hi : M ≤ m + 1) (hq : (10 : ℝ) * Real.log (m : ℝ) / (m : ℝ) < q) :
    (2 : ℝ) * (M.choose 1 : ℝ) * (M.choose 0 : ℝ) *
        Real.exp (-q * ((1 * (M - 1 + 1) : ℕ) : ℝ)) <
      ((m : ℝ) + 1) / (3 * (m : ℝ) ^ 4) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM_le_r : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hM_hi
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  rw [show 1 * (M - 1 + 1) = M by omega, Nat.choose_one_right, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  have h20M : (9 : ℝ) * (m : ℝ) ≤ 20 * (M : ℝ) := by exact_mod_cast (by omega : 9 * m ≤ 20 * M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hexp_lt : (Real.exp (-q * (M : ℝ))) ^ 2 < ((m : ℝ) ^ 9)⁻¹ := by
    rw [← Real.exp_nat_mul]
    have h2 : (9 : ℝ) * Real.log (m : ℝ) ≤ (20 * (M : ℝ)) * Real.log (m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; nlinarith
    have harg : (2 : ℕ) * (-q * (M : ℝ)) < -((9 : ℝ) * Real.log (m : ℝ)) := by
      have h1 : (20 * (M : ℝ)) * Real.log (m : ℝ) / (m : ℝ) < 2 * q * (M : ℝ) := by
        rw [show (20 * (M : ℝ)) * Real.log (m : ℝ) / (m : ℝ) =
          2 * ((10 : ℝ) * Real.log (m : ℝ) / (m : ℝ)) * (M : ℝ) by ring]; nlinarith
      push_cast; linarith
    calc Real.exp ((2 : ℕ) * (-q * (M : ℝ)))
        < Real.exp (-((9 : ℝ) * Real.log (m : ℝ))) := Real.exp_lt_exp.mpr harg
      _ = (Real.exp ((9 : ℕ) * Real.log (m : ℝ)))⁻¹ := by rw [Real.exp_neg]; norm_num
      _ = ((m : ℝ) ^ 9)⁻¹ := by rw [Real.exp_nat_mul, Real.exp_log hm_pos]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  calc ((2 : ℝ) * (M : ℝ) * Real.exp (-q * (M : ℝ))) ^ 2
      = 4 * (M : ℝ) ^ 2 * (Real.exp (-q * (M : ℝ))) ^ 2 := by ring
    _ < 4 * (M : ℝ) ^ 2 * ((m : ℝ) ^ 9)⁻¹ := mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ ≤ (((m : ℝ) + 1) / (3 * (m : ℝ) ^ 4)) ^ 2 := by
        rw [div_pow, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (pow_pos hm_pos 9) (by positivity)]
        have hMsq : (M : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_r 2
        have h36 : (36 : ℝ) * (m : ℝ) ^ 8 ≤ (m : ℝ) ^ 9 := by
          rw [show (m : ℝ) ^ 9 = (m : ℝ) * (m : ℝ) ^ 8 by ring]
          exact mul_le_mul_of_nonneg_right hm_ge (by positivity)
        nlinarith [pow_nonneg hm_pos.le 8]

private lemma hall_union_term_ge_two_le {m M j : ℕ} {q : ℝ} (hm : 36 ≤ m) (hM_lo : m / 2 ≤ M)
    (hM_hi : M ≤ m + 1) (hq : (10 : ℝ) * Real.log (m : ℝ) / (m : ℝ) < q)
    (hj2 : 2 ≤ j) (hj_le : j ≤ (M + 1) / 2) :
    (2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ) *
        Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ)) ≤
      (1 : ℝ) / (6 * (m : ℝ) ^ 4) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hM_le_r : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hM_hi
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
  have hchoose : (2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ) ≤
      (2 : ℝ) * (M : ℝ) ^ (2 * j - 1) := by
    have hexp : j + (j - 1) = 2 * j - 1 := by omega
    calc (2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ)
        ≤ (2 : ℝ) * (M : ℝ) ^ j * (M : ℝ) ^ (j - 1) := by gcongr <;> exact choose_cast_le_pow M _
      _ = (2 : ℝ) * ((M : ℝ) ^ j * (M : ℝ) ^ (j - 1)) := by ring
      _ = (2 : ℝ) * (M : ℝ) ^ (2 * j - 1) := by rw [← pow_add, hexp]
  have hpow20_lhs : ((2 : ℝ) * (M : ℝ) ^ (2 * j - 1)) ^ 20 ≤ (m : ℝ) ^ (42 * j) := by
    have h2pow : (2 : ℝ) ^ 20 ≤ (M : ℝ) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ M)) 20
    have hM20 : (M : ℝ) ^ 20 ≤ (m : ℝ) ^ 21 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le_r 20).trans (add_one_pow_twenty_le hm)
    calc ((2 : ℝ) * (M : ℝ) ^ (2 * j - 1)) ^ 20
        = (2 : ℝ) ^ 20 * (M : ℝ) ^ ((2 * j - 1) * 20) := by rw [mul_pow, ← pow_mul]
      _ ≤ (M : ℝ) ^ 20 * (M : ℝ) ^ ((2 * j - 1) * 20) := by gcongr
      _ = ((M : ℝ) ^ 20) ^ (2 * j) := by
          rw [← pow_add, show 20 + (2 * j - 1) * 20 = 20 * (2 * j) by omega, pow_mul]
      _ ≤ ((m : ℝ) ^ 21) ^ (2 * j) := pow_le_pow_left₀ (by positivity) hM20 (2 * j)
      _ = (m : ℝ) ^ (42 * j) := by rw [← pow_mul]; congr 1; ring
  have hquad_r : ((42 * j + 90 : ℕ) : ℝ) * (m : ℝ) ≤ 200 * ((j * (M - j + 1) : ℕ) : ℝ) := by
    have hq0 := hundred_mul_quadratic_ge hm hM_lo hj2 hj_le
    exact_mod_cast (by linarith : (42 * j + 90) * m ≤ 200 * (j * (M - j + 1)))
  have hexp20 : (Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ))) ^ 20 ≤
      ((m : ℝ) ^ (42 * j + 90))⁻¹ := by
    rw [← Real.exp_nat_mul]
    have h2 : ((42 * j + 90 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
        (200 * ((j * (M - j + 1) : ℕ) : ℝ)) * Real.log (m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; nlinarith
    have harg : (20 : ℕ) * (-q * ((j * (M - j + 1) : ℕ) : ℝ)) ≤
        -(((42 * j + 90 : ℕ) : ℝ) * Real.log (m : ℝ)) := by
      have hpos_jM : (0 : ℝ) ≤ ((j * (M - j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : (200 * ((j * (M - j + 1) : ℕ) : ℝ)) * Real.log (m : ℝ) / (m : ℝ) ≤
          20 * q * ((j * (M - j + 1) : ℕ) : ℝ) := by
        rw [show (200 * ((j * (M - j + 1) : ℕ) : ℝ)) * Real.log (m : ℝ) / (m : ℝ) =
          20 * ((10 : ℝ) * Real.log (m : ℝ) / (m : ℝ)) * ((j * (M - j + 1) : ℕ) : ℝ) by ring]
        nlinarith
      rw [Nat.cast_ofNat]; linarith
    calc Real.exp ((20 : ℕ) * (-q * ((j * (M - j + 1) : ℕ) : ℝ)))
        ≤ Real.exp (-(((42 * j + 90 : ℕ) : ℝ) * Real.log (m : ℝ))) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (((42 * j + 90 : ℕ) : ℝ) * Real.log (m : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((m : ℝ) ^ (42 * j + 90))⁻¹ := by rw [Real.exp_nat_mul, Real.exp_log hm_pos]
  refine le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (by positivity) ?_
  have h6pow : ((6 : ℝ) * (m : ℝ) ^ 4) ^ 20 ≤ (m : ℝ) ^ 90 := by
    have h36 : (6 : ℝ) ^ 20 ≤ (m : ℝ) ^ 10 :=
      (by norm_num : (6 : ℝ) ^ 20 ≤ 36 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hm_ge 10)
    calc ((6 : ℝ) * (m : ℝ) ^ 4) ^ 20
        = (6 : ℝ) ^ 20 * (m : ℝ) ^ 80 := by rw [mul_pow, ← pow_mul]
      _ ≤ (m : ℝ) ^ 10 * (m : ℝ) ^ 80 := by gcongr
      _ = (m : ℝ) ^ 90 := by rw [← pow_add]
  calc ((2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ) *
        Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ))) ^ 20
      ≤ ((2 : ℝ) * (M : ℝ) ^ (2 * j - 1) *
          Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ))) ^ 20 := by gcongr
    _ = ((2 : ℝ) * (M : ℝ) ^ (2 * j - 1)) ^ 20 *
          (Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ))) ^ 20 := mul_pow ..
    _ ≤ (m : ℝ) ^ (42 * j) * ((m : ℝ) ^ (42 * j + 90))⁻¹ :=
        mul_le_mul hpow20_lhs hexp20 (by positivity) (by positivity)
    _ = ((m : ℝ) ^ 90)⁻¹ := by
        rw [pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm_pos.ne'), one_mul]
    _ ≤ ((1 : ℝ) / (6 * (m : ℝ) ^ 4)) ^ 20 := by
        rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) h6pow

private lemma hall_union_sum_lt {m M : ℕ} {q : ℝ} (hm : 36 ≤ m) (hM_lo : m / 2 ≤ M)
    (hM_hi : M ≤ m + 1) (hq : (10 : ℝ) * Real.log (m : ℝ) / (m : ℝ) < q) :
    ∑ j ∈ Finset.Icc 1 ((M + 1) / 2),
        (2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ) *
          Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ)) <
      ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsplit : Finset.Icc 1 ((M + 1) / 2) = insert 1 (Finset.Icc 2 ((M + 1) / 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hterm1 := hall_union_term_one_lt hm hM_lo hM_hi hq
  have hsum_ge2 : ∑ j ∈ Finset.Icc 2 ((M + 1) / 2),
      (2 : ℝ) * (M.choose j : ℝ) * (M.choose (j - 1) : ℝ) *
        Real.exp (-q * ((j * (M - j + 1) : ℕ) : ℝ)) ≤
      ((m : ℝ) + 2) / (12 * (m : ℝ) ^ 4) := by
    have hcard : (#(Finset.Icc 2 ((M + 1) / 2)) : ℝ) ≤ ((m : ℝ) + 2) / 2 := by
      have hc : (2 : ℝ) * (#(Finset.Icc 2 ((M + 1) / 2)) : ℝ) ≤ (m : ℝ) + 2 := by
        exact_mod_cast (by rw [Nat.card_Icc]; omega : 2 * #(Finset.Icc 2 ((M + 1) / 2)) ≤ m + 2)
      linarith
    calc _ ≤ ∑ _j ∈ Finset.Icc 2 ((M + 1) / 2), (1 : ℝ) / (6 * (m : ℝ) ^ 4) :=
          Finset.sum_le_sum fun j hj ↦ hall_union_term_ge_two_le hm hM_lo hM_hi hq
            (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
      _ = (#(Finset.Icc 2 ((M + 1) / 2)) : ℝ) * ((1 : ℝ) / (6 * (m : ℝ) ^ 4)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((m : ℝ) + 2) / 2) * ((1 : ℝ) / (6 * (m : ℝ) ^ 4)) := by gcongr
      _ = ((m : ℝ) + 2) / (12 * (m : ℝ) ^ 4) := by ring
  have hcomb : ((m : ℝ) + 1) / (3 * (m : ℝ) ^ 4) + ((m : ℝ) + 2) / (12 * (m : ℝ) ^ 4) =
      (5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4) := by field_simp [hm_pos.ne']; ring
  linarith

end ArithmeticBounds

/-! ### 2. Hall's Marriage Defect and Set-Bernoulli Factorization -/

section HallAndFactorization

private lemma hall_defect_witness {α : Type*} [Fintype α]
    (B : α → α → Prop)
    (hno : ¬ ∃ ψ : Equiv.Perm α, ∀ u : α, B u (ψ u)) :
    ∃ j ∈ Finset.Icc 1 ((Fintype.card α + 1) / 2),
      (∃ A ∈ (Finset.univ : Finset α).powersetCard j,
        ∃ C ∈ (Finset.univ : Finset α).powersetCard (Fintype.card α + 1 - j),
          ∀ u ∈ A, ∀ v ∈ C, ¬ B u v) ∨
      (∃ C ∈ (Finset.univ : Finset α).powersetCard (Fintype.card α + 1 - j),
        ∃ A ∈ (Finset.univ : Finset α).powersetCard j,
          ∀ u ∈ C, ∀ v ∈ A, ¬ B u v) := by
  classical
  let t : α → Finset α := fun u ↦ Finset.univ.filter (B u ·)
  have hno_inj : ¬ ∃ f : α → α, Function.Injective f ∧ ∀ u, f u ∈ t u := by
    rintro ⟨f, hfinj, hft⟩
    exact hno ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
      fun u ↦ (Finset.mem_filter.mp (hft u)).2⟩
  have hnot_hall : ¬ ∀ s : Finset α, #s ≤ #(s.biUnion t) :=
    fun h ↦ hno_inj ((Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h)
  push Not at hnot_hall
  obtain ⟨S, hS⟩ := hnot_hall
  let T₀ : Finset α := Finset.univ \ S.biUnion t
  have hST₀ : Fintype.card α + 1 ≤ #S + #T₀ := by
    have hcardT₀ : #T₀ = Fintype.card α - #(S.biUnion t) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have hle : #(S.biUnion t) ≤ Fintype.card α := Finset.card_le_univ _
    omega
  have hT₀_ge : Fintype.card α + 1 - #S ≤ #T₀ := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hT₀_ge
  have hno_edge : ∀ u ∈ S, ∀ v ∈ T, ¬ B u v := fun u hu v hv hB ↦
    (Finset.mem_sdiff.mp (hTsub hv)).2
      (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hB⟩⟩)
  have hS_le : #S ≤ Fintype.card α := Finset.card_le_univ S
  by_cases hhalf : #S ≤ (Fintype.card α + 1) / 2
  · exact ⟨#S, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, Or.inl
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩,
       T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, hno_edge⟩⟩
  · exact ⟨#T, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr
      ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩,
       T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, hno_edge⟩⟩

private lemma setBernoulli_real_inter_eq_mul_of_disjoint_support {ι : Type*} [Finite ι]
    (u : Set ι) (p : unitInterval) {v₁ v₂ : Set ι} (hv : Disjoint v₁ v₂)
    {E₁ E₂ : Set (Set ι)}
    (hE₁ : (fun S : Set ι ↦ S ∩ v₁) ⁻¹' E₁ = E₁)
    (hE₂ : (fun S : Set ι ↦ S ∩ v₂) ⁻¹' E₂ = E₂) :
    (setBer(u, p)).real (E₁ ∩ E₂) = (setBer(u, p)).real E₁ * (setBer(u, p)).real E₂ := by
  have hprob := (ProbabilityTheory.indepFun_inter_setBernoulli u p hv).measure_inter_preimage_eq_mul
    E₁ E₂ (Set.toFinite E₁).measurableSet (Set.toFinite E₂).measurableSet
  rw [hE₁, hE₂] at hprob
  rw [measureReal_def, hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma setBernoulli_real_biInter_compl_le_exp {ι α : Type*} [Finite ι]
    {u : Set ι} (p : unitInterval) (s : Finset α) (B : α → Finset ι) {d : ℕ}
    (hBu : ∀ a ∈ s, (B a : Set ι) ⊆ u)
    (hdisj : Pairwise (fun a b ↦ Disjoint (B a) (B b)))
    (hcard : ∀ a ∈ s, #(B a) ≤ d) :
    (setBer(u, p)).real (⋂ a ∈ s, {S : Set ι | (B a : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-((p : ℝ) ^ d) * (#s : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a t hat ih =>
    have hv12 : Disjoint (B a : Set ι) (⋃ b ∈ t, (B b : Set ι)) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        Finset.disjoint_coe.mpr (hdisj fun h ↦ hat (h ▸ hb))
    have hsupp1 : (fun S : Set ι ↦ S ∩ (B a : Set ι)) ⁻¹' {S : Set ι | (B a : Set ι) ⊆ S}ᶜ =
        {S : Set ι | (B a : Set ι) ⊆ S}ᶜ := by ext S; simp [Set.subset_inter_iff]
    have hsupp2 : (fun S : Set ι ↦ S ∩ (⋃ b ∈ t, (B b : Set ι))) ⁻¹'
        (⋂ b ∈ t, {S : Set ι | (B b : Set ι) ⊆ S}ᶜ) =
        ⋂ b ∈ t, {S : Set ι | (B b : Set ι) ⊆ S}ᶜ := by
      ext S
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
      refine forall₂_congr fun b hb ↦ not_congr
        ⟨fun h ↦ h.trans Set.inter_subset_left,
         fun h ↦ Set.subset_inter h fun _ hx ↦ Set.mem_biUnion hb hx⟩
    have hsingle : (setBer(u, p)).real {S : Set ι | (B a : Set ι) ⊆ S}ᶜ ≤
        Real.exp (-((p : ℝ) ^ d)) := by
      rw [probReal_compl_eq_one_sub (ProbabilityTheory.measurableSet_subset_finset (B a)),
        ProbabilityTheory.setBernoulli_real_subset_finset p (hBu a (Finset.mem_insert_self a t))]
      have hpow : (p : ℝ) ^ d ≤ (p : ℝ) ^ #(B a) :=
        pow_le_pow_of_le_one p.2.1 p.2.2 (hcard a (Finset.mem_insert_self a t))
      linarith [Real.add_one_le_exp (-((p : ℝ) ^ d))]
    rw [Finset.set_biInter_insert,
      setBernoulli_real_inter_eq_mul_of_disjoint_support u p hv12 hsupp1 hsupp2,
      Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
    calc _ ≤ Real.exp (-((p : ℝ) ^ d)) * Real.exp (-((p : ℝ) ^ d) * (#t : ℝ)) :=
          mul_le_mul hsingle (ih (fun b hb ↦ hBu b (Finset.mem_insert_of_mem hb))
            (fun b hb ↦ hcard b (Finset.mem_insert_of_mem hb)))
            measureReal_nonneg (Real.exp_pos _).le
      _ = Real.exp (-((p : ℝ) ^ d) * ((#t : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring

private lemma setBernoulli_real_hall_fail_le {ι α : Type*} [Finite ι]
    [Fintype α] {u : Set ι} (p : unitInterval) (req : α → α → Finset ι) {d : ℕ}
    (hreq_u : ∀ a b : α, (req a b : Set ι) ⊆ u)
    (hreq_disj : Pairwise fun p₁ p₂ : α × α ↦ Disjoint (req p₁.1 p₁.2) (req p₂.1 p₂.2))
    (hreq_card : ∀ a b : α, #(req a b) ≤ d) :
    (setBer(u, p)).real
        {S : Set ι | ¬ ∃ ψ : Equiv.Perm α, ∀ a : α, (req a (ψ a) : Set ι) ⊆ S} ≤
      ∑ j ∈ Finset.Icc 1 ((Fintype.card α + 1) / 2),
        (2 : ℝ) * ((Fintype.card α).choose j : ℝ) *
          ((Fintype.card α).choose (j - 1) : ℝ) *
          Real.exp (-((p : ℝ) ^ d) * ((j * (Fintype.card α - j + 1) : ℕ) : ℝ)) := by
  classical
  let μ := setBer(u, p)
  set M := Fintype.card α
  let NoPair (A C : Finset α) : Set (Set ι) :=
    ⋂ ab ∈ A ×ˢ C, {S : Set ι | (req ab.1 ab.2 : Set ι) ⊆ S}ᶜ
  have hsub : {S : Set ι | ¬ ∃ ψ : Equiv.Perm α, ∀ a : α, (req a (ψ a) : Set ι) ⊆ S} ⊆
      ⋃ j ∈ Finset.Icc 1 ((M + 1) / 2),
        ((⋃ A ∈ (Finset.univ : Finset α).powersetCard j,
          ⋃ C ∈ (Finset.univ : Finset α).powersetCard (M + 1 - j), NoPair A C) ∪
        (⋃ C ∈ (Finset.univ : Finset α).powersetCard (M + 1 - j),
          ⋃ A ∈ (Finset.univ : Finset α).powersetCard j, NoPair C A)) := by
    intro S hS
    obtain ⟨j, hj, hcase⟩ := hall_defect_witness (fun a b ↦ (req a b : Set ι) ⊆ S) hS
    refine Set.mem_biUnion hj ?_
    rcases hcase with ⟨A, hA, C, hC, hno⟩ | ⟨C, hC, A, hA, hno⟩
    · exact Or.inl <| Set.mem_biUnion hA <| Set.mem_biUnion hC <| Set.mem_biInter fun ⟨a, b⟩ hab ↦
        hno a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
    · exact Or.inr <| Set.mem_biUnion hC <| Set.mem_biUnion hA <| Set.mem_biInter fun ⟨a, b⟩ hab ↦
        hno a (Finset.mem_product.mp hab).1 b (Finset.mem_product.mp hab).2
  have hnoPair : ∀ A C : Finset α,
      μ.real (NoPair A C) ≤ Real.exp (-((p : ℝ) ^ d) * ((#A * #C : ℕ) : ℝ)) := fun A C ↦ by
    simpa [NoPair, Finset.card_product] using setBernoulli_real_biInter_compl_le_exp (u := u)
      p (A ×ˢ C) (fun ab : α × α ↦ req ab.1 ab.2)
      (fun ab _ ↦ hreq_u ab.1 ab.2) hreq_disj (fun ab _ ↦ hreq_card ab.1 ab.2)
  have hdouble : ∀ k₁ k₂ mprod : ℕ, k₁ * k₂ = mprod →
      μ.real (⋃ A ∈ (Finset.univ : Finset α).powersetCard k₁,
        ⋃ C ∈ (Finset.univ : Finset α).powersetCard k₂, NoPair A C) ≤
        (M.choose k₁ : ℝ) * (M.choose k₂ : ℝ) * Real.exp (-((p : ℝ) ^ d) * (mprod : ℝ)) := by
    intro k₁ k₂ mprod hk
    refine ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ ∑ _C ∈ (Finset.univ : Finset α).powersetCard k₂,
      Real.exp (-((p : ℝ) ^ d) * (mprod : ℝ)))
      fun A hA ↦ Finset.sum_le_sum fun C hC ↦ ?_).trans_eq ?_
    · simpa [(Finset.mem_powersetCard.mp hA).2, (Finset.mem_powersetCard.mp hC).2, hk]
        using hnoPair A C
    · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, M]
      ring
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  obtain ⟨hj1, hj_half⟩ := Finset.mem_Icc.mp hj
  have hM_sub : M + 1 - j = M - j + 1 := by omega
  have hsymm : M.choose (M + 1 - j) = M.choose (j - 1) := by
    rw [show M + 1 - j = M - (j - 1) by omega, Nat.choose_symm (by omega)]
  have hp1 := hdouble j (M + 1 - j) (j * (M - j + 1)) (by rw [hM_sub])
  have hp2 := hdouble (M + 1 - j) j (j * (M - j + 1)) (by rw [hM_sub, Nat.mul_comm])
  rw [hsymm] at hp1 hp2
  exact ((measureReal_union_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)

end HallAndFactorization

/-! ### 3. Round-by-Round Sequential Embedding in `G(V, p)` -/

section SequentialEmbedding

variable {V : Type*}

private def StageGood (H : SimpleGraph V) {k : ℕ} (c : V → Fin k) (r : ℕ) :
    Set (Set (Sym2 V)) :=
  {S : Set (Sym2 V) | ∃ φ : Equiv.Perm V, (∀ v : V, c (φ v) = c v) ∧
    ∀ u v : V, (c u).val < r → (c v).val < r → H.Adj u v → (fromEdgeSet S).Adj (φ u) (φ v)}

private def prevEdges {k : ℕ} (c : V → Fin k) (r : ℕ) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ ∀ w ∈ e, (c w).val < r}

private def layerEdges {k : ℕ} (c : V → Fin k) (i : Fin k) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ x y : V, e = s(x, y) ∧ c x = i ∧ (c y).val < i.val}

private lemma disjoint_prevEdges_layerEdges {k : ℕ} (c : V → Fin k) (i : Fin k) :
    Disjoint (prevEdges c i.val) (layerEdges c i) := by
  rw [Set.disjoint_left]
  rintro e ⟨_, hprev⟩ ⟨x, y, rfl, hcx, _⟩
  have hx := hprev x (Sym2.mem_mk_left x y); omega

private lemma layerEdges_subset_compl_diagSet {k : ℕ} (c : V → Fin k) (i : Fin k) :
    layerEdges c i ⊆ (Sym2.diagSetᶜ : Set (Sym2 V)) := by
  rintro e ⟨x, y, rfl, hcx, hcy⟩
  simp only [Set.mem_compl_iff, Sym2.mem_diagSet, Sym2.mk_isDiag_iff]
  intro hxy; subst hxy; omega

private lemma stageGood_k_subset_isContained (H : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    StageGood H c k ⊆ fromEdgeSet ⁻¹' {G : SimpleGraph V | H ⊑ G} := by
  rintro S ⟨φ, _, hφ⟩
  exact ⟨⟨⟨φ, fun {u v} huv ↦ hφ u v (c u).isLt (c v).isLt huv⟩, φ.injective⟩⟩

private lemma stageGood_depends_on_prevEdges (H : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (r : ℕ) (S : Set (Sym2 V)) :
    S ∈ StageGood H c r ↔ S ∩ prevEdges c r ∈ StageGood H c r := by
  constructor <;> rintro ⟨φ, hcol, hφ⟩ <;> refine ⟨φ, hcol, fun u v hu hv huv ↦ ?_⟩
  · have hadj := hφ u v hu hv huv
    rw [fromEdgeSet_adj] at hadj ⊢
    refine ⟨⟨hadj.1, ⟨by simpa [Sym2.mk_isDiag_iff] using hadj.2, fun w hw ↦ ?_⟩⟩, hadj.2⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> rw [hcol] <;> assumption
  · have hadj := hφ u v hu hv huv; rw [fromEdgeSet_adj] at hadj ⊢; exact ⟨hadj.1.1, hadj.2⟩

private lemma stageGood_one_eq_univ (H : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : V → Fin k)
    (hproper : ∀ u v : V, u ≠ v → c u = c v → ¬ H.Adj u v) :
    StageGood H c 1 = Set.univ := by
  ext S; simp only [StageGood, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine ⟨Equiv.refl V, fun _ ↦ rfl, fun u v hu hv huv ↦ ?_⟩
  have hcu : c u = ⟨0, hk⟩ := Fin.ext (Nat.lt_one_iff.mp hu)
  have hcv : c v = ⟨0, hk⟩ := Fin.ext (Nat.lt_one_iff.mp hv)
  exact False.elim (hproper u v huv.ne (hcu.trans hcv.symm) huv)

private lemma stageGood_compl_subset_biUnion_sdiff (H : SimpleGraph V) {k : ℕ} (hk : 0 < k)
    (c : V → Fin k) (hproper : ∀ u v : V, u ≠ v → c u = c v → ¬ H.Adj u v) :
    (StageGood H c k)ᶜ ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i : Fin k ↦ 1 ≤ i.val),
        (StageGood H c i.val \ StageGood H c (i.val + 1)) := by
  intro S hnotk
  classical
  have hgood1 := stageGood_one_eq_univ H hk c hproper
  have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ S ∉ StageGood H c r := ⟨k, by omega, le_rfl, hnotk⟩
  obtain ⟨hr1, hrk, hnotr⟩ := Nat.find_spec hex
  have hr2 : 2 ≤ Nat.find hex := by
    by_contra! hlt
    exact hnotr (by rw [show Nat.find hex = 1 by omega, hgood1]; trivial)
  let i : Fin k := ⟨Nat.find hex - 1, by omega⟩
  have hi_mem : i ∈ (Finset.univ : Finset (Fin k)).filter (fun j : Fin k ↦ 1 ≤ j.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, show 1 ≤ Nat.find hex - 1 by omega⟩
  refine Set.mem_biUnion hi_mem ⟨by_contra fun hnot_prev ↦
    Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex) ⟨by omega, by omega, hnot_prev⟩,
    ?_⟩
  rw [show i.val + 1 = Nat.find hex from Nat.sub_add_cancel (by omega)]; exact hnotr

private lemma stageGood_succ_of_compat_perm [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (c : V → Fin k) (i : Fin k)
    (hproper : ∀ u v : V, u ≠ v → c u = c v → ¬ H.Adj u v)
    {S : Set (Sym2 V)} {φ₀ : Equiv.Perm V} (hφ₀_col : ∀ v : V, c (φ₀ v) = c v)
    (hφ₀_adj : ∀ u v : V, (c u).val < i.val → (c v).val < i.val → H.Adj u v →
      (fromEdgeSet (S ∩ prevEdges c i.val)).Adj (φ₀ u) (φ₀ v))
    (ψ : Equiv.Perm {v : V // c v = i})
    (hψ : ∀ u : {v : V // c v = i},
      ((((H.neighborFinset u.1).filter fun w ↦ (c w).val < i.val).image
        fun w ↦ s((ψ u).1, φ₀ w) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ S) :
    S ∈ StageGood H c (i.val + 1) := by
  let φ : Equiv.Perm V :=
    { toFun := fun v ↦ if hv : c v = i then (ψ ⟨v, hv⟩).1 else φ₀ v
      invFun := fun v ↦ if hv : c v = i then (ψ.symm ⟨v, hv⟩).1 else φ₀.symm v
      left_inv := fun v ↦ by
        by_cases hv : c v = i
        · simp [hv, (ψ ⟨v, hv⟩).2]
        · simp [hv, show c (φ₀ v) ≠ i by rw [hφ₀_col]; exact hv]
      right_inv := fun v ↦ by
        by_cases hv : c v = i
        · simp [hv, (ψ.symm ⟨v, hv⟩).2]
        · simp [hv, show c (φ₀.symm v) ≠ i from fun h ↦
            hv (by have := hφ₀_col (φ₀.symm v); rwa [Equiv.apply_symm_apply, h] at this)] }
  have hφ_col : ∀ v : V, c (φ v) = c v := fun v ↦ by
    dsimp [φ]; by_cases hv : c v = i
    · simp [hv, (ψ ⟨v, hv⟩).2]
    · simp [hv, hφ₀_col]
  refine ⟨φ, hφ_col, fun u v hu hv huv ↦ ?_⟩
  have hcu_le : (c u).val ≤ i.val := Nat.lt_succ_iff.mp hu
  have hcv_le : (c v).val ≤ i.val := Nat.lt_succ_iff.mp hv
  by_cases hcu : c u = i
  · by_cases hcv : c v = i
    · exact False.elim (hproper u v huv.ne (hcu.trans hcv.symm) huv)
    · have hcv_lt : (c v).val < i.val := lt_of_le_of_ne hcv_le fun h ↦ hcv (Fin.ext h)
      have hmemS : s((ψ ⟨u, hcu⟩).1, φ₀ v) ∈ S := hψ ⟨u, hcu⟩ <| Finset.mem_coe.mpr <|
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset H u v).mpr huv, hcv_lt⟩, rfl⟩
      have hne : (ψ ⟨u, hcu⟩).1 ≠ φ₀ v := fun heq ↦ by
        have := congrArg c heq; rw [(ψ ⟨u, hcu⟩).2, hφ₀_col] at this; omega
      dsimp [φ]; simp only [hcu, ↓reduceDIte, hcv, fromEdgeSet_adj]; exact ⟨hmemS, hne⟩
  · have hcu_lt : (c u).val < i.val := lt_of_le_of_ne hcu_le fun h ↦ hcu (Fin.ext h)
    by_cases hcv : c v = i
    · have hmemS : s((ψ ⟨v, hcv⟩).1, φ₀ u) ∈ S := hψ ⟨v, hcv⟩ <| Finset.mem_coe.mpr <|
        Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
          ⟨(mem_neighborFinset H v u).mpr huv.symm, hcu_lt⟩, rfl⟩
      have hne : φ₀ u ≠ (ψ ⟨v, hcv⟩).1 := fun heq ↦ by
        have := congrArg c heq; rw [(ψ ⟨v, hcv⟩).2, hφ₀_col] at this; omega
      dsimp [φ]; simp only [hcu, ↓reduceDIte, hcv, fromEdgeSet_adj]
      exact ⟨by rwa [Sym2.eq_swap], hne⟩
    · have hadjT := hφ₀_adj u v hcu_lt (lt_of_le_of_ne hcv_le fun h ↦ hcv (Fin.ext h)) huv
      rw [fromEdgeSet_adj] at hadjT
      dsimp [φ]; simp only [hcu, ↓reduceDIte, hcv, fromEdgeSet_adj]; exact ⟨hadjT.1.1, hadjT.2⟩

private lemma round_failure_prob_le [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d k : ℕ}
    (hd : ∀ v : V, H.degree v ≤ d) (c : V → Fin k)
    (hdist2 : ∀ u v : V, u ≠ v → c u = c v →
      ¬ H.Adj u v ∧ Disjoint (H.neighborSet u) (H.neighborSet v))
    (p : unitInterval) (i : Fin k) :
    (setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)).real
        (StageGood H c i.val \ StageGood H c (i.val + 1)) ≤
      ∑ j ∈ Finset.Icc 1 ((#{v : V | c v = i} + 1) / 2),
        (2 : ℝ) * ((#{v : V | c v = i}).choose j : ℝ) *
          ((#{v : V | c v = i}).choose (j - 1) : ℝ) *
          Real.exp (-((p : ℝ) ^ d) * ((j * (#{v : V | c v = i} - j + 1) : ℕ) : ℝ)) := by
  classical
  let μ : Measure (Set (Sym2 V)) := setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)
  let UiType := {v : V // c v = i}
  have hcardUi : Fintype.card UiType = #{v : V | c v = i} := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (c · = i)) (fun _ ↦ by simp)]
  let B_sum : ℝ := ∑ j ∈ Finset.Icc 1 ((#{v : V | c v = i} + 1) / 2),
    (2 : ℝ) * ((#{v : V | c v = i}).choose j : ℝ) * ((#{v : V | c v = i}).choose (j - 1) : ℝ) *
      Real.exp (-((p : ℝ) ^ d) * ((j * (#{v : V | c v = i} - j + 1) : ℕ) : ℝ))
  let GoodPrev : Finset (Set (Sym2 V)) :=
    Finset.univ.filter fun T : Set (Sym2 V) ↦ T ⊆ prevEdges c i.val ∧ T ∈ StageGood H c i.val
  have hcover : StageGood H c i.val \ StageGood H c (i.val + 1) ⊆
      ⋃ T ∈ GoodPrev,
        ({S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} ∩ (StageGood H c (i.val + 1))ᶜ) :=
    fun S ⟨hS_good, hS_not⟩ ↦ Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Set.inter_subset_right, (stageGood_depends_on_prevEdges H c i.val S).mp hS_good⟩)
      ⟨rfl, hS_not⟩
  have hfiber_bound : ∀ T ∈ GoodPrev,
      μ.real ({S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} ∩ (StageGood H c (i.val + 1))ᶜ) ≤
        μ.real {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} * B_sum := fun T hT ↦ by
    obtain ⟨_, _, φ₀, hφ₀_col, hφ₀_adj⟩ := Finset.mem_filter.mp hT
    let req : UiType → UiType → Finset (Sym2 V) := fun u v ↦
      ((H.neighborFinset u.1).filter fun w ↦ (c w).val < i.val).image fun w ↦ s(v.1, φ₀ w)
    have hreq_layer : ∀ u v : UiType, (req u v : Set (Sym2 V)) ⊆ layerEdges c i := by
      intro u v e he; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
      exact ⟨v.1, φ₀ w, rfl, v.2, by rw [hφ₀_col]; exact (Finset.mem_filter.mp hw).2⟩
    have hreq_card : ∀ u v : UiType, #(req u v) ≤ d := fun u v ↦
      Finset.card_image_le.trans <| (Finset.card_le_card (Finset.filter_subset _ _)).trans <|
        (H.card_neighborFinset_eq_degree u.1).trans_le (hd u.1)
    have hreq_disj : Pairwise fun p₁ p₂ : UiType × UiType ↦
        Disjoint (req p₁.1 p₁.2) (req p₂.1 p₂.2) := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hne; rw [Finset.disjoint_left]; intro e he₁ he₂
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨w₂, hw₂, hseq⟩ := Finset.mem_image.mp he₂
      have hw₁_adj := (mem_neighborFinset H u₁.1 w₁).mp (Finset.mem_filter.mp hw₁).1
      have hw₂_adj := (mem_neighborFinset H u₂.1 w₂).mp (Finset.mem_filter.mp hw₂).1
      rcases Sym2.eq_iff.mp hseq with ⟨hv_eq, hφw_eq⟩ | ⟨hv_w, _⟩
      · have hu12 : u₁ ≠ u₂ := fun hu ↦ hne (Prod.ext hu (Subtype.ext hv_eq.symm))
        exact Set.disjoint_left.mp
          (hdist2 u₁.1 u₂.1 (fun h ↦ hu12 (Subtype.ext h)) (u₁.2.trans u₂.2.symm)).2
          hw₁_adj (φ₀.injective hφw_eq.symm ▸ hw₂_adj)
      · have hc_eq : c v₂.1 = c (φ₀ w₁) := congrArg c hv_w
        have hw₁_lt : (c w₁).val < i.val := (Finset.mem_filter.mp hw₁).2
        rw [v₂.2, hφ₀_col] at hc_eq; omega
    let FailLayer : Set (Set (Sym2 V)) := {S : Set (Sym2 V) |
      ¬ ∃ ψ : Equiv.Perm UiType, ∀ u : UiType, (req u (ψ u) : Set (Sym2 V)) ⊆ S}
    have hsub_fail :
        {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} ∩ (StageGood H c (i.val + 1))ᶜ ⊆
          {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} ∩ FailLayer :=
      fun S ⟨hS_prev, hS_not⟩ ↦ ⟨hS_prev, fun ⟨ψ, hψ⟩ ↦ hS_not <|
        stageGood_succ_of_compat_perm H c i (fun u v huv hcu ↦ (hdist2 u v huv hcu).1)
          hφ₀_col (by rwa [hS_prev]) ψ hψ⟩
    have hprev_supp : (fun S : Set (Sym2 V) ↦ S ∩ prevEdges c i.val) ⁻¹'
        {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} =
        {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} := by ext S; simp
    have hfail_supp : (fun S : Set (Sym2 V) ↦ S ∩ layerEdges c i) ⁻¹' FailLayer = FailLayer := by
      ext S; simp only [FailLayer, Set.mem_preimage, Set.mem_ofPred_eq]
      exact not_congr <| exists_congr fun ψ ↦ forall_congr' fun u ↦
        ⟨fun h ↦ h.trans Set.inter_subset_left, fun h ↦ Set.subset_inter h (hreq_layer u (ψ u))⟩
    have hind := setBernoulli_real_inter_eq_mul_of_disjoint_support (Sym2.diagSetᶜ : Set (Sym2 V))
      p (disjoint_prevEdges_layerEdges c i) hprev_supp hfail_supp
    have hfail_le : μ.real FailLayer ≤ B_sum := by
      simpa only [hcardUi, B_sum] using setBernoulli_real_hall_fail_le
        (u := (Sym2.diagSetᶜ : Set (Sym2 V))) p req
        (fun u v ↦ (hreq_layer u v).trans (layerEdges_subset_compl_diagSet c i)) hreq_disj hreq_card
    exact ((measureReal_mono hsub_fail (measure_ne_top _ _)).trans_eq hind).trans
      (mul_le_mul_of_nonneg_left hfail_le measureReal_nonneg)
  have hsum_fibers_le_one :
      ∑ T ∈ GoodPrev, μ.real {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T} ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (GoodPrev : Set (Set (Sym2 V)))
        (fun T ↦ {S : Set (Sym2 V) | S ∩ prevEdges c i.val = T}) := fun _ _ _ _ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro _ h₁ h₂; exact hne (h₁.symm.trans h₂)
    rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  refine (((measureReal_mono hcover (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum hfiber_bound)).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hsum_fibers_le_one
    (Finset.sum_nonneg fun _ _ ↦ by positivity)).trans_eq (one_mul B_sum)

end SequentialEmbedding

/-! ### 4. Alon–Füredi Spanning Subgraph Containment Theorem -/

section AlonFuredi

/-- **Alon–Füredi Spanning Subgraph Theorem (1992)** (non-containment upper bound):
Let `V` be a finite vertex type of cardinality `n = Fintype.card V`, let `H : SimpleGraph V` have
maximum degree at most `d`, and assume `(d ^ 2 + 1) ^ 2 < n`. If the edge probability
`p : unitInterval` satisfies
`(10 * Real.log ⌊n / (d ^ 2 + 1)⌋) / ⌊n / (d ^ 2 + 1)⌋ < (p : ℝ) ^ d`,
then the probability that the binomial random graph `G(V, p)` fails to contain a spanning copy of
`H` is strictly less than `n⁻¹`. -/
public theorem binomialRandom_real_not_isContained_lt_inv
    {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hd : ∀ v : V, H.degree v ≤ d)
    (hn : (d ^ 2 + 1) ^ 2 < Fintype.card V)
    (p : unitInterval)
    (hp : ((10 : ℝ) * Real.log ((Fintype.card V / (d ^ 2 + 1) : ℕ) : ℝ)) /
        ((Fintype.card V / (d ^ 2 + 1) : ℕ) : ℝ) < (p : ℝ) ^ d) :
    (G(V, p)).real {G : SimpleGraph V | ¬ (H ⊑ G)} < (Fintype.card V : ℝ)⁻¹ := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by nlinarith
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  by_cases hd0 : d = 0
  · subst hd0
    have hH_bot : H = ⊥ := by
      ext u v; simp only [bot_adj, iff_false]
      exact fun huv ↦ Nat.ne_of_gt huv.degree_pos_left (Nat.eq_zero_of_le_zero (hd u))
    have hemp : {G : SimpleGraph V | ¬ (H ⊑ G)} = ∅ := by
      ext G; simp [hH_bot, IsContained.of_le bot_le]
    rw [hemp, measureReal_empty]; exact inv_pos.mpr hn_r_pos
  · have hd1 : 1 ≤ d := by omega
    set m : ℕ := n / (d ^ 2 + 1)
    have hd2_le_m : d ^ 2 + 1 ≤ m :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
    have hm36 : 36 ≤ m := thirty_six_le_of_ten_mul_log_div_lt_one (by nlinarith)
      (lt_of_lt_of_le hp (pow_le_one₀ p.2.1 p.2.2))
    set k : ℕ := 2 * d ^ 2 + 1
    have hk_pos : 0 < k := Nat.succ_pos _
    obtain ⟨c, hdist2_full, hfib⟩ := exists_distance_two_equitable_partition hd
    have hdist2 : ∀ u v : V, u ≠ v → c u = c v →
        ¬ H.Adj u v ∧ Disjoint (H.neighborSet u) (H.neighborSet v) := fun u v huv hcu ↦
      ⟨(hdist2_full u v huv hcu).2.1, (hdist2_full u v huv hcu).2.2⟩
    let μ : Measure (Set (Sym2 V)) := setBer((Sym2.diagSetᶜ : Set (Sym2 V)), p)
    rw [show (G(V, p)).real {G : SimpleGraph V | ¬ (H ⊑ G)} =
        μ.real (fromEdgeSet ⁻¹' {G : SimpleGraph V | ¬ (H ⊑ G)}) by
      rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_def, measureReal_def,
        Measure.map_apply measurable_fromEdgeSet (Set.toFinite _).measurableSet, ← measureReal_def]]
    let rounds : Finset (Fin k) :=
      (Finset.univ : Finset (Fin k)).filter (fun j : Fin k ↦ 1 ≤ j.val)
    have hsub_compl : fromEdgeSet ⁻¹' {G : SimpleGraph V | ¬ (H ⊑ G)} ⊆ (StageGood H c k)ᶜ :=
      fun _ hS hgood ↦ hS (stageGood_k_subset_isContained H c hgood)
    have htelescope := stageGood_compl_subset_biUnion_sdiff H hk_pos c
      (fun u v huv hcu ↦ (hdist2 u v huv hcu).1)
    have hround_lt : ∀ i ∈ rounds,
        μ.real (StageGood H c i.val \ StageGood H c (i.val + 1)) <
          (5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4) := fun i _ ↦ by
      obtain ⟨hM_div, hM_succ⟩ := hfib i
      have hM_lo : m / 2 ≤ #{v : V | c v = i} := by
        have hstep : (m / 2) * (2 * d ^ 2 + 1) ≤ m * (d ^ 2 + 1) := by
          nlinarith [Nat.div_mul_le_self m 2]
        have h2 : (m / 2) * k ≤ n := hstep.trans (Nat.div_mul_le_self n (d ^ 2 + 1))
        exact ((Nat.le_div_iff_mul_le hk_pos).mpr h2).trans hM_div
      have hM_hi : #{v : V | c v = i} ≤ m + 1 :=
        hM_succ.trans (Nat.add_le_add_right
          (Nat.div_le_div_left (by nlinarith : d ^ 2 + 1 ≤ 2 * d ^ 2 + 1) (by positivity)) 1)
      exact (round_failure_prob_le H hd c hdist2 p i).trans_lt
        (hall_union_sum_lt hm36 hM_lo hM_hi hp)
    have hrounds_card : #rounds = 2 * d ^ 2 := by
      have hfilt : rounds = (Finset.univ : Finset (Fin k)).erase ⟨0, hk_pos⟩ := by
        ext j
        simp only [rounds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, Fin.ext_iff, and_true]
        exact ⟨fun h h0 ↦ by omega, fun h0 ↦ Nat.one_le_iff_ne_zero.mpr h0⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    have hsum_lt : ∑ i ∈ rounds, μ.real (StageGood H c i.val \ StageGood H c (i.val + 1)) <
        ((2 * d ^ 2 : ℕ) : ℝ) * ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4)) := by
      calc _ < ∑ _i ∈ rounds, ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4)) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by rw [hrounds_card]; nlinarith))
              hround_lt
        _ = ((2 * d ^ 2 : ℕ) : ℝ) * ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4)) := by
            rw [Finset.sum_const, hrounds_card, nsmul_eq_mul]
    have hfinal : ((2 * d ^ 2 : ℕ) : ℝ) * ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4)) ≤
        (n : ℝ)⁻¹ := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm_ge : (36 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm36
      have h2d2_le : ((2 * d ^ 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast (by omega : 2 * d ^ 2 ≤ 2 * m)
      have hn_le : (n : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
        have hlt_div := Nat.lt_div_mul_add (a := n) (b := d ^ 2 + 1) (by positivity)
        change n < m * (d ^ 2 + 1) + (d ^ 2 + 1) at hlt_div
        exact_mod_cast (by nlinarith : n ≤ m * (m + 1))
      rw [inv_eq_one_div, le_div_iff₀ hn_r_pos]
      calc (((2 * d ^ 2 : ℕ) : ℝ) * ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4))) * (n : ℝ)
          ≤ ((2 * (m : ℝ)) * ((5 * (m : ℝ) + 6) / (12 * (m : ℝ) ^ 4))) *
              ((m : ℝ) * ((m : ℝ) + 1)) := by gcongr
        _ = (((m : ℝ) + 1) * (5 * (m : ℝ) + 6)) / (6 * (m : ℝ) ^ 2) := by
              field_simp [hm_pos.ne']; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    exact (((measureReal_mono (hsub_compl.trans htelescope) (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le _ _)).trans_lt hsum_lt).trans_le hfinal

/-- **Alon–Füredi Spanning Subgraph Theorem (1992)** (containment lower bound):
under the hypotheses of `SimpleGraph.binomialRandom_real_not_isContained_lt_inv`, the probability
that `G(V, p)` contains a spanning copy of `H` strictly exceeds `1 - (Fintype.card V : ℝ)⁻¹`. -/
public theorem one_sub_inv_lt_binomialRandom_real_isContained
    {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hd : ∀ v : V, H.degree v ≤ d)
    (hn : (d ^ 2 + 1) ^ 2 < Fintype.card V)
    (p : unitInterval)
    (hp : ((10 : ℝ) * Real.log ((Fintype.card V / (d ^ 2 + 1) : ℕ) : ℝ)) /
        ((Fintype.card V / (d ^ 2 + 1) : ℕ) : ℝ) < (p : ℝ) ^ d) :
    1 - (Fintype.card V : ℝ)⁻¹ < (G(V, p)).real {G : SimpleGraph V | H ⊑ G} := by
  have hnot := binomialRandom_real_not_isContained_lt_inv H hd hn p hp
  have hcompl : (G(V, p)).real {G : SimpleGraph V | ¬ (H ⊑ G)} =
      1 - (G(V, p)).real {G : SimpleGraph V | H ⊑ G} := by
    change (G(V, p)).real ({G : SimpleGraph V | H ⊑ G})ᶜ = _
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  linarith

end AlonFuredi

end SimpleGraph

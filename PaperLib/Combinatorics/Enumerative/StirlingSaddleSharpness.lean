module

public import PaperLib.Combinatorics.Enumerative.StirlingSaddlePoint
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.Analysis.SpecialFunctions.StirlingExpansion
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Cubic-Boundary Sharpness of the Uniform Stirling Saddle-Point Asymptotic

This module proves the exact second-order limit `-1 / 12` for Temme's Stirling saddle-point
relative error along the cubic boundary `n = m ^ 3`, `k = m ^ 3 - m`:
`Nat.tendsto_mul_stirlingSecond_saddlePoint_relErr_cube_atTop`, and deduces
`Nat.not_exists_stirlingSecond_saddlePoint_relErr_inv_n`, refuting any uniform `O(n⁻¹)`
relative error bound on `1 ≤ k ≤ n - n ^ (1 / 3)`, strictly under standard Lean axioms.

## Main declarations

- `Nat.tendsto_mul_stirlingSecond_saddlePoint_relErr_cube_atTop`: exact second-order limit `-1 / 12`
  of `m * (S(m ^ 3, m ^ 3 - m) / saddleApprox (m ^ 3) (m ^ 3 - m) - 1)` as `m → ∞`.
- `Nat.not_exists_stirlingSecond_saddlePoint_relErr_inv_n`: refutation of any uniform `O(n⁻¹)`
  saddle-point relative error bound on `1 ≤ k ≤ n - n ^ (1 / 3)`.

## References

- N. M. Temme (1993), *Asymptotic estimates of Stirling numbers*, Stud. Appl. Math. 89(3), 233–243.
- R. Chelluri, L. B. Richmond, and N. M. Temme (2000), *Asymptotic estimates for generalized
  Stirling numbers*, Analysis 20(1), 1–14.
-/

public section

open Filter Finset Real Topology
open scoped Nat

namespace Nat

/-! ### Private power-series, product, and Binet-kernel helpers -/

private def coeffLe (f g : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, 0 ≤ PowerSeries.coeff m f ∧ PowerSeries.coeff m f ≤ PowerSeries.coeff m g

private lemma coeffLe_mul {f₁ g₁ f₂ g₂ : PowerSeries ℚ}
    (h1 : coeffLe f₁ g₁) (h2 : coeffLe f₂ g₂) : coeffLe (f₁ * f₂) (g₁ * g₂) := fun m ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine ⟨Finset.sum_nonneg fun p _ ↦ mul_nonneg (h1 p.1).1 (h2 p.2).1,
    Finset.sum_le_sum fun p _ ↦ mul_le_mul (h1 p.1).2 (h2 p.2).2 (h2 p.2).1
      ((h1 p.1).1.trans (h1 p.1).2)⟩

private lemma coeffLe_pow {f g : PowerSeries ℚ} (h : coeffLe f g) :
    ∀ r : ℕ, coeffLe (f ^ r) (g ^ r)
  | 0 => fun m ↦ by
    rw [pow_zero, pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | r + 1 => by
    rw [pow_succ, pow_succ]
    exact coeffLe_mul (coeffLe_pow h r) h

private def expTailSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ 1 / ((m + 2).factorial : ℚ)

private lemma exp_sub_one_eq_X_add_sq_mul_expTailSeries :
    PowerSeries.exp ℚ - 1 = PowerSeries.X + PowerSeries.X ^ 2 * expTailSeries := by
  ext m
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul]
    | succ m =>
      simp [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, expTailSeries]

private lemma coeffLe_expTailSeries :
    coeffLe expTailSeries ((1 / 2 : ℚ) • PowerSeries.exp ℚ) := fun m ↦ by
  simp only [expTailSeries, PowerSeries.coeff_mk, PowerSeries.coeff_smul, PowerSeries.coeff_exp,
    smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨by positivity, ?_⟩
  have hle : 2 * m.factorial ≤ (m + 2).factorial := by
    have h2 : 2 ≤ (m + 2) * (m + 1) := by nlinarith
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h2
  have hle_q : (2 : ℚ) * (m.factorial : ℚ) ≤ ((m + 2).factorial : ℚ) := by exact_mod_cast hle
  have hpos : (0 : ℚ) < 2 * (m.factorial : ℚ) := by positivity
  simpa [one_div, mul_comm] using one_div_le_one_div_of_le hpos hle_q

private lemma smul_exp_pow_coeff (c : ℚ) (r t : ℕ) :
    PowerSeries.coeff t ((c • PowerSeries.exp ℚ) ^ r) =
      c ^ r * (r : ℚ) ^ t / (t.factorial : ℚ) := by
  have hpow : (c • PowerSeries.exp ℚ) ^ r =
      (c ^ r) • PowerSeries.rescale (r : ℚ) (PowerSeries.exp ℚ) := by
    induction r with
    | zero =>
      ext m
      simp only [pow_zero, one_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_one,
        PowerSeries.coeff_exp]
      cases m <;> simp
    | succ r ih =>
      rw [pow_succ, ih, pow_succ, smul_mul_smul_comm]
      congr 1
      refine PowerSeries.ext fun m ↦ ?_
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, Algebra.algebraMap_self,
        RingHom.id_apply]
      have hbinom : ((r : ℚ) + 1) ^ m / (m.factorial : ℚ) =
          ∑ p ∈ Finset.antidiagonal m,
            ((r : ℚ) ^ p.1 * (p.1.factorial : ℚ)⁻¹) * (p.2.factorial : ℚ)⁻¹ := by
        rw [add_pow, Finset.sum_div, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (r : ℚ) ^ a * 1 ^ b * (m.choose a : ℚ) / (m.factorial : ℚ))]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hp_eq : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
        have hp_le : p.1 ≤ m := by omega
        have hch : (m.choose p.1 : ℚ) * (p.1.factorial : ℚ) * (p.2.factorial : ℚ) =
            (m.factorial : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hp_le
          rw [show m - p.1 = p.2 by omega] at h
          exact_mod_cast h
        have hf1 : (p.1.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.factorial_ne_zero
        have hf2 : (p.2.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.factorial_ne_zero
        have hc : (m.choose p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hp_le).ne'
        rw [← hch, one_pow, mul_one]
        field_simp [hf1, hf2, hc]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbinom.symm
  rw [hpow, PowerSeries.coeff_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul,
    Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
  ring

private lemma coeff_zero_and_one_expTailSeries_pow (r : ℕ) :
    PowerSeries.coeff 0 (expTailSeries ^ r) = (1 / 2 : ℚ) ^ r ∧
      PowerSeries.coeff 1 (expTailSeries ^ r) = (r : ℚ) / 3 * (1 / 2 : ℚ) ^ r := by
  have hc0 : PowerSeries.coeff 0 expTailSeries = 1 / 2 := by
    rw [expTailSeries, PowerSeries.coeff_mk]; norm_num
  have hc1 : PowerSeries.coeff 1 expTailSeries = 1 / 6 := by
    rw [expTailSeries, PowerSeries.coeff_mk]; norm_num
  have ha0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  have ha1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    constructor
    · rw [PowerSeries.coeff_mul, ha0, Finset.sum_singleton, ih.1, hc0, pow_succ]
    · rw [PowerSeries.coeff_mul, ha1, Finset.sum_pair (by decide), ih.1, ih.2, hc0, hc1,
        pow_succ]
      push_cast; ring

private lemma factorial_div_factorial_eq_descFactorial {n k : ℕ} (hkn : k ≤ n) :
    (n.factorial : ℝ) / (k.factorial : ℝ) = (n.descFactorial (n - k) : ℝ) := by
  have h := Nat.descFactorial_eq_div (Nat.sub_le n k); rw [Nat.sub_sub_self hkn] at h
  have hm : (n.descFactorial (n - k) : ℝ) * (k.factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast (by rw [h]; exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial hkn))
  rw [← hm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

private lemma descFactorial_div_factorial_eq_choose_mul {n k m : ℕ} (hmk : m ≤ k)
    (hkd : n - k + m ≤ n) (hkn : k ≤ n) :
    ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose m : ℝ) =
      (n.descFactorial (n - k + m) : ℝ) / (m.factorial : ℝ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial hmk
  rw [show k - m = n - (n - k + m) by omega] at hch
  have hdesc_mul : n.descFactorial (n - k + m) * (n - (n - k + m)).factorial = n.factorial := by
    rw [Nat.descFactorial_eq_div hkd]
    exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le n (n - k + m)))
  have hch_r : (k.choose m : ℝ) * (m.factorial : ℝ) * ((n - (n - k + m)).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast hch
  have hdesc_r : (n.descFactorial (n - k + m) : ℝ) * ((n - (n - k + m)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hdesc_mul
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hm_ne, div_mul_eq_mul_div, div_eq_iff hk_ne]
  calc (n.factorial : ℝ) * (k.choose m : ℝ) * (m.factorial : ℝ)
      = (n.descFactorial (n - k + m) : ℝ) * ((n - (n - k + m)).factorial : ℝ) *
          (k.choose m : ℝ) * (m.factorial : ℝ) := by rw [hdesc_r]
    _ = (n.descFactorial (n - k + m) : ℝ) *
          ((k.choose m : ℝ) * (m.factorial : ℝ) * ((n - (n - k + m)).factorial : ℝ)) := by ring
    _ = (n.descFactorial (n - k + m) : ℝ) * (k.factorial : ℝ) := by rw [hch_r]

private lemma stirlingSecond_eq_sum_expTailSeries {n k : ℕ} (hk : k ≤ n) :
    (Nat.stirlingSecond n k : ℝ) =
      ((n.factorial : ℝ) / (k.factorial : ℝ)) *
        ∑ t ∈ Finset.range (n - k + 1),
          (k.choose (n - k - t) : ℝ) *
            ((PowerSeries.coeff t (expTailSeries ^ (n - k - t)) : ℚ) : ℝ) := by
  set d := n - k
  have hnk : k + d = n := Nat.add_sub_of_le hk
  have hid := congrArg (PowerSeries.coeff n)
    (PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := ℚ) k)
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_stirlingSecondPow, smul_eq_mul,
    exp_sub_one_eq_X_add_sq_mul_expTailSeries, Algebra.algebraMap_self, RingHom.id_apply] at hid
  have hfactor : (PowerSeries.X + PowerSeries.X ^ 2 * expTailSeries) ^ k =
      PowerSeries.X ^ k * (1 + PowerSeries.X * expTailSeries) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [hfactor, ← hnk, add_comm k d, PowerSeries.coeff_X_pow_mul, add_comm (1 : PowerSeries ℚ),
    add_pow, map_sum] at hid
  have htrunc : (∑ r ∈ Finset.range (k + 1),
        PowerSeries.coeff d ((PowerSeries.X * expTailSeries) ^ r * 1 ^ (k - r) *
          (k.choose r : PowerSeries ℚ))) =
      ∑ r ∈ Finset.range (d + 1),
        (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r) := by
    have hterm : ∀ r : ℕ,
        PowerSeries.coeff d ((PowerSeries.X * expTailSeries) ^ r * 1 ^ (k - r) *
          (k.choose r : PowerSeries ℚ)) =
          if r ≤ d then (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r)
          else 0 := fun r ↦ by
      rw [one_pow, mul_one, mul_pow, ← map_natCast (PowerSeries.C (R := ℚ)),
        mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul]
      by_cases hrd : r ≤ d
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hrd).elim]
        conv_lhs => rw [show d = (d - r) + r by omega]
        rw [PowerSeries.coeff_X_pow_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hrd h).elim]
        have hz : PowerSeries.coeff d (PowerSeries.X ^ r * expTailSeries ^ r) = 0 := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_zero]
          intro a ha
          have ha1 : a.1 ≤ d := by have := Finset.mem_antidiagonal.mp ha; omega
          rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ by omega, zero_mul]
        rw [hz, mul_zero]
    simp_rw [hterm]
    by_cases hdk : d ≤ k
    · rw [← Finset.sum_filter]
      have hfil : (Finset.range (k + 1)).filter (fun r ↦ r ≤ d) = Finset.range (d + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
    · have hfil : (Finset.range (k + 1)).filter (fun r ↦ r ≤ d) = Finset.range (k + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfil]
      have hsplit : Finset.range (d + 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (d + 1) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2; omega)]
      have hzero : ∑ r ∈ Finset.Ico (k + 1) (d + 1),
          (k.choose r : ℚ) * PowerSeries.coeff (d - r) (expTailSeries ^ r) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          simp [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hr).1]
      rw [hzero, add_zero]
  rw [htrunc, ← Finset.sum_range_reflect] at hid
  have hid_eq : ∑ t ∈ Finset.range (d + 1),
        (k.choose (d - t) : ℚ) * PowerSeries.coeff t (expTailSeries ^ (d - t)) =
      (k.factorial : ℚ) * ((n.stirlingSecond k : ℚ) / (n.factorial : ℚ)) := by
    rw [← hnk, add_comm k d, ← hid]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self ht_le]
  have hid_r := congrArg (Rat.cast (K := ℝ)) hid_eq
  push_cast at hid_r
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hk_ne, hn_ne] at hid_r ⊢
  linarith

private lemma sum_range_cast_eq (N : ℕ) :
    (∑ j ∈ Finset.range N, (j : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma prod_one_sub_bounds {N : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ j < N, 0 ≤ a j) (ha1 : ∀ j < N, a j ≤ 1)
    (hS : ∑ j ∈ Finset.range N, a j ≤ 1) :
    1 - ∑ j ∈ Finset.range N, a j ≤ ∏ j ∈ Finset.range N, (1 - a j) ∧
      ∏ j ∈ Finset.range N, (1 - a j) ≤
        1 - ∑ j ∈ Finset.range N, a j + (∑ j ∈ Finset.range N, a j) ^ 2 := by
  constructor
  · induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hS_prev : ∑ j ∈ Finset.range N, a j ≤ 1 := by
        have haN : 0 ≤ a N := ha0 N (by omega)
        linarith [Finset.sum_range_succ a N]
      have hprev := ih (fun j hj ↦ ha0 j (by omega)) (fun j hj ↦ ha1 j (by omega)) hS_prev
      have h1m : 0 ≤ 1 - a N := sub_nonneg.mpr (ha1 N (by omega))
      have hmul := mul_le_mul_of_nonneg_right hprev h1m
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, a j :=
        Finset.sum_nonneg fun j hj ↦ ha0 j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have haN : 0 ≤ a N := ha0 N (by omega)
      nlinarith only [hmul, hsum_nn, haN]
  · set S := ∑ j ∈ Finset.range N, a j
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j hj ↦ ha0 j (Finset.mem_range.mp hj)
    have hexp_prod : ∏ j ∈ Finset.range N, (1 - a j) ≤ Real.exp (-S) := by
      calc ∏ j ∈ Finset.range N, (1 - a j)
          ≤ ∏ j ∈ Finset.range N, Real.exp (-a j) :=
            Finset.prod_le_prod₀ (fun j hj ↦ sub_nonneg.mpr (ha1 j (Finset.mem_range.mp hj)))
              (fun j _ ↦ by linarith only [Real.add_one_le_exp (-a j)])
        _ = Real.exp (-S) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have h_abs : |-S| ≤ 1 := by rw [abs_neg, abs_of_nonneg hS_nn]; exact hS
    have hexp_ub := Real.abs_exp_sub_one_sub_id_le h_abs
    have hrem := (abs_le.mp hexp_ub).2
    rw [show (-S) ^ 2 = S ^ 2 by ring] at hrem
    linarith only [hexp_prod, hrem]

private lemma descFactorial_div_pow_eq_prod {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) :
    (n.descFactorial d : ℝ) / (n : ℝ) ^ d =
      ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hconst : (n : ℝ) ^ d = ∏ _j ∈ Finset.range d, (n : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, hconst, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_lt : j < d := Finset.mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ n)]
  field_simp [hn_pos.ne']

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  rw [show (1 + 1 : ℕ) = 2 by rfl, sq_abs] at h
  have hinv : x ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
  rw [show Real.log (1 + x) - x = (-x) + Real.log (1 + x) by ring]; exact h.trans hinv

private lemma abs_log_one_add_sub_quad_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 * |x| ^ 3 := by
  have hx1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hx1 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_one,
    Nat.cast_zero, div_one, Nat.cast_one, sub_neg_eq_add, abs_neg] at h
  have hrew : -x + (-x) ^ 2 / (1 + 1) + Real.log (1 + x) = Real.log (1 + x) - (x - x ^ 2 / 2) := by
    ring
  rw [hrew] at h
  have hinv : |x| ^ 3 / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg (abs_nonneg x) 3]
  exact h.trans hinv

private lemma binetKernel_bounds {u : ℝ} (hu : 0 < u) :
    1 / 12 - u ^ 2 / 720 < Real.binetKernel u ∧ Real.binetKernel u < 1 / 12 := by
  have h1 := Real.neg_one_pow_mul_binetKernelRem_pos 1 hu
  have h2 := Real.neg_one_pow_mul_binetKernelRem_pos 2 hu
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]; norm_num
  rw [pow_one, neg_mul, one_mul, neg_pos, Real.binetKernelRem_succ, Real.binetKernelRem_zero,
    show 2 * (0 + 1) = 2 by rfl, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, Nat.factorial_two,
    Nat.cast_ofNat, mul_zero, pow_zero, mul_one] at h1
  rw [pow_two, show (-1 : ℝ) * -1 = 1 by ring, one_mul, Real.binetKernelRem_succ,
    Real.binetKernelRem_succ, Real.binetKernelRem_zero, show 2 * (0 + 1) = 2 by rfl,
    show 2 * (1 + 1) = 4 by rfl, bernoulli_two, Rat.cast_inv, Rat.cast_ofNat, Nat.factorial_two,
    Nat.cast_ofNat, hb4] at h2
  have hf4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf4] at h2
  norm_num at h1 h2
  constructor <;> linarith

private lemma tendsto_mul_sub_one_of_abs_le {A : ℕ → ℝ} {c C : ℝ} {M₀ : ℕ}
    (h : ∀ m : ℕ, M₀ ≤ m → |(m : ℝ) * (A m - 1) - c| ≤ C / (m : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (A m - 1)) atTop (nhds c) := by
  have hinv : Tendsto (fun m : ℕ ↦ C / (m : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ C * ((m : ℝ))⁻¹) atTop (nhds (C * 0)) :=
      (tendsto_const_nhds (x := C)).mul
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h0
    exact h0.congr fun m ↦ (div_eq_mul_inv C (m : ℝ)).symm
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
  filter_upwards [eventually_ge_atTop (max M₀ 1)] with m hm
  rw [Real.norm_eq_abs]
  exact h m (le_trans (le_max_left _ _) hm)

private lemma tendsto_mul_sub_one_mul {X Y : ℕ → ℝ} {cX cY : ℝ}
    (hX : Tendsto (fun m : ℕ ↦ (m : ℝ) * (X m - 1)) atTop (nhds cX))
    (hY : Tendsto (fun m : ℕ ↦ (m : ℝ) * (Y m - 1)) atTop (nhds cY)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (X m * Y m - 1)) atTop (nhds (cX + cY)) := by
  have hY_lim : Tendsto Y atTop (nhds 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hprod : Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ))⁻¹ * ((m : ℝ) * (Y m - 1)))
        atTop (nhds (1 + 0 * cY)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.mul hY)
    rw [zero_mul, add_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul, add_sub_cancel]
  have hcomb : Tendsto (fun m : ℕ ↦ (m : ℝ) * (X m - 1) * Y m + (m : ℝ) * (Y m - 1))
      atTop (nhds (cX * 1 + cY)) := (hX.mul hY_lim).add hY
  rw [mul_one] at hcomb
  exact hcomb.congr fun m ↦ by ring

/-! ### Five-factor asymptotic estimates along `n = m ^ 3`, `k = m ^ 3 - m` -/

private noncomputable def cubeM (m : ℕ) : ℝ :=
  (1 / 2 ^ m) * (((m ^ 3 : ℕ) : ℝ) ^ (2 * m) / (m.factorial : ℝ))

private lemma cube_k_bounds {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ m ^ 3 - m ∧ m ^ 3 - m < m ^ 3 ∧ 2 * m ≤ m ^ 3 ∧
      (3 / 4 : ℝ) * (m : ℝ) ^ 3 ≤ ((m ^ 3 - m : ℕ) : ℝ) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hm3 : 2 * m ≤ m ^ 3 := by
    calc 2 * m ≤ 2 * m * (m * 1) := by nlinarith
      _ ≤ m ^ 3 := by
        have : m * (m ^ 2 - 2) ≥ 0 := Nat.zero_le _
        nlinarith
  have hk1 : 1 ≤ m ^ 3 - m := by omega
  have hkm : m ^ 3 - m < m ^ 3 := by omega
  have h34 : (3 / 4 : ℝ) * (m : ℝ) ^ 3 ≤ ((m ^ 3 - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : m ≤ m ^ 3), Nat.cast_pow]
    have hm2_r : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge2]
    have h4m : 4 * (m : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith only [hm_ge2, hm2_r]
    linarith only [h4m]
  exact ⟨hk1, hkm, hm3, h34⟩

private lemma tendsto_cube_factor1 :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (((m ^ 3).stirlingSecond (m ^ 3 - m) : ℝ) / cubeM m - 1))
      atTop (nhds (-4 / 3)) := by
  refine tendsto_mul_sub_one_of_abs_le (C := 20) (M₀ := 4) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hk1, hkm, h2m, _⟩ := cube_k_bounds (by omega : 2 ≤ m)
  set n := m ^ 3; set k := m ^ 3 - m; set M := cubeM m
  have hn1 : 1 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnk : n - k = m := by omega
  have hM_pos : 0 < M := by dsimp only [M, cubeM]; positivity
  rw [stirlingSecond_eq_sum_expTailSeries hkm.le, hnk]
  have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_mem : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 m) := by simp
  have h1_mem : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
  rw [hrange, Finset.sum_insert h0_mem, Finset.sum_insert h1_mem, mul_add, mul_add, add_div,
    add_div]
  set T0 : ℝ := ((n.factorial : ℝ) / (k.factorial : ℝ)) *
    ((k.choose (m - 0) : ℝ) * ((PowerSeries.coeff 0 (expTailSeries ^ (m - 0)) : ℚ) : ℝ))
  set T1 : ℝ := ((n.factorial : ℝ) / (k.factorial : ℝ)) *
    ((k.choose (m - 1) : ℝ) * ((PowerSeries.coeff 1 (expTailSeries ^ (m - 1)) : ℚ) : ℝ))
  set Ttail : ℝ := ((n.factorial : ℝ) / (k.factorial : ℝ)) *
    ∑ t ∈ Finset.Icc 2 m,
      (k.choose (m - t) : ℝ) * ((PowerSeries.coeff t (expTailSeries ^ (m - t)) : ℚ) : ℝ)
  have hT0_eq : T0 / M = ∏ j ∈ Finset.range (2 * m), (1 - (j : ℝ) / (n : ℝ)) := by
    have hch_fac : ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose m : ℝ) =
        (n.descFactorial (2 * m) : ℝ) / (m.factorial : ℝ) := by
      have h := descFactorial_div_factorial_eq_choose_mul (n := n) (k := k) (m := m) (by omega)
        (by omega) hkm.le
      rwa [show n - k + m = 2 * m by omega] at h
    have hc0 : PowerSeries.coeff 0 (expTailSeries ^ m) = (1 / 2 : ℚ) ^ m :=
      (coeff_zero_and_one_expTailSeries_pow m).1
    dsimp only [T0, M, cubeM]; rw [Nat.sub_zero, hc0]; push_cast
    rw [← mul_assoc, hch_fac, ← descFactorial_div_pow_eq_prod hn1 h2m]
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    have hn_r : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
    have hn_2m_ne : (n : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    rw [one_div_pow, ← hn_r]; field_simp [hm_ne, h2_ne, hn_2m_ne]
  have hT0_bd : |T0 / M - (1 - 2 / (m : ℝ))| ≤ 5 / (m : ℝ) ^ 2 := by
    set S0 := ∑ j ∈ Finset.range (2 * m), (j : ℝ) / (n : ℝ)
    have hS0_eq : S0 = 2 / (m : ℝ) - 1 / (m : ℝ) ^ 2 := by
      dsimp only [S0]; rw [← Finset.sum_div, sum_range_cast_eq]
      have hn_r : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
      rw [hn_r]; push_cast; field_simp [hm_pos.ne']
    have hS0_1 : S0 ≤ 1 := by
      rw [hS0_eq]
      have : 2 / (m : ℝ) ≤ 2 / 4 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_ge4
      linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity]
    have hprod := prod_one_sub_bounds (N := 2 * m) (fun j ↦ (j : ℝ) / (n : ℝ))
      (fun j _ ↦ by positivity)
      (fun j hj ↦ (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ n))) hS0_1
    rw [← hT0_eq] at hprod
    have hS0_sq : S0 ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
      have hS0_le : S0 ≤ 2 / (m : ℝ) := by
        rw [hS0_eq]; linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity]
      have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ ↦ by positivity
      calc S0 ^ 2 ≤ (2 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ hS0_nn hS0_le 2
        _ = 4 / (m : ℝ) ^ 2 := by ring
    change 1 - S0 ≤ T0 / M ∧ T0 / M ≤ 1 - S0 + S0 ^ 2 at hprod
    have hlo' : 1 - S0 ≤ T0 / M := hprod.1
    have hhi' : T0 / M ≤ 1 - S0 + 4 / (m : ℝ) ^ 2 := by linarith only [hprod.2, hS0_sq]
    rw [hS0_eq] at hlo' hhi'
    have h5_eq : (1 : ℝ) / (m : ℝ) ^ 2 + 4 / (m : ℝ) ^ 2 = 5 / (m : ℝ) ^ 2 := by ring
    exact abs_le.mpr ⟨by linarith only [hlo', show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity,
      show (0 : ℝ) ≤ 5 / (m : ℝ) ^ 2 by positivity], by linarith only [hhi', h5_eq]⟩
  have hT1_bd : |T1 / M - 2 / (3 * (m : ℝ))| ≤ 2 / (m : ℝ) ^ 2 := by
    have hch_fac : ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose (m - 1) : ℝ) =
        (n.descFactorial (2 * m - 1) : ℝ) / ((m - 1).factorial : ℝ) := by
      have h := descFactorial_div_factorial_eq_choose_mul (n := n) (k := k) (m := m - 1)
        (by omega) (by omega) hkm.le
      rwa [show n - k + (m - 1) = 2 * m - 1 by omega] at h
    have hc1 : PowerSeries.coeff 1 (expTailSeries ^ (m - 1)) =
        ((m - 1 : ℕ) : ℝ) / 3 * (1 / 2 : ℝ) ^ (m - 1) := by
      have h := congrArg (Rat.cast (K := ℝ)) (coeff_zero_and_one_expTailSeries_pow (m - 1)).2
      push_cast at h; exact h
    set P1 : ℝ := (n.descFactorial (2 * m - 1) : ℝ) / (n : ℝ) ^ (2 * m - 1)
    have hT1_eq : T1 / M = P1 * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) := by
      have hm_fac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.factorial_succ]
        push_cast; rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      have h2_pow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      have hn_pow : (n : ℝ) ^ (2 * m) = (n : ℝ) ^ (2 * m - 1) * (n : ℝ) := by
        conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      have hn_r : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
      have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hm1_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m - 1).factorial_ne_zero
      have h2m1_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hn1_ne : (n : ℝ) ^ (2 * m - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      dsimp only [T1, M, cubeM, P1]
      rw [← mul_assoc, hch_fac, hc1, hsub1, one_div_pow, hm_fac, h2_pow, hn_pow, hn_r]
      field_simp [hm_pos.ne', hm1_ne, h2m1_ne, hn1_ne]
    have hP1_eq : P1 = ∏ j ∈ Finset.range (2 * m - 1), (1 - (j : ℝ) / (n : ℝ)) :=
      descFactorial_div_pow_eq_prod hn1 (by omega)
    have hP1_bd : 1 - 2 / (m : ℝ) ≤ P1 ∧ P1 ≤ 1 := by
      set S1 := ∑ j ∈ Finset.range (2 * m - 1), (j : ℝ) / (n : ℝ)
      have hS1_le : S1 ≤ 2 / (m : ℝ) := by
        calc S1 ≤ ∑ j ∈ Finset.range (2 * m), (j : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun _ _ _ ↦ by positivity)
          _ = 2 / (m : ℝ) - 1 / (m : ℝ) ^ 2 := by
              rw [← Finset.sum_div, sum_range_cast_eq,
                show (n : ℝ) = (m : ℝ) ^ 3 by exact_mod_cast rfl]
              push_cast; field_simp [hm_pos.ne']
          _ ≤ 2 / (m : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity]
      have hS1_1 : S1 ≤ 1 := hS1_le.trans (by
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by positivity) hm_ge4
        linarith)
      have hp := prod_one_sub_bounds (N := 2 * m - 1) (fun j ↦ (j : ℝ) / (n : ℝ))
        (fun j _ ↦ by positivity)
        (fun j hj ↦ (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ n))) hS1_1
      rw [← hP1_eq] at hp
      refine ⟨by linarith [hp.1], ?_⟩
      exact hP1_eq ▸ Finset.prod_le_one₀
        (fun j hj ↦ sub_nonneg.mpr ((div_le_one hn_pos).mpr
          (by exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ n))))
        (fun _ _ ↦ sub_le_self 1 (by positivity))
    have hcoef_nn : 0 ≤ 2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2) := by
      have : 0 ≤ (m : ℝ) - 1 := by linarith only [hm_ge4]
      positivity
    have hcoef_le : 2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2) ≤ 2 / (3 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hm_pos]
    have hT1_hi : T1 / M ≤ 2 / (3 * (m : ℝ)) := by
      rw [hT1_eq]
      calc P1 * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2))
          ≤ 1 * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hP1_bd.2 hcoef_nn
        _ ≤ 2 / (3 * (m : ℝ)) := by linarith
    have hT1_lo : 2 / (3 * (m : ℝ)) - 2 / (m : ℝ) ^ 2 ≤ T1 / M := by
      rw [hT1_eq]
      have h1 : (1 - 2 / (m : ℝ)) * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) ≤
          P1 * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hP1_bd.1 hcoef_nn
      have h2 : 2 / (3 * (m : ℝ)) - 2 / (m : ℝ) ^ 2 ≤
          (1 - 2 / (m : ℝ)) * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) := by
        rw [show (1 - 2 / (m : ℝ)) * (2 * ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2)) =
            2 / (3 * (m : ℝ)) - 2 / (m : ℝ) ^ 2 + 4 / (3 * (m : ℝ) ^ 3) by
          field_simp [hm_pos.ne']; ring]
        linarith only [show (0 : ℝ) ≤ 4 / (3 * (m : ℝ) ^ 3) by positivity]
      exact h2.trans h1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hTtail_nn : 0 ≤ Ttail / M := by
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)) hM_pos.le
    exact mul_nonneg (Nat.cast_nonneg _)
      (by exact_mod_cast (coeffLe_pow coeffLe_expTailSeries (m - t) t).1)
  have hTtail_le : Ttail / M ≤ 12 / (m : ℝ) ^ 2 := by
    set x : ℝ := 2 / (m : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_le1 : x ≤ 1 := by
      dsimp only [x]; rw [div_le_one hm_pos]; exact hm_ge4.trans' (by norm_num)
    have hterm_le : ∀ t ∈ Finset.Icc 2 m,
        (((n.factorial : ℝ) / (k.factorial : ℝ)) *
          ((k.choose (m - t) : ℝ) *
            ((PowerSeries.coeff t (expTailSeries ^ (m - t)) : ℚ) : ℝ))) / M ≤
          x ^ t / (t.factorial : ℝ) := fun t ht ↦ by
      obtain ⟨_, htm⟩ := Finset.mem_Icc.mp ht
      set r := m - t
      have hc_hi : ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ) ≤
          (1 / 2 : ℝ) ^ r * (r : ℝ) ^ t / (t.factorial : ℝ) := by
        have hq := (coeffLe_pow coeffLe_expTailSeries r t).2
        rw [smul_exp_pow_coeff] at hq
        have hq_r := Rat.cast_mono (K := ℝ) hq
        push_cast at hq_r; exact hq_r
      have hrk : r ≤ k := by omega
      have hch_le : ((n.factorial : ℝ) / (k.factorial : ℝ)) * (k.choose r : ℝ) ≤
          (n : ℝ) ^ (m + r) / (r.factorial : ℝ) := by
        have heq_desc := descFactorial_div_factorial_eq_choose_mul (n := n) (k := k) hrk
          (by omega : n - k + r ≤ n) hkm.le
        rw [hnk] at heq_desc; rw [heq_desc]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast Nat.descFactorial_le_pow n (m + r)) (Nat.cast_nonneg _)
      have hmfac_le : (m.factorial : ℝ) / (r.factorial : ℝ) ≤ (m : ℝ) ^ t := by
        have hdesc_m : m.descFactorial t * r.factorial = m.factorial := by
          rw [Nat.descFactorial_eq_div htm]
          exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.sub_le m t))
        have hr_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr r.factorial_pos
        rw [div_le_iff₀ hr_pos]
        calc (m.factorial : ℝ) = (m.descFactorial t : ℝ) * (r.factorial : ℝ) := by
              exact_mod_cast hdesc_m.symm
          _ ≤ (m : ℝ) ^ t * (r.factorial : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow m t)
                hr_pos.le
      have hr_pow_le : (r : ℝ) ^ t ≤ (m : ℝ) ^ t :=
        pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast (by omega : r ≤ m)) t
      have hc_nn : 0 ≤ ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ) := by
        exact_mod_cast (coeffLe_pow coeffLe_expTailSeries r t).1
      have hprod_le : (((n.factorial : ℝ) / (k.factorial : ℝ)) *
          ((k.choose r : ℝ) * ((PowerSeries.coeff t (expTailSeries ^ r) : ℚ) : ℝ))) / M ≤
          (((n : ℝ) ^ (m + r) / (r.factorial : ℝ)) *
            ((1 / 2 : ℝ) ^ r * (m : ℝ) ^ t / (t.factorial : ℝ))) / M := by
        refine div_le_div_of_nonneg_right ?_ hM_pos.le
        rw [← mul_assoc]
        refine mul_le_mul hch_le ?_ hc_nn (by positivity)
        exact hc_hi.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hr_pow_le (by positivity)) (Nat.cast_nonneg _))
      refine hprod_le.trans ?_
      have hpow_n : (n : ℝ) ^ (2 * m) = (n : ℝ) ^ (m + r) * (n : ℝ) ^ t := by
        rw [← pow_add]; congr 1; omega
      have hpow_2 : (2 : ℝ) ^ m = (2 : ℝ) ^ r * (2 : ℝ) ^ t := by
        rw [← pow_add]; congr 1; omega
      have hr_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      have ht_pos : (0 : ℝ) < (t.factorial : ℝ) := Nat.cast_pos.mpr t.factorial_pos
      have hn_mr_ne : (n : ℝ) ^ (m + r) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      have hn_t_pos : (0 : ℝ) < (n : ℝ) ^ t := pow_pos hn_pos t
      have h2r_ne : (2 : ℝ) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
      have h2t_ne : (2 : ℝ) ^ t ≠ 0 := pow_ne_zero _ two_ne_zero
      dsimp only [M, cubeM, x]
      rw [hpow_n, hpow_2, one_div_pow]
      have halg : (((n : ℝ) ^ (m + r) / (r.factorial : ℝ)) *
          ((1 / (2 : ℝ) ^ r) * (m : ℝ) ^ t / (t.factorial : ℝ))) /
          (1 / ((2 : ℝ) ^ r * (2 : ℝ) ^ t) *
            ((n : ℝ) ^ (m + r) * (n : ℝ) ^ t / (m.factorial : ℝ))) =
          ((m.factorial : ℝ) / (r.factorial : ℝ)) *
            ((2 : ℝ) ^ t * (m : ℝ) ^ t / ((n : ℝ) ^ t * (t.factorial : ℝ))) := by
        field_simp [hr_ne, hm_ne, ht_pos.ne', hn_mr_ne, hn_t_pos.ne', h2r_ne, h2t_ne]
      rw [halg]
      have hgoal_rew : (2 / (m : ℝ)) ^ t / (t.factorial : ℝ) =
          (m : ℝ) ^ t * ((2 : ℝ) ^ t * (m : ℝ) ^ t / ((n : ℝ) ^ t * (t.factorial : ℝ))) := by
        have hn_r : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
        rw [hn_r, ← pow_mul, div_pow]
        have hm3_ne : (m : ℝ) ^ (3 * t) ≠ 0 := pow_ne_zero _ hm_pos.ne'
        field_simp [ht_pos.ne', hm3_ne, hm_pos.ne']
        rw [← pow_mul, mul_comm]
      rw [hgoal_rew]
      exact mul_le_mul_of_nonneg_right hmfac_le (by positivity)
    have hsum_Icc : Ttail / M ≤ ∑ t ∈ Finset.Icc 2 m, x ^ t / (t.factorial : ℝ) := by
      dsimp only [Ttail]; rw [Finset.mul_sum, Finset.sum_div]; exact Finset.sum_le_sum hterm_le
    have hshift : ∑ t ∈ Finset.Icc 2 m, x ^ t / (t.factorial : ℝ) ≤
        x ^ 2 * ∑ s ∈ Finset.range (m - 1), x ^ s / (s.factorial : ℝ) := by
      have himg : Finset.Icc 2 m = (Finset.range (m - 1)).image (· + 2) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ht; exact ⟨t - 2, by omega, by omega⟩
        · rintro ⟨s, hs, rfl⟩; omega
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hfac : (s.factorial : ℝ) ≤ ((s + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      have hpow_eq : x ^ (s + 2) = x ^ 2 * x ^ s := by rw [add_comm, pow_add]
      rw [hpow_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    have hexp_le : ∑ s ∈ Finset.range (m - 1), x ^ s / (s.factorial : ℝ) ≤ 3 := by
      calc ∑ s ∈ Finset.range (m - 1), x ^ s / (s.factorial : ℝ)
          ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx_nn (m - 1)
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hx_le1
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Ttail / M ≤ x ^ 2 * ∑ s ∈ Finset.range (m - 1), x ^ s / (s.factorial : ℝ) :=
          hsum_Icc.trans hshift
      _ ≤ x ^ 2 * 3 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 12 / (m : ℝ) ^ 2 := by dsimp only [x]; ring
  have hcomb : |T0 / M + T1 / M + Ttail / M - (1 - 4 / (3 * (m : ℝ)))| ≤
      20 / (m : ℝ) ^ 2 := by
    have hsplit : T0 / M + T1 / M + Ttail / M - (1 - 4 / (3 * (m : ℝ))) =
        (T0 / M - (1 - 2 / (m : ℝ))) + (T1 / M - 2 / (3 * (m : ℝ))) + Ttail / M := by ring
    rw [hsplit]
    have h1 := abs_add_le ((T0 / M - (1 - 2 / (m : ℝ))) + (T1 / M - 2 / (3 * (m : ℝ))))
      (Ttail / M)
    have h2 := abs_add_le (T0 / M - (1 - 2 / (m : ℝ))) (T1 / M - 2 / (3 * (m : ℝ)))
    rw [abs_of_nonneg hTtail_nn] at h1
    have h19 : (5 : ℝ) / (m : ℝ) ^ 2 + 2 / (m : ℝ) ^ 2 + 12 / (m : ℝ) ^ 2 ≤ 20 / (m : ℝ) ^ 2 := by
      rw [show (5 : ℝ) / (m : ℝ) ^ 2 + 2 / (m : ℝ) ^ 2 + 12 / (m : ℝ) ^ 2 =
          19 / (m : ℝ) ^ 2 by ring]
      gcongr; norm_num
    linarith only [h1, h2, hT0_bd, hT1_bd, hTtail_le, h19]
  rw [← add_assoc]
  change |(m : ℝ) * (T0 / M + T1 / M + Ttail / M - 1) - (-4 / 3)| ≤ 20 / (m : ℝ)
  rw [show (m : ℝ) * (T0 / M + T1 / M + Ttail / M - 1) - (-4 / 3) =
      (m : ℝ) * (T0 / M + T1 / M + Ttail / M - (1 - 4 / (3 * (m : ℝ)))) by
    field_simp [hm_pos.ne']; ring, abs_mul, abs_of_pos hm_pos]
  calc (m : ℝ) * |T0 / M + T1 / M + Ttail / M - (1 - 4 / (3 * (m : ℝ)))|
      ≤ (m : ℝ) * (20 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcomb hm_pos.le
    _ = 20 / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma tendsto_cube_factor2 :
    Tendsto (fun m : ℕ ↦
      (m : ℝ) * (((m ^ 3 : ℕ) : ℝ) ^ m / ((m ^ 3).descFactorial m : ℝ) - 1))
      atTop (nhds (1 / 2)) := by
  refine tendsto_mul_sub_one_of_abs_le (C := 5) (M₀ := 4) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set n := m ^ 3
  have hn1 : 1 ≤ n := Nat.one_le_pow 3 m (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmn : m ≤ n := Nat.le_self_pow (by omega : 3 ≠ 0) m
  set p := (n.descFactorial m : ℝ) / (n : ℝ) ^ m
  have hp_eq : p = ∏ j ∈ Finset.range m, (1 - (j : ℝ) / (n : ℝ)) :=
    descFactorial_div_pow_eq_prod hn1 hmn
  set S := ∑ j ∈ Finset.range m, (j : ℝ) / (n : ℝ)
  have hS_eq : S = 1 / (2 * (m : ℝ)) - 1 / (2 * (m : ℝ) ^ 2) := by
    dsimp only [S]; rw [← Finset.sum_div, sum_range_cast_eq, show (n : ℝ) = (m : ℝ) ^ 3 by
      exact_mod_cast rfl]
    field_simp [hm_pos.ne']
  have hS_1 : S ≤ 1 := by
    rw [hS_eq]
    have : 1 / (2 * (m : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) by positivity]
  have hprod := prod_one_sub_bounds (N := m) (fun j ↦ (j : ℝ) / (n : ℝ))
    (fun j _ ↦ by positivity)
    (fun j hj ↦ (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ n))) hS_1
  rw [← hp_eq] at hprod
  have hS_sq : S ^ 2 ≤ 1 / (4 * (m : ℝ) ^ 2) := by
    have hS_le : S ≤ 1 / (2 * (m : ℝ)) := by
      rw [hS_eq]; linarith [show (0 : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) by positivity]
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc S ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hS_nn hS_le 2
      _ = 1 / (4 * (m : ℝ) ^ 2) := by ring
  have hp_err : |p - (1 - 1 / (2 * (m : ℝ)))| ≤ 1 / (m : ℝ) ^ 2 := by
    change 1 - S ≤ p ∧ p ≤ 1 - S + S ^ 2 at hprod
    have hlo' : 1 - S ≤ p := hprod.1
    have hhi' : p ≤ 1 - S + 1 / (4 * (m : ℝ) ^ 2) := by linarith only [hprod.2, hS_sq]
    rw [hS_eq] at hlo' hhi'
    have h3_4 : 1 / (2 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) ^ 2 := by
      rw [show 1 / (2 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) = (3 / 4 : ℝ) / (m : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact abs_le.mpr ⟨by linarith only [hlo', show (0 : ℝ) ≤ 1 / (2 * (m : ℝ) ^ 2) by positivity,
      show (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 by positivity], by linarith only [hhi', h3_4]⟩
  have hp_half : 1 / 2 ≤ p := by
    have h1 : 1 / (2 * (m : ℝ)) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h2 : 1 / (m : ℝ) ^ 2 ≤ 1 / 16 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hm_ge4])
    linarith [(abs_le.mp hp_err).1]
  have hp_inv : p⁻¹ = (n : ℝ) ^ m / (n.descFactorial m : ℝ) := by dsimp only [p]; rw [inv_div]
  have h_num : |1 - (1 + 1 / (2 * (m : ℝ))) * p| ≤ 5 / (2 * (m : ℝ) ^ 2) := by
    have hid : 1 - (1 + 1 / (2 * (m : ℝ))) * p =
        1 / (4 * (m : ℝ) ^ 2) - (1 + 1 / (2 * (m : ℝ))) * (p - (1 - 1 / (2 * (m : ℝ)))) := by
      field_simp [hm_pos.ne']; ring
    have h1m2 : 1 + 1 / (2 * (m : ℝ)) ≤ 2 := by
      have : 1 / (2 * (m : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith only [hm_ge4])
      linarith
    have h1m_nn : 0 ≤ 1 + 1 / (2 * (m : ℝ)) := by positivity
    rw [hid]
    calc |1 / (4 * (m : ℝ) ^ 2) -
            (1 + 1 / (2 * (m : ℝ))) * (p - (1 - 1 / (2 * (m : ℝ))))|
        ≤ |1 / (4 * (m : ℝ) ^ 2)| +
            |(1 + 1 / (2 * (m : ℝ))) * (p - (1 - 1 / (2 * (m : ℝ))))| := abs_sub _ _
      _ = 1 / (4 * (m : ℝ) ^ 2) +
            (1 + 1 / (2 * (m : ℝ))) * |p - (1 - 1 / (2 * (m : ℝ)))| := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg h1m_nn]
      _ ≤ 1 / (4 * (m : ℝ) ^ 2) + 2 * (1 / (m : ℝ) ^ 2) := by gcongr
      _ = 9 / (4 * (m : ℝ) ^ 2) := by ring
      _ ≤ 5 / (2 * (m : ℝ) ^ 2) := by
          rw [show (5 : ℝ) / (2 * (m : ℝ) ^ 2) = 10 / (4 * (m : ℝ) ^ 2) by ring]
          gcongr; norm_num
  have hA2_err : |((n : ℝ) ^ m / (n.descFactorial m : ℝ)) - (1 + 1 / (2 * (m : ℝ)))| ≤
      5 / (m : ℝ) ^ 2 := by
    rw [← hp_inv, show p⁻¹ - (1 + 1 / (2 * (m : ℝ))) =
        (1 - (1 + 1 / (2 * (m : ℝ))) * p) / p by field_simp [(by linarith : p ≠ 0)]]
    rw [abs_div, abs_of_pos (by linarith only [hp_half] : 0 < p)]
    calc |1 - (1 + 1 / (2 * (m : ℝ))) * p| / p
        ≤ (5 / (2 * (m : ℝ) ^ 2)) / (1 / 2) :=
          div_le_div₀ (by positivity) h_num (by norm_num) hp_half
      _ = 5 / (m : ℝ) ^ 2 := by ring
  rw [show (m : ℝ) * (((n : ℝ) ^ m / (n.descFactorial m : ℝ)) - 1) - 1 / 2 =
      (m : ℝ) * (((n : ℝ) ^ m / (n.descFactorial m : ℝ)) - (1 + 1 / (2 * (m : ℝ)))) by
    field_simp [hm_pos.ne']; ring, abs_mul, abs_of_pos hm_pos]
  calc (m : ℝ) * |((n : ℝ) ^ m / (n.descFactorial m : ℝ)) - (1 + 1 / (2 * (m : ℝ)))|
      ≤ (m : ℝ) * (5 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hA2_err hm_pos.le
    _ = 5 / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma cube_saddle_estimates {m : ℕ} (hm : 4 ≤ m) :
    let n := m ^ 3
    let k := m ^ 3 - m
    let ω := stirlingSecondSaddlePoint n k
    0 < ω ∧ ω ≤ 8 / (3 * (m : ℝ) ^ 2) ∧
      |(k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))| ≤ 3 / (m : ℝ) ^ 3 ∧
      |(n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ)))| ≤ 8 / (m : ℝ) ^ 3 ∧
      |Real.binetKernel ω - 1 / 12| ≤ ω ^ 2 / 720 := by
  dsimp only; set n := m ^ 3; set k := m ^ 3 - m; set ω := stirlingSecondSaddlePoint n k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hk1, hkm, h2m, hk_ge⟩ := cube_k_bounds (by omega : 2 ≤ m)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hω_pos : 0 < ω := stirlingSecondSaddlePoint_pos hk1 hkm
  have hω_bnds := stirlingSecondSaddlePoint_bounds hk1 hkm
  have hsub : ((n - k : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (show n - k = m by omega)
  have hm_le_kω : (m : ℝ) ≤ (k : ℝ) * ω := hsub ▸ hω_bnds.2.2.1
  have hkω_le_2m : (k : ℝ) * ω ≤ 2 * (m : ℝ) := hsub ▸ hω_bnds.2.2.2.1
  have hω_le : ω ≤ 8 / (3 * (m : ℝ) ^ 2) := by
    calc ω = ((k : ℝ) * ω) / (k : ℝ) := by field_simp [hk_pos.ne']
      _ ≤ (2 * (m : ℝ)) / ((3 / 4 : ℝ) * (m : ℝ) ^ 3) :=
          div_le_div₀ (by positivity) hkω_le_2m (by positivity) hk_ge
      _ = 8 / (3 * (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
  have hbinet := binetKernel_bounds hω_pos
  have hbinet_err : |Real.binetKernel ω - 1 / 12| ≤ ω ^ 2 / 720 :=
    abs_le.mpr ⟨by linarith [hbinet.1], by linarith [hbinet.2, sq_nonneg ω]⟩
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hbinet_id : ω * Real.exp ω / (Real.exp ω - 1) =
      1 + ω / 2 + ω ^ 2 * Real.binetKernel ω := by
    rw [Real.binetKernel_def]; field_simp [hω_pos.ne', hden_pos.ne']; ring
  have heq := stirlingSecondSaddlePoint_eq hk1 hkm
  change (k : ℝ) * (ω * Real.exp ω / (Real.exp ω - 1)) = (n : ℝ) at heq
  rw [hbinet_id] at heq
  have hkω_id : (k : ℝ) * ω = 2 * (m : ℝ) - 2 * (k : ℝ) * ω ^ 2 * Real.binetKernel ω := by
    have hn_eq : (n : ℝ) = (k : ℝ) + (m : ℝ) := by
      have : n = k + m := by omega
      exact_mod_cast this
    linarith only [heq, hn_eq]
  have hkω_coarse : |2 * (m : ℝ) - (k : ℝ) * ω| ≤ 1 / (m : ℝ) := by
    have hbin_pos : 0 < Real.binetKernel ω := Real.binetKernel_pos hω_pos
    have hdiff_nn : 0 ≤ 2 * (m : ℝ) - (k : ℝ) * ω := by
      rw [show 2 * (m : ℝ) - (k : ℝ) * ω = 2 * (k : ℝ) * ω ^ 2 * Real.binetKernel ω by
        linarith only [hkω_id]]
      positivity
    rw [abs_of_nonneg hdiff_nn]
    calc 2 * (m : ℝ) - (k : ℝ) * ω
        = 2 * ((k : ℝ) * ω) * ω * Real.binetKernel ω := by linarith only [hkω_id]
      _ ≤ 2 * (2 * (m : ℝ)) * (8 / (3 * (m : ℝ) ^ 2)) * (1 / 12) := by
          gcongr; exact hbinet.2.le
      _ = 8 / (9 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
      _ ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith only [hm_pos]
  have hm_sq_sub : ((m : ℝ) ^ 2 - 1) ≥ (3 / 4 : ℝ) * (m : ℝ) ^ 2 := by
    nlinarith only [hm_ge4]
  have h4m_diff : 4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ) ≤ 6 / (m : ℝ) ^ 3 := by
    have hk_r : (k : ℝ) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
      rw [Nat.cast_sub (by omega : m ≤ m ^ 3), Nat.cast_pow]; ring
    have hid : 4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ) =
        4 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) := by
      rw [hk_r]; field_simp [hm_pos.ne', (by nlinarith only [hm_ge4] : (m : ℝ) ^ 2 - 1 ≠ 0)]; ring
    rw [hid]
    calc 4 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
        ≤ 4 / ((m : ℝ) * ((3 / 4 : ℝ) * (m : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hm_sq_sub hm_pos.le)
      _ = 16 / (3 * (m : ℝ) ^ 3) := by ring
      _ ≤ 6 / (m : ℝ) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h16 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
          linarith only [h16]
  have h4m_ge : 4 / (m : ℝ) ≤ 4 * (m : ℝ) ^ 2 / (k : ℝ) := by
    have hk_le : (k : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hkm.le
    calc 4 / (m : ℝ) = 4 * (m : ℝ) ^ 2 / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']
      _ ≤ 4 * (m : ℝ) ^ 2 / (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos hk_le
  have hkω2_err : |(k : ℝ) * ω ^ 2 - 4 / (m : ℝ)| ≤ 12 / (m : ℝ) ^ 3 := by
    have hid : (k : ℝ) * ω ^ 2 - 4 / (m : ℝ) =
        (((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2) / (k : ℝ) +
          (4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ)) := by
      field_simp [hk_pos.ne', hm_pos.ne']; ring
    have h1 : |(((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2) / (k : ℝ)| ≤ 6 / (m : ℝ) ^ 3 := by
      rw [abs_div, abs_of_pos hk_pos,
        show ((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2 =
          ((k : ℝ) * ω - 2 * (m : ℝ)) * ((k : ℝ) * ω + 2 * (m : ℝ)) by ring,
        abs_mul, abs_sub_comm ((k : ℝ) * ω), abs_of_pos (by positivity : 0 < (k : ℝ) * ω + 2 * m)]
      calc |2 * (m : ℝ) - (k : ℝ) * ω| * ((k : ℝ) * ω + 2 * (m : ℝ)) / (k : ℝ)
          ≤ (1 / (m : ℝ)) * (4 * (m : ℝ)) / ((3 / 4 : ℝ) * (m : ℝ) ^ 3) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hkω_coarse (by linarith only [hkω_le_2m]) (by positivity) (by positivity))
              (by positivity) hk_ge
        _ = 16 / (3 * (m : ℝ) ^ 3) := by field_simp [hm_pos.ne']; ring
        _ ≤ 6 / (m : ℝ) ^ 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h16 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
            linarith only [h16]
    rw [hid]
    exact (abs_add_le _ _).trans (by
      rw [abs_of_nonneg (sub_nonneg.mpr h4m_ge),
        show (12 : ℝ) / (m : ℝ) ^ 3 = 6 / (m : ℝ) ^ 3 + 6 / (m : ℝ) ^ 3 by ring]
      linarith only [h1, h4m_diff])
  have hkω2_le : (k : ℝ) * ω ^ 2 ≤ 6 / (m : ℝ) := by
    have hk_le : (k : ℝ) * ω ^ 2 ≤ (2 * (m : ℝ)) * (8 / (3 * (m : ℝ) ^ 2)) := by
      calc (k : ℝ) * ω ^ 2 = ((k : ℝ) * ω) * ω := by ring
        _ ≤ (2 * (m : ℝ)) * (8 / (3 * (m : ℝ) ^ 2)) := by gcongr
    have : 2 * (m : ℝ) * (8 / (3 * (m : ℝ) ^ 2)) = 16 / (3 * (m : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    linarith only [hk_le, this, show 16 / (3 * (m : ℝ)) ≤ 6 / (m : ℝ) by
      rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith only [hm_pos]]
  have hkω_sharp : |(k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))| ≤ 3 / (m : ℝ) ^ 3 := by
    have hid : (k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ))) =
        -2 * ((k : ℝ) * ω ^ 2) * (Real.binetKernel ω - 1 / 12) -
          (1 / 6 : ℝ) * ((k : ℝ) * ω ^ 2 - 4 / (m : ℝ)) := by
      rw [hkω_id]; ring
    have hω_sq_le : ω ^ 2 ≤ 64 / (9 * (m : ℝ) ^ 4) := by
      calc ω ^ 2 ≤ (8 / (3 * (m : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ hω_pos.le hω_le 2
        _ = 64 / (9 * (m : ℝ) ^ 4) := by ring
    have h_t1 : |2 * ((k : ℝ) * ω ^ 2) * (Real.binetKernel ω - 1 / 12)| ≤ 1 / (m : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((k : ℝ) * ω ^ 2))]
      calc 2 * ((k : ℝ) * ω ^ 2) * |Real.binetKernel ω - 1 / 12|
          ≤ 2 * (6 / (m : ℝ)) * (ω ^ 2 / 720) := by gcongr
        _ ≤ 2 * (6 / (m : ℝ)) * (64 / (9 * (m : ℝ) ^ 4) / 720) := by gcongr
        _ = 16 / (135 * (m : ℝ) ^ 5) := by ring
        _ ≤ 1 / (m : ℝ) ^ 3 := by
            have h16 : (16 : ℝ) ≤ 135 * (m : ℝ) ^ 2 := by nlinarith only [hm_ge4]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc 16 * (m : ℝ) ^ 3 ≤ (135 * (m : ℝ) ^ 2) * (m : ℝ) ^ 3 := by gcongr
              _ = 1 * (135 * (m : ℝ) ^ 5) := by ring
    rw [hid,
      show -2 * ((k : ℝ) * ω ^ 2) * (Real.binetKernel ω - 1 / 12) -
          (1 / 6 : ℝ) * ((k : ℝ) * ω ^ 2 - 4 / (m : ℝ)) =
          -(2 * ((k : ℝ) * ω ^ 2) * (Real.binetKernel ω - 1 / 12) +
            (1 / 6 : ℝ) * ((k : ℝ) * ω ^ 2 - 4 / (m : ℝ))) by ring,
      abs_neg]
    have htri := abs_add_le (2 * ((k : ℝ) * ω ^ 2) * (Real.binetKernel ω - 1 / 12))
      ((1 / 6 : ℝ) * ((k : ℝ) * ω ^ 2 - 4 / (m : ℝ)))
    have h_t2 : |(1 / 6 : ℝ) * ((k : ℝ) * ω ^ 2 - 4 / (m : ℝ))| ≤ 2 / (m : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
      calc (1 / 6 : ℝ) * |(k : ℝ) * ω ^ 2 - 4 / (m : ℝ)| ≤ (1 / 6 : ℝ) * (12 / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hkω2_err (by norm_num)
        _ = 2 / (m : ℝ) ^ 3 := by ring
    rw [show (3 : ℝ) / (m : ℝ) ^ 3 = 1 / (m : ℝ) ^ 3 + 2 / (m : ℝ) ^ 3 by ring]
    linarith only [htri, h_t1, h_t2]
  have hmω_err : |(m : ℝ) * ω - 2 / (m : ℝ)| ≤ 5 / (m : ℝ) ^ 3 := by
    have hid : (m : ℝ) * ω - 2 / (m : ℝ) =
        ((m : ℝ) / (k : ℝ)) * ((k : ℝ) * ω - 2 * (m : ℝ)) +
          (2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ)) := by
      field_simp [hk_pos.ne', hm_pos.ne']; ring
    have h1 : |((m : ℝ) / (k : ℝ)) * ((k : ℝ) * ω - 2 * (m : ℝ))| ≤ 2 / (m : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (m : ℝ) / (k : ℝ)), abs_sub_comm]
      calc ((m : ℝ) / (k : ℝ)) * |2 * (m : ℝ) - (k : ℝ) * ω|
          ≤ ((m : ℝ) / ((3 / 4 : ℝ) * (m : ℝ) ^ 3)) * (1 / (m : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_left hm_pos.le (by positivity) hk_ge)
              hkω_coarse (by positivity) (by positivity)
        _ = (4 / 3 : ℝ) / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']
        _ ≤ 2 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h2 : 0 ≤ 2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ) := by
      rw [show 2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ) =
          (4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ)) / 2 by ring]
      linarith only [h4m_ge]
    have h3 : 2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ) ≤ 3 / (m : ℝ) ^ 3 := by
      rw [show 2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ) =
          (4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ)) / 2 by ring,
        show (3 : ℝ) / (m : ℝ) ^ 3 = (6 / (m : ℝ) ^ 3) / 2 by ring]
      exact div_le_div_of_nonneg_right h4m_diff (by norm_num)
    rw [hid]
    have htri := abs_add_le (((m : ℝ) / (k : ℝ)) * ((k : ℝ) * ω - 2 * (m : ℝ)))
      (2 * (m : ℝ) ^ 2 / (k : ℝ) - 2 / (m : ℝ))
    rw [abs_of_nonneg h2] at htri
    rw [show (5 : ℝ) / (m : ℝ) ^ 3 = 2 / (m : ℝ) ^ 3 + 3 / (m : ℝ) ^ 3 by ring]
    linarith only [htri, h1, h3]
  have hnω_err : |(n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ)))| ≤ 8 / (m : ℝ) ^ 3 := by
    have hn_eq : (n : ℝ) = (k : ℝ) + (m : ℝ) := by exact_mod_cast (by omega : n = k + m)
    rw [hn_eq, add_mul, show (k : ℝ) * ω + (m : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ))) =
        ((k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))) + ((m : ℝ) * ω - 2 / (m : ℝ)) by ring,
      show (8 : ℝ) / (m : ℝ) ^ 3 = 3 / (m : ℝ) ^ 3 + 5 / (m : ℝ) ^ 3 by ring]
    linarith only [abs_add_le ((k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ))))
      ((m : ℝ) * ω - 2 / (m : ℝ)), hkω_sharp, hmω_err]
  exact ⟨hω_pos, hω_le, hkω_sharp, hnω_err, hbinet_err⟩

private lemma tendsto_cube_factor3 :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * ((((m ^ 3 : ℕ) : ℝ) *
        stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m) / (2 * (m : ℝ))) ^ m *
        Real.exp (m : ℝ) *
        (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m) /
          (Real.exp (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m)) - 1)) ^ (m ^ 3 - m) - 1))
      atTop (nhds (5 / 6)) := by
  refine tendsto_mul_sub_one_of_abs_le (C := 10) (M₀ := 30) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge30 : (30 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_ge : (900 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge30]
  obtain ⟨_, hkm, _, _⟩ := cube_k_bounds (by omega : 2 ≤ m)
  set n := m ^ 3; set k := m ^ 3 - m; set ω := stirlingSecondSaddlePoint n k
  have hω_ne : ω ≠ 0 := (stirlingSecondSaddlePoint_pos (by omega : 1 ≤ k) hkm).ne'
  obtain ⟨hω_pos, hω_le, hkω_err, hnω_err, hbinet_err⟩ := cube_saddle_estimates (by omega : 4 ≤ m)
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hω_le_sixth : ω ≤ 1 / 6 := hω_le.trans (by
    calc 8 / (3 * (m : ℝ) ^ 2) ≤ 8 / (3 * 30 ^ 2) := by gcongr
      _ ≤ 1 / 6 := by norm_num)
  have hr_y_pos : 0 < (n : ℝ) * ω / (2 * (m : ℝ)) := by positivity
  have hu_pos : 0 < ω / (Real.exp ω - 1) := by positivity
  have hA3_exp : (((n : ℝ) * ω / (2 * (m : ℝ))) ^ m * Real.exp (m : ℝ) *
      (ω / (Real.exp ω - 1)) ^ k) =
      Real.exp ((m : ℝ) * Real.log ((n : ℝ) * ω / (2 * (m : ℝ))) +
        ((m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)))) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hr_y_pos, Real.exp_log hu_pos]; ring
  set r := (n : ℝ) * ω / (2 * (m : ℝ)) - 1
  have hr_err : |r - 2 / (3 * (m : ℝ) ^ 2)| ≤ 4 / (m : ℝ) ^ 4 := by
    have hid : r - 2 / (3 * (m : ℝ) ^ 2) =
        ((n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ)))) / (2 * (m : ℝ)) := by
      dsimp only [r]; field_simp [hm_pos.ne']; ring
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))]
    calc |(n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ)))| / (2 * (m : ℝ))
        ≤ (8 / (m : ℝ) ^ 3) / (2 * (m : ℝ)) := by gcongr
      _ = 4 / (m : ℝ) ^ 4 := by ring
  have hr_abs : |r| ≤ 1 / (m : ℝ) ^ 2 := by
    have htri := abs_add_le (r - 2 / (3 * (m : ℝ) ^ 2)) (2 / (3 * (m : ℝ) ^ 2))
    rw [sub_add_cancel, abs_of_pos (by positivity : 0 < 2 / (3 * (m : ℝ) ^ 2))] at htri
    have h4m : 4 / (m : ℝ) ^ 4 ≤ 1 / (3 * (m : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm2_ge, sq_nonneg (m : ℝ)]
    have hfrac : (1 : ℝ) / (3 * (m : ℝ) ^ 2) + 2 / (3 * (m : ℝ) ^ 2) = 1 / (m : ℝ) ^ 2 := by ring
    linarith only [htri, hr_err, h4m, hfrac]
  have hr_half : |r| ≤ 1 / 2 := hr_abs.trans (by
    calc 1 / (m : ℝ) ^ 2 ≤ 1 / 30 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num)
  have hlog_r_err : |(m : ℝ) * Real.log ((n : ℝ) * ω / (2 * (m : ℝ))) - 2 / (3 * (m : ℝ))| ≤
      6 / (m : ℝ) ^ 3 := by
    rw [show (n : ℝ) * ω / (2 * (m : ℝ)) = 1 + r by dsimp only [r]; ring]
    have hlog := abs_log_one_add_sub_self_le hr_half
    have h1 : |Real.log (1 + r) - 2 / (3 * (m : ℝ) ^ 2)| ≤ 6 / (m : ℝ) ^ 4 := by
      have hr2 : 2 * r ^ 2 ≤ 2 / (m : ℝ) ^ 4 := by
        calc 2 * r ^ 2 = 2 * |r| ^ 2 := by rw [sq_abs]
          _ ≤ 2 * (1 / (m : ℝ) ^ 2) ^ 2 := by gcongr
          _ = 2 / (m : ℝ) ^ 4 := by ring
      have htri := abs_add_le (Real.log (1 + r) - r) (r - 2 / (3 * (m : ℝ) ^ 2))
      rw [show (Real.log (1 + r) - r) + (r - 2 / (3 * (m : ℝ) ^ 2)) =
          Real.log (1 + r) - 2 / (3 * (m : ℝ) ^ 2) by ring] at htri
      have h6 : (2 : ℝ) / (m : ℝ) ^ 4 + 4 / (m : ℝ) ^ 4 = 6 / (m : ℝ) ^ 4 := by ring
      linarith only [htri, hlog, hr2, hr_err, h6]
    rw [show (m : ℝ) * Real.log (1 + r) - 2 / (3 * (m : ℝ)) =
        (m : ℝ) * (Real.log (1 + r) - 2 / (3 * (m : ℝ) ^ 2)) by
      field_simp [hm_pos.ne'], abs_mul, abs_of_pos hm_pos]
    calc (m : ℝ) * |Real.log (1 + r) - 2 / (3 * (m : ℝ) ^ 2)|
        ≤ (m : ℝ) * (6 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left h1 hm_pos.le
      _ = 6 / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']
  set b := Real.binetKernel ω
  set x := -ω / 2 + ω ^ 2 * b
  have hu_eq : ω / (Real.exp ω - 1) = 1 + x := by
    dsimp only [x, b]; rw [Real.binetKernel_def]; field_simp [hω_ne, hden_pos.ne']; ring
  have hb_pos : 0 < b := Real.binetKernel_pos hω_pos
  have hb_lt : b < 1 / 12 := (binetKernel_bounds hω_pos).2
  have hx_abs : |x| ≤ ω := by
    have htri := abs_add_le (-ω / 2) (ω ^ 2 * b)
    rw [abs_div, abs_neg, abs_of_pos hω_pos, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos (by positivity : 0 < ω ^ 2 * b)] at htri
    nlinarith only [htri, hω_pos, hω_le_sixth, hb_lt]
  have hx_half : |x| ≤ 1 / 2 := hx_abs.trans (hω_le_sixth.trans (by norm_num))
  have hlog_u_err : |Real.log (ω / (Real.exp ω - 1)) - (-ω / 2 - ω ^ 2 / 24)| ≤ 3 * ω ^ 3 := by
    rw [hu_eq]
    have hquad := abs_log_one_add_sub_quad_le hx_half
    have halg : x - x ^ 2 / 2 - (-ω / 2 - ω ^ 2 / 24) =
        ω ^ 2 * (b - 1 / 12) + ω ^ 3 * b / 2 - ω ^ 4 * b ^ 2 / 2 := by
      dsimp only [x]; ring
    have hrem_bd : |x - x ^ 2 / 2 - (-ω / 2 - ω ^ 2 / 24)| ≤ ω ^ 3 := by
      rw [halg]
      have h1 : |ω ^ 2 * (b - 1 / 12)| ≤ ω ^ 4 / 720 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hω_pos)]
        calc ω ^ 2 * |b - 1 / 12| ≤ ω ^ 2 * (ω ^ 2 / 720) := by gcongr
          _ = ω ^ 4 / 720 := by ring
      have h2 : |ω ^ 3 * b / 2| ≤ ω ^ 3 / 24 := by
        rw [abs_of_pos (by positivity : 0 < ω ^ 3 * b / 2)]; nlinarith [hb_lt, pow_pos hω_pos 3]
      have h3 : |ω ^ 4 * b ^ 2 / 2| ≤ ω ^ 4 / 288 := by
        rw [abs_of_pos (by positivity : 0 < ω ^ 4 * b ^ 2 / 2)]
        have hb2 : b ^ 2 ≤ 1 / 144 := by nlinarith only [hb_pos, hb_lt]
        nlinarith only [hb2, pow_pos hω_pos 4]
      have htri := abs_add_le (ω ^ 2 * (b - 1 / 12) + ω ^ 3 * b / 2) (-(ω ^ 4 * b ^ 2 / 2))
      have htri2 := abs_add_le (ω ^ 2 * (b - 1 / 12)) (ω ^ 3 * b / 2)
      rw [← sub_eq_add_neg, abs_neg] at htri
      have hω4_le : ω ^ 4 ≤ ω ^ 3 := by
        have : ω ^ 4 = ω * ω ^ 3 := by ring
        nlinarith only [this, hω_le_sixth, pow_pos hω_pos 3]
      have h720 : ω ^ 4 / 720 ≤ ω ^ 3 / 720 := div_le_div_of_nonneg_right hω4_le (by norm_num)
      have h288 : ω ^ 4 / 288 ≤ ω ^ 3 / 288 := div_le_div_of_nonneg_right hω4_le (by norm_num)
      have hsum_ω3 : ω ^ 3 / 720 + ω ^ 3 / 24 + ω ^ 3 / 288 ≤ ω ^ 3 := by
        rw [show ω ^ 3 / 720 + ω ^ 3 / 24 + ω ^ 3 / 288 = (67 / 1440 : ℝ) * ω ^ 3 by ring]
        linarith only [pow_pos hω_pos 3]
      linarith only [htri, htri2, h1, h2, h3, h720, h288, hsum_ω3]
    have htri := abs_add_le (Real.log (1 + x) - (x - x ^ 2 / 2))
      (x - x ^ 2 / 2 - (-ω / 2 - ω ^ 2 / 24))
    rw [show (Real.log (1 + x) - (x - x ^ 2 / 2)) + (x - x ^ 2 / 2 - (-ω / 2 - ω ^ 2 / 24)) =
        Real.log (1 + x) - (-ω / 2 - ω ^ 2 / 24) by ring] at htri
    have hx3 : 2 * |x| ^ 3 ≤ 2 * ω ^ 3 := by gcongr
    have h3ω : (2 : ℝ) * ω ^ 3 + ω ^ 3 = 3 * ω ^ 3 := by ring
    linarith only [htri, hquad, hx3, hrem_bd, h3ω]
  have hkω2_err : |(k : ℝ) * ω ^ 2 - 4 / (m : ℝ)| ≤ 12 / (m : ℝ) ^ 3 := by
    have hm_le_kω : (m : ℝ) ≤ (k : ℝ) * ω := by
      have hb := (stirlingSecondSaddlePoint_bounds
        (cube_k_bounds (by omega : 2 ≤ m)).1 hkm).2.2.1
      rwa [show n - k = m by omega] at hb
    have hdiff : |(k : ℝ) * ω - 2 * (m : ℝ)| ≤ 1 / (m : ℝ) := by
      have htri := abs_add_le ((k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ))))
        (-2 / (3 * (m : ℝ)))
      rw [show ((k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))) + (-2 / (3 * (m : ℝ))) =
          (k : ℝ) * ω - 2 * (m : ℝ) by ring,
        abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_pos (by positivity : 0 < 3 * (m : ℝ))] at htri
      have : 3 / (m : ℝ) ^ 3 ≤ 1 / (3 * (m : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hm2_ge, hm_pos]
      have h1m : (1 : ℝ) / (3 * (m : ℝ)) + 2 / (3 * (m : ℝ)) = 1 / (m : ℝ) := by ring
      linarith only [htri, hkω_err, this, h1m]
    have h_k : (3 / 4 : ℝ) * (m : ℝ) ^ 3 ≤ (k : ℝ) := (cube_k_bounds (by omega : 2 ≤ m)).2.2.2
    have h_k_le : (k : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hkm.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hm2_sub : (3 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 - 1 := by nlinarith only [hm_ge30]
    have hk_fac : (k : ℝ) = (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by
      dsimp only [k]
      rw [Nat.cast_sub (Nat.le_self_pow (by omega : 3 ≠ 0) m), Nat.cast_pow]; ring
    have h4diff : 0 ≤ 4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ) ∧
        4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ) ≤ 6 / (m : ℝ) ^ 3 := by
      constructor
      · rw [sub_nonneg, div_le_div_iff₀ hm_pos hk_pos]
        calc 4 * (k : ℝ) ≤ 4 * (m : ℝ) ^ 3 := by gcongr
          _ = 4 * (m : ℝ) ^ 2 * (m : ℝ) := by ring
      · rw [show 4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ) = 4 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1)) by
          rw [hk_fac]; field_simp [hm_pos.ne', (by nlinarith only [hm_ge30] : (m : ℝ) ^ 2 - 1 ≠ 0)]
          ring]
        calc 4 / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
            ≤ 4 / ((m : ℝ) * ((3 / 4 : ℝ) * (m : ℝ) ^ 2)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (mul_le_mul_of_nonneg_left hm2_sub hm_pos.le)
          _ = (16 / 3 : ℝ) / (m : ℝ) ^ 3 := by ring
          _ ≤ 6 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h1 : |(((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2) / (k : ℝ)| ≤ 6 / (m : ℝ) ^ 3 := by
      have hkω_2m : (k : ℝ) * ω ≤ 2 * (m : ℝ) := by
        have hb := (stirlingSecondSaddlePoint_bounds
          (cube_k_bounds (by omega : 2 ≤ m)).1 hkm).2.2.2.1
        rwa [show n - k = m by omega] at hb
      rw [abs_div, abs_of_pos hk_pos, show ((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2 =
          ((k : ℝ) * ω - 2 * (m : ℝ)) * ((k : ℝ) * ω + 2 * (m : ℝ)) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < (k : ℝ) * ω + 2 * (m : ℝ))]
      calc |(k : ℝ) * ω - 2 * (m : ℝ)| * ((k : ℝ) * ω + 2 * (m : ℝ)) / (k : ℝ)
          ≤ (1 / (m : ℝ)) * (4 * (m : ℝ)) / ((3 / 4 : ℝ) * (m : ℝ) ^ 3) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hdiff (by linarith only [hkω_2m]) (by positivity) (by positivity))
              (by positivity) h_k
        _ = (16 / 3 : ℝ) / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']; ring
        _ ≤ 6 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [show (k : ℝ) * ω ^ 2 - 4 / (m : ℝ) =
        (((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2) / (k : ℝ) +
          (4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ)) by field_simp [hk_pos.ne', hm_pos.ne']; ring]
    have htri := abs_add_le ((((k : ℝ) * ω) ^ 2 - (2 * (m : ℝ)) ^ 2) / (k : ℝ))
      (4 * (m : ℝ) ^ 2 / (k : ℝ) - 4 / (m : ℝ))
    rw [abs_of_nonneg h4diff.1] at htri
    have h12 : (6 : ℝ) / (m : ℝ) ^ 3 + 6 / (m : ℝ) ^ 3 = 12 / (m : ℝ) ^ 3 := by ring
    linarith only [htri, h1, h4diff.2, h12]
  have hlog_u_m : |(m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)) - 1 / (6 * (m : ℝ))| ≤
      84 / (m : ℝ) ^ 3 := by
    have hω3 : (k : ℝ) * (3 * ω ^ 3) ≤ 81 / (m : ℝ) ^ 3 := by
      have hk_le : (k : ℝ) ≤ (m : ℝ) ^ 3 := by exact_mod_cast hkm.le
      have hω_3 : ω ≤ 3 / (m : ℝ) ^ 2 := hω_le.trans (by
        rw [show (8 : ℝ) / (3 * (m : ℝ) ^ 2) = (8 / 3 : ℝ) / (m : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity))
      calc (k : ℝ) * (3 * ω ^ 3) ≤ (m : ℝ) ^ 3 * (3 * (3 / (m : ℝ) ^ 2) ^ 3) := by gcongr
        _ = 81 / (m : ℝ) ^ 3 := by field_simp [hm_pos.ne']; ring
    have hkmul : |(k : ℝ) * Real.log (ω / (Real.exp ω - 1)) -
        (-(k : ℝ) * ω / 2 - (k : ℝ) * ω ^ 2 / 24)| ≤ 81 / (m : ℝ) ^ 3 := by
      rw [show -(k : ℝ) * ω / 2 - (k : ℝ) * ω ^ 2 / 24 =
          (k : ℝ) * (-ω / 2 - ω ^ 2 / 24) by ring, ← mul_sub, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k)]
      exact (mul_le_mul_of_nonneg_left hlog_u_err (Nat.cast_nonneg k)).trans hω3
    have h_a : |(m : ℝ) - (k : ℝ) * ω / 2 - 1 / (3 * (m : ℝ))| ≤ 2 / (m : ℝ) ^ 3 := by
      rw [show (m : ℝ) - (k : ℝ) * ω / 2 - 1 / (3 * (m : ℝ)) =
          -((k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))) / 2 by ring,
        abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
      calc |(k : ℝ) * ω - (2 * (m : ℝ) - 2 / (3 * (m : ℝ)))| / 2
          ≤ (3 / (m : ℝ) ^ 3) / 2 := div_le_div_of_nonneg_right hkω_err (by norm_num)
        _ = (3 / 2 : ℝ) / (m : ℝ) ^ 3 := by ring
        _ ≤ 2 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h_b : |-(k : ℝ) * ω ^ 2 / 24 - (-1 / (6 * (m : ℝ)))| ≤ 1 / (m : ℝ) ^ 3 := by
      rw [show -(k : ℝ) * ω ^ 2 / 24 - (-1 / (6 * (m : ℝ))) =
          -((k : ℝ) * ω ^ 2 - 4 / (m : ℝ)) / 24 by ring, abs_div, abs_neg,
        show |(24 : ℝ)| = 24 by norm_num]
      calc |(k : ℝ) * ω ^ 2 - 4 / (m : ℝ)| / 24
          ≤ (12 / (m : ℝ) ^ 3) / 24 := div_le_div_of_nonneg_right hkω2_err (by norm_num)
        _ = (1 / 2 : ℝ) / (m : ℝ) ^ 3 := by ring
        _ ≤ 1 / (m : ℝ) ^ 3 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [show (m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)) - 1 / (6 * (m : ℝ)) =
        ((k : ℝ) * Real.log (ω / (Real.exp ω - 1)) - (-(k : ℝ) * ω / 2 - (k : ℝ) * ω ^ 2 / 24)) +
          (((m : ℝ) - (k : ℝ) * ω / 2 - 1 / (3 * (m : ℝ))) +
            (-(k : ℝ) * ω ^ 2 / 24 - (-1 / (6 * (m : ℝ))))) by ring]
    have t1 := abs_add_le ((k : ℝ) * Real.log (ω / (Real.exp ω - 1)) -
        (-(k : ℝ) * ω / 2 - (k : ℝ) * ω ^ 2 / 24))
      (((m : ℝ) - (k : ℝ) * ω / 2 - 1 / (3 * (m : ℝ))) +
        (-(k : ℝ) * ω ^ 2 / 24 - (-1 / (6 * (m : ℝ)))))
    have t2 := abs_add_le ((m : ℝ) - (k : ℝ) * ω / 2 - 1 / (3 * (m : ℝ)))
      (-(k : ℝ) * ω ^ 2 / 24 - (-1 / (6 * (m : ℝ))))
    have h84 : (81 : ℝ) / (m : ℝ) ^ 3 + 2 / (m : ℝ) ^ 3 + 1 / (m : ℝ) ^ 3 =
        84 / (m : ℝ) ^ 3 := by ring
    linarith only [t1, t2, hkmul, h_a, h_b, h84]
  set L := (m : ℝ) * Real.log ((n : ℝ) * ω / (2 * (m : ℝ))) +
    ((m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)))
  have hL_err : |L - 5 / (6 * (m : ℝ))| ≤ 90 / (m : ℝ) ^ 3 := by
    rw [show L - 5 / (6 * (m : ℝ)) =
        ((m : ℝ) * Real.log ((n : ℝ) * ω / (2 * (m : ℝ))) - 2 / (3 * (m : ℝ))) +
          ((m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)) - 1 / (6 * (m : ℝ))) by ring]
    have h90_eq : (6 : ℝ) / (m : ℝ) ^ 3 + 84 / (m : ℝ) ^ 3 = 90 / (m : ℝ) ^ 3 := by ring
    linarith only [abs_add_le
      ((m : ℝ) * Real.log ((n : ℝ) * ω / (2 * (m : ℝ))) - 2 / (3 * (m : ℝ)))
      ((m : ℝ) + (k : ℝ) * Real.log (ω / (Real.exp ω - 1)) - 1 / (6 * (m : ℝ))),
      hlog_r_err, hlog_u_m, h90_eq]
  have hL_abs : |L| ≤ 1 / (m : ℝ) := by
    have htri := abs_add_le (L - 5 / (6 * (m : ℝ))) (5 / (6 * (m : ℝ)))
    rw [sub_add_cancel, abs_of_pos (by positivity : 0 < 5 / (6 * (m : ℝ)))] at htri
    have h90 : 90 / (m : ℝ) ^ 3 ≤ 1 / (6 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm2_ge, hm_pos]
    have h1m : (1 : ℝ) / (6 * (m : ℝ)) + 5 / (6 * (m : ℝ)) = 1 / (m : ℝ) := by ring
    linarith only [htri, hL_err, h90, h1m]
  have hL_1 : |L| ≤ 1 := hL_abs.trans (div_le_one hm_pos |>.mpr (by linarith only [hm_ge30]))
  have hexp_L : |Real.exp L - (1 + 5 / (6 * (m : ℝ)))| ≤ 10 / (m : ℝ) ^ 2 := by
    have hexp_id := Real.abs_exp_sub_one_sub_id_le hL_1
    have hL2 : L ^ 2 ≤ 1 / (m : ℝ) ^ 2 := by
      rw [← sq_abs L]
      exact (pow_le_pow_left₀ (abs_nonneg _) hL_abs 2).trans_eq (by ring)
    have h90_le : 90 / (m : ℝ) ^ 3 ≤ 9 / (m : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm_ge30, hm_pos]
    have htri := abs_add_le (Real.exp L - 1 - L) (L - 5 / (6 * (m : ℝ)))
    rw [show (Real.exp L - 1 - L) + (L - 5 / (6 * (m : ℝ))) =
        Real.exp L - (1 + 5 / (6 * (m : ℝ))) by ring] at htri
    have h10_eq : (1 : ℝ) / (m : ℝ) ^ 2 + 9 / (m : ℝ) ^ 2 = 10 / (m : ℝ) ^ 2 := by ring
    linarith only [htri, hexp_id, hL2, hL_err, h90_le, h10_eq]
  rw [hA3_exp, show (m : ℝ) * (Real.exp L - 1) - 5 / 6 =
      (m : ℝ) * (Real.exp L - (1 + 5 / (6 * (m : ℝ)))) by field_simp [hm_pos.ne']; ring,
    abs_mul, abs_of_pos hm_pos]
  calc (m : ℝ) * |Real.exp L - (1 + 5 / (6 * (m : ℝ)))|
      ≤ (m : ℝ) * (10 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp_L hm_pos.le
    _ = 10 / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma tendsto_cube_factor4 :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (Real.sqrt ((2 *
        stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m) * ((m ^ 3 - m : ℕ) : ℝ) *
        stirlingSecondH0 (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m))) / (m : ℝ)) - 1))
      atTop (nhds 0) := by
  refine tendsto_mul_sub_one_of_abs_le (C := 2) (M₀ := 4) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hk1, hkm, _, _⟩ := cube_k_bounds (by omega : 2 ≤ m)
  set n := m ^ 3; set k := m ^ 3 - m; set ω := stirlingSecondSaddlePoint n k
  have hω_ne : ω ≠ 0 := (stirlingSecondSaddlePoint_pos hk1 hkm).ne'
  set σ2 := 2 * ω * (k : ℝ) * stirlingSecondH0 ω
  obtain ⟨hω_pos, hω_le, _, hnω_err, _⟩ := cube_saddle_estimates hm
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hσ_id := (stirlingSecondSaddleVar_bounds hk1 hkm).1
  change σ2 = (n : ℝ) * (1 - ω / (Real.exp ω - 1)) at hσ_id
  have h1_sub : 1 - ω / (Real.exp ω - 1) = ω / 2 - ω ^ 2 * Real.binetKernel ω := by
    rw [Real.binetKernel_def]; field_simp [hω_ne, hden_pos.ne']; ring
  have hnω_diff : |(n : ℝ) * ω / 2 - (m : ℝ)| ≤ 1 / (m : ℝ) := by
    have htri := abs_add_le ((n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ)))) (4 / (3 * (m : ℝ)))
    rw [show (n : ℝ) * ω - (2 * (m : ℝ) + 4 / (3 * (m : ℝ))) + 4 / (3 * (m : ℝ)) =
        (n : ℝ) * ω - 2 * (m : ℝ) by ring] at htri
    rw [abs_of_pos (by positivity : 0 < 4 / (3 * (m : ℝ)))] at htri
    have h8 : 8 / (m : ℝ) ^ 3 ≤ 2 / (3 * (m : ℝ)) := by
      have hm2 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_ge4]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hm2, hm_pos]
    have h2m_sum : 2 / (3 * (m : ℝ)) + 4 / (3 * (m : ℝ)) = 2 / (m : ℝ) := by ring
    have hbd2 : |(n : ℝ) * ω - 2 * (m : ℝ)| ≤ 2 / (m : ℝ) := by
      linarith only [htri, hnω_err, h8, h2m_sum]
    rw [show (n : ℝ) * ω / 2 - (m : ℝ) = ((n : ℝ) * ω - 2 * (m : ℝ)) / 2 by ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    calc |(n : ℝ) * ω - 2 * (m : ℝ)| / 2 ≤ (2 / (m : ℝ)) / 2 :=
          div_le_div_of_nonneg_right hbd2 (by norm_num)
      _ = 1 / (m : ℝ) := by ring
  have hbinet_term : |(n : ℝ) * (ω ^ 2 * Real.binetKernel ω)| ≤ 1 / (m : ℝ) := by
    have hbin := binetKernel_bounds hω_pos
    have hbin_pos := Real.binetKernel_pos hω_pos
    rw [abs_of_pos (by positivity)]
    have hn_r : (n : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast rfl
    calc (n : ℝ) * (ω ^ 2 * Real.binetKernel ω)
        ≤ (m : ℝ) ^ 3 * ((8 / (3 * (m : ℝ) ^ 2)) ^ 2 * (1 / 12)) := by
          rw [hn_r]; gcongr; exact hbin.2.le
      _ = 16 / (27 * (m : ℝ)) := by field_simp [hm_pos.ne']; ring
      _ ≤ 1 / (m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith only [hm_pos]
  have hσ_diff : |σ2 / (m : ℝ) - 1| ≤ 2 / (m : ℝ) ^ 2 := by
    have h1 : |σ2 - (m : ℝ)| ≤ 2 / (m : ℝ) := by
      rw [hσ_id, h1_sub, show (n : ℝ) * (ω / 2 - ω ^ 2 * Real.binetKernel ω) - (m : ℝ) =
          ((n : ℝ) * ω / 2 - (m : ℝ)) - (n : ℝ) * (ω ^ 2 * Real.binetKernel ω) by ring]
      have h2m : (1 : ℝ) / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) := by ring
      linarith only [abs_sub ((n : ℝ) * ω / 2 - (m : ℝ)) ((n : ℝ) * (ω ^ 2 * Real.binetKernel ω)),
        hnω_diff, hbinet_term, h2m]
    rw [show σ2 / (m : ℝ) - 1 = (σ2 - (m : ℝ)) / (m : ℝ) by field_simp [hm_pos.ne'],
      abs_div, abs_of_pos hm_pos]
    calc |σ2 - (m : ℝ)| / (m : ℝ) ≤ (2 / (m : ℝ)) / (m : ℝ) := by gcongr
      _ = 2 / (m : ℝ) ^ 2 := by ring
  have hσ_nn : 0 ≤ σ2 / (m : ℝ) := by
    have := stirlingSecondH0_pos hω_pos
    dsimp only [σ2]; positivity
  have hsqrt_err : |Real.sqrt (σ2 / (m : ℝ)) - 1| ≤ 2 / (m : ℝ) ^ 2 := by
    have hmul : (Real.sqrt (σ2 / (m : ℝ)) - 1) * (Real.sqrt (σ2 / (m : ℝ)) + 1) =
        σ2 / (m : ℝ) - 1 := by
      have hsq : Real.sqrt (σ2 / (m : ℝ)) ^ 2 = σ2 / (m : ℝ) := Real.sq_sqrt hσ_nn
      linarith only [hsq]
    have hden_ge : 1 ≤ Real.sqrt (σ2 / (m : ℝ)) + 1 := by linarith only [Real.sqrt_nonneg (σ2 / m)]
    calc |Real.sqrt (σ2 / (m : ℝ)) - 1|
        ≤ |Real.sqrt (σ2 / (m : ℝ)) - 1| * (Real.sqrt (σ2 / (m : ℝ)) + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) hden_ge
      _ = |σ2 / (m : ℝ) - 1| := by
          rw [← abs_of_pos (by linarith only [hden_ge] : 0 < Real.sqrt (σ2 / (m : ℝ)) + 1),
            ← abs_mul, hmul]
      _ ≤ 2 / (m : ℝ) ^ 2 := hσ_diff
  rw [sub_zero, abs_mul, abs_of_pos hm_pos]
  calc (m : ℝ) * |Real.sqrt (σ2 / (m : ℝ)) - 1| ≤ (m : ℝ) * (2 / (m : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_err hm_pos.le
    _ = 2 / (m : ℝ) := by field_simp [hm_pos.ne']

private lemma tendsto_cube_factor5 :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * (Real.exp (-Real.robbinsRem m) - 1))
      atTop (nhds (-1 / 12)) := by
  refine tendsto_mul_sub_one_of_abs_le (C := 1) (M₀ := 1) fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hrem := Real.robbinsRem_sub_inv_twelve_mul_abs_le hm
  have hrem_abs : |Real.robbinsRem m| ≤ 1 / (6 * (m : ℝ)) := by
    have htri := abs_add_le (Real.robbinsRem m - 1 / (12 * (m : ℝ))) (1 / (12 * (m : ℝ)))
    rw [sub_add_cancel, abs_of_pos (by positivity : 0 < 1 / (12 * (m : ℝ)))] at htri
    have h144 : 1 / (144 * (m : ℝ) ^ 2) ≤ 1 / (12 * (m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hm1, hm_pos]
    have h6m : (1 : ℝ) / (12 * (m : ℝ)) + 1 / (12 * (m : ℝ)) = 1 / (6 * (m : ℝ)) := by ring
    linarith only [htri, hrem, h144, h6m]
  have hrem_1 : |-Real.robbinsRem m| ≤ 1 := by
    rw [abs_neg]
    exact hrem_abs.trans ((div_le_one (by positivity)).mpr (by linarith only [hm1]))
  have hexp_id := Real.abs_exp_sub_one_sub_id_le hrem_1
  have hrem_sq : (-Real.robbinsRem m) ^ 2 ≤ 1 / (36 * (m : ℝ) ^ 2) := by
    rw [neg_sq, ← sq_abs (Real.robbinsRem m)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hrem_abs 2).trans_eq (by ring)
  have hcomb : |Real.exp (-Real.robbinsRem m) - (1 - 1 / (12 * (m : ℝ)))| ≤ 1 / (m : ℝ) ^ 2 := by
    have htri := abs_add_le (Real.exp (-Real.robbinsRem m) - 1 - (-Real.robbinsRem m))
      (-(Real.robbinsRem m - 1 / (12 * (m : ℝ))))
    rw [abs_neg, show (Real.exp (-Real.robbinsRem m) - 1 - (-Real.robbinsRem m)) +
        -(Real.robbinsRem m - 1 / (12 * (m : ℝ))) =
        Real.exp (-Real.robbinsRem m) - (1 - 1 / (12 * (m : ℝ))) by ring] at htri
    have hsum : 1 / (36 * (m : ℝ) ^ 2) + 1 / (144 * (m : ℝ) ^ 2) ≤ 1 / (m : ℝ) ^ 2 := by
      rw [show (1 : ℝ) / (36 * (m : ℝ) ^ 2) + 1 / (144 * (m : ℝ) ^ 2) =
          (5 / 144 : ℝ) / (m : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [htri, hexp_id, hrem_sq, hrem, hsum]
  rw [show (m : ℝ) * (Real.exp (-Real.robbinsRem m) - 1) - (-1 / 12) =
      (m : ℝ) * (Real.exp (-Real.robbinsRem m) - (1 - 1 / (12 * (m : ℝ)))) by
    field_simp [hm_pos.ne']; ring, abs_mul, abs_of_pos hm_pos]
  calc (m : ℝ) * |Real.exp (-Real.robbinsRem m) - (1 - 1 / (12 * (m : ℝ)))|
      ≤ (m : ℝ) * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcomb hm_pos.le
    _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']

/-! ### Main cubic-boundary limit and `O(n⁻¹)` refutation -/

/-- Exact second-order limit `-1 / 12` for Temme's Stirling saddle-point relative error along the
cubic boundary `n = m ^ 3`, `k = m ^ 3 - m`. -/
theorem tendsto_mul_stirlingSecond_saddlePoint_relErr_cube_atTop :
    Tendsto (fun m : ℕ ↦ (m : ℝ) *
      ((Nat.stirlingSecond (m ^ 3) (m ^ 3 - m) : ℝ) /
        (((m ^ 3).factorial : ℝ) / ((m ^ 3 - m).factorial : ℝ) *
          (Real.exp (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m)) - 1) ^ (m ^ 3 - m) /
          (2 * (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m)) ^ (m ^ 3) *
            Real.sqrt (Real.pi * stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m) *
              ((m ^ 3 - m : ℕ) : ℝ) *
              stirlingSecondH0 (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m))))) - 1))
      atTop (nhds (-1 / 12)) := by
  have h12 := tendsto_mul_sub_one_mul tendsto_cube_factor1 tendsto_cube_factor2
  have h123 := tendsto_mul_sub_one_mul h12 tendsto_cube_factor3
  have h1234 := tendsto_mul_sub_one_mul h123 tendsto_cube_factor4
  have h12345 := tendsto_mul_sub_one_mul h1234 tendsto_cube_factor5
  rw [show ((-4 / 3 + 1 / 2 + 5 / 6 + 0 + -1 / 12 : ℝ)) = -1 / 12 by norm_num] at h12345
  refine h12345.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  obtain ⟨hk1, hkm, _, _⟩ := cube_k_bounds hm
  set n := m ^ 3; set k := m ^ 3 - m; set ω := stirlingSecondSaddlePoint n k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hω_pos : 0 < ω := stirlingSecondSaddlePoint_pos hk1 hkm
  have hden_pos : 0 < Real.exp ω - 1 := by linarith [Real.add_one_lt_exp hω_pos.ne']
  have hH0_pos : 0 < stirlingSecondH0 ω := stirlingSecondH0_pos hω_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hdesc_eq : (n.factorial : ℝ) / (k.factorial : ℝ) = (n.descFactorial m : ℝ) := by
    have h := factorial_div_factorial_eq_descFactorial hkm.le
    rwa [show n - k = m by omega] at h
  have hdesc_pos : (0 : ℝ) < (n.descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by nlinarith : m ≤ n)
  have hexp_rem : Real.exp (-Real.robbinsRem m) =
      Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m / (m.factorial : ℝ) := by
    rw [Real.exp_neg, Real.factorial_eq_stirling_mul_exp_robbinsRem (by omega : 1 ≤ m),
      eq_div_iff (by positivity)]
    field_simp [(Real.exp_pos _).ne']
  have hsqrt_prod : Real.sqrt (2 * ω * (k : ℝ) * stirlingSecondH0 ω / (m : ℝ)) *
      Real.sqrt (2 * Real.pi * (m : ℝ)) =
      2 * Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * ω * (k : ℝ) * stirlingSecondH0 ω / (m : ℝ) * (2 * Real.pi * (m : ℝ)) =
        2 ^ 2 * (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) by field_simp [hm_pos.ne'],
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hexp_1m : Real.exp (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m = (m : ℝ) ^ m := by
    rw [div_pow, show (Real.exp 1) ^ m = Real.exp (m : ℝ) by rw [← Real.exp_nat_mul, mul_one]]
    field_simp [(Real.exp_pos (m : ℝ)).ne']
  have hω_n : ω ^ n = ω ^ m * ω ^ k := by rw [← pow_add]; congr 1; omega
  have hn_2m : (n : ℝ) ^ (2 * m) = (n : ℝ) ^ m * (n : ℝ) ^ m := by rw [← pow_add, two_mul]
  have htail_eq :
      Real.sqrt (2 * ω * (k : ℝ) * stirlingSecondH0 ω / (m : ℝ)) *
        (Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m / (m.factorial : ℝ)) =
      2 * Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) *
        ((m : ℝ) / Real.exp 1) ^ m / (m.factorial : ℝ) := by
    rw [mul_div_assoc', ← mul_assoc, hsqrt_prod]
  have hsq_m : Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) ≠ 0 := by positivity
  have hm_pow_ne : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ hm_pos.ne'
  have h2_m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hn_m_ne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by nlinarith : n ≠ 0))
  have hden_k_ne : (Real.exp ω - 1) ^ k ≠ 0 := pow_ne_zero _ hden_pos.ne'
  have hωm_ne : ω ^ m ≠ 0 := pow_ne_zero _ hω_pos.ne'
  have hωk_ne : ω ^ k ≠ 0 := pow_ne_zero _ hω_pos.ne'
  congr 1; dsimp only [cubeM]
  rw [hexp_rem, hdesc_eq, mul_assoc _ (Real.sqrt (2 * ω * (k : ℝ) * stirlingSecondH0 ω / (m : ℝ))),
    htail_eq, div_pow ((n : ℝ) * ω), mul_pow, mul_pow, div_pow ω,
    show ((m ^ 3 : ℕ) : ℝ) = (n : ℝ) from rfl, hn_2m, hω_n]
  have hstep1 : (((n.stirlingSecond k : ℝ) /
          ((1 / 2 ^ m) * ((n : ℝ) ^ m * (n : ℝ) ^ m / (m.factorial : ℝ))) *
          ((n : ℝ) ^ m / (n.descFactorial m : ℝ))) *
          ((n : ℝ) ^ m * ω ^ m / (2 ^ m * (m : ℝ) ^ m) * Real.exp (m : ℝ) *
            (ω ^ k / (Real.exp ω - 1) ^ k)) *
          (2 * Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) *
            ((m : ℝ) / Real.exp 1) ^ m / (m.factorial : ℝ))) =
        (n.stirlingSecond k : ℝ) * 2 * (ω ^ m * ω ^ k) *
          Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) *
          (Real.exp (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) /
          ((n.descFactorial m : ℝ) * (Real.exp ω - 1) ^ k * (m : ℝ) ^ m) := by
    field_simp [hdesc_pos.ne', hsq_m, hm_pow_ne, h2_m_ne, hm_fac_ne, hn_m_ne, hden_k_ne, hm_pos.ne']
  rw [hstep1, hexp_1m]
  have hstep2 : (n.stirlingSecond k : ℝ) * 2 * (ω ^ m * ω ^ k) *
          Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω) * (m : ℝ) ^ m /
          ((n.descFactorial m : ℝ) * (Real.exp ω - 1) ^ k * (m : ℝ) ^ m) =
        (n.stirlingSecond k : ℝ) / ((n.descFactorial m : ℝ) * (Real.exp ω - 1) ^ k /
          (2 * (ω ^ m * ω ^ k) * Real.sqrt (Real.pi * ω * (k : ℝ) * stirlingSecondH0 ω))) := by
    field_simp [hdesc_pos.ne', hsq_m, hm_pow_ne, hden_k_ne, hωm_ne, hωk_ne]
  rw [hstep2]

/-- **Refutation of Uniform `O(n⁻¹)` Bound on `1 ≤ k ≤ n - n ^ (1 / 3)`**: no constant `C > 0`
can bound the relative error of Temme's saddle-point approximation by `C / n` for all
`1 ≤ k ≤ n - n ^ (1 / 3)`. -/
theorem not_exists_stirlingSecond_saddlePoint_relErr_inv_n :
    ¬ ∃ C > (0 : ℝ), ∀ n k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ((1 : ℝ) / 3) →
      |(n.stirlingSecond k : ℝ) /
          ((n.factorial : ℝ) / (k.factorial : ℝ) *
            (Real.exp (stirlingSecondSaddlePoint n k) - 1) ^ k /
            (2 * (stirlingSecondSaddlePoint n k) ^ n *
              Real.sqrt (Real.pi * stirlingSecondSaddlePoint n k * (k : ℝ) *
                stirlingSecondH0 (stirlingSecondSaddlePoint n k)))) - 1| ≤
        C / (n : ℝ) := by
  rintro ⟨C, _, hC⟩
  let g : ℕ → ℝ := fun m ↦ (m : ℝ) *
    ((Nat.stirlingSecond (m ^ 3) (m ^ 3 - m) : ℝ) /
      (((m ^ 3).factorial : ℝ) / ((m ^ 3 - m).factorial : ℝ) *
        (Real.exp (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m)) - 1) ^ (m ^ 3 - m) /
        (2 * (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m)) ^ (m ^ 3) *
          Real.sqrt (Real.pi * stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m) *
            ((m ^ 3 - m : ℕ) : ℝ) *
            stirlingSecondH0 (stirlingSecondSaddlePoint (m ^ 3) (m ^ 3 - m))))) - 1)
  have hlim_abs : Tendsto (fun m : ℕ ↦ |g m|) atTop (nhds |(-1 / 12 : ℝ)|) :=
    tendsto_mul_stirlingSecond_saddlePoint_relErr_cube_atTop.abs
  have hbd : ∀ᶠ m : ℕ in atTop, |g m| ≤ C / ((m : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    obtain ⟨hk1, _, _, _⟩ := cube_k_bounds hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hcube : ((m ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) = (m : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hle : ((m ^ 3 - m : ℕ) : ℝ) ≤ ((m ^ 3 : ℕ) : ℝ) - ((m ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [hcube, Nat.cast_sub (by nlinarith : m ≤ m ^ 3)]
    have hCm := hC (m ^ 3) (m ^ 3 - m) hk1 hle
    dsimp only [g]; rw [abs_mul, abs_of_pos hm_pos]
    calc (m : ℝ) * |_| ≤ (m : ℝ) * (C / ((m ^ 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hCm hm_pos.le
      _ = C / (m : ℝ) ^ 2 := by rw [Nat.cast_pow]; field_simp [hm_pos.ne']
  have hzero : Tendsto (fun m : ℕ ↦ C / ((m : ℝ) ^ 2)) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).comp
        tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hpow
  have hle_lim : |(-1 / 12 : ℝ)| ≤ 0 := le_of_tendsto_of_tendsto hlim_abs hzero hbd
  norm_num at hle_lim

end Nat

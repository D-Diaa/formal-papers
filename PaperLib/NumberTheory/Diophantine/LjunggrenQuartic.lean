module

public import Mathlib.Data.Nat.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Ljunggren's Quartic Pell Theorem via Binomial Padé Approximants

Self-contained proof under standard Lean axioms of Ljunggren's theorem (1942): the only natural
number solutions to `x ^ 2 + 1 = 2 * y ^ 4` are `(1, 1)` and `(239, 13)`. The proof constructs
diagonal Jacobi binomial Padé approximants to `(1 + X) ^ (1 / 4)`, establishes their exact
remainder formula, diagonal Wronskian non-vanishing, `ℤ[i]` denominator clearing at
`z = 2i / (239 - i)`, and complex error bounds eliminating `13 * y ≥ 332000 ^ 2`, then exhausts
the small range via Pell descent and a finite squareness check.

## Main declarations

- `Nat.ljunggren_sq_add_one_eq_two_mul_pow_four`
- `Nat.ljunggren_sq_add_one_eq_two_mul_pow_four_iff`
-/

public section

open Finset Polynomial
open scoped Polynomial

namespace Nat

/-! ### Part 1: Binomial Padé Approximants and Exact Remainder Coefficient -/

private noncomputable def binomTrunc (N : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ n ∈ range (N + 1), C (Ring.choose ν n) * X ^ n
private noncomputable def padeNum (p q : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ k ∈ range (p + 1), C (((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k) * X ^ k
private noncomputable def padeDen (p q : ℕ) (ν : ℚ) : ℚ[X] :=
  ∑ k ∈ range (q + 1), C (((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k) * X ^ k

private lemma padeDen_eq_num_neg (p q : ℕ) (ν : ℚ) : padeDen p q ν = padeNum q p (-ν) := by
  simp only [padeDen, padeNum]
  exact sum_congr rfl fun k _ ↦ by rw [Nat.add_comm q p, sub_eq_add_neg]

private lemma coeff_sum_C_mul_X_pow (N : ℕ) (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ range (N + 1), C (f k) * X ^ k).coeff n = if n ≤ N then f n else 0 := by
  rw [finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
  by_cases hn : n ≤ N
  · rw [sum_eq_single n (fun _ _ h ↦ by simp [h.symm])
      (fun h ↦ (h (mem_range.mpr (by omega))).elim)]; simp [hn]
  · simp only [hn, ↓reduceIte]
    exact sum_eq_zero fun k hk ↦ by simp [show n ≠ k by rw [mem_range] at hk; omega]

private lemma coeff_binomTrunc (N : ℕ) (ν : ℚ) (n : ℕ) :
    (binomTrunc N ν).coeff n = if n ≤ N then Ring.choose ν n else 0 := coeff_sum_C_mul_X_pow N _ n
private lemma coeff_padeNum (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (padeNum p q ν).coeff k =
      if k ≤ p then ((p + q - k).choose q : ℚ) * Ring.choose (q + ν) k else 0 :=
  coeff_sum_C_mul_X_pow p _ k
private lemma coeff_padeDen (p q : ℕ) (ν : ℚ) (k : ℕ) :
    (padeDen p q ν).coeff k =
      if k ≤ q then ((p + q - k).choose p : ℚ) * Ring.choose (p - ν) k else 0 := by
  rw [padeDen_eq_num_neg, coeff_padeNum, Nat.add_comm q p, sub_eq_add_neg]
private lemma natDegree_padeNum_le (p q : ℕ) (ν : ℚ) : (padeNum p q ν).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; rw [coeff_padeNum]; simp [show ¬ n ≤ p by omega]
private lemma natDegree_padeDen_le (p q : ℕ) (ν : ℚ) : (padeDen p q ν).natDegree ≤ q := by
  rw [padeDen_eq_num_neg]; exact natDegree_padeNum_le q p (-ν)

private lemma ringChoose_add_eq_sum_antidiagonal (a b : ℚ) (k : ℕ) :
    ∑ ij ∈ antidiagonal k, Ring.choose a ij.1 * Ring.choose b ij.2 = Ring.choose (a + b) k := by
  have h := congrArg (PowerSeries.coeff k) (PowerSeries.binomialSeries_add (A := ℚ) (R := ℚ) a b)
  rw [PowerSeries.coeff_mul, PowerSeries.binomialSeries_coeff] at h
  simpa only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] using h.symm

private lemma X_pow_dvd_binomTrunc_mul_neg_sub_one (N : ℕ) (ν : ℚ) :
    X ^ (N + 1) ∣ binomTrunc N ν * binomTrunc N (-ν) - 1 := by
  rw [X_pow_dvd_iff]; intro n hn; rw [coeff_sub, coeff_mul]
  have hsum : ∑ x ∈ antidiagonal n, (binomTrunc N ν).coeff x.1 * (binomTrunc N (-ν)).coeff x.2 =
      Ring.choose (ν + -ν) n := by
    rw [← ringChoose_add_eq_sum_antidiagonal]
    refine sum_congr rfl fun ij hij ↦ ?_
    have := mem_antidiagonal.mp hij
    rw [coeff_binomTrunc, coeff_binomTrunc]; simp [show ij.1 ≤ N by omega, show ij.2 ≤ N by omega]
  rw [hsum, add_neg_cancel, coeff_one]
  rcases n with _ | n <;> simp [Ring.choose_zero_succ]

private lemma padeNum_pascal (p q : ℕ) (ν : ℚ) :
    padeNum (p + 1) (q + 1) ν =
      padeNum p (q + 1) ν + padeNum (p + 1) q ν + X * padeNum p q ν := by
  ext k; rw [coeff_padeNum]; simp only [coeff_add, coeff_padeNum]
  rcases k with _ | k
  · simp only [zero_le, ↓reduceIte, coeff_X_mul_zero, add_zero, Ring.choose_zero_right, mul_one,
      Nat.sub_zero]
    have hp : (p + 1 + (q + 1)).choose (q + 1) =
        (p + (q + 1)).choose (q + 1) + (p + 1 + q).choose q := by
      rw [show p + 1 + (q + 1) = (p + q + 1) + 1 by omega, show p + (q + 1) = p + q + 1 by omega,
        show p + 1 + q = p + q + 1 by omega, Nat.choose_succ_succ, add_comm]
    exact_mod_cast hp
  · rw [coeff_X_mul, coeff_padeNum]
    by_cases hk : k + 1 ≤ p + 1
    · have hrc : Ring.choose (((q + 1 : ℕ) : ℚ) + ν) (k + 1) =
          Ring.choose ((q : ℚ) + ν) k + Ring.choose ((q : ℚ) + ν) (k + 1) := by
        rw [show ((q + 1 : ℕ) : ℚ) + ν = ((q : ℚ) + ν) + 1 by push_cast; ring,
          Ring.choose_succ_succ]
      by_cases hk_eq : k = p
      · subst hk_eq; simp only [le_refl, show ¬ k + 1 ≤ k by omega, ↓reduceIte, zero_add]
        rw [show k + 1 + (q + 1) - (k + 1) = q + 1 by omega,
          show k + 1 + q - (k + 1) = q by omega, show k + q - k = q by omega,
          Nat.choose_self, Nat.choose_self, hrc]; push_cast; ring
      · simp only [hk, show k + 1 ≤ p by omega, show k ≤ p by omega, ↓reduceIte]
        have hc : (p + 1 + (q + 1) - (k + 1)).choose (q + 1) =
            (p + (q + 1) - (k + 1)).choose (q + 1) + (p + 1 + q - (k + 1)).choose q := by
          rw [show p + 1 + (q + 1) - (k + 1) = (p + q - k) + 1 by omega,
            show p + (q + 1) - (k + 1) = p + q - k by omega,
            show p + 1 + q - (k + 1) = p + q - k by omega, Nat.choose_succ_succ, add_comm]
        rw [hrc, show ((p + 1 + (q + 1) - (k + 1)).choose (q + 1) : ℚ) =
          ((p + (q + 1) - (k + 1)).choose (q + 1) : ℚ) +
            ((p + 1 + q - (k + 1)).choose q : ℚ) by exact_mod_cast hc,
          show p + 1 + q - (k + 1) = p + q - k by omega]; ring
    · simp [hk, show ¬ k ≤ p by omega, show ¬ k + 1 ≤ p by omega]

private lemma padeDen_pascal (p q : ℕ) (ν : ℚ) :
    padeDen (p + 1) (q + 1) ν =
      padeDen p (q + 1) ν + padeDen (p + 1) q ν + X * padeDen p q ν := by
  rw [padeDen_eq_num_neg, padeDen_eq_num_neg p (q + 1), padeDen_eq_num_neg (p + 1) q,
    padeDen_eq_num_neg p q, padeNum_pascal q p (-ν)]; ring

private lemma one_add_X_pow_mul_padeDen_nat :
    ∀ s : ℕ, ∀ p q r : ℕ, p + q = s → r ≤ p →
      (1 + X) ^ r * padeDen p q (r : ℚ) = padeNum p q (r : ℚ)
  | _, p, 0, r, _, hr => by
    have hden : padeDen p 0 (r : ℚ) = 1 := by
      ext k; rw [coeff_padeDen]; rcases k with _ | k <;> simp [coeff_one]
    rw [hden, mul_one]; ext k; rw [coeff_padeNum, coeff_one_add_X_pow]
    simp only [Nat.cast_zero, zero_add, Ring.choose_natCast]
    split_ifs with hk
    · simp
    · rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero]
  | _, p, q + 1, r, _, hr => by
    rcases eq_or_lt_of_le hr with rfl | hlt
    · have hden : padeDen r (q + 1) (r : ℚ) = C ((r + (q + 1)).choose r : ℚ) := by
        ext k; rw [coeff_padeDen, coeff_C]
        rcases k with _ | k <;> simp [sub_self, Ring.choose_zero_succ]
      rw [hden, mul_comm]; ext k; rw [coeff_C_mul, coeff_one_add_X_pow, coeff_padeNum]
      split_ifs with hk
      · rw [show Ring.choose (((q + 1 : ℕ) : ℚ) + (r : ℚ)) k = ((q + 1 + r).choose k : ℚ) by
          rw [← Nat.cast_add, Ring.choose_natCast]]
        have hcomb : (r + (q + 1)).choose r * r.choose k =
            (r + (q + 1) - k).choose (q + 1) * (q + 1 + r).choose k := by
          have h1 := Nat.choose_mul (n := r + (q + 1)) (k := r) (s := k) (by omega)
          have hsymm : (r + (q + 1) - k).choose (r - k) = (r + (q + 1) - k).choose (q + 1) :=
            Nat.choose_symm_of_eq_add (by omega)
          rw [hsymm, show (r + (q + 1)).choose k = (q + 1 + r).choose k by congr 1; omega,
            mul_comm ((q + 1 + r).choose k)] at h1; exact h1
        exact_mod_cast hcomb
      · rw [Nat.choose_eq_zero_of_lt (n := r) (k := k) (by omega), Nat.cast_zero, mul_zero]
    · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
      have ih1 := one_add_X_pow_mul_padeDen_nat (p' + (q + 1)) p' (q + 1) r rfl (by omega)
      have ih2 := one_add_X_pow_mul_padeDen_nat (p' + 1 + q) (p' + 1) q r rfl hr
      have ih3 := one_add_X_pow_mul_padeDen_nat (p' + q) p' q r rfl (by omega)
      rw [padeDen_pascal, padeNum_pascal]; linear_combination ih1 + ih2 + X * ih3

private lemma binomTrunc_nat_eq_one_add_X_pow {N t : ℕ} (ht : t ≤ N) :
    binomTrunc N (t : ℚ) = (1 + X) ^ t := by
  ext k; rw [coeff_binomTrunc, coeff_one_add_X_pow]
  split_ifs with hk
  · simp [Ring.choose_natCast]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma X_pow_dvd_pade_sub_int (p q : ℕ) {z : ℤ}
    (hz_low : -(q : ℤ) ≤ z) (hz_high : z ≤ (p : ℤ)) :
    X ^ (p + q + 1) ∣
      padeNum p q (z : ℚ) - binomTrunc (p + q) (z : ℚ) * padeDen p q (z : ℚ) := by
  by_cases hz0 : 0 ≤ z
  · lift z to ℕ using hz0
    rw [Int.cast_natCast, binomTrunc_nat_eq_one_add_X_pow (by omega : z ≤ p + q),
      one_add_X_pow_mul_padeDen_nat (p + q) p q z rfl (by omega), sub_self]; exact dvd_zero _
  · push Not at hz0; set s : ℕ := (-z).toNat
    rw [show z = -(s : ℤ) by omega, Int.cast_neg, Int.cast_natCast]
    have hexact := one_add_X_pow_mul_padeDen_nat (q + p) q p s rfl (by omega)
    have hinv : X ^ (p + q + 1) ∣ binomTrunc (p + q) (-(s : ℚ)) * (1 + X) ^ s - 1 := by
      rw [← binomTrunc_nat_eq_one_add_X_pow (by omega : s ≤ p + q), mul_comm]
      exact X_pow_dvd_binomTrunc_mul_neg_sub_one (p + q) (s : ℚ)
    rw [(padeDen_eq_num_neg q p (s : ℚ)).symm,
      show padeDen p q (-(s : ℚ)) = padeNum q p (s : ℚ) by rw [padeDen_eq_num_neg, neg_neg],
      ← hexact, show padeDen q p (s : ℚ) -
      binomTrunc (p + q) (-(s : ℚ)) * ((1 + X) ^ s * padeDen q p (s : ℚ)) =
      (binomTrunc (p + q) (-(s : ℚ)) * (1 + X) ^ s - 1) * (-padeDen q p (s : ℚ)) by ring]
    exact dvd_mul_of_dvd_left hinv _

private noncomputable def lqChoosePoly (k : ℕ) : ℚ[X] :=
  C ((k.factorial : ℚ)⁻¹) * ∏ j ∈ range k, (X - C (j : ℚ))
private lemma lq_smeval_descPochhammer (x : ℚ) :
    ∀ k : ℕ, (descPochhammer ℤ k).smeval x = ∏ j ∈ range k, (x - (j : ℚ))
  | 0 => by simp
  | k + 1 => by
    rw [descPochhammer_succ_right, smeval_mul, lq_smeval_descPochhammer x k, prod_range_succ,
      smeval_sub, smeval_X, smeval_natCast]; simp
private lemma eval_lqChoosePoly (k : ℕ) (x : ℚ) : (lqChoosePoly k).eval x = Ring.choose x k := by
  rw [lqChoosePoly, eval_mul, eval_C, eval_prod, Ring.choose_eq_smul, smul_eq_mul,
    lq_smeval_descPochhammer]; simp
private lemma ringChoose_eq_prod_div (x : ℚ) (k : ℕ) :
    Ring.choose x k = (∏ j ∈ range k, (x - (j : ℚ))) / (k.factorial : ℚ) := by
  rw [← eval_lqChoosePoly, lqChoosePoly, eval_mul, eval_C, eval_prod, div_eq_inv_mul]
  congr 1; exact prod_congr rfl fun j _ ↦ by simp
private lemma natDegree_lqChoosePoly_le (k : ℕ) : (lqChoosePoly k).natDegree ≤ k := by
  rw [lqChoosePoly]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ 1 fun j _ ↦ (natDegree_sub_le _ _).trans (by simp)).trans (by simp)
private lemma natDegree_comp_linear_le' (P : ℚ[X]) (a b : ℚ) :
    (P.comp (C a * X + C b)).natDegree ≤ P.natDegree := by
  have hlin : (C a * X + C b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le a X).trans (by simp)) (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left P.natDegree hlin).trans (Nat.mul_one _).le)

private lemma X_pow_dvd_pade_sub (p q : ℕ) (ν : ℚ) :
    X ^ (p + q + 1) ∣ padeNum p q ν - binomTrunc (p + q) ν * padeDen p q ν := by
  rw [X_pow_dvd_iff]; intro n hn
  let F : ℚ[X] :=
    (if n ≤ p then C (((p + q - n).choose q : ℚ)) * (lqChoosePoly n).comp (C 1 * X + C (q : ℚ))
      else 0) -
    ∑ ij ∈ antidiagonal n, if ij.2 ≤ q then
      C (((p + q - ij.2).choose p : ℚ)) *
        (lqChoosePoly ij.1 * (lqChoosePoly ij.2).comp (C (-1) * X + C (p : ℚ))) else 0
  have hF_eval (x : ℚ) :
      F.eval x = (padeNum p q x - binomTrunc (p + q) x * padeDen p q x).coeff n := by
    rw [coeff_sub, coeff_padeNum, coeff_mul]; simp only [F, eval_sub, eval_finsetSum]; congr 1
    · split_ifs <;> simp [eval_lqChoosePoly, add_comm]
    · refine sum_congr rfl fun ij hij ↦ ?_
      have := mem_antidiagonal.mp hij
      rw [coeff_binomTrunc, coeff_padeDen]; simp only [show ij.1 ≤ p + q by omega, ↓reduceIte]
      split_ifs
      · simp [eval_lqChoosePoly, sub_eq_add_neg, add_comm]; ring
      · simp
  have hF_deg : F.natDegree ≤ p + q := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs
      · exact ((natDegree_C_mul_le _ _).trans (natDegree_comp_linear_le' _ _ _)).trans
          ((natDegree_lqChoosePoly_le n).trans (by omega))
      · simp
    · refine (natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun ij hij ↦ ?_⟩
      dsimp only [Function.comp_apply]
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have := natDegree_lqChoosePoly_le ij.1
        have := (natDegree_comp_linear_le' (lqChoosePoly ij.2) (-1) (p : ℚ)).trans
          (natDegree_lqChoosePoly_le ij.2)
        have := mem_antidiagonal.mp hij; omega
      · simp
  let Z : Finset ℚ := (Finset.Icc (-(q : ℤ)) (p : ℤ)).image Int.cast
  have hZ_card : Z.card = p + q + 1 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
  have hF_zero : F = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' F Z (fun x hx ↦ by
      rcases mem_image.mp hx with ⟨z, hz, rfl⟩; rcases mem_Icc.mp hz with ⟨hz1, hz2⟩
      rw [hF_eval]; exact (X_pow_dvd_iff.mp (X_pow_dvd_pade_sub_int p q hz1 hz2)) n hn) (by omega)
  rw [← hF_eval ν, hF_zero, eval_zero]

private lemma ringChoose_neg_nat {a : ℕ} (ha : 1 ≤ a) :
    ∀ q : ℕ, Ring.choose (-(a : ℚ)) q = (-1 : ℚ) ^ q * ((a + q - 1).choose q : ℚ)
  | 0 => by simp
  | q + 1 => by
    have hstep : Ring.choose (-(a : ℚ)) (q + 1) =
        Ring.choose (-(a : ℚ)) q * (-(a : ℚ) - (q : ℚ)) / ((q + 1 : ℕ) : ℚ) := by
      rw [ringChoose_eq_prod_div, ringChoose_eq_prod_div, prod_range_succ, Nat.factorial_succ,
        Nat.cast_mul]; ring
    rw [hstep, ringChoose_neg_nat ha q, show a + (q + 1) - 1 = a + q by omega]
    have hcomb : (a + q) * (a + q - 1).choose q = (q + 1) * (a + q).choose (q + 1) := by
      have h := Nat.add_one_mul_choose_eq (a + q - 1) q
      rw [show a + q - 1 + 1 = a + q by omega] at h; linarith
    have hcombQ : ((a : ℚ) + (q : ℚ)) * ((a + q - 1).choose q : ℚ) =
        (((q + 1 : ℕ) : ℚ)) * ((a + q).choose (q + 1) : ℚ) := by exact_mod_cast hcomb
    rw [pow_succ, div_eq_iff (by positivity : ((q + 1 : ℕ) : ℚ) ≠ 0)]
    linear_combination -((-1 : ℚ) ^ q) * hcombQ

private lemma padeRemainderCoeff_eq (p q m : ℕ) (hm : p + q + 1 ≤ m) (ν : ℚ) :
    -(∑ k ∈ Finset.range (q + 1), (padeDen p q ν).coeff k * Ring.choose ν (m - k)) =
      (-1 : ℚ) ^ (q + 1) * ((m - p - 1).choose q : ℚ) * Ring.choose (ν + q) m := by
  let lhsPoly : ℚ[X] :=
    -(∑ k ∈ range (q + 1), C (((p + q - k).choose p : ℚ)) *
      ((lqChoosePoly k).comp (C (-1) * X + C (p : ℚ)) * lqChoosePoly (m - k)))
  let rhsPoly : ℚ[X] :=
    C ((-1 : ℚ) ^ (q + 1) * ((m - p - 1).choose q : ℚ)) *
      (lqChoosePoly m).comp (C 1 * X + C (q : ℚ))
  have hlhs_eval (x : ℚ) : lhsPoly.eval x =
      -(∑ k ∈ range (q + 1), (padeDen p q x).coeff k * Ring.choose x (m - k)) := by
    simp only [lhsPoly, eval_neg, eval_finsetSum]; congr 1
    refine sum_congr rfl fun k hk ↦ ?_
    rw [coeff_padeDen]
    simp only [Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte, eval_mul, eval_C, eval_comp,
      eval_add, eval_X, eval_lqChoosePoly]
    rw [show (-1 : ℚ) * x + (p : ℚ) = (p : ℚ) - x by ring]; ring
  have hrhs_eval (x : ℚ) : rhsPoly.eval x =
      (-1 : ℚ) ^ (q + 1) * ((m - p - 1).choose q : ℚ) * Ring.choose (x + q) m := by
    simp only [rhsPoly, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_lqChoosePoly, one_mul]
  have hdeg_diff : (lhsPoly - rhsPoly).natDegree ≤ m := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (((natDegree_C_mul_le _ _).trans
      (natDegree_comp_linear_le' _ _ _)).trans (natDegree_lqChoosePoly_le m)))
    dsimp only [lhsPoly]; rw [natDegree_neg]
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have := Nat.lt_succ_iff.mp (mem_range.mp hk); dsimp only [Function.comp_apply]
    refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
    have := (natDegree_comp_linear_le' (lqChoosePoly k) (-1) (p : ℚ)).trans
      (natDegree_lqChoosePoly_le k)
    have := natDegree_lqChoosePoly_le (m - k); omega
  let Z : Finset ℚ := (Finset.Icc (-(q : ℤ)) ((m - q : ℕ) : ℤ)).image Int.cast
  have hZ_card : Z.card = m + 1 := by
    rw [Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]; omega
  have hdiff_zero : lhsPoly - rhsPoly = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (lhsPoly - rhsPoly) Z (fun x hx ↦ ?_)
      (by omega)
    rcases mem_image.mp hx with ⟨z, hz, rfl⟩; rcases mem_Icc.mp hz with ⟨hz_low, hz_high⟩
    rw [eval_sub, hlhs_eval, hrhs_eval, sub_eq_zero]
    by_cases hz0 : 0 ≤ z
    · lift z to ℕ using hz0; rw [Int.cast_natCast]
      rcases lt_or_eq_of_le (show z ≤ m - q by omega) with hlt | rfl
      · have h1 : Ring.choose ((z : ℚ) + (q : ℚ)) m = 0 := by
          rw [← Nat.cast_add, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega),
            Nat.cast_zero]
        have h2 : ∑ k ∈ range (q + 1), (padeDen p q (z : ℚ)).coeff k *
            Ring.choose (z : ℚ) (m - k) = 0 := sum_eq_zero fun k hk ↦ by
          have := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        rw [h1, h2, neg_zero, mul_zero]
      · have hsingle : ∑ k ∈ range (q + 1), (padeDen p q ((m - q : ℕ) : ℚ)).coeff k *
            Ring.choose ((m - q : ℕ) : ℚ) (m - k) =
            (padeDen p q ((m - q : ℕ) : ℚ)).coeff q * Ring.choose ((m - q : ℕ) : ℚ) (m - q) :=
          sum_eq_single q (fun k hk hne ↦ by
            have := mem_range.mp hk
            rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero])
            (fun hq ↦ (hq (self_mem_range_succ q)).elim)
        rw [hsingle, coeff_padeDen]
        simp only [le_refl, ↓reduceIte, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one]
        rw [show ((m - q : ℕ) : ℚ) + (q : ℚ) = (m : ℚ) by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)],
          Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one,
          show p + q - q = p by omega, Nat.choose_self, Nat.cast_one, one_mul,
          show (p : ℚ) - ((m - q : ℕ) : ℚ) = -((m - p - q : ℕ) : ℚ) by
            rw [show m - q = p + (m - p - q) by omega, Nat.cast_add]; ring,
          ringChoose_neg_nat (by omega : 1 ≤ m - p - q) q,
          show m - p - q + q - 1 = m - p - 1 by omega, pow_succ]; ring
    · push Not at hz0; set t : ℕ := (-z).toNat; have ht_le : t ≤ q := by omega
      rw [show z = -(t : ℤ) by omega, Int.cast_neg, Int.cast_natCast,
        show Ring.choose (-(t : ℚ) + (q : ℚ)) m = 0 by
          rw [show -(t : ℚ) + (q : ℚ) = ((q - t : ℕ) : ℚ) by rw [Nat.cast_sub ht_le]; ring,
            Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero],
        mul_zero, neg_eq_zero]
      have hinv : X ^ (m + 1) ∣ (1 + X) ^ t * binomTrunc m (-(t : ℚ)) - 1 := by
        rw [← binomTrunc_nat_eq_one_add_X_pow (by omega : t ≤ m)]
        exact X_pow_dvd_binomTrunc_mul_neg_sub_one m (t : ℚ)
      have hprod_dvd : X ^ (m + 1) ∣
          padeDen p q (-(t : ℚ)) * binomTrunc m (-(t : ℚ)) - padeNum p q (-(t : ℚ)) := by
        rw [show padeDen p q (-(t : ℚ)) = padeNum q p (t : ℚ) by rw [padeDen_eq_num_neg, neg_neg],
          (padeDen_eq_num_neg q p (t : ℚ)).symm,
          ← one_add_X_pow_mul_padeDen_nat (q + p) q p t rfl ht_le,
          show (1 + X) ^ t * padeDen q p (t : ℚ) * binomTrunc m (-(t : ℚ)) - padeDen q p (t : ℚ) =
            ((1 + X) ^ t * binomTrunc m (-(t : ℚ)) - 1) * padeDen q p (t : ℚ) by ring]
        exact dvd_mul_of_dvd_left hinv _
      have hm_zero := (X_pow_dvd_iff.mp hprod_dvd) m (Nat.lt_succ_self m)
      rw [coeff_sub, coeff_padeNum] at hm_zero
      simp only [show ¬ m ≤ p by omega, ↓reduceIte, sub_zero] at hm_zero
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (padeDen p q (-(t : ℚ))).coeff i * (binomTrunc m (-(t : ℚ))).coeff j)] at hm_zero
      rw [← hm_zero]
      calc ∑ k ∈ range (q + 1), (padeDen p q (-(t : ℚ))).coeff k * Ring.choose (-(t : ℚ)) (m - k)
          = ∑ k ∈ range (q + 1), (padeDen p q (-(t : ℚ))).coeff k *
              (binomTrunc m (-(t : ℚ))).coeff (m - k) :=
            sum_congr rfl fun k _ ↦ by rw [coeff_binomTrunc]; simp
        _ = _ := sum_subset (range_mono (by omega : q + 1 ≤ m + 1)) fun k hk hkq ↦ by
            rw [mem_range] at hk hkq; rw [coeff_padeDen]; simp [show ¬ k ≤ q by omega]
  have heval := congrArg (eval ν) (sub_eq_zero.mp hdiff_zero); rwa [hlhs_eval, hrhs_eval] at heval

/-! ### Part 2: Diagonal Wronskian Non-Vanishing and Denominator Clearing -/

private lemma ringChoose_quarter_shift_ne_zero (m : ℤ) (k : ℕ) :
    Ring.choose ((m : ℚ) + 1 / 4) k ≠ 0 := by
  rw [ringChoose_eq_prod_div]
  refine div_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_)
    (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  have h1 : (1 : ℚ) = 4 * (((j : ℤ) - m : ℤ) : ℚ) := by push_cast; linarith
  have := Int.le_of_dvd zero_lt_one ⟨(j : ℤ) - m, by exact_mod_cast h1⟩; omega

private lemma pade_diag_wronskian_eval_ne_zero (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Polynomial.eval z ((padeNum (n + 1) (n + 1) (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) *
      Polynomial.eval z ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) -
    Polynomial.eval z ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) *
      Polynomial.eval z ((padeDen (n + 1) (n + 1) (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) ≠ 0 := by
  set ν : ℚ := 1 / 4; set T : ℚ[X] := binomTrunc (2 * n + 1) ν
  set W : ℚ[X] := padeNum (n + 1) (n + 1) ν * padeDen n n ν -
    padeNum n n ν * padeDen (n + 1) (n + 1) ν
  have hR1_dvd : X ^ (2 * n + 1) ∣ padeNum n n ν - T * padeDen n n ν := by
    obtain ⟨q1, hq1⟩ : X ^ (2 * n + 1) ∣ padeNum n n ν - binomTrunc (2 * n) ν * padeDen n n ν := by
      simpa [two_mul] using X_pow_dvd_pade_sub n n ν
    obtain ⟨q2, hq2⟩ : X ^ (2 * n + 1) ∣ T - binomTrunc (2 * n) ν := by
      rw [X_pow_dvd_iff]; intro k hk; rw [coeff_sub, coeff_binomTrunc, coeff_binomTrunc]
      simp [show k ≤ 2 * n + 1 by omega, show k ≤ 2 * n by omega]
    exact ⟨q1 - q2 * padeDen n n ν, by linear_combination hq1 - hq2 * padeDen n n ν⟩
  have hR2_dvd : X ^ (2 * n + 2) ∣ padeNum (n + 1) (n + 1) ν - T * padeDen (n + 1) (n + 1) ν := by
    have h0 : X ^ (2 * n + 3) ∣
        padeNum (n + 1) (n + 1) ν - binomTrunc (2 * n + 2) ν * padeDen (n + 1) (n + 1) ν := by
      have h := X_pow_dvd_pade_sub (n + 1) (n + 1) ν
      rwa [show (n + 1) + (n + 1) = 2 * n + 2 by omega] at h
    obtain ⟨q1, hq1⟩ := dvd_trans (pow_dvd_pow X (by omega : 2 * n + 2 ≤ 2 * n + 3)) h0
    obtain ⟨q2, hq2⟩ : X ^ (2 * n + 2) ∣ binomTrunc (2 * n + 2) ν - T := by
      rw [X_pow_dvd_iff]; intro k hk; rw [coeff_sub, coeff_binomTrunc, coeff_binomTrunc]
      simp [show k ≤ 2 * n + 2 by omega, show k ≤ 2 * n + 1 by omega]
    exact ⟨q1 + q2 * padeDen (n + 1) (n + 1) ν, by
      linear_combination hq1 + hq2 * padeDen (n + 1) (n + 1) ν⟩
  have hW_split : W = (padeNum (n + 1) (n + 1) ν - T * padeDen (n + 1) (n + 1) ν) * padeDen n n ν -
      (padeNum n n ν - T * padeDen n n ν) * padeDen (n + 1) (n + 1) ν := by dsimp [W]; ring
  have hW_dvd : X ^ (2 * n + 1) ∣ W := by
    obtain ⟨q1, hq1⟩ := dvd_trans (pow_dvd_pow X (by omega : 2 * n + 1 ≤ 2 * n + 2)) hR2_dvd
    obtain ⟨q2, hq2⟩ := hR1_dvd
    exact ⟨q1 * padeDen n n ν - q2 * padeDen (n + 1) (n + 1) ν, by
      rw [hW_split]; linear_combination hq1 * padeDen n n ν - hq2 * padeDen (n + 1) (n + 1) ν⟩
  have hW_deg : W.natDegree ≤ 2 * n + 1 := (natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (by
      have := natDegree_padeNum_le (n + 1) (n + 1) ν; have := natDegree_padeDen_le n n ν; omega))
    (natDegree_mul_le.trans (by
      have := natDegree_padeNum_le n n ν; have := natDegree_padeDen_le (n + 1) (n + 1) ν; omega)))
  have hW_eq : W = C (W.coeff (2 * n + 1)) * X ^ (2 * n + 1) := by
    ext k; rw [coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy k (2 * n + 1) with hlt | rfl | hgt
    · simp [hlt.ne, (X_pow_dvd_iff.mp hW_dvd) k hlt]
    · simp
    · simp [hgt.ne', coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hW_deg hgt)]
  have hW_coeff : W.coeff (2 * n + 1) ≠ 0 := by
    have hR1_c : (padeNum n n ν - T * padeDen n n ν).coeff (2 * n + 1) =
        (-1 : ℚ) ^ (n + 1) * Ring.choose (ν + n) (2 * n + 1) := by
      rw [coeff_sub, coeff_padeNum, ite_eq_right_iff.mpr (fun _ ↦ by omega), zero_sub, mul_comm,
        coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (padeDen n n ν).coeff i * T.coeff j)]
      have hsum : ∑ k ∈ range (2 * n + 1 + 1), (padeDen n n ν).coeff k * T.coeff (2 * n + 1 - k) =
          ∑ k ∈ range (n + 1), (padeDen n n ν).coeff k * Ring.choose ν (2 * n + 1 - k) := by
        symm; calc ∑ k ∈ range (n + 1), (padeDen n n ν).coeff k * Ring.choose ν (2 * n + 1 - k)
            = ∑ k ∈ range (n + 1), (padeDen n n ν).coeff k * T.coeff (2 * n + 1 - k) :=
              sum_congr rfl fun k _ ↦ by dsimp [T]; rw [coeff_binomTrunc]; simp
          _ = _ := sum_subset (range_mono (by omega)) fun k hk hkn ↦ by
              rw [mem_range] at hk hkn; rw [coeff_padeDen]; simp [show ¬ k ≤ n by omega]
      rw [hsum, padeRemainderCoeff_eq n n (2 * n + 1) (by omega) ν,
        show 2 * n + 1 - n - 1 = n by omega, Nat.choose_self, Nat.cast_one, mul_one]
    rw [hW_split, coeff_sub, (X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hR2_dvd _)) (2 * n +
      1) (by omega),
      zero_sub, coeff_mul, sum_eq_single (2 * n + 1, 0) (fun ij hij hne ↦ by
        have := mem_antidiagonal.mp hij
        have hlt : ij.1 < 2 * n + 1 := by by_contra; exact hne (Prod.ext (by omega) (by omega))
        rw [(X_pow_dvd_iff.mp hR1_dvd) ij.1 hlt, zero_mul])
      (fun h ↦ (h (mem_antidiagonal.mpr (add_zero _))).elim), hR1_c, coeff_padeDen]
    simp only [zero_le, ↓reduceIte, Nat.sub_zero, Ring.choose_zero_right, mul_one, neg_ne_zero]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    rw [add_comm ν (n : ℚ)]; exact_mod_cast ringChoose_quarter_shift_ne_zero n (2 * n + 1)
  have heval_W : Polynomial.eval z (W.map (algebraMap ℚ ℂ)) =
      Polynomial.eval z ((padeNum (n + 1) (n + 1) ν).map (algebraMap ℚ ℂ)) *
        Polynomial.eval z ((padeDen n n ν).map (algebraMap ℚ ℂ)) -
      Polynomial.eval z ((padeNum n n ν).map (algebraMap ℚ ℂ)) *
        Polynomial.eval z ((padeDen (n + 1) (n + 1) ν).map (algebraMap ℚ ℂ)) := by simp [W]
  rw [← heval_W, hW_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero ((map_ne_zero_iff (algebraMap ℚ ℂ) (RingHom.injective _)).mpr hW_coeff)
    (pow_ne_zero _ hz)

private lemma factorial_two_mul_eq (q : ℕ) :
    ∃ u : ℕ, Odd u ∧ (2 * q).factorial = 2 ^ q * q.factorial * u := by
  induction q with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ q ih =>
    rcases ih with ⟨u, hu, hfac⟩; refine ⟨(2 * q + 1) * u, Odd.mul ⟨q, rfl⟩ hu, ?_⟩
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2 * q), hfac, pow_succ, Nat.factorial_succ]; ring
private lemma factorization_two_factorial_le (k : ℕ) : k.factorial.factorization 2 ≤ k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | k
    · simp
    · rcases Nat.even_or_odd (k + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · rcases factorial_two_mul_eq q with ⟨u, hu, hfac⟩
        have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
        have hu_ndvd : ¬ 2 ∣ u := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr hu)
        rw [show k + 1 = 2 * q by omega, hfac,
          Nat.factorization_mul (mul_ne_zero (by positivity) q.factorial_ne_zero) hu_ne,
          Nat.factorization_mul (by positivity) q.factorial_ne_zero, Finsupp.add_apply,
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hu_ndvd, add_zero]
        have := ih q (by omega); omega
      · have hndvd : ¬ 2 ∣ k + 1 := even_iff_two_dvd.not.mp (Nat.not_even_iff_odd.mpr ⟨q, hq⟩)
        rw [Nat.factorial_succ, Nat.factorization_mul (by omega) k.factorial_ne_zero,
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
        have := ih k (by omega); omega
private lemma dvd_prod_range_sub (m : ℤ) (f g : ℕ → ℤ) :
    ∀ k : ℕ, (∀ j ∈ range k, m ∣ f j - g j) → m ∣ (∏ j ∈ range k, f j) - ∏ j ∈ range k, g j
  | 0, _ => by simp
  | r + 1, hfg => by
    rw [prod_range_succ, prod_range_succ]
    have h1 := dvd_prod_range_sub m f g r fun j hj ↦
      hfg j (mem_range.mpr ((mem_range.mp hj).trans (Nat.lt_succ_self r)))
    rw [show (∏ x ∈ range r, f x) * f r - (∏ x ∈ range r, g x) * g r =
      ((∏ x ∈ range r, f x) - ∏ x ∈ range r, g x) * f r + (∏ x ∈ range r, g x) * (f r - g r) by
      ring]
    exact dvd_add (dvd_mul_of_dvd_left h1 _)
      (dvd_mul_of_dvd_right (hfg r (self_mem_range_succ r)) _)
private lemma intCast_descFactorial_eq_prod (u : ℕ) :
    ∀ k : ℕ, ((u.descFactorial k : ℕ) : ℤ) = ∏ j ∈ range k, ((u : ℤ) - j)
  | 0 => by simp
  | r + 1 => by
    rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, intCast_descFactorial_eq_prod u r,
      mul_comm]
    by_cases hru : r ≤ u
    · rw [Nat.cast_sub hru]
    · rw [show u - r = 0 by omega, Nat.cast_zero, mul_zero,
        Finset.prod_eq_zero (mem_range.mpr (by omega)) (sub_self (u : ℤ)), zero_mul]

private lemma odd_quarter_choose_mem_int {s : ℤ} (hs : Odd s) {n k : ℕ} (hk : k ≤ n) :
    ∃ a : ℤ, (a : ℚ) = (4 : ℚ) ^ n * (2 : ℚ) ^ k * Ring.choose ((s : ℚ) / 4) k := by
  set P : ℤ := ∏ j ∈ range k, (s - 4 * (j : ℤ))
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ by rcases hs with ⟨r, rfl⟩; omega
  have hchoose_eq : Ring.choose ((s : ℚ) / 4) k = (P : ℚ) / ((4 : ℚ) ^ k * (k.factorial : ℚ)) := by
    rw [ringChoose_eq_prod_div, Finset.prod_congr rfl fun (j : ℕ) _ ↦ show ((s : ℚ) / 4 - (j : ℚ)) =
        ((s - 4 * (j : ℤ) : ℤ) : ℚ) / 4 by push_cast; ring, Finset.prod_div_distrib,
      Finset.prod_const, card_range, ← Int.cast_prod]; ring
  have hrhs_ne : 2 ^ (2 * n - k) * P.natAbs ≠ 0 :=
    mul_ne_zero (by positivity) (Int.natAbs_ne_zero.mpr hP_ne)
  have hdvd_nat : k.factorial ∣ 2 ^ (2 * n - k) * P.natAbs := by
    rw [← Nat.factorization_prime_le_iff_dvd k.factorial_ne_zero hrhs_ne]
    intro ℓ hℓ; set e : ℕ := k.factorial.factorization ℓ
    rw [← hℓ.pow_dvd_iff_le_factorization hrhs_ne]
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2; exact dvd_mul_of_dvd_left
        (Nat.pow_dvd_pow 2 ((factorization_two_factorial_le k).trans (by omega))) _
    · have hcop : Nat.Coprime 4 (ℓ ^ e) := (hℓ.coprime_iff_not_dvd.mpr fun h4 ↦ by
        rcases hℓ.dvd_mul.mp (show ℓ ∣ 2 * 2 from h4) with h2 | h2 <;>
          exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2)).symm.pow_right e
      let m : ℕ := ℓ ^ e
      have hu₀_bez : (4 : ℤ) * Nat.gcdA 4 m + (m : ℤ) * Nat.gcdB 4 m = 1 := by
        have h := (Nat.gcd_eq_gcd_ab 4 m).symm; rwa [hcop.gcd_eq_one, Nat.cast_one] at h
      let v₀ : ℤ := s * Nat.gcdA 4 m; let t : ℤ := max 0 (-v₀) + 1
      let v : ℕ := (v₀ + t * (m : ℤ)).toNat
      have hv_cast : (v : ℤ) = v₀ + t * (m : ℤ) := Int.toNat_of_nonneg (by
        have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast pow_pos hℓ.pos e
        have : 1 ≤ t := by dsimp [t]; linarith [le_max_left (0 : ℤ) (-v₀)]
        have : -v₀ < t := by dsimp [t]; linarith [le_max_right (0 : ℤ) (-v₀)]
        nlinarith)
      have h4v_mod : (m : ℤ) ∣ s - 4 * (v : ℤ) :=
        ⟨s * Nat.gcdB 4 m - 4 * t, by rw [hv_cast]; dsimp [v₀]; linear_combination -s * hu₀_bez⟩
      have hprod_mod : (m : ℤ) ∣ P - (4 : ℤ) ^ k * ∏ j ∈ range k, ((v : ℤ) - j) := by
        have h4k : (4 : ℤ) ^ k * ∏ j ∈ range k, ((v : ℤ) - j) =
            ∏ j ∈ range k, (4 * (v : ℤ) - 4 * (j : ℤ)) := by
          rw [show (4 : ℤ) ^ k = ∏ _j ∈ range k, (4 : ℤ) by simp, ← Finset.prod_mul_distrib]
          exact prod_congr rfl fun j _ ↦ by ring
        rw [h4k]; exact dvd_prod_range_sub (m : ℤ) _ _ k fun j _ ↦ by
          simpa [sub_sub_sub_cancel_right] using h4v_mod
      have hdesc : (∏ j ∈ range k, ((v : ℤ) - j)) = (k.factorial * v.choose k : ℤ) := by
        exact_mod_cast (intCast_descFactorial_eq_prod v k).symm.trans
          (congrArg Nat.cast (Nat.descFactorial_eq_factorial_mul_choose v k))
      have hm_dvd_fac : (m : ℤ) ∣ (4 : ℤ) ^ k * (k.factorial * v.choose k : ℤ) :=
        dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr
          ((hℓ.pow_dvd_iff_le_factorization k.factorial_ne_zero).mpr le_rfl)) _) _
      have hm_dvd_P : (m : ℤ) ∣ P := by
        rw [hdesc] at hprod_mod; simpa using dvd_add hprod_mod hm_dvd_fac
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hm_dvd_P) _
  obtain ⟨a, ha⟩ : (k.factorial : ℤ) ∣ (2 : ℤ) ^ (2 * n - k) * P := by
    rw [← Int.dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow]; exact Int.ofNat_dvd.mpr hdvd_nat
  refine ⟨a, ?_⟩; rw [hchoose_eq]
  have haQ : (2 : ℚ) ^ (2 * n - k) * (P : ℚ) = (k.factorial : ℚ) * (a : ℚ) := by exact_mod_cast ha
  have hpow2 : (4 : ℚ) ^ n * (2 : ℚ) ^ k = (4 : ℚ) ^ k * (2 : ℚ) ^ (2 * n - k) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have h4k : (4 : ℚ) ^ k ≠ 0 := by positivity
  have hfac_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hpow2]; field_simp [h4k, hfac_ne]; linear_combination -haQ

private noncomputable def z239 : ℂ := (2 * Complex.I) / (239 - Complex.I)

private lemma pade_gaussianInt_exists (n : ℕ) :
    ∃ A B : GaussianInt,
      (A : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
        Polynomial.eval z239 ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) ∧
      (B : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
        Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) := by
  classical
  let ξ : GaussianInt := ⟨239, -1⟩; let gI : GaussianInt := ⟨0, 1⟩
  have hξ : (ξ : ℂ) = 239 - Complex.I := Complex.ext (by simp [ξ]) (by simp [ξ])
  have hgI : (gI : ℂ) = Complex.I := Complex.ext (by simp [gI]) (by simp [gI])
  have h239_ne : (239 : ℂ) - Complex.I ≠ 0 :=
    fun h ↦ by have := congrArg Complex.re h; simp at this
  have hbuild (P : ℚ[X]) (hdeg : P.natDegree ≤ n)
      (hc : ∀ k ∈ range (n + 1), ∃ a : ℤ, (a : ℚ) = (4 : ℚ) ^ n * (2 : ℚ) ^ k * P.coeff k) :
      ∃ G : GaussianInt, (G : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
        Polynomial.eval z239 (P.map (algebraMap ℚ ℂ)) := by
    let c : ℕ → ℤ := fun k ↦ if hk : k ∈ range (n + 1) then (hc k hk).choose else 0
    refine ⟨∑ k ∈ range (n + 1), (c k : GaussianInt) * gI ^ k * ξ ^ (n - k), ?_⟩
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (algebraMap ℚ ℂ)
      (lt_of_le_of_lt hdeg (Nat.lt_succ_self n)), Finset.mul_sum, map_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck : (c k : ℂ) = (4 : ℂ) ^ n * (2 : ℂ) ^ k * (P.coeff k : ℂ) := by
      have hspec : (c k : ℚ) = (4 : ℚ) ^ n * (2 : ℚ) ^ k * P.coeff k := by
        dsimp [c]; simp only [hk, ↓reduceDIte]; exact (hc k hk).choose_spec
      simpa using congrArg (algebraMap ℚ ℂ) hspec
    rw [map_mul, map_mul, map_intCast, map_pow, map_pow, hck, hgI, hξ]
    dsimp [z239]; rw [div_pow, mul_pow,
      show (239 - Complex.I) ^ n = (239 - Complex.I) ^ (n - k) * (239 - Complex.I) ^ k by
        rw [← pow_add, Nat.sub_add_cancel hkn],
      show (algebraMap ℚ ℂ) (P.coeff k) = (P.coeff k : ℂ) from rfl]
    field_simp [pow_ne_zero k h239_ne]
  obtain ⟨A, hA⟩ := hbuild _ (natDegree_padeNum_le n n _) fun k hk ↦ by
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_padeNum]; simp only [hkn, ↓reduceIte]
    obtain ⟨a, ha⟩ := odd_quarter_choose_mem_int (s := 4 * (n : ℤ) + 1) ⟨2 * n, by ring⟩ hkn
    refine ⟨((n + n - k).choose n : ℤ) * a, ?_⟩
    rw [show (((4 * (n : ℤ) + 1 : ℤ) : ℚ) / 4) = (n : ℚ) + 1 / 4 by push_cast; ring] at ha
    push_cast; rw [ha]; ring
  obtain ⟨B, hB⟩ := hbuild _ (natDegree_padeDen_le n n _) fun k hk ↦ by
    have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_padeDen]; simp only [hkn, ↓reduceIte]
    obtain ⟨b, hb⟩ := odd_quarter_choose_mem_int (s := 4 * (n : ℤ) - 1) ⟨2 * n - 1, by ring⟩ hkn
    refine ⟨((n + n - k).choose n : ℤ) * b, ?_⟩
    rw [show (((4 * (n : ℤ) - 1 : ℤ) : ℚ) / 4) = (n : ℚ) - 1 / 4 by push_cast; ring] at hb
    push_cast; rw [hb]; ring
  exact ⟨A, B, hA, hB⟩

/-! ### Part 3: Complex Binomial Series and Analytic Bounds -/

private lemma norm_239_sub_I_bounds :
    (238 : ℝ) < ‖(239 : ℂ) - Complex.I‖ ∧ ‖(239 : ℂ) - Complex.I‖ < 240 := by
  have hsq : ‖(239 : ℂ) - Complex.I‖ ^ 2 = 57122 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hnn : 0 ≤ ‖(239 : ℂ) - Complex.I‖ := norm_nonneg _
  constructor <;> nlinarith
private lemma norm_z239_lt : ‖z239‖ < 1 / 119 := by
  dsimp [z239]; rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    div_lt_div_iff₀ (by linarith [norm_239_sub_I_bounds.1]) (by norm_num)]
  linarith [norm_239_sub_I_bounds.1]
private lemma abs_ringChoose_le_one {a : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (k : ℕ) :
    |Ring.choose a k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Ring.choose a (k + 1) = Ring.choose a k * (a - (k : ℚ)) / ((k + 1 : ℕ) : ℚ) := by
      rw [ringChoose_eq_prod_div, ringChoose_eq_prod_div, prod_range_succ, Nat.factorial_succ,
        Nat.cast_mul]; ring
    rw [hstep, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < ((k + 1 : ℕ) : ℚ)),
      div_le_iff₀ (by positivity)]
    exact mul_le_mul ih (abs_le.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩)
      (abs_nonneg _) zero_le_one
private lemma summable_norm_binomSeries {a : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Summable fun k : ℕ ↦ ‖((Ring.choose a k : ℚ) : ℂ) * z239 ^ k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 119) (by norm_num))
  rw [norm_mul, norm_pow, Complex.norm_ratCast]
  have hc : |((Ring.choose a k : ℚ) : ℝ)| ≤ 1 := by exact_mod_cast abs_ringChoose_le_one ha0 ha1 k
  exact (mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) norm_z239_lt.le k) (by positivity)
    zero_le_one).trans (one_mul _).le

private noncomputable def binomSeriesVal (a : ℚ) : ℂ :=
  ∑' k : ℕ, ((Ring.choose a k : ℚ) : ℂ) * z239 ^ k
private noncomputable def alpha239 : ℂ := binomSeriesVal (1 / 4)

private lemma binomSeriesVal_mul {a b : ℚ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    binomSeriesVal a * binomSeriesVal b = binomSeriesVal (a + b) := by
  dsimp [binomSeriesVal]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (summable_norm_binomSeries ha0 ha1) (summable_norm_binomSeries hb0 hb1)]
  refine tsum_congr fun k ↦ ?_
  have hterm : ∀ ij ∈ antidiagonal k,
      (((Ring.choose a ij.1 : ℚ) : ℂ) * z239 ^ ij.1) *
        (((Ring.choose b ij.2 : ℚ) : ℂ) * z239 ^ ij.2) =
      (((Ring.choose a ij.1 * Ring.choose b ij.2 : ℚ) : ℂ)) * z239 ^ k := fun ij hij ↦ by
    rw [Rat.cast_mul, ← (mem_antidiagonal.mp hij), pow_add]; ring
  rw [sum_congr rfl hterm, ← sum_mul, ← Rat.cast_sum, ringChoose_add_eq_sum_antidiagonal]

private lemma alpha239_pow_four : alpha239 ^ 4 = (239 + Complex.I) / (239 - Complex.I) := by
  have h2 : alpha239 * alpha239 = binomSeriesVal (1 / 2) :=
    (binomSeriesVal_mul (a := 1 / 4) (b := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have h4 : alpha239 ^ 4 = binomSeriesVal 1 := by
    rw [show alpha239 ^ 4 = (alpha239 * alpha239) * (alpha239 * alpha239) by ring, h2]
    exact (binomSeriesVal_mul (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).trans (by norm_num)
  have h1 : binomSeriesVal 1 = 1 + z239 := by
    dsimp [binomSeriesVal]
    rw [tsum_eq_sum (s := range 2) fun k hk ↦ by
      rw [mem_range] at hk
      rw [show Ring.choose (1 : ℚ) k = ((Nat.choose 1 k : ℕ) : ℚ) by
          simpa using (Ring.choose_natCast 1 k), Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, Rat.cast_zero, zero_mul]]
    simp [Finset.sum_range_succ]
  rw [h4, h1]; dsimp [z239]
  have hne : (239 : ℂ) - Complex.I ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  field_simp [hne]; ring

private lemma norm_alpha239 : ‖alpha239‖ = 1 := by
  have h4 : ‖alpha239‖ ^ 4 = 1 := by
    rw [← norm_pow, alpha239_pow_four, norm_div,
      show ‖(239 : ℂ) + Complex.I‖ = ‖(239 : ℂ) - Complex.I‖ by
        rw [show (239 : ℂ) + Complex.I = starRingEnd ℂ ((239 : ℂ) - Complex.I) from
          Complex.ext (by simp) (by simp), Complex.norm_conj],
      div_self (by linarith [norm_239_sub_I_bounds.1])]
  nlinarith [norm_nonneg alpha239, sq_nonneg (‖alpha239‖ - 1), sq_nonneg (‖alpha239‖ ^ 2 - 1)]

private lemma hockey_stick_nat (n r : ℕ) :
    ∑ i ∈ range (r + 1), (n + i).choose i = (n + 1 + r).choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega,
      Nat.choose_succ_succ, show n + (r + 1) = n + 1 + r by omega, add_comm]

private lemma hasSum_neg_binom (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun r : ℕ ↦ ((n + r).choose r : ℝ) * t ^ r) ((1 - t)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero => simpa using hasSum_geometric_of_lt_one ht0 ht1
  | succ n ih =>
    have hgeom := hasSum_geometric_of_lt_one ht0 ht1
    have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (ih.summable.congr fun r ↦ (Real.norm_of_nonneg (by positivity)).symm)
      (hgeom.summable.congr fun r ↦ (Real.norm_of_nonneg (by positivity)).symm)
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hmul
    have hanti : ∀ r : ℕ,
        (∑ kl ∈ antidiagonal r, (((n + kl.1).choose kl.1 : ℝ) * t ^ kl.1) * t ^ kl.2) =
          ((n + 1 + r).choose r : ℝ) * t ^ r := fun r ↦ by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ (((n + i).choose i : ℝ) * t ^ i) * t ^ j),
        sum_congr rfl fun i hi ↦ by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))],
        ← sum_mul, ← Nat.cast_sum, hockey_stick_nat]
    simp_rw [hanti] at hmul
    have hsum : Summable fun r : ℕ ↦ ((n + 1 + r).choose r : ℝ) * t ^ r := by
      by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hmul
      exact pow_ne_zero (n + 2) (inv_ne_zero (by linarith)) hmul
    exact hmul ▸ hsum.hasSum

private noncomputable def remCoeff (n m : ℕ) : ℚ :=
  (-1 : ℚ) ^ (n + 1) * ((m - n - 1).choose n : ℚ) * Ring.choose (1 / 4 + (n : ℚ)) m
private lemma prod_range_sub_eq_factorial (n : ℕ) :
    ∏ j ∈ range n, ((n + 1 - j : ℕ) : ℚ) = ((n + 1).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ', Nat.sub_zero, Nat.factorial_succ, Nat.cast_mul, mul_comm]; congr 1
    simpa [show ∀ j, n + 1 + 1 - (j + 1) = n + 1 - j by intro j; omega] using ih
private lemma prod_range_add_one_eq_fact (m : ℕ) :
    ∏ i ∈ range m, ((i + 1 : ℕ) : ℚ) = (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma abs_ringChoose_quarter_shift_le (n r : ℕ) :
    |Ring.choose ((n : ℚ) + 1 / 4) (2 * n + 1 + r)| ≤
      (((n + 1).factorial * (n + r).factorial : ℕ) : ℚ) /
        (4 * ((2 * n + 1 + r).factorial : ℚ)) := by
  rw [ringChoose_eq_prod_div, abs_div,
    show |((2 * n + 1 + r).factorial : ℚ)| = ((2 * n + 1 + r).factorial : ℚ) from
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
    div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)) (by positivity),
    show 2 * n + 1 + r = (n + 1) + (n + r) by omega, Finset.prod_range_add, abs_mul,
    Finset.abs_prod, Finset.abs_prod]
  have h1 : ∏ j ∈ range (n + 1), |(n : ℚ) + 1 / 4 - (j : ℚ)| ≤ ((n + 1).factorial : ℚ) / 4 := by
    rw [prod_range_succ, show |(n : ℚ) + 1 / 4 - (n : ℚ)| = 1 / 4 by norm_num, div_eq_mul_one_div,
      ← prod_range_sub_eq_factorial n]
    have h1' : ∏ j ∈ range n, |(n : ℚ) + 1 / 4 - (j : ℚ)| ≤
        ∏ j ∈ range n, ((n + 1 - j : ℕ) : ℚ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ by
        have hjn : j < n := mem_range.mp hj
        have hjnQ : (j : ℚ) ≤ n := by exact_mod_cast hjn.le
        rw [abs_of_nonneg (by linarith), Nat.cast_sub (by omega : j ≤ n + 1),
          Nat.cast_add, Nat.cast_one]; linarith
    linarith [mul_le_mul_of_nonneg_right h1' (by norm_num : (0 : ℚ) ≤ 1 / 4)]
  have h2 : ∏ i ∈ range (n + r), |(n : ℚ) + 1 / 4 - ((n + 1 + i : ℕ) : ℚ)| ≤
      ((n + r).factorial : ℚ) := by
    rw [← prod_range_add_one_eq_fact (n + r)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
    rw [show (n : ℚ) + 1 / 4 - ((n + 1 + i : ℕ) : ℚ) = -((i : ℚ) + 3 / 4) by push_cast; ring,
      abs_neg, abs_of_pos (by positivity)]; push_cast; linarith
  have h12 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have : (0 : ℚ) ≤ (((n + 1) + (n + r)).factorial : ℚ) := by positivity
  push_cast at h12 ⊢; nlinarith

private lemma choose_mul_fact_le (n r : ℕ) :
    (2 * n).choose n * (n + 1).factorial * (n + r).factorial ≤ (2 * n + 1 + r).factorial := by
  induction r with
  | zero =>
    have hcb := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hcb; rw [add_zero, Nat.factorial_succ (2 * n)]
    calc (2 * n).choose n * (n + 1).factorial * n.factorial
        = (n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ = (n + 1) * (2 * n).factorial := by rw [hcb]
      _ ≤ (2 * n + 1) * (2 * n).factorial := Nat.mul_le_mul_right _ (by omega)
  | succ r ih =>
    rw [show n + (r + 1) = (n + r) + 1 by omega,
      show 2 * n + 1 + (r + 1) = (2 * n + 1 + r) + 1 by omega,
      Nat.factorial_succ (n + r), Nat.factorial_succ (2 * n + 1 + r)]
    calc (2 * n).choose n * (n + 1).factorial * ((n + r + 1) * (n + r).factorial)
        = (n + r + 1) * ((2 * n).choose n * (n + 1).factorial * (n + r).factorial) := by ring
      _ ≤ (2 * n + 1 + r + 1) * (2 * n + 1 + r).factorial := Nat.mul_le_mul (by omega) ih

private lemma abs_remCoeff_le (n r : ℕ) :
    |(remCoeff n (2 * n + 1 + r) : ℝ)| ≤
      ((n + r).choose r : ℝ) / (4 * ((2 * n).choose n : ℝ)) := by
  dsimp [remCoeff]
  rw [show 2 * n + 1 + r - n - 1 = n + r by omega, Nat.choose_symm_add, add_comm (1 / 4 : ℚ)]
  have hq : |(-1 : ℚ) ^ (n + 1) * ((n + r).choose r : ℚ) *
      Ring.choose ((n : ℚ) + 1 / 4) (2 * n + 1 + r)| ≤
      ((n + r).choose r : ℚ) / (4 * ((2 * n).choose n : ℚ)) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : (((2 * n).choose n * (n + 1).factorial * (n + r).factorial : ℕ) : ℚ) ≤
        ((2 * n + 1 + r).factorial : ℚ) := by exact_mod_cast choose_mul_fact_le n r
    have : (0 : ℚ) < ((2 * n).choose n : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have : (0 : ℚ) < ((2 * n + 1 + r).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfrac : (((n + 1).factorial * (n + r).factorial : ℕ) : ℚ) /
        (4 * ((2 * n + 1 + r).factorial : ℚ)) ≤ 1 / (4 * ((2 * n).choose n : ℚ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at h2 ⊢; nlinarith
    exact (mul_le_mul_of_nonneg_left ((abs_ringChoose_quarter_shift_le n r).trans hfrac)
      (Nat.cast_nonneg _)).trans (by ring_nf; exact le_rfl)
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr hq

private lemma four_pow_le_mul_centralBinom (n : ℕ) : 4 ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
  have hle : ∑ k ∈ range (2 * n + 1), (2 * n).choose k ≤
      ∑ _k ∈ range (2 * n + 1), (2 * n).choose n :=
    sum_le_sum fun k _ ↦ by simpa [Nat.mul_div_right n two_pos] using Nat.choose_le_middle k (2 * n)
  rw [Nat.sum_range_choose, sum_const, card_range, smul_eq_mul] at hle
  rwa [show (4 : ℕ) ^ n = 2 ^ (2 * n) by rw [pow_mul]; rfl]
private lemma norm_remCoeff_term_le (n r : ℕ) :
    ‖(remCoeff n (2 * n + 1 + r) : ℂ) * z239 ^ (2 * n + 1 + r)‖ ≤
      (1 / (4 * ((2 * n).choose n : ℝ)) * (1 / 119 : ℝ) ^ (2 * n + 1)) *
        (((n + r).choose r : ℝ) * (1 / 119 : ℝ) ^ r) := by
  rw [norm_mul, norm_pow, Complex.norm_ratCast, pow_add]
  have hz := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) norm_z239_lt.le (2 * n + 1))
    (pow_le_pow_left₀ (norm_nonneg _) norm_z239_lt.le r) (by positivity) (by positivity)
  exact (mul_le_mul (abs_remCoeff_le n r) hz (by positivity)
    (by positivity)).trans (by ring_nf; rfl)
private lemma summable_norm_remCoeff_series (n : ℕ) :
    Summable fun r : ℕ ↦ ‖(remCoeff n (2 * n + 1 + r) : ℂ) * z239 ^ (2 * n + 1 + r)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_remCoeff_term_le n)
    (((hasSum_neg_binom n (by norm_num : (0 : ℝ) ≤ 1 / 119) (by norm_num)).summable).mul_left _)

private lemma pade_remainder_eq_tsum (n : ℕ) :
    Polynomial.eval z239 ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) -
      alpha239 * Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) =
      ∑' r : ℕ, (remCoeff n (2 * n + 1 + r) : ℂ) * z239 ^ (2 * n + 1 + r) := by
  let P := padeNum n n (1 / 4 : ℚ); let Q := padeDen n n (1 / 4 : ℚ)
  have hzero (R : ℚ[X]) (hdeg : R.natDegree ≤ n) :
      ∀ k ∉ range (n + 1), (R.coeff k : ℂ) * z239 ^ k = 0 := fun k hk ↦ by
    rw [mem_range] at hk
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), Rat.cast_zero, zero_mul]
  have hpoly_tsum (R : ℚ[X]) (hdeg : R.natDegree ≤ n) :
      Polynomial.eval z239 (R.map (algebraMap ℚ ℂ)) = ∑' k : ℕ, (R.coeff k : ℂ) * z239 ^ k := by
    rw [tsum_eq_sum (s := range (n + 1)) (hzero R hdeg), Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℚ ℂ) (lt_of_le_of_lt hdeg (Nat.lt_succ_self n))]
    rfl
  have hP_s : Summable fun k : ℕ ↦ (P.coeff k : ℂ) * z239 ^ k :=
    summable_of_ne_finset_zero (s := range (n + 1)) (hzero P (natDegree_padeNum_le n n _))
  have hQ_snorm : Summable fun k : ℕ ↦ ‖(Q.coeff k : ℂ) * z239 ^ k‖ :=
    summable_of_ne_finset_zero (s := range (n + 1)) fun k hk ↦ by
      rw [hzero Q (natDegree_padeDen_le n n _) k hk, norm_zero]
  let a : ℕ → ℂ := fun m ↦ ∑ ij ∈ antidiagonal m,
    (((Ring.choose (1 / 4 : ℚ) ij.1 : ℚ) : ℂ) * z239 ^ ij.1) * ((Q.coeff ij.2 : ℂ) * z239 ^ ij.2)
  have ha_eq : alpha239 * Polynomial.eval z239 (Q.map (algebraMap ℚ ℂ)) = ∑' m : ℕ, a m := by
    rw [hpoly_tsum Q (natDegree_padeDen_le n n _)]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_norm_binomSeries (by norm_num) (by norm_num)) hQ_snorm
  let d : ℕ → ℂ := fun m ↦ (P.coeff m : ℂ) * z239 ^ m - a m
  have hd_term : ∀ m : ℕ, d m =
      if m < 2 * n + 1 then 0 else (remCoeff n m : ℂ) * z239 ^ m := fun m ↦ by
    have ha_m : a m = ((∑ ij ∈ antidiagonal m, Ring.choose (1 / 4 : ℚ) ij.1 * Q.coeff ij.2 : ℚ) :
        ℂ) * z239 ^ m := by
      dsimp [a]; rw [Rat.cast_sum, sum_mul]; refine sum_congr rfl fun ij hij ↦ ?_
      rw [Rat.cast_mul, ← mem_antidiagonal.mp hij, pow_add]; ring
    rw [show d m = ((P.coeff m - ∑ ij ∈ antidiagonal m,
        Ring.choose (1 / 4 : ℚ) ij.1 * Q.coeff ij.2 : ℚ) : ℂ) * z239 ^ m by
      dsimp [d]; rw [ha_m, Rat.cast_sub]; ring]
    split_ifs with hm
    · have h0 := (X_pow_dvd_iff.mp (X_pow_dvd_pade_sub n n (1 / 4 : ℚ))) m (by omega)
      rw [Polynomial.coeff_sub, coeff_mul] at h0
      have hsum : ∑ ij ∈ antidiagonal m, Ring.choose (1 / 4 : ℚ) ij.1 * Q.coeff ij.2 =
          ∑ ij ∈ antidiagonal m, (binomTrunc (n + n) (1 / 4 : ℚ)).coeff ij.1 * Q.coeff ij.2 :=
        sum_congr rfl fun ij hij ↦ by
          have := mem_antidiagonal.mp hij; rw [coeff_binomTrunc]; simp [show ij.1 ≤ n + n by omega]
      rw [hsum, h0, Rat.cast_zero, zero_mul]
    · have hPm : P.coeff m = 0 := by dsimp [P]; rw [coeff_padeNum]; simp [show ¬ m ≤ n by omega]
      have hsum : ∑ ij ∈ antidiagonal m, Ring.choose (1 / 4 : ℚ) ij.1 * Q.coeff ij.2 =
          ∑ k ∈ range (n + 1), Q.coeff k * Ring.choose (1 / 4 : ℚ) (m - k) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ Ring.choose (1 / 4 : ℚ) i * Q.coeff j)]
        have hrefl := Finset.sum_range_reflect
          (fun k ↦ Q.coeff k * Ring.choose (1 / 4 : ℚ) (m - k)) (m + 1)
        have hstep : ∑ i ∈ range (m + 1), Ring.choose (1 / 4 : ℚ) i * Q.coeff (m - i) =
            ∑ k ∈ range (m + 1), Q.coeff k * Ring.choose (1 / 4 : ℚ) (m - k) := by
          rw [← hrefl]; refine sum_congr rfl fun i hi ↦ ?_
          rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hi)), mul_comm]
        rw [hstep]; symm
        exact sum_subset (range_mono (by omega)) fun k hk hkn ↦ by
          rw [mem_range] at hk hkn; dsimp [Q]; rw [coeff_padeDen]; simp [show ¬ k ≤ n by omega]
      rw [hPm, zero_sub, hsum, padeRemainderCoeff_eq n n m (by omega) (1 / 4 : ℚ)]; rfl
  have hsupp : ∀ m ∈ Function.support d, m ∈ Set.range (fun r : ℕ ↦ 2 * n + 1 + r) := fun m hm ↦ by
    refine ⟨m - (2 * n + 1), ?_⟩; dsimp only; by_contra hne
    exact hm (by rw [hd_term]; simp [show m < 2 * n + 1 by omega])
  have hd_shift : ∑' r : ℕ, d (2 * n + 1 + r) = ∑' m : ℕ, d m :=
    Function.Injective.tsum_eq (fun _ _ h ↦ by omega) hsupp
  have hd_s : Summable d :=
    (Function.Injective.summable_iff (f := d) (g := fun r ↦ 2 * n + 1 + r)
      (fun _ _ h ↦ by dsimp only at h; omega)
      (fun m hm ↦ by by_contra h0; exact hm (hsupp m h0))).mp
      (((summable_norm_remCoeff_series n).of_norm).congr fun r ↦ by
        dsimp only [Function.comp_apply]; rw [hd_term]
        simp [show ¬ 2 * n + 1 + r < 2 * n + 1 by omega])
  have ha_s : Summable a := (hP_s.sub hd_s).congr fun m ↦ by dsimp [d]; ring
  rw [hpoly_tsum P (natDegree_padeNum_le n n _), ha_eq, ← hP_s.tsum_sub ha_s, ← hd_shift]
  exact tsum_congr fun r ↦ by rw [hd_term]; simp [show ¬ 2 * n + 1 + r < 2 * n + 1 by omega]

private lemma norm_A_sub_alpha_mul_B_le (n : ℕ) {A B : GaussianInt}
    (hA : (A : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
      Polynomial.eval z239 ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)))
    (hB : (B : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
      Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ))) :
    ‖(A : ℂ) - alpha239 * (B : ℂ)‖ ≤ ((2 * n + 1 : ℝ) / 472) * (1 / 58 : ℝ) ^ n := by
  have hfac : (A : ℂ) - alpha239 * (B : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
      (Polynomial.eval z239 ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) -
        alpha239 * Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ))) := by
    rw [hA, hB]; ring
  rw [hfac, pade_remainder_eq_tsum n, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  have hscale : (4 : ℝ) ^ n * ‖(239 : ℂ) - Complex.I‖ ^ n ≤ (4 : ℝ) ^ n * (240 : ℝ) ^ n :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) norm_239_sub_I_bounds.2.le n) (by positivity)
  have hnb := hasSum_neg_binom n (by norm_num : (0 : ℝ) ≤ 1 / 119) (by norm_num : (1 / 119 : ℝ) < 1)
  set c0 : ℝ := 1 / (4 * ((2 * n).choose n : ℝ)) * (1 / 119 : ℝ) ^ (2 * n + 1)
  have htsum_le : ‖∑' r : ℕ, (remCoeff n (2 * n + 1 + r) : ℂ) * z239 ^ (2 * n + 1 + r)‖ ≤
      c0 * (119 / 118 : ℝ) ^ (n + 1) := by
    refine (norm_tsum_le_tsum_norm (summable_norm_remCoeff_series n)).trans
      ((Summable.tsum_le_tsum (norm_remCoeff_term_le n) (summable_norm_remCoeff_series n)
        (hnb.summable.mul_left c0)).trans ?_)
    rw [tsum_mul_left, hnb.tsum_eq, show (1 - (1 / 119 : ℝ))⁻¹ = 119 / 118 by norm_num]
  refine (mul_le_mul hscale htsum_le (norm_nonneg _) (by positivity)).trans ?_
  have hdiv_cb : (4 : ℝ) ^ n / ((2 * n).choose n : ℝ) ≤ 2 * (n : ℝ) + 1 :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr
      (by exact_mod_cast four_pow_le_mul_centralBinom n)
  have hstep : (4 : ℝ) ^ n * (240 : ℝ) ^ n * (c0 * (119 / 118 : ℝ) ^ (n + 1)) =
      ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ)) / 472 * (240 / 14042 : ℝ) ^ n := by
    dsimp [c0]; rw [pow_succ _ (2 * n), pow_mul, pow_succ _ n]
    have hpow : (240 : ℝ) ^ n * ((1 / 119 : ℝ) ^ 2) ^ n * (119 / 118 : ℝ) ^ n =
        (240 / 14042 : ℝ) ^ n := by rw [← mul_pow, ← mul_pow]; congr 1; norm_num
    calc _ = ((4 : ℝ) ^ n / ((2 * n).choose n : ℝ)) * (1 / 4 * (1 / 119) * (119 / 118)) *
            ((240 : ℝ) ^ n * ((1 / 119 : ℝ) ^ 2) ^ n * (119 / 118 : ℝ) ^ n) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hstep]
  exact mul_le_mul (div_le_div_of_nonneg_right hdiv_cb (by norm_num))
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity) (by positivity)

private lemma abs_ringChoose_sub_quarter_le (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    |Ring.choose ((n : ℚ) - 1 / 4) k| ≤ (n.choose k : ℚ) := by
  rw [ringChoose_eq_prod_div, abs_div,
    show |(k.factorial : ℚ)| = (k.factorial : ℚ) from
      abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)), Finset.abs_prod]
  have hprod : ∏ j ∈ range k, |(n : ℚ) - 1 / 4 - (j : ℚ)| ≤ ((n.descFactorial k : ℕ) : ℚ) := by
    rw [show ((n.descFactorial k : ℕ) : ℚ) = ∏ j ∈ range k, ((n : ℚ) - (j : ℚ)) by
      exact_mod_cast congrArg (Int.cast : ℤ → ℚ) (intCast_descFactorial_eq_prod n k)]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
    have hj1 : (j : ℚ) + 1 ≤ n := by exact_mod_cast (mem_range.mp hj).trans_le hk
    rw [abs_of_nonneg (by linarith)]; linarith
  have hfac : ((n.descFactorial k : ℕ) : ℚ) / (k.factorial : ℚ) = (n.choose k : ℚ) := by
    rw [div_eq_iff (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).trans (mul_comm _ _)
  exact (div_le_div_of_nonneg_right hprod (by positivity)).trans hfac.le

private lemma norm_B_le (n : ℕ) {B : GaussianInt}
    (hB : (B : ℂ) = (4 : ℂ) ^ n * (239 - Complex.I) ^ n *
      Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ))) :
    ‖(B : ℂ)‖ ≤ (3880 : ℝ) ^ n := by
  rw [hB, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ofNat]
  have hQ : ‖Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ))‖ ≤
      (4 : ℝ) ^ n * (120 / 119 : ℝ) ^ n := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' (algebraMap ℚ ℂ)
      (lt_of_le_of_lt (natDegree_padeDen_le n n _) (Nat.lt_succ_self n))]
    have hterm : ∀ k ∈ range (n + 1),
        ‖(algebraMap ℚ ℂ) ((padeDen n n (1 / 4 : ℚ)).coeff k) * z239 ^ k‖ ≤
          ((2 * n).choose n : ℝ) * ((n.choose k : ℝ) * (1 / 119 : ℝ) ^ k) := fun k hk ↦ by
      have hkn := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [norm_mul, norm_pow, show (algebraMap ℚ ℂ) ((padeDen n n (1 / 4 : ℚ)).coeff k) =
          (((padeDen n n (1 / 4 : ℚ)).coeff k : ℚ) : ℂ) from rfl,
        Complex.norm_ratCast, coeff_padeDen]
      simp only [hkn, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast, abs_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg ((n + n - k).choose n))]
      have h1 : ((n + n - k).choose n : ℝ) ≤ ((2 * n).choose n : ℝ) := by
        exact_mod_cast Nat.choose_le_choose n (by omega : n + n - k ≤ 2 * n)
      have h2 : |((Ring.choose ((n : ℚ) - 1 / 4) k : ℚ) : ℝ)| ≤ (n.choose k : ℝ) := by
        exact_mod_cast abs_ringChoose_sub_quarter_le n hkn
      exact (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (norm_nonneg _) norm_z239_lt.le k) (by positivity)
        (by positivity)).trans_eq (mul_assoc _ _ _)
    calc ‖∑ k ∈ range (n + 1), (algebraMap ℚ ℂ) ((padeDen n n (1 / 4 : ℚ)).coeff k) * z239 ^ k‖
        ≤ ∑ k ∈ range (n + 1), ((2 * n).choose n : ℝ) * ((n.choose k : ℝ) * (1 / 119 : ℝ) ^ k) :=
          (norm_sum_le _ _).trans (sum_le_sum hterm)
      _ = ((2 * n).choose n : ℝ) * (120 / 119 : ℝ) ^ n := by
          rw [← Finset.mul_sum, show (120 / 119 : ℝ) = 1 / 119 + 1 by norm_num, add_pow]
          congr 1; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (4 : ℝ) ^ n * (120 / 119 : ℝ) ^ n := mul_le_mul_of_nonneg_right (by
          have hle := Finset.single_le_sum (f := fun k ↦ (2 * n).choose k)
            (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega : n < 2 * n + 1))
          rw [Nat.sum_range_choose, pow_mul] at hle; exact_mod_cast hle) (by positivity)
  have hscale := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) norm_239_sub_I_bounds.2.le n) (by positivity : (0 : ℝ) ≤
      4 ^ n)
  exact (mul_le_mul hscale hQ (norm_nonneg _) (by positivity)).trans
    ((show ((4 : ℝ) ^ n * (240 : ℝ) ^ n) * ((4 : ℝ) ^ n * (120 / 119 : ℝ) ^ n) =
      (4 * 240 * 4 * (120 / 119) : ℝ) ^ n by rw [mul_pow, mul_pow, mul_pow]; ring).trans_le
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n))

/-! ### Part 4: Gaussian Integer Factorization, Large-Solution Elimination, and Pell Descent -/

private lemma gaussianInt_unit_cases {u : GaussianInt} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ := by
  have hnorm : u.re * u.re + u.im * u.im = 1 := by
    simpa [Zsqrtd.norm_def] using (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) u).mpr hu
  have hre : u.re = -1 ∨ u.re = 0 ∨ u.re = 1 := by
    have : u.re * u.re ≤ 1 := by nlinarith [mul_self_nonneg u.im]
    have : -1 ≤ u.re ∧ u.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  have him : u.im = -1 ∨ u.im = 0 ∨ u.im = 1 := by
    have : u.im * u.im ≤ 1 := by nlinarith [mul_self_nonneg u.re]
    have : -1 ≤ u.im ∧ u.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    omega
  rcases hre with hr | hr | hr <;> rcases him with hi | hi | hi <;>
    try (rw [hr, hi] at hnorm; norm_num at hnorm; done)
  · right; left; ext <;> simp [hr, hi]
  · right; right; right; ext <;> simp [hr, hi]
  · right; right; left; ext <;> simp [hr, hi]
  · left; ext <;> simp [hr, hi]

private lemma gaussianInt_toComplex_star (z : GaussianInt) :
    ((star z : GaussianInt) : ℂ) = starRingEnd ℂ (z : ℂ) := Complex.ext (by simp) (by simp)
private lemma gaussianInt_norm_toComplex (z : GaussianInt) : ‖(z : ℂ)‖ ^ 2 = (z.norm : ℝ) := by
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm]
private lemma complex_ne_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)
private lemma complex_ne_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h0 ↦ h (by rw [h0]; rfl)

private lemma gaussianInt_factor_of_ljunggren {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    ∃ w : GaussianInt, w.norm = 13 * (y : ℤ) ∧
      ‖((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
  have hy_pos : 1 ≤ y := by
    by_contra hy0; have hy : y = 0 := (by omega); subst hy; norm_num at h
  have hx_odd : Odd x := by
    rcases Nat.even_or_odd x with ⟨r, rfl⟩ | ho
    · exfalso; have : (r + r) ^ 2 + 1 = 2 * (2 * r ^ 2) + 1 := (by ring); omega
    · exact ho
  rcases hx_odd with ⟨k, rfl⟩
  let γ : GaussianInt := ⟨(k : ℤ) + 1, -(k : ℤ)⟩; let γbar : GaussianInt := star γ
  have hky : ((k : ℤ) + 1) ^ 2 + (k : ℤ) ^ 2 = (y : ℤ) ^ 4 := by
    have hZ : ((2 * k + 1 : ℕ) : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 4 := by exact_mod_cast h
    push_cast at hZ; linarith
  have hmul : γ * γbar = (y : GaussianInt) ^ 4 := by
    rw [← Nat.cast_pow, show ((y ^ 4 : ℕ) : GaussianInt) = ⟨(y : ℤ) ^ 4, 0⟩ from
      Zsqrtd.ext (by change ((y ^ 4 : ℕ) : ℤ) = (y : ℤ) ^ 4; push_cast; rfl) rfl]
    ext
    · simp only [γ, γbar, Zsqrtd.star_mk]; dsimp; linear_combination hky
    · simp only [γ, γbar, Zsqrtd.star_mk]; dsimp; ring
  have hcop : IsCoprime γ γbar :=
    let m : GaussianInt := ⟨(k : ℤ) ^ 2 + (k : ℤ), 0⟩
    ⟨γbar - m * ⟨1, -1⟩, -m * ⟨1, 1⟩, by ext <;> simp [γ, γbar, m] <;> ring⟩
  obtain ⟨ζ, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hmul
  have hζ_norm : ζ.norm = (y : ℤ) := by
    have hgn : γ.norm = (y : ℤ) ^ 4 := by simp [γ, Zsqrtd.norm_def]; linarith [hky]
    have hu1 : (u : GaussianInt).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
    have h4 : ζ.norm ^ 4 = (y : ℤ) ^ 4 := by
      have := congrArg Zsqrtd.norm hu
      simp only [pow_succ, pow_zero, Zsqrtd.norm_mul, one_mul, hu1, mul_one, hgn] at this
      linear_combination this
    have hfac : ((ζ.norm - y) * (ζ.norm + y)) * (ζ.norm ^ 2 + (y : ℤ) ^ 2) = 0 := by
      linear_combination h4
    have := GaussianInt.norm_nonneg ζ
    have : (0 : ℤ) < y := by exact_mod_cast hy_pos
    rcases Int.mul_eq_zero.mp hfac with h12 | h3
    · rcases Int.mul_eq_zero.mp h12 with h1 | h2 <;> linarith
    · exfalso; nlinarith
  have h1I_mul : (1 + Complex.I) * (γ : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + Complex.I := by
    have hγ_eq : (⟨1, 1⟩ : GaussianInt) * γ = ⟨(2 * k + 1 : ℕ), 1⟩ := by ext <;> simp [γ]; omega
    simpa [map_mul, Complex.ext_iff] using congrArg GaussianInt.toComplex hγ_eq
  have h1I_conj : (1 - Complex.I) * ((star γ : GaussianInt) : ℂ) =
      ((2 * k + 1 : ℕ) : ℂ) - Complex.I := by
    have := congrArg (starRingEnd ℂ) h1I_mul
    rw [map_mul, map_add, map_add, map_one, Complex.conj_I, map_natCast,
      ← gaussianInt_toComplex_star] at this
    simpa [sub_eq_add_neg] using this
  have hζ_ne : (ζ : ℂ) ≠ 0 := fun h0 ↦ by
    have := gaussianInt_norm_toComplex ζ
    rw [h0, norm_zero, zero_pow (by norm_num), hζ_norm] at this
    have : y = 0 := by exact_mod_cast this.symm
    omega
  have hζbar_ne : ((star ζ : GaussianInt) : ℂ) ≠ 0 := by
    rw [gaussianInt_toComplex_star]; exact (map_ne_zero (starRingEnd ℂ)).mpr hζ_ne
  have h1I_ne : (1 : ℂ) + Complex.I ≠ 0 := complex_ne_of_re (by simp)
  have h1Im_ne : (1 : ℂ) - Complex.I ≠ 0 := complex_ne_of_re (by simp)
  have hx_ne_p : ((2 * k + 1 : ℕ) : ℂ) + Complex.I ≠ 0 := complex_ne_of_im (by simp)
  have hx_ne_m : ((2 * k + 1 : ℕ) : ℂ) - Complex.I ≠ 0 := complex_ne_of_im (by simp)
  have hγC : (γ : ℂ) = (ζ : ℂ) ^ 4 * ((u : GaussianInt) : ℂ) := by
    simpa [map_mul, map_pow] using congrArg GaussianInt.toComplex hu.symm
  have hγbarC : ((star γ : GaussianInt) : ℂ) =
      ((star ζ : GaussianInt) : ℂ) ^ 4 * ((star (u : GaussianInt) : GaussianInt) : ℂ) := by
    simpa only [map_mul, map_pow, ← gaussianInt_toComplex_star] using congrArg (starRingEnd ℂ) hγC
  have hstep : ∃ ζ₁ : GaussianInt, ζ₁.norm = (y : ℤ) ∧ ∃ s : ℂ, (s = Complex.I ∨ s = -Complex.I) ∧
      ((ζ₁ : ℂ) / ((star ζ₁ : GaussianInt) : ℂ)) ^ 4 =
        (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + s) / (((2 * k + 1 : ℕ) : ℂ) - s)) := by
    have hcase_real (hu_eq : ((star (u : GaussianInt) : GaussianInt) : ℂ) = ((u : GaussianInt) : ℂ))
        (hu_ne : ((u : GaussianInt) : ℂ) ≠ 0) :
        ((ζ : ℂ) / ((star ζ : GaussianInt) : ℂ)) ^ 4 =
          (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + Complex.I) /
            (((2 * k + 1 : ℕ) : ℂ) - Complex.I)) := by
      rw [hγC] at h1I_mul; rw [hγbarC, hu_eq] at h1I_conj
      rw [div_pow, ← h1I_mul, ← h1I_conj]
      field_simp [hζbar_ne, hx_ne_m, h1I_ne, h1Im_ne, hu_ne]; ring_nf; simp [Complex.I_sq]; ring
    have hcase_imag (hu_eq : ((star (u : GaussianInt) : GaussianInt) : ℂ) =
          -((u : GaussianInt) : ℂ)) (hu_ne : ((u : GaussianInt) : ℂ) ≠ 0) :
        (((star ζ : GaussianInt) : ℂ) / ((star (star ζ) : GaussianInt) : ℂ)) ^ 4 =
          (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + (-Complex.I)) /
            (((2 * k + 1 : ℕ) : ℂ) - (-Complex.I))) := by
      rw [hγC] at h1I_mul; rw [hγbarC, hu_eq] at h1I_conj
      rw [star_star, div_pow, show ((2 * k + 1 : ℕ) : ℂ) + (-Complex.I) =
          ((2 * k + 1 : ℕ) : ℂ) - Complex.I by ring,
        show ((2 * k + 1 : ℕ) : ℂ) - (-Complex.I) = ((2 * k + 1 : ℕ) : ℂ) + Complex.I by ring,
        ← h1I_mul, ← h1I_conj]
      field_simp [hζ_ne, hx_ne_p, h1I_ne, h1Im_ne, hu_ne]; ring_nf; simp [Complex.I_sq]; ring
    rcases gaussianInt_unit_cases u.isUnit with hu1 | hu1 | hu1 | hu1
    · exact ⟨ζ, hζ_norm, Complex.I, Or.inl rfl, hcase_real (by rw [hu1, star_one])
        (by rw [hu1, map_one]; exact one_ne_zero)⟩
    · exact ⟨ζ, hζ_norm, Complex.I, Or.inl rfl, hcase_real (by rw [hu1, star_neg, star_one])
        (by rw [hu1, map_neg, map_one]; exact neg_ne_zero.mpr one_ne_zero)⟩
    · have huC : ((u : GaussianInt) : ℂ) = Complex.I := by
        rw [hu1]; exact Complex.ext (by simp) (by simp)
      exact ⟨star ζ, by simpa [Zsqrtd.norm_conj] using hζ_norm, -Complex.I, Or.inr rfl,
        hcase_imag (by rw [gaussianInt_toComplex_star, huC, Complex.conj_I])
          (huC ▸ Complex.I_ne_zero)⟩
    · have huC : ((u : GaussianInt) : ℂ) = -Complex.I := by
        rw [hu1]; exact Complex.ext (by simp) (by simp)
      exact ⟨star ζ, by simpa [Zsqrtd.norm_conj] using hζ_norm, -Complex.I, Or.inr rfl,
        hcase_imag (by rw [gaussianInt_toComplex_star, huC, map_neg, Complex.conj_I])
          (huC ▸ neg_ne_zero.mpr Complex.I_ne_zero)⟩
  rcases hstep with ⟨ζ₁, hζ₁_norm, s, hs, hζ₁_pow⟩
  let w : GaussianInt := ζ₁ * ⟨3, -2⟩
  have hw_norm : w.norm = 13 * (y : ℤ) := by
    simp only [w, Zsqrtd.norm_mul, hζ₁_norm]; norm_num [Zsqrtd.norm_def]; ring
  have hw_star : star w = star ζ₁ * ⟨3, 2⟩ := by ext <;> simp [w]
  have h32_pow : (((3 : ℂ) - 2 * Complex.I) / (3 + 2 * Complex.I)) ^ 4 =
      Complex.I * alpha239 ^ 4 := by
    rw [alpha239_pow_four, div_pow]
    field_simp [complex_ne_of_re (z := (3 : ℂ) + 2 * Complex.I) (by simp),
      complex_ne_of_re (z := (239 : ℂ) - Complex.I) (by simp)]
    apply Complex.ext <;> simp [pow_succ] <;> norm_num
  have hw_ratio : ((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 =
      ((ζ₁ : ℂ) / ((star ζ₁ : GaussianInt) : ℂ)) ^ 4 * (Complex.I * alpha239 ^ 4) := by
    rw [← h32_pow, ← mul_pow]; congr 1
    rw [show (w : ℂ) = (ζ₁ : ℂ) * (3 - 2 * Complex.I) by
        simp only [w, map_mul]; congr 1; exact Complex.ext (by simp) (by simp),
      show ((star w : GaussianInt) : ℂ) = ((star ζ₁ : GaussianInt) : ℂ) * (3 + 2 * Complex.I) by
        rw [hw_star, map_mul, show ((⟨3, 2⟩ : GaussianInt) : ℂ) = 3 + 2 * Complex.I from
          Complex.ext (by simp) (by simp)], mul_div_mul_comm]
  have hw_norm_sq : ‖(w : ℂ)‖ ^ 2 = 13 * (y : ℝ) := by
    rw [gaussianInt_norm_toComplex, hw_norm]; push_cast; rfl
  have hR : (2 * (k : ℝ) + 1) ^ 2 + 1 = 2 * (y : ℝ) ^ 4 := by
    have : ((2 * k + 1 : ℕ) : ℝ) ^ 2 + 1 = 2 * (y : ℝ) ^ 4 := by exact_mod_cast h
    push_cast at this; linarith
  have hnorm_s : ‖((2 * k + 1 : ℕ) : ℂ) - s‖ = Real.sqrt (2 * (y : ℝ) ^ 4) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    congr 1; rcases hs with rfl | rfl <;> (simp; linarith)
  have hne_s : ((2 * k + 1 : ℕ) : ℂ) - s ≠ 0 := by
    rcases hs with rfl | rfl
    · exact hx_ne_m
    · simpa using hx_ne_p
  refine ⟨w, hw_norm, ?_⟩
  have hsimp : (-Complex.I) * ((((2 * k + 1 : ℕ) : ℂ) + s) / (((2 * k + 1 : ℕ) : ℂ) - s)) *
      (Complex.I * alpha239 ^ 4) - alpha239 ^ 4 =
      ((2 * s) / (((2 * k + 1 : ℕ) : ℂ) - s)) * alpha239 ^ 4 := by
    field_simp [hne_s]; ring_nf; simp [Complex.I_sq]; ring
  rw [hw_ratio, hζ₁_pow, hsimp, norm_mul, norm_div, norm_mul, Complex.norm_ofNat,
    show ‖s‖ = 1 by rcases hs with rfl | rfl <;> simp, mul_one, norm_pow, norm_alpha239, one_pow,
    mul_one, hnorm_s]
  have hw_pos : 0 < ‖(w : ℂ)‖ := by
    have : 0 < ‖(w : ℂ)‖ ^ 2 := by rw [hw_norm_sq]; positivity
    nlinarith [norm_nonneg (w : ℂ)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq_le : (2 * ‖(w : ℂ)‖ ^ 4) ^ 2 ≤ (240 * Real.sqrt (2 * (y : ℝ) ^ 4)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show ‖(w : ℂ)‖ ^ 4 = (13 * (y : ℝ)) ^ 2 by rw [← hw_norm_sq]; ring]
    nlinarith [sq_nonneg ((y : ℝ) ^ 2)]
  nlinarith [show 0 ≤ 2 * ‖(w : ℂ)‖ ^ 4 by positivity,
    show 0 ≤ 240 * Real.sqrt (2 * (y : ℝ) ^ 4) by positivity]

private lemma exists_approx_of_w_large {w : GaussianInt} (hw : 332000 ≤ ‖(w : ℂ)‖)
    (h4 : ‖((w : ℂ) / ((star w : GaussianInt) : ℂ)) ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4) :
    ∃ p₀ q₀ : GaussianInt, ‖(q₀ : ℂ)‖ = ‖(w : ℂ)‖ ∧
      ‖(p₀ : ℂ) - alpha239 * (q₀ : ℂ)‖ ≤ 80 / ‖(w : ℂ)‖ ^ 3 := by
  let lam : ℂ := (w : ℂ) / ((star w : GaussianInt) : ℂ)
  let U : Finset GaussianInt := {1, -1, ⟨0, 1⟩, ⟨0, -1⟩}
  obtain ⟨v, hvU, hv_min⟩ := Finset.exists_min_image U (fun u ↦ ‖(u : ℂ) * lam - alpha239‖)
    ⟨1, by simp [U]⟩
  let μ : ℂ := (v : ℂ) * lam
  have hv_mem : v = 1 ∨ v = -1 ∨ v = ⟨0, 1⟩ ∨ v = ⟨0, -1⟩ := by simpa [U] using hvU
  have hv_mul_U : ∀ c ∈ U, c * v ∈ U := fun c hc ↦ by
    simp only [U, mem_insert, mem_singleton] at hc hvU ⊢
    rcases hc with rfl | rfl | rfl | rfl <;> rcases hvU with rfl | rfl | rfl | rfl <;> decide
  have hv4 : (v : ℂ) ^ 4 = 1 := by
    rcases hv_mem with rfl | rfl | rfl | rfl
    · simp
    · norm_num
    · rw [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I from Complex.ext (by simp) (by simp)]
      norm_num [pow_succ, Complex.I_sq]
    · rw [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I from Complex.ext (by simp) (by simp)]
      norm_num [pow_succ, Complex.I_sq]
  have hμ4 : ‖μ ^ 4 - alpha239 ^ 4‖ ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
    rw [show μ ^ 4 = lam ^ 4 by dsimp [μ]; rw [mul_pow, hv4, one_mul]]; exact h4
  have hfac4 : ‖μ ^ 4 - alpha239 ^ 4‖ = ‖μ - alpha239‖ *
      (‖μ + alpha239‖ * ‖μ - Complex.I * alpha239‖ * ‖μ + Complex.I * alpha239‖) := by
    rw [show μ ^ 4 - alpha239 ^ 4 = (μ - alpha239) *
        ((μ + alpha239) * (μ - Complex.I * alpha239) * (μ + Complex.I * alpha239)) by
      ring_nf; simp [Complex.I_sq]; ring, norm_mul, norm_mul, norm_mul]
  have hle_rot (c : GaussianInt) (hc : c ∈ U) : ‖μ - alpha239‖ ≤ ‖(c : ℂ) * μ - alpha239‖ := by
    simpa [μ, map_mul, mul_assoc] using hv_min (c * v) (hv_mul_U c hc)
  have hle1 : ‖μ - alpha239‖ ≤ ‖μ + alpha239‖ := by
    have := hle_rot (-1) (by simp [U])
    rwa [map_neg, map_one, show (-1 : ℂ) * μ - alpha239 = -(μ + alpha239) by ring, norm_neg] at this
  have hle2 : ‖μ - alpha239‖ ≤ ‖μ - Complex.I * alpha239‖ := by
    have := hle_rot ⟨0, -1⟩ (by simp [U])
    rwa [show ((⟨0, -1⟩ : GaussianInt) : ℂ) = -Complex.I from Complex.ext (by simp) (by simp),
      show (-Complex.I) * μ - alpha239 = (-Complex.I) * (μ - Complex.I * alpha239) by
        ring_nf; simp [Complex.I_sq]; ring, norm_mul, norm_neg, Complex.norm_I, one_mul] at this
  have hle3 : ‖μ - alpha239‖ ≤ ‖μ + Complex.I * alpha239‖ := by
    have := hle_rot ⟨0, 1⟩ (by simp [U])
    rwa [show ((⟨0, 1⟩ : GaussianInt) : ℂ) = Complex.I from Complex.ext (by simp) (by simp),
      show Complex.I * μ - alpha239 = Complex.I * (μ + Complex.I * alpha239) by
        ring_nf; simp [Complex.I_sq]; ring, norm_mul, Complex.norm_I, one_mul] at this
  set ε : ℝ := ‖μ - alpha239‖
  have heps4 : ε ^ 4 ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
    rw [hfac4] at hμ4; have hnn : 0 ≤ ε := norm_nonneg _
    have h3 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hnn) hle2 hnn (by positivity))
      hle3 hnn (by positivity)
    linarith [show ε ^ 4 = ε * ε * ε * ε by ring]
  have heps_small : ε ≤ 1 / 100 := by
    have h1 : 240 / ‖(w : ℂ)‖ ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]; have := pow_le_pow_left₀ (by norm_num) hw 4; nlinarith
    by_contra hgt; push Not at hgt
    linarith [heps4.trans h1, pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)]
  have hf1 : (199 / 100 : ℝ) ≤ ‖μ + alpha239‖ := by
    have htri := norm_sub_norm_le (2 * alpha239) (alpha239 - μ)
    rw [show 2 * alpha239 - (alpha239 - μ) = μ + alpha239 by ring, norm_mul, Complex.norm_ofNat,
      norm_alpha239, mul_one, norm_sub_rev] at htri; linarith
  have hf2 : (14 / 10 : ℝ) ≤ ‖μ - Complex.I * alpha239‖ := by
    have hsq : ‖Complex.I - (1 : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have htri := norm_sub_norm_le ((Complex.I - 1) * alpha239) (μ - alpha239)
    rw [show (Complex.I - 1) * alpha239 - (μ - alpha239) = -(μ - Complex.I * alpha239) by ring,
      norm_neg, norm_mul, norm_alpha239, mul_one] at htri
    nlinarith [norm_nonneg (Complex.I - (1 : ℂ))]
  have hf3 : (14 / 10 : ℝ) ≤ ‖μ + Complex.I * alpha239‖ := by
    have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have htri := norm_sub_norm_le ((1 + Complex.I) * alpha239) (alpha239 - μ)
    rw [show (1 + Complex.I) * alpha239 - (alpha239 - μ) = μ + Complex.I * alpha239 by ring,
      norm_mul, norm_alpha239, mul_one, norm_sub_rev] at htri
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I)]
  have hprod3 : (3 : ℝ) ≤
      ‖μ + alpha239‖ * ‖μ - Complex.I * alpha239‖ * ‖μ + Complex.I * alpha239‖ := by
    linarith [mul_le_mul (mul_le_mul hf1 hf2 (by norm_num) (by positivity)) hf3 (by norm_num)
      (by positivity)]
  have heps_bound : ε ≤ 80 / ‖(w : ℂ)‖ ^ 4 := by
    rw [hfac4] at hμ4; have h3e : 3 * ε ≤ 240 / ‖(w : ℂ)‖ ^ 4 := by
      nlinarith [norm_nonneg (μ - alpha239)]
    rw [div_eq_mul_inv] at h3e ⊢; linarith
  refine ⟨v * w, star w, by rw [gaussianInt_toComplex_star, Complex.norm_conj], ?_⟩
  have hq0_ne : ((star w : GaussianInt) : ℂ) ≠ 0 := by
    rw [gaussianInt_toComplex_star, ne_eq, map_eq_zero]
    intro h0; rw [h0, norm_zero] at hw; linarith
  have hdiff : ((v * w : GaussianInt) : ℂ) - alpha239 * ((star w : GaussianInt) : ℂ) =
      (μ - alpha239) * ((star w : GaussianInt) : ℂ) := by
    rw [map_mul]; dsimp [μ, lam]; field_simp [hq0_ne]
  rw [hdiff, norm_mul, gaussianInt_toComplex_star, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right heps_bound (norm_nonneg _)).trans_eq
    (by field_simp [show ‖(w : ℂ)‖ ≠ 0 by linarith])

private lemma large_w_key_ineq : ∀ n : ℕ, 3 ≤ n →
    (161 : ℝ) * 3880 ^ (n + 2) * (2 * (n : ℝ) + 1) ^ 3 < 236 ^ 3 * 58 ^ (3 * n) := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (9 / 7 : ℝ) ^ 3 * (2 * (k : ℝ) + 1) ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity)
        (by have hkR : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); push_cast; linarith) 3
    have h2 : (161 : ℝ) * 3880 ^ (k + 1 + 2) * (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 3 ≤
        (3880 * (9 / 7 : ℝ) ^ 3) * ((161 : ℝ) * 3880 ^ (k + 2) * (2 * (k : ℝ) + 1) ^ 3) := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
      nlinarith [show (0 : ℝ) ≤ 161 * 3880 ^ (k + 2) * 3880 by positivity]
    have h3 : (3880 * (9 / 7 : ℝ) ^ 3) * (236 ^ 3 * 58 ^ (3 * k)) <
        236 ^ 3 * 58 ^ (3 * (k + 1)) := by
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, pow_add]
      nlinarith [show (0 : ℝ) < 236 ^ 3 * 58 ^ (3 * k) by positivity]
    linarith [mul_lt_mul_of_pos_left ih (by positivity : (0 : ℝ) < 3880 * (9 / 7 : ℝ) ^ 3)]

private lemma no_large_ljunggren {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    13 * y < 332000 ^ 2 := by
  by_contra hge; push Not at hge
  obtain ⟨w, hw_norm, hw4⟩ := gaussianInt_factor_of_ljunggren h
  have hw_ge : (332000 : ℝ) ≤ ‖(w : ℂ)‖ := by
    have : (332000 : ℝ) ^ 2 ≤ ‖(w : ℂ)‖ ^ 2 := by
      rw [gaussianInt_norm_toComplex, hw_norm]; exact_mod_cast hge
    nlinarith [norm_nonneg (w : ℂ)]
  obtain ⟨p₀, q₀, hq₀_norm, happrox⟩ := exists_approx_of_w_large hw_ge hw4
  have hex : ∃ k : ℕ, ‖(w : ℂ)‖ ^ 3 < (161 : ℝ) * 3880 ^ (k + 2) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (‖(w : ℂ)‖ ^ 3); refine ⟨k, hk.trans_le ?_⟩
    have h2k : (k : ℝ) ≤ (3880 : ℝ) ^ k :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (k : ℝ) ≤ 2 ^ k).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3880) (show k ≤ k + 2 by omega)
    nlinarith
  classical
  set n : ℕ := Nat.find hex
  have hn_lt : ‖(w : ℂ)‖ ^ 3 < (161 : ℝ) * 3880 ^ (n + 2) := Nat.find_spec hex
  have hn_ge3 : 3 ≤ n := by
    by_contra hlt
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3880) (show n + 2 ≤ 4 by omega))
      (by norm_num : (0 : ℝ) ≤ 161)
    have hw3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 332000) hw_ge 3
    linarith [show (161 : ℝ) * 3880 ^ 4 < 332000 ^ 3 by norm_num]
  have hn_low : (161 : ℝ) * 3880 ^ (n + 1) ≤ ‖(w : ℂ)‖ ^ 3 := by
    have hprev := Nat.find_min hex (show n - 1 < n by omega)
    rw [show n - 1 + 2 = n + 1 by omega] at hprev; exact le_of_not_gt hprev
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := pade_gaussianInt_exists n
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := pade_gaussianInt_exists (n + 1)
  have hdet_ne : ((A₂ : ℂ) * (B₁ : ℂ) - (A₁ : ℂ) * (B₂ : ℂ)) ≠ 0 := by
    have h239_ne : (239 : ℂ) - Complex.I ≠ 0 := complex_ne_of_re (by simp)
    have hwron := pade_diag_wronskian_eval_ne_zero n (z := z239)
      (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) h239_ne)
    set s₁ : ℂ := (4 : ℂ) ^ n * (239 - Complex.I) ^ n
    set s₂ : ℂ := (4 : ℂ) ^ (n + 1) * (239 - Complex.I) ^ (n + 1)
    rw [show (A₂ : ℂ) * (B₁ : ℂ) - (A₁ : ℂ) * (B₂ : ℂ) = s₂ * s₁ *
        (Polynomial.eval z239 ((padeNum (n + 1) (n + 1) (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) *
          Polynomial.eval z239 ((padeDen n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) -
        Polynomial.eval z239 ((padeNum n n (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) *
          Polynomial.eval z239 ((padeDen (n + 1) (n + 1) (1 / 4 : ℚ)).map (algebraMap ℚ ℂ))) by
      rw [hA₁, hB₁, hA₂, hB₂]; dsimp [s₁, s₂]; ring]
    exact mul_ne_zero (mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h239_ne))
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ h239_ne))) hwron
  have hq₀_ne : (q₀ : ℂ) ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq₀_norm; linarith
  have hex_m : ∃ m : ℕ, (m = n ∨ m = n + 1) ∧ ∃ A B : GaussianInt,
      (A : ℂ) = (4 : ℂ) ^ m * (239 - Complex.I) ^ m *
        Polynomial.eval z239 ((padeNum m m (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) ∧
      (B : ℂ) = (4 : ℂ) ^ m * (239 - Complex.I) ^ m *
        Polynomial.eval z239 ((padeDen m m (1 / 4 : ℚ)).map (algebraMap ℚ ℂ)) ∧
      A * q₀ - B * p₀ ≠ 0 := by
    by_cases h1 : A₁ * q₀ - B₁ * p₀ ≠ 0
    · exact ⟨n, Or.inl rfl, A₁, B₁, hA₁, hB₁, h1⟩
    · by_cases h2 : A₂ * q₀ - B₂ * p₀ ≠ 0
      · exact ⟨n + 1, Or.inr rfl, A₂, B₂, hA₂, hB₂, h2⟩
      · exfalso; push Not at h1 h2
        have h1C : (A₁ : ℂ) * (q₀ : ℂ) = (B₁ : ℂ) * (p₀ : ℂ) := sub_eq_zero.mp (by
          simpa [map_sub, map_mul] using congrArg GaussianInt.toComplex h1)
        have h2C : (A₂ : ℂ) * (q₀ : ℂ) = (B₂ : ℂ) * (p₀ : ℂ) := sub_eq_zero.mp (by
          simpa [map_sub, map_mul] using congrArg GaussianInt.toComplex h2)
        exact mul_ne_zero hdet_ne hq₀_ne (by linear_combination (B₁ : ℂ) * h2C - (B₂ : ℂ) * h1C)
  rcases hex_m with ⟨m, hm_cases, A, B, hA, hB, hΔ_ne⟩
  set Δ : GaussianInt := A * q₀ - B * p₀
  have hΔ_ge1 : (1 : ℝ) ≤ ‖(Δ : ℂ)‖ := by
    have : (1 : ℝ) ≤ ‖(Δ : ℂ)‖ ^ 2 := by
      rw [gaussianInt_norm_toComplex]; exact_mod_cast GaussianInt.norm_pos.mpr hΔ_ne
    nlinarith [norm_nonneg (Δ : ℂ)]
  have hΔ_split : (Δ : ℂ) =
      ((A : ℂ) - alpha239 * (B : ℂ)) * (q₀ : ℂ) + (B : ℂ) * (alpha239 * (q₀ : ℂ) - (p₀ : ℂ)) := by
    dsimp [Δ]; simp only [map_sub, map_mul]; ring
  have hterm1 : ‖((A : ℂ) - alpha239 * (B : ℂ)) * (q₀ : ℂ)‖ < 1 / 2 := by
    rw [norm_mul, hq₀_norm]
    have hmono : ((2 * (m : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ m ≤
        ((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n := by
      rcases hm_cases with rfl | rfl
      · exact le_rfl
      · rw [pow_succ]; push_cast
        nlinarith [show (0 : ℝ) ≤ (1 / 58 : ℝ) ^ n by positivity, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine (mul_le_mul_of_nonneg_right ((norm_A_sub_alpha_mul_B_le m hA hB).trans hmono)
      (norm_nonneg _)).trans_lt ?_
    have hkey := large_w_key_ineq n hn_ge3
    have hcube :
        (((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n * ‖(w : ℂ)‖) ^ 3 < (1 / 2 : ℝ) ^ 3 := by
      have h1 : (((2 * (n : ℝ) + 1) / 472) * (1 / 58 : ℝ) ^ n * ‖(w : ℂ)‖) ^ 3 =
          ((2 * (n : ℝ) + 1) ^ 3 * ‖(w : ℂ)‖ ^ 3) / (472 ^ 3 * 58 ^ (3 * n)) := by
        rw [mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm n 3]
        have h58 : (58 : ℝ) ^ (3 * n) ≠ 0 := by positivity
        field_simp [h58]; rw [← mul_pow]; norm_num
      rw [h1, div_lt_iff₀ (by positivity)]
      have hmul_w := mul_lt_mul_of_pos_left hn_lt (by positivity : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 3)
      rw [show (1 / 2 : ℝ) ^ 3 * (472 ^ 3 * (58 : ℝ) ^ (3 * n)) = 236 ^ 3 * 58 ^ (3 * n) by ring]
      linarith
    by_contra hge12; push Not at hge12
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hge12 3]
  have hterm2 : ‖(B : ℂ) * (alpha239 * (q₀ : ℂ) - (p₀ : ℂ))‖ < 1 / 2 := by
    rw [norm_mul, norm_sub_rev]
    have hB_le : ‖(B : ℂ)‖ ≤ (3880 : ℝ) ^ (n + 1) := (norm_B_le m hB).trans
      (pow_le_pow_right₀ (by norm_num) (by rcases hm_cases with rfl | rfl <;> omega))
    refine (mul_le_mul hB_le happrox (norm_nonneg _) (by positivity)).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith [show (0 : ℝ) < (3880 : ℝ) ^ (n + 1) by positivity]
  have hΔ_lt1 : ‖(Δ : ℂ)‖ < 1 := by rw [hΔ_split]; exact (norm_add_le _ _).trans_lt (by linarith)
  linarith

private def pellPair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => let p := pellPair k; (3 * p.1 + 4 * p.2, 2 * p.1 + 3 * p.2)
private lemma pellPair_snd_pos : ∀ k : ℕ, 1 ≤ (pellPair k).2
  | 0 => le_rfl
  | k + 1 => by have := pellPair_snd_pos k; dsimp [pellPair]; omega
private lemma pellPair_snd_mono : Monotone fun k : ℕ ↦ (pellPair k).2 :=
  monotone_nat_of_le_succ fun k ↦ by have := pellPair_snd_pos k; dsimp [pellPair]; omega
private lemma pellPair_of_sq_add_one_eq_two_mul_sq :
    ∀ z x : ℕ, x ^ 2 + 1 = 2 * z ^ 2 → ∃ k : ℕ, (x, z) = pellPair k := by
  intro z; induction z using Nat.strongRecOn with
  | ind z ih =>
    intro x h
    have hz1 : 1 ≤ z := by
      by_contra hz0; have hz : z = 0 := (by omega); subst hz; norm_num at h
    rcases eq_or_lt_of_le hz1 with rfl | hz_gt
    · exact ⟨0, by simp [pellPair, show x = 1 by nlinarith]⟩
    · have hz_ge3 : 3 ≤ z := by
        by_contra hlt; have hz : z = 2 := (by omega); subst hz
        have : x ≤ 2 ∧ 3 ≤ x := ⟨by nlinarith, by nlinarith⟩; omega
      have : z < x ∧ 4 * z < 3 * x ∧ 2 * x < 3 * z := ⟨by nlinarith, by nlinarith, by nlinarith⟩
      let x' : ℕ := 3 * x - 4 * z; let z' : ℕ := 3 * z - 2 * x
      have hrec : x' ^ 2 + 1 = 2 * z' ^ 2 := by
        have hZ : (x : ℤ) ^ 2 + 1 = 2 * (z : ℤ) ^ 2 := by exact_mod_cast h
        have hgoalZ : (x' : ℤ) ^ 2 + 1 = 2 * (z' : ℤ) ^ 2 := by
          rw [show (x' : ℤ) = 3 * (x : ℤ) - 4 * (z : ℤ) by dsimp [x']; omega,
            show (z' : ℤ) = 3 * (z : ℤ) - 2 * (x : ℤ) by dsimp [z']; omega]
          linear_combination hZ
        exact_mod_cast hgoalZ
      obtain ⟨k, hk⟩ := ih z' (by omega) x' hrec
      refine ⟨k + 1, ?_⟩; dsimp [pellPair]; rw [← hk]; ext <;> dsimp <;> omega
private def pellSqrtFloor : ℕ → ℕ
  | 1 => 2 | 2 => 5 | 4 => 31 | 5 => 75 | 6 => 182 | 7 => 441 | 8 => 1066 | 9 => 2573
  | 10 => 6214 | 11 => 15001 | 12 => 36217 | 13 => 87437 | 14 => 211093 | 15 => 509624
  | 16 => 1230343 | 17 => 2970311 | 18 => 7170966 | 19 => 17312244 | 20 => 41795454
  | 21 => 100903153 | 22 => 243601760 | 23 => 588106675 | 24 => 1419815110 | 25 => 3427736897
  | 26 => 8275288905 | _ => 0
private lemma pellPair_27_gt : 8478923077 ^ 2 < (pellPair 27).2 := by decide
private lemma pellPair_small_cert :
    ∀ k < 27, k = 0 ∨ k = 3 ∨
      (pellSqrtFloor k ^ 2 < (pellPair k).2 ∧ (pellPair k).2 < (pellSqrtFloor k + 1) ^ 2) := by
  decide

/-- **Ljunggren's quartic Pell theorem (1942)**: the only solutions in natural numbers to
`x ^ 2 + 1 = 2 * y ^ 4` are `(x, y) = (1, 1)` and `(x, y) = (239, 13)`. -/
theorem ljunggren_sq_add_one_eq_two_mul_pow_four {x y : ℕ} (h : x ^ 2 + 1 = 2 * y ^ 4) :
    (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13) := by
  have hy_small : 13 * y < 332000 ^ 2 := no_large_ljunggren h
  have hy_lt : y < 8478923077 := by omega
  obtain ⟨k, hk⟩ := pellPair_of_sq_add_one_eq_two_mul_sq (y ^ 2) x
    (by linarith [show y ^ 4 = (y ^ 2) ^ 2 by ring])
  have hk_snd : (pellPair k).2 = y ^ 2 := (congrArg Prod.snd hk).symm
  have hk_fst : (pellPair k).1 = x := (congrArg Prod.fst hk).symm
  have hk_lt : k < 27 := by
    by_contra hge; push Not at hge
    have h1 : (pellPair 27).2 ≤ (pellPair k).2 := pellPair_snd_mono hge
    have h2 := Nat.pow_lt_pow_left hy_lt (show 2 ≠ 0 by norm_num)
    have h3 := pellPair_27_gt; omega
  rcases pellPair_small_cert k hk_lt with rfl | rfl | ⟨hs1, hs2⟩
  · left; exact ⟨by rw [← hk_fst]; rfl, by nlinarith [show y ^ 2 = 1 by rw [← hk_snd]; rfl]⟩
  · right; exact ⟨by rw [← hk_fst]; rfl, by nlinarith [show y ^ 2 = 169 by rw [← hk_snd]; rfl]⟩
  · exfalso; rw [hk_snd] at hs1 hs2
    have : pellSqrtFloor k < y ∧ y < pellSqrtFloor k + 1 := ⟨by nlinarith, by nlinarith⟩; omega

/-- Biconditional classification of all natural number solutions to Ljunggren's quartic Pell
equation `x ^ 2 + 1 = 2 * y ^ 4`. -/
theorem ljunggren_sq_add_one_eq_two_mul_pow_four_iff {x y : ℕ} :
    x ^ 2 + 1 = 2 * y ^ 4 ↔ (x = 1 ∧ y = 1) ∨ (x = 239 ∧ y = 13) := by
  refine ⟨ljunggren_sq_add_one_eq_two_mul_pow_four, ?_⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end Nat

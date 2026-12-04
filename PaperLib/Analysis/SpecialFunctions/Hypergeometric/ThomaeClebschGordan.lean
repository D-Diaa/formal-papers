/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Thomae's Terminating `₃F₂(1)` Transformation, Confluent Overlaps, and Integer Racah Sum

This module develops Thomae's terminating `₃F₂(1)` transformation over arbitrary characteristic-zero
fields, terminating Kummer confluent polynomials `P_{m, b}(X) = ₁F₁(-m; b; X)` together with their
bridges to `Complex.kummerM` and `Polynomial.genLaguerre` and their Laplace / double-confluent
`₃F₂(1)` overlap integrals on `(0, ∞)`, and the integer-extended Racah sum together with its Pascal
recurrence, WZ coupled-spin three-term recurrence, and terminating `₃F₂(1)` evaluation:

1. **Thomae's terminating `₃F₂(1)` transformation** (`terminatingGeneralized_thomae_one`,
   `generalized_thomae_one`) and **terminating Kummer polynomials** (`terminatingKummerPoly`,
   `eval_terminatingKummerPoly`, `kummerM_neg_natCast_eq_eval_terminatingKummerPoly`,
   `genLaguerre_eq_smul_terminatingKummerPoly`).
2. **Laplace and double-confluent `₃F₂(1)` overlap integrals**
   (`integral_rpow_exp_mul_terminatingKummerPoly`,
   `integral_rpow_exp_mul_terminatingKummerPoly_self`,
   `integral_rpow_exp_mul_terminatingKummerPoly_mul`).
3. **Integer-extended Racah sum** (`invFactInt`, `racahSum`, `racahSum_symm_BC_DE`,
   `racahSum_eq_zero_of_invalid`, `racahSum_pascal`, `racahSum_cStep_threeTerm`,
   `racahSum_eq_terminatingGeneralized`, `racahSum_witness`).

## Main declarations

* `Hypergeometric.terminatingGeneralized_thomae_one`, `Hypergeometric.generalized_thomae_one`.
* `Hypergeometric.terminatingKummerPoly`, `Hypergeometric.eval_terminatingKummerPoly`,
  `Hypergeometric.kummerM_neg_natCast_eq_eval_terminatingKummerPoly`,
  `Hypergeometric.genLaguerre_eq_smul_terminatingKummerPoly`.
* `Hypergeometric.integral_rpow_exp_mul_terminatingKummerPoly`,
  `Hypergeometric.integral_rpow_exp_mul_terminatingKummerPoly_self`,
  `Hypergeometric.integral_rpow_exp_mul_terminatingKummerPoly_mul`.
* `Hypergeometric.invFactInt`, `Hypergeometric.racahSum`, `Hypergeometric.racahSum_symm_BC_DE`,
  `Hypergeometric.racahSum_eq_zero_of_invalid`, `Hypergeometric.racahSum_pascal`,
  `Hypergeometric.racahSum_cStep_threeTerm`, `Hypergeometric.racahSum_eq_terminatingGeneralized`,
  `Hypergeometric.racahSum_witness`.
-/

@[expose] public section
noncomputable section

namespace Hypergeometric

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ### 1. Thomae's Terminating `₃F₂(1)` Transformation and Terminating Kummer Polynomials -/

section ThomaeAndKummer

private lemma ascPochhammer_eval_eq_neg_one_pow_mul_local {R : Type*} [CommRing R]
    {k n : ℕ} (hkn : k ≤ n) (u : R) :
    (ascPochhammer R n).eval u =
      (-1 : R) ^ k *
        ((ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u) := by
  have h1 := ascPochhammer_eval_one_sub_sub_nat k (u + ((n - k : ℕ) : R))
  rw [show 1 - (u + ((n - k : ℕ) : R)) - (k : R) = 1 - u - n by
    rw [Nat.cast_sub hkn]; ring] at h1
  have h2 : (ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
    rw [h1, mul_comm _ ((ascPochhammer R (n - k)).eval u), ← mul_assoc,
      mul_comm _ ((-1 : R) ^ k), mul_assoc, ← ascPochhammer_eval_add (n - k) k u,
      Nat.sub_add_cancel hkn]
  rw [h2, ← mul_assoc, ← mul_pow]
  norm_num

private lemma neg_one_pow_mul_self_local {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
  rw [← mul_pow]; norm_num

private lemma ascPochhammer_eval_neg_natCast_eq_local {K : Type*} [Field K] [CharZero K]
    (N k : ℕ) :
    (ascPochhammer K k).eval (-(N : K)) =
      (-1 : K) ^ k * (N.choose k : K) * (k ! : K) := by
  have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  exact (div_eq_iff hfk).mp (ascPochhammer_eval_neg_natCast_div_factorial N k)

private lemma terminatingGeneralized_chuVandermonde {K : Type*} [Field K] [CharZero K]
    (m : ℕ) (b c : K) (hc : (ascPochhammer K m).eval c ≠ 0) :
    terminatingGeneralized m ![-(m : K), b] ![c] 1 =
      (ascPochhammer K m).eval (c - b) / (ascPochhammer K m).eval c := by
  rw [eq_div_iff hc, terminatingGeneralized_def, sum_mul]
  have hterm : ∀ k ∈ range (m + 1),
      generalizedCoeff ![-(m : K), b] ![c] 1 k * (ascPochhammer K m).eval c =
        (m.choose k : K) * (-1 : K) ^ k * (ascPochhammer K k).eval (c - (c - b)) *
          (ascPochhammer K (m - k)).eval (c + k) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hck : (ascPochhammer K k).eval c ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkm hc
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hsplit : (ascPochhammer K m).eval c =
        (ascPochhammer K k).eval c * (ascPochhammer K (m - k)).eval (c + k) := by
      conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add]
    rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, sub_sub_cancel]
    rw [ascPochhammer_eval_neg_natCast_eq_local, hsplit]
    field_simp [hfk, hck]
  rw [sum_congr rfl hterm, sum_choose_neg_one_pow_ascPochhammer (c - b) c m]

/-- **Thomae's terminating `₃F₂(1)` transformation** over any characteristic-zero field `K`:
`₃F₂(-N, s, s'; t', 1 - N - t; 1) = ((t + s)_N / (t)_N) * ₃F₂(-N, s, t' - s'; t', t + s; 1)`. -/
theorem terminatingGeneralized_thomae_one {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (s s' t t' : K)
    (ht : (ascPochhammer K N).eval t ≠ 0)
    (ht' : (ascPochhammer K N).eval t' ≠ 0)
    (hts : (ascPochhammer K N).eval (t + s) ≠ 0) :
    terminatingGeneralized N ![-(N : K), s, s'] ![t', 1 - (N : K) - t] 1 =
      ((ascPochhammer K N).eval (t + s) / (ascPochhammer K N).eval t) *
        terminatingGeneralized N ![-(N : K), s, t' - s'] ![t', t + s] 1 := by
  rw [div_mul_eq_mul_div, eq_div_iff ht, mul_comm _ ((ascPochhammer K N).eval t),
    terminatingGeneralized_def, terminatingGeneralized_def, mul_sum]
  have hlhs : ∀ k ∈ range (N + 1),
      (ascPochhammer K N).eval t *
          generalizedCoeff ![-(N : K), s, s'] ![t', 1 - (N : K) - t] 1 k =
        ∑ j ∈ range (k + 1),
          ((N.choose j : K) * (-1 : K) ^ j * (ascPochhammer K j).eval s *
              (ascPochhammer K j).eval (t' - s') / (ascPochhammer K j).eval t') *
            (((N - j).choose (k - j) : K) * (ascPochhammer K (k - j)).eval (s + j) *
              (ascPochhammer K (N - k)).eval t) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have htk := ascPochhammer_eval_eq_neg_one_pow_mul_local hkN t
    have h1t : 1 - (N : K) - t = 1 - t - (N : K) := by ring
    have hden2 : (ascPochhammer K k).eval (1 - t - (N : K)) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul (htk ▸ ht))
    have ht'k : (ascPochhammer K k).eval t' ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkN ht'
    have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hstep1 : (ascPochhammer K N).eval t *
        generalizedCoeff ![-(N : K), s, s'] ![t', 1 - (N : K) - t] 1 k =
        (N.choose k : K) * (ascPochhammer K k).eval s * (ascPochhammer K k).eval s' *
          (ascPochhammer K (N - k)).eval t / (ascPochhammer K k).eval t' := by
      rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, one_pow, mul_one, h1t]
      rw [ascPochhammer_eval_neg_natCast_eq_local, htk]
      have hneg := neg_one_pow_mul_self_local (R := K) k
      field_simp [hfk, ht'k, hden2]
      linear_combination
        (N.choose k : K) * (ascPochhammer K k).eval s * (ascPochhammer K k).eval s' *
          (ascPochhammer K (N - k)).eval t * hneg
    rw [hstep1, ← sum_choose_neg_one_pow_ascPochhammer s' t' k, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have ht'j : (ascPochhammer K j).eval t' ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjk ht'k
    have ht'sh : (ascPochhammer K (k - j)).eval (t' + j) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hjk ht'k
    have ht'split : (ascPochhammer K k).eval t' =
        (ascPochhammer K j).eval t' * (ascPochhammer K (k - j)).eval (t' + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
    have hssplit : (ascPochhammer K k).eval s =
        (ascPochhammer K j).eval s * (ascPochhammer K (k - j)).eval (s + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
    have hcomb : (N.choose k : K) * (k.choose j : K) =
        (N.choose j : K) * ((N - j).choose (k - j) : K) := by
      simpa only [Nat.cast_mul] using
        congrArg (Nat.cast : ℕ → K) (Nat.choose_mul (n := N) (k := k) (s := j) hjk)
    rw [ht'split, hssplit]
    field_simp [ht'j, ht'sh]
    linear_combination
      ((ascPochhammer K j).eval s * (ascPochhammer K (k - j)).eval (s + j) *
        (ascPochhammer K j).eval (t' - s') * (ascPochhammer K (N - k)).eval t) * hcomb
  rw [sum_congr rfl hlhs]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  rw [mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [sum_Ico_eq_sum_range, show N + 1 - j = (N - j) + 1 by omega, ← mul_sum]
  have hinner : ∑ i ∈ range (N - j + 1),
      ((N - j).choose (j + i - j) : K) * (ascPochhammer K (j + i - j)).eval (s + j) *
        (ascPochhammer K (N - (j + i))).eval t =
      (ascPochhammer K (N - j)).eval (t + s + j) := by
    have hcongr : ∑ i ∈ range (N - j + 1),
        ((N - j).choose (j + i - j) : K) * (ascPochhammer K (j + i - j)).eval (s + j) *
          (ascPochhammer K (N - (j + i))).eval t =
        ∑ i ∈ range (N - j + 1),
          ((N - j).choose i : K) * (ascPochhammer K i).eval (s + j) *
            (ascPochhammer K (N - j - i)).eval t := by
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_cancel_left, show N - (j + i) = N - j - i by omega]
    rw [hcongr, ← ascPochhammer_eval_add_eq_sum (s + j) t (N - j),
      show s + j + t = t + s + j by ring]
  rw [hinner]
  have hts_split : (ascPochhammer K N).eval (t + s) =
      (ascPochhammer K j).eval (t + s) * (ascPochhammer K (N - j)).eval (t + s + j) := by
    conv_lhs => rw [← Nat.add_sub_of_le hjN, ascPochhammer_eval_add]
  have htsj : (ascPochhammer K j).eval (t + s) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjN hts
  have ht'j : (ascPochhammer K j).eval t' ≠ 0 := ascPochhammer_eval_ne_zero_of_le hjN ht'
  have hfj : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  rw [ascPochhammer_eval_neg_natCast_eq_local, hts_split]
  field_simp [hfj, ht'j, htsj]

/-- Series form of `terminatingGeneralized_thomae_one` for `Hypergeometric.generalized` with upper
parameter ordering `![s, s', -(N : K)]`. -/
theorem generalized_thomae_one {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    (N : ℕ) (s s' t t' : K)
    (ht : (ascPochhammer K N).eval t ≠ 0)
    (ht' : (ascPochhammer K N).eval t' ≠ 0)
    (hts : (ascPochhammer K N).eval (t + s) ≠ 0) :
    generalized ![s, s', -(N : K)] ![t', 1 - (N : K) - t] 1 =
      ((ascPochhammer K N).eval (t + s) / (ascPochhammer K N).eval t) *
        generalized ![s, t' - s', -(N : K)] ![t', t + s] 1 := by
  rw [← terminatingGeneralized_eq_generalized (m := N) (i₀ := 2) _ _ rfl,
    ← terminatingGeneralized_eq_generalized (m := N) (i₀ := 2) _ _ rfl]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  have hperm1 : (![-(N : K), s, s'] : Fin 3 → K) ∘ σ = ![s, s', -(N : K)] := by
    ext i; fin_cases i <;> rfl
  have hperm2 : (![-(N : K), s, t' - s'] : Fin 3 → K) ∘ σ = ![s, t' - s', -(N : K)] := by
    ext i; fin_cases i <;> rfl
  rw [← hperm1, ← hperm2, terminatingGeneralized_comp_perm_upper,
    terminatingGeneralized_comp_perm_upper]
  exact terminatingGeneralized_thomae_one N s s' t t' ht ht' hts

/-- The terminating Kummer confluent hypergeometric polynomial
`P_{m, b}(X) = ∑_{k=0}^m ((-m)_k / (k! (b)_k)) X^k ∈ K[X]`. -/
def terminatingKummerPoly {K : Type*} [Field K] (m : ℕ) (b : K) : K[X] :=
  ∑ k ∈ range (m + 1), C (generalizedCoeff ![-(m : K)] ![b] 1 k) * X ^ k

/-- Definitional expansion of `Hypergeometric.terminatingKummerPoly`. -/
theorem terminatingKummerPoly_def {K : Type*} [Field K] (m : ℕ) (b : K) :
    terminatingKummerPoly m b =
      ∑ k ∈ range (m + 1), C (generalizedCoeff ![-(m : K)] ![b] 1 k) * X ^ k :=
  rfl

/-- Evaluating `terminatingKummerPoly m b` at `x` equals `terminatingGeneralized m ![-m] ![b] x`. -/
@[simp]
theorem eval_terminatingKummerPoly {K : Type*} [Field K] (m : ℕ) (b x : K) :
    (terminatingKummerPoly m b).eval x = terminatingGeneralized m ![-(m : K)] ![b] x := by
  rw [terminatingKummerPoly_def, terminatingGeneralized_def, eval_finsetSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, generalizedCoeff_def, generalizedCoeff_def,
    Fin.prod_univ_one, Fin.prod_univ_one, one_pow, mul_one, div_mul_eq_mul_div]

/-- Over `ℂ`, `Complex.kummerM (-(m : ℂ)) b z` equals `(terminatingKummerPoly m b).eval z`. -/
theorem kummerM_neg_natCast_eq_eval_terminatingKummerPoly (m : ℕ) (b z : ℂ) :
    Complex.kummerM (-(m : ℂ)) b z = (terminatingKummerPoly m b).eval z := by
  rw [Complex.kummerM_def, eval_terminatingKummerPoly, terminatingGeneralized_def]
  rw [tsum_eq_sum (s := range (m + 1))]
  · refine sum_congr rfl fun k _ ↦ ?_
    rw [generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero]
    ring
  · intro k hk
    have hmk : m < k := Nat.lt_of_not_ge fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [ascPochhammer_eval_neg_natCast_of_lt hmk]

/-- Polynomial identity relating `Polynomial.genLaguerre K α m` and
`Hypergeometric.terminatingKummerPoly m (α + 1)` when `(α + 1)_m ≠ 0`. -/
theorem genLaguerre_eq_smul_terminatingKummerPoly {K : Type*} [Field K] [CharZero K]
    (α : K) (m : ℕ) (hα : (ascPochhammer K m).eval (α + 1) ≠ 0) :
    Polynomial.genLaguerre K α m =
      C ((ascPochhammer K m).eval (α + 1) / (m ! : K)) * terminatingKummerPoly m (α + 1) := by
  rw [Polynomial.genLaguerre_def, terminatingKummerPoly_def, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [← mul_assoc, ← C_mul]
  congr 1
  rw [generalizedCoeff_def, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, one_pow, mul_one]
  have hαk : (ascPochhammer K k).eval (α + 1) ≠ 0 := ascPochhammer_eval_ne_zero_of_le hkm hα
  have hfk : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfm : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfnk : ((m - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  have hsplit : (ascPochhammer K m).eval (α + 1) =
      (ascPochhammer K k).eval (α + 1) * (ascPochhammer K (m - k)).eval (α + 1 + k) := by
    conv_lhs => rw [← Nat.add_sub_of_le hkm, ascPochhammer_eval_add]
  have hchoose : (m.choose k : K) * (k ! : K) * ((m - k)! : K) = (m ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hrchoose : ((m - k)! : K) * Ring.choose (α + m) (m - k) =
      (ascPochhammer K (m - k)).eval (α + 1 + k) := by
    have h1 : ((m - k)! : K) * Ring.multichoose (α + 1 + (k : K)) (m - k) =
        (ascPochhammer ℕ (m - k)).smeval (α + 1 + (k : K)) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (α + 1 + (k : K)) (m - k)
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show α + 1 + (k : K) + ((m - k : ℕ) : K) - 1 = α + m by rw [Nat.cast_sub hkm]; ring] at h1
    exact h1
  have hchk : (m.choose k : K) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (hchoose.symm ▸ hfm))
  rw [ascPochhammer_eval_neg_natCast_eq_local, hsplit, ← hrchoose, ← hchoose]
  field_simp [hαk, hfk, hfm, hfnk, hchk]

end ThomaeAndKummer

/-! ### 2. Laplace and Double-Confluent `₃F₂(1)` Overlap Integrals -/

section LaplaceOverlap

private lemma real_gamma_add_nat_eq_mul_ascPochhammer {w : ℝ} (hw : 0 < w) (k : ℕ) :
    Real.Gamma (w + k) = Real.Gamma w * (ascPochhammer ℝ k).eval w := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : w + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hwk, ih, ascPochhammer_succ_eval]
    ring

/-- **Laplace integral of `terminatingKummerPoly`** on `(0, ∞)` for `μ > 0` and `ν > -1`:
`∫_{x > 0} x^ν e^{-μ x} P_{m, b}(κ x) dx = (Γ(ν + 1) / μ^{ν + 1}) ₂F₁(-m, ν + 1; b; κ / μ)`. -/
theorem integral_rpow_exp_mul_terminatingKummerPoly {μ ν : ℝ} (hμ : 0 < μ) (hν : -1 < ν)
    (m : ℕ) (b κ : ℝ) :
    ∫ x in Set.Ioi (0 : ℝ),
        x ^ ν * Real.exp (-(μ * x)) * (terminatingKummerPoly m b).eval (κ * x) =
      (Real.Gamma (ν + 1) / μ ^ (ν + 1)) *
        terminatingGeneralized m ![-(m : ℝ), ν + 1] ![b] (κ / μ) := by
  have hν1 : 0 < ν + 1 := by linarith
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ x ^ ν * Real.exp (-(μ * x)) * (terminatingKummerPoly m b).eval (κ * x))
      (fun x : ℝ ↦ ∑ k ∈ range (m + 1),
        (generalizedCoeff ![-(m : ℝ)] ![b] 1 k * κ ^ k) *
          (x ^ (ν + 1 + (k : ℝ) - 1) * Real.exp (-(μ * x)))) (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [terminatingKummerPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, show ν + 1 + (k : ℝ) - 1 = ν + k by ring,
      Real.rpow_add hx, Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finsetSum (range (m + 1)) fun k _ ↦
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) hμ).const_mul _]
  rw [terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hμ,
    real_gamma_add_nat_eq_mul_ascPochhammer hν1 k, one_div, Real.inv_rpow hμ.le,
    Real.rpow_add hμ, Real.rpow_natCast, generalizedCoeff_def, generalizedCoeff_def,
    Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, div_pow]
  have hμk : μ ^ k ≠ 0 := pow_ne_zero k hμ.ne'
  have hμν : μ ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos hμ (ν + 1)).ne'
  field_simp [hμk, hμν]

/-- **Equal-scale Laplace integral of `terminatingKummerPoly`** (`μ = κ > 0`):
`∫_{x > 0} x^ν e^{-κ x} P_{m, b}(κ x) dx = (Γ(ν + 1) / κ^{ν + 1}) * ((b - ν - 1)_m / (b)_m)`. -/
theorem integral_rpow_exp_mul_terminatingKummerPoly_self {κ ν : ℝ} (hκ : 0 < κ) (hν : -1 < ν)
    (m : ℕ) {b : ℝ} (hb : (ascPochhammer ℝ m).eval b ≠ 0) :
    ∫ x in Set.Ioi (0 : ℝ),
        x ^ ν * Real.exp (-(κ * x)) * (terminatingKummerPoly m b).eval (κ * x) =
      (Real.Gamma (ν + 1) / κ ^ (ν + 1)) *
        ((ascPochhammer ℝ m).eval (b - ν - 1) / (ascPochhammer ℝ m).eval b) := by
  rw [integral_rpow_exp_mul_terminatingKummerPoly hκ hν m b κ, div_self hκ.ne',
    terminatingGeneralized_chuVandermonde m (ν + 1) b hb, show b - (ν + 1) = b - ν - 1 by ring]

/-- **Double-confluent `₃F₂(1)` Laplace overlap integral** on `(0, ∞)` for `κ > 0` and `ν > -1`. -/
theorem integral_rpow_exp_mul_terminatingKummerPoly_mul {κ ν : ℝ} (hκ : 0 < κ) (hν : -1 < ν)
    (m₁ m₂ : ℕ) {b₁ b₂ : ℝ}
    (hb₁ : (ascPochhammer ℝ m₁).eval b₁ ≠ 0)
    (hb₂ : (ascPochhammer ℝ m₂).eval b₂ ≠ 0)
    (hsh : (ascPochhammer ℝ m₁).eval (2 + ν - b₂ - m₂) ≠ 0) :
    ∫ x in Set.Ioi (0 : ℝ),
        x ^ ν * Real.exp (-(κ * x)) *
          (terminatingKummerPoly m₁ b₁).eval (κ * x) *
          (terminatingKummerPoly m₂ b₂).eval (κ * x) =
      (Real.Gamma (ν + 1) / κ ^ (ν + 1)) *
        ((ascPochhammer ℝ m₂).eval (b₂ - ν - 1) / (ascPochhammer ℝ m₂).eval b₂) *
        terminatingGeneralized m₁
          ![-(m₁ : ℝ), ν + 1, 2 + ν - b₂] ![b₁, 2 + ν - b₂ - m₂] 1 := by
  have hν1 : 0 < ν + 1 := by linarith
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ x ^ ν * Real.exp (-(κ * x)) *
        (terminatingKummerPoly m₁ b₁).eval (κ * x) *
        (terminatingKummerPoly m₂ b₂).eval (κ * x))
      (fun x : ℝ ↦ ∑ s ∈ range (m₁ + 1),
        (generalizedCoeff ![-(m₁ : ℝ)] ![b₁] 1 s * κ ^ s) *
          (x ^ (ν + (s : ℝ)) * Real.exp (-(κ * x)) *
            (terminatingKummerPoly m₂ b₂).eval (κ * x))) (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [terminatingKummerPoly_def (m := m₁), eval_finsetSum, mul_sum, sum_mul]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow, Real.rpow_add hx, Real.rpow_natCast]
    ring
  have hint_term : ∀ s ∈ range (m₁ + 1), IntegrableOn
      (fun x : ℝ ↦ (generalizedCoeff ![-(m₁ : ℝ)] ![b₁] 1 s * κ ^ s) *
        (x ^ (ν + (s : ℝ)) * Real.exp (-(κ * x)) *
          (terminatingKummerPoly m₂ b₂).eval (κ * x))) (Set.Ioi 0) := by
    intro s _
    have heq : Set.EqOn
        (fun x : ℝ ↦ x ^ (ν + (s : ℝ)) * Real.exp (-(κ * x)) *
          (terminatingKummerPoly m₂ b₂).eval (κ * x))
        (fun x : ℝ ↦ ∑ j ∈ range (m₂ + 1),
          (generalizedCoeff ![-(m₂ : ℝ)] ![b₂] 1 j * κ ^ j) *
            (x ^ (ν + 1 + (s : ℝ) + (j : ℝ) - 1) * Real.exp (-(κ * x)))) (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp only
      rw [terminatingKummerPoly_def, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul, eval_C, eval_pow, eval_X, mul_pow,
        show ν + 1 + (s : ℝ) + (j : ℝ) - 1 = (ν + (s : ℝ)) + j by ring,
        Real.rpow_add hx (ν + s) j, Real.rpow_natCast]
      ring
    have hsum_int : IntegrableOn
        (fun x : ℝ ↦ ∑ j ∈ range (m₂ + 1),
          (generalizedCoeff ![-(m₂ : ℝ)] ![b₂] 1 j * κ ^ j) *
            (x ^ (ν + 1 + (s : ℝ) + (j : ℝ) - 1) * Real.exp (-(κ * x)))) (Set.Ioi 0) :=
      integrable_finsetSum (range (m₂ + 1)) fun j _ ↦
        (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) hκ).const_mul _
    exact (hsum_int.congr_fun heq.symm measurableSet_Ioi).const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finsetSum (range (m₁ + 1)) hint_term, terminatingGeneralized_def, mul_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  have hsm₁ : s ≤ m₁ := Nat.lt_succ_iff.mp (mem_range.mp hs)
  have hνs : -1 < ν + (s : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
  rw [integral_const_mul, integral_rpow_exp_mul_terminatingKummerPoly_self hκ hνs m₂ hb₂]
  set A : ℝ := 2 + ν - b₂ - m₂
  have hAs_ne : (ascPochhammer ℝ s).eval A ≠ 0 := ascPochhammer_eval_ne_zero_of_le hsm₁ hsh
  have hb₁s_ne : (ascPochhammer ℝ s).eval b₁ ≠ 0 := ascPochhammer_eval_ne_zero_of_le hsm₁ hb₁
  have hfs_ne : (s ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hpoch_shift : (ascPochhammer ℝ m₂).eval (b₂ - (ν + (s : ℝ)) - 1) =
      (ascPochhammer ℝ m₂).eval (b₂ - ν - 1) *
        (ascPochhammer ℝ s).eval (2 + ν - b₂) / (ascPochhammer ℝ s).eval A := by
    have hr1 : b₂ - (ν + (s : ℝ)) - 1 = 1 - (A + s) - m₂ := by dsimp [A]; ring
    have hr2 : b₂ - ν - 1 = 1 - A - m₂ := by dsimp [A]; ring
    rw [hr1, hr2, ascPochhammer_eval_one_sub_sub_nat, ascPochhammer_eval_one_sub_sub_nat]
    have hcomm : (ascPochhammer ℝ s).eval A * (ascPochhammer ℝ m₂).eval (A + s) =
        (ascPochhammer ℝ m₂).eval A * (ascPochhammer ℝ s).eval (2 + ν - b₂) := by
      have h1 := ascPochhammer_eval_add s m₂ A
      have h2 := ascPochhammer_eval_add m₂ s A
      rw [Nat.add_comm] at h1
      rw [← h1, h2, show A + (m₂ : ℝ) = 2 + ν - b₂ by dsimp [A]; ring]
    rw [eq_div_iff hAs_ne]
    linear_combination (-1 : ℝ) ^ m₂ * hcomm
  have hgam :
      Real.Gamma (ν + (s : ℝ) + 1) = Real.Gamma (ν + 1) * (ascPochhammer ℝ s).eval (ν + 1) := by
    rw [show ν + (s : ℝ) + 1 = (ν + 1) + s by ring]
    exact real_gamma_add_nat_eq_mul_ascPochhammer hν1 s
  have hpow : κ ^ (ν + (s : ℝ) + 1) = κ ^ (ν + 1) * κ ^ s := by
    rw [show ν + (s : ℝ) + 1 = (ν + 1) + s by ring, Real.rpow_add hκ, Real.rpow_natCast]
  have hκs_ne : κ ^ s ≠ 0 := pow_ne_zero s hκ.ne'
  have hκν_ne : κ ^ (ν + 1) ≠ 0 := (Real.rpow_pos_of_pos hκ (ν + 1)).ne'
  rw [hpoch_shift, hgam, hpow, generalizedCoeff_def, generalizedCoeff_def,
    Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_pow, mul_one]
  field_simp [hAs_ne, hb₁s_ne, hb₂, hfs_ne, hκs_ne, hκν_ne]

end LaplaceOverlap

/-! ### 3. Integer-Extended Racah Sum and `SU(2)` Clebsch–Gordan Theory -/

section ClebschGordan

/-- Integer-extended inverse factorial: `(k!)⁻¹` for `0 ≤ k` and `0` for `k < 0`. -/
def invFactInt (k : ℤ) : ℝ :=
  if 0 ≤ k then ((k.toNat)! : ℝ)⁻¹ else 0

/-- Definitional expansion of `Hypergeometric.invFactInt`. -/
theorem invFactInt_def (k : ℤ) :
    invFactInt k = if 0 ≤ k then ((k.toNat)! : ℝ)⁻¹ else 0 :=
  rfl

private lemma invFactInt_of_neg {k : ℤ} (hk : k < 0) : invFactInt k = 0 := by
  have hk' : ¬ (0 ≤ k) := not_le.mpr hk
  simp [invFactInt_def, hk']

private lemma invFactInt_natCast (n : ℕ) : invFactInt (n : ℤ) = (n ! : ℝ)⁻¹ := by
  simp [invFactInt_def]

/-- Unconditional integer-step identity `(k : ℝ) * invFactInt k = invFactInt (k - 1)` for all
`k : ℤ`. -/
theorem mul_invFactInt (k : ℤ) : (k : ℝ) * invFactInt k = invFactInt (k - 1) := by
  by_cases hk : 1 ≤ k
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    have hsub : ((n : ℤ) + 1) - 1 = (n : ℤ) := by ring
    have htn : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have hpos : 0 ≤ (n : ℤ) + 1 := by omega
    rw [hsub, invFactInt_natCast, invFactInt_def]
    simp only [hpos, ↓reduceIte, htn, Nat.factorial_succ]
    have hfn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hfn, hn1]
  · rcases lt_or_eq_of_le (show k ≤ 0 by omega) with hlt | rfl
    · rw [invFactInt_of_neg hlt, invFactInt_of_neg (by omega), mul_zero]
    · rw [Int.cast_zero, zero_mul, zero_sub, invFactInt_of_neg (by omega)]

/-- Five-parameter integer Racah sum `R(A, B, C, D, E)` over `0 ≤ z ≤ max 0 A`. -/
def racahSum (A B C D E : ℤ) : ℝ :=
  ∑ z ∈ range ((max 0 A).toNat + 1),
    (-1 : ℝ) ^ z * invFactInt z * invFactInt (A - z) * invFactInt (B - z) *
      invFactInt (C - z) * invFactInt (D + z) * invFactInt (E + z)

/-- Definitional expansion of `Hypergeometric.racahSum`. -/
theorem racahSum_def (A B C D E : ℤ) :
    racahSum A B C D E =
      ∑ z ∈ range ((max 0 A).toNat + 1),
        (-1 : ℝ) ^ z * invFactInt z * invFactInt (A - z) * invFactInt (B - z) *
          invFactInt (C - z) * invFactInt (D + z) * invFactInt (E + z) :=
  rfl

private def racahTerm (A B C D E : ℤ) (z : ℕ) : ℝ :=
  (-1 : ℝ) ^ z * invFactInt z * invFactInt (A - z) * invFactInt (B - z) *
    invFactInt (C - z) * invFactInt (D + z) * invFactInt (E + z)

private lemma racahSum_eq_sum_range_of_le (A B C D E : ℤ) {M : ℕ} (hM : A ≤ M) :
    racahSum A B C D E = ∑ z ∈ range (M + 1), racahTerm A B C D E z := by
  rw [racahSum_def]
  have hle : (max 0 A).toNat + 1 ≤ M + 1 := by omega
  refine sum_subset (range_mono hle) fun z hz hnot ↦ ?_
  have hzA : A - (z : ℤ) < 0 := by
    rw [mem_range] at hz hnot
    omega
  simp [invFactInt_of_neg hzA]

/-- Simultaneous `(B, C)` and `(D, E)` swap symmetry of `Hypergeometric.racahSum`. -/
theorem racahSum_symm_BC_DE (A B C D E : ℤ) :
    racahSum A C B E D = racahSum A B C D E := by
  rw [racahSum_def, racahSum_def]
  exact sum_congr rfl fun z _ ↦ by ring

/-- Vanishing of `Hypergeometric.racahSum` whenever any of its nine linear factorial bounds is
negative. -/
theorem racahSum_eq_zero_of_invalid (A B C D E : ℤ)
    (h : A < 0 ∨ B < 0 ∨ C < 0 ∨ A + D < 0 ∨ A + E < 0 ∨ B + D < 0 ∨ C + E < 0 ∨
      C + D < 0 ∨ B + E < 0) :
    racahSum A B C D E = 0 := by
  rw [racahSum_def]
  refine sum_eq_zero fun z hz ↦ ?_
  have hz_le : (z : ℤ) ≤ max 0 A := by
    have := mem_range.mp hz
    omega
  have hzero : A - (z : ℤ) < 0 ∨ B - (z : ℤ) < 0 ∨ C - (z : ℤ) < 0 ∨
      D + (z : ℤ) < 0 ∨ E + (z : ℤ) < 0 := by omega
  rcases hzero with h1 | h2 | h3 | h4 | h5
  · simp [invFactInt_of_neg h1]
  · simp [invFactInt_of_neg h2]
  · simp [invFactInt_of_neg h3]
  · simp [invFactInt_of_neg h4]
  · simp [invFactInt_of_neg h5]

/-- **Pascal recurrence for `Hypergeometric.racahSum`** across all integers `A, B, C, D, E : ℤ`. -/
theorem racahSum_pascal (A B C D E : ℤ) :
    ((B + E : ℤ) : ℝ) * racahSum A B C D E =
      ((A + D + 1 : ℤ) : ℝ) * racahSum A (B - 1) C (D + 1) E +
        ((C + 1 : ℤ) : ℝ) * racahSum A B (C + 1) D (E - 1) := by
  let M : ℕ := (max 0 A).toNat + 1
  have hM : A ≤ M := by omega
  rw [racahSum_eq_sum_range_of_le A B C D E hM,
    racahSum_eq_sum_range_of_le A (B - 1) C (D + 1) E hM,
    racahSum_eq_sum_range_of_le A B (C + 1) D (E - 1) hM, mul_sum, mul_sum, mul_sum]
  let F : ℕ → ℝ := fun z ↦
    (-1 : ℝ) ^ z * ((z : ℤ) : ℝ) * invFactInt z * invFactInt (A - z) * invFactInt (B - z) *
      invFactInt (C + 1 - z) * invFactInt (D + z) * invFactInt (E - 1 + z)
  have hdiff : ∀ z : ℕ,
      ((B + E : ℤ) : ℝ) * racahTerm A B C D E z -
        (((A + D + 1 : ℤ) : ℝ) * racahTerm A (B - 1) C (D + 1) E z +
          ((C + 1 : ℤ) : ℝ) * racahTerm A B (C + 1) D (E - 1) z) =
        F (z + 1) - F z := by
    intro z
    let u : ℝ := (-1 : ℝ) ^ z * invFactInt z * invFactInt (A - z) * invFactInt (B - z) *
      invFactInt (C + 1 - z) * invFactInt (D + 1 + z) * invFactInt (E + z)
    have hCz : invFactInt (C - z) = (((C + 1 - z : ℤ) : ℝ)) * invFactInt (C + 1 - z) := by
      simpa [show C + 1 - (z : ℤ) - 1 = C - z by ring] using (mul_invFactInt (C + 1 - z)).symm
    have hDz : invFactInt (D + z) = (((D + 1 + z : ℤ) : ℝ)) * invFactInt (D + 1 + z) := by
      simpa [show D + 1 + (z : ℤ) - 1 = D + z by ring] using (mul_invFactInt (D + 1 + z)).symm
    have hBz : invFactInt (B - 1 - z) = (((B - z : ℤ) : ℝ)) * invFactInt (B - z) := by
      simpa [show B - (z : ℤ) - 1 = B - 1 - z by ring] using (mul_invFactInt (B - z)).symm
    have hEz : invFactInt (E - 1 + z) = (((E + z : ℤ) : ℝ)) * invFactInt (E + z) := by
      simpa [show E + (z : ℤ) - 1 = E - 1 + z by ring] using (mul_invFactInt (E + z)).symm
    have hAz : invFactInt (A - ((z : ℤ) + 1)) = (((A - z : ℤ) : ℝ)) * invFactInt (A - z) := by
      simpa [show A - (z : ℤ) - 1 = A - (z + 1) by ring] using (mul_invFactInt (A - z)).symm
    have hB1z : invFactInt (B - ((z : ℤ) + 1)) = (((B - z : ℤ) : ℝ)) * invFactInt (B - z) := by
      simpa [show B - (z : ℤ) - 1 = B - (z + 1) by ring] using (mul_invFactInt (B - z)).symm
    have hz1 : (((z : ℤ) + 1 : ℤ) : ℝ) * invFactInt ((z : ℤ) + 1) = invFactInt z := by
      simpa using mul_invFactInt ((z : ℤ) + 1)
    have ht0 : racahTerm A B C D E z =
        (((C + 1 - z : ℤ) : ℝ)) * (((D + 1 + z : ℤ) : ℝ)) * u := by
      dsimp only [racahTerm, u]; rw [hCz, hDz]; ring
    have ht1 : racahTerm A (B - 1) C (D + 1) E z =
        (((B - z : ℤ) : ℝ)) * (((C + 1 - z : ℤ) : ℝ)) * u := by
      dsimp only [racahTerm, u]; rw [hBz, hCz]; ring
    have ht2 : racahTerm A B (C + 1) D (E - 1) z =
        (((D + 1 + z : ℤ) : ℝ)) * (((E + z : ℤ) : ℝ)) * u := by
      dsimp only [racahTerm, u]; rw [hDz, hEz]; ring
    have hFz : F z = ((z : ℤ) : ℝ) * (((D + 1 + z : ℤ) : ℝ)) * (((E + z : ℤ) : ℝ)) * u := by
      dsimp only [F, u]; rw [hDz, hEz]; ring
    have hFz1 : F (z + 1) =
        -(((A - z : ℤ) : ℝ)) * (((B - z : ℤ) : ℝ)) * (((C + 1 - z : ℤ) : ℝ)) * u := by
      dsimp only [F, u]
      rw [pow_succ]
      have hs0 : (((z + 1 : ℕ) : ℤ) : ℝ) * invFactInt ((z + 1 : ℕ) : ℤ) = invFactInt z := by
        simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
          mul_invFactInt ((z : ℤ) + 1)
      have hsA : invFactInt (A - ((z + 1 : ℕ) : ℤ)) =
          (((A - z : ℤ) : ℝ)) * invFactInt (A - z) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hAz
      have hsB : invFactInt (B - ((z + 1 : ℕ) : ℤ)) =
          (((B - z : ℤ) : ℝ)) * invFactInt (B - z) := by
        simpa only [Nat.cast_add, Nat.cast_one] using hB1z
      have hsC : invFactInt (C + 1 - ((z + 1 : ℕ) : ℤ)) = invFactInt (C - z) := by
        congr 1; push_cast; ring
      have hsD : invFactInt (D + ((z + 1 : ℕ) : ℤ)) = invFactInt (D + 1 + z) := by
        congr 1; push_cast; ring
      have hsE : invFactInt (E - 1 + ((z + 1 : ℕ) : ℤ)) = invFactInt (E + z) := by
        congr 1; push_cast; ring
      rw [hsA, hsB, hsC, hsD, hsE, hCz]
      calc _ = -(-1 : ℝ) ^ z * ((((z + 1 : ℕ) : ℤ) : ℝ) * invFactInt ((z + 1 : ℕ) : ℤ)) *
            (((A - z : ℤ) : ℝ)) * invFactInt (A - z) * (((B - z : ℤ) : ℝ)) * invFactInt (B - z) *
            (((C + 1 - z : ℤ) : ℝ)) * invFactInt (C + 1 - z) *
            invFactInt (D + 1 + z) * invFactInt (E + z) := by ring
        _ = _ := by rw [hs0]; ring
    rw [ht0, ht1, ht2, hFz1, hFz]
    push_cast
    ring
  have htel : ∑ z ∈ range (M + 1),
      (((B + E : ℤ) : ℝ) * racahTerm A B C D E z -
        (((A + D + 1 : ℤ) : ℝ) * racahTerm A (B - 1) C (D + 1) E z +
          ((C + 1 : ℤ) : ℝ) * racahTerm A B (C + 1) D (E - 1) z)) =
      F (M + 1) - F 0 := by
    rw [sum_congr rfl fun z _ ↦ hdiff z, sum_range_sub]
  have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
  have hFM1 : F (M + 1) = 0 := by
    have hneg : A - ((M + 1 : ℕ) : ℤ) < 0 := by omega
    dsimp only [F]
    rw [invFactInt_of_neg hneg]
    ring
  rw [hF0, hFM1, sub_self, sum_sub_distrib, sum_add_distrib] at htel
  exact sub_eq_zero.mp htel

/-- **Coupled-spin WZ three-term recurrence for `Hypergeometric.racahSum`** across all integers
`A, B, C, D, E : ℤ`. -/
theorem racahSum_cStep_threeTerm (A B C D E : ℤ) :
    let tc := B + C + D + E
    let tga := C + D - B - E
    let ta := A + B + D
    let tb := A + C + E
    let tal := A + D - B
    let tbe := C - A - E
    (((tc * (tc + 2) * (tal - tbe) - tga * (ta - tb) * (ta + tb + 2)) * (tc + 1) : ℤ) : ℝ) *
        racahSum A B C D E =
      ((4 * tc * (B + D + 1) * (C + E + 1) * (C + D + 1) * (B + E + 1) : ℤ) : ℝ) *
          racahSum (A - 1) B C (D + 1) (E + 1) +
        ((4 * (tc + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) *
          racahSum (A + 1) B C (D - 1) (E - 1) := by
  dsimp only
  let tc : ℝ := ((B + C + D + E : ℤ) : ℝ)
  let Lpoly : ℝ → ℝ := fun z ↦
    4 * (tc + 2) * ((A + B + C + D + E + 1 : ℤ) : ℝ) * (z + D + 1) * (z + E + 1) +
      (z - A) * (-4 * tc * ((tc + 2) * (D + 1 + z) + ((B + E + 1 : ℤ) : ℝ) * (C + E + 1)))
  let M : ℕ := (max 0 (A + 1)).toNat + 1
  have hM0 : A ≤ M := by omega
  have hMm : A - 1 ≤ M := by omega
  have hMp : A + 1 ≤ M := by omega
  rw [racahSum_eq_sum_range_of_le A B C D E hM0,
    racahSum_eq_sum_range_of_le (A - 1) B C (D + 1) (E + 1) hMm,
    racahSum_eq_sum_range_of_le (A + 1) B C (D - 1) (E - 1) hMp,
    mul_sum, mul_sum, mul_sum]
  let F : ℕ → ℝ := fun z ↦
    (-1 : ℝ) ^ z * Lpoly ((z : ℝ) - 1) * invFactInt ((z : ℤ) - 1) *
      invFactInt (A + 1 - z) * invFactInt (B - z) * invFactInt (C - z) *
      invFactInt (D + z) * invFactInt (E + z)
  have hstep : ∀ z : ℕ,
      ((((B + C + D + E) * (B + C + D + E + 2) * (A + D - B - (C - A - E)) -
          (C + D - B - E) * (A + B + D - (A + C + E)) *
            (A + B + D + (A + C + E) + 2)) * (B + C + D + E + 1) : ℤ) : ℝ) *
          racahTerm A B C D E z -
        ((((4 * (B + C + D + E) * (B + D + 1) * (C + E + 1) * (C + D + 1) *
            (B + E + 1) : ℤ) : ℝ) * racahTerm (A - 1) B C (D + 1) (E + 1) z) +
          ((4 * (B + C + D + E + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) *
            racahTerm (A + 1) B C (D - 1) (E - 1) z) =
        F (z + 1) - F z := by
    intro z
    set w : ℝ := (-1 : ℝ) ^ z * invFactInt z * invFactInt (A + 1 - z) * invFactInt (B - z) *
      invFactInt (C - z) * invFactInt (D + 1 + z) * invFactInt (E + 1 + z)
    have hA1 : invFactInt (A - z) = (A + 1 - (z : ℝ)) * invFactInt (A + 1 - z) := by
      simpa [show A + 1 - (z : ℤ) - 1 = A - z by ring] using (mul_invFactInt (A + 1 - z)).symm
    have hA0 : invFactInt (A - 1 - z) =
        (A - (z : ℝ)) * ((A + 1 - (z : ℝ)) * invFactInt (A + 1 - z)) := by
      rw [← hA1]
      simpa [show A - (z : ℤ) - 1 = A - 1 - z by ring] using (mul_invFactInt (A - z)).symm
    have hD1 : invFactInt (D + z) = (D + 1 + (z : ℝ)) * invFactInt (D + 1 + z) := by
      simpa [show D + 1 + (z : ℤ) - 1 = D + z by ring] using (mul_invFactInt (D + 1 + z)).symm
    have hD0 : invFactInt (D - 1 + z) =
        (D + (z : ℝ)) * ((D + 1 + (z : ℝ)) * invFactInt (D + 1 + z)) := by
      rw [← hD1]
      simpa [show D + (z : ℤ) - 1 = D - 1 + z by ring] using (mul_invFactInt (D + z)).symm
    have hE1 : invFactInt (E + z) = (E + 1 + (z : ℝ)) * invFactInt (E + 1 + z) := by
      simpa [show E + 1 + (z : ℤ) - 1 = E + z by ring] using (mul_invFactInt (E + 1 + z)).symm
    have hE0 : invFactInt (E - 1 + z) =
        (E + (z : ℝ)) * ((E + 1 + (z : ℝ)) * invFactInt (E + 1 + z)) := by
      rw [← hE1]
      simpa [show E + (z : ℤ) - 1 = E - 1 + z by ring] using (mul_invFactInt (E + z)).symm
    have hz0 : invFactInt ((z : ℤ) - 1) = (z : ℝ) * invFactInt z := by
      simpa using (mul_invFactInt z).symm
    have hB1 : invFactInt (B - ((z : ℤ) + 1)) = (B - (z : ℝ)) * invFactInt (B - z) := by
      simpa [show B - (z : ℤ) - 1 = B - (z + 1) by ring] using (mul_invFactInt (B - z)).symm
    have hC1 : invFactInt (C - ((z : ℤ) + 1)) = (C - (z : ℝ)) * invFactInt (C - z) := by
      simpa [show C - (z : ℤ) - 1 = C - (z + 1) by ring] using (mul_invFactInt (C - z)).symm
    have hFt0 : racahTerm A B C D E z =
        (A + 1 - (z : ℝ)) * (D + 1 + (z : ℝ)) * (E + 1 + (z : ℝ)) * w := by
      dsimp only [racahTerm, w]; rw [hA1, hD1, hE1]; ring
    have hFtp : racahTerm (A - 1) B C (D + 1) (E + 1) z =
        (A + 1 - (z : ℝ)) * (A - (z : ℝ)) * w := by
      dsimp only [racahTerm, w]; rw [hA0]; ring
    have hFtm : racahTerm (A + 1) B C (D - 1) (E - 1) z =
        (D + 1 + (z : ℝ)) * (D + (z : ℝ)) * (E + 1 + (z : ℝ)) * (E + (z : ℝ)) * w := by
      dsimp only [racahTerm, w]; rw [hD0, hE0]; ring
    have hFz : F z = Lpoly ((z : ℝ) - 1) * (z : ℝ) * (D + 1 + (z : ℝ)) * (E + 1 + (z : ℝ)) * w := by
      dsimp only [F, w]; rw [hz0, hD1, hE1]; ring
    have hFz1 : F (z + 1) =
        -Lpoly (z : ℝ) * (A + 1 - (z : ℝ)) * (B - (z : ℝ)) * (C - (z : ℝ)) * w := by
      dsimp only [F, w]
      rw [pow_succ]
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hsA : invFactInt (A + 1 - ((z : ℤ) + 1)) = invFactInt (A - z) := by congr 1; ring
      have hsD : invFactInt (D + ((z : ℤ) + 1)) = invFactInt (D + 1 + z) := by congr 1; ring
      have hsE : invFactInt (E + ((z : ℤ) + 1)) = invFactInt (E + 1 + z) := by congr 1; ring
      rw [hsA, hA1, hB1, hC1, hsD, hsE]
      ring
    rw [hFt0, hFtp, hFtm, hFz1, hFz]
    dsimp only [Lpoly, tc]
    push_cast
    ring
  have htel : ∑ z ∈ range (M + 1),
      (((((B + C + D + E) * (B + C + D + E + 2) * (A + D - B - (C - A - E)) -
          (C + D - B - E) * (A + B + D - (A + C + E)) *
            (A + B + D + (A + C + E) + 2)) * (B + C + D + E + 1) : ℤ) : ℝ) *
          racahTerm A B C D E z -
        ((((4 * (B + C + D + E) * (B + D + 1) * (C + E + 1) * (C + D + 1) *
            (B + E + 1) : ℤ) : ℝ) * racahTerm (A - 1) B C (D + 1) (E + 1) z) +
          ((4 * (B + C + D + E + 2) * (A + 1) * (A + B + C + D + E + 1) : ℤ) : ℝ) *
            racahTerm (A + 1) B C (D - 1) (E - 1) z)) =
      F (M + 1) - F 0 := by
    rw [sum_congr rfl fun z _ ↦ hstep z, sum_range_sub]
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have hneg0 : ((0 : ℕ) : ℤ) - 1 < 0 := by omega
    rw [invFactInt_of_neg hneg0]
    ring
  have hFM1 : F (M + 1) = 0 := by
    have hneg : A + 1 - ((M + 1 : ℕ) : ℤ) < 0 := by omega
    dsimp only [F]
    rw [invFactInt_of_neg hneg]
    ring
  rw [hF0, hFM1, sub_self, sum_sub_distrib, sum_add_distrib] at htel
  exact sub_eq_zero.mp htel

private lemma ascPochhammer_eval_neg_natCast_eq_invFactInt (N k : ℕ) :
    (ascPochhammer ℝ k).eval (-(N : ℝ)) = (-1 : ℝ) ^ k * (N ! : ℝ) * invFactInt ((N : ℤ) - k) := by
  by_cases hkN : k ≤ N
  · have hsub : (N : ℤ) - k = ((N - k : ℕ) : ℤ) := by omega
    rw [hsub, invFactInt_natCast, ascPochhammer_eval_neg_natCast_eq_local]
    have hcomb : (N.choose k : ℝ) * (k ! : ℝ) * ((N - k)! : ℝ) = (N ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
    have hfnk : ((N - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (N - k).factorial_ne_zero
    rw [← hcomb]
    field_simp [hfnk]
  · have hlt : N < k := Nat.lt_of_not_ge hkN
    have hneg : (N : ℤ) - k < 0 := by omega
    rw [ascPochhammer_eval_neg_natCast_of_lt hlt, invFactInt_of_neg hneg, mul_zero]

/-- **Terminating `₃F₂(1)` evaluation of `Hypergeometric.racahSum`** when `0 ≤ A, B, C`, `B ≤ C`,
and `0 ≤ A + D, B + D, A + E, B + E`. -/
theorem racahSum_eq_terminatingGeneralized {A B C D E : ℤ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hBC : B ≤ C)
    (hBD : 0 ≤ B + D) (hAE : 0 ≤ A + E) (hBE : 0 ≤ B + E) :
    racahSum A B C D E =
      ((-1 : ℝ) ^ B.toNat * (((A + B + E).toNat)! : ℝ) /
        ((A.toNat ! : ℝ) * (B.toNat ! : ℝ) * (((B + D).toNat)! : ℝ) *
          (((A + E).toNat)! : ℝ) * (((B + E).toNat)! : ℝ) * (((C - B).toNat)! : ℝ))) *
      terminatingGeneralized B.toNat
        ![-(B.toNat : ℝ), ((C + D + 1 : ℤ) : ℝ), -(((B + E).toNat : ℕ) : ℝ)]
        ![-(((A + B + E).toNat : ℕ) : ℝ), (((C - B).toNat + 1 : ℕ) : ℝ)] 1 := by
  obtain ⟨aN, haN⟩ := Int.eq_ofNat_of_zero_le hA
  obtain ⟨bN, hbN⟩ := Int.eq_ofNat_of_zero_le hB
  obtain ⟨cbN, hcbN⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hBC)
  obtain ⟨bdN, hbdN⟩ := Int.eq_ofNat_of_zero_le hBD
  obtain ⟨aeN, haeN⟩ := Int.eq_ofNat_of_zero_le hAE
  obtain ⟨beN, hbeN⟩ := Int.eq_ofNat_of_zero_le hBE
  have htn_a : A.toNat = aN := by rw [haN]; exact Int.toNat_natCast aN
  have htn_b : B.toNat = bN := by rw [hbN]; exact Int.toNat_natCast bN
  have htn_cb : (C - B).toNat = cbN := by rw [hcbN]; exact Int.toNat_natCast cbN
  have htn_bd : (B + D).toNat = bdN := by rw [hbdN]; exact Int.toNat_natCast bdN
  have htn_ae : (A + E).toNat = aeN := by rw [haeN]; exact Int.toNat_natCast aeN
  have htn_be : (B + E).toNat = beN := by rw [hbeN]; exact Int.toNat_natCast beN
  have hABE_tn : (A + B + E).toNat = aeN + bN := by omega
  have hCD1 : ((C + D + 1 : ℤ) : ℝ) = (cbN + 1 : ℝ) + bdN := by
    have : C + D + 1 = (cbN : ℤ) + 1 + bdN := by omega
    rw [this]; push_cast; ring
  rw [htn_a, htn_b, htn_cb, htn_bd, htn_ae, htn_be, hABE_tn, terminatingGeneralized_def]
  have hterm_expand : ∀ k ∈ range (bN + 1),
      generalizedCoeff
          ![-(bN : ℝ), ((C + D + 1 : ℤ) : ℝ), -(beN : ℝ)]
          ![-((aeN + bN : ℕ) : ℝ), ((cbN + 1 : ℕ) : ℝ)] 1 k =
        ∑ j ∈ range (k + 1),
          ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(bdN : ℝ)) /
              ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ))) *
            (generalizedCoeff
              ![-((bN - j : ℕ) : ℝ), -(beN : ℝ) + j]
              ![-((aeN + bN : ℕ) : ℝ) + j] 1 (k - j) *
              (ascPochhammer ℝ j).eval (-(bN : ℝ)) *
              (ascPochhammer ℝ j).eval (-(beN : ℝ)) /
              (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ))) := by
    intro k hk
    have hkb : k ≤ bN := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hden_abe : (ascPochhammer ℝ k).eval (-((aeN + bN : ℕ) : ℝ)) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, hmk, hm0⟩
      have : -((aeN + bN : ℕ) : ℝ) + m < 0 := by
        have : (m : ℝ) < (bN : ℝ) := by exact_mod_cast lt_of_lt_of_le hmk hkb
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) aeN]
      linarith
    have hden_cb : (ascPochhammer ℝ k).eval ((cbN + 1 : ℕ) : ℝ) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, _, hm0⟩
      have : (0 : ℝ) < ((cbN + 1 : ℕ) : ℝ) + m := by positivity
      linarith
    have hfk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hcd_sum : (ascPochhammer ℝ k).eval ((C + D + 1 : ℤ) : ℝ) =
        ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          (ascPochhammer ℝ j).eval (-(bdN : ℝ)) *
          (ascPochhammer ℝ (k - j)).eval (((cbN + 1 : ℕ) : ℝ) + j) := by
      have := sum_choose_neg_one_pow_ascPochhammer (((C + D + 1 : ℤ) : ℝ))
        (((cbN + 1 : ℕ) : ℝ)) k
      rw [show (((cbN + 1 : ℕ) : ℝ) - ((C + D + 1 : ℤ) : ℝ)) = -(bdN : ℝ) by
        rw [hCD1]; push_cast; ring] at this
      exact this.symm
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, one_pow, mul_one]
    rw [hcd_sum, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hden_abe_j : (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ)) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hjk hden_abe
    have hden_abe_sh : (ascPochhammer ℝ (k - j)).eval (-((aeN + bN : ℕ) : ℝ) + j) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hjk hden_abe
    have hden_cb_j : (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hjk hden_cb
    have hden_cb_sh : (ascPochhammer ℝ (k - j)).eval (((cbN + 1 : ℕ) : ℝ) + j) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hjk hden_cb
    have hfj : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hfkj : ((k - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
    have hsplit_b : (ascPochhammer ℝ k).eval (-(bN : ℝ)) =
        (ascPochhammer ℝ j).eval (-(bN : ℝ)) *
          (ascPochhammer ℝ (k - j)).eval (-((bN - j : ℕ) : ℝ)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
      rw [Nat.cast_sub (hjk.trans hkb)]; ring_nf
    have hsplit_be : (ascPochhammer ℝ k).eval (-(beN : ℝ)) =
        (ascPochhammer ℝ j).eval (-(beN : ℝ)) *
          (ascPochhammer ℝ (k - j)).eval (-(beN : ℝ) + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
    have hsplit_abe : (ascPochhammer ℝ k).eval (-((aeN + bN : ℕ) : ℝ)) =
        (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ)) *
          (ascPochhammer ℝ (k - j)).eval (-((aeN + bN : ℕ) : ℝ) + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
    have hsplit_cb : (ascPochhammer ℝ k).eval ((cbN + 1 : ℕ) : ℝ) =
        (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ) *
          (ascPochhammer ℝ (k - j)).eval (((cbN + 1 : ℕ) : ℝ) + j) := by
      conv_lhs => rw [← Nat.add_sub_of_le hjk, ascPochhammer_eval_add]
    have hchoose : (k.choose j : ℝ) * (j ! : ℝ) * ((k - j)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
    have hchkj : (k.choose j : ℝ) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (hchoose.symm ▸ hfk))
    rw [generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    rw [hsplit_b, hsplit_be, hsplit_abe, hsplit_cb, ← hchoose]
    field_simp [hfj, hfkj, hchkj, hden_abe_j, hden_abe_sh, hden_cb_j, hden_cb_sh]
  rw [sum_congr rfl hterm_expand]
  simp_rw [range_eq_Ico]
  rw [← sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  have hcollapse : ∀ j ∈ range (bN + 1),
      ∑ k ∈ Ico j (bN + 1),
        ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(bdN : ℝ)) /
            ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ))) *
          (generalizedCoeff
            ![-((bN - j : ℕ) : ℝ), -(beN : ℝ) + j]
            ![-((aeN + bN : ℕ) : ℝ) + j] 1 (k - j) *
            (ascPochhammer ℝ j).eval (-(bN : ℝ)) *
            (ascPochhammer ℝ j).eval (-(beN : ℝ)) /
            (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ))) =
        ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(bdN : ℝ)) *
          (ascPochhammer ℝ j).eval (-(bN : ℝ)) * (ascPochhammer ℝ j).eval (-(beN : ℝ)) *
          (ascPochhammer ℝ (bN - j)).eval (-(aN : ℝ))) /
        ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ) *
          (ascPochhammer ℝ bN).eval (-((aeN + bN : ℕ) : ℝ))) := by
    intro j hj
    have hjb : j ≤ bN := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hden_abe_b : (ascPochhammer ℝ bN).eval (-((aeN + bN : ℕ) : ℝ)) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨m, hmb, hm0⟩
      have : -((aeN + bN : ℕ) : ℝ) + m < 0 := by
        have : (m : ℝ) < (bN : ℝ) := by exact_mod_cast hmb
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) aeN]
      linarith
    have hden_j : (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ)) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_le hjb hden_abe_b
    have hden_sh : (ascPochhammer ℝ (bN - j)).eval (-((aeN + bN : ℕ) : ℝ) + j) ≠ 0 :=
      ascPochhammer_eval_shift_ne_zero_of_le hjb hden_abe_b
    have hsplit_abe : (ascPochhammer ℝ bN).eval (-((aeN + bN : ℕ) : ℝ)) =
        (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ)) *
          (ascPochhammer ℝ (bN - j)).eval (-((aeN + bN : ℕ) : ℝ) + j) := by
      have h := ascPochhammer_eval_add j (bN - j) (-((aeN + bN : ℕ) : ℝ))
      rwa [Nat.add_sub_of_le hjb] at h
    rw [sum_Ico_eq_sum_range, show bN + 1 - j = (bN - j) + 1 by omega]
    have hpull : ∑ i ∈ range (bN - j + 1),
        ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(bdN : ℝ)) /
            ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ))) *
          (generalizedCoeff
            ![-((bN - j : ℕ) : ℝ), -(beN : ℝ) + j]
            ![-((aeN + bN : ℕ) : ℝ) + j] 1 (j + i - j) *
            (ascPochhammer ℝ j).eval (-(bN : ℝ)) *
            (ascPochhammer ℝ j).eval (-(beN : ℝ)) /
            (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ))) =
        ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(bdN : ℝ)) *
            (ascPochhammer ℝ j).eval (-(bN : ℝ)) *
            (ascPochhammer ℝ j).eval (-(beN : ℝ)) /
            ((j ! : ℝ) * (ascPochhammer ℝ j).eval ((cbN + 1 : ℕ) : ℝ) *
              (ascPochhammer ℝ j).eval (-((aeN + bN : ℕ) : ℝ)))) *
          terminatingGeneralized (bN - j)
            ![-((bN - j : ℕ) : ℝ), -(beN : ℝ) + j]
            ![-((aeN + bN : ℕ) : ℝ) + j] 1 := by
      rw [terminatingGeneralized_def, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_cancel_left]
      ring
    rw [hpull, terminatingGeneralized_chuVandermonde _ _ _ hden_sh]
    have hdiff_arg : -((aeN + bN : ℕ) : ℝ) + j - (-(beN : ℝ) + j) = -(aN : ℝ) := by
      have : (aeN : ℤ) + bN - beN = aN := by omega
      have hcast : ((aeN : ℝ) + bN - beN) = aN := by exact_mod_cast this
      push_cast; linarith
    rw [hdiff_arg, hsplit_abe]
    ring
  rw [sum_congr rfl hcollapse, ← sum_range_reflect, Nat.add_succ_sub_one, add_zero, mul_sum]
  -- Match reflected sum `z ∈ range (bN + 1)` (`j = bN - z`) with `racahSum A B C D E`:
  have hracah_range : racahSum A B C D E = ∑ z ∈ range (bN + 1), racahTerm A B C D E z := by
    rw [racahSum_def]
    by_cases hab : aN ≤ bN
    · have hmax : (max 0 A).toNat = aN := by omega
      rw [hmax]
      refine sum_subset (range_mono (Nat.succ_le_succ hab)) fun z _ hnot ↦ ?_
      have hza : A - (z : ℤ) < 0 := by
        rw [mem_range] at hnot
        omega
      simp [invFactInt_of_neg hza]
    · have hmax : (max 0 A).toNat = aN := by omega
      rw [hmax]
      symm
      refine sum_subset (range_mono (by omega)) fun z _ hnot ↦ ?_
      have hzb : B - (z : ℤ) < 0 := by
        rw [mem_range] at hnot
        omega
      simp [racahTerm, invFactInt_of_neg hzb]
  rw [hracah_range]
  refine sum_congr rfl fun z hz ↦ ?_
  have hzb : z ≤ bN := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have hsub_sub : bN - (bN - z) = z := Nat.sub_sub_self hzb
  rw [hsub_sub]
  -- Factorial Pochhammer evaluations:
  have hpoch_abe : (ascPochhammer ℝ bN).eval (-((aeN + bN : ℕ) : ℝ)) =
      (-1 : ℝ) ^ bN * (((aeN + bN)! : ℝ) / (aeN ! : ℝ)) := by
    rw [ascPochhammer_eval_neg_natCast_eq_invFactInt (aeN + bN) bN]
    have hsub : ((aeN + bN : ℕ) : ℤ) - bN = aeN := by omega
    rw [hsub, invFactInt_natCast]
    ring
  have hpoch_cb : (cbN ! : ℝ) * (ascPochhammer ℝ (bN - z)).eval ((cbN + 1 : ℕ) : ℝ) =
      ((cbN + (bN - z))! : ℝ) := by
    clear * -
    induction (bN - z) with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ← mul_assoc, ih,
        show cbN + (m + 1) = (cbN + m) + 1 by omega, Nat.factorial_succ]
      push_cast; ring
  have hC_sub : C - (z : ℤ) = ((cbN + (bN - z) : ℕ) : ℤ) := by omega
  have hB_sub : B - (z : ℤ) = ((bN - z : ℕ) : ℤ) := by omega
  have hD_add : (bdN : ℤ) - (bN - z : ℕ) = D + z := by omega
  have hE_add : (beN : ℤ) - (bN - z : ℕ) = E + z := by omega
  have hA_sub : (aN : ℤ) - z = A - z := by omega
  rw [ascPochhammer_eval_neg_natCast_eq_invFactInt bdN (bN - z),
    ascPochhammer_eval_neg_natCast_eq_invFactInt bN (bN - z),
    ascPochhammer_eval_neg_natCast_eq_invFactInt beN (bN - z),
    ascPochhammer_eval_neg_natCast_eq_invFactInt aN z,
    hD_add, hE_add, hA_sub, show ((bN : ℤ) - (bN - z : ℕ)) = (z : ℤ) by omega,
    hpoch_abe]
  dsimp only [racahTerm]
  rw [hB_sub, hC_sub, invFactInt_natCast (bN - z), invFactInt_natCast (cbN + (bN - z))]
  have hfa : (aN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr aN.factorial_ne_zero
  have hfb : (bN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bN.factorial_ne_zero
  have hfbd : (bdN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr bdN.factorial_ne_zero
  have hfae : (aeN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr aeN.factorial_ne_zero
  have hfbe : (beN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr beN.factorial_ne_zero
  have hfcb : (cbN ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr cbN.factorial_ne_zero
  have hfab : ((aeN + bN)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (aeN + bN).factorial_ne_zero
  have hfbz : ((bN - z)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (bN - z).factorial_ne_zero
  have hfcbbz : ((cbN + (bN - z))! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (cbN + (bN - z)).factorial_ne_zero
  have hsign4 : ((-1 : ℝ) ^ (bN - z)) ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsignb : (-1 : ℝ) ^ bN ≠ 0 := pow_ne_zero bN (by norm_num)
  have hcb_eq : (ascPochhammer ℝ (bN - z)).eval ((cbN + 1 : ℕ) : ℝ) =
      ((cbN + (bN - z))! : ℝ) / (cbN ! : ℝ) := by
    rw [← hpoch_cb, mul_div_cancel_left₀ _ hfcb]
  rw [hcb_eq]
  field_simp [hfa, hfb, hfbd, hfae, hfbe, hfcb, hfab, hfbz, hfcbbz, hsignb]
  rw [hsign4]
  ring

/-- Concrete non-vacuity witness for `Hypergeometric.racahSum` at `(1, 1, 1, 0, 0)` (`= 0`) and
`(1, 0, 0, 0, 0)` (`= 1`). -/
theorem racahSum_witness :
    racahSum 1 0 0 0 0 = 1 ∧ racahSum 1 1 1 0 0 = 0 := by
  refine ⟨?_, ?_⟩ <;>
    · rw [racahSum_def]
      simp [sum_range_succ, invFactInt_def]

end ClebschGordan

end Hypergeometric

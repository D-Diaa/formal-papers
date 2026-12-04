module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Bell

import PaperLib.Combinatorics.Enumerative.LahBell
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Non-Asymptotic Berend--Tassa Upper Bound on Bell Numbers

This module establishes the non-asymptotic upper bound of Berend and Tassa (2010) on the Bell
numbers $B_n = \mathrm{Nat.bell}\,n$:
$$B_n < \left(\frac{0.792\, n}{\ln(n + 1)}\right)^n \qquad (n \ge 1).$$
The proof combines a polynomial saddle-point truncation of the exponential generating series
$\exp(e^X - 1) = \sum_{n=0}^{\infty} \frac{B_n}{n!} X^n$, an everywhere-valid Stirling upper
envelope $n! \le e \sqrt{n} (n / e)^n$ ($n \ge 1$) proved via the logarithmic series for
$\ln\bigl((n + 1) / n\bigr)$, analytic monotonicity of $L \mapsto \ln(L / 1.26) / L$ on
$[3.58, \infty)$ for $n \ge 35$, and a dynamic-programming verification with certified rational
bounds on $\ln(n + 1)$ for $1 \le n \le 34$.

## Main declarations

- `Nat.bell_le_factorial_mul_exp_div_pow`: saddle-point bound
  $B_n \le n! \exp(e^x - 1) / x^n$ for all $n \in \mathbb{N}$ and $x > 0$.
- `Nat.factorial_le_exp_mul_sqrt_mul_div_pow`: Stirling upper envelope
  $n! \le e \sqrt{n} (n / e)^n$ for all $n \ge 1$.
- `Nat.bell_lt_berendTassa`: Berend--Tassa inequality
  $B_n < (0.792\, n / \ln(n + 1))^n$ for all $n \ge 1$.
- `Nat.bell_lt_berendTassa_four`, `Nat.bell_lt_berendTassa_nine`,
  `Nat.bell_berendTassa_sharpness_zero`: concrete witnesses at $n = 4$ ($B_4 = 15$) and
  $n = 9$ ($B_9 = 21147$), together with sharpness of $n \ge 1$ at $n = 0$.
-/

public section

open Finset
open scoped Nat

namespace Nat

/-! ### Saddle-point inequality via truncated exponential polynomials -/

private lemma coeff_truncated_exp_pow (n k : ℕ) :
    ((∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (1 / (j ! : ℝ)) * Polynomial.X ^ j) ^ k).coeff n =
      PowerSeries.coeff n ((PowerSeries.exp ℝ - 1) ^ k) := by
  rw [Polynomial.coeff_pow_sum_Icc_of_le (fun j ↦ (1 / (j ! : ℝ))) le_rfl k]
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
  rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hconst]
  refine ordBellPoly_congr fun j hj1 _ ↦ ?_
  have hj0 : j ≠ 0 := by omega
  simp [PowerSeries.coeff_exp, PowerSeries.coeff_one, hj0]

private lemma coeff_truncated_exp_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (1 / (k ! : ℝ)) •
      (∑ j ∈ Finset.Icc 1 n,
        Polynomial.C (1 / (j ! : ℝ)) * Polynomial.X ^ j) ^ k).coeff n =
      (n.bell : ℝ) / (n ! : ℝ) := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_truncated_exp_pow]
  have hsubst := congrArg (PowerSeries.coeff n) (PowerSeries.subst_exp_C_mul_exp_sub_one (1 : ℝ))
  simp only [PowerSeries.coeff_mk, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    Polynomial.eval_one_bellPoly, map_one, one_mul] at hsubst
  rw [PowerSeries.coeff_subst' PowerSeries.HasSubst.exp_sub_one] at hsubst
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp ℝ - 1) = 0 := by simp
  have hfin : (∑ᶠ k : ℕ, PowerSeries.coeff k (PowerSeries.exp ℝ) •
        PowerSeries.coeff n ((PowerSeries.exp ℝ - 1) ^ k)) =
      ∑ k ∈ Finset.range (n + 1),
        (1 / (k ! : ℝ)) * PowerSeries.coeff n ((PowerSeries.exp ℝ - 1) ^ k) := by
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [PowerSeries.coeff_exp, smul_eq_mul]
    · intro k hk
      rw [Function.mem_support] at hk
      by_contra hkn
      apply hk
      have hlt : n < k := Nat.lt_of_not_ge fun hle ↦
        hkn (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hconst,
        ordBellPoly_eq_zero_of_lt hlt, smul_zero]
  rw [hfin] at hsubst
  rw [hsubst]
  ring

private lemma poly_coeff_nonneg_mul {f g : Polynomial ℝ}
    (hf : ∀ m, 0 ≤ f.coeff m) (hg : ∀ m, 0 ≤ g.coeff m) (m : ℕ) :
    0 ≤ (f * g).coeff m := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

private lemma poly_coeff_nonneg_pow {f : Polynomial ℝ}
    (hf : ∀ m, 0 ≤ f.coeff m) (k m : ℕ) : 0 ≤ (f ^ k).coeff m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact poly_coeff_nonneg_mul ih hf m

private lemma poly_coeff_nonneg_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ)
    (hf : ∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) (m : ℕ) :
    0 ≤ (∑ i ∈ s, f i).coeff m := by
  rw [Polynomial.finsetSum_coeff]
  exact Finset.sum_nonneg fun i hi ↦ hf i hi m

/-- Saddle-point upper bound for Bell numbers: for every $n \in \mathbb{N}$ and every real $x > 0$,
$B_n \le n!\, \exp(e^x - 1) / x^n$. -/
theorem bell_le_factorial_mul_exp_div_pow (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (n.bell : ℝ) ≤ (n ! : ℝ) * Real.exp (Real.exp x - 1) / x ^ n := by
  let q : Polynomial ℝ := ∑ j ∈ Finset.Icc 1 n, Polynomial.C (1 / (j ! : ℝ)) * Polynomial.X ^ j
  let p : Polynomial ℝ := ∑ k ∈ Finset.range (n + 1), (1 / (k ! : ℝ)) • q ^ k
  have hq_nonneg : ∀ m, 0 ≤ q.coeff m := by
    refine poly_coeff_nonneg_sum (Finset.Icc 1 n) _ fun j _ m ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> positivity
  have hp_nonneg : ∀ m, 0 ≤ p.coeff m := by
    refine poly_coeff_nonneg_sum (Finset.range (n + 1)) _ fun k _ m ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (poly_coeff_nonneg_pow hq_nonneg k m)
  have hterm_le : p.coeff n * x ^ n ≤ p.eval x := by
    have hlt : p.natDegree < max n p.natDegree + 1 :=
      Nat.lt_succ_of_le (le_max_right n p.natDegree)
    rw [Polynomial.eval_eq_sum_range' hlt]
    exact Finset.single_le_sum (f := fun m ↦ p.coeff m * x ^ m)
      (fun m _ ↦ mul_nonneg (hp_nonneg m) (pow_nonneg hx.le m))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left n p.natDegree)))
  have hq_eval_nonneg : 0 ≤ q.eval x := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  have hq_eval_le : q.eval x ≤ Real.exp x - 1 := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hexp := Real.sum_le_exp_of_nonneg hx.le (n + 1)
    have hsplit : ∑ j ∈ Finset.range (n + 1), x ^ j / (j ! : ℝ) =
        1 + ∑ j ∈ Finset.Icc 1 n, (1 / (j ! : ℝ)) * x ^ j := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by omega⟩
      · intro a _ b _ h
        exact Nat.succ.inj h
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hj.1⟩
      · intro j _
        ring
    linarith
  have hp_eval_le : p.eval x ≤ Real.exp (q.eval x) := by
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_pow,
      smul_eq_mul]
    have heq : ∑ k ∈ Finset.range (n + 1), (1 / (k ! : ℝ)) * q.eval x ^ k =
        ∑ k ∈ Finset.range (n + 1), q.eval x ^ k / (k ! : ℝ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [heq]
    exact Real.sum_le_exp_of_nonneg hq_eval_nonneg (n + 1)
  have hmain : (n.bell : ℝ) / (n ! : ℝ) * x ^ n ≤ Real.exp (Real.exp x - 1) := by
    rw [← coeff_truncated_exp_sum n]
    exact hterm_le.trans (hp_eval_le.trans (Real.exp_le_exp.mpr hq_eval_le))
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hxpow_pos : 0 < x ^ n := pow_pos hx n
  rw [le_div_iff₀ hxpow_pos]
  calc (n.bell : ℝ) * x ^ n
      = (n ! : ℝ) * ((n.bell : ℝ) / (n ! : ℝ) * x ^ n) := by
        field_simp [hfac_pos.ne']
    _ ≤ (n ! : ℝ) * Real.exp (Real.exp x - 1) :=
        mul_le_mul_of_nonneg_left hmain hfac_pos.le

/-! ### Everywhere-valid Stirling upper envelope -/

private lemma two_lt_mul_log_div_succ {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) < (2 * n + 1) * Real.log (((n : ℝ) + 1) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum := Real.hasSum_log_one_add_inv hn_pos
  have hdiv : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n := by
    field_simp [hn_pos.ne']
  rw [hdiv] at hsum
  have hnonneg : ∀ k : ℕ,
      0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * n + 1)) ^ (2 * k + 1) := fun k ↦ by
    positivity
  have hpart := hsum.summable.sum_le_tsum (Finset.range 2) (fun k _ ↦ hnonneg k)
  rw [hsum.tsum_eq] at hpart
  have h01 : (2 : ℝ) / (2 * n + 1) <
      ∑ k ∈ Finset.range 2,
        (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * n + 1)) ^ (2 * k + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hrem : (0 : ℝ) < 2 * (1 / (2 * (1 : ℕ) + 1)) * (1 / (2 * n + 1)) ^ (2 * 1 + 1) := by
      positivity
    have h0 : (2 : ℝ) * (1 / (2 * (0 : ℕ) + 1)) * (1 / (2 * n + 1)) ^ (2 * 0 + 1) =
        2 / (2 * n + 1) := by
      simp [div_eq_mul_inv]
    linarith
  have hlog : (2 : ℝ) / (2 * n + 1) < Real.log (((n : ℝ) + 1) / n) := h01.trans_le hpart
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  exact (div_lt_iff₀' hden_pos).mp hlog

private lemma exp_sq_lt_div_pow {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 ^ 2 < (((n : ℝ) + 1) / n) ^ (2 * n + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos : 0 < ((n : ℝ) + 1) / n := by positivity
  rw [← Real.exp_nat_mul 1 2, Nat.cast_ofNat, mul_one,
    ← Real.exp_log hpos, ← Real.exp_nat_mul]
  rw [Real.exp_lt_exp]
  push_cast
  exact two_lt_mul_log_div_succ hn

/-- Stirling-type upper envelope for factorials: for every $n \ge 1$,
$n! \le e \sqrt{n} (n / e)^n$. -/
theorem factorial_le_exp_mul_sqrt_mul_div_pow {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Real.exp_ne_zero]
  | succ n hn ih =>
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hstep_sq : (Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n) ^ 2 ≤
        (Real.sqrt (n + 1) * ((n : ℝ) + 1) ^ n) ^ 2 := by
      have hexp := (exp_sq_lt_div_pow hn).le
      rw [div_pow, le_div_iff₀ (pow_pos hn_pos (2 * n + 1))] at hexp
      calc (Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n) ^ 2
          = Real.exp 1 ^ 2 * (Real.sqrt n ^ 2 * ((n : ℝ) ^ n) ^ 2) := by ring
        _ = Real.exp 1 ^ 2 * (n : ℝ) ^ (2 * n + 1) := by
            rw [Real.sq_sqrt hn_pos.le, ← pow_mul, mul_comm n 2, pow_add, pow_one]
            ring
        _ ≤ ((n : ℝ) + 1) ^ (2 * n + 1) := hexp
        _ = (n + 1 : ℝ) * (((n : ℝ) + 1) ^ n) ^ 2 := by
            rw [← pow_mul, mul_comm n 2, pow_add, pow_one]
            ring
        _ = (Real.sqrt (n + 1) * ((n : ℝ) + 1) ^ n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hstep : Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n ≤
        Real.sqrt (n + 1) * ((n : ℝ) + 1) ^ n :=
      le_of_sq_le_sq hstep_sq (by positivity)
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hscaled : (n + 1 : ℝ) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) ≤
        Real.exp 1 * Real.sqrt (n + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
      have hmul := mul_le_mul_of_nonneg_left hstep
        (by positivity : 0 ≤ (n + 1 : ℝ) * Real.exp 1 / Real.exp 1 ^ (n + 1))
      calc (n + 1 : ℝ) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n)
          = (n + 1 : ℝ) * Real.exp 1 / Real.exp 1 ^ (n + 1) *
              (Real.exp 1 * Real.sqrt n * (n : ℝ) ^ n) := by
            rw [div_pow, pow_add, pow_one]
            field_simp [hexp_pos.ne']
        _ ≤ (n + 1 : ℝ) * Real.exp 1 / Real.exp 1 ^ (n + 1) *
              (Real.sqrt (n + 1) * ((n : ℝ) + 1) ^ n) := hmul
        _ = Real.exp 1 * Real.sqrt (n + 1) * (((n : ℝ) + 1) / Real.exp 1) ^ (n + 1) := by
            rw [div_pow, pow_add, pow_one]
            field_simp [hexp_pos.ne']
            ring
    calc ((n + 1)! : ℝ)
        = (n + 1 : ℝ) * (n ! : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
      _ ≤ (n + 1 : ℝ) * (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ Real.exp 1 * Real.sqrt ↑(n + 1) * (↑(n + 1) / Real.exp 1) ^ (n + 1) := by
          push_cast
          exact hscaled

/-! ### Large-$n$ analytic proof of Berend--Tassa ($n \ge 35$) -/

private lemma exp_358_lt_36 : Real.exp (358 / 100 : ℝ) < 36 := by
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp058 : Real.exp (58 / 100 : ℝ) ≤
      (∑ m ∈ Finset.range 4, (58 / 100 : ℝ) ^ m / m !) +
        (58 / 100 : ℝ) ^ 4 * (4 + 1) / ((4 ! : ℝ) * 4) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by decide)
  have hexp058_num : Real.exp (58 / 100 : ℝ) ≤ 17867 / 10000 := by
    have hsum_val : (∑ m ∈ Finset.range 4, (58 / 100 : ℝ) ^ m / m !) +
        (58 / 100 : ℝ) ^ 4 * (4 + 1) / ((4 ! : ℝ) * 4) ≤ 17867 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
      norm_num
    exact hexp058.trans hsum_val
  have hsplit : Real.exp (358 / 100 : ℝ) = Real.exp 1 ^ 3 * Real.exp (58 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul 1 3, ← Real.exp_add]
    congr 1
    norm_num
  rw [hsplit]
  calc Real.exp 1 ^ 3 * Real.exp (58 / 100 : ℝ)
      ≤ Real.exp 1 ^ 3 * (17867 / 10000) := by gcongr
    _ < (2.7182818286 : ℝ) ^ 3 * (17867 / 10000) := by gcongr
    _ < 36 := by norm_num

private lemma log_succ_gt_358 {n : ℕ} (hn : 35 ≤ n) : (358 / 100 : ℝ) < Real.log (n + 1) := by
  have hn36 : (36 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 36 ≤ n + 1)
  calc (358 / 100 : ℝ)
      = Real.log (Real.exp (358 / 100)) := (Real.log_exp _).symm
    _ < Real.log 36 := Real.log_lt_log (Real.exp_pos _) exp_358_lt_36
    _ ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log (by norm_num) hn36

private lemma log_div_126_div_antitoneOn :
    AntitoneOn (fun L : ℝ ↦ Real.log (L / (63 / 50)) / L) (Set.Ici (358 / 100)) := by
  let c : ℝ := 63 / 50
  let f : ℝ → ℝ := fun L ↦ Real.log (L / c) / L
  have hc_pos : 0 < c := by norm_num [c]
  have hf_eq : Set.EqOn f (fun L ↦ (Real.log L - Real.log c) / L) (Set.Ici (358 / 100)) := by
    intro L hL
    have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
    simp only [f, Real.log_div hL_pos.ne' hc_pos.ne']
  refine (AntitoneOn.congr ?_ hf_eq.symm)
  apply antitoneOn_of_deriv_nonpos (convex_Ici (358 / 100 : ℝ))
  · refine ContinuousOn.div ?_ continuousOn_id fun L hL ↦ (lt_of_lt_of_le (by norm_num) hL).ne'
    refine ContinuousOn.sub ?_ continuousOn_const
    exact Real.continuousOn_log.mono fun L hL ↦ (lt_of_lt_of_le (by norm_num) hL).ne'
  · rw [interior_Ici]
    refine DifferentiableOn.div ?_ differentiableOn_id fun L hL ↦
      (lt_trans (by norm_num) hL).ne'
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    exact Real.differentiableOn_log.mono fun L hL ↦ (lt_trans (by norm_num) hL).ne'
  · rw [interior_Ici]
    intro L hL
    have hL_gt : (358 / 100 : ℝ) < L := hL
    have hL_pos : 0 < L := lt_trans (by norm_num) hL_gt
    have hderiv : HasDerivAt (fun t : ℝ ↦ (Real.log t - Real.log c) / t)
        (((L⁻¹ - 0) * L - (Real.log L - Real.log c) * 1) / L ^ 2) L :=
      ((Real.hasDerivAt_log hL_pos.ne').sub (hasDerivAt_const L (Real.log c))).div
        (hasDerivAt_id L) hL_pos.ne'
    rw [hderiv.deriv]
    have hdiv_gt : Real.exp 1 < L / c := by
      have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      calc Real.exp 1
          < 2.7182818286 := hexp1
        _ < (358 / 100 : ℝ) / c := by norm_num [c]
        _ < L / c := div_lt_div_of_pos_right hL_gt hc_pos
    have hlog_gt : 1 < Real.log L - Real.log c := by
      rw [← Real.log_div hL_pos.ne' hc_pos.ne', ← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hdiv_gt
    have hnum_neg : (L⁻¹ - 0) * L - (Real.log L - Real.log c) * 1 ≤ 0 := by
      rw [sub_zero, inv_mul_cancel₀ hL_pos.ne', mul_one]
      linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_neg (sq_nonneg L)

private lemma log_358_div_126_le : Real.log ((358 / 100 : ℝ) / (63 / 50)) ≤ 1045 / 1000 := by
  have hsum : (358 / 100 : ℝ) / (63 / 50) ≤
      ∑ k ∈ Finset.range 6, (1045 / 1000 : ℝ) ^ k / (k ! : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
    norm_num
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1045 / 1000) 6
  rw [Real.log_le_iff_le_exp (by norm_num)]
  exact hsum.trans hexp

private lemma exp_13_div_358_le : Real.exp ((13 / 10 : ℝ) / (358 / 100)) ≤ 144 / 100 := by
  have h1 : (0 : ℝ) ≤ (13 / 10 : ℝ) / (358 / 100) := by norm_num
  have h2 : (13 / 10 : ℝ) / (358 / 100) ≤ 1 := by norm_num
  have hb := Real.exp_bound' h1 h2 (by decide : 0 < 4)
  have hnum : (∑ m ∈ Finset.range 4, ((13 / 10 : ℝ) / (358 / 100)) ^ m / m !) +
      ((13 / 10 : ℝ) / (358 / 100)) ^ 4 * (4 + 1) / ((4 ! : ℝ) * 4) ≤ 144 / 100 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
    norm_num
  exact hb.trans hnum

private lemma sqrt_mul_189_div_200_pow_lt_one {n : ℕ} (hn : 35 ≤ n) :
    Real.sqrt n * (189 / 200 : ℝ) ^ n < 1 := by
  have hsq : (n : ℝ) * (189 / 200 : ℝ) ^ (2 * n) < 1 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h2 : (189 / 200 : ℝ) ^ 2 ≤ 9 / 10 := by norm_num
      have h5 : (9 / 10 : ℝ) ^ 5 ≤ 3 / 5 := by norm_num
      calc ((35 : ℕ) : ℝ) * (189 / 200 : ℝ) ^ (2 * 35)
          = 35 * (((189 / 200 : ℝ) ^ 2) ^ 5) ^ 7 := by ring
        _ ≤ 35 * ((9 / 10 : ℝ) ^ 5) ^ 7 := by gcongr
        _ ≤ 35 * (3 / 5 : ℝ) ^ 7 := by gcongr
        _ < 1 := by norm_num
    | succ n hn ih =>
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hstep : ((n : ℝ) + 1) / n * (189 / 200 : ℝ) ^ 2 ≤ 1 := by
        have h35 : (35 : ℝ) ≤ n := by exact_mod_cast hn
        have hdiv : ((n : ℝ) + 1) / n ≤ 36 / 35 := by
          rw [div_le_iff₀ hn_pos]
          linarith
        calc ((n : ℝ) + 1) / n * (189 / 200 : ℝ) ^ 2
            ≤ (36 / 35 : ℝ) * (189 / 200 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv (by norm_num)
          _ ≤ 1 := by norm_num
      calc ((n + 1 : ℕ) : ℝ) * (189 / 200 : ℝ) ^ (2 * (n + 1))
          = ((n : ℝ) * (189 / 200 : ℝ) ^ (2 * n)) *
              (((n : ℝ) + 1) / n * (189 / 200 : ℝ) ^ 2) := by
            push_cast
            rw [mul_add, mul_one, pow_add]
            field_simp [hn_pos.ne']
        _ < 1 * 1 := mul_lt_mul_of_nonneg_of_pos ih hstep (by positivity) one_pos
        _ = 1 := one_mul 1
  have hmul_sq : (Real.sqrt n * (189 / 200 : ℝ) ^ n) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul, mul_comm n 2, one_pow]
    exact hsq
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hmul_sq

private lemma bell_lt_berendTassa_of_ge_35 {n : ℕ} (hn : 35 ≤ n) :
    (n.bell : ℝ) < (0.792 * n / Real.log (n + 1)) ^ n := by
  set L : ℝ := Real.log (n + 1)
  have hL : (358 / 100 : ℝ) < L := log_succ_gt_358 hn
  have hL_pos : 0 < L := lt_trans (by norm_num) hL
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h35 : (35 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio_ge : (63 / 50 : ℝ) * (n + 1) ≤ (13 / 10 : ℝ) * n := by linarith
  have hexpL : Real.exp L = (n : ℝ) + 1 := Real.exp_log (by positivity)
  have harg_ge : (63 / 50 : ℝ) * Real.exp L / L ≤ (13 / 10 : ℝ) * n / L := by
    rw [hexpL]
    exact div_le_div_of_nonneg_right hratio_ge hL_pos.le
  set x : ℝ := Real.log (1.3 * n / L)
  have hx_ge : L * (1 - (1045 / 1000 : ℝ) / (358 / 100)) ≤ x := by
    have hlog_ge : Real.log ((63 / 50 : ℝ) * Real.exp L / L) ≤ x := by
      simp only [x]
      rw [show (1.3 : ℝ) = 13 / 10 by norm_num]
      exact Real.log_le_log (by positivity) harg_ge
    have hsplit : Real.log ((63 / 50 : ℝ) * Real.exp L / L) =
        L - Real.log (L / (63 / 50)) := by
      rw [show (63 / 50 : ℝ) * Real.exp L / L = Real.exp L / (L / (63 / 50)) by
        field_simp]
      rw [Real.log_div (Real.exp_pos L).ne' (by positivity), Real.log_exp]
    have hf_le : Real.log (L / (63 / 50)) / L ≤
        Real.log ((358 / 100 : ℝ) / (63 / 50)) / (358 / 100) :=
      log_div_126_div_antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hL.le) hL.le
    have hf_bound : Real.log (L / (63 / 50)) / L ≤ (1045 / 1000 : ℝ) / (358 / 100) :=
      hf_le.trans (div_le_div_of_nonneg_right log_358_div_126_le (by norm_num))
    have hmul_le : Real.log (L / (63 / 50)) ≤ (1045 / 1000 : ℝ) / (358 / 100) * L :=
      (div_le_iff₀ hL_pos).mp hf_bound
    linarith [hsplit, hlog_ge, hmul_le]
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
  have hL_div_x : L / x ≤ 1 / (1 - (1045 / 1000 : ℝ) / (358 / 100)) := by
    have hmul : L * (1 - (1045 / 1000 : ℝ) / (358 / 100)) ≤ x := hx_ge
    rw [div_le_div_iff₀ hx_pos (by norm_num)]
    linarith
  have hsaddle := bell_le_factorial_mul_exp_div_pow n hx_pos
  have hstirling := factorial_le_exp_mul_sqrt_mul_div_pow (show 1 ≤ n by omega)
  have hexpx : Real.exp x = 1.3 * n / L := Real.exp_log (by positivity)
  have hexp_split : Real.exp (Real.exp x - 1) =
      (Real.exp 1)⁻¹ * (Real.exp (1.3 / L)) ^ n := by
    rw [hexpx, sub_eq_add_neg, Real.exp_add, Real.exp_neg, mul_comm (Real.exp (1.3 * n / L)),
      ← Real.exp_nat_mul]
    congr 2
    ring
  have hexp_13L : Real.exp (1.3 / L) ≤ 144 / 100 := by
    have hle : 1.3 / L ≤ (13 / 10 : ℝ) / (358 / 100) := by
      rw [show (1.3 : ℝ) = 13 / 10 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL.le
    exact (Real.exp_le_exp.mpr hle).trans exp_13_div_358_le
  have hexp1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hr_le : Real.exp (1.3 / L) / (0.792 * Real.exp 1) * (L / x) ≤ 189 / 200 := by
    have hden_gt : 0.792 * (2.7182818283 : ℝ) < 0.792 * Real.exp 1 :=
      mul_lt_mul_of_pos_left hexp1_gt (by norm_num)
    have hinv_le : (0.792 * Real.exp 1)⁻¹ ≤ (0.792 * (2.7182818283 : ℝ))⁻¹ :=
      inv_anti₀ (by norm_num) hden_gt.le
    have h1 : Real.exp (1.3 / L) / (0.792 * Real.exp 1) ≤
        (144 / 100 : ℝ) / (0.792 * (2.7182818283 : ℝ)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul hexp_13L hinv_le (by positivity) (by norm_num)
    have h2 : Real.exp (1.3 / L) / (0.792 * Real.exp 1) * (L / x) ≤
        ((144 / 100 : ℝ) / (0.792 * (2.7182818283 : ℝ))) *
          (1 / (1 - (1045 / 1000 : ℝ) / (358 / 100))) :=
      mul_le_mul h1 hL_div_x (by positivity) (by positivity)
    exact h2.trans (by norm_num)
  have hcombine : (n.bell : ℝ) ≤
      (Real.sqrt n * (189 / 200 : ℝ) ^ n) * (0.792 * n / L) ^ n := by
    have h0 : (n.bell : ℝ) ≤ (n ! : ℝ) * Real.exp (Real.exp x - 1) / x ^ n := hsaddle
    have h1 : (n ! : ℝ) * Real.exp (Real.exp x - 1) / x ^ n ≤
        (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) *
          ((Real.exp 1)⁻¹ * (Real.exp (1.3 / L)) ^ n) / x ^ n := by
      rw [← hexp_split]
      gcongr
    have h2 : (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) *
          ((Real.exp 1)⁻¹ * (Real.exp (1.3 / L)) ^ n) / x ^ n =
        Real.sqrt n * (Real.exp (1.3 / L) / (0.792 * Real.exp 1) * (L / x)) ^ n *
          (0.792 * n / L) ^ n := by
      simp only [div_pow, mul_pow]
      field_simp [Real.exp_ne_zero, hx_pos.ne', hL_pos.ne']
    have h3 : (Real.exp (1.3 / L) / (0.792 * Real.exp 1) * (L / x)) ^ n ≤
        (189 / 200 : ℝ) ^ n :=
      pow_le_pow_left₀ (by positivity) hr_le n
    calc (n.bell : ℝ)
        ≤ Real.sqrt n * (Real.exp (1.3 / L) / (0.792 * Real.exp 1) * (L / x)) ^ n *
            (0.792 * n / L) ^ n := h0.trans (h1.trans_eq h2)
      _ ≤ Real.sqrt n * (189 / 200 : ℝ) ^ n * (0.792 * n / L) ^ n := by
          gcongr
  have hpos_rhs : 0 < (0.792 * n / L) ^ n := pow_pos (by positivity) n
  calc (n.bell : ℝ)
      ≤ (Real.sqrt n * (189 / 200 : ℝ) ^ n) * (0.792 * n / L) ^ n := hcombine
    _ < 1 * (0.792 * n / L) ^ n :=
        mul_lt_mul_of_pos_right (sqrt_mul_189_div_200_pow_lt_one hn) hpos_rhs
    _ = (0.792 * n / Real.log (n + 1)) ^ n := one_mul _

/-! ### Fast dynamic programming and certified small-$n$ bounds ($1 \le n \le 34$) -/

private def pascalNext (r : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: r) (r ++ [0])

private lemma pascalNext_length (r : List ℕ) :
    (pascalNext r).length = r.length + 1 := by
  simp [pascalNext]

private lemma pascalNext_getD (r : List ℕ) (n : ℕ) (hlen : r.length = n + 1)
    (hr : ∀ k, r.getD k 0 = n.choose k) (k : ℕ) :
    (pascalNext r).getD k 0 = (n + 1).choose k := by
  cases k with
  | zero =>
    cases r with
    | nil => simp at hlen
    | cons a t =>
      have h0 : a = n.choose 0 := by simpa using hr 0
      simp [pascalNext, h0]
  | succ k =>
    simp only [pascalNext, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    by_cases hk : k < r.length
    · have hk1 : k + 1 < (r ++ [0]).length := by simp; omega
      rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hk]
      by_cases hkn : k + 1 < r.length
      · have h1 := hr k
        have h2 := hr (k + 1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkn, Option.getD_some] at h2
        rw [List.getElem?_append_left hkn, List.getElem?_eq_getElem hkn]
        simp [h1, h2, Nat.choose_succ_succ]
      · have hkn_eq : k = n := by omega
        have h1 := hr k
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at h1
        rw [List.getElem?_append_right (by omega), show k + 1 - r.length = 0 by omega]
        simp only [List.getElem?_cons_zero, Option.getD_some, add_zero]
        rw [h1, hkn_eq, Nat.choose_self, Nat.choose_self]
    · have hk_ge : r.length ≤ k := by omega
      have hnone1 : r[k]? = none := List.getElem?_eq_none hk_ge
      rw [List.getElem?_cons_succ, hnone1]
      simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

private def dotProd (xs ys : List ℕ) : ℕ :=
  (List.zipWith (· * ·) xs ys).sum

private lemma dotProd_eq_sum (xs ys : List ℕ) (n : ℕ)
    (hx : xs.length = n + 1) (hy : ys.length = n + 1) :
    dotProd xs ys = ∑ i ∈ Finset.range (n + 1), xs.getD i 0 * ys.getD i 0 := by
  induction n generalizing xs ys with
  | zero =>
    rcases xs with _ | ⟨x, _ | _⟩ <;> rcases ys with _ | ⟨y, _ | _⟩ <;> simp_all [dotProd]
  | succ n ih =>
    rcases xs with _ | ⟨x, xs'⟩ <;> rcases ys with _ | ⟨y, ys'⟩
    · simp at hx
    · simp at hx
    · simp at hy
    · simp only [List.length_cons, Nat.succ.injEq] at hx hy
      rw [dotProd, List.zipWith_cons_cons, List.sum_cons, ← dotProd, ih xs' ys' hx hy]
      symm
      rw [Finset.sum_range_succ']
      simp [add_comm]

private def bellDP : ℕ → List ℕ × List ℕ
  | 0 => ([1], [1])
  | n + 1 =>
    let st := bellDP n
    ((dotProd st.2 st.1) :: st.1, pascalNext st.2)

private lemma bellDP_spec (n : ℕ) :
    (bellDP n).1.length = n + 1 ∧ (bellDP n).2.length = n + 1 ∧
      (∀ j ≤ n, (bellDP n).1.getD j 0 = (n - j).bell) ∧
      (∀ k, (bellDP n).2.getD k 0 = n.choose k) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0; simp [bellDP]
    · intro k
      cases k <;> simp [bellDP]
  | succ n ih =>
    rcases ih with ⟨hl1, hl2, hb, hc⟩
    have hdot : dotProd (bellDP n).2 (bellDP n).1 = (n + 1).bell := by
      rw [dotProd_eq_sum _ _ n hl2 hl1, Nat.bell_succ, ← Nat.range_succ_eq_Iic]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hc i, hb i hin]
    refine ⟨by simp [bellDP, hl1], by simpa [bellDP, hl2] using pascalNext_length (bellDP n).2,
        ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [bellDP, hdot]
      | succ j =>
        simpa [bellDP, Nat.succ_sub_succ_eq_sub] using hb j (by omega)
    · intro k
      simpa [bellDP] using pascalNext_getD (bellDP n).2 n hl2 hc k

private def bellTable34 : List ℕ :=
  (bellDP 34).1.reverse

private lemma bellTable34_getD {n : ℕ} (hn : n ≤ 34) : bellTable34.getD n 0 = n.bell := by
  obtain ⟨hl1, _, hb, _⟩ := bellDP_spec 34
  have hlt : n < (bellDP 34).1.length := by omega
  have hrev : bellTable34.getD n 0 = (bellDP 34).1.getD (34 - n) 0 := by
    simp only [bellTable34, List.getD_eq_getElem?_getD, List.getElem?_reverse hlt, hl1]
  rw [hrev, hb (34 - n) (by omega), Nat.sub_sub_self hn]

private def smallBound : ℕ → ℕ × ℕ
  | 1 => (7, 10)
  | 2 => (11, 10)
  | 3 => (347, 250)
  | 4 => (3219, 2000)
  | 5 => (359, 200)
  | 6 => (39, 20)
  | 7 => (21, 10)
  | 8 => (11, 5)
  | 9 => (47, 20)
  | 10 => (12, 5)
  | 11 => (5, 2)
  | 12 => (13, 5)
  | 13 => (27, 10)
  | 14 | 15 => (14, 5)
  | 16 | 17 => (29, 10)
  | 18 | 19 => (3, 1)
  | 20 | 21 => (31, 10)
  | 22 | 23 => (16, 5)
  | 24 | 25 | 26 => (33, 10)
  | 27 | 28 => (17, 5)
  | 29 | 30 | 31 | 32 => (7, 2)
  | 33 | 34 => (18, 5)
  | _ => (1, 1)

private def expPartialScaled (p q : ℕ) : ℕ :=
  (List.range 10).foldl (fun acc j ↦ acc + p ^ j * q ^ (9 - j) * (Nat.factorial 9 / j !)) 0

private def checkSmallEntry (b n : ℕ) : Bool :=
  let p := (smallBound n).1
  let q := (smallBound n).2
  decide (0 < p) && decide (0 < q) &&
    decide ((n + 1) * q ^ 9 * Nat.factorial 9 < expPartialScaled p q) &&
    decide (b * (125 * p) ^ n < (99 * n * q) ^ n)

private lemma smallBounds_all_ok :
    (List.zipWith (fun i b ↦ checkSmallEntry b (i + 1))
      (List.range 34) (bellTable34.drop 1)).all id = true := by
  decide

private lemma list_map_range_sum (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma expPartialScaled_eq (p q : ℕ) :
    expPartialScaled p q =
      ∑ j ∈ Finset.range 10, p ^ j * q ^ (9 - j) * (Nat.factorial 9 / j !) := by
  have hfold : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc j ↦ acc + p ^ j * q ^ (9 - j) * (Nat.factorial 9 / j !)) init =
        init + (l.map fun j ↦ p ^ j * q ^ (9 - j) * (Nat.factorial 9 / j !)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega
  rw [expPartialScaled, hfold, zero_add, list_map_range_sum]

private lemma bell_lt_berendTassa_of_le_34 {n : ℕ} (hn1 : 1 ≤ n) (hn34 : n ≤ 34) :
    (n.bell : ℝ) < (0.792 * n / Real.log (n + 1)) ^ n := by
  have hok := smallBounds_all_ok
  rw [List.all_eq_true] at hok
  have hlen_tbl : bellTable34.length = 35 := by
    simp [bellTable34, (bellDP_spec 34).1]
  have hzip_len : (List.zipWith (fun i b ↦ checkSmallEntry b (i + 1))
      (List.range 34) (bellTable34.drop 1)).length = 34 := by
    rw [List.length_zipWith, List.length_range, List.length_drop, hlen_tbl]
    omega
  have hmem := hok _ (List.getElem_mem (by rw [hzip_len]; omega :
    n - 1 < (List.zipWith (fun i b ↦ checkSmallEntry b (i + 1))
      (List.range 34) (bellTable34.drop 1)).length))
  rw [List.getElem_zipWith, List.getElem_range] at hmem
  have hget : (bellTable34.drop 1)[n - 1]'(by rw [List.length_drop, hlen_tbl]; omega) =
      bellTable34.getD n 0 := by
    have hlt : n < bellTable34.length := by omega
    rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp [show 1 + (n - 1) = n by omega]
  rw [hget, bellTable34_getD hn34, show n - 1 + 1 = n by omega] at hmem
  simp only [id_eq, checkSmallEntry, Bool.and_eq_true, decide_eq_true_eq] at hmem
  rcases hmem with ⟨⟨⟨hp_pos, hq_pos⟩, hexp_nat⟩, hbell_nat⟩
  set p : ℕ := (smallBound n).1
  set q : ℕ := (smallBound n).2
  have hp_r : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  have hq_r : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  have hcast_exp : ((n + 1 : ℕ) : ℝ) * (q : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) <
      (expPartialScaled p q : ℝ) := by exact_mod_cast hexp_nat
  have hsum_cast : (expPartialScaled p q : ℝ) =
      (q : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) *
        ∑ j ∈ Finset.range 10, ((p : ℝ) / q) ^ j / (j ! : ℝ) := by
    rw [expPartialScaled_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj9 : j ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdvd : j ! ∣ Nat.factorial 9 := Nat.factorial_dvd_factorial hj9
    have hj0 : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j.factorial_ne_zero)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_div hdvd hj0, div_pow]
    have hq9 : (q : ℝ) ^ 9 = (q : ℝ) ^ (9 - j) * (q : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj9]
    rw [hq9]
    field_simp [hq_r.ne', hj0]
  have hfac9_pos : (0 : ℝ) < (q : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) := by positivity
  have hlt_sum : (n : ℝ) + 1 < ∑ j ∈ Finset.range 10, ((p : ℝ) / q) ^ j / (j ! : ℝ) := by
    rw [hsum_cast] at hcast_exp
    have hcast_exp' : (q : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) * ((n : ℝ) + 1) <
        (q : ℝ) ^ 9 * (Nat.factorial 9 : ℝ) *
          ∑ j ∈ Finset.range 10, ((p : ℝ) / q) ^ j / (j ! : ℝ) := by
      push_cast at hcast_exp
      linarith
    exact lt_of_mul_lt_mul_left hcast_exp' hfac9_pos.le
  have hlt_exp : (n : ℝ) + 1 < Real.exp ((p : ℝ) / q) :=
    hlt_sum.trans_le (Real.sum_le_exp_of_nonneg (by positivity) 10)
  have hlog_lt : Real.log ((n : ℝ) + 1) < (p : ℝ) / q := by
    rw [← Real.log_exp ((p : ℝ) / q)]
    exact Real.log_lt_log (by positivity) hlt_exp
  have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by
    have hn1_r : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
    exact Real.log_pos hn1_r
  have hcast_bell : (n.bell : ℝ) * (125 * (p : ℝ)) ^ n < (99 * (n : ℝ) * q) ^ n := by
    exact_mod_cast hbell_nat
  have hdiv_bell : (n.bell : ℝ) < (0.792 * n / ((p : ℝ) / q)) ^ n := by
    have hden_pos : 0 < (125 * (p : ℝ)) ^ n := by positivity
    rw [← lt_div_iff₀ hden_pos, ← div_pow] at hcast_bell
    convert hcast_bell using 2
    norm_num
    field_simp [hp_r.ne', hq_r.ne']
  have hbase_lt : 0.792 * n / ((p : ℝ) / q) < 0.792 * n / Real.log (n + 1) := by
    have hnum_pos : (0 : ℝ) < 0.792 * n := by positivity
    exact div_lt_div_of_pos_left hnum_pos hlog_pos hlog_lt
  have hpow_lt : (0.792 * n / ((p : ℝ) / q)) ^ n ≤ (0.792 * n / Real.log (n + 1)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase_lt.le n
  exact hdiv_bell.trans_le hpow_lt

/-- Berend--Tassa non-asymptotic upper bound for Bell numbers: for every integer $n \ge 1$,
$B_n < \left(\frac{0.792\, n}{\ln(n + 1)}\right)^n$. -/
theorem bell_lt_berendTassa {n : ℕ} (hn : 1 ≤ n) :
    (n.bell : ℝ) < (0.792 * n / Real.log (n + 1)) ^ n := by
  rcases le_or_gt n 34 with hn34 | hn35
  · exact bell_lt_berendTassa_of_le_34 hn hn34
  · exact bell_lt_berendTassa_of_ge_35 hn35

/-- Concrete Berend--Tassa witness at $n = 4$ ($B_4 = 15$):
$15 < (0.792 \cdot 4 / \ln 5)^4$. -/
theorem bell_lt_berendTassa_four :
    (15 : ℝ) < (0.792 * 4 / Real.log 5) ^ 4 := by
  have hbell4 : Nat.bell 4 = 15 := by
    rw [← bellTable34_getD (by decide : 4 ≤ 34)]
    decide
  have h := bell_lt_berendTassa (by decide : 1 ≤ 4)
  rw [hbell4] at h
  norm_num at h ⊢
  exact h

/-- Concrete Berend--Tassa witness at $n = 9$ ($B_9 = 21147$):
$21147 < (0.792 \cdot 9 / \ln 10)^9$. -/
theorem bell_lt_berendTassa_nine :
    (21147 : ℝ) < (0.792 * 9 / Real.log 10) ^ 9 := by
  have hbell9 : Nat.bell 9 = 21147 := by
    rw [← bellTable34_getD (by decide : 9 ≤ 34)]
    decide
  have h := bell_lt_berendTassa (by decide : 1 ≤ 9)
  rw [hbell9] at h
  norm_num at h ⊢
  exact h

/-- Sharpness of the hypothesis $n \ge 1$ at $n = 0$ for both
`Nat.bell_lt_berendTassa` and `Nat.factorial_le_exp_mul_sqrt_mul_div_pow`. -/
theorem bell_berendTassa_sharpness_zero :
    ((0 : ℕ).bell : ℝ) = (0.792 * (0 : ℕ) / Real.log ((0 : ℕ) + 1)) ^ 0 ∧
      ¬((0 : ℕ).bell : ℝ) < (0.792 * (0 : ℕ) / Real.log ((0 : ℕ) + 1)) ^ 0 ∧
      ¬(((0 : ℕ)! : ℝ) ≤ Real.exp 1 * Real.sqrt (0 : ℕ) * ((0 : ℕ) / Real.exp 1) ^ 0) := by
  refine ⟨by simp, by simp, by simp⟩

end Nat

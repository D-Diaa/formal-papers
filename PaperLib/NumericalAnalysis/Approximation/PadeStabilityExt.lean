module

public import PaperLib.NumericalAnalysis.Approximation.ExpRationalOrder
public import PaperLib.NumericalAnalysis.Approximation.PadeExp
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exponential Padé Remainder, Reverse Bessel Polynomials, Lam–Chung Bound, and Stability

Integral remainder representation for `[k/m]` exponential Padé approximants $p_{k,m}(z) /
q_{k,m}(z)$ to $e^z$, reverse Bessel polynomials $\theta_n(z)$ with their three-term and
differential recurrences, the Lam–Chung imaginary-axis error bound `‖p_{n,n}(iy)/q_{n,n}(iy) -
e^{iy}‖ ≤ (n!)^2 |y|^{2n+1} / ((2n)!(2n+1)!)`, strict right-half-plane localization of the
diagonal Padé poles, coprimality of $(p_{k,m}, q_{k,m})$, Padé uniqueness, and the leading
`[z^{2n+1}]` error asymptotic.

## Main declarations

* `Polynomial.aeval_padeExpDenom_mul_exp_sub_padeExpNum`: exact integral remainder formula
  $q_{k,m}(z) e^z - p_{k,m}(z) =
    \frac{(-1)^m}{(k+m)!} z^{k+m+1} \int_0^1 t^m (1-t)^k e^{tz}\,\mathrm{d}t$.
* `Polynomial.integral_pow_mul_one_sub_pow`: Beta integral evaluation
  $\int_0^1 t^m (1-t)^k\,\mathrm{d}t = m!\,k! / (m+k+1)!$.
* `Polynomial.norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_le_of_re_nonpos`,
  `Polynomial.norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_imag`: remainder norm bounds for
  $\mathrm{Re}(z) \le 0$ and on $i\mathbb{R}$.
* `Polynomial.reverseBesselPoly`, `Polynomial.padeExpDenom_diag_eq_reverseBesselPoly`,
  `Polynomial.reverseBesselPoly_succ_succ`, `Polynomial.reverseBesselPoly_sub_two_mul_derivative`:
  reverse Bessel polynomials $\theta_n(z) = \frac{(2n)!}{n!} p_{n,n}(z)$ and their recurrences.
* `Polynomial.one_le_norm_aeval_imaginary_padeExpDenom_diag`,
  `Polynomial.aeval_imaginary_padeExpDenom_diag_ne_zero`,
  `Polynomial.norm_aeval_div_padeExp_diag_sub_exp_imag_le`: Lam–Chung imaginary-axis lower bound
  $1 \le |q_{n,n}(iy)|$ and uniform error bound on $i\mathbb{R}$.
* `Polynomial.re_pos_of_aeval_padeExpDenom_diag_eq_zero`,
  `Polynomial.re_neg_of_aeval_padeExpNum_diag_eq_zero`: strict right-half-plane localization of
  diagonal Padé poles and left-half-plane localization of zeros.
* `Polynomial.isCoprime_padeExpNum_padeExpDenom`,
  `Polynomial.eq_C_mul_padeExp_of_isExpRationalOrder`,
  `Polynomial.isBigO_exp_sub_aeval_div_padeExp_diag`: coprimality, uniqueness, and `[z^{2n+1}]`
  error asymptotic.
* `Polynomial.not_one_le_norm_aeval_padeExpDenom_diag_one`: sharpness witness showing the
  imaginary-axis hypothesis is essential for `1 ≤ ‖aeval z (padeExpDenom n n)‖`.
-/

@[expose] public section

namespace Polynomial

open PaperLib.NumericalAnalysis.Approximation
open scoped Nat Topology BigOperators

/-! ### Exact integral remainder for `[k/m]` exponential Padé approximants -/

section IntegralRemainder

private lemma neg_X_pow_eq (i : ℕ) : (-X : ℚ[X]) ^ i = C ((-1 : ℚ) ^ i) * X ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, ih, map_mul, map_neg, map_one]
    ring

private lemma one_sub_X_pow_eq_sum (k : ℕ) :
    (1 - X : ℚ[X]) ^ k =
      ∑ i ∈ Finset.range (k + 1), C ((-1 : ℚ) ^ i * (k.choose i : ℚ)) * X ^ i := by
  have hpow := (Commute.one_right (-X : ℚ[X])).add_pow k
  rw [sub_eq_add_neg, add_comm (1 : ℚ[X]) (-X), hpow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, neg_X_pow_eq, ← C_eq_natCast, C_mul]
  ring

private lemma X_pow_mul_one_sub_pow_coeff (m k j : ℕ) :
    ((X ^ m * (1 - X) ^ k : ℚ[X]).coeff j) =
      if m ≤ j ∧ j ≤ k + m then
        (-1 : ℚ) ^ (j - m) * (k.choose (j - m) : ℚ)
      else 0 := by
  rw [one_sub_X_pow_eq_sum, Finset.mul_sum]
  simp_rw [mul_left_comm (X ^ m) (C _), ← pow_add]
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single (j - m)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hne
      rw [ite_eq_right (by omega)]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_right (by omega)]

private lemma natDegree_X_pow_mul_one_sub_pow_le (m k : ℕ) :
    (X ^ m * (1 - X) ^ k : ℚ[X]).natDegree ≤ k + m := by
  refine (natDegree_mul_le).trans ?_
  have h1 : (X ^ m : ℚ[X]).natDegree ≤ m := natDegree_X_pow_le m
  have h2 : ((1 - X : ℚ[X]) ^ k).natDegree ≤ k :=
    (natDegree_pow_le).trans (by
      have hsub : (1 - X : ℚ[X]).natDegree ≤ 1 := by compute_degree!
      exact (Nat.mul_le_mul_left k hsub).trans (by omega))
  omega

private lemma neg_one_pow_mul_self_sub {a b : ℕ} (h : b ≤ a) :
    (-1 : ℚ) ^ a * (-1 : ℚ) ^ (a - b) = (-1 : ℚ) ^ b := by
  rw [← pow_add, show a + (a - b) = 2 * (a - b) + b by omega, pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_mul_eval_zero_iterate_derivative (m k j : ℕ) (hj : j ≤ k + m) :
    (-1 : ℚ) ^ j * (derivative^[j] (X ^ m * (1 - X) ^ k : ℚ[X])).eval 0 =
      (-1 : ℚ) ^ m * ((k + m)! : ℚ) * padeExpOmega m k (k + m - j) := by
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, X_pow_mul_one_sub_pow_coeff]
  by_cases hm : m ≤ j
  · rw [ite_eq_left ⟨hm, hj⟩]
    have hkm : k + m - j ≤ k := by omega
    have hch_symm : k.choose (j - m) = k.choose (k + m - j) := by
      have hjm : j - m ≤ k := by omega
      rw [← Nat.choose_symm hjm, show k - (j - m) = k + m - j by omega]
    rw [padeExpOmega_def, ite_eq_left hkm, show m + k - (k + m - j) = j by omega, hch_symm]
    have hfac : ((k + m)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow := neg_one_pow_mul_self_sub hm
    rw [show m + k = k + m by omega]
    calc (-1 : ℚ) ^ j * ((j ! : ℚ) * ((-1 : ℚ) ^ (j - m) * (k.choose (k + m - j) : ℚ)))
        = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (j - m)) * (j ! : ℚ) * (k.choose (k + m - j) : ℚ) := by
          ring
      _ = (-1 : ℚ) ^ m * (j ! : ℚ) * (k.choose (k + m - j) : ℚ) := by rw [hpow]
      _ = (-1 : ℚ) ^ m * ((k + m)! : ℚ) *
            ((k.choose (k + m - j) : ℚ) * (j ! : ℚ) / ((k + m)! : ℚ)) := by
          field_simp [hfac]
  · rw [ite_eq_right (fun h ↦ hm h.1), padeExpOmega_of_gt (by omega)]
    ring

private lemma iterate_derivative_comp_one_sub (P : ℚ[X]) :
    ∀ j : ℕ, derivative^[j] (P.comp (1 - X)) = C ((-1 : ℚ) ^ j) * (derivative^[j] P).comp (1 - X)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_derivative_comp_one_sub P j, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, derivative_sub, derivative_one, derivative_X, zero_sub, pow_succ]
    simp only [C_mul, C_neg, C_1]
    ring

private lemma neg_one_pow_mul_eval_one_iterate_derivative (m k j : ℕ) (hj : j ≤ k + m) :
    (-1 : ℚ) ^ j * (derivative^[j] (X ^ m * (1 - X) ^ k : ℚ[X])).eval 1 =
      (-1 : ℚ) ^ m * (-1 : ℚ) ^ (k + m - j) * ((k + m)! : ℚ) * padeExpOmega k m (k + m - j) := by
  let U : ℚ[X] := X ^ m * (1 - X) ^ k
  let V : ℚ[X] := X ^ k * (1 - X) ^ m
  have hcomp : U.comp (1 - X) = V := by
    simp [U, V, mul_comm]
  have hev : (derivative^[j] V).eval 0 =
      (-1 : ℚ) ^ j * (derivative^[j] U).eval 1 := by
    have h0 := congrArg (eval 0) (iterate_derivative_comp_one_sub U j)
    rw [hcomp, eval_mul, eval_C, eval_comp, eval_sub, eval_one, eval_X, sub_zero] at h0
    exact h0
  have hS := neg_one_pow_mul_eval_zero_iterate_derivative k m j (by omega)
  change (-1 : ℚ) ^ j * (derivative^[j] V).eval 0 =
      (-1 : ℚ) ^ k * ((m + k)! : ℚ) * padeExpOmega k m (m + k - j) at hS
  rw [hev] at hS
  have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hS' : (derivative^[j] U).eval 1 =
      (-1 : ℚ) ^ k * ((k + m)! : ℚ) * padeExpOmega k m (k + m - j) := by
    rw [show m + k = k + m by omega] at hS
    linear_combination hS - (derivative^[j] U).eval 1 * hsq
  rw [show (X ^ m * (1 - X) ^ k : ℚ[X]) = U from rfl, hS']
  have hpow : (-1 : ℚ) ^ j * (-1 : ℚ) ^ k = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (k + m - j) := by
    calc (-1 : ℚ) ^ j * (-1 : ℚ) ^ k
        = (-1 : ℚ) ^ (j + k) := (pow_add _ _ _).symm
      _ = (-1 : ℚ) ^ (m + (k + m - j)) * (-1 : ℚ) ^ (2 * j) := by
          rw [← pow_add, show m + (k + m - j) + 2 * j = 2 * m + (j + k) by omega,
            pow_add (a := (-1 : ℚ)) (2 * m) (j + k), pow_mul]
          norm_num
      _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (k + m - j) := by
          rw [pow_add, pow_mul]; norm_num
  calc (-1 : ℚ) ^ j * ((-1 : ℚ) ^ k * ((k + m)! : ℚ) * padeExpOmega k m (k + m - j))
      = ((-1 : ℚ) ^ j * (-1 : ℚ) ^ k) * ((k + m)! : ℚ) * padeExpOmega k m (k + m - j) := by ring
    _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ (k + m - j) * ((k + m)! : ℚ) *
          padeExpOmega k m (k + m - j) := by rw [hpow]

private lemma sum_aeval_sub_eq_reverse_sum (N : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (N + 1), f (N - j)) = ∑ r ∈ Finset.range (N + 1), f r := by
  let e : Fin (N + 1) ≃ Fin (N + 1) :=
    { toFun := fun j ↦ ⟨N - j.1, by omega⟩
      invFun := fun j ↦ ⟨N - j.1, by omega⟩
      left_inv := fun j ↦ Fin.ext (by dsimp; omega)
      right_inv := fun j ↦ Fin.ext (by dsimp; omega) }
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp e (fun j : Fin (N + 1) ↦ f j.1)

private lemma aeval_rat_eval_rat (P : ℚ[X]) (q : ℚ) :
    aeval (q : ℂ) P = algebraMap ℚ ℂ (P.eval q) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp only [map_add, eval_add, ihP, ihQ]
  | monomial n c => simp [eq_ratCast]

/-- **Exact integral remainder for exponential Padé approximants**: for all `k, m : ℕ` and
`z : ℂ`,
`q_{k,m}(z) * exp z - p_{k,m}(z) =
  (-1)^m / (k + m)! * z^(k + m + 1) * ∫ t in 0..1, t^m * (1 - t)^k * exp (t * z)`. -/
theorem aeval_padeExpDenom_mul_exp_sub_padeExpNum (k m : ℕ) (z : ℂ) :
    aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m) =
      (-1 : ℂ) ^ m / ((k + m)! : ℂ) * z ^ (k + m + 1) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z) := by
  let U : ℚ[X] := X ^ m * (1 - X) ^ k
  let G : ℝ → ℂ := fun t ↦
    ∑ j ∈ Finset.range (k + m + 1),
      (-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (t : ℂ) (derivative^[j] U) *
        Complex.exp ((t : ℂ) * z)
  have hpoly_deriv : ∀ (P : ℚ[X]) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ aeval (s : ℂ) P) (aeval (t : ℂ) P.derivative) t := fun P t ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ aeval w P) (aeval (t : ℂ) P.derivative) (t : ℂ) := by
      simpa only [aeval_def, eval_map, derivative_map] using
        (P.map (algebraMap ℚ ℂ)).hasDerivAt (t : ℂ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      HasDerivAt.ofReal_comp (hasDerivAt_id t)
    simpa only [Function.comp_def, smul_eq_mul, one_mul] using h1.scomp t h2
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ Complex.exp ((s : ℂ) * z)) (z * Complex.exp ((t : ℂ) * z)) t :=
    fun t ↦ by
      have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
        HasDerivAt.ofReal_comp (hasDerivAt_id t)
      have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using h2.mul_const z
      simpa only [Function.comp_def, smul_eq_mul, mul_comm] using
        (Complex.hasDerivAt_exp ((t : ℂ) * z)).scomp t hd
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G
        (z ^ (k + m + 1) * ((t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z))) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range (k + m + 1),
        HasDerivAt
          (fun s : ℝ ↦ (-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (s : ℂ) (derivative^[j] U) *
            Complex.exp ((s : ℂ) * z))
          (((-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (t : ℂ) (derivative^[j + 1] U) +
            (-1 : ℂ) ^ j * z ^ (k + m - j + 1) * aeval (t : ℂ) (derivative^[j] U)) *
            Complex.exp ((t : ℂ) * z)) t := fun j _ ↦ by
      have hp := ((hpoly_deriv (derivative^[j] U) t).const_mul
        ((-1 : ℂ) ^ j * z ^ (k + m - j))).mul (hexp_deriv t)
      rw [Function.iterate_succ_apply']
      convert hp using 1
      ring
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    let B : ℕ → ℂ := fun j ↦
      (-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (t : ℂ) (derivative^[j + 1] U)
    let D : ℕ → ℂ := fun j ↦
      (-1 : ℂ) ^ j * z ^ (k + m - j + 1) * aeval (t : ℂ) (derivative^[j] U)
    have hsplit : (∑ j ∈ Finset.range (k + m + 1), B j) + ∑ j ∈ Finset.range (k + m + 1), D j =
        B (k + m) + D 0 + ∑ j ∈ Finset.range (k + m), (B j + D (j + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_add_distrib]
      ring
    have hB_last : B (k + m) = 0 := by
      have hdeg : U.natDegree < k + m + 1 :=
        (natDegree_X_pow_mul_one_sub_pow_le m k).trans_lt (Nat.lt_succ_self _)
      simp only [B]
      rw [iterate_derivative_eq_zero hdeg, map_zero, mul_zero]
    have hcancel : ∀ j ∈ Finset.range (k + m), B j + D (j + 1) = 0 := fun j hj ↦ by
      have hj_lt : j < k + m := Finset.mem_range.mp hj
      dsimp only [B, D]
      rw [show j + 1 = 1 + j by omega, show k + m - (1 + j) + 1 = k + m - j by omega,
        pow_add, pow_one]
      ring
    have hD0 : D 0 = z ^ (k + m + 1) * ((t : ℂ) ^ m * (1 - (t : ℂ)) ^ k) := by
      simp [D, U]
    change ((∑ j ∈ Finset.range (k + m + 1), B j) + ∑ j ∈ Finset.range (k + m + 1), D j) *
        Complex.exp ((t : ℂ) * z) = _
    rw [hsplit, hB_last, Finset.sum_eq_zero hcancel, add_zero, zero_add, hD0]
    ring
  have hint_cont : Continuous fun t : ℝ ↦
      z ^ (k + m + 1) * ((t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
    (hint_cont.intervalIntegrable 0 1)
  have hG0 : G 0 = (-1 : ℂ) ^ m * ((k + m)! : ℂ) * aeval z (padeExpNum k m) := by
    simp only [G, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    have hterm : ∀ j ∈ Finset.range (k + m + 1),
        (-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (0 : ℂ) (derivative^[j] U) =
          (-1 : ℂ) ^ m * ((k + m)! : ℂ) *
            ((padeExpOmega m k (k + m - j) : ℂ) * z ^ (k + m - j)) := fun j hj ↦ by
      have hj_le : j ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrat := congrArg (algebraMap ℚ ℂ)
        (neg_one_pow_mul_eval_zero_iterate_derivative m k j hj_le)
      have hev0 : aeval (0 : ℂ) (derivative^[j] U) =
          algebraMap ℚ ℂ ((derivative^[j] U).eval 0) := by
        simpa using aeval_rat_eval_rat (derivative^[j] U) 0
      rw [hev0]
      have hrat' : (-1 : ℂ) ^ j * algebraMap ℚ ℂ ((derivative^[j] U).eval 0) =
          (-1 : ℂ) ^ m * ((k + m)! : ℂ) * (padeExpOmega m k (k + m - j) : ℂ) := by
        simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, eq_ratCast] using hrat
      calc (-1 : ℂ) ^ j * z ^ (k + m - j) * algebraMap ℚ ℂ ((derivative^[j] U).eval 0)
          = ((-1 : ℂ) ^ j * algebraMap ℚ ℂ ((derivative^[j] U).eval 0)) * z ^ (k + m - j) := by
            ring
        _ = ((-1 : ℂ) ^ m * ((k + m)! : ℂ) * (padeExpOmega m k (k + m - j) : ℂ)) *
              z ^ (k + m - j) := by rw [hrat']
        _ = (-1 : ℂ) ^ m * ((k + m)! : ℂ) *
              ((padeExpOmega m k (k + m - j) : ℂ) * z ^ (k + m - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_aeval_sub_eq_reverse_sum (k + m) (fun r ↦ (padeExpOmega m k r : ℂ) * z ^ r),
      ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ k + m + 1)) fun r _ hnot ↦ by
        rw [Finset.mem_range] at hnot
        rw [padeExpOmega_of_gt (by omega), Rat.cast_zero, zero_mul]]
    congr 1
    rw [padeExpNum_def, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [eq_ratCast]
  have hG1 : G 1 = (-1 : ℂ) ^ m * ((k + m)! : ℂ) * aeval z (padeExpDenom k m) * Complex.exp z := by
    simp only [G, Complex.ofReal_one, one_mul]
    rw [← Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (k + m + 1),
        (-1 : ℂ) ^ j * z ^ (k + m - j) * aeval (1 : ℂ) (derivative^[j] U) =
          (-1 : ℂ) ^ m * ((k + m)! : ℂ) *
            (((-1 : ℂ) ^ (k + m - j) * (padeExpOmega k m (k + m - j) : ℂ)) * z ^ (k + m - j)) :=
      fun j hj ↦ by
        have hj_le : j ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hrat := congrArg (algebraMap ℚ ℂ)
          (neg_one_pow_mul_eval_one_iterate_derivative m k j hj_le)
        have hev1 : aeval (1 : ℂ) (derivative^[j] U) =
            algebraMap ℚ ℂ ((derivative^[j] U).eval 1) := by
          simpa using aeval_rat_eval_rat (derivative^[j] U) 1
        rw [hev1]
        have hrat' : (-1 : ℂ) ^ j * algebraMap ℚ ℂ ((derivative^[j] U).eval 1) =
            (-1 : ℂ) ^ m * (-1 : ℂ) ^ (k + m - j) * ((k + m)! : ℂ) *
              (padeExpOmega k m (k + m - j) : ℂ) := by
          simpa only [map_mul, map_pow, map_neg, map_one, map_natCast, eq_ratCast] using hrat
        calc (-1 : ℂ) ^ j * z ^ (k + m - j) * algebraMap ℚ ℂ ((derivative^[j] U).eval 1)
            = ((-1 : ℂ) ^ j * algebraMap ℚ ℂ ((derivative^[j] U).eval 1)) * z ^ (k + m - j) := by
              ring
          _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (k + m - j) * ((k + m)! : ℂ) *
                (padeExpOmega k m (k + m - j) : ℂ)) * z ^ (k + m - j) := by rw [hrat']
          _ = (-1 : ℂ) ^ m * ((k + m)! : ℂ) *
                (((-1 : ℂ) ^ (k + m - j) * (padeExpOmega k m (k + m - j) : ℂ)) *
                  z ^ (k + m - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_aeval_sub_eq_reverse_sum (k + m)
        (fun r ↦ ((-1 : ℂ) ^ r * (padeExpOmega k m r : ℂ)) * z ^ r),
      ← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ k + m + 1)) fun r _ hnot ↦ by
        rw [Finset.mem_range] at hnot
        rw [padeExpOmega_of_gt (by omega), Rat.cast_zero, mul_zero, zero_mul]]
    have hden : aeval z (padeExpDenom k m) =
        ∑ r ∈ Finset.range (m + 1), ((-1 : ℂ) ^ r * (padeExpOmega k m r : ℂ)) * z ^ r := by
      rw [padeExpDenom_def, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [eq_ratCast]
    rw [← hden]
  rw [intervalIntegral.integral_const_mul] at hftc
  have hfac_ne : ((k + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsq_pow : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have heq_scaled : (-1 : ℂ) ^ m * ((k + m)! : ℂ) *
      (aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m)) =
      z ^ (k + m + 1) *
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z) := by
    rw [hftc, hG1, hG0]; ring
  calc aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m)
      = ((-1 : ℂ) ^ m / ((k + m)! : ℂ)) *
          ((-1 : ℂ) ^ m * ((k + m)! : ℂ) *
            (aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m))) := by
        rw [div_mul_eq_mul_div, show (-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * ((k + m)! : ℂ) *
            (aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m))) =
            ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * (((k + m)! : ℂ) *
            (aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m))) by ring,
          hsq_pow, one_mul, mul_div_cancel_left₀ _ hfac_ne]
    _ = (-1 : ℂ) ^ m / ((k + m)! : ℂ) *
          (z ^ (k + m + 1) *
            ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)) := by
        rw [heq_scaled]
    _ = (-1 : ℂ) ^ m / ((k + m)! : ℂ) * z ^ (k + m + 1) *
          ∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z) := by
        ring

/-- **Euler Beta integral** for natural exponents:
$\int_0^1 t^m (1 - t)^k\,\mathrm{d}t = \frac{m!\,k!}{(m + k + 1)!}$. -/
theorem integral_pow_mul_one_sub_pow (m k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ k = (m ! : ℝ) * (k ! : ℝ) / ((m + k + 1)! : ℝ) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero, integral_pow,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    field_simp [hm1, hmf]
  | succ k ih =>
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) * (1 - s) ^ (k + 1))
          (((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (k + 1) -
            ((k + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ k) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (k + 1))
          (((k + 1 : ℕ) : ℝ) * (1 - t) ^ k * (-1)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub 1
        simpa [Function.comp_def] using (hasDerivAt_pow (k + 1) (1 - t)).comp t hlin
      convert h1.mul h2 using 1
      push_cast; ring
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (k + 1))
        MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ k)
        MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hint1.sub hint2)
    have h01 : (1 : ℝ) ^ (m + 1) * (1 - 1) ^ (k + 1) -
        (0 : ℝ) ^ (m + 1) * (1 - 0) ^ (k + 1) = 0 := by
      simp
    rw [h01, intervalIntegral.integral_sub hint1 hint2] at hftc
    have hm1_eq : (fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (k + 1)) =
        fun t : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (t ^ m * (1 - t) ^ (k + 1)) := by ext t; ring
    have hk1_eq : (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ k) =
        fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * (t ^ (m + 1) * (1 - t) ^ k) := by ext t; ring
    rw [hm1_eq, hk1_eq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      at hftc
    have hstep : ((m + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (k + 1) =
        ((k + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ k :=
      sub_eq_zero.mp hftc
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((m + (k + 1) + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_fac_eq : ((m + 1 + k + 1)! : ℝ) = ((m + (k + 1) + 1)! : ℝ) := by
      rw [show m + 1 + k + 1 = m + (k + 1) + 1 by omega]
    rw [ih (m + 1), hm1_fac_eq] at hstep
    calc ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (k + 1)
        = ((k + 1 : ℕ) : ℝ) * (((m + 1)! : ℝ) * (k ! : ℝ) / ((m + (k + 1) + 1)! : ℝ)) /
            ((m + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hm1_ne, mul_comm]; exact hstep
      _ = (m ! : ℝ) * ((k + 1)! : ℝ) / ((m + (k + 1) + 1)! : ℝ) := by
          rw [Nat.factorial_succ m, Nat.factorial_succ k]
          push_cast
          field_simp [hm1_ne, hfac_ne]

/-- Left-half-plane remainder norm bound: for `z.re ≤ 0`,
`‖aeval z (padeExpDenom k m) * exp z - aeval z (padeExpNum k m)‖ ≤
  (m! * k! / ((k + m)! * (k + m + 1)!)) * ‖z‖ ^ (k + m + 1)`. -/
theorem norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_le_of_re_nonpos {k m : ℕ} {z : ℂ}
    (hz : z.re ≤ 0) :
    ‖aeval z (padeExpDenom k m) * Complex.exp z - aeval z (padeExpNum k m)‖ ≤
      ((m ! : ℝ) * (k ! : ℝ) / (((k + m)! : ℝ) * ((k + m + 1)! : ℝ))) * ‖z‖ ^ (k + m + 1) := by
  rw [aeval_padeExpDenom_mul_exp_sub_padeExpNum, norm_mul, norm_mul, norm_div, norm_pow,
    norm_neg, norm_one, one_pow, Complex.norm_natCast, norm_pow, one_div]
  have hint : ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)‖ ≤
      (m ! : ℝ) * (k ! : ℝ) / ((m + k + 1)! : ℝ) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume)
      (f := fun t : ℝ ↦ (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)) zero_le_one
    have hle : (∫ t in (0 : ℝ)..1,
          ‖(t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)‖) ≤
        ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ k := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
      · exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · have h0 : 0 ≤ t := ht.1
        have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hre : ((t : ℂ) * z).re ≤ 0 := by
          simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos h0 hz
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0,
          show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg h1, Complex.norm_exp]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hre)
    exact hnorm.trans (hle.trans_eq (integral_pow_mul_one_sub_pow m k))
  have h1 : (((k + m)! : ℝ)⁻¹ * ‖z‖ ^ (k + m + 1)) *
      ‖∫ t in (0 : ℝ)..1, (t : ℂ) ^ m * (1 - (t : ℂ)) ^ k * Complex.exp ((t : ℂ) * z)‖ ≤
      (((k + m)! : ℝ)⁻¹ * ‖z‖ ^ (k + m + 1)) * ((m ! : ℝ) * (k ! : ℝ) / ((m + k + 1)! : ℝ)) :=
    mul_le_mul_of_nonneg_left hint (by positivity)
  refine h1.trans_eq ?_
  rw [add_comm m k]
  ring

/-- Imaginary-axis specialization of
`norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_le_of_re_nonpos`. -/
theorem norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_imag (k m : ℕ) (y : ℝ) :
    ‖aeval (Complex.I * y) (padeExpDenom k m) * Complex.exp (Complex.I * y) -
        aeval (Complex.I * y) (padeExpNum k m)‖ ≤
      ((m ! : ℝ) * (k ! : ℝ) / (((k + m)! : ℝ) * ((k + m + 1)! : ℝ))) * |y| ^ (k + m + 1) := by
  have hre : (Complex.I * (y : ℂ)).re ≤ 0 := by simp
  have hnorm : ‖Complex.I * (y : ℂ)‖ = |y| := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa only [hnorm] using
    norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_le_of_re_nonpos (k := k) (m := m) hre

end IntegralRemainder

/-! ### Reverse Bessel polynomials, Lam–Chung bound, and diagonal Padé pole localization -/

section ReverseBesselAndStability

/-- The degree-`n` reverse Bessel polynomial
$\theta_n(z) = \frac{(2n)!}{n!}\,p_{n,n}(z) =
  \sum_{j=0}^n \frac{(2n - j)!}{j!\,(n - j)!}\,z^j$. -/
noncomputable def reverseBesselPoly (n : ℕ) : ℚ[X] :=
  C (((2 * n)! : ℚ) / (n ! : ℚ)) * padeExpNum n n

theorem reverseBesselPoly_def (n : ℕ) :
    reverseBesselPoly n = C (((2 * n)! : ℚ) / (n ! : ℚ)) * padeExpNum n n := rfl

@[simp, grind =]
theorem coeff_reverseBesselPoly (n j : ℕ) :
    (reverseBesselPoly n).coeff j =
      if j ≤ n then (((2 * n - j)! : ℚ) / ((j ! : ℚ) * ((n - j)! : ℚ))) else 0 := by
  rw [reverseBesselPoly_def, coeff_C_mul, coeff_padeExpNum, padeExpOmega_def]
  split_ifs with hj
  · have hch : (n.choose j : ℚ) * (j ! : ℚ) * ((n - j)! : ℚ) = (n ! : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
    have h2n_ne : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hj_ne : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnj_ne : ((n - j)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n + n = 2 * n by omega]
    field_simp [h2n_ne, hn_ne, hj_ne, hnj_ne]
    linear_combination hch
  · rw [mul_zero]

@[simp]
theorem eval_zero_reverseBesselPoly (n : ℕ) :
    (reverseBesselPoly n).eval 0 = ((2 * n)! : ℚ) / (n ! : ℚ) := by
  rw [← coeff_zero_eq_eval_zero, coeff_reverseBesselPoly, ite_eq_left (Nat.zero_le n)]
  simp

@[simp]
theorem reverseBesselPoly_zero : reverseBesselPoly 0 = 1 := by
  ext j
  rcases j with _ | j
  · simp [Nat.factorial]
  · rw [coeff_reverseBesselPoly, ite_eq_right (by omega), coeff_one, ite_eq_right (by omega)]

@[simp]
theorem reverseBesselPoly_one : reverseBesselPoly 1 = X + 2 := by
  ext j
  rcases j with _ | _ | j
  · simp [Nat.factorial]
  · simp [Nat.factorial]
  · rw [coeff_reverseBesselPoly, ite_eq_right (by omega), coeff_add, coeff_X,
      show (2 : ℚ[X]) = C 2 from rfl, coeff_C, ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero]

@[simp]
theorem natDegree_reverseBesselPoly (n : ℕ) : (reverseBesselPoly n).natDegree = n := by
  have hc : (((2 * n)! : ℚ) / (n ! : ℚ)) ≠ 0 := by positivity
  rw [reverseBesselPoly_def, natDegree_C_mul hc, natDegree_padeExpNum]

theorem monic_reverseBesselPoly (n : ℕ) : (reverseBesselPoly n).Monic := by
  rw [Monic, leadingCoeff, natDegree_reverseBesselPoly, coeff_reverseBesselPoly, ite_eq_left le_rfl]
  simp [show 2 * n - n = n by omega, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Relation between the diagonal Padé denominator and the reverse Bessel polynomial:
$q_{n,n}(X) = \frac{n!}{(2n)!}\,\theta_n(-X)$. -/
theorem padeExpDenom_diag_eq_reverseBesselPoly (n : ℕ) :
    padeExpDenom n n = C ((n ! : ℚ) / ((2 * n)! : ℚ)) * (reverseBesselPoly n).comp (-X) := by
  rw [reverseBesselPoly_def, mul_comp, C_comp, padeExpNum_comp_neg_X, ← mul_assoc, ← C_mul]
  have h2n_ne : ((2 * n)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [show ((n ! : ℚ) / ((2 * n)! : ℚ)) * (((2 * n)! : ℚ) / (n ! : ℚ)) = 1 by
    field_simp [h2n_ne, hn_ne], C_1, one_mul]

/-- Three-term recurrence for reverse Bessel polynomials:
$\theta_{n+2}(X) = (4n + 6)\,\theta_{n+1}(X) + X^2\,\theta_n(X)$. -/
theorem reverseBesselPoly_succ_succ (n : ℕ) :
    reverseBesselPoly (n + 2) =
      C (4 * (n : ℚ) + 6) * reverseBesselPoly (n + 1) + X ^ 2 * reverseBesselPoly n := by
  ext j
  rw [coeff_add, coeff_C_mul, coeff_X_pow_mul']
  rcases Nat.lt_trichotomy j (n + 2) with hj_lt | rfl | hj_gt
  · rcases j with _ | _ | j
    · simp only [coeff_reverseBesselPoly, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.factorial_zero]
      rw [ite_eq_right (by omega), add_zero]
      have hfac1 : ((2 * (n + 2))! : ℚ) =
          (2 * (n : ℚ) + 4) * (2 * (n : ℚ) + 3) * ((2 * (n + 1))! : ℚ) := by
        rw [show 2 * (n + 2) = 2 * (n + 1) + 1 + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast; ring
      have hfac2 : ((n + 2)! : ℚ) = ((n : ℚ) + 2) * ((n + 1)! : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : ((n + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      rw [hfac1, hfac2]
      field_simp [hne1, hne2]
      ring
    · simp only [coeff_reverseBesselPoly, show 1 ≤ n + 2 by omega, ↓reduceIte,
        show 1 ≤ n + 1 by omega]
      rw [ite_eq_right (by omega), add_zero, show 2 * (n + 2) - 1 = 2 * (n + 1) + 1 by omega,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 2 - 1 = n + 1 by omega,
        show n + 1 - 1 = n by omega, Nat.factorial_one, Nat.cast_one, one_mul]
      have hfac1 : ((2 * (n + 1) + 1)! : ℚ) =
          (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 2) * ((2 * n + 1)! : ℚ) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ]
        push_cast; ring
      have hfac2 : ((n + 1)! : ℚ) = ((n : ℚ) + 1) * (n ! : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne1 : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : ((n : ℚ) + 1) ≠ 0 := by positivity
      rw [hfac1, hfac2]
      field_simp [hne1, hne2]
      ring
    · have hj2_le2 : j + 2 ≤ n + 2 := hj_lt.le
      have hj2_le1 : j + 2 ≤ n + 1 := by omega
      have hj_le0 : j ≤ n := by omega
      rw [coeff_reverseBesselPoly, ite_eq_left hj2_le2, coeff_reverseBesselPoly,
        ite_eq_left hj2_le1, ite_eq_left (by omega : 2 ≤ j + 2),
        show j + 2 - 2 = j by omega, coeff_reverseBesselPoly, ite_eq_left hj_le0]
      have hidx1 : 2 * (n + 2) - (j + 2) = (2 * (n + 1) - (j + 2)) + 2 := by omega
      have hidx2 : n + 2 - (j + 2) = n - j := by omega
      have hidx3 : n + 1 - (j + 2) + 1 = n - j := by omega
      have hidx4 : 2 * n - j = 2 * (n + 1) - (j + 2) := by omega
      have hfac_top : ((2 * (n + 2) - (j + 2))! : ℚ) =
          (2 * (n : ℚ) - (j : ℚ) + 2) * (2 * (n : ℚ) - (j : ℚ) + 1) *
            ((2 * (n + 1) - (j + 2))! : ℚ) := by
        rw [hidx1, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
        have hj_le : j + 2 ≤ 2 * (n + 1) := by omega
        have hcast0 : ((2 * (n + 1) - (j + 2) : ℕ) : ℚ) = 2 * (n : ℚ) - (j : ℚ) := by
          rw [Nat.cast_sub hj_le]; push_cast; ring
        have hcast1 :
            ((2 * (n + 1) - (j + 2) + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - (j : ℚ) + 1 := by
          rw [Nat.cast_add, Nat.cast_one, hcast0]
        have hcast2 :
            ((2 * (n + 1) - (j + 2) + 1 + 1 : ℕ) : ℚ) = 2 * (n : ℚ) - (j : ℚ) + 2 := by
          rw [Nat.cast_add, Nat.cast_one, hcast1]; ring
        rw [hcast1, hcast2]; ring
      have hfac_j : (((j + 2)! : ℚ)) = ((j : ℚ) + 2) * ((j : ℚ) + 1) * (j ! : ℚ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hfac_nj : ((n + 1 - (j + 2))! : ℚ) * ((n : ℚ) - (j : ℚ)) = ((n - j)! : ℚ) := by
        have h1 : (n - j)! = (n - j) * (n + 1 - (j + 2))! := by
          conv_lhs => rw [← hidx3, Nat.factorial_succ, hidx3]
        have h1q : ((n - j)! : ℚ) = ((n : ℚ) - (j : ℚ)) * ((n + 1 - (j + 2))! : ℚ) := by
          have h1' := congrArg (Nat.cast (R := ℚ)) h1
          rwa [Nat.cast_mul, Nat.cast_sub hj_le0] at h1'
        linarith
      have hne_j : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_nj : ((n + 1 - (j + 2))! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne_j1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      have hne_j2 : ((j : ℚ) + 2) ≠ 0 := by positivity
      have hne_sub : ((n : ℚ) - (j : ℚ)) ≠ 0 := by
        have hlt : (j : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : j < n)
        linarith
      change (((2 * (n + 2) - (j + 2))! : ℚ) / (((j + 2)! : ℚ) * ((n + 2 - (j + 2))! : ℚ))) =
        (4 * (n : ℚ) + 6) * (((2 * (n + 1) - (j + 2))! : ℚ) /
          (((j + 2)! : ℚ) * ((n + 1 - (j + 2))! : ℚ))) +
        (((2 * n - j)! : ℚ) / ((j ! : ℚ) * ((n - j)! : ℚ)))
      rw [hfac_top, hidx2, hidx4, hfac_j, ← hfac_nj]
      field_simp [hne_j, hne_nj, hne_j1, hne_j2, hne_sub]
      ring
  · simp only [coeff_reverseBesselPoly, le_rfl, ↓reduceIte, show ¬ (n + 2 ≤ n + 1) by omega,
      mul_zero, zero_add, show 2 ≤ n + 2 by omega, Nat.add_sub_cancel]
    have hnn : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnn2 : (((n + 2)! : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show 2 * (n + 2) - (n + 2) = n + 2 by omega, show n + 2 - (n + 2) = 0 by omega,
      show 2 * n - n = n by omega, show n - n = 0 by omega, Nat.factorial_zero, Nat.cast_one,
      mul_one, mul_one, div_self hnn2, div_self hnn]
  · rw [coeff_reverseBesselPoly, ite_eq_right (not_le_of_gt hj_gt), coeff_reverseBesselPoly,
      ite_eq_right (by omega), mul_zero, zero_add]
    split_ifs with h2
    · rw [coeff_reverseBesselPoly, ite_eq_right (by omega)]
    · rfl

/-- Differential identity for reverse Bessel polynomials:
$\theta_{n+1}(X) - 2\,\theta_{n+1}'(X) = X\,\theta_n(X)$. -/
theorem reverseBesselPoly_sub_two_mul_derivative (n : ℕ) :
    reverseBesselPoly (n + 1) - 2 * (reverseBesselPoly (n + 1)).derivative =
      X * reverseBesselPoly n := by
  ext j
  rw [coeff_sub, coeff_ofNat_mul, coeff_derivative]
  rcases j with _ | j
  · simp only [zero_add, coeff_reverseBesselPoly, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      Nat.factorial_zero, Nat.cast_one, Nat.factorial_one, coeff_X_mul_zero]
    rw [ite_eq_left (by omega : 1 ≤ n + 1), show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Nat.factorial_succ (2 * n + 1), show 2 * n + 1 + 1 - 1 = 2 * n + 1 by omega,
      Nat.factorial_succ n]
    push_cast
    have hn_ne : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1_ne : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hn_ne, h1_ne]
    ring
  · rw [coeff_X_mul]
    by_cases hjn : j ≤ n
    · simp only [coeff_reverseBesselPoly, Nat.succ_le_succ hjn, ↓reduceIte, hjn]
      by_cases hjn' : j + 2 ≤ n + 1
      · rw [ite_eq_left hjn']
        have h2n_sub : 2 * (n + 1) - (j + 1) = (2 * n - j) + 1 := by omega
        have hn_sub : n + 1 - (j + 1) = n - j := by omega
        have h2n_sub2 : 2 * (n + 1) - (j + 2) = 2 * n - j := by omega
        have hn_sub2 : n + 1 - (j + 2) + 1 = n - j := by omega
        have hfac1 : ((2 * (n + 1) - (j + 1))! : ℚ) =
            ((2 * (n : ℚ) - (j : ℚ) + 1)) * ((2 * n - j)! : ℚ) := by
          rw [h2n_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]
          push_cast; ring
        have hfac2 : (((j + 2)! : ℚ)) = ((j : ℚ) + 2) * (((j + 1)! : ℚ)) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac3 : ((n + 1 - (j + 2))! : ℚ) * ((n : ℚ) - (j : ℚ)) = ((n - j)! : ℚ) := by
          have h1 : (n - j)! = (n - j) * (n + 1 - (j + 2))! := by
            conv_lhs => rw [← hn_sub2, Nat.factorial_succ, hn_sub2]
          have h1q : ((n - j)! : ℚ) = ((n : ℚ) - (j : ℚ)) * ((n + 1 - (j + 2))! : ℚ) := by
            have h1' := congrArg (Nat.cast (R := ℚ)) h1
            rwa [Nat.cast_mul, Nat.cast_sub hjn] at h1'
          linarith
        have hfac4 : (((j + 1)! : ℚ)) = ((j : ℚ) + 1) * (j ! : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hne1 : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : ((n + 1 - (j + 2))! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hne4 : ((j : ℚ) + 2) ≠ 0 := by positivity
        have hne_sub : ((n : ℚ) - (j : ℚ)) ≠ 0 := by
          have hlt : (j : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : j < n)
          linarith
        rw [hfac1, hn_sub, h2n_sub2, hfac2, ← hfac3, hfac4]
        push_cast
        field_simp [hne1, hne2, hne3, hne4, hne_sub]
        ring
      · have hjn_eq : j = n := by omega
        subst hjn_eq
        rw [ite_eq_right hjn']
        simp only [show 2 * (j + 1) - (j + 1) = j + 1 by omega,
          show j + 1 - (j + 1) = 0 by omega, show 2 * j - j = j by omega,
          show j - j = 0 by omega, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ]
        push_cast
        have hj1_ne : ((j : ℚ) + 1) ≠ 0 := by positivity
        have hjf_ne : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hj1_ne, hjf_ne]
        ring
    · rw [coeff_reverseBesselPoly, ite_eq_right (by omega), coeff_reverseBesselPoly,
        ite_eq_right (by omega), coeff_reverseBesselPoly, ite_eq_right hjn]
      ring

private lemma coeff_comp_neg_X_eq (P : ℚ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℚ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [add_comp, coeff_add, coeff_add, ihP, ihQ]; ring
  | monomial n q =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_X_pow_eq,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

private lemma even_coeff_reverseBessel_prod (n : ℕ) :
    let F : ℕ → ℚ[X] := fun m ↦ reverseBesselPoly m * (reverseBesselPoly m).comp (-X)
    (F n).comp (-X) = F n ∧
      (F n).natDegree ≤ 2 * n ∧
      (∀ k : ℕ, 0 ≤ (-1 : ℚ) ^ k * (F n).coeff (2 * k)) := by
  intro F
  let H : ℕ → ℚ[X] := fun m ↦
    reverseBesselPoly (m + 1) * (reverseBesselPoly m).comp (-X) +
      reverseBesselPoly m * (reverseBesselPoly (m + 1)).comp (-X)
  have hF_even : ∀ m, (F m).comp (-X) = F m := fun m ↦ by
    simp only [F, mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
    ring
  have hF_deg : ∀ m, (F m).natDegree ≤ 2 * m := fun m ↦ by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_reverseBesselPoly, natDegree_comp, natDegree_neg, natDegree_X, mul_one,
      natDegree_reverseBesselPoly]
    omega
  have hderiv_comp_neg : ∀ P : ℚ[X], (P.comp (-X)).derivative = -(P.derivative.comp (-X)) :=
    fun P ↦ by rw [derivative_comp, derivative_neg, derivative_X]; ring
  have hF_deriv : ∀ m, (F (m + 1)).derivative = -(C (1 / 2 : ℚ) * (X * H m)) := fun m ↦ by
    have hd := reverseBesselPoly_sub_two_mul_derivative m
    have hd_neg : (reverseBesselPoly (m + 1)).comp (-X) -
        2 * ((reverseBesselPoly (m + 1)).derivative.comp (-X)) =
        (-X) * (reverseBesselPoly m).comp (-X) := by
      have h := congrArg (comp · (-X)) hd
      simpa only [sub_comp, mul_comp, X_comp, show (2 : ℚ[X]) = C 2 from rfl, C_comp] using h
    have h2 : (2 : ℚ[X]) * (F (m + 1)).derivative = -(X * H m) := by
      simp only [F, H, derivative_mul, hderiv_comp_neg]
      have h1 : 2 * (reverseBesselPoly (m + 1)).derivative =
          reverseBesselPoly (m + 1) - X * reverseBesselPoly m := by linear_combination -hd
      have h2' : 2 * (reverseBesselPoly (m + 1)).derivative.comp (-X) =
          (reverseBesselPoly (m + 1)).comp (-X) + X * (reverseBesselPoly m).comp (-X) := by
        linear_combination -hd_neg
      calc (2 : ℚ[X]) * ((reverseBesselPoly (m + 1)).derivative *
              (reverseBesselPoly (m + 1)).comp (-X) +
            reverseBesselPoly (m + 1) * -((reverseBesselPoly (m + 1)).derivative.comp (-X)))
          = (2 * (reverseBesselPoly (m + 1)).derivative) *
              (reverseBesselPoly (m + 1)).comp (-X) -
            reverseBesselPoly (m + 1) * (2 * (reverseBesselPoly (m + 1)).derivative.comp (-X)) := by
            ring
        _ = (reverseBesselPoly (m + 1) - X * reverseBesselPoly m) *
              (reverseBesselPoly (m + 1)).comp (-X) -
            reverseBesselPoly (m + 1) *
              ((reverseBesselPoly (m + 1)).comp (-X) + X * (reverseBesselPoly m).comp (-X)) := by
            rw [h1, h2']
        _ = -(X * (reverseBesselPoly (m + 1) * (reverseBesselPoly m).comp (-X) +
              reverseBesselPoly m * (reverseBesselPoly (m + 1)).comp (-X))) := by ring
    have hC2 : C (1 / 2 : ℚ) * (2 : ℚ[X]) = 1 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
    calc (F (m + 1)).derivative = (C (1 / 2 : ℚ) * 2) * (F (m + 1)).derivative := by
          rw [hC2, one_mul]
      _ = C (1 / 2 : ℚ) * (2 * (F (m + 1)).derivative) := by ring
      _ = -(C (1 / 2 : ℚ) * (X * H m)) := by rw [h2]; ring
  have hH_rec : ∀ m, H (m + 1) = C (8 * (m : ℚ) + 12) * F (m + 1) + X ^ 2 * H m := fun m ↦ by
    have hrec := reverseBesselPoly_succ_succ m
    have hrec_neg : (reverseBesselPoly (m + 2)).comp (-X) =
        C (4 * (m : ℚ) + 6) * (reverseBesselPoly (m + 1)).comp (-X) +
          X ^ 2 * (reverseBesselPoly m).comp (-X) := by
      have h := congrArg (comp · (-X)) hrec
      simpa only [add_comp, mul_comp, C_comp, pow_comp, neg_comp, X_comp, even_two.neg_pow] using h
    have hC8 : C (8 * (m : ℚ) + 12) = 2 * C (4 * (m : ℚ) + 6) := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; congr 1; ring
    dsimp only [H, F]
    rw [hrec_neg, hrec, hC8]
    ring
  have hF_rec_deriv : ∀ m,
      (F (m + 2)).derivative =
        -C (4 * (m : ℚ) + 6) * (X * F (m + 1)) + X ^ 2 * (F (m + 1)).derivative := fun m ↦ by
    rw [hF_deriv (m + 1), hH_rec m, hF_deriv m]
    have hC : -(C (1 / 2 : ℚ) * (X * (C (8 * (m : ℚ) + 12) * F (m + 1)))) =
        -C (4 * (m : ℚ) + 6) * (X * F (m + 1)) := by
      have hmul : C (1 / 2 : ℚ) * C (8 * (m : ℚ) + 12) = C (4 * (m : ℚ) + 6) := by
        rw [← C_mul]; congr 1; ring
      calc -(C (1 / 2 : ℚ) * (X * (C (8 * (m : ℚ) + 12) * F (m + 1))))
          = -(C (1 / 2 : ℚ) * C (8 * (m : ℚ) + 12)) * (X * F (m + 1)) := by ring
        _ = -C (4 * (m : ℚ) + 6) * (X * F (m + 1)) := by rw [hmul]
    calc -(C (1 / 2 : ℚ) * (X * (C (8 * (m : ℚ) + 12) * F (m + 1) + X ^ 2 * H m)))
        = -(C (1 / 2 : ℚ) * (X * (C (8 * (m : ℚ) + 12) * F (m + 1)))) +
            X ^ 2 * (-(C (1 / 2 : ℚ) * (X * H m))) := by ring
      _ = -C (4 * (m : ℚ) + 6) * (X * F (m + 1)) + X ^ 2 * (-(C (1 / 2 : ℚ) * (X * H m))) := by
          rw [hC]
  have hnonneg : ∀ m k : ℕ, 0 ≤ (-1 : ℚ) ^ k * (F m).coeff (2 * k) := by
    intro m
    induction m with
    | zero =>
      intro k
      rcases k with _ | k
      · simp [F]
      · simp [F, coeff_one]
    | succ m ih =>
      rcases m with _ | m
      · intro k
        have hF1 : F 1 = 4 - X ^ 2 := by
          simp only [F, reverseBesselPoly_one, add_comp, X_comp, ofNat_comp]
          ring
        rcases k with _ | _ | k
        · rw [hF1]; norm_num [coeff_X_pow]
        · rw [hF1]; norm_num [coeff_X_pow]
        · rw [hF1, coeff_sub, coeff_X_pow, ite_eq_right (by omega), show (4 : ℚ[X]) = C 4 from rfl,
            coeff_C, ite_eq_right (by omega)]
          norm_num
      · intro k
        rcases k with _ | k
        · simp only [pow_zero, mul_zero, one_mul, coeff_zero_eq_eval_zero, F, eval_mul,
            eval_comp, eval_neg, eval_X, neg_zero]
          exact mul_self_nonneg _
        · have hcoef := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * k + 1)) (hF_rec_deriv m)
          rw [coeff_derivative, coeff_add, neg_mul, coeff_neg, coeff_C_mul, coeff_X_mul,
            coeff_X_pow_mul'] at hcoef
          split_ifs at hcoef with hif
          · have hk0 : k ≠ 0 := by omega
            have hder_coeff : ((F (m + 1)).derivative).coeff (2 * k + 1 - 2) =
                (2 * (k : ℚ)) * (F (m + 1)).coeff (2 * k) := by
              rw [coeff_derivative, show 2 * k + 1 - 2 + 1 = 2 * k by omega,
                show 2 * k + 1 - 2 = 2 * k - 1 by omega]
              have hcast2k : ((2 * k - 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) := by
                have h2k_pos : 1 ≤ 2 * k := by omega
                rw [Nat.cast_sub h2k_pos]; push_cast; ring
              rw [hcast2k]
              ring
            have hleft : ((F (m + 2)).coeff (2 * (k + 1))) * (2 * (k : ℚ) + 2) =
                -(4 * (m : ℚ) + 6 - 2 * (k : ℚ)) * (F (m + 1)).coeff (2 * k) := by
              rw [hder_coeff, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
                show ((2 * k + 1 : ℕ) : ℚ) + 1 = 2 * (k : ℚ) + 2 by push_cast; ring] at hcoef
              rw [hcoef]; ring
            have hpos_div : (0 : ℚ) < 2 * (k : ℚ) + 2 := by positivity
            by_cases hk_le : k ≤ m + 1
            · have hpos_fac : (0 : ℚ) ≤ 4 * (m : ℚ) + 6 - 2 * (k : ℚ) := by
                have : (k : ℚ) ≤ (m : ℚ) + 1 := by exact_mod_cast hk_le
                linarith
              have hprod : (-1 : ℚ) ^ (k + 1) * (F (m + 2)).coeff (2 * (k + 1)) *
                  (2 * (k : ℚ) + 2) =
                  (4 * (m : ℚ) + 6 - 2 * (k : ℚ)) * ((-1 : ℚ) ^ k * (F (m + 1)).coeff (2 * k)) := by
                rw [pow_succ]
                linear_combination (-(-1 : ℚ) ^ k) * hleft
              have hnonneg_rhs : 0 ≤ (4 * (m : ℚ) + 6 - 2 * (k : ℚ)) *
                  ((-1 : ℚ) ^ k * (F (m + 1)).coeff (2 * k)) :=
                mul_nonneg hpos_fac (ih k)
              have hnonneg_prod : 0 ≤ (-1 : ℚ) ^ (k + 1) * (F (m + 2)).coeff (2 * (k + 1)) *
                  (2 * (k : ℚ) + 2) := hprod ▸ hnonneg_rhs
              have hres : 0 ≤ (-1 : ℚ) ^ (k + 1) * (F (m + 2)).coeff (2 * (k + 1)) :=
                nonneg_of_mul_nonneg_left hnonneg_prod hpos_div
              simpa only [show m + 1 + 1 = m + 2 by omega] using hres
            · have hgt_deg : (F (m + 1)).natDegree < 2 * k :=
                (hF_deg (m + 1)).trans_lt (by omega)
              have h0 : (F (m + 1)).coeff (2 * k) = 0 := coeff_eq_zero_of_natDegree_lt hgt_deg
              rw [h0, mul_zero] at hleft
              have h0' : (F (m + 2)).coeff (2 * (k + 1)) = 0 :=
                (mul_eq_zero.mp hleft).resolve_right hpos_div.ne'
              have hres : 0 ≤ (-1 : ℚ) ^ (k + 1) * (F (m + 2)).coeff (2 * (k + 1)) := by
                rw [h0', mul_zero]
              simpa only [show m + 1 + 1 = m + 2 by omega] using hres
          · obtain rfl : k = 0 := by omega
            simp only [mul_zero, add_zero] at hcoef
            have hcoef' : (F (m + 2)).coeff 2 * 2 = -((4 * (m : ℚ) + 6) * (F (m + 1)).coeff 0) := by
              norm_num at hcoef
              exact hcoef
            have hprod : (-1 : ℚ) ^ 1 * (F (m + 2)).coeff 2 * 2 =
                (4 * (m : ℚ) + 6) * ((-1 : ℚ) ^ 0 * (F (m + 1)).coeff 0) := by
              linear_combination -hcoef'
            have h0 := ih 0
            have hpos6 : (0 : ℚ) ≤ 4 * (m : ℚ) + 6 := by positivity
            have hnonneg_prod : 0 ≤ (-1 : ℚ) ^ 1 * (F (m + 2)).coeff 2 * 2 :=
              hprod ▸ mul_nonneg hpos6 (by simpa using h0)
            have hres : 0 ≤ (-1 : ℚ) ^ 1 * (F (m + 2)).coeff 2 := by linarith
            simpa only [show m + 1 + 1 = m + 2 by omega, zero_add] using hres
  exact ⟨hF_even n, hF_deg n, hnonneg n⟩

private lemma star_aeval_rat_poly (P : ℚ[X]) (z : ℂ) :
    star (aeval z P) = aeval (star z) P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp only [map_add, star_add, ihP, ihQ]
  | monomial n q =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, star_mul', star_pow,
      eq_ratCast]
    have hconj : star (q : ℂ) = (q : ℂ) := by simp
    rw [hconj, mul_comm]

/-- **Lam–Chung imaginary-axis denominator lower bound**: for all `n : ℕ` and `y : ℝ`,
`1 ≤ ‖aeval (Complex.I * y) (padeExpDenom n n)‖`. -/
theorem one_le_norm_aeval_imaginary_padeExpDenom_diag (n : ℕ) (y : ℝ) :
    1 ≤ ‖aeval (Complex.I * y) (padeExpDenom n n)‖ := by
  let F : ℚ[X] := reverseBesselPoly n * (reverseBesselPoly n).comp (-X)
  obtain ⟨hF_even, hF_deg, hF_nonneg⟩ := even_coeff_reverseBessel_prod n
  have hodd_zero : ∀ k : ℕ, F.coeff (2 * k + 1) = 0 := fun k ↦ by
    have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * k + 1)) hF_even
    rw [coeff_comp_neg_X_eq, pow_add, pow_mul] at hc
    norm_num at hc
    linarith
  have hev_F : aeval (Complex.I * (y : ℂ)) F =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℂ) * (y : ℂ) ^ (2 * k) := by
    rw [aeval_eq_sum_range' (hF_deg.trans_lt (Nat.lt_succ_self (2 * n)))]
    have hsplit : ∀ m : ℕ,
        (∑ j ∈ Finset.range (2 * m), algebraMap ℚ ℂ (F.coeff j) * (Complex.I * y) ^ j) =
          ∑ k ∈ Finset.range m,
            (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℂ) * (y : ℂ) ^ (2 * k) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd_zero m, map_zero, zero_mul,
          add_zero]
        congr 1
        have hpow : (Complex.I * (y : ℂ)) ^ (2 * m) = (-1 : ℂ) ^ m * (y : ℂ) ^ (2 * m) := by
          rw [mul_pow, pow_mul, Complex.I_sq]
        rw [eq_ratCast, hpow]
        push_cast
        ring
    have hsplit_eq := hsplit (n + 1)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ (fun j ↦ algebraMap ℚ ℂ (F.coeff j) * (Complex.I * y) ^ j)
        (2 * n + 1), hodd_zero n, map_zero, zero_mul, add_zero] at hsplit_eq
    simp_rw [Algebra.smul_def]
    exact hsplit_eq
  have hnorm_sq : ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℝ) * y ^ (2 * k) := by
    have hstar : star (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) =
        aeval (Complex.I * (y : ℂ)) ((reverseBesselPoly n).comp (-X)) := by
      rw [star_aeval_rat_poly, aeval_comp, aeval_neg, aeval_X]
      congr 1
      simp
    have hmul : (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) *
        star (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) =
        aeval (Complex.I * (y : ℂ)) F := by
      rw [hstar, ← map_mul]
    have hnorm_re : ((aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) *
        star (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n))).re =
        ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ ^ 2 := by
      change ((aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) *
        (starRingEnd ℂ) (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n))).re = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← hnorm_re, hmul, hev_F, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℂ) * (y : ℂ) ^ (2 * k) =
      (((((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℝ) * y ^ (2 * k) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hF0 : F.coeff 0 = ((reverseBesselPoly n).eval 0) ^ 2 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_comp, eval_neg, eval_X, neg_zero, sq]
  have hle_sum : (((reverseBesselPoly n).eval 0 : ℚ) : ℝ) ^ 2 ≤
      ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ ^ 2 := by
    rw [hnorm_sq]
    calc (((reverseBesselPoly n).eval 0 : ℚ) : ℝ) ^ 2
        = (((-1 : ℚ) ^ 0 * F.coeff (2 * 0) : ℚ) : ℝ) * y ^ (2 * 0) := by simp [hF0]
      _ = ∑ k ∈ {0}, (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℝ) * y ^ (2 * k) := by simp
      _ ≤ ∑ k ∈ Finset.range (n + 1),
            (((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) : ℝ) * y ^ (2 * k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (by simp) fun k _ _ ↦ ?_
          have h1 : (0 : ℝ) ≤ ((-1 : ℚ) ^ k * F.coeff (2 * k) : ℚ) := by exact_mod_cast hF_nonneg k
          have h2 : 0 ≤ y ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) k
          exact mul_nonneg h1 h2
  have hev0_pos : (0 : ℝ) ≤ (((reverseBesselPoly n).eval 0 : ℚ) : ℝ) := by
    rw [eval_zero_reverseBesselPoly]; positivity
  have htheta_ge : (((reverseBesselPoly n).eval 0 : ℚ) : ℝ) ≤
      ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ :=
    le_of_sq_le_sq hle_sum (norm_nonneg _)
  have hstar_norm : ‖aeval (Complex.I * (y : ℂ)) ((reverseBesselPoly n).comp (-X))‖ =
      ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ := by
    have hstar : aeval (Complex.I * (y : ℂ)) ((reverseBesselPoly n).comp (-X)) =
        star (aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)) := by
      rw [star_aeval_rat_poly, aeval_comp, aeval_neg, aeval_X]
      congr 1
      simp
    rw [hstar, norm_star]
  have hden_eq : ‖aeval (Complex.I * (y : ℂ)) (padeExpDenom n n)‖ =
      ((n ! : ℝ) / ((2 * n)! : ℝ)) * ‖aeval (Complex.I * (y : ℂ)) (reverseBesselPoly n)‖ := by
    rw [padeExpDenom_diag_eq_reverseBesselPoly, map_mul, aeval_C, norm_mul, hstar_norm, eq_ratCast]
    have hc_pos : 0 ≤ ((n ! : ℝ) / ((2 * n)! : ℝ)) := by positivity
    rw [show (((n ! : ℚ) / ((2 * n)! : ℚ) : ℚ) : ℂ) = (((n ! : ℝ) / ((2 * n)! : ℝ) : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hc_pos]
  rw [hden_eq]
  have hc_pos : 0 < ((n ! : ℝ) / ((2 * n)! : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left htheta_ge hc_pos.le
  rw [eval_zero_reverseBesselPoly] at hmul
  push_cast at hmul
  have h2n_ne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rwa [show ((n ! : ℝ) / ((2 * n)! : ℝ)) * (((2 * n)! : ℝ) / (n ! : ℝ)) = 1 by
    field_simp [h2n_ne, hn_ne]] at hmul

/-- The diagonal Padé denominator $q_{n,n}$ never vanishes on the imaginary axis $i\mathbb{R}$. -/
theorem aeval_imaginary_padeExpDenom_diag_ne_zero (n : ℕ) (y : ℝ) :
    aeval (Complex.I * y) (padeExpDenom n n) ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le one_pos (one_le_norm_aeval_imaginary_padeExpDenom_diag n y))

/-- **Lam–Chung imaginary-axis error bound (1992, Theorem 5)**: for all `n : ℕ` and `y : ℝ`,
$\left|\frac{p_{n,n}(iy)}{q_{n,n}(iy)} - e^{iy}\right| \le
  \frac{(n!)^2 |y|^{2n+1}}{(2n)!(2n+1)!}$. -/
theorem norm_aeval_div_padeExp_diag_sub_exp_imag_le (n : ℕ) (y : ℝ) :
    ‖aeval (Complex.I * y) (padeExpNum n n) / aeval (Complex.I * y) (padeExpDenom n n) -
        Complex.exp (Complex.I * y)‖ ≤
      ((n ! : ℝ) ^ 2 * |y| ^ (2 * n + 1)) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
  have hne := aeval_imaginary_padeExpDenom_diag_ne_zero n y
  have hden := one_le_norm_aeval_imaginary_padeExpDenom_diag n y
  have hid : aeval (Complex.I * y) (padeExpNum n n) / aeval (Complex.I * y) (padeExpDenom n n) -
      Complex.exp (Complex.I * y) =
      -(aeval (Complex.I * y) (padeExpDenom n n) * Complex.exp (Complex.I * y) -
        aeval (Complex.I * y) (padeExpNum n n)) / aeval (Complex.I * y) (padeExpDenom n n) := by
    field_simp [hne]
    ring
  rw [hid, norm_div, norm_neg]
  have hrem := norm_aeval_padeExpDenom_mul_exp_sub_padeExpNum_imag n n y
  rw [show n + n = 2 * n by omega] at hrem
  have hrem' : ‖aeval (Complex.I * y) (padeExpDenom n n) * Complex.exp (Complex.I * y) -
      aeval (Complex.I * y) (padeExpNum n n)‖ ≤
      ((n ! : ℝ) ^ 2 * |y| ^ (2 * n + 1)) / (((2 * n)! : ℝ) * ((2 * n + 1)! : ℝ)) := by
    refine hrem.trans_eq ?_
    ring
  exact (div_le_self (norm_nonneg _) hden).trans hrem'

private lemma eval_reverseBesselPoly_pos_re_part {z : ℂ} (hz_re : 0 ≤ z.re) (hz_ne : z ≠ 0) :
    ∀ n : ℕ, aeval z (reverseBesselPoly n) ≠ 0 ∧
      (1 ≤ n →
        0 < (aeval z (reverseBesselPoly n) / (z * aeval z (reverseBesselPoly (n - 1)))).re)
  | 0 => ⟨by simp, fun h ↦ absurd h (by omega)⟩
  | 1 => by
    have hu1 : aeval z (reverseBesselPoly 1) = z + 2 := by
      rw [reverseBesselPoly_one, map_add, aeval_X, map_ofNat]
    have hne1 : aeval z (reverseBesselPoly 1) ≠ 0 := by
      intro h0
      rw [h0] at hu1
      have hre := congrArg Complex.re hu1
      simp only [Complex.zero_re, Complex.add_re, Complex.re_ofNat] at hre
      linarith
    refine ⟨hne1, fun _ ↦ ?_⟩
    rw [Nat.sub_self, reverseBesselPoly_zero, map_one, mul_one, hu1,
      show (z + 2) / z = 1 + 2 / z by field_simp [hz_ne]]
    rw [Complex.add_re, Complex.one_re, Complex.div_re]
    have hz_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
    have hterm : 0 ≤ (2 * z.re + (0 : ℝ) * z.im) / Complex.normSq z := by
      have : 0 ≤ 2 * z.re + 0 * z.im := by linarith
      exact div_nonneg this hz_pos.le
    simpa [Complex.ofReal_re, Complex.ofReal_im] using add_pos_of_pos_of_nonneg one_pos hterm
  | n + 2 => by
    obtain ⟨hn1_ne, hn1_re⟩ := eval_reverseBesselPoly_pos_re_part hz_re hz_ne (n + 1)
    obtain ⟨hn0_ne, _⟩ := eval_reverseBesselPoly_pos_re_part hz_re hz_ne n
    have hrec := congrArg (aeval z) (reverseBesselPoly_succ_succ n)
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, eq_ratCast] at hrec
    let w : ℂ := aeval z (reverseBesselPoly (n + 1)) / (z * aeval z (reverseBesselPoly n))
    have hw_pos : 0 < w.re := by simpa [w] using hn1_re (by omega)
    have h46 : (((4 * (n : ℚ) + 6 : ℚ) : ℂ)) = (4 * (n : ℂ) + 6) := by push_cast; rfl
    have hdiv : aeval z (reverseBesselPoly (n + 2)) / (z * aeval z (reverseBesselPoly (n + 1))) =
        (((4 * (n : ℚ) + 6 : ℚ) : ℂ)) / z + w⁻¹ := by
      rw [hrec, h46]
      have hzn1 : z * aeval z (reverseBesselPoly (n + 1)) ≠ 0 := mul_ne_zero hz_ne hn1_ne
      have hzn0 : z * aeval z (reverseBesselPoly n) ≠ 0 := mul_ne_zero hz_ne hn0_ne
      dsimp only [w]
      push_cast
      field_simp [hz_ne, hn1_ne, hn0_ne]
    have h1_nonneg : 0 ≤ ((((4 * (n : ℚ) + 6 : ℚ) : ℂ)) / z).re := by
      rw [Complex.div_re, show (((4 * (n : ℚ) + 6 : ℚ) : ℂ)) =
        ((4 * (n : ℝ) + 6 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, zero_div, add_zero]
      exact div_nonneg (mul_nonneg (by positivity) hz_re) (Complex.normSq_nonneg z)
    have h2_pos : 0 < (w⁻¹).re := by
      rw [Complex.inv_re]
      exact div_pos hw_pos (Complex.normSq_pos.mpr (fun h ↦ by rw [h] at hw_pos; simp at hw_pos))
    have hre_pos :
        0 < (aeval z (reverseBesselPoly (n + 2)) /
          (z * aeval z (reverseBesselPoly (n + 1)))).re := by
      rw [hdiv, Complex.add_re]
      exact add_pos_of_nonneg_of_pos h1_nonneg h2_pos
    have hne2 : aeval z (reverseBesselPoly (n + 2)) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_div] at hre_pos
      simp at hre_pos
    exact ⟨hne2, fun _ ↦ by simpa using hre_pos⟩

/-- **Baker–Graves-Morris pole localization** (Baker & Graves-Morris, *Padé Approximants*,
2nd ed., 1996, §5.7): every complex root $s$ of the diagonal Padé denominator $q_{n,n}$ lies
strictly in the right half-plane $\mathrm{Re}(s) > 0$. -/
theorem re_pos_of_aeval_padeExpDenom_diag_eq_zero {n : ℕ} {s : ℂ}
    (hs : aeval s (padeExpDenom n n) = 0) : 0 < s.re := by
  by_contra! hs_le
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_zero_padeExpDenom, map_one] at hs
    exact one_ne_zero hs
  have hden := padeExpDenom_diag_eq_reverseBesselPoly n
  have hev := congrArg (aeval s) hden
  rw [hs, map_mul, aeval_C, aeval_comp, aeval_neg, aeval_X, eq_ratCast] at hev
  have hc : ((((n ! : ℚ) / ((2 * n)! : ℚ)) : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℚ) < (n ! : ℚ) / ((2 * n)! : ℚ)).ne'
  have htheta : aeval (-s) (reverseBesselPoly n) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left hc
  have hne := (eval_reverseBesselPoly_pos_re_part
    (z := -s) (by simp [hs_le]) (neg_ne_zero.mpr hs0) n).1
  exact hne htheta

/-- Every complex root $s$ of the diagonal Padé numerator $p_{n,n}$ lies strictly in the left
half-plane $\mathrm{Re}(s) < 0$. -/
theorem re_neg_of_aeval_padeExpNum_diag_eq_zero {n : ℕ} {s : ℂ}
    (hs : aeval s (padeExpNum n n) = 0) : s.re < 0 := by
  have hev : aeval (-s) (padeExpDenom n n) = 0 := by
    rw [← padeExpNum_comp_neg_X n n, aeval_comp, aeval_neg, aeval_X, neg_neg, hs]
  have hpos := re_pos_of_aeval_padeExpDenom_diag_eq_zero hev
  simpa using hpos

end ReverseBesselAndStability

/-! ### Coprimality, Padé uniqueness, leading `[z^{2n+1}]` asymptotic, and sharpness -/

section CoprimalityUniquenessAsymptotic

/-- The `[k/m]` exponential Padé numerator and denominator polynomials `padeExpNum k m` and
`padeExpDenom k m` are coprime in `ℚ[X]`. -/
theorem isCoprime_padeExpNum_padeExpDenom (k m : ℕ) :
    IsCoprime (padeExpNum k m) (padeExpDenom k m) := by
  let G : ℚ[X] := EuclideanDomain.gcd (padeExpNum k m) (padeExpDenom k m)
  have hGN : G ∣ padeExpNum k m := EuclideanDomain.gcd_dvd_left _ _
  have hGD : G ∣ padeExpDenom k m := EuclideanDomain.gcd_dvd_right _ _
  have hG0 : G ≠ 0 := fun h0 ↦ padeExpDenom_ne_zero k m (zero_dvd_iff.mp (h0 ▸ hGD))
  have hord : IsExpRationalOrder (padeExpNum k m) (padeExpDenom k m) (k + m) := by
    have h0 := isExpRationalOrder_padeExp (K := ℚ) k m
    rwa [show algebraMap ℚ ℚ = RingHom.id ℚ from rfl, Polynomial.map_id, Polynomial.map_id] at h0
  have hdiv_ord := hord.div_of_dvd hGN hGD
  have hbar := hdiv_ord.le_add_natDegree
  have hdivN_mul : padeExpNum k m / G * G = padeExpNum k m := by
    rcases hGN with ⟨q, hq⟩; rw [hq, mul_div_cancel_left₀ q hG0, mul_comm]
  have hdivD_mul : padeExpDenom k m / G * G = padeExpDenom k m := by
    rcases hGD with ⟨q, hq⟩; rw [hq, mul_div_cancel_left₀ q hG0, mul_comm]
  have hdivN_ne : padeExpNum k m / G ≠ 0 := fun h0 ↦
    padeExpNum_ne_zero k m (by rw [← hdivN_mul, h0, zero_mul])
  have hdivD_ne : padeExpDenom k m / G ≠ 0 := fun h0 ↦
    padeExpDenom_ne_zero k m (by rw [← hdivD_mul, h0, zero_mul])
  have hdegN : (padeExpNum k m / G).natDegree + G.natDegree = k := by
    rw [← natDegree_mul hdivN_ne hG0, hdivN_mul, natDegree_padeExpNum]
  have hdegD : (padeExpDenom k m / G).natDegree + G.natDegree = m := by
    rw [← natDegree_mul hdivD_ne hG0, hdivD_mul, natDegree_padeExpDenom]
  have hGdeg : G.natDegree = 0 := by omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hGdeg
  have hc0 : c ≠ 0 := fun h0 ↦ hG0 (by rw [← hc, h0, C_0])
  have hGunit : IsUnit G := by
    rw [← hc]
    exact isUnit_C.mpr (IsUnit.mk0 c hc0)
  obtain ⟨u, hu⟩ := hGunit
  have hbez := EuclideanDomain.gcd_eq_gcd_ab (padeExpNum k m) (padeExpDenom k m)
  change G = _ at hbez
  refine ⟨EuclideanDomain.gcdA (padeExpNum k m) (padeExpDenom k m) * (u⁻¹ : ℚ[X]ˣ),
    EuclideanDomain.gcdB (padeExpNum k m) (padeExpDenom k m) * (u⁻¹ : ℚ[X]ˣ), ?_⟩
  calc (EuclideanDomain.gcdA (padeExpNum k m) (padeExpDenom k m) * ↑u⁻¹) * padeExpNum k m +
        (EuclideanDomain.gcdB (padeExpNum k m) (padeExpDenom k m) * ↑u⁻¹) * padeExpDenom k m
      = (padeExpNum k m * EuclideanDomain.gcdA (padeExpNum k m) (padeExpDenom k m) +
          padeExpDenom k m * EuclideanDomain.gcdB (padeExpNum k m) (padeExpDenom k m)) * ↑u⁻¹ := by
        ring
    _ = G * ↑u⁻¹ := by rw [← hbez]
    _ = (u : ℚ[X]) * ↑u⁻¹ := by rw [← hu]
    _ = 1 := Units.mul_inv u

/-- **Padé uniqueness**: over any characteristic-zero field `K`, every pair `(N, D)` of degrees
`≤ k, ≤ m` having order `k + m` exponential approximation equals `D.eval 0` times the canonical
`[k/m]` Padé pair `(padeExpNum k m, padeExpDenom k m)`. -/
private theorem eq_C_mul_padeExp_of_isExpRationalOrder {K : Type*} [Field K] [CharZero K]
    {N D : K[X]} {k m : ℕ} (h : IsExpRationalOrder N D (k + m))
    (hN : N.natDegree ≤ k) (hD : D.natDegree ≤ m) :
    N = C (D.eval 0) * (padeExpNum k m).map (algebraMap ℚ K) ∧
      D = C (D.eval 0) * (padeExpDenom k m).map (algebraMap ℚ K) := by
  let P : K[X] := (padeExpNum k m).map (algebraMap ℚ K)
  let Q : K[X] := (padeExpDenom k m).map (algebraMap ℚ K)
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero (padeExpNum_ne_zero k m)
  have hQ0 : Q ≠ 0 := Polynomial.map_ne_zero (padeExpDenom_ne_zero k m)
  have hPdeg : P.natDegree = k := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpNum]
  have hQdeg : Q.natDegree = m := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ K).injective, natDegree_padeExpDenom]
  have hpade : IsExpRationalOrder P Q (k + m) := isExpRationalOrder_padeExp k m
  have hcast : ∀ A B : K[X], ((A * B : K[X]) : PowerSeries K) =
      (A : PowerSeries K) * (B : PowerSeries K) := fun A B ↦ by ext n; simp [PowerSeries.coeff_mul]
  have hident : ((D * P - N * Q : K[X]) : PowerSeries K) =
      (Q : PowerSeries K) * ((D : PowerSeries K) * PowerSeries.exp K - (N : PowerSeries K)) -
        (D : PowerSeries K) * ((Q : PowerSeries K) * PowerSeries.exp K - (P : PowerSeries K)) := by
    rw [Polynomial.coe_sub, hcast, hcast]; ring
  have hdiff_deg : (D * P - N * Q).natDegree ≤ k + m :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have h_coeff := ((isExpRationalOrder_iff N D (k + m)).mp h).2
  have hpade_coeff := ((isExpRationalOrder_iff P Q (k + m)).mp hpade).2
  have hdiff_zero : D * P - N * Q = 0 := by
    ext n; rw [coeff_zero]
    by_cases hn : n ≤ k + m
    · rw [← Polynomial.coeff_coe, hident, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [h_coeff ij.2 (by omega), mul_zero],
        Finset.sum_eq_zero fun ij hij ↦ by
          have := Finset.mem_antidiagonal.mp hij
          rw [hpade_coeff ij.2 (by omega), mul_zero], sub_zero]
    · exact coeff_eq_zero_of_natDegree_lt (hdiff_deg.trans_lt (lt_of_not_ge hn))
  have heq : D * P = N * Q := sub_eq_zero.mp hdiff_zero
  have hcop : IsCoprime P Q :=
    (isCoprime_padeExpNum_padeExpDenom k m).map (mapRingHom (algebraMap ℚ K))
  have hQdvdD : Q ∣ D := hcop.symm.dvd_of_dvd_mul_left ⟨N, by rw [mul_comm P D, heq, mul_comm]⟩
  obtain ⟨G, hDG⟩ := hQdvdD
  have hG0 : G ≠ 0 := fun h0 ↦ h.denom_ne_zero (by rw [hDG, h0, mul_zero])
  have hGdeg : G.natDegree = 0 := by
    have hm := natDegree_mul hQ0 hG0
    rw [← hDG, hQdeg] at hm
    omega
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hGdeg
  have hD_eq : D = C c * Q := by rw [hDG, ← hc, mul_comm]
  have hQev0 : Q.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero, eval_zero_padeExpDenom,
      map_one]
  have hc_eq : c = D.eval 0 := by
    have hev := congrArg (eval 0) hD_eq
    rw [eval_mul, eval_C, hQev0, mul_one] at hev
    exact hev.symm
  have hD_eq' : D = C (D.eval 0) * Q := hc_eq ▸ hD_eq
  refine ⟨?_, hD_eq'⟩
  have hPQ : N * Q = (C (D.eval 0) * P) * Q := by
    calc N * Q = D * P := heq.symm
      _ = (C (D.eval 0) * Q) * P := by conv_lhs => rw [hD_eq']
      _ = (C (D.eval 0) * P) * Q := by ring
  exact mul_right_cancel₀ hQ0 hPQ

/-- **Leading `[z^{2n+1}]` Padé error term** (Higham, *Functions of Matrices*, 2008, eq. (10.24)):
$\exp(z) - \frac{p_{n,n}(z)}{q_{n,n}(z)} =
  (-1)^n \frac{(n!)^2}{(2n)!(2n+1)!} z^{2n+1} + O(|z|^{2n+2})$ as $z \to 0$. -/
theorem isBigO_exp_sub_aeval_div_padeExp_diag (n : ℕ) :
    (fun z : ℂ ↦ Complex.exp z - aeval z (padeExpNum n n) / aeval z (padeExpDenom n n) -
        (-1 : ℂ) ^ n * (((n ! : ℂ) ^ 2) / (((2 * n)! : ℂ) * ((2 * n + 1)! : ℂ))) *
          z ^ (2 * n + 1)) =O[𝓝 0] (fun z : ℂ ↦ z ^ (2 * n + 2)) := by
  let c : ℂ := (-1 : ℂ) ^ n * (((n ! : ℂ) ^ 2) / (((2 * n)! : ℂ) * ((2 * n + 1)! : ℂ)))
  let C_beta : ℝ := (n ! : ℝ) ^ 2 / ((2 * n + 1)! : ℝ)
  have hbeta : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n = (C_beta : ℂ) := by
    have hreal := integral_pow_mul_one_sub_pow n n
    rw [show n + n + 1 = 2 * n + 1 by omega, ← sq] at hreal
    have hcomp : ∫ t in (0 : ℝ)..1, ((t ^ n * (1 - t) ^ n : ℝ) : ℂ) = (C_beta : ℂ) := by
      rw [intervalIntegral.integral_ofReal, hreal]
    convert hcomp using 2
    ext t; push_cast; ring
  let I : ℂ → ℂ := fun z ↦
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n * Complex.exp ((t : ℂ) * z)
  have hI_diff : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖I z - (C_beta : ℂ)‖ ≤ C_beta * Real.exp 1 * ‖z‖ := fun z hz ↦ by
    have hsub : I z - (C_beta : ℂ) =
        ∫ t in (0 : ℝ)..1, (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n * (Complex.exp ((t : ℂ) * z) - 1) := by
      rw [← hbeta]
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n *
          Complex.exp ((t : ℂ) * z)) MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n)
          MeasureTheory.volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      rw [← intervalIntegral.integral_sub h1 h2]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume)
      (f := fun t : ℝ ↦ (t : ℂ) ^ n * (1 - (t : ℂ)) ^ n * (Complex.exp ((t : ℂ) * z) - 1))
      zero_le_one
    have hle : (∫ t in (0 : ℝ)..1,
          ‖(t : ℂ) ^ n * (1 - (t : ℂ)) ^ n * (Complex.exp ((t : ℂ) * z) - 1)‖) ≤
        ∫ t in (0 : ℝ)..1, t ^ n * (1 - t) ^ n * (Real.exp 1 * ‖z‖) := by
      refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t ht ↦ ?_
      · exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · exact Continuous.intervalIntegrable (by fun_prop) 0 1
      · have hexp_diff : ‖Complex.exp ((t : ℂ) * z) - 1‖ ≤ Real.exp 1 * ‖z‖ := by
          have hnorm_tz : ‖(t : ℂ) * z‖ ≤ 1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz
          have hbound := Complex.norm_exp_sub_one_le hnorm_tz
          have hnorm_tz' : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg z) ht.2
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          exact hbound.trans (mul_le_mul hexp1 hnorm_tz' (norm_nonneg _) (Real.exp_pos 1).le)
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1,
          show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
        have hpos_tn : 0 ≤ t ^ n * (1 - t) ^ n :=
          mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)
        exact mul_le_mul_of_nonneg_left hexp_diff hpos_tn
    refine hnorm.trans (hle.trans_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow,
      show n + n + 1 = 2 * n + 1 by omega, ← sq]
    dsimp only [C_beta]
    ring
  have hQ0 : aeval (0 : ℂ) (padeExpDenom n n) = 1 := by
    rw [aeval_def, eval₂_at_zero, coeff_zero_eq_eval_zero, eval_zero_padeExpDenom, map_one]
  let Q : ℂ[X] := (padeExpDenom n n).map (algebraMap ℚ ℂ)
  have hQ_cont : Continuous fun z : ℂ ↦ aeval z (padeExpDenom n n) := by
    have heq : (fun z : ℂ ↦ aeval z (padeExpDenom n n)) = fun z : ℂ ↦ Q.eval z := by
      ext z; simp [Q, aeval_def, eval_map]
    rw [heq]; exact Q.continuous
  have hQ_sub : (fun z : ℂ ↦ aeval z (padeExpDenom n n) - 1) =O[𝓝 0] (fun z : ℂ ↦ z) := by
    have hQ_eq : ∀ z : ℂ, aeval z (padeExpDenom n n) - 1 = (Q - 1).eval z := fun z ↦ by
      simp [Q, aeval_def, eval_map]
    have hX : X ∣ Q - 1 := X_dvd_iff.mpr (by
      rw [coeff_sub, coeff_zero_eq_eval_zero, AddMonoidAlgebra.coeff_one_zero]
      simp [Q, eval_map])
    obtain ⟨R, hR⟩ := hX
    have hRO : (fun z : ℂ ↦ R.eval z) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
      R.continuous.continuousAt.norm.isBoundedUnder_le.isBigO_const one_ne_zero
    have hidO : (fun z : ℂ ↦ z * R.eval z) =O[𝓝 0] (fun z : ℂ ↦ z) := by
      simpa only [mul_one] using (Asymptotics.isBigO_refl (fun z : ℂ ↦ z) (𝓝 0)).mul hRO
    refine hidO.congr' (Filter.Eventually.of_forall fun z ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only
    rw [hQ_eq z, hR, eval_mul, eval_X]
  have hI_O : (fun z : ℂ ↦ I z - (C_beta : ℂ)) =O[𝓝 0] (fun z : ℂ ↦ z) := by
    refine Asymptotics.IsBigO.of_bound (C_beta * Real.exp 1) ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact hI_diff z (mem_closedBall_zero_iff.mp hz)
  have hQ_inv_O : (fun z : ℂ ↦ (aeval z (padeExpDenom n n))⁻¹) =O[𝓝 0] (fun _ : ℂ ↦ (1 : ℂ)) :=
    (hQ_cont.continuousAt.inv₀
      (hQ0.symm ▸ one_ne_zero)).norm.isBoundedUnder_le.isBigO_const one_ne_zero
  have hev : ∀ᶠ z : ℂ in 𝓝 0, aeval z (padeExpDenom n n) ≠ 0 :=
    hQ_cont.continuousAt.eventually_ne (hQ0.symm ▸ one_ne_zero)
  have hQ_inv_sub : (fun z : ℂ ↦ (aeval z (padeExpDenom n n))⁻¹ - 1) =O[𝓝 0] (fun z : ℂ ↦ z) := by
    have hprod := hQ_inv_O.mul hQ_sub
    refine hprod.neg_left.congr' ?_ (Filter.Eventually.of_forall fun z ↦ by simp)
    filter_upwards [hev] with z hz
    field_simp [hz]
    ring
  have hcomb : (fun z : ℂ ↦ ((-1 : ℂ) ^ n / ((2 * n)! : ℂ)) *
      ((I z / aeval z (padeExpDenom n n)) - (C_beta : ℂ))) =O[𝓝 0] (fun z : ℂ ↦ z) := by
    have hsplit : (fun z : ℂ ↦ I z / aeval z (padeExpDenom n n) - (C_beta : ℂ)) =
        fun z ↦ (I z - (C_beta : ℂ)) * (aeval z (padeExpDenom n n))⁻¹ +
          (C_beta : ℂ) * ((aeval z (padeExpDenom n n))⁻¹ - 1) := by
      ext z; ring
    have h1 : (fun z : ℂ ↦ (I z - (C_beta : ℂ)) * (aeval z (padeExpDenom n n))⁻¹) =O[𝓝 0]
        (fun z : ℂ ↦ z) := by
      simpa only [mul_one] using hI_O.mul hQ_inv_O
    have h2 : (fun z : ℂ ↦ (C_beta : ℂ) * ((aeval z (padeExpDenom n n))⁻¹ - 1)) =O[𝓝 0]
        (fun z : ℂ ↦ z) := hQ_inv_sub.const_mul_left (C_beta : ℂ)
    have hsum := h1.add h2
    rw [← hsplit] at hsum
    exact hsum.const_mul_left _
  have hmain := (Asymptotics.isBigO_refl (fun z : ℂ ↦ z ^ (2 * n + 1)) (𝓝 0)).mul hcomb
  refine hmain.congr' ?_ (Filter.Eventually.of_forall fun z ↦ (pow_succ z (2 * n + 1)).symm)
  filter_upwards [hev] with z hz
  have hrem := aeval_padeExpDenom_mul_exp_sub_padeExpNum n n z
  rw [show n + n = 2 * n by omega] at hrem
  have hrem' : Complex.exp z - aeval z (padeExpNum n n) / aeval z (padeExpDenom n n) =
      ((-1 : ℂ) ^ n / ((2 * n)! : ℂ)) * z ^ (2 * n + 1) * (I z / aeval z (padeExpDenom n n)) := by
    calc Complex.exp z - aeval z (padeExpNum n n) / aeval z (padeExpDenom n n)
        = (aeval z (padeExpDenom n n) * Complex.exp z - aeval z (padeExpNum n n)) /
            aeval z (padeExpDenom n n) := by field_simp [hz]
      _ = ((-1 : ℂ) ^ n / ((2 * n)! : ℂ) * z ^ (2 * n + 1) * I z) /
            aeval z (padeExpDenom n n) := by rw [hrem]
      _ = ((-1 : ℂ) ^ n / ((2 * n)! : ℂ)) * z ^ (2 * n + 1) *
            (I z / aeval z (padeExpDenom n n)) := by ring
  rw [hrem']
  have hc_eq : c = ((-1 : ℂ) ^ n / ((2 * n)! : ℂ)) * (C_beta : ℂ) := by
    dsimp [c, C_beta]
    push_cast
    ring
  calc z ^ (2 * n + 1) * ((-1 : ℂ) ^ n / ((2 * n)! : ℂ) * (I z / aeval z (padeExpDenom n n) -
          (C_beta : ℂ)))
      = (-1 : ℂ) ^ n / ((2 * n)! : ℂ) * z ^ (2 * n + 1) * (I z / aeval z (padeExpDenom n n)) -
          (((-1 : ℂ) ^ n / ((2 * n)! : ℂ)) * (C_beta : ℂ)) * z ^ (2 * n + 1) := by ring
    _ = (-1 : ℂ) ^ n / ((2 * n)! : ℂ) * z ^ (2 * n + 1) * (I z / aeval z (padeExpDenom n n)) -
          (-1 : ℂ) ^ n * (((n ! : ℂ) ^ 2) / (((2 * n)! : ℂ) * ((2 * n + 1)! : ℂ))) *
            z ^ (2 * n + 1) := by
          rw [← hc_eq]

/-- Sharpness witness for `one_le_norm_aeval_imaginary_padeExpDenom_diag`: off the imaginary axis,
$q_{1,1}(1) = 1 - 1/2 = 1/2$, so $1 \le |q_{1,1}(z)|$ fails in the right half-plane. -/
theorem not_one_le_norm_aeval_padeExpDenom_diag_one :
    ¬ (1 ≤ ‖aeval (1 : ℂ) (padeExpDenom 1 1)‖) := by
  rw [padeExpDenom_one_right]
  have hval : aeval (1 : ℂ) (1 - C (1 / ((1 + 1 : ℕ) : ℚ)) * X) = (1 / 2 : ℂ) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X, eq_ratCast]
    norm_num
  rw [hval, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
  norm_num

end CoprimalityUniquenessAsymptotic

end Polynomial

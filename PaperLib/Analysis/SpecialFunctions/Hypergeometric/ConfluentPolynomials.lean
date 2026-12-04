module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Confluent Hypergeometric Polynomial Reductions, Laplace Transform, and Gamma Reflection

This module establishes the polynomial termination and orthogonal-polynomial reductions of
Kummer's confluent hypergeometric function `Complex.kummerM`, its Laplace transform into Gauss's
terminating `₂F₁` polynomial, and the reflected Pochhammer ratio for `Complex.Gamma`:

1. **Equivalence with `SpecialFunctions.confluentHypergeometric`**:
   `Complex.kummerM_eq_confluentHypergeometric` identifies `Complex.kummerM a b z` with
   `SpecialFunctions.confluentHypergeometric ℂ a b z` for all `a, b, z : ℂ`.
2. **Terminating Kummer polynomials**:
   `Complex.kummerM_neg_natCast` and `Complex.kummerM_neg_natCast_eq_sum_choose` express
   `Complex.kummerM (-(n : ℂ)) b z` as a degree-`n` finite sum in rising Pochhammer symbols and
   binomial coefficients.
3. **Generalized Laguerre reduction**:
   `Complex.kummerM_neg_natCast_eq_genLaguerre` and `Complex.genLaguerre_eval_eq_kummerM` express
   `Complex.kummerM (-(n : ℂ)) (α + 1) z` in terms of `(Polynomial.genLaguerre ℂ α n).eval z` and
   conversely via `Ring.choose (α + n) n`.
4. **Physicists' Hermite reduction**:
   `Complex.physicistsHermite_two_mul_eq_kummerM` and
   `Complex.physicistsHermite_two_mul_add_one_eq_kummerM` express `H_{2n}(z)` and `H_{2n+1}(z)` in
   terms of `Complex.kummerM (-(n : ℂ)) (1 / 2) (z ^ 2)` and
   `Complex.kummerM (-(n : ℂ)) (3 / 2) (z ^ 2)`.
5. **Laplace transform of terminating Kummer polynomials**:
   `Complex.integral_exp_neg_mul_rpow_mul_kummerM_neg_natCast` and its real specialization
   `Real.integral_exp_neg_mul_rpow_mul_kummerM_neg_natCast` evaluate the Laplace transform on
   `(0, ∞)` of `x ^ ν * kummerM (-(n : ℂ)) γ (k * x)` in terms of the terminating Gauss polynomial
   `ordinaryHypergeometric (-(n : ℂ)) ((ν : ℂ) + 1) γ (k / lam)`.
6. **Gamma ratio reflection and Pochhammer quotient**:
   `Complex.Gamma_div_Gamma_sub_natCast` and `Complex.Gamma_div_Gamma_sub_natCast_eq_ascPochhammer`
   relate `Gamma z / Gamma (z - n)` to `(-1) ^ n * Gamma (-z + n + 1) / Gamma (-z + 1)` for
   non-integer `z` and to `(ascPochhammer ℂ n).eval (z - n)` away from nonpositive-integer poles,
   together with explicit positive and negative boundary witnesses.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

section Helpers

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_eval_ne_zero_of_nat {K : Type*} [Field K] {c : K} {n : ℕ}
    (hc : ∀ k < n, c + k ≠ 0) : (ascPochhammer K n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, hk, hkc⟩
  exact hc k hk (by linear_combination hkc)

private lemma ascPochhammer_eval_mul_split {K : Type*} [Field K] (c : K) {n k : ℕ}
    (hk : k ≤ n) :
    (ascPochhammer K n).eval c =
      (ascPochhammer K k).eval c * (ascPochhammer K (n - k)).eval (c + k) := by
  have hmul := (congrArg (eval c) (ascPochhammer_mul K k (n - k))).symm
  rwa [eval_mul, show (X + (k : K[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ K) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hk] at hmul

private lemma factorial_mul_choose_eq_ascPochhammer_complex (r : ℂ) (m : ℕ) :
    (m ! : ℂ) * Ring.choose (r + m - 1) m = (ascPochhammer ℂ m).eval r := by
  have h1 : (m ! : ℂ) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_half_mul_factorial_eq_two_mul_factorial (k : ℕ) :
    (ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k = ((2 * k)! : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
    have h2k : ((2 * (k + 1))! : ℂ) =
        ((2 * k)! : ℂ) * ((2 * (k : ℂ) + 1) * (2 * ((k : ℂ) + 1))) := by
      have hnat : (2 * (k + 1))! = (2 * k)! * ((2 * k + 1) * (2 * (k + 1))) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hcast : ((2 * (k + 1))! : ℂ) =
          (((2 * k)! * ((2 * k + 1) * (2 * (k + 1))) : ℕ) : ℂ) :=
        congrArg Nat.cast hnat
      rw [hcast]
      push_cast
      ring
    rw [h2k]
    push_cast
    calc
      ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * ((1 / 2 : ℂ) + (k : ℂ))) *
          (((k : ℂ) + 1) * (k ! : ℂ)) * ((4 : ℂ) ^ k * 4)
        = ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k) *
            (((1 / 2 : ℂ) + (k : ℂ)) * ((k : ℂ) + 1) * 4) := by ring
      _ = ((2 * k)! : ℂ) * ((2 * (k : ℂ) + 1) * (2 * ((k : ℂ) + 1))) := by rw [ih]; ring

private lemma ascPochhammer_three_halves_mul_factorial_eq_two_mul_add_one_factorial (k : ℕ) :
    (ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k =
      ((2 * k + 1)! : ℂ) := by
  have h1 := Hypergeometric.ascPochhammer_eval_succ_left (R := ℂ) k (1 / 2 : ℂ)
  rw [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h1
  have h2 := ascPochhammer_half_mul_factorial_eq_two_mul_factorial (k + 1)
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ (2 * k + 1),
    Nat.factorial_succ k, pow_succ] at h2
  have hk1 : (2 * (k : ℂ) + 1 + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (2 * k + 1)
  push_cast at hk1 h2 ⊢
  apply mul_right_cancel₀ hk1
  calc
    (ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k * (2 * (k : ℂ) + 1 + 1)
      = ((1 / 2 : ℂ) * (ascPochhammer ℂ k).eval (3 / 2 : ℂ)) *
          (((k : ℂ) + 1) * (k ! : ℂ)) * ((4 : ℂ) ^ k * 4) := by ring
    _ = (ascPochhammer ℂ (k + 1)).eval (1 / 2 : ℂ) *
          (((k : ℂ) + 1) * (k ! : ℂ)) * ((4 : ℂ) ^ k * 4) := by rw [← h1]
    _ = (2 * (k : ℂ) + 1 + 1) * ((2 * k + 1)! : ℂ) := h2
    _ = ((2 * k + 1)! : ℂ) * (2 * (k : ℂ) + 1 + 1) := by ring

private lemma re_pos_add_nat_ne_zero (c : ℂ) (hc : 0 < c.re) (n : ℕ) : c + n ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma not_int_add_int (z : ℂ) (hz : ∀ k : ℤ, z ≠ k) (m : ℤ) :
    ∀ k : ℤ, z + m ≠ k := fun k h ↦ hz (k - m) (by push_cast; linear_combination h)

private lemma not_int_neg (z : ℂ) (hz : ∀ k : ℤ, z ≠ k) :
    ∀ k : ℤ, -z ≠ k := fun k h ↦ hz (-k) (by push_cast; linear_combination -h)

private lemma not_int_ne_zero {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) : z ≠ 0 := by
  simpa using hz 0

private lemma not_int_ne_neg_natCast {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) (m : ℕ) :
    z ≠ -(m : ℂ) := by
  simpa using hz (-(m : ℤ))

private lemma sin_pi_mul_add_nat (z : ℂ) (n : ℕ) :
    Complex.sin (Real.pi * (z + n)) = (-1 : ℂ) ^ n * Complex.sin (Real.pi * z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, mul_add, mul_one, Complex.sin_add_pi, ih, pow_succ]
    ring

end Helpers

namespace Complex

/-! ### 1. Bridge to `SpecialFunctions.confluentHypergeometric` and Terminating Polynomials -/

/-- Equivalence between `Complex.kummerM` and `SpecialFunctions.confluentHypergeometric ℂ` for
all complex parameters `a, b` and argument `z`. -/
theorem kummerM_eq_confluentHypergeometric (a b z : ℂ) :
    kummerM a b z = SpecialFunctions.confluentHypergeometric a b z := by
  rw [kummerM_def, SpecialFunctions.confluentHypergeometric_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ) a b]
  refine tsum_congr fun n ↦ ?_
  change (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval b * (n ! : ℂ)) * z ^ n =
    ((n !⁻¹ : ℂ) * (ascPochhammer ℂ n).eval a * ((ascPochhammer ℂ n).eval b)⁻¹) • z ^ n
  rw [smul_eq_mul]
  ring

/-- **Terminating Kummer polynomial**: for `n : ℕ` and arbitrary `b, z : ℂ`,
`Complex.kummerM (-n) b z` terminates at degree `n` as a finite sum over `Finset.range (n + 1)`.
-/
theorem kummerM_neg_natCast (n : ℕ) (b z : ℂ) :
    kummerM (-(n : ℂ)) b z =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) *
          z ^ k := by
  rw [kummerM_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hnk : n < k := by
    simp only [Finset.mem_range, not_lt] at hk
    omega
  rw [ascPochhammer_eval_neg_natCast_of_lt hnk, zero_div, zero_mul]

/-- **Binomial form of the terminating Kummer polynomial**: for `n : ℕ` and `b, z : ℂ`,
`Complex.kummerM (-n) b z = ∑ k ≤ n, (-1) ^ k * n.choose k / (b)_k * z ^ k`. -/
theorem kummerM_neg_natCast_eq_sum_choose (n : ℕ) (b z : ℂ) :
    kummerM (-(n : ℂ)) b z =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ k * (n.choose k : ℂ) / (ascPochhammer ℂ k).eval b * z ^ k := by
  rw [kummerM_neg_natCast]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hratio := Hypergeometric.ascPochhammer_eval_neg_natCast_div_factorial (K := ℂ) n k
  have heq : (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * (k ! : ℂ) :=
    (div_eq_iff hk_ne).mp hratio
  rw [heq]
  by_cases hbk : (ascPochhammer ℂ k).eval b = 0
  · simp [hbk]
  · field_simp [hk_ne, hbk]

/-! ### 2. Generalized Laguerre Polynomial Reductions -/

/-- **Generalized Laguerre evaluation in terms of `Complex.kummerM`**: for `n : ℕ`, `α, z : ℂ` with
`α + 1 + k ≠ 0` for all `k < n`, `(Polynomial.genLaguerre ℂ α n).eval z` equals
`Ring.choose (α + n) n * Complex.kummerM (-n) (α + 1) z`. -/
theorem genLaguerre_eval_eq_kummerM (n : ℕ) {α : ℂ} (hα : ∀ k < n, α + 1 + k ≠ 0) (z : ℂ) :
    (Polynomial.genLaguerre ℂ α n).eval z =
      Ring.choose (α + n) n * kummerM (-(n : ℂ)) (α + 1) z := by
  rw [Polynomial.genLaguerre_def, eval_finsetSum, kummerM_neg_natCast_eq_sum_choose, mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hpoch_k : (ascPochhammer ℂ k).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_nat fun j hj ↦ hα j (lt_of_lt_of_le hj hkn)
  have hsplit := ascPochhammer_eval_mul_split (α + 1) hkn
  have hch_n := factorial_mul_choose_eq_ascPochhammer_complex (α + 1) n
  rw [show α + 1 + (n : ℂ) - 1 = α + n by ring] at hch_n
  have hch_nk := factorial_mul_choose_eq_ascPochhammer_complex (α + 1 + k) (n - k)
  rw [show α + 1 + (k : ℂ) + ((n - k : ℕ) : ℂ) - 1 = α + n by
    rw [Nat.cast_sub hkn]; ring] at hch_nk
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hbin : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hchoose_rel : Ring.choose (α + n) n * (n.choose k : ℂ) * (k ! : ℂ) =
      Ring.choose (α + n) (n - k) * (ascPochhammer ℂ k).eval (α + 1) := by
    apply mul_right_cancel₀ hn_ne
    calc
      Ring.choose (α + n) n * (n.choose k : ℂ) * (k ! : ℂ) * (n ! : ℂ)
        = ((n ! : ℂ) * Ring.choose (α + n) n) * ((n.choose k : ℂ) * (k ! : ℂ)) := by ring
      _ = (ascPochhammer ℂ n).eval (α + 1) * ((n.choose k : ℂ) * (k ! : ℂ)) := by rw [hch_n]
      _ = (ascPochhammer ℂ k).eval (α + 1) *
            ((ascPochhammer ℂ (n - k)).eval (α + 1 + k) *
              ((n.choose k : ℂ) * (k ! : ℂ))) := by
          rw [hsplit]; ring
      _ = (ascPochhammer ℂ k).eval (α + 1) *
            ((((n - k)! : ℂ) * Ring.choose (α + n) (n - k)) *
              ((n.choose k : ℂ) * (k ! : ℂ))) := by
          rw [hch_nk]
      _ = Ring.choose (α + n) (n - k) * (ascPochhammer ℂ k).eval (α + 1) *
            ((n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ)) := by ring
      _ = Ring.choose (α + n) (n - k) * (ascPochhammer ℂ k).eval (α + 1) * (n ! : ℂ) := by
          rw [hbin]
  field_simp [hpoch_k, hk_ne]
  calc
    Ring.choose (α + n) (n - k) * z ^ k * (ascPochhammer ℂ k).eval (α + 1)
      = z ^ k * (Ring.choose (α + n) (n - k) * (ascPochhammer ℂ k).eval (α + 1)) := by ring
    _ = z ^ k * (Ring.choose (α + n) n * (n.choose k : ℂ) * (k ! : ℂ)) := by
        rw [hchoose_rel]
    _ = (k ! : ℂ) * z ^ k * Ring.choose (α + n) n * (n.choose k : ℂ) := by ring

/-- **Terminating Kummer polynomial in terms of generalized Laguerre polynomials**: for `n : ℕ`,
`α, z : ℂ` with `α + 1 + k ≠ 0` for all `k < n`,
`Complex.kummerM (-n) (α + 1) z = (n! / (α + 1)_n) * (Polynomial.genLaguerre ℂ α n).eval z`. -/
theorem kummerM_neg_natCast_eq_genLaguerre (n : ℕ) {α : ℂ} (hα : ∀ k < n, α + 1 + k ≠ 0)
    (z : ℂ) :
    kummerM (-(n : ℂ)) (α + 1) z =
      ((n ! : ℂ) / (ascPochhammer ℂ n).eval (α + 1)) *
        (Polynomial.genLaguerre ℂ α n).eval z := by
  have hpoch_n : (ascPochhammer ℂ n).eval (α + 1) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_nat hα
  have hch_n := factorial_mul_choose_eq_ascPochhammer_complex (α + 1) n
  rw [show α + 1 + (n : ℂ) - 1 = α + n by ring] at hch_n
  rw [genLaguerre_eval_eq_kummerM n hα z, ← mul_assoc, div_mul_eq_mul_div, hch_n,
    div_self hpoch_n, one_mul]

/-! ### 3. Physicists' Hermite Polynomial Reductions -/

/-- **Even-degree physicists' Hermite polynomial as a Kummer polynomial**: for all `n : ℕ` and
`z : ℂ`,
`H_{2n}(z) = (-1) ^ n * ((2n)! / n!) * Complex.kummerM (-n) (1 / 2) (z ^ 2)`. -/
theorem physicistsHermite_two_mul_eq_kummerM (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite (2 * n)) =
      (-1 : ℂ) ^ n * (((2 * n)! : ℕ) : ℂ) / (n ! : ℂ) *
        kummerM (-(n : ℂ)) (1 / 2 : ℂ) (z ^ 2) := by
  rw [PaperLib.Polynomial.aeval_physicistsHermite_eq_sum_range_div,
    show (2 * n) / 2 = n by omega, kummerM_neg_natCast_eq_sum_choose, mul_sum,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : 2 * n - 2 * (n - k) = 2 * k := by omega
  rw [hsub1, hsub2]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hpoch_k : (ascPochhammer ℂ k).eval (1 / 2 : ℂ) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_nat fun j _ ↦
      re_pos_add_nat_ne_zero (1 / 2 : ℂ) (by norm_num) j
  have hbin : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hhalf := ascPochhammer_half_mul_factorial_eq_two_mul_factorial k
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
    rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have hpow2 : (2 * z) ^ (2 * k) = (4 : ℂ) ^ k * (z ^ 2) ^ k := by
    rw [mul_pow, pow_mul, pow_mul]
    norm_num
  rw [hpow2]
  field_simp [hn_ne, hk_ne, hnk_ne, hpoch_k]
  calc
    (-1 : ℂ) ^ (n - k) * ((2 * n)! : ℂ) * (4 : ℂ) ^ k * (z ^ 2) ^ k *
        (n ! : ℂ) * (ascPochhammer ℂ k).eval (1 / 2 : ℂ) / ((2 * k)! : ℂ)
      = (-1 : ℂ) ^ (n - k) * ((2 * n)! : ℂ) * (z ^ 2) ^ k * (n ! : ℂ) *
          (ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (4 : ℂ) ^ k / ((2 * k)! : ℂ) := by ring
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n)! : ℂ) * (z ^ 2) ^ k *
          ((n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ)) *
          (ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (4 : ℂ) ^ k / ((2 * k)! : ℂ) := by
        rw [hbin]
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n)! : ℂ) * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) *
          ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k) /
          ((2 * k)! : ℂ) := by ring
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n)! : ℂ) * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) * ((2 * k)! : ℂ) / ((2 * k)! : ℂ) := by
        rw [hhalf]
    _ = (((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * ((2 * n)! : ℂ)) * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) := by
        have h2k_ne : ((2 * k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
        rw [hsign, mul_div_cancel_right₀ _ h2k_ne]
    _ = ((2 * n)! : ℂ) * ((n - k)! : ℂ) * (z ^ 2) ^ k * (-1 : ℂ) ^ n *
          (-1 : ℂ) ^ k * (n.choose k : ℂ) := by ring

/-- **Odd-degree physicists' Hermite polynomial as a Kummer polynomial**: for all `n : ℕ` and
`z : ℂ`,
`H_{2n+1}(z) = (-1) ^ n * ((2n + 1)! / n!) * (2z) * Complex.kummerM (-n) (3 / 2) (z ^ 2)`. -/
theorem physicistsHermite_two_mul_add_one_eq_kummerM (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite (2 * n + 1)) =
      (-1 : ℂ) ^ n * (((2 * n + 1)! : ℕ) : ℂ) / (n ! : ℂ) * (2 * z) *
        kummerM (-(n : ℂ)) (3 / 2 : ℂ) (z ^ 2) := by
  rw [PaperLib.Polynomial.aeval_physicistsHermite_eq_sum_range_div,
    show (2 * n + 1) / 2 = n by omega, kummerM_neg_natCast_eq_sum_choose, mul_sum,
    ← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : 2 * n + 1 - 2 * (n - k) = 2 * k + 1 := by omega
  rw [hsub1, hsub2]
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hpoch_k : (ascPochhammer ℂ k).eval (3 / 2 : ℂ) ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_nat fun j _ ↦
      re_pos_add_nat_ne_zero (3 / 2 : ℂ) (by norm_num) j
  have hbin : (n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hthree := ascPochhammer_three_halves_mul_factorial_eq_two_mul_add_one_factorial k
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n - k) := by
    rw [← pow_add, show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have hpow2 : (2 * z) ^ (2 * k + 1) = (4 : ℂ) ^ k * (2 * z) * (z ^ 2) ^ k := by
    rw [pow_succ, mul_pow, pow_mul, pow_mul]
    norm_num
    ring
  rw [hpow2]
  field_simp [hn_ne, hk_ne, hnk_ne, hpoch_k]
  calc
    (-1 : ℂ) ^ (n - k) * ((2 * n + 1)! : ℂ) * 4 ^ k * z * (z ^ 2) ^ k * (n ! : ℂ) *
        (ascPochhammer ℂ k).eval (3 / 2 : ℂ) / ((2 * k + 1)! : ℂ)
      = (-1 : ℂ) ^ (n - k) * ((2 * n + 1)! : ℂ) * z * (z ^ 2) ^ k * (n ! : ℂ) *
          (ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (4 : ℂ) ^ k / ((2 * k + 1)! : ℂ) := by ring
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n + 1)! : ℂ) * z * (z ^ 2) ^ k *
          ((n.choose k : ℂ) * (k ! : ℂ) * ((n - k)! : ℂ)) *
          (ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (4 : ℂ) ^ k / ((2 * k + 1)! : ℂ) := by
        rw [hbin]
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n + 1)! : ℂ) * z * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) *
          ((ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (k ! : ℂ) * (4 : ℂ) ^ k) /
          ((2 * k + 1)! : ℂ) := by ring
    _ = (-1 : ℂ) ^ (n - k) * ((2 * n + 1)! : ℂ) * z * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) * ((2 * k + 1)! : ℂ) /
          ((2 * k + 1)! : ℂ) := by rw [hthree]
    _ = (((-1 : ℂ) ^ n * (-1 : ℂ) ^ k) * ((2 * n + 1)! : ℂ)) * z * (z ^ 2) ^ k *
          (n.choose k : ℂ) * ((n - k)! : ℂ) := by
        have h2k1_ne : ((2 * k + 1)! : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (2 * k + 1).factorial_ne_zero
        rw [hsign, mul_div_cancel_right₀ _ h2k1_ne]
    _ = ((2 * n + 1)! : ℂ) * ((n - k)! : ℂ) * z * (z ^ 2) ^ k * (-1 : ℂ) ^ n *
          (-1 : ℂ) ^ k * (n.choose k : ℂ) := by ring

/-! ### 4. Laplace Transform of Terminating Kummer Polynomials -/

private lemma integrableOn_exp_neg_mul_rpow_add_nat {lam ν : ℝ} (hlam : 0 < lam)
    (hν : -1 < ν) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-lam * x) * x ^ (ν + j)) (Set.Ioi 0) := by
  have h := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
    (a := ν + j + 1) (r := lam) (by linarith [Nat.cast_nonneg (α := ℝ) j]) hlam
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  rw [add_sub_cancel_right, neg_mul]
  ring

private lemma real_Gamma_add_nat_div_Gamma_eq {n : ℕ} (x : ℝ) (hx : ∀ k : ℕ, x ≠ -k) :
    Real.Gamma (x + n) / Real.Gamma x = (ascPochhammer ℝ n).eval x := by
  induction n generalizing x with
  | zero => simp [Real.Gamma_ne_zero hx]
  | succ n ih =>
    have hxn : x + n ≠ 0 := fun h ↦ hx n (by linarith)
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ← ih x hx,
      Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hxn]
    ring

private lemma integral_exp_neg_mul_rpow_add_nat_complex {lam ν : ℝ} (hlam : 0 < lam)
    (hν : -1 < ν) (j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j) =
      ((Real.Gamma (ν + 1) / lam ^ (ν + 1) : ℝ) : ℂ) *
        (ascPochhammer ℂ j).eval ((ν : ℂ) + 1) / (lam : ℂ) ^ j := by
  have hreal_int :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-lam * x) * x ^ (ν + j)) =
        (1 / lam) ^ (ν + j + 1) * Real.Gamma (ν + j + 1) := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (a := ν + j + 1) (r := lam) (by linarith [Nat.cast_nonneg (α := ℝ) j]) hlam
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, neg_mul]
    ring
  have hcongr :
      (∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j) =
        ∫ x in Set.Ioi (0 : ℝ), ((Real.exp (-lam * x) * x ^ (ν + j) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [← ofReal_pow, ← ofReal_mul, mul_assoc, ← Real.rpow_natCast x j, ← Real.rpow_add hx]
  rw [hcongr, integral_complex_ofReal, hreal_int]
  have hν1 : 0 < ν + 1 := by linarith
  have hne : ∀ m : ℕ, ν + 1 ≠ -(m : ℝ) := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG : Real.Gamma (ν + j + 1) = (ascPochhammer ℝ j).eval (ν + 1) * Real.Gamma (ν + 1) := by
    have hdiv := real_Gamma_add_nat_div_Gamma_eq (n := j) (ν + 1) hne
    rw [add_right_comm] at hdiv
    exact (div_eq_iff (Real.Gamma_pos_of_pos hν1).ne').mp hdiv
  have hpow : (1 / lam) ^ (ν + j + 1) = (1 / lam) ^ (ν + 1) * (1 / lam) ^ j := by
    rw [show ν + (j : ℝ) + 1 = (ν + 1) + j by ring,
      Real.rpow_add (one_div_pos.mpr hlam), Real.rpow_natCast]
  rw [hG, hpow, one_div, Real.inv_rpow hlam.le, inv_pow]
  push_cast [ofReal_ascPochhammer_eval]
  ring

/-- **Laplace transform of a terminating Kummer polynomial**: for `n : ℕ`, `lam > 0`, `ν > -1`,
and `γ, k : ℂ`,
`∫ x in Ioi 0, (exp (-lam * x) * x ^ ν : ℂ) * kummerM (-n) γ (k * x) =`
`(Γ(ν + 1) / lam ^ (ν + 1)) * ₂F₁(-n, ν + 1; γ; k / lam)`. -/
theorem integral_exp_neg_mul_rpow_mul_kummerM_neg_natCast (n : ℕ) {lam ν : ℝ}
    (hlam : 0 < lam) (hν : -1 < ν) (γ k : ℂ) :
    (∫ x in Set.Ioi (0 : ℝ),
      ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * kummerM (-(n : ℂ)) γ (k * (x : ℂ))) =
      ((Real.Gamma (ν + 1) / lam ^ (ν + 1) : ℝ) : ℂ) *
        ordinaryHypergeometric (-(n : ℂ)) ((ν : ℂ) + 1) γ (k / (lam : ℂ)) := by
  have hint : ∀ j ∈ Finset.range (n + 1),
      IntegrableOn (fun x : ℝ ↦
        ((ascPochhammer ℂ j).eval (-(n : ℂ)) / ((ascPochhammer ℂ j).eval γ * (j ! : ℂ)) *
          k ^ j) *
        (((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j)) (Set.Ioi 0) := by
    intro j _
    have hreal := (integrableOn_exp_neg_mul_rpow_add_nat hlam hν j).ofReal (𝕜 := ℂ)
    have hcongr : IntegrableOn (fun x : ℝ ↦
        ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j) (Set.Ioi 0) := by
      refine hreal.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [← ofReal_pow, ← ofReal_mul, mul_assoc, ← Real.rpow_natCast x j, ← Real.rpow_add hx]
      simp
    exact hcongr.const_mul _
  have hcongr_lhs :
      (∫ x in Set.Ioi (0 : ℝ),
        ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * kummerM (-(n : ℂ)) γ (k * (x : ℂ))) =
        ∫ x in Set.Ioi (0 : ℝ), ∑ j ∈ Finset.range (n + 1),
          ((ascPochhammer ℂ j).eval (-(n : ℂ)) / ((ascPochhammer ℂ j).eval γ * (j ! : ℂ)) *
            k ^ j) *
          (((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [kummerM_neg_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  rw [hcongr_lhs, integral_finsetSum _ hint]
  have hrhs_term : ∀ j : ℕ, j ∉ Finset.range (n + 1) →
      ordinaryHypergeometricCoefficient (-(n : ℂ)) ((ν : ℂ) + 1) γ j *
        (k / (lam : ℂ)) ^ j = 0 := by
    intro j hj
    have hlt : n < j := by
      rw [Finset.mem_range, not_lt] at hj
      omega
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_neg_natCast_of_lt hlt]
    simp
  rw [ordinaryHypergeometric,
    ordinaryHypergeometric_sum_eq (𝕂 := ℂ) (𝔸 := ℂ) (-(n : ℂ)) ((ν : ℂ) + 1) γ]
  simp only [smul_eq_mul]
  rw [tsum_eq_sum hrhs_term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_exp_neg_mul_rpow_add_nat_complex hlam hν j]
  simp only [ordinaryHypergeometricCoefficient, div_pow]
  ring

end Complex

namespace Real

/-- **Real Laplace transform of a terminating Kummer polynomial**: for `n : ℕ`, `lam > 0`,
`ν > -1`, and real `γ, k : ℝ`,
`∫ x in Ioi 0, Real.exp (-lam * x) * x ^ ν * (Complex.kummerM (-n) γ (k * x)).re =`
`(Real.Gamma (ν + 1) / lam ^ (ν + 1)) * ₂F₁(-n, ν + 1; γ; k / lam)`. -/
theorem integral_exp_neg_mul_rpow_mul_kummerM_neg_natCast (n : ℕ) {lam ν : ℝ}
    (hlam : 0 < lam) (hν : -1 < ν) (γ k : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ),
      Real.exp (-lam * x) * x ^ ν * (Complex.kummerM (-(n : ℂ)) (γ : ℂ) ((k * x : ℝ) : ℂ)).re) =
      (Real.Gamma (ν + 1) / lam ^ (ν + 1)) *
        ordinaryHypergeometric (-(n : ℝ)) (ν + 1) γ (k / lam) := by
  have hC := Complex.integral_exp_neg_mul_rpow_mul_kummerM_neg_natCast n hlam hν (γ : ℂ) (k : ℂ)
  have hint : IntegrableOn (fun x : ℝ ↦
      ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) *
        Complex.kummerM (-(n : ℂ)) (γ : ℂ) ((k : ℂ) * (x : ℂ))) (Set.Ioi 0) := by
    have hsum : IntegrableOn (fun x : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((ascPochhammer ℂ j).eval (-(n : ℂ)) /
          ((ascPochhammer ℂ j).eval (γ : ℂ) * (j ! : ℂ)) * (k : ℂ) ^ j) *
        (((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j)) (Set.Ioi 0) := by
      refine integrable_finsetSum _ fun j _ ↦ ?_
      have hreal := (Complex.integrableOn_exp_neg_mul_rpow_add_nat hlam hν j).ofReal (𝕜 := ℂ)
      have hcongr : IntegrableOn (fun x : ℝ ↦
          ((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) * (x : ℂ) ^ j) (Set.Ioi 0) := by
        refine hreal.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
        dsimp only
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, mul_assoc, ← Real.rpow_natCast x j,
          ← Real.rpow_add hx]
        simp
      exact hcongr.const_mul _
    refine hsum.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Complex.kummerM_neg_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hre := congrArg Complex.re hC
  rw [← RCLike.re_to_complex, ← integral_re hint] at hre
  have hlhs :
      (∫ x in Set.Ioi (0 : ℝ),
        Real.exp (-lam * x) * x ^ ν *
          (Complex.kummerM (-(n : ℂ)) (γ : ℂ) ((k * x : ℝ) : ℂ)).re) =
        ∫ x in Set.Ioi (0 : ℝ), RCLike.re
          (((Real.exp (-lam * x) * x ^ ν : ℝ) : ℂ) *
            Complex.kummerM (-(n : ℂ)) (γ : ℂ) ((k : ℂ) * (x : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.ofReal_mul]
  rw [hlhs, hre]
  have hhg :
      ((ordinaryHypergeometric (-(n : ℝ)) (ν + 1) γ (k / lam) : ℝ) : ℂ) =
        ordinaryHypergeometric (-(n : ℂ)) ((ν : ℂ) + 1) (γ : ℂ) ((k : ℂ) / (lam : ℂ)) := by
    rw [ordinaryHypergeometric_eq_tsum (𝕂 := ℝ) (𝔸 := ℝ) (-(n : ℝ)) (ν + 1) γ,
      ordinaryHypergeometric_eq_tsum (𝕂 := ℂ) (𝔸 := ℂ) (-(n : ℂ)) ((ν : ℂ) + 1) (γ : ℂ),
      Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
      Complex.ofReal_pow, ofReal_ascPochhammer_eval]
  have hrhs :
      ((Real.Gamma (ν + 1) / lam ^ (ν + 1) : ℝ) : ℂ) *
        ordinaryHypergeometric (-(n : ℂ)) ((ν : ℂ) + 1) (γ : ℂ) ((k : ℂ) / (lam : ℂ)) =
        (((Real.Gamma (ν + 1) / lam ^ (ν + 1)) *
          ordinaryHypergeometric (-(n : ℝ)) (ν + 1) γ (k / lam) : ℝ) : ℂ) := by
    rw [← hhg, Complex.ofReal_mul]
  rw [hrhs, Complex.ofReal_re]

end Real

namespace Complex

/-! ### 5. Gamma Ratio Reflection and Pochhammer Quotient -/

/-- **Pochhammer quotient representation of `Gamma z / Gamma (z - n)`**: for `z : ℂ` and `n : ℕ`
such that `z - n` is not a nonpositive integer (in particular, whenever `z ∉ ℤ`),
`Gamma z / Gamma (z - n) = (ascPochhammer ℂ n).eval (z - n)`. -/
theorem Gamma_div_Gamma_sub_natCast_eq_ascPochhammer {z : ℂ} {n : ℕ}
    (hz : ∀ m : ℕ, z - n ≠ -m) :
    Gamma z / Gamma (z - n) = (ascPochhammer ℂ n).eval (z - n) := by
  have h := Gamma_add_nat_div_Gamma_eq (n := n) (z - n) hz
  simpa only [sub_add_cancel] using h

/-- **Reflected Gamma ratio under integer shifts**: for any non-integer `z : ℂ`
(`∀ k : ℤ, z ≠ k`) and `n : ℕ`,
`Gamma z / Gamma (z - n) = (-1) ^ n * Gamma (-z + n + 1) / Gamma (-z + 1)`. -/
theorem Gamma_div_Gamma_sub_natCast {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) (n : ℕ) :
    Gamma z / Gamma (z - n) = (-1 : ℂ) ^ n * Gamma (-z + n + 1) / Gamma (-z + 1) := by
  have hzn : ∀ m : ℕ, z - n ≠ -m := fun m h ↦
    hz ((n : ℤ) - (m : ℤ)) (by push_cast; linear_combination h)
  have hnz1 : ∀ m : ℕ, -z + 1 ≠ -m := fun m h ↦
    hz ((m : ℤ) + 1) (by push_cast; linear_combination -h)
  have hPoch := Gamma_div_Gamma_sub_natCast_eq_ascPochhammer (z := z) (n := n) hzn
  have hPoch_neg := Gamma_add_nat_div_Gamma_eq (n := n) (-z + 1) hnz1
  have href : (ascPochhammer ℂ n).eval (z - n) =
      (-1 : ℂ) ^ n * (ascPochhammer ℂ n).eval (-z + 1) := by
    have h := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat (R := ℂ) n (-z + 1)
    rw [show 1 - (-z + 1) - (n : ℂ) = z - n by ring] at h
    exact h
  rw [hPoch, href, ← hPoch_neg, show -z + 1 + (n : ℂ) = -z + n + 1 by ring, mul_div_assoc']

/-! ### 6. Positive and Negative Witnesses -/

/-- Positive witness for terminating Kummer polynomial at `n = 1`:
`Complex.kummerM (-1) 2 z = 1 - z / 2`. -/
theorem kummerM_neg_one_two (z : ℂ) :
    kummerM (-1 : ℂ) 2 z = 1 - z / 2 := by
  rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, kummerM_neg_natCast_eq_sum_choose,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, one_mul, div_one]
  ring

/-- Positive witness for even physicists' Hermite reduction at `n = 1`:
`aeval z (physicistsHermite 2) = -2 * kummerM (-1) (1 / 2) (z ^ 2) = 4 * z ^ 2 - 2`. -/
theorem physicistsHermite_two_eq_kummerM_witness (z : ℂ) :
    Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite 2) =
      -2 * kummerM (-1 : ℂ) (1 / 2 : ℂ) (z ^ 2) := by
  have h := physicistsHermite_two_mul_eq_kummerM 1 z
  simpa using h

/-- Positive witness for odd physicists' Hermite reduction at `n = 1`:
`aeval z (physicistsHermite 3) = -12 * z * kummerM (-1) (3 / 2) (z ^ 2)`. -/
theorem physicistsHermite_three_eq_kummerM_witness (z : ℂ) :
    Polynomial.aeval z (PaperLib.Polynomial.physicistsHermite 3) =
      -12 * z * kummerM (-1 : ℂ) (3 / 2 : ℂ) (z ^ 2) := by
  have h := physicistsHermite_two_mul_add_one_eq_kummerM 1 z
  have hfact : (((2 * 1 + 1)! : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  have h1 : (1 ! : ℂ) = 1 := by norm_num
  rw [hfact, h1] at h
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, h, show -((1 : ℕ) : ℂ) = -1 by norm_num]
  ring

/-- Positive witness for `Complex.Gamma_div_Gamma_sub_natCast` at `z = 1 / 2, n = 1`:
`Gamma (1 / 2) / Gamma (1 / 2 - 1) = (-1) ^ 1 * Gamma (-(1 / 2) + 1 + 1) / Gamma (-(1 / 2) + 1)`. -/
theorem Gamma_div_Gamma_sub_natCast_half_one_witness :
    Gamma (1 / 2 : ℂ) / Gamma ((1 / 2 : ℂ) - 1) =
      (-1 : ℂ) ^ 1 * Gamma (-(1 / 2 : ℂ) + 1 + 1) / Gamma (-(1 / 2 : ℂ) + 1) := by
  have hnz : ∀ k : ℤ, (1 / 2 : ℂ) ≠ k := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
    have h2 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
    have h2Z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  simpa using Gamma_div_Gamma_sub_natCast hnz 1

/-- Negative sharpness witness at integer pole `z = 2, n = 1`: under totalized `Complex.Gamma`,
`Gamma 2 / Gamma (2 - 1) = 1 ≠ 0 = (-1) ^ 1 * Gamma (-2 + 1 + 1) / Gamma (-2 + 1)`. -/
theorem not_Gamma_div_Gamma_sub_natCast_two_one :
    Gamma (2 : ℂ) / Gamma ((2 : ℂ) - 1) ≠
      (-1 : ℂ) ^ 1 * Gamma (-(2 : ℂ) + 1 + 1) / Gamma (-(2 : ℂ) + 1) := by
  have hG2 : Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Gamma_nat_eq_factorial]
    simp
  rw [show (2 : ℂ) - 1 = 1 by ring, show -(2 : ℂ) + 1 + 1 = 0 by ring,
    show -(2 : ℂ) + 1 = -((1 : ℕ) : ℂ) by norm_num, hG2, Gamma_one, Gamma_zero,
    Gamma_neg_nat_eq_zero]
  norm_num

/-- Positive integer-argument witness for `Complex.Gamma_div_Gamma_sub_natCast_eq_ascPochhammer`
at `z = 3, n = 2`: `Gamma 3 / Gamma (3 - 2) = (ascPochhammer ℂ 2).eval (3 - 2) = 2`. -/
theorem Gamma_div_Gamma_sub_natCast_eq_ascPochhammer_three_two :
    Gamma (3 : ℂ) / Gamma ((3 : ℂ) - (2 : ℕ)) =
      (ascPochhammer ℂ 2).eval ((3 : ℂ) - (2 : ℕ)) := by
  refine Gamma_div_Gamma_sub_natCast_eq_ascPochhammer (z := 3) (n := 2) fun m h ↦ ?_
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.natCast_re, Complex.neg_re] at hre
  norm_num at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Negative sharpness witness for `Complex.Gamma_div_Gamma_sub_natCast_eq_ascPochhammer` at
`z = 0, n = 1`: under totalized `Complex.Gamma`, `Gamma 0 / Gamma (-1) = 0 ≠ -1 = (0 - 1)_1`. -/
theorem not_Gamma_div_Gamma_sub_natCast_eq_ascPochhammer_zero_one :
    Gamma (0 : ℂ) / Gamma ((0 : ℂ) - (1 : ℕ)) ≠
      (ascPochhammer ℂ 1).eval ((0 : ℂ) - (1 : ℕ)) := by
  rw [show (0 : ℂ) - ((1 : ℕ) : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Gamma_zero,
    Gamma_neg_nat_eq_zero, zero_div, ascPochhammer_one, eval_X]
  norm_num

end Complex

end

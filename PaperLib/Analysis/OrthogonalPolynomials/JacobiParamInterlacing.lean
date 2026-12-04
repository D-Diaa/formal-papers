module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.JacobiInterlacing
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Topology.Algebra.Polynomial

/-!
# Contiguous Parameter Shifts and Zero Interlacing for Jacobi Polynomials

Develops `Polynomial.IsPosLeadRealRooted` results for classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`, building on
`PaperLib.Polynomial.leadingCoeff_jacobiPoly_pos` from
`PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.JacobiInterlacing`), cleared contiguous
parameter-shift polynomial identities over any characteristic-zero field `K`, strict alternating
derivative signs at the ascending Jacobi zeros `Polynomial.jacobiZero`, a general derivative-sign
criterion for strict zero interlacing and Brändén interlacing, and strict zero interlacing across
all six classical and Driver–Jordaan–Mbuyi contiguous parameter shifts `(α, β)`, `(α + 1, β)`,
`(α, β + 1)`, `(α + 1, β + 1)`, `(α + 2, β)`, and `(α, β + 2)`, together with a concrete sharpness
counterexample at `(α + 3, β)`.

## Main results

* Positive-leading real-rootedness and descending root bridge:
  `PaperLib.Polynomial.isPosLeadRealRooted_jacobiPoly`,
  `PaperLib.Polynomial.sortedRootsDesc_jacobiPoly`.
* Cleared contiguous parameter-shift identities over characteristic-zero fields:
  `PaperLib.Polynomial.one_sub_X_mul_jacobiPoly_cleared`,
  `PaperLib.Polynomial.jacobiPoly_linear_contiguous`,
  `PaperLib.Polynomial.jacobiPoly_add_one_left_contiguous`,
  `PaperLib.Polynomial.jacobiPoly_add_one_right_contiguous`,
  `PaperLib.Polynomial.jacobiPoly_add_two_left_contiguous`,
  `PaperLib.Polynomial.jacobiPoly_add_two_right_contiguous`.
* Derivative sign alternation and general zero-interlacing criterion:
  `PaperLib.Polynomial.eval_derivative_jacobiPoly_jacobiZero_sign_pos`,
  `PaperLib.Polynomial.eval_jacobiPoly_add_one_both_jacobiZero_sign_pos`,
  `PaperLib.Polynomial.jacobiZero_interlaces_of_eval_mul_derivative_pos`.
* Strict zero interlacing, `BrandenInterlaces`, and coprimality for parameter shifts:
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_self`,
  `PaperLib.Polynomial.jacobiZero_self_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_self`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_self`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_one_left`,
  `PaperLib.Polynomial.jacobiZero_add_one_left_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_add_one_left`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_add_one_left`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_one_right`,
  `PaperLib.Polynomial.jacobiZero_add_one_right_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_add_one_right`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_add_one_right`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_one_both`,
  `PaperLib.Polynomial.jacobiZero_add_one_both_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_add_one_both`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_add_one_both`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_two_left`,
  `PaperLib.Polynomial.jacobiZero_add_two_left_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_add_two_left`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_add_two_left`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_two_right`,
  `PaperLib.Polynomial.jacobiZero_add_two_right_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.brandenInterlaces_jacobiPoly_add_two_right`,
  `PaperLib.Polynomial.isCoprime_jacobiPoly_add_two_right`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_two_left_sub_one`,
  `PaperLib.Polynomial.jacobiZero_add_two_left_sub_one_lt_jacobiZero`.
* Sharpness of the step-two shift bound (`t = 3` failure):
  `PaperLib.Polynomial.jacobiZero_three_zero_one`,
  `PaperLib.Polynomial.jacobiZero_zero_zero_two_zero`,
  `PaperLib.Polynomial.jacobiZero_add_three_left_sharpness`,
  `PaperLib.Polynomial.not_brandenInterlaces_jacobiPoly_three_zero_one`.

## References

* K. Driver, K. Jordaan, and N. Mbuyi, *Interlacing of the zeros of Jacobi polynomials with
  different parameters*, Numer. Algorithms 49 (2008), 143–152, doi:10.1007/s11075-008-9162-2.
* G. Freud, *Orthogonal Polynomials*, Elsevier, 1971, doi:10.1016/c2013-0-02379-1.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, doi:10.1093/oso/9780198506720.001.0001.
* E. A. van Doorn, *Representations and bounds for zeros of orthogonal polynomials and eigenvalues
  of sign-symmetric tri-diagonal matrices*, J. Approx. Theory 51 (1987), 254–266,
  doi:10.1016/0021-9045(87)90038-4.
* Á. Elbert, *Some recent results on the zeros of Bessel functions and orthogonal polynomials*,
  J. Comput. Appl. Math. 133 (2001), 65–83, doi:10.1016/s0377-0427(00)00635-x.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat Polynomial

namespace PaperLib.Polynomial

section PosLeadRealRooted

/-- Every classical Jacobi polynomial `jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) is positive-leading
real-rooted. -/
theorem isPosLeadRealRooted_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).IsPosLeadRealRooted :=
  ⟨splits_jacobiPoly hα hβ n, leadingCoeff_jacobiPoly_pos hα hβ n⟩

end PosLeadRealRooted

section ContiguousIdentities

private lemma succ_mul_choose {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma succ_mul_choose_eq_sub {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = (a - k) * Ring.choose a k := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h
  linear_combination h

private lemma c_inv_two_mul_two {K : Type*} [Field K] [CharZero K] :
    (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

variable (K : Type*) [Field K] [CharZero K]

/-- Multiplication by `(1 - X) / 2` lowering `α + 1` to `α` (cleared denominator form) over any
characteristic-zero field `K`:
`(2n + α + β + 2) ((1 - X) / 2) P_n^{(α + 1, β)} = -(n + 1) P_{n + 1}^{(α, β)}
  + (n + α + 1) P_n^{(α, β)}`. -/
theorem one_sub_X_mul_jacobiPoly_cleared (α β : K) (n : ℕ) :
    C (2 * (n : K) + α + β + 2) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) β n =
      -C ((n : K) + 1) * jacobiPoly K α β (n + 1) +
        C ((n : K) + α + 1) * jacobiPoly K α β n := by
  have h := congrArg (fun P : K[X] ↦ P.comp (-X)) (one_add_X_mul_jacobiPoly_cleared K β α n)
  simp only [mul_comp, add_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at h
  have h1X : (-X + 1 : K[X]) = 1 - X := by ring
  have hsign : C ((-1 : K) ^ n) * C ((-1 : K) ^ n) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hsign' : C ((-1 : K) ^ n) * C ((-1 : K) ^ (n + 1)) = -1 := by
    rw [← map_mul, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, map_neg, map_one]
  have hmul := congrArg (C ((-1 : K) ^ n) * ·) h
  rw [h1X, show 2 * (n : K) + β + α + 2 = 2 * (n : K) + α + β + 2 by ring] at hmul
  linear_combination hmul -
    (C (2 * (n : K) + α + β + 2) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) β n -
      C ((n : K) + α + 1) * jacobiPoly K α β n) * hsign +
    (C ((n : K) + 1) * jacobiPoly K α β (n + 1)) * hsign'

/-- Contiguous identity relating `P_n^{(α, β + 1)}`, `P_{n + 1}^{(α, β)}`, and
`P_n^{(α + 1, β + 1)}` over any characteristic-zero field `K`:
`(n + α + 1) P_n^{(α, β + 1)} - (n + 1) P_{n + 1}^{(α, β)}
  = (n + α + β + 2) ((1 - X) / 2) P_n^{(α + 1, β + 1)}`. -/
theorem jacobiPoly_add_one_right_contiguous (α β : K) (n : ℕ) :
    C ((n : K) + α + 1) * jacobiPoly K α (β + 1) n -
      C ((n : K) + 1) * jacobiPoly K α β (n + 1) =
      C ((n : K) + α + β + 2) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) (β + 1) n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hnegA : C (2 : K)⁻¹ * (1 - X) = -A := by simp only [A]; ring
  rw [hnegA, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
  change C ((n : K) + α + 1) * ∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose ((n : K) + α + (β + 1) + j) j) * A ^ j -
    C ((n : K) + 1) * ∑ j ∈ range (n + 2),
      C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - j) *
        Ring.choose (((n + 1 : ℕ) : K) + α + β + j) j) * A ^ j =
    C ((n : K) + α + β + 2) * (-A) * ∑ j ∈ range (n + 1),
      C (Ring.choose (α + 1 + n) (n - j) *
        Ring.choose ((n : K) + (α + 1) + (β + 1) + j) j) * A ^ j
  rw [sum_range_succ' _ n, sum_range_succ' _ (n + 1), sum_range_succ _ n, sum_range_succ _ n,
    mul_add, mul_add, mul_add, mul_add, mul_sum, mul_sum, mul_sum]
  have h0 : C ((n : K) + α + 1) *
      (C (Ring.choose (α + n) (n - 0) * Ring.choose ((n : K) + α + (β + 1) + (0 : ℕ)) 0) * A ^ 0) -
    C ((n : K) + 1) *
      (C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - 0) *
        Ring.choose (((n + 1 : ℕ) : K) + α + β + (0 : ℕ)) 0) * A ^ 0) = 0 := by
    have hc := succ_mul_choose (α + ((n + 1 : ℕ) : K)) n
    rw [show α + ((n + 1 : ℕ) : K) - 1 = α + (n : K) by push_cast; ring] at hc
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero, Ring.choose_zero_right, mul_one, pow_zero,
      ← map_mul, ← map_sub, C_eq_zero]
    push_cast at hc ⊢
    rw [show α + ((n : K) + 1) = (n : K) + α + 1 by ring] at hc ⊢
    linear_combination -hc
  have htop : -C ((n : K) + 1) *
      (C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - (n + 1)) *
        Ring.choose (((n + 1 : ℕ) : K) + α + β + ((n + 1 : ℕ) : K)) (n + 1)) * A ^ (n + 1)) =
    C ((n : K) + α + β + 2) * (-A) *
      (C (Ring.choose (α + 1 + n) (n - n) *
        Ring.choose ((n : K) + (α + 1) + (β + 1) + n) n) * A ^ n) := by
    have hc := succ_mul_choose_eq_sub (((n : K) + α + β + 2) + (n : K)) n
    rw [show ((n : K) + α + β + 2) + (n : K) - (n : K) = (n : K) + α + β + 2 by ring] at hc
    have h1 : (((n + 1 : ℕ) : K) + α + β + ((n + 1 : ℕ) : K)) =
        ((n : K) + α + β + 2) + (n : K) := by
      push_cast; ring
    have h2 : ((n : K) + (α + 1) + (β + 1) + (n : K)) = ((n : K) + α + β + 2) + (n : K) := by ring
    simp only [Nat.sub_self, Ring.choose_zero_right, one_mul, h1, h2]
    calc -C ((n : K) + 1) *
          (C (Ring.choose (((n : K) + α + β + 2) + (n : K)) (n + 1)) * A ^ (n + 1))
        = -C (((n : K) + 1) * Ring.choose (((n : K) + α + β + 2) + (n : K)) (n + 1)) *
            A ^ (n + 1) := by rw [map_mul]; ring
      _ = -C (((n : K) + α + β + 2) * Ring.choose (((n : K) + α + β + 2) + (n : K)) n) *
            A ^ (n + 1) := by rw [hc]
      _ = _ := by rw [map_mul, pow_succ]; ring
  have hmid : (∑ r ∈ range n, C ((n : K) + α + 1) *
        (C (Ring.choose (α + n) (n - (r + 1)) *
          Ring.choose ((n : K) + α + (β + 1) + ((r + 1 : ℕ) : K)) (r + 1)) * A ^ (r + 1))) -
      (∑ r ∈ range n, C ((n : K) + 1) *
        (C (Ring.choose (α + ((n + 1 : ℕ) : K)) (n + 1 - (r + 1)) *
          Ring.choose (((n + 1 : ℕ) : K) + α + β + ((r + 1 : ℕ) : K)) (r + 1)) * A ^ (r + 1))) =
    ∑ r ∈ range n, C ((n : K) + α + β + 2) * (-A) *
      (C (Ring.choose (α + 1 + n) (n - r) *
        Ring.choose ((n : K) + (α + 1) + (β + 1) + r) r) * A ^ r) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := mem_range.mp hr
    have hc1 := succ_mul_choose (α + 1 + (n : K)) (n - 1 - r)
    have hsub : ((n - 1 - r : ℕ) : K) + 1 = (n : K) - (r : K) := by
      rw [Nat.cast_sub (by omega : r ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
    rw [show n - 1 - r + 1 = n - r by omega, hsub,
      show α + 1 + (n : K) - 1 = α + (n : K) by ring] at hc1
    have hc2 := succ_mul_choose_eq_sub ((n : K) + α + β + 2 + (r : K)) r
    rw [show (n : K) + α + β + 2 + (r : K) - (r : K) = (n : K) + α + β + 2 by ring] at hc2
    have ha1 : α + ((n + 1 : ℕ) : K) = α + 1 + (n : K) := by push_cast; ring
    have hb1 : (n : K) + α + (β + 1) + ((r + 1 : ℕ) : K) = (n : K) + α + β + 2 + (r : K) := by
      push_cast; ring
    have hb2 : ((n + 1 : ℕ) : K) + α + β + ((r + 1 : ℕ) : K) = (n : K) + α + β + 2 + (r : K) := by
      push_cast; ring
    have hb3 : (n : K) + (α + 1) + (β + 1) + (r : K) = (n : K) + α + β + 2 + (r : K) := by ring
    rw [show n - (r + 1) = n - 1 - r by omega, Nat.succ_sub_succ_eq_sub, ha1, hb1, hb2, hb3]
    have hscalar : ((n : K) + α + 1) *
        (Ring.choose (α + n) (n - 1 - r) * Ring.choose ((n : K) + α + β + 2 + r) (r + 1)) -
      ((n : K) + 1) *
        (Ring.choose (α + 1 + n) (n - r) * Ring.choose ((n : K) + α + β + 2 + r) (r + 1)) =
      -((n : K) + α + β + 2) *
        (Ring.choose (α + 1 + n) (n - r) * Ring.choose ((n : K) + α + β + 2 + r) r) := by
      linear_combination
        -Ring.choose ((n : K) + α + β + 2 + r) (r + 1) * hc1 -
          Ring.choose (α + 1 + n) (n - r) * hc2
    calc C ((n : K) + α + 1) *
            (C (Ring.choose (α + n) (n - 1 - r) *
              Ring.choose ((n : K) + α + β + 2 + r) (r + 1)) * A ^ (r + 1)) -
          C ((n : K) + 1) *
            (C (Ring.choose (α + 1 + n) (n - r) *
              Ring.choose ((n : K) + α + β + 2 + r) (r + 1)) * A ^ (r + 1))
        = C (((n : K) + α + 1) *
              (Ring.choose (α + n) (n - 1 - r) *
                Ring.choose ((n : K) + α + β + 2 + r) (r + 1)) -
            ((n : K) + 1) *
              (Ring.choose (α + 1 + n) (n - r) *
                Ring.choose ((n : K) + α + β + 2 + r) (r + 1))) * A ^ (r + 1) := by
          simp only [map_sub, map_mul]; ring
      _ = C (-((n : K) + α + β + 2) *
            (Ring.choose (α + 1 + n) (n - r) *
              Ring.choose ((n : K) + α + β + 2 + r) r)) * A ^ (r + 1) := by rw [hscalar]
      _ = _ := by simp only [map_neg, map_mul, pow_succ]; ring
  linear_combination h0 + hmid + htop

/-- Contiguous identity relating `P_n^{(α + 1, β)}`, `P_{n + 1}^{(α, β)}`, and
`P_n^{(α + 1, β + 1)}` over any characteristic-zero field `K`:
`(n + β + 1) P_n^{(α + 1, β)} + (n + 1) P_{n + 1}^{(α, β)}
  = (n + α + β + 2) ((X + 1) / 2) P_n^{(α + 1, β + 1)}`. -/
theorem jacobiPoly_add_one_left_contiguous (α β : K) (n : ℕ) :
    C ((n : K) + β + 1) * jacobiPoly K (α + 1) β n +
      C ((n : K) + 1) * jacobiPoly K α β (n + 1) =
      C ((n : K) + α + β + 2) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) n := by
  have h := congrArg (fun P : K[X] ↦ P.comp (-X))
    (jacobiPoly_add_one_right_contiguous K β α n)
  simp only [sub_comp, mul_comp, C_comp, X_comp, one_comp, jacobiPoly_comp_neg_X] at h
  have hX1 : (1 - -X : K[X]) = X + 1 := by ring
  have hsign : C ((-1 : K) ^ n) * C ((-1 : K) ^ n) = 1 := by
    rw [← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one]
  have hsign' : C ((-1 : K) ^ n) * C ((-1 : K) ^ (n + 1)) = -1 := by
    rw [← map_mul, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul, map_neg, map_one]
  have hmul := congrArg (C ((-1 : K) ^ n) * ·) h
  rw [hX1, show (n : K) + β + α + 2 = (n : K) + α + β + 2 by ring] at hmul
  linear_combination hmul -
    (C ((n : K) + β + 1) * jacobiPoly K (α + 1) β n -
      C ((n : K) + α + β + 2) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) n) *
      hsign +
    (C ((n : K) + 1) * jacobiPoly K α β (n + 1)) * hsign'

/-- Gauss linear contiguous relation for Jacobi polynomials over any characteristic-zero field `K`:
`((1 - X) / 2) P_n^{(α + 1, β)} + ((X + 1) / 2) P_n^{(α, β + 1)} = P_n^{(α, β)}`. -/
theorem jacobiPoly_linear_contiguous (α β : K) (n : ℕ) :
    (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) β n +
      (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K α (β + 1) n =
      jacobiPoly K α β n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hnegA : C (2 : K)⁻¹ * (1 - X) = -A := by simp only [A]; ring
  have hB : C (2 : K)⁻¹ * (X + 1) = 1 + A := by
    calc C (2 : K)⁻¹ * (X + 1) = C (2 : K)⁻¹ * C 2 + A := by simp only [A, map_ofNat]; ring
      _ = 1 + A := by rw [c_inv_two_mul_two]
  have hsplit : (-A) * jacobiPoly K (α + 1) β n + (1 + A) * jacobiPoly K α (β + 1) n =
      jacobiPoly K α (β + 1) n + A * (jacobiPoly K α (β + 1) n - jacobiPoly K (α + 1) β n) := by
    ring
  rw [hnegA, hB, hsplit]
  have hdiff : A * (jacobiPoly K α (β + 1) n - jacobiPoly K (α + 1) β n) =
      -∑ r ∈ range n,
        C (Ring.choose (α + n) (n - 1 - r) * Ring.choose ((n : K) + α + β + 1 + r) r) *
          A ^ (r + 1) := by
    rw [jacobiPoly_eq_sum_sub_one, jacobiPoly_eq_sum_sub_one]
    change A * (∑ j ∈ range (n + 1),
        C (Ring.choose (α + n) (n - j) * Ring.choose ((n : K) + α + (β + 1) + j) j) * A ^ j -
      ∑ j ∈ range (n + 1),
        C (Ring.choose (α + 1 + n) (n - j) * Ring.choose ((n : K) + (α + 1) + β + j) j) * A ^ j) = _
    rw [← sum_sub_distrib, sum_range_succ _ n]
    have htop :
        C (Ring.choose (α + n) (n - n) * Ring.choose ((n : K) + α + (β + 1) + n) n) * A ^ n -
          C (Ring.choose (α + 1 + n) (n - n) * Ring.choose ((n : K) + (α + 1) + β + n) n) *
            A ^ n = 0 := by
      simp only [Nat.sub_self, Ring.choose_zero_right, one_mul,
        show (n : K) + α + (β + 1) + n = (n : K) + (α + 1) + β + n by ring, sub_self]
    rw [htop, add_zero, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n := mem_range.mp hr
    have hpas := Ring.choose_succ_succ (α + (n : K)) (n - 1 - r)
    rw [show n - 1 - r + 1 = n - r by omega, show α + (n : K) + 1 = α + 1 + (n : K) by ring] at hpas
    have hb1 : (n : K) + α + (β + 1) + (r : K) = (n : K) + α + β + 1 + (r : K) := by ring
    have hb2 : (n : K) + (α + 1) + β + (r : K) = (n : K) + α + β + 1 + (r : K) := by ring
    rw [hb1, hb2, hpas]
    simp only [map_add, map_mul, pow_succ]
    ring
  rw [hdiff, jacobiPoly_eq_sum_sub_one K α (β + 1) n, jacobiPoly_eq_sum_sub_one K α β n]
  change (∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose ((n : K) + α + (β + 1) + j) j) * A ^ j) + _ =
    ∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose ((n : K) + α + β + j) j) * A ^ j
  rw [sum_range_succ' _ n, sum_range_succ' _ n, ← sum_neg_distrib,
    show ∀ (u v w : K[X]), (u + v) + w = (u + w) + v from fun _ _ _ ↦ by ring,
    ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun r _ ↦ ?_
    have hpas := Ring.choose_succ_succ ((n : K) + α + β + 1 + (r : K)) r
    have hb1 : (n : K) + α + (β + 1) + ((r + 1 : ℕ) : K) =
        ((n : K) + α + β + 1 + (r : K)) + 1 := by push_cast; ring
    have hb2 : (n : K) + α + β + ((r + 1 : ℕ) : K) = (n : K) + α + β + 1 + (r : K) := by
      push_cast; ring
    rw [show n - (r + 1) = n - 1 - r by omega, hb1, hb2, hpas]
    simp only [map_add, map_mul]
    ring
  · simp

/-- Step-two left parameter-shift contiguous identity over any characteristic-zero field `K`:
`(n + 1) P_{n + 1}^{(α, β)} + (n + β + 1) ((1 - X) / 2) P_n^{(α + 2, β)}
  = (α + 1) ((X + 1) / 2) P_n^{(α + 1, β + 1)}`. -/
theorem jacobiPoly_add_two_left_contiguous (α β : K) (n : ℕ) :
    C ((n : K) + 1) * jacobiPoly K α β (n + 1) +
      C ((n : K) + β + 1) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 2) β n =
      C (α + 1) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) n := by
  have h1 := jacobiPoly_add_one_left_contiguous K α β n
  have h2 := jacobiPoly_linear_contiguous K (α + 1) β n
  rw [show α + 1 + 1 = α + 2 by ring] at h2
  have hdiff : C ((n : K) + α + β + 2) - C ((n : K) + β + 1) = C (α + 1) := by
    rw [← map_sub]; congr 1; ring
  linear_combination h1 + C ((n : K) + β + 1) * h2 +
    ((C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K (α + 1) (β + 1) n) * hdiff

/-- Step-two right parameter-shift contiguous identity over any characteristic-zero field `K`:
`(n + α + 1) ((X + 1) / 2) P_n^{(α, β + 2)} - (n + 1) P_{n + 1}^{(α, β)}
  = (β + 1) ((1 - X) / 2) P_n^{(α + 1, β + 1)}`. -/
theorem jacobiPoly_add_two_right_contiguous (α β : K) (n : ℕ) :
    C ((n : K) + α + 1) * (C (2 : K)⁻¹ * (X + 1)) * jacobiPoly K α (β + 2) n -
      C ((n : K) + 1) * jacobiPoly K α β (n + 1) =
      C (β + 1) * (C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) (β + 1) n := by
  have h1 := jacobiPoly_add_one_right_contiguous K α β n
  have h2 := jacobiPoly_linear_contiguous K α (β + 1) n
  rw [show β + 1 + 1 = β + 2 by ring] at h2
  have hdiff : C ((n : K) + α + β + 2) - C ((n : K) + α + 1) = C (β + 1) := by
    rw [← map_sub]; congr 1; ring
  linear_combination h1 + C ((n : K) + α + 1) * h2 +
    ((C (2 : K)⁻¹ * (1 - X)) * jacobiPoly K (α + 1) (β + 1) n) * hdiff

end ContiguousIdentities

section ZeroInterlacing

/-- Explicit identification of the descending root list `(jacobiPoly ℝ α β n).sortedRootsDesc`
with the reversed ascending zero enumeration `j ↦ jacobiZero α β n j.rev` (`-1 < α`, `-1 < β`). -/
theorem sortedRootsDesc_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).sortedRootsDesc =
      List.ofFn fun j : Fin n ↦ jacobiZero α β n j.rev := by
  let rs : List ℝ := List.ofFn fun j : Fin n ↦ jacobiZero α β n j.rev
  have hanti : rs.Pairwise (· > ·) := List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
    simp only [rs, List.length_ofFn] at hi hj
    simp only [rs, List.getElem_ofFn]
    exact strictMono_jacobiZero hα hβ n (Fin.rev_lt_rev.mpr hij)
  have hnd : rs.Nodup := hanti.imp fun h ↦ ne_of_gt h
  have hle : (rs : Multiset ℝ) ≤ (jacobiPoly ℝ α β n).roots := by
    refine Multiset.le_iff_count.mpr fun r ↦ ?_
    by_cases hr : r ∈ rs
    · have hcnt : Multiset.count r (rs : Multiset ℝ) = 1 := by
        rw [Multiset.coe_count, List.Nodup.count hnd, ite_eq_left_iff.mpr fun h ↦ (h hr).elim]
      rcases List.mem_ofFn.mp hr with ⟨j, rfl⟩
      have hmem := Multiset.one_le_count_iff_mem.mpr (jacobiZero_mem_roots hα hβ n j.rev)
      omega
    · rw [Multiset.coe_count, List.count_eq_zero.mpr hr]
      exact Nat.zero_le _
  have hperm : (jacobiPoly ℝ α β n).sortedRootsDesc.Perm rs := by
    rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.coe_card, List.length_ofFn, card_roots_jacobiPoly hα hβ n])]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (pairwise_ge_sortedRootsDesc _) (hanti.imp fun h ↦ le_of_lt h)

/-- Strict alternating sign of `(jacobiPoly ℝ α β (n + 1)).derivative` at the ascending zeros
`jacobiZero α β (n + 1) k` (`-1 < α`, `-1 < β`):
`0 < (-1) ^ (n - k.val) * (P_{n + 1}^{(α, β)})'(x_{k, n + 1}(α, β))`. -/
theorem eval_derivative_jacobiPoly_jacobiZero_sign_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - k.val) *
      (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) := by
  let g := jacobiPoly ℝ α β (n + 1)
  have hg_fac : g = (X - C (jacobiZero α β (n + 1) k)) *
      (C g.leadingCoeff * ∏ j ∈ univ.erase k.rev, (X - C (jacobiZero α β (n + 1) j.rev))) := by
    have hp : g = C g.leadingCoeff * ∏ j : Fin (n + 1), (X - C (jacobiZero α β (n + 1) j.rev)) := by
      have hs : g.Splits := splits_jacobiPoly hα hβ (n + 1)
      conv_lhs => rw [hs.eq_prod_roots, ← coe_sortedRootsDesc g]
      simp only [g, sortedRootsDesc_jacobiPoly hα hβ (n + 1), Multiset.map_coe, Multiset.prod_coe,
        List.map_ofFn, Function.comp_def, List.prod_ofFn]
    conv_lhs => rw [hp, ← mul_prod_erase univ _ (mem_univ k.rev), Fin.rev_rev]
    ring
  have hd_eval : g.derivative.eval (jacobiZero α β (n + 1) k) = g.leadingCoeff *
      ∏ j ∈ univ.erase k.rev, (jacobiZero α β (n + 1) k - jacobiZero α β (n + 1) j.rev) := by
    have hd := congrArg derivative hg_fac
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
    simp [hd, eval_prod]
  have hpow : (-1 : ℝ) ^ (n - k.val) =
      ∏ j ∈ univ.erase k.rev, if j < k.rev then (-1 : ℝ) else 1 := by
    rw [prod_ite, prod_const_one, mul_one, prod_const,
      ← card_image_of_injective _ Fin.val_injective,
      show ((univ.erase k.rev).filter (· < k.rev)).image Fin.val = range (k.rev).val by
        ext m
        simp only [mem_image, mem_filter, mem_erase, mem_univ, and_true, Fin.lt_def, mem_range]
        exact ⟨fun ⟨_, ⟨_, hj⟩, hm⟩ ↦ hm ▸ hj,
          fun hm ↦ ⟨⟨m, by omega⟩, ⟨fun h ↦ hm.ne (congrArg Fin.val h), hm⟩, rfl⟩⟩,
      card_range, show (k.rev).val = n - k.val by simp [Fin.rev]]
  change 0 < (-1 : ℝ) ^ (n - k.val) * g.derivative.eval (jacobiZero α β (n + 1) k)
  rw [hd_eval, show (-1 : ℝ) ^ (n - k.val) * (g.leadingCoeff * ∏ j ∈ univ.erase k.rev,
        (jacobiZero α β (n + 1) k - jacobiZero α β (n + 1) j.rev)) = g.leadingCoeff *
      ∏ j ∈ univ.erase k.rev, ((if j < k.rev then (-1 : ℝ) else 1) *
        (jacobiZero α β (n + 1) k - jacobiZero α β (n + 1) j.rev)) by
    rw [hpow, prod_mul_distrib]; ring]
  refine mul_pos (leadingCoeff_jacobiPoly_pos hα hβ (n + 1)) (prod_pos fun j hj ↦ ?_)
  split_ifs with hlt
  · linarith [strictMono_jacobiZero hα hβ (n + 1) (by simpa using Fin.rev_lt_rev.mpr hlt)]
  · have hgt : k.rev < j := lt_of_le_of_ne (not_lt.mp hlt) (mem_erase.mp hj).1.symm
    linarith [strictMono_jacobiZero hα hβ (n + 1) (by simpa using Fin.rev_lt_rev.mpr hgt)]

/-- Strict alternating sign of `jacobiPoly ℝ (α + 1) (β + 1) n` at the ascending zeros
`jacobiZero α β (n + 1) k` (`-1 < α`, `-1 < β`). -/
theorem eval_jacobiPoly_add_one_both_jacobiZero_sign_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (-1 : ℝ) ^ (n - k.val) *
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval (jacobiZero α β (n + 1) k) := by
  have hd := eval_derivative_jacobiPoly_jacobiZero_sign_pos hα hβ n k
  rw [derivative_jacobiPoly_succ, eval_mul, eval_C] at hd
  have hc : 0 < ((n : ℝ) + α + β + 2) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact pos_of_mul_pos_right
    (show 0 < (((n : ℝ) + α + β + 2) / 2) *
      ((-1 : ℝ) ^ (n - k.val) *
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval (jacobiZero α β (n + 1) k)) by linarith)
    hc.le

/-- General derivative-sign criterion for strict Jacobi zero interlacing: if `-1 < α`, `-1 < β`,
`-1 < α'`, `-1 < β'`, and at every zero `x_k = jacobiZero α β (n + 1) k` the evaluation of
`jacobiPoly ℝ α' β' n` has the same strict sign as `(jacobiPoly ℝ α β (n + 1)).derivative`, then
the zeros of `jacobiPoly ℝ α' β' n` strictly interlace those of `jacobiPoly ℝ α β (n + 1)`,
`jacobiPoly ℝ α' β' n` Brändén-interlaces `jacobiPoly ℝ α β (n + 1)`, and the two polynomials are
coprime. -/
theorem jacobiZero_interlaces_of_eval_mul_derivative_pos {α β α' β' : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (hα' : -1 < α') (hβ' : -1 < β') {n : ℕ}
    (hsign : ∀ k : Fin (n + 1),
      0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
        (jacobiPoly ℝ α' β' n).eval (jacobiZero α β (n + 1) k)) :
    (∀ k : Fin n,
      jacobiZero α β (n + 1) k.castSucc < jacobiZero α' β' n k ∧
        jacobiZero α' β' n k < jacobiZero α β (n + 1) k.succ) ∧
      (jacobiPoly ℝ α' β' n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) ∧
      IsCoprime (jacobiPoly ℝ α' β' n) (jacobiPoly ℝ α β (n + 1)) := by
  let f := jacobiPoly ℝ α' β' n; let g := jacobiPoly ℝ α β (n + 1)
  have hf : f.IsPosLeadRealRooted := isPosLeadRealRooted_jacobiPoly hα' hβ' n
  have hg : g.IsPosLeadRealRooted := isPosLeadRealRooted_jacobiPoly hα hβ (n + 1)
  have hf_sign : ∀ k : Fin (n + 1),
      0 < (-1 : ℝ) ^ (n - k.val) * f.eval (jacobiZero α β (n + 1) k) := fun k ↦ by
    have hd_sign := eval_derivative_jacobiPoly_jacobiZero_sign_pos hα hβ n k
    have hsq := sq_pos_of_ne_zero (right_ne_zero_of_mul hd_sign.ne')
    have hprod := mul_pos hd_sign (hsign k)
    exact pos_of_mul_pos_right (show 0 < (g.derivative.eval (jacobiZero α β (n + 1) k)) ^ 2 *
      ((-1 : ℝ) ^ (n - k.val) * f.eval (jacobiZero α β (n + 1) k)) by linarith) hsq.le
  have hmid : ∀ k : Fin n, ∃ r : ℝ, jacobiZero α β (n + 1) k.castSucc < r ∧
      r < jacobiZero α β (n + 1) k.succ ∧ f.eval r = 0 := fun k ↦ by
    have huv := strictMono_jacobiZero hα hβ (n + 1) k.castSucc_lt_succ
    have hpow : (-1 : ℝ) ^ (n - k.castSucc.val) * (-1 : ℝ) ^ (n - k.succ.val) = -1 := by
      rw [← pow_add, show n - k.castSucc.val + (n - k.succ.val) = 2 * (n - 1 - k.val) + 1 by
        simp; omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have hneg : f.eval (jacobiZero α β (n + 1) k.castSucc) *
        f.eval (jacobiZero α β (n + 1) k.succ) < 0 := by
      have := mul_pos (hf_sign k.castSucc) (hf_sign k.succ); nlinarith
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
    · rcases intermediate_value_Ioo huv.le f.continuous.continuousOn ⟨hu, by nlinarith⟩ with
        ⟨r, ⟨hr1, hr2⟩, hfr⟩; exact ⟨r, hr1, hr2, hfr⟩
    · rcases intermediate_value_Ioo' huv.le f.continuous.continuousOn ⟨by nlinarith, hu⟩ with
        ⟨r, ⟨hr1, hr2⟩, hfr⟩; exact ⟨r, hr1, hr2, hfr⟩
  choose r hr_low hr_high hr_eval using hmid
  have hint_strict : ∀ k : Fin n, jacobiZero α β (n + 1) k.castSucc < jacobiZero α' β' n k ∧
      jacobiZero α' β' n k < jacobiZero α β (n + 1) k.succ := by
    classical
    have huniq := Finset.orderEmbOfFin_unique (card_roots_toFinset_jacobiPoly hα' hβ' n)
      (fun k ↦ Multiset.mem_toFinset.mpr ((mem_roots hf.ne_zero).mpr (hr_eval k)))
      (fun i j hij ↦ lt_trans (hr_high i) (lt_of_le_of_lt ((strictMono_jacobiZero hα hβ
        (n + 1)).monotone (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; omega))
        (hr_low j)))
    intro k; rw [show jacobiZero α' β' n k = r k by
      simpa [jacobiZero_def, card_roots_toFinset_jacobiPoly hα' hβ' n]
        using (congrFun huniq k).symm]
    exact ⟨hr_low k, hr_high k⟩
  have hfsort := sortedRootsDesc_jacobiPoly hα' hβ' n
  have hgsort := sortedRootsDesc_jacobiPoly hα hβ (n + 1)
  have hbi : f.BrandenInterlaces g := by
    refine brandenInterlaces_of_hasInterlacingRoots hf hg ⟨Or.inr (by simp [f, g, hfsort, hgsort]),
      fun i hi _ ↦ ?_, fun i hi _ ↦ ?_⟩ <;>
    (have hi_n : i < n := by simpa [f, hfsort] using hi
     let k : Fin n := (⟨i, hi_n⟩ : Fin n).rev)
    · have hgi : g.sortedRootsDesc[i] = jacobiZero α β (n + 1) k.succ := by
        simp only [g, hgsort, List.getElem_ofFn]; congr 1; ext; simp [Fin.rev, k]; omega
      simpa [f, hfsort, k, hgi] using (hint_strict k).2.le
    · have hgi1 : g.sortedRootsDesc[i + 1] = jacobiZero α β (n + 1) k.castSucc := by
        simp only [g, hgsort, List.getElem_ofFn]; congr 1; ext; simp [Fin.rev, k]
      simpa [f, hfsort, k, hgi1] using (hint_strict k).1.le
  have hcop : IsCoprime f g := by
    classical
    let d := EuclideanDomain.gcd f g; have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
    have hd_ne : d ≠ 0 := fun h0 ↦ hg.ne_zero (zero_dvd_iff.mp (h0 ▸ hd_g))
    have hd_deg : d.natDegree = 0 := by
      by_contra hd_pos
      rcases Multiset.card_pos_iff_exists_mem.mp ((hg.splits.of_dvd hg.ne_zero
        hd_g).natDegree_eq_card_roots ▸ Nat.pos_of_ne_zero hd_pos) with ⟨z, hz⟩
      have hdz : d.eval z = 0 := (mem_roots hd_ne).mp hz
      rcases EuclideanDomain.gcd_dvd_left f g with ⟨q₁, hq₁⟩; rcases hd_g with ⟨q₂, hq₂⟩
      have hfz : f.eval z = 0 := by rw [hq₁, eval_mul, hdz, zero_mul]
      have hgz : g.eval z = 0 := by rw [hq₂, eval_mul, hdz, zero_mul]
      rcases (mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ).mp
        ((mem_roots hg.ne_zero).mpr hgz) with ⟨k, rfl⟩
      have hk := hsign k; rw [show (jacobiPoly ℝ α' β' n).eval _ = 0 from hfz, mul_zero] at hk
      exact lt_irrefl 0 hk
    let c := d.coeff 0; have hd_eq : d = C c := eq_C_of_natDegree_eq_zero hd_deg
    have hc_ne : c ≠ 0 := fun hc0 ↦ hd_ne (by rw [hd_eq, hc0, map_zero])
    refine ⟨C c⁻¹ * EuclideanDomain.gcdA f g, C c⁻¹ * EuclideanDomain.gcdB f g, ?_⟩
    rw [show C c⁻¹ * EuclideanDomain.gcdA f g * f + C c⁻¹ * EuclideanDomain.gcdB f g * g =
      C c⁻¹ * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) by ring,
      ← EuclideanDomain.gcd_eq_gcd_ab f g, show EuclideanDomain.gcd f g = C c from hd_eq,
      ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  exact ⟨hint_strict, hbi, hcop⟩

private lemma eval_mul_deriv_pos_add_one_both {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval (jacobiZero α β (n + 1) k) := by
  have h1 := eval_derivative_jacobiPoly_jacobiZero_sign_pos hα hβ n k
  have h2 := eval_jacobiPoly_add_one_both_jacobiZero_sign_pos hα hβ n k
  have hmul := mul_pos h1 h2
  have hpow : (-1 : ℝ) ^ (n - k.val) * (-1 : ℝ) ^ (n - k.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  nlinarith [hpow]

private lemma eval_mul_deriv_pos_add_one_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ (α + 1) β n).eval (jacobiZero α β (n + 1) k) := by
  let x := jacobiZero α β (n + 1) k
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := jacobiZero_mem_Ioo hα hβ (n + 1) k
  have hx0 : (jacobiPoly ℝ α β (n + 1)).eval x = 0 := eval_jacobiZero hα hβ (n + 1) k
  have hid := congrArg (eval x) (jacobiPoly_add_one_left_contiguous ℝ α β n)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, hx0, mul_zero, add_zero] at hid
  have hd := congrArg (eval x) (derivative_jacobiPoly_succ ℝ α β n)
  simp only [eval_mul, eval_C] at hd
  have hrel : ((n : ℝ) + β + 1) * (jacobiPoly ℝ (α + 1) β n).eval x =
      (x + 1) * (jacobiPoly ℝ α β (n + 1)).derivative.eval x := by
    rw [hd]; linear_combination hid
  have hd_ne : (jacobiPoly ℝ α β (n + 1)).derivative.eval x ≠ 0 :=
    right_ne_zero_of_mul (eval_derivative_jacobiPoly_jacobiZero_sign_pos hα hβ n k).ne'
  have hc1 : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2 : 0 < x + 1 := by linarith [hx.1]
  have hpos : 0 < (x + 1) * ((jacobiPoly ℝ α β (n + 1)).derivative.eval x) ^ 2 :=
    mul_pos hc2 (sq_pos_of_ne_zero hd_ne)
  exact pos_of_mul_pos_right
    (show 0 < ((n : ℝ) + β + 1) *
      ((jacobiPoly ℝ α β (n + 1)).derivative.eval x * (jacobiPoly ℝ (α + 1) β n).eval x) by
      linear_combination (jacobiPoly ℝ α β (n + 1)).derivative.eval x * (-hrel) + hpos)
    hc1.le

private lemma eval_mul_deriv_pos_add_one_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ α (β + 1) n).eval (jacobiZero α β (n + 1) k) := by
  let x := jacobiZero α β (n + 1) k
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := jacobiZero_mem_Ioo hα hβ (n + 1) k
  have hx0 : (jacobiPoly ℝ α β (n + 1)).eval x = 0 := eval_jacobiZero hα hβ (n + 1) k
  have hid := congrArg (eval x) (jacobiPoly_add_one_right_contiguous ℝ α β n)
  simp only [eval_sub, eval_mul, eval_C, eval_X, eval_one, hx0, mul_zero, sub_zero] at hid
  have hd := congrArg (eval x) (derivative_jacobiPoly_succ ℝ α β n)
  simp only [eval_mul, eval_C] at hd
  have hrel : ((n : ℝ) + α + 1) * (jacobiPoly ℝ α (β + 1) n).eval x =
      (1 - x) * (jacobiPoly ℝ α β (n + 1)).derivative.eval x := by
    rw [hd]; linear_combination hid
  have hd_ne : (jacobiPoly ℝ α β (n + 1)).derivative.eval x ≠ 0 :=
    right_ne_zero_of_mul (eval_derivative_jacobiPoly_jacobiZero_sign_pos hα hβ n k).ne'
  have hc1 : 0 < (n : ℝ) + α + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2 : 0 < 1 - x := by linarith [hx.2]
  have hpos : 0 < (1 - x) * ((jacobiPoly ℝ α β (n + 1)).derivative.eval x) ^ 2 :=
    mul_pos hc2 (sq_pos_of_ne_zero hd_ne)
  exact pos_of_mul_pos_right
    (show 0 < ((n : ℝ) + α + 1) *
      ((jacobiPoly ℝ α β (n + 1)).derivative.eval x * (jacobiPoly ℝ α (β + 1) n).eval x) by
      linear_combination (jacobiPoly ℝ α β (n + 1)).derivative.eval x * (-hrel) + hpos)
    hc1.le

private lemma eval_mul_deriv_pos_self {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) k) := by
  let x := jacobiZero α β (n + 1) k
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := jacobiZero_mem_Ioo hα hβ (n + 1) k
  have hx0 : (jacobiPoly ℝ α β (n + 1)).eval x = 0 := eval_jacobiZero hα hβ (n + 1) k
  have hid := congrArg (eval x) (one_add_X_mul_jacobiPoly_cleared ℝ α β n)
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, hx0, mul_zero, zero_add] at hid
  have hprev : 0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval x *
      (jacobiPoly ℝ α (β + 1) n).eval x := eval_mul_deriv_pos_add_one_right hα hβ n k
  have hc1 : 0 < (n : ℝ) + β + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc2 : 0 < (2 * (n : ℝ) + α + β + 2) * (2⁻¹ * (x + 1)) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [hx.1])
  have hpos := mul_pos hc2 hprev
  exact pos_of_mul_pos_right
    (show 0 < ((n : ℝ) + β + 1) *
      ((jacobiPoly ℝ α β (n + 1)).derivative.eval x * (jacobiPoly ℝ α β n).eval x) by
      linear_combination (jacobiPoly ℝ α β (n + 1)).derivative.eval x * hid + hpos)
    hc1.le

private lemma eval_mul_deriv_pos_add_two_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ (α + 2) β n).eval (jacobiZero α β (n + 1) k) := by
  let x := jacobiZero α β (n + 1) k
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := jacobiZero_mem_Ioo hα hβ (n + 1) k
  have hx0 : (jacobiPoly ℝ α β (n + 1)).eval x = 0 := eval_jacobiZero hα hβ (n + 1) k
  have hid := congrArg (eval x) (jacobiPoly_add_two_left_contiguous ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, hx0, mul_zero, zero_add] at hid
  have hboth : 0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval x *
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval x := eval_mul_deriv_pos_add_one_both hα hβ n k
  have hc1 : 0 < ((n : ℝ) + β + 1) * (2⁻¹ * (1 - x)) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [hx.2])
  have hc2 : 0 < (α + 1) * (2⁻¹ * (x + 1)) :=
    mul_pos (by linarith) (by linarith [hx.1])
  have hpos := mul_pos hc2 hboth
  exact pos_of_mul_pos_right
    (show 0 < ((n : ℝ) + β + 1) * (2⁻¹ * (1 - x)) *
      ((jacobiPoly ℝ α β (n + 1)).derivative.eval x * (jacobiPoly ℝ (α + 2) β n).eval x) by
      linear_combination (jacobiPoly ℝ α β (n + 1)).derivative.eval x * (-hid) + hpos)
    hc1.le

private lemma eval_mul_deriv_pos_add_two_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval (jacobiZero α β (n + 1) k) *
      (jacobiPoly ℝ α (β + 2) n).eval (jacobiZero α β (n + 1) k) := by
  let x := jacobiZero α β (n + 1) k
  have hx : x ∈ Set.Ioo (-1 : ℝ) 1 := jacobiZero_mem_Ioo hα hβ (n + 1) k
  have hx0 : (jacobiPoly ℝ α β (n + 1)).eval x = 0 := eval_jacobiZero hα hβ (n + 1) k
  have hid := congrArg (eval x) (jacobiPoly_add_two_right_contiguous ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, hx0, mul_zero, sub_zero] at hid
  have hboth : 0 < (jacobiPoly ℝ α β (n + 1)).derivative.eval x *
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval x := eval_mul_deriv_pos_add_one_both hα hβ n k
  have hc1 : 0 < ((n : ℝ) + α + 1) * (2⁻¹ * (x + 1)) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith [hx.1])
  have hc2 : 0 < (β + 1) * (2⁻¹ * (1 - x)) :=
    mul_pos (by linarith) (by linarith [hx.2])
  have hpos := mul_pos hc2 hboth
  exact pos_of_mul_pos_right
    (show 0 < ((n : ℝ) + α + 1) * (2⁻¹ * (x + 1)) *
      ((jacobiPoly ℝ α β (n + 1)).derivative.eval x * (jacobiPoly ℝ α (β + 2) n).eval x) by
      linear_combination (jacobiPoly ℝ α β (n + 1)).derivative.eval x * (-hid) + hpos)
    hc1.le

/-! ### Classical degree-adjacent interlacing `(α', β') = (α, β)` -/

/-- Lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and `jacobiPoly ℝ α β n` for
`-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_self {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα hβ
    (eval_mul_deriv_pos_self hα hβ n)).1 k).1

/-- Upper strict zero interlacing between `jacobiPoly ℝ α β n` and `jacobiPoly ℝ α β (n + 1)` for
`-1 < α` and `-1 < β`. -/
theorem jacobiZero_self_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα hβ
    (eval_mul_deriv_pos_self hα hβ n)).1 k).2

/-- Brändén interlacing `P_n^{(α, β)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_self {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα hβ
    (eval_mul_deriv_pos_self hα hβ n)).2.1

/-- Coprimality of adjacent-degree Jacobi polynomials `P_n^{(α, β)}` and `P_{n + 1}^{(α, β)}` for
`-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_self {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ α β n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα hβ
    (eval_mul_deriv_pos_self hα hβ n)).2.2

/-! ### Left unit parameter shift `(α', β') = (α + 1, β)` -/

/-- Lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ (α + 1) β n` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_one_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 1) β n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_one_left hα hβ n)).1 k).1

/-- Upper strict zero interlacing between `jacobiPoly ℝ (α + 1) β n` and
`jacobiPoly ℝ α β (n + 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_one_left_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero (α + 1) β n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_one_left hα hβ n)).1 k).2

/-- Brändén interlacing `P_n^{(α + 1, β)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_add_one_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ (α + 1) β n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_one_left hα hβ n)).2.1

/-- Coprimality of `P_n^{(α + 1, β)}` and `P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_add_one_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ (α + 1) β n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_one_left hα hβ n)).2.2

/-! ### Right unit parameter shift `(α', β') = (α, β + 1)` -/

/-- Lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ α (β + 1) n` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_one_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero α (β + 1) n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_one_right hα hβ n)).1 k).1

/-- Upper strict zero interlacing between `jacobiPoly ℝ α (β + 1) n` and
`jacobiPoly ℝ α β (n + 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_one_right_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α (β + 1) n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_one_right hα hβ n)).1 k).2

/-- Brändén interlacing `P_n^{(α, β + 1)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_add_one_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α (β + 1) n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_one_right hα hβ n)).2.1

/-- Coprimality of `P_n^{(α, β + 1)}` and `P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_add_one_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ α (β + 1) n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_one_right hα hβ n)).2.2

/-! ### Simultaneous unit parameter shift `(α', β') = (α + 1, β + 1)` -/

/-- Lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ (α + 1) (β + 1) n` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_one_both {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 1) (β + 1) n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) (by linarith)
    (eval_mul_deriv_pos_add_one_both hα hβ n)).1 k).1

/-- Upper strict zero interlacing between `jacobiPoly ℝ (α + 1) (β + 1) n` and
`jacobiPoly ℝ α β (n + 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_one_both_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero (α + 1) (β + 1) n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) (by linarith)
    (eval_mul_deriv_pos_add_one_both hα hβ n)).1 k).2

/-- Brändén interlacing `P_n^{(α + 1, β + 1)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_add_one_both {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ (α + 1) (β + 1) n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) (by linarith)
    (eval_mul_deriv_pos_add_one_both hα hβ n)).2.1

/-- Coprimality of `P_n^{(α + 1, β + 1)}` and `P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_add_one_both {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ (α + 1) (β + 1) n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) (by linarith)
    (eval_mul_deriv_pos_add_one_both hα hβ n)).2.2

/-! ### Driver–Jordaan–Mbuyi step-two left parameter shift `(α', β') = (α + 2, β)` -/

/-- Driver–Jordaan–Mbuyi lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ (α + 2) β n` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_two_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 2) β n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_two_left hα hβ n)).1 k).1

/-- Driver–Jordaan–Mbuyi upper strict zero interlacing between `jacobiPoly ℝ (α + 2) β n` and
`jacobiPoly ℝ α β (n + 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_two_left_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero (α + 2) β n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_two_left hα hβ n)).1 k).2

/-- Driver–Jordaan–Mbuyi Brändén interlacing `P_n^{(α + 2, β)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α`
and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_add_two_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ (α + 2) β n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_two_left hα hβ n)).2.1

/-- Coprimality of `P_n^{(α + 2, β)}` and `P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_add_two_left {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ (α + 2) β n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ (by linarith) hβ
    (eval_mul_deriv_pos_add_two_left hα hβ n)).2.2

/-- Degree-`m` (`1 ≤ m`) indexing wrapper for lower strict zero interlacing between
`jacobiPoly ℝ α β m` and `jacobiPoly ℝ (α + 2) β (m - 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_two_left_sub_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m : ℕ} (hm : 1 ≤ m) (k : Fin (m - 1)) :
    jacobiZero α β m ⟨k.val, by omega⟩ < jacobiZero (α + 2) β (m - 1) k := by
  rcases Nat.exists_eq_add_one.mpr hm with ⟨n, rfl⟩
  exact jacobiZero_lt_jacobiZero_add_two_left hα hβ k

/-- Degree-`m` (`1 ≤ m`) indexing wrapper for upper strict zero interlacing between
`jacobiPoly ℝ (α + 2) β (m - 1)` and `jacobiPoly ℝ α β m` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_two_left_sub_one_lt_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m : ℕ} (hm : 1 ≤ m) (k : Fin (m - 1)) :
    jacobiZero (α + 2) β (m - 1) k < jacobiZero α β m ⟨k.val + 1, by omega⟩ := by
  rcases Nat.exists_eq_add_one.mpr hm with ⟨n, rfl⟩
  exact jacobiZero_add_two_left_lt_jacobiZero_succ hα hβ k

/-! ### Driver–Jordaan–Mbuyi step-two right parameter shift `(α', β') = (α, β + 2)` -/

/-- Driver–Jordaan–Mbuyi lower strict zero interlacing between `jacobiPoly ℝ α β (n + 1)` and
`jacobiPoly ℝ α (β + 2) n` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_add_two_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α β (n + 1) k.castSucc < jacobiZero α (β + 2) n k :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_two_right hα hβ n)).1 k).1

/-- Driver–Jordaan–Mbuyi upper strict zero interlacing between `jacobiPoly ℝ α (β + 2) n` and
`jacobiPoly ℝ α β (n + 1)` for `-1 < α` and `-1 < β`. -/
theorem jacobiZero_add_two_right_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n : ℕ}
    (k : Fin n) : jacobiZero α (β + 2) n k < jacobiZero α β (n + 1) k.succ :=
  ((jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_two_right hα hβ n)).1 k).2

/-- Driver–Jordaan–Mbuyi Brändén interlacing `P_n^{(α, β + 2)} ≪ P_{n + 1}^{(α, β)}` for `-1 < α`
and `-1 < β`. -/
theorem brandenInterlaces_jacobiPoly_add_two_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α (β + 2) n).BrandenInterlaces (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_two_right hα hβ n)).2.1

/-- Coprimality of `P_n^{(α, β + 2)}` and `P_{n + 1}^{(α, β)}` for `-1 < α` and `-1 < β`. -/
theorem isCoprime_jacobiPoly_add_two_right {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    IsCoprime (jacobiPoly ℝ α (β + 2) n) (jacobiPoly ℝ α β (n + 1)) :=
  (jacobiZero_interlaces_of_eval_mul_derivative_pos hα hβ hα (by linarith)
    (eval_mul_deriv_pos_add_two_right hα hβ n)).2.2

end ZeroInterlacing

section Sharpness

/-- Unique zero of `jacobiPoly ℝ 3 0 1 = (5 / 2) X + 3 / 2`: `jacobiZero 3 0 1 0 = -3 / 5`. -/
theorem jacobiZero_three_zero_one : jacobiZero 3 0 1 0 = -3 / 5 := by
  have h := jacobiSmallestZero_one (α := 3) (β := 0) (by norm_num) (by norm_num)
  rw [jacobiSmallestZero_def] at h
  simpa using h.trans (by norm_num)

/-- Smallest zero of the degree-two Legendre polynomial
`jacobiPoly ℝ 0 0 2 = (3 / 2) X ^ 2 - 1 / 2`: `jacobiZero 0 0 2 0 = -1 / Real.sqrt 3`. -/
theorem jacobiZero_zero_zero_two_zero : jacobiZero 0 0 2 0 = -1 / Real.sqrt 3 := by
  let r := jacobiZero 0 0 2 0
  have hev : (jacobiPoly ℝ 0 0 2).eval r = 0 :=
    eval_jacobiZero (α := 0) (β := 0) (by norm_num) (by norm_num) 2 0
  have hP2 : (jacobiPoly ℝ 0 0 2).eval r = (3 / 2 : ℝ) * r ^ 2 - 1 / 2 := by
    rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, sum_range_succ, sum_range_succ, range_one,
      sum_singleton]
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, add_zero, zero_add, Nat.sub_zero,
      Nat.sub_self, show 2 - 1 = 1 by rfl, pow_zero, pow_one, mul_one, Ring.choose_zero_right,
      show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num, eval_mul, eval_C,
      eval_pow, eval_sub, eval_X, eval_one]
    have hc20 : Ring.choose (2 : ℝ) 2 = 1 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
      exact_mod_cast (by decide : Nat.choose 2 2 = 1)
    have hc21 : Ring.choose (2 : ℝ) 1 = 2 := by rw [Ring.choose_one_right]
    have hc31 : Ring.choose (3 : ℝ) 1 = 3 := by rw [Ring.choose_one_right]
    have hc42 : Ring.choose (4 : ℝ) 2 = 6 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
      exact_mod_cast (by decide : Nat.choose 4 2 = 6)
    rw [hc20, hc21, hc31, hc42]
    ring
  rw [hP2] at hev
  have hsym := jacobiZero_eq_neg_jacobiZero_rev (α := 0) (β := 0) (by norm_num) (by norm_num) 2 0
  have hrev : (0 : Fin 2).rev = 1 := by ext; simp [Fin.rev]
  rw [hrev] at hsym
  have hlt := strictMono_jacobiZero (α := 0) (β := 0) (by norm_num) (by norm_num) 2
    (show (0 : Fin 2) < 1 by decide)
  have hr_neg : r < 0 := by dsimp [r] at *; linarith
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : (-1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, neg_sq, one_pow, Real.sq_sqrt (by norm_num)]
  have hfac : (r - (-1 / Real.sqrt 3)) * (r + (-1 / Real.sqrt 3)) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · linarith
  · exfalso
    have hneg2 : -1 / Real.sqrt 3 < 0 := div_neg_of_neg_of_pos (by norm_num) hs3_pos
    linarith

/-- Sharpness witness for the Driver–Jordaan–Mbuyi bound `t ≤ 2`: at `n = 1`, `α = 0`, `β = 0`,
and `t = 3`, the unique zero `-3 / 5` of `jacobiPoly ℝ 3 0 1` lies strictly to the left of the
smallest zero `-1 / Real.sqrt 3` of `jacobiPoly ℝ 0 0 2`, violating zero interlacing. -/
theorem jacobiZero_add_three_left_sharpness : jacobiZero 3 0 1 0 < jacobiZero 0 0 2 0 := by
  rw [jacobiZero_three_zero_one, jacobiZero_zero_zero_two_zero]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt_sqrt : (5 : ℝ) < 3 * Real.sqrt 3 := by nlinarith
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hs3_pos]
  linarith

/-- Non-interlacing witness at `t = 3`: `jacobiPoly ℝ 3 0 1` does not Brändén-interlace
`jacobiPoly ℝ 0 0 2`. -/
theorem not_brandenInterlaces_jacobiPoly_three_zero_one :
    ¬ (jacobiPoly ℝ 3 0 1).BrandenInterlaces (jacobiPoly ℝ 0 0 2) := fun h ↦ by
  have hf := isPosLeadRealRooted_jacobiPoly (α := 3) (β := 0) (by norm_num) (by norm_num) 1
  have hg := isPosLeadRealRooted_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 2
  have hint := h.hasInterlacingRoots hf.ne_zero hg.ne_zero
  have hfsort := sortedRootsDesc_jacobiPoly (α := 3) (β := 0) (by norm_num) (by norm_num) 1
  have hgsort := sortedRootsDesc_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) 2
  have h0f : 0 < (jacobiPoly ℝ 3 0 1).sortedRootsDesc.length := by
    rw [hfsort, List.length_ofFn]; omega
  have h1g : 1 < (jacobiPoly ℝ 0 0 2).sortedRootsDesc.length := by
    rw [hgsort, List.length_ofFn]; omega
  have hle := hint.2.2 0 h0f h1g
  have hf0 : (jacobiPoly ℝ 3 0 1).sortedRootsDesc[0] = jacobiZero 3 0 1 0 := by
    simp only [hfsort, List.getElem_ofFn]; rfl
  have hg1 : (jacobiPoly ℝ 0 0 2).sortedRootsDesc[1] = jacobiZero 0 0 2 0 := by
    simp only [hgsort, List.getElem_ofFn]; rfl
  rw [hf0, hg1] at hle
  exact not_lt_of_ge hle jacobiZero_add_three_left_sharpness

end Sharpness

end PaperLib.Polynomial

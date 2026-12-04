module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Beta
import Mathlib.RingTheory.Binomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Jacobi Rodrigues Weight Identities, Radial Laplacian, and Projective Kernel Sum

This module extends `PaperLib.Analysis.OrthogonalPolynomials.Jacobi` and
`PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros` with the Pochhammer formula for
`(jacobiPoly K α β n).eval 1`, the Rodrigues weight-derivative identity on `(-1, 1)`, the radial
spherical Laplacian eigenfunction identity, the indefinite trigonometric integral against
`sin t ^ (2 * α + 1) * cos t ^ (2 * β + 1)`, orthogonal uniqueness via
`Polynomial.IsMonicOrthogonalOn`, and the projective multiplicity weights and Christoffel--Darboux
kernel summation identity. All theorems use standard Lean axioms.

## Main declarations

* `Polynomial.eval_one_jacobiPoly_eq_ascPochhammer`: Pochhammer representation of
  `(jacobiPoly K α β n).eval 1` over a characteristic-zero field `K`.
* `Polynomial.hasDerivAt_jacobiWeight_mul_jacobiPoly_succ`: Rodrigues weight-derivative identity
  on `(-1, 1)`.
* `Polynomial.radialLaplacian_jacobiPoly`: radial spherical Laplacian eigenfunction form of
  `(jacobiPoly ℝ α β n).eval (Real.cos (2 * r))`.
* `Polynomial.integral_jacobiPoly_cos_two_mul`: indefinite trigonometric integral of
  `jacobiPoly ℝ α β n` on `[0, r]`.
* `Polynomial.eq_C_mul_jacobiPoly_of_ortho`: uniqueness of polynomials orthogonal to lower degrees
  against `(1 - x) ^ α * (1 + x) ^ β`.
* `Polynomial.projJacobiMult`, `Polynomial.projJacobiMult_def`,
  `Polynomial.projJacobiMult_zero`, `Polynomial.projJacobiMult_succ`,
  `Polynomial.projJacobiMult_pos`: projective zonal multiplicity weights and positivity.
* `Polynomial.sum_projJacobiMult_smul_jacobiPoly`: projective Christoffel--Darboux kernel sum.
-/

public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Pochhammer endpoint identity and binomial helpers -/

private lemma choose_eq_ascPochhammer_div (K : Type*) [Field K] [CharZero K] (r : K) (n : ℕ) :
    Ring.choose r n = (ascPochhammer K n).eval (r - n + 1) / (n.factorial : K) := by
  rw [Ring.choose]
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hn
  rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval (R := K), mul_div_cancel₀ _ hn]

/-- Pochhammer formula `(jacobiPoly K α β n).eval 1 = (ascPochhammer K n).eval (α + 1) / n!`
over any characteristic-zero field `K`. -/
theorem eval_one_jacobiPoly_eq_ascPochhammer (K : Type*) [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).eval 1 = (ascPochhammer K n).eval (α + 1) / (n.factorial : K) := by
  rw [eval_one_jacobiPoly, choose_eq_ascPochhammer_div, show α + n - n + 1 = α + 1 by ring]

private lemma mul_choose_succ_eq {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    ((m : K) + 1) * Ring.choose r (m + 1) = (r - m) * Ring.choose r m := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r m
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r (m + 1)
  have hs := descPochhammer_succ_eval m r
  have hsm : ∀ k : ℕ, (descPochhammer ℤ k).smeval r = (descPochhammer K k).eval r := fun k ↦ by
    rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval (R := K),
      ← _root_.descPochhammer_eval_eq_ascPochhammer]
  rw [hsm] at h1 h2
  rw [Nat.factorial_succ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ] at h2
  rw [nsmul_eq_mul] at h1
  have hm : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmul : (m.factorial : K) * (((m : K) + 1) * Ring.choose r (m + 1)) =
      (m.factorial : K) * ((r - m) * Ring.choose r m) := by
    calc
      (m.factorial : K) * (((m : K) + 1) * Ring.choose r (m + 1))
          = ((m : K) + 1) * (m.factorial : K) * Ring.choose r (m + 1) := by ring
      _ = (descPochhammer K m).eval r * (r - m) := by rw [← h2, hs]
      _ = (m.factorial : K) * ((r - m) * Ring.choose r m) := by rw [h1]; ring
  exact mul_left_cancel₀ hm hmul

private lemma sub_mul_choose_add_one {K : Type*} [Field K] [CharZero K] (r : K) (m : ℕ) :
    (r + 1 - m) * Ring.choose (r + 1) m = (r + 1) * Ring.choose r m := by
  have h1 := mul_choose_succ_eq (r + 1) m
  have h2 : (m + 1 : ℕ) • Ring.choose (r + 1) (m + 1) =
      Ring.choose (r + 1) 1 * Ring.choose r m := by
    simpa [Nat.choose_one_right, add_comm] using Ring.choose_add_smul_choose r m 1
  rw [nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right] at h2
  exact h1.symm.trans h2

/-! ### Rodrigues weight derivative -/

private lemma jacobiPoly_shift_operator (K : Type*) [Field K] [CharZero K]
    (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (jacobiPoly K (α + 1) (β + 1) n).derivative +
      (C (β - α) - C (α + β + 2) * X) * jacobiPoly K (α + 1) (β + 1) n =
      -C (2 * ((n : K) + 1)) * jacobiPoly K α β (n + 1) := by
  let u : K[X] := C (2 : K)⁻¹ * (X - 1)
  let v : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hu : u.derivative = C (2 : K)⁻¹ := by simp [u]
  have hv : v.derivative = C (2 : K)⁻¹ := by simp [v]
  have h2 : C (2 : K) * C (2 : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]
  have huv : (1 - X ^ 2 : K[X]) = -C (4 : K) * (u * v) := by
    have h4 : C (4 : K) * (C (2 : K)⁻¹ * C (2 : K)⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, show (4 : K) * ((2 : K)⁻¹ * (2 : K)⁻¹) = 1 by norm_num, map_one]
    simp only [u, v]
    linear_combination (X ^ 2 - 1) * h4
  have hlin : (C (β - α) - C (α + β + 2) * X : K[X]) =
      -C (2 * (β + 1)) * u - C (2 * (α + 1)) * v := by
    have hC2 : C (2 : K) = (2 : K[X]) := by
      rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two]
    have h2' : (2 : K[X]) * C (2 : K)⁻¹ = 1 := by rw [← hC2]; exact h2
    simp only [u, v, map_sub, map_add, map_mul, map_one]
    rw [hC2]
    linear_combination ((C β + 1) * (X - 1) + (C α + 1) * (X + 1)) * h2'
  have hterm : ∀ k : ℕ,
      (1 - X ^ 2) * (u ^ (n - k) * v ^ k).derivative +
        (C (β - α) - C (α + β + 2) * X) * (u ^ (n - k) * v ^ k) =
      -C (2 * ((n - k : ℕ) + α + 1)) * (u ^ (n - k) * v ^ (k + 1)) -
        C (2 * ((k : K) + β + 1)) * (u ^ (n - k + 1) * v ^ k) := by
    intro k
    have hud : u * (u ^ (n - k)).derivative =
        C ((n - k : ℕ) : K) * C (2 : K)⁻¹ * u ^ (n - k) := by
      cases h : n - k with
      | zero => simp
      | succ m => rw [derivative_pow, hu]; simp; ring
    have hvd : v * (v ^ k).derivative = C (k : K) * C (2 : K)⁻¹ * v ^ k := by
      cases k with | zero => simp | succ m => rw [derivative_pow, hv]; simp; ring
    rw [huv, hlin, derivative_mul]
    have h1 : -C (4 : K) * (u * v) *
        ((u ^ (n - k)).derivative * v ^ k + u ^ (n - k) * (v ^ k).derivative) =
        -C (4 : K) * (u * (u ^ (n - k)).derivative) * v ^ (k + 1) -
          C (4 : K) * (u ^ (n - k + 1) * (v * (v ^ k).derivative)) := by
      rw [pow_succ v k, pow_succ u (n - k)]; ring
    rw [h1, hud, hvd]
    have h42 : C (4 : K) * C (2 : K)⁻¹ = C (2 : K) := by rw [← map_mul]; congr 1; norm_num
    have h2a : (-C (2 * (β + 1)) * u - C (2 * (α + 1)) * v) * (u ^ (n - k) * v ^ k) =
        -C (2 * (α + 1)) * (u ^ (n - k) * v ^ (k + 1)) -
          C (2 * (β + 1)) * (u ^ (n - k + 1) * v ^ k) := by
      rw [pow_succ v k, pow_succ u (n - k)]; ring
    rw [h2a]
    have c1 : C (2 : K) * C ((n - k : ℕ) : K) + C (2 * (α + 1)) =
        C (2 * ((n - k : ℕ) + α + 1)) := by rw [← map_mul, ← map_add]; congr 1; ring
    have c2 : C (2 : K) * C (k : K) + C (2 * (β + 1)) = C (2 * ((k : K) + β + 1)) := by
      rw [← map_mul, ← map_add]; congr 1; ring
    linear_combination -(C ↑(n - k) * (u ^ (n - k) * v ^ (k + 1)) +
      C ↑k * (u ^ (n - k + 1) * v ^ k)) * h42 -
      (u ^ (n - k) * v ^ (k + 1)) * c1 - (u ^ (n - k + 1) * v ^ k) * c2
  rw [jacobiPoly_def, derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hsum : ∀ k ∈ Finset.range (n + 1),
      (1 - X ^ 2) * (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
        u ^ (n - k) * v ^ k).derivative +
      (C (β - α) - C (α + β + 2) * X) *
        (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
          u ^ (n - k) * v ^ k) =
      -C (2 * ((k : K) + 1) * Ring.choose (α + n + 1) (k + 1) *
          Ring.choose (β + n + 1) (n - k)) * (u ^ (n - k) * v ^ (k + 1)) +
      -C (2 * (((n - k : ℕ) : K) + 1) * Ring.choose (α + n + 1) k *
          Ring.choose (β + n + 1) (n - k + 1)) * (u ^ (n - k + 1) * v ^ k) := by
    intro k hk
    rw [mul_assoc (C _), derivative_C_mul,
      show (1 - X ^ 2) * (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
          (u ^ (n - k) * v ^ k).derivative) +
        (C (β - α) - C (α + β + 2) * X) *
          (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
            (u ^ (n - k) * v ^ k)) =
        C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
          ((1 - X ^ 2) * (u ^ (n - k) * v ^ k).derivative +
            (C (β - α) - C (α + β + 2) * X) * (u ^ (n - k) * v ^ k)) by ring,
      hterm k]
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum : (k : K) + ↑(n - k) = n := by norm_cast; omega
    have hα : ((k : K) + 1) * Ring.choose (α + n + 1) (k + 1) =
        (((n - k : ℕ) : K) + α + 1) * Ring.choose (α + n + 1) k := by
      rw [mul_choose_succ_eq,
        show α + n + 1 - ↑k = ↑(n - k) + α + 1 by linear_combination -hsum]
    have hβ : (((n - k : ℕ) : K) + 1) * Ring.choose (β + n + 1) (n - k + 1) =
        ((k : K) + β + 1) * Ring.choose (β + n + 1) (n - k) := by
      rw [mul_choose_succ_eq,
        show β + n + 1 - ↑(n - k) = ↑k + β + 1 by linear_combination -hsum]
    rw [show α + 1 + n = α + n + 1 by ring, show β + 1 + n = β + n + 1 by ring,
      mul_sub, sub_eq_add_neg]
    congr 1
    · rw [show C (Ring.choose (α + n + 1) k * Ring.choose (β + n + 1) (n - k)) *
          (-C (2 * (↑(n - k) + α + 1)) * (u ^ (n - k) * v ^ (k + 1))) =
          -C (2 * ((↑(n - k) + α + 1) * Ring.choose (α + n + 1) k) *
            Ring.choose (β + n + 1) (n - k)) * (u ^ (n - k) * v ^ (k + 1)) by
          simp only [map_mul]; ring, ← hα]
      congr 3; ring
    · rw [show -(C (Ring.choose (α + n + 1) k * Ring.choose (β + n + 1) (n - k)) *
          (C (2 * (↑k + β + 1)) * (u ^ (n - k + 1) * v ^ k))) =
          -C (2 * Ring.choose (α + n + 1) k *
            ((↑k + β + 1) * Ring.choose (β + n + 1) (n - k))) * (u ^ (n - k + 1) * v ^ k) by
          simp only [map_mul]; ring, ← hβ]
      congr 3; ring
  have hfold := Finset.sum_congr rfl fun k hk ↦ hsum k hk
  simp only [u, v] at hfold ⊢
  rw [hfold, Finset.sum_add_distrib]
  have hsA : ∑ k ∈ Finset.range (n + 1),
      -C (2 * (↑k + 1) * Ring.choose (α + n + 1) (k + 1) * Ring.choose (β + n + 1) (n - k)) *
        (u ^ (n - k) * v ^ (k + 1)) =
      ∑ j ∈ Finset.range (n + 2),
        -C (2 * (j : K) * Ring.choose (α + n + 1) j * Ring.choose (β + n + 1) (n + 1 - j)) *
          (u ^ (n + 1 - j) * v ^ j) := by
    symm; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.add_sub_add_right]
  have hsB : ∑ k ∈ Finset.range (n + 1),
      -C (2 * (↑(n - k) + 1) * Ring.choose (α + n + 1) k * Ring.choose (β + n + 1) (n - k + 1)) *
        (u ^ (n - k + 1) * v ^ k) =
      ∑ j ∈ Finset.range (n + 2),
        -C (2 * ((n + 1 - j : ℕ) : K) * Ring.choose (α + n + 1) j *
          Ring.choose (β + n + 1) (n + 1 - j)) * (u ^ (n + 1 - j) * v ^ j) := by
    symm; rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, neg_zero, map_zero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show n + 1 - j = n - j + 1 by omega]; push_cast; rfl
  simp only [u, v] at hsA hsB
  rw [hsA, hsB, ← Finset.sum_add_distrib, jacobiPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjtot : (j : K) + ((n + 1 - j : ℕ) : K) = (n : K) + 1 := by norm_cast; omega
  rw [← add_mul]
  have hC : -C (2 * (j : K) * Ring.choose (α + n + 1) j * Ring.choose (β + n + 1) (n + 1 - j)) +
      -C (2 * ((n + 1 - j : ℕ) : K) * Ring.choose (α + n + 1) j *
        Ring.choose (β + n + 1) (n + 1 - j)) =
      -C (2 * ((n : K) + 1) * Ring.choose (α + ↑(n + 1)) j *
        Ring.choose (β + ↑(n + 1)) (n + 1 - j)) := by
    rw [← neg_add, ← map_add]; congr 2
    calc
      2 * (j : K) * Ring.choose (α + n + 1) j * Ring.choose (β + n + 1) (n + 1 - j) +
        2 * ((n + 1 - j : ℕ) : K) * Ring.choose (α + n + 1) j *
          Ring.choose (β + n + 1) (n + 1 - j)
          = 2 * ((j : K) + ((n + 1 - j : ℕ) : K)) * Ring.choose (α + n + 1) j *
              Ring.choose (β + n + 1) (n + 1 - j) := by ring
      _ = 2 * ((n : K) + 1) * Ring.choose (α + ↑(n + 1)) j *
            Ring.choose (β + ↑(n + 1)) (n + 1 - j) := by
          rw [hjtot, show α + ↑(n + 1) = α + n + 1 by push_cast; ring,
            show β + ↑(n + 1) = β + n + 1 by push_cast; ring]
  rw [hC]; simp only [map_mul]; ring

/-- Rodrigues weight-derivative identity on `(-1, 1)`:
`d/dx [(1 - x)^(α + 1) * (1 + x)^(β + 1) * P_n^{(α + 1, β + 1)}(x)]` equals
`-2 * (n + 1) * (1 - x)^α * (1 + x)^β * P_{n + 1}^{(α, β)}(x)`. -/
theorem hasDerivAt_jacobiWeight_mul_jacobiPoly_succ (α β : ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun y ↦ (1 - y) ^ (α + 1) * (1 + y) ^ (β + 1) *
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval y)
      (-2 * ((n : ℝ) + 1) * (1 - x) ^ α * (1 + x) ^ β *
        (jacobiPoly ℝ α β (n + 1)).eval x) x := by
  have hd1 : HasDerivAt (fun y ↦ (1 - y) ^ (α + 1)) (-(α + 1) * (1 - x) ^ α) x := by
    have h0 := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).rpow_const
      (p := α + 1) (Or.inl (sub_ne_zero.mpr hx.2.ne'))
    rw [zero_sub, neg_one_mul, add_sub_cancel_right] at h0
    exact h0
  have hd2 : HasDerivAt (fun y ↦ (1 + y) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x := by
    have h0 := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).rpow_const
      (p := β + 1) (Or.inl (by change (1 : ℝ) + x ≠ 0; linarith [hx.1]))
    rw [zero_add, one_mul, add_sub_cancel_right] at h0
    exact h0
  have hprod := (hd1.mul hd2).mul ((jacobiPoly ℝ (α + 1) (β + 1) n).hasDerivAt x)
  have hs := congrArg (eval x) (jacobiPoly_shift_operator ℝ α β n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_neg] at hs
  refine hprod.congr_deriv ?_
  calc
    (-(α + 1) * (1 - x) ^ α * (1 + x) ^ (β + 1) +
        (1 - x) ^ (α + 1) * ((β + 1) * (1 + x) ^ β)) *
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval x +
      (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) *
        (jacobiPoly ℝ (α + 1) (β + 1) n).derivative.eval x
        = (1 - x) ^ α * (1 + x) ^ β *
            ((1 - x ^ 2) * (jacobiPoly ℝ (α + 1) (β + 1) n).derivative.eval x +
              ((β - α) - (α + β + 2) * x) * (jacobiPoly ℝ (α + 1) (β + 1) n).eval x) := by
          rw [Real.rpow_add (sub_pos.mpr hx.2) α 1, Real.rpow_add (by linarith [hx.1]) β 1,
            Real.rpow_one, Real.rpow_one]; ring
    _ = -2 * ((n : ℝ) + 1) * (1 - x) ^ α * (1 + x) ^ β *
          (jacobiPoly ℝ α β (n + 1)).eval x := by rw [hs]; ring

/-! ### Trigonometric coordinate helpers, radial Laplacian, and indefinite integral -/

private lemma sin_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))

private lemma cos_pos_of_mem_Ioo' {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos t :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩

private lemma cos_two_mul_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos (2 * t) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1m : 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 := by
    rw [Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq t; linarith
  have h1p : 1 + Real.cos (2 * t) = 2 * Real.cos t ^ 2 := by
    rw [Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq t; linarith
  exact ⟨by linarith [sq_pos_of_pos (cos_pos_of_mem_Ioo' ht)],
    by linarith [sq_pos_of_pos (sin_pos_of_mem_Ioo ht)]⟩

private lemma one_sub_cos_two_mul_rpow {t : ℝ} (ht : 0 ≤ Real.sin t) (p : ℝ) :
    (1 - Real.cos (2 * t)) ^ p = (2 : ℝ) ^ p * Real.sin t ^ (2 * p) := by
  rw [show 1 - Real.cos (2 * t) = 2 * Real.sin t ^ 2 by
      rw [Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq t; linarith,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (Real.sin t) 2, ← Real.rpow_mul ht]
  norm_num

private lemma one_add_cos_two_mul_rpow {t : ℝ} (ht : 0 ≤ Real.cos t) (p : ℝ) :
    (1 + Real.cos (2 * t)) ^ p = (2 : ℝ) ^ p * Real.cos t ^ (2 * p) := by
  rw [show 1 + Real.cos (2 * t) = 2 * Real.cos t ^ 2 by
      rw [Real.cos_two_mul]; have := Real.sin_sq_add_cos_sq t; linarith,
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (Real.cos t) 2, ← Real.rpow_mul ht]
  norm_num

/-- Radial spherical Laplacian eigenfunction identity for
`r ↦ (jacobiPoly ℝ α β n).eval (cos (2 * r))` on `(0, π / 2)`. -/
theorem radialLaplacian_jacobiPoly (α β : ℝ) (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo 0 (Real.pi / 2)) :
    -(deriv (fun t ↦ (Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)) *
        deriv (fun s ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * s))) t) r) /
      (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) =
      4 * (n : ℝ) * ((n : ℝ) + α + β + 1) * (jacobiPoly ℝ α β n).eval (Real.cos (2 * r)) := by
  have hinner : ∀ t : ℝ, deriv (fun s ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * s))) t =
      -2 * Real.sin (2 * t) * (jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t)) := fun t ↦ by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hc : HasDerivAt (fun s ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t :=
      ((Real.hasDerivAt_cos (2 * t)).comp t h2s).congr_deriv (by ring)
    have hcomp : HasDerivAt ((fun x ↦ (jacobiPoly ℝ α β n).eval x) ∘ fun s ↦ Real.cos (2 * s))
        ((jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t)) * (-2 * Real.sin (2 * t))) t :=
      ((jacobiPoly ℝ α β n).hasDerivAt (Real.cos (2 * t))).comp t hc
    rw [show (fun s ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * s))) =
      ((fun x ↦ (jacobiPoly ℝ α β n).eval x) ∘ fun s ↦ Real.cos (2 * s)) from rfl, hcomp.deriv]
    ring
  let G : ℝ → ℝ := fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) *
    (jacobiPoly ℝ α β n).derivative.eval x
  have hG_eq : ∀ t ∈ Set.Ioo 0 (Real.pi / 2),
      (Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)) *
        deriv (fun s ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * s))) t =
      -4 * (2 : ℝ) ^ (-(α + β + 2)) * G (Real.cos (2 * t)) := fun t ht ↦ by
    have hs := sin_pos_of_mem_Ioo ht
    have hc := cos_pos_of_mem_Ioo' ht
    have hr3 : (2 : ℝ) ^ (-(α + β + 2)) * ((2 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (β + 1)) = 1 := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      rw [show -(α + β + 2) + (α + 1 + (β + 1)) = 0 by ring, Real.rpow_zero]
    simp only [G, hinner t, Real.sin_two_mul, one_sub_cos_two_mul_rpow hs.le,
      one_add_cos_two_mul_rpow hc.le]
    have hs1 : Real.sin t ^ (2 * (α + 1)) = Real.sin t ^ (2 * α + 1) * Real.sin t := by
      rw [show (2 * (α + 1) : ℝ) = 2 * α + 1 + 1 by ring, Real.rpow_add hs, Real.rpow_one]
    have hc1 : Real.cos t ^ (2 * (β + 1)) = Real.cos t ^ (2 * β + 1) * Real.cos t := by
      rw [show (2 * (β + 1) : ℝ) = 2 * β + 1 + 1 by ring, Real.rpow_add hc, Real.rpow_one]
    have h4eq : (-4 : ℝ) = -4 * ((2 : ℝ) ^ (-(α + β + 2)) *
        ((2 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (β + 1))) := by rw [hr3, mul_one]
    rw [hs1, hc1]
    calc
      Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) *
          (-2 * (2 * Real.sin t * Real.cos t) *
            (jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t)))
          = (-4 : ℝ) * (Real.sin t ^ (2 * α + 1) * Real.sin t *
              Real.cos t ^ (2 * β + 1) * Real.cos t *
              (jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t))) := by ring
      _ = (-4 * ((2 : ℝ) ^ (-(α + β + 2)) * ((2 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (β + 1)))) *
            (Real.sin t ^ (2 * α + 1) * Real.sin t *
              Real.cos t ^ (2 * β + 1) * Real.cos t *
              (jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t))) := by rw [← h4eq]
      _ = -4 * (2 : ℝ) ^ (-(α + β + 2)) *
            ((2 : ℝ) ^ (α + 1) * (Real.sin t ^ (2 * α + 1) * Real.sin t) *
              ((2 : ℝ) ^ (β + 1) * (Real.cos t ^ (2 * β + 1) * Real.cos t)) *
              (jacobiPoly ℝ α β n).derivative.eval (Real.cos (2 * t))) := by ring
  have hG_deriv : HasDerivAt G
      (-(n : ℝ) * ((n : ℝ) + α + β + 1) * (1 - Real.cos (2 * r)) ^ α *
        (1 + Real.cos (2 * r)) ^ β * (jacobiPoly ℝ α β n).eval (Real.cos (2 * r)))
      (Real.cos (2 * r)) := by
    cases n with
    | zero => simp [G, hasDerivAt_const]
    | succ m =>
      have hc := (hasDerivAt_jacobiWeight_mul_jacobiPoly_succ α β m
        (cos_two_mul_mem_Ioo hr)).const_mul (((m : ℝ) + α + β + 2) / 2)
      have hfun : (fun y ↦ (((m : ℝ) + α + β + 2) / 2) *
            ((1 - y) ^ (α + 1) * (1 + y) ^ (β + 1) *
              (jacobiPoly ℝ (α + 1) (β + 1) m).eval y)) = G := by
        ext y; simp only [G, derivative_jacobiPoly_succ, eval_mul, eval_C]; ring
      rw [hfun] at hc
      refine hc.congr_deriv ?_
      push_cast; ring
  have hcomp := (hG_deriv.comp r ((Real.hasDerivAt_cos (2 * r)).comp r
    ((hasDerivAt_id r).const_mul 2))).const_mul (-4 * (2 : ℝ) ^ (-(α + β + 2)))
  rw [(hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hG_eq)).deriv]
  have hs0 := sin_pos_of_mem_Ioo hr
  have hc0 := cos_pos_of_mem_Ioo' hr
  have hA_ne : Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1) ≠ 0 :=
    (mul_pos (Real.rpow_pos_of_pos hs0 _) (Real.rpow_pos_of_pos hc0 _)).ne'
  have h2pow : (2 : ℝ) ^ (-(α + β + 2)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β) = 1 / 4 := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      show -(α + β + 2) + (α + β) = -(2 : ℝ) by ring, Real.rpow_neg (by norm_num)]
    norm_num
  have hs1 : Real.sin r ^ (2 * α + 1) = Real.sin r ^ (2 * α) * Real.sin r := by
    rw [Real.rpow_add hs0, Real.rpow_one]
  have hc1 : Real.cos r ^ (2 * β + 1) = Real.cos r ^ (2 * β) * Real.cos r := by
    rw [Real.rpow_add hc0, Real.rpow_one]
  rw [one_sub_cos_two_mul_rpow hs0.le, one_add_cos_two_mul_rpow hc0.le, Real.sin_two_mul]
  simp only [mul_one]
  calc
    -(-4 * (2 : ℝ) ^ (-(α + β + 2)) *
        (-(n : ℝ) * ((n : ℝ) + α + β + 1) * ((2 : ℝ) ^ α * Real.sin r ^ (2 * α)) *
          ((2 : ℝ) ^ β * Real.cos r ^ (2 * β)) *
          (jacobiPoly ℝ α β n).eval (Real.cos (2 * r)) * (-(2 * Real.sin r * Real.cos r) * 2))) /
      (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1))
        = 16 * ((2 : ℝ) ^ (-(α + β + 2)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ β)) *
            (n : ℝ) * ((n : ℝ) + α + β + 1) *
            ((Real.sin r ^ (2 * α) * Real.sin r) * (Real.cos r ^ (2 * β) * Real.cos r)) *
            (jacobiPoly ℝ α β n).eval (Real.cos (2 * r)) /
            (Real.sin r ^ (2 * α + 1) * Real.cos r ^ (2 * β + 1)) := by ring
    _ = 4 * (n : ℝ) * ((n : ℝ) + α + β + 1) * (jacobiPoly ℝ α β n).eval (Real.cos (2 * r)) := by
        rw [h2pow, ← hs1, ← hc1]
        field_simp [hA_ne]; ring

private lemma intervalIntegrable_sin_rpow_quarter {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t ↦ Real.sin t ^ p) MeasureTheory.volume 0 (Real.pi / 4) := by
  by_cases hp0 : 0 ≤ p
  · exact (Real.continuous_sin.continuousOn.rpow_const fun _ _ ↦ Or.inr hp0).intervalIntegrable
  · push Not at hp0
    have hdom : IntervalIntegrable (fun t ↦ (2 / Real.pi) ^ p * t ^ p) MeasureTheory.volume
        0 (Real.pi / 4) :=
      (intervalIntegral.intervalIntegrable_rpow' hp).const_mul _
    refine hdom.mono_fun ((Real.continuous_sin.measurable.pow_const p).aestronglyMeasurable) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by positivity)] at ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ Real.pi / 2 := ht.2.trans (by linarith [Real.pi_pos])
    have hsin_le : 2 / Real.pi * t ≤ Real.sin t := Real.mul_le_sin ht_pos.le ht_le
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (ht_le.trans_lt (by linarith [Real.pi_pos]))
    have hrp : Real.sin t ^ p ≤ (2 / Real.pi * t) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsin_le hp0.le
    rw [Real.mul_rpow (by positivity) ht_pos.le] at hrp
    dsimp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsin_pos.le p),
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) p)
        (Real.rpow_nonneg ht_pos.le p))]
    exact hrp

private lemma intervalIntegrable_sin_cos_rpow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume 0 (Real.pi / 2) := by
  have h1 : IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume 0 (Real.pi / 4) := by
    refine (intervalIntegrable_sin_rpow_quarter (by linarith)).mul_continuousOn ?_
    refine Real.continuous_cos.continuousOn.rpow_const fun t ht ↦ Or.inl ?_
    rw [Set.uIcc_of_le (by positivity)] at ht
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos],
      by linarith [ht.2, Real.pi_pos]⟩).ne'
  have h2 : IntervalIntegrable (fun t ↦ Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1))
      MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) := by
    have hcos : IntervalIntegrable (fun t ↦ Real.cos t ^ (2 * β + 1))
        MeasureTheory.volume (Real.pi / 4) (Real.pi / 2) := by
      have hsub := (intervalIntegrable_sin_rpow_quarter (p := 2 * β + 1)
        (by linarith)).comp_sub_left (Real.pi / 2)
      rw [sub_zero, show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] at hsub
      exact hsub.symm.congr_ae (MeasureTheory.ae_of_all _ fun t ↦ by
        simp [Real.sin_pi_div_two_sub])
    have hg : ContinuousOn (fun t ↦ Real.sin t ^ (2 * α + 1))
        (Set.uIcc (Real.pi / 4) (Real.pi / 2)) := by
      refine Real.continuous_sin.continuousOn.rpow_const fun t ht ↦ Or.inl ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1, Real.pi_pos])
        (by linarith [ht.2, Real.pi_pos])).ne'
    exact hcos.continuousOn_mul hg
  exact h1.trans h2

/-- Indefinite trigonometric integral on `[0, r]` (`r ∈ [0, π / 2]`) for `-1 < α`, `-1 < β`, and
`n ≥ 1`. -/
theorem integral_jacobiPoly_cos_two_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi / 2) :
    ∫ t in (0 : ℝ)..r, (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
        Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1) =
      (1 / (2 * (n : ℝ))) * Real.sin r ^ (2 * α + 2) * Real.cos r ^ (2 * β + 2) *
        (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * r)) := by
  let F : ℝ → ℝ := fun t ↦ (1 / (2 * (n : ℝ))) * Real.sin t ^ (2 * α + 2) *
    Real.cos t ^ (2 * β + 2) * (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * t))
  let f : ℝ → ℝ := fun t ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
    Real.sin t ^ (2 * α + 1) * Real.cos t ^ (2 * β + 1)
  have hF0 : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : (2 * α + 2 : ℝ) ≠ 0)]
  have hF_cont : ContinuousOn F (Set.Icc 0 r) := by
    refine (((continuousOn_const.mul (Real.continuous_sin.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith))).mul (Real.continuous_cos.continuousOn.rpow_const
      fun _ _ ↦ Or.inr (by linarith))).mul ?_)
    exact ((Polynomial.continuous (jacobiPoly ℝ (α + 1) (β + 1) (n - 1))).comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo 0 r, HasDerivAt F (f t) t := fun t ht ↦ by
    have htIoo : t ∈ Set.Ioo 0 (Real.pi / 2) := ⟨ht.1, lt_of_lt_of_le ht.2 hrpi⟩
    have hs0 := sin_pos_of_mem_Ioo htIoo
    have hc0 := cos_pos_of_mem_Ioo' htIoo
    let G : ℝ → ℝ := fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) *
      (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval x
    have hG := hasDerivAt_jacobiWeight_mul_jacobiPoly_succ α β (n - 1) (cos_two_mul_mem_Ioo htIoo)
    have hcomp := (hG.comp t ((Real.hasDerivAt_cos (2 * t)).comp t
      ((hasDerivAt_id t).const_mul 2))).const_mul (1 / (2 * (n : ℝ) * (2 : ℝ) ^ (α + β + 2)))
    have hEq : (fun s ↦ (1 / (2 * (n : ℝ) * (2 : ℝ) ^ (α + β + 2))) * G (Real.cos (2 * s)))
        =ᶠ[nhds t] F := by
      filter_upwards [isOpen_Ioo.mem_nhds htIoo] with s hs
      have h2p : (2 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (β + 1) / (2 : ℝ) ^ (α + β + 2) = 1 := by
        rw [← Real.rpow_add (by norm_num), show α + 1 + (β + 1) = α + β + 2 by ring,
          div_self (Real.rpow_pos_of_pos (by norm_num) _).ne']
      simp only [G, F, one_sub_cos_two_mul_rpow (sin_pos_of_mem_Ioo hs).le,
        one_add_cos_two_mul_rpow (cos_pos_of_mem_Ioo' hs).le]
      rw [show 2 * (α + 1) = 2 * α + 2 by ring, show 2 * (β + 1) = 2 * β + 2 by ring]
      calc
        1 / (2 * (n : ℝ) * (2 : ℝ) ^ (α + β + 2)) *
            ((2 : ℝ) ^ (α + 1) * Real.sin s ^ (2 * α + 2) *
              ((2 : ℝ) ^ (β + 1) * Real.cos s ^ (2 * β + 2)) *
              (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * s)))
            = ((2 : ℝ) ^ (α + 1) * (2 : ℝ) ^ (β + 1) / (2 : ℝ) ^ (α + β + 2)) *
                (1 / (2 * (n : ℝ)) * Real.sin s ^ (2 * α + 2) * Real.cos s ^ (2 * β + 2) *
                  (jacobiPoly ℝ (α + 1) (β + 1) (n - 1)).eval (Real.cos (2 * s))) := by ring
        _ = _ := by rw [h2p, one_mul]
    refine (hcomp.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
    have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have h2p : (2 : ℝ) ^ α * (2 : ℝ) ^ β * 4 / (2 : ℝ) ^ (α + β + 2) = 1 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        div_self (Real.rpow_pos_of_pos (by norm_num) _).ne']
    rw [one_sub_cos_two_mul_rpow hs0.le, one_add_cos_two_mul_rpow hc0.le, Real.sin_two_mul,
      show (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) by exact_mod_cast hsub1, hsub1]
    simp only [mul_one, f]
    rw [show Real.sin t ^ (2 * α + 1) = Real.sin t ^ (2 * α) * Real.sin t by
        rw [Real.rpow_add hs0, Real.rpow_one],
      show Real.cos t ^ (2 * β + 1) = Real.cos t ^ (2 * β) * Real.cos t by
        rw [Real.rpow_add hc0, Real.rpow_one]]
    calc
      1 / (2 * (n : ℝ) * (2 : ℝ) ^ (α + β + 2)) *
          (-2 * (n : ℝ) * ((2 : ℝ) ^ α * Real.sin t ^ (2 * α)) *
            ((2 : ℝ) ^ β * Real.cos t ^ (2 * β)) *
            (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) * (-(2 * Real.sin t * Real.cos t) * 2))
          = ((2 : ℝ) ^ α * (2 : ℝ) ^ β * 4 / (2 : ℝ) ^ (α + β + 2)) *
              ((2 * (n : ℝ)) / (2 * (n : ℝ))) *
              ((jacobiPoly ℝ α β n).eval (Real.cos (2 * t)) *
                (Real.sin t ^ (2 * α) * Real.sin t) *
                (Real.cos t ^ (2 * β) * Real.cos t)) := by ring
      _ = _ := by rw [h2p, div_self (by positivity)]; ring
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 r := by
    have hfull : IntervalIntegrable f MeasureTheory.volume 0 (Real.pi / 2) := by
      have hg : ContinuousOn (fun t ↦ (jacobiPoly ℝ α β n).eval (Real.cos (2 * t)))
          (Set.uIcc 0 (Real.pi / 2)) :=
        ((Polynomial.continuous (jacobiPoly ℝ α β n)).comp
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      exact ((intervalIntegrable_sin_cos_rpow hα hβ).continuousOn_mul hg).congr_ae
        (MeasureTheory.ae_of_all _ fun t ↦ by dsimp only [f]; ring)
    refine hfull.mono_set ?_
    rw [Set.uIcc_of_le hr0, Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact Set.Icc_subset_Icc_right hrpi
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0 hF_cont hF_deriv hf_int
  rw [hF0, sub_zero] at hres
  simpa [F, f, mul_assoc] using hres

/-! ### Orthogonal uniqueness via local monic Jacobi polynomials -/

private lemma integral_jacobiPoly_sq_pos_local {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
  cases n with
  | zero =>
    rw [integral_jacobiPoly_zero_sq hα hβ]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (ProbabilityTheory.beta_pos (by linarith) (by linarith))
  | succ m =>
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    rw [integral_jacobiPoly_sq hα hβ (m + 1) (Or.inl (Nat.succ_ne_zero m))]
    exact mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by push_cast; linarith [hm1]))
      (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith [hm1]))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))))

private noncomputable def monicJacobiLocal (α β : ℝ) (n : ℕ) : ℝ[X] :=
  C ((jacobiPoly ℝ α β n).leadingCoeff⁻¹) * jacobiPoly ℝ α β n

private lemma monicJacobiLocal_monic {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    (monicJacobiLocal α β n).Monic := by
  have hlc : (jacobiPoly ℝ α β n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
  rw [monicJacobiLocal, Monic, leadingCoeff_C_mul_of_isUnit (IsUnit.mk0 _ (inv_ne_zero hlc))]
  exact inv_mul_cancel₀ hlc

private lemma natDegree_monicJacobiLocal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (monicJacobiLocal α β n).natDegree = n := by
  have hlc : (jacobiPoly ℝ α β n).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
  rw [monicJacobiLocal, natDegree_C_mul (inv_ne_zero hlc),
    natDegree_jacobiPoly_of_gt_neg_one hα hβ n]

private lemma isMonicOrthogonalOn_monicJacobiLocal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsMonicOrthogonalOn (Set.Ioo (-1 : ℝ) 1) (fun x ↦ (1 - x) ^ α * (1 + x) ^ β)
      (monicJacobiLocal α β)
      (fun n ↦ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * ((monicJacobiLocal α β n).eval x) ^ 2) where
  monic := monicJacobiLocal_monic hα β
  natDegree := natDegree_monicJacobiLocal hα hβ
  integrable m n := by
    have h := intervalIntegrable_jacobiWeight_mul hα hβ
      ((Polynomial.continuous (monicJacobiLocal α β m)).mul
        (Polynomial.continuous (monicJacobiLocal α β n))).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
    exact (h.mono_set Set.Ioo_subset_Ioc_self).congr_fun_ae
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  integrable_mul_x m n := by
    have h := intervalIntegrable_jacobiWeight_mul hα hβ
      ((continuous_id.mul (Polynomial.continuous (monicJacobiLocal α β m))).mul
        (Polynomial.continuous (monicJacobiLocal α β n))).continuousOn
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h
    exact (h.mono_set Set.Ioo_subset_Ioc_self).congr_fun_ae
      (Filter.Eventually.of_forall fun x ↦ by dsimp; ring)
  normSq_pos n := by
    have hlc_ne : (jacobiPoly ℝ α β n).leadingCoeff ≠ 0 :=
      leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
    have hlc : 0 < (jacobiPoly ℝ α β n).leadingCoeff⁻¹ ^ 2 :=
      sq_pos_iff.mpr (inv_ne_zero hlc_ne)
    have heq : (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((monicJacobiLocal α β n).eval x) ^ 2) =
        fun x ↦ (jacobiPoly ℝ α β n).leadingCoeff⁻¹ ^ 2 *
          ((1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2) := by
      ext x; rw [monicJacobiLocal]; simp only [eval_mul, eval_C]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    exact mul_pos hlc (integral_jacobiPoly_sq_pos_local hα hβ n)
  ortho m n := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    by_cases hmn : m = n
    · subst hmn
      simp only [ite_true]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x _ ↦ by ring)
    · have heq : (fun x ↦ (monicJacobiLocal α β m).eval x * (monicJacobiLocal α β n).eval x *
          ((1 - x) ^ α * (1 + x) ^ β)) =
          fun x ↦ ((jacobiPoly ℝ α β m).leadingCoeff⁻¹ * (jacobiPoly ℝ α β n).leadingCoeff⁻¹) *
            ((1 - x) ^ α * (1 + x) ^ β *
              (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x) := by
        ext x; simp only [monicJacobiLocal, eval_mul, eval_C]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_jacobiPoly_mul_eq_zero hα hβ hmn,
        mul_zero]
      simp only [hmn, ite_false]

/-- Any polynomial `p : ℝ[X]` of degree at most `n` orthogonal to all polynomials of degree `< n`
against `(1 - x) ^ α * (1 + x) ^ β` on `[-1, 1]` is a constant multiple of
`jacobiPoly ℝ α β n`. -/
theorem eq_C_mul_jacobiPoly_of_ortho {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ n)
    (hp_ortho : ∀ q : ℝ[X], q.degree < n →
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * q.eval x * p.eval x = 0) :
    ∃ c : ℝ, p = C c * jacobiPoly ℝ α β n := by
  have hc_ne : (jacobiPoly ℝ α β n).coeff n ≠ 0 := by
    have hdeg := natDegree_jacobiPoly_of_gt_neg_one hα hβ n
    have hne := leadingCoeff_ne_zero.mpr (jacobiPoly_ne_zero_of_gt_neg_one hα β n)
    rwa [leadingCoeff, hdeg] at hne
  let c : ℝ := p.coeff n / (jacobiPoly ℝ α β n).coeff n
  refine ⟨c, ?_⟩
  let r : ℝ[X] := p - C c * jacobiPoly ℝ α β n
  have hr_coeff : r.coeff n = 0 := by
    simp only [r, coeff_sub, coeff_C_mul, c, div_mul_cancel₀ _ hc_ne, sub_self]
  have hr_deg : r.natDegree ≤ n :=
    natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le ℝ α β n))
      |>.mpr hp_deg
  cases n with
  | zero =>
    have hr0 : r = 0 := by
      ext k
      by_cases hk : k = 0
      · subst hk; simpa using hr_coeff
      · simp [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr_deg (Nat.pos_of_ne_zero hk))]
    exact sub_eq_zero.mp hr0
  | succ m =>
    have hrm : r.natDegree ≤ m := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · exact hr_coeff
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr_deg hgt)
    have hO := isMonicOrthogonalOn_monicJacobiLocal hα hβ
    have hproj := hO.eq_sum_proj r m hrm
    have hr0 : r = 0 := by
      rw [hproj]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j < m + 1 := Finset.mem_range.mp hj
      have hdegj : (monicJacobiLocal α β j).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
        (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
          (natDegree_monicJacobiLocal hα hβ j).le)).trans_lt (WithBot.coe_lt_coe.mpr hjm)
      have hint : ∫ x in Set.Ioo (-1 : ℝ) 1,
          r.eval x * (monicJacobiLocal α β j).eval x * ((1 - x) ^ α * (1 + x) ^ β) = 0 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        have heq : (fun x ↦ r.eval x * (monicJacobiLocal α β j).eval x *
            ((1 - x) ^ α * (1 + x) ^ β)) =
            fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (monicJacobiLocal α β j).eval x * p.eval x -
              c * ((1 - x) ^ α * (1 + x) ^ β * (monicJacobiLocal α β j).eval x *
                (jacobiPoly ℝ α β (m + 1)).eval x) := by
          ext x; dsimp only [r]; simp only [eval_sub, eval_mul, eval_C]; ring
        rw [heq, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
          hp_ortho _ hdegj, integral_jacobiWeight_mul_poly_eq_zero hα hβ (m + 1) hdegj,
          mul_zero, sub_self]
        · refine (intervalIntegrable_jacobiWeight_mul hα hβ
            ((Polynomial.continuous (monicJacobiLocal α β j)).mul
              (Polynomial.continuous p)).continuousOn).congr_ae
            (MeasureTheory.ae_of_all _ fun x ↦ by dsimp; ring)
        · refine ((intervalIntegrable_jacobiWeight_mul hα hβ
            ((Polynomial.continuous (monicJacobiLocal α β j)).mul
              (Polynomial.continuous (jacobiPoly ℝ α β (m + 1)))).continuousOn).const_mul
              c).congr_ae
            (MeasureTheory.ae_of_all _ fun x ↦ by dsimp; ring)
      rw [hint, zero_div, map_zero, zero_mul]
    exact sub_eq_zero.mp hr0

/-! ### Projective multiplicity weights and Christoffel--Darboux kernel sum -/

/-- The projective zonal multiplicity weight `m_n^{(α,β)}` appearing in the Christoffel--Darboux
kernel sum, defined without division by `α + β + 1`. -/
noncomputable def projJacobiMult (α β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else (2 * (n : ℝ) + α + β + 1) * (ascPochhammer ℝ (n - 1)).eval (α + β + 2) *
    (ascPochhammer ℝ n).eval (α + 1) / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (β + 1))

/-- Definitional unfolding of `Polynomial.projJacobiMult`. -/
theorem projJacobiMult_def (α β : ℝ) (n : ℕ) :
    projJacobiMult α β n = if n = 0 then 1
      else (2 * (n : ℝ) + α + β + 1) * (ascPochhammer ℝ (n - 1)).eval (α + β + 2) *
        (ascPochhammer ℝ n).eval (α + 1) /
        ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval (β + 1)) := by
  rfl

/-- Evaluation of `Polynomial.projJacobiMult` at `n = 0`. -/
@[simp]
theorem projJacobiMult_zero (α β : ℝ) : projJacobiMult α β 0 = 1 := by
  simp [projJacobiMult_def]

/-- Evaluation of `Polynomial.projJacobiMult` at successor indices `n + 1`. -/
@[simp]
theorem projJacobiMult_succ (α β : ℝ) (n : ℕ) :
    projJacobiMult α β (n + 1) =
      (2 * ((n : ℝ) + 1) + α + β + 1) * (ascPochhammer ℝ n).eval (α + β + 2) *
        (ascPochhammer ℝ (n + 1)).eval (α + 1) /
        (((n + 1).factorial : ℝ) * (ascPochhammer ℝ (n + 1)).eval (β + 1)) := by
  simp [projJacobiMult_def]

/-- Strict positivity of `Polynomial.projJacobiMult α β n` for `-1 < α` and `-1 < β`. -/
theorem projJacobiMult_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < projJacobiMult α β n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [projJacobiMult_succ]
    exact div_pos (mul_pos (mul_pos (by linarith) (ascPochhammer_pos m (α + β + 2) (by linarith)))
        (ascPochhammer_pos (m + 1) (α + 1) (by linarith)))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))
        (ascPochhammer_pos (m + 1) (β + 1) (by linarith)))

private lemma jacobiPoly_three_term_shift (K : Type*) [Field K] [CharZero K] (α β : K) (N : ℕ) :
    C ((N : K) + α + β + 2) * jacobiPoly K (α + 1) β (N + 1) -
      C ((N : K) + β + 1) * jacobiPoly K (α + 1) β N =
      C (2 * (N : K) + α + β + 3) * jacobiPoly K α β (N + 1) := by
  let u : K[X] := C (2 : K)⁻¹ * (X - 1)
  let v : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hvu : v - u = 1 := by
    simp only [u, v, ← mul_sub]
    have hX : (X + 1 : K[X]) - (X - 1) = C (2 : K) := by
      rw [show (2 : K) = 1 + 1 by norm_num, map_add, map_one]; ring
    rw [hX, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  have hP_split : jacobiPoly K (α + 1) β N =
      ∑ j ∈ Finset.range (N + 2),
        C (Ring.choose (α + N + 1) (j - 1) * Ring.choose (β + N) (N + 1 - j) *
          (if j = 0 then (0 : K) else 1) -
          Ring.choose (α + N + 1) j * Ring.choose (β + N) (N - j) *
            (if j = N + 1 then (0 : K) else 1)) * u ^ (N + 1 - j) * v ^ j := by
    calc
      jacobiPoly K (α + 1) β N = (v - u) * jacobiPoly K (α + 1) β N := by rw [hvu, one_mul]
      _ = ∑ k ∈ Finset.range (N + 1),
            C (Ring.choose (α + N + 1) k * Ring.choose (β + N) (N - k)) *
              (u ^ (N - k) * v ^ (k + 1)) -
          ∑ k ∈ Finset.range (N + 1),
            C (Ring.choose (α + N + 1) k * Ring.choose (β + N) (N - k)) *
              (u ^ (N - k + 1) * v ^ k) := by
          rw [jacobiPoly_def, Finset.mul_sum]
          simp_rw [sub_mul]
          rw [Finset.sum_sub_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
          · rw [show α + 1 + N = α + N + 1 by ring, pow_succ v k]; simp only [u, v]; ring
          · rw [show α + 1 + N = α + N + 1 by ring, pow_succ u (N - k)]; simp only [u, v]; ring
      _ = ∑ j ∈ Finset.range (N + 2),
            C (Ring.choose (α + N + 1) (j - 1) * Ring.choose (β + N) (N + 1 - j) *
              (if j = 0 then (0 : K) else 1)) * u ^ (N + 1 - j) * v ^ j -
          ∑ j ∈ Finset.range (N + 2),
            C (Ring.choose (α + N + 1) j * Ring.choose (β + N) (N - j) *
              (if j = N + 1 then (0 : K) else 1)) * u ^ (N + 1 - j) * v ^ j := by
          congr 1
          · conv_rhs => rw [Finset.sum_range_succ']
            rw [show (if (0 : ℕ) = 0 then (0 : K) else 1) = 0 by simp]
            simp only [mul_zero, map_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
            simp only [hk0, ite_false, mul_one, Nat.add_sub_cancel, Nat.add_sub_add_right]
            ring
          · conv_rhs => rw [Finset.sum_range_succ]
            rw [show (if N + 1 = N + 1 then (0 : K) else 1) = 0 by simp]
            simp only [mul_zero, map_zero, zero_mul, add_zero]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [Nat.ne_of_lt (Nat.lt_succ_of_le hjn), ite_false, mul_one,
              show N + 1 - j = N - j + 1 by omega]
            ring
      _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_mul, ← sub_mul, ← map_sub]
  rw [jacobiPoly_def, hP_split, jacobiPoly_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Nat.cast_add, Nat.cast_one, show α + 1 + (N + 1) = α + N + 2 by ring,
    show β + (N + 1) = β + N + 1 by ring, show α + (N + 1) = α + N + 1 by ring]
  have hcoef : ((N : K) + α + β + 2) *
      (Ring.choose (α + N + 2) j * Ring.choose (β + N + 1) (N + 1 - j)) -
      ((N : K) + β + 1) * (Ring.choose (α + N + 1) (j - 1) * Ring.choose (β + N) (N + 1 - j) *
        (if j = 0 then (0 : K) else 1) -
        Ring.choose (α + N + 1) j * Ring.choose (β + N) (N - j) *
          (if j = N + 1 then (0 : K) else 1)) =
      (2 * (N : K) + α + β + 3) *
        (Ring.choose (α + N + 1) j * Ring.choose (β + N + 1) (N + 1 - j)) := by
    have hA_top := sub_mul_choose_add_one (α + N + 1) j
    rw [show α + N + 1 + 1 = α + N + 2 by ring] at hA_top
    by_cases hj0 : j = 0
    · subst hj0
      have hB := mul_choose_succ_eq (β + N + 1) N
      have hB2 := sub_mul_choose_add_one (β + N) N
      have hB3 : ((N : K) + 1) * Ring.choose (β + N + 1) (N + 1) =
          (β + N + 1) * Ring.choose (β + N) N := hB.trans hB2
      rw [show (if (0 : ℕ) = 0 then (0 : K) else 1) = 0 by simp,
        show (if (0 : ℕ) = N + 1 then (0 : K) else 1) = 1 by simp]
      simp only [Nat.zero_sub, Nat.sub_zero, Ring.choose_zero_right, one_mul, mul_zero,
        zero_sub, mul_one]
      rw [show ((N : K) + β + 1) = β + N + 1 by ring,
        show (β + N + 1) * -Ring.choose (β + N) N =
          -((β + N + 1) * Ring.choose (β + N) N) by ring, ← hB3]
      ring
    · have hB1 : ((N : K) + β + 1) * Ring.choose (β + N) (N + 1 - j) =
          (β + (j : K)) * Ring.choose (β + N + 1) (N + 1 - j) := by
        have h := sub_mul_choose_add_one (β + N) (N + 1 - j)
        have hsum : (j : K) + ↑(N + 1 - j) = N + 1 := by norm_cast; omega
        rw [show β + N + 1 - ↑(N + 1 - j) = β + j by linear_combination -hsum] at h
        rw [show ((N : K) + β + 1) = β + N + 1 by ring, ← h]
      have hA_sub : Ring.choose (α + N + 1) (j - 1) =
          Ring.choose (α + N + 2) j - Ring.choose (α + N + 1) j := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hp := Ring.choose_succ_succ (α + N + 1) k
        rw [show α + N + 1 + 1 = α + N + 2 by ring] at hp
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        linear_combination -hp
      by_cases hjN : j = N + 1
      · subst hjN
        rw [show (if N + 1 = 0 then (0 : K) else 1) = 1 by simp,
          show (if N + 1 = N + 1 then (0 : K) else 1) = 0 by simp]
        simp only [mul_one, mul_zero, sub_zero, Nat.sub_self, Ring.choose_zero_right]
        rw [hA_sub]
        have hA_top' : (α + 1) * Ring.choose (α + N + 2) (N + 1) =
            (α + N + 2) * Ring.choose (α + N + 1) (N + 1) := by
          have h := hA_top; push_cast at h
          rw [show α + ↑N + 2 - (↑N + 1) = α + 1 by ring] at h; exact h
        linear_combination hA_top'
      · rw [show (if j = 0 then (0 : K) else 1) = 1 by simp [hj0],
          show (if j = N + 1 then (0 : K) else 1) = 1 by simp [hjN], mul_one, mul_one]
        have hlt : j ≤ N := by omega
        have hB2 : ((N : K) + β + 1) * Ring.choose (β + N) (N - j) =
            ((N + 1 - j : ℕ) : K) * Ring.choose (β + N + 1) (N + 1 - j) := by
          have h := mul_choose_succ_eq (β + N + 1) (N - j)
          have h2 := sub_mul_choose_add_one (β + N) (N - j)
          have h3 : ((N - j : ℕ) : K) + 1 = ((N + 1 - j : ℕ) : K) := by norm_cast; omega
          rw [show Ring.choose (β + N + 1) (N + 1 - j) =
            Ring.choose (β + N + 1) (N - j + 1) by congr 1; omega,
            ← h3, show ((N : K) + β + 1) = β + N + 1 by ring]
          exact (h.trans h2).symm
        have htot : (j : K) + ((N + 1 - j : ℕ) : K) = (N : K) + 1 := by norm_cast; omega
        calc
          ((N : K) + α + β + 2) *
              (Ring.choose (α + N + 2) j * Ring.choose (β + N + 1) (N + 1 - j)) -
              ((N : K) + β + 1) *
                (Ring.choose (α + N + 1) (j - 1) * Ring.choose (β + N) (N + 1 - j) -
                  Ring.choose (α + N + 1) j * Ring.choose (β + N) (N - j))
              = ((N : K) + α + β + 2) *
                  (Ring.choose (α + N + 2) j * Ring.choose (β + N + 1) (N + 1 - j)) -
                  Ring.choose (α + N + 1) (j - 1) *
                    (((N : K) + β + 1) * Ring.choose (β + N) (N + 1 - j)) +
                  Ring.choose (α + N + 1) j *
                    (((N : K) + β + 1) * Ring.choose (β + N) (N - j)) := by ring
          _ = ((N : K) + α + β + 2) *
                  (Ring.choose (α + N + 2) j * Ring.choose (β + N + 1) (N + 1 - j)) -
                  (Ring.choose (α + N + 2) j - Ring.choose (α + N + 1) j) *
                    ((β + j) * Ring.choose (β + N + 1) (N + 1 - j)) +
                  Ring.choose (α + N + 1) j *
                    (((N + 1 - j : ℕ) : K) * Ring.choose (β + N + 1) (N + 1 - j)) := by
                rw [hA_sub, hB1, hB2]
          _ = ((α + N + 2 - j) * Ring.choose (α + N + 2) j +
                ((N : K) + β + 1) * Ring.choose (α + N + 1) j) *
                  Ring.choose (β + N + 1) (N + 1 - j) := by
                rw [show ((N + 1 - j : ℕ) : K) = (N : K) + 1 - j by linear_combination htot]
                ring
          _ = (2 * (N : K) + α + β + 3) *
                (Ring.choose (α + N + 1) j * Ring.choose (β + N + 1) (N + 1 - j)) := by
              linear_combination Ring.choose (β + N + 1) (N + 1 - j) * hA_top
  simp only [u, v, ← mul_assoc, ← map_mul]
  rw [← sub_mul, ← sub_mul, ← map_sub]
  simp only [mul_assoc] at hcoef ⊢
  rw [hcoef]

/-- Projective Christoffel--Darboux kernel sum identity:
`∑ n ∈ range (N + 1), (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) • jacobiPoly ℝ α β n`
equals `C ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
jacobiPoly ℝ (α + 1) β N`. -/
theorem sum_projJacobiMult_smul_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      (projJacobiMult α β n / (jacobiPoly ℝ α β n).eval 1) • jacobiPoly ℝ α β n =
      C ((ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1)) *
        jacobiPoly ℝ (α + 1) β N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Polynomial.smul_eq_C_mul]
    have hβ_pos : (ascPochhammer ℝ (N + 1)).eval (β + 1) ≠ 0 :=
      (ascPochhammer_pos (N + 1) (β + 1) (by linarith)).ne'
    have hβ0_pos : (ascPochhammer ℝ N).eval (β + 1) ≠ 0 :=
      (ascPochhammer_pos N (β + 1) (by linarith)).ne'
    have hα_pos : (ascPochhammer ℝ (N + 1)).eval (α + 1) ≠ 0 :=
      (ascPochhammer_pos (N + 1) (α + 1) (by linarith)).ne'
    have hNf : ((N + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hratio : projJacobiMult α β (N + 1) / (jacobiPoly ℝ α β (N + 1)).eval 1 =
        (2 * (N : ℝ) + α + β + 3) * (ascPochhammer ℝ N).eval (α + β + 2) /
          (ascPochhammer ℝ (N + 1)).eval (β + 1) := by
      rw [projJacobiMult_succ, eval_one_jacobiPoly_eq_ascPochhammer]
      field_simp [hα_pos, hNf, hβ_pos]
      ring
    rw [hratio, ascPochhammer_succ_eval (S := ℝ) N (α + β + 2),
      ascPochhammer_succ_eval (S := ℝ) N (β + 1)]
    have hshift := congrArg (C ((ascPochhammer ℝ N).eval (α + β + 2) /
        (ascPochhammer ℝ (N + 1)).eval (β + 1)) * ·) (jacobiPoly_three_term_shift ℝ α β N)
    rw [ascPochhammer_succ_eval (S := ℝ) N (β + 1)] at hshift
    have hNβ : (β + 1 + (N : ℝ)) ≠ 0 := by linarith
    simp only [mul_sub, ← mul_assoc, ← map_mul] at hshift
    rw [show (ascPochhammer ℝ N).eval (α + β + 2) / ((ascPochhammer ℝ N).eval (β + 1) *
        (β + 1 + (N : ℝ))) * ((N : ℝ) + α + β + 2) =
        (ascPochhammer ℝ N).eval (α + β + 2) * (α + β + 2 + (N : ℝ)) /
          ((ascPochhammer ℝ N).eval (β + 1) * (β + 1 + (N : ℝ))) by ring,
      show (ascPochhammer ℝ N).eval (α + β + 2) / ((ascPochhammer ℝ N).eval (β + 1) *
        (β + 1 + (N : ℝ))) * ((N : ℝ) + β + 1) =
        (ascPochhammer ℝ N).eval (α + β + 2) / (ascPochhammer ℝ N).eval (β + 1) by
          field_simp [hβ0_pos, hNβ]; ring,
      show (ascPochhammer ℝ N).eval (α + β + 2) / ((ascPochhammer ℝ N).eval (β + 1) *
        (β + 1 + (N : ℝ))) * (2 * (N : ℝ) + α + β + 3) =
        (2 * (N : ℝ) + α + β + 3) * (ascPochhammer ℝ N).eval (α + β + 2) /
          ((ascPochhammer ℝ N).eval (β + 1) * (β + 1 + (N : ℝ))) by ring] at hshift
    linear_combination -hshift

end Polynomial

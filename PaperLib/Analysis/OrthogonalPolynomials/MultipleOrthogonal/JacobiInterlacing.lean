module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros

import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Parameter Monotonicity and Zero Interlacing for Classical Jacobi Polynomials

Establishes Szegő's parameter-monotonicity theorem for the zeros of classical Jacobi polynomials
`Polynomial.jacobiPoly ℝ α β n` (`-1 < α`, `-1 < β`) via the polynomial raising identity and an
auxiliary partial-fraction rational function, together with consecutive-degree zero interlacing and
the Driver–Jordaan–Mbuyi zero-interlacing theorem under parameter shifts `t ∈ (0, 2]`.

## Main definitions

* `PaperLib.Polynomial.jacobiAuxFun`: auxiliary partial-fraction rational function associated with
  the Jacobi raising operator.

## Main results

* Raising identity, factorization, and derivative interlacing:
  `PaperLib.Polynomial.jacobiPoly_raising`, `PaperLib.Polynomial.leadingCoeff_jacobiPoly_pos`,
  `PaperLib.Polynomial.roots_jacobiPoly_eq`,
  `PaperLib.Polynomial.jacobiPoly_eq_leadingCoeff_mul_prod`,
  `PaperLib.Polynomial.eval_jacobiPoly_eq_leadingCoeff_mul_prod`,
  `PaperLib.Polynomial.derivative_eval_div_eval_jacobiPoly`,
  `PaperLib.Polynomial.jacobiZero_succ_castSucc_lt_jacobiZero_add_one`,
  `PaperLib.Polynomial.jacobiZero_add_one_lt_jacobiZero_succ_succ`.
* Auxiliary partial-fraction function and Szegő's monotonicity theorem:
  `PaperLib.Polynomial.jacobiAuxFun_def`, `PaperLib.Polynomial.jacobiAuxFun_zero`,
  `PaperLib.Polynomial.jacobiAuxFun_eq_neg_div`, `PaperLib.Polynomial.jacobiAuxFun_jacobiZero`,
  `PaperLib.Polynomial.strictMonoOn_jacobiZero_right`,
  `PaperLib.Polynomial.strictAntiOn_jacobiZero_left`,
  `PaperLib.Polynomial.strictMonoOn_jacobiSmallestZero_right`,
  `PaperLib.Polynomial.strictAntiOn_jacobiSmallestZero_left`,
  `PaperLib.Polynomial.strictMonoOn_jacobiLargestZero_right`,
  `PaperLib.Polynomial.strictAntiOn_jacobiLargestZero_left`.
* Consecutive-degree and Driver–Jordaan–Mbuyi parameter-shift interlacing:
  `PaperLib.Polynomial.jacobiZero_succ_castSucc_lt`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_succ_succ`,
  `PaperLib.Polynomial.eval_jacobiPoly_add_two_eq_mul_of_eval_eq_zero`,
  `PaperLib.Polynomial.eval_jacobiPoly_at_jacobiZero_add_two`,
  `PaperLib.Polynomial.jacobiZero_castSucc_lt_jacobiZero_add_two_pred`,
  `PaperLib.Polynomial.jacobiZero_add_two_pred_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_right`,
  `PaperLib.Polynomial.jacobiZero_add_right_lt_jacobiZero_succ`,
  `PaperLib.Polynomial.jacobiZero_add_left_lt_jacobiZero`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_left_succ`,
  `PaperLib.Polynomial.jacobiZero_add_right_lt_jacobiZero_succ_of_mem_Ioo`,
  `PaperLib.Polynomial.jacobiZero_lt_jacobiZero_add_left_succ_of_mem_Ioo`,
  `PaperLib.Polynomial.jacobiZero_interlacing_add_right`,
  `PaperLib.Polynomial.jacobiZero_interlacing_add_left`,
  `PaperLib.Polynomial.jacobiZero_interlacing_add_right_of_mem_Ioo`,
  `PaperLib.Polynomial.jacobiZero_interlacing_add_left_of_mem_Ioo`.
* Non-vacuity and sharpness witnesses:
  `PaperLib.Polynomial.jacobiZero_interlacing_witness_two`,
  `PaperLib.Polynomial.jacobiZero_not_interlacing_of_gt_two`,
  `PaperLib.Polynomial.jacobiZero_not_mono_below_neg_one`.

## References

* G. Szegő, *Orthogonal Polynomials*, Amer. Math. Soc. Colloq. Publ., Vol. 23, 1939,
  doi:10.1090/coll/023.
* K. Driver, K. Jordaan, and N. Mbuyi, *Interlacing of the zeros of Jacobi polynomials with
  different parameters*, Numer. Algorithms 49 (2008), 143–152, doi:10.1007/s11075-008-9162-2.
* D. K. Dimitrov and F. R. Rafaeli, *Monotonicity of zeros of Jacobi polynomials*, J. Approx.
  Theory 149 (2007), no. 1, 15–29, doi:10.1016/j.jat.2007.04.004.
* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, doi:10.1017/cbo9781107325982.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  doi:10.1017/cbo9781107325937.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Polynomial

namespace PaperLib.Polynomial

section RaisingAndFactorization

private lemma sub_mul_choose_eq_succ_mul_choose {K : Type*} [Field K] [CharZero K]
    (a : K) (k : ℕ) :
    (a - k) * Ring.choose a k = ((k : K) + 1) * Ring.choose a (k + 1) := by
  have h := Ring.choose_smul_choose a (show k ≤ k + 1 by omega)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, Nat.add_sub_cancel_left,
    Ring.choose_one_right] at h
  push_cast at h; linear_combination -h

private lemma four_mul_deriv_pow_of_half {K : Type*} [Field K] [CharZero K] {P : K[X]}
    (hP : P.derivative = C (2 : K)⁻¹) (Q : K[X]) (m : ℕ) :
    C (4 : K) * P * Q * (P ^ m).derivative = C (2 * (m : K)) * (P ^ m * Q) := by
  have h42 : (C (4 : K) * C (2 : K)⁻¹ : K[X]) = C 2 := by rw [← map_mul]; congr 1; norm_num
  cases m with
  | zero => simp
  | succ r =>
    rw [derivative_pow, hP, Nat.add_sub_cancel]
    calc C (4 : K) * P * Q * (C ((r + 1 : ℕ) : K) * P ^ r * C (2 : K)⁻¹)
        = (C (4 : K) * C (2 : K)⁻¹) * C ((r + 1 : ℕ) : K) * ((P * P ^ r) * Q) := by ring
      _ = C (2 * ((r + 1 : ℕ) : K)) * (P ^ (r + 1) * Q) := by rw [h42, ← map_mul, ← pow_succ']

/-- Algebraic raising relation for classical Jacobi polynomials over any characteristic-zero field:
`2(n + 1) P_{n + 1}^{(α, β)} = ((α + 1)(X + 1) - (β + 1)(1 - X)) P_n^{(α + 1, β + 1)}`
`- (1 - X ^ 2) (P_n^{(α + 1, β + 1)})'`. -/
theorem jacobiPoly_raising (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    C (2 * ((n : K) + 1)) * jacobiPoly K α β (n + 1) =
      (C (α + 1) * (X + 1) - C (β + 1) * (1 - X)) * jacobiPoly K (α + 1) (β + 1) n -
        (1 - X ^ 2) * (jacobiPoly K (α + 1) (β + 1) n).derivative := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1); let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hAd : A.derivative = C (2 : K)⁻¹ := by simp [A]
  have hBd : B.derivative = C (2 : K)⁻¹ := by simp [B]
  have h2 : (2 * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← C_ofNat, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have h4 : (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹ : K[X]) = 1 := by
    rw [← map_mul, ← map_mul, show (4 : K) * 2⁻¹ * 2⁻¹ = 1 by norm_num, map_one]
  have hlin : C (α + 1) * (X + 1) - C (β + 1) * (1 - X) =
      C (2 * (α + 1)) * B + C (2 * (β + 1)) * A := by
    simp only [A, B, map_mul, C_ofNat]
    linear_combination (C (α + 1) * (X + 1) - C (β + 1) * (1 - X)) * h2.symm
  have hquad : -(1 - X ^ 2 : K[X]) = C 4 * A * B := by
    simp only [A, B]; linear_combination (X ^ 2 - 1) * h4.symm
  have hP : jacobiPoly K (α + 1) (β + 1) n = ∑ k ∈ range (n + 1),
      C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) * (A ^ (n - k) * B ^ k) := by
    rw [jacobiPoly_def]; refine sum_congr rfl fun k _ ↦ by ring
  rw [sub_eq_add_neg, ← neg_mul, hlin, hquad, hP, derivative_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  let d : ℕ → K := fun j ↦
    Ring.choose (α + ((n + 1 : ℕ) : K)) j * Ring.choose (β + ((n + 1 : ℕ) : K)) (n + 1 - j)
  let f1 : ℕ → K[X] := fun j ↦ C (2 * (j : K) * d j) * (A ^ (n + 1 - j) * B ^ j)
  let f2 : ℕ → K[X] := fun j ↦ C (2 * (((n + 1 - j : ℕ) : K)) * d j) * (A ^ (n + 1 - j) * B ^ j)
  have hterm : ∀ k ∈ range (n + 1),
      (C (2 * (α + 1)) * B + C (2 * (β + 1)) * A) *
          (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
            (A ^ (n - k) * B ^ k)) +
        C 4 * A * B * (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
          (A ^ (n - k) * B ^ k)).derivative = f1 (k + 1) + f2 k := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [derivative_C_mul, derivative_mul]
    have hdA := four_mul_deriv_pow_of_half hAd B (n - k)
    have hdB := four_mul_deriv_pow_of_half hBd A k
    have hder : C 4 * A * B *
        ((A ^ (n - k)).derivative * B ^ k + A ^ (n - k) * (B ^ k).derivative) =
        C (2 * ((n - k : ℕ) : K)) * (A ^ (n - k) * B ^ (k + 1)) +
          C (2 * (k : K)) * (A ^ (n - k + 1) * B ^ k) := by
      have h1 : C 4 * A * B * ((A ^ (n - k)).derivative * B ^ k) =
          (C 4 * A * B * (A ^ (n - k)).derivative) * B ^ k := by ring
      have h2' : C 4 * A * B * (A ^ (n - k) * (B ^ k).derivative) =
          (C 4 * B * A * (B ^ k).derivative) * A ^ (n - k) := by ring
      rw [mul_add, h1, hdA, h2', hdB]; simp only [pow_succ]; ring
    have hL : C 4 * A * B * (C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) *
        ((A ^ (n - k)).derivative * B ^ k + A ^ (n - k) * (B ^ k).derivative)) =
        C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) * (C 4 * A * B *
          ((A ^ (n - k)).derivative * B ^ k + A ^ (n - k) * (B ^ k).derivative)) := by ring
    rw [hL, hder]
    have hch1 := sub_mul_choose_eq_succ_mul_choose (α + 1 + (n : K)) k
    have hch2 := sub_mul_choose_eq_succ_mul_choose (β + 1 + (n : K)) (n - k)
    rw [Nat.cast_sub hkn, show β + 1 + (n : K) - ((n : K) - k) = β + 1 + k by ring,
      show n - k + 1 = n + 1 - k by omega] at hch2
    have hαn : α + ((n + 1 : ℕ) : K) = α + 1 + (n : K) := by push_cast; ring
    have hβn : β + ((n + 1 : ℕ) : K) = β + 1 + (n : K) := by push_cast; ring
    have hc1 : 2 * (α + 1 + ((n - k : ℕ) : K)) *
        (Ring.choose (α + 1 + (n : K)) k * Ring.choose (β + 1 + (n : K)) (n - k)) =
        2 * (((k + 1 : ℕ) : K)) * d (k + 1) := by
      dsimp only [d]; rw [hαn, hβn, Nat.succ_sub_succ_eq_sub, Nat.cast_sub hkn]
      push_cast; linear_combination 2 * Ring.choose (β + 1 + (n : K)) (n - k) * hch1
    have hc2 : 2 * (β + 1 + (k : K)) *
        (Ring.choose (α + 1 + (n : K)) k * Ring.choose (β + 1 + (n : K)) (n - k)) =
        2 * (((n + 1 - k : ℕ) : K)) * d k := by
      dsimp only [d]; rw [hαn, hβn, Nat.cast_sub (by omega : k ≤ n + 1)]
      push_cast; linear_combination 2 * Ring.choose (α + 1 + (n : K)) k * hch2
    have hexp1 : B * (A ^ (n - k) * B ^ k) = A ^ (n - k) * B ^ (k + 1) := by rw [pow_succ]; ring
    have hexp2 : A * (A ^ (n - k) * B ^ k) = A ^ (n - k + 1) * B ^ k := by rw [pow_succ]; ring
    dsimp only [f1, f2]
    rw [Nat.succ_sub_succ_eq_sub, ← hc1, ← hc2, show A ^ (n + 1 - k) = A ^ (n - k + 1) by
      congr 1; omega]
    simp only [map_mul, map_add]
    linear_combination
      C (2 * (α + 1)) * C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) * hexp1 +
      C (2 * (β + 1)) * C (Ring.choose (α + 1 + n) k * Ring.choose (β + 1 + n) (n - k)) * hexp2
  rw [sum_congr rfl hterm, sum_add_distrib]
  have hs1 : ∑ k ∈ range (n + 1), f1 (k + 1) = ∑ j ∈ range (n + 2), f1 j := by
    rw [sum_range_succ' f1 (n + 1)]; simp [f1]
  have hs2 : ∑ k ∈ range (n + 1), f2 k = ∑ j ∈ range (n + 2), f2 j := by
    rw [sum_range_succ f2 (n + 1)]; simp [f2]
  rw [hs1, hs2, ← sum_add_distrib, jacobiPoly_def, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp only [f1, f2]
  rw [← add_mul, ← map_add, Nat.cast_sub hjn]
  have hsum : 2 * ((n : K) + 1) * d j =
      2 * (j : K) * d j + 2 * (((n + 1 : ℕ) : K) - j) * d j := by push_cast; ring
  rw [← hsum]; dsimp only [d, A, B]; rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc]

/-- Strict positivity of the leading coefficient of `jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`. -/
theorem leadingCoeff_jacobiPoly_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    0 < (jacobiPoly ℝ α β n).leadingCoeff := by
  rw [leadingCoeff, natDegree_jacobiPoly_of_gt_neg_one hα hβ n]
  have horth := leadingCoeff_orthonormalJacobiPoly_pos hα hβ n
  rw [leadingCoeff_orthonormalJacobiPoly_eq hα hβ n] at horth
  exact pos_of_mul_pos_right horth
    (inv_pos.mpr (Real.sqrt_pos.mpr (jacobiNormSq_pos hα hβ n))).le

/-- Exact multiset of roots of `jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`. -/
theorem roots_jacobiPoly_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    (jacobiPoly ℝ α β n).roots = (Finset.univ.image (jacobiZero α β n)).val := by
  refine (Multiset.Nodup.ext (nodup_roots_jacobiPoly hα hβ n) (Finset.nodup _)).mpr fun x ↦ ?_
  rw [mem_roots_jacobiPoly_iff_exists_jacobiZero hα hβ, Finset.mem_val, Finset.mem_image]
  simp

/-- Complete linear factorization of `jacobiPoly ℝ α β n` over its ordered zeros
`jacobiZero α β n` for `-1 < α`, `-1 < β`. -/
theorem jacobiPoly_eq_leadingCoeff_mul_prod {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    jacobiPoly ℝ α β n =
      C (jacobiPoly ℝ α β n).leadingCoeff * ∏ j : Fin n, (X - C (jacobiZero α β n j)) := by
  conv_lhs => rw [(splits_jacobiPoly hα hβ n).eq_prod_roots, roots_jacobiPoly_eq hα hβ n]
  congr 1
  change ((Finset.univ.image (jacobiZero α β n)).val.map fun a ↦ X - C a).prod = _
  rw [← Finset.prod_eq_multiset_prod,
    Finset.prod_image fun i _ j _ hij ↦ (strictMono_jacobiZero hα hβ n).injective hij]

/-- Factored evaluation formula for `jacobiPoly ℝ α β n` at any `x : ℝ` when `-1 < α`, `-1 < β`. -/
theorem eval_jacobiPoly_eq_leadingCoeff_mul_prod {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (x : ℝ) :
    (jacobiPoly ℝ α β n).eval x =
      (jacobiPoly ℝ α β n).leadingCoeff * ∏ j : Fin n, (x - jacobiZero α β n j) := by
  conv_lhs => rw [jacobiPoly_eq_leadingCoeff_mul_prod hα hβ n]
  simp [eval_prod]

/-- Logarithmic derivative of `jacobiPoly ℝ α β n` at any non-root `x : ℝ` for `-1 < α`,
`-1 < β`. -/
theorem derivative_eval_div_eval_jacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    {x : ℝ} (hx : (jacobiPoly ℝ α β n).eval x ≠ 0) :
    (jacobiPoly ℝ α β n).derivative.eval x / (jacobiPoly ℝ α β n).eval x =
      ∑ j : Fin n, 1 / (x - jacobiZero α β n j) := by
  have hne : ∀ j : Fin n, x - jacobiZero α β n j ≠ 0 := fun j hj ↦
    hx (by rw [sub_eq_zero.mp hj, eval_jacobiZero hα hβ n j])
  have hder : (jacobiPoly ℝ α β n).derivative.eval x =
      (jacobiPoly ℝ α β n).eval x * ∑ j : Fin n, 1 / (x - jacobiZero α β n j) := by
    conv_lhs => rw [jacobiPoly_eq_leadingCoeff_mul_prod hα hβ n]
    rw [derivative_C_mul, derivative_prod_finset, eval_mul, eval_C, eval_finsetSum,
      Finset.sum_congr rfl fun i (hi : i ∈ Finset.univ) ↦ ?_, ← Finset.mul_sum, ← mul_assoc,
      ← eval_jacobiPoly_eq_leadingCoeff_mul_prod hα hβ n x]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod,
      eval_sub, eval_X, eval_C,
      ← Finset.prod_erase_mul Finset.univ (fun j : Fin n ↦ x - jacobiZero α β n j) hi]
    field_simp [hne i]
  rw [hder, mul_div_cancel_left₀ _ hx]

private lemma exists_root_add_one_in_Ioo {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    ∃ c ∈ Set.Ioo (jacobiZero α β (n + 1) k.castSucc) (jacobiZero α β (n + 1) k.succ),
      (jacobiPoly ℝ (α + 1) (β + 1) n).eval c = 0 := by
  set P := jacobiPoly ℝ α β (n + 1)
  have hab : jacobiZero α β (n + 1) k.castSucc < jacobiZero α β (n + 1) k.succ :=
    strictMono_jacobiZero hα hβ (n + 1) k.castSucc_lt_succ
  have heq : P.eval (jacobiZero α β (n + 1) k.castSucc) =
      P.eval (jacobiZero α β (n + 1) k.succ) := by
    rw [eval_jacobiZero hα hβ, eval_jacobiZero hα hβ]
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab P.continuous.continuousOn heq
  rw [Polynomial.deriv, derivative_jacobiPoly_succ, eval_mul, eval_C] at hdc
  have hpos : 0 < ((n : ℝ) + α + β + 2) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨c, hc, (mul_eq_zero.mp hdc).resolve_left hpos.ne'⟩

private lemma jacobiZero_add_one_mem_Ioo_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero (α + 1) (β + 1) n k ∈
      Set.Ioo (jacobiZero α β (n + 1) k.castSucc) (jacobiZero α β (n + 1) k.succ) := by
  let r : Fin n → ℝ := fun j ↦ (exists_root_add_one_in_Ioo hα hβ n j).choose
  have hr_spec : ∀ j : Fin n,
      r j ∈ Set.Ioo (jacobiZero α β (n + 1) j.castSucc) (jacobiZero α β (n + 1) j.succ) ∧
        (jacobiPoly ℝ (α + 1) (β + 1) n).eval (r j) = 0 :=
    fun j ↦ (exists_root_add_one_in_Ioo hα hβ n j).choose_spec
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hr_mem : ∀ j : Fin n, r j ∈ (jacobiPoly ℝ (α + 1) (β + 1) n).roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα1 (β + 1) n),
      IsRoot.def]
    exact (hr_spec j).2
  have hr_mono : StrictMono r := fun i j hij ↦
    lt_trans (lt_of_lt_of_le (hr_spec i).1.2
      ((strictMono_jacobiZero hα hβ (n + 1)).monotone (Fin.succ_le_castSucc_iff.mpr hij)))
      (hr_spec j).1.1
  have hcard := card_roots_toFinset_jacobiPoly hα1 hβ1 n
  have huniq := congrFun (Finset.orderEmbOfFin_unique hcard hr_mem hr_mono) k
  have hzk : jacobiZero (α + 1) (β + 1) n k = r k := by
    simpa [jacobiZero_def, hcard] using huniq.symm
  rw [hzk]; exact (hr_spec k).1

/-- Lower Rolle interlacing bound between zeros of `jacobiPoly ℝ α β (n + 1)` and zeros of
`jacobiPoly ℝ (α + 1) (β + 1) n`. -/
theorem jacobiZero_succ_castSucc_lt_jacobiZero_add_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    jacobiZero α β (n + 1) k.castSucc < jacobiZero (α + 1) (β + 1) n k :=
  (jacobiZero_add_one_mem_Ioo_succ hα hβ n k).1

/-- Upper Rolle interlacing bound between zeros of `jacobiPoly ℝ (α + 1) (β + 1) n` and zeros of
`jacobiPoly ℝ α β (n + 1)`. -/
theorem jacobiZero_add_one_lt_jacobiZero_succ_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin n) :
    jacobiZero (α + 1) (β + 1) n k < jacobiZero α β (n + 1) k.succ :=
  (jacobiZero_add_one_mem_Ioo_succ hα hβ n k).2

end RaisingAndFactorization

section SzegoMonotonicity

/-- Auxiliary partial-fraction rational function associated with the Jacobi raising operator:
`jacobiAuxFun α β n x = (∑ j : Fin n, 1 / (x - jacobiZero (α + 1) (β + 1) n j))`
`+ (β + 1) / (1 + x) - (α + 1) / (1 - x)`. -/
def jacobiAuxFun (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j : Fin n, 1 / (x - jacobiZero (α + 1) (β + 1) n j)) + (β + 1) / (1 + x) - (α + 1) / (1 - x)

/-- Definitional expansion of `jacobiAuxFun`. -/
theorem jacobiAuxFun_def (α β : ℝ) (n : ℕ) (x : ℝ) :
    jacobiAuxFun α β n x =
      (∑ j : Fin n, 1 / (x - jacobiZero (α + 1) (β + 1) n j)) +
        (β + 1) / (1 + x) - (α + 1) / (1 - x) :=
  (rfl)

/-- Degree-zero boundary formula for `jacobiAuxFun`. -/
@[simp, grind =]
theorem jacobiAuxFun_zero (α β x : ℝ) :
    jacobiAuxFun α β 0 x = (β + 1) / (1 + x) - (α + 1) / (1 - x) := by
  simp [jacobiAuxFun_def]

/-- Exact quotient representation of `jacobiAuxFun α β n x` on `(-1, 1)` off the zeros of
`jacobiPoly ℝ (α + 1) (β + 1) n`. -/
theorem jacobiAuxFun_eq_neg_div {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hQ : (jacobiPoly ℝ (α + 1) (β + 1) n).eval x ≠ 0) :
    jacobiAuxFun α β n x =
      -2 * ((n : ℝ) + 1) * (jacobiPoly ℝ α β (n + 1)).eval x /
        ((1 - x ^ 2) * (jacobiPoly ℝ (α + 1) (β + 1) n).eval x) := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
  have h1px : 1 + x ≠ 0 := by linarith [hx.1]
  have h1x2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  have hraise := congrArg (eval x) (jacobiPoly_raising ℝ α β n)
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one] at hraise
  rw [jacobiAuxFun_def, ← derivative_eval_div_eval_jacobiPoly hα1 hβ1 n hQ, h1x2]
  field_simp [h1mx, h1px, hQ]; linear_combination hraise

private lemma jacobiZero_succ_lt_or_gt_add_one {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin (n + 1)) (j : Fin n) :
    (j.val < k.val → jacobiZero (α + 1) (β + 1) n j < jacobiZero α β (n + 1) k) ∧
      (k.val ≤ j.val → jacobiZero α β (n + 1) k < jacobiZero (α + 1) (β + 1) n j) :=
  ⟨fun hjk ↦ lt_of_lt_of_le (jacobiZero_add_one_lt_jacobiZero_succ_succ hα hβ n j)
      ((strictMono_jacobiZero hα hβ (n + 1)).monotone (show j.succ ≤ k from Nat.succ_le_of_lt hjk)),
    fun hkj ↦ lt_of_le_of_lt
      ((strictMono_jacobiZero hα hβ (n + 1)).monotone (show k ≤ j.castSucc from hkj))
      (jacobiZero_succ_castSucc_lt_jacobiZero_add_one hα hβ n j)⟩

/-- Every zero `jacobiZero α β (n + 1) k` is a root of `jacobiAuxFun α β n` for `-1 < α`,
`-1 < β`. -/
@[simp, grind =]
theorem jacobiAuxFun_jacobiZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin (n + 1)) :
    jacobiAuxFun α β n (jacobiZero α β (n + 1) k) = 0 := by
  have hα1 : -1 < α + 1 := by linarith
  have hβ1 : -1 < β + 1 := by linarith
  have hQ : (jacobiPoly ℝ (α + 1) (β + 1) n).eval (jacobiZero α β (n + 1) k) ≠ 0 := by
    rw [eval_jacobiPoly_eq_leadingCoeff_mul_prod hα1 hβ1 n]
    refine mul_ne_zero (leadingCoeff_jacobiPoly_pos hα1 hβ1 n).ne'
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr ?_)
    have hord := jacobiZero_succ_lt_or_gt_add_one hα hβ n k j
    exact (lt_or_ge j.val k.val).elim (fun h ↦ (hord.1 h).ne') (fun h ↦ (hord.2 h).ne)
  rw [jacobiAuxFun_eq_neg_div hα hβ n (jacobiZero_mem_Ioo hα hβ (n + 1) k) hQ,
    eval_jacobiZero hα hβ (n + 1) k, mul_zero, zero_div]

private lemma jacobiAuxFun_strictAnti_between_poles {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {u v : ℝ} (huv : u < v) (hu : -1 < u) (hv : v < 1)
    (hpole : ∀ j : Fin n,
      0 < (u - jacobiZero (α + 1) (β + 1) n j) * (v - jacobiZero (α + 1) (β + 1) n j)) :
    jacobiAuxFun α β n v < jacobiAuxFun α β n u := by
  rw [jacobiAuxFun_def, jacobiAuxFun_def]
  have hsum : ∑ j : Fin n, 1 / (v - jacobiZero (α + 1) (β + 1) n j) ≤
      ∑ j : Fin n, 1 / (u - jacobiZero (α + 1) (β + 1) n j) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set y := jacobiZero (α + 1) (β + 1) n j
    have hprod : 0 < (u - y) * (v - y) := hpole j
    have hdiff : 1 / (v - y) - 1 / (u - y) = (u - v) / ((u - y) * (v - y)) := by
      field_simp [left_ne_zero_of_mul hprod.ne', right_ne_zero_of_mul hprod.ne']; ring
    linarith [show 1 / (v - y) - 1 / (u - y) < 0 from
      hdiff ▸ div_neg_of_neg_of_pos (sub_neg.mpr huv) hprod]
  linarith [div_lt_div_of_pos_left (show 0 < β + 1 by linarith) (by linarith : 0 < 1 + u)
      (by linarith : 1 + u < 1 + v),
    div_lt_div_of_pos_left (show 0 < α + 1 by linarith) (by linarith : 0 < 1 - v)
      (by linarith : 1 - v < 1 - u)]

/-- **Szegő's Monotonicity Theorem (Right Parameter `β`)**: for `-1 < α`, every zero
`jacobiZero α β n k` of `jacobiPoly ℝ α β n` is strictly increasing with respect to `β > -1`. -/
theorem strictMonoOn_jacobiZero_right {α : ℝ} (hα : -1 < α) (n : ℕ) (k : Fin n) :
    StrictMonoOn (fun β ↦ jacobiZero α β n k) (Set.Ioi (-1)) := by
  induction n generalizing α with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    intro β₁ hβ₁ β₂ hβ₂ hβ
    rw [Set.mem_Ioi] at hβ₁ hβ₂
    have hy_le : ∀ j : Fin m,
        jacobiZero (α + 1) (β₁ + 1) m j ≤ jacobiZero (α + 1) (β₂ + 1) m j := fun j ↦
      (ih (by linarith) j (show -1 < β₁ + 1 by linarith) (show -1 < β₂ + 1 by linarith)
        (by linarith)).le
    set x₁ := jacobiZero α β₁ (m + 1) k
    set x₂ := jacobiZero α β₂ (m + 1) k
    by_contra hge; push Not at hge; change x₂ ≤ x₁ at hge
    have hx₁_Ioo := jacobiZero_mem_Ioo hα hβ₁ (m + 1) k
    have hx₂_Ioo := jacobiZero_mem_Ioo hα hβ₂ (m + 1) k
    have hc1 : jacobiAuxFun α β₁ m x₁ = 0 := jacobiAuxFun_jacobiZero hα hβ₁ m k
    have hc2 : jacobiAuxFun α β₂ m x₂ = 0 := jacobiAuxFun_jacobiZero hα hβ₂ m k
    have hcmp : jacobiAuxFun α β₁ m x₂ < jacobiAuxFun α β₂ m x₂ := by
      rw [jacobiAuxFun_def, jacobiAuxFun_def]
      have hsum : ∑ j : Fin m, 1 / (x₂ - jacobiZero (α + 1) (β₁ + 1) m j) ≤
          ∑ j : Fin m, 1 / (x₂ - jacobiZero (α + 1) (β₂ + 1) m j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        set y₁ := jacobiZero (α + 1) (β₁ + 1) m j
        set y₂ := jacobiZero (α + 1) (β₂ + 1) m j
        have hprod : 0 < (x₂ - y₁) * (x₂ - y₂) := by
          rcases lt_or_ge j.val k.val with hlt | hge'
          · exact mul_pos (by linarith [hy_le j,
              (jacobiZero_succ_lt_or_gt_add_one hα hβ₂ m k j).1 hlt])
              (by linarith [(jacobiZero_succ_lt_or_gt_add_one hα hβ₂ m k j).1 hlt])
          · exact mul_pos_of_neg_of_neg
              (by linarith [(jacobiZero_succ_lt_or_gt_add_one hα hβ₁ m k j).2 hge'])
              (by linarith [hy_le j, (jacobiZero_succ_lt_or_gt_add_one hα hβ₁ m k j).2 hge'])
        have hdiff : 1 / (x₂ - y₂) - 1 / (x₂ - y₁) = (y₂ - y₁) / ((x₂ - y₁) * (x₂ - y₂)) := by
          field_simp [left_ne_zero_of_mul hprod.ne', right_ne_zero_of_mul hprod.ne']; ring
        linarith [show 0 ≤ 1 / (x₂ - y₂) - 1 / (x₂ - y₁) from
          hdiff ▸ div_nonneg (sub_nonneg.mpr (hy_le j)) hprod.le]
      linarith [div_lt_div_of_pos_right (show β₁ + 1 < β₂ + 1 by linarith)
        (show 0 < 1 + x₂ by linarith [hx₂_Ioo.1])]
    rw [hc2] at hcmp
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq, hc1] at hcmp; exact lt_irrefl 0 hcmp
    · have hanti : jacobiAuxFun α β₁ m x₁ < jacobiAuxFun α β₁ m x₂ := by
        refine jacobiAuxFun_strictAnti_between_poles hα hβ₁ m hlt hx₂_Ioo.1 hx₁_Ioo.2 fun j ↦ ?_
        rcases lt_or_ge j.val k.val with hjk | hkj
        · have hy := (jacobiZero_succ_lt_or_gt_add_one hα hβ₂ m k j).1 hjk
          exact mul_pos (by linarith [hy_le j]) (by linarith [hy_le j])
        · have hy := (jacobiZero_succ_lt_or_gt_add_one hα hβ₁ m k j).2 hkj
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      rw [hc1] at hanti; linarith

/-- **Szegő's Monotonicity Theorem (Left Parameter `α`)**: for `-1 < β`, every zero
`jacobiZero α β n k` of `jacobiPoly ℝ α β n` is strictly decreasing with respect to `α > -1`. -/
theorem strictAntiOn_jacobiZero_left {β : ℝ} (hβ : -1 < β) (n : ℕ) (k : Fin n) :
    StrictAntiOn (fun α ↦ jacobiZero α β n k) (Set.Ioi (-1)) := fun _ hα₁ _ hα₂ hα ↦ by
  dsimp only
  rw [jacobiZero_eq_neg_jacobiZero_rev hα₁ hβ n k, jacobiZero_eq_neg_jacobiZero_rev hα₂ hβ n k]
  exact neg_lt_neg (strictMonoOn_jacobiZero_right hβ n k.rev hα₁ hα₂ hα)

/-- For `-1 < α` and `0 < n`, `jacobiSmallestZero α β n` is strictly increasing in `β > -1`. -/
theorem strictMonoOn_jacobiSmallestZero_right {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun β ↦ jacobiSmallestZero α β n) (Set.Ioi (-1)) := fun _ hβ₁ _ hβ₂ hβ ↦ by
  simp only [jacobiSmallestZero_def, hn, ↓reduceDIte]
  exact strictMonoOn_jacobiZero_right hα n ⟨0, hn⟩ hβ₁ hβ₂ hβ

/-- For `-1 < β` and `0 < n`, `jacobiSmallestZero α β n` is strictly decreasing in `α > -1`. -/
theorem strictAntiOn_jacobiSmallestZero_left {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (fun α ↦ jacobiSmallestZero α β n) (Set.Ioi (-1)) := fun _ hα₁ _ hα₂ hα ↦ by
  simp only [jacobiSmallestZero_def, hn, ↓reduceDIte]
  exact strictAntiOn_jacobiZero_left hβ n ⟨0, hn⟩ hα₁ hα₂ hα

/-- For `-1 < α` and `0 < n`, `jacobiLargestZero α β n` is strictly increasing in `β > -1`. -/
theorem strictMonoOn_jacobiLargestZero_right {α : ℝ} (hα : -1 < α) {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (fun β ↦ jacobiLargestZero α β n) (Set.Ioi (-1)) := fun _ hβ₁ _ hβ₂ hβ ↦ by
  simp only [jacobiLargestZero_def, hn, ↓reduceDIte]
  exact strictMonoOn_jacobiZero_right hα n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ hβ₁ hβ₂ hβ

/-- For `-1 < β` and `0 < n`, `jacobiLargestZero α β n` is strictly decreasing in `α > -1`. -/
theorem strictAntiOn_jacobiLargestZero_left {β : ℝ} (hβ : -1 < β) {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (fun α ↦ jacobiLargestZero α β n) (Set.Ioi (-1)) := fun _ hα₁ _ hα₂ hα ↦ by
  simp only [jacobiLargestZero_def, hn, ↓reduceDIte]
  exact strictAntiOn_jacobiZero_left hβ n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ hα₁ hα₂ hα

end SzegoMonotonicity

section DriverJordaanMbuyiInterlacing

private lemma exists_root_in_Ioo_of_opposite_sign {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hmul : P.eval a * P.eval b < 0) : ∃ r ∈ Set.Ioo a b, P.eval r = 0 := by
  by_cases ha : P.eval a < 0
  · obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo hab.le P.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (P.eval a) (P.eval b) from ⟨ha, by nlinarith⟩)
    exact ⟨r, hr, hre⟩
  · have ha' : 0 < P.eval a := lt_of_le_of_ne (not_lt.mp ha)
      fun h0 ↦ (by rw [← h0, zero_mul] at hmul; exact lt_irrefl 0 hmul)
    obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' hab.le P.continuous.continuousOn
      (show (0 : ℝ) ∈ Set.Ioo (P.eval b) (P.eval a) from ⟨by nlinarith, ha'⟩)
    exact ⟨r, hr, hre⟩

private lemma jacobiZero_mem_Ioo_of_alternating_signs {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m : ℕ} {p : Fin (m + 1) → ℝ} (hp : StrictMono p)
    (hsign : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.val) * (jacobiPoly ℝ α β m).eval (p j))
    (k : Fin m) :
    jacobiZero α β m k ∈ Set.Ioo (p k.castSucc) (p k.succ) := by
  set P := jacobiPoly ℝ α β m
  have hex : ∀ j : Fin m, ∃ r ∈ Set.Ioo (p j.castSucc) (p j.succ), P.eval r = 0 := fun j ↦ by
    have h1 := hsign j.castSucc
    have h2 := hsign j.succ
    rw [Fin.val_castSucc, show m - j.val = (m - (j.val + 1)) + 1 by omega, pow_succ] at h1
    rw [Fin.val_succ] at h2
    have hprod := mul_pos h1 h2
    have hsq : (-1 : ℝ) ^ (m - (j.val + 1)) * (-1 : ℝ) ^ (m - (j.val + 1)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    exact exists_root_in_Ioo_of_opposite_sign (hp j.castSucc_lt_succ) (by nlinarith [hprod, hsq])
  let r : Fin m → ℝ := fun j ↦ (hex j).choose
  have hr_spec : ∀ j : Fin m, r j ∈ Set.Ioo (p j.castSucc) (p j.succ) ∧ P.eval (r j) = 0 :=
    fun j ↦ (hex j).choose_spec
  have hr_mem : ∀ j : Fin m, r j ∈ P.roots.toFinset := fun j ↦ by
    rw [Multiset.mem_toFinset, mem_roots (jacobiPoly_ne_zero_of_gt_neg_one hα β m), IsRoot.def]
    exact (hr_spec j).2
  have hr_mono : StrictMono r := fun i j hij ↦
    lt_trans (lt_of_lt_of_le (hr_spec i).1.2
      (hp.monotone (Fin.succ_le_castSucc_iff.mpr hij))) (hr_spec j).1.1
  have hcard := card_roots_toFinset_jacobiPoly hα hβ m
  have huniq := congrFun (Finset.orderEmbOfFin_unique hcard hr_mem hr_mono) k
  have hzk : jacobiZero α β m k = r k := by simpa [jacobiZero_def, hcard] using huniq.symm
  rw [hzk]; exact (hr_spec k).1

private lemma sign_eval_jacobiPoly_of_cut {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {n c : ℕ}
    (hc : c ≤ n) {x : ℝ}
    (hlt : ∀ j : Fin n, j.val < c → jacobiZero α β n j < x)
    (hgt : ∀ j : Fin n, c ≤ j.val → x < jacobiZero α β n j) :
    0 < (-1 : ℝ) ^ (n - c) * (jacobiPoly ℝ α β n).eval x := by
  classical
  rw [eval_jacobiPoly_eq_leadingCoeff_mul_prod hα hβ n x, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ (n - c)), mul_assoc]
  refine mul_pos (leadingCoeff_jacobiPoly_pos hα hβ n) ?_
  let S_lt : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ j.val < c)
  let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ¬j.val < c)
  have hunion : (Finset.univ : Finset (Fin n)) = S_lt ∪ S_ge :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint S_lt S_ge := Finset.disjoint_filter_filter_not _ _ _
  have hcard_lt : S_lt.card = c := by
    have hbij : S_lt = Finset.univ.map ⟨fun i : Fin c ↦ ⟨i.val, lt_of_lt_of_le i.isLt hc⟩,
        fun i₁ i₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext j; simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : S_ge.card = n - c := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [← hunion, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum; omega
  rw [hunion, Finset.prod_union hdisj, ← mul_assoc, mul_comm ((-1 : ℝ) ^ (n - c)), mul_assoc]
  refine mul_pos (Finset.prod_pos fun j hj ↦ sub_pos.mpr (hlt j (Finset.mem_filter.mp hj).2)) ?_
  rw [← hcard_ge, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_pos fun j hj ↦ by linarith [hgt j (not_lt.mp (Finset.mem_filter.mp hj).2)]

private def extend_endpoints {m : ℕ} (f : Fin m → ℝ) : Fin (m + 2) → ℝ := fun j ↦
  if j.val = 0 then -1 else if hm : j.val - 1 < m then f ⟨j.val - 1, hm⟩ else 1

private lemma jacobiZero_interlaces_of_sign {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {m : ℕ}
    {w : Fin m → ℝ} (hw_mono : StrictMono w) (hw_Ioo : ∀ r : Fin m, w r ∈ Set.Ioo (-1 : ℝ) 1)
    (hsign_w : ∀ r : Fin m, 0 < (-1 : ℝ) ^ (m - r.val) * (jacobiPoly ℝ α β (m + 1)).eval (w r))
    (k : Fin m) :
    jacobiZero α β (m + 1) k.castSucc < w k ∧ w k < jacobiZero α β (m + 1) k.succ := by
  let p : Fin (m + 2) → ℝ := extend_endpoints w
  have hp_mono : StrictMono p := fun i j hij ↦ by
    change i.val < j.val at hij; dsimp only [p, extend_endpoints]
    split_ifs with hi0 hj0 hjm him hj0' hjm' hjm''
    · omega
    · exact (hw_Ioo ⟨j.val - 1, hjm⟩).1
    · norm_num
    · omega
    · exact hw_mono (by change i.val - 1 < j.val - 1; omega)
    · exact (hw_Ioo ⟨i.val - 1, him⟩).2
    all_goals omega
  have hsign_p : ∀ j : Fin (m + 2),
      0 < (-1 : ℝ) ^ (m + 1 - j.val) * (jacobiPoly ℝ α β (m + 1)).eval (p j) := fun j ↦ by
    dsimp only [p, extend_endpoints]; split_ifs with hj0 hjm
    · rw [hj0, Nat.sub_zero]; exact eval_neg_one_jacobiPoly_sign α hβ (m + 1)
    · rw [show m + 1 - j.val = m - (⟨j.val - 1, hjm⟩ : Fin m).val by dsimp; omega]
      exact hsign_w ⟨j.val - 1, hjm⟩
    · rw [show j.val = m + 1 by omega, Nat.sub_self, pow_zero, one_mul]
      exact eval_one_jacobiPoly_pos hα β (m + 1)
  have hlo := (jacobiZero_mem_Ioo_of_alternating_signs hα hβ hp_mono hsign_p k.castSucc).2
  have hhi := (jacobiZero_mem_Ioo_of_alternating_signs hα hβ hp_mono hsign_p k.succ).1
  have hp_succ : p k.castSucc.succ = w k := by
    dsimp only [p, extend_endpoints]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel, Fin.eta]
    rw [ite_eq_right (Nat.succ_ne_zero k.val), dite_eq_left k.isLt]
  have hp_cast : p k.succ.castSucc = w k := by
    rw [show k.succ.castSucc = k.castSucc.succ by ext; simp, hp_succ]
  rw [hp_succ] at hlo; rw [hp_cast] at hhi; exact ⟨hlo, hhi⟩

private lemma jacobiZero_consec_interlacing {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∀ (n : ℕ) (k : Fin n),
      jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k ∧
        jacobiZero α β n k < jacobiZero α β (n + 1) k.succ
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    have ih := jacobiZero_consec_interlacing hα hβ n
    refine jacobiZero_interlaces_of_sign hα hβ (strictMono_jacobiZero hα hβ (n + 1))
      (jacobiZero_mem_Ioo hα hβ (n + 1)) (fun r ↦ ?_) k
    have hPn : 0 < (-1 : ℝ) ^ (n - r.val) * (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) r) :=
      sign_eval_jacobiPoly_of_cut hα hβ (Nat.le_of_lt_succ r.isLt)
        (fun j hj ↦ lt_of_lt_of_le (ih j).2
          ((strictMono_jacobiZero hα hβ (n + 1)).monotone (Nat.succ_le_of_lt hj)))
        (fun j hj ↦ lt_of_le_of_lt
          ((strictMono_jacobiZero hα hβ (n + 1)).monotone (show r ≤ j.castSucc from hj)) (ih j).1)
    have hrec := congrArg (eval (jacobiZero α β (n + 1) r)) (jacobiPoly_three_term_cleared ℝ α β n)
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X,
      eval_jacobiZero hα hβ (n + 1) r, mul_zero, zero_sub] at hrec
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hcL : 0 < 2 * ((n : ℝ) + 2) * ((n : ℝ) + α + β + 2) * (2 * (n : ℝ) + α + β + 2) :=
      mul_pos (mul_pos (by linarith [hn0]) (by linarith [hn0])) (by linarith [hn0])
    have hcR : 0 < 2 * ((n : ℝ) + 1 + α) * ((n : ℝ) + 1 + β) * (2 * (n : ℝ) + α + β + 4) :=
      mul_pos (mul_pos (by linarith [hn0]) (by linarith [hn0])) (by linarith [hn0])
    have hpow : (-1 : ℝ) ^ (n + 1 - r.val) = -((-1 : ℝ) ^ (n - r.val)) := by
      rw [show n + 1 - r.val = (n - r.val) + 1 by omega, pow_succ, mul_neg_one]
    have hscaled : 2 * ((n : ℝ) + 2) * ((n : ℝ) + α + β + 2) * (2 * (n : ℝ) + α + β + 2) *
        ((-1 : ℝ) ^ (n + 1 - r.val) * (jacobiPoly ℝ α β (n + 2)).eval (jacobiZero α β (n + 1) r)) =
        2 * ((n : ℝ) + 1 + α) * ((n : ℝ) + 1 + β) * (2 * (n : ℝ) + α + β + 4) *
        ((-1 : ℝ) ^ (n - r.val) * (jacobiPoly ℝ α β n).eval (jacobiZero α β (n + 1) r)) := by
      rw [hpow]; linear_combination (-1 : ℝ) ^ (n - r.val) * (-hrec)
    exact pos_of_mul_pos_right (by rw [hscaled]; exact mul_pos hcR hPn) hcL.le

/-- Lower consecutive-degree zero interlacing for classical Jacobi polynomials:
`jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_succ_castSucc_lt {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero α β (n + 1) k.castSucc < jacobiZero α β n k :=
  (jacobiZero_consec_interlacing hα hβ n k).1

/-- Upper consecutive-degree zero interlacing for classical Jacobi polynomials:
`jacobiZero α β n k < jacobiZero α β (n + 1) k.succ` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_lt_jacobiZero_succ_succ {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin n) :
    jacobiZero α β n k < jacobiZero α β (n + 1) k.succ :=
  (jacobiZero_consec_interlacing hα hβ n k).2

/-- Exact `β → β + 2` evaluation relation at any zero `w` of `jacobiPoly ℝ α (β + 2) (n + 1)`
for `-1 < α`, `-1 < β`. -/
theorem eval_jacobiPoly_add_two_eq_mul_of_eval_eq_zero {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) {w : ℝ}
    (hw : (jacobiPoly ℝ α (β + 2) (n + 1)).eval w = 0) :
    (jacobiPoly ℝ α β (n + 2)).eval w =
      ((β + 1) * ((n + 2 : ℝ) + α + β + 2)) /
        (((n + 2 : ℝ) + β + 1) * (2 * (n + 2 : ℝ) + α + β + 2)) *
        (jacobiPoly ℝ α (β + 2) (n + 2)).eval w := by
  have e1 := congrArg (eval w) (jacobiPoly_param_shift_beta_cleared ℝ α (β + 1) (n + 1))
  have e2 := congrArg (eval w) (jacobiPoly_param_shift_beta_cleared ℝ α (β + 2) (n + 1))
  have e3 := congrArg (eval w) (jacobiPoly_param_shift_beta_cleared ℝ α (β + 2) n)
  have e4 := congrArg (eval w) (jacobiPoly_three_term_cleared ℝ α (β + 2) n)
  rw [add_sub_cancel_right] at e1
  rw [show β + 2 - 1 = β + 1 by ring] at e2 e3
  simp only [eval_mul, eval_add, eval_sub, eval_C, eval_X, hw, mul_zero, add_zero,
    zero_add, zero_sub] at e1 e2 e3 e4
  push_cast at e1 e2 e3 e4
  set u₀ := (jacobiPoly ℝ α β (n + 2)).eval w
  set u₁ := (jacobiPoly ℝ α (β + 1) (n + 2)).eval w
  set v₁ := (jacobiPoly ℝ α (β + 1) (n + 1)).eval w
  set u₂ := (jacobiPoly ℝ α (β + 2) (n + 2)).eval w
  set z₂ := (jacobiPoly ℝ α (β + 2) n).eval w
  set d4 : ℝ := 2 * (n : ℝ) + α + β + 4; set d5 : ℝ := 2 * (n : ℝ) + α + β + 5
  set d6 : ℝ := 2 * (n : ℝ) + α + β + 6; set b3 : ℝ := (n : ℝ) + β + 3
  set s3 : ℝ := (n : ℝ) + α + β + 3; set s4 : ℝ := (n : ℝ) + α + β + 4
  set a1 : ℝ := (n : ℝ) + α + 1; set a2 : ℝ := (n : ℝ) + α + 2
  have he1 : d5 * u₀ - s3 * u₁ - a2 * v₁ = 0 := by dsimp only [d5, s3, a2]; linear_combination e1
  have he2 : d6 * u₁ - s4 * u₂ = 0 := by dsimp only [d6, s4]; linear_combination e2
  have he3 : d4 * v₁ - a1 * z₂ = 0 := by dsimp only [d4, a1]; linear_combination e3
  have he4 : 2 * ((n : ℝ) + 2) * s4 * d4 * u₂ + 2 * a1 * b3 * d6 * z₂ = 0 := by
    dsimp only [s4, d4, a1, b3, d6]; linear_combination e4
  have hfac : a2 * ((n : ℝ) + 2) - b3 * s3 = -(β + 1) * d5 := by
    dsimp only [a2, b3, s3, d5]; ring
  have hcomb : 2 * d4 * d5 * (b3 * d6 * u₀ - (β + 1) * s4 * u₂) = 0 := by
    linear_combination
      2 * d4 * b3 * d6 * he1 + 2 * d4 * b3 * s3 * he2 + 2 * a2 * b3 * d6 * he3 + a2 * he4 -
        2 * d4 * s4 * u₂ * hfac
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2d45 : 2 * d4 * d5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by dsimp only [d4]; linarith [hn0]))
      (by dsimp only [d5]; linarith [hn0])
  have hrel : b3 * d6 * u₀ - (β + 1) * s4 * u₂ = 0 := (mul_eq_zero.mp hcomb).resolve_left h2d45
  field_simp [(by linarith [hn0] : (n + 2 : ℝ) + β + 1 ≠ 0),
    (by linarith [hn0] : 2 * (n + 2 : ℝ) + α + β + 2 ≠ 0)]
  dsimp only [b3, d6, s4] at hrel; linarith

/-- Exact `β → β + 2` evaluation relation specialized to `w = jacobiZero α (β + 2) (n + 1) k`
for `-1 < α`, `-1 < β`. -/
theorem eval_jacobiPoly_at_jacobiZero_add_two {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) (k : Fin (n + 1)) :
    (jacobiPoly ℝ α β (n + 2)).eval (jacobiZero α (β + 2) (n + 1) k) =
      ((β + 1) * ((n + 2 : ℝ) + α + β + 2)) /
        (((n + 2 : ℝ) + β + 1) * (2 * (n + 2 : ℝ) + α + β + 2)) *
        (jacobiPoly ℝ α (β + 2) (n + 2)).eval (jacobiZero α (β + 2) (n + 1) k) :=
  eval_jacobiPoly_add_two_eq_mul_of_eval_eq_zero hα hβ n
    (eval_jacobiZero hα (by linarith) (n + 1) k)

private lemma jacobiZero_step_two_interlacing {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (k : Fin (n + 1)) :
    jacobiZero α β (n + 2) k.castSucc < jacobiZero α (β + 2) (n + 1) k ∧
      jacobiZero α (β + 2) (n + 1) k < jacobiZero α β (n + 2) k.succ := by
  have hβ2 : -1 < β + 2 := by linarith
  refine jacobiZero_interlaces_of_sign hα hβ (strictMono_jacobiZero hα hβ2 (n + 1))
    (jacobiZero_mem_Ioo hα hβ2 (n + 1)) (fun r ↦ ?_) k
  have hshift : 0 < (-1 : ℝ) ^ (n + 2 - (r.val + 1)) *
      (jacobiPoly ℝ α (β + 2) (n + 2)).eval (jacobiZero α (β + 2) (n + 1) r) :=
    sign_eval_jacobiPoly_of_cut hα hβ2 (Nat.succ_le_of_lt (Nat.lt_succ_of_lt r.isLt))
      (fun j hj ↦ lt_of_le_of_lt
        ((strictMono_jacobiZero hα hβ2 (n + 2)).monotone
          (show j ≤ r.castSucc from Nat.le_of_lt_succ hj))
        (jacobiZero_succ_castSucc_lt hα hβ2 (n + 1) r))
      (fun j hj ↦ lt_of_lt_of_le (jacobiZero_lt_jacobiZero_succ_succ hα hβ2 (n + 1) r)
        ((strictMono_jacobiZero hα hβ2 (n + 2)).monotone (show r.succ ≤ j from hj)))
  rw [show n + 2 - (r.val + 1) = n + 1 - r.val by omega] at hshift
  rw [eval_jacobiPoly_at_jacobiZero_add_two hα hβ n r, ← mul_assoc,
    mul_comm ((-1 : ℝ) ^ (n + 1 - r.val)), mul_assoc]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact mul_pos (div_pos (mul_pos (by linarith) (by linarith [hn0]))
    (mul_pos (by linarith [hn0]) (by linarith [hn0]))) hshift

/-- Lower step-two `β`-shift interlacing bound:
`jacobiZero α β (n + 2) k.castSucc < jacobiZero α (β + 2) (n + 1) k` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_castSucc_lt_jacobiZero_add_two_pred {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (k : Fin (n + 1)) :
    jacobiZero α β (n + 2) k.castSucc < jacobiZero α (β + 2) (n + 1) k :=
  (jacobiZero_step_two_interlacing hα hβ n k).1

/-- Upper step-two `β`-shift interlacing bound:
`jacobiZero α (β + 2) (n + 1) k < jacobiZero α β (n + 2) k.succ` for `-1 < α`, `-1 < β`. -/
theorem jacobiZero_add_two_pred_lt_jacobiZero_succ {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n : ℕ) (k : Fin (n + 1)) :
    jacobiZero α (β + 2) (n + 1) k < jacobiZero α β (n + 2) k.succ :=
  (jacobiZero_step_two_interlacing hα hβ n k).2

/-- **Driver–Jordaan–Mbuyi Interlacing (Lower Right Shift)**: for `-1 < α`, `-1 < β`, and
`0 < t`, `jacobiZero α β n k < jacobiZero α (β + t) n k`. -/
theorem jacobiZero_lt_jacobiZero_add_right {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : 0 < t) (n : ℕ) (k : Fin n) :
    jacobiZero α β n k < jacobiZero α (β + t) n k :=
  strictMonoOn_jacobiZero_right hα n k hβ (show -1 < β + t by linarith) (by linarith)

/-- **Driver–Jordaan–Mbuyi Interlacing (Upper Right Shift for `t ∈ (0, 2]`)**: for `-1 < α`,
`-1 < β`, `t ∈ Set.Ioc 0 2`, and `k.val + 1 < n`,
`jacobiZero α (β + t) n k < jacobiZero α β n ⟨k.val + 1, hk⟩`. -/
theorem jacobiZero_add_right_lt_jacobiZero_succ {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioc (0 : ℝ) 2) {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    jacobiZero α (β + t) n k < jacobiZero α β n ⟨k.val + 1, hk⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let k' : Fin (m + 1) := ⟨k.val, by omega⟩
  change jacobiZero α (β + t) (m + 2) k'.castSucc < jacobiZero α β (m + 2) k'.succ
  have hle := (strictMonoOn_jacobiZero_right hα (m + 2) k'.castSucc).monotoneOn
    (show -1 < β + t by linarith [ht.1]) (show -1 < β + 2 by linarith) (by linarith [ht.2])
  exact lt_of_le_of_lt hle
    (lt_trans (jacobiZero_succ_castSucc_lt hα (by linarith) (m + 1) k')
      (jacobiZero_add_two_pred_lt_jacobiZero_succ hα hβ m k'))

/-- **Driver–Jordaan–Mbuyi Interlacing (Lower Left Shift)**: for `-1 < α`, `-1 < β`, and
`0 < t`, `jacobiZero (α + t) β n k < jacobiZero α β n k`. -/
theorem jacobiZero_add_left_lt_jacobiZero {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : 0 < t) (n : ℕ) (k : Fin n) :
    jacobiZero (α + t) β n k < jacobiZero α β n k :=
  strictAntiOn_jacobiZero_left hβ n k hα (show -1 < α + t by linarith) (by linarith)

/-- **Driver–Jordaan–Mbuyi Interlacing (Upper Left Shift for `t ∈ (0, 2]`)**: for `-1 < α`,
`-1 < β`, `t ∈ Set.Ioc 0 2`, and `k.val + 1 < n`,
`jacobiZero α β n k < jacobiZero (α + t) β n ⟨k.val + 1, hk⟩`. -/
theorem jacobiZero_lt_jacobiZero_add_left_succ {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioc (0 : ℝ) 2) {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    jacobiZero α β n k < jacobiZero (α + t) β n ⟨k.val + 1, hk⟩ := by
  let k₁ : Fin n := ⟨k.val + 1, hk⟩
  rw [jacobiZero_eq_neg_jacobiZero_rev hα hβ n k,
    jacobiZero_eq_neg_jacobiZero_rev (by linarith [ht.1]) hβ n k₁]
  have hk_rev : k₁.rev.val + 1 < n := by rw [Fin.val_rev]; dsimp only [k₁]; omega
  rw [show k.rev = ⟨k₁.rev.val + 1, hk_rev⟩ by ext; simp only [Fin.val_rev, k₁]; omega]
  exact neg_lt_neg (jacobiZero_add_right_lt_jacobiZero_succ hβ hα ht k₁.rev hk_rev)

/-- Specialized upper right-shift zero interlacing for `t ∈ Set.Ioo 0 2`. -/
theorem jacobiZero_add_right_lt_jacobiZero_succ_of_mem_Ioo {α β t : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (ht : t ∈ Set.Ioo (0 : ℝ) 2) {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    jacobiZero α (β + t) n k < jacobiZero α β n ⟨k.val + 1, hk⟩ :=
  jacobiZero_add_right_lt_jacobiZero_succ hα hβ (Set.Ioo_subset_Ioc_self ht) k hk

/-- Specialized upper left-shift zero interlacing for `t ∈ Set.Ioo 0 2`. -/
theorem jacobiZero_lt_jacobiZero_add_left_succ_of_mem_Ioo {α β t : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (ht : t ∈ Set.Ioo (0 : ℝ) 2) {n : ℕ} (k : Fin n) (hk : k.val + 1 < n) :
    jacobiZero α β n k < jacobiZero (α + t) β n ⟨k.val + 1, hk⟩ :=
  jacobiZero_lt_jacobiZero_add_left_succ hα hβ (Set.Ioo_subset_Ioc_self ht) k hk

/-- Complete Driver–Jordaan–Mbuyi zero interlacing between `jacobiPoly ℝ α β n` and
`jacobiPoly ℝ α (β + t) n` for `-1 < α`, `-1 < β`, and `t ∈ Set.Ioc 0 2`. -/
theorem jacobiZero_interlacing_add_right {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioc (0 : ℝ) 2) (n : ℕ) :
    (∀ k : Fin n, jacobiZero α β n k < jacobiZero α (β + t) n k) ∧
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        jacobiZero α (β + t) n k < jacobiZero α β n ⟨k.val + 1, hk⟩ :=
  ⟨jacobiZero_lt_jacobiZero_add_right hα hβ ht.1 n,
    fun k hk ↦ jacobiZero_add_right_lt_jacobiZero_succ hα hβ ht k hk⟩

/-- Complete Driver–Jordaan–Mbuyi zero interlacing between `jacobiPoly ℝ (α + t) β n` and
`jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`, and `t ∈ Set.Ioc 0 2`. -/
theorem jacobiZero_interlacing_add_left {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioc (0 : ℝ) 2) (n : ℕ) :
    (∀ k : Fin n, jacobiZero (α + t) β n k < jacobiZero α β n k) ∧
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        jacobiZero α β n k < jacobiZero (α + t) β n ⟨k.val + 1, hk⟩ :=
  ⟨jacobiZero_add_left_lt_jacobiZero hα hβ ht.1 n,
    fun k hk ↦ jacobiZero_lt_jacobiZero_add_left_succ hα hβ ht k hk⟩

/-- Complete Driver–Jordaan–Mbuyi zero interlacing between `jacobiPoly ℝ α β n` and
`jacobiPoly ℝ α (β + t) n` for `-1 < α`, `-1 < β`, and `t ∈ Set.Ioo 0 2`. -/
theorem jacobiZero_interlacing_add_right_of_mem_Ioo {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioo (0 : ℝ) 2) (n : ℕ) :
    (∀ k : Fin n, jacobiZero α β n k < jacobiZero α (β + t) n k) ∧
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        jacobiZero α (β + t) n k < jacobiZero α β n ⟨k.val + 1, hk⟩ :=
  jacobiZero_interlacing_add_right hα hβ (Set.Ioo_subset_Ioc_self ht) n

/-- Complete Driver–Jordaan–Mbuyi zero interlacing between `jacobiPoly ℝ (α + t) β n` and
`jacobiPoly ℝ α β n` for `-1 < α`, `-1 < β`, and `t ∈ Set.Ioo 0 2`. -/
theorem jacobiZero_interlacing_add_left_of_mem_Ioo {α β t : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ht : t ∈ Set.Ioo (0 : ℝ) 2) (n : ℕ) :
    (∀ k : Fin n, jacobiZero (α + t) β n k < jacobiZero α β n k) ∧
      ∀ (k : Fin n) (hk : k.val + 1 < n),
        jacobiZero α β n k < jacobiZero (α + t) β n ⟨k.val + 1, hk⟩ :=
  jacobiZero_interlacing_add_left hα hβ (Set.Ioo_subset_Ioc_self ht) n

end DriverJordaanMbuyiInterlacing

section BenchmarksAndSharpness

/-- Positive concrete witness of Driver–Jordaan–Mbuyi interlacing at `n = 2, α = 0, β = 0, t = 1`:
`jacobiZero 0 0 2 0 < jacobiZero 0 1 2 0 < jacobiZero 0 0 2 1 < jacobiZero 0 1 2 1`. -/
theorem jacobiZero_interlacing_witness_two :
    jacobiZero 0 0 2 ⟨0, by omega⟩ < jacobiZero 0 1 2 ⟨0, by omega⟩ ∧
      jacobiZero 0 1 2 ⟨0, by omega⟩ < jacobiZero 0 0 2 ⟨1, by omega⟩ ∧
      jacobiZero 0 0 2 ⟨1, by omega⟩ < jacobiZero 0 1 2 ⟨1, by omega⟩ := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  have ht : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h1 := jacobiZero_lt_jacobiZero_add_right h0 h0 ht.1 2 ⟨0, by omega⟩
  have h2 := jacobiZero_add_right_lt_jacobiZero_succ h0 h0 ht ⟨0, by omega⟩
    (show (0 : ℕ) + 1 < 2 by omega)
  have h3 := jacobiZero_lt_jacobiZero_add_right h0 h0 ht.1 2 ⟨1, by omega⟩
  rw [zero_add] at h1 h2 h3; exact ⟨h1, h2, h3⟩

private lemma eval_jacobiPoly_zero_nat_two (m : ℕ) (x : ℝ) :
    (jacobiPoly ℝ 0 (m : ℝ) 2).eval x =
      (((m + 2).choose 2 : ℕ) : ℝ) * ((2 : ℝ)⁻¹ * (x - 1)) ^ 2 +
        2 * ((m + 2 : ℕ) : ℝ) * (((2 : ℝ)⁻¹ * (x - 1)) * ((2 : ℝ)⁻¹ * (x + 1))) +
        ((2 : ℝ)⁻¹ * (x + 1)) ^ 2 := by
  rw [jacobiPoly_def, eval_finsetSum, sum_range_succ, sum_range_succ, range_one, sum_singleton]
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_C, eval_X, eval_one,
    Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 by rfl, pow_zero, pow_one, mul_one]
  rw [show (0 : ℝ) + ((2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    show (m : ℝ) + ((2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) by push_cast; ring,
    Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast, Ring.choose_natCast,
    Ring.choose_natCast, Ring.choose_natCast]
  norm_num; ring

/-- Sharpness counterexample for the upper shift bound `t ≤ 2`: at `n = 2, α = 0, β = 0`, and
`t = 20 > 2`, the largest zero of `jacobiPoly ℝ 0 0 2` (`< 3 / 5`) is strictly smaller than the
smallest zero of `jacobiPoly ℝ 0 20 2` (`> 3 / 5`), so zero interlacing fails. -/
theorem jacobiZero_not_interlacing_of_gt_two :
    jacobiZero 0 0 2 ⟨1, by omega⟩ < jacobiZero 0 20 2 ⟨0, by omega⟩ := by
  have h0 : (-1 : ℝ) < 0 := by norm_num
  have h20 : (-1 : ℝ) < 20 := by norm_num
  let p : Fin 3 → ℝ := ![-3 / 5, 0, 3 / 5]
  have hp_mono : StrictMono p := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢; all_goals norm_num
  have hsign_p : ∀ j : Fin 3, 0 < (-1 : ℝ) ^ (2 - j.val) * (jacobiPoly ℝ 0 0 2).eval (p j) :=
    fun j ↦ by
      have hev := eval_jacobiPoly_zero_nat_two 0 (p j)
      have hc2 : (Nat.choose 2 2 : ℝ) = 1 := by exact_mod_cast (by decide : Nat.choose 2 2 = 1)
      rw [Nat.cast_zero] at hev; rw [hev, hc2]; fin_cases j <;> simp [p] <;> norm_num
  have hleg : jacobiZero 0 0 2 ⟨1, by omega⟩ < 3 / 5 := by
    simpa [p] using (jacobiZero_mem_Ioo_of_alternating_signs h0 h0 hp_mono hsign_p ⟨1, by omega⟩).2
  let q : Fin 3 → ℝ := ![3 / 5, 9 / 10, 1]
  have hq_mono : StrictMono q := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [q] at hij ⊢; all_goals norm_num
  have hsign_q : ∀ j : Fin 3, 0 < (-1 : ℝ) ^ (2 - j.val) * (jacobiPoly ℝ 0 20 2).eval (q j) :=
    fun j ↦ by
      have hev := eval_jacobiPoly_zero_nat_two 20 (q j)
      have hc22 : (Nat.choose 22 2 : ℝ) = 231 := by
        exact_mod_cast (by decide : Nat.choose 22 2 = 231)
      norm_num at hev; rw [hev, hc22]; fin_cases j <;> simp [q] <;> norm_num
  have h20_gt : (3 / 5 : ℝ) < jacobiZero 0 20 2 ⟨0, by omega⟩ := by
    simpa [q] using (jacobiZero_mem_Ioo_of_alternating_signs h0 h20 hq_mono hsign_q ⟨0, by omega⟩).1
  linarith

/-- Sharpness counterexample for the parameter-domain hypothesis `-1 < β` in Szegő's
monotonicity theorem: for `α = 0` and `-5 / 2 < -3 / 2 < -1`,
`jacobiZero 0 (-3 / 2) 1 0 = -3 < 5 = jacobiZero 0 (-5 / 2) 1 0`. -/
theorem jacobiZero_not_mono_below_neg_one :
    jacobiZero 0 (-3 / 2) 1 ⟨0, Nat.zero_lt_one⟩ <
      jacobiZero 0 (-5 / 2) 1 ⟨0, Nat.zero_lt_one⟩ := by
  have hroot : ∀ (b c r : ℝ), c ≠ 0 → (0 + b + 2) / 2 = c → (0 - b) / 2 = -c * r →
      jacobiZero 0 b 1 ⟨0, Nat.zero_lt_one⟩ = r := fun b c r hc hc1 hc0 ↦ by
    have hp : jacobiPoly ℝ 0 b 1 = C c * (X - C r) := by
      rw [jacobiPoly_one, hc1, hc0]; ext d; rcases d with _ | _ | d <;> simp [coeff_X]
    have hr : (jacobiPoly ℝ 0 b 1).roots.toFinset = {r} := by
      rw [hp, roots_C_mul _ hc, roots_X_sub_C, Multiset.toFinset_singleton]
    have hcard : (jacobiPoly ℝ 0 b 1).roots.toFinset.card = 1 := by rw [hr]; simp
    have hmem : jacobiZero 0 b 1 ⟨0, Nat.zero_lt_one⟩ ∈ (jacobiPoly ℝ 0 b 1).roots.toFinset := by
      simp [jacobiZero_def, hcard, Finset.orderEmbOfFin_mem]
    rwa [hr, Finset.mem_singleton] at hmem
  rw [hroot (-3 / 2) (1 / 4) (-3) (by norm_num) (by norm_num) (by norm_num),
    hroot (-5 / 2) (-1 / 4) 5 (by norm_num) (by norm_num) (by norm_num)]; norm_num

end BenchmarksAndSharpness

end PaperLib.Polynomial

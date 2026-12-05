module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Algebra.Field.ZMod

/-!
# Pochhammer and Rescaled Jacobi Polynomials over Arbitrary Fields

Defines the Pochhammer-product Jacobi polynomial `Polynomial.jacobiPolyPochhammer K α β n` in
`K[X]` over an arbitrary field `K` (matching the classical normalization whenever `(2 : K) ≠ 0`
and `(n.factorial : K) ≠ 0`), establishes its low-degree formulas, evaluations at `1` and
`1 - 2 * x`, composition with `1 - C 2 * X`, degree bounds, functoriality, and equivalence with
`Polynomial.jacobiPoly` over characteristic-zero fields. Also defines the cleared-denominator
rescaled Jacobi polynomial `Polynomial.jacobiPolyScaled R a b c n` over any commutative ring `R`,
proves its rescaling identity with `jacobiPolyPochhammer` at parameters
`α = (a + 1) / c - 1` and `β = (b + 1) / c - 1`, and records concrete witnesses over `ZMod 5` and
`ℚ`.

## Main declarations

* `Polynomial.jacobiPolyPochhammer`, `Polynomial.jacobiPolyPochhammer_def`,
  `Polynomial.jacobiPolyPochhammer_zero`, `Polynomial.jacobiPolyPochhammer_one`,
  `Polynomial.factorial_mul_eval_one_jacobiPolyPochhammer`,
  `Polynomial.eval_one_jacobiPolyPochhammer`,
  `Polynomial.jacobiPolyPochhammer_comp_one_sub_two_mul_X`,
  `Polynomial.eval_one_sub_two_mul_jacobiPolyPochhammer`,
  `Polynomial.degree_jacobiPolyPochhammer_le`, `Polynomial.natDegree_jacobiPolyPochhammer_le`,
  `Polynomial.coeff_jacobiPolyPochhammer_self`, `Polynomial.map_jacobiPolyPochhammer`.
* `Polynomial.jacobiPolyPochhammer_eq_jacobiPoly`.
* `Polynomial.jacobiPolyScaled`, `Polynomial.jacobiPolyScaled_def`,
  `Polynomial.jacobiPolyScaled_zero`, `Polynomial.jacobiPolyScaled_one`,
  `Polynomial.eval_zero_jacobiPolyScaled`, `Polynomial.degree_jacobiPolyScaled_le`,
  `Polynomial.natDegree_jacobiPolyScaled_le`, `Polynomial.coeff_jacobiPolyScaled_self`,
  `Polynomial.map_jacobiPolyScaled`,
  `Polynomial.smul_jacobiPolyPochhammer_comp_eq_jacobiPolyScaled`.
* `Polynomial.jacobiPolyPochhammer_zmod5_witness`,
  `Polynomial.jacobiPolyScaled_zmod5_c_zero_sharpness`,
  `Polynomial.jacobiPolyPochhammer_rat_witness`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma degree_half_linear_pow_le {K : Type*} [Field K] (c : K) (j : ℕ) :
    ((C (2 : K)⁻¹ * (X - C c)) ^ j).degree ≤ (j : WithBot ℕ) := by
  have h1 : (C (2 : K)⁻¹ * (X - C c)).degree ≤ 1 :=
    (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_X_sub_C_le c)).trans (by simp))
  simpa using (degree_pow_le _ j).trans (nsmul_le_nsmul_right h1 j)

private lemma comp_one_sub_two_mul_X_half_linear {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (C (2 : K)⁻¹ * (X - 1)).comp (1 - C 2 * X) = -X := by
  simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
  have hinv : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  calc C (2 : K)⁻¹ * (1 - C 2 * X - 1)
      = -(C (2 : K)⁻¹ * C 2 * X) := by ring
    _ = -X := by rw [hinv, one_mul]

private lemma ascPochhammer_eval_add_one {R : Type*} [CommRing R] (z : R) (m : ℕ) :
    (ascPochhammer R m).eval (z + 1) = ∏ i ∈ Icc 1 m, (z + (i : R)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, prod_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_succ]
    ring

private lemma factorial_mul_ringChoose_eq_prod_Icc {K : Type*} [Field K] [CharZero K]
    (z : K) (m : ℕ) :
    (m ! : K) * Ring.choose (z + m) m = ∏ i ∈ Icc 1 m, (z + (i : K)) := by
  have h1 : (m ! : K) * Ring.multichoose (z + 1) m = (ascPochhammer ℕ m).smeval (z + 1) := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (z + 1) m
  rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, ascPochhammer_eval_add_one] at h1
  simpa [show z + 1 + (m : K) - 1 = z + (m : K) by ring] using h1

private lemma prod_Icc_succ_eq_factorial_mul_ringChoose {K : Type*} [Field K] [CharZero K]
    (α : K) {nu n : ℕ} (hnu : nu ≤ n) :
    ∏ i ∈ Icc (nu + 1) n, (α + (i : K)) = ((n - nu)! : K) * Ring.choose (α + n) (n - nu) := by
  have hshift := factorial_mul_ringChoose_eq_prod_Icc (α + nu) (n - nu)
  rw [show α + (nu : K) + ((n - nu : ℕ) : K) = α + (n : K) by
    rw [Nat.cast_sub hnu]; ring] at hshift
  rw [hshift]
  refine prod_bij (fun i _ ↦ i - nu) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨nu + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro i hi
    rw [mem_Icc] at hi
    rw [Nat.cast_sub (by omega)]
    ring

end Helpers

/-! ### Section 1: Pochhammer Jacobi Polynomials over Arbitrary Fields -/

section PochhammerDefinition

variable (K : Type*) [Field K]

/-- The `n`-th Jacobi polynomial $P_n^{(\alpha, \beta)}(X) \in K[X]$ defined via the
Pochhammer-product formula, valid over any field `K` in which `2 ≠ 0` and `n! ≠ 0`. -/
noncomputable def jacobiPolyPochhammer (α β : K) (n : ℕ) : K[X] :=
  C ((n ! : K)⁻¹) * ∑ nu ∈ range (n + 1),
    C ((n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
      (∏ i ∈ Icc (nu + 1) n, (α + (i : K)))) * (C (2 : K)⁻¹ * (X - 1)) ^ nu

/-- Definitional expansion of `Polynomial.jacobiPolyPochhammer`. -/
theorem jacobiPolyPochhammer_def (α β : K) (n : ℕ) :
    jacobiPolyPochhammer K α β n =
      C ((n ! : K)⁻¹) * ∑ nu ∈ range (n + 1),
        C ((n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
          (∏ i ∈ Icc (nu + 1) n, (α + (i : K)))) * (C (2 : K)⁻¹ * (X - 1)) ^ nu :=
  rfl

/-- The degree-`0` Pochhammer Jacobi polynomial is `1` unconditionally over any field. -/
@[simp]
theorem jacobiPolyPochhammer_zero (α β : K) : jacobiPolyPochhammer K α β 0 = 1 := by
  simp [jacobiPolyPochhammer_def]

/-- Degree-`1` Pochhammer Jacobi polynomial over any field with `(2 : K) ≠ 0`:
`P₁^{(α, β)}(X) = ((α + β + 2) / 2) * X + (α - β) / 2`. -/
theorem jacobiPolyPochhammer_one (α β : K) (h2 : (2 : K) ≠ 0) :
    jacobiPolyPochhammer K α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  rw [jacobiPolyPochhammer_def, sum_range_succ, range_one, sum_singleton]
  have hIcc0 : Icc 1 0 = ∅ := Icc_eq_empty (by omega)
  have hIcc2 : Icc 2 1 = ∅ := Icc_eq_empty (by omega)
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, Nat.choose_zero_right,
    Nat.choose_self, zero_add, Icc_self, prod_singleton, pow_zero, mul_one, pow_one, hIcc0, hIcc2,
    prod_empty]
  have h2C : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  calc C (α + 1) + C (1 + α + β + 1) * (C (2 : K)⁻¹ * (X - 1))
      = C (α + 1) * (C (2 : K)⁻¹ * C 2) + C (α + β + 2) * (C (2 : K)⁻¹ * (X - 1)) := by
        rw [h2C, mul_one, show (1 + α + β + 1 : K) = α + β + 2 by ring]
    _ = C ((α + β + 2) * 2⁻¹) * X + C ((2 * (α + 1) - (α + β + 2)) * 2⁻¹) := by
        simp only [map_mul, map_sub, map_add, map_ofNat, map_one]; ring
    _ = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; congr 3; ring

/-- Cleared-denominator evaluation of `jacobiPolyPochhammer K α β n` at `1` when `(n! : K) ≠ 0`. -/
theorem factorial_mul_eval_one_jacobiPolyPochhammer (α β : K) (n : ℕ)
    (hn : (n ! : K) ≠ 0) :
    (n ! : K) * (jacobiPolyPochhammer K α β n).eval 1 = ∏ i ∈ Icc 1 n, (α + (i : K)) := by
  rw [jacobiPolyPochhammer_def, eval_mul, eval_C, eval_finsetSum, sum_eq_single 0]
  · simp only [eval_C, pow_zero, mul_one, Nat.choose_zero_right, Nat.cast_one, zero_add]
    have hIcc0 : Icc 1 0 = ∅ := Icc_eq_empty (by omega)
    rw [hIcc0, prod_empty, mul_one, one_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  · intro nu _ hnu
    simp [zero_pow hnu]
  · simp

/-- Evaluation of `jacobiPolyPochhammer K α β n` at `1` when `(n! : K) ≠ 0`. -/
theorem eval_one_jacobiPolyPochhammer (α β : K) (n : ℕ) (hn : (n ! : K) ≠ 0) :
    (jacobiPolyPochhammer K α β n).eval 1 = (∏ i ∈ Icc 1 n, (α + (i : K))) / (n ! : K) := by
  rw [eq_div_iff hn, mul_comm]
  exact factorial_mul_eval_one_jacobiPolyPochhammer K α β n hn

/-- Composition of `jacobiPolyPochhammer K α β n` with `1 - 2 * X` over any field with
`(2 : K) ≠ 0`. -/
theorem jacobiPolyPochhammer_comp_one_sub_two_mul_X (α β : K) (n : ℕ) (h2 : (2 : K) ≠ 0) :
    (jacobiPolyPochhammer K α β n).comp (1 - C 2 * X) =
      C ((n ! : K)⁻¹) * ∑ nu ∈ range (n + 1),
        C ((n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
          (∏ i ∈ Icc (nu + 1) n, (α + (i : K)))) * (-X) ^ nu := by
  rw [jacobiPolyPochhammer_def, mul_comp, C_comp, sum_comp]
  congr 1
  refine sum_congr rfl fun nu _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, comp_one_sub_two_mul_X_half_linear h2]

/-- Evaluation of `jacobiPolyPochhammer K α β n` at `1 - 2 * x` over any field with
`(2 : K) ≠ 0`. -/
theorem eval_one_sub_two_mul_jacobiPolyPochhammer (α β : K) (n : ℕ) (h2 : (2 : K) ≠ 0)
    (x : K) :
    (jacobiPolyPochhammer K α β n).eval (1 - 2 * x) =
      (n ! : K)⁻¹ * ∑ nu ∈ range (n + 1),
        (n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
          (∏ i ∈ Icc (nu + 1) n, (α + (i : K))) * (-x) ^ nu := by
  have hcomp := congrArg (eval x) (jacobiPolyPochhammer_comp_one_sub_two_mul_X K α β n h2)
  rw [eval_comp, eval_sub, eval_one, eval_mul, eval_C, eval_X] at hcomp
  rw [hcomp, eval_mul, eval_C, eval_finsetSum]
  congr 1
  refine sum_congr rfl fun nu _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_neg, eval_X]

/-- Degree upper bound `(jacobiPolyPochhammer K α β n).degree ≤ n`. -/
theorem degree_jacobiPolyPochhammer_le (α β : K) (n : ℕ) :
    (jacobiPolyPochhammer K α β n).degree ≤ (n : WithBot ℕ) := by
  rw [jacobiPolyPochhammer_def]
  have hsum : (∑ nu ∈ range (n + 1),
      C ((n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
        (∏ i ∈ Icc (nu + 1) n, (α + (i : K)))) * (C (2 : K)⁻¹ * (X - 1)) ^ nu).degree ≤
      (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans (Finset.sup_le fun nu hnu ↦ ?_)
    have hnu_le : nu ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
    have hlin : ((C (2 : K)⁻¹ * (X - 1)) ^ nu).degree ≤ (nu : WithBot ℕ) := by
      simpa using degree_half_linear_pow_le (1 : K) nu
    exact (degree_mul_le_of_le degree_C_le hlin).trans
      (by simpa using WithBot.coe_le_coe.mpr hnu_le)
  exact (degree_mul_le_of_le degree_C_le hsum).trans (by simp)

/-- Natural degree upper bound `(jacobiPolyPochhammer K α β n).natDegree ≤ n`. -/
theorem natDegree_jacobiPolyPochhammer_le (α β : K) (n : ℕ) :
    (jacobiPolyPochhammer K α β n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_jacobiPolyPochhammer_le K α β n)

/-- Coefficient of `X ^ n` in `jacobiPolyPochhammer K α β n`. -/
theorem coeff_jacobiPolyPochhammer_self (α β : K) (n : ℕ) :
    (jacobiPolyPochhammer K α β n).coeff n =
      (n ! : K)⁻¹ * (2 : K)⁻¹ ^ n * ∏ i ∈ Icc 1 n, ((n : K) + α + β + (i : K)) := by
  rw [jacobiPolyPochhammer_def, coeff_C_mul, finsetSum_coeff, sum_range_succ]
  have hlt : ∑ nu ∈ range n,
      (C ((n.choose nu : K) * (∏ i ∈ Icc 1 nu, ((n : K) + α + β + (i : K))) *
        (∏ i ∈ Icc (nu + 1) n, (α + (i : K)))) * (C (2 : K)⁻¹ * (X - 1)) ^ nu).coeff n =
      0 := by
    refine sum_eq_zero fun nu hnu ↦ coeff_eq_zero_of_degree_lt ?_
    have hnu_lt : nu < n := Finset.mem_range.mp hnu
    have hlin : ((C (2 : K)⁻¹ * (X - 1)) ^ nu).degree ≤ (nu : WithBot ℕ) := by
      simpa using degree_half_linear_pow_le (1 : K) nu
    exact (degree_mul_le_of_le degree_C_le hlin).trans_lt
      (by simpa using WithBot.coe_lt_coe.mpr hnu_lt)
  have hndeg : ((X - C (1 : K)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hlead : ((X - (1 : K[X])) ^ n).coeff n = 1 := by
    rw [← map_one C]
    nth_rw 2 [← hndeg]
    exact ((monic_X_sub_C (1 : K)).pow n).coeff_natDegree
  have hIcc : Icc (n + 1) n = ∅ := Icc_eq_empty (by omega)
  rw [hlt, zero_add, Nat.choose_self, Nat.cast_one, one_mul, hIcc, prod_empty, mul_one,
    coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul, hlead, mul_one]
  ring

end PochhammerDefinition

/-- Functoriality of `jacobiPolyPochhammer` under field homomorphisms. -/
@[simp]
theorem map_jacobiPolyPochhammer {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (α β : K) (n : ℕ) :
    (jacobiPolyPochhammer K α β n).map f = jacobiPolyPochhammer L (f α) (f β) n := by
  rw [jacobiPolyPochhammer_def, jacobiPolyPochhammer_def, Polynomial.map_mul,
    Polynomial.map_C, map_inv₀, map_natCast, Polynomial.map_sum]
  congr 1
  refine sum_congr rfl fun nu _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_sub, map_X, Polynomial.map_one]
  simp only [map_mul, map_natCast, map_prod, map_add, map_inv₀, map_ofNat]

/-! ### Section 2: Characteristic-Zero Equivalence with `Polynomial.jacobiPoly` -/

section CharZero

variable (K : Type*) [Field K] [CharZero K]

/-- Over any characteristic-zero field `K`, `Polynomial.jacobiPolyPochhammer K α β n` equals
`Polynomial.jacobiPoly K α β n`. -/
theorem jacobiPolyPochhammer_eq_jacobiPoly (α β : K) (n : ℕ) :
    jacobiPolyPochhammer K α β n = jacobiPoly K α β n := by
  rw [jacobiPolyPochhammer_def, jacobiPoly_eq_sum_sub_one, mul_sum]
  refine sum_congr rfl fun nu hnu ↦ ?_
  have hnu_le : nu ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
  have hnf : (n ! : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have h1 := factorial_mul_ringChoose_eq_prod_Icc ((n : K) + α + β) nu
  have h2 := prod_Icc_succ_eq_factorial_mul_ringChoose α hnu_le
  have hchoose : (n.choose nu : K) * (nu ! : K) * ((n - nu)! : K) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnu_le
  rw [← mul_assoc, ← map_mul]
  congr 2
  rw [← h1, h2]
  have hnum : (n.choose nu : K) * ((nu ! : K) * Ring.choose ((n : K) + α + β + nu) nu) *
      (((n - nu)! : K) * Ring.choose (α + n) (n - nu)) =
      (n ! : K) * (Ring.choose (α + n) (n - nu) * Ring.choose ((n : K) + α + β + nu) nu) := by
    linear_combination (Ring.choose (α + n) (n - nu) *
      Ring.choose ((n : K) + α + β + nu) nu) * hchoose
  rw [hnum, ← mul_assoc, inv_mul_cancel₀ hnf, one_mul]

end CharZero

/-! ### Section 3: Cleared-Denominator Rescaled Jacobi Polynomials -/

section Scaled

variable (R : Type*) [CommRing R]

/-- The cleared-denominator rescaled Jacobi polynomial over a commutative ring `R`, matching
`c ^ n * n! * P_n^{((a + 1)/c - 1, (b + 1)/c - 1)}(1 - 2 X)` when `c`, `2`, and `n!` are
invertible. -/
noncomputable def jacobiPolyScaled (a b c : R) (n : ℕ) : R[X] :=
  ∑ nu ∈ range (n + 1),
    C ((n.choose nu : R) *
      (∏ i ∈ Icc 1 nu, (a + b + ((n + i - 2 : ℕ) : R) * c + 2)) *
      (∏ i ∈ Icc (nu + 1) n, (a + ((i - 1 : ℕ) : R) * c + 1))) * (-X) ^ nu

/-- Definitional expansion of `Polynomial.jacobiPolyScaled`. -/
theorem jacobiPolyScaled_def (a b c : R) (n : ℕ) :
    jacobiPolyScaled R a b c n =
      ∑ nu ∈ range (n + 1),
        C ((n.choose nu : R) *
          (∏ i ∈ Icc 1 nu, (a + b + ((n + i - 2 : ℕ) : R) * c + 2)) *
          (∏ i ∈ Icc (nu + 1) n, (a + ((i - 1 : ℕ) : R) * c + 1))) * (-X) ^ nu :=
  rfl

/-- The degree-`0` rescaled Jacobi polynomial is `1`. -/
@[simp]
theorem jacobiPolyScaled_zero (a b c : R) : jacobiPolyScaled R a b c 0 = 1 := by
  simp [jacobiPolyScaled_def]

/-- Degree-`1` rescaled Jacobi polynomial: `a + 1 - (a + b + 2) * X`. -/
theorem jacobiPolyScaled_one (a b c : R) :
    jacobiPolyScaled R a b c 1 = C (a + 1) - C (a + b + 2) * X := by
  rw [jacobiPolyScaled_def, sum_range_succ, range_one, sum_singleton]
  have hIcc0 : Icc 1 0 = ∅ := Icc_eq_empty (by omega)
  have hIcc2 : Icc 2 1 = ∅ := Icc_eq_empty (by omega)
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, zero_add,
    Icc_self, prod_singleton, pow_zero, mul_one, pow_one, Nat.sub_self, Nat.cast_zero, zero_mul,
    add_zero, hIcc0, hIcc2, prod_empty]
  ring

/-- Constant-term evaluation of `jacobiPolyScaled R a b c n` at `0`. -/
@[simp]
theorem eval_zero_jacobiPolyScaled (a b c : R) (n : ℕ) :
    (jacobiPolyScaled R a b c n).eval 0 = ∏ i ∈ Icc 1 n, (a + ((i - 1 : ℕ) : R) * c + 1) := by
  rw [jacobiPolyScaled_def, eval_finsetSum, sum_eq_single 0]
  · have hIcc0 : Icc 1 0 = ∅ := Icc_eq_empty (by omega)
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_zero, mul_one,
      eval_C, hIcc0, prod_empty]
  · intro nu _ hnu
    simp [zero_pow hnu]
  · simp

/-- Degree upper bound `(jacobiPolyScaled R a b c n).degree ≤ n`. -/
theorem degree_jacobiPolyScaled_le (a b c : R) (n : ℕ) :
    (jacobiPolyScaled R a b c n).degree ≤ (n : WithBot ℕ) := by
  rw [jacobiPolyScaled_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun nu hnu ↦ ?_)
  have hnu_le : nu ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
  have hpow : ((-X : R[X]) ^ nu).degree ≤ (nu : WithBot ℕ) := by
    have hx : (-X : R[X]).degree ≤ 1 := by
      simpa using (degree_neg (X : R[X])).le.trans degree_X_le
    simpa using (degree_pow_le _ nu).trans (nsmul_le_nsmul_right hx nu)
  exact (degree_mul_le_of_le degree_C_le hpow).trans
    (by simpa using WithBot.coe_le_coe.mpr hnu_le)

/-- Natural degree upper bound `(jacobiPolyScaled R a b c n).natDegree ≤ n`. -/
theorem natDegree_jacobiPolyScaled_le (a b c : R) (n : ℕ) :
    (jacobiPolyScaled R a b c n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_jacobiPolyScaled_le R a b c n)

/-- Coefficient of `X ^ n` in `jacobiPolyScaled R a b c n`. -/
theorem coeff_jacobiPolyScaled_self (a b c : R) (n : ℕ) :
    (jacobiPolyScaled R a b c n).coeff n =
      (-1 : R) ^ n * ∏ i ∈ Icc 1 n, (a + b + ((n + i - 2 : ℕ) : R) * c + 2) := by
  rw [jacobiPolyScaled_def, finsetSum_coeff, sum_range_succ]
  have hlt : ∑ nu ∈ range n,
      (C ((n.choose nu : R) *
        (∏ i ∈ Icc 1 nu, (a + b + ((n + i - 2 : ℕ) : R) * c + 2)) *
        (∏ i ∈ Icc (nu + 1) n, (a + ((i - 1 : ℕ) : R) * c + 1))) * (-X) ^ nu).coeff n =
      0 := by
    refine sum_eq_zero fun nu hnu ↦ coeff_eq_zero_of_degree_lt ?_
    have hnu_lt : nu < n := Finset.mem_range.mp hnu
    have hpow : ((-X : R[X]) ^ nu).degree ≤ (nu : WithBot ℕ) := by
      have hx : (-X : R[X]).degree ≤ 1 := by
        simpa using (degree_neg (X : R[X])).le.trans degree_X_le
      simpa using (degree_pow_le _ nu).trans (nsmul_le_nsmul_right hx nu)
    exact (degree_mul_le_of_le degree_C_le hpow).trans_lt
      (by simpa using WithBot.coe_lt_coe.mpr hnu_lt)
  have hIcc : Icc (n + 1) n = ∅ := Icc_eq_empty (by omega)
  have hnegpow : (-1 : R[X]) ^ n = C ((-1 : R) ^ n) := by simp
  rw [hlt, zero_add, Nat.choose_self, Nat.cast_one, one_mul, hIcc, prod_empty, mul_one,
    neg_pow, hnegpow, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow_self, mul_one, mul_comm]

end Scaled

/-- Functoriality of `jacobiPolyScaled` under ring homomorphisms. -/
@[simp]
theorem map_jacobiPolyScaled {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c : R) (n : ℕ) :
    (jacobiPolyScaled R a b c n).map f = jacobiPolyScaled S (f a) (f b) (f c) n := by
  rw [jacobiPolyScaled_def, jacobiPolyScaled_def, Polynomial.map_sum]
  refine sum_congr rfl fun nu _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_neg, map_X]
  simp only [map_mul, map_natCast, map_prod, map_add, map_ofNat, map_one]

/-- Cleared-denominator rescaling identity relating `Polynomial.jacobiPolyPochhammer` and
`Polynomial.jacobiPolyScaled` whenever `c ≠ 0`, `(2 : K) ≠ 0`, and `(n! : K) ≠ 0`. -/
theorem smul_jacobiPolyPochhammer_comp_eq_jacobiPolyScaled (K : Type*) [Field K]
    (a b c : K) (n : ℕ) (hc : c ≠ 0) (h2 : (2 : K) ≠ 0) (hn : (n ! : K) ≠ 0) :
    c ^ n • (n ! : K) •
        (jacobiPolyPochhammer K ((a + 1) / c - 1) ((b + 1) / c - 1) n).comp (1 - C 2 * X) =
      jacobiPolyScaled K a b c n := by
  rw [jacobiPolyPochhammer_comp_one_sub_two_mul_X K _ _ n h2, jacobiPolyScaled_def,
    smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
    mul_assoc (c ^ n), mul_inv_cancel₀ hn, mul_one, mul_sum]
  refine sum_congr rfl fun nu hnu ↦ ?_
  have hnu_le : nu ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hnu)
  rw [← mul_assoc, ← map_mul]
  congr 2
  have hcn : c ^ n = c ^ nu * c ^ (n - nu) := by
    rw [← pow_add, Nat.add_sub_of_le hnu_le]
  have hpow1 : c ^ nu = ∏ _i ∈ Icc 1 nu, c := by
    rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  have hpow2 : c ^ (n - nu) = ∏ _i ∈ Icc (nu + 1) n, c := by
    rw [prod_const, Nat.card_Icc, show n + 1 - (nu + 1) = n - nu by omega]
  have hp1 : (∏ _i ∈ Icc 1 nu, c) *
      (∏ i ∈ Icc 1 nu, ((n : K) + ((a + 1) / c - 1) + ((b + 1) / c - 1) + (i : K))) =
      ∏ i ∈ Icc 1 nu, (a + b + ((n + i - 2 : ℕ) : K) * c + 2) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_Icc] at hi
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]
    field_simp [hc]
    ring
  have hp2 : (∏ _i ∈ Icc (nu + 1) n, c) *
      (∏ i ∈ Icc (nu + 1) n, (((a + 1) / c - 1) + (i : K))) =
      ∏ i ∈ Icc (nu + 1) n, (a + ((i - 1 : ℕ) : K) * c + 1) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    rw [mem_Icc] at hi
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hc]
    ring
  calc c ^ n * ((n.choose nu : K) *
        (∏ i ∈ Icc 1 nu, ((n : K) + ((a + 1) / c - 1) + ((b + 1) / c - 1) + (i : K))) *
        (∏ i ∈ Icc (nu + 1) n, (((a + 1) / c - 1) + (i : K))))
      = (n.choose nu : K) *
          ((∏ _i ∈ Icc 1 nu, c) *
            ∏ i ∈ Icc 1 nu, ((n : K) + ((a + 1) / c - 1) + ((b + 1) / c - 1) + (i : K))) *
          ((∏ _i ∈ Icc (nu + 1) n, c) *
            ∏ i ∈ Icc (nu + 1) n, (((a + 1) / c - 1) + (i : K))) := by
        rw [hcn, hpow1, hpow2]; ring
    _ = (n.choose nu : K) *
          (∏ i ∈ Icc 1 nu, (a + b + ((n + i - 2 : ℕ) : K) * c + 2)) *
          (∏ i ∈ Icc (nu + 1) n, (a + ((i - 1 : ℕ) : K) * c + 1)) := by
        rw [hp1, hp2]

/-! ### Section 4: Concrete `ZMod 5` and `ℚ` Witnesses -/

section Witnesses

/-- Local primality witness `Fact (Nat.Prime 5)` supplying `Field (ZMod 5)`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma zmod5_two_ne_zero : (2 : ZMod 5) ≠ 0 := by decide

private lemma zmod5_fact2_ne_zero : ((2 : ℕ)! : ZMod 5) ≠ 0 := by decide

private lemma jacobiPolyPochhammer_two {K : Type*} [Field K] (α β : K) :
    jacobiPolyPochhammer K α β 2 =
      C ((2 : K)⁻¹ * ((α + 1) * (α + 2))) +
        C ((2 : K)⁻¹ * (2 * (α + β + 3) * (α + 2)) * (2 : K)⁻¹) * (X - 1) +
        C ((2 : K)⁻¹ * ((α + β + 3) * (α + β + 4)) * (2 : K)⁻¹ ^ 2) * (X - 1) ^ 2 := by
  have hIcc10 : Icc 1 0 = ∅ := by decide
  have hIcc11 : Icc 1 1 = {1} := by decide
  have hIcc12 : Icc 1 2 = {1, 2} := by decide
  have hIcc22 : Icc 2 2 = {2} := by decide
  have hIcc32 : Icc 3 2 = ∅ := by decide
  rw [jacobiPolyPochhammer_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [hIcc10, hIcc11, hIcc12, hIcc22, hIcc32, prod_empty, prod_singleton,
    prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.choose_zero_right, Nat.choose_self,
    show (2 : ℕ).choose 1 = 2 by decide, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat]
  rw [show ((2 : K) + α + β + 1) = α + β + 3 by ring,
    show ((2 : K) + α + β + 2) = α + β + 4 by ring]
  simp only [pow_zero, pow_one, mul_pow, map_mul, map_add, map_pow, map_ofNat, map_one]
  ring

private lemma jacobiPolyScaled_two {R : Type*} [CommRing R] (a b c : R) :
    jacobiPolyScaled R a b c 2 =
      C ((a + 1) * (a + c + 1)) -
        C (2 * (a + b + c + 2) * (a + c + 1)) * X +
        C ((a + b + c + 2) * (a + b + 2 * c + 2)) * X ^ 2 := by
  have hIcc10 : Icc 1 0 = ∅ := by decide
  have hIcc11 : Icc 1 1 = {1} := by decide
  have hIcc12 : Icc 1 2 = {1, 2} := by decide
  have hIcc22 : Icc 2 2 = {2} := by decide
  have hIcc32 : Icc 3 2 = ∅ := by decide
  rw [jacobiPolyScaled_def, sum_range_succ, sum_range_succ, sum_range_one]
  simp only [hIcc10, hIcc11, hIcc12, hIcc22, hIcc32, prod_empty, prod_singleton,
    prod_pair (by decide : (1 : ℕ) ≠ 2), Nat.choose_zero_right, Nat.choose_self,
    show (2 : ℕ).choose 1 = 2 by decide, Nat.sub_self,
    show 2 - 1 = 1 by decide, show 2 + 2 - 2 = 2 by decide,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, add_zero, one_mul, mul_one,
    pow_zero, pow_one, neg_sq]
  ring

/-- Concrete non-vacuity witness over `ZMod 5` at degree `n = 2`: verifies explicit formulas
for `jacobiPolyPochhammer (ZMod 5) 0 3 2`, its value at `1`, `jacobiPolyScaled (ZMod 5) 1 2 2 2`,
and the cleared-denominator rescaling identity. -/
theorem jacobiPolyPochhammer_zmod5_witness :
    jacobiPolyPochhammer (ZMod 5) 0 3 2 = 4 * X ^ 2 + 3 * X + 4 ∧
      (jacobiPolyPochhammer (ZMod 5) 0 3 2).eval 1 = 1 ∧
      jacobiPolyScaled (ZMod 5) 1 2 2 2 = 3 + 4 * X + 3 * X ^ 2 ∧
      (2 : ZMod 5) ^ 2 • ((2 : ℕ)! : ZMod 5) •
          (jacobiPolyPochhammer (ZMod 5) ((1 + 1 : ZMod 5) / 2 - 1)
            ((2 + 1 : ZMod 5) / 2 - 1) 2).comp (1 - C 2 * X) =
        jacobiPolyScaled (ZMod 5) 1 2 2 2 := by
  have hinv2 : (2 : ZMod 5)⁻¹ = 3 :=
    (eq_inv_of_mul_eq_one_left (by decide : (3 : ZMod 5) * 2 = 1)).symm
  have hP : jacobiPolyPochhammer (ZMod 5) 0 3 2 = 4 * X ^ 2 + 3 * X + 4 := by
    rw [jacobiPolyPochhammer_two, hinv2]
    have h0 : ((3 : ZMod 5) * ((0 + 1) * (0 + 2))) = 1 := by decide
    have h1 : ((3 : ZMod 5) * (2 * (0 + 3 + 3) * (0 + 2)) * 3) = 1 := by decide
    have h2 : ((3 : ZMod 5) * ((0 + 3 + 3) * (0 + 3 + 4)) * 3 ^ 2) = 4 := by decide
    rw [h0, h1, h2]
    calc C (1 : ZMod 5) + C 1 * (X - 1) + C 4 * (X - 1) ^ 2
        = C 4 * X ^ 2 + (C 1 - C 4 * 2) * X + (C 1 - C 1 + C 4) := by ring
      _ = C (4 : ZMod 5) * X ^ 2 + C 3 * X + C 4 := by
          rw [← map_ofNat C 2, ← map_mul, ← map_sub,
            show (1 - 4 * 2 : ZMod 5) = 3 by decide,
            show (C (1 : ZMod 5) - C 1 + C 4 : (ZMod 5)[X]) = C 4 by ring]
      _ = 4 * X ^ 2 + 3 * X + 4 := by simp only [map_ofNat]
  have hev : (jacobiPolyPochhammer (ZMod 5) 0 3 2).eval 1 = 1 := by
    rw [eval_one_jacobiPolyPochhammer (ZMod 5) 0 3 2 zmod5_fact2_ne_zero,
      div_eq_mul_inv, Nat.factorial_two, Nat.cast_ofNat, hinv2,
      show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, prod_pair (by decide : (1 : ℕ) ≠ 2)]
    decide
  have hS : jacobiPolyScaled (ZMod 5) 1 2 2 2 = 3 + 4 * X + 3 * X ^ 2 := by
    rw [jacobiPolyScaled_two]
    have h0 : ((1 + 1 : ZMod 5) * (1 + 2 + 1)) = 3 := by decide
    have h1 : (2 * (1 + 2 + 2 + 2 : ZMod 5) * (1 + 2 + 1)) = 1 := by decide
    have h2 : ((1 + 2 + 2 + 2 : ZMod 5) * (1 + 2 + 2 * 2 + 2)) = 3 := by decide
    rw [h0, h1, h2]
    calc C (3 : ZMod 5) - C 1 * X + C 3 * X ^ 2
        = C 3 + (-C 1) * X + C 3 * X ^ 2 := by ring
      _ = C 3 + C 4 * X + C 3 * X ^ 2 := by
          rw [← map_neg, show (-1 : ZMod 5) = 4 by decide]
      _ = 3 + 4 * X + 3 * X ^ 2 := by simp only [map_ofNat]
  have hbridge : (2 : ZMod 5) ^ 2 • ((2 : ℕ)! : ZMod 5) •
      (jacobiPolyPochhammer (ZMod 5) ((1 + 1 : ZMod 5) / 2 - 1)
        ((2 + 1 : ZMod 5) / 2 - 1) 2).comp (1 - C 2 * X) =
      jacobiPolyScaled (ZMod 5) 1 2 2 2 :=
    smul_jacobiPolyPochhammer_comp_eq_jacobiPolyScaled (ZMod 5) 1 2 2 2
      zmod5_two_ne_zero zmod5_two_ne_zero zmod5_fact2_ne_zero
  exact ⟨hP, hev, hS, hbridge⟩

/-- Sharpness witness over `ZMod 5` showing `c ≠ 0` is necessary in
`smul_jacobiPolyPochhammer_comp_eq_jacobiPolyScaled`: at `c = 0`,
`jacobiPolyScaled (ZMod 5) 1 1 0 2` is nonzero whereas `0 ^ 2 • ...` vanishes. -/
theorem jacobiPolyScaled_zmod5_c_zero_sharpness :
    jacobiPolyScaled (ZMod 5) 1 1 0 2 = 4 + 4 * X + X ^ 2 ∧
      (0 : ZMod 5) ^ 2 • ((2 : ℕ)! : ZMod 5) •
          (jacobiPolyPochhammer (ZMod 5) ((1 + 1 : ZMod 5) / 0 - 1)
            ((1 + 1 : ZMod 5) / 0 - 1) 2).comp (1 - C 2 * X) ≠
        jacobiPolyScaled (ZMod 5) 1 1 0 2 := by
  have hS : jacobiPolyScaled (ZMod 5) 1 1 0 2 = 4 + 4 * X + X ^ 2 := by
    rw [jacobiPolyScaled_two]
    have h0 : ((1 + 1 : ZMod 5) * (1 + 0 + 1)) = 4 := by decide
    have h1 : (2 * (1 + 1 + 0 + 2 : ZMod 5) * (1 + 0 + 1)) = 1 := by decide
    have h2 : ((1 + 1 + 0 + 2 : ZMod 5) * (1 + 1 + 2 * 0 + 2)) = 1 := by decide
    rw [h0, h1, h2]
    calc C (4 : ZMod 5) - C 1 * X + C 1 * X ^ 2
        = C 4 + (-C 1) * X + C 1 * X ^ 2 := by ring
      _ = C 4 + C 4 * X + C 1 * X ^ 2 := by
          rw [← map_neg, show (-1 : ZMod 5) = 4 by decide]
      _ = 4 + 4 * X + X ^ 2 := by simp only [map_ofNat, map_one, one_mul]
  refine ⟨hS, ?_⟩
  rw [hS, zero_pow two_ne_zero, zero_smul]
  intro h0
  have hcoef := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 0) h0
  simp only [coeff_zero, coeff_add, coeff_ofNat_zero, coeff_ofNat_mul, coeff_X_zero, mul_zero,
    add_zero, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte] at hcoef
  exact (by decide : (0 : ZMod 5) ≠ 4) hcoef

/-- Concrete non-vacuity witness over `ℚ` at degree `n = 2`: verifies explicit formulas for
`jacobiPolyPochhammer ℚ 1 2 2`, its agreement with `jacobiPoly ℚ 1 2 2`,
`jacobiPolyScaled ℚ 1 2 3 2`, and the cleared-denominator rescaling identity. -/
theorem jacobiPolyPochhammer_rat_witness :
    jacobiPolyPochhammer ℚ 1 2 2 = C (21 / 4) * X ^ 2 - C (3 / 2) * X - C (3 / 4) ∧
      jacobiPoly ℚ 1 2 2 = C (21 / 4) * X ^ 2 - C (3 / 2) * X - C (3 / 4) ∧
      jacobiPolyScaled ℚ 1 2 3 2 = 10 - C 80 * X + C 88 * X ^ 2 ∧
      (3 : ℚ) ^ 2 • ((2 : ℕ)! : ℚ) •
          (jacobiPolyPochhammer ℚ ((1 + 1 : ℚ) / 3 - 1) ((2 + 1 : ℚ) / 3 - 1) 2).comp
            (1 - C 2 * X) =
        jacobiPolyScaled ℚ 1 2 3 2 := by
  have hP : jacobiPolyPochhammer ℚ 1 2 2 =
      C (21 / 4) * X ^ 2 - C (3 / 2) * X - C (3 / 4) := by
    rw [jacobiPolyPochhammer_two]
    have h0 : ((2 : ℚ)⁻¹ * ((1 + 1) * (1 + 2))) = 3 := by norm_num
    have h1 : ((2 : ℚ)⁻¹ * (2 * (1 + 2 + 3) * (1 + 2)) * (2 : ℚ)⁻¹) = 9 := by norm_num
    have h2 : ((2 : ℚ)⁻¹ * ((1 + 2 + 3) * (1 + 2 + 4)) * (2 : ℚ)⁻¹ ^ 2) = 21 / 4 := by norm_num
    rw [h0, h1, h2]
    calc C (3 : ℚ) + C 9 * (X - 1) + C (21 / 4) * (X - 1) ^ 2
        = C (21 / 4 : ℚ) * X ^ 2 + (C 9 - 2 * C (21 / 4)) * X +
            (C 3 - C 9 + C (21 / 4)) := by ring
      _ = C (21 / 4) * X ^ 2 - C (3 / 2) * X - C (3 / 4) := by
          rw [← map_ofNat C 2, ← map_mul, ← map_sub, ← map_sub, ← map_add,
            show (9 - 2 * (21 / 4) : ℚ) = -(3 / 2) by norm_num,
            show (3 - 9 + 21 / 4 : ℚ) = -(3 / 4) by norm_num, map_neg, map_neg]
          ring
  have hJ : jacobiPoly ℚ 1 2 2 = C (21 / 4) * X ^ 2 - C (3 / 2) * X - C (3 / 4) := by
    rw [← jacobiPolyPochhammer_eq_jacobiPoly, hP]
  have hS : jacobiPolyScaled ℚ 1 2 3 2 = 10 - C 80 * X + C 88 * X ^ 2 := by
    rw [jacobiPolyScaled_two]
    have h0 : ((1 + 1 : ℚ) * (1 + 3 + 1)) = 10 := by norm_num
    have h1 : (2 * (1 + 2 + 3 + 2 : ℚ) * (1 + 3 + 1)) = 80 := by norm_num
    have h2 : ((1 + 2 + 3 + 2 : ℚ) * (1 + 2 + 2 * 3 + 2)) = 88 := by norm_num
    rw [h0, h1, h2, ← map_ofNat C 10]
  have hbridge : (3 : ℚ) ^ 2 • ((2 : ℕ)! : ℚ) •
      (jacobiPolyPochhammer ℚ ((1 + 1 : ℚ) / 3 - 1) ((2 + 1 : ℚ) / 3 - 1) 2).comp
        (1 - C 2 * X) =
      jacobiPolyScaled ℚ 1 2 3 2 :=
    smul_jacobiPolyPochhammer_comp_eq_jacobiPolyScaled ℚ 1 2 3 2 (by norm_num) (by norm_num)
      (by norm_num)
  exact ⟨hP, hJ, hS, hbridge⟩

end Witnesses

end Polynomial

module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Bernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Classical Jacobi Polynomials

Defines `Polynomial.jacobiPoly K α β n` in `K[X]` over any characteristic-zero field `K` and
develops its algebraic identities, Jacobi ODE and degree uniqueness, and real orthogonality and
`L²` norms on `[-1, 1]` against `(1 - x) ^ α * (1 + x) ^ β`.

## Main declarations

* `Polynomial.jacobiPoly`, `Polynomial.jacobiPoly_def`, `Polynomial.jacobiPoly_zero`,
  `Polynomial.jacobiPoly_one`, `Polynomial.map_jacobiPoly`, `Polynomial.jacobiPoly_comp_neg_X`,
  `Polynomial.jacobiPoly_eval_neg`, `Polynomial.jacobiPoly_eq_sum_sub_one`,
  `Polynomial.eval_one_jacobiPoly`, `Polynomial.eval_neg_one_jacobiPoly`,
  `Polynomial.degree_jacobiPoly_le`, `Polynomial.natDegree_jacobiPoly_le`,
  `Polynomial.coeff_jacobiPoly_self`, `Polynomial.jacobiPoly_comp_two_mul_X_sub_one`,
  `Polynomial.jacobiPoly_eval_eq_ordinaryHypergeometric`.
* `Polynomial.jacobiPoly_ode`, `Polynomial.eq_zero_of_jacobi_ode_of_natDegree_lt`,
  `Polynomial.coeff_jacobiPoly_self_ne_zero`, `Polynomial.natDegree_jacobiPoly`,
  `Polynomial.eq_C_mul_jacobiPoly_of_ode`.
* `Polynomial.intervalIntegrable_jacobiWeight_mul`,
  `Polynomial.intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi`,
  `Polynomial.integral_jacobiPoly_mul_eq_zero`, `Polynomial.integral_jacobiWeight_mul_poly_eq_zero`,
  `Polynomial.integral_jacobiPoly_zero_sq`, `Polynomial.integral_jacobiPoly_sq`.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

private lemma ring_choose_mul_choose_add {K : Type*} [Field K] [CharZero K]
    (a : K) {j m : ℕ} (hjm : j ≤ m) :
    (m.choose j : K) * Ring.choose a m = Ring.choose a j * Ring.choose (a - j) (m - j) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose a hjm

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma choose_mul_gamma {r s : ℝ} {m : ℕ} (hrs : r = s + m - 1)
    (hs : ∀ k : ℕ, s ≠ -(k : ℝ)) :
    Ring.choose r m * Real.Gamma s = Real.Gamma (s + m) / (m ! : ℝ) := by
  have h1 := factorial_mul_choose_eq_ascPochhammer s m
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s hs (n := m)
  rw [← hrs] at h1
  rw [← h1] at h2
  have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hΓ : Real.Gamma s ≠ 0 := Real.Gamma_ne_zero hs
  field_simp [hm, hΓ] at h2 ⊢; linear_combination -h2

private lemma sum_neg_one_pow_choose_mul_choose {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : K) ^ k * Ring.choose r k *
      Ring.choose (r + (n - k)) (n - k) = 1 := by
  have hterm : ∀ k ∈ range (n + 1),
      (-1 : K) ^ k * Ring.choose r k * Ring.choose (r + (n - k)) (n - k) =
        (-1 : K) ^ n * (Ring.choose r k * Ring.choose (-r - 1) (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hneg := Ring.choose_neg (r + 1) (n - k)
    rw [negOnePow_smul_eq, show -(r + 1) = -r - 1 by ring,
      show r + 1 + ((n - k : ℕ) : K) - 1 = r + (n - k) by rw [Nat.cast_sub hkn]; ring] at hneg
    have hpow : (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
      rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [hneg, ← hpow]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose r a * Ring.choose (-r - 1) b),
    ← Ring.add_choose_eq n (Commute.all r (-r - 1))]
  have hneg1 := Ring.choose_neg (1 : K) n
  rw [negOnePow_smul_eq, add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one] at hneg1
  rw [show r + (-r - 1) = (-1 : K) by ring, hneg1, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow]

private lemma c_inv_two_mul_two {K : Type*} [Field K] [CharZero K] :
    (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

private lemma degree_half_linear_pow_le {K : Type*} [Field K] (c : K) (j : ℕ) :
    ((C (2 : K)⁻¹ * (X - C c)) ^ j).degree ≤ (j : WithBot ℕ) := by
  have h1 : (C (2 : K)⁻¹ * (X - C c)).degree ≤ 1 :=
    (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_X_sub_C_le c)).trans (by simp))
  simpa using (degree_pow_le _ j).trans (nsmul_le_nsmul_right h1 j)

end Helpers

section Definition

variable (K : Type*) [Field K] [CharZero K]

/-- The classical Jacobi polynomial $P_n^{(\alpha,\beta)}(X) \in K[X]$ over a characteristic-zero
field `K`. -/
noncomputable def jacobiPoly (α β : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
    (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k

/-- Definitional expansion of `Polynomial.jacobiPoly`. -/
theorem jacobiPoly_def (α β : K) (n : ℕ) :
    jacobiPoly K α β n = ∑ k ∈ range (n + 1),
      C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
        (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k :=
  (rfl)

@[simp]
theorem jacobiPoly_zero (α β : K) : jacobiPoly K α β 0 = 1 := by simp [jacobiPoly_def]

/-- Degree-one Jacobi polynomial `P₁^{(α, β)}(X) = ((α + β + 2) / 2) * X + (α - β) / 2`. -/
theorem jacobiPoly_one (α β : K) :
    jacobiPoly K α β 1 = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  rw [jacobiPoly_def, sum_range_succ, range_one, sum_singleton]
  simp only [Nat.cast_one, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one, mul_one,
    Ring.choose_zero_right, Ring.choose_one_right, one_mul, map_add]
  rw [div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, map_sub, map_add, map_add, map_ofNat,
    map_one]; ring

/-- Reflection symmetry `P_n^{(α, β)}(-X) = (-1)^n P_n^{(β, α)}(X)`. -/
theorem jacobiPoly_comp_neg_X (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).comp (-X) = C ((-1 : K) ^ n) * jacobiPoly K β α n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hA : A.comp (-X) = -B := by
    simp only [A, B, mul_comp, C_comp, sub_comp, X_comp, one_comp]; ring
  have hB : B.comp (-X) = -A := by
    simp only [A, B, mul_comp, C_comp, add_comp, X_comp, one_comp]; ring
  change (∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
      A ^ (n - k) * B ^ k).comp (-X) = C ((-1 : K) ^ n) * ∑ k ∈ range (n + 1),
      C (Ring.choose (β + n) k * Ring.choose (α + n) (n - k)) * A ^ (n - k) * B ^ k
  simp only [sum_comp, mul_comp, C_comp, pow_comp, hA, hB, mul_sum]
  rw [← sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, neg_pow B, neg_pow A]
  have hpow : (-1 : K[X]) ^ k * (-1 : K[X]) ^ (n - k) = C ((-1 : K) ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hkn, map_pow, map_neg, map_one]
  rw [mul_comm (Ring.choose (α + n) (n - k))]
  linear_combination (C (Ring.choose (β + n) k * Ring.choose (α + n) (n - k)) *
    A ^ (n - k) * B ^ k) * hpow

/-- Pointwise reflection symmetry `P_n^{(α, β)}(-x) = (-1)^n P_n^{(β, α)}(x)`. -/
theorem jacobiPoly_eval_neg (α β : K) (n : ℕ) (x : K) :
    (jacobiPoly K α β n).eval (-x) = (-1 : K) ^ n * (jacobiPoly K β α n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (jacobiPoly_comp_neg_X K α β n)

/-- Expansion of `jacobiPoly` in powers of `(X - 1) / 2` via Chu–Vandermonde. -/
theorem jacobiPoly_eq_sum_sub_one (α β : K) (n : ℕ) :
    jacobiPoly K α β n = ∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hB : C (2 : K)⁻¹ * (X + 1) = 1 + A := by
    calc C (2 : K)⁻¹ * (X + 1) = C (2 : K)⁻¹ * C 2 + A := by simp only [A, map_ofNat]; ring
      _ = 1 + A := by rw [c_inv_two_mul_two]
  rw [jacobiPoly_def]
  change (∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
      A ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k) = _
  simp_rw [hB, add_pow, one_pow, one_mul, mul_sum]
  rw [← sum_range_reflect _ (n + 1)]
  have href : ∀ r ∈ range (n + 1),
      ∑ m ∈ range (n + 1 - 1 - r + 1),
        C (Ring.choose (α + n) (n + 1 - 1 - r) * Ring.choose (β + n) (n - (n + 1 - 1 - r))) *
          A ^ (n - (n + 1 - 1 - r)) *
          (A ^ (n + 1 - 1 - r - m) * (((n + 1 - 1 - r).choose m : ℕ) : K[X])) =
      ∑ j ∈ Ico r (n + 1),
        C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (j - r) : K)) *
          A ^ j := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show n + 1 - 1 - r = n - r by omega, show n - (n - r) = r by omega, sum_Ico_eq_sum_range,
      show n + 1 - r = n - r + 1 by omega, ← sum_range_reflect _ (n - r + 1)]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ n - r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [show n - r + 1 - 1 - m = n - r - m by omega, Nat.choose_symm hmr,
      show n - r - (n - r - m) = m by omega, Nat.add_sub_cancel_left, ← C_eq_natCast]
    calc C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r) * A ^ r *
          (A ^ m * C ((n - r).choose m : K))
        = (C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r) *
            C ((n - r).choose m : K)) * (A ^ r * A ^ m) := by ring
      _ = _ := by rw [← map_mul, ← pow_add]
  rw [sum_congr rfl href, range_eq_Ico, sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hinner : ∀ r ∈ range (j + 1),
      Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (j - r) : K) =
        Ring.choose (α + n) (n - j) * (Ring.choose (β + n) r * Ring.choose (α + j) (j - r)) := by
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsym : (n - r).choose (j - r) = (n - r).choose (n - j) := by
      rw [← Nat.choose_symm (by omega : j - r ≤ n - r)]; congr 1; omega
    have hsm := ring_choose_mul_choose_add (α + n) (show n - j ≤ n - r by omega)
    rw [show (α + n : K) - ((n - j : ℕ) : K) = α + j by rw [Nat.cast_sub hjn]; ring,
      show (n - r) - (n - j) = j - r by omega] at hsm
    rw [hsym]; linear_combination Ring.choose (β + n) r * hsm
  simp_rw [← sum_mul, ← map_sum]
  rw [sum_congr rfl hinner, ← mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose (β + n) a * Ring.choose (α + j) b),
    ← Ring.add_choose_eq j (Commute.all (β + n) (α + j))]
  congr 2; ring_nf

@[simp]
theorem eval_one_jacobiPoly (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).eval 1 = Ring.choose (α + n) n := by
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [zero_pow hj0]
  · simp

@[simp]
theorem eval_neg_one_jacobiPoly (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).eval (-1) = (-1 : K) ^ n * Ring.choose (β + n) n := by
  simpa using jacobiPoly_eval_neg K α β n 1

/-- Degree bound `degree (jacobiPoly K α β n) ≤ n`. -/
theorem degree_jacobiPoly_le (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).degree ≤ (n : WithBot ℕ) := by
  rw [jacobiPoly_eq_sum_sub_one]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (degree_mul_le_of_le degree_C_le (degree_half_linear_pow_le (1 : K) j)).trans ?_
  simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- Natural degree bound `natDegree (jacobiPoly K α β n) ≤ n`. -/
theorem natDegree_jacobiPoly_le (α β : K) (n : ℕ) : (jacobiPoly K α β n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_jacobiPoly_le K α β n)

/-- Coefficient of `X^n` in `jacobiPoly K α β n` via Chu–Vandermonde. -/
theorem coeff_jacobiPoly_self (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).coeff n = Ring.choose (α + β + 2 * n) n / 2 ^ n := by
  rw [jacobiPoly_eq_sum_sub_one, finsetSum_coeff, sum_range_succ]
  have hlt : ∑ j ∈ range n,
      (C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j).coeff n = 0 := by
    refine sum_eq_zero fun j hj ↦ coeff_eq_zero_of_degree_lt ?_
    refine lt_of_le_of_lt (degree_mul_le_of_le degree_C_le
      (degree_half_linear_pow_le (1 : K) j)) ?_
    simpa using WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  have hndeg : ((X - C (1 : K)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hlead : ((X - (1 : K[X])) ^ n).coeff n = 1 := by
    rw [← map_one C]; nth_rw 2 [← hndeg]; exact ((monic_X_sub_C (1 : K)).pow n).coeff_natDegree
  rw [hlt, zero_add, Nat.sub_self, Ring.choose_zero_right, one_mul, coeff_C_mul, mul_pow,
    ← map_pow, coeff_C_mul, hlead, mul_one, inv_pow, div_eq_mul_inv]
  congr 2; ring

/-- Shifted `[0, 1]` Bernstein expansion of `jacobiPoly`. -/
theorem jacobiPoly_comp_two_mul_X_sub_one (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).comp (C 2 * X - 1) = ∑ k ∈ range (n + 1),
      C ((-1 : K) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k) /
        (n.choose k : K)) * bernsteinPolynomial K n k := by
  rw [jacobiPoly_def, sum_comp]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h2 : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := c_inv_two_mul_two
  have h1 : (C (2 : K)⁻¹ * (X - 1)).comp (C 2 * X - 1) = -(1 - X) := by
    simp only [mul_comp, C_comp, sub_comp, X_comp, one_comp]
    rw [show (C 2 * X - 1 - 1 : K[X]) = C 2 * (X - 1) by rw [C_ofNat]; ring, ← mul_assoc, h2]
    ring
  have h2' : (C (2 : K)⁻¹ * (X + 1)).comp (C 2 * X - 1) = X := by
    simp only [mul_comp, C_comp, add_comp, X_comp, one_comp]; linear_combination X * h2
  simp only [mul_comp, C_comp, pow_comp, h1, h2']
  have hnk_ne : (n.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  rw [bernsteinPolynomial, neg_pow, show (-1 : K[X]) = C (-1) by simp, ← map_pow,
    ← C_eq_natCast]
  have hcoef : C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) * C ((-1 : K) ^ (n - k)) =
      C ((-1 : K) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k) /
        (n.choose k : K)) * C (n.choose k : K) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hnk_ne]; congr 1; ring
  linear_combination ((1 - X) ^ (n - k) * X ^ k) * hcoef

end Definition

/-- Functoriality of `jacobiPoly` under ring homomorphisms between characteristic-zero fields. -/
@[simp]
theorem map_jacobiPoly {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (f : K →+* L) (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).map f = jacobiPoly L (f α) (f β) n := by
  rw [jacobiPoly_def, jacobiPoly_def, Polynomial.map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]
  rw [Polynomial.map_C, Polynomial.map_C, map_mul, Ring.map_choose, Ring.map_choose]
  simp only [map_add, map_natCast, map_inv₀, map_ofNat]

/-- Gauss hypergeometric `₂F₁` representation of `jacobiPoly` when `α + 1` avoids poles. -/
theorem jacobiPoly_eval_eq_ordinaryHypergeometric {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [IsTopologicalRing K] (α β : K) (n : ℕ)
    (hα : ∀ k < n, α + 1 + k ≠ 0) (x : K) :
    (jacobiPoly K α β n).eval x = Ring.choose (α + n) n *
      ordinaryHypergeometric (-(n : K)) ((n : K) + α + β + 1) (α + 1) ((1 - x) / 2) := by
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, ordinaryHypergeometric,
    ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := range (n + 1))]
  · rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hpoch_c : (ascPochhammer K j).eval (α + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, hk, hkc⟩; exact hα k (lt_of_lt_of_le hk hjn) (by linear_combination hkc)
    have hj_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hnj_ne : ((n - j)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - j).factorial_ne_zero
    have hneg_n : (ascPochhammer K j).eval (-(n : K)) = (-1 : K) ^ j * (n.descFactorial j : K) := by
      rw [ascPochhammer_eval_neg_eq_descPochhammer, descPochhammer_eval_eq_descFactorial]
    have hdesc : (n.descFactorial j : K) * ((n - j)! : K) = (n ! : K) := by
      exact_mod_cast (by
        rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (j !),
          Nat.choose_mul_factorial_mul_factorial hjn] : n.descFactorial j * (n - j)! = n !)
    have hb_eq : (ascPochhammer K j).eval ((n : K) + α + β + 1) =
        (j ! : K) * Ring.choose (n + α + β + j) j := by
      rw [← factorial_mul_choose_eq_ascPochhammer ((n : K) + α + β + 1) j,
        show (n : K) + α + β + 1 + j - 1 = n + α + β + j by ring]
    have hc_split : (ascPochhammer K j).eval (α + 1) *
        (((n - j)! : K) * Ring.choose (α + n) (n - j)) = (n ! : K) * Ring.choose (α + n) n := by
      rw [show α + n = (α + 1) + n - 1 by ring, factorial_mul_choose_eq_ascPochhammer (α + 1) n,
        show (α + 1) + n - 1 = (α + 1 + j) + ((n - j : ℕ) : K) - 1 by
          rw [Nat.cast_sub hjn]; ring,
        factorial_mul_choose_eq_ascPochhammer (α + 1 + j) (n - j)]
      have hmul := congrArg (eval (α + 1)) (ascPochhammer_mul K j (n - j))
      rwa [eval_mul, show (X + (j : K[X])) = (X + (j : ℕ[X])).map (algebraMap ℕ K) by simp,
        ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast,
        Nat.add_sub_of_le hjn] at hmul
    have hnum : Ring.choose (α + n) (n - j) * (ascPochhammer K j).eval (α + 1) =
        Ring.choose (α + n) n * (n.descFactorial j : K) := by
      refine mul_right_cancel₀ hnj_ne ?_
      rw [mul_comm (Ring.choose (α + n) (n - j)), mul_assoc _ _ ((n - j)! : K),
        mul_comm _ ((n - j)! : K), hc_split, ← hdesc]; ring
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, smul_eq_mul]
    rw [show (2 : K)⁻¹ * (x - 1) = -((1 - x) / 2) by ring, neg_pow]
    have hscalar : Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j * (-1 : K) ^ j =
        Ring.choose (α + n) n * ((j ! : K)⁻¹ * (ascPochhammer K j).eval (-(n : K)) *
          (ascPochhammer K j).eval ((n : K) + α + β + 1) *
          ((ascPochhammer K j).eval (α + 1))⁻¹) := by
      rw [hneg_n, hb_eq]; field_simp [hpoch_c, hj_ne]
      linear_combination Ring.choose (n + α + β + j) j * hnum
    linear_combination (((1 - x) / 2) ^ j) * hscalar
  · intro k hk
    have hnk : n < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [ascPochhammer_eval_neg_natCast_of_lt hnk]

section DifferentialEquation

private lemma deriv_half_linear_pow {K : Type*} [Field K] (c : K) (m : ℕ) :
    ((C (2 : K)⁻¹ * (X + C c)) ^ m).derivative =
      C ((m : K) * 2⁻¹) * (C (2 : K)⁻¹ * (X + C c)) ^ (m - 1) := by
  have h1 : (C (2 : K)⁻¹ * (X + C c)).derivative = C (2 : K)⁻¹ := by simp
  rw [derivative_pow, h1, mul_right_comm, ← map_mul]

private lemma mul_deriv_half_linear_pow {K : Type*} [Field K] (c : K) (m : ℕ) :
    let L : K[X] := C (2 : K)⁻¹ * (X + C c)
    L * (L ^ m).derivative = C ((m : K) * 2⁻¹) * L ^ m := by
  intro L; dsimp only [L]; rw [deriv_half_linear_pow]
  cases m with
  | zero => simp
  | succ r => rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma mul_deriv_deriv_half_linear_pow {K : Type*} [Field K] [CharZero K] (c : K) (m : ℕ) :
    let L : K[X] := C (2 : K)⁻¹ * (X + C c)
    L * (L ^ m).derivative.derivative = C ((m : K) * ((m : K) - 1) * 4⁻¹) * L ^ (m - 1) := by
  intro L; dsimp only [L]
  rcases m with _ | _ | r
  · simp
  · rw [deriv_half_linear_pow]; simp
  · rw [deriv_half_linear_pow, show r + 1 + 1 - 1 = r + 1 by omega, derivative_C_mul,
      deriv_half_linear_pow, Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_succ]
    have hcoeff : C (((r : K) + 1 + 1) * 2⁻¹) * C (((r : K) + 1) * 2⁻¹) =
        C (((r : K) + 1 + 1) * ((r : K) + 1 + 1 - 1) * 4⁻¹) := by
      rw [← map_mul]; congr 1
      have h24 : (2 : K)⁻¹ * 2⁻¹ = 4⁻¹ := by norm_num
      linear_combination ((r : K) + 1 + 1) * ((r : K) + 1) * h24
    calc (C (2 : K)⁻¹ * (X + C c)) *
          (C (((r : K) + 1 + 1) * 2⁻¹) *
            (C (((r : K) + 1) * 2⁻¹) * (C (2 : K)⁻¹ * (X + C c)) ^ r))
        = (C (((r : K) + 1 + 1) * 2⁻¹) * C (((r : K) + 1) * 2⁻¹)) *
            ((C (2 : K)⁻¹ * (X + C c)) * (C (2 : K)⁻¹ * (X + C c)) ^ r) := by ring
      _ = C (((r : K) + 1 + 1) * ((r : K) + 1 + 1 - 1) * 4⁻¹) *
            (C (2 : K)⁻¹ * (X + C c)) ^ (r + 1) := by rw [hcoeff, ← pow_succ']

private lemma jacobi_ode_monomial_term {K : Type*} [Field K] [CharZero K]
    (α β : K) (n k : ℕ) (hk : k ≤ n) :
    let A : K[X] := C (2 : K)⁻¹ * (X - 1)
    let B : K[X] := C (2 : K)⁻¹ * (X + 1)
    (1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k) =
      C ((n - k : K) * ((n - k : K) + α)) *
          (A ^ (n - k) * B ^ k - if k < n then A ^ (n - k - 1) * B ^ (k + 1) else 0) +
        C ((k : K) * ((k : K) + β)) *
          (A ^ (n - k) * B ^ k - if 0 < k then A ^ (n - k + 1) * B ^ (k - 1) else 0) := by
  intro A B
  have hA_eq : A = C (2 : K)⁻¹ * (X + C (-1)) := by simp [A, sub_eq_add_neg]
  have hB_eq : B = C (2 : K)⁻¹ * (X + C 1) := by simp [B]
  have h2 : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := c_inv_two_mul_two
  have hc2 : (C (2 : K) : K[X]) = 2 := C_ofNat 2
  have h4i : (4 : K) * 4⁻¹ = 1 := by norm_num
  have h2i : (2 : K) * 2⁻¹ = 1 := by norm_num
  have h1X2 : (1 - X ^ 2 : K[X]) = -C 4 * A * B := by
    have h4 : (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹ : K[X]) = 1 := by
      rw [← map_mul, ← map_mul, show (4 : K) * 2⁻¹ * 2⁻¹ = 1 by norm_num, map_one]
    have hAB : C 4 * A * B = X ^ 2 - 1 := by
      have hAB' : C 4 * A * B = (C 4 * C (2 : K)⁻¹ * C (2 : K)⁻¹) * (X ^ 2 - 1) := by
        simp only [A, B]; ring
      rw [hAB', h4, one_mul]
    calc (1 - X ^ 2 : K[X]) = -(X ^ 2 - 1) := by ring
      _ = -(C 4 * A * B) := by rw [hAB]
      _ = -C 4 * A * B := by ring
  have hlin : C (β - α) - C (α + β + 2) * X = -C (2 * (β + 1)) * A - C (2 * (α + 1)) * B := by
    have hA2 : C 2 * A = X - 1 := by
      rw [show C (2 : K) * A = (C (2 : K)⁻¹ * C 2) * (X - 1) by simp only [A]; ring, h2, one_mul]
    have hB2 : C 2 * B = X + 1 := by
      rw [show C (2 : K) * B = (C (2 : K)⁻¹ * C 2) * (X + 1) by simp only [B]; ring, h2, one_mul]
    calc C (β - α) - C (α + β + 2) * X
        = -(C β + 1) * (X - 1) - (C α + 1) * (X + 1) := by simp only [map_sub, map_add, hc2]; ring
      _ = -(C β + 1) * (C 2 * A) - (C α + 1) * (C 2 * B) := by rw [← hA2, ← hB2]
      _ = _ := by simp only [map_mul, map_add, map_one]; ring
  set p := n - k
  have hp_cast : (p : K) = (n : K) - k := Nat.cast_sub hk
  have hpA1 := hA_eq ▸ mul_deriv_half_linear_pow (-1 : K) p
  have hqB1 := hB_eq ▸ mul_deriv_half_linear_pow (1 : K) k
  have hpA2 := hA_eq ▸ mul_deriv_deriv_half_linear_pow (-1 : K) p
  have hqB2 := hB_eq ▸ mul_deriv_deriv_half_linear_pow (1 : K) k
  have hpA_d : (A ^ p).derivative = C ((p : K) * 2⁻¹) * A ^ (p - 1) :=
    hA_eq ▸ deriv_half_linear_pow (-1 : K) p
  have hqB_d : (B ^ k).derivative = C ((k : K) * 2⁻¹) * B ^ (k - 1) :=
    hB_eq ▸ deriv_half_linear_pow (1 : K) k
  have hT1 : (-C 4 * (A * (A ^ p).derivative.derivative) -
      C (2 * (α + 1)) * (A ^ p).derivative) * (B * B ^ k) =
      -C ((p : K) * ((p : K) + α)) * (A ^ (p - 1) * B ^ (k + 1)) := by
    rw [hpA2, hpA_d, ← pow_succ' B k]
    have hc : -((4 : K) * ((p : K) * ((p : K) - 1) * 4⁻¹)) - 2 * (α + 1) * ((p : K) * 2⁻¹) =
        -((p : K) * ((p : K) + α)) := by
      linear_combination -(p : K) * ((p : K) - 1) * h4i - (α + 1) * (p : K) * h2i
    calc (-C 4 * (C ((p : K) * ((p : K) - 1) * 4⁻¹) * A ^ (p - 1)) -
          C (2 * (α + 1)) * (C ((p : K) * 2⁻¹) * A ^ (p - 1))) * B ^ (k + 1)
        = C (-((4 : K) * ((p : K) * ((p : K) - 1) * 4⁻¹)) - 2 * (α + 1) * ((p : K) * 2⁻¹)) *
            (A ^ (p - 1) * B ^ (k + 1)) := by
            simp only [map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_neg]
  have hT2 : (-C 4 * (B * (B ^ k).derivative.derivative) -
      C (2 * (β + 1)) * (B ^ k).derivative) * (A * A ^ p) =
      -C ((k : K) * ((k : K) + β)) * (A ^ (p + 1) * B ^ (k - 1)) := by
    rw [hqB2, hqB_d, ← pow_succ' A p]
    have hc : -((4 : K) * ((k : K) * ((k : K) - 1) * 4⁻¹)) - 2 * (β + 1) * ((k : K) * 2⁻¹) =
        -((k : K) * ((k : K) + β)) := by
      linear_combination -(k : K) * ((k : K) - 1) * h4i - (β + 1) * (k : K) * h2i
    calc (-C 4 * (C ((k : K) * ((k : K) - 1) * 4⁻¹) * B ^ (k - 1)) -
          C (2 * (β + 1)) * (C ((k : K) * 2⁻¹) * B ^ (k - 1))) * A ^ (p + 1)
        = C (-((4 : K) * ((k : K) * ((k : K) - 1) * 4⁻¹)) - 2 * (β + 1) * ((k : K) * 2⁻¹)) *
            (A ^ (p + 1) * B ^ (k - 1)) := by
            simp only [map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_neg]
  have hT3 : -C 4 * 2 * (A * (A ^ p).derivative) * (B * (B ^ k).derivative) -
      C (2 * (β + 1)) * (A * (A ^ p).derivative) * B ^ k -
      C (2 * (α + 1)) * A ^ p * (B * (B ^ k).derivative) +
      C ((n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k) =
      (C ((p : K) * ((p : K) + α)) + C ((k : K) * ((k : K) + β))) * (A ^ p * B ^ k) := by
    rw [hpA1, hqB1]
    have hc : -(4 : K) * 2 * ((p : K) * 2⁻¹) * ((k : K) * 2⁻¹) -
        2 * (β + 1) * ((p : K) * 2⁻¹) - 2 * (α + 1) * ((k : K) * 2⁻¹) +
        (n : K) * ((n : K) + α + β + 1) =
          (p : K) * ((p : K) + α) + (k : K) * ((k : K) + β) := by
      have hp' : (p : K) + k = n := by linear_combination hp_cast
      have h42i : (4 : K) * 2 * 2⁻¹ * 2⁻¹ = 2 := by norm_num
      linear_combination -(p : K) * (k : K) * h42i - (β + 1) * (p : K) * h2i -
        (α + 1) * (k : K) * h2i - ((n : K) + (p : K) + (k : K) + α + β + 1) * hp'
    calc -C 4 * 2 * (C ((p : K) * 2⁻¹) * A ^ p) * (C ((k : K) * 2⁻¹) * B ^ k) -
          C (2 * (β + 1)) * (C ((p : K) * 2⁻¹) * A ^ p) * B ^ k -
          C (2 * (α + 1)) * A ^ p * (C ((k : K) * 2⁻¹) * B ^ k) +
          C ((n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k)
        = C (-(4 : K) * 2 * ((p : K) * 2⁻¹) * ((k : K) * 2⁻¹) -
            2 * (β + 1) * ((p : K) * 2⁻¹) - 2 * (α + 1) * ((k : K) * 2⁻¹) +
            (n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k) := by
            simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_add]
  have hif1 : C ((p : K) * ((p : K) + α)) * (if k < n then A ^ (p - 1) * B ^ (k + 1) else 0) =
      C ((p : K) * ((p : K) + α)) * (A ^ (p - 1) * B ^ (k + 1)) := by
    split_ifs with hkn; · rfl
    · simp [show p = 0 by omega]
  have hif2 : C ((k : K) * ((k : K) + β)) * (if 0 < k then A ^ (p + 1) * B ^ (k - 1) else 0) =
      C ((k : K) * ((k : K) + β)) * (A ^ (p + 1) * B ^ (k - 1)) := by
    split_ifs with hk0; · rfl
    · simp [show k = 0 by omega]
  have hAB1 : (A ^ p * B ^ k).derivative =
      (A ^ p).derivative * B ^ k + A ^ p * (B ^ k).derivative :=
    derivative_mul
  have hAB2 : (A ^ p * B ^ k).derivative.derivative = (A ^ p).derivative.derivative * B ^ k +
      2 * (A ^ p).derivative * (B ^ k).derivative + A ^ p * (B ^ k).derivative.derivative := by
    rw [hAB1, derivative_add, derivative_mul, derivative_mul]; ring
  rw [← hp_cast, mul_sub, mul_sub, hif1, hif2, h1X2, hlin, hAB2, hAB1]
  linear_combination hT1 + hT2 + hT3

private lemma jacobi_choose_step {K : Type*} [Field K] [CharZero K]
    (α β : K) (n k : ℕ) (hk : k < n) :
    ((n - k : K) * ((n - k : K) + α)) * (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) =
      ((k + 1 : K) * ((k + 1 : K) + β)) *
        (Ring.choose (α + n) (k + 1) * Ring.choose (β + n) (n - k - 1)) := by
  have h1 := ring_choose_mul_choose_add (α + n) (j := k) (m := k + 1) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    Nat.cast_add, Nat.cast_one] at h1
  have h2 := ring_choose_mul_choose_add (β + n) (j := n - k - 1) (m := n - k) (by omega)
  have hch : (n - k).choose (n - k - 1) = n - k := by
    rw [← Nat.choose_symm (by omega), show n - k - (n - k - 1) = 1 by omega, Nat.choose_one_right]
  rw [show n - k - (n - k - 1) = 1 by omega, hch, Ring.choose_one_right, Nat.cast_sub hk.le,
    Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hk.le, Nat.cast_one] at h2
  rw [show α + n - (k : K) = (n - k : K) + α by ring] at h1
  rw [show β + n - ((n : K) - k - 1) = (k + 1 : K) + β by ring] at h2
  calc ((n - k : K) * ((n - k : K) + α)) * (Ring.choose (α + n) k * Ring.choose (β + n) (n - k))
      = ((n : K) - k) * Ring.choose (β + n) (n - k) *
          (Ring.choose (α + n) k * ((n - k : K) + α)) := by ring
    _ = (Ring.choose (β + n) (n - k - 1) * ((k + 1 : K) + β)) *
          (((k : K) + 1) * Ring.choose (α + n) (k + 1)) := by rw [h2, ← h1]
    _ = _ := by ring

/-- **Jacobi second-order differential equation** over any field `K` of characteristic zero. -/
theorem jacobiPoly_ode (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (jacobiPoly K α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (jacobiPoly K α β n).derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * jacobiPoly K α β n = 0 := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  let c : ℕ → K := fun k ↦ Ring.choose (α + n) k * Ring.choose (β + n) (n - k)
  let U : ℕ → K[X] := fun k ↦ if k = 0 then 0 else if k - 1 < n then
    C (c (k - 1) * ((n - (k - 1) : K) * ((n - (k - 1) : K) + α))) *
      (A ^ (n - (k - 1)) * B ^ (k - 1)) else 0
  let V : ℕ → K[X] := fun k ↦
    if k ≤ n then C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k) * B ^ k) else 0
  have hP : jacobiPoly K α β n = ∑ k ∈ range (n + 1), C (c k) * (A ^ (n - k) * B ^ k) := by
    rw [jacobiPoly_def]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hP, derivative_sum, derivative_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  have hterm : ∀ k ∈ range (n + 1),
      (1 - X ^ 2) * (C (c k) * (A ^ (n - k) * B ^ k)).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (C (c k) * (A ^ (n - k) * B ^ k)).derivative +
        C ((n : K) * ((n : K) + α + β + 1)) * (C (c k) * (A ^ (n - k) * B ^ k)) =
      (U (k + 1) - U k) + (V k - V (k + 1)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [derivative_C_mul, derivative_C_mul]
    have hmul : C (c k) * ((1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
        C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k)) =
        C (c k) * (C ((n - k : K) * ((n - k : K) + α)) *
            (A ^ (n - k) * B ^ k - if k < n then A ^ (n - k - 1) * B ^ (k + 1) else 0) +
          C ((k : K) * ((k : K) + β)) *
            (A ^ (n - k) * B ^ k - if 0 < k then A ^ (n - k + 1) * B ^ (k - 1) else 0)) :=
      congrArg (C (c k) * ·) (jacobi_ode_monomial_term α β n k hkn)
    have hL : (1 - X ^ 2) * (C (c k) * (A ^ (n - k) * B ^ k).derivative.derivative) +
        (C (β - α) - C (α + β + 2) * X) * (C (c k) * (A ^ (n - k) * B ^ k).derivative) +
        C ((n : K) * ((n : K) + α + β + 1)) * (C (c k) * (A ^ (n - k) * B ^ k)) =
        C (c k) * ((1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
          (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
          C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k)) := by ring
    have hU0 : U k = if 0 < k then
        C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k + 1) * B ^ (k - 1)) else 0 := by
      rcases eq_or_ne k 0 with rfl | hk0; · simp [U]
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk1 : k - 1 < n := by omega
        have hstep := jacobi_choose_step α β n (k - 1) hk1
        rw [show k - 1 + 1 = k by omega, show n - (k - 1) - 1 = n - k by omega,
          Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel] at hstep
        simp only [U, hk0, ↓reduceIte, hk1, hpos, show n - (k - 1) = n - k + 1 by omega]
        congr 2; dsimp only [c]; linear_combination hstep
    have hV0 : V k = if 0 < k then
        C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k) * B ^ k) else 0 := by
      rcases eq_or_ne k 0 with rfl | hk0; · simp [V]
      · simp [V, hkn, Nat.pos_of_ne_zero hk0]
    have hV1 : V (k + 1) = if k < n then
        C (c k * ((n - k : K) * ((n - k : K) + α))) * (A ^ (n - k - 1) * B ^ (k + 1)) else 0 := by
      rcases eq_or_lt_of_le hkn with rfl | hklt; · simp [V]
      · have hstep := jacobi_choose_step α β n k hklt
        simp only [V, show k + 1 ≤ n by omega, ↓reduceIte, hklt,
          show n - (k + 1) = n - k - 1 by omega, Nat.cast_add, Nat.cast_one]
        congr 2; dsimp only [c]; linear_combination -hstep
    rw [hL, hmul, hU0, hV0, hV1]
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hUk : U (k + 1) = 0 := by simp [U]
      rw [hUk]
      split_ifs with hlt hpos
      · omega
      · omega
      · simp only [map_mul, sub_self, zero_mul, map_zero, zero_add, zero_sub]; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    · have hUk : U (k + 1) =
          C (c k * ((n - k : K) * ((n - k : K) + α))) * (A ^ (n - k) * B ^ k) := by
        simp [U, hklt]
      rw [hUk]
      split_ifs with hlt hpos
      · simp only [map_mul]; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp only [map_mul, Nat.cast_zero, zero_mul, map_zero, zero_sub, sub_zero,
          add_zero]; ring
      · omega
      · omega
  rw [sum_congr rfl hterm, sum_add_distrib, Finset.sum_range_sub U (n + 1),
    Finset.sum_range_sub' V (n + 1)]
  simp [U, V]

private lemma coeff_jacobi_ode_eq {K : Type*} [Field K] (α β : K) (n d : ℕ) {P : K[X]}
    (hd : P.natDegree = d) :
    ((1 - X ^ 2) * P.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P).coeff d =
      ((n - d : K) * ((d : K) + n + α + β + 1)) * P.coeff d := by
  have h01 : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega), zero_mul]
  have h02 : P.derivative.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),
      zero_mul, zero_mul]
  have hx2 : (X ^ 2 * P.derivative.derivative).coeff d = (d : K) * ((d : K) - 1) * P.coeff d := by
    rcases d with _ | _ | r; · simp
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, show r + 1 + 1 = r + 2 by rfl]
      push_cast; ring
  have hx1 : (X * P.derivative).coeff d = (d : K) * P.coeff d := by
    cases d with
    | zero => simp
    | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [sub_mul, one_mul, sub_mul, mul_assoc (C (α + β + 2)) X P.derivative,
    coeff_add, coeff_add, coeff_sub, coeff_sub, h02, zero_sub, hx2, coeff_C_mul, h01, mul_zero,
    zero_sub, coeff_C_mul, hx1, coeff_C_mul]
  ring

/-- Any polynomial of degree strictly less than `n` solving the `n`-th Jacobi differential
equation vanishes identically whenever `(d : K) + n + α + β + 1 ≠ 0` for all `d < n`. -/
theorem eq_zero_of_jacobi_ode_of_natDegree_lt {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ)
    (hreg : ∀ d < n, (d : K) + n + α + β + 1 ≠ 0) {P : K[X]} (hdeg : P.natDegree < n)
    (hode : (1 - X ^ 2) * P.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P = 0) :
    P = 0 := by
  by_contra hne
  have hcoeff := congrArg (fun Q : K[X] ↦ Q.coeff P.natDegree) hode
  rw [coeff_jacobi_ode_eq α β n P.natDegree rfl, coeff_zero] at hcoeff
  rcases mul_eq_zero.mp hcoeff with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact sub_ne_zero.mpr (Nat.cast_injective.ne hdeg.ne') h1
    · exact hreg P.natDegree hdeg h1
  · exact leadingCoeff_ne_zero.mpr hne h0

/-- Nonvanishing of the `X^n` coefficient of `jacobiPoly` when
`∀ k < n, (k : K) + n + α + β + 1 ≠ 0`. -/
theorem coeff_jacobiPoly_self_ne_zero {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (jacobiPoly K α β n).coeff n ≠ 0 := by
  rw [coeff_jacobiPoly_self, div_ne_zero_iff]
  refine ⟨fun h0 ↦ ?_, pow_ne_zero n two_ne_zero⟩
  have hmul := factorial_mul_choose_eq_ascPochhammer ((n : K) + α + β + 1) n
  rw [show (n : K) + α + β + 1 + n - 1 = α + β + 2 * n by ring, h0, mul_zero,
    eq_comm, ascPochhammer_eval_eq_zero_iff] at hmul
  rcases hmul with ⟨k, hk, hkc⟩
  exact hreg k hk (by linear_combination hkc)

/-- Exact natural degree `natDegree (jacobiPoly K α β n) = n` when
`∀ k < n, (k : K) + n + α + β + 1 ≠ 0`. -/
theorem natDegree_jacobiPoly {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (jacobiPoly K α β n).natDegree = n :=
  le_antisymm (natDegree_jacobiPoly_le K α β n)
    (le_natDegree_of_ne_zero (coeff_jacobiPoly_self_ne_zero α β n hreg))

/-- Any polynomial of degree `≤ n` solving the `n`-th Jacobi differential equation is a constant
multiple of `jacobiPoly K α β n` when `∀ k < n, (k : K) + n + α + β + 1 ≠ 0`. -/
theorem eq_C_mul_jacobiPoly_of_ode {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) {P : K[X]} (hdeg : P.natDegree ≤ n)
    (hode : (1 - X ^ 2) * P.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P = 0) :
    P = C (P.coeff n / (jacobiPoly K α β n).coeff n) * jacobiPoly K α β n := by
  set c := P.coeff n / (jacobiPoly K α β n).coeff n
  set Q := P - C c * jacobiPoly K α β n
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hQ_ode : (1 - X ^ 2) * Q.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * Q.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * Q = 0 := by
    have hJ := congrArg (C c * ·) (jacobiPoly_ode K α β n)
    simp only [mul_zero] at hJ
    dsimp only [Q]
    rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_C_mul]
    linear_combination hode - hJ
  have hQ_coeff : Q.coeff n = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ (coeff_jacobiPoly_self_ne_zero α β n hreg),
      sub_self]
  have hQ_le : Q.natDegree ≤ n :=
    natDegree_sub_le_iff_left
      ((natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le K α β n)) |>.mpr hdeg
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_le), hQ_coeff, map_zero]
  · refine eq_zero_of_jacobi_ode_of_natDegree_lt α β n hreg (lt_of_le_of_ne hQ_le fun hnd ↦ ?_)
      hQ_ode
    have hQne : Q ≠ 0 := fun hz ↦ hn0 (by rw [hz, natDegree_zero] at hnd; exact hnd.symm)
    have hlc := leadingCoeff_ne_zero.mpr hQne
    rw [leadingCoeff, hnd] at hlc
    exact hlc hQ_coeff

end DifferentialEquation

section RealOrthogonality

open MeasureTheory

/-- Interval integrability on `[-1, 1]` of any function continuous on `[-1, 1]` against the
Jacobi weight `(1 - x) ^ α * (1 + x) ^ β` for `-1 < α` and `-1 < β`. -/
theorem intervalIntegrable_jacobiWeight_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    IntervalIntegrable (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * f x) volume (-1) 1 := by
  have hw0 :=
    TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := (-1 : ℝ)) (q := 1) hβ hα
  have hw : IntervalIntegrable (fun x ↦ (1 - x) ^ α * (1 + x) ^ β) volume (-1) 1 := by
    refine hw0.congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have h1 : |x - (-1 : ℝ)| = 1 + x := by rw [abs_of_pos (by linarith [hx.1])]; ring
    have h2 : |x - (1 : ℝ)| = 1 - x := by rw [abs_of_nonpos (by linarith [hx.2])]; ring
    rw [h1, h2, mul_comm]
  exact hw.mul_continuousOn (by simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hf)

/-- Interval integrability on `[-1, 1]` of `(1 - x) ^ α * (1 + x) ^ β * P_m(x) * P_n(x)`
for `-1 < α` and `-1 < β`. -/
theorem intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi {α β : ℝ}
    (hα : -1 < α) (hβ : -1 < β) (m n : ℕ) :
    IntervalIntegrable (fun x ↦ (1 - x) ^ α * (1 + x) ^ β *
      (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x) volume (-1) 1 := by
  simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul hα hβ
    (f := fun x ↦ (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x)
    ((jacobiPoly ℝ α β m).continuous.mul (jacobiPoly ℝ α β n).continuous).continuousOn

/-- **Sturm–Liouville orthogonality** of distinct Jacobi polynomials on `[-1, 1]` for `-1 < α`,
`-1 < β`: when `m ≠ n`,
`∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * P_m(x) * P_n(x) = 0`. -/
theorem integral_jacobiPoly_mul_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {m n : ℕ} (hmn : m ≠ n) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
      (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x = 0 := by
  let P := jacobiPoly ℝ α β m
  let Q := jacobiPoly ℝ α β n
  let F : ℝ → ℝ := fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) *
    (P.derivative.eval x * Q.eval x - P.eval x * Q.derivative.eval x)
  have hcont : ContinuousOn F (Set.Icc (-1) 1) := by
    have h1 : Continuous fun x : ℝ ↦ (1 - x) ^ (α + 1) :=
      Continuous.rpow_const (continuous_const.sub continuous_id) (fun _ ↦ Or.inr (by linarith))
    have h2 : Continuous fun x : ℝ ↦ (1 + x) ^ (β + 1) :=
      Continuous.rpow_const (continuous_const.add continuous_id) (fun _ ↦ Or.inr (by linarith))
    exact (h1.mul h2 |>.mul ((P.derivative.continuous.mul Q.continuous).sub
      (P.continuous.mul Q.derivative.continuous))).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F
      (((n : ℝ) * (n + α + β + 1) - (m : ℝ) * (m + α + β + 1)) *
        ((1 - x) ^ α * (1 + x) ^ β * P.eval x * Q.eval x)) x := by
    intro x hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hd1 : HasDerivAt (fun t ↦ (1 - t) ^ (α + 1)) (-(α + 1) * (1 - x) ^ α) x :=
      ((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1x.ne')).comp x
        ((hasDerivAt_id x).const_sub 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
    have hd2 : HasDerivAt (fun t ↦ (1 + t) ^ (β + 1)) ((β + 1) * (1 + x) ^ β) x :=
      ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hx1.ne')).comp x
        ((hasDerivAt_id x).const_add 1)).congr_deriv (by rw [add_sub_cancel_right]; ring)
    have hdW :
        HasDerivAt (fun t ↦ P.derivative.eval t * Q.eval t - P.eval t * Q.derivative.eval t)
          (P.derivative.derivative.eval x * Q.eval x -
            P.eval x * Q.derivative.derivative.eval x) x :=
      ((P.derivative.hasDerivAt x |>.mul (Q.hasDerivAt x)).sub
        ((P.hasDerivAt x).mul (Q.derivative.hasDerivAt x))).congr_deriv (by ring)
    refine ((hd1.mul hd2).mul hdW).congr_deriv ?_
    have hr1 : (1 - x) ^ (α + 1) = (1 - x) * (1 - x) ^ α := by
      rw [Real.rpow_add h1x, Real.rpow_one, mul_comm]
    have hr2 : (1 + x) ^ (β + 1) = (1 + x) * (1 + x) ^ β := by
      rw [Real.rpow_add hx1, Real.rpow_one, mul_comm]
    have hev (k : ℕ) : (1 - x ^ 2) * (jacobiPoly ℝ α β k).derivative.derivative.eval x +
        ((β - α) - (α + β + 2) * x) * (jacobiPoly ℝ α β k).derivative.eval x +
        (k : ℝ) * (k + α + β + 1) * (jacobiPoly ℝ α β k).eval x = 0 := by
      simpa [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat] using
        congrArg (eval x) (jacobiPoly_ode ℝ α β k)
    dsimp only [Pi.mul_apply]; rw [hr1, hr2]
    linear_combination (1 - x) ^ α * (1 + x) ^ β * (Q.eval x * hev m - P.eval x * hev n)
  have hint := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ m n).const_mul
    ((n : ℝ) * (n + α + β + 1) - (m : ℝ) * (m + α + β + 1))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcont hderiv hint
  have hF1 : F 1 = 0 := by simp [F, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
  have hFm1 : F (-1) = 0 := by simp [F, Real.zero_rpow (by linarith : β + 1 ≠ 0)]
  rw [hF1, hFm1, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have heig : (n : ℝ) * (n + α + β + 1) - (m : ℝ) * (m + α + β + 1) ≠ 0 := by
    have hsum : (0 : ℝ) < (n : ℝ) + m + α + β + 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) + n := by exact_mod_cast (by omega : 1 ≤ m + n)
      linarith
    rw [show (n : ℝ) * (n + α + β + 1) - (m : ℝ) * (m + α + β + 1) =
      ((n : ℝ) - m) * (n + m + α + β + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmn.symm)) hsum.ne'
  exact (mul_eq_zero.mp hftc).resolve_left heig

/-- Orthogonality of `jacobiPoly ℝ α β n` against any polynomial of degree `< n`. -/
theorem integral_jacobiWeight_mul_poly_eq_zero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) {Q : ℝ[X]} (hQ : Q.degree < n) :
    ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ α * (1 + x) ^ β * Q.eval x * (jacobiPoly ℝ α β n).eval x = 0 := by
  have hind : ∀ d : ℕ, ∀ Q : ℝ[X], Q.natDegree ≤ d → Q.degree < n →
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * Q.eval x *
        (jacobiPoly ℝ α β n).eval x = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Q hQd hQn
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hdn : Q.natDegree < n := by rwa [natDegree_lt_iff_degree_lt hQ0]
        have hreg : ∀ k < Q.natDegree, (k : ℝ) + Q.natDegree + α + β + 1 ≠ 0 := by
          intro k hk
          have : (1 : ℝ) ≤ Q.natDegree := by exact_mod_cast (by omega : 1 ≤ Q.natDegree)
          linarith [Nat.cast_nonneg (α := ℝ) k]
        have hcne := coeff_jacobiPoly_self_ne_zero α β Q.natDegree hreg
        set c := Q.leadingCoeff / (jacobiPoly ℝ α β Q.natDegree).coeff Q.natDegree
        set R := Q - C c * jacobiPoly ℝ α β Q.natDegree
        have hQsplit : (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * Q.eval x *
              (jacobiPoly ℝ α β n).eval x) =
            (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * R.eval x * (jacobiPoly ℝ α β n).eval x +
              c * ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β Q.natDegree).eval x *
                (jacobiPoly ℝ α β n).eval x)) := by ext x; simp [R]; ring
        have hRint : IntervalIntegrable (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * R.eval x *
            (jacobiPoly ℝ α β n).eval x) volume (-1) 1 := by
          simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul hα hβ
            (f := fun x ↦ R.eval x * (jacobiPoly ℝ α β n).eval x)
            (R.continuous.mul (jacobiPoly ℝ α β n).continuous).continuousOn
        have hJint := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ
          Q.natDegree n).const_mul c
        have hR_le : R.natDegree ≤ Q.natDegree :=
          natDegree_sub_le_iff_left ((natDegree_C_mul_le _ _).trans
            (natDegree_jacobiPoly_le ℝ α β Q.natDegree)) |>.mpr le_rfl
        have hR_coeff : R.coeff Q.natDegree = 0 := by
          dsimp only [R, c]
          rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hcne, leadingCoeff, sub_self]
        have hR_int : ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * R.eval x *
            (jacobiPoly ℝ α β n).eval x = 0 := by
          by_cases hR0 : R = 0
          · simp [hR0]
          · have hR_lt : R.natDegree < Q.natDegree := lt_of_le_of_ne hR_le fun heq ↦
              leadingCoeff_ne_zero.mpr hR0 (by rw [leadingCoeff, heq]; exact hR_coeff)
            exact ih R.natDegree (hR_lt.trans_le hQd) R le_rfl
              (by rw [degree_eq_natDegree hR0]; exact WithBot.coe_lt_coe.mpr (hR_lt.trans hdn))
        rw [hQsplit, intervalIntegral.integral_add hRint hJint, hR_int, zero_add,
          intervalIntegral.integral_const_mul, integral_jacobiPoly_mul_eq_zero hα hβ hdn.ne,
          mul_zero]
  exact hind Q.natDegree Q le_rfl hQ

private lemma integral_jacobiWeight_mul_half_pow {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (a b : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ a * ((1 + x) / 2) ^ b =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (β + b + 1) (α + a + 1) := by
  have ha : 0 < β + b + 1 := by linarith [Nat.cast_nonneg (α := ℝ) b]
  have hb : 0 < α + a + 1 := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hsub := intervalIntegral.smul_integral_comp_mul_sub (a := (0 : ℝ)) (b := 1)
    (f := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ a * ((1 + x) / 2) ^ b) 2 1
  rw [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
  have hcon : ∫ t in (0 : ℝ)..1, (1 - (2 * t - 1)) ^ α * (1 + (2 * t - 1)) ^ β *
      ((1 - (2 * t - 1)) / 2) ^ a * ((1 + (2 * t - 1)) / 2) ^ b =
      2 ^ (α + β) * ∫ t in (0 : ℝ)..1, t ^ (β + b + 1 - 1) * (1 - t) ^ (α + a + 1 - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht0 : 0 < t := ht.1
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [show (1 : ℝ) - (2 * 1 - 1) = 0 by norm_num,
        show (1 : ℝ) + (2 * 1 - 1) = 2 by norm_num,
        show (1 : ℝ) - 1 = 0 by norm_num, zero_div, show (2 : ℝ) / 2 = 1 by norm_num,
        Real.one_rpow, one_pow, add_sub_cancel_right, mul_one]
      cases a with
      | zero =>
        simp only [pow_zero, mul_one, Nat.cast_zero, add_zero]
        by_cases hα0 : α = 0 <;> simp [hα0, Real.zero_rpow]
      | succ a' =>
        have ha' : α + ((a' + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
        rw [Real.zero_rpow ha', zero_pow (Nat.succ_ne_zero a')]; simp
    · have h1t : 0 < 1 - t := sub_pos.mpr ht1
      rw [show 1 - (2 * t - 1) = 2 * (1 - t) by ring, show 1 + (2 * t - 1) = 2 * t by ring,
        show 2 * (1 - t) / 2 = 1 - t by ring, show 2 * t / 2 = t by ring,
        Real.mul_rpow (by norm_num) h1t.le, Real.mul_rpow (by norm_num) ht0.le,
        add_sub_cancel_right, add_sub_cancel_right, Real.rpow_add ht0, Real.rpow_add h1t,
        Real.rpow_natCast, Real.rpow_natCast, Real.rpow_add two_pos]
      ring
  have h2 : (2 : ℝ) * 2 ^ (α + β) = 2 ^ (α + β + 1) := by
    rw [Real.rpow_add two_pos (α + β) 1, Real.rpow_one, mul_comm]
  rw [← hsub, hcon, TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  linear_combination ProbabilityTheory.beta (β + b + 1) (α + a + 1) * h2

private lemma integral_jacobiPoly_sq_general {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (n : ℕ) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 =
      Ring.choose (α + β + 2 * n) n * 2 ^ (α + β + 1) *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) / Real.Gamma (α + β + 2 * n + 2)) := by
  let P := jacobiPoly ℝ α β n
  let Q : ℝ[X] := ∑ j ∈ range n,
    C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
      (C (2 : ℝ)⁻¹ * (X - 1)) ^ j
  have hP_eq : P = Q + C (Ring.choose (α + β + 2 * n) n) * (C (2 : ℝ)⁻¹ * (X - 1)) ^ n := by
    dsimp only [P, Q]; rw [jacobiPoly_eq_sum_sub_one, sum_range_succ, Nat.sub_self,
      Ring.choose_zero_right, one_mul, show (n : ℝ) + α + β + n = α + β + 2 * n by ring]
  have hQ_deg : Q.degree < (n : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj ↦ ?_)
    refine (degree_mul_le_of_le degree_C_le (degree_half_linear_pow_le (1 : ℝ) j)).trans_lt ?_
    rw [zero_add]; exact WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  have hsplit : (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * (P.eval x) ^ 2) =
      (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * Q.eval x * P.eval x +
        (-1 : ℝ) ^ n * Ring.choose (α + β + 2 * n) n *
          ((1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ n * P.eval x)) := by
    ext x
    have hPx : P.eval x = Q.eval x + Ring.choose (α + β + 2 * n) n *
        ((-1 : ℝ) ^ n * ((1 - x) / 2) ^ n) := by
      rw [hP_eq, eval_add, eval_mul, eval_C, eval_pow, eval_mul, eval_C, eval_sub, eval_X, eval_one,
        show (2 : ℝ)⁻¹ * (x - 1) = -((1 - x) / 2) by ring, neg_pow]
    rw [hPx]; ring
  have hintQ : IntervalIntegrable (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * Q.eval x * P.eval x)
      volume (-1) 1 := by
    simpa [mul_assoc] using intervalIntegrable_jacobiWeight_mul hα hβ
      (f := fun x ↦ Q.eval x * P.eval x) (Q.continuous.mul P.continuous).continuousOn
  have hintN : IntervalIntegrable (fun x ↦ (-1 : ℝ) ^ n * Ring.choose (α + β + 2 * n) n *
      ((1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ n * P.eval x)) volume (-1) 1 := by
    simpa [mul_assoc] using (intervalIntegrable_jacobiWeight_mul hα hβ
      (f := fun x ↦ ((1 - x) / 2) ^ n * P.eval x)
      (((continuous_const.sub continuous_id).div_const 2 |>.pow n).mul
        P.continuous).continuousOn).const_mul ((-1 : ℝ) ^ n * Ring.choose (α + β + 2 * n) n)
  rw [hsplit, intervalIntegral.integral_add hintQ hintN,
    integral_jacobiWeight_mul_poly_eq_zero hα hβ n hQ_deg, zero_add,
    intervalIntegral.integral_const_mul]
  have hsum : (fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ n * P.eval x) =
      (fun x ↦ ∑ k ∈ range (n + 1),
        ((-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          ((1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ (2 * n - k) * ((1 + x) / 2) ^ k)) := by
    ext x; simp only [P, jacobiPoly_def, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
    rw [show (2 : ℝ)⁻¹ * (x - 1) = -((1 - x) / 2) by ring,
      show (2 : ℝ)⁻¹ * (x + 1) = (1 + x) / 2 by ring, neg_pow,
      show 2 * n - k = n + (n - k) by omega, pow_add]; ring
  rw [hsum, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul]
    have hterm : ∀ k ∈ range (n + 1),
        (-1 : ℝ) ^ n *
            ((-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
          ∫ x in (-1 : ℝ)..1,
            (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ (2 * n - k) * ((1 + x) / 2) ^ k =
        (2 ^ (α + β + 1) * (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
            Real.Gamma (α + β + 2 * n + 2))) *
          ((-1 : ℝ) ^ k * Ring.choose (α + n) k * Ring.choose ((α + n) + (n - k)) (n - k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hk2n : k ≤ 2 * n := by omega
      have hfn : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
      have hΓβ := choose_mul_gamma (r := β + n) (s := β + k + 1) (m := n - k)
        (by rw [Nat.cast_sub hkn]; ring)
        (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) m])
      rw [show β + k + 1 + ((n - k : ℕ) : ℝ) = n + β + 1 by
        rw [Nat.cast_sub hkn]; ring] at hΓβ
      have hΓα := choose_mul_gamma (r := (α + n) + (n - k)) (s := (n : ℝ) + α + 1)
        (m := n - k) (by rw [Nat.cast_sub hkn]; ring)
        (fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m])
      rw [show (n : ℝ) + α + 1 + ((n - k : ℕ) : ℝ) = α + ((2 * n - k : ℕ) : ℝ) + 1 by
        rw [Nat.cast_sub hkn, Nat.cast_sub hk2n]; push_cast; ring] at hΓα
      have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
        rw [← pow_add, show n + (n - k) = k + 2 * (n - k) by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, mul_one]
      rw [integral_jacobiWeight_mul_half_pow hα hβ (2 * n - k) k, ProbabilityTheory.beta,
        show β + k + 1 + (α + ((2 * n - k : ℕ) : ℝ) + 1) = α + β + 2 * n + 2 by
          rw [Nat.cast_sub hk2n]; push_cast; ring]
      have hΓα' : Real.Gamma (α + ((2 * n - k : ℕ) : ℝ) + 1) =
          Real.Gamma (n + α + 1) * ((n - k)! : ℝ) *
            Ring.choose ((α + n) + (n - k)) (n - k) := by
        field_simp [hfn] at hΓα ⊢; linear_combination -hΓα
      calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k *
              Ring.choose (β + n) (n - k)) *
            (2 ^ (α + β + 1) * (Real.Gamma (β + k + 1) * Real.Gamma (α + ↑(2 * n - k) + 1) /
              Real.Gamma (α + β + 2 * n + 2)))
          = (((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) * Ring.choose (α + n) k * 2 ^ (α + β + 1)) *
              ((Ring.choose (β + n) (n - k) * Real.Gamma (β + k + 1)) *
                Real.Gamma (α + ↑(2 * n - k) + 1)) / Real.Gamma (α + β + 2 * n + 2) := by ring
        _ = ((-1 : ℝ) ^ k * Ring.choose (α + n) k * 2 ^ (α + β + 1)) *
              ((Real.Gamma (n + β + 1) / ((n - k)! : ℝ)) * (Real.Gamma (n + α + 1) *
                ((n - k)! : ℝ) * Ring.choose ((α + n) + (n - k)) (n - k))) /
              Real.Gamma (α + β + 2 * n + 2) := by rw [hpow, hΓβ, hΓα']
        _ = _ := by field_simp [hfn]
    calc (-1 : ℝ) ^ n * Ring.choose (α + β + 2 * n) n * ∑ k ∈ range (n + 1),
          (-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k) *
            ∫ x in (-1 : ℝ)..1,
              (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ (2 * n - k) * ((1 + x) / 2) ^ k
        = Ring.choose (α + β + 2 * n) n * ∑ k ∈ range (n + 1),
            (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k *
              Ring.choose (β + n) (n - k)) *
              ∫ x in (-1 : ℝ)..1,
                (1 - x) ^ α * (1 + x) ^ β * ((1 - x) / 2) ^ (2 * n - k) * ((1 + x) / 2) ^ k := by
            rw [mul_sum, mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
      _ = Ring.choose (α + β + 2 * n) n * ∑ k ∈ range (n + 1),
            (2 ^ (α + β + 1) * (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
              Real.Gamma (α + β + 2 * n + 2))) *
              ((-1 : ℝ) ^ k * Ring.choose (α + n) k *
                Ring.choose ((α + n) + (n - k)) (n - k)) := by
            rw [sum_congr rfl hterm]
      _ = _ := by
          rw [← mul_sum, sum_neg_one_pow_choose_mul_choose (α + n) n, mul_one]; ring
  · intro k _
    have hcont : ContinuousOn (fun x : ℝ ↦ ((1 - x) / 2) ^ (2 * n - k) * ((1 + x) / 2) ^ k)
        (Set.Icc (-1) 1) :=
      (((continuous_const.sub continuous_id).div_const 2 |>.pow (2 * n - k)).mul
        ((continuous_const.add continuous_id).div_const 2 |>.pow k)).continuousOn
    simpa [mul_assoc] using (intervalIntegrable_jacobiWeight_mul hα hβ hcont).const_mul
      ((-1 : ℝ) ^ (n - k) * Ring.choose (α + n) k * Ring.choose (β + n) (n - k))

/-- Exact `L²` squared norm at degree `n = 0` on `[-1, 1]`, valid unconditionally for `-1 < α`
and `-1 < β` (including at `α + β + 1 = 0`). -/
theorem integral_jacobiPoly_zero_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β 0).eval x) ^ 2 =
      2 ^ (α + β + 1) * ProbabilityTheory.beta (α + 1) (β + 1) := by
  simpa [jacobiPoly_zero, ProbabilityTheory.beta_comm] using
    integral_jacobiWeight_mul_half_pow hα hβ 0 0

/-- Exact `L²` squared norm of `jacobiPoly ℝ α β n` on `[-1, 1]` for `-1 < α`, `-1 < β`, and
`n ≠ 0 ∨ α + β + 1 ≠ 0`. -/
theorem integral_jacobiPoly_sq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ)
    (hn : n ≠ 0 ∨ α + β + 1 ≠ 0) :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 =
      2 ^ (α + β + 1) / (2 * n + α + β + 1) *
        (Real.Gamma (n + α + 1) * Real.Gamma (n + β + 1) /
          (Real.Gamma (n + α + β + 1) * (n ! : ℝ))) := by
  rw [integral_jacobiPoly_sq_general hα hβ n]
  have hreg : ∀ m : ℕ, (n : ℝ) + α + β + 1 ≠ -(m : ℝ) := by
    intro m hm
    rcases hn with hn0 | hne0
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · cases m with
      | zero =>
        rcases eq_or_ne n 0 with rfl | hn0
        · exact hne0 (by simpa using hm)
        · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
          linarith
      | succ m' =>
        push_cast at hm; linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m']
  have h2n : (2 : ℝ) * n + α + β + 1 ≠ 0 := by
    rcases hn with hn0 | hne0
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith
    · intro h0; rcases eq_or_ne n 0 with rfl | hn0
      · exact hne0 (by simpa using h0)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
        linarith
  have hΓ_n : Real.Gamma ((n : ℝ) + α + β + 1) ≠ 0 := Real.Gamma_ne_zero hreg
  have hΓ_2n : Real.Gamma (α + β + 2 * n + 1) ≠ 0 := by
    refine Real.Gamma_ne_zero fun m hm ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · exact hreg m (by simpa using hm)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hΓ_step : Real.Gamma (α + β + 2 * n + 2) =
      (2 * n + α + β + 1) * Real.Gamma (α + β + 2 * n + 1) := by
    rw [show α + β + 2 * (n : ℝ) + 2 = (α + β + 2 * n + 1) + 1 by ring,
      Real.Gamma_add_one (fun h ↦ h2n (by linear_combination h))]; ring
  have hch := choose_mul_gamma (r := α + β + 2 * n) (s := (n : ℝ) + α + β + 1) (m := n)
    (by ring) hreg
  rw [show (n : ℝ) + α + β + 1 + n = α + β + 2 * n + 1 by ring] at hch
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hch' : Ring.choose (α + β + 2 * n) n =
      Real.Gamma (α + β + 2 * n + 1) / ((n ! : ℝ) * Real.Gamma ((n : ℝ) + α + β + 1)) := by
    field_simp [hfac_ne, hΓ_n] at hch ⊢; linear_combination hch
  rw [hΓ_step, hch']
  field_simp [h2n, hΓ_n, hΓ_2n, hfac_ne]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Legendre degree-one specialization `P_1^{(0, 0)}(X) = X` and nonzero squared norm `2 / 3`. -/
theorem jacobiPoly_legendre_one_norm :
    jacobiPoly ℝ 0 0 1 = X ∧
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
        ((jacobiPoly ℝ 0 0 1).eval x) ^ 2 = 2 / 3 ∧
      ∫ x in (-1 : ℝ)..1, (1 - x) ^ (0 : ℝ) * (1 + x) ^ (0 : ℝ) *
        (jacobiPoly ℝ 0 0 0).eval x * (jacobiPoly ℝ 0 0 1).eval x = 0 := by
  refine ⟨by rw [jacobiPoly_one]; norm_num, ?_,
    integral_jacobiPoly_mul_eq_zero (by norm_num) (by norm_num) Nat.zero_ne_one⟩
  rw [integral_jacobiPoly_sq (by norm_num) (by norm_num) 1 (Or.inl Nat.one_ne_zero)]
  norm_num [Real.Gamma_nat_eq_factorial, show (2 : ℝ) + 1 = 3 by norm_num]

/-- Chebyshev weight `α = β = -1/2` at `n = 0` (`α + β + 1 = 0`) has `L²` squared norm `π`. -/
theorem jacobiPoly_chebyshev_zero_norm :
    ∫ x in (-1 : ℝ)..1, (1 - x) ^ (-(1 / 2 : ℝ)) * (1 + x) ^ (-(1 / 2 : ℝ)) *
      ((jacobiPoly ℝ (-(1 / 2)) (-(1 / 2)) 0).eval x) ^ 2 = Real.pi := by
  rw [integral_jacobiPoly_zero_sq (by norm_num) (by norm_num), ProbabilityTheory.beta]
  norm_num [Real.Gamma_one_half_eq, Real.Gamma_one]
  exact Real.mul_self_sqrt Real.pi_pos.le

/-- Sharpness of the `α + 1 + k ≠ 0` guard in `jacobiPoly_eval_eq_ordinaryHypergeometric`. -/
theorem jacobiPoly_eval_eq_ordinaryHypergeometric_sharpness :
    (jacobiPoly ℝ (-1) 0 1).eval 0 ≠ Ring.choose ((-1 : ℝ) + 1) 1 *
      ordinaryHypergeometric (-(1 : ℝ)) ((1 : ℝ) + (-1) + 0 + 1)
        ((-1 : ℝ) + 1) ((1 - 0) / 2) := by
  rw [jacobiPoly_one]
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add]
  norm_num [Ring.choose_one_right]

end RealOrthogonality

end Polynomial

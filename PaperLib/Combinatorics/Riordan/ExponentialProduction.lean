module

public import PaperLib.Combinatorics.Riordan.Exponential
public import PaperLib.LinearAlgebra.Matrix.RowFinite
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.SubstInv

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Exponential Riordan Production Matrices and Exponential AZ Matrices

General exponential Riordan matrices `PowerSeries.expRiordanMatrix F G` over commutative
`ℚ`-algebras (without unit restrictions on `F(0)` or `[X¹] G`), the Exponential Fundamental
Theorem of Riordan Arrays (FTERA), general composition of exponential Riordan arrays, the
binomial row-generating formula, exponential AZ matrices `Matrix.expAZMatrix a z` over arbitrary
commutative rings, formal ODE existence and uniqueness, the production-matrix characterization of
exponential Riordan arrays, and binomial conjugation of exponential AZ matrices.

All results are proved under standard Lean axioms.

## Main declarations

* General exponential Riordan matrices: `PowerSeries.expRiordanMatrix`,
  `PowerSeries.expRiordanMatrix_weightedBinomial`, `PowerSeries.expRiordanMatrix_finMulVec_apply`,
  `PowerSeries.expRiordanMatrix_finMulVec_egf`, `PowerSeries.expRiordanMatrix_finMul`,
  `PowerSeries.expRiordanMatrix_finMul_weightedBinomial`.
* Exponential AZ matrices: `Matrix.expAZMatrix`, `Matrix.isLowerHessenbergInf_expAZMatrix`,
  `Matrix.expAZMatrix_add`, `Matrix.map_expAZMatrix`, `Matrix.expAZMatrix_eq_diag_toeplitz`,
  `PowerSeries.expAZSeries`.
* Formal ODEs and production-matrix characterization: `PowerSeries.existsUnique_deriv_eq_subst`,
  `PowerSeries.existsUnique_deriv_eq_mul`, `PowerSeries.existsUnique_deriv_eq_mul_subst`,
  `PowerSeries.shiftUp_finMul_expRiordanMatrix_iff`,
  `PowerSeries.deriv_eq_subst_iff_eq_subst_substInvOfIsUnit`,
  `PowerSeries.expRiordanMatrix_prodMatrix_eq_expAZ_iff`,
  `PowerSeries.isExpRiordan_iff_prodMatrix_eq_expAZ`.
* Binomial conjugation of exponential AZ matrices:
  `Matrix.weightedBinomial_neg_finMul_expAZMatrix_finMul`,
  `Matrix.ltInv_weightedBinomial_finMul_expAZMatrix_finMul`.
-/

public section

open scoped PowerSeries

universe u v

/-! ### 1. General Exponential Riordan Matrices, FTERA, and Composition -/

namespace PowerSeries

section GeneralExpRiordan

variable {R : Type u} [CommRing R] [Algebra ℚ R]

private lemma natCast_factorial_mul_inv (n : ℕ) :
    (n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
  have hq : (n.factorial : ℚ) * (1 / (n.factorial : ℚ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_one]

private lemma natCast_factorial_cancel {n : ℕ} {x y : R}
    (h : (n.factorial : R) * x = (n.factorial : R) * y) : x = y := by
  have hmul := congrArg (algebraMap ℚ R (1 / (n.factorial : ℚ)) * ·) h
  simpa only [← mul_assoc, mul_comm (algebraMap ℚ R _) (n.factorial : R),
    natCast_factorial_mul_inv, one_mul] using hmul

private lemma natCast_succ_mul_inv (n : ℕ) :
    ((n : R) + 1) * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) = 1 := by
  have hq : ((n + 1 : ℕ) : ℚ) * (1 / ((n + 1 : ℕ) : ℚ)) = 1 :=
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_one]

private lemma natCast_succ_cancel {n : ℕ} {x y : R}
    (h : x * ((n : R) + 1) = y * ((n : R) + 1)) : x = y := by
  have hmul := congrArg (· * algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ))) h
  simpa only [mul_assoc, natCast_succ_mul_inv, mul_one] using hmul

private lemma rat_factorial_div_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) =
      ((n.choose k * (n - k).factorial : ℕ) : R) := by
  have hfac : (n.factorial : ℚ) =
      (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hq : (n.factorial : ℚ) * (1 / (k.factorial : ℚ)) =
      ((n.choose k * (n - k).factorial : ℕ) : ℚ) := by
    rw [hfac, Nat.cast_mul]; field_simp [hk0]
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_natCast]

private lemma rat_factorial_div_factorial_mul_choose {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) = (n.choose k : R) := by
  rw [rat_factorial_div_factorial hk, Nat.cast_mul, mul_assoc, natCast_factorial_mul_inv, mul_one]

/-- The infinite exponential Riordan matrix $R[F, G]$ with `(n, k)`-entry
`(n! / k!) * [Xⁿ](F * G ^ k)`, defined without unit restrictions on `F(0)` or `[X¹] G`. -/
noncomputable def expRiordanMatrix (F G : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.of (expRiordanEntry F G)

/-- Definitional equation for `PowerSeries.expRiordanMatrix`. -/
theorem expRiordanMatrix_def (F G : R⟦X⟧) :
    expRiordanMatrix F G = Matrix.of (expRiordanEntry F G) := by rfl

/-- Entrywise evaluation of `PowerSeries.expRiordanMatrix`. -/
@[simp]
theorem expRiordanMatrix_apply (F G : R⟦X⟧) (n k : ℕ) :
    expRiordanMatrix F G n k = expRiordanEntry F G n k := by rfl

/-- `PowerSeries.expRiordanMatrix F G` is lower-triangular when `constantCoeff G = 0`. -/
theorem isLowerTriangular_expRiordanMatrix (F : R⟦X⟧) {G : R⟦X⟧} (hG : constantCoeff G = 0) :
    (expRiordanMatrix F G).IsLowerTriangular :=
  fun _ _ hij ↦ expRiordanEntry_eq_zero_of_lt hG (OrderDual.toDual_lt_toDual.mp hij)

/-- `PowerSeries.expRiordanMatrix F G` is row-finite when `constantCoeff G = 0`. -/
theorem isRowFinite_expRiordanMatrix (F : R⟦X⟧) {G : R⟦X⟧} (hG : constantCoeff G = 0) :
    (expRiordanMatrix F G).IsRowFinite :=
  (isLowerTriangular_expRiordanMatrix F hG).isRowFinite

/-- Diagonal entries of `PowerSeries.expRiordanMatrix F G` when `constantCoeff G = 0`. -/
theorem expRiordanMatrix_diag (F : R⟦X⟧) {G : R⟦X⟧} (hG : constantCoeff G = 0) (n : ℕ) :
    expRiordanMatrix F G n n = constantCoeff F * coeff 1 G ^ n :=
  expRiordanEntry_diag F hG n

/-- Column `0` of `PowerSeries.expRiordanMatrix F G`. -/
theorem expRiordanMatrix_zero_col (F G : R⟦X⟧) (n : ℕ) :
    expRiordanMatrix F G n 0 = (n.factorial : R) * coeff n F :=
  expRiordanEntry_zero_right F G n

/-- The exponential Riordan matrix `R[1, X]` is the identity matrix. -/
theorem expRiordanMatrix_one_X :
    expRiordanMatrix (1 : R⟦X⟧) (X : R⟦X⟧) = 1 := by
  ext n k
  simp only [expRiordanMatrix_apply, expRiordanEntry_def, one_mul, coeff_X_pow, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [mul_one, natCast_factorial_mul_inv]
  · simp

private lemma coeff_exp_subst_C_mul_X (ξ : R) (m : ℕ) :
    coeff m ((exp R).subst (C ξ * X)) = algebraMap ℚ R (1 / (m.factorial : ℚ)) * ξ ^ m := by
  have h0 : constantCoeff (C ξ * (X : R⟦X⟧)) = 0 := by simp
  rw [coeff_subst_eq_sum_range (exp R) h0 m, Finset.sum_eq_single m]
  · rw [coeff_exp, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    simp [smul_eq_mul]
  · intro k _ hkm
    rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
    simp [Ne.symm hkm]
  · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

/-- The weighted binomial matrix $B_{\xi, 1}$ is the exponential Riordan matrix
`R[exp(ξ X), X]`. -/
theorem expRiordanMatrix_weightedBinomial (ξ : R) :
    expRiordanMatrix ((exp R).subst (C ξ * X)) X = Matrix.weightedBinomial ξ 1 := by
  ext n k
  rw [expRiordanMatrix_apply, expRiordanEntry_def, coeff_mul_X_pow', Matrix.weightedBinomial_apply,
    one_pow, mul_one]
  split_ifs with hk
  · rw [coeff_exp_subst_C_mul_X]
    have h := rat_factorial_div_factorial_mul_choose (R := R) hk
    linear_combination ξ ^ (n - k) * h
  · rw [mul_zero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero, mul_zero]

/-- Entrywise Exponential Fundamental Theorem of Riordan Arrays (FTERA) for general exponential
Riordan matrices: `(R[F, G] · b)_n = n! * [Xⁿ](F * h(G))` where `h = ∑ k, (b k / k!) X^k`. -/
theorem expRiordanMatrix_finMulVec_apply (F : R⟦X⟧) {G : R⟦X⟧} (hG : constantCoeff G = 0)
    (b : ℕ → R) (n : ℕ) :
    (expRiordanMatrix F G).finMulVec b n =
      (n.factorial : R) * coeff n
        (F * (mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * b k).subst G) := by
  rw [Matrix.finMulVec_eq_ltMulVec_of_isLowerTriangular (isLowerTriangular_expRiordanMatrix F hG),
    Matrix.ltMulVec_apply]
  exact sum_expRiordanEntry_mul F hG b n

/-- Generating-function form of the Exponential Fundamental Theorem of Riordan Arrays (FTERA):
the exponential generating series of `R[F, G].finMulVec b` equals `F * h(G)`. -/
theorem expRiordanMatrix_finMulVec_egf (F : R⟦X⟧) {G : R⟦X⟧} (hG : constantCoeff G = 0)
    (b : ℕ → R) :
    mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * (expRiordanMatrix F G).finMulVec b n) =
      F * (mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * b k).subst G := by
  ext n
  rw [coeff_mk, expRiordanMatrix_finMulVec_apply F hG b n, ← mul_assoc,
    mul_comm (algebraMap ℚ R _) (n.factorial : R), natCast_factorial_mul_inv, one_mul]

/-- Product of two general exponential Riordan matrices:
`R[F₁, G₁] * R[F₂, G₂] = R[F₁ * F₂(G₁), G₂(G₁)]`, requiring only `G₁(0) = 0`. -/
theorem expRiordanMatrix_finMul (F₁ F₂ : R⟦X⟧) {G₁ : R⟦X⟧} (hG₁ : constantCoeff G₁ = 0)
    (G₂ : R⟦X⟧) :
    (expRiordanMatrix F₁ G₁).finMul (expRiordanMatrix F₂ G₂) =
      expRiordanMatrix (F₁ * F₂.subst G₁) (G₂.subst G₁) := by
  have hSubst : HasSubst G₁ := .of_constantCoeff_zero' hG₁
  ext n k
  rw [Matrix.finMul_eq_ltMul_of_isLowerTriangular (isLowerTriangular_expRiordanMatrix F₁ hG₁),
    Matrix.ltMul_apply]
  simp only [expRiordanMatrix_apply]
  have hf := sum_expRiordanEntry_mul_coeff F₁ hG₁ (F₂ * G₂ ^ k) n
  have hcol : ∀ j : ℕ, expRiordanEntry F₂ G₂ j k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((j.factorial : R) * coeff j (F₂ * G₂ ^ k)) :=
    fun j ↦ by rw [expRiordanEntry_def]; ring
  calc
    ∑ j ∈ Finset.range (n + 1), expRiordanEntry F₁ G₁ n j * expRiordanEntry F₂ G₂ j k
      = algebraMap ℚ R (1 / (k.factorial : ℚ)) * ∑ j ∈ Finset.range (n + 1),
          expRiordanEntry F₁ G₁ n j * ((j.factorial : R) * coeff j (F₂ * G₂ ^ k)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcol j]; ring
    _ = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          ((n.factorial : R) * coeff n (F₁ * (F₂ * G₂ ^ k).subst G₁)) := by rw [hf]
    _ = expRiordanEntry (F₁ * F₂.subst G₁) (G₂.subst G₁) n k := by
          rw [expRiordanEntry_def, subst_mul hSubst, subst_pow hSubst, mul_assoc F₁]; ring

/-- Binomial row-generating matrix of an exponential Riordan array:
`R[F, G] * B_{ξ, 1} = R[exp(ξ G) * F, G]`. -/
theorem expRiordanMatrix_finMul_weightedBinomial (F : R⟦X⟧) {G : R⟦X⟧}
    (hG : constantCoeff G = 0) (ξ : R) :
    (expRiordanMatrix F G).finMul (Matrix.weightedBinomial ξ 1) =
      expRiordanMatrix ((exp R).subst (C ξ * G) * F) G := by
  have hSubstG : HasSubst G := .of_constantCoeff_zero' hG
  have hSubstX : HasSubst (C ξ * (X : R⟦X⟧)) := .of_constantCoeff_zero' (by simp)
  rw [← expRiordanMatrix_weightedBinomial ξ, expRiordanMatrix_finMul F _ hG X,
    subst_X hSubstG, subst_comp_subst_apply hSubstX hSubstG, subst_mul hSubstG,
    subst_C, subst_X hSubstG, mul_comm F]
  rfl

end GeneralExpRiordan

end PowerSeries

/-! ### 2. Exponential AZ Matrices -/

namespace Matrix

section ExpAZBasic

variable {R : Type u} {S : Type v}

/-- The exponential AZ matrix `EAZ(a, z)` over an arbitrary commutative ring `R`, defined without
division by
`EAZ(a, z)_{n, k} = C(n, k) (n - k)! (z_{n - k} + k a_{n - k + 1})` for `k ≤ n`,
`a_0` for `k = n + 1`, and `0` for `k > n + 1`. -/
def expAZMatrix [CommRing R] (a z : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦
    if k ≤ n then
      ((n.choose k * (n - k).factorial : ℕ) : R) * (z (n - k) + (k : R) * a (n - k + 1))
    else if k = n + 1 then a 0
    else 0

/-- Definitional equation for `Matrix.expAZMatrix`. -/
theorem expAZMatrix_def [CommRing R] (a z : ℕ → R) :
    expAZMatrix a z = Matrix.of fun n k ↦
      if k ≤ n then
        ((n.choose k * (n - k).factorial : ℕ) : R) * (z (n - k) + (k : R) * a (n - k + 1))
      else if k = n + 1 then a 0
      else 0 := by rfl

/-- Entrywise evaluation of `Matrix.expAZMatrix`. -/
@[simp]
theorem expAZMatrix_apply [CommRing R] (a z : ℕ → R) (n k : ℕ) :
    expAZMatrix a z n k =
      if k ≤ n then
        ((n.choose k * (n - k).factorial : ℕ) : R) * (z (n - k) + (k : R) * a (n - k + 1))
      else if k = n + 1 then a 0
      else 0 := by rfl

/-- First superdiagonal entry of `Matrix.expAZMatrix`: `EAZ(a, z)_{n, n + 1} = a 0`. -/
theorem expAZMatrix_superdiag [CommRing R] (a z : ℕ → R) (n : ℕ) :
    expAZMatrix a z n (n + 1) = a 0 := by
  simp

/-- Main diagonal entry of `Matrix.expAZMatrix`: `EAZ(a, z)_{n, n} = z 0 + n * a 1`. -/
theorem expAZMatrix_diag [CommRing R] (a z : ℕ → R) (n : ℕ) :
    expAZMatrix a z n n = z 0 + (n : R) * a 1 := by
  simp

/-- Every exponential AZ matrix is lower-Hessenberg. -/
theorem isLowerHessenbergInf_expAZMatrix [CommRing R] (a z : ℕ → R) :
    (expAZMatrix a z).IsLowerHessenbergInf := by
  rw [isLowerHessenbergInf_iff]
  intro n k hnk
  rw [expAZMatrix_apply]
  have h1 : ¬ k ≤ n := by omega
  have h2 : k ≠ n + 1 := by omega
  simp [h1, h2]

/-- Every exponential AZ matrix is row-finite. -/
theorem isRowFinite_expAZMatrix [CommRing R] (a z : ℕ → R) :
    (expAZMatrix a z).IsRowFinite :=
  (isLowerHessenbergInf_expAZMatrix a z).isRowFinite

/-- Additivity of `Matrix.expAZMatrix` in its parameter sequences `(a, z)`. -/
theorem expAZMatrix_add [CommRing R] (a₁ a₂ z₁ z₂ : ℕ → R) :
    expAZMatrix (a₁ + a₂) (z₁ + z₂) = expAZMatrix a₁ z₁ + expAZMatrix a₂ z₂ := by
  ext n k
  simp only [expAZMatrix_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

/-- Entrywise application of a ring homomorphism commutes with `Matrix.expAZMatrix`. -/
theorem map_expAZMatrix [CommRing R] [CommRing S] (f : R →+* S) (a z : ℕ → R) :
    (expAZMatrix a z).map f = expAZMatrix (f ∘ a) (f ∘ z) := by
  ext n k
  simp only [Matrix.map_apply, expAZMatrix_apply, Function.comp_apply]
  split_ifs <;> simp

end ExpAZBasic

section ExpAZToeplitz

variable {R : Type u} [CommRing R] [Algebra ℚ R]

private lemma rat_factorial_div_factorial_pred {n m : ℕ} (hm : m + 1 ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (1 / (m.factorial : ℚ)) =
      ((n.choose (m + 1) * (n - (m + 1)).factorial : ℕ) : R) * ((m + 1 : ℕ) : R) := by
  have hfac : (n.factorial : ℚ) =
      (n.choose (m + 1) : ℚ) * ((m + 1).factorial : ℚ) * ((n - (m + 1)).factorial : ℚ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hm).symm
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * (m.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hq : (n.factorial : ℚ) * (1 / (m.factorial : ℚ)) =
      ((n.choose (m + 1) * (n - (m + 1)).factorial : ℕ) : ℚ) * ((m + 1 : ℕ) : ℚ) := by
    rw [hfac, hm1, Nat.cast_mul]; field_simp [hm0]
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_mul, map_natCast, map_natCast]

omit [Algebra ℚ R] in
private lemma diag_finMul_apply (d : ℕ → R) (M : Matrix ℕ ℕ R) (n k : ℕ) :
    ((diagonal d).finMul M) n k = d n * M n k := by
  rw [finMul_eq_sum_range_of_rowFinite (N := n + 1) (fun j hj ↦ diagonal_apply_ne d (by omega)),
    Finset.sum_eq_single n]
  · simp
  · intro j _ hjn; simp [diagonal_apply_ne d hjn.symm]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

omit [Algebra ℚ R] in
private lemma finMul_diag_apply (M : Matrix ℕ ℕ R) (d : ℕ → R) (n k : ℕ) :
    (M.finMul (diagonal d)) n k = M n k * d k := by
  rw [finMul_eq_sum_range_of_colFinite (N := k + 1) (fun j hj ↦ diagonal_apply_ne d (by omega)),
    Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [diagonal_apply_ne d hjk]
  · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private lemma diag_finMul_diag_inv :
    (diagonal fun n : ℕ ↦ algebraMap ℚ R (1 / (n.factorial : ℚ))).finMul
      (diagonal fun n : ℕ ↦ (n.factorial : R)) = 1 := by
  ext n k
  rw [diag_finMul_apply]
  by_cases h : n = k
  · subst h
    rw [diagonal_apply_eq, one_apply_eq, mul_comm, PowerSeries.natCast_factorial_mul_inv]
  · rw [diagonal_apply_ne _ h, mul_zero, one_apply_ne h]

/-- Over a commutative `ℚ`-algebra, `Matrix.expAZMatrix a z` admits the factorial-conjugated
Toeplitz decomposition
`EAZ(a, z) = D * T(z) * D⁻¹ + (D * T(a) * D⁻¹) * Δ`,
where `D = diag(n!)` and `D⁻¹ = diag(1 / n!)`. -/
theorem expAZMatrix_eq_diag_toeplitz (a z : ℕ → R) :
    let D : Matrix ℕ ℕ R := diagonal fun n ↦ (n.factorial : R)
    let Dinv : Matrix ℕ ℕ R := diagonal fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ))
    expAZMatrix a z =
      D.finMul ((lowerToeplitzInf z).finMul Dinv) +
        (D.finMul ((lowerToeplitzInf a).finMul Dinv)).finMul shiftUp := by
  intro D Dinv
  ext n k
  rw [expAZMatrix_apply, Matrix.add_apply, diag_finMul_apply, finMul_diag_apply,
    finMul_shiftUp_apply]
  cases k with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, one_mul,
      Nat.cast_zero, zero_mul, add_zero, lowerToeplitzInf_apply, Nat.factorial_zero, Nat.cast_one,
      div_one, map_one, mul_one]
  | succ m =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel,
      diag_finMul_apply, finMul_diag_apply, lowerToeplitzInf_apply, lowerToeplitzInf_apply]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have h1 : m + 1 ≤ n := hlt
      have h2 : m ≤ n := Nat.le_of_lt hlt
      have hsub : n - m = n - (m + 1) + 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub]
      have hz := PowerSeries.rat_factorial_div_factorial (R := R) h1
      have ha := rat_factorial_div_factorial_pred (R := R) h1
      linear_combination z (n - (m + 1)) * (-hz) + a (n - (m + 1) + 1) * (-ha)
    · simp only [Nat.not_succ_le_self, ↓reduceIte, le_rfl, Nat.sub_self, zero_mul, mul_zero,
        zero_add]
      rw [mul_comm (a 0), ← mul_assoc, PowerSeries.natCast_factorial_mul_inv, one_mul]
    · have h1 : ¬ m + 1 ≤ n := by omega
      have h2 : m ≠ n := by omega
      have h3 : ¬ m ≤ n := by omega
      simp [h1, h2, h3]

end ExpAZToeplitz

end Matrix

namespace PowerSeries

section ExpAZSeries

variable {R : Type u} [CommRing R]

/-- The exponential AZ matrix `EAZ(A, Z)` associated to formal power series `A, Z ∈ R⟦X⟧`. -/
noncomputable def expAZSeries (A Z : R⟦X⟧) : Matrix ℕ ℕ R :=
  Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z)

/-- Definitional equation for `PowerSeries.expAZSeries`. -/
theorem expAZSeries_def (A Z : R⟦X⟧) :
    expAZSeries A Z = Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z) := by rfl

/-- Entrywise evaluation of `PowerSeries.expAZSeries`. -/
@[simp]
theorem expAZSeries_apply (A Z : R⟦X⟧) (n k : ℕ) :
    expAZSeries A Z n k = Matrix.expAZMatrix (fun m ↦ coeff m A) (fun m ↦ coeff m Z) n k := by rfl

/-- Every `PowerSeries.expAZSeries A Z` is lower-Hessenberg. -/
theorem isLowerHessenbergInf_expAZSeries (A Z : R⟦X⟧) :
    (expAZSeries A Z).IsLowerHessenbergInf :=
  Matrix.isLowerHessenbergInf_expAZMatrix _ _

/-- Every `PowerSeries.expAZSeries A Z` is row-finite. -/
theorem isRowFinite_expAZSeries (A Z : R⟦X⟧) :
    (expAZSeries A Z).IsRowFinite :=
  Matrix.isRowFinite_expAZMatrix _ _

end ExpAZSeries

/-! ### 3. Formal ODEs and Production Matrices of Exponential Riordan Arrays -/

section FormalODE

variable {R : Type u} [CommRing R] [Algebra ℚ R]

private noncomputable def substODESeq (A : R⟦X⟧) : ℕ → R
  | 0 => 0
  | n + 1 =>
      algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
        coeff n (A.subst (mk fun j ↦ if _ : j < n + 1 then substODESeq A j else 0))

private lemma substODESeq_zero (A : R⟦X⟧) : substODESeq A 0 = 0 := by
  rw [substODESeq]

private lemma substODESeq_succ (A : R⟦X⟧) (n : ℕ) :
    substODESeq A (n + 1) =
      algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
        coeff n (A.subst (mk fun j ↦ if j < n + 1 then substODESeq A j else 0)) := by
  rw [substODESeq]; rfl

omit [Algebra ℚ R] in
private lemma coeff_subst_congr_of_lt {A G₁ G₂ : R⟦X⟧} (hG₁ : constantCoeff G₁ = 0) {n : ℕ}
    (h : ∀ j ≤ n, coeff j G₁ = coeff j G₂) :
    coeff n (A.subst G₁) = coeff n (A.subst G₂) := by
  have hdvd : (X : R⟦X⟧) ^ (n + 1) ∣ G₁ - G₂ := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, h m (Nat.lt_succ_iff.mp hm), sub_self]
  have hdvd' : (X : R⟦X⟧) ^ (n + 1) ∣ A.subst G₁ - A.subst G₂ :=
    X_pow_dvd_subst_sub_subst hG₁ hdvd A
  have hzero : coeff n (A.subst G₁ - A.subst G₂) = 0 :=
    (X_pow_dvd_iff.mp hdvd') n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- Formal ODE existence and uniqueness for `G' = A(G)` with `G(0) = 0` over any commutative
`ℚ`-algebra `R`. -/
theorem existsUnique_deriv_eq_subst (A : R⟦X⟧) :
    ∃! G : R⟦X⟧, constantCoeff G = 0 ∧ d⁄dX G = A.subst G := by
  refine ⟨mk (substODESeq A), ⟨?_, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, substODESeq_zero]
  · ext n
    have hG0 : constantCoeff (mk (substODESeq A)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, substODESeq_zero]
    rw [coeff_derivative, coeff_mk, substODESeq_succ]
    have hcongr :
        coeff n (A.subst (mk fun j ↦ if j < n + 1 then substODESeq A j else 0)) =
          coeff n (A.subst (mk (substODESeq A))) :=
      (coeff_subst_congr_of_lt hG0 fun j hj ↦ by
        rw [coeff_mk, coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_of_le hj) h)]).symm
    rw [hcongr, mul_comm (algebraMap ℚ R _), mul_assoc, mul_comm (algebraMap ℚ R _),
      natCast_succ_mul_inv, mul_one]
  · intro G ⟨hG0, hG'⟩
    ext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, hG0, coeff_mk, substODESeq_zero]
      | succ m =>
        have hcongr :
            coeff m (A.subst G) =
              coeff m (A.subst (mk fun j ↦ if j < m + 1 then substODESeq A j else 0)) := by
          refine coeff_subst_congr_of_lt hG0 fun j hj ↦ ?_
          rw [coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_of_le hj) h)]
          have hih := ih j (Nat.lt_succ_of_le hj)
          rwa [coeff_mk] at hih
        apply natCast_succ_cancel (n := m)
        rw [← coeff_derivative, hG', hcongr, coeff_mk, substODESeq_succ,
          mul_comm (algebraMap ℚ R _), mul_assoc, mul_comm (algebraMap ℚ R _),
          natCast_succ_mul_inv, mul_one]

private noncomputable def mulODESeq (W : R⟦X⟧) : ℕ → R
  | 0 => 1
  | n + 1 =>
      algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
        ∑ p ∈ (Finset.antidiagonal n).attach, mulODESeq W p.1.1 * coeff p.1.2 W
termination_by n => n
decreasing_by
  have hp := Finset.mem_antidiagonal.mp p.2
  omega

private lemma mulODESeq_zero (W : R⟦X⟧) : mulODESeq W 0 = 1 := by
  rw [mulODESeq]

private lemma mulODESeq_succ (W : R⟦X⟧) (n : ℕ) :
    mulODESeq W (n + 1) =
      algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) *
        ∑ p ∈ Finset.antidiagonal n, mulODESeq W p.1 * coeff p.2 W := by
  rw [mulODESeq]
  congr 1
  exact Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ mulODESeq W p.1 * coeff p.2 W)

/-- Formal linear ODE existence and uniqueness for `F' = F * W` with `F(0) = 1` over any
commutative `ℚ`-algebra `R`. -/
theorem existsUnique_deriv_eq_mul (W : R⟦X⟧) :
    ∃! F : R⟦X⟧, constantCoeff F = 1 ∧ d⁄dX F = F * W := by
  refine ⟨mk (mulODESeq W), ⟨?_, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, mulODESeq_zero]
  · ext n
    rw [coeff_derivative, coeff_mk, mulODESeq_succ, coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal n, mulODESeq W p.1 * coeff p.2 W =
        ∑ p ∈ Finset.antidiagonal n, coeff p.1 (mk (mulODESeq W)) * coeff p.2 W :=
      Finset.sum_congr rfl fun p _ ↦ by rw [coeff_mk]
    rw [hsum, mul_comm (algebraMap ℚ R _), mul_assoc, mul_comm (algebraMap ℚ R _),
      natCast_succ_mul_inv, mul_one]
  · intro F ⟨hF0, hF'⟩
    ext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        rw [coeff_zero_eq_constantCoeff_apply, hF0, coeff_mk, mulODESeq_zero]
      | succ m =>
        have hsum : ∑ p ∈ Finset.antidiagonal m, coeff p.1 F * coeff p.2 W =
            ∑ p ∈ Finset.antidiagonal m, mulODESeq W p.1 * coeff p.2 W := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hlt : p.1 < m + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
          have hih := ih p.1 hlt
          rw [coeff_mk] at hih
          rw [hih]
        apply natCast_succ_cancel (n := m)
        rw [← coeff_derivative, hF', coeff_mul, hsum, coeff_mk, mulODESeq_succ,
          mul_comm (algebraMap ℚ R _), mul_assoc, mul_comm (algebraMap ℚ R _),
          natCast_succ_mul_inv, mul_one]

/-- Formal ODE existence and uniqueness for `F' = F * Z(G)` with `F(0) = 1` over any commutative
`ℚ`-algebra `R`. -/
theorem existsUnique_deriv_eq_mul_subst (G Z : R⟦X⟧) :
    ∃! F : R⟦X⟧, constantCoeff F = 1 ∧ d⁄dX F = F * Z.subst G :=
  existsUnique_deriv_eq_mul (Z.subst G)

end FormalODE

section ProductionMatrix

variable {R : Type u} [CommRing R] [Algebra ℚ R]

private noncomputable def azColSeries (A Z : R⟦X⟧) (k : ℕ) : R⟦X⟧ :=
  Z * X ^ k + (k : R) • (A * X ^ (k - 1))

private lemma expAZSeries_eq_coeff_azColSeries (A Z : R⟦X⟧) (m k : ℕ) :
    expAZSeries A Z m k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((m.factorial : R) * coeff m (azColSeries A Z k)) := by
  rw [expAZSeries_apply, Matrix.expAZMatrix_apply, azColSeries, map_add, coeff_mul_X_pow',
    map_smul, coeff_mul_X_pow', smul_eq_mul]
  cases k with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, one_mul,
      Nat.cast_zero, zero_mul, add_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one]
  | succ r =>
    simp only [Nat.add_sub_cancel]
    rcases lt_trichotomy r m with hlt | rfl | hgt
    · have h1 : r + 1 ≤ m := hlt
      have h2 : r ≤ m := Nat.le_of_lt hlt
      have hsub : m - r = m - (r + 1) + 1 := by omega
      simp only [h1, h2, ↓reduceIte, hsub]
      have hfac : (m.factorial : ℚ) =
          (m.choose (r + 1) : ℚ) * ((r + 1).factorial : ℚ) * ((m - (r + 1)).factorial : ℚ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial h1).symm
      have hr0 : ((r + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
      have hq : (1 / ((r + 1).factorial : ℚ)) * (m.factorial : ℚ) =
          ((m.choose (r + 1) * (m - (r + 1)).factorial : ℕ) : ℚ) := by
        rw [hfac, Nat.cast_mul]; field_simp [hr0]
      have hR : algebraMap ℚ R (1 / ((r + 1).factorial : ℚ)) * (m.factorial : R) =
          ((m.choose (r + 1) * (m - (r + 1)).factorial : ℕ) : R) := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul, hq, map_natCast]
      linear_combination (coeff (m - (r + 1)) Z + ((r + 1 : ℕ) : R) * coeff (m - (r + 1) + 1) A) *
        (-hR)
    · simp only [Nat.not_succ_le_self, ↓reduceIte, le_rfl, Nat.sub_self, zero_add]
      have hfac : ((r + 1).factorial : R) = ((r + 1 : ℕ) : R) * (r.factorial : R) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hmul : algebraMap ℚ R (1 / ((r + 1).factorial : ℚ)) *
          ((r.factorial : R) * ((r + 1 : ℕ) : R)) = 1 := by
        rw [mul_comm (r.factorial : R), ← hfac, mul_comm, natCast_factorial_mul_inv]
      linear_combination coeff 0 A * (-hmul)
    · have h1 : ¬ r + 1 ≤ m := by omega
      have h2 : r ≠ m := by omega
      have h3 : ¬ r ≤ m := by omega
      simp [h1, h2, h3]

private lemma expRiordanMatrix_finMul_expAZSeries_apply (F : R⟦X⟧) {G : R⟦X⟧}
    (hG : constantCoeff G = 0) (A Z : R⟦X⟧) (n k : ℕ) :
    ((expRiordanMatrix F G).finMul (expAZSeries A Z)) n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((n.factorial : R) * coeff n (F * (azColSeries A Z k).subst G)) := by
  rw [Matrix.finMul_eq_ltMul_of_isLowerTriangular (isLowerTriangular_expRiordanMatrix F hG),
    Matrix.ltMul_apply]
  have hf := sum_expRiordanEntry_mul_coeff F hG (azColSeries A Z k) n
  calc
    ∑ m ∈ Finset.range (n + 1), expRiordanMatrix F G n m * expAZSeries A Z m k
      = algebraMap ℚ R (1 / (k.factorial : ℚ)) * ∑ m ∈ Finset.range (n + 1),
          expRiordanEntry F G n m * ((m.factorial : R) * coeff m (azColSeries A Z k)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [expRiordanMatrix_apply, expAZSeries_eq_coeff_azColSeries]; ring
    _ = algebraMap ℚ R (1 / (k.factorial : ℚ)) *
          ((n.factorial : R) * coeff n (F * (azColSeries A Z k).subst G)) := by rw [hf]

private lemma shiftUp_finMul_expRiordanMatrix_apply (F G : R⟦X⟧) (n k : ℕ) :
    (Matrix.shiftUp.finMul (expRiordanMatrix F G)) n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ((n.factorial : R) * coeff n (d⁄dX (F * G ^ k))) := by
  rw [Matrix.shiftUp_finMul_apply, expRiordanMatrix_apply, expRiordanEntry_def, coeff_derivative,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

omit [Algebra ℚ R] in
private lemma subst_azColSeries {G : R⟦X⟧} (hG : constantCoeff G = 0) (A Z : R⟦X⟧) (k : ℕ) :
    (azColSeries A Z k).subst G =
      Z.subst G * G ^ k + (k : R) • (A.subst G * G ^ (k - 1)) := by
  have hS : HasSubst G := .of_constantCoeff_zero' hG
  rw [azColSeries, subst_add hS, subst_mul hS, subst_pow hS, subst_X hS,
    ← coe_substAlgHom hS, map_smul, coe_substAlgHom, subst_mul hS, subst_pow hS, subst_X hS]

omit [Algebra ℚ R] in
private lemma deriv_mul_pow_eq (F G : R⟦X⟧) (k : ℕ) :
    d⁄dX (F * G ^ k) =
      d⁄dX F * G ^ k + (k : R) • (F * (d⁄dX G * G ^ (k - 1))) := by
  rw [Derivation.leibniz, derivative_pow, smul_eq_mul, smul_eq_mul, smul_eq_C_mul]
  rw [← map_natCast C k]
  ring

/-- Core production-matrix equation for an exponential Riordan array: when `F(0)` is a unit and
`G(0) = 0`, `Δ * R[F, G] = R[F, G] * EAZ(A, Z)` holds if and only if `G' = A(G)` and
`F' = F * Z(G)`. -/
theorem shiftUp_finMul_expRiordanMatrix_iff {F G : R⟦X⟧}
    (hF : IsUnit (constantCoeff F)) (hG₀ : constantCoeff G = 0) (A Z : R⟦X⟧) :
    Matrix.shiftUp.finMul (expRiordanMatrix F G) =
      (expRiordanMatrix F G).finMul (Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z)) ↔
      (d⁄dX G = A.subst G ∧ d⁄dX F = F * Z.subst G) := by
  change Matrix.shiftUp.finMul (expRiordanMatrix F G) =
      (expRiordanMatrix F G).finMul (expAZSeries A Z) ↔ _
  constructor
  · intro hEq
    have hF' : d⁄dX F = F * Z.subst G := by
      ext n
      have h0 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 0) hEq
      rw [shiftUp_finMul_expRiordanMatrix_apply,
        expRiordanMatrix_finMul_expAZSeries_apply F hG₀ A Z, subst_azColSeries hG₀] at h0
      simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul, pow_zero, mul_one,
        Nat.cast_zero, zero_smul, add_zero] at h0
      exact natCast_factorial_cancel h0
    have hFG' : F * d⁄dX G = F * A.subst G := by
      ext n
      have h1 := congrArg (fun M : Matrix ℕ ℕ R ↦ M n 1) hEq
      rw [shiftUp_finMul_expRiordanMatrix_apply,
        expRiordanMatrix_finMul_expAZSeries_apply F hG₀ A Z, subst_azColSeries hG₀,
        deriv_mul_pow_eq] at h1
      simp only [Nat.factorial_one, Nat.cast_one, div_one, map_one, one_mul, pow_one,
        Nat.sub_self, pow_zero, mul_one, one_smul] at h1
      have hcoeff := natCast_factorial_cancel h1
      rw [hF', mul_add, ← mul_assoc] at hcoeff
      exact add_left_cancel (by simpa only [map_add] using hcoeff)
    have hG' : d⁄dX G = A.subst G :=
      (isUnit_iff_constantCoeff.mpr hF).mul_left_cancel hFG'
    exact ⟨hG', hF'⟩
  · rintro ⟨hG', hF'⟩
    ext n k
    rw [shiftUp_finMul_expRiordanMatrix_apply,
      expRiordanMatrix_finMul_expAZSeries_apply F hG₀ A Z, subst_azColSeries hG₀,
      deriv_mul_pow_eq, hG', hF']
    congr 3
    rw [mul_add, mul_smul_comm, mul_assoc]

omit [Algebra ℚ R] in
/-- Equivalence between the formal ODE system `(G' = A(G), F' = F * Z(G))` and the explicit
compositional-inverse formulas for the A- and Z-series of an exponential Riordan array. -/
theorem deriv_eq_subst_iff_eq_subst_substInvOfIsUnit {F G : R⟦X⟧}
    (hF : IsUnit (constantCoeff F)) (hG₀ : constantCoeff G = 0)
    (hG₁ : IsUnit (coeff 1 G)) (A Z : R⟦X⟧) :
    (d⁄dX G = A.subst G ∧ d⁄dX F = F * Z.subst G) ↔
      (A = (d⁄dX G).subst (G.substInvOfIsUnit hG₁) ∧
        Z = (d⁄dX F * F.invOfUnit hF.unit).subst (G.substInvOfIsUnit hG₁)) := by
  have hFinv : F * F.invOfUnit hF.unit = 1 := mul_invOfUnit F hF.unit hF.unit_spec.symm
  have h1 : d⁄dX G = A.subst G ↔ A = (d⁄dX G).subst (G.substInvOfIsUnit hG₁) :=
    eq_comm.trans (subst_eq_iff_eq_subst_substInvOfIsUnit hG₀ hG₁)
  have h2 : d⁄dX F = F * Z.subst G ↔
      Z = (d⁄dX F * F.invOfUnit hF.unit).subst (G.substInvOfIsUnit hG₁) := by
    have hmul : d⁄dX F = F * Z.subst G ↔ Z.subst G = d⁄dX F * F.invOfUnit hF.unit := by
      constructor
      · intro h; rw [h, mul_comm F, mul_assoc, hFinv, mul_one]
      · intro h; rw [h, mul_comm (d⁄dX F), ← mul_assoc, hFinv, one_mul]
    exact hmul.trans (subst_eq_iff_eq_subst_substInvOfIsUnit hG₀ hG₁)
  exact and_congr h1 h2

omit [Algebra ℚ R] in
private lemma eq_of_shiftUp_finMul_eq {L M Q : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (hM : M.IsLowerTriangular)
    (h0 : L 0 0 = M 0 0)
    (hLQ : Matrix.shiftUp.finMul L = L.finMul Q)
    (hMQ : Matrix.shiftUp.finMul M = M.finMul Q) : L = M := by
  ext n k
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact h0
    | succ r =>
      have hL0 : L 0 (r + 1) = 0 := hL (OrderDual.toDual_lt_toDual.mpr (Nat.zero_lt_succ r))
      have hM0 : M 0 (r + 1) = 0 := hM (OrderDual.toDual_lt_toDual.mpr (Nat.zero_lt_succ r))
      rw [hL0, hM0]
  | succ n ih =>
    have hL' := congrArg (fun X : Matrix ℕ ℕ R ↦ X n k) hLQ
    have hM' := congrArg (fun X : Matrix ℕ ℕ R ↦ X n k) hMQ
    rw [Matrix.shiftUp_finMul_apply, Matrix.finMul_eq_ltMul_of_isLowerTriangular hL,
      Matrix.ltMul_apply] at hL'
    rw [Matrix.shiftUp_finMul_apply, Matrix.finMul_eq_ltMul_of_isLowerTriangular hM,
      Matrix.ltMul_apply] at hM'
    rw [hL', hM']
    exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j]

omit [Algebra ℚ R] in
private lemma ltInv_finMul_shiftUp_finMul_eq_iff {L Q : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (hdiag : ∀ i : ℕ, IsUnit (L i i)) :
    (Matrix.ltInv L hdiag).finMul (Matrix.shiftUp.finMul L) = Q ↔
      Matrix.shiftUp.finMul L = L.finMul Q := by
  have hRowL : L.IsRowFinite := hL.isRowFinite
  have hRowInv : (Matrix.ltInv L hdiag).IsRowFinite :=
    (Matrix.isLowerTriangular_ltInv L hdiag).isRowFinite
  constructor
  · intro hP
    calc
      Matrix.shiftUp.finMul L = (1 : Matrix ℕ ℕ R).finMul (Matrix.shiftUp.finMul L) :=
          (Matrix.one_finMul _).symm
      _ = (L.finMul (Matrix.ltInv L hdiag)).finMul (Matrix.shiftUp.finMul L) := by
          rw [Matrix.finMul_ltInv hL hdiag]
      _ = L.finMul ((Matrix.ltInv L hdiag).finMul (Matrix.shiftUp.finMul L)) :=
          Matrix.finMul_assoc_of_rowFinite hRowL hRowInv
      _ = L.finMul Q := by rw [hP]
  · intro hS
    calc
      (Matrix.ltInv L hdiag).finMul (Matrix.shiftUp.finMul L)
        = (Matrix.ltInv L hdiag).finMul (L.finMul Q) := by rw [hS]
      _ = ((Matrix.ltInv L hdiag).finMul L).finMul Q :=
          (Matrix.finMul_assoc_of_rowFinite hRowInv hRowL).symm
      _ = (1 : Matrix ℕ ℕ R).finMul Q := by rw [Matrix.ltInv_finMul hL hdiag]
      _ = Q := Matrix.one_finMul Q

/-- Directional characterization of exponential Riordan matrices by their production matrix:
given a lower-triangular matrix `L` with `L 0 0 = 1` and unit diagonal, and series `F, G, A, Z`
satisfying `F(0) = 1`, `G(0) = 0`, `G' = A(G)`, and `F' = F * Z(G)`, we have
`L = R[F, G]` if and only if the production matrix `L⁻¹ Δ L` equals `EAZ(A, Z)`. -/
theorem expRiordanMatrix_prodMatrix_eq_expAZ_iff {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (hL₀ : L 0 0 = 1) (hdiag : ∀ i : ℕ, IsUnit (L i i))
    {F G A Z : R⟦X⟧} (hF : constantCoeff F = 1) (hG₀ : constantCoeff G = 0)
    (hG' : d⁄dX G = A.subst G) (hF' : d⁄dX F = F * Z.subst G) :
    L = expRiordanMatrix F G ↔
      (Matrix.ltInv L hdiag).finMul (Matrix.shiftUp.finMul L) =
        Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z) := by
  have hFu : IsUnit (constantCoeff F) := by rw [hF]; exact isUnit_one
  have hShiftFG :
      Matrix.shiftUp.finMul (expRiordanMatrix F G) =
        (expRiordanMatrix F G).finMul
          (Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z)) :=
    (shiftUp_finMul_expRiordanMatrix_iff hFu hG₀ A Z).mpr ⟨hG', hF'⟩
  rw [ltInv_finMul_shiftUp_finMul_eq_iff hL hdiag]
  constructor
  · intro hEq; rw [hEq]; exact hShiftFG
  · intro hShiftL
    have hM0 : expRiordanMatrix F G 0 0 = 1 := by
      rw [expRiordanMatrix_diag F hG₀ 0, hF, pow_zero, mul_one]
    exact eq_of_shiftUp_finMul_eq hL (isLowerTriangular_expRiordanMatrix F hG₀)
      (hL₀.trans hM0.symm) hShiftL hShiftFG

/-- Production-matrix characterization of exponential Riordan arrays: a lower-triangular matrix
`L` with `L 0 0 = 1` and invertible diagonal entries is an exponential Riordan array `R[F, G]`
(with `F(0) = 1`, `G(0) = 0`, `[X¹] G` a unit) if and only if its production matrix `L⁻¹ Δ L` is
an exponential AZ matrix `EAZ(A, Z)` with `A(0)` a unit. -/
theorem isExpRiordan_iff_prodMatrix_eq_expAZ {L : Matrix ℕ ℕ R}
    (hL : L.IsLowerTriangular) (hL₀ : L 0 0 = 1) (hdiag : ∀ i : ℕ, IsUnit (L i i)) :
    (∃ F G : R⟦X⟧, constantCoeff F = 1 ∧ constantCoeff G = 0 ∧ IsUnit (coeff 1 G) ∧
        L = expRiordanMatrix F G) ↔
      (∃ A Z : R⟦X⟧, IsUnit (constantCoeff A) ∧
        (Matrix.ltInv L hdiag).finMul (Matrix.shiftUp.finMul L) =
          Matrix.expAZMatrix (fun n ↦ coeff n A) (fun n ↦ coeff n Z)) := by
  constructor
  · rintro ⟨F, G, hF, hG₀, hG₁, hEq⟩
    have hFu : IsUnit (constantCoeff F) := by rw [hF]; exact isUnit_one
    let Ginv : R⟦X⟧ := G.substInvOfIsUnit hG₁
    let A : R⟦X⟧ := (d⁄dX G).subst Ginv
    let Z : R⟦X⟧ := (d⁄dX F * F.invOfUnit hFu.unit).subst Ginv
    have hODE : d⁄dX G = A.subst G ∧ d⁄dX F = F * Z.subst G :=
      (deriv_eq_subst_iff_eq_subst_substInvOfIsUnit hFu hG₀ hG₁ A Z).mpr ⟨rfl, rfl⟩
    have hA0 : IsUnit (constantCoeff A) := by
      have hGinv0 : constantCoeff Ginv = 0 := constantCoeff_substInvOfIsUnit G hG₁
      have hc : constantCoeff A = coeff 1 G := by
        dsimp only [A]
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range _ hGinv0 0]
        simp [coeff_derivative]
      rw [hc]; exact hG₁
    exact ⟨A, Z, hA0,
      (expRiordanMatrix_prodMatrix_eq_expAZ_iff hL hL₀ hdiag hF hG₀ hODE.1 hODE.2).mp hEq⟩
  · rintro ⟨A, Z, hA0, hP⟩
    obtain ⟨G, ⟨hG₀, hG'⟩, _⟩ := existsUnique_deriv_eq_subst A
    obtain ⟨F, ⟨hF, hF'⟩, _⟩ := existsUnique_deriv_eq_mul_subst G Z
    have hG₁ : IsUnit (coeff 1 G) := by
      have hc : coeff 1 G = constantCoeff A := by
        have h0 := congrArg (coeff 0) hG'
        simpa [coeff_derivative, coeff_subst_eq_sum_range A hG₀ 0,
          coeff_zero_eq_constantCoeff_apply] using h0
      rw [hc]; exact hA0
    exact ⟨F, G, hF, hG₀, hG₁,
      (expRiordanMatrix_prodMatrix_eq_expAZ_iff hL hL₀ hdiag hF hG₀ hG' hF').mpr hP⟩

end ProductionMatrix

end PowerSeries

/-! ### 4. Binomial Conjugation of Exponential AZ Matrices -/

namespace Matrix

section BinomialConjugation

private lemma weightedBinomial_one_eq_diag_toeplitz {R : Type u} [CommRing R] [Algebra ℚ R]
    (x : R) :
    let D : Matrix ℕ ℕ R := diagonal fun n ↦ (n.factorial : R)
    let Dinv : Matrix ℕ ℕ R := diagonal fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ))
    weightedBinomial x 1 =
      D.finMul ((lowerToeplitzInf fun m ↦ x ^ m *
        algebraMap ℚ R (1 / (m.factorial : ℚ))).finMul Dinv) := by
  intro D Dinv
  ext n k
  rw [weightedBinomial_apply, one_pow, mul_one, diag_finMul_apply, finMul_diag_apply,
    lowerToeplitzInf_apply]
  split_ifs with hk
  · have h := PowerSeries.rat_factorial_div_factorial_mul_choose (R := R) hk
    linear_combination x ^ (n - k) * (-h)
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]

private lemma diag_toeplitz_comm_weightedBinomial {R : Type u} [CommRing R] [Algebra ℚ R]
    (c : ℕ → R) (x : R) :
    let D : Matrix ℕ ℕ R := diagonal fun n ↦ (n.factorial : R)
    let Dinv : Matrix ℕ ℕ R := diagonal fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ))
    let C : Matrix ℕ ℕ R := D.finMul ((lowerToeplitzInf c).finMul Dinv)
    C.finMul (weightedBinomial x 1) = (weightedBinomial x 1).finMul C := by
  intro D Dinv C
  set e : ℕ → R := fun m ↦ x ^ m * algebraMap ℚ R (1 / (m.factorial : ℚ))
  have hRowD : D.IsRowFinite := isRowFinite_diagonal _
  have hRowDinv : Dinv.IsRowFinite := isRowFinite_diagonal _
  have hColDinv : Dinv.IsColFinite := isColFinite_diagonal _
  have hB : weightedBinomial x 1 = D.finMul ((lowerToeplitzInf e).finMul Dinv) :=
    weightedBinomial_one_eq_diag_toeplitz x
  have hmul : ∀ u v : ℕ → R,
      (D.finMul ((lowerToeplitzInf u).finMul Dinv)).finMul
        (D.finMul ((lowerToeplitzInf v).finMul Dinv)) =
      D.finMul (((lowerToeplitzInf u).finMul (lowerToeplitzInf v)).finMul Dinv) := by
    intro u v
    have hRowTu : (lowerToeplitzInf u).IsRowFinite :=
      (isLowerTriangular_lowerToeplitzInf u).isRowFinite
    calc
      (D.finMul ((lowerToeplitzInf u).finMul Dinv)).finMul
          (D.finMul ((lowerToeplitzInf v).finMul Dinv))
        = D.finMul (((lowerToeplitzInf u).finMul Dinv).finMul
            (D.finMul ((lowerToeplitzInf v).finMul Dinv))) :=
            finMul_assoc_of_rowFinite hRowD (hRowTu.finMul hRowDinv)
      _ = D.finMul ((lowerToeplitzInf u).finMul
            (Dinv.finMul (D.finMul ((lowerToeplitzInf v).finMul Dinv)))) := by
            rw [finMul_assoc_of_rowFinite hRowTu hRowDinv]
      _ = D.finMul ((lowerToeplitzInf u).finMul
            ((Dinv.finMul D).finMul ((lowerToeplitzInf v).finMul Dinv))) := by
            rw [← finMul_assoc_of_rowFinite hRowDinv hRowD]
      _ = D.finMul ((lowerToeplitzInf u).finMul ((lowerToeplitzInf v).finMul Dinv)) := by
            rw [diag_finMul_diag_inv, one_finMul]
      _ = D.finMul (((lowerToeplitzInf u).finMul (lowerToeplitzInf v)).finMul Dinv) := by
            rw [← finMul_assoc_of_rowFinite_colFinite hRowTu hColDinv]
  rw [hB, hmul c e, hmul e c, lowerToeplitzInf_finMul_comm]

private lemma weightedBinomial_neg_finMul_expAZMatrix_finMul_of_algebraRat
    {R : Type u} [CommRing R] [Algebra ℚ R] (a z : ℕ → R) (x : R) :
    (weightedBinomial (-x) 1).finMul ((expAZMatrix a z).finMul (weightedBinomial x 1)) =
      expAZMatrix a (fun n ↦ z n + x * a n) := by
  let D : Matrix ℕ ℕ R := diagonal fun n ↦ (n.factorial : R)
  let Dinv : Matrix ℕ ℕ R := diagonal fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ))
  let B : Matrix ℕ ℕ R := weightedBinomial x 1
  let Binv : Matrix ℕ ℕ R := weightedBinomial (-x) 1
  let Cz : Matrix ℕ ℕ R := D.finMul ((lowerToeplitzInf z).finMul Dinv)
  let Ca : Matrix ℕ ℕ R := D.finMul ((lowerToeplitzInf a).finMul Dinv)
  have hRowB : B.IsRowFinite := (isLowerTriangular_weightedBinomial x 1).isRowFinite
  have hRowBinv : Binv.IsRowFinite := (isLowerTriangular_weightedBinomial (-x) 1).isRowFinite
  have hRowD : D.IsRowFinite := isRowFinite_diagonal _
  have hRowDinv : Dinv.IsRowFinite := isRowFinite_diagonal _
  have hRowCz : Cz.IsRowFinite :=
    hRowD.finMul ((isLowerTriangular_lowerToeplitzInf z).isRowFinite.finMul hRowDinv)
  have hRowCa : Ca.IsRowFinite :=
    hRowD.finMul ((isLowerTriangular_lowerToeplitzInf a).isRowFinite.finMul hRowDinv)
  have hRowCaS : (Ca.finMul shiftUp).IsRowFinite := hRowCa.finMul isRowFinite_shiftUp
  have hBinvB : Binv.finMul B = 1 := (weightedBinomial_one_inv x).2
  have hCommZ : Cz.finMul B = B.finMul Cz := diag_toeplitz_comm_weightedBinomial z x
  have hCommA : Ca.finMul B = B.finMul Ca := diag_toeplitz_comm_weightedBinomial a x
  have hTerm1 : Binv.finMul (Cz.finMul B) = Cz := by
    rw [hCommZ, ← finMul_assoc_of_rowFinite hRowBinv hRowB, hBinvB, one_finMul]
  have hTerm2 : Binv.finMul ((Ca.finMul shiftUp).finMul B) = x • Ca + Ca.finMul shiftUp := by
    calc
      Binv.finMul ((Ca.finMul shiftUp).finMul B)
        = Binv.finMul (Ca.finMul (shiftUp.finMul B)) := by
            rw [finMul_assoc_of_rowFinite hRowCa isRowFinite_shiftUp]
      _ = Binv.finMul (Ca.finMul (B.finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp))) := by
            rw [shiftUp_finMul_weightedBinomial_one]
      _ = Binv.finMul ((Ca.finMul B).finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp)) := by
            rw [← finMul_assoc_of_rowFinite hRowCa hRowB]
      _ = Binv.finMul ((B.finMul Ca).finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp)) := by
            rw [hCommA]
      _ = (Binv.finMul (B.finMul Ca)).finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp) := by
            rw [← finMul_assoc_of_rowFinite hRowBinv (hRowB.finMul hRowCa)]
      _ = ((Binv.finMul B).finMul Ca).finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp) := by
            rw [← finMul_assoc_of_rowFinite hRowBinv hRowB]
      _ = Ca.finMul (x • (1 : Matrix ℕ ℕ R) + shiftUp) := by rw [hBinvB, one_finMul]
      _ = x • Ca + Ca.finMul shiftUp := by
            rw [finMul_add (Or.inl hRowCa) (Or.inl hRowCa), finMul_smul (Or.inl hRowCa),
              finMul_one]
  have hSum :
      Cz + x • Ca = D.finMul ((lowerToeplitzInf fun n ↦ z n + x * a n).finMul Dinv) := by
    ext n k
    simp only [Cz, Ca, D, Dinv, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diag_finMul_apply, finMul_diag_apply, lowerToeplitzInf_apply]
    split_ifs <;> ring
  change Binv.finMul ((expAZMatrix a z).finMul B) = expAZMatrix a (fun n ↦ z n + x * a n)
  rw [expAZMatrix_eq_diag_toeplitz a z,
    add_finMul (Or.inl hRowCz) (Or.inl hRowCaS),
    finMul_add (Or.inl hRowBinv) (Or.inl hRowBinv),
    hTerm1, hTerm2, ← add_assoc, hSum, ← expAZMatrix_eq_diag_toeplitz]

private lemma map_weightedBinomial {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (f : R →+* S) (x y : R) :
    (weightedBinomial x y).map f = weightedBinomial (f x) (f y) := by
  ext n k; simp [weightedBinomial_apply]

/-- Binomial conjugation of exponential AZ matrices over an arbitrary commutative ring `R`:
`B_{-x, 1} * EAZ(a, z) * B_{x, 1} = EAZ(a, z + x * a)`. -/
theorem weightedBinomial_neg_finMul_expAZMatrix_finMul {R : Type u} [CommRing R]
    (a z : ℕ → R) (x : R) :
    (weightedBinomial (-x) 1).finMul ((expAZMatrix a z).finMul (weightedBinomial x 1)) =
      expAZMatrix a (fun n ↦ z n + x * a n) := by
  let ι := Unit ⊕ ℕ ⊕ ℕ
  let xU : MvPolynomial ι ℤ := MvPolynomial.X (Sum.inl ())
  let aU : ℕ → MvPolynomial ι ℤ := fun n ↦ MvPolynomial.X (Sum.inr (Sum.inl n))
  let zU : ℕ → MvPolynomial ι ℤ := fun n ↦ MvPolynomial.X (Sum.inr (Sum.inr n))
  let φ : MvPolynomial ι ℤ →+* MvPolynomial ι ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hφ : Function.Injective φ :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  have hRowBinvU : (weightedBinomial (-xU) 1).IsRowFinite :=
    (isLowerTriangular_weightedBinomial (-xU) 1).isRowFinite
  have hRowAZU : (expAZMatrix aU zU).IsRowFinite := isRowFinite_expAZMatrix aU zU
  have hZ :
      (weightedBinomial (-xU) 1).finMul ((expAZMatrix aU zU).finMul (weightedBinomial xU 1)) =
        expAZMatrix aU (fun n ↦ zU n + xU * aU n) := by
    refine Matrix.ext fun n k ↦ hφ ?_
    have hmap :
        ((weightedBinomial (-xU) 1).finMul
            ((expAZMatrix aU zU).finMul (weightedBinomial xU 1))).map φ =
          (expAZMatrix aU (fun m ↦ zU m + xU * aU m)).map φ := by
      rw [map_finMul φ (Or.inl hRowBinvU), map_finMul φ (Or.inl hRowAZU), map_weightedBinomial,
        map_weightedBinomial, map_expAZMatrix, map_expAZMatrix, map_neg, map_one]
      have hcomp : φ ∘ (fun m ↦ zU m + xU * aU m) =
          fun m ↦ (φ ∘ zU) m + φ xU * (φ ∘ aU) m := by
        funext m; simp
      rw [hcomp]
      exact weightedBinomial_neg_finMul_expAZMatrix_finMul_of_algebraRat (φ ∘ aU) (φ ∘ zU) (φ xU)
    exact congrArg (fun M : Matrix ℕ ℕ (MvPolynomial ι ℚ) ↦ M n k) hmap
  let ψ : MvPolynomial ι ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim (fun _ ↦ x) (Sum.elim a z))
  have hψx : ψ xU = x := by simp [ψ, xU]
  have hψa : ψ ∘ aU = a := by funext m; simp [ψ, aU]
  have hψz : ψ ∘ zU = z := by funext m; simp [ψ, zU]
  have hψza : ψ ∘ (fun m ↦ zU m + xU * aU m) = fun m ↦ z m + x * a m := by
    funext m; simp [ψ, xU, aU, zU]
  have hmapR := congrArg (fun M : Matrix ℕ ℕ (MvPolynomial ι ℤ) ↦ M.map ψ) hZ
  rw [map_finMul ψ (Or.inl hRowBinvU), map_finMul ψ (Or.inl hRowAZU), map_weightedBinomial,
    map_weightedBinomial, map_expAZMatrix, map_expAZMatrix, map_neg, map_one,
    hψx, hψa, hψz, hψza] at hmapR
  exact hmapR

/-- Binomial conjugation of exponential AZ matrices written with `Matrix.ltInv`:
`B_{x, 1}⁻¹ * EAZ(a, z) * B_{x, 1} = EAZ(a, z + x * a)`. -/
theorem ltInv_weightedBinomial_finMul_expAZMatrix_finMul {R : Type u} [CommRing R]
    (a z : ℕ → R) (x : R)
    (hdiag : ∀ i : ℕ, IsUnit (weightedBinomial x 1 i i)) :
    (ltInv (weightedBinomial x 1) hdiag).finMul
        ((expAZMatrix a z).finMul (weightedBinomial x 1)) =
      expAZMatrix a (fun n ↦ z n + x * a n) := by
  have hinv : weightedBinomial (-x) 1 = ltInv (weightedBinomial x 1) hdiag :=
    ltInv_unique_left (isLowerTriangular_weightedBinomial (-x) 1).isRowFinite
      (isLowerTriangular_weightedBinomial x 1) hdiag (weightedBinomial_one_inv x).2
  rw [← hinv]
  exact weightedBinomial_neg_finMul_expAZMatrix_finMul a z x

end BinomialConjugation

end Matrix

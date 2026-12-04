module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# First Associated Polynomials, Casoratian, and Stieltjes Padé Approximation

This module develops the formal Stieltjes series `stieltjesSeries L ∈ R⸨X⸩` of a linear functional
`L : R[X] →ₗ[R] R`, the first associated polynomial operator `firstAssociated L : R[X] →ₗ[R] R[X]`
sending `P ↦ L_t[(P(X) - P(t)) / (X - t)]`, the canonical Gram–Schmidt monic orthogonal polynomial
sequence `orthogSeq U` of a quasi-definite functional `U` over a field `K`, its shifted
associated sequence `associatedSeq U`, the Casoratian determinant identity, Stieltjes series
irrationality, and `(2n + 3)`-order Stieltjes Padé approximation.

## Main declarations

* `PaperLib.Polynomial.stieltjesSeries`, `PaperLib.Polynomial.stieltjesSeries_coeff_succ`,
  `PaperLib.Polynomial.stieltjesSeries_coeff_nonpos`,
  `PaperLib.Polynomial.stieltjesSeries_orderTop_ge_one`,
  `PaperLib.Polynomial.residueFunctional_evalAtInf_X_mul_stieltjesSeries`: formal Stieltjes Laurent
  series
  `∑ n, L(X^n) u^{n+1}` and residue recovery
  `residueFunctional (evalAtInf X * stieltjesSeries L) = L`.
* `PaperLib.Polynomial.firstAssociated`, `PaperLib.Polynomial.firstAssociated_X_mul`,
  `PaperLib.Polynomial.natDegree_firstAssociated_le`,
  `PaperLib.Polynomial.firstAssociated_monic_of_apply_one`:
  first associated polynomial operator `L_t[(P(X) - P(t)) / (X - t)]`.
* `PaperLib.Polynomial.evalAtInf_mul_stieltjesSeries_sub_firstAssociated`,
  `PaperLib.Polynomial.stieltjesSeries_mul_ne_evalAtInf_of_isQuasiDefinite`: Laurent
  polynomial-remainder
  identity and irrationality of the Stieltjes series of any quasi-definite functional.
* `PaperLib.Polynomial.orthogSeq`, `PaperLib.Polynomial.monic_orthogSeq`,
  `PaperLib.Polynomial.natDegree_orthogSeq`,
  `PaperLib.Polynomial.apply_orthogSeq_mul_eq_zero`,
  `PaperLib.Polynomial.apply_sq_orthogSeq_ne_zero`,
  `PaperLib.Polynomial.isOrthogonalFamily_orthogSeq`,
  `PaperLib.Polynomial.eq_orthogSeq_of_monic_orthogonal`,
  `PaperLib.Polynomial.orthogBeta`, `PaperLib.Polynomial.orthogGamma`,
  `PaperLib.Polynomial.orthogGamma_ne_zero`,
  `PaperLib.Polynomial.orthogSeq_succ_eq`, `PaperLib.Polynomial.apply_sq_orthogSeq_eq_prod`:
  canonical Gram–Schmidt
  monic orthogonal polynomials and three-term recurrence.
* `PaperLib.Polynomial.associatedSeq`, `PaperLib.Polynomial.associatedSeqPred`,
  `PaperLib.Polynomial.associatedSeq_add_two`,
  `PaperLib.Polynomial.casoratian_monicThreeTerm`,
  `PaperLib.Polynomial.casoratian_orthogSeq_associatedSeq`,
  `PaperLib.Polynomial.isUnit_evalAtInf_of_monic`, `PaperLib.Polynomial.padeError_coeff_eq`,
  `PaperLib.Polynomial.padeError_orderTop`: shifted associated polynomials, Casoratian identity, and
  `2n + 3` Padé approximation to `stieltjesSeries U`.
-/

public section

noncomputable section

open scoped PowerSeries LaurentSeries Matrix

open Polynomial
namespace PaperLib.Polynomial

/-! ### 1. Formal Stieltjes Series -/

section Stieltjes
variable {R : Type*} [CommRing R]

/-- Formal Stieltjes Laurent series `∑ n : ℕ, L (X ^ n) u ^ (n + 1)` associated with a linear
functional `L : R[X] →ₗ[R] R`. -/
@[expose] def stieltjesSeries (L : R[X] →ₗ[R] R) : LaurentSeries R :=
  HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k ↦ if k = 0 then 0 else L (X ^ (k - 1)))

/-- Definitional expansion of `stieltjesSeries`. -/
theorem stieltjesSeries_def (L : R[X] →ₗ[R] R) :
    stieltjesSeries L =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k ↦ if k = 0 then 0 else L (X ^ (k - 1))) :=
  rfl

/-- Positive coefficients of `stieltjesSeries L`: `coeff ((n : ℤ) + 1) = L (X ^ n)`. -/
@[simp, grind =] theorem stieltjesSeries_coeff_succ (L : R[X] →ₗ[R] R) (n : ℕ) :
    (stieltjesSeries L).coeff ((n : ℤ) + 1) = L (X ^ n) := by
  rw [stieltjesSeries_def, PowerSeries.coeff_coe,
    ite_eq_right (by omega : ¬ (n : ℤ) + 1 < 0), show ((n : ℤ) + 1).natAbs = n + 1 by omega,
    PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n), Nat.add_sub_cancel]

/-- Nonpositive coefficients of `stieltjesSeries L` vanish. -/
@[simp, grind =] theorem stieltjesSeries_coeff_nonpos (L : R[X] →ₗ[R] R) {k : ℤ} (hk : k ≤ 0) :
    (stieltjesSeries L).coeff k = 0 := by
  rw [stieltjesSeries_def, PowerSeries.coeff_coe]
  split_ifs with hlt
  · rfl
  · have hk0 : k = 0 := le_antisymm hk (not_lt.mp hlt)
    subst hk0; simp

/-- The formal order of `stieltjesSeries L` is at least `1`. -/
theorem stieltjesSeries_orderTop_ge_one (L : R[X] →ₗ[R] R) :
    (1 : WithTop ℤ) ≤ (stieltjesSeries L).orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  intro j hj
  exact stieltjesSeries_coeff_nonpos L (Int.lt_add_one_iff.mp (WithTop.coe_lt_coe.mp hj))

/-- Multiplying `stieltjesSeries L` by `evalAtInf X = u⁻¹` recovers `L` via `residueFunctional`. -/
theorem residueFunctional_evalAtInf_X_mul_stieltjesSeries (L : R[X] →ₗ[R] R) :
    residueFunctional (evalAtInf X * stieltjesSeries L) = L := by
  rw [linearMap_ext_X_pow]
  intro n
  rw [residueFunctional_X_pow, evalAtInf_X, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
    stieltjesSeries_coeff_succ]

end Stieltjes

/-! ### 2. First Associated Polynomial Operator -/

section FirstAssociated
variable {R : Type*} [CommRing R]

/-- First associated polynomial operator `L_t[(P(X) - P(t)) / (X - t)]`, defined as the `R`-linear
extension of `X ^ k ↦ ∑ i ∈ Finset.range k, C (L (X ^ (k - 1 - i))) * X ^ i`. -/
@[expose] def firstAssociated (L : R[X] →ₗ[R] R) : R[X] →ₗ[R] R[X] :=
  lsum fun k ↦
    LinearMap.toSpanSingleton R R[X] (∑ i ∈ Finset.range k, C (L (X ^ (k - 1 - i))) * X ^ i)

/-- Definitional expansion of `firstAssociated`. -/
theorem firstAssociated_def (L : R[X] →ₗ[R] R) :
    firstAssociated L =
      lsum fun k ↦
        LinearMap.toSpanSingleton R R[X] (∑ i ∈ Finset.range k, C (L (X ^ (k - 1 - i))) * X ^ i) :=
  rfl

/-- Evaluation of `firstAssociated L` on a monomial `monomial k c`. -/
@[simp, grind =] theorem firstAssociated_monomial (L : R[X] →ₗ[R] R) (k : ℕ) (c : R) :
    firstAssociated L (monomial k c) =
      C c * ∑ i ∈ Finset.range k, C (L (X ^ (k - 1 - i))) * X ^ i := by
  simp [firstAssociated_def, sum_monomial_index, smul_eq_C_mul]

/-- Evaluation of `firstAssociated L` on a power `X ^ k`. -/
@[simp, grind =] theorem firstAssociated_X_pow (L : R[X] →ₗ[R] R) (k : ℕ) :
    firstAssociated L (X ^ k) = ∑ i ∈ Finset.range k, C (L (X ^ (k - 1 - i))) * X ^ i := by
  rw [← monomial_one_right_eq_X_pow, firstAssociated_monomial, C_1, one_mul]

/-- `firstAssociated L 1 = 0`. -/
@[simp, grind =] theorem firstAssociated_one (L : R[X] →ₗ[R] R) : firstAssociated L 1 = 0 := by
  simpa using firstAssociated_X_pow L 0

/-- `firstAssociated L (C c) = 0`. -/
@[simp, grind =] theorem firstAssociated_C (L : R[X] →ₗ[R] R) (c : R) :
    firstAssociated L (C c) = 0 := by
  rw [← monomial_zero_left, firstAssociated_monomial]; simp

/-- `firstAssociated L X = C (L 1)`. -/
@[simp, grind =] theorem firstAssociated_X (L : R[X] →ₗ[R] R) :
    firstAssociated L X = C (L 1) := by
  simpa using firstAssociated_X_pow L 1

/-- `firstAssociated L (X - C c) = C (L 1)`. -/
theorem firstAssociated_X_sub_C (L : R[X] →ₗ[R] R) (c : R) :
    firstAssociated L (X - C c) = C (L 1) := by
  rw [map_sub, firstAssociated_X, firstAssociated_C, sub_zero]

/-- Shift recurrence for multiplication by `X`:
`firstAssociated L (X * P) = X * firstAssociated L P + C (L P)`. -/
theorem firstAssociated_X_mul (L : R[X] →ₗ[R] R) (P : R[X]) :
    firstAssociated L (X * P) = X * firstAssociated L P + C (L P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, hp, hq, map_add, mul_add, map_add, map_add]; ring
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, mul_smul_comm, map_smul, map_smul, map_smul,
      ← pow_succ', smul_eq_C_mul, smul_eq_C_mul, smul_eq_mul, map_mul, mul_left_comm X (C c),
      ← mul_add, firstAssociated_X_pow, firstAssociated_X_pow, Finset.sum_range_succ',
      Nat.sub_zero, Nat.add_sub_cancel, pow_zero, mul_one, mul_comm X, Finset.sum_mul]
    refine congrArg (C c * ·) (congrArg (· + C (L (X ^ k))) ?_)
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_add_eq, Nat.sub_right_comm, pow_succ, mul_assoc]

/-- Shift recurrence for multiplication by `X - C c`:
`firstAssociated L ((X - C c) * P) = (X - C c) * firstAssociated L P + C (L P)`. -/
theorem firstAssociated_X_sub_C_mul (L : R[X] →ₗ[R] R) (c : R) (P : R[X]) :
    firstAssociated L ((X - C c) * P) = (X - C c) * firstAssociated L P + C (L P) := by
  rw [sub_mul, map_sub, firstAssociated_X_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]; ring

/-- Degree bound `(firstAssociated L P).natDegree ≤ P.natDegree - 1`. -/
theorem natDegree_firstAssociated_le (L : R[X] →ₗ[R] R) (P : R[X]) :
    (firstAssociated L P).natDegree ≤ P.natDegree - 1 := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow P, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, firstAssociated_X_pow]
  refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_)
  have hik : i < k := Finset.mem_range.mp hi
  have hk_le : k ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le i).trans (by omega))

private theorem coeff_poly_finset_sum (s : Finset ℕ) (f : ℕ → R[X]) (m : ℕ) :
    (∑ x ∈ s, f x).coeff m = ∑ x ∈ s, (f x).coeff m :=
  map_sum (lcoeff R m) f s

private theorem coeff_firstAssociated_pred_of_natDegree_le (L : R[X] →ₗ[R] R) {P : R[X]} {d : ℕ}
    (hd : 1 ≤ d) (hPd : P.natDegree ≤ d) :
    (firstAssociated L P).coeff (d - 1) = P.coeff d * L 1 := by
  have hsum : P = ∑ k ∈ Finset.range (d + 1), C (P.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hPd)
  conv_lhs => rw [hsum, map_sum, coeff_poly_finset_sum]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
  · rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, coeff_C_mul, firstAssociated_X_pow,
      coeff_poly_finset_sum, Finset.sum_eq_single (d - 1)]
    · rw [coeff_C_mul_X_pow, ite_eq_left rfl, Nat.sub_self, pow_zero]
    · intro i _ hi
      rw [coeff_C_mul_X_pow, ite_eq_right hi.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · intro k hk
    have hk_lt : k < d := Finset.mem_range.mp hk
    rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, coeff_C_mul]
    have hdeg : (firstAssociated L (X ^ k)).natDegree < d - 1 ∨ k = 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inr rfl
      · exact Or.inl ((natDegree_firstAssociated_le L (X ^ k)).trans_lt
          ((Nat.sub_le_sub_right (natDegree_X_pow_le k) 1).trans_lt (by omega)))
    rcases hdeg with hlt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    · simp

/-- If `P` is monic of degree `≥ 1` and `L 1 = 1`, then `firstAssociated L P` is monic of exact
degree `P.natDegree - 1`. -/
theorem firstAssociated_monic_of_apply_one (L : R[X] →ₗ[R] R) {P : R[X]} (hPm : P.Monic)
    (hPd : 1 ≤ P.natDegree) (hL1 : L 1 = 1) :
    (firstAssociated L P).Monic ∧ (firstAssociated L P).natDegree = P.natDegree - 1 := by
  have hPne : P ≠ 0 := fun h0 ↦ by simp [h0] at hPd
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp fun _ ↦ hPne (Subsingleton.elim P 0)
  have hcoeff : (firstAssociated L P).coeff (P.natDegree - 1) = 1 := by
    rw [coeff_firstAssociated_pred_of_natDegree_le L hPd le_rfl, ← leadingCoeff, hPm.leadingCoeff,
      hL1, mul_one]
  have hdeg : (firstAssociated L P).natDegree = P.natDegree - 1 :=
    le_antisymm (natDegree_firstAssociated_le L P)
      (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

end FirstAssociated

/-! ### 3. Laurent Polynomial-Remainder Identity and Stieltjes Irrationality -/

section LaurentRemainder
variable {R : Type*} [CommRing R]

private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries R) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- For every polynomial `P : R[X]`, `evalAtInf P` has zero coefficients at strictly positive
indices `k > 0`. -/
theorem evalAtInf_coeff_pos (P : R[X]) {k : ℤ} (hk : 0 < k) : (evalAtInf P).coeff k = 0 := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow P, map_sum, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_mul, evalAtInf_C, evalAtInf_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one, HahnSeries.coeff_single_of_ne (by omega : k ≠ -(i : ℤ))]

/-- **Laurent Polynomial-Remainder Identity**:
`evalAtInf P * stieltjesSeries L - evalAtInf (firstAssociated L P)` has `((m : ℤ) + 1)`-th
coefficient `L (X ^ m * P)` for `m : ℕ`, and vanishing coefficients at all `k ≤ 0`. -/
theorem evalAtInf_mul_stieltjesSeries_sub_firstAssociated (L : R[X] →ₗ[R] R) (P : R[X]) :
    (∀ m : ℕ, (evalAtInf P * stieltjesSeries L - evalAtInf (firstAssociated L P)).coeff
        ((m : ℤ) + 1) = L (X ^ m * P)) ∧
      ∀ k : ℤ, k ≤ 0 →
        (evalAtInf P * stieltjesSeries L - evalAtInf (firstAssociated L P)).coeff k = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsplit : evalAtInf (p + q) * stieltjesSeries L - evalAtInf (firstAssociated L (p + q)) =
        (evalAtInf p * stieltjesSeries L - evalAtInf (firstAssociated L p)) +
          (evalAtInf q * stieltjesSeries L - evalAtInf (firstAssociated L q)) := by
      rw [map_add, add_mul, map_add, map_add]; ring
    refine ⟨fun m ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hsplit, HahnSeries.coeff_add, hp.1 m, hq.1 m, mul_add, map_add]
    · rw [hsplit, HahnSeries.coeff_add, hp.2 k hk, hq.2 k hk, add_zero]
  | monomial n c =>
    have hsplit : evalAtInf (monomial n c) * stieltjesSeries L -
        evalAtInf (firstAssociated L (monomial n c)) =
        HahnSeries.C c * (evalAtInf (X ^ n) * stieltjesSeries L -
          evalAtInf (firstAssociated L (X ^ n))) := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, evalAtInf_C, ← smul_eq_C_mul, map_smul,
        smul_eq_C_mul, map_mul, evalAtInf_C]; ring
    refine ⟨fun m ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hsplit, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
        evalAtInf_X_pow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
        show (m : ℤ) + 1 + (n : ℤ) = ((m + n : ℕ) : ℤ) + 1 by push_cast; ring,
        stieltjesSeries_coeff_succ, evalAtInf_coeff_pos _ (by omega : (0 : ℤ) < (m : ℤ) + 1),
        sub_zero, smul_eq_mul, ← C_mul_X_pow_eq_monomial,
        show X ^ m * (C c * X ^ n) = c • X ^ (m + n) by rw [smul_eq_C_mul, pow_add]; ring,
        map_smul, smul_eq_mul]
    · rw [hsplit, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
        evalAtInf_X_pow, HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add,
        firstAssociated_X_pow, map_sum, coeff_finset_sum]
      have heval_sum : (∑ i ∈ Finset.range n,
          (evalAtInf (C (L (X ^ (n - 1 - i))) * X ^ i)).coeff k) =
          ∑ i ∈ Finset.range n, (HahnSeries.single (-(i : ℤ)) (L (X ^ (n - 1 - i)))).coeff k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, evalAtInf_C, evalAtInf_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
          zero_add, mul_one]
      rw [heval_sum]
      obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = -(r : ℤ) := ⟨k.natAbs, by omega⟩
      by_cases hrn : r < n
      · rw [Finset.sum_eq_single r
          (fun i _ hir ↦ HahnSeries.coeff_single_of_ne (by omega : -(r : ℤ) ≠ -(i : ℤ)))
          (fun hmem ↦ absurd (Finset.mem_range.mpr hrn) hmem),
          HahnSeries.coeff_single_same,
          show -(r : ℤ) + (n : ℤ) = ((n - 1 - r : ℕ) : ℤ) + 1 by omega,
          stieltjesSeries_coeff_succ, sub_self, smul_zero]
      · have hzero_sum : (∑ i ∈ Finset.range n,
            (HahnSeries.single (-(i : ℤ)) (L (X ^ (n - 1 - i)))).coeff (-(r : ℤ))) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ HahnSeries.coeff_single_of_ne
            (by have := Finset.mem_range.mp hi; omega : -(r : ℤ) ≠ -(i : ℤ))
        rw [hzero_sum, stieltjesSeries_coeff_nonpos L (by omega : -(r : ℤ) + (n : ℤ) ≤ 0),
          sub_zero, smul_zero]

/-- Positive-index extraction of `evalAtInf_mul_stieltjesSeries_sub_firstAssociated`. -/
theorem evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_succ (L : R[X] →ₗ[R] R)
    (P : R[X]) (m : ℕ) :
    (evalAtInf P * stieltjesSeries L - evalAtInf (firstAssociated L P)).coeff ((m : ℤ) + 1) =
      L (X ^ m * P) :=
  (evalAtInf_mul_stieltjesSeries_sub_firstAssociated L P).1 m

/-- Nonpositive-index extraction of `evalAtInf_mul_stieltjesSeries_sub_firstAssociated`. -/
theorem evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_nonpos (L : R[X] →ₗ[R] R)
    (P : R[X]) {k : ℤ} (hk : k ≤ 0) :
    (evalAtInf P * stieltjesSeries L - evalAtInf (firstAssociated L P)).coeff k = 0 :=
  (evalAtInf_mul_stieltjesSeries_sub_firstAssociated L P).2 k hk

/-- **Stieltjes Irrationality**: if `L : R[X] →ₗ[R] R` is quasi-definite over a domain `R`, then
`stieltjesSeries L` cannot satisfy `evalAtInf M * stieltjesSeries L = evalAtInf N` for any
nonzero `M : R[X]` and `N : R[X]`. -/
theorem stieltjesSeries_mul_ne_evalAtInf_of_isQuasiDefinite [NoZeroDivisors R]
    {L : R[X] →ₗ[R] R} (hL : IsQuasiDefinite L) {M N : R[X]} (hM : M ≠ 0) :
    evalAtInf M * stieltjesSeries L ≠ evalAtInf N := by
  intro heq
  have horth : ∀ m : ℕ, L (X ^ m * M) = 0 := fun m ↦ by
    have hcoeff := congrArg (fun f : LaurentSeries R ↦ f.coeff ((m : ℤ) + 1))
      (congrArg (· - evalAtInf (firstAssociated L M)) heq)
    rw [evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_succ, ← map_sub,
      evalAtInf_coeff_pos _ (by omega : (0 : ℤ) < (m : ℤ) + 1)] at hcoeff
    exact hcoeff
  let d : ℕ := M.natDegree
  let v : Fin (d + 1) → R := fun j ↦ M.coeff j
  have hmulVec : hankelMatrix L (d + 1) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hankelMatrix_apply, v, Pi.zero_apply]
    have hsum : ∑ j : Fin (d + 1), L (X ^ ((i : ℕ) + (j : ℕ))) * M.coeff j =
        L (X ^ (i : ℕ) * M) := by
      conv_rhs => rw [as_sum_range_C_mul_X_pow M, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
        map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show X ^ (i : ℕ) * (C (M.coeff j) * X ^ (j : ℕ)) =
          M.coeff j • X ^ ((i : ℕ) + (j : ℕ)) by rw [smul_eq_C_mul, pow_add]; ring,
        map_smul, smul_eq_mul, mul_comm]
    rw [hsum, horth i]
  have hadj := congrArg (fun w ↦ ((hankelMatrix L (d + 1)).adjugate *ᵥ w) (Fin.last d)) hmulVec
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hadj
  have hlead : v (Fin.last d) = M.leadingCoeff := rfl
  rw [hlead] at hadj
  exact mul_ne_zero (hL.det_ne_zero (d + 1)) (leadingCoeff_ne_zero.mpr hM) hadj

end LaurentRemainder

/-! ### 4. Canonical Gram–Schmidt Sequence, Recurrence, and Casoratian -/

section GenericCasoratian
variable {R : Type*} [CommRing R]

private theorem monicThreeTerm_shifted_succ (α β : ℕ → R) (m : ℕ) :
    monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) (m + 1) =
      (X - C (α (m + 1))) * monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) m -
        C (β (m + 1)) *
          (if m = 0 then 0 else
            monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) (m - 1)) := by
  cases m with
  | zero => simp
  | succ k => simp [monicThreeTerm_add_two]

/-- **Generic Casoratian Identity** for `monicThreeTerm α β` and its shifted sequence
`q n = monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) n` over any commutative ring. -/
theorem casoratian_monicThreeTerm (α β : ℕ → R) (n : ℕ) :
    monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) n * monicThreeTerm α β n -
      monicThreeTerm α β (n + 1) *
        (if n = 0 then 0 else
          monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) (n - 1)) =
      C (∏ j ∈ Finset.range n, β (j + 1)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      monicThreeTerm_shifted_succ α β m, show m + 1 + 1 = m + 2 by rfl, monicThreeTerm_add_two]
    have hstep :
        ((X - C (α (m + 1))) * monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) m -
            C (β (m + 1)) *
              (if m = 0 then 0 else
                monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) (m - 1))) *
            monicThreeTerm α β (m + 1) -
          ((X - C (α (m + 1))) * monicThreeTerm α β (m + 1) -
            C (β (m + 1)) * monicThreeTerm α β m) *
            monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) m =
          C (β (m + 1)) *
            (monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) m * monicThreeTerm α β m -
              monicThreeTerm α β (m + 1) *
                (if m = 0 then 0 else
                  monicThreeTerm (fun k ↦ α (k + 1)) (fun k ↦ β (k + 1)) (m - 1))) := by
      ring
    rw [hstep, ih, ← C_mul, Finset.prod_range_succ, mul_comm (β (m + 1))]

end GenericCasoratian

section GramSchmidt
variable {K : Type*} [Field K]

/-- Canonical monic Gram–Schmidt orthogonal polynomial sequence attached to `U : K[X] →ₗ[K] K`,
defined by strong recursion `P n = X^n - ∑ k < n, (U(X^n P_k) / U(P_k^2)) P_k`. -/
@[expose] def orthogSeq (U : K[X] →ₗ[K] K) (n : ℕ) : K[X] :=
  X ^ n - ∑ k : Fin n, C (U (X ^ n * orthogSeq U k) / U (orthogSeq U k ^ 2)) * orthogSeq U k
termination_by n
decreasing_by exact k.isLt

/-- Definitional expansion of `orthogSeq`. -/
theorem orthogSeq_def (U : K[X] →ₗ[K] K) (n : ℕ) :
    orthogSeq U n =
      X ^ n -
        ∑ k : Fin n, C (U (X ^ n * orthogSeq U k) / U (orthogSeq U k ^ 2)) * orthogSeq U k := by
  rw [orthogSeq]

/-- Base value `orthogSeq U 0 = 1`. -/
@[simp, grind =] theorem orthogSeq_zero (U : K[X] →ₗ[K] K) : orthogSeq U 0 = 1 := by
  rw [orthogSeq_def]; simp

private theorem monic_and_natDegree_orthogSeq (U : K[X] →ₗ[K] K) (n : ℕ) :
    (orthogSeq U n).Monic ∧ (orthogSeq U n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let S : K[X] :=
      ∑ k : Fin n, C (U (X ^ n * orthogSeq U k) / U (orthogSeq U k ^ 2)) * orthogSeq U k
    have hS_deg : S.degree < (n : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_)
      intro k _
      have hk_deg : (orthogSeq U k).degree = (k : WithBot ℕ) :=
        (degree_eq_natDegree (ih k k.isLt).1.ne_zero).trans (congrArg Nat.cast (ih k k.isLt).2)
      refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le le_rfl).trans_lt ?_)
      rw [zero_add, hk_deg]; exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr k.isLt)
    have hS_lt_X : S.degree < (X ^ n : K[X]).degree := by rw [degree_X_pow]; exact hS_deg
    have hmon : (orthogSeq U n).Monic := by
      rw [orthogSeq_def]
      change (X ^ n - S).Monic
      exact (monic_X_pow n).sub_of_left hS_lt_X
    have hdeg_eq : (orthogSeq U n).degree = (n : WithBot ℕ) := by
      rw [orthogSeq_def]
      change (X ^ n - S).degree = (n : WithBot ℕ)
      exact (degree_sub_eq_left_of_degree_lt hS_lt_X).trans (degree_X_pow n)
    exact ⟨hmon, natDegree_eq_of_degree_eq_some hdeg_eq⟩

/-- Every `orthogSeq U n` is monic. -/
theorem monic_orthogSeq (U : K[X] →ₗ[K] K) (n : ℕ) : (orthogSeq U n).Monic :=
  (monic_and_natDegree_orthogSeq U n).1

/-- Exact `natDegree` of `orthogSeq U n`. -/
@[simp, grind =] theorem natDegree_orthogSeq (U : K[X] →ₗ[K] K) (n : ℕ) :
    (orthogSeq U n).natDegree = n :=
  (monic_and_natDegree_orthogSeq U n).2

/-- Every `orthogSeq U n` is nonzero. -/
theorem orthogSeq_ne_zero (U : K[X] →ₗ[K] K) (n : ℕ) : orthogSeq U n ≠ 0 :=
  (monic_orthogSeq U n).ne_zero

private theorem orthogSeq_coeff_self (U : K[X] →ₗ[K] K) (n : ℕ) :
    (orthogSeq U n).coeff n = 1 := by
  have hdeg := natDegree_orthogSeq U n
  calc
    (orthogSeq U n).coeff n = (orthogSeq U n).coeff (orthogSeq U n).natDegree := by rw [hdeg]
    _ = 1 := (monic_orthogSeq U n).leadingCoeff

private theorem orthogSeq_orthogonal_and_sq_ne_zero {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U)
    (n : ℕ) :
    (∀ j < n, U (orthogSeq U n * orthogSeq U j) = 0) ∧ U (orthogSeq U n ^ 2) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have horth : ∀ j < n, U (orthogSeq U n * orthogSeq U j) = 0 := fun j hj ↦ by
      let j' : Fin n := ⟨j, hj⟩
      rw [orthogSeq_def, sub_mul, Finset.sum_mul, map_sub, map_sum, Finset.sum_eq_single j']
      · rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← sq,
          div_mul_cancel₀ _ (ih j hj).2, sub_self]
      · intro k _ hkj
        rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul]
        have hkm : U (orthogSeq U k * orthogSeq U j') = 0 := by
          rcases lt_trichotomy (k : ℕ) j with hlt | heq | hgt
          · rw [mul_comm]; exact (ih j hj).1 k hlt
          · exact absurd (Fin.ext heq) hkj
          · exact (ih k k.isLt).1 j hgt
        rw [hkm, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ j') hmem
    have hpref : IsOrthogonalPrefix U (orthogSeq U) (n + 1) := by
      refine ⟨fun i _ ↦ ⟨natDegree_orthogSeq U i, orthogSeq_ne_zero U i⟩, ?_⟩
      intro a ha b hb hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · rw [mul_comm]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hb) with rfl | hbn
        · exact horth a hlt
        · exact (ih b hbn).1 a hlt
      · exact absurd rfl hab
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ha) with rfl | han
        · exact horth b hgt
        · exact (ih a han).1 b hgt
    have hgram := prod_leadingCoeff_sq_mul_det_hankelMatrix hpref
    have hprod_ne : ∏ i : Fin (n + 1), U (orthogSeq U i ^ 2) ≠ 0 := by
      rw [← hgram]
      exact mul_ne_zero (pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (monic_orthogSeq U i).leadingCoeff.symm ▸ one_ne_zero)) (hU.det_ne_zero (n + 1))
    rw [Fin.prod_univ_castSucc, Fin.val_last] at hprod_ne
    exact ⟨horth, right_ne_zero_of_mul hprod_ne⟩

/-- Pairwise `U`-orthogonality of `orthogSeq U` when `IsQuasiDefinite U`. -/
theorem apply_orthogSeq_mul_eq_zero {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) {i j : ℕ}
    (hij : i ≠ j) : U (orthogSeq U i * orthogSeq U j) = 0 := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [mul_comm]; exact (orthogSeq_orthogonal_and_sq_ne_zero hU j).1 i hlt
  · exact absurd rfl hij
  · exact (orthogSeq_orthogonal_and_sq_ne_zero hU i).1 j hgt

/-- Nonvanishing of `U (orthogSeq U n ^ 2)` when `IsQuasiDefinite U`. -/
theorem apply_sq_orthogSeq_ne_zero {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    U (orthogSeq U n ^ 2) ≠ 0 :=
  (orthogSeq_orthogonal_and_sq_ne_zero hU n).2

/-- `(orthogSeq U n)_{n ≥ 0}` is a formal orthogonal polynomial family for `U` whenever
`IsQuasiDefinite U`. -/
theorem isOrthogonalFamily_orthogSeq {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) :
    IsOrthogonalFamily U (orthogSeq U) :=
  ⟨fun i ↦ ⟨natDegree_orthogSeq U i, orthogSeq_ne_zero U i⟩,
    fun _ _ hij ↦ apply_orthogSeq_mul_eq_zero hU hij, apply_sq_orthogSeq_ne_zero hU⟩

/-- Lower-degree orthogonality: `U (orthogSeq U n * q) = 0` whenever `q.degree < n`. -/
theorem apply_orthogSeq_mul_eq_zero_of_degree_lt {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U)
    {n : ℕ} {q : K[X]} (hq : q.degree < n) : U (orthogSeq U n * q) = 0 :=
  (isOrthogonalFamily_orthogSeq hU).apply_mul_eq_zero_of_degree_lt hq

/-- Monomial orthogonality: `U (X ^ j * orthogSeq U n) = 0` for all `j < n`. -/
theorem apply_X_pow_mul_orthogSeq_eq_zero {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) {j n : ℕ}
    (hjn : j < n) : U (X ^ j * orthogSeq U n) = 0 :=
  (isOrthogonalFamily_orthogSeq hU).apply_X_pow_mul_eq_zero_of_lt hjn

private theorem degree_sub_lt_of_coeff_eq {P Q : K[X]} {m : ℕ}
    (hPd : P.natDegree ≤ m) (hQd : Q.natDegree ≤ m) (hc : P.coeff m = Q.coeff m) :
    (P - Q).degree < (m : WithBot ℕ) := by
  by_cases h0 : P - Q = 0
  · simp [h0]
  · rw [degree_eq_natDegree h0, Nat.cast_lt]
    refine lt_of_le_of_ne ((natDegree_sub_le _ _).trans (max_le hPd hQd)) fun heq ↦ ?_
    exact (leadingCoeff_ne_zero.mpr h0) (by rw [leadingCoeff, heq, coeff_sub, hc, sub_self])

private theorem eq_zero_of_degree_lt_of_mul_orthogSeq {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U)
    {n : ℕ} {R : K[X]} (hR_deg : R.degree < n)
    (horth : ∀ j < n, U (R * orthogSeq U j) = 0) : R = 0 := by
  by_contra hR_ne
  let k : ℕ := R.natDegree
  have hk_lt : k < n := by rwa [degree_eq_natDegree hR_ne, Nat.cast_lt] at hR_deg
  have hrem_deg : (R - C R.leadingCoeff * orthogSeq U k).degree < (k : WithBot ℕ) :=
    degree_sub_lt_of_coeff_eq le_rfl
      ((natDegree_C_mul_le _ _).trans (natDegree_orthogSeq U k).le)
      (by rw [coeff_C_mul, orthogSeq_coeff_self U k, mul_one]; rfl)
  have hzero := horth k hk_lt
  rw [show R * orthogSeq U k =
      C R.leadingCoeff * orthogSeq U k ^ 2 +
        orthogSeq U k * (R - C R.leadingCoeff * orthogSeq U k) by ring,
    map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    apply_orthogSeq_mul_eq_zero_of_degree_lt hU hrem_deg, add_zero] at hzero
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hR_ne) (apply_sq_orthogSeq_ne_zero hU k) hzero

/-- **Uniqueness of Monic Orthogonal Polynomials**: if `Q` is monic of degree `n` and
`U (X ^ j * Q) = 0` for all `j < n`, then `Q = orthogSeq U n`. -/
theorem eq_orthogSeq_of_monic_orthogonal {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U)
    {n : ℕ} {Q : K[X]} (hQm : Q.Monic) (hQd : Q.natDegree = n)
    (hQorth : ∀ j < n, U (X ^ j * Q) = 0) : Q = orthogSeq U n := by
  have hdiff_deg : (Q - orthogSeq U n).degree < n :=
    degree_sub_lt_of_coeff_eq hQd.le (natDegree_orthogSeq U n).le
      (by rw [show Q.coeff n = 1 by rw [← hQd, coeff_natDegree, hQm.leadingCoeff],
        orthogSeq_coeff_self U n])
  refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_mul_orthogSeq hU hdiff_deg fun j hj ↦ ?_)
  rw [sub_mul, map_sub, apply_mul_eq_zero_of_forall_lt_X_pow hQorth
    (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ((natDegree_orthogSeq U j).symm ▸ hj))),
    apply_orthogSeq_mul_eq_zero hU hj.ne', sub_zero]

/-- Three-term diagonal recurrence coefficient `β_n = U(X P_n^2) / U(P_n^2)`. -/
@[expose] def orthogBeta (U : K[X] →ₗ[K] K) (n : ℕ) : K :=
  U (X * orthogSeq U n ^ 2) / U (orthogSeq U n ^ 2)

/-- Definitional expansion of `orthogBeta`. -/
theorem orthogBeta_def (U : K[X] →ₗ[K] K) (n : ℕ) :
    orthogBeta U n = U (X * orthogSeq U n ^ 2) / U (orthogSeq U n ^ 2) := rfl

/-- Three-term off-diagonal recurrence coefficient `γ_0 = 1`, `γ_n = U(P_n^2) / U(P_{n-1}^2)`
for `n ≥ 1`. -/
@[expose] def orthogGamma (U : K[X] →ₗ[K] K) (n : ℕ) : K :=
  if n = 0 then 1 else U (orthogSeq U n ^ 2) / U (orthogSeq U (n - 1) ^ 2)

/-- Definitional expansion of `orthogGamma`. -/
theorem orthogGamma_def (U : K[X] →ₗ[K] K) (n : ℕ) :
    orthogGamma U n = if n = 0 then 1 else U (orthogSeq U n ^ 2) / U (orthogSeq U (n - 1) ^ 2) :=
  rfl

/-- Base value `orthogGamma U 0 = 1`. -/
@[simp, grind =] theorem orthogGamma_zero (U : K[X] →ₗ[K] K) : orthogGamma U 0 = 1 := rfl

/-- Positive-index value `orthogGamma U (n + 1) = U(P_{n+1}^2) / U(P_n^2)`. -/
theorem orthogGamma_succ (U : K[X] →ₗ[K] K) (n : ℕ) :
    orthogGamma U (n + 1) = U (orthogSeq U (n + 1) ^ 2) / U (orthogSeq U n ^ 2) := rfl

/-- When `IsQuasiDefinite U`, every `orthogGamma U n` is nonzero. -/
theorem orthogGamma_ne_zero {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    orthogGamma U n ≠ 0 := by
  rw [orthogGamma_def]
  split_ifs with hn
  · exact one_ne_zero
  · exact div_ne_zero (apply_sq_orthogSeq_ne_zero hU n) (apply_sq_orthogSeq_ne_zero hU (n - 1))

/-- Explicit degree-1 formula `orthogSeq U 1 = X - C (orthogBeta U 0)`. -/
theorem orthogSeq_one (U : K[X] →ₗ[K] K) : orthogSeq U 1 = X - C (orthogBeta U 0) := by
  rw [orthogSeq_def, Fin.sum_univ_one]
  simp [orthogBeta_def]

/-- **Three-Term Recurrence** for `orthogSeq U`: for every `n : ℕ`,
`P_{n+1} = (X - β_n) P_n - (if n = 0 then 0 else γ_n P_{n-1})`. -/
theorem orthogSeq_succ_eq {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    orthogSeq U (n + 1) =
      (X - C (orthogBeta U n)) * orthogSeq U n -
        if n = 0 then 0 else C (orthogGamma U n) * orthogSeq U (n - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [orthogSeq_one]
  · rw [ite_eq_right hn0]
    let RHS : K[X] :=
      (X - C (orthogBeta U n)) * orthogSeq U n - C (orthogGamma U n) * orthogSeq U (n - 1)
    change orthogSeq U (n + 1) = RHS
    have hX_mon : ((X - C (orthogBeta U n)) * orthogSeq U n).Monic :=
      (monic_X_sub_C _).mul (monic_orthogSeq U n)
    have hX_deg : ((X - C (orthogBeta U n)) * orthogSeq U n).natDegree = n + 1 := by
      rw [(monic_X_sub_C _).natDegree_mul (monic_orthogSeq U n), natDegree_X_sub_C,
        natDegree_orthogSeq, add_comm]
    have hlo_deg : (C (orthogGamma U n) * orthogSeq U (n - 1)).natDegree < n + 1 :=
      (natDegree_C_mul_le _ _).trans_lt ((natDegree_orthogSeq U (n - 1)).le.trans_lt (by omega))
    have hRHS_deg : RHS.natDegree = n + 1 :=
      (natDegree_sub_eq_left_of_natDegree_lt (hX_deg.symm ▸ hlo_deg)).trans hX_deg
    have hRHS_coeff : RHS.coeff (n + 1) = 1 := by
      have hX_c : ((X - C (orthogBeta U n)) * orthogSeq U n).coeff (n + 1) = 1 := by
        rw [← hX_deg, coeff_natDegree, hX_mon.leadingCoeff]
      dsimp [RHS]; rw [hX_c, coeff_eq_zero_of_natDegree_lt hlo_deg, sub_zero]
    have hdiff_deg : (orthogSeq U (n + 1) - RHS).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
      degree_sub_lt_of_coeff_eq (natDegree_orthogSeq U (n + 1)).le hRHS_deg.le
        (by rw [orthogSeq_coeff_self U (n + 1), hRHS_coeff])
    have hRHS_orth : ∀ i < n + 1, U (RHS * orthogSeq U i) = 0 := fun i hi ↦ by
      dsimp [RHS]; rw [sub_mul, map_sub]
      rcases lt_trichotomy i (n - 1) with hlt | rfl | hgt
      · have h1 : U ((X - C (orthogBeta U n)) * orthogSeq U n * orthogSeq U i) = 0 := by
          rw [show (X - C (orthogBeta U n)) * orthogSeq U n * orthogSeq U i =
              orthogSeq U n * ((X - C (orthogBeta U n)) * orthogSeq U i) by ring]
          refine apply_orthogSeq_mul_eq_zero_of_degree_lt hU ((degree_mul_le _ _).trans_lt ?_)
          rw [degree_X_sub_C, degree_eq_natDegree (orthogSeq_ne_zero U i), natDegree_orthogSeq]
          exact_mod_cast (by omega : 1 + i < n)
        have h2 : U (C (orthogGamma U n) * orthogSeq U (n - 1) * orthogSeq U i) = 0 := by
          rw [mul_assoc, ← smul_eq_C_mul, map_smul, apply_orthogSeq_mul_eq_zero hU (by omega),
            smul_zero]
        rw [h1, h2, sub_zero]
      · have hdeg1 : (X * orthogSeq U (n - 1)).natDegree = n := by
          rw [monic_X.natDegree_mul (monic_orthogSeq U (n - 1)), natDegree_X,
            natDegree_orthogSeq]; omega
        have hXc : (X * orthogSeq U (n - 1)).coeff n = 1 := by
          nth_rw 2 [← hdeg1]; exact (monic_X.mul (monic_orthogSeq U (n - 1))).leadingCoeff
        have hdiff_deg' : (X * orthogSeq U (n - 1) - orthogSeq U n).degree < (n : WithBot ℕ) :=
          degree_sub_lt_of_coeff_eq hdeg1.le (natDegree_orthogSeq U n).le
            (by rw [hXc, orthogSeq_coeff_self U n])
        have hX_eval : U (X * orthogSeq U n * orthogSeq U (n - 1)) = U (orthogSeq U n ^ 2) := by
          rw [show X * orthogSeq U n * orthogSeq U (n - 1) =
              orthogSeq U n * (orthogSeq U n + (X * orthogSeq U (n - 1) - orthogSeq U n)) by ring,
            mul_add, map_add, apply_orthogSeq_mul_eq_zero_of_degree_lt hU hdiff_deg', add_zero, sq]
        rw [sub_mul, sub_mul, map_sub, mul_assoc (C (orthogBeta U n)), ← smul_eq_C_mul, map_smul,
          apply_orthogSeq_mul_eq_zero hU (by omega : n ≠ n - 1), smul_zero, sub_zero, hX_eval,
          mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← sq, orthogGamma_def,
          ite_eq_right hn0, div_mul_cancel₀ _ (apply_sq_orthogSeq_ne_zero hU (n - 1)), sub_self]
      · have hin : i = n := by omega
        subst hin
        rw [show (X - C (orthogBeta U i)) * orthogSeq U i * orthogSeq U i =
            X * orthogSeq U i ^ 2 - orthogBeta U i • (orthogSeq U i ^ 2) by
          rw [smul_eq_C_mul]; ring,
          map_sub, map_smul, smul_eq_mul, orthogBeta_def,
          div_mul_cancel₀ _ (apply_sq_orthogSeq_ne_zero hU i), sub_self, mul_assoc,
          ← smul_eq_C_mul, map_smul, apply_orthogSeq_mul_eq_zero hU (by omega : i - 1 ≠ i),
          smul_zero, sub_zero]
    refine sub_eq_zero.mp (eq_zero_of_degree_lt_of_mul_orthogSeq hU hdiff_deg fun j hj ↦ ?_)
    rw [sub_mul, map_sub, apply_orthogSeq_mul_eq_zero hU hj.ne', hRHS_orth j hj, sub_zero]

/-- Identification of `orthogSeq U` with `monicThreeTerm (orthogBeta U) (orthogGamma U)`. -/
theorem orthogSeq_eq_monicThreeTerm {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    orthogSeq U n = monicThreeTerm (orthogBeta U) (orthogGamma U) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [orthogSeq_one]
  | more m ih0 ih1 =>
    rw [orthogSeq_succ_eq hU (m + 1), ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      ih1, ih0, monicThreeTerm_add_two]

/-- Closed-form product formula for the squared norms `U (orthogSeq U n ^ 2)`. -/
theorem apply_sq_orthogSeq_eq_prod {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    U (orthogSeq U n ^ 2) = U 1 * ∏ j ∈ Finset.range n, orthogGamma U (j + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, orthogGamma_succ,
      mul_div_cancel₀ _ (apply_sq_orthogSeq_ne_zero hU m)]

/-- Shifted first associated polynomial sequence
`R_n := firstAssociated U (orthogSeq U (n + 1))`. -/
@[expose] def associatedSeq (U : K[X] →ₗ[K] K) (n : ℕ) : K[X] :=
  firstAssociated U (orthogSeq U (n + 1))

/-- Definitional expansion of `associatedSeq`. -/
theorem associatedSeq_def (U : K[X] →ₗ[K] K) (n : ℕ) :
    associatedSeq U n = firstAssociated U (orthogSeq U (n + 1)) := rfl

/-- Predecessor sequence `R_{n-1}` (`0` at `n = 0`, `associatedSeq U (n - 1)` for `n ≥ 1`). -/
@[expose] def associatedSeqPred (U : K[X] →ₗ[K] K) (n : ℕ) : K[X] :=
  if n = 0 then 0 else associatedSeq U (n - 1)

/-- Definitional expansion of `associatedSeqPred`. -/
theorem associatedSeqPred_def (U : K[X] →ₗ[K] K) (n : ℕ) :
    associatedSeqPred U n = if n = 0 then 0 else associatedSeq U (n - 1) := rfl

/-- Base value `associatedSeqPred U 0 = 0`. -/
@[simp, grind =] theorem associatedSeqPred_zero (U : K[X] →ₗ[K] K) :
    associatedSeqPred U 0 = 0 := rfl

/-- Successor value `associatedSeqPred U (n + 1) = associatedSeq U n`. -/
@[simp, grind =] theorem associatedSeqPred_succ (U : K[X] →ₗ[K] K) (n : ℕ) :
    associatedSeqPred U (n + 1) = associatedSeq U n := rfl

/-- Base value `associatedSeq U 0 = 1` when `U 1 = 1`. -/
theorem associatedSeq_zero {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1) : associatedSeq U 0 = 1 := by
  rw [associatedSeq_def, zero_add, orthogSeq_one, firstAssociated_X_sub_C, hU1, C_1]

/-- First shifted associated polynomial `associatedSeq U 1 = X - C (orthogBeta U 1)`. -/
theorem associatedSeq_one {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1) (hU : IsQuasiDefinite U) :
    associatedSeq U 1 = X - C (orthogBeta U 1) := by
  rw [associatedSeq_def, show (1 : ℕ) + 1 = 1 + 1 by rfl, orthogSeq_succ_eq hU 1,
    ite_eq_right one_ne_zero, Nat.sub_self, orthogSeq_zero, map_sub, firstAssociated_X_sub_C_mul,
    ← smul_eq_C_mul, map_smul, firstAssociated_one, smul_zero, sub_zero, ← associatedSeq_def,
    associatedSeq_zero hU1, mul_one, show U (orthogSeq U 1) = 0 by
      simpa using apply_X_pow_mul_orthogSeq_eq_zero hU Nat.zero_lt_one, C_0, add_zero]

/-- **Shifted Three-Term Recurrence** for `associatedSeq U` when `IsQuasiDefinite U`. -/
theorem associatedSeq_add_two {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    associatedSeq U (n + 2) =
      (X - C (orthogBeta U (n + 2))) * associatedSeq U (n + 1) -
        C (orthogGamma U (n + 2)) * associatedSeq U n := by
  rw [associatedSeq_def, show n + 2 + 1 = (n + 2) + 1 by rfl, orthogSeq_succ_eq hU (n + 2),
    ite_eq_right (Nat.succ_ne_zero (n + 1)), show n + 2 - 1 = n + 1 by omega, map_sub,
    firstAssociated_X_sub_C_mul, ← smul_eq_C_mul, map_smul, smul_eq_C_mul,
    show U (orthogSeq U (n + 2)) = 0 by
      simpa using apply_X_pow_mul_orthogSeq_eq_zero hU (Nat.succ_pos (n + 1)),
    C_0, add_zero, ← associatedSeq_def, ← associatedSeq_def]

/-- Identification of `associatedSeq U` with the shifted `monicThreeTerm` sequence. -/
theorem associatedSeq_eq_monicThreeTerm {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1)
    (hU : IsQuasiDefinite U) (n : ℕ) :
    associatedSeq U n =
      monicThreeTerm (fun k ↦ orthogBeta U (k + 1)) (fun k ↦ orthogGamma U (k + 1)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [associatedSeq_zero hU1]
  | one => simp [associatedSeq_one hU1 hU]
  | more m ih0 ih1 =>
    rw [associatedSeq_add_two hU m, ih1, ih0, monicThreeTerm_add_two]

/-- Every `associatedSeq U n` is monic when `U 1 = 1`. -/
theorem monic_associatedSeq {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1) (n : ℕ) :
    (associatedSeq U n).Monic :=
  (firstAssociated_monic_of_apply_one U (monic_orthogSeq U (n + 1))
    (by rw [natDegree_orthogSeq]; omega) hU1).1

/-- Exact `natDegree` of `associatedSeq U n` when `U 1 = 1`. -/
theorem natDegree_associatedSeq {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1) (n : ℕ) :
    (associatedSeq U n).natDegree = n := by
  have h := (firstAssociated_monic_of_apply_one U (monic_orthogSeq U (n + 1))
    (by rw [natDegree_orthogSeq]; omega) hU1).2
  rwa [natDegree_orthogSeq, Nat.add_sub_cancel] at h

/-- **Casoratian Identity** for `orthogSeq U` and `associatedSeq U`:
`R_n * P_n - P_{n+1} * R_{n-1} = ∏_{j < n} γ_{j+1}`. -/
theorem casoratian_orthogSeq_associatedSeq {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1)
    (hU : IsQuasiDefinite U) (n : ℕ) :
    associatedSeq U n * orthogSeq U n - orthogSeq U (n + 1) * associatedSeqPred U n =
      C (∏ j ∈ Finset.range n, orthogGamma U (j + 1)) := by
  rw [associatedSeqPred_def, orthogSeq_eq_monicThreeTerm hU n,
    orthogSeq_eq_monicThreeTerm hU (n + 1), associatedSeq_eq_monicThreeTerm hU1 hU n]
  have hpred : (if n = 0 then (0 : K[X]) else associatedSeq U (n - 1)) =
      if n = 0 then 0 else
        monicThreeTerm (fun k ↦ orthogBeta U (k + 1)) (fun k ↦ orthogGamma U (k + 1)) (n - 1) := by
    split_ifs with hn
    · rfl
    · exact associatedSeq_eq_monicThreeTerm hU1 hU (n - 1)
  rw [hpred]
  exact casoratian_monicThreeTerm (orthogBeta U) (orthogGamma U) n

end GramSchmidt

/-! ### 5. Stieltjes Padé Approximation -/

section Pade
variable {K : Type*} [Field K]

private theorem evalAtInf_coeff_lt_neg_natDegree {P : K[X]} {k : ℤ}
    (hk : k < -(P.natDegree : ℤ)) : (evalAtInf P).coeff k = 0 := by
  nth_rw 1 [as_sum_range_C_mul_X_pow P]
  rw [map_sum, coeff_finset_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, evalAtInf_C, evalAtInf_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one, HahnSeries.coeff_single_of_ne (by omega : k ≠ -(i : ℤ))]

private theorem evalAtInf_coeff_neg_natDegree (P : K[X]) :
    (evalAtInf P).coeff (-(P.natDegree : ℤ)) = P.leadingCoeff := by
  nth_rw 1 [as_sum_range_C_mul_X_pow P]
  rw [map_sum, coeff_finset_sum, Finset.sum_eq_single P.natDegree]
  · rw [map_mul, evalAtInf_C, evalAtInf_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
      zero_add, mul_one, HahnSeries.coeff_single_same, leadingCoeff]
  · intro i _ hi
    rw [map_mul, evalAtInf_C, evalAtInf_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
      zero_add, mul_one, HahnSeries.coeff_single_of_ne (by omega : -(P.natDegree : ℤ) ≠ -(i : ℤ))]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

private theorem coeff_eq_leadingCoeff_of_orderTop {x : LaurentSeries K} {m : ℤ}
    (hm : x.orderTop = (m : WithTop ℤ)) : x.coeff m = x.leadingCoeff := by
  have hx : x ≠ 0 := HahnSeries.orderTop_ne_top.mp (by rw [hm]; exact WithTop.coe_ne_top)
  rw [HahnSeries.leadingCoeff_of_ne_zero hx,
    show x.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hx) = m from
      (WithTop.untop_eq_iff _).mpr hm]

/-- **Invertibility of Monic Polynomials at Infinity**: if `P : K[X]` is monic of degree `d`, then
`evalAtInf P` is a unit in `LaurentSeries K` with `orderTop = -d`, and `(evalAtInf P)⁻¹` has
`orderTop = d` and leading coefficient `1` at `d`. -/
theorem isUnit_evalAtInf_of_monic {P : K[X]} {d : ℕ} (hPm : P.Monic) (hPd : P.natDegree = d) :
    IsUnit (evalAtInf P) ∧ (evalAtInf P).orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ) ∧
      (evalAtInf P)⁻¹.orderTop = ((d : ℤ) : WithTop ℤ) ∧ (evalAtInf P)⁻¹.coeff (d : ℤ) = 1 := by
  have hc_neg : (evalAtInf P).coeff (-(d : ℤ)) = 1 := by
    rw [← hPd, evalAtInf_coeff_neg_natDegree, hPm.leadingCoeff]
  have hne : evalAtInf P ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hc_neg]; exact one_ne_zero)
  have hord : (evalAtInf P).orderTop = ((-(d : ℤ) : ℤ) : WithTop ℤ) := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hc_neg]; exact one_ne_zero))
      (HahnSeries.le_orderTop_iff_forall.mpr fun j hj ↦ ?_)
    exact evalAtInf_coeff_lt_neg_natDegree (by rw [hPd]; exact WithTop.coe_lt_coe.mp hj)
  have hinv_ne : (evalAtInf P)⁻¹ ≠ 0 := inv_ne_zero hne
  have hmul : (evalAtInf P)⁻¹ * evalAtInf P = 1 := inv_mul_cancel₀ hne
  have hord_mul := congrArg HahnSeries.orderTop hmul
  rw [HahnSeries.orderTop_mul, hord, HahnSeries.orderTop_one] at hord_mul
  have hinv_ord : (evalAtInf P)⁻¹.orderTop = ((d : ℤ) : WithTop ℤ) := by
    cases h : (evalAtInf P)⁻¹.orderTop with
    | top => exact absurd h (HahnSeries.orderTop_ne_top.mpr hinv_ne)
    | coe m =>
      rw [h, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hord_mul
      rw [WithTop.coe_eq_coe]; omega
  have hlc : (evalAtInf P).leadingCoeff = 1 := by
    rw [← coeff_eq_leadingCoeff_of_orderTop hord, hc_neg]
  have hinv_lc : (evalAtInf P)⁻¹.leadingCoeff = 1 := by
    have hlc_mul := congrArg HahnSeries.leadingCoeff hmul
    rwa [HahnSeries.leadingCoeff_mul, hlc, mul_one, HahnSeries.leadingCoeff_one] at hlc_mul
  exact ⟨isUnit_iff_ne_zero.mpr hne, hord, hinv_ord,
    by rw [coeff_eq_leadingCoeff_of_orderTop hinv_ord, hinv_lc]⟩

private theorem padeError_factor_orderTop_and_leadingCoeff {U : K[X] →ₗ[K] K}
    (hU : IsQuasiDefinite U) (n : ℕ) :
    let Δ := evalAtInf (orthogSeq U (n + 1)) * stieltjesSeries U -
      evalAtInf (associatedSeq U n)
    Δ.orderTop = (((n : ℤ) + 2 : ℤ) : WithTop ℤ) ∧
      Δ.leadingCoeff = U (orthogSeq U (n + 1) ^ 2) := by
  intro Δ
  have hΔ_zero : ∀ k : ℤ, k < (n : ℤ) + 2 → Δ.coeff k = 0 := fun k hk ↦ by
    rcases le_or_gt k 0 with hk0 | hkpos
    · exact evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_nonpos U _ hk0
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).natAbs, by omega⟩
      rw [show Δ = evalAtInf (orthogSeq U (n + 1)) * stieltjesSeries U -
          evalAtInf (associatedSeq U n) from rfl,
        hm, associatedSeq_def, evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_succ]
      exact apply_X_pow_mul_orthogSeq_eq_zero hU (by omega)
  have hΔ_top_coeff : Δ.coeff ((n : ℤ) + 2) = U (orthogSeq U (n + 1) ^ 2) := by
    rw [show Δ = evalAtInf (orthogSeq U (n + 1)) * stieltjesSeries U -
        evalAtInf (associatedSeq U n) from rfl,
      show (n : ℤ) + 2 = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring, associatedSeq_def,
      evalAtInf_mul_stieltjesSeries_sub_firstAssociated_coeff_succ]
    have hdiff_deg : (X ^ (n + 1) - orthogSeq U (n + 1)).degree < ((n + 1 : ℕ) : WithBot ℕ) :=
      degree_sub_lt_of_coeff_eq (natDegree_X_pow_le _) (natDegree_orthogSeq U (n + 1)).le
        (by rw [coeff_X_pow_self, orthogSeq_coeff_self U (n + 1)])
    rw [show X ^ (n + 1) * orthogSeq U (n + 1) =
        orthogSeq U (n + 1) ^ 2 +
          orthogSeq U (n + 1) * (X ^ (n + 1) - orthogSeq U (n + 1)) by ring,
      map_add, apply_orthogSeq_mul_eq_zero_of_degree_lt hU hdiff_deg, add_zero]
  have hΔ_top_ne : Δ.coeff ((n : ℤ) + 2) ≠ 0 := by
    rw [hΔ_top_coeff]; exact apply_sq_orthogSeq_ne_zero hU (n + 1)
  have hΔ_ord : Δ.orderTop = (((n : ℤ) + 2 : ℤ) : WithTop ℤ) :=
    le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hΔ_top_ne)
      (HahnSeries.le_orderTop_iff_forall.mpr fun j hj ↦ hΔ_zero j (WithTop.coe_lt_coe.mp hj))
  exact ⟨hΔ_ord, by rw [← coeff_eq_leadingCoeff_of_orderTop hΔ_ord, hΔ_top_coeff]⟩

/-- **Stieltjes Padé Approximation Order**: for any quasi-definite `U : K[X] →ₗ[K] K`, the error
`stieltjesSeries U - evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹`
has exact formal order `2 * n + 3` at `u = 0`. -/
theorem padeError_orderTop {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) :
    (stieltjesSeries U -
        evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹).orderTop =
      ((2 * (n : ℤ) + 3 : ℤ) : WithTop ℤ) := by
  have hP := isUnit_evalAtInf_of_monic (monic_orthogSeq U (n + 1)) (natDegree_orthogSeq U (n + 1))
  have hΔ := padeError_factor_orderTop_and_leadingCoeff hU n
  have hη : stieltjesSeries U -
      evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹ =
      (evalAtInf (orthogSeq U (n + 1)))⁻¹ *
        (evalAtInf (orthogSeq U (n + 1)) * stieltjesSeries U - evalAtInf (associatedSeq U n)) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hP.1.ne_zero, one_mul, mul_comm]
  rw [hη, HahnSeries.orderTop_mul, hP.2.2.1, hΔ.1, ← WithTop.coe_add, WithTop.coe_eq_coe]
  push_cast; ring

/-- Vanishing of Padé error coefficients below `2 * n + 3`. -/
theorem padeError_coeff_lt {U : K[X] →ₗ[K] K} (hU : IsQuasiDefinite U) (n : ℕ) {k : ℤ}
    (hk : k < 2 * (n : ℤ) + 3) :
    (stieltjesSeries U -
        evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹).coeff k = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop
    ((WithTop.coe_lt_coe.mpr hk).trans_eq (padeError_orderTop hU n).symm)

/-- **Leading Padé Error Coefficient**: when `U 1 = 1` and `IsQuasiDefinite U`, the `(2n + 3)`-th
coefficient of
`stieltjesSeries U - evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹`
equals `∏ j ∈ Finset.range (n + 1), orthogGamma U (j + 1)`. -/
theorem padeError_coeff_eq {U : K[X] →ₗ[K] K} (hU1 : U 1 = 1) (hU : IsQuasiDefinite U) (n : ℕ) :
    (stieltjesSeries U -
        evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹).coeff
        (2 * (n : ℤ) + 3) =
      ∏ j ∈ Finset.range (n + 1), orthogGamma U (j + 1) := by
  have hP := isUnit_evalAtInf_of_monic (monic_orthogSeq U (n + 1)) (natDegree_orthogSeq U (n + 1))
  have hΔ := padeError_factor_orderTop_and_leadingCoeff hU n
  have hη : stieltjesSeries U -
      evalAtInf (associatedSeq U n) * (evalAtInf (orthogSeq U (n + 1)))⁻¹ =
      (evalAtInf (orthogSeq U (n + 1)))⁻¹ *
        (evalAtInf (orthogSeq U (n + 1)) * stieltjesSeries U - evalAtInf (associatedSeq U n)) := by
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hP.1.ne_zero, one_mul, mul_comm]
  have hPinv_lc : (evalAtInf (orthogSeq U (n + 1)))⁻¹.leadingCoeff = 1 := by
    rw [← coeff_eq_leadingCoeff_of_orderTop hP.2.2.1, hP.2.2.2]
  rw [coeff_eq_leadingCoeff_of_orderTop (padeError_orderTop hU n), hη, HahnSeries.leadingCoeff_mul,
    hPinv_lc, one_mul, hΔ.2, apply_sq_orthogSeq_eq_prod hU (n + 1), hU1, one_mul]

end Pade

/-! ### 6. Rational Semicircle Witness Sanity Checks -/

section Witnesses

/-- Normalization `chebyshevUFunctional 1 = 1` of the algebraic semicircle functional over `ℚ`. -/
theorem chebyshevUFunctional_one : chebyshevUFunctional 1 = 1 := by
  simpa [Chebyshev.U_zero] using chebyshevUFunctional_U_mul_U 0 0

/-- Irrationality witness over `ℚ`: `stieltjesSeries chebyshevUFunctional` is not rational. -/
theorem stieltjesSeries_mul_ne_evalAtInf_chebyshevUFunctional {M N : ℚ[X]} (hM : M ≠ 0) :
    evalAtInf M * stieltjesSeries chebyshevUFunctional ≠ evalAtInf N :=
  stieltjesSeries_mul_ne_evalAtInf_of_isQuasiDefinite isQuasiDefinite_chebyshevUFunctional hM

/-- Padé approximation witness over `ℚ`: the `(n + 1)`-step Padé error for `chebyshevUFunctional`
has exact formal order `2 * n + 3` with Casoratian product leading coefficient. -/
theorem padeError_chebyshevUFunctional (n : ℕ) :
    (stieltjesSeries chebyshevUFunctional -
        evalAtInf (associatedSeq chebyshevUFunctional n) *
          (evalAtInf (orthogSeq chebyshevUFunctional (n + 1)))⁻¹).orderTop =
      ((2 * (n : ℤ) + 3 : ℤ) : WithTop ℤ) ∧
      (stieltjesSeries chebyshevUFunctional -
        evalAtInf (associatedSeq chebyshevUFunctional n) *
          (evalAtInf (orthogSeq chebyshevUFunctional (n + 1)))⁻¹).coeff (2 * (n : ℤ) + 3) =
        ∏ j ∈ Finset.range (n + 1), orthogGamma chebyshevUFunctional (j + 1) :=
  ⟨padeError_orderTop isQuasiDefinite_chebyshevUFunctional n,
    padeError_coeff_eq chebyshevUFunctional_one isQuasiDefinite_chebyshevUFunctional n⟩

end Witnesses

end PaperLib.Polynomial

end

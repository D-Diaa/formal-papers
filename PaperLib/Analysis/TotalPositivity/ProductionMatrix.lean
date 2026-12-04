module

public import PaperLib.Algebra.Polynomial.CoeffwiseOrder
public import PaperLib.Analysis.TotalPositivity.Basic
public import PaperLib.Analysis.TotalPositivity.BidiagonalTridiagonal
public import PaperLib.LinearAlgebra.Matrix.RowFinite

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Production Matrices, Output Matrices, and Total Nonnegativity

This module develops infinite production matrices, output matrices, Hankel and Toeplitz total
nonnegativity, polynomial reversal, weighted binomial transformations, and the binomial
row-generating matrix method over partially ordered commutative rings.

## Main results

- `Matrix.IsHankelTotallyNonnegOfOrder`, `Matrix.IsHankelTotallyNonneg`,
  `Matrix.IsToeplitzTotallyNonnegOfOrder`, `Matrix.IsToeplitzTotallyNonneg`: order-`r` and full
  Hankel and lower-Toeplitz total nonnegativity.
- `Polynomial.revPolyAt`, `Matrix.isHankelTotallyNonnegOfOrder_revPolyAt_iff`,
  `Matrix.isHankelTotallyNonneg_revPolyAt_iff`: polynomial reversal preserves and reflects
  coefficientwise Hankel total nonnegativity for degree-bounded polynomial sequences.
- `Matrix.outputMatrix`, `Matrix.outputZeroCol`, `Matrix.shiftUp_finMul_outputMatrix`,
  `Matrix.eq_outputMatrix_of_shiftUp_finMul`,
  `Matrix.outputMatrix_eq_iff_eq_ltInv_finMul_shiftUp_finMul`, `Matrix.augmentedProdMatrix`,
  `Matrix.borderOne`, `Matrix.outputMatrix_eq_borderOne_finMul_augmentedProdMatrix`:
  output matrices, shift characterization, and augmented block factorization.
- `Matrix.outputMatrix_finMul_of_isLowerTriangular`: right-multiplication by a lower-triangular
  matrix with invertible diagonal entries.
- `Matrix.IsSumProdMinorsLe`, `Matrix.det_submatrix_outputMatrix_isSumProdMinorsLe`,
  `Matrix.IsTotallyNonnegOfOrder.outputMatrix`, `Matrix.IsTotallyNonneg.outputMatrix`: minors of
  `outputMatrix P` are sums of products of minors of `P`, preserving total nonnegativity.
- `Matrix.outputMatrix_smul_one_add_smul_shiftUp`,
  `Matrix.isTotallyNonneg_weightedBinomial_of_nonneg`,
  `Matrix.isTotallyNonneg_weightedBinomial_mvPolynomial`, `Matrix.isTotallyNonneg_binomial_int`,
  `Matrix.outputMatrix_smul_one_add_smul`,
  `Matrix.isTotallyNonnegOfOrder_outputMatrix_smul_one_add_smul_iff`: weighted binomial total
  nonnegativity and affine shifts `a • 1 + b • P`.
- `Matrix.hankelInf_outputZeroCol`,
  `Matrix.det_submatrix_hankelInf_outputZeroCol_isSumProdMinorsLe`,
  `Matrix.IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol`,
  `Matrix.hankelInf_outputZeroCol_smul_one_add_smul`,
  `Matrix.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul_iff`: Hankel factorization
  `H(a) = A(P) * A(Pᵀ)ᵀ`, minor positivity, and binomial congruence.
- `Matrix.binomRowGenMatrix_outputMatrix`,
  `Matrix.IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_rowFinitePoly`,
  `Matrix.IsTotallyNonneg.isHankelTotallyNonneg_rowFinitePoly`: binomial row-generating matrix
  method for coefficientwise Hankel total nonnegativity.

## Foundations

All proofs in this module use only standard Lean axioms.
-/

public section

open scoped Matrix BigOperators Polynomial LaurentPolynomial

/-! ### 1. Polynomial reversal at a fixed degree bound -/

namespace Polynomial

section RevPolyAt

/-- Reversal of a univariate polynomial `p` at degree bound `n`:
`revPolyAt n p = ∑ k ∈ Finset.range (n + 1), C (p.coeff k) * X ^ (n - k)`. -/
noncomputable def revPolyAt {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (n - k)

/-- Definitional equation for `Polynomial.revPolyAt`. -/
theorem revPolyAt_def {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) :
    revPolyAt n p =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ (n - k) := by rfl

/-- Coefficient formula for `Polynomial.revPolyAt`. -/
@[simp]
theorem coeff_revPolyAt {R : Type*} [Semiring R] (n : ℕ) (p : R[X]) (k : ℕ) :
    (revPolyAt n p).coeff k = if k ≤ n then p.coeff (n - k) else 0 := by
  rw [revPolyAt_def]
  change Polynomial.lcoeff R k _ = _
  rw [map_sum]
  split_ifs with hkn
  · rw [Finset.sum_eq_single (n - k)]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), mul_one]
    · intro j hj hne
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hne), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]

/-- Reversing twice at degree bound `n` recovers `p` whenever all coefficients above `n` vanish. -/
theorem revPolyAt_revPolyAt {R : Type*} [Semiring R] {n : ℕ} {p : R[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) : revPolyAt n (revPolyAt n p) = p := by
  ext k
  rw [coeff_revPolyAt]
  split_ifs with hkn
  · rw [coeff_revPolyAt, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le n k) h),
      Nat.sub_sub_self hkn]
  · exact (hdeg k (Nat.lt_of_not_ge hkn)).symm

end RevPolyAt

end Polynomial

namespace Matrix

/-! ### 2. Hankel and Toeplitz total nonnegativity and polynomial reversal -/

section HankelToeplitz

/-- Order-`r` Hankel total nonnegativity of a sequence `a : ℕ → R`. -/
def IsHankelTotallyNonnegOfOrder {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) : Prop := (hankelInf a).IsTotallyNonnegOfOrder r

/-- Definitional equation for `Matrix.IsHankelTotallyNonnegOfOrder`. -/
theorem isHankelTotallyNonnegOfOrder_def {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) :
    IsHankelTotallyNonnegOfOrder r a = (hankelInf a).IsTotallyNonnegOfOrder r := by rfl

/-- Characterization of `Matrix.IsHankelTotallyNonnegOfOrder`. -/
@[simp]
theorem isHankelTotallyNonnegOfOrder_iff {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) :
    IsHankelTotallyNonnegOfOrder r a ↔ (hankelInf a).IsTotallyNonnegOfOrder r := Iff.rfl

/-- Full Hankel total nonnegativity of a sequence `a : ℕ → R`. -/
def IsHankelTotallyNonneg {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) : Prop :=
  (hankelInf a).IsTotallyNonneg

/-- Definitional equation for `Matrix.IsHankelTotallyNonneg`. -/
theorem isHankelTotallyNonneg_def {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) :
    IsHankelTotallyNonneg a = (hankelInf a).IsTotallyNonneg := by rfl

/-- Characterization of `Matrix.IsHankelTotallyNonneg`. -/
@[simp]
theorem isHankelTotallyNonneg_iff {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) :
    IsHankelTotallyNonneg a ↔ (hankelInf a).IsTotallyNonneg := Iff.rfl

/-- Order-`r` Toeplitz total nonnegativity of a sequence `a : ℕ → R`. -/
def IsToeplitzTotallyNonnegOfOrder {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) : Prop := (lowerToeplitzInf a).IsTotallyNonnegOfOrder r

/-- Definitional equation for `Matrix.IsToeplitzTotallyNonnegOfOrder`. -/
theorem isToeplitzTotallyNonnegOfOrder_def {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) :
    IsToeplitzTotallyNonnegOfOrder r a =
      (lowerToeplitzInf a).IsTotallyNonnegOfOrder r := by rfl

/-- Characterization of `Matrix.IsToeplitzTotallyNonnegOfOrder`. -/
@[simp]
theorem isToeplitzTotallyNonnegOfOrder_iff {R : Type*} [CommRing R] [PartialOrder R]
    (r : ℕ) (a : ℕ → R) :
    IsToeplitzTotallyNonnegOfOrder r a ↔
      (lowerToeplitzInf a).IsTotallyNonnegOfOrder r := Iff.rfl

/-- Full Toeplitz total nonnegativity of a sequence `a : ℕ → R`. -/
def IsToeplitzTotallyNonneg {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) : Prop :=
  (lowerToeplitzInf a).IsTotallyNonneg

/-- Definitional equation for `Matrix.IsToeplitzTotallyNonneg`. -/
theorem isToeplitzTotallyNonneg_def {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) :
    IsToeplitzTotallyNonneg a = (lowerToeplitzInf a).IsTotallyNonneg := by rfl

/-- Characterization of `Matrix.IsToeplitzTotallyNonneg`. -/
@[simp]
theorem isToeplitzTotallyNonneg_iff {R : Type*} [CommRing R] [PartialOrder R] (a : ℕ → R) :
    IsToeplitzTotallyNonneg a ↔ (lowerToeplitzInf a).IsTotallyNonneg := Iff.rfl

private def intNegAddMonoidHom : ℤ →+ ℤ where
  toFun := Neg.neg
  map_zero' := neg_zero
  map_add' := neg_add

private noncomputable def laurentNegHom (R : Type*) [Semiring R] : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom R intNegAddMonoidHom

private lemma toLaurent_revPolyAt {R : Type*} [CommSemiring R] {n : ℕ} {p : R[X]}
    (hdeg : ∀ k > n, p.coeff k = 0) :
    (Polynomial.revPolyAt n p).toLaurent =
      LaurentPolynomial.T (n : ℤ) * laurentNegHom R p.toLaurent := by
  have hp_eq : p = ∑ k ∈ Finset.range (n + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k := by
    ext k; change _ = Polynomial.lcoeff R k _; rw [map_sum]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hne
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hne), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)) hnot
    · rw [hdeg k (Nat.lt_of_not_ge hkn)]
      refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
  rw [Polynomial.revPolyAt_def, map_sum]
  conv_rhs => rw [hp_eq]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hTneg : laurentNegHom R (LaurentPolynomial.T (k : ℤ)) =
      (LaurentPolynomial.T (-(k : ℤ)) : R[T;T⁻¹]) := by
    change AddMonoidAlgebra.mapDomain intNegAddMonoidHom (AddMonoidAlgebra.single (k : ℤ) 1) = _
    rw [AddMonoidAlgebra.mapDomain_single]; rfl
  have hCneg : laurentNegHom R (LaurentPolynomial.C (p.coeff k)) =
      (LaurentPolynomial.C (p.coeff k) : R[T;T⁻¹]) := by
    change AddMonoidAlgebra.mapDomain intNegAddMonoidHom
      (AddMonoidAlgebra.single (0 : ℤ) (p.coeff k)) = _
    rw [AddMonoidAlgebra.mapDomain_single]; rfl
  rw [map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X,
    LaurentPolynomial.T_pow, mul_one, map_mul, Polynomial.toLaurent_C, map_pow,
    Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one, map_mul, hCneg, hTneg,
    ← mul_assoc, mul_comm (LaurentPolynomial.T (n : ℤ)), mul_assoc, ← LaurentPolynomial.T_add]
  congr 2; omega

section CoeffwiseRev

open scoped CoeffwiseOrder

private lemma isHankelTotallyNonnegOfOrder_revPolyAt_of {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {r : ℕ} {p : ℕ → R[X]} (hdeg : ∀ n k, n < k → (p n).coeff k = 0)
    (hp : IsHankelTotallyNonnegOfOrder r p) :
    IsHankelTotallyNonnegOfOrder r (fun n ↦ Polynomial.revPolyAt n (p n)) := by
  rw [isHankelTotallyNonnegOfOrder_iff] at hp ⊢
  refine isTotallyNonnegOfOrder_of_map_ringHom (f := Polynomial.toLaurent)
    (fun _ hx ↦ Polynomial.toLaurent_nonneg_iff.mp hx) ?_
  have hneg : ∀ x : R[T;T⁻¹], 0 ≤ x → 0 ≤ laurentNegHom R x := fun x hx ↦
    (AddMonoidAlgebra.mapDomain_nonneg_iff (f := intNegAddMonoidHom) neg_injective).mpr hx
  have h2 := (hp.map_ringHom fun _ hx ↦ Polynomial.toLaurent_nonneg hx).map_ringHom hneg
  have h3 := h2.entrywise_diag_mul
    (d₁ := fun i : ℕ ↦ (LaurentPolynomial.T (i : ℤ) : R[T;T⁻¹]))
    (d₂ := fun j : ℕ ↦ (LaurentPolynomial.T (j : ℤ) : R[T;T⁻¹]))
    (fun i ↦ LaurentPolynomial.T_nonneg (i : ℤ))
    (fun j ↦ LaurentPolynomial.T_nonneg (j : ℤ))
  convert h3 using 1
  ext i j
  simp only [Matrix.map_apply, hankelInf_apply, Matrix.of_apply]
  rw [toLaurent_revPolyAt (fun k hk ↦ hdeg (i + j) k hk), Nat.cast_add, LaurentPolynomial.T_add]
  ring_nf

/-- Polynomial reversal at degree `n` preserves and reflects order-`r` coefficientwise Hankel total
nonnegativity for sequences of polynomials with `deg (p n) ≤ n`. -/
theorem isHankelTotallyNonnegOfOrder_revPolyAt_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {r : ℕ} {p : ℕ → R[X]} (hdeg : ∀ n k, n < k → (p n).coeff k = 0) :
    IsHankelTotallyNonnegOfOrder r (fun n ↦ Polynomial.revPolyAt n (p n)) ↔
      IsHankelTotallyNonnegOfOrder r p := by
  refine ⟨fun hrev ↦ ?_, isHankelTotallyNonnegOfOrder_revPolyAt_of hdeg⟩
  have hdeg_rev : ∀ n k, n < k → (Polynomial.revPolyAt n (p n)).coeff k = 0 := fun n k hnk ↦ by
    rw [Polynomial.coeff_revPolyAt, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have h2 := isHankelTotallyNonnegOfOrder_revPolyAt_of hdeg_rev hrev
  have heq : (fun n ↦ Polynomial.revPolyAt n (Polynomial.revPolyAt n (p n))) = p :=
    funext fun n ↦ Polynomial.revPolyAt_revPolyAt (fun k hk ↦ hdeg n k hk)
  rwa [heq] at h2

/-- Polynomial reversal at degree `n` preserves and reflects full coefficientwise Hankel total
nonnegativity for sequences of polynomials with `deg (p n) ≤ n`. -/
theorem isHankelTotallyNonneg_revPolyAt_iff {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {p : ℕ → R[X]} (hdeg : ∀ n k, n < k → (p n).coeff k = 0) :
    IsHankelTotallyNonneg (fun n ↦ Polynomial.revPolyAt n (p n)) ↔ IsHankelTotallyNonneg p :=
  ⟨fun h k _ _ hr hc ↦ (isHankelTotallyNonnegOfOrder_revPolyAt_iff hdeg).mp
      (IsTotallyNonnegRect.ofOrder h k) le_rfl hr hc,
   fun h k _ _ hr hc ↦ (isHankelTotallyNonnegOfOrder_revPolyAt_iff hdeg).mpr
      (IsTotallyNonnegRect.ofOrder h k) le_rfl hr hc⟩

end CoeffwiseRev

end HankelToeplitz

/-! ### 3. Output matrix and augmented production matrix -/

section OutputMatrix

private lemma isRowFinite_add {R : Type*} [AddZeroClass R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) (hB : B.IsRowFinite) : (A + B).IsRowFinite := by
  rw [isRowFinite_iff_exists_bound] at hA hB ⊢
  intro i; obtain ⟨N₁, hN₁⟩ := hA i; obtain ⟨N₂, hN₂⟩ := hB i
  exact ⟨max N₁ N₂, fun j hj ↦ by
    simp [hN₁ j (le_trans (le_max_left _ _) hj), hN₂ j (le_trans (le_max_right _ _) hj)]⟩

private lemma isColFinite_add {R : Type*} [AddZeroClass R] {A B : Matrix ℕ ℕ R}
    (hA : A.IsColFinite) (hB : B.IsColFinite) : (A + B).IsColFinite := by
  rw [← isRowFinite_transpose_iff, transpose_add]
  exact isRowFinite_add (isRowFinite_transpose_iff.mpr hA) (isRowFinite_transpose_iff.mpr hB)

private lemma finsum_nat_eq_succ {R : Type*} [AddCommMonoid R] {f : ℕ → R} (h0 : f 0 = 0) :
    (∑ᶠ j : ℕ, f j) = ∑ᶠ m : ℕ, f (m + 1) := by
  classical
  have hsupp : Function.support f = Nat.succ '' Function.support (fun m ↦ f (m + 1)) := by
    ext j; cases j <;> simp [Function.mem_support, h0]
  by_cases hfin : (Function.support (fun m ↦ f (m + 1))).Finite
  · have hfin' : (Function.support f).Finite := hsupp ▸ hfin.image Nat.succ
    rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin]
    refine Finset.sum_nbij' (fun j ↦ j - 1) Nat.succ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rcases hsupp ▸ hfin'.mem_toFinset.mp hj with ⟨m, hm, rfl⟩; exact hfin.mem_toFinset.mpr hm
    · intro m hm; exact hfin'.mem_toFinset.mpr (hsupp ▸ ⟨m, hfin.mem_toFinset.mp hm, rfl⟩)
    · intro j hj; rcases hsupp ▸ hfin'.mem_toFinset.mp hj with ⟨m, _, rfl⟩; rfl
    · intro m _; rfl
    · intro j hj; rcases hsupp ▸ hfin'.mem_toFinset.mp hj with ⟨m, _, rfl⟩; rfl
  · have hinf' : ¬ (Function.support f).Finite := fun h ↦
      hfin ((h.preimage Nat.succ_injective.injOn).subset fun _ hm ↦ hm)
    rw [finsum_of_infinite_support hinf', finsum_of_infinite_support hfin]

/-- The **output matrix** `A(P)` of a production matrix `P : Matrix ℕ ℕ R`, whose `n`-th row is
row `0` of `P.finPow n`: `(outputMatrix P) n k = (P.finPow n) 0 k`. -/
noncomputable def outputMatrix {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun n k ↦ P.finPow n 0 k

/-- Definitional equation for `Matrix.outputMatrix`. -/
theorem outputMatrix_def {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) :
    outputMatrix P = Matrix.of fun n k ↦ P.finPow n 0 k := by rfl

/-- Entrywise evaluation of `Matrix.outputMatrix`. -/
@[simp]
theorem outputMatrix_apply {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) (n k : ℕ) :
    outputMatrix P n k = P.finPow n 0 k := by rfl

/-- Row `0` of `outputMatrix P` is the first standard basis vector. -/
theorem outputMatrix_zero_row {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) (k : ℕ) :
    outputMatrix P 0 k = if k = 0 then 1 else 0 := by
  rw [outputMatrix_apply, finPow_zero, Matrix.one_apply]; simp [eq_comm]

/-- Row recurrence for `outputMatrix P`. -/
theorem outputMatrix_succ_row {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) (n k : ℕ) :
    outputMatrix P (n + 1) k = ∑ᶠ j : ℕ, outputMatrix P n j * P j k := by
  simp [outputMatrix_apply, finPow_succ, finMul_apply]

/-- Zeroth column `n ↦ (outputMatrix P) n 0` of the output matrix of `P`. -/
noncomputable def outputZeroCol {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) : ℕ → R :=
  fun n ↦ P.outputMatrix n 0

/-- Definitional equation for `Matrix.outputZeroCol`. -/
theorem outputZeroCol_def {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) :
    outputZeroCol P = fun n ↦ P.outputMatrix n 0 := by rfl

/-- Entrywise evaluation of `Matrix.outputZeroCol`. -/
@[simp]
theorem outputZeroCol_apply {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) (n : ℕ) :
    outputZeroCol P n = P.outputMatrix n 0 := by rfl

/-- Fundamental shift identity `Δ * A(P) = A(P) * P` for the output matrix of `P`. -/
theorem shiftUp_finMul_outputMatrix {R : Type*} [Semiring R] (P : Matrix ℕ ℕ R) :
    shiftUp.finMul (outputMatrix P) = (outputMatrix P).finMul P := by
  ext n k; rw [shiftUp_finMul_apply, finMul_apply, outputMatrix_succ_row]

/-- Uniqueness characterization of `outputMatrix P`: any matrix whose zeroth row is `e_0` and
which satisfies `Δ * A = A * P` equals `outputMatrix P`. -/
theorem eq_outputMatrix_of_shiftUp_finMul {R : Type*} [Semiring R] {A P : Matrix ℕ ℕ R}
    (h0 : ∀ k : ℕ, A 0 k = if k = 0 then 1 else 0) (hshift : shiftUp.finMul A = A.finMul P) :
    A = outputMatrix P := by
  ext n k
  induction n generalizing k with
  | zero => rw [h0 k, outputMatrix_zero_row]
  | succ n ih =>
    have hstep := congrArg (fun M : Matrix ℕ ℕ R ↦ M n k) hshift
    rw [shiftUp_finMul_apply, finMul_apply] at hstep
    rw [hstep, outputMatrix_succ_row]; congr 1; funext j; rw [ih j]

/-- For a lower-triangular matrix `A` with `A 0 0 = 1` and invertible diagonal entries, `A` is the
output matrix of `P` if and only if `P = A⁻¹ * Δ * A`. -/
theorem outputMatrix_eq_iff_eq_ltInv_finMul_shiftUp_finMul {R : Type*} [Ring R]
    {A P : Matrix ℕ ℕ R} (hA : A.IsLowerTriangular) (h00 : A 0 0 = 1)
    (hdiag : ∀ i : ℕ, IsUnit (A i i)) :
    A = outputMatrix P ↔ P = ((ltInv A hdiag).finMul shiftUp).finMul A := by
  have hInvRF : (ltInv A hdiag).IsRowFinite := (isLowerTriangular_ltInv A hdiag).isRowFinite
  constructor
  · intro hAP
    have hshift : shiftUp.finMul A = A.finMul P := hAP ▸ shiftUp_finMul_outputMatrix P
    calc P = ((ltInv A hdiag).finMul A).finMul P := by rw [ltInv_finMul hA hdiag, one_finMul]
      _ = (ltInv A hdiag).finMul (shiftUp.finMul A) := by
            rw [finMul_assoc_of_rowFinite hInvRF hA.isRowFinite, hshift]
      _ = ((ltInv A hdiag).finMul shiftUp).finMul A :=
            (finMul_assoc_of_rowFinite hInvRF isRowFinite_shiftUp).symm
  · intro hP
    refine eq_outputMatrix_of_shiftUp_finMul ?_ ?_
    · intro k; cases k with
      | zero => simpa using h00
      | succ m => simpa using (hA (OrderDual.toDual_lt_toDual.mpr (Nat.succ_pos m)))
    · rw [hP]
      calc shiftUp.finMul A
          = ((A.finMul (ltInv A hdiag)).finMul shiftUp).finMul A := by
              rw [finMul_ltInv hA hdiag, one_finMul]
        _ = (A.finMul ((ltInv A hdiag).finMul shiftUp)).finMul A := by
              rw [finMul_assoc_of_rowFinite hA.isRowFinite hInvRF]
        _ = A.finMul (((ltInv A hdiag).finMul shiftUp).finMul A) :=
              finMul_assoc_of_rowFinite hA.isRowFinite (hInvRF.finMul isRowFinite_shiftUp)

/-- The output matrix of a row-finite matrix is row-finite. -/
theorem IsRowFinite.outputMatrix {R : Type*} [Semiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite) : (outputMatrix P).IsRowFinite :=
  isRowFinite_iff_exists_bound.mpr fun n ↦ (hP.finPow n).exists_bound 0

/-- The output matrix of a lower-Hessenberg matrix is lower-triangular. -/
theorem IsLowerHessenbergInf.outputMatrix_isLowerTriangular {R : Type*} [Semiring R]
    {P : Matrix ℕ ℕ R} (hP : P.IsLowerHessenbergInf) :
    (outputMatrix P).IsLowerTriangular := by
  have hHess := isLowerHessenbergInf_iff.mp hP
  have hzero : ∀ n k : ℕ, n < k → outputMatrix P n k = 0 := by
    intro n; induction n with
    | zero => intro k hk; rw [outputMatrix_zero_row, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    | succ n ih =>
      intro k hk
      rw [outputMatrix_succ_row, ← finMul_apply,
        finMul_eq_sum_range_of_rowFinite (N := n + 1) (fun j hj ↦ ih j (by omega))]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [hHess j k (by omega), mul_zero]
  exact fun n k hnk ↦ hzero n k (OrderDual.toDual_lt_toDual.mp hnk)

/-- The output matrix of a unit lower-Hessenberg matrix has all diagonal entries equal to `1`. -/
theorem IsUnitLowerHessenbergInf.outputMatrix_diag {R : Type*} [Semiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsUnitLowerHessenbergInf) (n : ℕ) : outputMatrix P n n = 1 := by
  obtain ⟨hH, hSup⟩ := isUnitLowerHessenbergInf_iff.mp hP
  have hHess := isLowerHessenbergInf_iff.mp hH
  have hLT : (outputMatrix P).IsLowerTriangular := hH.outputMatrix_isLowerTriangular
  induction n with
  | zero => rw [outputMatrix_zero_row, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  | succ n ih =>
    rw [outputMatrix_succ_row, ← finMul_apply,
      finMul_eq_sum_range_of_rowFinite (N := n + 1)
        (fun j hj ↦ hLT (OrderDual.toDual_lt_toDual.mpr (by omega : n < j))),
      Finset.sum_eq_single n]
    · rw [ih, hSup n, one_mul]
    · intro j hj hjn
      have hlt : j < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
      rw [hHess j (n + 1) (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnot

/-- Mapping a row-finite or column-finite production matrix along a ring homomorphism commutes
with `Matrix.outputMatrix`. -/
theorem map_outputMatrix {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {P : Matrix ℕ ℕ R} (hP : P.IsRowFinite ∨ P.IsColFinite) :
    (outputMatrix P).map f = outputMatrix (P.map f) := by
  ext n k; simp [outputMatrix_apply, ← map_finPow f hP n]

/-- Augmented production matrix obtained by prepending the basis row `e_0` on top of `P`. -/
def augmentedProdMatrix {R : Type*} [Zero R] [One R] (P : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else P (i - 1) j

/-- Definitional equation for `Matrix.augmentedProdMatrix`. -/
theorem augmentedProdMatrix_def {R : Type*} [Zero R] [One R] (P : Matrix ℕ ℕ R) :
    augmentedProdMatrix P =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else P (i - 1) j := by rfl

/-- Entrywise formula for `Matrix.augmentedProdMatrix`. -/
@[simp]
theorem augmentedProdMatrix_apply {R : Type*} [Zero R] [One R] (P : Matrix ℕ ℕ R) (i j : ℕ) :
    augmentedProdMatrix P i j = if i = 0 then (if j = 0 then 1 else 0) else P (i - 1) j := by rfl

/-- Block-diagonal matrix `diag(1, A)` obtained by bordering `A` with a leading `1 × 1` identity
block. -/
def borderOne {R : Type*} [Zero R] [One R] (A : Matrix ℕ ℕ R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 0 else A (i - 1) (j - 1)

/-- Definitional equation for `Matrix.borderOne`. -/
theorem borderOne_def {R : Type*} [Zero R] [One R] (A : Matrix ℕ ℕ R) :
    borderOne A = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 0 else A (i - 1) (j - 1) := by rfl

/-- Entrywise formula for `Matrix.borderOne`. -/
@[simp]
theorem borderOne_apply {R : Type*} [Zero R] [One R] (A : Matrix ℕ ℕ R) (i j : ℕ) :
    borderOne A i j =
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∨ j = 0 then 0 else A (i - 1) (j - 1) := by rfl

/-- `augmentedProdMatrix P` is row-finite whenever `P` is row-finite. -/
theorem isRowFinite_augmentedProdMatrix {R : Type*} [Zero R] [One R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite) : (augmentedProdMatrix P).IsRowFinite := by
  rw [isRowFinite_iff_exists_bound] at hP ⊢
  intro i; cases i with
  | zero => exact ⟨1, fun j hj ↦ by simp [show j ≠ 0 by omega]⟩
  | succ n => obtain ⟨N, hN⟩ := hP n; exact ⟨N, fun j hj ↦ by simpa using hN j hj⟩

/-- `augmentedProdMatrix P` is column-finite whenever `P` is column-finite. -/
theorem isColFinite_augmentedProdMatrix {R : Type*} [Zero R] [One R] {P : Matrix ℕ ℕ R}
    (hP : P.IsColFinite) : (augmentedProdMatrix P).IsColFinite := by
  rw [isColFinite_iff_exists_bound] at hP ⊢
  intro j; obtain ⟨N, hN⟩ := hP j
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  cases i with | zero => omega | succ n => simpa using hN n (by omega)

/-- `borderOne A` is row-finite whenever `A` is row-finite. -/
theorem isRowFinite_borderOne {R : Type*} [Zero R] [One R] {A : Matrix ℕ ℕ R}
    (hA : A.IsRowFinite) : (borderOne A).IsRowFinite := by
  rw [isRowFinite_iff_exists_bound] at hA ⊢
  intro i; cases i with
  | zero => exact ⟨1, fun j hj ↦ by simp [show j ≠ 0 by omega]⟩
  | succ n =>
    obtain ⟨N, hN⟩ := hA n
    refine ⟨N + 1, fun j hj ↦ ?_⟩
    cases j with | zero => omega | succ m => simpa using hN m (by omega)

/-- Block factorization `outputMatrix P = borderOne (outputMatrix P) * augmentedProdMatrix P`. -/
theorem outputMatrix_eq_borderOne_finMul_augmentedProdMatrix {R : Type*} [Semiring R]
    (P : Matrix ℕ ℕ R) :
    outputMatrix P = (borderOne (outputMatrix P)).finMul (augmentedProdMatrix P) := by
  ext i k; cases i with
  | zero =>
    rw [outputMatrix_zero_row, finMul_eq_sum_range_of_rowFinite (N := 1)]
    · simp
    · intro j hj; simp [show j ≠ 0 by omega]
  | succ n =>
    rw [outputMatrix_succ_row, finMul_apply]; symm
    rw [finsum_nat_eq_succ (by simp)]
    simp

end OutputMatrix

/-! ### 4. Right-multiplication lemma for output matrices -/

section RightMul

/-- Right-multiplying `outputMatrix P` by a lower-triangular matrix `B` with invertible diagonal
entries yields `B 0 0` times the output matrix of `B⁻¹ * P * B`. -/
theorem outputMatrix_finMul_of_isLowerTriangular {R : Type*} [CommRing R] {P B : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite) (hB : B.IsLowerTriangular) (hdiag : ∀ i : ℕ, IsUnit (B i i)) :
    (outputMatrix P).finMul B =
      B 0 0 • outputMatrix (((ltInv B hdiag).finMul P).finMul B) := by
  let Q : Matrix ℕ ℕ R := ((ltInv B hdiag).finMul P).finMul B
  let A : Matrix ℕ ℕ R := (outputMatrix P).finMul B
  let u : R := ((hdiag 0).unit⁻¹).val
  have hInvRF : (ltInv B hdiag).IsRowFinite := (isLowerTriangular_ltInv B hdiag).isRowFinite
  have hARF : A.IsRowFinite := hP.outputMatrix.finMul hB.isRowFinite
  have hshiftA : shiftUp.finMul A = A.finMul Q := by
    calc shiftUp.finMul A
        = (shiftUp.finMul (outputMatrix P)).finMul B :=
            (finMul_assoc_of_rowFinite isRowFinite_shiftUp hP.outputMatrix).symm
      _ = ((outputMatrix P).finMul P).finMul B := by rw [shiftUp_finMul_outputMatrix]
      _ = (outputMatrix P).finMul (P.finMul B) := finMul_assoc_of_rowFinite hP.outputMatrix hP
      _ = (outputMatrix P).finMul ((B.finMul (ltInv B hdiag)).finMul (P.finMul B)) := by
            rw [finMul_ltInv hB hdiag, one_finMul]
      _ = (outputMatrix P).finMul (B.finMul Q) := by
            rw [finMul_assoc_of_rowFinite hB.isRowFinite hInvRF,
              ← finMul_assoc_of_rowFinite hInvRF hP]
      _ = A.finMul Q := (finMul_assoc_of_rowFinite hP.outputMatrix hB.isRowFinite).symm
  have huA : u • A = outputMatrix Q := by
    refine eq_outputMatrix_of_shiftUp_finMul ?_ ?_
    · intro k; simp only [Matrix.smul_apply, smul_eq_mul, A]
      rw [finMul_eq_sum_range_of_rowFinite (N := 1) (fun j hj ↦ by
        rw [outputMatrix_zero_row, ite_eq_right_iff.mpr (fun h ↦ by omega)])]
      simp only [Finset.sum_range_one, outputMatrix_zero_row, ↓reduceIte, one_mul]
      cases k with
      | zero => simp only [↓reduceIte, u]; exact (hdiag 0).val_inv_mul
      | succ m => simp [hB (OrderDual.toDual_lt_toDual.mpr (Nat.succ_pos m))]
    · rw [finMul_smul (Or.inl isRowFinite_shiftUp), hshiftA, smul_finMul (Or.inl hARF)]
  calc A = (B 0 0 * u) • A := by rw [(hdiag 0).mul_val_inv, one_smul]
    _ = B 0 0 • (u • A) := mul_smul (B 0 0) u A
    _ = B 0 0 • outputMatrix Q := by rw [huA]

end RightMul

/-! ### 5. Minors and total nonnegativity of the output matrix -/

section OutputMinors

/-- `IsSumProdMinorsLe k P x` asserts that `x` is a finite sum of finite products of strictly
increasing minors of `P` of order at most `k`. -/
def IsSumProdMinorsLe {R : Type*} [CommRing R] (k : ℕ) (P : Matrix ℕ ℕ R) (x : R) : Prop :=
  ∃ L : List (List R),
    (∀ t ∈ L, ∀ d ∈ t,
      ∃ (m : ℕ), m ≤ k ∧ ∃ (rows cols : Fin m → ℕ),
        StrictMono rows ∧ StrictMono cols ∧ d = (P.submatrix rows cols).det) ∧
    x = (L.map List.prod).sum

/-- Definitional equation for `Matrix.IsSumProdMinorsLe`. -/
theorem isSumProdMinorsLe_def {R : Type*} [CommRing R] (k : ℕ) (P : Matrix ℕ ℕ R) (x : R) :
    IsSumProdMinorsLe k P x =
      ∃ L : List (List R),
        (∀ t ∈ L, ∀ d ∈ t,
          ∃ (m : ℕ), m ≤ k ∧ ∃ (rows cols : Fin m → ℕ),
            StrictMono rows ∧ StrictMono cols ∧ d = (P.submatrix rows cols).det) ∧
        x = (L.map List.prod).sum := by rfl

/-- Characterization of `Matrix.IsSumProdMinorsLe`. -/
@[simp]
theorem isSumProdMinorsLe_iff {R : Type*} [CommRing R] (k : ℕ) (P : Matrix ℕ ℕ R) (x : R) :
    IsSumProdMinorsLe k P x ↔
      ∃ L : List (List R),
        (∀ t ∈ L, ∀ d ∈ t,
          ∃ (m : ℕ), m ≤ k ∧ ∃ (rows cols : Fin m → ℕ),
            StrictMono rows ∧ StrictMono cols ∧ d = (P.submatrix rows cols).det) ∧
        x = (L.map List.prod).sum := Iff.rfl

namespace IsSumProdMinorsLe

/-- `0` is the empty sum of products of minors. -/
theorem zero {R : Type*} [CommRing R] (k : ℕ) (P : Matrix ℕ ℕ R) : IsSumProdMinorsLe k P 0 := by
  refine (isSumProdMinorsLe_iff k P 0).mpr ⟨[], ?_, rfl⟩
  intro _ h
  exact nomatch h

/-- `1` is the single empty product of minors. -/
theorem one {R : Type*} [CommRing R] (k : ℕ) (P : Matrix ℕ ℕ R) : IsSumProdMinorsLe k P 1 := by
  refine (isSumProdMinorsLe_iff k P 1).mpr ⟨[[]], ?_, by simp⟩
  intro _ ht _ hd
  simp only [List.mem_singleton] at ht
  subst ht
  exact nomatch hd

/-- Every single minor of `P` of order `m ≤ k` satisfies `IsSumProdMinorsLe k P`. -/
theorem of_minor {R : Type*} [CommRing R] {k m : ℕ} {P : Matrix ℕ ℕ R} (hm : m ≤ k)
    {rows cols : Fin m → ℕ} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    IsSumProdMinorsLe k P ((P.submatrix rows cols).det) :=
  (isSumProdMinorsLe_iff k P _).mpr ⟨[[(P.submatrix rows cols).det]], ⟨fun _ ht _ hd ↦ by
      simp only [List.mem_singleton] at ht; subst ht
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨m, hm, rows, cols, hrows, hcols, rfl⟩, by simp⟩⟩

/-- Closure of `IsSumProdMinorsLe` under addition. -/
theorem add {R : Type*} [CommRing R] {k : ℕ} {P : Matrix ℕ ℕ R} {x y : R}
    (hx : IsSumProdMinorsLe k P x) (hy : IsSumProdMinorsLe k P y) :
    IsSumProdMinorsLe k P (x + y) := by
  rcases hx with ⟨L₁, hL₁, rfl⟩; rcases hy with ⟨L₂, hL₂, rfl⟩
  exact (isSumProdMinorsLe_iff k P _).mpr ⟨L₁ ++ L₂, ⟨fun t ht d hd ↦
    (List.mem_append.mp ht).elim (fun h ↦ hL₁ t h d hd) (fun h ↦ hL₂ t h d hd), by simp⟩⟩

/-- Closure of `IsSumProdMinorsLe` under finite sums. -/
theorem sum {R ι : Type*} [CommRing R] {k : ℕ} {P : Matrix ℕ ℕ R} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, IsSumProdMinorsLe k P (f i)) :
    IsSumProdMinorsLe k P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero k P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma list_flatMap_prod_sum {R : Type*} [CommRing R] (L₁ L₂ : List (List R)) :
    ((L₁.flatMap fun t₁ ↦ L₂.map fun t₂ ↦ t₁ ++ t₂).map List.prod).sum =
      (L₁.map List.prod).sum * (L₂.map List.prod).sum := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      add_mul, ih]
    congr 1
    have hmap : (L₂.map fun t₂ ↦ a ++ t₂).map List.prod = (L₂.map List.prod).map (a.prod * ·) := by
      induction L₂ with | nil => simp | cons b L₂ _ => simp [List.prod_append]
    rw [hmap, List.sum_map_mul_left, List.map_id']

/-- Closure of `IsSumProdMinorsLe` under multiplication. -/
theorem mul {R : Type*} [CommRing R] {k : ℕ} {P : Matrix ℕ ℕ R} {x y : R}
    (hx : IsSumProdMinorsLe k P x) (hy : IsSumProdMinorsLe k P y) :
    IsSumProdMinorsLe k P (x * y) := by
  rcases hx with ⟨L₁, hL₁, rfl⟩; rcases hy with ⟨L₂, hL₂, rfl⟩
  refine (isSumProdMinorsLe_iff k P _).mpr
    ⟨L₁.flatMap fun t₁ ↦ L₂.map fun t₂ ↦ t₁ ++ t₂, ⟨?_, (list_flatMap_prod_sum L₁ L₂).symm⟩⟩
  intro t ht d hd
  rcases List.mem_flatMap.mp ht with ⟨t₁, ht₁, ht₂⟩
  rcases List.mem_map.mp ht₂ with ⟨t₂, ht₂', rfl⟩
  exact (List.mem_append.mp hd).elim (hL₁ t₁ ht₁ d) (hL₂ t₂ ht₂' d)

/-- Monotonicity of `IsSumProdMinorsLe` in the minor-order bound `k`. -/
theorem mono {R : Type*} [CommRing R] {k₁ k₂ : ℕ} {P : Matrix ℕ ℕ R} {x : R}
    (hk : k₁ ≤ k₂) (hx : IsSumProdMinorsLe k₁ P x) : IsSumProdMinorsLe k₂ P x := by
  rcases hx with ⟨L, hL, rfl⟩
  refine (isSumProdMinorsLe_iff k₂ P _).mpr ⟨L, ⟨fun t ht d hd ↦ ?_, rfl⟩⟩
  rcases hL t ht d hd with ⟨m, hm, rows, cols, hrows, hcols, rfl⟩
  exact ⟨m, le_trans hm hk, rows, cols, hrows, hcols, rfl⟩

/-- If `P` is totally nonnegative of order `r` and `k ≤ r`, every element satisfying
`IsSumProdMinorsLe k P x` is nonnegative. -/
theorem nonneg_of_isTotallyNonnegOfOrder {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {k r : ℕ} {P : Matrix ℕ ℕ R} {x : R}
    (hP : P.IsTotallyNonnegOfOrder r) (hkr : k ≤ r) (hx : IsSumProdMinorsLe k P x) : 0 ≤ x := by
  rcases hx with ⟨L, hL, rfl⟩
  refine List.sum_nonneg fun y hy ↦ ?_
  rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
  refine List.prod_nonneg fun d hd ↦ ?_
  rcases hL t ht d hd with ⟨m, hm, rows, cols, hrows, hcols, rfl⟩
  exact hP (le_trans hm hkr) hrows hcols

/-- Transposing `P` does not change `IsSumProdMinorsLe k P x`. -/
theorem transpose_iff {R : Type*} [CommRing R] {k : ℕ} {P : Matrix ℕ ℕ R} {x : R} :
    IsSumProdMinorsLe k Pᵀ x ↔ IsSumProdMinorsLe k P x := by
  constructor <;> rintro ⟨L, hL, rfl⟩ <;>
    refine (isSumProdMinorsLe_iff k _ _).mpr ⟨L, ⟨fun t ht d hd ↦ ?_, rfl⟩⟩ <;>
    rcases hL t ht d hd with ⟨m, hm, rows, cols, hrows, hcols, rfl⟩ <;>
    exact ⟨m, hm, cols, rows, hcols, hrows, by rw [← Matrix.det_transpose]; rfl⟩

end IsSumProdMinorsLe

private lemma strictMono_pred {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f)
    (hpos : ∀ a : Fin k, 0 < f a) : StrictMono (fun a ↦ f a - 1) :=
  fun a b hab ↦ by dsimp only; have ha := hpos a; have hlt := hf hab; omega

private lemma pos_of_strictMono_ne_zero {m : ℕ} {f : Fin (m + 1) → ℕ} (hf : StrictMono f)
    (h0 : f 0 ≠ 0) (a : Fin (m + 1)) : 0 < f a := by
  rcases eq_or_lt_of_le (Fin.zero_le a) with rfl | hlt
  · omega
  · exact lt_of_le_of_lt (Nat.zero_le _) (hf hlt)

private lemma pos_succ_of_strictMono {m : ℕ} {f : Fin (m + 1) → ℕ} (hf : StrictMono f)
    (a : Fin m) : 0 < f a.succ :=
  lt_of_le_of_lt (Nat.zero_le _) (hf (Fin.succ_pos a))

private lemma det_of_row_zero_eq_single {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (h00 : M 0 0 = 1) (h0j : ∀ j : Fin m, M 0 j.succ = 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; simp [h00, h0j]

private lemma det_submatrix_augmentedProdMatrix_isSumProdMinorsLe {R : Type*} [CommRing R]
    (P : Matrix ℕ ℕ R) {k : ℕ} {rows cols : Fin k → ℕ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    IsSumProdMinorsLe k P (((augmentedProdMatrix P).submatrix rows cols).det) := by
  cases k with
  | zero => rw [Matrix.det_fin_zero]; exact IsSumProdMinorsLe.one 0 P
  | succ m =>
    by_cases hr0 : rows 0 = 0
    · by_cases hc0 : cols 0 = 0
      · rw [det_of_row_zero_eq_single _ (by simp [hr0, hc0]) fun j ↦ by
          have := pos_succ_of_strictMono hcols j; simp [hr0, show cols j.succ ≠ 0 by omega]]
        have hsub : ((augmentedProdMatrix P).submatrix rows cols).submatrix Fin.succ Fin.succ =
            P.submatrix (fun a ↦ rows a.succ - 1) (fun b ↦ cols b.succ) := by
          ext a b; have := pos_succ_of_strictMono hrows a; simp [show rows a.succ ≠ 0 by omega]
        rw [hsub]
        exact IsSumProdMinorsLe.of_minor (Nat.le_succ m)
          (strictMono_pred (hrows.comp Fin.strictMono_succ) (pos_succ_of_strictMono hrows))
          (hcols.comp Fin.strictMono_succ)
      · rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
          have := pos_of_strictMono_ne_zero hcols hc0 j; simp [hr0, show cols j ≠ 0 by omega]]
        exact IsSumProdMinorsLe.zero (m + 1) P
    · have hsub : (augmentedProdMatrix P).submatrix rows cols =
          P.submatrix (fun a ↦ rows a - 1) cols := by
        ext a b; have := pos_of_strictMono_ne_zero hrows hr0 a; simp [show rows a ≠ 0 by omega]
      rw [hsub]
      exact IsSumProdMinorsLe.of_minor le_rfl
        (strictMono_pred hrows (pos_of_strictMono_ne_zero hrows hr0)) hcols

private lemma det_submatrix_outputMatrix_isSumProdMinorsLe_aux {R : Type*} [CommRing R]
    {P : Matrix ℕ ℕ R} (hP : P.IsRowFinite ∨ P.IsColFinite) :
    ∀ N : ℕ, ∀ {k : ℕ} {rows cols : Fin k → ℕ}, StrictMono rows → StrictMono cols →
      (∀ a : Fin k, rows a ≤ N) →
      IsSumProdMinorsLe k P (((outputMatrix P).submatrix rows cols).det) := by
  intro N; induction N with
  | zero =>
    intro k rows cols hrows _ hbound; cases k with
    | zero => rw [Matrix.det_fin_zero]; exact IsSumProdMinorsLe.one 0 P
    | succ m => cases m with
      | zero =>
        rw [Matrix.det_fin_one]
        simp only [submatrix_apply, Nat.eq_zero_of_le_zero (hbound 0), outputMatrix_zero_row]
        split_ifs
        · exact IsSumProdMinorsLe.one 1 P
        · exact IsSumProdMinorsLe.zero 1 P
      | succ _ =>
        have h01 : rows 0 < rows 1 := hrows (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
        have h1 : rows 1 ≤ 0 := hbound 1; omega
  | succ N ih =>
    intro k rows cols hrows hcols hbound
    have hfin : (borderOne (outputMatrix P)).IsRowFinite ∨ (augmentedProdMatrix P).IsColFinite :=
      hP.imp (fun h ↦ isRowFinite_borderOne h.outputMatrix) isColFinite_augmentedProdMatrix
    rw [outputMatrix_eq_borderOne_finMul_augmentedProdMatrix P]
    obtain ⟨M, hdet⟩ := det_submatrix_finMul_eq_sum_powersetCard hfin rows cols
    rw [hdet]
    refine IsSumProdMinorsLe.sum fun s _ ↦ ?_
    set γ : Fin k → ℕ := fun a ↦ (s.1.orderEmbOfFin s.2 a).1
    have hγ : StrictMono γ := Fin.val_strictMono.comp (s.1.orderEmbOfFin s.2).strictMono
    refine IsSumProdMinorsLe.mul ?_
      (det_submatrix_augmentedProdMatrix_isSumProdMinorsLe P hγ hcols)
    cases k with
    | zero => rw [Matrix.det_fin_zero]; exact IsSumProdMinorsLe.one 0 P
    | succ m =>
      by_cases hr0 : rows 0 = 0
      · by_cases hγ0 : γ 0 = 0
        · rw [det_of_row_zero_eq_single _ (by simp [hr0, hγ0]) fun j ↦ by
            have := pos_succ_of_strictMono hγ j; simp [hr0, show γ j.succ ≠ 0 by omega]]
          have hsub : ((borderOne (outputMatrix P)).submatrix rows γ).submatrix Fin.succ Fin.succ =
              (outputMatrix P).submatrix (fun a ↦ rows a.succ - 1) (fun b ↦ γ b.succ - 1) := by
            ext a b; have := pos_succ_of_strictMono hrows a; have := pos_succ_of_strictMono hγ b
            simp [show rows a.succ ≠ 0 by omega, show γ b.succ ≠ 0 by omega]
          rw [hsub]
          refine (ih (strictMono_pred (hrows.comp Fin.strictMono_succ)
            (pos_succ_of_strictMono hrows)) (strictMono_pred (hγ.comp Fin.strictMono_succ)
            (pos_succ_of_strictMono hγ)) fun a ↦ ?_).mono (Nat.le_succ m)
          have hba : (rows ∘ Fin.succ) a ≤ N + 1 := hbound a.succ
          omega
        · rw [Matrix.det_eq_zero_of_row_eq_zero 0 fun j ↦ by
            have := pos_of_strictMono_ne_zero hγ hγ0 j; simp [hr0, show γ j ≠ 0 by omega]]
          exact IsSumProdMinorsLe.zero (m + 1) P
      · by_cases hγ0 : γ 0 = 0
        · rw [Matrix.det_eq_zero_of_column_eq_zero 0 fun i ↦ by
            have := pos_of_strictMono_ne_zero hrows hr0 i; simp [hγ0, show rows i ≠ 0 by omega]]
          exact IsSumProdMinorsLe.zero (m + 1) P
        · have hsub : (borderOne (outputMatrix P)).submatrix rows γ =
              (outputMatrix P).submatrix (fun a ↦ rows a - 1) (fun b ↦ γ b - 1) := by
            ext a b
            have := pos_of_strictMono_ne_zero hrows hr0 a
            have := pos_of_strictMono_ne_zero hγ hγ0 b
            simp [show rows a ≠ 0 by omega, show γ b ≠ 0 by omega]
          rw [hsub]
          refine ih (strictMono_pred hrows (pos_of_strictMono_ne_zero hrows hr0))
            (strictMono_pred hγ (pos_of_strictMono_ne_zero hγ hγ0)) fun a ↦ ?_
          have := hbound a; omega

/-- **Output-matrix minor theorem**: if `P : Matrix ℕ ℕ R` is row-finite or column-finite, then
every strictly increasing `k × k` minor of `outputMatrix P` is a finite sum of finite products of
strictly increasing minors of `P` of order at most `k`. -/
theorem det_submatrix_outputMatrix_isSumProdMinorsLe {R : Type*} [CommRing R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) {k : ℕ} {rows cols : Fin k → ℕ}
    (hrows : StrictMono rows) (hcols : StrictMono cols) :
    IsSumProdMinorsLe k P (((outputMatrix P).submatrix rows cols).det) :=
  det_submatrix_outputMatrix_isSumProdMinorsLe_aux hP (Finset.univ.sup rows) hrows hcols
    fun a ↦ Finset.le_sup (f := rows) (Finset.mem_univ a)

/-- If a row-finite or column-finite production matrix `P` is totally nonnegative of order `r`,
then its output matrix `outputMatrix P` is totally nonnegative of order `r`. -/
theorem IsTotallyNonnegOfOrder.outputMatrix {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R} (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hP : P.IsTotallyNonnegOfOrder r) :
    (Matrix.outputMatrix P).IsTotallyNonnegOfOrder r :=
  fun _ hk _ _ hrows hcols ↦
    (det_submatrix_outputMatrix_isSumProdMinorsLe hPfin hrows
      hcols).nonneg_of_isTotallyNonnegOfOrder hP hk

/-- If a row-finite or column-finite production matrix `P` is totally nonnegative, then its output
matrix `outputMatrix P` is totally nonnegative. -/
theorem IsTotallyNonneg.outputMatrix {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {P : Matrix ℕ ℕ R} (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hP : P.IsTotallyNonneg) :
    (Matrix.outputMatrix P).IsTotallyNonneg :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.outputMatrix hPfin (IsTotallyNonnegRect.ofOrder hP k))
      le_rfl hrows hcols

end OutputMinors

/-! ### 6. Weighted binomial matrix and `a • 1 + b • P` output-matrix transformation -/

section BinomialTransform

private lemma isTwoConsecutiveDiags_smul_one_add_smul_shiftUp {R : Type*} [Semiring R] (x y : R) :
    (x • (1 : Matrix ℕ ℕ R) + y • shiftUp).IsTwoConsecutiveDiags 0 := by
  rw [isTwoConsecutiveDiags_iff]
  intro i j h0 h1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, shiftUp_apply]
  have hne0 : i ≠ j := by omega
  have hne1 : i + 1 ≠ j := by omega
  simp [hne0, hne1]

private lemma isTotallyNonneg_smul_one_add_smul_shiftUp {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x • (1 : Matrix ℕ ℕ R) + y • shiftUp).IsTotallyNonneg := by
  refine (isTotallyNonneg_of_isTwoConsecutiveDiags_iff
    (isTwoConsecutiveDiags_smul_one_add_smul_shiftUp x y)).mpr fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, shiftUp_apply]
  refine add_nonneg ?_ ?_ <;> (split_ifs <;> simp [hx, hy])

/-- The weighted binomial matrix `weightedBinomial x y` is the output matrix of `x • 1 + y • Δ`. -/
theorem outputMatrix_smul_one_add_smul_shiftUp {R : Type*} [CommSemiring R] (x y : R) :
    outputMatrix (x • (1 : Matrix ℕ ℕ R) + y • shiftUp) = weightedBinomial x y := by
  symm
  refine eq_outputMatrix_of_shiftUp_finMul ?_ ?_
  · intro k; cases k with
    | zero => simp
    | succ m => simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos m)]
  · ext n k
    have hRow : (weightedBinomial x y).IsRowFinite :=
      (isLowerTriangular_weightedBinomial x y).isRowFinite
    rw [shiftUp_finMul_apply, finMul_add (Or.inl hRow) (Or.inl hRow), Matrix.add_apply,
      finMul_smul (Or.inl hRow), finMul_one, finMul_smul (Or.inl hRow),
      Matrix.smul_apply, Matrix.smul_apply, finMul_shiftUp_apply]
    cases k with
    | zero => simp [pow_succ']
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, weightedBinomial_apply,
        smul_eq_mul]
      rcases lt_trichotomy n m with hlt | rfl | hgt
      · simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < m + 1),
          Nat.choose_eq_zero_of_lt (by omega : n < m + 1), Nat.choose_eq_zero_of_lt hlt]
      · simp [pow_succ']
      · have hsub : n + 1 - (m + 1) = n - m := by omega
        have hpowx : x * x ^ (n - (m + 1)) = x ^ (n - m) := by
          rw [← pow_succ', show n - (m + 1) + 1 = n - m by omega]
        have hpowy : y * y ^ m = y ^ (m + 1) := (pow_succ' y m).symm
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add]
        calc x ^ (n - m) * y ^ (m + 1) * ((n.choose m : R) + (n.choose (m + 1) : R))
            = (x * x ^ (n - (m + 1))) * y ^ (m + 1) * (n.choose (m + 1) : R) +
              x ^ (n - m) * (y * y ^ m) * (n.choose m : R) := by rw [hpowx, hpowy]; ring
          _ = x * (x ^ (n - (m + 1)) * y ^ (m + 1) * (n.choose (m + 1) : R)) +
              y * (x ^ (n - m) * y ^ m * (n.choose m : R)) := by ring

/-- Over any partially ordered commutative ring `R`, the weighted binomial matrix
`weightedBinomial x y` is totally nonnegative whenever `0 ≤ x` and `0 ≤ y`. -/
theorem isTotallyNonneg_weightedBinomial_of_nonneg {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (weightedBinomial x y).IsTotallyNonneg := by
  rw [← outputMatrix_smul_one_add_smul_shiftUp x y]
  exact IsTotallyNonneg.outputMatrix
    (Or.inl (isTwoConsecutiveDiags_smul_one_add_smul_shiftUp x y).isRowFinite)
    (isTotallyNonneg_smul_one_add_smul_shiftUp hx hy)

section WeightedBinomialInstances

open scoped CoeffwiseOrder

/-- The universal weighted binomial matrix with indeterminate weights `X 0, X 1` in
`MvPolynomial (Fin 2) ℤ` is coefficientwise totally nonnegative. -/
theorem isTotallyNonneg_weightedBinomial_mvPolynomial :
    (weightedBinomial (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)
      (MvPolynomial.X 1)).IsTotallyNonneg :=
  isTotallyNonneg_weightedBinomial_of_nonneg (MvPolynomial.X_nonneg 0) (MvPolynomial.X_nonneg 1)

end WeightedBinomialInstances

/-- The integer Pascal matrix `weightedBinomial (1 : ℤ) 1` is totally nonnegative. -/
theorem isTotallyNonneg_binomial_int : (weightedBinomial (1 : ℤ) 1).IsTotallyNonneg :=
  isTotallyNonneg_weightedBinomial_of_nonneg zero_le_one zero_le_one

/-- Output-matrix transformation law: for row-finite or column-finite `P`,
`outputMatrix (a • 1 + b • P) = (weightedBinomial a b).finMul (outputMatrix P)`. -/
theorem outputMatrix_smul_one_add_smul {R : Type*} [CommSemiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (a b : R) :
    outputMatrix (a • (1 : Matrix ℕ ℕ R) + b • P) =
      (weightedBinomial a b).finMul (outputMatrix P) := by
  ext n k
  rw [outputMatrix_apply, finPow_smul_one_add_smul hP a b n,
    finMul_eq_sum_range_of_rowFinite (N := n + 1)
      (fun j hj ↦ isLowerTriangular_weightedBinomial a b
        (OrderDual.toDual_lt_toDual.mpr (by omega : n < j)))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, weightedBinomial_apply,
    outputMatrix_apply]

/-- Order-`r` total nonnegativity of `outputMatrix P` passes to `outputMatrix (a • 1 + b • P)` for
all nonnegative scalars `a, b`. -/
theorem IsTotallyNonnegOfOrder.outputMatrix_smul_one_add_smul {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hA : (Matrix.outputMatrix P).IsTotallyNonnegOfOrder r)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.outputMatrix (a • (1 : Matrix ℕ ℕ R) + b • P)).IsTotallyNonnegOfOrder r := by
  rw [Matrix.outputMatrix_smul_one_add_smul hPfin a b]
  exact (IsTotallyNonnegRect.ofOrder (isTotallyNonneg_weightedBinomial_of_nonneg ha hb) r).finMul
    (Or.inl (isLowerTriangular_weightedBinomial a b).isRowFinite) hA

/-- Equivalence characterizing order-`r` total nonnegativity of `outputMatrix P` via all
nonnegative affine shifts `a • 1 + b • P`. -/
theorem isTotallyNonnegOfOrder_outputMatrix_smul_one_add_smul_iff {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) :
    (outputMatrix P).IsTotallyNonnegOfOrder r ↔
      ∀ a b : R, 0 ≤ a → 0 ≤ b →
        (outputMatrix (a • (1 : Matrix ℕ ℕ R) + b • P)).IsTotallyNonnegOfOrder r :=
  ⟨fun hA _ _ ha hb ↦ hA.outputMatrix_smul_one_add_smul hPfin ha hb,
   fun h ↦ by simpa using h 0 1 le_rfl zero_le_one⟩

/-- Full total nonnegativity of `outputMatrix P` passes to `outputMatrix (a • 1 + b • P)` for all
nonnegative scalars `a, b`. -/
theorem IsTotallyNonneg.outputMatrix_smul_one_add_smul {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hA : (Matrix.outputMatrix P).IsTotallyNonneg)
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.outputMatrix (a • (1 : Matrix ℕ ℕ R) + b • P)).IsTotallyNonneg := by
  rw [Matrix.outputMatrix_smul_one_add_smul hPfin a b]
  exact (isTotallyNonneg_weightedBinomial_of_nonneg ha hb).finMul
    (Or.inl (isLowerTriangular_weightedBinomial a b).isRowFinite) hA

/-- Equivalence characterizing full total nonnegativity of `outputMatrix P` via all nonnegative
affine shifts `a • 1 + b • P`. -/
theorem isTotallyNonneg_outputMatrix_smul_one_add_smul_iff {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) :
    (outputMatrix P).IsTotallyNonneg ↔
      ∀ a b : R, 0 ≤ a → 0 ≤ b →
        (outputMatrix (a • (1 : Matrix ℕ ℕ R) + b • P)).IsTotallyNonneg :=
  ⟨fun hA _ _ ha hb ↦ IsTotallyNonneg.outputMatrix_smul_one_add_smul hPfin hA ha hb,
   fun h ↦ by simpa using h 0 1 le_rfl zero_le_one⟩

section MvPolyOutputShift

open scoped CoeffwiseOrder

/-- Coefficientwise multivariate polynomial version of
`IsTotallyNonnegOfOrder.outputMatrix_smul_one_add_smul` in `MvPolynomial (Fin 2) R`. -/
theorem IsTotallyNonnegOfOrder.outputMatrix_smul_one_add_smul_mvPolynomial {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hA : (Matrix.outputMatrix P).IsTotallyNonnegOfOrder r) :
    (Matrix.outputMatrix
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) • (1 : Matrix ℕ ℕ (MvPolynomial (Fin 2) R)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) •
          (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))).IsTotallyNonnegOfOrder r := by
  have hPmv : (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)).IsRowFinite ∨
      (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)).IsColFinite :=
    hPfin.imp (fun h ↦ h.map (map_zero _)) (fun h ↦ h.map (map_zero _))
  have hAmv : (Matrix.outputMatrix
      (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))).IsTotallyNonnegOfOrder r := by
    rw [← map_outputMatrix MvPolynomial.C hPfin]
    exact hA.map_ringHom fun _ hx ↦ MvPolynomial.C_nonneg_iff.mpr hx
  exact hAmv.outputMatrix_smul_one_add_smul hPmv
    (MvPolynomial.X_nonneg 0) (MvPolynomial.X_nonneg 1)

/-- Coefficientwise multivariate polynomial version of
`IsTotallyNonneg.outputMatrix_smul_one_add_smul` in `MvPolynomial (Fin 2) R`. -/
theorem IsTotallyNonneg.outputMatrix_smul_one_add_smul_mvPolynomial {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hA : (Matrix.outputMatrix P).IsTotallyNonneg) :
    (Matrix.outputMatrix
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) • (1 : Matrix ℕ ℕ (MvPolynomial (Fin 2) R)) +
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) •
          (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))).IsTotallyNonneg :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.outputMatrix_smul_one_add_smul_mvPolynomial hPfin
      (IsTotallyNonnegRect.ofOrder hA k)) le_rfl hrows hcols

end MvPolyOutputShift

end BinomialTransform

/-! ### 7. Hankel matrix of the zeroth column -/

section HankelZeroCol

/-- Fundamental Hankel factorization `H(a) = A(P) * A(Pᵀ)ᵀ` for the zeroth column `a` of the
output matrix of a row-finite or column-finite production matrix `P`. -/
theorem hankelInf_outputZeroCol {R : Type*} [CommSemiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) :
    hankelInf (outputZeroCol P) = (outputMatrix P).finMul (outputMatrix Pᵀ)ᵀ := by
  ext i j
  rw [hankelInf_apply, outputZeroCol_apply, outputMatrix_apply, finPow_add hP i j,
    finMul_apply, finMul_apply]
  congr 1; funext k; simp [outputMatrix_apply, finPow_transpose hP j]

/-- Every `k × k` minor of `hankelInf (outputZeroCol P)` is a finite sum of finite products of
minors of `P` of order at most `k`. -/
theorem det_submatrix_hankelInf_outputZeroCol_isSumProdMinorsLe {R : Type*} [CommRing R]
    {P : Matrix ℕ ℕ R} (hP : P.IsRowFinite ∨ P.IsColFinite) {k : ℕ}
    {rows cols : Fin k → ℕ} (hrows : StrictMono rows) (hcols : StrictMono cols) :
    IsSumProdMinorsLe k P (((hankelInf (outputZeroCol P)).submatrix rows cols).det) := by
  have hPT : Pᵀ.IsRowFinite ∨ Pᵀ.IsColFinite :=
    hP.symm.imp isRowFinite_transpose_iff.mpr isColFinite_transpose_iff.mpr
  have hfin : (outputMatrix P).IsRowFinite ∨ ((outputMatrix Pᵀ)ᵀ).IsColFinite :=
    hP.imp IsRowFinite.outputMatrix fun h ↦
      isColFinite_transpose_iff.mpr (isRowFinite_transpose_iff.mpr h).outputMatrix
  rw [hankelInf_outputZeroCol hP]
  obtain ⟨N, hdet⟩ := det_submatrix_finMul_eq_sum_powersetCard hfin rows cols
  rw [hdet]
  refine IsSumProdMinorsLe.sum fun s _ ↦ ?_
  let γ : Fin k → ℕ := fun a ↦ (s.1.orderEmbOfFin s.2 a).1
  have hγ : StrictMono γ := Fin.val_strictMono.comp (s.1.orderEmbOfFin s.2).strictMono
  have h1 := det_submatrix_outputMatrix_isSumProdMinorsLe hP hrows hγ
  have h2 : IsSumProdMinorsLe k P ((((outputMatrix Pᵀ)ᵀ).submatrix γ cols).det) := by
    have hdetT : (((outputMatrix Pᵀ)ᵀ).submatrix γ cols).det =
        ((outputMatrix Pᵀ).submatrix cols γ).det := by rw [← Matrix.det_transpose]; rfl
    rw [hdetT]
    exact IsSumProdMinorsLe.transpose_iff.mp
      (det_submatrix_outputMatrix_isSumProdMinorsLe hPT hcols hγ)
  exact h1.mul h2

/-- If a row-finite or column-finite production matrix `P` is totally nonnegative of order `r`,
then the zeroth column `outputZeroCol P` is Hankel totally nonnegative of order `r`. -/
theorem IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hP : P.IsTotallyNonnegOfOrder r) :
    IsHankelTotallyNonnegOfOrder r (outputZeroCol P) :=
  fun _ hk _ _ hrows hcols ↦
    (det_submatrix_hankelInf_outputZeroCol_isSumProdMinorsLe hPfin hrows
      hcols).nonneg_of_isTotallyNonnegOfOrder hP hk

/-- If a row-finite or column-finite production matrix `P` is totally nonnegative, then the zeroth
column `outputZeroCol P` is Hankel totally nonnegative. -/
theorem IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) (hP : P.IsTotallyNonneg) :
    IsHankelTotallyNonneg (outputZeroCol P) :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol hPfin
      (IsTotallyNonnegRect.ofOrder hP k)) le_rfl hrows hcols

/-- Binomial congruence transformation for the Hankel matrix of `outputZeroCol (a • 1 + b • P)`. -/
theorem hankelInf_outputZeroCol_smul_one_add_smul {R : Type*} [CommSemiring R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite ∨ P.IsColFinite) (a b : R) :
    hankelInf (outputZeroCol (a • (1 : Matrix ℕ ℕ R) + b • P)) =
      (weightedBinomial a b).finMul
        ((hankelInf (outputZeroCol P)).finMul (weightedBinomial a b)ᵀ) := by
  let Q : Matrix ℕ ℕ R := a • (1 : Matrix ℕ ℕ R) + b • P
  let B : Matrix ℕ ℕ R := weightedBinomial a b
  have hQfin : Q.IsRowFinite ∨ Q.IsColFinite :=
    hP.imp (fun h ↦ isRowFinite_add (isRowFinite_one.smul a) (h.smul b))
      (fun h ↦ isColFinite_add (isColFinite_one.smul a) (h.smul b))
  have hPT : Pᵀ.IsRowFinite ∨ Pᵀ.IsColFinite :=
    hP.symm.imp isRowFinite_transpose_iff.mpr isColFinite_transpose_iff.mpr
  have hQT : Qᵀ = a • (1 : Matrix ℕ ℕ R) + b • Pᵀ := by simp [Q, transpose_add, transpose_smul]
  have hBRF : B.IsRowFinite := (isLowerTriangular_weightedBinomial a b).isRowFinite
  have hBTCF : Bᵀ.IsColFinite := isColFinite_transpose_iff.mpr hBRF
  rw [hankelInf_outputZeroCol hQfin, hQT, outputMatrix_smul_one_add_smul hP a b,
    outputMatrix_smul_one_add_smul hPT a b, transpose_finMul, hankelInf_outputZeroCol hP]
  change (B.finMul (outputMatrix P)).finMul (((outputMatrix Pᵀ)ᵀ).finMul Bᵀ) =
    B.finMul (((outputMatrix P).finMul (outputMatrix Pᵀ)ᵀ).finMul Bᵀ)
  rcases hP with hRF | hCF
  · have hXRF : (outputMatrix P).IsRowFinite := hRF.outputMatrix
    rw [finMul_assoc_of_rowFinite hBRF hXRF, finMul_assoc_of_rowFinite_colFinite hXRF hBTCF]
  · have hYCF : ((outputMatrix Pᵀ)ᵀ).IsColFinite :=
      isColFinite_transpose_iff.mpr (isRowFinite_transpose_iff.mpr hCF).outputMatrix
    rw [finMul_assoc_of_rowFinite_colFinite hBRF (hYCF.finMul hBTCF),
      finMul_assoc_of_colFinite hYCF hBTCF]

/-- Order-`r` Hankel total nonnegativity of `outputZeroCol P` passes to
`outputZeroCol (a • 1 + b • P)` for all nonnegative `a, b`. -/
theorem IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hH : IsHankelTotallyNonnegOfOrder r (outputZeroCol P))
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsHankelTotallyNonnegOfOrder r (outputZeroCol (a • (1 : Matrix ℕ ℕ R) + b • P)) := by
  rw [isHankelTotallyNonnegOfOrder_iff, hankelInf_outputZeroCol_smul_one_add_smul hPfin a b]
  have hB : (weightedBinomial a b).IsTotallyNonnegOfOrder r :=
    IsTotallyNonnegRect.ofOrder (isTotallyNonneg_weightedBinomial_of_nonneg ha hb) r
  have hBRF : (weightedBinomial a b).IsRowFinite :=
    (isLowerTriangular_weightedBinomial a b).isRowFinite
  exact hB.finMul (Or.inl hBRF)
    (hH.finMul (Or.inr (isColFinite_transpose_iff.mpr hBRF)) hB.transpose)

/-- Equivalence characterizing order-`r` Hankel total nonnegativity of `outputZeroCol P` via all
nonnegative affine shifts `a • 1 + b • P`. -/
theorem isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul_iff {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) :
    IsHankelTotallyNonnegOfOrder r (outputZeroCol P) ↔
      ∀ a b : R, 0 ≤ a → 0 ≤ b →
        IsHankelTotallyNonnegOfOrder r (outputZeroCol (a • (1 : Matrix ℕ ℕ R) + b • P)) :=
  ⟨fun hH _ _ ha hb ↦
      IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul
        hPfin hH ha hb,
   fun h ↦ by simpa using h 0 1 le_rfl zero_le_one⟩

/-- Full Hankel total nonnegativity of `outputZeroCol P` passes to
`outputZeroCol (a • 1 + b • P)` for all nonnegative `a, b`. -/
theorem IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol_smul_one_add_smul {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hH : IsHankelTotallyNonneg (outputZeroCol P))
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsHankelTotallyNonneg (outputZeroCol (a • (1 : Matrix ℕ ℕ R) + b • P)) :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul hPfin
      (IsTotallyNonnegRect.ofOrder hH k) ha hb) le_rfl hrows hcols

/-- Equivalence characterizing full Hankel total nonnegativity of `outputZeroCol P` via all
nonnegative affine shifts `a • 1 + b • P`. -/
theorem isHankelTotallyNonneg_outputZeroCol_smul_one_add_smul_iff {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite) :
    IsHankelTotallyNonneg (outputZeroCol P) ↔
      ∀ a b : R, 0 ≤ a → 0 ≤ b →
        IsHankelTotallyNonneg (outputZeroCol (a • (1 : Matrix ℕ ℕ R) + b • P)) :=
  ⟨fun hH _ _ ha hb ↦
      IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol_smul_one_add_smul hPfin hH ha hb,
   fun h ↦ by simpa using h 0 1 le_rfl zero_le_one⟩

section MvPolyHankelShift

open scoped CoeffwiseOrder

/-- Coefficientwise multivariate polynomial version of
`IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul` in
`MvPolynomial (Fin 2) R`. -/
theorem IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul_mvPoly
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hH : IsHankelTotallyNonnegOfOrder r (outputZeroCol P)) :
    IsHankelTotallyNonnegOfOrder r
      (outputZeroCol
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) • (1 : Matrix ℕ ℕ (MvPolynomial (Fin 2) R)) +
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) •
            (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))) := by
  have hPmv : (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)).IsRowFinite ∨
      (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)).IsColFinite :=
    hPfin.imp (fun h ↦ h.map (map_zero _)) (fun h ↦ h.map (map_zero _))
  have hHmv : IsHankelTotallyNonnegOfOrder r
      (outputZeroCol (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))) := by
    rw [isHankelTotallyNonnegOfOrder_iff]
    have hmap : hankelInf
        (outputZeroCol (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R))) =
        (hankelInf (outputZeroCol P)).map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) := by
      ext i j
      simp only [hankelInf_apply, outputZeroCol_apply, Matrix.map_apply]
      rw [← map_outputMatrix (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R) hPfin,
        Matrix.map_apply]
    rw [hmap]
    exact hH.map_ringHom fun _ hx ↦ MvPolynomial.C_nonneg_iff.mpr hx
  exact IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul
    hPmv hHmv (MvPolynomial.X_nonneg 0) (MvPolynomial.X_nonneg 1)

/-- Coefficientwise multivariate polynomial version of
`IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol_smul_one_add_smul` in
`MvPolynomial (Fin 2) R`. -/
theorem IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol_smul_one_add_smul_mvPoly
    {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R}
    (hPfin : P.IsRowFinite ∨ P.IsColFinite)
    (hH : IsHankelTotallyNonneg (outputZeroCol P)) :
    IsHankelTotallyNonneg
      (outputZeroCol
        ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) • (1 : Matrix ℕ ℕ (MvPolynomial (Fin 2) R)) +
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) •
            (P.map (MvPolynomial.C : R →+* MvPolynomial (Fin 2) R)))) :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_outputZeroCol_smul_one_add_smul_mvPoly
      hPfin (IsTotallyNonnegRect.ofOrder hH k)) le_rfl hrows hcols

end MvPolyHankelShift

end HankelZeroCol

/-! ### 8. Binomial row-generating matrix method -/

section BinomRowGen

/-- For a row-finite production matrix `P`, the binomial row-generating matrix of `outputMatrix P`
is the output matrix of the conjugate production matrix `B_{-X, 1} * P_C * B_{X, 1}` over `R[X]`. -/
theorem binomRowGenMatrix_outputMatrix {R : Type*} [CommRing R] {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite) :
    binomRowGenMatrix (outputMatrix P) =
      outputMatrix ((weightedBinomial (-Polynomial.X : R[X]) 1).finMul
        ((P.map Polynomial.C).finMul (weightedBinomial (Polynomial.X : R[X]) 1))) := by
  let B : Matrix ℕ ℕ R[X] := weightedBinomial Polynomial.X 1
  let Binv : Matrix ℕ ℕ R[X] := weightedBinomial (-Polynomial.X) 1
  let PC : Matrix ℕ ℕ R[X] := P.map Polynomial.C
  have hB : B.IsLowerTriangular := isLowerTriangular_weightedBinomial Polynomial.X 1
  have hBinvRF : Binv.IsRowFinite :=
    (isLowerTriangular_weightedBinomial (-Polynomial.X) 1).isRowFinite
  have hPCRF : PC.IsRowFinite := hP.map (map_zero _)
  have hdiag : ∀ i : ℕ, IsUnit (B i i) := fun i ↦ by
    change IsUnit (weightedBinomial (Polynomial.X : R[X]) 1 i i)
    rw [weightedBinomial_diag, one_pow]; exact isUnit_one
  have hltInv : Binv = ltInv B hdiag :=
    ltInv_unique_left hBinvRF hB hdiag (weightedBinomial_one_inv (Polynomial.X : R[X])).2
  have hright := outputMatrix_finMul_of_isLowerTriangular hPCRF hB hdiag
  have hB00 : B 0 0 = 1 := by simp [B]
  rw [binomRowGenMatrix_def, map_outputMatrix Polynomial.C (Or.inl hP)]
  change (outputMatrix PC).finMul B = outputMatrix (Binv.finMul (PC.finMul B))
  rw [hright, hB00, one_smul, ← hltInv, finMul_assoc_of_rowFinite hBinvRF hPCRF]

section CoeffwiseBinomRowGen

open scoped CoeffwiseOrder

/-- **Binomial row-generating matrix method (order `r`)**: if `P : Matrix ℕ ℕ R` is row-finite and
`B_{-X, 1} * P_C * B_{X, 1}` is coefficientwise totally nonnegative of order `r` over `R[X]`, then
the sequence of row-generating polynomials `rowFinitePoly (outputMatrix P)` is coefficientwise
Hankel totally nonnegative of order `r`. -/
theorem IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_rowFinitePoly {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {r : ℕ} {P : Matrix ℕ ℕ R}
    (hP : P.IsRowFinite)
    (hQ : ((weightedBinomial (-Polynomial.X : R[X]) 1).finMul
      ((P.map Polynomial.C).finMul
        (weightedBinomial (Polynomial.X : R[X]) 1))).IsTotallyNonnegOfOrder r) :
    IsHankelTotallyNonnegOfOrder r (rowFinitePoly (Matrix.outputMatrix P)) := by
  let Q : Matrix ℕ ℕ R[X] :=
    (weightedBinomial (-Polynomial.X : R[X]) 1).finMul
      ((P.map Polynomial.C).finMul (weightedBinomial (Polynomial.X : R[X]) 1))
  have hQRF : Q.IsRowFinite :=
    (isLowerTriangular_weightedBinomial (-Polynomial.X : R[X]) 1).isRowFinite.finMul
      ((hP.map (map_zero _)).finMul
        (isLowerTriangular_weightedBinomial (Polynomial.X : R[X]) 1).isRowFinite)
  have hcol : outputZeroCol Q = rowFinitePoly (Matrix.outputMatrix P) := funext fun n ↦ by
    rw [outputZeroCol_apply, ← binomRowGenMatrix_outputMatrix hP, binomRowGenMatrix_col_zero]
  rw [← hcol]
  exact hQ.isHankelTotallyNonnegOfOrder_outputZeroCol (Or.inl hQRF)

/-- **Binomial row-generating matrix method (full total nonnegativity)**: if `P : Matrix ℕ ℕ R` is
row-finite and `B_{-X, 1} * P_C * B_{X, 1}` is coefficientwise totally nonnegative over `R[X]`,
then `rowFinitePoly (outputMatrix P)` is coefficientwise Hankel totally nonnegative. -/
theorem IsTotallyNonneg.isHankelTotallyNonneg_rowFinitePoly {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {P : Matrix ℕ ℕ R} (hP : P.IsRowFinite)
    (hQ : ((weightedBinomial (-Polynomial.X : R[X]) 1).finMul
      ((P.map Polynomial.C).finMul
        (weightedBinomial (Polynomial.X : R[X]) 1))).IsTotallyNonneg) :
    IsHankelTotallyNonneg (rowFinitePoly (Matrix.outputMatrix P)) :=
  fun k _ _ hrows hcols ↦
    (IsTotallyNonnegOfOrder.isHankelTotallyNonnegOfOrder_rowFinitePoly hP
      (IsTotallyNonnegRect.ofOrder hQ k)) le_rfl hrows hcols

end CoeffwiseBinomRowGen

end BinomRowGen

/-! ### 9. Concrete non-vacuity witnesses -/

section Witnesses

/-- Concrete integer witness: the production matrix `2 • 1 + 3 • Δ` is row-finite and totally
nonnegative, its output matrix `weightedBinomial 2 3` is totally nonnegative with nontrivial
entries, and its zeroth column is Hankel totally nonnegative. -/
theorem exists_outputMatrix_isTotallyNonneg_witness :
    ∃ P : Matrix ℕ ℕ ℤ, P.IsRowFinite ∧ P.IsTotallyNonneg ∧
      (outputMatrix P).IsTotallyNonneg ∧ IsHankelTotallyNonneg (outputZeroCol P) ∧
      outputMatrix P 2 1 = 12 ∧ outputZeroCol P 2 = 4 := by
  let P : Matrix ℕ ℕ ℤ := (2 : ℤ) • (1 : Matrix ℕ ℕ ℤ) + (3 : ℤ) • shiftUp
  have hRF : P.IsRowFinite :=
    (isTwoConsecutiveDiags_smul_one_add_smul_shiftUp (2 : ℤ) 3).isRowFinite
  have hPtn : P.IsTotallyNonneg :=
    isTotallyNonneg_smul_one_add_smul_shiftUp (by norm_num) (by norm_num)
  have hOut : outputMatrix P = weightedBinomial (2 : ℤ) 3 :=
    outputMatrix_smul_one_add_smul_shiftUp (2 : ℤ) 3
  refine ⟨P, hRF, hPtn, IsTotallyNonneg.outputMatrix (Or.inl hRF) hPtn,
    IsTotallyNonneg.isHankelTotallyNonneg_outputZeroCol (Or.inl hRF) hPtn, ?_, ?_⟩
  · rw [hOut]; norm_num [weightedBinomial_apply]
  · rw [outputZeroCol_apply, hOut]; norm_num [weightedBinomial_apply]

section CoeffwiseWitnesses

open scoped CoeffwiseOrder

private lemma conj_one_add_smul_shiftUp_int (c : ℤ) :
    (weightedBinomial (-Polynomial.X : ℤ[X]) 1).finMul
        ((((1 : Matrix ℕ ℕ ℤ) + c • shiftUp).map Polynomial.C).finMul
          (weightedBinomial (Polynomial.X : ℤ[X]) 1)) =
      (1 + Polynomial.C c * Polynomial.X) • (1 : Matrix ℕ ℕ ℤ[X]) +
        Polynomial.C c • shiftUp := by
  let B : Matrix ℕ ℕ ℤ[X] := weightedBinomial Polynomial.X 1
  let Binv : Matrix ℕ ℕ ℤ[X] := weightedBinomial (-Polynomial.X) 1
  have hBRF : B.IsRowFinite := (isLowerTriangular_weightedBinomial Polynomial.X 1).isRowFinite
  have hBinvRF : Binv.IsRowFinite :=
    (isLowerTriangular_weightedBinomial (-Polynomial.X) 1).isRowFinite
  have hmap : ((1 : Matrix ℕ ℕ ℤ) + c • shiftUp).map Polynomial.C =
      (1 : Matrix ℕ ℕ ℤ[X]) + Polynomial.C c • shiftUp := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, shiftUp_apply, map_add, map_mul]
    split_ifs <;> simp
  have hstep : ((1 : Matrix ℕ ℕ ℤ[X]) + Polynomial.C c • shiftUp).finMul B =
      B.finMul ((1 + Polynomial.C c * Polynomial.X) • (1 : Matrix ℕ ℕ ℤ[X]) +
        Polynomial.C c • shiftUp) := by
    rw [add_finMul (Or.inl isRowFinite_one) (Or.inl (isRowFinite_shiftUp.smul _)),
      one_finMul, smul_finMul (Or.inl isRowFinite_shiftUp),
      shiftUp_finMul_weightedBinomial_one (Polynomial.X : ℤ[X]),
      finMul_add (Or.inl hBRF) (Or.inl hBRF), finMul_smul (Or.inl hBRF), finMul_one,
      finMul_add (Or.inl hBRF) (Or.inl hBRF), finMul_smul (Or.inl hBRF), finMul_one,
      finMul_smul (Or.inl hBRF), smul_add, add_smul, one_smul, mul_smul]
    abel
  rw [hmap, hstep, ← finMul_assoc_of_rowFinite hBinvRF hBRF,
    (weightedBinomial_one_inv (Polynomial.X : ℤ[X])).2, one_finMul]

/-- Concrete witness for the binomial row-generating matrix method: for the Pascal production
matrix `1 + Δ`, the conjugate production matrix is `(1 + X) • 1 + Δ` over `ℤ[X]`, yielding
coefficientwise Hankel total nonnegativity of `n ↦ (1 + X) ^ n`. -/
theorem exists_isHankelTotallyNonneg_rowFinitePoly_witness :
    ∃ P : Matrix ℕ ℕ ℤ, P.IsRowFinite ∧
      IsHankelTotallyNonneg (rowFinitePoly (outputMatrix P)) ∧
      (rowFinitePoly (outputMatrix P) 2).coeff 1 = 2 := by
  let P : Matrix ℕ ℕ ℤ := (1 : Matrix ℕ ℕ ℤ) + (1 : ℤ) • shiftUp
  have hPRF : P.IsRowFinite := isRowFinite_add isRowFinite_one (isRowFinite_shiftUp.smul 1)
  have hQtn : ((weightedBinomial (-Polynomial.X : ℤ[X]) 1).finMul
      ((P.map Polynomial.C).finMul
        (weightedBinomial (Polynomial.X : ℤ[X]) 1))).IsTotallyNonneg := by
    rw [conj_one_add_smul_shiftUp_int 1]
    have hC1 : (0 : ℤ[X]) ≤ Polynomial.C 1 := Polynomial.C_nonneg_iff.mpr zero_le_one
    exact isTotallyNonneg_smul_one_add_smul_shiftUp
      (add_nonneg zero_le_one (mul_nonneg hC1 Polynomial.X_nonneg)) hC1
  refine ⟨P, hPRF, IsTotallyNonneg.isHankelTotallyNonneg_rowFinitePoly hPRF hQtn, ?_⟩
  rw [coeff_rowFinitePoly_of_isRowFinite hPRF.outputMatrix 2 1]
  have hOut : outputMatrix P = weightedBinomial (1 : ℤ) 1 := by
    simpa [P] using outputMatrix_smul_one_add_smul_shiftUp (1 : ℤ) 1
  rw [hOut]; norm_num [weightedBinomial_apply]

/-- Concrete witness for polynomial reversal preserving coefficientwise Hankel total
nonnegativity: for the asymmetric row-generating polynomials of `weightedBinomial 1 2`, both the
sequence and its reversal `n ↦ revPolyAt n (p n)` are coefficientwise Hankel totally nonnegative
with distinct degree-`1` constant terms. -/
theorem exists_isHankelTotallyNonneg_revPolyAt_witness :
    ∃ p : ℕ → ℤ[X], (∀ n k, n < k → (p n).coeff k = 0) ∧
      IsHankelTotallyNonneg p ∧
      IsHankelTotallyNonneg (fun n ↦ Polynomial.revPolyAt n (p n)) ∧
      (p 1).coeff 0 = 1 ∧ (Polynomial.revPolyAt 1 (p 1)).coeff 0 = 2 := by
  let P : Matrix ℕ ℕ ℤ := (1 : Matrix ℕ ℕ ℤ) + (2 : ℤ) • shiftUp
  have hPRF : P.IsRowFinite := isRowFinite_add isRowFinite_one (isRowFinite_shiftUp.smul 2)
  have hOut : outputMatrix P = weightedBinomial (1 : ℤ) 2 := by
    simpa [P] using outputMatrix_smul_one_add_smul_shiftUp (1 : ℤ) 2
  have hQtn : ((weightedBinomial (-Polynomial.X : ℤ[X]) 1).finMul
      ((P.map Polynomial.C).finMul
        (weightedBinomial (Polynomial.X : ℤ[X]) 1))).IsTotallyNonneg := by
    rw [conj_one_add_smul_shiftUp_int 2]
    have hC2 : (0 : ℤ[X]) ≤ Polynomial.C 2 := Polynomial.C_nonneg_iff.mpr (by norm_num)
    exact isTotallyNonneg_smul_one_add_smul_shiftUp
      (add_nonneg zero_le_one (mul_nonneg hC2 Polynomial.X_nonneg)) hC2
  have hH := IsTotallyNonneg.isHankelTotallyNonneg_rowFinitePoly hPRF hQtn
  have hdeg : ∀ n k, n < k → (rowFinitePoly (outputMatrix P) n).coeff k = 0 := by
    intro n k hnk
    rw [coeff_rowFinitePoly_of_isRowFinite hPRF.outputMatrix n k, hOut]
    exact isLowerTriangular_weightedBinomial (1 : ℤ) 2 (OrderDual.toDual_lt_toDual.mpr hnk)
  refine ⟨rowFinitePoly (outputMatrix P), hdeg, hH,
    (isHankelTotallyNonneg_revPolyAt_iff hdeg).mpr hH, ?_, ?_⟩
  · rw [coeff_rowFinitePoly_of_isRowFinite hPRF.outputMatrix 1 0, hOut]
    norm_num [weightedBinomial_apply]
  · rw [Polynomial.coeff_revPolyAt, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.zero_le 1) h),
      coeff_rowFinitePoly_of_isRowFinite hPRF.outputMatrix 1 1, hOut]
    norm_num [weightedBinomial_apply]

end CoeffwiseWitnesses

end Witnesses

end Matrix

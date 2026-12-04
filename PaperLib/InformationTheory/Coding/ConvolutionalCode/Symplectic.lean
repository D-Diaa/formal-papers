module

public import PaperLib.InformationTheory.Coding.ConvolutionalCode.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

/-!
# Symplectic Orthogonality and Palindromic Pairings for Convolutional Codes

This module develops the Laurent-polynomial symplectic inner product and time-domain
cross-correlation theory for polynomial parity-check matrices, together with exact palindromic and
involution criteria for reflected-permuted systematic convolutional codes over $\mathbb{F}_2$:

1. **Laurent matrix embeddings and polynomial symplectic inner product**:
   - `PaperLib.InformationTheory.polyToLaurentMatrix` and
     `PaperLib.InformationTheory.polyToLaurentInvMatrix`:
     entrywise embeddings $A(T) \in R[T;T^{-1}]^{r \times n}$ and
     $A(T^{-1}) \in R[T;T^{-1}]^{r \times n}$.
   - `PaperLib.InformationTheory.polySymplecticInner`: the Laurent-polynomial symplectic pairing
     $X(T) Z(T^{-1})^\top + Z(T) X(T^{-1})^\top \in R[T;T^{-1}]^{r \times r}$.
   - `PaperLib.InformationTheory.symplecticCoeffMatrix`: the time-domain cross-correlation matrices
     $C_s = \sum_{\ell \in \mathbb{Z}} (X_\ell Z_{\ell + s}^\top + Z_\ell X_{\ell + s}^\top)$
     and the exact coefficient and vanishing equivalences
     `PaperLib.InformationTheory.polySymplecticInner_coeff_neg` and
  `PaperLib.InformationTheory.polySymplecticInner_eq_zero_iff_forall_symplecticCoeffMatrix_eq_zero`.
2. **Reflected-permuted systematic parity-check orthogonality over $\mathbb{F}_2$**:
   - `PaperLib.InformationTheory.palindromicPairingPoly`: the pairing polynomial
     $P(X) = \sum_{j} h_j(X) h_{\pi(j)}(X) \in \mathbb{F}_2[X]$.
   - `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect`:
     the Laurent identity $\langle X, Z \rangle_{0,0} = T^{-M} P(T) + T^M P(T^{-1})$ for systematic
     parity-check matrices with reflected-permuted supports.
   - `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_iff`:
     equivalence between symplectic orthogonality and the degree-$2M$ palindromic identity
     $P^{\mathrm{rev}_{2M}} = P$.
   - `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_of_invol`:
     sufficiency of $\pi^2 = \mathrm{id}$ together with palindromic fixed-point supports
     $\pi(j) = j \implies \mathrm{rev}_M(L_j) = L_j$.
3. **Binary sum-index matrices**:
   - `PaperLib.InformationTheory.sumIndexMatrix` and
     `PaperLib.InformationTheory.sumIndexMatrix_reflect_eq`: the modulo-$2$ additive pair-count
     matrices and their reversal identity under support reflection.

## Main declarations

- `PaperLib.InformationTheory.polyToLaurentMatrix`,
  `PaperLib.InformationTheory.polyToLaurentInvMatrix`,
  `PaperLib.InformationTheory.polySymplecticInner`,
  `PaperLib.InformationTheory.symplecticCoeffMatrix`,
  `PaperLib.InformationTheory.polySymplecticInner_coeff_neg`,
  `PaperLib.InformationTheory.polySymplecticInner_eq_zero_iff_forall_symplecticCoeffMatrix_eq_zero`.
- `PaperLib.InformationTheory.palindromicPairingPoly`,
  `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect`,
  `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_iff`,
  `PaperLib.InformationTheory.polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_of_invol`.
- `PaperLib.InformationTheory.sumIndexMatrix`,
  `PaperLib.InformationTheory.sumIndexMatrix_reflect_eq`.
-/

public section

open Finset Matrix
open scoped Polynomial LaurentPolynomial

namespace PaperLib.InformationTheory

noncomputable section

/-! ### 1. Laurent matrix embeddings and polynomial symplectic inner product -/

section LaurentInner

/-- Maps each entry of a polynomial matrix `A` to `R[T;T⁻¹]` via `Polynomial.toLaurent`. -/
@[expose]
def polyToLaurentMatrix {R : Type*} [Semiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) : Matrix (Fin r) (Fin n) R[T;T⁻¹] :=
  A.map Polynomial.toLaurent

/-- Definitional unfolding of `PaperLib.InformationTheory.polyToLaurentMatrix`. -/
lemma polyToLaurentMatrix_def {R : Type*} [Semiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) :
    polyToLaurentMatrix A = A.map Polynomial.toLaurent := rfl

@[simp, grind =]
lemma polyToLaurentMatrix_apply {R : Type*} [Semiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) (i : Fin r) (j : Fin n) :
    polyToLaurentMatrix A i j = Polynomial.toLaurent (A i j) := rfl

@[simp]
lemma polyToLaurentMatrix_zero {R : Type*} [Semiring R] {r n : ℕ} :
    polyToLaurentMatrix (0 : Matrix (Fin r) (Fin n) R[X]) = 0 := by
  ext1 i j
  simp

@[simp]
lemma polyToLaurentMatrix_add {R : Type*} [Semiring R] {r n : ℕ}
    (A B : Matrix (Fin r) (Fin n) R[X]) :
    polyToLaurentMatrix (A + B) = polyToLaurentMatrix A + polyToLaurentMatrix B := by
  ext1 i j
  simp

/-- Transposing commutes with `polyToLaurentMatrix`. -/
lemma polyToLaurentMatrix_transpose {R : Type*} [Semiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) :
    (polyToLaurentMatrix A)ᵀ = polyToLaurentMatrix Aᵀ := by
  ext1 i j
  rfl

/-- Maps each entry `p(T)` of a polynomial matrix `A` to `p(T⁻¹)` in `R[T;T⁻¹]`. -/
@[expose]
def polyToLaurentInvMatrix {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) : Matrix (Fin r) (Fin n) R[T;T⁻¹] :=
  A.map (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent)

/-- Definitional unfolding of `PaperLib.InformationTheory.polyToLaurentInvMatrix`. -/
lemma polyToLaurentInvMatrix_def {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) :
    polyToLaurentInvMatrix A =
      A.map (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent) := rfl

@[simp, grind =]
lemma polyToLaurentInvMatrix_apply {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) (i : Fin r) (j : Fin n) :
    polyToLaurentInvMatrix A i j = LaurentPolynomial.invert (Polynomial.toLaurent (A i j)) := rfl

@[simp]
lemma polyToLaurentInvMatrix_zero {R : Type*} [CommSemiring R] {r n : ℕ} :
    polyToLaurentInvMatrix (0 : Matrix (Fin r) (Fin n) R[X]) = 0 := by
  ext1 i j
  simp

@[simp]
lemma polyToLaurentInvMatrix_add {R : Type*} [CommSemiring R] {r n : ℕ}
    (A B : Matrix (Fin r) (Fin n) R[X]) :
    polyToLaurentInvMatrix (A + B) = polyToLaurentInvMatrix A + polyToLaurentInvMatrix B := by
  ext1 i j
  simp

/-- Transposing commutes with `polyToLaurentInvMatrix`. -/
lemma polyToLaurentInvMatrix_transpose {R : Type*} [CommSemiring R] {r n : ℕ}
    (A : Matrix (Fin r) (Fin n) R[X]) :
    (polyToLaurentInvMatrix A)ᵀ = polyToLaurentInvMatrix Aᵀ := by
  ext1 i j
  rfl

/-- Polynomial symplectic inner product
`polyToLaurentMatrix X * (polyToLaurentInvMatrix Z)ᵀ +`
`polyToLaurentMatrix Z * (polyToLaurentInvMatrix X)ᵀ` in `Matrix (Fin r) (Fin r) R[T;T⁻¹]`. -/
@[expose]
def polySymplecticInner {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) : Matrix (Fin r) (Fin r) R[T;T⁻¹] :=
  polyToLaurentMatrix X * (polyToLaurentInvMatrix Z)ᵀ +
    polyToLaurentMatrix Z * (polyToLaurentInvMatrix X)ᵀ

/-- Definitional unfolding of `PaperLib.InformationTheory.polySymplecticInner`. -/
lemma polySymplecticInner_def {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) :
    polySymplecticInner X Z =
      polyToLaurentMatrix X * (polyToLaurentInvMatrix Z)ᵀ +
        polyToLaurentMatrix Z * (polyToLaurentInvMatrix X)ᵀ := rfl

/-- Entrywise expansion of `polySymplecticInner X Z`. -/
lemma polySymplecticInner_apply {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) (i j : Fin r) :
    polySymplecticInner X Z i j =
      ∑ k : Fin n,
        Polynomial.toLaurent (X i k) * LaurentPolynomial.invert (Polynomial.toLaurent (Z j k)) +
      ∑ k : Fin n,
        Polynomial.toLaurent (Z i k) * LaurentPolynomial.invert (Polynomial.toLaurent (X j k)) := by
  rw [polySymplecticInner_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  rfl

@[simp]
lemma polySymplecticInner_zero_left {R : Type*} [CommRing R] {r n : ℕ}
    (Z : Matrix (Fin r) (Fin n) R[X]) :
    polySymplecticInner 0 Z = 0 := by
  simp [polySymplecticInner_def]

@[simp]
lemma polySymplecticInner_zero_right {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin r) (Fin n) R[X]) :
    polySymplecticInner X 0 = 0 := by
  simp [polySymplecticInner_def]

/-- Symmetry of `polySymplecticInner` in its two matrix arguments. -/
lemma polySymplecticInner_symm {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) :
    polySymplecticInner X Z = polySymplecticInner Z X := by
  rw [polySymplecticInner_def, polySymplecticInner_def, add_comm]

/-- Time-domain symplectic cross-correlation matrix at integer lag `s : ℤ`:
`C_s = ∑ ℓ, (X_ℓ * Z_{ℓ + s}ᵀ + Z_ℓ * X_{ℓ + s}ᵀ)`, where negative or out-of-memory lags
vanish. -/
@[expose]
def symplecticCoeffMatrix {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) : Matrix (Fin r) (Fin r) R :=
  ∑ ℓ ∈ Finset.Iic (max (polyMatrixMemory X) (polyMatrixMemory Z)),
    (polyMatrixCoeff X ℓ *
        (if 0 ≤ (ℓ : ℤ) + s then polyMatrixCoeff Z ((ℓ : ℤ) + s).toNat else 0)ᵀ +
      polyMatrixCoeff Z ℓ *
        (if 0 ≤ (ℓ : ℤ) + s then polyMatrixCoeff X ((ℓ : ℤ) + s).toNat else 0)ᵀ)

/-- Definitional unfolding of `PaperLib.InformationTheory.symplecticCoeffMatrix`. -/
lemma symplecticCoeffMatrix_def {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) :
    symplecticCoeffMatrix X Z s =
      ∑ ℓ ∈ Finset.Iic (max (polyMatrixMemory X) (polyMatrixMemory Z)),
        (polyMatrixCoeff X ℓ *
            (if 0 ≤ (ℓ : ℤ) + s then polyMatrixCoeff Z ((ℓ : ℤ) + s).toNat else 0)ᵀ +
          polyMatrixCoeff Z ℓ *
            (if 0 ≤ (ℓ : ℤ) + s then polyMatrixCoeff X ((ℓ : ℤ) + s).toNat else 0)ᵀ) := rfl

@[simp]
lemma symplecticCoeffMatrix_zero_left {R : Type*} [CommRing R] {r n : ℕ}
    (Z : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) :
    symplecticCoeffMatrix 0 Z s = 0 := by
  simp [symplecticCoeffMatrix_def]

@[simp]
lemma symplecticCoeffMatrix_zero_right {R : Type*} [CommRing R] {r n : ℕ}
    (X : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) :
    symplecticCoeffMatrix X 0 s = 0 := by
  simp [symplecticCoeffMatrix_def]

private lemma coeff_toLaurent_int {R : Type*} [Semiring R] (p : R[X]) (ℓ : ℤ) :
    (Polynomial.toLaurent p).coeff ℓ = if 0 ≤ ℓ then p.coeff ℓ.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    change (Polynomial.toLaurent p).coeff ℓ + (Polynomial.toLaurent q).coeff ℓ =
      if 0 ≤ ℓ then (p + q).coeff ℓ.toNat else 0
    rw [hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single, Polynomial.coeff_monomial]
    by_cases hℓ : 0 ≤ ℓ
    · rw [ite_eq_left hℓ]
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hℓ
      simp only [Int.toNat_natCast, Finsupp.single_apply, Nat.cast_inj]
    · rw [ite_eq_right hℓ, Finsupp.single_apply, ite_eq_right]
      omega

private lemma coeff_toLaurent_mul_invert_neg {R : Type*} [CommSemiring R]
    (p q : R[X]) (s : ℤ) (N : ℕ) (hp : p.natDegree ≤ N) :
    (Polynomial.toLaurent p * LaurentPolynomial.invert (Polynomial.toLaurent q)).coeff (-s) =
      ∑ ℓ ∈ Finset.Iic N,
        p.coeff ℓ * (if 0 ≤ (ℓ : ℤ) + s then q.coeff ((ℓ : ℤ) + s).toNat else 0) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum,
    LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map]
  have hsub : p.support ⊆ Finset.Iic N := fun ℓ hℓ ↦
    Finset.mem_Iic.mpr ((Polynomial.le_natDegree_of_mem_supp ℓ hℓ).trans hp)
  refine (Finset.sum_congr rfl fun ℓ _ ↦ ?_).trans (Finset.sum_subset hsub ?_)
  · simp only [Nat.castEmbedding_apply, coeff_toLaurent_int, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast, LaurentPolynomial.invert_apply, neg_add_rev, neg_neg, add_comm s (ℓ : ℤ)]
  · intro ℓ _ hℓ
    rw [Polynomial.notMem_support_iff.mp hℓ, zero_mul]

private lemma coeff_polyToLaurent_mul_transpose_neg {R : Type*} [CommRing R] {r n : ℕ}
    (A B : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) (N : ℕ) (hA : polyMatrixMemory A ≤ N)
    (i j : Fin r) :
    ((polyToLaurentMatrix A * (polyToLaurentInvMatrix B)ᵀ) i j).coeff (-s) =
      ∑ ℓ ∈ Finset.Iic N,
        (polyMatrixCoeff A ℓ *
          (if 0 ≤ (ℓ : ℤ) + s then polyMatrixCoeff B ((ℓ : ℤ) + s).toNat else 0)ᵀ) i j := by
  have hmul : (polyToLaurentMatrix A * (polyToLaurentInvMatrix B)ᵀ) i j =
      ∑ k : Fin n, Polynomial.toLaurent (A i k) *
        LaurentPolynomial.invert (Polynomial.toLaurent (B j k)) := by
    rw [Matrix.mul_apply]
    rfl
  rw [hmul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ k : Fin n,
      (Polynomial.toLaurent (A i k) *
        LaurentPolynomial.invert (Polynomial.toLaurent (B j k))).coeff (-s) =
      ∑ ℓ ∈ Finset.Iic N,
        (A i k).coeff ℓ *
          (if 0 ≤ (ℓ : ℤ) + s then (B j k).coeff ((ℓ : ℤ) + s).toNat else 0) := fun k ↦
    coeff_toLaurent_mul_invert_neg (A i k) (B j k) s N
      ((natDegree_le_polyMatrixMemory A i k).trans hA)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> rfl

/-- The coefficient of `T ^ (-s)` in `polySymplecticInner X Z i j` equals
`symplecticCoeffMatrix X Z s i j`. -/
theorem polySymplecticInner_coeff_neg {R : Type*} [CommRing R] {r n : ℕ}
    (X Z : Matrix (Fin r) (Fin n) R[X]) (s : ℤ) (i j : Fin r) :
    (polySymplecticInner X Z i j).coeff (-s) = symplecticCoeffMatrix X Z s i j := by
  set N := max (polyMatrixMemory X) (polyMatrixMemory Z)
  rw [polySymplecticInner_def]
  change ((polyToLaurentMatrix X * (polyToLaurentInvMatrix Z)ᵀ) i j +
    (polyToLaurentMatrix Z * (polyToLaurentInvMatrix X)ᵀ) i j).coeff (-s) = _
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_polyToLaurent_mul_transpose_neg X Z s N (le_max_left _ _) i j,
    coeff_polyToLaurent_mul_transpose_neg Z X s N (le_max_right _ _) i j,
    ← Finset.sum_add_distrib, symplecticCoeffMatrix_def, Matrix.sum_apply i j]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rfl

/-- Vanishing of the Laurent-polynomial symplectic inner product `polySymplecticInner X Z = 0` is
equivalent to the vanishing of all time-domain symplectic cross-correlation matrices
`symplecticCoeffMatrix X Z s = 0` for `s : ℤ`. -/
theorem polySymplecticInner_eq_zero_iff_forall_symplecticCoeffMatrix_eq_zero
    {R : Type*} [CommRing R] {r n : ℕ} (X Z : Matrix (Fin r) (Fin n) R[X]) :
    polySymplecticInner X Z = 0 ↔ ∀ s : ℤ, symplecticCoeffMatrix X Z s = 0 := by
  constructor
  · intro h s
    ext1 i j
    rw [Matrix.zero_apply, ← polySymplecticInner_coeff_neg]
    have hij := congr_arg (fun M ↦ (M i j).coeff (-s)) h
    simpa using hij
  · intro h
    ext1 i j
    rw [Matrix.zero_apply]
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      show m = -(-m) from (neg_neg m).symm, polySymplecticInner_coeff_neg, h (-m),
      Matrix.zero_apply]

end LaurentInner

/-! ### 2. Reflected-permuted systematic parity-check orthogonality over `ZMod 2` -/

section PalindromicOrthogonality

/-- The palindromic pairing polynomial
`∑ j : Fin k, supportPoly (ZMod 2) (L j) * supportPoly (ZMod 2) (L (π j))` in `(ZMod 2)[X]`. -/
@[expose]
def palindromicPairingPoly {k : ℕ} (L : Fin k → Finset ℕ) (π : Equiv.Perm (Fin k)) :
    (ZMod 2)[X] :=
  ∑ j : Fin k, supportPoly (ZMod 2) (L j) * supportPoly (ZMod 2) (L (π j))

/-- Definitional unfolding of `PaperLib.InformationTheory.palindromicPairingPoly`. -/
lemma palindromicPairingPoly_def {k : ℕ} (L : Fin k → Finset ℕ) (π : Equiv.Perm (Fin k)) :
    palindromicPairingPoly L π =
      ∑ j : Fin k, supportPoly (ZMod 2) (L j) * supportPoly (ZMod 2) (L (π j)) := rfl

private lemma toLaurent_reflect {R : Type*} [CommSemiring R] (p : R[X]) (M : ℕ)
    (hp : p.natDegree ≤ M) :
    Polynomial.toLaurent (p.reflect M) =
      LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent p) := by
  refine Polynomial.induction_with_natDegree_le
    (fun p ↦ Polynomial.toLaurent (p.reflect M) =
      LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent p))
    M ?_ ?_ ?_ p hp
  · simp
  · intro n r _ hn
    rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hn,
      Polynomial.toLaurent_C_mul_X_pow, Polynomial.toLaurent_C_mul_X_pow, map_mul,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    have hcomm : LaurentPolynomial.T (M : ℤ) *
        (LaurentPolynomial.C r * LaurentPolynomial.T (-(n : ℤ))) =
        LaurentPolynomial.C r * (LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.T (-(n : ℤ))) := by
      ring
    rw [hcomm, ← LaurentPolynomial.T_add, ← sub_eq_add_neg, ← Int.ofNat_sub hn]
  · intro p q _ _ ihp ihq
    simp only [Polynomial.reflect_add, map_add, mul_add, ihp, ihq]

private lemma invert_toLaurent_reflect {R : Type*} [CommSemiring R] (p : R[X]) (M : ℕ)
    (hp : p.natDegree ≤ M) :
    LaurentPolynomial.invert (Polynomial.toLaurent (p.reflect M)) =
      LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent p := by
  rw [toLaurent_reflect p M hp, map_mul, LaurentPolynomial.invert_T,
    LaurentPolynomial.involutive_invert]

private lemma natDegree_supportPoly_le_of_subset {R : Type*} [Semiring R] (S : Finset ℕ) (M : ℕ)
    (hS : S ⊆ Finset.Iic M) :
    (supportPoly R S).natDegree ≤ M :=
  (natDegree_supportPoly_le R S).trans (Finset.sup_le fun _ ha ↦ Finset.mem_Iic.mp (hS ha))

private lemma natDegree_palindromicPairingPoly_le {k : ℕ} (L : Fin k → Finset ℕ) (M : ℕ)
    (π : Equiv.Perm (Fin k)) (hL : ∀ i, L i ⊆ Finset.Iic M) :
    (palindromicPairingPoly L π).natDegree ≤ 2 * M := by
  rw [palindromicPairingPoly_def]
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
  exact (Polynomial.natDegree_mul_le_of_le
    (natDegree_supportPoly_le_of_subset (L j) M (hL j))
    (natDegree_supportPoly_le_of_subset (L (π j)) M (hL (π j)))).trans (by omega)

/-- Exact Laurent-polynomial formula for the `(0, 0)` symplectic inner product of
`X = dtsParityCheckMatrix (ZMod 2) L` and
`Z = dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))`
when `∀ i, L i ⊆ Finset.Iic M`. -/
theorem polySymplecticInner_dtsParityCheckMatrix_reflect {k : ℕ}
    (L : Fin k → Finset ℕ) (M : ℕ) (π : Equiv.Perm (Fin k))
    (hL : ∀ i, L i ⊆ Finset.Iic M) :
    polySymplecticInner (dtsParityCheckMatrix (ZMod 2) L)
      (dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))) 0 0 =
      LaurentPolynomial.T (-(M : ℤ)) *
        Polynomial.toLaurent (palindromicPairingPoly L π) +
      LaurentPolynomial.T (M : ℤ) *
        LaurentPolynomial.invert (Polynomial.toLaurent (palindromicPairingPoly L π)) := by
  let X := dtsParityCheckMatrix (ZMod 2) L
  let Z := dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))
  have href : ∀ j : Fin k, Z 0 (Fin.castSucc j) = (supportPoly (ZMod 2) (L (π j))).reflect M :=
    fun j ↦ by
      dsimp [Z]
      rw [dtsParityCheckMatrix_castSucc]
      exact (supportPoly_reflect (ZMod 2) (L (π j)) M
        fun _ ha ↦ Finset.mem_Iic.mp (hL (π j) ha)).symm
  have hsum1 :
      (∑ c : Fin (k + 1),
        Polynomial.toLaurent (X 0 c) * LaurentPolynomial.invert (Polynomial.toLaurent (Z 0 c))) =
      LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent (palindromicPairingPoly L π) + 1 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · rw [palindromicPairingPoly_def, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hX : X 0 (Fin.castSucc j) = supportPoly (ZMod 2) (L j) :=
        dtsParityCheckMatrix_castSucc (ZMod 2) L 0 j
      rw [hX, href j,
        invert_toLaurent_reflect _ M (natDegree_supportPoly_le_of_subset (L (π j)) M (hL (π j))),
        map_mul]
      ring
    · simp [X, Z]
  have hsum2 :
      (∑ c : Fin (k + 1),
        Polynomial.toLaurent (Z 0 c) * LaurentPolynomial.invert (Polynomial.toLaurent (X 0 c))) =
      LaurentPolynomial.T (M : ℤ) *
        LaurentPolynomial.invert (Polynomial.toLaurent (palindromicPairingPoly L π)) + 1 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    · rw [palindromicPairingPoly_def, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hX : X 0 (Fin.castSucc j) = supportPoly (ZMod 2) (L j) :=
        dtsParityCheckMatrix_castSucc (ZMod 2) L 0 j
      rw [hX, href j,
        toLaurent_reflect _ M (natDegree_supportPoly_le_of_subset (L (π j)) M (hL (π j))),
        map_mul, map_mul]
      ring
    · simp [X, Z]
  rw [polySymplecticInner_apply]
  change (∑ c : Fin (k + 1),
      Polynomial.toLaurent (X 0 c) * LaurentPolynomial.invert (Polynomial.toLaurent (Z 0 c))) +
    (∑ c : Fin (k + 1),
      Polynomial.toLaurent (Z 0 c) * LaurentPolynomial.invert (Polynomial.toLaurent (X 0 c))) = _
  rw [hsum1, hsum2]
  have hone : (1 : (ZMod 2)[T;T⁻¹]) + 1 = 0 := by
    rw [← map_one LaurentPolynomial.C, ← map_add]
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, map_zero]
  calc
    (LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent (palindromicPairingPoly L π) + 1) +
        (LaurentPolynomial.T (M : ℤ) *
          LaurentPolynomial.invert (Polynomial.toLaurent (palindromicPairingPoly L π)) + 1)
      = LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent (palindromicPairingPoly L π) +
          LaurentPolynomial.T (M : ℤ) *
            LaurentPolynomial.invert (Polynomial.toLaurent (palindromicPairingPoly L π)) +
          (1 + 1) := by ring
    _ = LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent (palindromicPairingPoly L π) +
          LaurentPolynomial.T (M : ℤ) *
            LaurentPolynomial.invert (Polynomial.toLaurent (palindromicPairingPoly L π)) := by
      rw [hone, add_zero]

private lemma zmod_two_poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext n
  rw [Polynomial.coeff_add, Polynomial.coeff_zero]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 (p.coeff n)

/-- Necessary and sufficient palindromic condition for symplectic orthogonality of
reflected-permuted systematic parity-check matrices over `ZMod 2` when `∀ i, L i ⊆ Finset.Iic M`.
-/
theorem polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_iff {k : ℕ}
    (L : Fin k → Finset ℕ) (M : ℕ) (π : Equiv.Perm (Fin k))
    (hL : ∀ i, L i ⊆ Finset.Iic M) :
    polySymplecticInner (dtsParityCheckMatrix (ZMod 2) L)
      (dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))) = 0 ↔
      (palindromicPairingPoly L π).reflect (2 * M) = palindromicPairingPoly L π := by
  set X := dtsParityCheckMatrix (ZMod 2) L
  set Z := dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))
  set P := palindromicPairingPoly L π
  have hmat : polySymplecticInner X Z = 0 ↔ polySymplecticInner X Z 0 0 = 0 := by
    rw [← Matrix.ext_iff]
    simp only [Matrix.zero_apply, Fin.forall_fin_one]
  rw [hmat, polySymplecticInner_dtsParityCheckMatrix_reflect L M π hL]
  have hu : IsUnit (LaurentPolynomial.T (M : ℤ) : (ZMod 2)[T;T⁻¹]) :=
    LaurentPolynomial.isUnit_T (M : ℤ)
  rw [← hu.mul_right_eq_zero]
  have hprod :
      LaurentPolynomial.T (M : ℤ) *
        (LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent P +
          LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent P)) =
      Polynomial.toLaurent (P + P.reflect (2 * M)) := by
    have h1 : LaurentPolynomial.T (M : ℤ) *
        (LaurentPolynomial.T (-(M : ℤ)) * Polynomial.toLaurent P) =
        Polynomial.toLaurent P := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, one_mul]
    have h2 : LaurentPolynomial.T (M : ℤ) *
        (LaurentPolynomial.T (M : ℤ) * LaurentPolynomial.invert (Polynomial.toLaurent P)) =
        Polynomial.toLaurent (P.reflect (2 * M)) := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add]
      have h2m : (M : ℤ) + (M : ℤ) = ((2 * M : ℕ) : ℤ) := by omega
      rw [h2m, ← toLaurent_reflect P (2 * M) (natDegree_palindromicPairingPoly_le L M π hL)]
    rw [mul_add, h1, h2, map_add]
  rw [hprod, Polynomial.toLaurent_eq_zero]
  constructor
  · intro h
    calc
      P.reflect (2 * M) = (P + P) + P.reflect (2 * M) := by rw [zmod_two_poly_add_self, zero_add]
      _ = P + (P + P.reflect (2 * M)) := add_assoc P P (P.reflect (2 * M))
      _ = P := by rw [h, add_zero]
  · intro h
    rw [h, zmod_two_poly_add_self]

/-- Sufficiency of an involutive check permutation `π` with palindromic fixed-point supports
`∀ j, π j = j → (L j).image (Polynomial.revAt M) = L j` for symplectic orthogonality over
`ZMod 2`. -/
theorem polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_of_invol {k : ℕ}
    (L : Fin k → Finset ℕ) (M : ℕ) (π : Equiv.Perm (Fin k))
    (hL : ∀ i, L i ⊆ Finset.Iic M) (hπ : Function.Involutive π)
    (hfix : ∀ j, π j = j → (L j).image (Polynomial.revAt M) = L j) :
    polySymplecticInner (dtsParityCheckMatrix (ZMod 2) L)
      (dtsParityCheckMatrix (ZMod 2) (fun j ↦ (L (π j)).image (Polynomial.revAt M))) = 0 := by
  rw [polySymplecticInner_dtsParityCheckMatrix_reflect_eq_zero_iff L M π hL]
  let f : Fin k → (ZMod 2)[X] := fun j ↦ supportPoly (ZMod 2) (L j) * supportPoly (ZMod 2) (L (π j))
  have hf_symm : ∀ j, f (π j) = f j := fun j ↦ by
    dsimp [f]
    rw [hπ j, mul_comm]
  have hsplit : palindromicPairingPoly L π =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ π j = j), f j := by
    rw [palindromicPairingPoly_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k ↦ π j = j)]
    have hne_zero :
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ ¬ π j = j), f j = 0 := by
      refine Finset.sum_involution (fun j _ ↦ π j) ?_ ?_ ?_ ?_
      · intro j _
        rw [hf_symm j, zmod_two_poly_add_self]
      · intro j hj _
        exact (Finset.mem_filter.mp hj).2
      · intro j hj
        have hne : π j ≠ j := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ (π j), ?_⟩
        rw [hπ j]
        exact hne.symm
      · intro j _
        exact hπ j
    rw [hne_zero, add_zero]
  have href_sum : ∀ s : Finset (Fin k),
      (∑ j ∈ s, f j).reflect (2 * M) = ∑ j ∈ s, (f j).reflect (2 * M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, Polynomial.reflect_add, ih]
  rw [hsplit, href_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjfix : π j = j := (Finset.mem_filter.mp hj).2
  have hdeg : (supportPoly (ZMod 2) (L j)).natDegree ≤ M :=
    natDegree_supportPoly_le_of_subset (L j) M (hL j)
  have href : (supportPoly (ZMod 2) (L j)).reflect M = supportPoly (ZMod 2) (L j) := by
    rw [supportPoly_reflect (ZMod 2) (L j) M (fun _ ha ↦ Finset.mem_Iic.mp (hL j ha)),
      hfix j hjfix]
  dsimp [f]
  rw [hjfix, show 2 * M = M + M from two_mul M, Polynomial.reflect_mul _ _ hdeg hdeg, href]

end PalindromicOrthogonality

/-! ### 3. Binary sum-index matrices -/

section SumIndexMatrix

/-- The binary sum-index parity matrix whose `(a, b)` entry counts modulo `2` the pairs
`(x, y) ∈ L a k ×ˢ L b k` with `x + y = s`, summed over `k : Fin n`. -/
@[expose]
def sumIndexMatrix {r n : ℕ} (L : Fin r → Fin n → Finset ℕ) (s : ℕ) :
    Matrix (Fin r) (Fin r) (ZMod 2) :=
  Matrix.of fun a b ↦
    ∑ k : Fin n, (((L a k ×ˢ L b k).filter fun p ↦ p.1 + p.2 = s).card : ZMod 2)

/-- Definitional unfolding of `PaperLib.InformationTheory.sumIndexMatrix`. -/
lemma sumIndexMatrix_def {r n : ℕ} (L : Fin r → Fin n → Finset ℕ) (s : ℕ) :
    sumIndexMatrix L s =
      Matrix.of fun a b ↦
        ∑ k : Fin n, (((L a k ×ˢ L b k).filter fun p ↦ p.1 + p.2 = s).card : ZMod 2) := rfl

@[simp, grind =]
lemma sumIndexMatrix_apply {r n : ℕ} (L : Fin r → Fin n → Finset ℕ) (s : ℕ) (a b : Fin r) :
    sumIndexMatrix L s a b =
      ∑ k : Fin n, (((L a k ×ˢ L b k).filter fun p ↦ p.1 + p.2 = s).card : ZMod 2) := rfl

/-- Symmetry of `sumIndexMatrix L s` in its row and column indices. -/
lemma sumIndexMatrix_symm {r n : ℕ} (L : Fin r → Fin n → Finset ℕ) (s : ℕ) (a b : Fin r) :
    sumIndexMatrix L s a b = sumIndexMatrix L s b a := by
  simp only [sumIndexMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.card_bij' (fun p _ ↦ (p.2, p.1)) (fun q _ ↦ (q.2, q.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, add_comm p.2 p.1 ▸ hp.2⟩
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, add_comm q.2 q.1 ▸ hq.2⟩
  · intro p _
    ext <;> rfl
  · intro q _
    ext <;> rfl

/-- Reversal identity for `sumIndexMatrix` under support reflection `Polynomial.revAt M`:
when `s ≤ 2 * M` and `∀ i k, L i k ⊆ Finset.Iic M`, reflecting all support sets transforms
`sumIndexMatrix · s a b` into `sumIndexMatrix L (2 * M - s) b a`. -/
theorem sumIndexMatrix_reflect_eq {r n : ℕ} (L : Fin r → Fin n → Finset ℕ)
    (M s : ℕ) (a b : Fin r) (hs : s ≤ 2 * M) (hL : ∀ i k, L i k ⊆ Finset.Iic M) :
    sumIndexMatrix (fun i k ↦ (L i k).image (Polynomial.revAt M)) s a b =
      sumIndexMatrix L (2 * M - s) b a := by
  simp only [sumIndexMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.card_bij'
    (fun p _ ↦ (Polynomial.revAt M p.2, Polynomial.revAt M p.1))
    (fun q _ ↦ (Polynomial.revAt M q.2, Polynomial.revAt M q.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hp ⊢
    rcases hp with ⟨⟨⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩, hsum⟩
    have hxM : x ≤ M := Finset.mem_Iic.mp (hL a k hx)
    have hyM : y ≤ M := Finset.mem_Iic.mp (hL b k hy)
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hy_eq, Polynomial.revAt_invol]
      exact hy
    · rw [← hx_eq, Polynomial.revAt_invol]
      exact hx
    · have hp1 : p.1 = M - x := hx_eq.symm.trans (Polynomial.revAt_le hxM)
      have hp2 : p.2 = M - y := hy_eq.symm.trans (Polynomial.revAt_le hyM)
      rw [← hy_eq, ← hx_eq, Polynomial.revAt_invol, Polynomial.revAt_invol]
      omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hq ⊢
    rcases hq with ⟨⟨hq1, hq2⟩, hsum⟩
    have hq1M : q.1 ≤ M := Finset.mem_Iic.mp (hL b k hq1)
    have hq2M : q.2 ≤ M := Finset.mem_Iic.mp (hL a k hq2)
    refine ⟨⟨⟨q.2, hq2, rfl⟩, ⟨q.1, hq1, rfl⟩⟩, ?_⟩
    rw [Polynomial.revAt_le hq2M, Polynomial.revAt_le hq1M]
    omega
  · intro p _
    ext <;> simp
  · intro q _
    ext <;> simp

end SumIndexMatrix

end

end PaperLib.InformationTheory

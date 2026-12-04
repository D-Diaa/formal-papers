module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.RingTheory.FittingIdeal.Basic

import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Matrix
import TauCeti.RingTheory.FittingIdeal.SmithNormalForm

/-!
# Elementary Ideals of Square Matrices and Canonical Normalization over $\mathbb{Z}[T; T^{-1}]$

This module develops the elementary ideals $E_k(M)$ of square matrices over arbitrary commutative
rings and canonical normalization of integral Laurent polynomials in $\mathbb{Z}[T; T^{-1}]$:

1. **Matrix elementary ideals (`PaperLib.Matrix.elementaryIdeal`)**: for $M \in M_n(R)$ and
   $k \in \mathbb{Z}$, $E_k(M) = \bot$ for $k < 0$ and $(n - k) \times (n - k)$ minors of
   $\mathrm{range}(M)$ (`Submodule.minorsIdeal`) for $k \ge 0$, with boundary evaluations, submatrix
   determinant generators, monotonicity, ring-homomorphism functoriality, $GL_n(R)$-equivalence and
   transpose invariance, stabilization/triangular augmentation invariance, principal integer
   generators over $\mathbb{Z}[T; T^{-1}]$, and concrete diagonal benchmarks.
2. **Canonical normalization over $\mathbb{Z}[T; T^{-1}]$
   (`PaperLib.LaurentPolynomial.IsNormalized`, `PaperLib.LaurentPolynomial.canonicalNormalize`)**:
   characterizes normalized Laurent polynomials (nonzero, no negative exponents, nonzero constant
   term, positive leading coefficient) and proves existence and uniqueness of normalized associates.

## Main declarations

- `PaperLib.Matrix.elementaryIdeal`, `PaperLib.Matrix.elementaryIdeal_def`,
  `PaperLib.Matrix.elementaryIdeal_of_neg`, `PaperLib.Matrix.elementaryIdeal_natCast`,
  `PaperLib.Matrix.elementaryIdeal_of_le`, `PaperLib.Matrix.elementaryIdeal_zero_eq_span_det`,
  `PaperLib.Matrix.elementaryIdeal_eq_span_det_submatrix`,
  `PaperLib.Matrix.elementaryIdeal_monotone`, `PaperLib.Matrix.map_elementaryIdeal`,
  `PaperLib.Matrix.elementaryIdeal_units_mul`, `PaperLib.Matrix.elementaryIdeal_mul_units`,
  `PaperLib.Matrix.elementaryIdeal_conj`, `PaperLib.Matrix.elementaryIdeal_transpose`,
  `PaperLib.Matrix.elementaryIdeal_fromBlocks_one`,
  `PaperLib.Matrix.elementaryIdeal_eq_of_lastRow_single`,
  `PaperLib.Matrix.elementaryIdeal_eq_of_lastCol_single`,
  `PaperLib.Matrix.elementaryIdeal_diagonal`, `PaperLib.Matrix.elementaryIdeal_int_eq_span_natCast`,
  `PaperLib.Matrix.elementaryIdeal_map_intCast_laurent_eq_span_natCast`,
  `PaperLib.Matrix.elementaryIdeal_diag_two_three`,
  `PaperLib.Matrix.elementaryIdeal_diag_two_four`
- `PaperLib.LaurentPolynomial.IsNormalized`, `PaperLib.LaurentPolynomial.isNormalized_def`,
  `PaperLib.LaurentPolynomial.isNormalized_iff`, `PaperLib.LaurentPolynomial.canonicalNormalize`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_def`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_zero`,
  `PaperLib.LaurentPolynomial.isNormalized_canonicalNormalize`,
  `PaperLib.LaurentPolynomial.associated_canonicalNormalize`,
  `PaperLib.LaurentPolynomial.ideal_span_canonicalNormalize`,
  `PaperLib.LaurentPolynomial.eq_of_isNormalized_of_associated`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_eq_of_associated`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_eq_self_of_isNormalized`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_natCast`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_intCast`,
  `PaperLib.LaurentPolynomial.canonicalNormalize_T_neg_two_sub_one_sub_T_one`
-/

public section

noncomputable section

open scoped LaurentPolynomial

/-! ### Elementary ideals of square matrices -/

section

open LinearMap Matrix Module

namespace PaperLib.Matrix

section ElementaryIdeal

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The $k$-th elementary ideal $E_k(M)$ of a square matrix $M \in M_n(R)$: $\bot$ for $k < 0$,
and the ideal of $(n - k) \times (n - k)$ minors of the column space of $M$ for $k \ge 0$. -/
def elementaryIdeal (M : Matrix (Fin n) (Fin n) R) (k : ℤ) : Ideal R :=
  if k < 0 then ⊥ else (LinearMap.range M.mulVecLin).minorsIdeal (n - k.toNat)

/-- Definitional unfolding of `PaperLib.Matrix.elementaryIdeal`. -/
theorem elementaryIdeal_def (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal M k =
      if k < 0 then ⊥ else (LinearMap.range M.mulVecLin).minorsIdeal (n - k.toNat) :=
  (rfl)

/-- Every negative-index elementary ideal of a square matrix vanishes. -/
@[simp, grind =]
theorem elementaryIdeal_of_neg (M : Matrix (Fin n) (Fin n) R) {k : ℤ} (hk : k < 0) :
    elementaryIdeal M k = ⊥ :=
  ite_eq_left hk

/-- At a nonnegative integer $k : \mathbb{N}$, $E_k(M)$ is the ideal of $(n - k) \times (n - k)$
minors of the column space of $M$. -/
theorem elementaryIdeal_natCast (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    elementaryIdeal M k = (LinearMap.range M.mulVecLin).minorsIdeal (n - k) := by
  rw [elementaryIdeal_def, ite_eq_right (not_lt.2 (Int.natCast_nonneg k)), Int.toNat_natCast]

/-- Every elementary ideal $E_k(M)$ with $k \ge n$ is the unit ideal $\top$. -/
@[simp, grind =]
theorem elementaryIdeal_of_le (M : Matrix (Fin n) (Fin n) R) {k : ℤ} (hk : (n : ℤ) ≤ k) :
    elementaryIdeal M k = ⊤ := by
  have hk0 : ¬ k < 0 := not_lt.2 ((Int.natCast_nonneg n).trans hk)
  have hsub : n - k.toNat = 0 := by omega
  rw [elementaryIdeal_def, ite_eq_right hk0, hsub, Submodule.minorsIdeal_zero]

/-- The zeroth elementary ideal $E_0(M)$ of a square matrix is generated by its determinant. -/
theorem elementaryIdeal_zero_eq_span_det (M : Matrix (Fin n) (Fin n) R) :
    elementaryIdeal M 0 = Ideal.span {M.det} := by
  nontriviality R
  have hdet := (Matrix.toLin' M).minorsIdeal_range_finrank_eq_span_det
  rw [LinearMap.det_toLin', Module.finrank_fin_fun, Matrix.toLin'_apply'] at hdet
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, elementaryIdeal_natCast, Nat.sub_zero]
  exact hdet

/-- For $m : \mathbb{N}$, the elementary ideal $E_m(M)$ is generated by all
$(n - m) \times (n - m)$ submatrix determinants of $M$. -/
theorem elementaryIdeal_eq_span_det_submatrix (M : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    elementaryIdeal M m = Ideal.span
      (Set.range fun rc : (Fin (n - m) → Fin n) × (Fin (n - m) → Fin n) ↦
        (M.submatrix rc.1 rc.2).det) := by
  rw [elementaryIdeal_natCast, Matrix.minorsIdeal_range_eq_span_det_submatrix]

/-- For $p \le n$, the elementary ideal $E_{n - p}(M)$ is generated by all $p \times p$ submatrix
determinants of $M$. -/
theorem elementaryIdeal_sub_natCast_eq_span_det_submatrix (M : Matrix (Fin n) (Fin n) R) {p : ℕ}
    (hp : p ≤ n) :
    elementaryIdeal M ((n : ℤ) - p) = Ideal.span
      (Set.range fun rc : (Fin p → Fin n) × (Fin p → Fin n) ↦
        (M.submatrix rc.1 rc.2).det) := by
  have hsub : ((n - p : ℕ) : ℤ) = (n : ℤ) - p := Int.ofNat_sub hp
  rw [← hsub, elementaryIdeal_eq_span_det_submatrix, show n - (n - p) = p by omega]

/-- The elementary ideals of a square matrix form an ascending chain
$\cdots \le E_0(M) \le E_1(M) \le \cdots$. -/
theorem elementaryIdeal_monotone (M : Matrix (Fin n) (Fin n) R) :
    Monotone (elementaryIdeal M) := by
  intro a b hab
  by_cases ha : a < 0
  · rw [elementaryIdeal_of_neg M ha]
    exact bot_le
  · have ha0 : 0 ≤ a := not_lt.1 ha
    have hb0 : 0 ≤ b := ha0.trans hab
    have hb : ¬ b < 0 := not_lt.2 hb0
    rw [elementaryIdeal_def, ite_eq_right ha, elementaryIdeal_def, ite_eq_right hb]
    exact (LinearMap.range M.mulVecLin).minorsIdeal_antitone (by omega)

/-- Elementary ideals commute with ring homomorphisms applied entrywise to the matrix. -/
theorem map_elementaryIdeal {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal (M.map f) k = Ideal.map f (elementaryIdeal M k) := by
  by_cases hk : k < 0
  · simp [hk]
  · lift k to ℕ using not_lt.1 hk
    rw [elementaryIdeal_eq_span_det_submatrix, elementaryIdeal_eq_span_det_submatrix,
      Ideal.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨r, c, rfl⟩
      exact ⟨(M.submatrix r c).det, ⟨r, c, rfl⟩,
        by rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]⟩
    · rintro ⟨_, ⟨r, c, rfl⟩, rfl⟩
      exact ⟨r, c, by rw [RingHom.map_det, RingHom.mapMatrix_apply, submatrix_map]⟩

/-- Left multiplication by an invertible matrix preserves every elementary ideal. -/
theorem elementaryIdeal_units_mul (P : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal ((P : Matrix (Fin n) (Fin n) R) * M) k = elementaryIdeal M k := by
  by_cases hk : k < 0
  · simp [hk]
  · lift k to ℕ using not_lt.1 hk
    rw [elementaryIdeal_natCast, elementaryIdeal_natCast,
      Matrix.mulVecLin_mul (P : Matrix (Fin n) (Fin n) R) M, LinearMap.range_comp]
    exact Submodule.minorsIdeal_map_equiv (Matrix.GeneralLinearGroup.toLin P).toLinearEquiv
      (LinearMap.range M.mulVecLin) (n - k)

/-- Right multiplication by an invertible matrix preserves every elementary ideal. -/
theorem elementaryIdeal_mul_units (M : Matrix (Fin n) (Fin n) R) (Q : GL (Fin n) R) (k : ℤ) :
    elementaryIdeal (M * (Q : Matrix (Fin n) (Fin n) R)) k = elementaryIdeal M k := by
  by_cases hk : k < 0
  · simp [hk]
  · lift k to ℕ using not_lt.1 hk
    have hQ : LinearMap.range (Q : Matrix (Fin n) (Fin n) R).mulVecLin = ⊤ := by
      rw [← GeneralLinearGroup.coe_toLin Q]
      exact LinearMap.range_eq_top.2 (Matrix.GeneralLinearGroup.toLin Q).toLinearEquiv.surjective
    rw [elementaryIdeal_natCast, elementaryIdeal_natCast,
      Matrix.mulVecLin_mul M (Q : Matrix (Fin n) (Fin n) R),
      LinearMap.range_comp_of_range_eq_top _ hQ]

/-- Conjugation by an invertible matrix preserves every elementary ideal. -/
theorem elementaryIdeal_conj (P : GL (Fin n) R) (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal ((P : Matrix (Fin n) (Fin n) R) * M *
      ((P⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) k =
      elementaryIdeal M k := by
  rw [elementaryIdeal_mul_units, elementaryIdeal_units_mul]

/-- Transposition preserves every elementary ideal of a square matrix. -/
@[simp, grind =]
theorem elementaryIdeal_transpose (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal Mᵀ k = elementaryIdeal M k := by
  by_cases hk : k < 0
  · simp [hk]
  · lift k to ℕ using not_lt.1 hk
    rw [elementaryIdeal_eq_span_det_submatrix, elementaryIdeal_eq_span_det_submatrix]
    congr 1
    ext x
    simp only [Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨r, c, rfl⟩
      exact ⟨c, r, by rw [← det_transpose, transpose_submatrix]⟩
    · rintro ⟨r, c, rfl⟩
      exact ⟨c, r, by rw [← det_transpose, transpose_submatrix, transpose_transpose]⟩

/-- Stabilizing a square matrix by bordering with $1$ in the bottom-right corner preserves every
elementary ideal. -/
theorem elementaryIdeal_fromBlocks_one (M : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    elementaryIdeal ((fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) k = elementaryIdeal M k := by
  by_cases hk : k < 0
  · simp [hk]
  · lift k to ℕ using not_lt.1 hk
    rcases le_or_gt (n + 1) k with hnk | hkn
    · rw [elementaryIdeal_of_le _ (by exact_mod_cast hnk),
        elementaryIdeal_of_le _ (by omega)]
    · nontriviality R
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
        (fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm
      let e : ((Fin n → R) × (Fin 1 → R)) ≃ₗ[R] (Fin (n + 1) → R) :=
        { toFun := fun vw i ↦ Sum.elim vw.1 vw.2 (finSumFinEquiv.symm i)
          invFun := fun x ↦ (fun i ↦ x (finSumFinEquiv (Sum.inl i)),
            fun j ↦ x (finSumFinEquiv (Sum.inr j)))
          left_inv := fun ⟨_, _⟩ ↦ by ext i <;> simp
          right_inv := fun _ ↦ by
            ext i; obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i <;> simp
          map_add' := fun _ _ ↦ by
            ext i; rcases h : finSumFinEquiv.symm i with a | b <;> simp [h]
          map_smul' := fun _ _ ↦ by
            ext i; rcases h : finSumFinEquiv.symm i with a | b <;> simp [h] }
      have hmul (x : Fin n → R) (y : Fin 1 → R) : B *ᵥ e (x, y) = e (M *ᵥ x, y) := by
        ext i
        rw [Matrix.mulVec, dotProduct,
          ← Fintype.sum_equiv finSumFinEquiv
            (fun j ↦ B i (finSumFinEquiv j) * e (x, y) (finSumFinEquiv j))
            (fun j ↦ B i j * e (x, y) j) fun _ ↦ rfl]
        rw [Fintype.sum_sum_type]
        simp only [B, e, submatrix_apply, Equiv.symm_apply_apply]
        rcases hsi : finSumFinEquiv.symm i with i' | i'
        · simp [hsi, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.mulVec, dotProduct]
        · simp [hsi, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.one_apply, Fin.eq_zero i']
      have hrange : LinearMap.range B.mulVecLin =
          ((LinearMap.range M.mulVecLin).prod (⊤ : Submodule R (Fin 1 → R))).map
            (e : ((Fin n → R) × (Fin 1 → R)) →ₗ[R] (Fin (n + 1) → R)) := by
        ext z
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_map,
          Submodule.mem_prod, Submodule.mem_top, and_true, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨(M *ᵥ (e.symm v).1, (e.symm v).2), ⟨(e.symm v).1, rfl⟩,
            by simpa only [e.apply_symm_apply v] using (hmul (e.symm v).1 (e.symm v).2).symm⟩
        · rintro ⟨⟨_, y⟩, ⟨x, rfl⟩, rfl⟩
          exact ⟨e (x, y), hmul x y⟩
      have hsize : n + 1 - k = (n - k) + Module.finrank R (Fin 1 → R) := by
        rw [Module.finrank_fin_fun]; omega
      change elementaryIdeal B k = elementaryIdeal M k
      rw [elementaryIdeal_natCast, elementaryIdeal_natCast, hrange,
        Submodule.minorsIdeal_map_equiv, hsize, Submodule.minorsIdeal_prod_top]

/-- Augmentation invariance along a last row with a single unit pivot: if $A \in M_{n+1}(R)$ has
upper-left block $M$, vanishing entries in the first $n$ columns of the last row, and a unit in
the bottom-right corner, then $E_k(A) = E_k(M)$ for all $k \in \mathbb{Z}$. -/
theorem elementaryIdeal_eq_of_lastRow_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (M : Matrix (Fin n) (Fin n) R)
    (hsub : ∀ i j : Fin n, A i.castSucc j.castSucc = M i j)
    (hlast : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0)
    (hu : IsUnit (A (Fin.last n) (Fin.last n))) (k : ℤ) :
    elementaryIdeal A k = elementaryIdeal M k := by
  let u : Rˣ := hu.unit
  have huinv' : ((u⁻¹ : Rˣ) : R) * A (Fin.last n) (Fin.last n) = 1 := by
    rw [← hu.unit_spec]; exact u.inv_mul
  let X : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ ↦ -A i.castSucc (Fin.last n) * (u⁻¹ : Rˣ)
  let Y : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ ↦ A i.castSucc (Fin.last n)
  let Uinv : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ (u⁻¹ : Rˣ)
  let U : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ ↦ (u : Rˣ)
  have hXY₁ : Y + X * U = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.sum_univ_one, X, Y, U, Matrix.of_apply]
    rw [mul_assoc, u.inv_mul, mul_one, add_neg_cancel]
  have hXY₂ : X + Y * Uinv = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
      Fin.sum_univ_one, X, Y, Uinv, Matrix.of_apply]
    ring
  have hU₁ : Uinv * U = 1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j, Uinv, U, u.inv_mul]
  have hU₂ : U * Uinv = 1 := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j, Uinv, U, u.mul_inv]
  let P₀ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R := fromBlocks 1 X 0 Uinv
  let Q₀ : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) R := fromBlocks 1 Y 0 U
  have hPQ : P₀ * Q₀ = 1 := by dsimp only [P₀, Q₀]; rw [fromBlocks_multiply]; simp [hXY₁, hU₁]
  have hQP : Q₀ * P₀ = 1 := by dsimp only [P₀, Q₀]; rw [fromBlocks_multiply]; simp [hXY₂, hU₂]
  let P : GL (Fin (n + 1)) R :=
    { val := P₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      inv := Q₀.submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      val_inv := by rw [submatrix_mul_equiv, hPQ, submatrix_one_equiv]
      inv_val := by rw [submatrix_mul_equiv, hQP, submatrix_one_equiv] }
  have hPA : (P : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * A =
      (fromBlocks M 0 0 (1 : Matrix (Fin 1) (Fin 1) R)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext r s
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    induction r using Fin.lastCases with
    | last =>
      induction s using Fin.lastCases with
      | last => simp [P, P₀, Uinv, huinv']
      | cast j => simp [P, P₀, hlast j]
    | cast i =>
      induction s using Fin.lastCases with
      | last =>
        simp only [P, P₀, submatrix_apply, finSumFinEquiv_symm_apply_castSucc,
          finSumFinEquiv_symm_last, fromBlocks_apply₁₁, fromBlocks_apply₁₂, X, Matrix.of_apply,
          Matrix.zero_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [mul_assoc, huinv', mul_one, add_neg_cancel]
      | cast j =>
        simp [P, P₀, hlast j, Matrix.one_apply, hsub]
  rw [← elementaryIdeal_units_mul P A k, hPA, elementaryIdeal_fromBlocks_one]

/-- Augmentation invariance along a last column with a single unit pivot: if $A \in M_{n+1}(R)$
has upper-left block $M$, vanishing entries in the first $n$ rows of the last column, and a unit
in the bottom-right corner, then $E_k(A) = E_k(M)$ for all $k \in \mathbb{Z}$. -/
theorem elementaryIdeal_eq_of_lastCol_single (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (M : Matrix (Fin n) (Fin n) R)
    (hsub : ∀ i j : Fin n, A i.castSucc j.castSucc = M i j)
    (hlast : ∀ i : Fin n, A i.castSucc (Fin.last n) = 0)
    (hu : IsUnit (A (Fin.last n) (Fin.last n))) (k : ℤ) :
    elementaryIdeal A k = elementaryIdeal M k := by
  rw [← elementaryIdeal_transpose A k, ← elementaryIdeal_transpose M k]
  exact elementaryIdeal_eq_of_lastRow_single Aᵀ Mᵀ
    (fun i j ↦ hsub j i) (fun j ↦ hlast j) hu k

/-- The elementary ideal $E_m(\mathrm{diag}(d))$ of a diagonal matrix for $m \in \mathbb{N}$ is
generated by all products of $(n - m)$ distinct diagonal entries. -/
theorem elementaryIdeal_diagonal (d : Fin n → R) (m : ℕ) :
    elementaryIdeal (diagonal d) m =
      Ideal.span (Set.range fun e : Fin (n - m) ↪ Fin n ↦ ∏ i, d (e i)) := by
  nontriviality R
  rw [elementaryIdeal_natCast]
  have hrange : LinearMap.range (diagonal d).mulVecLin =
      Submodule.span R (Set.range fun i ↦ d i • Pi.basisFun R (Fin n) i) := by
    rw [(diagonal d).range_mulVecLin]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩ <;> ext j <;>
      by_cases hij : i = j <;> simp [Matrix.col_apply, Pi.basisFun_apply, hij, eq_comm]
  rw [hrange, (Pi.basisFun R (Fin n)).minorsIdeal_span_smul]

end ElementaryIdeal

section IntPrincipal

/-- Every elementary ideal of an integer square matrix is principal, generated by a nonnegative
integer. -/
theorem elementaryIdeal_int_eq_span_natCast {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) :
    ∃ d : ℕ, elementaryIdeal M k = Ideal.span {(d : ℤ)} := by
  let I := elementaryIdeal M k
  let g : ℤ := Submodule.IsPrincipal.generator I
  refine ⟨g.natAbs, ?_⟩
  change I = Ideal.span {(g.natAbs : ℤ)}
  rw [Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs g).symm,
    Ideal.span_singleton_generator]

/-- For every integer matrix $M \in M_n(\mathbb{Z})$ and $k \in \mathbb{Z}$, the $k$-th
elementary ideal of $M$ viewed over $\mathbb{Z}[T; T^{-1}]$ is principal, generated by a
nonnegative integer cast into $\mathbb{Z}[T; T^{-1}]$. -/
theorem elementaryIdeal_map_intCast_laurent_eq_span_natCast {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) (k : ℤ) :
    ∃ d : ℕ, elementaryIdeal (M.map (Int.castRingHom ℤ[T;T⁻¹])) k =
      Ideal.span {(d : ℤ[T;T⁻¹])} := by
  obtain ⟨d, hd⟩ := elementaryIdeal_int_eq_span_natCast M k
  refine ⟨d, ?_⟩
  rw [map_elementaryIdeal, hd, Ideal.map_span, Set.image_singleton]
  simp

/-- Positive non-vacuity benchmark on $\mathbb{Z}$: for $\mathrm{diag}(2, 3)$, $E_0 = (6)$ and
$E_1 = \top$. -/
theorem elementaryIdeal_diag_two_three :
    elementaryIdeal (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℤ) 0 = Ideal.span {(6 : ℤ)} ∧
      elementaryIdeal (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℤ) 1 = ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [elementaryIdeal_zero_eq_span_det, det_diagonal, Fin.prod_univ_two]; norm_num
  · rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_singleton_le_iff_mem]
    have hmem (i : Fin 2) : (![2, 3] : Fin 2 → ℤ) i ∈
        elementaryIdeal (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
      have h := (diagonal ![2, 3] : Matrix (Fin 2) (Fin 2) ℤ).det_submatrix_mem_minorsIdeal_range
        (fun _ : Fin 1 ↦ i) (fun _ : Fin 1 ↦ i)
      rw [det_fin_one, submatrix_apply, diagonal_apply_eq] at h
      rwa [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, elementaryIdeal_natCast]
    rw [show (1 : ℤ) = (![2, 3] : Fin 2 → ℤ) 1 - (![2, 3] : Fin 2 → ℤ) 0 by decide]
    exact Ideal.sub_mem _ (hmem 1) (hmem 0)

/-- Proper-ideal benchmark on $\mathbb{Z}$: for $\mathrm{diag}(2, 4)$, $E_1 = (2) \ne \top$. -/
theorem elementaryIdeal_diag_two_four :
    elementaryIdeal (diagonal ![2, 4] : Matrix (Fin 2) (Fin 2) ℤ) 1 = Ideal.span {(2 : ℤ)} ∧
      elementaryIdeal (diagonal ![2, 4] : Matrix (Fin 2) (Fin 2) ℤ) 1 ≠ ⊤ := by
  have heq : elementaryIdeal (diagonal ![2, 4] : Matrix (Fin 2) (Fin 2) ℤ) 1 =
      Ideal.span {(2 : ℤ)} := by
    change elementaryIdeal (diagonal ![2, 4] : Matrix (Fin 2) (Fin 2) ℤ) ((1 : ℕ) : ℤ) = _
    rw [elementaryIdeal_diagonal]
    refine le_antisymm (Ideal.span_le.2 ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · rintro _ ⟨e, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, Fin.prod_univ_one]
      cases h : e 0 using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.eq_zero j]
    · exact Ideal.subset_span
        ⟨⟨fun _ ↦ 0, fun _ _ _ ↦ Fin.ext (by omega)⟩, by simp; rfl⟩
  refine ⟨heq, fun htop ↦ ?_⟩
  rw [heq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop; omega

end IntPrincipal

end PaperLib.Matrix

end

/-! ### Canonical normalization of integral Laurent polynomials -/

section

open LaurentPolynomial Polynomial

namespace PaperLib.LaurentPolynomial

section CanonicalNormalize

/-- An integral Laurent polynomial $p \in \mathbb{Z}[T; T^{-1}]$ is canonically normalized when it
is nonzero, has no negative-exponent terms, has nonzero constant term, and has positive leading
coefficient in $\mathbb{Z}[X]$. -/
def IsNormalized (p : ℤ[T;T⁻¹]) : Prop :=
  p ≠ 0 ∧ (∀ k : ℤ, k < 0 → p.coeff k = 0) ∧ p.coeff 0 ≠ 0 ∧ 0 < (trunc p).leadingCoeff

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.IsNormalized`. -/
theorem isNormalized_def (p : ℤ[T;T⁻¹]) :
    IsNormalized p = (p ≠ 0 ∧ (∀ k : ℤ, k < 0 → p.coeff k = 0) ∧
      p.coeff 0 ≠ 0 ∧ 0 < (trunc p).leadingCoeff) := (rfl)

/-- Characterization of `PaperLib.LaurentPolynomial.IsNormalized`. -/
@[grind =]
theorem isNormalized_iff (p : ℤ[T;T⁻¹]) :
    IsNormalized p ↔ p ≠ 0 ∧ (∀ k : ℤ, k < 0 → p.coeff k = 0) ∧
      p.coeff 0 ≠ 0 ∧ 0 < (trunc p).leadingCoeff := Iff.rfl

/-- A normalized Laurent polynomial is nonzero. -/
theorem IsNormalized.ne_zero {p : ℤ[T;T⁻¹]} (hp : IsNormalized p) : p ≠ 0 := hp.1

/-- Every negative-degree coefficient of a normalized Laurent polynomial vanishes. -/
theorem IsNormalized.coeff_of_neg {p : ℤ[T;T⁻¹]} (hp : IsNormalized p) {k : ℤ} (hk : k < 0) :
    p.coeff k = 0 := hp.2.1 k hk

/-- A normalized Laurent polynomial has nonzero constant term. -/
theorem IsNormalized.coeff_zero_ne_zero {p : ℤ[T;T⁻¹]} (hp : IsNormalized p) :
    p.coeff 0 ≠ 0 := hp.2.2.1

/-- A normalized Laurent polynomial has positive leading coefficient after truncation. -/
theorem IsNormalized.leadingCoeff_trunc_pos {p : ℤ[T;T⁻¹]} (hp : IsNormalized p) :
    0 < (trunc p).leadingCoeff := hp.2.2.2

/-- Zero is not canonically normalized. -/
@[simp]
theorem not_isNormalized_zero : ¬ IsNormalized 0 := fun h ↦ h.ne_zero rfl

/-- Canonical normalization of an integral Laurent polynomial $p \in \mathbb{Z}[T; T^{-1}]$: returns
$0$ if $p = 0$, otherwise shifts $p$ by $T^{-m}$ (where $m$ is the minimum exponent in the support
of $p$) so the constant term is nonzero and all negative-degree terms vanish, and multiplies by $-1$
if the top-degree coefficient is negative. -/
noncomputable def canonicalNormalize (p : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  if h : p = 0 then 0
  else
    let m : ℤ := p.coeff.support.min'
      (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 h))
    let q : ℤ[T;T⁻¹] := p * T (-m)
    if 0 < (trunc q).leadingCoeff then q else -q

/-- Definitional unfolding of `PaperLib.LaurentPolynomial.canonicalNormalize`. -/
theorem canonicalNormalize_def (p : ℤ[T;T⁻¹]) :
    canonicalNormalize p =
      if h : p = 0 then 0
      else
        let m : ℤ := p.coeff.support.min'
          (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 h))
        let q : ℤ[T;T⁻¹] := p * T (-m)
        if 0 < (trunc q).leadingCoeff then q else -q :=
  (rfl)

/-- Canonical normalization sends zero to zero. -/
@[simp, grind =]
theorem canonicalNormalize_zero : canonicalNormalize 0 = 0 :=
  dite_eq_left rfl

private lemma toLaurent_trunc_eq_of_forall_neg {q : ℤ[T;T⁻¹]}
    (hq : ∀ k : ℤ, k < 0 → q.coeff k = 0) : (trunc q).toLaurent = q := by
  obtain ⟨f, rfl⟩ := TauCeti.exists_toLaurent_eq_iff.2 hq
  rw [Polynomial.trunc_toLaurent]

/-- The canonical normalization of any nonzero $p \in \mathbb{Z}[T; T^{-1}]$ is normalized. -/
theorem isNormalized_canonicalNormalize {p : ℤ[T;T⁻¹]} (hp : p ≠ 0) :
    IsNormalized (canonicalNormalize p) := by
  rw [canonicalNormalize_def, dite_eq_right hp]
  set m : ℤ := p.coeff.support.min'
    (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 hp))
  set q : ℤ[T;T⁻¹] := p * T (-m)
  have hm_mem : m ∈ p.coeff.support := Finset.min'_mem _ _
  have hq_neg : ∀ k : ℤ, k < 0 → q.coeff k = 0 := by
    intro k hk
    rw [show q = T (-m) * p from mul_comm _ _, coeff_T_mul, sub_neg_eq_add]
    by_contra hne
    exact absurd (Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hne))
      (by change ¬ m ≤ k + m; omega)
  have hq_zero : q.coeff 0 ≠ 0 := by
    rw [show q = T (-m) * p from mul_comm _ _, coeff_T_mul, sub_neg_eq_add, zero_add]
    exact Finsupp.mem_support_iff.1 hm_mem
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_zero (by simp [h0])
  have htrunc_ne : trunc q ≠ 0 :=
    fun h0 ↦ hq_ne (by rw [← toLaurent_trunc_eq_of_forall_neg hq_neg, h0, map_zero])
  have hlead_ne : (trunc q).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 htrunc_ne
  change IsNormalized (if 0 < (trunc q).leadingCoeff then q else -q)
  split_ifs with hpos
  · exact ⟨hq_ne, hq_neg, hq_zero, hpos⟩
  · refine ⟨neg_ne_zero.2 hq_ne, fun k hk ↦ by simp [hq_neg k hk], by simp [hq_zero], ?_⟩
    rw [map_neg, Polynomial.leadingCoeff_neg]
    have hneg : (trunc q).leadingCoeff < 0 := lt_of_le_of_ne (not_lt.1 hpos) hlead_ne
    omega

/-- Every integral Laurent polynomial is associated to its canonical normalization. -/
theorem associated_canonicalNormalize (p : ℤ[T;T⁻¹]) : Associated (canonicalNormalize p) p := by
  by_cases hp : p = 0
  · subst hp; simp
  · rw [canonicalNormalize_def, dite_eq_right hp]
    set m : ℤ := p.coeff.support.min'
      (Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_inj.ne.2 hp))
    set q : ℤ[T;T⁻¹] := p * T (-m)
    change Associated (if 0 < (trunc q).leadingCoeff then q else -q) p
    split_ifs
    · refine ⟨(isUnit_T (R := ℤ) m).unit, ?_⟩
      change p * T (-m) * T m = p; rw [mul_T_assoc, neg_add_cancel, T_zero, mul_one]
    · refine ⟨(isUnit_T (R := ℤ) m).neg.unit, ?_⟩
      change -(p * T (-m)) * (-(T m)) = p
      rw [neg_mul_neg, mul_T_assoc, neg_add_cancel, T_zero, mul_one]

/-- The canonical normalization of $p$ generates the same principal ideal as $p$. -/
@[simp]
theorem ideal_span_canonicalNormalize (p : ℤ[T;T⁻¹]) :
    Ideal.span {canonicalNormalize p} = Ideal.span {p} :=
  Ideal.span_singleton_eq_span_singleton.2 (associated_canonicalNormalize p)

/-- Two associated normalized Laurent polynomials in $\mathbb{Z}[T; T^{-1}]$ are equal. -/
theorem eq_of_isNormalized_of_associated {p q : ℤ[T;T⁻¹]} (hp : IsNormalized p)
    (hq : IsNormalized q) (h : Associated p q) : p = q := by
  obtain ⟨u, rfl⟩ := h
  have hdeg0 : ∀ (n s : ℤ),
      p * (u : ℤ[T;T⁻¹]) = LaurentPolynomial.C s * (T n * p) → s ≠ 0 → n = 0 := by
    intro n s hpu hs
    have hq_coeff0 : p.coeff (-n) ≠ 0 := by
      have hc := hq.coeff_zero_ne_zero
      rw [hpu, LaurentPolynomial.coeff_C_mul, coeff_T_mul, zero_sub] at hc
      exact right_ne_zero_of_mul hc
    have hq_coeffn : (p * (u : ℤ[T;T⁻¹])).coeff n ≠ 0 := by
      rw [hpu, LaurentPolynomial.coeff_C_mul, coeff_T_mul, sub_self]
      exact mul_ne_zero hs hp.coeff_zero_ne_zero
    exact le_antisymm
      (by by_contra hgt; exact hq_coeff0 (hp.coeff_of_neg (by omega)))
      (by by_contra hlt; exact hq_coeffn (hq.coeff_of_neg (by omega)))
  obtain ⟨n, hu | hu⟩ := isUnit_iff_exists_eq_T_or_neg_T.1 u.isUnit
  · have hn0 : n = 0 := hdeg0 n 1 (by rw [hu, map_one, one_mul, mul_comm]) one_ne_zero
    rw [hu, hn0, T_zero, mul_one]
  · have hn0 : n = 0 := hdeg0 n (-1)
      (by rw [hu, map_neg, map_one, neg_mul, one_mul, mul_neg, mul_comm]) (by norm_num)
    have hneg : p * (u : ℤ[T;T⁻¹]) = -p := by rw [hu, hn0, T_zero, mul_neg_one]
    have hlead : (trunc (p * (u : ℤ[T;T⁻¹]))).leadingCoeff = -(trunc p).leadingCoeff := by
      rw [hneg, map_neg, Polynomial.leadingCoeff_neg]
    have h1 := hp.leadingCoeff_trunc_pos
    have h2 := hq.leadingCoeff_trunc_pos
    omega

/-- Associated Laurent polynomials have identical canonical normalizations. -/
theorem canonicalNormalize_eq_of_associated {p q : ℤ[T;T⁻¹]} (h : Associated p q) :
    canonicalNormalize p = canonicalNormalize q := by
  by_cases hp : p = 0
  · subst hp; obtain ⟨u, rfl⟩ := h; simp
  · have hq : q ≠ 0 := fun hq0 ↦ hp (by
      obtain ⟨u, hu⟩ := h; rw [hq0] at hu; exact (Units.mul_left_eq_zero u).1 hu)
    exact eq_of_isNormalized_of_associated (isNormalized_canonicalNormalize hp)
      (isNormalized_canonicalNormalize hq)
      ((associated_canonicalNormalize p).trans (h.trans (associated_canonicalNormalize q).symm))

/-- A normalized Laurent polynomial is fixed by `PaperLib.LaurentPolynomial.canonicalNormalize`. -/
theorem canonicalNormalize_eq_self_of_isNormalized {p : ℤ[T;T⁻¹]} (hp : IsNormalized p) :
    canonicalNormalize p = p :=
  eq_of_isNormalized_of_associated (isNormalized_canonicalNormalize hp.ne_zero) hp
    (associated_canonicalNormalize p)

/-- Canonical normalization is idempotent. -/
@[simp, grind =]
theorem canonicalNormalize_canonicalNormalize (p : ℤ[T;T⁻¹]) :
    canonicalNormalize (canonicalNormalize p) = canonicalNormalize p := by
  by_cases hp : p = 0
  · subst hp; simp
  · exact canonicalNormalize_eq_self_of_isNormalized (isNormalized_canonicalNormalize hp)

/-- Canonical normalization vanishes if and only if the input is zero. -/
@[simp, grind =]
theorem canonicalNormalize_eq_zero_iff (p : ℤ[T;T⁻¹]) : canonicalNormalize p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by by_contra hp; exact (isNormalized_canonicalNormalize hp).ne_zero h,
    fun h ↦ by simp [h]⟩

/-- Every positive natural number cast into $\mathbb{Z}[T; T^{-1}]$ is canonically normalized. -/
theorem isNormalized_natCast {c : ℕ} (hc : 0 < c) : IsNormalized (c : ℤ[T;T⁻¹]) := by
  have hC : (c : ℤ[T;T⁻¹]) = (Polynomial.C (c : ℤ)).toLaurent := by simp
  rw [hC]
  refine ⟨Polynomial.toLaurent_ne_zero.2 (Polynomial.C_ne_zero.2 (by omega)),
    TauCeti.exists_toLaurent_eq_iff.1 ⟨Polynomial.C (c : ℤ), rfl⟩,
    by simp; omega, ?_⟩
  rw [Polynomial.trunc_toLaurent, Polynomial.leadingCoeff_C]; omega

/-- Canonical normalization fixes positive natural numbers cast into $\mathbb{Z}[T; T^{-1}]$. -/
theorem canonicalNormalize_natCast {c : ℕ} (hc : 0 < c) :
    canonicalNormalize (c : ℤ[T;T⁻¹]) = c :=
  canonicalNormalize_eq_self_of_isNormalized (isNormalized_natCast hc)

/-- Canonical normalization maps any nonzero integer cast into $\mathbb{Z}[T; T^{-1}]$ to its
nonnegative absolute value. -/
theorem canonicalNormalize_intCast {c : ℤ} (hc : c ≠ 0) :
    canonicalNormalize (c : ℤ[T;T⁻¹]) = (c.natAbs : ℤ[T;T⁻¹]) := by
  have hassoc : Associated (c : ℤ[T;T⁻¹]) ((c.natAbs : ℕ) : ℤ[T;T⁻¹]) := by
    simpa [Int.cast_natCast] using (Int.associated_natAbs c).map (Int.castRingHom ℤ[T;T⁻¹])
  rw [canonicalNormalize_eq_of_associated hassoc, canonicalNormalize_natCast (Int.natAbs_pos.2 hc)]

/-- Negative witnesses for `IsNormalized`: $T$ fails nonzero constant term, and $-1$ fails
positive leading coefficient. -/
private theorem not_isNormalized_witnesses :
    ¬ IsNormalized (T 1 : ℤ[T;T⁻¹]) ∧ ¬ IsNormalized (-1 : ℤ[T;T⁻¹]) := by
  refine ⟨fun h ↦ h.coeff_zero_ne_zero (by simp), fun h ↦ ?_⟩
  have hlead := h.leadingCoeff_trunc_pos
  have h1 : (-1 : ℤ[T;T⁻¹]) = (Polynomial.C (-1 : ℤ)).toLaurent := by simp
  rw [h1, Polynomial.trunc_toLaurent, Polynomial.leadingCoeff_C] at hlead
  omega

/-- Exact normalization example: $T^{-2} - 1 - T$ normalizes to $T^3 + T^2 - 1$. -/
theorem canonicalNormalize_T_neg_two_sub_one_sub_T_one :
    canonicalNormalize (T (-2) - 1 - T 1 : ℤ[T;T⁻¹]) = T 3 + T 2 - 1 := by
  let q : ℤ[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 - 1
  have heq : (T 3 + T 2 - 1 : ℤ[T;T⁻¹]) = q.toLaurent := by simp [q]
  have hnorm : IsNormalized (T 3 + T 2 - 1 : ℤ[T;T⁻¹]) := by
    rw [heq]
    refine ⟨Polynomial.toLaurent_ne_zero.2 fun h0 ↦ ?_,
      TauCeti.exists_toLaurent_eq_iff.1 ⟨q, rfl⟩,
      by simp [q, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add], ?_⟩
    · have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) h0
      simp [q] at hc
    · rw [Polynomial.trunc_toLaurent]
      have hdeg : q.natDegree = 3 := by dsimp only [q]; compute_degree!
      rw [Polynomial.leadingCoeff, hdeg]
      simp [q, Polynomial.coeff_one]
  have hassoc : Associated (T (-2) - 1 - T 1 : ℤ[T;T⁻¹]) (T 3 + T 2 - 1) := by
    refine ⟨(isUnit_T (R := ℤ) 2).neg.unit, ?_⟩
    change (T (-2) - 1 - T 1 : ℤ[T;T⁻¹]) * (-(T 2)) = T 3 + T 2 - 1
    simp only [mul_neg, sub_mul, one_mul, ← T_add]
    norm_num; ring
  rw [canonicalNormalize_eq_of_associated hassoc, canonicalNormalize_eq_self_of_isNormalized hnorm]

end CanonicalNormalize

end PaperLib.LaurentPolynomial

end

end

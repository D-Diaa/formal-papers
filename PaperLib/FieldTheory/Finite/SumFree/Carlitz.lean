/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.RingTheory.Invariant.MooreDeterminant
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Skipped-Row Moore Determinants and Carlitz's Reciprocal Power-Sum Formula

Let $F$ be a finite field of cardinality $q := |F|$ and let $R$ be a commutative $F$-algebra. For
$k \ge 0$, $0 \le i \le k$, and $x = (x_0, \dots, x_{k-1}) \in R^k$, the $i$-th skipped-row
Frobenius Moore matrix $\mathrm{M}_{q, k, i}(x)$ omits the $q^i$-th Frobenius power row from the
$(k + 1) \times k$ tower $(x_c^{q^r})_{0 \le r \le k,\, 0 \le c < k}$, with determinant
$\Delta_{q, i}(x) = \det(\mathrm{M}_{q, k, i}(x))$.

This module develops the cofactor theory of skipped-row Moore determinants and L. Carlitz's 1935
generating-function formula for reciprocal power sums over affine translates of finite-field
subspaces, together with its specialization to $q$-ary subspace power sums:
1. Skipped-row Frobenius Moore matrices `PaperLib.Matrix.frobeniusMooreSkipMatrix`, skipped-row
   Moore determinants `PaperLib.Matrix.frobeniusMooreSkipDet`, ring-homomorphism preservation, and
   universal skipped-row Moore determinant polynomials `PaperLib.MvPolynomial.mooreSkipDetPoly`.
2. Boundary identities $\Delta_{q, k}(x) = \Delta_q(x)$ and $\Delta_{q, 0}(x) = \Delta_q(x)^q$,
   column semi-invariance $\Delta_{q, i}(x \cdot A) = \det(A)\,\Delta_{q, i}(x)$, Laplace expansion
   of $\Delta_q(y, x)$ along its leading column, the linear-form product factorization of
   $\Delta_q(x)$, the $F$-linear independence criterion $\Delta_q(x) \neq 0$, and the affine
   subspace product formula relating $\prod_{a \in F^k} (y + \sum_j a_j x_j)$ and
   `Submodule.subspacePolynomial` to $(-1)^k \Delta_q(y, x) / \Delta_q(x)$.
3. Carlitz's reciprocal power-sum identity expressing
   $\sum_{a \in F^k} (y + \sum_j a_j x_j)^{-(l + 1)}$ for all $l \ge 0$ in terms of multinomial
   sums over $q$-adic representations $\sum_{i=0}^k m_i q^i = l$ (over any field extension $K / F$
   and universally over $\mathrm{Frac}(F[X_0, \dots, X_k])$), its pure-power collapse
   $(\Delta_{q, 0}(x) / \Delta_q(y, x))^s \neq 0$ for $1 \le s \le q - 1$, and the subspace
   reciprocal power-sum theorem showing $\sum_{0 \neq u \in E} u^{-s} = 0$ for $1 \le s < q - 1$
   and $\sum_{0 \neq u \in E} u^{-(q - 1)} = -\Delta_{q, 1}(x) / \Delta_q(x)^q$ for $1 \le k$.

## Main declarations

* `PaperLib.Matrix.frobeniusMooreSkipMatrix`, `PaperLib.Matrix.frobeniusMooreSkipDet`,
  `PaperLib.RingHom.map_frobeniusMooreSkipDet`, `PaperLib.MvPolynomial.mooreSkipDetPoly`,
  `PaperLib.MvPolynomial.aeval_mooreSkipDetPoly`: skipped-row Frobenius Moore matrices,
  determinants, and universal polynomials.
* `PaperLib.Matrix.frobeniusMooreSkipMatrix_last`, `PaperLib.Matrix.frobeniusMooreSkipDet_last`,
  `PaperLib.Matrix.frobeniusMooreSkipDet_zero`, `PaperLib.Matrix.frobeniusMooreSkipMatrix_mul`,
  `PaperLib.Matrix.frobeniusMooreSkipDet_mul`, `PaperLib.Matrix.frobeniusMooreDet_cons`,
  `PaperLib.Matrix.frobeniusMooreDet_eq_prod_linearForms`,
  `PaperLib.FiniteField.linearIndependent_iff_frobeniusMooreDet_ne_zero`,
  `PaperLib.Matrix.prod_add_smul_mul_frobeniusMooreDet`,
  `PaperLib.Matrix.prod_add_smul_eq_frobeniusMooreDet_div`,
  `PaperLib.Submodule.eval_subspacePolynomial_span_range_eq_frobeniusMooreDet_div`: boundary
  identities, column equivariance, Laplace cofactor expansion, linear independence criterion, and
  subspace product formulas.
* `PaperLib.FiniteField.carlitzIndexFinset`,
  `PaperLib.FiniteField.sum_inv_add_smul_eq_frobeniusMooreSkipDet_zero_div`,
  `PaperLib.FiniteField.carlitz_sum_inv_pow_succ_eq`,
  `PaperLib.FiniteField.carlitz_sum_inv_pow_succ_fractionRing_eq`,
  `PaperLib.FiniteField.sum_inv_pow_add_smul_eq_pow_of_le_card_sub_one`,
  `PaperLib.FiniteField.sum_inv_pow_add_smul_ne_zero_of_le_card_sub_one`,
  `PaperLib.FiniteField.sum_erase_zero_inv_pow_smul_eq_zero_of_lt`,
  `PaperLib.FiniteField.sum_filter_mem_inv_pow_eq_zero_of_lt`,
  `PaperLib.FiniteField.sum_erase_zero_inv_pow_card_sub_one_eq`,
  `PaperLib.FiniteField.sum_filter_mem_inv_pow_card_sub_one_eq_of_basis`: Carlitz's reciprocal
  power-sum formula and subspace reciprocal power-sum identities.

## References

* L. Carlitz, *On certain functions connected with polynomials in a Galois field*,
  Duke Mathematical Journal **1** (1935), 137–168,
  doi:10.1215/s0012-7094-35-00114-4.
* E. H. Moore, *A two-fold generalization of Fermat's theorem*,
  Bulletin of the American Mathematical Society **2** (1896), 189–199,
  doi:10.1090/s0002-9904-1896-00337-2.
* C. Carlet and X.-D. Hou, *More on the sum-freedom of the multiplicative inverse function*,
  Designs, Codes and Cryptography (2025),
  doi:10.1007/s10623-025-01712-x.
* R. Lidl and H. Niederreiter, *Introduction to Finite Fields and their Applications*,
  Cambridge University Press, 1994,
  doi:10.1017/cbo9781139172769.
-/

public section

open scoped Polynomial

/-! ### 1. Skipped-Row Moore Matrices and Determinants -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- The $i$-th skipped-row $q$-Frobenius Moore matrix
$\mathrm{M}_{q, k, i}(x) = (x_c^{q^{\mathrm{succAbove}_i(r)}})_{0 \le r, c < k}$, obtained from the
$(k + 1) \times k$ Frobenius power tower $(x_c^{q^r})_{0 \le r \le k,\, 0 \le c < k}$ by deleting
row $i$. -/
def frobeniusMooreSkipMatrix (q : ℕ) {k : ℕ} {R : Type*} [Semiring R] (i : Fin (k + 1))
    (x : Fin k → R) : _root_.Matrix (Fin k) (Fin k) R :=
  _root_.Matrix.of fun r c : Fin k ↦ x c ^ (q ^ (i.succAbove r : ℕ))

/-- Explicit unfolding of `PaperLib.Matrix.frobeniusMooreSkipMatrix`. -/
theorem frobeniusMooreSkipMatrix_def (q : ℕ) {k : ℕ} {R : Type*} [Semiring R] (i : Fin (k + 1))
    (x : Fin k → R) :
    frobeniusMooreSkipMatrix q i x =
      _root_.Matrix.of fun r c : Fin k ↦ x c ^ (q ^ (i.succAbove r : ℕ)) := by rfl

/-- Entry formula `(frobeniusMooreSkipMatrix q i x) r c = x c ^ (q ^ (i.succAbove r : ℕ))`. -/
@[simp, grind =] theorem frobeniusMooreSkipMatrix_apply (q : ℕ) {k : ℕ} {R : Type*} [Semiring R]
    (i : Fin (k + 1)) (x : Fin k → R) (r c : Fin k) :
    frobeniusMooreSkipMatrix q i x r c = x c ^ (q ^ (i.succAbove r : ℕ)) := by rfl

/-- The $i$-th skipped-row $q$-Frobenius Moore determinant
$\Delta_{q, i}(x) = \det(\mathrm{M}_{q, k, i}(x))$. -/
def frobeniusMooreSkipDet (q : ℕ) {k : ℕ} {R : Type*} [CommRing R] (i : Fin (k + 1))
    (x : Fin k → R) : R :=
  (frobeniusMooreSkipMatrix q i x).det

/-- Explicit unfolding of `PaperLib.Matrix.frobeniusMooreSkipDet`. -/
theorem frobeniusMooreSkipDet_def (q : ℕ) {k : ℕ} {R : Type*} [CommRing R] (i : Fin (k + 1))
    (x : Fin k → R) :
    frobeniusMooreSkipDet q i x = (frobeniusMooreSkipMatrix q i x).det := by rfl

end PaperLib.Matrix

namespace PaperLib.RingHom

/-- Ring homomorphisms preserve `PaperLib.Matrix.frobeniusMooreSkipDet` entrywise. -/
theorem map_frobeniusMooreSkipDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : ℕ)
    {k : ℕ} (i : Fin (k + 1)) (x : Fin k → R) :
    f (PaperLib.Matrix.frobeniusMooreSkipDet q i x) =
      PaperLib.Matrix.frobeniusMooreSkipDet q i (fun c ↦ f (x c)) := by
  rw [PaperLib.Matrix.frobeniusMooreSkipDet_def, PaperLib.Matrix.frobeniusMooreSkipDet_def,
    f.map_det]
  congr 1; ext r c; simp

end PaperLib.RingHom

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- The universal $i$-th skipped-row Moore determinant polynomial
$\Delta_{|F|, i}(X_0, \dots, X_{k-1}) \in F[X_0, \dots, X_{k-1}]$. -/
noncomputable def mooreSkipDetPoly (F : Type*) [Field F] [Fintype F] (k : ℕ) (i : Fin (k + 1)) :
    _root_.MvPolynomial (Fin k) F :=
  PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i _root_.MvPolynomial.X

/-- Explicit unfolding of `PaperLib.MvPolynomial.mooreSkipDetPoly`. -/
theorem mooreSkipDetPoly_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (i : Fin (k + 1)) :
    mooreSkipDetPoly F k i =
      PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i _root_.MvPolynomial.X := by rfl

/-- Evaluating `PaperLib.MvPolynomial.mooreSkipDetPoly F k i` at `x : Fin k → R` yields
`PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x`. -/
@[simp, grind =] theorem aeval_mooreSkipDetPoly {F R : Type*} [Field F] [Fintype F] [CommRing R]
    [Algebra F R] {k : ℕ} (i : Fin (k + 1)) (x : Fin k → R) :
    aeval x (mooreSkipDetPoly F k i) =
      PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x := by
  rw [mooreSkipDetPoly_def, PaperLib.Matrix.frobeniusMooreSkipDet_def,
    PaperLib.Matrix.frobeniusMooreSkipDet_def]
  refine (_root_.RingHom.map_det ((aeval x : _root_.MvPolynomial (Fin k) F →ₐ[F] R) :
    _root_.MvPolynomial (Fin k) F →+* R) _).trans ?_
  congr 1; ext r c; simp

end PaperLib.MvPolynomial

/-! ### 2. Boundary, Column-Equivariance, and Subspace Cofactor Identities -/

namespace PaperLib

private lemma ringHom_map_frobeniusMooreDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (q : ℕ) {n : ℕ} (x : Fin n → R) :
    f (_root_.Matrix.frobeniusMooreDet q x) =
      _root_.Matrix.frobeniusMooreDet q (fun c ↦ f (x c)) := by
  rw [_root_.Matrix.frobeniusMooreDet_def, _root_.Matrix.frobeniusMooreDet_def, f.map_det]
  congr 1; ext r c; simp

private lemma aeval_mooreDetPoly_eq {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R]
    {n : ℕ} (x : Fin n → R) :
    _root_.MvPolynomial.aeval x (_root_.MvPolynomial.mooreDetPoly F n) =
      _root_.Matrix.frobeniusMooreDet (Fintype.card F) x := by
  rw [_root_.MvPolynomial.mooreDetPoly_def, _root_.Matrix.frobeniusMooreDet_def,
    _root_.Matrix.frobeniusMooreDet_def]
  refine (_root_.RingHom.map_det ((_root_.MvPolynomial.aeval x :
    _root_.MvPolynomial (Fin n) F →ₐ[F] R) : _root_.MvPolynomial (Fin n) F →+* R) _).trans ?_
  congr 1; ext r c; simp

private lemma linearIndependent_algebraMap_X (F : Type*) [Field F] (n : ℕ) :
    LinearIndependent F (fun i : Fin n ↦
      algebraMap (_root_.MvPolynomial (Fin n) F) (FractionRing (_root_.MvPolynomial (Fin n) F))
        (_root_.MvPolynomial.X i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro v hv
  let A := _root_.MvPolynomial (Fin n) F
  let K := FractionRing A
  have hvA : algebraMap A K (∑ i : Fin n, v i • _root_.MvPolynomial.X i) = 0 := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hv
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F A K, Algebra.smul_def]
  exact Fintype.linearIndependent_iff.mp (_root_.MvPolynomial.linearIndependent_fin_X (F := F) n) v
    ((IsFractionRing.injective A K) (hvA.trans (map_zero _).symm))

end PaperLib

namespace PaperLib.Matrix

open _root_.Matrix

/-- Skipping the last row `Fin.last k` recovers `Matrix.frobeniusMooreMatrix`. -/
@[simp] theorem frobeniusMooreSkipMatrix_last (q : ℕ) {k : ℕ} {R : Type*} [Semiring R]
    (x : Fin k → R) :
    frobeniusMooreSkipMatrix q (Fin.last k) x = _root_.Matrix.frobeniusMooreMatrix q x := by
  ext r c; simp [Fin.succAbove_last]

/-- Skipping the last row `Fin.last k` recovers `Matrix.frobeniusMooreDet`. -/
@[simp] theorem frobeniusMooreSkipDet_last (q : ℕ) {k : ℕ} {R : Type*} [CommRing R]
    (x : Fin k → R) :
    frobeniusMooreSkipDet q (Fin.last k) x = _root_.Matrix.frobeniusMooreDet q x := by
  rw [frobeniusMooreSkipDet_def, frobeniusMooreSkipMatrix_last, _root_.Matrix.frobeniusMooreDet_def]

section FiniteFieldAlgebra
variable {F R : Type*} [Field F] [Fintype F] [CommRing R] [Algebra F R] {k : ℕ}

/-- Skipping row `0` over a commutative $F$-algebra raises the Moore determinant to the $|F|$-th
power: $\Delta_{|F|, 0}(x) = \Delta_{|F|}(x)^{|F|}$. -/
theorem frobeniusMooreSkipDet_zero (x : Fin k → R) :
    frobeniusMooreSkipDet (Fintype.card F) 0 x =
      _root_.Matrix.frobeniusMooreDet (Fintype.card F) x ^ Fintype.card F := by
  set q := Fintype.card F
  have hfrob : _root_.Matrix.frobeniusMooreDet q x ^ q =
      (_root_.FiniteField.frobeniusAlgHom F R : R →+* R) (_root_.Matrix.frobeniusMooreDet q x) := by
    change _ = (_root_.FiniteField.frobeniusAlgHom F R) _
    rw [_root_.FiniteField.coe_frobeniusAlgHom]
  rw [hfrob, ringHom_map_frobeniusMooreDet, frobeniusMooreSkipDet_def,
    _root_.Matrix.frobeniusMooreDet_def]
  congr 1; ext r c
  simp only [frobeniusMooreSkipMatrix_apply, Fin.succAbove_zero, Fin.val_succ,
    _root_.RingHom.coe_coe, _root_.FiniteField.frobeniusAlgHom_apply,
    _root_.Matrix.frobeniusMooreMatrix_apply]
  rw [← pow_mul, ← pow_succ']

/-- Column equivariance of the skipped-row Frobenius Moore matrix over a commutative $F$-algebra:
$\mathrm{M}_{|F|, k, i}(x \cdot A) = \mathrm{M}_{|F|, k, i}(x) \cdot A$. -/
theorem frobeniusMooreSkipMatrix_mul (i : Fin (k + 1)) (A : _root_.Matrix (Fin k) (Fin k) F)
    (x : Fin k → R) :
    frobeniusMooreSkipMatrix (Fintype.card F) i
        (fun j ↦ ∑ m : Fin k, algebraMap F R (A m j) * x m) =
      frobeniusMooreSkipMatrix (Fintype.card F) i x * A.map (algebraMap F R) := by
  ext r c
  rw [frobeniusMooreSkipMatrix_apply, _root_.Matrix.mul_apply]
  have hpow : (∑ m : Fin k, algebraMap F R (A m c) * x m) ^
        (Fintype.card F ^ (i.succAbove r : ℕ)) =
      (_root_.FiniteField.frobeniusAlgHom F R ^ (i.succAbove r : ℕ))
        (∑ m : Fin k, A m c • x m) := by
    rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card]
    simp [Algebra.smul_def]
  rw [hpow, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_eq_fintype_card,
    Algebra.smul_def, _root_.Matrix.map_apply, frobeniusMooreSkipMatrix_apply, mul_comm]

/-- Determinant semi-invariance of the skipped-row Moore determinant over any commutative
$F$-algebra $R$: $\Delta_{|F|, i}(x \cdot A) = \det(A) \cdot \Delta_{|F|, i}(x)$. -/
theorem frobeniusMooreSkipDet_mul (i : Fin (k + 1)) (A : _root_.Matrix (Fin k) (Fin k) F)
    (x : Fin k → R) :
    frobeniusMooreSkipDet (Fintype.card F) i
        (fun j ↦ ∑ m : Fin k, algebraMap F R (A m j) * x m) =
      A.det • frobeniusMooreSkipDet (Fintype.card F) i x := by
  rw [frobeniusMooreSkipDet_def, frobeniusMooreSkipMatrix_mul, _root_.Matrix.det_mul,
    ← _root_.RingHom.mapMatrix_apply, ← _root_.RingHom.map_det, Algebra.smul_def, mul_comm,
    frobeniusMooreSkipDet_def]

end FiniteFieldAlgebra

/-- Laplace expansion along column `0` of `Matrix.frobeniusMooreMatrix q (Fin.cons y x)`:
$\Delta_q(y, x) = \sum_{i=0}^k (-1)^i y^{q^i} \Delta_{q, i}(x)$. -/
theorem frobeniusMooreDet_cons (q : ℕ) {k : ℕ} {R : Type*} [CommRing R] (y : R) (x : Fin k → R) :
    _root_.Matrix.frobeniusMooreDet q (Fin.cons y x) =
      ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * y ^ (q ^ (i : ℕ)) * frobeniusMooreSkipDet q i x := by
  rw [_root_.Matrix.frobeniusMooreDet_def, _root_.Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [frobeniusMooreSkipDet_def, _root_.Matrix.frobeniusMooreMatrix_apply, Fin.cons_zero]
  refine congrArg (_ * ·) (congrArg _root_.Matrix.det ?_)
  ext r c; simp

private lemma frobeniusMooreDet_snoc (q : ℕ) {k : ℕ} {R : Type*} [CommRing R] (x : Fin k → R)
    (y : R) :
    _root_.Matrix.frobeniusMooreDet q (Fin.snoc x y) =
      (-1) ^ k * _root_.Matrix.frobeniusMooreDet q (Fin.cons y x) := by
  rw [_root_.Matrix.frobeniusMooreDet_def, _root_.Matrix.det_succ_column _ (Fin.last k),
    frobeniusMooreDet_cons, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub : ((_root_.Matrix.frobeniusMooreMatrix q (Fin.snoc x y)).submatrix
      i.succAbove (Fin.last k).succAbove).det = frobeniusMooreSkipDet q i x := by
    rw [frobeniusMooreSkipDet_def]
    congr 1; ext r c
    simp [Fin.succAbove_last]
  rw [hsub, _root_.Matrix.frobeniusMooreMatrix_apply, Fin.snoc_last, Fin.val_last, pow_add]
  ring

/-- **Moore's hyperplane-product formula** over any commutative $F$-algebra $R$:
$\Delta_{|F|}(x) = \prod_{m=0}^{k-1} \prod_{a \in F^m} (x_m + \sum_{j < m} a_j x_j)$. -/
theorem frobeniusMooreDet_eq_prod_linearForms {F R : Type*} [Field F] [Fintype F] [CommRing R]
    [Algebra F R] {k : ℕ} (x : Fin k → R) :
    _root_.Matrix.frobeniusMooreDet (Fintype.card F) x =
      ∏ m : Fin k, ∏ a : Fin m → F,
        (x m + ∑ j : Fin m, a j • x (Fin.castLT j (j.is_lt.trans m.is_lt))) := by
  rw [← aeval_mooreDetPoly_eq x, _root_.MvPolynomial.mooreDetPoly_eq_prod, map_prod]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp

/-- **Affine subspace product identity** over any commutative $F$-algebra $R$:
$(\prod_{a \in F^k} (y + \sum_{j=0}^{k-1} a_j x_j)) \cdot \Delta_{|F|}(x) =
(-1)^k \Delta_{|F|}(y, x)$. -/
theorem prod_add_smul_mul_frobeniusMooreDet {F R : Type*} [Field F] [Fintype F] [CommRing R]
    [Algebra F R] {k : ℕ} (y : R) (x : Fin k → R) :
    (∏ a : Fin k → F, (y + ∑ j : Fin k, a j • x j)) *
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x =
      (-1) ^ k * _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x) := by
  rw [← frobeniusMooreDet_snoc, ← aeval_mooreDetPoly_eq (Fin.snoc x y),
    _root_.MvPolynomial.mooreDetPoly_succ_eq k, map_mul, mul_comm]
  congr 1
  · rw [_root_.MvPolynomial.aeval_rename, show Fin.snoc x y ∘ Fin.castSucc = x by ext j; simp,
      aeval_mooreDetPoly_eq]
  · rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp

end PaperLib.Matrix

namespace PaperLib.FiniteField

open _root_.FiniteField

/-- Over any commutative domain $K$ that is an $F$-algebra over a finite field $F$, a tuple
$x : \mathrm{Fin}\, k \to K$ is $F$-linearly independent if and only if its Moore determinant
$\Delta_{|F|}(x)$ is nonzero. -/
theorem linearIndependent_iff_frobeniusMooreDet_ne_zero {F K : Type*} [Field F] [Fintype F]
    [CommRing K] [IsDomain K] [Algebra F K] {k : ℕ} {x : Fin k → K} :
    LinearIndependent F x ↔ _root_.Matrix.frobeniusMooreDet (Fintype.card F) x ≠ 0 := by
  classical
  rw [PaperLib.Matrix.frobeniusMooreDet_eq_prod_linearForms]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  constructor
  · intro hx m a hzero
    let emb : Fin m ↪ Fin k := Fin.castLEEmb m.is_lt.le
    let c : Fin k → F := fun i ↦
      if (i : ℕ) = (m : ℕ) then 1
      else if hlt : (i : ℕ) < (m : ℕ) then a ⟨i, hlt⟩ else 0
    have hm_not : m ∉ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
      rintro ⟨j, hj⟩
      exact j.is_lt.ne (congrArg Fin.val hj)
    have hsum : ∑ i : Fin k, c i • x i = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (insert m (Finset.univ.map emb))),
        Finset.sum_insert hm_not, Finset.sum_map]
      · have hcm : c m = 1 := by simp [c]
        have hcj : ∀ j : Fin m, c (emb j) = a j := fun j ↦ by
          have hj_val : (emb j : ℕ) = (j : ℕ) := rfl
          dsimp only [c]
          rw [ite_eq_right (hj_val ▸ j.is_lt.ne), dite_eq_left (hj_val ▸ j.is_lt)]
          rfl
        simp only [hcm, one_smul, hcj]
        exact hzero
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or,
          not_exists] at hi
        have hne : (i : ℕ) ≠ (m : ℕ) := Fin.ext_iff.not.mp hi.1
        have hnlt : ¬ (i : ℕ) < (m : ℕ) := fun hlt ↦ hi.2 ⟨i, hlt⟩ rfl
        dsimp only [c]
        rw [ite_eq_right hne, dite_eq_right hnlt, zero_smul]
    have hcm0 : c m = 0 := Fintype.linearIndependent_iff.mp hx c hsum m
    simp [c] at hcm0
  · intro hdet
    by_contra hdep
    obtain ⟨g, hg_sum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ g i ≠ 0
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let m : Fin k := S.max' hS
    have hgm : g m ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
    let emb : Fin m ↪ Fin k := Fin.castLEEmb m.is_lt.le
    have hm_not : m ∉ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
      rintro ⟨j, hj⟩
      exact j.is_lt.ne (congrArg Fin.val hj)
    have hsplit : g m • x m + ∑ j : Fin m, g (emb j) • x (emb j) = 0 := by
      have hsub : ∑ i ∈ insert m (Finset.univ.map emb), g i • x i = ∑ i : Fin k, g i • x i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and, not_or,
          not_exists] at hi
        have hnle : ¬ i ≤ m := fun hle ↦ by
          rcases lt_or_eq_of_le hle with hlt | rfl
          · exact hi.2 ⟨i, hlt⟩ rfl
          · exact hi.1 rfl
        have hgi0 : g i = 0 := by
          by_contra hgi
          exact hnle (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgi⟩))
        simp [hgi0]
      rw [Finset.sum_insert hm_not, Finset.sum_map] at hsub
      exact hsub.trans hg_sum
    have hform : x m + ∑ j : Fin m, ((g m)⁻¹ * g (emb j)) • x (emb j) = 0 := by
      have hsmul := congrArg ((g m)⁻¹ • ·) hsplit
      rw [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hgm, one_smul, Finset.smul_sum] at hsmul
      simpa only [smul_smul] using hsmul
    exact hdet m (fun j ↦ (g m)⁻¹ * g (emb j)) hform

end PaperLib.FiniteField

namespace PaperLib.Matrix

open _root_.Matrix

/-- **Affine subspace product formula** over any field extension $K / F$: for an $F$-linearly
independent tuple $x : \mathrm{Fin}\, k \to K$ and any $y \in K$,
$\prod_{a \in F^k} (y + \sum_{j=0}^{k-1} a_j x_j) = (-1)^k \Delta_{|F|}(y, x) / \Delta_{|F|}(x)$. -/
theorem prod_add_smul_eq_frobeniusMooreDet_div {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {k : ℕ} {x : Fin k → K} (hx : LinearIndependent F x) (y : K) :
    ∏ a : Fin k → F, (y + ∑ j : Fin k, a j • x j) =
      (-1) ^ k * _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x) /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x := by
  rw [eq_div_iff (PaperLib.FiniteField.linearIndependent_iff_frobeniusMooreDet_ne_zero.mp hx)]
  exact prod_add_smul_mul_frobeniusMooreDet y x

end PaperLib.Matrix

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-- Universal rational-function affine subspace product identity in
$\mathrm{Frac}(F[X_0, \dots, X_k])$ with $Y = X_0$ and $x_j = X_{j + 1}$. -/
theorem prod_add_smul_X_succ_eq_frobeniusMooreDet_div (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    let K := FractionRing (_root_.MvPolynomial (Fin (k + 1)) F)
    let Y : K := algebraMap (_root_.MvPolynomial (Fin (k + 1)) F) K (X 0)
    let x : Fin k → K := fun j ↦ algebraMap (_root_.MvPolynomial (Fin (k + 1)) F) K (X j.succ)
    ∏ a : Fin k → F, (Y + ∑ j : Fin k, a j • x j) =
      (-1) ^ k * _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons Y x) /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x := by
  intro K Y _
  have hli := (linearIndependent_algebraMap_X F (k + 1)).comp Fin.succ (Fin.succ_injective k)
  exact PaperLib.Matrix.prod_add_smul_eq_frobeniusMooreDet_div hli Y

end PaperLib.MvPolynomial

namespace PaperLib.Submodule

open _root_.Submodule

section SubspaceProduct
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- Evaluating `Submodule.subspacePolynomial` of a finite-dimensional $F$-subspace $E \subseteq K$
with $F$-basis $b : \mathrm{Fin}\, k \to E$ at $y \in K$ gives the affine coset product
$\prod_{a \in F^k} (y + \sum_{j=0}^{k-1} a_j b_j)$. -/
theorem eval_subspacePolynomial_eq_prod_add_basis (E : _root_.Submodule F K) [Module.Finite F E]
    {k : ℕ} (b : Module.Basis (Fin k) F E) (y : K) :
    E.subspacePolynomial.eval y = ∏ a : Fin k → F, (y + ∑ j : Fin k, a j • (b j : K)) := by
  have := Module.finite_of_finite F (M := E)
  let _ : Fintype E := Fintype.ofFinite E
  rw [E.subspacePolynomial_eq_prod, Polynomial.eval_prod]
  let e : (Fin k → F) ≃ E := (Equiv.neg (Fin k → F)).trans b.equivFun.toEquiv.symm
  refine (Fintype.prod_equiv e _ _ fun a ↦ ?_).symm
  have he : ((e a : E) : K) = -∑ j : Fin k, a j • (b j : K) := by
    change ((b.equivFun.symm (-a) : E) : K) = _
    rw [Module.Basis.equivFun_symm_apply, _root_.Submodule.coe_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [_root_.Submodule.coe_smul, Pi.neg_apply, neg_smul]
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, he, sub_neg_eq_add]

/-- Expressing `E.subspacePolynomial.eval y` as a ratio of Moore determinants in any $F$-basis
$b : \mathrm{Fin}\, k \to E$. -/
theorem eval_subspacePolynomial_eq_frobeniusMooreDet_div_of_basis (E : _root_.Submodule F K)
    [Module.Finite F E] {k : ℕ} (b : Module.Basis (Fin k) F E) (y : K) :
    E.subspacePolynomial.eval y =
      (-1) ^ k *
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y fun j ↦ (b j : K)) /
          _root_.Matrix.frobeniusMooreDet (Fintype.card F) (fun j ↦ (b j : K)) := by
  have hli : LinearIndependent F (fun j : Fin k ↦ (b j : K)) :=
    (LinearMap.linearIndependent_iff E.subtype (_root_.Submodule.ker_subtype E)).mpr
      b.linearIndependent
  rw [eval_subspacePolynomial_eq_prod_add_basis E b y,
    PaperLib.Matrix.prod_add_smul_eq_frobeniusMooreDet_div hli y]

/-- Evaluating the subspace polynomial of $\mathrm{span}_F(\mathrm{range}\, x)$ at $y \in K$ for an
$F$-linearly independent tuple $x : \mathrm{Fin}\, k \to K$ equals
$\prod_{a \in F^k} (y + \sum_j a_j x_j)$. -/
theorem eval_subspacePolynomial_span_range_eq_prod_add {k : ℕ} {x : Fin k → K}
    (hx : LinearIndependent F x) (y : K) :
    (@_root_.Submodule.subspacePolynomial F K _ _ _ _ (_root_.Submodule.span F (Set.range x))
      (Module.Finite.span_of_finite F (Set.finite_range x))).eval y =
      ∏ a : Fin k → F, (y + ∑ j : Fin k, a j • x j) := by
  have _ : Module.Finite F (_root_.Submodule.span F (Set.range x)) :=
    Module.Finite.span_of_finite F (Set.finite_range x)
  let b : Module.Basis (Fin k) F (_root_.Submodule.span F (Set.range x)) := Module.Basis.span hx
  refine (eval_subspacePolynomial_eq_prod_add_basis _ b y).trans ?_
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [b, Module.Basis.span_apply]

/-- Evaluating the subspace polynomial of $\mathrm{span}_F(\mathrm{range}\, x)$ at $y \in K$ for an
$F$-linearly independent tuple $x : \mathrm{Fin}\, k \to K$ equals
$(-1)^k \Delta_{|F|}(y, x) / \Delta_{|F|}(x)$. -/
theorem eval_subspacePolynomial_span_range_eq_frobeniusMooreDet_div {k : ℕ} {x : Fin k → K}
    (hx : LinearIndependent F x) (y : K) :
    (@_root_.Submodule.subspacePolynomial F K _ _ _ _ (_root_.Submodule.span F (Set.range x))
      (Module.Finite.span_of_finite F (Set.finite_range x))).eval y =
      (-1) ^ k * _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x) /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x := by
  rw [eval_subspacePolynomial_span_range_eq_prod_add hx y,
    PaperLib.Matrix.prod_add_smul_eq_frobeniusMooreDet_div hx y]

end SubspaceProduct

end PaperLib.Submodule

/-! ### 3. Carlitz's Reciprocal Power-Sum Formula and Subspace Power Sums -/

namespace PaperLib.FiniteField

open _root_.FiniteField

/-- The finite index set of $(k + 1)$-tuples $m : \mathrm{Fin}\,(k + 1) \to \mathbb{N}$ satisfying
$\sum_{i=0}^k m_i q^i = l$, indexing Carlitz's reciprocal power-sum expansion at order $l$. -/
def carlitzIndexFinset (q k l : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (l + 1)).filter
    fun m ↦ ∑ i : Fin (k + 1), m i * q ^ (i : ℕ) = l

/-- Explicit unfolding of `PaperLib.FiniteField.carlitzIndexFinset`. -/
theorem carlitzIndexFinset_def (q k l : ℕ) :
    carlitzIndexFinset q k l =
      (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (l + 1)).filter
        fun m ↦ ∑ i : Fin (k + 1), m i * q ^ (i : ℕ) = l := by rfl

/-- For $1 \le q$, a tuple $m : \mathrm{Fin}\,(k + 1) \to \mathbb{N}$ belongs to
`PaperLib.FiniteField.carlitzIndexFinset q k l` if and only if $\sum_{i=0}^k m_i q^i = l$. -/
@[simp, grind =] theorem mem_carlitzIndexFinset_iff {q k l : ℕ} (hq : 1 ≤ q)
    {m : Fin (k + 1) → ℕ} :
    m ∈ carlitzIndexFinset q k l ↔ ∑ i : Fin (k + 1), m i * q ^ (i : ℕ) = l := by
  rw [carlitzIndexFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun i ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have hle1 : m i ≤ m i * q ^ (i : ℕ) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pos_of_ne_zero (by omega)))
  have hle2 : m i * q ^ (i : ℕ) ≤ ∑ j : Fin (k + 1), m j * q ^ (j : ℕ) :=
    Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ m j * q ^ (j : ℕ))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- When $l < q$, the only $q$-adic index tuple with $\sum_{i=0}^k m_i q^i = l$ is
`Pi.single 0 l`. -/
theorem carlitzIndexFinset_eq_singleton_of_lt {q k l : ℕ} (hl : l < q) :
    carlitzIndexFinset q k l = {Pi.single 0 l} := by
  have hq : 1 ≤ q := by omega
  ext m
  rw [mem_carlitzIndexFinset_iff hq, Finset.mem_singleton]
  constructor
  · intro hsum
    have hi_zero : ∀ i : Fin (k + 1), i ≠ 0 → m i = 0 := by
      intro i hi0
      by_contra hmi
      have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      have hpow : q ≤ q ^ (i : ℕ) := by simpa using Nat.pow_le_pow_right hq hi1
      have hterm : q ≤ m i * q ^ (i : ℕ) :=
        hpow.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hmi))
      have hle : m i * q ^ (i : ℕ) ≤ l := hsum ▸
        Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ m j * q ^ (j : ℕ))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    ext i
    by_cases hi : i = 0
    · subst hi
      rw [Pi.single_eq_same, ← hsum, Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; simp [hi_zero j hj]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ 0))
    · rw [hi_zero i hi, Pi.single_eq_of_ne hi]
  · rintro rfl
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ 0))

section CarlitzPowerSeriesHelpers

private lemma add_smul_ne_zero_of_notMem_span {F K : Type*} [Field F] [Field K] [Algebra F K]
    {k : ℕ} {x : Fin k → K} {y : K} (hy : y ∉ _root_.Submodule.span F (Set.range x))
    (a : Fin k → F) :
    y + ∑ j : Fin k, a j • x j ≠ 0 := by
  intro h0
  apply hy
  have hy_eq : y = ∑ j : Fin k, (-a j) • x j := by
    calc y = -(∑ j : Fin k, a j • x j) := eq_neg_of_add_eq_zero_left h0
      _ = ∑ j : Fin k, (-a j) • x j := by simp [neg_smul, Finset.sum_neg_distrib]
  rw [hy_eq]
  exact _root_.Submodule.sum_mem _ fun j _ ↦
    _root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span ⟨j, rfl⟩)

private lemma frobeniusMooreDet_cons_ne_zero {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {k : ℕ} {x : Fin k → K} (hx : LinearIndependent F x) {y : K}
    (hy : y ∉ _root_.Submodule.span F (Set.range x)) :
    _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x) ≠ 0 := by
  intro h0
  have hprod := PaperLib.Matrix.prod_add_smul_mul_frobeniusMooreDet (F := F) y x
  rw [h0, mul_zero] at hprod
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun a _ ↦ add_smul_ne_zero_of_notMem_span hy a)
    (linearIndependent_iff_frobeniusMooreDet_ne_zero.mp hx) hprod

private lemma cast_card_eq_zero_of_algebra (F K : Type*) [Field F] [Fintype F] [Ring K]
    [Algebra F K] : (Fintype.card F : K) = 0 := by
  rw [← map_natCast (algebraMap F K), Nat.cast_card_eq_zero F, map_zero]

private lemma derivative_X_pow_card_pow {F K : Type*} [Field F] [Fintype F] [CommRing K]
    [Algebra F K] (i : ℕ) :
    Polynomial.derivative (Polynomial.X ^ (Fintype.card F ^ i) : K[X]) =
      if i = 0 then 1 else 0 := by
  rcases i with _ | m
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero m), pow_succ', Polynomial.derivative_X_pow,
      Nat.cast_mul, cast_card_eq_zero_of_algebra F K, zero_mul, Polynomial.C_0, zero_mul]

private lemma coeToPowerSeries_C_sub_X {K : Type*} [CommRing K] (w : K) :
    Polynomial.coeToPowerSeries.ringHom (Polynomial.C w - Polynomial.X : K[X]) =
      PowerSeries.C w - PowerSeries.X := by
  rw [map_sub, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]

/-- Logarithmic-derivative identity in `PowerSeries K` for a finite product of linear factors
`C (w a) - X` with nonzero constant terms. -/
private lemma sum_inv_C_sub_X_mul_eq_neg_derivative {K α : Type*} [Field K]
    (S : Finset α) (w : α → K) (hw : ∀ a ∈ S, w a ≠ 0) (d : K) (Q : K[X])
    (hPQ : (∏ a ∈ S, (Polynomial.C (w a) - Polynomial.X)) * Polynomial.C d = Q) :
    (∑ a ∈ S, (PowerSeries.C (w a) - PowerSeries.X)⁻¹) *
        Polynomial.coeToPowerSeries.ringHom Q =
      -Polynomial.coeToPowerSeries.ringHom (Polynomial.derivative Q) := by
  classical
  let P : K[X] := ∏ a ∈ S, (Polynomial.C (w a) - Polynomial.X)
  have hder : (∑ a ∈ S, ∏ b ∈ S.erase a, (Polynomial.C (w b) - Polynomial.X)) * Polynomial.C d =
      -Polynomial.derivative Q := by
    have hd := congrArg Polynomial.derivative hPQ
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
      Polynomial.derivative_prod_finset] at hd
    have hsum_neg : (∑ a ∈ S, (∏ b ∈ S.erase a, (Polynomial.C (w b) - Polynomial.X)) *
        Polynomial.derivative (Polynomial.C (w a) - Polynomial.X)) =
        -∑ a ∈ S, ∏ b ∈ S.erase a, (Polynomial.C (w b) - Polynomial.X) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, Polynomial.derivative_X, zero_sub,
        mul_neg, mul_one]
    rw [hsum_neg, neg_mul] at hd
    exact neg_eq_iff_eq_neg.mp hd
  let ι : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  let u : α → PowerSeries K := fun a ↦ PowerSeries.C (w a) - PowerSeries.X
  have hP_ps : ι P = ∏ a ∈ S, u a := by
    dsimp only [P, u]; rw [map_prod]
    exact Finset.prod_congr rfl fun a _ ↦ coeToPowerSeries_C_sub_X (w a)
  have hder_ps : (∑ a ∈ S, ∏ b ∈ S.erase a, u b) * ι (Polynomial.C d) =
      -ι (Polynomial.derivative Q) := by
    have h := congrArg ι hder
    have hsum_u : ι (∑ a ∈ S, ∏ b ∈ S.erase a, (Polynomial.C (w b) - Polynomial.X)) =
        ∑ a ∈ S, ∏ b ∈ S.erase a, u b := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_prod]
      exact Finset.prod_congr rfl fun b _ ↦ coeToPowerSeries_C_sub_X (w b)
    rwa [map_mul, hsum_u, map_neg] at h
  have herase_ps : ∀ a ∈ S, (∏ b ∈ S.erase a, u b) = (u a)⁻¹ * ι P := by
    intro a ha
    have hcu : PowerSeries.constantCoeff (u a) ≠ 0 := by simpa [u] using hw a ha
    have hmul : u a * ∏ b ∈ S.erase a, u b = ι P := by
      rw [hP_ps]; exact Finset.mul_prod_erase S u ha
    calc (∏ b ∈ S.erase a, u b)
        = ((u a)⁻¹ * u a) * ∏ b ∈ S.erase a, u b := by
          rw [PowerSeries.inv_mul_cancel _ hcu, one_mul]
      _ = (u a)⁻¹ * ι P := by rw [mul_assoc, hmul]
  rw [Finset.sum_congr rfl herase_ps, ← Finset.sum_mul, mul_assoc, ← map_mul, hPQ] at hder_ps
  exact hder_ps

private lemma coeff_inv_C_sub_X {K : Type*} [Field K] {w : K} (hw : w ≠ 0) (l : ℕ) :
    PowerSeries.coeff l ((PowerSeries.C w - PowerSeries.X)⁻¹) = (w ^ (l + 1))⁻¹ := by
  let u : Kˣ := Units.mk0 w hw
  have hc : PowerSeries.constantCoeff (PowerSeries.C w - PowerSeries.X) ≠ 0 := by simpa using hw
  have hinv : (PowerSeries.C w - PowerSeries.X)⁻¹ = PowerSeries.invUnitsSub u :=
    (PowerSeries.inv_eq_iff_mul_eq_one hc).mpr (PowerSeries.invUnitsSub_mul_sub u)
  rw [hinv, PowerSeries.coeff_invUnitsSub, one_divp, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]
  rfl

private lemma coeff_inv_one_sub_eq_sum_range {K : Type*} [Field K] {G : PowerSeries K}
    (hG : PowerSeries.constantCoeff G = 0) (l : ℕ) :
    PowerSeries.coeff l ((1 - G)⁻¹) =
      ∑ r ∈ Finset.range (l + 1), PowerSeries.coeff l (G ^ r) := by
  have h1G : PowerSeries.constantCoeff (1 - G) ≠ 0 := by simp [hG]
  have hgeom : (∑ r ∈ Finset.range (l + 1), G ^ r) =
      (1 - G ^ (l + 1)) * (1 - G)⁻¹ :=
    (PowerSeries.eq_mul_inv_iff_mul_eq h1G).mpr (geom_sum_mul_neg G (l + 1))
  have hG_X : G = PowerSeries.X * PowerSeries.mk fun p ↦ PowerSeries.coeff (p + 1) G := by
    simpa [hG] using PowerSeries.sub_const_eq_X_mul_shift G
  have htail : PowerSeries.coeff l (G ^ (l + 1) * (1 - G)⁻¹) = 0 := by
    conv_lhs => rw [hG_X, mul_pow, mul_assoc]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hcoeff := congrArg (PowerSeries.coeff l) hgeom
  rw [map_sum, sub_mul, one_mul, map_sub, htail, sub_zero] at hcoeff
  exact hcoeff.symm

private lemma sum_coeff_pow_qSeries_eq_carlitzIndexFinset {K : Type*} [CommRing K] {q k : ℕ}
    (hq : 1 ≤ q) (c : Fin (k + 1) → K) (l : ℕ) :
    (∑ r ∈ Finset.range (l + 1),
      PowerSeries.coeff l
        ((∑ i : Fin (k + 1), PowerSeries.C (c i) * PowerSeries.X ^ (q ^ (i : ℕ))) ^ r)) =
      ∑ m ∈ carlitzIndexFinset q k l,
        (Nat.multinomial Finset.univ m : K) * ∏ i : Fin (k + 1), c i ^ m i := by
  classical
  have hterm_pow : ∀ m : Fin (k + 1) → ℕ,
      (∏ i : Fin (k + 1), (PowerSeries.C (c i) * PowerSeries.X ^ (q ^ (i : ℕ))) ^ m i) =
        PowerSeries.C (∏ i : Fin (k + 1), c i ^ m i) *
          PowerSeries.X ^ (∑ i : Fin (k + 1), m i * q ^ (i : ℕ)) := fun m ↦ by
    have h1 : (∏ i : Fin (k + 1), (PowerSeries.C (c i) * PowerSeries.X ^ (q ^ (i : ℕ))) ^ m i) =
        ∏ i : Fin (k + 1), PowerSeries.C (c i ^ m i) * PowerSeries.X ^ (m i * q ^ (i : ℕ)) :=
      Finset.prod_congr rfl fun i _ ↦ by
        rw [mul_pow, ← map_pow, ← pow_mul, mul_comm (q ^ (i : ℕ)) (m i)]
    rw [h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hr_eq : ∀ r : ℕ,
      PowerSeries.coeff l
        ((∑ i : Fin (k + 1), PowerSeries.C (c i) * PowerSeries.X ^ (q ^ (i : ℕ))) ^ r) =
      ∑ m ∈ Finset.piAntidiag Finset.univ r,
        if l = ∑ i : Fin (k + 1), m i * q ^ (i : ℕ) then
          (Nat.multinomial Finset.univ m : K) * ∏ i : Fin (k + 1), c i ^ m i
        else 0 := fun r ↦ by
    rw [Finset.sum_pow_eq_sum_piAntidiag Finset.univ _ r, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hterm_pow m, ← map_natCast PowerSeries.C, ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hr_eq]
  have hdisj : Set.PairwiseDisjoint (Finset.range (l + 1) : Set ℕ)
      (Finset.piAntidiag (Finset.univ : Finset (Fin (k + 1)))) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦
      hne ((Finset.mem_piAntidiag.mp hm₁).1.symm.trans (Finset.mem_piAntidiag.mp hm₂).1)
  rw [← Finset.sum_biUnion hdisj, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext m
  rw [Finset.mem_filter, Finset.mem_biUnion, mem_carlitzIndexFinset_iff hq, eq_comm]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨⟨∑ i : Fin (k + 1), m i, ?_, ?_⟩, hsum⟩⟩
  · rw [Finset.mem_range]
    have hle : ∑ i : Fin (k + 1), m i ≤ ∑ i : Fin (k + 1), m i * q ^ (i : ℕ) :=
      Finset.sum_le_sum fun i _ ↦
        Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pos_of_ne_zero (by omega)))
    omega
  · simp [Finset.mem_piAntidiag]

private lemma basis_coe_eq_sum_equivFun {F K : Type*} [Field F] [Field K] [Algebra F K]
    {E : _root_.Submodule F K} {k : ℕ} (b : Module.Basis (Fin k) F E) (u : E) :
    (u : K) = ∑ j : Fin k, b.equivFun u j • (b j : K) := by
  have hu := congrArg Subtype.val (b.sum_equivFun u).symm
  rw [_root_.Submodule.coe_sum] at hu
  exact hu.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)

end CarlitzPowerSeriesHelpers

section CarlitzMain
variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]

/-- **Carlitz's reciprocal power-sum formula**: for any $F$-linearly independent tuple
$x : \mathrm{Fin}\, k \to K$, any $y \in K \setminus \mathrm{span}_F(\mathrm{range}\, x)$, and all
$l \ge 0$, with $q = |F|$, $\Delta = \Delta_q(y, x)$, and $\Delta_i = \Delta_{q, i}(x)$,
$$\sum_{a \in F^k} \frac{1}{(y + \sum_{j=0}^{k-1} a_j x_j)^{l + 1}} =
  \frac{\Delta_0}{\Delta} \sum_{\sum_{i=0}^k m_i q^i = l}
    \binom{m_0 + \dots + m_k}{m_0, \dots, m_k}
    \prod_{i=0}^k \left(\frac{(-1)^i \Delta_i}{\Delta}\right)^{m_i}.$$ -/
theorem carlitz_sum_inv_pow_succ_eq {k : ℕ} {x : Fin k → K} (hx : LinearIndependent F x) {y : K}
    (hy : y ∉ _root_.Submodule.span F (Set.range x)) (l : ℕ) :
    ∑ a : Fin k → F, ((y + ∑ j : Fin k, a j • x j) ^ (l + 1))⁻¹ =
      (PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) 0 x /
          _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) *
        ∑ m ∈ carlitzIndexFinset (Fintype.card F) k l,
          (Nat.multinomial Finset.univ m : K) *
            ∏ i : Fin (k + 1),
              ((-1 : K) ^ (i : ℕ) * PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x /
                _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) ^ m i := by
  classical
  set q := Fintype.card F
  have hq1 : 1 ≤ q := Nat.one_le_of_lt Fintype.one_lt_card
  let w : (Fin k → F) → K := fun a ↦ y + ∑ j : Fin k, a j • x j
  have hw : ∀ a : Fin k → F, w a ≠ 0 := add_smul_ne_zero_of_notMem_span hy
  let Δx : K := _root_.Matrix.frobeniusMooreDet q x
  let Δ : K := _root_.Matrix.frobeniusMooreDet q (Fin.cons y x)
  let Δs : Fin (k + 1) → K := fun i ↦ PaperLib.Matrix.frobeniusMooreSkipDet q i x
  have hΔ : Δ ≠ 0 := frobeniusMooreDet_cons_ne_zero hx hy
  let Qpoly : K[X] :=
    ∑ i : Fin (k + 1), Polynomial.C ((-1 : K) ^ (i : ℕ) * Δs i) * Polynomial.X ^ (q ^ (i : ℕ))
  have hIdA : (∏ a : Fin k → F, (Polynomial.C (w a) - Polynomial.X)) *
      Polynomial.C ((-1 : K) ^ k * Δx) = Polynomial.C Δ - Qpoly := by
    have hprod := PaperLib.Matrix.prod_add_smul_mul_frobeniusMooreDet (F := F) (R := K[X])
      (Polynomial.C y - Polynomial.X) (fun j ↦ Polynomial.C (x j))
    have hL1 : (∏ a : Fin k → F,
        (Polynomial.C y - Polynomial.X + ∑ j : Fin k, a j • Polynomial.C (x j))) =
        ∏ a : Fin k → F, (Polynomial.C (w a) - Polynomial.X) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      have hsmul : (∑ j : Fin k, a j • Polynomial.C (x j)) =
          Polynomial.C (∑ j : Fin k, a j • x j) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ Polynomial.smul_C (a j) (x j)
      rw [hsmul, sub_add_eq_add_sub, ← Polynomial.C_add]
    have hL2 : _root_.Matrix.frobeniusMooreDet q (fun j ↦ Polynomial.C (x j)) = Polynomial.C Δx :=
      (ringHom_map_frobeniusMooreDet Polynomial.C q x).symm
    have hR : _root_.Matrix.frobeniusMooreDet q
        (Fin.cons (Polynomial.C y - Polynomial.X) fun j ↦ Polynomial.C (x j)) =
        Polynomial.C Δ - Qpoly := by
      rw [PaperLib.Matrix.frobeniusMooreDet_cons]
      have hΔ_eq : Polynomial.C Δ = ∑ i : Fin (k + 1),
          Polynomial.C ((-1 : K) ^ (i : ℕ) * Δs i) * Polynomial.C (y ^ (q ^ (i : ℕ))) := by
        dsimp only [Δ, Δs]; rw [PaperLib.Matrix.frobeniusMooreDet_cons, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one]; ring
      rw [hΔ_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hskip := (PaperLib.RingHom.map_frobeniusMooreSkipDet Polynomial.C q i x).symm
      have hfrob : (Polynomial.C y - Polynomial.X) ^ (q ^ (i : ℕ)) =
          Polynomial.C (y ^ (q ^ (i : ℕ))) - Polynomial.X ^ (q ^ (i : ℕ)) := by
        have hf := map_sub (_root_.FiniteField.frobeniusAlgHom F K[X] ^ (i : ℕ))
          (Polynomial.C y) Polynomial.X
        rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
          TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
          TauCeti.FiniteField.frobeniusAlgHom_pow_apply,
          Nat.card_eq_fintype_card, ← Polynomial.C_pow] at hf
        exact hf
      rw [hskip, hfrob]; simp only [map_mul, map_pow, map_neg, map_one]; ring
    rw [hL1, hL2, hR] at hprod
    have hsq : (-1 : K[X]) ^ k * (-1 : K[X]) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hC : Polynomial.C ((-1 : K) ^ k * Δx) = (-1 : K[X]) ^ k * Polynomial.C Δx := by simp
    calc (∏ a : Fin k → F, (Polynomial.C (w a) - Polynomial.X)) * Polynomial.C ((-1 : K) ^ k * Δx)
        = (-1 : K[X]) ^ k *
            ((∏ a : Fin k → F, (Polynomial.C (w a) - Polynomial.X)) * Polynomial.C Δx) := by
          rw [hC]; ring
      _ = (-1 : K[X]) ^ k * ((-1 : K[X]) ^ k * (Polynomial.C Δ - Qpoly)) := by rw [hprod]
      _ = Polynomial.C Δ - Qpoly := by rw [← mul_assoc, hsq, one_mul]
  have hlog := sum_inv_C_sub_X_mul_eq_neg_derivative Finset.univ w (fun a _ ↦ hw a)
    ((-1 : K) ^ k * Δx) (Polynomial.C Δ - Qpoly) hIdA
  have hderQ : Polynomial.derivative (Polynomial.C Δ - Qpoly) = -Polynomial.C (Δs 0) := by
    rw [map_sub, Polynomial.derivative_C, zero_sub]
    congr 1; dsimp only [Qpoly]
    rw [map_sum, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0
      have hi_ne : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      rw [Polynomial.derivative_C_mul, derivative_X_pow_card_pow (F := F) (i : ℕ),
        ite_eq_right hi_ne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ 0))
  let c : Fin (k + 1) → K := fun i ↦ (-1 : K) ^ (i : ℕ) * Δs i / Δ
  let G : PowerSeries K :=
    ∑ i : Fin (k + 1), PowerSeries.C (c i) * PowerSeries.X ^ (q ^ (i : ℕ))
  have hQ_factor : Polynomial.coeToPowerSeries.ringHom (Polynomial.C Δ - Qpoly) =
      PowerSeries.C Δ * (1 - G) := by
    rw [map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, mul_sub, mul_one]
    congr 1; dsimp only [Qpoly, G, c]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
      ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hΔ]
  rw [hQ_factor, hderQ, map_neg, neg_neg, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_C] at hlog
  have hG_const : PowerSeries.constantCoeff G = 0 := by
    dsimp only [G]; rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))).ne', mul_zero]
  have h1G_const : PowerSeries.constantCoeff (1 - G) ≠ 0 := by simp [hG_const]
  have hps_eq : (∑ a : Fin k → F, (PowerSeries.C (w a) - PowerSeries.X)⁻¹) =
      PowerSeries.C (Δs 0 / Δ) * (1 - G)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq h1G_const]
    have h1 : PowerSeries.C Δ⁻¹ * PowerSeries.C Δ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hΔ, map_one]
    calc (∑ a : Fin k → F, (PowerSeries.C (w a) - PowerSeries.X)⁻¹) * (1 - G)
        = (PowerSeries.C Δ⁻¹ * PowerSeries.C Δ) *
            ((∑ a : Fin k → F, (PowerSeries.C (w a) - PowerSeries.X)⁻¹) * (1 - G)) := by
          rw [h1, one_mul]
      _ = PowerSeries.C Δ⁻¹ *
            ((∑ a : Fin k → F, (PowerSeries.C (w a) - PowerSeries.X)⁻¹) *
              (PowerSeries.C Δ * (1 - G))) := by ring
      _ = PowerSeries.C (Δs 0 / Δ) := by rw [hlog, ← map_mul, div_eq_inv_mul]
  have hcoeff := congrArg (PowerSeries.coeff l) hps_eq
  rw [map_sum, PowerSeries.coeff_C_mul, coeff_inv_one_sub_eq_sum_range hG_const l,
    sum_coeff_pow_qSeries_eq_carlitzIndexFinset hq1 c l] at hcoeff
  refine (Finset.sum_congr rfl fun a _ ↦ (coeff_inv_C_sub_X (hw a) l).symm).trans hcoeff

/-- Logarithmic-derivative special case ($l = 0$) of Carlitz's reciprocal power-sum formula:
$\sum_{a \in F^k} (y + \sum_{j=0}^{k-1} a_j x_j)^{-1} = \Delta_{|F|, 0}(x) / \Delta_{|F|}(y, x)$. -/
theorem sum_inv_add_smul_eq_frobeniusMooreSkipDet_zero_div {k : ℕ} {x : Fin k → K}
    (hx : LinearIndependent F x) {y : K} (hy : y ∉ _root_.Submodule.span F (Set.range x)) :
    ∑ a : Fin k → F, (y + ∑ j : Fin k, a j • x j)⁻¹ =
      PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) 0 x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x) := by
  have h := carlitz_sum_inv_pow_succ_eq hx hy 0
  have h0 : carlitzIndexFinset (Fintype.card F) k 0 =
      {Pi.single (M := fun _ : Fin (k + 1) ↦ ℕ) 0 0} :=
    carlitzIndexFinset_eq_singleton_of_lt Fintype.card_pos
  rw [h0, Finset.sum_singleton, Nat.multinomial_single, Nat.cast_one, one_mul] at h
  have hprod : (∏ i : Fin (k + 1),
      ((-1 : K) ^ (i : ℕ) * PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) ^
          ((Pi.single (M := fun _ : Fin (k + 1) ↦ ℕ) 0 0) i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      have hz : (Pi.single (M := fun _ : Fin (k + 1) ↦ ℕ) 0 0) i = 0 := by
        by_cases hi : i = 0 <;> simp [hi]
      rw [hz, pow_zero]
  simpa only [zero_add, pow_one, hprod, mul_one] using h

/-- Pure-power collapse of Carlitz's reciprocal power-sum formula for $1 \le s \le |F| - 1$:
$$\sum_{a \in F^k} \frac{1}{(y + \sum_{j=0}^{k-1} a_j x_j)^s} =
  \left(\frac{\Delta_{|F|, 0}(x)}{\Delta_{|F|}(y, x)}\right)^s.$$ -/
theorem sum_inv_pow_add_smul_eq_pow_of_le_card_sub_one {k s : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ Fintype.card F - 1) {x : Fin k → K} (hx : LinearIndependent F x) {y : K}
    (hy : y ∉ _root_.Submodule.span F (Set.range x)) :
    ∑ a : Fin k → F, ((y + ∑ j : Fin k, a j • x j) ^ s)⁻¹ =
      (PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) 0 x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) ^ s := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hs_eq : (s - 1) + 1 = s := by omega
  rw [← hs_eq, carlitz_sum_inv_pow_succ_eq hx hy (s - 1),
    carlitzIndexFinset_eq_singleton_of_lt (by omega), Finset.sum_singleton,
    Nat.multinomial_single, Nat.cast_one, one_mul]
  have hprod : (∏ i : Fin (k + 1),
      ((-1 : K) ^ (i : ℕ) * PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) ^
          ((Pi.single (M := fun _ : Fin (k + 1) ↦ ℕ) 0 (s - 1)) i)) =
      (PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) 0 x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons y x)) ^ (s - 1) := by
    rw [Finset.prod_eq_single 0]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ 0))
  rw [hprod, ← pow_succ']

/-- Nonvanishing of affine coset reciprocal power sums for $1 \le s \le |F| - 1$ and
$y \notin \mathrm{span}_F(\mathrm{range}\, x)$:
$\sum_{a \in F^k} ((y + \sum_{j=0}^{k-1} a_j x_j)^s)^{-1} \neq 0$. -/
theorem sum_inv_pow_add_smul_ne_zero_of_le_card_sub_one {k s : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ Fintype.card F - 1) {x : Fin k → K} (hx : LinearIndependent F x) {y : K}
    (hy : y ∉ _root_.Submodule.span F (Set.range x)) :
    ∑ a : Fin k → F, ((y + ∑ j : Fin k, a j • x j) ^ s)⁻¹ ≠ 0 := by
  rw [sum_inv_pow_add_smul_eq_pow_of_le_card_sub_one hs1 hs2 hx hy,
    PaperLib.Matrix.frobeniusMooreSkipDet_zero]
  exact pow_ne_zero s (div_ne_zero
    (pow_ne_zero _ (linearIndependent_iff_frobeniusMooreDet_ne_zero.mp hx))
    (frobeniusMooreDet_cons_ne_zero hx hy))

/-- For any finite-dimensional $F$-subspace $E \subseteq K$, $y \in K \setminus E$, and
$1 \le s \le |F| - 1$, the affine coset reciprocal power sum
$\sum_{u \in E} ((y + u)^s)^{-1}$ is nonzero. -/
theorem sum_subspace_inv_pow_add_ne_zero (E : _root_.Submodule F K) [Module.Finite F E]
    [Fintype E] {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ Fintype.card F - 1) {y : K} (hy : y ∉ E) :
    ∑ u : E, ((y + (u : K)) ^ s)⁻¹ ≠ 0 := by
  let b : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  let x : Fin (Module.finrank F E) → K := fun j ↦ (b j : K)
  have hx : LinearIndependent F x :=
    (LinearMap.linearIndependent_iff E.subtype (_root_.Submodule.ker_subtype E)).mpr
      b.linearIndependent
  have hspan : _root_.Submodule.span F (Set.range x) = E := by
    have hmap := congrArg (_root_.Submodule.map E.subtype) b.span_eq
    rw [_root_.Submodule.map_span, ← Set.range_comp, _root_.Submodule.map_top,
      _root_.Submodule.range_subtype] at hmap
    exact hmap
  have hy_span : y ∉ _root_.Submodule.span F (Set.range x) := by rwa [hspan]
  have hsum_eq : (∑ u : E, ((y + (u : K)) ^ s)⁻¹) =
      ∑ a : Fin (Module.finrank F E) → F, ((y + ∑ j, a j • x j) ^ s)⁻¹ := by
    refine Fintype.sum_equiv b.equivFun.toEquiv _ _ fun u ↦ ?_
    rw [basis_coe_eq_sum_equivFun b u]; rfl
  rw [hsum_eq]
  exact sum_inv_pow_add_smul_ne_zero_of_le_card_sub_one hs1 hs2 hx hy_span

/-- Over a finite field extension $K / F$, for every $F$-subspace $E \subseteq K$,
$y \in K \setminus E$, and $1 \le s \le |F| - 1$,
$\sum_{u \in E} ((y + u)^s)^{-1} \neq 0$. -/
theorem sum_filter_mem_inv_pow_add_ne_zero [Fintype K] (E : _root_.Submodule F K)
    [DecidablePred (· ∈ E)] {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ Fintype.card F - 1) {y : K}
    (hy : y ∉ E) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), ((y + u) ^ s)⁻¹ ≠ 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Module.Finite F E := Module.Finite.of_basis (Module.Basis.ofVectorSpace F E)
  have hsum : (∑ u ∈ Finset.univ.filter (· ∈ E), ((y + u) ^ s)⁻¹) =
      ∑ u : E, ((y + (u : K)) ^ s)⁻¹ := by
    refine (Finset.sum_subtype _ (fun _ ↦ by simp) _).trans rfl
  rw [hsum]
  exact sum_subspace_inv_pow_add_ne_zero E hs1 hs2 hy

/-! #### Subspace Reciprocal Power-Sum Formula -/

/-- **Subspace reciprocal power-sum vanishing** ($1 \le s < |F| - 1$, full sum): for any tuple
$x : \mathrm{Fin}\, k \to K$ and $1 \le s < |F| - 1$,
$\sum_{a \in F^k} ((\sum_{j=0}^{k-1} a_j x_j)^s)^{-1} = 0$. -/
theorem sum_inv_pow_smul_eq_zero_of_lt {k s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < Fintype.card F - 1)
    (x : Fin k → K) :
    ∑ a : Fin k → F, ((∑ j : Fin k, a j • x j) ^ s)⁻¹ = 0 := by
  classical
  set S : K := ∑ a : Fin k → F, ((∑ j : Fin k, a j • x j) ^ s)⁻¹
  have hscale : ∀ c : F, c ≠ 0 → algebraMap F K (c ^ s) * S = S := by
    intro c hc
    let u : Fˣ := Units.mk0 c hc
    have hbij : S = ∑ a : Fin k → F, ((∑ j : Fin k, (c * a j) • x j) ^ s)⁻¹ := by
      refine (Fintype.sum_equiv (MulAction.toPerm u) _ _ fun a ↦ ?_).symm
      simp [u, Units.smul_def]
    have hpull : (∑ a : Fin k → F, ((∑ j : Fin k, (c * a j) • x j) ^ s)⁻¹) =
        (algebraMap F K (c ^ s))⁻¹ * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsmul : (∑ j : Fin k, (c * a j) • x j) = algebraMap F K c * ∑ j : Fin k, a j • x j := by
        rw [← Algebra.smul_def, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ mul_smul c (a j) (x j)
      rw [hsmul, mul_pow, mul_inv, map_pow]
    have hc_ne : algebraMap F K (c ^ s) ≠ 0 := by simp [hc]
    calc algebraMap F K (c ^ s) * S
        = algebraMap F K (c ^ s) * ((algebraMap F K (c ^ s))⁻¹ * S) := by
          conv_lhs => rw [hbij, hpull]
      _ = S := by rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  have hsum_zero : ∑ c : F, algebraMap F K (c ^ s) * S = 0 := by
    rw [← Finset.sum_mul, ← map_sum, _root_.FiniteField.sum_pow_lt_card_sub_one F s hs2, map_zero,
      zero_mul]
  have hsum_neg : ∑ c : F, algebraMap F K (c ^ s) * S = -S := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)),
      zero_pow (by omega), map_zero, zero_mul, zero_add]
    have hcongr : ∑ c ∈ Finset.univ.erase (0 : F), algebraMap F K (c ^ s) * S =
        ∑ _c ∈ Finset.univ.erase (0 : F), S :=
      Finset.sum_congr rfl fun c hc ↦ hscale c (Finset.mem_erase.mp hc).1
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [Nat.cast_sub hq1, cast_card_eq_zero_of_algebra F K, Nat.cast_one, zero_sub, neg_one_mul]
  exact neg_eq_zero.mp (hsum_neg.symm.trans hsum_zero)

/-- **Subspace reciprocal power-sum vanishing** ($1 \le s < |F| - 1$, nonzero coordinates): for any
tuple $x : \mathrm{Fin}\, k \to K$ and $1 \le s < |F| - 1$,
$\sum_{0 \neq a \in F^k} ((\sum_{j=0}^{k-1} a_j x_j)^s)^{-1} = 0$. -/
theorem sum_erase_zero_inv_pow_smul_eq_zero_of_lt [DecidableEq F] {k s : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s < Fintype.card F - 1) (x : Fin k → K) :
    ∑ a ∈ Finset.univ.erase (0 : Fin k → F), ((∑ j : Fin k, a j • x j) ^ s)⁻¹ = 0 := by
  have htot := sum_inv_pow_smul_eq_zero_of_lt hs1 hs2 x
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → F))] at htot
  have hz : ((∑ j : Fin k, (0 : Fin k → F) j • x j) ^ s)⁻¹ = 0 := by
    simp [zero_pow (by omega : s ≠ 0)]
  rwa [hz, zero_add] at htot

/-- For any finite-dimensional $F$-subspace $E \subseteq K$ and $1 \le s < |F| - 1$,
$\sum_{u \in E} (u^s)^{-1} = 0$ (where $(0^s)^{-1} = 0$). -/
theorem sum_subspace_inv_pow_eq_zero_of_lt (E : _root_.Submodule F K) [Module.Finite F E]
    [Fintype E] {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < Fintype.card F - 1) :
    ∑ u : E, ((u : K) ^ s)⁻¹ = 0 := by
  let b : Module.Basis (Fin (Module.finrank F E)) F E := Module.finBasis F E
  let x : Fin (Module.finrank F E) → K := fun j ↦ (b j : K)
  have hsum_eq : (∑ u : E, ((u : K) ^ s)⁻¹) =
      ∑ a : Fin (Module.finrank F E) → F, ((∑ j, a j • x j) ^ s)⁻¹ := by
    refine Fintype.sum_equiv b.equivFun.toEquiv _ _ fun u ↦ ?_
    rw [basis_coe_eq_sum_equivFun b u]; rfl
  rw [hsum_eq]
  exact sum_inv_pow_smul_eq_zero_of_lt hs1 hs2 x

/-- Over a finite field extension $K / F$, for any $F$-subspace $E \subseteq K$ and
$1 \le s < |F| - 1$, $\sum_{u \in E} (u^s)^{-1} = 0$. -/
theorem sum_filter_mem_inv_pow_eq_zero_of_lt [Fintype K] (E : _root_.Submodule F K)
    [DecidablePred (· ∈ E)] {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s < Fintype.card F - 1) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), (u ^ s)⁻¹ = 0 := by
  let _ : Fintype E := Fintype.ofFinite E
  have _ : Module.Finite F E := Module.Finite.of_basis (Module.Basis.ofVectorSpace F E)
  have hsum : (∑ u ∈ Finset.univ.filter (· ∈ E), (u ^ s)⁻¹) = ∑ u : E, ((u : K) ^ s)⁻¹ :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) _).trans rfl
  rw [hsum]
  exact sum_subspace_inv_pow_eq_zero_of_lt E hs1 hs2

/-- **Subspace reciprocal $(|F| - 1)$-st power-sum formula** (nonzero coordinates): for $1 \le k$
and any $F$-linearly independent tuple $x : \mathrm{Fin}\, k \to K$,
$$\sum_{0 \neq a \in F^k} \frac{1}{(\sum_{j=0}^{k-1} a_j x_j)^{|F| - 1}} =
  -\frac{\Delta_{|F|, 1}(x)}{\Delta_{|F|}(x)^{|F|}}.$$ -/
theorem sum_erase_zero_inv_pow_card_sub_one_eq [DecidableEq F] {k : ℕ} (hk : 1 ≤ k)
    {x : Fin k → K} (hx : LinearIndependent F x) :
    ∑ a ∈ Finset.univ.erase (0 : Fin k → F),
        ((∑ j : Fin k, a j • x j) ^ (Fintype.card F - 1))⁻¹ =
      -PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) ⟨1, by omega⟩ x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x ^ Fintype.card F := by
  set q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let S₀ : Finset (Fin k → F) := Finset.univ.erase 0
  let v : (Fin k → F) → K := fun a ↦ ∑ j : Fin k, a j • x j
  have hv_ne : ∀ a ∈ S₀, v a ≠ 0 := fun a ha h0 ↦
    (Finset.mem_erase.mp ha).1 (funext (Fintype.linearIndependent_iff.mp hx a h0))
  let Δx : K := _root_.Matrix.frobeniusMooreDet q x
  let Δs : Fin (k + 1) → K := fun i ↦ PaperLib.Matrix.frobeniusMooreSkipDet q i x
  have hΔs0 : Δs 0 = Δx ^ q := PaperLib.Matrix.frobeniusMooreSkipDet_zero x
  have hΔs0_ne : Δs 0 ≠ 0 :=
    hΔs0 ▸ pow_ne_zero q (linearIndependent_iff_frobeniusMooreDet_ne_zero.mp hx)
  let Mpoly : K[X] := ∑ i : Fin (k + 1),
    Polynomial.C ((-1 : K) ^ (i : ℕ) * (-1 : K) ^ (q ^ (i : ℕ) - 1) * Δs i) *
      Polynomial.X ^ (q ^ (i : ℕ) - 1)
  have hHM : (∏ a ∈ S₀, (Polynomial.C (v a) - Polynomial.X)) *
      Polynomial.C ((-1 : K) ^ k * Δx) = Mpoly := by
    have hnegX_pow : ∀ n : ℕ, (-Polynomial.X : K[X]) ^ n =
        Polynomial.C ((-1 : K) ^ n) * Polynomial.X ^ n := fun n ↦ by
      rw [show (-Polynomial.X : K[X]) = Polynomial.C (-1) * Polynomial.X by simp, mul_pow,
        ← Polynomial.C_pow]
    have hprod := PaperLib.Matrix.prod_add_smul_mul_frobeniusMooreDet (F := F) (R := K[X])
      (-Polynomial.X) (fun j ↦ Polynomial.C (x j))
    have hL : (∏ a : Fin k → F, (-Polynomial.X + ∑ j : Fin k, a j • Polynomial.C (x j))) =
        (-Polynomial.X) * ∏ a ∈ S₀, (Polynomial.C (v a) - Polynomial.X) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → F))]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun a _ ↦ ?_
        have hsmul : (∑ j : Fin k, a j • Polynomial.C (x j)) = Polynomial.C (v a) := by
          dsimp only [v]; rw [map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Polynomial.smul_C (a j) (x j)
        rw [hsmul, neg_add_eq_sub]
    have hL2 : _root_.Matrix.frobeniusMooreDet q (fun j ↦ Polynomial.C (x j)) = Polynomial.C Δx :=
      (ringHom_map_frobeniusMooreDet Polynomial.C q x).symm
    have hR : _root_.Matrix.frobeniusMooreDet q
        (Fin.cons (-Polynomial.X) fun j ↦ Polynomial.C (x j)) = (-Polynomial.X) * Mpoly := by
      rw [PaperLib.Matrix.frobeniusMooreDet_cons]
      dsimp only [Mpoly]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hskip := (PaperLib.RingHom.map_frobeniusMooreSkipDet Polynomial.C q i x).symm
      have hqi : 1 ≤ q ^ (i : ℕ) := Nat.one_le_pow _ _ (by omega)
      have hpow : (-Polynomial.X : K[X]) ^ (q ^ (i : ℕ)) = (-Polynomial.X) *
          (Polynomial.C ((-1 : K) ^ (q ^ (i : ℕ) - 1)) * Polynomial.X ^ (q ^ (i : ℕ) - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hqi, pow_succ', hnegX_pow]
      rw [hskip, hpow]; simp only [map_mul, map_pow, map_neg, map_one]; ring
    rw [hL, hL2, hR] at hprod
    have hsq : (-1 : K[X]) ^ k * (-1 : K[X]) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have hX_eq : (-Polynomial.X) * ((∏ a ∈ S₀, (Polynomial.C (v a) - Polynomial.X)) *
        Polynomial.C ((-1 : K) ^ k * Δx)) = (-Polynomial.X) * Mpoly := by
      rw [show Polynomial.C ((-1 : K) ^ k * Δx) = (-1 : K[X]) ^ k * Polynomial.C Δx by simp]
      linear_combination (norm := ring_nf) (-1 : K[X]) ^ k * hprod + (-Polynomial.X) * Mpoly * hsq
    exact mul_left_cancel₀ (neg_ne_zero.mpr Polynomial.X_ne_zero) hX_eq
  let ι : K[X] →+* PowerSeries K := Polynomial.coeToPowerSeries.ringHom
  let Aps : PowerSeries K := ∑ a ∈ S₀, (PowerSeries.C (v a) - PowerSeries.X)⁻¹
  have hAM : Aps * ι Mpoly = -ι (Polynomial.derivative Mpoly) :=
    sum_inv_C_sub_X_mul_eq_neg_derivative S₀ v hv_ne ((-1 : K) ^ k * Δx) Mpoly hHM
  have hM_coeff_lt : ∀ m : ℕ, m < q - 1 → Mpoly.coeff m = if m = 0 then Δs 0 else 0 := by
    intro m hm; dsimp only [Mpoly]; rw [Polynomial.finsetSum_coeff]
    by_cases hm0 : m = 0
    · subst hm0
      rw [ite_eq_left rfl, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi0
        have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
        have hpow_ge : q ≤ q ^ (i : ℕ) := by simpa using Nat.pow_le_pow_right (by omega) hi1
        have hexp_ne : q ^ (i : ℕ) - 1 ≠ 0 := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hexp_ne.symm, mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ 0))
    · rw [ite_eq_right hm0]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hexp_ne : m ≠ q ^ (i : ℕ) - 1 := by
        by_cases hi0 : (i : ℕ) = 0
        · rw [hi0, pow_zero]; exact hm0
        · have hi1 : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero hi0
          have hpow_ge : q ≤ q ^ (i : ℕ) := by simpa using Nat.pow_le_pow_right (by omega) hi1
          omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hexp_ne, mul_zero]
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  have hM_coeff_q1 : Mpoly.coeff (q - 1) = -Δs i₁ := by
    dsimp only [Mpoly]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i₁]
    · have hneg1_pow : (-1 : K) ^ (q - 1) = 1 := by
        have hF : (-1 : F) ^ (q - 1) = 1 :=
          _root_.FiniteField.pow_card_sub_one_eq_one (-1 : F) (neg_ne_zero.mpr one_ne_zero)
        simpa using congrArg (algebraMap F K) hF
      simp only [i₁, pow_one, hneg1_pow, mul_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow_self, neg_one_mul]
    · intro i _ hi_ne
      have hexp_ne : q - 1 ≠ q ^ (i : ℕ) - 1 := by
        rcases i with ⟨iv, hiv⟩
        rcases iv with _ | _ | iv'
        · simp; omega
        · exact False.elim (hi_ne rfl)
        · have hgt : q ^ 1 < q ^ (iv' + 1 + 1) :=
            Nat.pow_lt_pow_right hq (by omega : 1 < iv' + 1 + 1)
          simp only [pow_one] at hgt ⊢; omega
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hexp_ne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i₁))
  have hcoeff_AM : PowerSeries.coeff (q - 2) (Aps * ι Mpoly) =
      PowerSeries.coeff (q - 2) Aps * Δs 0 := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (q - 2, 0)]
    · dsimp only [ι]
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        hM_coeff_lt 0 (by omega), ite_eq_left rfl]
    · rintro ⟨p₁, p₂⟩ hp hp_ne
      have hp_sum : p₁ + p₂ = q - 2 := Finset.mem_antidiagonal.mp hp
      have hp₂_ne : p₂ ≠ 0 := fun h0 ↦ hp_ne (Prod.ext (by omega) h0)
      dsimp only [ι]
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
        hM_coeff_lt p₂ (by omega), ite_eq_right hp₂_ne, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr (add_zero (q - 2))))
  have hcoeff_der : PowerSeries.coeff (q - 2) (-ι (Polynomial.derivative Mpoly)) = -Δs i₁ := by
    dsimp only [ι]
    rw [map_neg, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    have hq2 : q - 2 + 1 = q - 1 := by omega
    have hcast : ((q - 2 : ℕ) : K) + 1 = -1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, hq2, Nat.cast_sub (by omega : 1 ≤ q),
        cast_card_eq_zero_of_algebra F K, Nat.cast_one, zero_sub]
    rw [Polynomial.coeff_derivative, hq2, hM_coeff_q1, hcast]; ring
  have hA_coeff : PowerSeries.coeff (q - 2) Aps = -Δs i₁ / Δs 0 := by
    rw [eq_div_iff hΔs0_ne, ← hcoeff_AM, hAM, hcoeff_der]
  have hA_lhs : PowerSeries.coeff (q - 2) Aps = ∑ a ∈ S₀, ((v a) ^ (q - 1))⁻¹ := by
    dsimp only [Aps]; rw [map_sum]
    have hq2 : q - 2 + 1 = q - 1 := by omega
    exact Finset.sum_congr rfl fun a ha ↦ by rw [coeff_inv_C_sub_X (hv_ne a ha) (q - 2), hq2]
  rw [← hA_lhs, hA_coeff, hΔs0]

/-- **Subspace reciprocal $(|F| - 1)$-st power-sum formula** (full sum, with
$(0^{|F| - 1})^{-1} = 0$): for $1 \le k$ and any $F$-linearly independent tuple
$x : \mathrm{Fin}\, k \to K$,
$$\sum_{a \in F^k} \frac{1}{(\sum_{j=0}^{k-1} a_j x_j)^{|F| - 1}} =
  -\frac{\Delta_{|F|, 1}(x)}{\Delta_{|F|}(x)^{|F|}}.$$ -/
theorem sum_inv_pow_card_sub_one_smul_eq {k : ℕ} (hk : 1 ≤ k) {x : Fin k → K}
    (hx : LinearIndependent F x) :
    ∑ a : Fin k → F, ((∑ j : Fin k, a j • x j) ^ (Fintype.card F - 1))⁻¹ =
      -PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) ⟨1, by omega⟩ x /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) x ^ Fintype.card F := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin k → F))]
  have hz : ((∑ j : Fin k, (0 : Fin k → F) j • x j) ^ (Fintype.card F - 1))⁻¹ = 0 := by
    simp [zero_pow (by omega : Fintype.card F - 1 ≠ 0)]
  rw [hz, zero_add]
  exact sum_erase_zero_inv_pow_card_sub_one_eq hk hx

/-- Basis formula for the $(|F| - 1)$-st reciprocal power sum over a $k$-dimensional $F$-subspace
$E \subseteq K$ ($1 \le k$):
$\sum_{u \in E} (u^{|F| - 1})^{-1} = -\Delta_{|F|, 1}(b) / \Delta_{|F|}(b)^{|F|}$. -/
theorem sum_subspace_inv_pow_card_sub_one_eq_of_basis (E : _root_.Submodule F K) [Fintype E]
    {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin k) F E) :
    ∑ u : E, ((u : K) ^ (Fintype.card F - 1))⁻¹ =
      -PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) ⟨1, by omega⟩ (fun j ↦ (b j : K)) /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (fun j ↦ (b j : K)) ^ Fintype.card F := by
  let x : Fin k → K := fun j ↦ (b j : K)
  have hx : LinearIndependent F x :=
    (LinearMap.linearIndependent_iff E.subtype (_root_.Submodule.ker_subtype E)).mpr
      b.linearIndependent
  have hsum_eq : (∑ u : E, ((u : K) ^ (Fintype.card F - 1))⁻¹) =
      ∑ a : Fin k → F, ((∑ j : Fin k, a j • x j) ^ (Fintype.card F - 1))⁻¹ := by
    refine Fintype.sum_equiv b.equivFun.toEquiv _ _ fun u ↦ ?_
    rw [basis_coe_eq_sum_equivFun b u]; rfl
  rw [hsum_eq]
  exact sum_inv_pow_card_sub_one_smul_eq hk hx

/-- Over a finite field extension $K / F$, for any $F$-subspace $E \subseteq K$ with $F$-basis
$b : \mathrm{Fin}\, k \to E$ ($1 \le k$),
$\sum_{u \in E} (u^{|F| - 1})^{-1} = -\Delta_{|F|, 1}(b) / \Delta_{|F|}(b)^{|F|}$. -/
theorem sum_filter_mem_inv_pow_card_sub_one_eq_of_basis [Fintype K] (E : _root_.Submodule F K)
    [DecidablePred (· ∈ E)] {k : ℕ} (hk : 1 ≤ k) (b : Module.Basis (Fin k) F E) :
    ∑ u ∈ Finset.univ.filter (· ∈ E), (u ^ (Fintype.card F - 1))⁻¹ =
      -PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) ⟨1, by omega⟩ (fun j ↦ (b j : K)) /
        _root_.Matrix.frobeniusMooreDet (Fintype.card F) (fun j ↦ (b j : K)) ^ Fintype.card F := by
  let _ : Fintype E := Fintype.ofFinite E
  have hsum : (∑ u ∈ Finset.univ.filter (· ∈ E), (u ^ (Fintype.card F - 1))⁻¹) =
      ∑ u : E, ((u : K) ^ (Fintype.card F - 1))⁻¹ :=
    (Finset.sum_subtype _ (fun _ ↦ by simp) _).trans rfl
  rw [hsum]
  exact sum_subspace_inv_pow_card_sub_one_eq_of_basis E hk b

/-- Vanishing criterion for the $(|F| - 1)$-st reciprocal power sum on $\mathrm{span}_F(x)$: for
$1 \le k$ and $F$-linearly independent $x : \mathrm{Fin}\, k \to K$,
$\sum_{a \in F^k} ((\sum_j a_j x_j)^{|F| - 1})^{-1} = 0$ holds if and only if
$\Delta_{|F|, 1}(x) = 0$. -/
theorem sum_inv_pow_card_sub_one_smul_eq_zero_iff {k : ℕ} (hk : 1 ≤ k) {x : Fin k → K}
    (hx : LinearIndependent F x) :
    ∑ a : Fin k → F, ((∑ j : Fin k, a j • x j) ^ (Fintype.card F - 1))⁻¹ = 0 ↔
      PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) ⟨1, by omega⟩ x = 0 := by
  rw [sum_inv_pow_card_sub_one_smul_eq hk hx, div_eq_zero_iff, neg_eq_zero]
  have hne : _root_.Matrix.frobeniusMooreDet (Fintype.card F) x ^ Fintype.card F ≠ 0 :=
    pow_ne_zero _ (linearIndependent_iff_frobeniusMooreDet_ne_zero.mp hx)
  exact ⟨fun h ↦ h.resolve_right hne, Or.inl⟩

end CarlitzMain

/-- Universal rational-function version of Carlitz's reciprocal power-sum formula over
$\mathrm{Frac}(F[X_0, \dots, X_k])$ with $Y = X_0$ and $x_j = X_{j + 1}$. -/
theorem carlitz_sum_inv_pow_succ_fractionRing_eq (F : Type*) [Field F] [Fintype F] (k l : ℕ) :
    let K := FractionRing (_root_.MvPolynomial (Fin (k + 1)) F)
    let Y : K := algebraMap (_root_.MvPolynomial (Fin (k + 1)) F) K (_root_.MvPolynomial.X 0)
    let x : Fin k → K :=
      fun j ↦ algebraMap (_root_.MvPolynomial (Fin (k + 1)) F) K (_root_.MvPolynomial.X j.succ)
    ∑ a : Fin k → F, ((Y + ∑ j : Fin k, a j • x j) ^ (l + 1))⁻¹ =
      (PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) 0 x /
          _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons Y x)) *
        ∑ m ∈ carlitzIndexFinset (Fintype.card F) k l,
          (Nat.multinomial Finset.univ m : K) *
            ∏ i : Fin (k + 1),
              ((-1 : K) ^ (i : ℕ) * PaperLib.Matrix.frobeniusMooreSkipDet (Fintype.card F) i x /
                _root_.Matrix.frobeniusMooreDet (Fintype.card F) (Fin.cons Y x)) ^ m i := by
  intro K Y x
  have hli_all := linearIndependent_algebraMap_X F (k + 1)
  have hx : LinearIndependent F x := hli_all.comp Fin.succ (Fin.succ_injective k)
  have hy : Y ∉ _root_.Submodule.span F (Set.range x) := by
    have hnot := hli_all.notMem_span_image (s := Set.range (Fin.succ (n := k))) (x := 0) (by simp)
    rwa [← Set.range_comp] at hnot
  exact carlitz_sum_inv_pow_succ_eq hx hy l

/-! ### 4. Concrete Non-Vacuity Evaluations over $\mathbb{F}_3$ and $\mathbb{F}_9$ -/

/-- Concrete evaluation over $\mathbb{F}_3$ ($k = 1$, $q = 3$, $s = 2 = q - 1$): the reciprocal
square sum on $\mathbb{F}_3$ equals $2 = -1 \in \mathbb{F}_3$, matching
$-\Delta_{3, 1}(1) / \Delta_3(1)^3$. -/
theorem sum_inv_pow_two_zmod_three_singleton :
    ∑ a ∈ Finset.univ.erase (0 : Fin 1 → ZMod 3),
      ((∑ j : Fin 1, a j • (![1] : Fin 1 → ZMod 3) j) ^ 2)⁻¹ = (2 : ZMod 3) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hli : LinearIndependent (ZMod 3) (![1] : Fin 1 → ZMod 3) :=
    Fintype.linearIndependent_iff.mpr fun v hv i ↦ by
      fin_cases i; simpa using hv
  have h := sum_erase_zero_inv_pow_card_sub_one_eq (F := ZMod 3) (K := ZMod 3) (k := 1)
    (by omega) hli
  have hdet : _root_.Matrix.frobeniusMooreDet 3 (![1] : Fin 1 → ZMod 3) = 1 := by
    rw [_root_.Matrix.frobeniusMooreDet_def, _root_.Matrix.det_unique]
    simp
  have hskip : PaperLib.Matrix.frobeniusMooreSkipDet 3 (1 : Fin 2) (![1] : Fin 1 → ZMod 3) = 1 := by
    simpa using (PaperLib.Matrix.frobeniusMooreSkipDet_last 3 (![1] : Fin 1 → ZMod 3)).trans hdet
  rw [ZMod.card, show 3 - 1 = 2 from rfl] at h
  refine h.trans ?_
  rw [hdet, show (⟨1, _⟩ : Fin 2) = 1 from rfl, hskip, one_pow, div_one]
  rfl

/- Concrete intended-domain non-vacuity check over $\mathbb{F}_9 / \mathbb{F}_3$: there exist an
$\mathbb{F}_3$-linearly independent tuple $x : \mathrm{Fin}\, 1 \to \mathbb{F}_9$ and an affine
shift $y \in \mathbb{F}_9 \setminus \mathrm{span}_{\mathbb{F}_3}(x)$ satisfying all hypotheses
of Carlitz's reciprocal power-sum theorems with nonzero reciprocal square sum. -/
example :
    Nat.card (GaloisField 3 2) = 9 ∧
      ∃ (x : Fin 1 → GaloisField 3 2) (y : GaloisField 3 2),
        LinearIndependent (ZMod 3) x ∧
        y ∉ _root_.Submodule.span (ZMod 3) (Set.range x) ∧
        ∑ a : Fin 1 → ZMod 3, ((y + ∑ j : Fin 1, a j • x j) ^ 2)⁻¹ ≠ 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Nat.card (GaloisField 3 2) = 9 := by
    rw [GaloisField.card 3 2 (by decide)]
    norm_num
  have hcardK : Fintype.card (GaloisField 3 2) = 9 := by
    rwa [← Nat.card_eq_fintype_card]
  let x : Fin 1 → GaloisField 3 2 := ![1]
  have hx : LinearIndependent (ZMod 3) x :=
    Fintype.linearIndependent_iff.mpr fun v hv i ↦ by
      fin_cases i; simpa [x] using hv
  let E : _root_.Submodule (ZMod 3) (GaloisField 3 2) :=
    _root_.Submodule.span (ZMod 3) (Set.range x)
  have _ : Module.Finite (ZMod 3) E := Module.Finite.span_of_finite (ZMod 3) (Set.finite_range x)
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 3 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := E), ZMod.card, finrank_span_eq_card hx,
      Fintype.card_fin, pow_one]
  have hex_y : ∃ y : GaloisField 3 2, y ∉ E := by
    by_contra! hall
    have hle : Fintype.card (GaloisField 3 2) ≤ Fintype.card E :=
      Fintype.card_le_of_injective (fun z : GaloisField 3 2 ↦ (⟨z, hall z⟩ : E)) fun _ _ h ↦
        congrArg Subtype.val h
    omega
  obtain ⟨y, hy⟩ := hex_y
  refine ⟨hcard, x, y, hx, hy, ?_⟩
  exact sum_inv_pow_add_smul_ne_zero_of_le_card_sub_one (F := ZMod 3) (by decide)
    (by simp [ZMod.card]) hx hy

end PaperLib.FiniteField
end

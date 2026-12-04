/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PolynomialIdentity.AltRazmyslovCramer
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import PaperLib.Algebra.CentralSimple.ReducedCharpoly
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Characteristic-Free Capelli–Cayley–Hamilton Identities and Trace Rings of Prime PI-Rings

This module develops the characteristic-free Capelli–Cayley–Hamilton theory of Razmyslov (1974),
Braun (1984, §3), and Zubrilin (1995), together with the textbook treatment of trace rings of prime
`PI`-rings in Rowen (1980, Chapter 1) and McConnell–Robson (2001, §13.7). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `alternatingZubrilin`, `zubrilinLeft`, `zubrilinRight`,
  `altRazmyslovZubrilinLeft`, `altRazmyslovZubrilinRight`
* `primeReducedCharpoly`, `primeLeftCharpoly`, `primeLeftCharpolyCoeff`
* `leftTraceCenter`, `leftTraceRing`, `reducedTraceCenter`, `reducedTraceRing`

## Main results

* `charpoly_mulLeft_matrix_eq_charpoly_pow`, `charpoly_mulRight_matrix_eq_charpoly_pow`,
  `alternatingZubrilin_eq_coeff_charpoly_smul`
* `zubrilinRight_cayleyHamilton`, `zubrilinLeft_cayleyHamilton`,
  `capelliEval_snoc_eq`, `capelliEval_cons_eq`, `capelli_cramer_right`, `capelli_cramer_left`,
  `capelli_zubrilinRight_cayleyHamilton`, `capelli_zubrilinLeft_cayleyHamilton`
* `altRazmyslov_cramer_left_of_satisfiesMatrixMultilinearIdentities`,
  `altRazmyslov_zubrilinRight_cayleyHamilton`, `altRazmyslov_zubrilinLeft_cayleyHamilton`,
  `altRazmyslovZubrilinLeft_matrix`, `altRazmyslovZubrilinRight_matrix`
* `monic_primeReducedCharpoly`, `natDegree_primeReducedCharpoly`, `aeval_primeReducedCharpoly`,
  `primeLeftCharpoly_eq_charpoly_mulLeft`, `aeval_primeLeftCharpoly`,
  `altRazmyslovZubrilinLeft_primeRing`, `altRazmyslovZubrilinRight_primeRing`,
  `leftTraceRing_le_reducedTraceRing`, `altRazmyslovCenterIdeal_mul_leftTraceCenter_le`,
  `altRazmyslovCenterIdeal_mul_leftTraceRing_le`,
  `isIntegral_primeReducedCharpoly_coeff_leftTraceCenter`,
  `isIntegral_primeReducedCharpoly_coeff_of_isIntegral`

## References

* Yu. P. Razmyslov, *Trace identities of full matrix algebras over a field of characteristic zero*,
  Math. USSR-Izv. 8 (1974), 727–760. DOI: `10.1070/im1974v008n04abeh002126`.
* L. H. Rowen, *Polynomial Identities in Ring Theory*, Pure and Applied Mathematics, vol. 84,
  Academic Press, New York, 1980, Chapter 1. DOI: `10.1016/s0079-8169(08)x6032-5`.
* A. Braun, *The nilpotency of the radical in a finitely generated PI ring*, J. Algebra 89 (1984),
  375–396, §3. DOI: `10.1016/0021-8693(84)90224-2`.
* K. A. Zubrilin, *Algebras that satisfy Capelli identities*, Sb. Math. 186 (1995), 359–370.
  DOI: `10.1070/sm1995v186n03abeh000020`.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics, vol. 30, Amer. Math. Soc., Providence, RI, 2001, §13.7.
  DOI: `10.1090/gsm/030`.
* A. Giambruno and M. Zaicev, *Polynomial Identities and Asymptotic Methods*, Mathematical Surveys
  and Monographs, vol. 122, Amer. Math. Soc., Providence, RI, 2005.
  DOI: `10.1090/surv/122`.
-/

public section

open Polynomial
open scoped Kronecker Matrix

namespace PaperLib.RingTheory.PolynomialIdentity

universe u

/-! ### 1. Matrix Regular Characteristic Polynomials and Alternating Zubrilin Operators -/

section MatrixRegularAndAlternating

private lemma stdBasis_repr_apply {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) :
    (Matrix.stdBasis R (Fin n) (Fin n)).repr X p = X p.1 p.2 := by simp [Matrix.stdBasis]

/-- **Left-multiplication characteristic polynomial on matrix rings**: over any commutative ring
`R`, `(LinearMap.mulLeft R M).charpoly = M.charpoly ^ n`. -/
theorem charpoly_mulLeft_matrix_eq_charpoly_pow {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (LinearMap.mulLeft R M).charpoly = M.charpoly ^ n := by
  have hmat : LinearMap.toMatrix (Matrix.stdBasis R (Fin n) (Fin n))
      (Matrix.stdBasis R (Fin n) (Fin n)) (LinearMap.mulLeft R M) =
      M ⊗ₖ (1 : Matrix (Fin n) (Fin n) R) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, LinearMap.mulLeft_apply,
      stdBasis_repr_apply, Matrix.kronecker_apply, Matrix.one_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulLeft R M) (Matrix.stdBasis R (Fin n) (Fin n)),
    hmat, Matrix.charpoly_kronecker_one, Fintype.card_fin]

/-- **Right-multiplication characteristic polynomial on matrix rings**: over any commutative ring
`R`, `(LinearMap.mulRight R M).charpoly = M.charpoly ^ n`. -/
theorem charpoly_mulRight_matrix_eq_charpoly_pow {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : (LinearMap.mulRight R M).charpoly = M.charpoly ^ n := by
  have hmat : LinearMap.toMatrix (Matrix.stdBasis R (Fin n) (Fin n))
      (Matrix.stdBasis R (Fin n) (Fin n)) (LinearMap.mulRight R M) =
      (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Mᵀ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single, LinearMap.mulRight_apply,
      stdBasis_repr_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.transpose_apply]
    simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul]
    by_cases hi : i₁ = i₂
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulRight R M) (Matrix.stdBasis R (Fin n) (Fin n)),
    hmat, Matrix.charpoly_one_kronecker, Matrix.charpoly_transpose, Fintype.card_fin]

/-- The `k`-th alternating Zubrilin operator associated to `F` and `T`. -/
def alternatingZubrilin {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {m : ℕ} (F : AlternatingMap R V W (Fin m))
    (T : V →ₗ[R] V) (x : Fin m → V) (k : ℕ) : W :=
  ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, F (fun i ↦ if i ∈ J then T (x i) else x i)

/-- Definitional expansion of `alternatingZubrilin`. -/
theorem alternatingZubrilin_def {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {m : ℕ} (F : AlternatingMap R V W (Fin m))
    (T : V →ₗ[R] V) (x : Fin m → V) (k : ℕ) : alternatingZubrilin F T x k =
      ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        F (fun i ↦ if i ∈ J then T (x i) else x i) := by unfold alternatingZubrilin; rfl

/-- At `k = 0`, `alternatingZubrilin F T x 0 = F x`. -/
@[simp] theorem alternatingZubrilin_zero {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {m : ℕ} (F : AlternatingMap R V W (Fin m))
    (T : V →ₗ[R] V) (x : Fin m → V) : alternatingZubrilin F T x 0 = F x := by
  simp [alternatingZubrilin_def]

/-- For `k > m`, `alternatingZubrilin F T x k = 0`. -/
theorem alternatingZubrilin_of_gt {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {m : ℕ} (F : AlternatingMap R V W (Fin m))
    (T : V →ₗ[R] V) (x : Fin m → V) {k : ℕ} (hk : m < k) :
    alternatingZubrilin F T x k = 0 := by
  simp [alternatingZubrilin_def,
    (Finset.powersetCard_eq_empty (s := (Finset.univ : Finset (Fin m)))).mpr (by simpa using hk)]

private lemma alternatingMap_eq_det_toMatrix_smul {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {m : ℕ}
    (b : Module.Basis (Fin m) R V) (F : AlternatingMap R V W (Fin m)) (y : Fin m → V) :
    F y = (b.toMatrix y).det • F b := by
  have hy : y = fun j ↦ ∑ i : Fin m, (b.toMatrix y i j) • b i :=
    funext fun j ↦ by simp [Module.Basis.toMatrix_apply]
  conv_lhs => rw [hy]
  change F.toMultilinearMap (fun j ↦ ∑ i ∈ Finset.univ, b.toMatrix y i j • b i) = _
  rw [MultilinearMap.map_sum_finset,
    show Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin m))) = Finset.univ by
      ext r; simp, Matrix.det_apply, Finset.sum_smul]
  simp_rw [show ∀ r : Fin m → Fin m, F.toMultilinearMap (fun j ↦ b.toMatrix y (r j) j • b (r j)) =
      (∏ j : Fin m, b.toMatrix y (r j) j) • F (b ∘ r) from
    fun r ↦ F.map_smul_univ (fun j ↦ b.toMatrix y (r j) j) (b ∘ r)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin m → Fin m ↦ Function.Injective r)]
  have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin m → Fin m ↦ ¬Function.Injective r),
      (∏ j : Fin m, b.toMatrix y (r j) j) • F (b ∘ r) = 0 := Finset.sum_eq_zero fun r hr ↦ by
    have hnot : ¬Function.Injective r := (Finset.mem_filter.mp hr).2
    rw [Function.Injective] at hnot; push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    rw [F.map_eq_zero_of_eq (b ∘ r) (congrArg b hij) hne, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun r hr ↦ Equiv.ofBijective r (Finite.injective_iff_bijective.mp
      (Finset.mem_filter.mp hr).2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ funext fun j ↦ congrArg (fun σ : Equiv.Perm (Fin m) ↦ σ j) h)
    (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩, by ext j; rfl⟩)
    fun r hr ↦ ?_
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective r
    (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hr).2)
  change (∏ j : Fin m, b.toMatrix y (σ j) j) • F (b ∘ σ) =
    (Equiv.Perm.sign σ • ∏ j : Fin m, b.toMatrix y (σ j) j) • F b
  rw [F.map_perm, Units.smul_def, Units.smul_def, smul_comm, ← smul_assoc]

private lemma det_add_cols {S : Type*} [CommRing S] {m : ℕ} (P Q : Matrix (Fin m) (Fin m) S) :
    (P + Q).det =
      ∑ J : Finset (Fin m), (Matrix.of fun i j ↦ if j ∈ J then Q i j else P i j).det := by
  simp only [Matrix.det_apply, Matrix.add_apply, Matrix.of_apply]
  have hprod : ∀ σ : Equiv.Perm (Fin m), ∏ j : Fin m, (P (σ j) j + Q (σ j) j) =
      ∑ J : Finset (Fin m), ∏ j : Fin m, if j ∈ J then Q (σ j) j else P (σ j) j := fun σ ↦ by
    rw [Finset.prod_congr rfl (fun j _ ↦ add_comm (P (σ j) j) (Q (σ j) j)), Finset.prod_add]
    refine Finset.sum_bij (fun J _ ↦ J) (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ h)
      (fun J _ ↦ ⟨J, Finset.mem_powerset.mpr (Finset.subset_univ _), rfl⟩) fun J _ ↦ ?_
    rw [Finset.prod_ite]
    exact congrArg₂ (· * ·) (Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl)
      (Finset.prod_congr (by ext j; simp) fun _ _ ↦ rfl)
  simp_rw [hprod, Finset.smul_sum]; rw [Finset.sum_comm]

private lemma det_charmatrix_mul_coeff {R : Type*} [CommRing R] {m : ℕ}
    (A M : Matrix (Fin m) (Fin m) R) {k : ℕ} (hk : k ≤ m) :
    (-1 : R) ^ k * ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det =
      A.charpoly.coeff (m - k) * M.det := by
  let P : Matrix (Fin m) (Fin m) R[X] := Matrix.of fun i j ↦ X * C (M i j)
  let Q : Matrix (Fin m) (Fin m) R[X] := Matrix.of fun i j ↦ -C ((A * M) i j)
  have hPQ : A.charmatrix * M.map C = P + Q := Matrix.ext fun i j ↦ by
    rw [Matrix.charmatrix, Matrix.sub_mul, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_mul, show C.mapMatrix A = A.map C from rfl, ← Matrix.map_mul,
      Matrix.map_apply, Matrix.map_apply, Matrix.add_apply]
    simp only [P, Q, Matrix.of_apply]
    ring
  have hdet_lhs : (A.charmatrix * M.map C).det = A.charpoly * C M.det := by
    rw [Matrix.det_mul, Matrix.charpoly, show M.map C = C.mapMatrix M from rfl, RingHom.map_det]
  have hdet_J : ∀ J : Finset (Fin m),
      (Matrix.of fun i j ↦ if j ∈ J then Q i j else P i j).det =
        (-1 : R[X]) ^ J.card * X ^ (m - J.card) *
          C (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det := fun J ↦ by
    rw [RingHom.map_det C (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j),
      Matrix.det_apply, Matrix.det_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.of_apply, P, Q, Units.smul_def, zsmul_eq_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply]
    have hsplit : (∏ j : Fin m, if j ∈ J then -C ((A * M) (σ j) j) else X * C (M (σ j) j)) =
        (∏ j : Fin m, if j ∈ J then (-1 : R[X]) else X) *
          ∏ j : Fin m, C (if j ∈ J then (A * M) (σ j) j else M (σ j) j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ by by_cases hj : j ∈ J <;> simp [hj]
    have hpow : (∏ j : Fin m, if j ∈ J then (-1 : R[X]) else X) =
        (-1 : R[X]) ^ J.card * X ^ (m - J.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const,
        show (Finset.filter (· ∈ J) Finset.univ).card = J.card by convert rfl; ext j; simp,
        show (Finset.filter (· ∉ J) (Finset.univ : Finset (Fin m))).card = m - J.card by
          rw [show Finset.filter (· ∉ J) (Finset.univ : Finset (Fin m)) = Jᶜ by ext j; simp,
            Finset.card_compl, Fintype.card_fin]]
    rw [hsplit, hpow]
    ring
  have hpoly : A.charpoly * C M.det =
      ∑ J : Finset (Fin m), (-1 : R[X]) ^ J.card * X ^ (m - J.card) *
        C (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det := by
    rw [← hdet_lhs, hPQ, det_add_cols]
    exact Finset.sum_congr rfl fun J _ ↦ hdet_J J
  have hcoeff := congrArg (Polynomial.lcoeff R (m - k)) hpoly
  rw [map_sum] at hcoeff
  change (A.charpoly * C M.det).coeff (m - k) =
    ∑ J : Finset (Fin m),
      ((-1 : R[X]) ^ J.card * X ^ (m - J.card) *
        C (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det).coeff (m - k) at hcoeff
  rw [Polynomial.coeff_mul_C] at hcoeff
  have hterm : ∀ J : Finset (Fin m),
      ((-1 : R[X]) ^ J.card * X ^ (m - J.card) *
        C (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det).coeff (m - k) =
      if J.card = k then
        (-1 : R) ^ k * (Matrix.of fun i j ↦ if j ∈ J then (A * M) i j else M i j).det
      else 0 := fun J ↦ by
    have hJle : J.card ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ J
    have hneg : (-1 : R[X]) ^ J.card = C ((-1 : R) ^ J.card) := by simp
    rw [hneg, mul_comm (C ((-1 : R) ^ J.card)) (X ^ (m - J.card)), mul_assoc, ← map_mul,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
    by_cases hJk : J.card = k
    · subst hJk; simp
    · by_cases hle : m - J.card ≤ m - k
      · have hpos : m - k - (m - J.card) ≠ 0 := by omega
        simp [hle, hpos, hJk]
      · simp [hle, hJk]
  simp_rw [hterm] at hcoeff
  rw [← Finset.sum_filter, ← Finset.powerset_univ, ← Finset.powersetCard_eq_filter,
    ← Finset.mul_sum] at hcoeff
  exact hcoeff.symm

/-- **Characteristic polynomial formula for alternating Zubrilin sums**: on any free finite-rank
`R`-module `V` with basis `b : Module.Basis (Fin m) R V`, every alternating `R`-multilinear map `F`
and endomorphism `T` satisfy
`alternatingZubrilin F T x k = ((-1) ^ k * T.charpoly.coeff (m - k)) • F x` for all `k ≤ m`. -/
theorem alternatingZubrilin_eq_coeff_charpoly_smul {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] {m : ℕ}
    (b : Module.Basis (Fin m) R V) (F : AlternatingMap R V W (Fin m))
    (T : V →ₗ[R] V) (x : Fin m → V) {k : ℕ} (hk : k ≤ m) :
    alternatingZubrilin F T x k =
      ((-1 : R) ^ k * T.charpoly.coeff (m - k)) • F x := by
  let A : Matrix (Fin m) (Fin m) R := LinearMap.toMatrix b b T
  let Mx : Matrix (Fin m) (Fin m) R := b.toMatrix x
  have hcol : ∀ (J : Finset (Fin m)),
      b.toMatrix (fun j ↦ if j ∈ J then T (x j) else x j) =
        Matrix.of fun i j ↦ if j ∈ J then (A * Mx) i j else Mx i j :=
    fun J ↦ Matrix.ext fun i j ↦ by
      simp only [Module.Basis.toMatrix_apply, Matrix.of_apply]
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte]
        have hi := congrFun (LinearMap.toMatrix_mulVec_repr b b T (x j)) i
        simpa [A, Mx, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Module.Basis.toMatrix_apply] using hi.symm
      · simp [hj, Mx, Module.Basis.toMatrix_apply]
  have hdet := det_charmatrix_mul_coeff A Mx hk
  rw [LinearMap.charpoly_toMatrix T b] at hdet
  have hdet' : ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      (Matrix.of fun i j ↦ if j ∈ J then (A * Mx) i j else Mx i j).det =
      ((-1 : R) ^ k * T.charpoly.coeff (m - k)) * Mx.det := by
    have hmul : (-1 : R) ^ k * ((-1 : R) ^ k *
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          (Matrix.of fun i j ↦ if j ∈ J then (A * Mx) i j else Mx i j).det) =
        (-1 : R) ^ k * (T.charpoly.coeff (m - k) * Mx.det) := congrArg _ hdet
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, ← mul_assoc] at hmul
    exact hmul
  rw [alternatingZubrilin_def, alternatingMap_eq_det_toMatrix_smul b F x, smul_smul, ← hdet',
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ ↦ by rw [alternatingMap_eq_det_toMatrix_smul b F, hcol J]

end MatrixRegularAndAlternating

/-! ### 2. Characteristic-Free Zubrilin Operators and Capelli–Cayley–Hamilton -/

section ZubrilinAndCapelli

/-- The `k`-th left Zubrilin operator for `F : (Fin m → A) → A`. -/
def zubrilinLeft {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A) (x : Fin m → A)
    (k : ℕ) : A :=
  ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, F (fun i ↦ if i ∈ J then a * x i else x i)

/-- The `k`-th right Zubrilin operator for `F : (Fin m → A) → A`. -/
def zubrilinRight {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A) (x : Fin m → A)
    (k : ℕ) : A :=
  ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, F (fun i ↦ if i ∈ J then x i * a else x i)

/-- Definitional expansion of `zubrilinLeft`. -/
theorem zubrilinLeft_def {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A)
    (x : Fin m → A) (k : ℕ) : zubrilinLeft F a x k =
      ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        F (fun i ↦ if i ∈ J then a * x i else x i) := by unfold zubrilinLeft; rfl

/-- Definitional expansion of `zubrilinRight`. -/
theorem zubrilinRight_def {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A)
    (x : Fin m → A) (k : ℕ) : zubrilinRight F a x k =
      ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        F (fun i ↦ if i ∈ J then x i * a else x i) := by unfold zubrilinRight; rfl

/-- At `k = 0`, `zubrilinLeft F a x 0 = F x`. -/
@[simp] theorem zubrilinLeft_zero {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A)
    (a : A) (x : Fin m → A) : zubrilinLeft F a x 0 = F x := by simp [zubrilinLeft_def]

/-- At `k = 0`, `zubrilinRight F a x 0 = F x`. -/
@[simp] theorem zubrilinRight_zero {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A)
    (a : A) (x : Fin m → A) : zubrilinRight F a x 0 = F x := by simp [zubrilinRight_def]

/-- For `k > m`, `zubrilinLeft F a x k = 0`. -/
theorem zubrilinLeft_of_gt {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A)
    (x : Fin m → A) {k : ℕ} (hk : m < k) : zubrilinLeft F a x k = 0 := by
  simp [zubrilinLeft_def,
    (Finset.powersetCard_eq_empty (s := (Finset.univ : Finset (Fin m)))).mpr (by simpa using hk)]

/-- For `k > m`, `zubrilinRight F a x k = 0`. -/
theorem zubrilinRight_of_gt {A : Type*} [Ring A] {m : ℕ} (F : (Fin m → A) → A) (a : A)
    (x : Fin m → A) {k : ℕ} (hk : m < k) : zubrilinRight F a x k = 0 := by
  simp [zubrilinRight_def,
    (Finset.powersetCard_eq_empty (s := (Finset.univ : Finset (Fin m)))).mpr (by simpa using hk)]

private lemma sum_alternating_telescope {A : Type*} [Ring A] (P Q : ℕ → A) :
    ∀ m : ℕ, P 0 = 0 → (∀ k < m, P (k + 1) = Q k) →
      ∑ k ∈ Finset.range (m + 1), (-1 : A) ^ k * (P k + Q k) = (-1 : A) ^ m * Q m
  | 0, h0, _ => by simp [h0]
  | m + 1, h0, hPQ => by
    rw [Finset.sum_range_succ, sum_alternating_telescope P Q m h0 (fun k hk ↦ hPQ k (by omega)),
      hPQ m (by omega), pow_succ, mul_neg_one, neg_mul, mul_add, neg_add, ← add_assoc,
      add_neg_cancel, zero_add, ← neg_mul]

private lemma sum_powersetCard_erase_eq {A : Type*} [AddCommMonoid A] {m k : ℕ}
    (g : Finset (Fin m) → Fin m → A)
    (hg : ∀ (J : Finset (Fin m)) (i : Fin m), i ∈ J → g J i = g (J.erase i) i) :
    ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard (k + 1), ∑ i ∈ J, g J i =
      ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∑ i ∈ Finset.univ \ J, g J i := by
  have hL : ∀ J : Finset (Fin m), ∑ i ∈ J, g J i = ∑ i : Fin m, if i ∈ J then g J i else 0 :=
    fun J ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp
  have hR : ∀ J : Finset (Fin m),
      ∑ i ∈ Finset.univ \ J, g J i = ∑ i : Fin m, if i ∉ J then g J i else 0 :=
    fun J ↦ by rw [← Finset.sum_filter]; congr 1; ext i; simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)).powersetCard k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun J _ ↦ J.erase i) ?_ ?_ ?_
    (fun J hJ ↦ hg J i (Finset.mem_filter.mp hJ).2)
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem hJ.2, hJ.1.2]; omega⟩,
      Finset.notMem_erase i J⟩
  · intro J₁ h1 J₂ h2 heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
      ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq]
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hJ
    refine ⟨insert i J, ?_, Finset.erase_insert hJ.2⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert_self, and_true]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hJ.2, hJ.1.2]⟩

/-- **Characteristic-free Zubrilin telescoping Cayley–Hamilton theorem (right form)**: for any ring
`A`, `m : ℕ`, and `F : (Fin m → A) → A` satisfying the right Cramer identity,
`∑ k ≤ m, (-1)^k * (zubrilinRight F a x k * z * a^(m - k)) = 0`. -/
theorem zubrilinRight_cayleyHamilton {A : Type*} [Ring A] {m : ℕ} {F : (Fin m → A) → A}
    (hcramer : ∀ (u : A) (x : Fin m → A),
      F x * u = ∑ i : Fin m, F (Function.update x i u) * x i)
    (a z : A) (x : Fin m → A) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : A) ^ k * (zubrilinRight F a x k * z * a ^ (m - k)) = 0 := by
  let xR : Finset (Fin m) → Fin m → A := fun J i ↦ if i ∈ J then x i * a else x i
  let P : ℕ → A := fun k ↦
    ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ i ∈ J, F (Function.update (xR J) i z) * x i * a ^ (m - k + 1)
  let Q : ℕ → A := fun k ↦
    ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
      ∑ i ∈ Finset.univ \ J, F (Function.update (xR J) i z) * x i * a ^ (m - k)
  have hsplit : ∀ k ∈ Finset.range (m + 1),
      zubrilinRight F a x k * z * a ^ (m - k) = P k + Q k := fun k _ ↦ by
    rw [zubrilinRight_def, Finset.sum_mul, Finset.sum_mul]
    simp only [P, Q, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [hcramer z (xR J), Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ J), add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp only [xR, hi, ↓reduceIte, pow_succ', mul_assoc]
    · exact Finset.sum_congr rfl fun i hi ↦ by
        simp only [xR, (Finset.mem_sdiff.mp hi).2, ↓reduceIte, mul_assoc]
  have hQm : Q m = 0 := Finset.sum_eq_zero fun J hJ ↦ by
    have huniv : J = Finset.univ := Finset.eq_univ_of_card J
      (by simpa [Fintype.card_fin] using (Finset.mem_powersetCard.mp hJ).2)
    simp [huniv]
  have hPQ : ∀ k < m, P (k + 1) = Q k := fun k hk ↦ by
    have hexp : m - (k + 1) + 1 = m - k := by omega
    simp only [P, Q, hexp]
    refine sum_powersetCard_erase_eq
      (fun J i ↦ F (Function.update (xR J) i z) * x i * a ^ (m - k)) fun J i _ ↦ ?_
    congr 3; funext j; by_cases hji : j = i <;> simp [xR, hji]
  calc ∑ k ∈ Finset.range (m + 1), (-1 : A) ^ k * (zubrilinRight F a x k * z * a ^ (m - k))
      = ∑ k ∈ Finset.range (m + 1), (-1 : A) ^ k * (P k + Q k) :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hsplit k hk]
    _ = (-1 : A) ^ m * Q m := sum_alternating_telescope P Q m (by simp [P]) hPQ
    _ = 0 := by rw [hQm, mul_zero]

/-- **Characteristic-free Zubrilin telescoping Cayley–Hamilton theorem (left form)**: for any ring
`A`, `m : ℕ`, and `F : (Fin m → A) → A` satisfying the left Cramer identity,
`∑ k ≤ m, (-1)^k * (a^(m - k) * z * zubrilinLeft F a x k) = 0`. -/
theorem zubrilinLeft_cayleyHamilton {A : Type*} [Ring A] {m : ℕ} {F : (Fin m → A) → A}
    (hcramer : ∀ (u : A) (x : Fin m → A),
      u * F x = ∑ i : Fin m, x i * F (Function.update x i u))
    (a z : A) (x : Fin m → A) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : A) ^ k * (a ^ (m - k) * z * zubrilinLeft F a x k) = 0 := by
  let Fop : (Fin m → Aᵐᵒᵖ) → Aᵐᵒᵖ := fun u ↦ MulOpposite.op (F (MulOpposite.unop ∘ u))
  have hunopSum : ∀ {ι : Type} (s : Finset ι) (g : ι → Aᵐᵒᵖ),
      MulOpposite.unop (∑ i ∈ s, g i) = ∑ i ∈ s, MulOpposite.unop (g i) :=
    fun s g ↦ map_sum MulOpposite.opAddEquiv.symm g s
  have hcramerOp : ∀ (u : Aᵐᵒᵖ) (v : Fin m → Aᵐᵒᵖ),
      Fop v * u = ∑ i : Fin m, Fop (Function.update v i u) * v i := fun u v ↦ by
    apply MulOpposite.unop_injective
    rw [hunopSum]
    simp only [Fop, MulOpposite.unop_mul, MulOpposite.unop_op,
      hcramer (MulOpposite.unop u) (MulOpposite.unop ∘ v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2; funext j; by_cases hji : j = i <;> simp [hji]
  have hop := congrArg MulOpposite.unop
    (zubrilinRight_cayleyHamilton hcramerOp (MulOpposite.op a) (MulOpposite.op z)
      (MulOpposite.op ∘ x))
  rw [hunopSum, MulOpposite.unop_zero] at hop
  rw [← hop]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zubrilinRight_def, zubrilinLeft_def]
  simp only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_neg, MulOpposite.unop_one,
    MulOpposite.unop_op, Fop, hunopSum]
  let S := ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
    F (fun i ↦ if i ∈ J then a * x i else x i)
  have hcomm : (-1 : A) ^ k * (a ^ (m - k) * z * S) = a ^ (m - k) * (z * S) * (-1 : A) ^ k := by
    rw [show (-1 : A) ^ k = ((-1 : ℤ) ^ k : ℤ) by simp, Int.cast_comm]; simp only [mul_assoc]
  rw [hcomm]
  congr 3
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  congr 1; funext i; by_cases hi : i ∈ J <;> simp [hi]

private noncomputable def permSplitEquiv {m : ℕ} (emb : Fin (m + 1) ↪ Fin (m + 2))
    (p₀ : Fin (m + 2)) (hdisj : ∀ i, emb i ≠ p₀) :
    Fin (m + 2) × Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (Fin (m + 2)) := by
  classical
  let toF : Fin (m + 2) × Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin (m + 2)) :=
    fun p ↦ Equiv.swap p₀ p.1 * Equiv.Perm.viaFintypeEmbedding p.2 emb
  have hfix : ∀ τ : Equiv.Perm (Fin (m + 1)), Equiv.Perm.viaFintypeEmbedding τ emb p₀ = p₀ :=
    fun τ ↦ Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ emb fun ⟨i, hi⟩ ↦ hdisj i hi
  refine Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨?_, ?_⟩)
  · rintro ⟨r₁, τ₁⟩ ⟨r₂, τ₂⟩ heq
    have hr : r₁ = r₂ := by
      simpa [toF, hfix] using congrArg (fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ p₀) heq
    subst hr
    have hτ := mul_left_cancel heq
    congr 1
    refine Equiv.ext fun i ↦ emb.injective ?_
    have hi := congrArg (fun σ : Equiv.Perm (Fin (m + 2)) ↦ σ (emb i)) hτ
    rwa [Equiv.Perm.viaFintypeEmbedding_apply_image,
      Equiv.Perm.viaFintypeEmbedding_apply_image] at hi
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- **Right recursive expansion of the Capelli polynomial**. -/
theorem capelliEval_snoc_eq {A : Type*} [Ring A] {m : ℕ}
    (x : Fin (m + 1) → A) (u : A) (y : Fin m → A) (z : A) :
    capelliEval (m + 1) (Fin.snoc (α := fun _ ↦ A) x u) (Fin.snoc (α := fun _ ↦ A) y z) =
      capelliEval m x y * z * u -
        ∑ i : Fin (m + 1), capelliEval m (Function.update x i u) y * z * x i := by
  let xs : Fin (m + 2) → A := Fin.snoc (α := fun _ ↦ A) x u
  let ys : Fin (m + 1) → A := Fin.snoc (α := fun _ ↦ A) y z
  let e := permSplitEquiv Fin.castSuccEmb (Fin.last (m + 1)) Fin.castSucc_ne_last
  have heApp : ∀ r τ, e (r, τ) =
      Equiv.swap (Fin.last (m + 1)) r * Equiv.Perm.viaFintypeEmbedding τ Fin.castSuccEmb :=
    fun _ _ ↦ rfl
  have hfix : ∀ τ : Equiv.Perm (Fin (m + 1)),
      Equiv.Perm.viaFintypeEmbedding τ Fin.castSuccEmb (Fin.last (m + 1)) = Fin.last (m + 1) :=
    fun τ ↦ Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ Fin.castSuccEmb
      fun ⟨i, hi⟩ ↦ Fin.castSucc_ne_last i hi
  have himg : ∀ (τ : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)),
      Equiv.Perm.viaFintypeEmbedding τ Fin.castSuccEmb k.castSucc = (τ k).castSucc :=
    fun τ k ↦ Equiv.Perm.viaFintypeEmbedding_apply_image τ Fin.castSuccEmb k
  change capelliEval (m + 1) xs ys = _
  rw [capelliEval_def, ← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_castSucc,
    sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  · rw [capelliEval_def, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have he : e (Fin.last (m + 1), τ) = Equiv.Perm.viaFintypeEmbedding τ Fin.castSuccEmb := by
      rw [heApp, Equiv.swap_self]; rfl
    have hval : ∀ k : Fin (m + 1), xs (e (Fin.last (m + 1), τ) k.castSucc) = x (τ k) := fun k ↦ by
      rw [he, himg]; simp [xs]
    have hlist : (List.ofFn fun i : Fin (m + 1) ↦
        xs (e (Fin.last (m + 1), τ) i.castSucc) * ys i).prod =
        (List.ofFn fun i : Fin m ↦ x (τ i.castSucc) * y i).prod * x (τ (Fin.last m)) * z := by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [hval, ys, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
    rw [show Equiv.Perm.sign (e (Fin.last (m + 1), τ)) = Equiv.Perm.sign τ by
        rw [he, Equiv.Perm.viaFintypeEmbedding_sign],
      show xs (e (Fin.last (m + 1), τ) (Fin.last (m + 1))) = u by rw [he, hfix]; simp [xs],
      hlist, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [capelliEval_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hne : Fin.last (m + 1) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    have hval : ∀ k : Fin (m + 1),
        xs (e (j.castSucc, τ) k.castSucc) = Function.update x j u (τ k) := fun k ↦ by
      rw [heApp, Equiv.Perm.mul_apply, himg]
      by_cases hkj : τ k = j
      · rw [hkj, Equiv.swap_apply_right, Function.update_self]; simp [xs]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last (τ k))
          (fun h ↦ hkj (Fin.castSucc_injective _ h)), Function.update_of_ne hkj]; simp [xs]
    have hlist : (List.ofFn fun i : Fin (m + 1) ↦
        xs (e (j.castSucc, τ) i.castSucc) * ys i).prod =
        (List.ofFn fun i : Fin m ↦ Function.update x j u (τ i.castSucc) * y i).prod *
          Function.update x j u (τ (Fin.last m)) * z := by
      rw [List.ofFn_succ', List.prod_concat]
      simp only [ys, hval, Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
    rw [show Equiv.Perm.sign (e (j.castSucc, τ)) = -Equiv.Perm.sign τ by
        rw [heApp, map_mul, Equiv.Perm.sign_swap hne, Equiv.Perm.viaFintypeEmbedding_sign,
          neg_one_mul],
      show e (j.castSucc, τ) (Fin.last (m + 1)) = j.castSucc by
        rw [heApp, Equiv.Perm.mul_apply, hfix, Equiv.swap_apply_left],
      show xs j.castSucc = x j by simp [xs], hlist, Units.val_neg, neg_smul, smul_mul_assoc,
      smul_mul_assoc, mul_assoc, mul_assoc]

/-- **Left recursive expansion of the Capelli polynomial**. -/
theorem capelliEval_cons_eq {A : Type*} [Ring A] {m : ℕ}
    (u : A) (x : Fin (m + 1) → A) (z : A) (y : Fin m → A) :
    capelliEval (m + 1) (Fin.cons (α := fun _ ↦ A) u x) (Fin.cons (α := fun _ ↦ A) z y) =
      u * z * capelliEval m x y -
        ∑ i : Fin (m + 1), x i * z * capelliEval m (Function.update x i u) y := by
  let xc : Fin (m + 2) → A := Fin.cons (α := fun _ ↦ A) u x
  let yc : Fin (m + 1) → A := Fin.cons (α := fun _ ↦ A) z y
  let e := permSplitEquiv (Fin.succEmb (m + 1)) 0 Fin.succ_ne_zero
  have heApp : ∀ r τ, e (r, τ) =
      Equiv.swap 0 r * Equiv.Perm.viaFintypeEmbedding τ (Fin.succEmb (m + 1)) := fun _ _ ↦ rfl
  have hfix : ∀ τ : Equiv.Perm (Fin (m + 1)),
      Equiv.Perm.viaFintypeEmbedding τ (Fin.succEmb (m + 1)) 0 = 0 :=
    fun τ ↦ Equiv.Perm.viaFintypeEmbedding_apply_notMem_range τ (Fin.succEmb (m + 1))
      fun ⟨i, hi⟩ ↦ Fin.succ_ne_zero i hi
  have himg : ∀ (τ : Equiv.Perm (Fin (m + 1))) (k : Fin (m + 1)),
      Equiv.Perm.viaFintypeEmbedding τ (Fin.succEmb (m + 1)) k.succ = (τ k).succ :=
    fun τ k ↦ Equiv.Perm.viaFintypeEmbedding_apply_image τ (Fin.succEmb (m + 1)) k
  change capelliEval (m + 1) xc yc = _
  rw [capelliEval_def, ← e.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [capelliEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have he : e (0, τ) = Equiv.Perm.viaFintypeEmbedding τ (Fin.succEmb (m + 1)) := by
      rw [heApp, Equiv.swap_self]; rfl
    have hval : ∀ k : Fin (m + 1), xc (e (0, τ) k.succ) = x (τ k) := fun k ↦ by
      rw [he, himg]; simp [xc]
    have h0 : xc (e (0, τ) 0) = u := by rw [he, hfix]; simp [xc]
    have hlist : (List.ofFn fun i : Fin (m + 1) ↦ xc (e (0, τ) i.castSucc) * yc i).prod =
        u * z * (List.ofFn fun i : Fin m ↦ x (τ i.castSucc) * y i).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.castSucc_zero, h0, show yc 0 = z by simp [yc], Fin.castSucc_succ, hval,
        yc, Fin.cons_succ]
    rw [show Equiv.Perm.sign (e (0, τ)) = Equiv.Perm.sign τ by
        rw [he, Equiv.Perm.viaFintypeEmbedding_sign],
      hlist,
      show xc (e (0, τ) (Fin.last (m + 1))) = x (τ (Fin.last m)) by rw [← Fin.succ_last, hval],
      mul_smul_comm, mul_assoc, mul_assoc]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [capelliEval_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hne : (0 : Fin (m + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    have hzero : e (j.succ, τ) 0 = j.succ := by
      rw [heApp, Equiv.Perm.mul_apply, hfix, Equiv.swap_apply_left]
    have hval : ∀ k : Fin (m + 1),
        xc (e (j.succ, τ) k.succ) = Function.update x j u (τ k) := fun k ↦ by
      rw [heApp, Equiv.Perm.mul_apply, himg]
      by_cases hkj : τ k = j
      · rw [hkj, Equiv.swap_apply_right, Function.update_self]; simp [xc]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (τ k))
          (fun h ↦ hkj (Fin.succ_injective _ h)), Function.update_of_ne hkj]; simp [xc]
    have hlist : (List.ofFn fun i : Fin (m + 1) ↦ xc (e (j.succ, τ) i.castSucc) * yc i).prod =
        x j * z * (List.ofFn fun i : Fin m ↦ Function.update x j u (τ i.castSucc) * y i).prod := by
      rw [List.ofFn_succ, List.prod_cons]
      simp only [Fin.castSucc_zero, hzero, show xc j.succ = x j by simp [xc],
        show yc 0 = z by simp [yc], Fin.castSucc_succ, hval, yc, Fin.cons_succ]
    rw [show Equiv.Perm.sign (e (j.succ, τ)) = -Equiv.Perm.sign τ by
        rw [heApp, map_mul, Equiv.Perm.sign_swap hne, Equiv.Perm.viaFintypeEmbedding_sign,
          neg_one_mul],
      hlist, show xc (e (j.succ, τ) (Fin.last (m + 1))) = Function.update x j u (τ (Fin.last m)) by
        rw [← Fin.succ_last, hval], Units.val_neg, neg_smul, mul_smul_comm, mul_assoc, mul_assoc]

/-- **Right Capelli Cramer identity**: if `A` satisfies `capelliFreePoly ℤ (m + 1)`, then
`capelliEval m · y` satisfies the right Cramer identity. -/
theorem capelli_cramer_right {A : Type*} [Ring A] {m : ℕ}
    (hcap : Algebra.SatisfiesPoly ℤ A (capelliFreePoly ℤ (m + 1)))
    (u : A) (x : Fin (m + 1) → A) (y : Fin m → A) :
    capelliEval m x y * u =
      ∑ i : Fin (m + 1), capelliEval m (Function.update x i u) y * x i := by
  have hzero := (satisfiesPoly_capelliFreePoly_iff (R := ℤ) (A := A) (m + 1)).mp hcap
    (Fin.snoc (α := fun _ ↦ A) x u) (Fin.snoc (α := fun _ ↦ A) y 1)
  rw [capelliEval_snoc_eq] at hzero
  simp only [mul_one] at hzero
  exact sub_eq_zero.mp hzero

/-- **Left Capelli Cramer identity**: if `A` satisfies `capelliFreePoly ℤ (m + 1)`, then
`capelliEval m · y` satisfies the left Cramer identity. -/
theorem capelli_cramer_left {A : Type*} [Ring A] {m : ℕ}
    (hcap : Algebra.SatisfiesPoly ℤ A (capelliFreePoly ℤ (m + 1)))
    (u : A) (x : Fin (m + 1) → A) (y : Fin m → A) :
    u * capelliEval m x y =
      ∑ i : Fin (m + 1), x i * capelliEval m (Function.update x i u) y := by
  have hzero := (satisfiesPoly_capelliFreePoly_iff (R := ℤ) (A := A) (m + 1)).mp hcap
    (Fin.cons (α := fun _ ↦ A) u x) (Fin.cons (α := fun _ ↦ A) 1 y)
  rw [capelliEval_cons_eq] at hzero
  simp only [mul_one] at hzero
  exact sub_eq_zero.mp hzero

/-- **Zubrilin's characteristic-free Capelli–Cayley–Hamilton theorem (right form)**. -/
theorem capelli_zubrilinRight_cayleyHamilton {A : Type*} [Ring A] {m : ℕ}
    (hcap : Algebra.SatisfiesPoly ℤ A (capelliFreePoly ℤ (m + 1)))
    (a z : A) (x : Fin (m + 1) → A) (y : Fin m → A) :
    ∑ k ∈ Finset.range (m + 2),
      (-1 : A) ^ k *
        (zubrilinRight (fun u ↦ capelliEval m u y) a x k * z * a ^ (m + 1 - k)) = 0 :=
  zubrilinRight_cayleyHamilton (fun u v ↦ capelli_cramer_right hcap u v y) a z x

/-- **Zubrilin's characteristic-free Capelli–Cayley–Hamilton theorem (left form)**. -/
theorem capelli_zubrilinLeft_cayleyHamilton {A : Type*} [Ring A] {m : ℕ}
    (hcap : Algebra.SatisfiesPoly ℤ A (capelliFreePoly ℤ (m + 1)))
    (a z : A) (x : Fin (m + 1) → A) (y : Fin m → A) :
    ∑ k ∈ Finset.range (m + 2),
      (-1 : A) ^ k *
        (a ^ (m + 1 - k) * z * zubrilinLeft (fun u ↦ capelliEval m u y) a x k) = 0 :=
  zubrilinLeft_cayleyHamilton (fun u v ↦ capelli_cramer_left hcap u v y) a z x

end ZubrilinAndCapelli

/-! ### 3. Alternating Razmyslov Zubrilin Operators on Matrix and PI-Rings -/

section AltRazmyslovZubrilin

/-- Left Zubrilin operator applied to `altRazmyslovEval n`. -/
noncomputable def altRazmyslovZubrilinLeft {A : Type*} [Ring A] (n : ℕ) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) : A :=
  zubrilinLeft (fun u ↦ altRazmyslovEval n u y w) a x k

/-- Right Zubrilin operator applied to `altRazmyslovEval n`. -/
noncomputable def altRazmyslovZubrilinRight {A : Type*} [Ring A] (n : ℕ) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) : A :=
  zubrilinRight (fun u ↦ altRazmyslovEval n u y w) a x k

/-- Definitional expansion of `altRazmyslovZubrilinLeft`. -/
theorem altRazmyslovZubrilinLeft_def {A : Type*} [Ring A] (n : ℕ) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) :
    altRazmyslovZubrilinLeft n a x y w k =
      ∑ J ∈ (Finset.univ : Finset (Fin (n ^ 2))).powersetCard k,
        altRazmyslovEval n (fun i ↦ if i ∈ J then a * x i else x i) y w := by
  unfold altRazmyslovZubrilinLeft zubrilinLeft; rfl

/-- Definitional expansion of `altRazmyslovZubrilinRight`. -/
theorem altRazmyslovZubrilinRight_def {A : Type*} [Ring A] (n : ℕ) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) :
    altRazmyslovZubrilinRight n a x y w k =
      ∑ J ∈ (Finset.univ : Finset (Fin (n ^ 2))).powersetCard k,
        altRazmyslovEval n (fun i ↦ if i ∈ J then x i * a else x i) y w := by
  unfold altRazmyslovZubrilinRight zubrilinRight; rfl

/-- Ring homomorphisms commute with `altRazmyslovZubrilinLeft`. -/
theorem map_altRazmyslovZubrilinLeft {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ)
    (a : A) (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (k : ℕ) : φ (altRazmyslovZubrilinLeft n a x y w k) =
      altRazmyslovZubrilinLeft n (φ a) (φ ∘ x) (φ ∘ y) (φ ∘ w) k := by
  rw [altRazmyslovZubrilinLeft_def, altRazmyslovZubrilinLeft_def, map_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [map_altRazmyslovEval]; congr 1; funext i; by_cases hi : i ∈ J <;> simp [hi]

/-- Ring homomorphisms commute with `altRazmyslovZubrilinRight`. -/
theorem map_altRazmyslovZubrilinRight {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (n : ℕ)
    (a : A) (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A)
    (k : ℕ) : φ (altRazmyslovZubrilinRight n a x y w k) =
      altRazmyslovZubrilinRight n (φ a) (φ ∘ x) (φ ∘ y) (φ ∘ w) k := by
  rw [altRazmyslovZubrilinRight_def, altRazmyslovZubrilinRight_def, map_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by
    rw [map_altRazmyslovEval]; congr 1; funext i; by_cases hi : i ∈ J <;> simp [hi]

/-- Every value of `altRazmyslovZubrilinLeft` under `SatisfiesMatrixMultilinearIdentities A n`
lies in `Subring.center A`. -/
theorem altRazmyslovZubrilinLeft_mem_center_of_satisfiesMatrixMultilinearIdentities {A : Type*}
    [Ring A] {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) :
    altRazmyslovZubrilinLeft n a x y w k ∈ Subring.center A := by
  rw [altRazmyslovZubrilinLeft_def]
  exact Subring.sum_mem _ fun _ _ ↦
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ y w

/-- Every value of `altRazmyslovZubrilinRight` under `SatisfiesMatrixMultilinearIdentities A n`
lies in `Subring.center A`. -/
theorem altRazmyslovZubrilinRight_mem_center_of_satisfiesMatrixMultilinearIdentities {A : Type*}
    [Ring A] {n : ℕ} (hA : SatisfiesMatrixMultilinearIdentities A n) (a : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) (k : ℕ) :
    altRazmyslovZubrilinRight n a x y w k ∈ Subring.center A := by
  rw [altRazmyslovZubrilinRight_def]
  exact Subring.sum_mem _ fun _ _ ↦
    altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ y w

/-- **Left `(n ^ 2 + 1)`-alternating Cramer identity** on every ring satisfying
`SatisfiesMatrixMultilinearIdentities A n` (`1 ≤ n`). -/
theorem altRazmyslov_cramer_left_of_satisfiesMatrixMultilinearIdentities {A : Type*} [Ring A]
    {n : ℕ} (hn : 1 ≤ n) (hA : SatisfiesMatrixMultilinearIdentities A n) (u : A)
    (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    u * altRazmyslovEval n x y w =
      ∑ i : Fin (n ^ 2), x i * altRazmyslovEval n (Function.update x i u) y w := by
  have hc := Subring.mem_center_iff.mp
    (altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA x y w) u
  rw [hc, altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities hn hA u x y w]
  exact Finset.sum_congr rfl fun i _ ↦ (Subring.mem_center_iff.mp
    (altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA
      (Function.update x i u) y w) (x i)).symm

/-- **Right Zubrilin Cayley–Hamilton identity for alternating Razmyslov central polynomials**. -/
theorem altRazmyslov_zubrilinRight_cayleyHamilton {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    (hA : SatisfiesMatrixMultilinearIdentities A n) (a z : A) (x : Fin (n ^ 2) → A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    ∑ k ∈ Finset.range (n ^ 2 + 1),
      (-1 : A) ^ k * (altRazmyslovZubrilinRight n a x y w k * z * a ^ (n ^ 2 - k)) = 0 :=
  zubrilinRight_cayleyHamilton
    (fun u v ↦ altRazmyslov_cramer_of_satisfiesMatrixMultilinearIdentities hn hA u v y w) a z x

/-- **Left Zubrilin Cayley–Hamilton identity for alternating Razmyslov central polynomials**. -/
theorem altRazmyslov_zubrilinLeft_cayleyHamilton {A : Type*} [Ring A] {n : ℕ} (hn : 1 ≤ n)
    (hA : SatisfiesMatrixMultilinearIdentities A n) (a z : A) (x : Fin (n ^ 2) → A)
    (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    ∑ k ∈ Finset.range (n ^ 2 + 1),
      (-1 : A) ^ k * (a ^ (n ^ 2 - k) * z * altRazmyslovZubrilinLeft n a x y w k) = 0 :=
  zubrilinLeft_cayleyHamilton
    (fun u v ↦ altRazmyslov_cramer_left_of_satisfiesMatrixMultilinearIdentities hn hA u v y w)
    a z x

private noncomputable def altRazmyslovAlternatingMap (R : Type*) {A : Type*} [CommRing R]
    [Ring A] [Algebra R A] (n : ℕ) (y : Fin (n ^ 2 - 1) → A) (w : AltRazmyslovRestVar n → A) :
    AlternatingMap R A A (Fin (n ^ 2)) where
  toFun x := altRazmyslovEval n x y w
  map_update_add' := @fun _ x i a b ↦ by convert altRazmyslovEval_update_add x i a b y w
  map_update_smul' := @fun _ x i r a ↦ by convert altRazmyslovEval_update_smul x i r a y w
  map_eq_zero_of_eq' x i j hxy hij := altRazmyslovEval_eq_zero_of_eq hij hxy y w

private lemma altRazmyslovAlternatingMap_apply (R : Type*) {A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (n : ℕ) (x : Fin (n ^ 2) → A) (y : Fin (n ^ 2 - 1) → A)
    (w : AltRazmyslovRestVar n → A) :
    altRazmyslovAlternatingMap R n y w x = altRazmyslovEval n x y w := rfl

/-- **Matrix left-Zubrilin trace identity** on `Matrix (Fin n) (Fin n) R`. -/
theorem altRazmyslovZubrilinLeft_matrix {R : Type*} [CommRing R] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R)
    (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R)
    (w : AltRazmyslovRestVar n → Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n ^ 2) :
    altRazmyslovZubrilinLeft n a x y w k =
      ((-1 : R) ^ k * (a.charpoly ^ n).coeff (n ^ 2 - k)) • altRazmyslovEval n x y w := by
  let b := (Matrix.stdBasis R (Fin n) (Fin n)).reindex
    (finProdFinEquiv.trans (finCongr (sq n).symm))
  have h := alternatingZubrilin_eq_coeff_charpoly_smul b
    (altRazmyslovAlternatingMap R n y w) (LinearMap.mulLeft R a) x hk
  rw [charpoly_mulLeft_matrix_eq_charpoly_pow] at h
  simpa only [altRazmyslovZubrilinLeft_def, alternatingZubrilin_def,
    altRazmyslovAlternatingMap_apply, LinearMap.mulLeft_apply] using h

/-- **Matrix right-Zubrilin trace identity** on `Matrix (Fin n) (Fin n) R`. -/
theorem altRazmyslovZubrilinRight_matrix {R : Type*} [CommRing R] {n : ℕ}
    (a : Matrix (Fin n) (Fin n) R) (x : Fin (n ^ 2) → Matrix (Fin n) (Fin n) R)
    (y : Fin (n ^ 2 - 1) → Matrix (Fin n) (Fin n) R)
    (w : AltRazmyslovRestVar n → Matrix (Fin n) (Fin n) R) {k : ℕ} (hk : k ≤ n ^ 2) :
    altRazmyslovZubrilinRight n a x y w k =
      ((-1 : R) ^ k * (a.charpoly ^ n).coeff (n ^ 2 - k)) • altRazmyslovEval n x y w := by
  let b := (Matrix.stdBasis R (Fin n) (Fin n)).reindex
    (finProdFinEquiv.trans (finCongr (sq n).symm))
  have h := alternatingZubrilin_eq_coeff_charpoly_smul b
    (altRazmyslovAlternatingMap R n y w) (LinearMap.mulRight R a) x hk
  rw [charpoly_mulRight_matrix_eq_charpoly_pow] at h
  simpa only [altRazmyslovZubrilinRight_def, alternatingZubrilin_def,
    altRazmyslovAlternatingMap_apply, LinearMap.mulRight_apply] using h

end AltRazmyslovZubrilin

/-! ### 4. Prime PI-Rings: Reduced & Left Characteristic Polynomials, Trace Rings, and Conductors -/

section PrimePIRings

/-- **Reduced characteristic polynomial** of an element `a` of a prime `PI`-ring `A`, computed in
its Posner quotient `IsPrimeRing.PosnerQuotient A` over its center field. -/
noncomputable def primeReducedCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : Polynomial (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
  let _ : Field (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
    IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : IsSimpleRing (IsPrimeRing.PosnerQuotient A) := IsPrimeRing.isSimpleRing_posnerQuotient
  have hpos := IsPrimeRing.posner_theorem (A := A)
  have _ := hpos.1; have _ := hpos.2.1
  TauCeti.Algebra.reducedCharpoly (Subring.center (IsPrimeRing.PosnerQuotient A))
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a)

/-- **Left-regular characteristic polynomial** of `a : A`:
`(primeReducedCharpoly A a) ^ Algebra.piDegree A`. -/
noncomputable def primeLeftCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : Polynomial (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
  primeReducedCharpoly A a ^ Algebra.piDegree A

/-- Definitional expansion of `primeLeftCharpoly`. -/
theorem primeLeftCharpoly_def (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] (a : A) :
    primeLeftCharpoly A a = primeReducedCharpoly A a ^ Algebra.piDegree A := by
  unfold primeLeftCharpoly; rfl

/-- The `k`-th elementary symmetric coefficient of `primeLeftCharpoly A a`. -/
noncomputable def primeLeftCharpolyCoeff (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (k : ℕ) (a : A) : Subring.center (IsPrimeRing.PosnerQuotient A) :=
  if k ≤ Algebra.piDegree A ^ 2 then
    (-1) ^ k * (primeLeftCharpoly A a).coeff (Algebra.piDegree A ^ 2 - k)
  else 0

/-- `primeReducedCharpoly A a` is monic. -/
theorem monic_primeReducedCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : (primeReducedCharpoly A a).Monic := by
  let _ := IsPrimeRing.isField_center_posnerQuotient (A := A).toField
  have _ := IsPrimeRing.isSimpleRing_posnerQuotient (A := A)
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1; have _ := hpos.2.1
  exact TauCeti.Algebra.monic_reducedCharpoly _ _

/-- `primeReducedCharpoly A a` has natural degree `Algebra.piDegree A`. -/
@[simp] theorem natDegree_primeReducedCharpoly (A : Type u) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A) : (primeReducedCharpoly A a).natDegree = Algebra.piDegree A := by
  let _ := IsPrimeRing.isField_center_posnerQuotient (A := A).toField
  have _ := IsPrimeRing.isSimpleRing_posnerQuotient (A := A)
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1; have _ := hpos.2.1
  rw [primeReducedCharpoly, TauCeti.Algebra.natDegree_reducedCharpoly]; exact hpos.2.2.2.2.1

/-- **Cayley–Hamilton theorem in the Posner quotient**: `primeReducedCharpoly A a` annihilates
the image of `a` in `IsPrimeRing.PosnerQuotient A`. -/
theorem aeval_primeReducedCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : Polynomial.aeval (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
      a : IsPrimeRing.PosnerQuotient A) (primeReducedCharpoly A a) = 0 := by
  let _ := IsPrimeRing.isField_center_posnerQuotient (A := A).toField
  have _ := IsPrimeRing.isSimpleRing_posnerQuotient (A := A)
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1; have _ := hpos.2.1
  exact TauCeti.Algebra.aeval_self_reducedCharpoly _ _

/-- `primeLeftCharpoly A a` is monic. -/
theorem monic_primeLeftCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : (primeLeftCharpoly A a).Monic := (monic_primeReducedCharpoly A a).pow _

/-- `primeLeftCharpoly A a` has natural degree `Algebra.piDegree A ^ 2`. -/
@[simp] theorem natDegree_primeLeftCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : (primeLeftCharpoly A a).natDegree = Algebra.piDegree A ^ 2 := by
  rw [primeLeftCharpoly_def, (monic_primeReducedCharpoly A a).natDegree_pow,
    natDegree_primeReducedCharpoly, sq]

/-- `primeLeftCharpoly A a` annihilates the image of `a` in `IsPrimeRing.PosnerQuotient A`. -/
theorem aeval_primeLeftCharpoly (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : Polynomial.aeval (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
      a : IsPrimeRing.PosnerQuotient A) (primeLeftCharpoly A a) = 0 := by
  have hdeg : 1 ≤ Algebra.piDegree A := (IsPrimeRing.posner_theorem (A := A)).2.2.1
  rw [primeLeftCharpoly_def, map_pow, aeval_primeReducedCharpoly, zero_pow (by omega)]

/-- `primeLeftCharpoly A a` coincides with `(LinearMap.mulLeft K (ι a)).charpoly`. -/
theorem primeLeftCharpoly_eq_charpoly_mulLeft (A : Type u) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A) :
    let _ : Field (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
      IsPrimeRing.isField_center_posnerQuotient.toField
    have _ : FiniteDimensional (Subring.center (IsPrimeRing.PosnerQuotient A))
        (IsPrimeRing.PosnerQuotient A) := (IsPrimeRing.posner_theorem (A := A)).2.1
    primeLeftCharpoly A a =
      (LinearMap.mulLeft (Subring.center (IsPrimeRing.PosnerQuotient A))
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a :
          IsPrimeRing.PosnerQuotient A)).charpoly := by
  intro _ _; have _ := IsPrimeRing.isSimpleRing_posnerQuotient (A := A)
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1
  rw [TauCeti.Algebra.charpoly_mulLeft_eq_reducedCharpoly_pow_deg, hpos.2.2.2.2.1]; rfl

/-- At `k = 0`, `primeLeftCharpolyCoeff A 0 a = 1`. -/
@[simp] theorem primeLeftCharpolyCoeff_zero (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : primeLeftCharpolyCoeff A 0 a = 1 := by
  simp only [primeLeftCharpolyCoeff, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
  rw [← natDegree_primeLeftCharpoly A a]; exact (monic_primeLeftCharpoly A a).leadingCoeff

/-- For `k > Algebra.piDegree A ^ 2`, `primeLeftCharpolyCoeff A k a = 0`. -/
theorem primeLeftCharpolyCoeff_of_gt (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    {k : ℕ} (hk : Algebra.piDegree A ^ 2 < k) (a : A) : primeLeftCharpolyCoeff A k a = 0 := by
  simp [primeLeftCharpolyCoeff, Nat.not_le.mpr hk]

private theorem charpoly_mulRight_eq_reducedCharpoly_pow_deg (K : Type*) [Field K] {Q : Type*}
    [Ring Q] [Algebra K Q] [Algebra.IsCentral K Q] [IsSimpleRing Q] [FiniteDimensional K Q]
    (q : Q) : (LinearMap.mulRight K q).charpoly =
      (TauCeti.Algebra.reducedCharpoly K q) ^ TauCeti.Algebra.deg K Q := by
  let e : Q ≃ₗ[K] Qᵐᵒᵖ := MulOpposite.opLinearEquiv K
  have hconj : e.conj (LinearMap.mulRight K q) = LinearMap.mulLeft K (MulOpposite.op q) := by
    ext x; simp [e, LinearEquiv.conj_apply]
  have hdeg : TauCeti.Algebra.deg K Qᵐᵒᵖ = TauCeti.Algebra.deg K Q := by
    have h1 := TauCeti.Algebra.deg_sq K Qᵐᵒᵖ; have h2 := TauCeti.Algebra.deg_sq K Q
    have hfin : Module.finrank K Qᵐᵒᵖ = Module.finrank K Q := e.symm.finrank_eq
    nlinarith
  rw [← e.charpoly_conj (LinearMap.mulRight K q), hconj,
    TauCeti.Algebra.charpoly_mulLeft_eq_reducedCharpoly_pow_deg,
    TauCeti.Algebra.reducedCharpoly_op, hdeg]

private lemma altRazmyslovZubrilin_primeRing_aux {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A)
    (x : Fin (Algebra.piDegree A ^ 2) → A) (y : Fin (Algebra.piDegree A ^ 2 - 1) → A)
    (w : AltRazmyslovRestVar (Algebra.piDegree A) → A) {k : ℕ} (hk : k ≤ Algebra.piDegree A ^ 2)
    (T : IsPrimeRing.PosnerQuotient A →ₗ[Subring.center (IsPrimeRing.PosnerQuotient A)]
      IsPrimeRing.PosnerQuotient A)
    (hchar : let _ := IsPrimeRing.isField_center_posnerQuotient (A := A).toField
      have _ := (IsPrimeRing.posner_theorem (A := A)).2.1
      T.charpoly = primeLeftCharpoly A a) :
    let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
    ∑ J ∈ (Finset.univ : Finset (Fin (Algebra.piDegree A ^ 2))).powersetCard k,
        altRazmyslovEval (Algebra.piDegree A) (fun i ↦ if i ∈ J then T (ι (x i)) else ι (x i))
          (ι ∘ y) (ι ∘ w) =
      primeLeftCharpolyCoeff A k a • altRazmyslovEval (Algebra.piDegree A) (ι ∘ x) (ι ∘ y)
        (ι ∘ w) := by
  let Q := IsPrimeRing.PosnerQuotient A; let K := Subring.center Q
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let _ : Field K := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : IsSimpleRing Q := IsPrimeRing.isSimpleRing_posnerQuotient
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1; have _ := hpos.2.1
  have h := alternatingZubrilin_eq_coeff_charpoly_smul
    (Module.finBasisOfFinrankEq K Q hpos.2.2.2.2.2)
    (altRazmyslovAlternatingMap K (Algebra.piDegree A) (ι ∘ y) (ι ∘ w)) T (ι ∘ x) hk
  dsimp only at hchar; rw [hchar] at h
  simpa only [primeLeftCharpolyCoeff, hk, ↓reduceIte, alternatingZubrilin_def,
    altRazmyslovAlternatingMap_apply, Function.comp_apply] using h

/-- **Razmyslov's characteristic-free trace identity for prime `PI`-rings (left form)**. -/
theorem altRazmyslovZubrilinLeft_primeRing {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A)
    (x : Fin (Algebra.piDegree A ^ 2) → A) (y : Fin (Algebra.piDegree A ^ 2 - 1) → A)
    (w : AltRazmyslovRestVar (Algebra.piDegree A) → A) (k : ℕ) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
      (altRazmyslovZubrilinLeft (Algebra.piDegree A) a x y w k) :
        IsPrimeRing.PosnerQuotient A) =
      primeLeftCharpolyCoeff A k a •
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (altRazmyslovEval (Algebra.piDegree A) x y w) := by
  by_cases hk : k ≤ Algebra.piDegree A ^ 2
  · rw [map_altRazmyslovZubrilinLeft, map_altRazmyslovEval, altRazmyslovZubrilinLeft_def]
    exact altRazmyslovZubrilin_primeRing_aux a x y w hk
      (LinearMap.mulLeft _ (OreLocalization.numeratorRingHom a))
      (primeLeftCharpoly_eq_charpoly_mulLeft A a).symm
  · have hgt := Nat.lt_of_not_ge hk
    rw [primeLeftCharpolyCoeff_of_gt A hgt, zero_smul, altRazmyslovZubrilinLeft,
      zubrilinLeft_of_gt _ _ _ hgt, map_zero]

/-- **Razmyslov's characteristic-free trace identity for prime `PI`-rings (right form)**. -/
theorem altRazmyslovZubrilinRight_primeRing {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A)
    (x : Fin (Algebra.piDegree A ^ 2) → A) (y : Fin (Algebra.piDegree A ^ 2 - 1) → A)
    (w : AltRazmyslovRestVar (Algebra.piDegree A) → A) (k : ℕ) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
      (altRazmyslovZubrilinRight (Algebra.piDegree A) a x y w k) :
        IsPrimeRing.PosnerQuotient A) =
      primeLeftCharpolyCoeff A k a •
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (altRazmyslovEval (Algebra.piDegree A) x y w) := by
  by_cases hk : k ≤ Algebra.piDegree A ^ 2
  · rw [map_altRazmyslovZubrilinRight, map_altRazmyslovEval, altRazmyslovZubrilinRight_def]
    refine altRazmyslovZubrilin_primeRing_aux a x y w hk
      (LinearMap.mulRight _ (OreLocalization.numeratorRingHom a)) ?_
    intro _ _
    have _ := IsPrimeRing.isSimpleRing_posnerQuotient (A := A)
    have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1
    rw [charpoly_mulRight_eq_reducedCharpoly_pow_deg, hpos.2.2.2.2.1]; rfl
  · have hgt := Nat.lt_of_not_ge hk
    rw [primeLeftCharpolyCoeff_of_gt A hgt, zero_smul, altRazmyslovZubrilinRight,
      zubrilinRight_of_gt _ _ _ hgt, map_zero]

/-- The central subring of `Subring.center (IsPrimeRing.PosnerQuotient A)` generated by the image
of `Subring.center A` together with all `primeLeftCharpolyCoeff A k a`. -/
noncomputable def leftTraceCenter (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    Subring (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
  Subring.closure ((Set.range fun z : Subring.center A ↦
      (⟨OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) z.1,
        OreLocalization.numeratorRingHom_mem_center z.2⟩ :
          Subring.center (IsPrimeRing.PosnerQuotient A))) ∪
    {t | ∃ (k : ℕ) (a : A), k ≤ Algebra.piDegree A ^ 2 ∧ primeLeftCharpolyCoeff A k a = t})

/-- The **left trace ring** of a prime `PI`-ring `A` inside `IsPrimeRing.PosnerQuotient A`. -/
noncomputable def leftTraceRing (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    Subring (IsPrimeRing.PosnerQuotient A) :=
  Subring.closure
    (Set.range (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) ∪
      {q | ∃ (k : ℕ) (a : A), k ≤ Algebra.piDegree A ^ 2 ∧
        (primeLeftCharpolyCoeff A k a : IsPrimeRing.PosnerQuotient A) = q})

/-- The central subring of `Subring.center (IsPrimeRing.PosnerQuotient A)` generated by the image
of `Subring.center A` together with all coefficients of `primeReducedCharpoly A a`. -/
noncomputable def reducedTraceCenter (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    Subring (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
  Subring.closure ((Set.range fun z : Subring.center A ↦
      (⟨OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) z.1,
        OreLocalization.numeratorRingHom_mem_center z.2⟩ :
          Subring.center (IsPrimeRing.PosnerQuotient A))) ∪
    {t | ∃ (k : ℕ) (a : A), (primeReducedCharpoly A a).coeff k = t})

/-- The **reduced trace ring** of a prime `PI`-ring `A` inside `IsPrimeRing.PosnerQuotient A`. -/
noncomputable def reducedTraceRing (A : Type u) [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A] :
    Subring (IsPrimeRing.PosnerQuotient A) :=
  Subring.closure
    (Set.range (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) ∪
      {q | ∃ (k : ℕ) (a : A),
        ((primeReducedCharpoly A a).coeff k : IsPrimeRing.PosnerQuotient A) = q})

/-- Every element of `A` maps into `leftTraceRing A`. -/
theorem numeratorRingHom_mem_leftTraceRing {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    (a : A) : (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a :
      IsPrimeRing.PosnerQuotient A) ∈ leftTraceRing A :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)

/-- Every `primeLeftCharpolyCoeff A k a` lies in `leftTraceRing A`. -/
theorem primeLeftCharpolyCoeff_mem_leftTraceRing {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (k : ℕ) (a : A) :
    (primeLeftCharpolyCoeff A k a : IsPrimeRing.PosnerQuotient A) ∈ leftTraceRing A := by
  by_cases hk : k ≤ Algebra.piDegree A ^ 2
  · exact Subring.subset_closure (Or.inr ⟨k, a, hk, rfl⟩)
  · rw [primeLeftCharpolyCoeff_of_gt A (Nat.lt_of_not_ge hk)]; exact Subring.zero_mem _

/-- Every element of `A` maps into `reducedTraceRing A`. -/
theorem numeratorRingHom_mem_reducedTraceRing {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a :
      IsPrimeRing.PosnerQuotient A) ∈ reducedTraceRing A :=
  Subring.subset_closure (Or.inl ⟨a, rfl⟩)

/-- Every coefficient of `primeReducedCharpoly A a` lies in `reducedTraceRing A`. -/
theorem primeReducedCharpoly_coeff_mem_reducedTraceRing {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (k : ℕ) (a : A) :
    ((primeReducedCharpoly A a).coeff k : IsPrimeRing.PosnerQuotient A) ∈ reducedTraceRing A :=
  Subring.subset_closure (Or.inr ⟨k, a, rfl⟩)

private lemma coeff_pow_mem_subring {R S : Type*} [CommRing R] [Ring S] (f : R →+* S)
    (T : Subring S) {p : R[X]} (hp : ∀ j, f (p.coeff j) ∈ T) :
    ∀ m j, f ((p ^ m).coeff j) ∈ T
  | 0, j => by rw [pow_zero, Polynomial.coeff_one]; split_ifs <;> simp [T.one_mem, T.zero_mem]
  | m + 1, j => by
    rw [pow_succ, Polynomial.coeff_mul, map_sum]
    exact T.sum_mem fun ab _ ↦ by
      rw [map_mul]; exact T.mul_mem (coeff_pow_mem_subring f T hp m ab.1) (hp ab.2)

/-- `leftTraceRing A` is contained in `reducedTraceRing A`. -/
theorem leftTraceRing_le_reducedTraceRing (A : Type u) [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] : leftTraceRing A ≤ reducedTraceRing A := Subring.closure_le.mpr <| by
  rintro q (⟨a, rfl⟩ | ⟨k, a, hk, rfl⟩)
  · exact numeratorRingHom_mem_reducedTraceRing a
  · simp only [primeLeftCharpolyCoeff, hk, ↓reduceIte, primeLeftCharpoly_def, Subring.coe_mul]
    exact Subring.mul_mem _
      (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) k)
      (coeff_pow_mem_subring (Subring.center (IsPrimeRing.PosnerQuotient A)).subtype
        (reducedTraceRing A) (fun j ↦ primeReducedCharpoly_coeff_mem_reducedTraceRing j a)
        (Algebra.piDegree A) (Algebra.piDegree A ^ 2 - k))

private lemma altRazmyslovCenterIdeal_mul_primeLeftCharpolyCoeff {A : Type u} [Ring A]
    [IsPrimeRing A] [Algebra.IsPI ℤ A] (k : ℕ) (a : A)
    {c : Subring.center A} (hc : c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A)) :
    ∃ c' ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A),
      (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c.1 :
        IsPrimeRing.PosnerQuotient A) * (primeLeftCharpolyCoeff A k a :
          IsPrimeRing.PosnerQuotient A) =
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c'.1 := by
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  have hA := satisfiesMatrixMultilinearIdentities_of_isPrimeRing A
  rw [altRazmyslovCenterIdeal_def] at hc
  refine Submodule.span_induction (p := fun c _ ↦
      ∃ c' ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A),
        ι c.1 * (primeLeftCharpolyCoeff A k a : IsPrimeRing.PosnerQuotient A) = ι c'.1)
    ?_ ?_ ?_ ?_ hc
  · rintro z ⟨x, y, w, hzw⟩
    let c' : Subring.center A := ⟨altRazmyslovZubrilinLeft (Algebra.piDegree A) a x y w k,
      altRazmyslovZubrilinLeft_mem_center_of_satisfiesMatrixMultilinearIdentities hA a x y w k⟩
    have hc' : c' ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A) := by
      have hsum : c' = ∑ J ∈ (Finset.univ : Finset (Fin (Algebra.piDegree A ^ 2))).powersetCard k,
          (⟨altRazmyslovEval (Algebra.piDegree A) (fun i ↦ if i ∈ J then a * x i else x i) y w,
            altRazmyslovEval_mem_center_of_satisfiesMatrixMultilinearIdentities hA _ y w⟩ :
              Subring.center A) := Subtype.ext (by simp [c', altRazmyslovZubrilinLeft_def])
      rw [hsum]
      exact Ideal.sum_mem _ fun _ _ ↦ by
        rw [altRazmyslovCenterIdeal_def]; exact Ideal.subset_span ⟨_, y, w, rfl⟩
    refine ⟨c', hc', ?_⟩
    have htrace := altRazmyslovZubrilinLeft_primeRing a x y w k
    have hcomm := (Subring.mem_center_iff.mp (primeLeftCharpolyCoeff A k a).2 (ι z.1)).symm
    change ι z.1 * (primeLeftCharpolyCoeff A k a : IsPrimeRing.PosnerQuotient A) =
      ι (altRazmyslovZubrilinLeft (Algebra.piDegree A) a x y w k)
    rw [← hcomm, ← hzw]
    exact htrace.symm
  · exact ⟨0, Ideal.zero_mem _, by simp⟩
  · rintro c₁ c₂ _ _ ⟨c₁', hc₁', h1⟩ ⟨c₂', hc₂', h2⟩
    exact ⟨c₁' + c₂', Ideal.add_mem _ hc₁' hc₂', by
      simp only [Subring.coe_add, map_add, add_mul, h1, h2]⟩
  · rintro r c _ ⟨c', hc', h1⟩
    exact ⟨r * c', Ideal.mul_mem_left _ r hc', by
      simp only [smul_eq_mul, Subring.coe_mul, map_mul, mul_assoc, h1]⟩

/-- **Central conductor invariance**: multiplying any element of
`altRazmyslovCenterIdeal A (Algebra.piDegree A)` by any element of `leftTraceCenter A` stays inside
the image of `altRazmyslovCenterIdeal A (Algebra.piDegree A)`. -/
theorem altRazmyslovCenterIdeal_mul_leftTraceCenter_le {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] {c : Subring.center A}
    (hc : c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A))
    {b : Subring.center (IsPrimeRing.PosnerQuotient A)} (hb : b ∈ leftTraceCenter A) :
    ∃ c' ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A),
      (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c.1 :
        IsPrimeRing.PosnerQuotient A) * (b : IsPrimeRing.PosnerQuotient A) =
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c'.1 := by
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let M : Subring (Subring.center (IsPrimeRing.PosnerQuotient A)) :=
    { carrier := {b | ∀ c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A),
        ∃ c' ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A), ι c.1 * (b : _) = ι c'.1}
      one_mem' := fun c hc ↦ ⟨c, hc, by simp⟩
      zero_mem' := fun _ _ ↦ ⟨0, Ideal.zero_mem _, by simp⟩
      add_mem' := fun {b₁ b₂} h₁ h₂ c hc ↦ by
        obtain ⟨c₁, hc₁, e₁⟩ := h₁ c hc; obtain ⟨c₂, hc₂, e₂⟩ := h₂ c hc
        exact ⟨c₁ + c₂, Ideal.add_mem _ hc₁ hc₂, by
          simp only [Subring.coe_add, mul_add, e₁, e₂, map_add]⟩
      neg_mem' := fun {b} h c hc ↦ by
        obtain ⟨c', hc', e⟩ := h c hc; exact ⟨-c', Submodule.neg_mem _ hc', by simp [e]⟩
      mul_mem' := fun {b₁ b₂} h₁ h₂ c hc ↦ by
        obtain ⟨c₁, hc₁, e₁⟩ := h₁ c hc; obtain ⟨c₂, hc₂, e₂⟩ := h₂ c₁ hc₁
        exact ⟨c₂, hc₂, by simp only [Subring.coe_mul, ← mul_assoc, e₁, e₂]⟩ }
  have hle : leftTraceCenter A ≤ M := Subring.closure_le.mpr <| by
    rintro b (⟨z, rfl⟩ | ⟨k, a, _, rfl⟩) c hc
    · exact ⟨c * z, Ideal.mul_mem_right z _ hc, by simp [ι]⟩
    · exact altRazmyslovCenterIdeal_mul_primeLeftCharpolyCoeff k a hc
  exact hle hb c hc

/-- **Razmyslov–Braun conductor property**: for every `c ∈ altRazmyslovCenterIdeal A (piDegree A)`
and every `b ∈ leftTraceRing A`, `ι c.1 * b ∈ Set.range ι`. -/
theorem altRazmyslovCenterIdeal_mul_leftTraceRing_le {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] {c : Subring.center A}
    (hc : c ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A))
    {b : IsPrimeRing.PosnerQuotient A} (hb : b ∈ leftTraceRing A) :
    (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) c.1 :
      IsPrimeRing.PosnerQuotient A) * b ∈
      Set.range (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)) := by
  let ι := OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) (R := A)
  let I : AddSubgroup A := AddSubgroup.closure
    {x : A | ∃ (d : Subring.center A) (r : A),
      d ∈ altRazmyslovCenterIdeal A (Algebra.piDegree A) ∧ d.1 * r = x}
  have hI_mul : ∀ x ∈ I, ∀ a : A, x * a ∈ I := fun x hx a ↦ by
    refine AddSubgroup.closure_induction (p := fun y _ ↦ y * a ∈ I) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨d, r, hd, h⟩
      exact AddSubgroup.subset_closure ⟨d, r * a, hd, by rw [← h, mul_assoc]⟩
    · simp [I.zero_mem]
    · intro _ _ _ _ h1 h2; rw [add_mul]; exact I.add_mem h1 h2
    · intro _ _ h1; rw [neg_mul]; exact I.neg_mem h1
  let M : Subring (IsPrimeRing.PosnerQuotient A) :=
    { carrier := {q | ∀ x ∈ I, ∃ x' ∈ I, ι x * q = ι x'}
      one_mem' := fun x hx ↦ ⟨x, hx, mul_one _⟩
      zero_mem' := fun _ _ ↦ ⟨0, I.zero_mem, by simp⟩
      add_mem' := fun {q₁ q₂} h₁ h₂ x hx ↦ by
        obtain ⟨x₁, hx₁, e₁⟩ := h₁ x hx; obtain ⟨x₂, hx₂, e₂⟩ := h₂ x hx
        exact ⟨x₁ + x₂, I.add_mem hx₁ hx₂, by rw [mul_add, e₁, e₂, map_add]⟩
      neg_mem' := fun {q} h x hx ↦ by
        obtain ⟨x', hx', e⟩ := h x hx; exact ⟨-x', I.neg_mem hx', by simp [e]⟩
      mul_mem' := fun {q₁ q₂} h₁ h₂ x hx ↦ by
        obtain ⟨x₁, hx₁, e₁⟩ := h₁ x hx; obtain ⟨x₂, hx₂, e₂⟩ := h₂ x₁ hx₁
        exact ⟨x₂, hx₂, by rw [← mul_assoc, e₁, e₂]⟩ }
  have hle : leftTraceRing A ≤ M := Subring.closure_le.mpr <| by
    rintro q (⟨a, rfl⟩ | ⟨k, a, _, rfl⟩) x hx
    · exact ⟨x * a, hI_mul x hx a, by rw [map_mul]⟩
    · refine AddSubgroup.closure_induction
        (p := fun y _ ↦ ∃ y' ∈ I, ι y * (primeLeftCharpolyCoeff A k a : _) = ι y')
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨d, r, hd, rfl⟩
        obtain ⟨d', hd', hd'eq⟩ := altRazmyslovCenterIdeal_mul_primeLeftCharpolyCoeff k a hd
        refine ⟨d'.1 * r, AddSubgroup.subset_closure ⟨d', r, hd', rfl⟩, ?_⟩
        have hcomm := (Subring.mem_center_iff.mp (primeLeftCharpolyCoeff A k a).2 (ι r)).symm
        rw [map_mul, mul_assoc, ← hcomm, ← mul_assoc, hd'eq, map_mul]
      · exact ⟨0, I.zero_mem, by simp⟩
      · rintro _ _ _ _ ⟨y₁, hy₁, e₁⟩ ⟨y₂, hy₂, e₂⟩
        exact ⟨y₁ + y₂, I.add_mem hy₁ hy₂, by rw [map_add, add_mul, e₁, e₂, map_add]⟩
      · rintro _ _ ⟨y₁, hy₁, e₁⟩
        exact ⟨-y₁, I.neg_mem hy₁, by rw [map_neg, neg_mul, e₁, map_neg]⟩
  obtain ⟨x', _, hx'⟩ := hle hb c.1 (AddSubgroup.subset_closure ⟨c, 1, hc, mul_one _⟩)
  exact ⟨x', hx'.symm⟩

private lemma isIntegral_coeff_of_forall_root_isIntegral {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] {p : K[X]} (hp : p.Monic)
    (hroots : ∀ μ : AlgebraicClosure K, (p.map (algebraMap K (AlgebraicClosure K))).IsRoot μ →
      IsIntegral R μ)
    (k : ℕ) : IsIntegral R (p.coeff k) := by
  let Ω := AlgebraicClosure K; let pΩ : Ω[X] := p.map (algebraMap K Ω)
  have hpΩ : pΩ.Monic := hp.map _
  have hprod : pΩ = (pΩ.roots.map fun μ ↦ X - C μ).prod :=
    (IsAlgClosed.splits pΩ).eq_prod_roots_of_monic hpΩ
  have hmem : ∀ s : Multiset Ω, (∀ μ ∈ s, IsIntegral R μ) →
      ∀ j, IsIntegral R ((s.map fun μ ↦ X - C μ).prod.coeff j) := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty =>
      intro _ j; simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
      split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
    | cons μ s ih =>
      intro hs j; rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coeff_mul]
      refine IsIntegral.sum _ fun ab _ ↦ ?_
      have hX : IsIntegral R ((X : Ω[X]).coeff ab.1) := by
        rw [Polynomial.coeff_X]; split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
      have hC : IsIntegral R ((C μ : Ω[X]).coeff ab.1) := by
        rw [Polynomial.coeff_C]
        split_ifs <;> [exact hs μ (Multiset.mem_cons_self μ s); exact isIntegral_zero]
      rw [Polynomial.coeff_sub]
      exact (hX.sub hC).mul (ih (fun ν hν ↦ hs ν (Multiset.mem_cons_of_mem hν)) ab.2)
  have hΩ : IsIntegral R (algebraMap K Ω (p.coeff k)) := by
    rw [← Polynomial.coeff_map, show p.map (algebraMap K Ω) = pΩ from rfl, hprod]
    exact hmem pΩ.roots (fun μ hμ ↦ hroots μ ((Polynomial.mem_roots hpΩ.ne_zero).mp hμ)) k
  rcases hΩ with ⟨q, hqmon, hqeval⟩
  refine ⟨q, hqmon, (algebraMap K Ω).injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq R K Ω]; exact hqeval

/-- **Integrality of reduced characteristic polynomial coefficients over `leftTraceCenter A`**. -/
theorem isIntegral_primeReducedCharpoly_coeff_leftTraceCenter {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (a : A) (k : ℕ) :
    IsIntegral (leftTraceCenter A) ((primeReducedCharpoly A a).coeff k) := by
  let Q := IsPrimeRing.PosnerQuotient A; let K := Subring.center Q
  let _ : Field K := IsPrimeRing.isField_center_posnerQuotient.toField
  refine isIntegral_coeff_of_forall_root_isIntegral (monic_primeReducedCharpoly A a) ?_ k
  intro μ hμ
  have hcoeff_mem : ∀ j, (primeLeftCharpoly A a).coeff j ∈ leftTraceCenter A := fun j ↦ by
    by_cases hj : j ≤ Algebra.piDegree A ^ 2
    · let r := Algebra.piDegree A ^ 2 - j
      have hr : r ≤ Algebra.piDegree A ^ 2 := Nat.sub_le _ _
      have hrj : Algebra.piDegree A ^ 2 - r = j := Nat.sub_sub_self hj
      have heq : (primeLeftCharpoly A a).coeff j = (-1 : K) ^ r * primeLeftCharpolyCoeff A r a := by
        simp only [primeLeftCharpolyCoeff, hr, ↓reduceIte, hrj, ← mul_assoc, ← mul_pow,
          neg_one_mul, neg_neg, one_pow, one_mul]
      rw [heq]
      exact Subring.mul_mem _ (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) r)
        (Subring.subset_closure (Or.inr ⟨r, a, hr, rfl⟩))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_primeLeftCharpoly]; omega)]
      exact Subring.zero_mem _
  let q : Polynomial (leftTraceCenter A) :=
    ∑ j ∈ Finset.range (Algebra.piDegree A ^ 2 + 1),
      Polynomial.monomial j ⟨(primeLeftCharpoly A a).coeff j, hcoeff_mem j⟩
  have hqmap : q.map (leftTraceCenter A).subtype = primeLeftCharpoly A a := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
    change (q.map (leftTraceCenter A).subtype).coeff j = (primeLeftCharpoly A a).coeff j
    rw [Polynomial.coeff_map]
    change (leftTraceCenter A).subtype (Polynomial.lcoeff _ j q) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hj
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_primeLeftCharpoly]; omega),
        map_zero]
  have hqmon : q.Monic := by
    have hmon' : (q.map (leftTraceCenter A).subtype).Monic := by
      rw [hqmap]; exact monic_primeLeftCharpoly A a
    rw [Polynomial.Monic, Polynomial.leadingCoeff] at hmon' ⊢
    have hdeg : q.natDegree = (q.map (leftTraceCenter A).subtype).natDegree :=
      (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective q).symm
    apply Subtype.ext
    change (leftTraceCenter A).subtype (q.coeff q.natDegree) = 1
    rw [← Polynomial.coeff_map, hdeg]; exact hmon'
  refine ⟨q, hqmon, ?_⟩
  have hmap : q.map (algebraMap (leftTraceCenter A) (AlgebraicClosure K)) =
      (primeLeftCharpoly A a).map (algebraMap K (AlgebraicClosure K)) := by
    rw [← hqmap, Polynomial.map_map]; rfl
  have hpos := (IsPrimeRing.posner_theorem (A := A)).2.2.1
  rw [Polynomial.eval₂_eq_eval_map, hmap, primeLeftCharpoly_def, Polynomial.map_pow,
    Polynomial.eval_pow, Polynomial.IsRoot.def.mp hμ, zero_pow (by omega)]

/-- **Integrality transfer for reduced characteristic polynomial coefficients**: if `ι a` is
integral over a commutative ring `R` acting through `Subring.center (PosnerQuotient A)`, then every
coefficient of `primeReducedCharpoly A a` is integral over `R`. -/
theorem isIntegral_primeReducedCharpoly_coeff_of_isIntegral {R : Type*} {A : Type u}
    [CommRing R] [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    [Algebra R (Subring.center (IsPrimeRing.PosnerQuotient A))]
    [Algebra R (IsPrimeRing.PosnerQuotient A)]
    [IsScalarTower R (Subring.center (IsPrimeRing.PosnerQuotient A))
      (IsPrimeRing.PosnerQuotient A)]
    (a : A)
    (ha : IsIntegral R (OreLocalization.numeratorRingHom
      (S := IsPrimeRing.centerNonZero A) a : IsPrimeRing.PosnerQuotient A)) (k : ℕ) :
    IsIntegral R ((primeReducedCharpoly A a).coeff k) := by
  let Q := IsPrimeRing.PosnerQuotient A; let K := Subring.center Q
  let _ : Field K := IsPrimeRing.isField_center_posnerQuotient.toField
  have _ : IsSimpleRing Q := IsPrimeRing.isSimpleRing_posnerQuotient
  have hpos := IsPrimeRing.posner_theorem (A := A); have _ := hpos.1; have _ := hpos.2.1
  rcases ha with ⟨q, hqmon, hqeval⟩
  refine isIntegral_coeff_of_forall_root_isIntegral (monic_primeReducedCharpoly A a) ?_ k
  intro μ hμ
  have hmin_root := (TauCeti.Algebra.isRoot_reducedCharpoly_iff_isRoot_minpoly K _ μ).mp hμ
  have hdvd : minpoly K
      (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a : Q) ∣
      q.map (algebraMap R K) :=
    minpoly.dvd K _ (by rw [Polynomial.aeval_map_algebraMap]; exact hqeval)
  have hdvdΩ :
      (minpoly K (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) a : Q)).map
        (algebraMap K (AlgebraicClosure K)) ∣
      q.map (algebraMap R (AlgebraicClosure K)) := by
    rw [IsScalarTower.algebraMap_eq R K (AlgebraicClosure K), ← Polynomial.map_map]
    exact Polynomial.map_dvd _ hdvd
  refine ⟨q, hqmon, ?_⟩
  rcases hdvdΩ with ⟨s, hs⟩
  rw [Polynomial.eval₂_eq_eval_map, hs, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hmin_root,
    zero_mul]

end PrimePIRings

/-! ### 5. Concrete Non-Degenerate Witnesses -/

example :
    (∀ M : Matrix (Fin 2) (Fin 2) ℤ, (LinearMap.mulLeft ℤ M).charpoly = M.charpoly ^ 2) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2),
      (LinearMap.mulLeft (ZMod 2) M).charpoly = M.charpoly ^ 2) ∧
    (∀ (a : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x : Fin 4 → Matrix (Fin 2) (Fin 2) (ZMod 2))
      (y : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod 2))
      (w : AltRazmyslovRestVar 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)),
      altRazmyslovZubrilinLeft 2 a x y w 1 =
        (-(a.charpoly ^ 2).coeff 3) • altRazmyslovEval 2 x y w) :=
  ⟨fun M ↦ charpoly_mulLeft_matrix_eq_charpoly_pow M,
   fun M ↦ charpoly_mulLeft_matrix_eq_charpoly_pow M,
   fun a x y w ↦ by simpa using altRazmyslovZubrilinLeft_matrix a x y w (k := 1) (by omega)⟩

end PaperLib.RingTheory.PolynomialIdentity

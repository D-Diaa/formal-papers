/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.KnotTheory.TorusKnot
public import TauCeti.KnotTheory.TristramLevine.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.Analysis.Complex.Circle

/-!
# Bidiagonal Seifert Matrix Diagonalization and Torus Knot Alexander Polynomials

This module develops the cyclotomic Alexander polynomial, exact Seifert genus,
numerical-semigroup alternating coefficient formula, unimodular Kronecker Seifert matrix, and
explicit trigonometric diagonalization of the Tristram--Levine form for coprime $(p, q)$ torus
knots, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.KnotTheory.CrowellBlochRossoJones.torusAlexanderPoly`: product of cyclotomic
  polynomials $\Phi_d(X)$ over divisors $d \mid pq$ dividing neither $p$ nor $q$.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.torusGenus`: Seifert genus
  $\lfloor (p - 1)(q - 1) / 2 \rfloor$.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.torusAlexanderLaurent`: Conway-normalized Laurent
  Alexander polynomial $T^{-g(p,q)} \Delta_{p,q}(T)$ in $\mathbb{Z}[T, T^{-1}]$.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.bidiagMat`: lower bidiagonal $r \times r$ Seifert
  block with $-1$ on the diagonal and $+1$ on the subdiagonal.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.torusSeifertMatrix`: standard $(p - 1)(q - 1) \times
  (p - 1)(q - 1)$ Kronecker Seifert matrix $-(B_{p-1} \otimes B_{q-1})$.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.bidiagEigenvectorMatrix`: explicit
  $(m - 1) \times (m - 1)$ complex trigonometric matrix $P_m$ diagonalizing $B_{m-1}$ and
  $B_{m-1}^{\mathsf{T}}$.

## Main results

* `PaperLib.KnotTheory.CrowellBlochRossoJones.two_mul_torusGenus`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.torusAlexanderPoly_mul_X_pow_sub_one`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.torusAlexanderPoly_monic`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.natDegree_torusAlexanderPoly`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.natDegree_torusAlexanderPoly_eq_two_mul_torusGenus`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.eval_one_torusAlexanderPoly`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.invert_torusAlexanderLaurent`: cyclotomic quotient
  identity, monicity, degree, normalization at $1$, and palindromy.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.coeff_torusAlexanderPoly_semigroup`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.coeff_torusAlexanderPoly_mem`: numerical-semigroup
  $\langle p, q\rangle$ alternating $\pm 1$ coefficient formula and $\{-1, 0, 1\}$ bound.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.det_bidiagMat`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.det_torusSeifertMatrix`: determinants of $B_r$ and
  unimodularity $\det V_{p,q} = 1$.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.sin_rootAngle_pos`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.bidiagMat_transpose_mulVec_bidiagEigenvectorMatrix`,
  `conjTranspose_mul_bidiagMat_mul_bidiagEigenvectorMatrix`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.det_bidiagEigenvectorMatrix_ne_zero`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.det_kronecker_bidiagEigenvectorMatrix_ne_zero`, and
  `conjTranspose_kronecker_mul_tristramLevineForm_torusSeifertMatrix` (in
  `PaperLib.KnotTheory.CrowellBlochRossoJones`): trigonometric generalized-eigenvector identity,
  block diagonalization, nonsingularity, and Kronecker diagonalization of the Tristram--Levine
  Hermitian form.
* `PaperLib.KnotTheory.CrowellBlochRossoJones.alexander_torusSeifertMatrix`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.det_sub_transpose_torusSeifertMatrix`,
  `PaperLib.KnotTheory.CrowellBlochRossoJones.torusKnot_cyclotomicAlexander_genusExact`:
  Seifert-matrix Alexander polynomial identification, $\det(V_{p,q} - V_{p,q}^{\mathsf{T}}) = 1$,
  and smooth torus-knot embedding coordinate-swap symmetry.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Chapters 6 and 8, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), De Gruyter Studies in Mathematics 5, Chapters 3 and 8,
  ISBN 3-11-017005-1.
* J. C. Rosales and P. A. García-Sánchez, *Numerical Semigroups* (2009), Developments in Mathematics
  20, Chapters 1--2, doi:10.1007/978-1-4419-0160-6, ISBN 978-1-4419-0159-0.

## Tags

torus knot, Seifert matrix, Alexander polynomial, Tristram--Levine form, bidiagonal matrix,
numerical semigroup
-/

public section

namespace PaperLib.KnotTheory.CrowellBlochRossoJones

open Matrix Polynomial LaurentPolynomial
open scoped BigOperators ComplexConjugate Kronecker

/-! ### 1. Cyclotomic Alexander Polynomial, Semigroup Expansion, and Seifert Matrix -/

/-- The `(p, q)` torus knot Alexander polynomial in `ℤ[X]`, defined as the product of
cyclotomic polynomials `Φ_d(X)` over divisors `d ∣ p * q` dividing neither `p` nor `q`. -/
@[expose] noncomputable def torusAlexanderPoly (p q : ℕ) : ℤ[X] :=
  ∏ d ∈ (p * q).divisors.filter (fun d ↦ ¬ d ∣ p ∧ ¬ d ∣ q), Polynomial.cyclotomic d ℤ

/-- Definitional expansion of `torusAlexanderPoly`. -/
theorem torusAlexanderPoly_def (p q : ℕ) :
    torusAlexanderPoly p q =
      ∏ d ∈ (p * q).divisors.filter (fun d ↦ ¬ d ∣ p ∧ ¬ d ∣ q), Polynomial.cyclotomic d ℤ := rfl

/-- Symmetry of `torusAlexanderPoly` in `p` and `q`. -/
theorem torusAlexanderPoly_comm (p q : ℕ) : torusAlexanderPoly p q = torusAlexanderPoly q p := by
  simp only [torusAlexanderPoly_def, mul_comm p q, and_comm (a := ¬ _ ∣ p)]

/-- Exact Seifert genus `((p - 1) * (q - 1)) / 2` of the `(p, q)` torus knot. -/
@[expose] def torusGenus (p q : ℕ) : ℕ := ((p - 1) * (q - 1)) / 2

/-- Definitional formula for `torusGenus`. -/
theorem torusGenus_def (p q : ℕ) : torusGenus p q = ((p - 1) * (q - 1)) / 2 := rfl

/-- Symmetry of `torusGenus` in `p` and `q`. -/
theorem torusGenus_comm (p q : ℕ) : torusGenus p q = torusGenus q p := by
  simp [torusGenus, mul_comm]

/-- Conway-normalized Laurent Alexander polynomial `T (-g) * Δ(T)` of the `(p, q)` torus knot. -/
@[expose] noncomputable def torusAlexanderLaurent (p q : ℕ) : ℤ[T;T⁻¹] :=
  T (-(torusGenus p q : ℤ)) * (torusAlexanderPoly p q).toLaurent

/-- Definitional expansion of `torusAlexanderLaurent`. -/
theorem torusAlexanderLaurent_def (p q : ℕ) :
    torusAlexanderLaurent p q = T (-(torusGenus p q : ℤ)) * (torusAlexanderPoly p q).toLaurent :=
  rfl

/-- Symmetry of `torusAlexanderLaurent` in `p` and `q`. -/
theorem torusAlexanderLaurent_comm (p q : ℕ) :
    torusAlexanderLaurent p q = torusAlexanderLaurent q p := by
  rw [torusAlexanderLaurent_def, torusAlexanderLaurent_def, torusGenus_comm,
    torusAlexanderPoly_comm]

/-- Lower bidiagonal `r × r` Seifert block with `-1` on the diagonal and `+1` on the subdiagonal. -/
@[expose] def bidiagMat (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun a b ↦ if a = b then -1 else if a.1 = b.1 + 1 then 1 else 0

/-- Definitional expansion of `bidiagMat`. -/
theorem bidiagMat_def (r : ℕ) :
    bidiagMat r = Matrix.of fun a b ↦ if a = b then -1 else if a.1 = b.1 + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `bidiagMat`. -/
@[simp, grind =]
theorem bidiagMat_apply (r : ℕ) (a b : Fin r) :
    bidiagMat r a b = if a = b then -1 else if a.1 = b.1 + 1 then 1 else 0 := rfl

/-- Standard `(p - 1)(q - 1) × (p - 1)(q - 1)` Seifert matrix for the `(p, q)` torus knot. -/
@[expose] def torusSeifertMatrix (p q : ℕ) :
    Matrix (Fin (p - 1) × Fin (q - 1)) (Fin (p - 1) × Fin (q - 1)) ℤ :=
  -(bidiagMat (p - 1) ⊗ₖ bidiagMat (q - 1))

/-- Definitional formula for `torusSeifertMatrix`. -/
theorem torusSeifertMatrix_def (p q : ℕ) :
    torusSeifertMatrix p q = -(bidiagMat (p - 1) ⊗ₖ bidiagMat (q - 1)) := rfl

/-- Entrywise evaluation of `torusSeifertMatrix`. -/
@[simp, grind =]
theorem torusSeifertMatrix_apply (p q : ℕ) (i j : Fin (p - 1) × Fin (q - 1)) :
    torusSeifertMatrix p q i j = -(bidiagMat (p - 1) i.1 j.1 * bidiagMat (q - 1) i.2 j.2) := rfl

private lemma even_pred_mul_pred {p q : ℕ} (hcop : Nat.Coprime p q) :
    Even ((p - 1) * (q - 1)) := by
  rcases Nat.even_or_odd (p - 1) with hp | ⟨a, ha⟩; · exact hp.mul_right _
  rcases Nat.even_or_odd (q - 1) with hq | ⟨b, hb⟩; · exact hq.mul_left _
  exfalso
  have hp0 : p ≠ 0 := by rintro rfl; simp at ha
  have hq0 : q ≠ 0 := by rintro rfl; simp at hb
  have h2 : 2 ∣ Nat.gcd p q := Nat.dvd_gcd ⟨a + 1, by omega⟩ ⟨b + 1, by omega⟩
  rw [hcop] at h2; omega

/-- Twice `torusGenus p q` equals `(p - 1) * (q - 1)` whenever `p` and `q` are coprime. -/
theorem two_mul_torusGenus {p q : ℕ} (hcop : Nat.Coprime p q) :
    2 * torusGenus p q = (p - 1) * (q - 1) := by
  obtain ⟨k, hk⟩ := even_pred_mul_pred hcop; rw [torusGenus_def, hk]; omega

/-- Cyclotomic product identity `(X ^ p - 1) * (X ^ q - 1) * torusAlexanderPoly p q =
(X ^ (p * q) - 1) * (X - 1)` for coprime `p, q ≥ 1`. -/
theorem torusAlexanderPoly_mul_X_pow_sub_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (X ^ p - 1) * (X ^ q - 1) * torusAlexanderPoly p q = (X ^ (p * q) - 1) * (X - 1) := by
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  have hinter : p.divisors ∩ q.divisors = {1} := by
    ext d; simp only [Nat.mem_divisors, Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hdp, _⟩, ⟨hdq, _⟩⟩ ↦ Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hdp hdq),
      fun h ↦ h ▸ ⟨⟨one_dvd _, by omega⟩, ⟨one_dvd _, by omega⟩⟩⟩
  have hsub : p.divisors ∪ q.divisors ⊆ (p * q).divisors := fun d hd ↦ by
    simp only [Nat.mem_divisors, Finset.mem_union] at hd ⊢
    rcases hd with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨dvd_mul_of_dvd_left h q, hpq_pos.ne'⟩
    · exact ⟨dvd_mul_of_dvd_right h p, hpq_pos.ne'⟩
  have hsdiff : (p * q).divisors \ (p.divisors ∪ q.divisors) =
      (p * q).divisors.filter (fun d ↦ ¬ d ∣ p ∧ ¬ d ∣ q) := by
    ext d; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    have hp0 : p ≠ 0 := by omega
    have hq0 : q ≠ 0 := by omega
    tauto
  have hprod_pq : (∏ d ∈ p.divisors, Polynomial.cyclotomic d ℤ) *
      (∏ d ∈ q.divisors, Polynomial.cyclotomic d ℤ) =
      (∏ d ∈ p.divisors ∪ q.divisors, Polynomial.cyclotomic d ℤ) * (X - 1) := by
    rw [← Finset.prod_union_inter, hinter, Finset.prod_singleton, Polynomial.cyclotomic_one]
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hp ℤ,
    ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hq ℤ,
    ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hpq_pos ℤ, hprod_pq, torusAlexanderPoly_def,
    ← hsdiff, mul_assoc, mul_comm (X - 1 : ℤ[X]), ← mul_assoc,
    mul_comm (∏ d ∈ p.divisors ∪ q.divisors, Polynomial.cyclotomic d ℤ), Finset.prod_sdiff hsub]

/-- `torusAlexanderPoly p q` is monic for all `p, q : ℕ`. -/
theorem torusAlexanderPoly_monic (p q : ℕ) : (torusAlexanderPoly p q).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.cyclotomic.monic d ℤ

/-- Degree formula `(torusAlexanderPoly p q).natDegree = (p - 1) * (q - 1)`. -/
theorem natDegree_torusAlexanderPoly {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (torusAlexanderPoly p q).natDegree = (p - 1) * (q - 1) := by
  have hm (k : ℕ) (hk : 1 ≤ k) : ((X : ℤ[X]) ^ k - 1).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega)
  have hd (k : ℕ) : ((X : ℤ[X]) ^ k - 1).natDegree = k := by
    simpa using Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := k) (a := 1)
  have hm1 : (X - 1 : ℤ[X]).Monic := by simpa using Polynomial.monic_X_sub_C (1 : ℤ)
  have hd1 : (X - 1 : ℤ[X]).natDegree = 1 := by
    simpa using Polynomial.natDegree_X_sub_C (R := ℤ) (1 : ℤ)
  have h1 := congrArg Polynomial.natDegree (torusAlexanderPoly_mul_X_pow_sub_one hp hq hcop)
  rw [((hm p hp).mul (hm q hq)).natDegree_mul (torusAlexanderPoly_monic p q),
    (hm p hp).natDegree_mul (hm q hq),
    (hm (p * q) (Nat.mul_pos hp hq)).natDegree_mul hm1,
    hd p, hd q, hd (p * q), hd1] at h1
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp; obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hq
  simp only [Nat.add_sub_cancel_left] at h1 ⊢; nlinarith

/-- Degree-genus link `(torusAlexanderPoly p q).natDegree = 2 * torusGenus p q`. -/
theorem natDegree_torusAlexanderPoly_eq_two_mul_torusGenus {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (torusAlexanderPoly p q).natDegree = 2 * torusGenus p q := by
  rw [natDegree_torusAlexanderPoly hp hq hcop, two_mul_torusGenus hcop]

/-- Evaluation at `1`: `(torusAlexanderPoly p q).eval 1 = 1` for coprime `p, q ≥ 1`. -/
theorem eval_one_torusAlexanderPoly {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    (torusAlexanderPoly p q).eval 1 = 1 := by
  have hid := torusAlexanderPoly_mul_X_pow_sub_one hp hq hcop
  have hg (k : ℕ) : (X : ℤ[X]) ^ k - 1 = (∑ i ∈ Finset.range k, X ^ i) * (X - 1) :=
    (geom_sum_mul (X : ℤ[X]) k).symm
  rw [hg p, hg q, hg (p * q)] at hid
  have hfac : (X - 1 : ℤ[X]) * (X - 1) *
      ((∑ i ∈ Finset.range p, X ^ i) * (∑ j ∈ Finset.range q, X ^ j) * torusAlexanderPoly p q) =
      (X - 1 : ℤ[X]) * (X - 1) * (∑ k ∈ Finset.range (p * q), X ^ k) := by
    linear_combination hid
  have hX1 := Polynomial.X_sub_C_ne_zero (1 : ℤ)
  have heval := congrArg (Polynomial.eval 1) (mul_left_cancel₀ (mul_ne_zero hX1 hX1) hfac)
  have hs (k : ℕ) : Polynomial.eval 1 (∑ i ∈ Finset.range k, (X : ℤ[X]) ^ i) = (k : ℤ) := by simp
  simp only [Polynomial.eval_mul, hs] at heval; push_cast at heval
  exact mul_left_cancel₀ (by positivity : ((p : ℤ) * q) ≠ 0) (by linear_combination heval)

/-- Palindromic symmetry `invert (torusAlexanderLaurent p q) = torusAlexanderLaurent p q`. -/
theorem invert_torusAlexanderLaurent {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    invert (torusAlexanderLaurent p q) = torusAlexanderLaurent p q := by
  have hid := congrArg (Polynomial.toLaurent (R := ℤ))
    (torusAlexanderPoly_mul_X_pow_sub_one hp hq hcop)
  simp only [map_mul, map_sub, map_one, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X] at hid
  let g : ℕ := torusGenus p q
  have hg2 : 2 * (g : ℤ) = (p : ℤ) * q + 1 - p - q := by
    have h2 : (2 * g : ℤ) = ((p - 1 : ℕ) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
      exact_mod_cast two_mul_torusGenus hcop
    rw [Nat.cast_sub hp, Nat.cast_sub hq, Nat.cast_one] at h2; linarith
  have hL : (T (p : ℤ) - 1 : ℤ[T;T⁻¹]) * (T (q : ℤ) - 1) * torusAlexanderLaurent p q =
      (T ((p * q : ℕ) : ℤ) - 1) * (T 1 - 1) * T (-(g : ℤ)) := by
    rw [torusAlexanderLaurent_def]; linear_combination T (-(g : ℤ)) * hid
  have hinv := congrArg (invert (R := ℤ)) hL
  have hisub (k : ℤ) : invert (T k - 1 : ℤ[T;T⁻¹]) = -T (-k) * (T k - 1) := by
    simp only [map_sub, invert_T, map_one]
    have hT : (T (-k) : ℤ[T;T⁻¹]) * T k = 1 := by rw [← T_add, neg_add_cancel, T_zero]
    linear_combination hT
  simp only [map_mul, hisub, invert_T] at hinv
  have hT_eq : (T (-((p * q : ℕ) : ℤ)) : ℤ[T;T⁻¹]) * T (-1) * T (-(-(g : ℤ))) =
      T (-(p : ℤ)) * T (-(q : ℤ)) * T (-(g : ℤ)) := by
    rw [← T_add, ← T_add, ← T_add, ← T_add]; congr 1; push_cast; omega
  have hcancel : (T (-(p : ℤ)) : ℤ[T;T⁻¹]) * T (-(q : ℤ)) *
      ((T (p : ℤ) - 1) * (T (q : ℤ) - 1) * invert (torusAlexanderLaurent p q)) =
      (T (-(p : ℤ)) : ℤ[T;T⁻¹]) * T (-(q : ℤ)) *
        ((T (p : ℤ) - 1) * (T (q : ℤ) - 1) * torusAlexanderLaurent p q) := by
    calc _ = (-T (-(p : ℤ)) * (T (p : ℤ) - 1)) * (-T (-(q : ℤ)) * (T (q : ℤ) - 1)) *
              invert (torusAlexanderLaurent p q) := by ring
      _ = (T (-((p * q : ℕ) : ℤ)) * T (-1) * T (-(-(g : ℤ)))) *
            ((T ((p * q : ℕ) : ℤ) - 1) * (T 1 - 1)) := by rw [hinv]; ring
      _ = (T (-(p : ℤ)) * T (-(q : ℤ)) * T (-(g : ℤ))) *
            ((T ((p * q : ℕ) : ℤ) - 1) * (T 1 - 1)) := by rw [hT_eq]
      _ = _ := by linear_combination -(T (-(p : ℤ)) * T (-(q : ℤ))) * hL
  have hTp : (T (p : ℤ) - 1 : ℤ[T;T⁻¹]) ≠ 0 :=
    T_zero (R := ℤ) ▸ T_sub_T_ne_zero (by omega : (p : ℤ) ≠ 0)
  have hTq : (T (q : ℤ) - 1 : ℤ[T;T⁻¹]) ≠ 0 :=
    T_zero (R := ℤ) ▸ T_sub_T_ne_zero (by omega : (q : ℤ) ≠ 0)
  have h1 := ((isUnit_T (R := ℤ) (-(p : ℤ))).mul (isUnit_T (R := ℤ) (-(q : ℤ)))).mul_left_cancel
    (by simpa only [mul_assoc] using hcancel)
  exact mul_left_cancel₀ (mul_ne_zero hTp hTq) (by simpa only [mul_assoc] using h1)

private lemma semigroup_rep_unique {p q n : ℕ} (hcop : Nat.Coprime p q) (hn : n < p * q)
    {a₁ b₁ a₂ b₂ : ℕ} (h₁ : a₁ * p + b₁ * q = n) (h₂ : a₂ * p + b₂ * q = n) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (fun h ↦ by subst h; simp at hn)
  have hq0 : 0 < q := Nat.pos_of_ne_zero (fun h ↦ by subst h; simp at hn)
  have ha1 : a₁ < q := by nlinarith [hp0]
  have ha2 : a₂ < q := by nlinarith [hp0]
  have heq : ((a₁ : ℤ) - a₂) * p = ((b₂ : ℤ) - b₁) * q := by
    have h := congrArg (Nat.cast (R := ℤ)) (h₁.trans h₂.symm); push_cast at h; linarith
  have hcopZ : IsCoprime (q : ℤ) (p : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
  have hdvd : (q : ℤ) ∣ ((a₁ : ℤ) - a₂) :=
    hcopZ.dvd_of_dvd_mul_right ⟨(b₂ : ℤ) - b₁, by linarith⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk0 : k = 0 := by nlinarith
  rw [hk0, mul_zero] at hk
  have ha_eq : a₁ = a₂ := by omega
  refine ⟨ha_eq, ?_⟩; subst ha_eq
  exact_mod_cast ((mul_eq_zero.mp (by linarith : ((b₁ : ℤ) - b₂) * q = 0)).resolve_right
    (by omega) |> sub_eq_zero.mp)

/-- Numerical semigroup `⟨p, q⟩` alternating `±1` coefficient formula for `torusAlexanderPoly p q`
on degrees `n < p * q`. -/
theorem coeff_torusAlexanderPoly_semigroup {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) {n : ℕ} (hn : n < p * q)
    [Decidable (∃ a b : ℕ, a * p + b * q = n)]
    [Decidable (1 ≤ n ∧ ∃ a b : ℕ, a * p + b * q = n - 1)] :
    (torusAlexanderPoly p q).coeff n =
      (if ∃ a b : ℕ, a * p + b * q = n then 1 else 0) -
        (if 1 ≤ n ∧ ∃ a b : ℕ, a * p + b * q = n - 1 then 1 else 0) := by
  classical
  -- Step 1: Identify `(1 - X ^ (p * q)) * Δ_{p,q} = (1 - X) * GP * GQ` via finite geometric sums.
  let GP : ℤ[X] := ∑ a ∈ Finset.range q, X ^ (a * p)
  let GQ : ℤ[X] := ∑ b ∈ Finset.range p, X ^ (b * q)
  have hGP : (1 - X ^ p : ℤ[X]) * GP = 1 - X ^ (p * q) := by
    have h := geom_sum_mul ((X : ℤ[X]) ^ p) q
    rw [show (∑ i ∈ Finset.range q, ((X : ℤ[X]) ^ p) ^ i) = GP from
      Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm p i], ← pow_mul] at h
    linear_combination -h
  have hGQ : (1 - X ^ q : ℤ[X]) * GQ = 1 - X ^ (p * q) := by
    have h := geom_sum_mul ((X : ℤ[X]) ^ q) p
    rw [show (∑ i ∈ Finset.range p, ((X : ℤ[X]) ^ q) ^ i) = GQ from
      Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, mul_comm q i], ← pow_mul, mul_comm q p] at h
    linear_combination -h
  have hid : (1 - X ^ p : ℤ[X]) * (1 - X ^ q) * torusAlexanderPoly p q =
      (1 - X ^ (p * q)) * (1 - X) := by
    linear_combination torusAlexanderPoly_mul_X_pow_sub_one (by omega) (by omega) hcop
  have hpq0 : p * q ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have h1pq_ne : (1 - X ^ (p * q) : ℤ[X]) ≠ 0 := fun h0 ↦ by
    have hd := congrArg (fun f : ℤ[X] ↦ f.coeff (p * q)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hd
    simp [hpq0] at hd
  have heq : (1 - X ^ (p * q) : ℤ[X]) * torusAlexanderPoly p q = (1 - X) * (GP * GQ) :=
    mul_left_cancel₀ h1pq_ne (by linear_combination -(1 -
      X ^ (p * q)) * torusAlexanderPoly p q * hGP -
      ((1 - X ^ p) * GP) * torusAlexanderPoly p q * hGQ + (GP * GQ) * hid)
  -- Step 2: Below `p * q`, unique semigroup representation makes `(GP * GQ).coeff m` an indicator.
  have hcoeff_G (m : ℕ) (hm : m < p * q) :
      (GP * GQ).coeff m = if ∃ a b : ℕ, a * p + b * q = m then (1 : ℤ) else 0 := by
    have hexp : GP * GQ =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range p, (X : ℤ[X]) ^ (a * p + b * q) := by
      simp only [GP, GQ, Finset.sum_mul, Finset.mul_sum, pow_add]; exact Finset.sum_comm
    rw [hexp]; change (Polynomial.lcoeff ℤ m) _ = _
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    by_cases hmem : ∃ a b : ℕ, a * p + b * q = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)]
      obtain ⟨a₀, b₀, hab₀⟩ := hmem
      refine (Finset.sum_eq_single a₀ (fun a _ hne ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun hab ↦ (hne (semigroup_rep_unique hcop hm hab.symm hab₀).1).elim)
        (fun h ↦ absurd (Finset.mem_range.mpr (by nlinarith)) h)).trans ?_
      refine (Finset.sum_eq_single b₀ (fun b _ hne ↦ ite_eq_right_iff.mpr fun hab ↦
          (hne (semigroup_rep_unique hcop hm hab.symm hab₀).2).elim)
        (fun h ↦ absurd (Finset.mem_range.mpr (by nlinarith)) h)).trans (by simp [hab₀.symm])
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun hab ↦ False.elim (hmem ⟨a, b, hab.symm⟩)
  -- Step 3: Extract the degree-`n` coefficient from `(1 - X ^ (p * q)) * Δ = (1 - X) * GP * GQ`.
  have hlhs : ((1 - X ^ (p * q) : ℤ[X]) * torusAlexanderPoly p q).coeff n =
      (torusAlexanderPoly p q).coeff n := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun _ ↦ by omega), sub_zero]
  have hrhs : ((1 - X : ℤ[X]) * (GP * GQ)).coeff n =
      (GP * GQ).coeff n - (if 1 ≤ n then (GP * GQ).coeff (n - 1) else 0) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub]
    rcases n with _ | m <;> simp [Polynomial.coeff_X_mul]
  rw [← hlhs, heq, hrhs, hcoeff_G n hn]
  by_cases hn1 : 1 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h), hcoeff_G (n - 1) (by omega)]
    by_cases h0 : ∃ a b : ℕ, a * p + b * q = n <;>
      by_cases hsub : ∃ a b : ℕ, a * p + b * q = n - 1 <;> simp [hn1, h0, hsub]
  · by_cases h0 : ∃ a b : ℕ, a * p + b * q = n <;> simp [hn1, h0]

/-- All coefficients of `torusAlexanderPoly p q` belong to `{-1, 0, 1}`. -/
theorem coeff_torusAlexanderPoly_mem {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (n : ℕ) :
    (torusAlexanderPoly p q).coeff n ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  by_cases hn : n < p * q
  · rw [coeff_torusAlexanderPoly_semigroup hp hq hcop hn]; split_ifs <;> simp
  · have hdeg : (torusAlexanderPoly p q).natDegree < n := by
      rw [natDegree_torusAlexanderPoly (by omega) (by omega) hcop]
      have : (p - 1) * (q - 1) < p * q :=
        mul_lt_mul' (by omega) (by omega) (Nat.zero_le _) (by omega)
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]; simp

/-- Determinant of the lower bidiagonal matrix `bidiagMat r` is `(-1) ^ r`. -/
theorem det_bidiagMat (r : ℕ) : (bidiagMat r).det = (-1 : ℤ) ^ r := by
  have htri : (bidiagMat r).IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    simp [bidiagMat_apply, hij.ne, show i.1 ≠ j.1 + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular (bidiagMat r) htri]; simp [bidiagMat_apply]

/-- Unimodularity of `torusSeifertMatrix p q`: `(torusSeifertMatrix p q).det = 1`. -/
theorem det_torusSeifertMatrix {p q : ℕ} (hcop : Nat.Coprime p q) :
    (torusSeifertMatrix p q).det = 1 := by
  rw [torusSeifertMatrix_def, Matrix.det_neg, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin, det_bidiagMat, det_bidiagMat,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  obtain ⟨k, hk⟩ := even_pred_mul_pred hcop
  rw [show (p - 1) * (q - 1) + ((p - 1) * (q - 1) + (q - 1) * (p - 1)) = 2 * (3 * k) by nlinarith,
    pow_mul]
  norm_num

/-! ### 2. Trigonometric Diagonalization of the Bidiagonal Block and Tristram–Levine Form -/

/-- Explicit trigonometric eigenvector matrix `P_m` of size `(m - 1) × (m - 1)` over `ℂ`
diagonalizing `bidiagMat (m - 1)` and `bidiagMat (m - 1)ᵀ`. -/
@[expose] noncomputable def bidiagEigenvectorMatrix (m : ℕ) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) ℂ :=
  Matrix.of fun r a ↦
    Complex.sin (((r.1 + 1 : ℕ) : ℝ) * (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ))) *
      Complex.exp (Complex.I * (r.1 : ℝ) * (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ)))

/-- Entrywise evaluation of `bidiagEigenvectorMatrix`. -/
@[simp, grind =]
theorem bidiagEigenvectorMatrix_apply (m : ℕ) (r a : Fin (m - 1)) :
    bidiagEigenvectorMatrix m r a =
      Complex.sin (((r.1 + 1 : ℕ) : ℝ) * (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ))) *
        Complex.exp (Complex.I * (r.1 : ℝ) * (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ))) := rfl

private noncomputable def rootAngle (m : ℕ) (a : Fin (m - 1)) : ℝ :=
  Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ)

/-- Positivity of `Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m)` for every `a : Fin (m - 1)`. -/
theorem sin_rootAngle_pos {m : ℕ} (a : Fin (m - 1)) :
    0 < Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) := by
  have hm : 2 ≤ m := by have := a.isLt; omega
  have hm0 : (0 : ℝ) < m := by positivity
  apply Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by positivity)) hm0)
  rw [div_lt_iff₀ hm0]
  have ha1 : ((a.1 + 1 : ℕ) : ℝ) < m := by exact_mod_cast (by have := a.isLt; omega : a.1 + 1 < m)
  nlinarith [Real.pi_pos]

private lemma two_mul_I_mul_sin_ofReal (x : ℝ) :
    2 * Complex.I * Complex.sin (x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.sin, show -(x : ℂ) * Complex.I = -(Complex.I * x) by ring,
    show (x : ℂ) * Complex.I = Complex.I * x by ring]
  have hI2 := Complex.I_sq
  field_simp; linear_combination (Complex.exp (-(Complex.I * x)) -
    Complex.exp (Complex.I * x)) * hI2

private lemma two_mul_I_mul_bidiagEigenvector (m : ℕ) (r a : Fin (m - 1)) :
    2 * Complex.I * bidiagEigenvectorMatrix m r a =
      Complex.exp (Complex.I * ((2 * r.1 + 1 : ℕ) : ℝ) * (rootAngle m a : ℂ)) -
        Complex.exp (-Complex.I * (rootAngle m a : ℂ)) := by
  rw [bidiagEigenvectorMatrix_apply]; simp only [← Complex.ofReal_div, ← Complex.ofReal_mul]
  change 2 * Complex.I * (Complex.sin ((((r.1 + 1 : ℕ) : ℝ) * rootAngle m a : ℝ) : ℂ) *
      Complex.exp (Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ))) = _
  rw [mul_left_comm (2 * Complex.I), ← mul_assoc, mul_comm (Complex.sin _),
    two_mul_I_mul_sin_ofReal, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1 <;> (congr 1; push_cast; ring)

private lemma exp_two_mul_I_mul_nat_rootAngle {m : ℕ} (hm : 2 ≤ m) (a : Fin (m - 1)) :
    Complex.exp (2 * Complex.I * (m : ℂ) * (rootAngle m a : ℂ)) = 1 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show 2 * Complex.I * (m : ℂ) * (rootAngle m a : ℂ) =
      ((a.1 + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
      simp only [rootAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp [hm0],
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, _root_.one_pow]

private lemma bidiagMat_mul_eq_sub {m : ℕ} (r a : Fin (m - 1)) :
    ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) r a =
      (if h0 : 0 < r.1 then bidiagEigenvectorMatrix m ⟨r.1 - 1, by omega⟩ a else 0) -
        bidiagEigenvectorMatrix m r a := by
  rw [Matrix.mul_apply]; split_ifs with h0
  · let r' : Fin (m - 1) := ⟨r.1 - 1, by omega⟩
    have hne : r' ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Finset.sum_eq_single r']
    · simp [bidiagMat_apply, hne.symm, show r.1 = r'.1 + 1 by dsimp [r']; omega]; ring
    · intro j hj hjr'; simp [bidiagMat_apply, (Finset.mem_erase.mp hj).1.symm,
        show r.1 ≠ j.1 + 1 from fun h ↦ hjr' (Fin.ext (by dsimp [r']; omega))]
    · intro hr'; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r'⟩) hr'
  · rw [zero_sub, Finset.sum_eq_single r]
    · simp [bidiagMat_apply]
    · intro j _ hne; simp [bidiagMat_apply, hne.symm, show r.1 ≠ j.1 + 1 by omega]
    · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma bidiagMat_mul_bidiagEigenvectorMatrix {m : ℕ} (r a : Fin (m - 1)) :
    ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) r a =
      -(Real.sin (rootAngle m a) : ℂ) *
        Complex.exp (2 * Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ)) := by
  apply mul_left_cancel₀ (by simp : (2 * Complex.I : ℂ) ≠ 0)
  rw [bidiagMat_mul_eq_sub r a]
  set θ : ℝ := rootAngle m a
  have hRHS : 2 * Complex.I * (-(Real.sin θ : ℂ) * Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ)) =
      (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I)) *
        Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ) := by
    rw [Complex.ofReal_sin, show 2 * Complex.I * (-(Complex.sin (θ : ℂ)) *
        Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ)) =
        -(2 * Complex.I * Complex.sin (θ : ℂ)) *
          Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ) by ring,
      two_mul_I_mul_sin_ofReal]
    ring
  rw [hRHS, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  split_ifs with h0
  · rw [mul_sub, two_mul_I_mul_bidiagEigenvector, two_mul_I_mul_bidiagEigenvector]
    have hr1 : ((2 * (r.1 - 1) + 1 : ℕ) : ℝ) = 2 * (r.1 : ℝ) - 1 := by
      rw [show 2 * (r.1 - 1) + 1 = 2 * r.1 - 1 by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [show Complex.I * ((2 * (r.1 - 1) + 1 : ℕ) : ℝ) * (θ : ℂ) =
          -(θ : ℂ) * Complex.I + 2 * Complex.I * (r.1 : ℝ) * θ by rw [hr1]; push_cast; ring,
      show Complex.I * ((2 * r.1 + 1 : ℕ) : ℝ) * (θ : ℂ) =
        (θ : ℂ) * Complex.I + 2 * Complex.I * (r.1 : ℝ) * θ by push_cast; ring]
    ring
  · rw [zero_sub, mul_neg, two_mul_I_mul_bidiagEigenvector, show r.1 = 0 by omega]
    simp [θ]; ring

private lemma bidiagMat_transpose_mulVec_eq_sub {m : ℕ} (r a : Fin (m - 1)) :
    (((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun r ↦ bidiagEigenvectorMatrix m r a)) r =
      (if hlt : r.1 + 1 < m - 1 then bidiagEigenvectorMatrix m ⟨r.1 + 1, hlt⟩ a else 0) -
        bidiagEigenvectorMatrix m r a := by
  rw [Matrix.mulVec, dotProduct]; split_ifs with hlt
  · let r' : Fin (m - 1) := ⟨r.1 + 1, hlt⟩
    have hne : r' ≠ r := fun h ↦ by have := congrArg Fin.val h; dsimp [r'] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), Finset.sum_eq_single r']
    · simp [Matrix.transpose_apply, bidiagMat_apply, hne, show r'.1 = r.1 + 1 from rfl]; ring
    · intro j hj hjr'; simp [Matrix.transpose_apply, bidiagMat_apply, (Finset.mem_erase.mp hj).1,
        show j.1 ≠ r.1 + 1 from fun h ↦ hjr' (Fin.ext (by dsimp [r']; omega))]
    · intro hr'; exact absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r'⟩) hr'
  · rw [zero_sub, Finset.sum_eq_single r]
    · simp [Matrix.transpose_apply, bidiagMat_apply]
    · intro j _ hne; simp [Matrix.transpose_apply, bidiagMat_apply, hne, show j.1 ≠
      r.1 + 1 by omega]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/-- General generalized-eigenvector identity:
`B_{m-1}ᵀ * P_m[:, a] = (-exp (2 * I * π * (a + 1) / m)) • (B_{m-1} * P_m[:, a])`. -/
theorem bidiagMat_transpose_mulVec_bidiagEigenvectorMatrix {m : ℕ} (hm : 2 ≤ m) (a : Fin (m - 1)) :
    ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ))ᵀ *ᵥ (fun r ↦ bidiagEigenvectorMatrix m r a) =
      (-Complex.exp (2 * Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ))) •
        (((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ)) *ᵥ (fun r ↦ bidiagEigenvectorMatrix m r a)) := by
  ext r
  apply mul_left_cancel₀ (by simp : (2 * Complex.I : ℂ) ≠ 0)
  set θ : ℝ := rootAngle m a
  have hmulVec_eq :
      (((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ)) *ᵥ (fun r ↦ bidiagEigenvectorMatrix m r a)) r =
        ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) r a := rfl
  have hangle : 2 * Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ) = 2 * Complex.I * θ := by
    simp only [θ, rootAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  rw [Pi.smul_apply, smul_eq_mul, hmulVec_eq, bidiagMat_mul_bidiagEigenvectorMatrix r a, hangle,
    bidiagMat_transpose_mulVec_eq_sub r a]
  have hRHS :
      2 * Complex.I * ((-Complex.exp (2 * Complex.I * θ)) *
        (-(Real.sin θ : ℂ) * Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ))) =
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) *
        Complex.exp (2 * Complex.I * ((r.1 + 1 : ℕ) : ℝ) * θ) := by
    rw [Complex.ofReal_sin, show 2 * Complex.I * ((-Complex.exp (2 * Complex.I * θ)) *
        (-(Complex.sin (θ : ℂ)) * Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ))) =
        (2 * Complex.I * Complex.sin (θ : ℂ)) *
          (Complex.exp (2 * Complex.I * θ) * Complex.exp (2 * Complex.I * (r.1 : ℝ) * θ)) by ring,
      two_mul_I_mul_sin_ofReal, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hRHS, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
  split_ifs with hlt
  · rw [mul_sub, two_mul_I_mul_bidiagEigenvector, two_mul_I_mul_bidiagEigenvector,
      show Complex.I * ((2 * (r.1 + 1) + 1 : ℕ) : ℝ) * (θ : ℂ) =
        (θ : ℂ) * Complex.I + 2 * Complex.I * ((r.1 + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      show Complex.I * ((2 * r.1 + 1 : ℕ) : ℝ) * (θ : ℂ) =
        -(θ : ℂ) * Complex.I + 2 * Complex.I * ((r.1 + 1 : ℕ) : ℝ) * θ by push_cast; ring]
    ring
  · rw [zero_sub, mul_neg, two_mul_I_mul_bidiagEigenvector]
    have hr_last : r.1 + 1 = m - 1 := by have := r.isLt; omega
    have hr2 : (2 * r.1 + 1 : ℕ) = 2 * m - 3 := by omega
    have hm1 : ((r.1 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [hr_last, Nat.cast_sub (by omega), Nat.cast_one]
    rw [show (θ : ℂ) * Complex.I + 2 * Complex.I * ((r.1 + 1 : ℕ) : ℝ) * θ =
          2 * Complex.I * (m : ℂ) * θ + (-Complex.I * θ) by rw [hm1]; push_cast; ring,
      show -(θ : ℂ) * Complex.I + 2 * Complex.I * ((r.1 + 1 : ℕ) : ℝ) * θ =
        Complex.I * ((2 * r.1 + 1 : ℕ) : ℝ) * (θ : ℂ) by
        rw [hm1, hr2, Nat.cast_sub (by omega)]; push_cast; ring,
      Complex.exp_add, exp_two_mul_I_mul_nat_rootAngle hm a, one_mul]
    ring

private lemma geom_sum_exp_rootAngle_eq_zero {m : ℕ} (hm : 2 ≤ m) {k : ℤ}
    (hk0 : k ≠ 0) (hk_lt : k.natAbs < m) :
    ∑ r ∈ Finset.range m, Complex.exp (2 * Complex.I * ((k : ℂ) / m) * Real.pi * r) = 0 := by
  let w : ℂ := Complex.exp (2 * Complex.I * ((k : ℂ) / m) * Real.pi)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw_pow : w ^ m = 1 := by
    rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Complex.I * ((k : ℂ) / m) * Real.pi) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm0],
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
  have hw_ne : w ≠ 1 := fun h1 ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hkc : (k : ℂ) / m = n := mul_right_cancel₀
      (by simp [Real.pi_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0) (by linear_combination hn)
    have hkm : k = n * m := Int.cast_injective (α := ℂ) (by
      field_simp [hm0] at hkc; push_cast; linear_combination hkc)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) (Int.ofNat_dvd_left.mp ⟨n,
      hkm.trans (mul_comm _ _)⟩)
    omega
  have hsum : ∑ r ∈ Finset.range m,
      Complex.exp (2 * Complex.I * ((k : ℂ) / m) * Real.pi * r) = ∑ r ∈ Finset.range m, w ^ r :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hgeom := geom_sum_mul w m; rw [hw_pow, sub_self] at hgeom; rw [hsum]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne)

private lemma diag_entry_sum_step {m : ℕ} (hm2 : 2 ≤ m) (a b : Fin (m - 1)) :
    2 * Complex.I * ∑ r : Fin (m - 1),
        ((bidiagEigenvectorMatrix m)ᴴ a r *
          ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) r b) =
      -(Real.sin (rootAngle m b) : ℂ) * ∑ r ∈ Finset.range m,
        (Complex.exp ((rootAngle m a : ℂ) * Complex.I) *
            Complex.exp (2 * Complex.I * (((b.1 + 1 : ℤ) : ℂ) / m) * Real.pi * r) -
          Complex.exp (-(rootAngle m a : ℂ) * Complex.I) *
            Complex.exp (2 * Complex.I * (((b.1 : ℤ) - a.1 : ℤ) / m) * Real.pi * r)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstar_mul (r : Fin (m - 1)) :
      2 * Complex.I * ((bidiagEigenvectorMatrix m)ᴴ a r) =
        Complex.exp ((rootAngle m a : ℂ) * Complex.I) -
          Complex.exp (-(rootAngle m a : ℂ) * Complex.I -
            2 * Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ)) := by
    have heig : bidiagEigenvectorMatrix m r a =
        Complex.sin ((((r.1 + 1 : ℕ) : ℝ) * rootAngle m a : ℝ) : ℂ) *
          Complex.exp (Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ)) := by
      rw [bidiagEigenvectorMatrix_apply]; simp [rootAngle]
    rw [Matrix.conjTranspose_apply, heig, RCLike.star_def, map_mul, ← Complex.ofReal_sin,
      Complex.conj_ofReal, Complex.ofReal_sin, ← Complex.exp_conj,
      show (starRingEnd ℂ) (Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ)) =
        -Complex.I * (r.1 : ℝ) * (rootAngle m a : ℂ) by simp [Complex.conj_I],
      mul_left_comm (2 * Complex.I), ← mul_assoc, mul_comm (Complex.sin _),
      two_mul_I_mul_sin_ofReal, sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  have hfin :
      (∑ r : Fin (m - 1), 2 * Complex.I * ((bidiagEigenvectorMatrix m)ᴴ a r *
          ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) r b)) =
        -(Real.sin (rootAngle m b) : ℂ) * ∑ r ∈ Finset.range (m - 1),
          (Complex.exp ((rootAngle m a : ℂ) * Complex.I) *
              Complex.exp (2 * Complex.I * (((b.1 + 1 : ℤ) : ℂ) / m) * Real.pi * r) -
            Complex.exp (-(rootAngle m a : ℂ) * Complex.I) *
              Complex.exp (2 * Complex.I * (((b.1 : ℤ) - a.1 : ℤ) / m) * Real.pi * r)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (n := m - 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc _ = -(Real.sin (rootAngle m b) : ℂ) *
          ((2 * Complex.I * (bidiagEigenvectorMatrix m)ᴴ a r) *
            Complex.exp (2 * Complex.I * (r.1 : ℝ) * (rootAngle m b : ℂ))) := by
            rw [bidiagMat_mul_bidiagEigenvectorMatrix r b]; ring
      _ = _ := by
            rw [hstar_mul r, sub_mul]; simp only [← Complex.exp_add, rootAngle]
            congr 1; congr 1 <;> (congr 1; push_cast; ring)
  rw [Finset.mul_sum, hfin]; congr 1
  have hsplit := Finset.sum_range_succ (fun r : ℕ ↦
    Complex.exp ((rootAngle m a : ℂ) * Complex.I) *
        Complex.exp (2 * Complex.I * (((b.1 + 1 : ℤ) : ℂ) / m) * Real.pi * r) -
      Complex.exp (-(rootAngle m a : ℂ) * Complex.I) *
        Complex.exp (2 * Complex.I * (((b.1 : ℤ) - a.1 : ℤ) / m) * Real.pi * r)) (m - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hsplit
  have hexp_last (k : ℤ) :
      Complex.exp (2 * Complex.I * ((k : ℂ) / m) * Real.pi * ((m - 1 : ℕ) : ℂ)) =
        Complex.exp (-2 * Complex.I * ((k : ℂ) / m) * Real.pi) := by
    rw [show 2 * Complex.I * ((k : ℂ) / m) * Real.pi * ((m - 1 : ℕ) : ℂ) =
        (k : ℂ) * (2 * Real.pi * Complex.I) + (-2 * Complex.I * ((k : ℂ) / m) * Real.pi) by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hm0]; ring,
      Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]
  rw [hsplit, hexp_last, hexp_last, ← Complex.exp_add, ← Complex.exp_add]
  have he : (rootAngle m a : ℂ) * Complex.I + -2 * Complex.I * (((b.1 + 1 : ℤ) : ℂ) / m) * Real.pi =
      -(rootAngle m a : ℂ) * Complex.I +
        -2 * Complex.I * (((b.1 : ℤ) - a.1 : ℤ) / m) * Real.pi := by
    simp only [rootAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
    push_cast; ring
  rw [he, sub_self, add_zero]

/-- Diagonalization `P_mᴴ * bidiagMat (m - 1) * P_m` with explicit nonzero diagonal entries. -/
theorem conjTranspose_mul_bidiagMat_mul_bidiagEigenvectorMatrix (m : ℕ) :
    (bidiagEigenvectorMatrix m)ᴴ * (bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) *
        bidiagEigenvectorMatrix m =
      Matrix.diagonal (fun a : Fin (m - 1) ↦
        -Complex.I * ((m : ℂ) / 2) * (Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m)) := by
  by_cases hm : m < 2
  · have : IsEmpty (Fin (m - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩; ext a b; exact isEmptyElim a
  have hm2 : 2 ≤ m := by omega
  ext a b
  rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply]
  apply mul_left_cancel₀ (by simp : (2 * Complex.I : ℂ) ≠ 0)
  rw [diag_entry_sum_step hm2 a b, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    geom_sum_exp_rootAngle_eq_zero hm2 (k := b.1 + 1) (by omega) (by have := b.isLt; omega),
    mul_zero, zero_sub]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hsum2 : ∑ r ∈ Finset.range m,
        Complex.exp (2 * Complex.I * (((a.1 : ℤ) - a.1 : ℤ) / m) * Real.pi * r) = m := by simp
    have he : -(rootAngle m a : ℂ) * Complex.I =
        -Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / m := by
      simp only [rootAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
    rw [hsum2, ← he]
    calc -(Real.sin (rootAngle m a) : ℂ) * -(Complex.exp (-(rootAngle m a : ℂ) * Complex.I) * m)
        = -(Complex.I ^ 2) * (m : ℂ) * (Real.sin (rootAngle m a) : ℂ) *
            Complex.exp (-(rootAngle m a : ℂ) * Complex.I) := by rw [Complex.I_sq]; ring
      _ = _ := by dsimp [rootAngle]; ring_nf
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab), mul_zero,
      geom_sum_exp_rootAngle_eq_zero hm2 (k := (b.1 : ℤ) - a.1)
        (fun h ↦ hab (Fin.ext (by omega))) (by have := a.isLt; have := b.isLt; omega),
      mul_zero, neg_zero, mul_zero]

/-- `bidiagEigenvectorMatrix m` is nonsingular for every `m : ℕ`. -/
theorem det_bidiagEigenvectorMatrix_ne_zero (m : ℕ) : (bidiagEigenvectorMatrix m).det ≠ 0 := by
  by_cases hm : m < 2
  · have : IsEmpty (Fin (m - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩; simp
  have hdiag := congrArg Matrix.det (conjTranspose_mul_bidiagMat_mul_bidiagEigenvectorMatrix m)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdiag
  intro h0; rw [h0, mul_zero] at hdiag
  have hm_ne : (m : ℂ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  refine (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_) hdiag.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simp) hm_ne)
    (Complex.ofReal_ne_zero.mpr (sin_rootAngle_pos a).ne')) (Complex.exp_ne_zero _)

/-- Nonsingularity of the Kronecker eigenvector matrix
`bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q`. -/
theorem det_kronecker_bidiagEigenvectorMatrix_ne_zero (p q : ℕ) :
    (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q).det ≠ 0 := by
  rw [Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ (det_bidiagEigenvectorMatrix_ne_zero p))
    (pow_ne_zero _ (det_bidiagEigenvectorMatrix_ne_zero q))

private lemma complex_one_sub_exp_mul_conj_add (θ γ : ℝ) :
    (1 - (Circle.exp θ : ℂ)) * Complex.exp (-Complex.I * γ) +
      (1 - star (Circle.exp θ : ℂ)) * Complex.exp (Complex.I * γ) =
      ((4 * Real.sin (θ / 2) * Real.sin (θ / 2 - γ) : ℝ) : ℂ) := by
  have hs1 : (1 - (Circle.exp θ : ℂ)) =
      -(2 * Complex.I * (Real.sin (θ / 2) : ℂ)) * Complex.exp (Complex.I * (θ / 2 : ℝ)) := by
    rw [Circle.coe_exp, Complex.ofReal_sin, two_mul_I_mul_sin_ofReal, neg_mul]
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, sub_mul, neg_sub, ← Complex.exp_add]
    rw [show -((θ : ℂ) / 2) * Complex.I + Complex.I * (θ / 2) = 0 by ring,
      show (θ : ℂ) / 2 * Complex.I + Complex.I * (θ / 2) = θ * Complex.I by ring, Complex.exp_zero]
  have hs2 : (1 - star (Circle.exp θ : ℂ)) =
      (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) * Complex.exp (-Complex.I * (θ / 2 : ℝ)) := by
    have h := congrArg star hs1
    simp only [map_sub, map_one, map_mul, map_neg, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, map_ofNat] at h
    simpa [neg_mul, mul_assoc] using h
  have hs3 : Complex.exp (-Complex.I * (γ - θ / 2 : ℝ)) -
      Complex.exp (Complex.I * (γ - θ / 2 : ℝ)) = 2 * Complex.I * (Real.sin (θ / 2 - γ) : ℂ) := by
    rw [Complex.ofReal_sin, two_mul_I_mul_sin_ofReal]
    congr 1 <;> congr 1 <;> (push_cast; ring)
  rw [hs1, hs2]
  calc _ = -2 * Complex.I * (Real.sin (θ / 2) : ℂ) *
          (Complex.exp (-Complex.I * (γ - θ / 2 : ℝ)) - Complex.exp (Complex.I * (γ -
            θ / 2 : ℝ))) := by
          simp only [mul_assoc, ← Complex.exp_add, Complex.ofReal_sub, Complex.ofReal_div,
            Complex.ofReal_ofNat]
          ring_nf
    _ = -(Complex.I ^ 2) * ((4 * Real.sin (θ / 2) * Real.sin (θ / 2 - γ) : ℝ) : ℂ) := by
          rw [hs3]; push_cast; ring
    _ = _ := by rw [Complex.I_sq]; ring

/-- Kronecker diagonalization of the Tristram–Levine form of `torusSeifertMatrix p q` by
`P_p ⊗ₖ P_q` at `ω = Circle.exp θ`. -/
theorem conjTranspose_kronecker_mul_tristramLevineForm_torusSeifertMatrix
    (p q : ℕ) (θ : ℝ) :
    (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q)ᴴ *
        TauCeti.KnotTheory.tristramLevineForm
          ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ) *
        (bidiagEigenvectorMatrix p ⊗ₖ bidiagEigenvectorMatrix q) =
      (Matrix.diagonal fun ab : Fin (p - 1) × Fin (q - 1) ↦
        (p : ℝ) * q * Real.sin (Real.pi * ((ab.1.1 + 1 : ℕ) : ℝ) / p) *
          Real.sin (Real.pi * ((ab.2.1 + 1 : ℕ) : ℝ) / q) *
          Real.sin (θ / 2) *
          Real.sin (θ / 2 - Real.pi * (((ab.1.1 + 1 : ℕ) : ℝ) / p +
            ((ab.2.1 + 1 : ℕ) : ℝ) / q))).map ((↑) : ℝ → ℂ) := by
  let Pp := bidiagEigenvectorMatrix p; let Pq := bidiagEigenvectorMatrix q; let P := Pp ⊗ₖ Pq
  let Bp := (bidiagMat (p - 1)).map ((↑) : ℤ → ℂ)
  let Bq := (bidiagMat (q - 1)).map ((↑) : ℤ → ℂ)
  let dp : Fin (p - 1) → ℂ := fun a ↦
    -Complex.I * ((p : ℂ) / 2) * (Real.sin (Real.pi * ((a.1 + 1 : ℕ) : ℝ) / p) : ℂ) *
      Complex.exp (-Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / p)
  let dq : Fin (q - 1) → ℂ := fun b ↦
    -Complex.I * ((q : ℂ) / 2) * (Real.sin (Real.pi * ((b.1 + 1 : ℕ) : ℝ) / q) : ℂ) *
      Complex.exp (-Complex.I * Real.pi * ((b.1 + 1 : ℕ) : ℝ) / q)
  -- Step 1: Decompose `tristramLevineForm` via `-(Bp ⊗ₖ Bq)` and diagonalize both blocks.
  have hVmap : ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = -(Bp ⊗ₖ Bq) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Bp, Bq, Matrix.map_apply, torusSeifertMatrix_apply, Matrix.neg_apply,
      Matrix.kronecker_apply, bidiagMat_apply]
    split_ifs <;> simp
  have hTL : TauCeti.KnotTheory.tristramLevineForm
      ((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ)) (Circle.exp θ) =
      (1 - (Circle.exp θ : ℂ)) • (-(Bp ⊗ₖ Bq)) +
        (1 - star (Circle.exp θ : ℂ)) • (-(Bp ⊗ₖ Bq))ᴴ := by
    have hV (u v) :
        (((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ) u v : ℝ) : ℂ) = (-(Bp ⊗ₖ Bq)) u v :=
      congrArg (fun M : Matrix _ _ ℂ ↦ M u v) hVmap
    ext i j
    rw [TauCeti.KnotTheory.tristramLevineForm_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, hV i j, RCLike.star_def,
      show (((torusSeifertMatrix p q).map ((↑) : ℤ → ℝ) j i : ℝ) : ℂ) = (-(Bp ⊗ₖ Bq))ᴴ i j by
        rw [Matrix.conjTranspose_apply, ← hV j i, RCLike.star_def, Complex.conj_ofReal]]
  -- Step 2: Apply Kronecker mixed-product diagonalization to both `V` and `Vᴴ`.
  have hPV : Pᴴ * (-(Bp ⊗ₖ Bq)) * P = Matrix.diagonal (fun ab ↦ -(dp ab.1 * dq ab.2)) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, conjTranspose_mul_bidiagMat_mul_bidiagEigenvectorMatrix p,
      conjTranspose_mul_bidiagMat_mul_bidiagEigenvectorMatrix q, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_neg]
  have hPVt : Pᴴ * (-(Bp ⊗ₖ Bq))ᴴ * P =
      Matrix.diagonal (fun ab ↦ star (-(dp ab.1 * dq ab.2))) := by
    rw [← show (Pᴴ * (-(Bp ⊗ₖ Bq)) * P)ᴴ = Pᴴ * (-(Bp ⊗ₖ Bq))ᴴ * P by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc], hPV]
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  -- Step 3: Combine the diagonal entries via `complex_one_sub_exp_mul_conj_add`.
  rw [hTL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hPV, hPVt]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte,
      smul_eq_mul, Matrix.map_apply]
    set C0 : ℂ := (((p : ℝ) * q / 4 * Real.sin (Real.pi * ((i.1.1 + 1 : ℕ) : ℝ) / p) *
      Real.sin (Real.pi * ((i.2.1 + 1 : ℕ) : ℝ) / q) : ℝ) : ℂ)
    set γ : ℝ := Real.pi * (((i.1.1 + 1 : ℕ) : ℝ) / p + ((i.2.1 + 1 : ℕ) : ℝ) / q)
    have hprod : -(dp i.1 * dq i.2) = C0 * Complex.exp (-Complex.I * γ) := by
      calc -(dp i.1 * dq i.2)
          = -(Complex.I ^ 2) * ((p : ℂ) * q / 4) *
              (Real.sin (Real.pi * ((i.1.1 + 1 : ℕ) : ℝ) / p) : ℂ) *
              (Real.sin (Real.pi * ((i.2.1 + 1 : ℕ) : ℝ) / q) : ℂ) *
              Complex.exp (-Complex.I * Real.pi * ((i.1.1 + 1 : ℕ) : ℝ) / p +
                -Complex.I * Real.pi * ((i.2.1 + 1 : ℕ) : ℝ) / q) := by
              dsimp [dp, dq]; rw [Complex.exp_add]; ring
        _ = C0 * Complex.exp (-Complex.I * γ) := by
              rw [Complex.I_sq]; dsimp [C0, γ]; push_cast; ring_nf
    have hstar : star (-(dp i.1 * dq i.2)) = C0 * Complex.exp (Complex.I * γ) := by
      rw [hprod, RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp [Complex.conj_I]
    rw [hstar, hprod]
    calc _ = C0 * ((1 - (Circle.exp θ : ℂ)) * Complex.exp (-Complex.I * γ) +
            (1 - star (Circle.exp θ : ℂ)) * Complex.exp (Complex.I * γ)) := by ring
      _ = C0 * ((4 * Real.sin (θ / 2) * Real.sin (θ / 2 - γ) : ℝ) : ℂ) := by
            rw [complex_one_sub_exp_mul_conj_add]
      _ = _ := by dsimp [C0, γ]; push_cast; ring
  · simp [hij]

/-! ### 3. Alexander Polynomial Identification and Genus Exactness -/

private lemma bidiagMat_transpose_mul_eigenvector {m : ℕ} (hm : 2 ≤ m) :
    ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ))ᵀ * bidiagEigenvectorMatrix m =
      ((bidiagMat (m - 1)).map ((↑) : ℤ → ℂ) * bidiagEigenvectorMatrix m) *
        Matrix.diagonal (fun a : Fin (m - 1) ↦
          -Complex.exp (2 * Complex.I * (rootAngle m a : ℂ))) := by
  ext r a; rw [Matrix.mul_diagonal]
  have hcol := congrArg (fun v : Fin (m - 1) → ℂ ↦ v r)
    (bidiagMat_transpose_mulVec_bidiagEigenvectorMatrix hm a)
  rw [Pi.smul_apply, smul_eq_mul, show 2 * Complex.I * Real.pi * ((a.1 + 1 : ℕ) : ℝ) / (m : ℝ) =
      2 * Complex.I * (rootAngle m a : ℂ) by
      simp only [rootAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]; ring]
    at hcol
  exact hcol.trans (mul_comm _ _)

private lemma det_smul_sub_transpose_torusSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (z : ℂ) :
    (z • (torusSeifertMatrix p q).map ((↑) : ℤ → ℂ) -
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ))ᵀ).det =
      ∏ a : Fin (p - 1), ∏ b : Fin (q - 1),
        (z - Complex.exp (2 * Complex.I * ((rootAngle p a : ℂ) + (rootAngle q b : ℂ)))) := by
  let Bp := (bidiagMat (p - 1)).map ((↑) : ℤ → ℂ)
  let Bq := (bidiagMat (q - 1)).map ((↑) : ℤ → ℂ)
  let Pp := bidiagEigenvectorMatrix p; let Pq := bidiagEigenvectorMatrix q
  let Dp := Matrix.diagonal fun a : Fin (p - 1) ↦ -Complex.exp (2 * Complex.I * (rootAngle p a : ℂ))
  let Dq := Matrix.diagonal fun b : Fin (q - 1) ↦ -Complex.exp (2 * Complex.I * (rootAngle q b : ℂ))
  have hV : (torusSeifertMatrix p q).map ((↑) : ℤ → ℂ) = -(Bp ⊗ₖ Bq) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Bp, Bq, torusSeifertMatrix_apply]
  have hVt : ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ))ᵀ = -(Bpᵀ ⊗ₖ Bqᵀ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Bp, Bq, torusSeifertMatrix_apply]
  have hdet := congrArg Matrix.det (show
      (z • (torusSeifertMatrix p q).map ((↑) : ℤ → ℂ) -
          ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ))ᵀ) * (Pp ⊗ₖ Pq) =
        (-((Bp * Pp) ⊗ₖ (Bq * Pq))) * (z • (1 : Matrix _ _ ℂ) - Dp ⊗ₖ Dq) by
    rw [hVt, hV, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      bidiagMat_transpose_mul_eigenvector hp, bidiagMat_transpose_mul_eigenvector hq,
      Matrix.mul_kronecker_mul])
  rw [Matrix.det_mul, Matrix.det_mul] at hdet
  have hdet_map : ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ)).det =
      ((torusSeifertMatrix p q).det : ℂ) :=
    ((Int.castRingHom ℂ).map_det (torusSeifertMatrix p q)).symm
  have hleft_det : (-((Bp * Pp) ⊗ₖ (Bq * Pq))).det = (Pp ⊗ₖ Pq).det := by
    rw [show -((Bp * Pp) ⊗ₖ (Bq * Pq)) = (-(Bp ⊗ₖ Bq)) * (Pp ⊗ₖ Pq) by
        rw [Matrix.neg_mul, ← Matrix.mul_kronecker_mul],
      Matrix.det_mul, ← hV, hdet_map, det_torusSeifertMatrix hcop, Int.cast_one, one_mul]
  have hrhs_det : (z • (1 : Matrix (Fin (p - 1) × Fin (q - 1)) _ ℂ) - Dp ⊗ₖ Dq).det =
      ∏ a : Fin (p - 1), ∏ b : Fin (q - 1),
        (z - Complex.exp (2 * Complex.I * ((rootAngle p a : ℂ) + (rootAngle q b : ℂ)))) := by
    have hD : Dp ⊗ₖ Dq = Matrix.diagonal (fun ab : Fin (p - 1) × Fin (q - 1) ↦
        Complex.exp (2 * Complex.I * ((rootAngle p ab.1 : ℂ) + (rootAngle q ab.2 : ℂ)))) := by
      rw [Matrix.diagonal_kronecker_diagonal]; congr 1; funext ab
      rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
    rw [hD, show z • (1 : Matrix (Fin (p - 1) × Fin (q - 1)) _ ℂ) - _ =
        Matrix.diagonal (fun ab ↦
          z - Complex.exp (2 * Complex.I * ((rootAngle p ab.1 : ℂ) + (rootAngle q ab.2 : ℂ)))) by
        ext i j; by_cases hij : i = j <;> simp [hij],
      Matrix.det_diagonal, Fintype.prod_prod_type]
  rw [hleft_det, hrhs_det] at hdet
  exact mul_right_cancel₀ (det_kronecker_bidiagEigenvectorMatrix_ne_zero p q)
    (by linear_combination hdet)

private lemma prod_X_sub_C_eq_X_pow_sub_one_of_inj {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 1 ≤ n) (hcard : Fintype.card ι = n) (f : ι → ℂ) (hinj : Function.Injective f)
    (hpow : ∀ i, f i ^ n = 1) :
    ∏ i : ι, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i)) = Polynomial.X ^ n - 1 := by
  have hmL : (∏ i : ι, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i))).Monic :=
    Polynomial.monic_prod_X_sub_C f Finset.univ
  have hmR : ((Polynomial.X : ℂ[X]) ^ n - 1).Monic := by
    simpa using Polynomial.monic_X_pow_sub_C (1 : ℂ) (by omega)
  have hdvd := Finset.prod_dvd_of_coprime
    (fun i _ j _ hij ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hinj.ne hij)).isUnit)
    (fun i _ ↦ by simp [Polynomial.dvd_iff_isRoot, hpow i] :
      ∀ i ∈ Finset.univ, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i)) ∣ (Polynomial.X ^ n - 1))
  have hdeg : ((Polynomial.X : ℂ[X]) ^ n - 1).natDegree ≤
      (∏ i : ι, ((Polynomial.X : ℂ[X]) - Polynomial.C (f i))).natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (f i)]
    simp [hcard,
      show ((Polynomial.X : ℂ[X]) ^ n - 1).natDegree = n from by
        simpa using Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := n) (a := 1)]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmL hmR hdvd hdeg).symm

private lemma exp_two_pi_I_add_div_inj {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    Function.Injective (fun uv : Fin p × Fin q ↦
      Complex.exp (2 * Real.pi * Complex.I * ((uv.1.1 : ℝ) / p + (uv.2.1 : ℝ) / q))) :=
  fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ huv ↦ by
  dsimp only at huv
  have hexp : Complex.exp (2 * Real.pi * Complex.I *
      (((u₁.1 : ℤ) - u₂.1 : ℤ) / p + ((v₁.1 : ℤ) - v₂.1 : ℤ) / q)) = 1 := by
    rw [show (2 * Real.pi * Complex.I *
          (((u₁.1 : ℤ) - u₂.1 : ℤ) / p + ((v₁.1 : ℤ) - v₂.1 : ℤ) / q) : ℂ) =
        2 * Real.pi * Complex.I * ((u₁.1 : ℝ) / p + (v₁.1 : ℝ) / q) -
          2 * Real.pi * Complex.I * ((u₂.1 : ℝ) / p + (v₂.1 : ℝ) / q) by push_cast; ring,
      Complex.exp_sub, huv, div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : (((u₁.1 : ℤ) - u₂.1 : ℤ) : ℂ) / p + (((v₁.1 : ℤ) - v₂.1 : ℤ) : ℂ) / q = k :=
    mul_left_cancel₀ (by simp [Real.pi_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
      (by linear_combination hk)
  have hZ : ((u₁.1 : ℤ) - u₂.1) * q + ((v₁.1 : ℤ) - v₂.1) * p = k * (p * q) :=
    Int.cast_injective (α := ℂ) (by
      calc ((((u₁.1 : ℤ) - u₂.1) * q + ((v₁.1 : ℤ) - v₂.1) * p : ℤ) : ℂ)
          = ((((u₁.1 : ℤ) - u₂.1 : ℤ) : ℂ) / p +
              (((v₁.1 : ℤ) - v₂.1 : ℤ) : ℂ) / q) * (p * q) := by
            push_cast; field_simp [hp0, hq0]
        _ = ((k * (p * q) : ℤ) : ℂ) := by rw [hdiv]; push_cast; ring)
  have hcopZ : IsCoprime (p : ℤ) (q : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  obtain ⟨t, ht⟩ := (hcopZ.dvd_of_dvd_mul_right ⟨k * q - (v₁.1 - v₂.1), by linarith⟩ :
    (p : ℤ) ∣ ((u₁.1 : ℤ) - u₂.1))
  have ht0 : t = 0 := by nlinarith [Int.ofNat_lt.mpr u₁.isLt, Int.ofNat_lt.mpr u₂.isLt]
  rw [ht0, mul_zero] at ht
  have hu : u₁ = u₂ := Fin.ext (by omega)
  subst hu
  obtain ⟨s, hs⟩ := (⟨k, mul_right_cancel₀ (by omega : (p : ℤ) ≠ 0) (by linarith)⟩ :
    (q : ℤ) ∣ ((v₁.1 : ℤ) - v₂.1))
  have hs0 : s = 0 := by nlinarith [Int.ofNat_lt.mpr v₁.isLt, Int.ofNat_lt.mpr v₂.isLt]
  rw [hs0, mul_zero] at hs
  have hv : v₁ = v₂ := Fin.ext (by omega)
  subst hv; rfl

private lemma exp_two_pi_I_div_nat_inj {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fun u : Fin m ↦
      Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℝ) / m))) := fun u v huv ↦
  congrArg Prod.fst (exp_two_pi_I_add_div_inj hm le_rfl (Nat.coprime_one_right m)
    (a₁ := (u, 0)) (a₂ := (v, 0)) (by simpa using huv))

private lemma torusSeifertMatrix_poly_ident {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (z : ℂ) :
    (z ^ p - 1) * (z ^ q - 1) *
        (z • (torusSeifertMatrix p q).map ((↑) : ℤ → ℂ) -
          ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ))ᵀ).det =
      (z ^ (p * q) - 1) * (z - 1) := by
  let gp : Fin p → ℂ := fun u ↦ Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℝ) / p))
  let gq : Fin q → ℂ := fun v ↦ Complex.exp (2 * Real.pi * Complex.I * ((v.1 : ℝ) / q))
  let fpq : Fin p × Fin q → ℂ := fun uv ↦
    Complex.exp (2 * Real.pi * Complex.I * ((uv.1.1 : ℝ) / p + (uv.2.1 : ℝ) / q))
  have hpow_g (m : ℕ) (hm : m ≠ 0) (u : Fin m) :
      Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℝ) / m)) ^ m = 1 := by
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (m : ℂ) * (2 * Real.pi * Complex.I * ((u.1 : ℂ) / m)) =
        (u.1 : ℂ) * (2 * Real.pi * Complex.I) by field_simp [Nat.cast_ne_zero.mpr hm],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, _root_.one_pow]
  have hpow_fpq (uv : Fin p × Fin q) : fpq uv ^ (p * q) = 1 := by
    dsimp [fpq]; rw [← Complex.exp_nat_mul]; push_cast
    rw [show (p : ℂ) * q * (2 * Real.pi * Complex.I * ((uv.1.1 : ℂ) / p + (uv.2.1 : ℂ) / q)) =
        ((uv.1.1 * q + uv.2.1 * p : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0),
          Nat.cast_ne_zero.mpr (by omega : q ≠ 0)],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, _root_.one_pow]
  have hXp := congrArg (Polynomial.eval z) (prod_X_sub_C_eq_X_pow_sub_one_of_inj (by omega)
    (Fintype.card_fin p) gp (exp_two_pi_I_div_nat_inj (by omega)) (hpow_g p (by omega)))
  have hXq := congrArg (Polynomial.eval z) (prod_X_sub_C_eq_X_pow_sub_one_of_inj (by omega)
    (Fintype.card_fin q) gq (exp_two_pi_I_div_nat_inj (by omega)) (hpow_g q (by omega)))
  have hXpq := congrArg (Polynomial.eval z) (prod_X_sub_C_eq_X_pow_sub_one_of_inj
    (Nat.mul_pos (by omega) (by omega)) (by simp) fpq
    (exp_two_pi_I_add_div_inj (by omega) (by omega) hcop) hpow_fpq)
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_one] at hXp hXq hXpq
  rw [det_smul_sub_transpose_torusSeifertMatrix hp hq hcop z]
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  simp only [Nat.succ_sub_one]
  rw [← hXp, ← hXq, ← hXpq, Fintype.prod_prod_type, Fin.prod_univ_succ _, Fin.prod_univ_succ _,
    Fin.prod_univ_succ (fun u : Fin (p' + 1) ↦ ∏ v : Fin (q' + 1), (z - fpq (u, v))),
    Fin.prod_univ_succ (fun v : Fin (q' + 1) ↦ (z - fpq (0, v)))]
  have ha0 (a : Fin p') :
      (∏ v : Fin (q' + 1), (z - fpq (a.succ, v))) =
        (z - gp a.succ) * ∏ b : Fin q',
          (z - Complex.exp (2 * Complex.I * ((rootAngle (p' + 1) a : ℂ) +
            (rootAngle (q' + 1) b : ℂ)))) := by
    rw [Fin.prod_univ_succ]; congr 1
    · congr 1; simp [fpq, gp]
    · exact Finset.prod_congr rfl fun b _ ↦ by congr 2; simp [fpq, rootAngle, Fin.val_succ]; ring
  simp_rw [ha0, Finset.prod_mul_distrib, show ∀ b : Fin q', fpq (0, b.succ) = gq b.succ from
      fun _ ↦ by simp [fpq, gq],
    show fpq (0, 0) = 1 by simp [fpq], show gp 0 = 1 by simp [gp], show gq 0 = 1 by simp [gq]]
  ring

/-- Identification of the Alexander polynomial of `torusSeifertMatrix p q` with
`torusAlexanderLaurent p q`. -/
theorem alexander_torusSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    TauCeti.KnotTheory.alexander (torusSeifertMatrix p q) = torusAlexanderLaurent p q := by
  -- Step 1: Build an infinite family of integer units `n ≥ 2` in `ℂˣ`.
  let u : { n : ℕ // 2 ≤ n } → ℂˣ :=
    fun n ↦ Units.mk0 (n.1 : ℂ) (Nat.cast_ne_zero.mpr (by have := n.2; omega))
  have hu_inj : Function.Injective u := fun ⟨a, _⟩ ⟨b, _⟩ h ↦
    Subtype.ext (Nat.cast_injective (R := ℂ) (congrArg Units.val h))
  have : Infinite { n : ℕ // 2 ≤ n } :=
    Infinite.of_injective (fun n : ℕ ↦ ⟨n + 2, by omega⟩) (fun _ _ h ↦ by simpa using h)
  -- Step 2: Match evaluations of `alexander (torusSeifertMatrix p q)` and `torusAlexanderLaurent`
  -- at every unit `u n` (`n ≥ 2`).
  refine RingHom.laurent_eval₂_family_injective (Int.castRingHom ℂ) Int.cast_injective u
    (Set.infinite_range_of_injective hu_inj) (funext fun ⟨n, hn⟩ ↦ ?_)
  have hcard : Fintype.card (Fin (p - 1) × Fin (q - 1)) / 2 = torusGenus p q := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← two_mul_torusGenus hcop]; omega
  have hpow_ne (k : ℕ) (hk : 1 ≤ k) : ((n : ℂ) ^ k - 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hlt : (1 : ℝ) < (n : ℝ) ^ k :=
      one_lt_pow₀ (by exact_mod_cast (by omega : 1 < n)) (by omega)
    have := congrArg Complex.re h
    rw [show ((n : ℂ) ^ k).re = (n : ℝ) ^ k by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re],
        Complex.one_re] at this
    linarith
  have hL : ((n : ℂ) • (torusSeifertMatrix p q).map ((↑) : ℤ → ℂ) -
        ((torusSeifertMatrix p q).map ((↑) : ℤ → ℂ))ᵀ).det =
      (((torusAlexanderPoly p q).eval (n : ℤ) : ℤ) : ℂ) := by
    have hpoly := congrArg ((↑) : ℤ → ℂ) (congrArg (Polynomial.eval (n : ℤ))
      (torusAlexanderPoly_mul_X_pow_sub_one (by omega) (by omega) hcop))
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
      Int.cast_one] at hpoly
    exact mul_left_cancel₀ (mul_ne_zero (hpow_ne p (by omega)) (hpow_ne q (by omega)))
      ((torusSeifertMatrix_poly_ident hp hq hcop (n : ℂ)).trans hpoly.symm)
  -- Step 3: Conclude by `RingHom.laurent_eval₂_family_injective`.
  dsimp only
  rw [TauCeti.KnotTheory.eval₂_alexander (Int.castRingHom ℂ) (u ⟨n, hn⟩)
      (torusSeifertMatrix p q), hcard, torusAlexanderLaurent_def, map_mul,
    LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent,
    show ((u ⟨n, hn⟩ : ℂˣ) : ℂ) = ((n : ℤ) : ℂ) by simp [u],
    Polynomial.eval₂_at_intCast]
  exact congrArg (((u ⟨n, hn⟩ ^ (-(torusGenus p q : ℤ)) : ℂˣ) : ℂ) * ·) hL

/-- `(torusSeifertMatrix p q - (torusSeifertMatrix p q)ᵀ).det = 1` for coprime `p, q ≥ 2`. -/
theorem det_sub_transpose_torusSeifertMatrix {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    (torusSeifertMatrix p q - (torusSeifertMatrix p q)ᵀ).det = 1 := by
  have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1)
    (alexander_torusSeifertMatrix hp hq hcop)
  rw [TauCeti.KnotTheory.eval₂_one_alexander, torusAlexanderLaurent_def, map_mul,
    LaurentPolynomial.eval₂_T, _root_.one_zpow, Units.val_one, one_mul,
    LaurentPolynomial.eval₂_toLaurent, Units.val_one, ← Int.cast_one (R := ℤ),
    Polynomial.eval₂_at_intCast, RingHom.id_apply, Int.cast_one,
    eval_one_torusAlexanderPoly (by omega) (by omega) hcop] at he
  exact he

/-- Cyclotomic Alexander polynomial, exact genus, palindromic symmetry, numerical-semigroup
coefficient formula, Seifert matrix unimodularity, and smooth torus knot embedding symmetry. -/
theorem torusKnot_cyclotomicAlexander_genusExact {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) :
    ((X ^ p - 1 : ℤ[X]) * (X ^ q - 1) * torusAlexanderPoly p q = (X ^ (p * q) - 1) * (X - 1)) ∧
    (torusAlexanderPoly p q).Monic ∧
    (torusAlexanderPoly p q).natDegree = 2 * torusGenus p q ∧
    (torusAlexanderPoly p q).eval 1 = 1 ∧
    invert (torusAlexanderLaurent p q) = torusAlexanderLaurent p q ∧
    TauCeti.KnotTheory.alexander (torusSeifertMatrix p q) = torusAlexanderLaurent p q ∧
    (torusSeifertMatrix p q - (torusSeifertMatrix p q)ᵀ).det = 1 ∧
    (torusSeifertMatrix p q).det = 1 ∧
    (∀ n < p * q, ∀ [Decidable (∃ a b : ℕ, a * p + b * q = n)]
      [Decidable (1 ≤ n ∧ ∃ a b : ℕ, a * p + b * q = n - 1)],
      (torusAlexanderPoly p q).coeff n =
        (if ∃ a b : ℕ, a * p + b * q = n then 1 else 0) -
          (if 1 ≤ n ∧ ∃ a b : ℕ, a * p + b * q = n - 1 then 1 else 0)) ∧
    (∀ n : ℕ, (torusAlexanderPoly p q).coeff n ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ z : Circle,
      LinearIsometryEquiv.withLpProdComm 2 ℝ ℂ ℂ
        (TauCeti.complexProdToEuclideanFour.symm
          (TauCeti.torusKnot (p : ℤ) (q : ℤ)
            (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)) z)) =
      TauCeti.complexProdToEuclideanFour.symm
        (TauCeti.torusKnot (q : ℤ) (p : ℤ)
          (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)) z)) := by
  refine ⟨torusAlexanderPoly_mul_X_pow_sub_one (by omega) (by omega) hcop,
    torusAlexanderPoly_monic p q,
    natDegree_torusAlexanderPoly_eq_two_mul_torusGenus (by omega) (by omega) hcop,
    eval_one_torusAlexanderPoly (by omega) (by omega) hcop,
    invert_torusAlexanderLaurent (by omega) (by omega) hcop,
    alexander_torusSeifertMatrix hp hq hcop,
    det_sub_transpose_torusSeifertMatrix hp hq hcop,
    det_torusSeifertMatrix hcop,
    fun n hn _ _ ↦ coeff_torusAlexanderPoly_semigroup hp hq hcop hn,
    coeff_torusAlexanderPoly_mem hp hq hcop, fun z ↦ ?_⟩
  rw [TauCeti.complexProdToEuclideanFour_symm_torusKnot,
    TauCeti.complexProdToEuclideanFour_symm_torusKnot, map_smul]; rfl

end PaperLib.KnotTheory.CrowellBlochRossoJones

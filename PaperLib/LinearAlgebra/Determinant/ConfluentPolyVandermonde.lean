/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Descending Vandermonde Products and Universal Confluent Vandermonde Determinants

Over arbitrary commutative rings `R` (and integral domains / fields for nonvanishing criteria),
this module develops closed-form determinant identities for descending Vandermonde products and
confluent polynomial Vandermonde matrices:

1. **Descending Vandermonde products & monic polynomials** (`Matrix.vdmProd`,
   `Matrix.det_monicPoly_rev`, `Matrix.det_vdmBlock_split`):
   `vdmProd x = ∏ i, ∏ j ∈ Finset.Ioi i, (x i - x j)` agrees with `(Matrix.vandermonde x).det`
   up to `(-1) ^ (N * (N - 1) / 2)`, equals `det ((p (N - 1 - j)).eval (x i))` for monic `p k`
   of degree `k`, and splits multiplicatively over `Fin.append x y`.
2. **Universal confluent Vandermonde determinant** (`Matrix.confluentPolyMatrix`,
   `Matrix.det_confluentPolyMatrix`):
   for any commutative ring `R` and monic `p : Fin (2 * N) → R[X]` with `(p k).natDegree = k`,
   stacking `(p (2 * N - 1 - j)).eval (x i)` over `(p (2 * N - 1 - j)).derivative.eval (x i)`
   has determinant `(-1 : R) ^ (N * (N + 1) / 2) * vdmProd x ^ 4`.
3. **Low-order witnesses**: explicit `N = 1, 2` evaluations over `ℤ` for
   `Matrix.det_monicPoly_rev` and `Matrix.det_confluentPolyMatrix`.

## Main declarations

* `Matrix.vdmProd`, `_def`, `_zero`, `_one`, `_two`, `_map`,
  `vdmProd_eq_neg_one_pow_mul_det_vandermonde`, `det_vandermonde_eq_neg_one_pow_mul_vdmProd`,
  `vdmProd_eq_zero_iff`, `vdmProd_ne_zero_iff`, `det_monicPoly_rev`, `det_vdmBlock_split`,
  `vdmProd_sumElim_eq`
* `Matrix.confluentPolyMatrix`, `_def`, `_apply`, `_map`, `det_confluentPolyMatrix`,
  `det_confluentPolyMatrix_ne_zero_iff`, `isUnit_confluentPolyMatrix_iff`
* Witnesses: `det_monicPoly_rev_witness_two`, `det_confluentPolyMatrix_witness_one`,
  `det_confluentPolyMatrix_witness_two`
-/

public section

open Finset Polynomial

namespace Matrix

/-! ### Private parity, index, and polynomial evaluation helpers -/

section Helpers

private lemma neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := by omega
  have hb : b = 2 * (b / 2) + b % 2 := by omega
  rw [ha, hb, pow_add, pow_add, pow_mul, pow_mul]; simp [h]

private lemma two_mul_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))

private lemma two_mul_tri_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  simpa [Nat.add_sub_cancel, mul_comm] using two_mul_tri (n + 1)

private lemma tri_succ_eq_add_tri (n : ℕ) : (n + 1) * n / 2 = n + n * (n - 1) / 2 := by
  have h1 := two_mul_tri n
  have h2 := two_mul_tri_succ n
  rw [mul_comm n (n + 1)] at h2
  have h3 : (n + 1) * n = 2 * n + n * (n - 1) := by
    cases n with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring
  omega

private lemma val_rev_eq {N : ℕ} (j : Fin N) : N - 1 - j.1 = (Fin.rev j).1 := by
  simp [Fin.val_rev]; omega

private lemma sum_fin_rev_idx {M : ℕ} {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    (∑ r : Fin M, g (M - 1 - r.1)) = ∑ k : Fin M, g k.1 := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun r ↦ ?_
  rw [Fin.revPerm_apply, ← val_rev_eq r]

private lemma rev_mk_eq {N : ℕ} (j : Fin N) :
    (⟨N - 1 - j.1, by omega⟩ : Fin N) = Fin.rev j :=
  Fin.ext (val_rev_eq j)

private lemma eval_eq_sum_fin {R : Type*} [CommRing R] {M : ℕ} (q : R[X])
    (hq : q.natDegree < M) (z : R) :
    q.eval z = ∑ r : Fin M, z ^ r.1 * q.coeff r.1 := by
  rw [Polynomial.eval_eq_sum_range' hq, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

private lemma deriv_eval_eq_sum_fin {R : Type*} [CommRing R] {M : ℕ} (q : R[X])
    (hq : q.natDegree < M) (z : R) :
    q.derivative.eval z =
      ∑ r : Fin M, (Polynomial.X ^ r.1 : R[X]).derivative.eval z * q.coeff r.1 := by
  have hpoly : q = ∑ r : Fin M, Polynomial.C (q.coeff r.1) * Polynomial.X ^ r.1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Polynomial.C (q.coeff r) * Polynomial.X ^ r) M]
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using Polynomial.as_sum_range' q M hq
  conv_lhs => rw [hpoly, Polynomial.derivative_sum]
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

end Helpers

/-! ### 1. Descending Vandermonde product and reversed monic polynomial determinants -/

section VandermondeProduct

variable {R : Type*} [CommRing R]

/-- The descending Vandermonde product `∏_{i < j} (x i - x j)` for `x : Fin N → R`. -/
def vdmProd {N : ℕ} (x : Fin N → R) : R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)

/-- Definitional unfolding of `Matrix.vdmProd`. -/
theorem vdmProd_def {N : ℕ} (x : Fin N → R) :
    vdmProd x = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j) := by rfl

@[simp]
theorem vdmProd_zero (x : Fin 0 → R) : vdmProd x = 1 := by simp [vdmProd_def]

@[simp]
theorem vdmProd_one (x : Fin 1 → R) : vdmProd x = 1 := by simp [vdmProd_def]

theorem vdmProd_two (x : Fin 2 → R) : vdmProd x = x 0 - x 1 := by
  rw [vdmProd_def, Fin.prod_univ_two]
  have h0 : (Finset.Ioi (0 : Fin 2)) = {1} := by decide
  have h1 : (Finset.Ioi (1 : Fin 2)) = ∅ := by decide
  rw [h0, h1]; simp

/-- Ring homomorphisms commute with `Matrix.vdmProd`. -/
theorem vdmProd_map {S : Type*} [CommRing S] (φ : R →+* S) {N : ℕ} (x : Fin N → R) :
    φ (vdmProd x) = vdmProd (fun i ↦ φ (x i)) := by
  simp [vdmProd_def, map_prod]

/-- Relation between the descending Vandermonde product and `Matrix.det_vandermonde`. -/
theorem vdmProd_eq_neg_one_pow_mul_det_vandermonde {N : ℕ} (x : Fin N → R) :
    vdmProd x = (-1 : R) ^ (N * (N - 1) / 2) * (Matrix.vandermonde x).det := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [vdmProd_def, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.Ioi_zero_eq_map, Finset.prod_map, Finset.prod_map]
    simp only [Fin.coe_succEmb, Fin.prod_Ioi_succ]
    have hfirst :
        (∏ j : Fin n, (x 0 - x j.succ)) = (-1 : R) ^ n * ∏ j : Fin n, (x j.succ - x 0) := by
      have hrw : (∏ j : Fin n, (x 0 - x j.succ)) =
          ∏ j : Fin n, ((-1 : R) * (x j.succ - x 0)) :=
        Finset.prod_congr rfl fun j _ ↦ by ring
      rw [hrw, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    have htail :
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i.succ - x j.succ)) = vdmProd (x ∘ Fin.succ) := by
      simp [vdmProd_def]
    rw [hfirst, htail, ih (x ∘ Fin.succ), Matrix.det_vandermonde]
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    rw [tri_succ_eq_add_tri, pow_add]; ring

/-- Expressing `(Matrix.vandermonde x).det` in terms of `Matrix.vdmProd`. -/
theorem det_vandermonde_eq_neg_one_pow_mul_vdmProd {N : ℕ} (x : Fin N → R) :
    (Matrix.vandermonde x).det = (-1 : R) ^ (N * (N - 1) / 2) * vdmProd x := by
  rw [vdmProd_eq_neg_one_pow_mul_det_vandermonde, ← mul_assoc, ← mul_pow]; simp

/-- Over an integral domain, `vdmProd x = 0` iff `x` repeats a value. -/
theorem vdmProd_eq_zero_iff [IsDomain R] {N : ℕ} {x : Fin N → R} :
    vdmProd x = 0 ↔ ∃ i j : Fin N, x i = x j ∧ i ≠ j := by
  have hneg : (-1 : R) ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [vdmProd_eq_neg_one_pow_mul_det_vandermonde, mul_eq_zero]
  simp [hneg, Matrix.det_vandermonde_eq_zero_iff]

/-- Over an integral domain, `vdmProd x ≠ 0` iff `x` is injective. -/
theorem vdmProd_ne_zero_iff [IsDomain R] {N : ℕ} {x : Fin N → R} :
    vdmProd x ≠ 0 ↔ Function.Injective x := by
  have hneg : (-1 : R) ^ (N * (N - 1) / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [vdmProd_eq_neg_one_pow_mul_det_vandermonde, mul_ne_zero_iff, and_iff_right hneg,
    Matrix.det_vandermonde_ne_zero_iff]

/-- Reversed-column monic polynomial determinant: for monic `p : Fin N → R[X]` with
`(p k).natDegree = k`, `det ((p (N - 1 - j)).eval (x i)) = vdmProd x`. -/
theorem det_monicPoly_rev {N : ℕ} (x : Fin N → R) (p : Fin N → R[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) :
    (Matrix.of fun i j : Fin N ↦ (p ⟨N - 1 - j.1, by omega⟩).eval (x i)).det =
      vdmProd x := by
  let M : Matrix (Fin N) (Fin N) R := Matrix.of fun i j : Fin N ↦ (p j).eval (x i)
  have hsub :
      (Matrix.of fun i j : Fin N ↦ (p ⟨N - 1 - j.1, by omega⟩).eval (x i)) =
        M.submatrix id Fin.revPerm := by
    ext i j; simp [M, Fin.revPerm, rev_mk_eq j]
  rw [hsub, Matrix.det_permute', Fin.sign_revPerm, Nat.choose_two_right,
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x p h_deg h_monic).symm,
    det_vandermonde_eq_neg_one_pow_mul_vdmProd, Units.val_pow_eq_pow_val]
  simp only [Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← mul_pow]; simp

/-- Multiplicative block factorization of `vdmProd` on concatenated tuples `Fin.append x y`. -/
theorem det_vdmBlock_split {N M : ℕ} (x : Fin N → R) (y : Fin M → R) :
    vdmProd (Fin.append x y) =
      vdmProd x * vdmProd y * ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  have hrw : ∀ {K : ℕ} (w : Fin K → R),
      vdmProd w = ∏ i : Fin K, ∏ j : Fin K, if i < j then w i - w j else 1 := fun {K} w ↦ by
    rw [vdmProd_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext j; simp) fun j _ ↦ rfl
  rw [hrw (Fin.append x y), Fin.prod_univ_add]
  have h1 :
      (∏ i : Fin N, ∏ j : Fin (N + M),
          if Fin.castAdd M i < j then
            Fin.append x y (Fin.castAdd M i) - Fin.append x y j else 1) =
        vdmProd x * ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
    have hsplit : ∀ i : Fin N,
        (∏ j : Fin (N + M),
            if Fin.castAdd M i < j then
              Fin.append x y (Fin.castAdd M i) - Fin.append x y j else 1) =
          (∏ j : Fin N, if i < j then x i - x j else 1) * ∏ j : Fin M, (x i - y j) := fun i ↦ by
      rw [Fin.prod_univ_add]; congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.append_left, Fin.append_left, if_congr (Iff.rfl : Fin.castAdd M i < _ ↔ i < j)
          rfl rfl]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Fin.append_left, Fin.append_right,
          ite_eq_left (by change i.1 < N + j.1; omega : Fin.castAdd M i < Fin.natAdd N j)]
    simp_rw [hsplit, Finset.prod_mul_distrib, hrw x]
  have h2 :
      (∏ i : Fin M, ∏ j : Fin (N + M),
          if Fin.natAdd N i < j then
            Fin.append x y (Fin.natAdd N i) - Fin.append x y j else 1) =
        vdmProd y := by
    rw [hrw y]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_add]
    have hleft :
        (∏ j : Fin N, if Fin.natAdd N i < Fin.castAdd M j then
            Fin.append x y (Fin.natAdd N i) - Fin.append x y (Fin.castAdd M j) else 1) = 1 :=
      Finset.prod_eq_one fun j _ ↦ ite_eq_right (by change ¬ N + i.1 < j.1; omega)
    rw [hleft, one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hlt : Fin.natAdd N i < Fin.natAdd N j ↔ i < j := by
      simp only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left]
    rw [Fin.append_right, Fin.append_right, if_congr hlt rfl rfl]
  rw [h1, h2]; ring

/-- `Sum.elim` version of `Matrix.det_vdmBlock_split` via `finSumFinEquiv.symm`. -/
theorem vdmProd_sumElim_eq {N M : ℕ} (x : Fin N → R) (y : Fin M → R) :
    vdmProd (Sum.elim x y ∘ finSumFinEquiv.symm) =
      vdmProd x * vdmProd y * ∏ i : Fin N, ∏ j : Fin M, (x i - y j) := by
  have heq : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    ext k; induction k using Fin.addCases <;> simp
  rw [heq, det_vdmBlock_split]

end VandermondeProduct

/-! ### 2. Universal confluent Vandermonde determinant over any commutative ring -/

section ConfluentPoly

variable {R : Type*} [CommRing R]

/-- The `(2 * N) × (2 * N)` confluent polynomial matrix associated with `p : Fin (2 * N) → R[X]`
and nodes `x : Fin N → R`: the top `N` rows evaluate `p (2 * N - 1 - j)` at `x i`, and the
bottom `N` rows evaluate `(p (2 * N - 1 - j)).derivative` at `x (i - N)`. -/
noncomputable def confluentPolyMatrix {N : ℕ} (p : Fin (2 * N) → R[X]) (x : Fin N → R) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) R :=
  Matrix.of fun i j ↦
    if hi : i.1 < N then
      (p ⟨2 * N - 1 - j.1, by omega⟩).eval (x ⟨i.1, hi⟩)
    else
      (p ⟨2 * N - 1 - j.1, by omega⟩).derivative.eval (x ⟨i.1 - N, by omega⟩)

/-- Definitional unfolding of `Matrix.confluentPolyMatrix`. -/
theorem confluentPolyMatrix_def {N : ℕ} (p : Fin (2 * N) → R[X]) (x : Fin N → R) :
    confluentPolyMatrix p x =
      Matrix.of fun i j ↦
        if hi : i.1 < N then
          (p ⟨2 * N - 1 - j.1, by omega⟩).eval (x ⟨i.1, hi⟩)
        else
          (p ⟨2 * N - 1 - j.1, by omega⟩).derivative.eval (x ⟨i.1 - N, by omega⟩) := by
  rfl

@[simp, grind =]
theorem confluentPolyMatrix_apply {N : ℕ} (p : Fin (2 * N) → R[X]) (x : Fin N → R)
    (i j : Fin (2 * N)) :
    confluentPolyMatrix p x i j =
      if hi : i.1 < N then
        (p ⟨2 * N - 1 - j.1, by omega⟩).eval (x ⟨i.1, hi⟩)
      else
        (p ⟨2 * N - 1 - j.1, by omega⟩).derivative.eval (x ⟨i.1 - N, by omega⟩) := by
  rfl

/-- Mapping a ring homomorphism over `Matrix.confluentPolyMatrix`. -/
theorem confluentPolyMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) {N : ℕ}
    (p : Fin (2 * N) → R[X]) (x : Fin N → R) :
    φ.mapMatrix (confluentPolyMatrix p x) =
      confluentPolyMatrix (fun k ↦ (p k).map φ) (fun i ↦ φ (x i)) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, confluentPolyMatrix_apply]
  split_ifs with hi
  · rw [Polynomial.eval_map_apply]
  · rw [Polynomial.derivative_map, Polynomial.eval_map_apply]

private lemma confluentPolyMatrix_eq_mul_revCoeff {N : ℕ} (p : Fin (2 * N) → R[X])
    (h_deg : ∀ k, (p k).natDegree ≤ k.1) (x : Fin N → R) :
    confluentPolyMatrix p x =
      confluentPolyMatrix (fun k ↦ Polynomial.X ^ k.1) x *
        Matrix.of fun r j : Fin (2 * N) ↦
          (p ⟨2 * N - 1 - j.1, by omega⟩).coeff (2 * N - 1 - r.1) := by
  ext i j
  rw [Matrix.mul_apply, confluentPolyMatrix_apply]
  have hdeg_lt : (p ⟨2 * N - 1 - j.1, by omega⟩).natDegree < 2 * N := by
    have := h_deg ⟨2 * N - 1 - j.1, by omega⟩; omega
  split_ifs with hi
  · simp only [Matrix.of_apply, confluentPolyMatrix_apply, dite_eq_left hi, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [eval_eq_sum_fin _ hdeg_lt]
    exact (sum_fin_rev_idx (M := 2 * N)
      (fun t ↦ x ⟨i.1, hi⟩ ^ t * (p ⟨2 * N - 1 - j.1, by omega⟩).coeff t)).symm
  · simp only [Matrix.of_apply, confluentPolyMatrix_apply, dite_eq_right hi]
    rw [deriv_eval_eq_sum_fin _ hdeg_lt]
    exact (sum_fin_rev_idx (M := 2 * N)
      (fun t ↦ (Polynomial.X ^ t : R[X]).derivative.eval (x ⟨i.1 - N, by omega⟩) *
        (p ⟨2 * N - 1 - j.1, by omega⟩).coeff t)).symm

private lemma det_confluentPolyMatrix_eq_monomial {N : ℕ} (p q : Fin (2 * N) → R[X])
    (hp_monic : ∀ k, (p k).Monic) (hp_deg : ∀ k, (p k).natDegree = k.1)
    (hq_monic : ∀ k, (q k).Monic) (hq_deg : ∀ k, (q k).natDegree = k.1) (x : Fin N → R) :
    (confluentPolyMatrix p x).det = (confluentPolyMatrix q x).det := by
  have hmono : ∀ (f : Fin (2 * N) → R[X]), (∀ k, (f k).Monic) →
      (∀ k, (f k).natDegree = k.1) →
      (confluentPolyMatrix f x).det =
        (confluentPolyMatrix (fun k ↦ Polynomial.X ^ k.1) x).det := by
    intro f hf_monic hf_deg
    let C : Matrix (Fin (2 * N)) (Fin (2 * N)) R :=
      Matrix.of fun r j : Fin (2 * N) ↦
        (f ⟨2 * N - 1 - j.1, by omega⟩).coeff (2 * N - 1 - r.1)
    have hC_sub : C = (Matrix.of fun k l : Fin (2 * N) ↦ (f l).coeff k.1).submatrix
        Fin.revPerm Fin.revPerm := by
      ext r j; simp [C, Fin.revPerm, rev_mk_eq j, val_rev_eq r]
    have hC_det : C.det = 1 := by
      rw [hC_sub, Matrix.det_submatrix_equiv_self]
      exact Matrix.det_matrixOfPolynomials f hf_deg hf_monic
    rw [confluentPolyMatrix_eq_mul_revCoeff f (fun k ↦ (hf_deg k).le) x, Matrix.det_mul, hC_det,
      mul_one]
  rw [hmono p hp_monic hp_deg, hmono q hq_monic hq_deg]

private lemma eval_prod_sq_zero {k : ℕ} (x : Fin (k + 1) → R) (j : Fin k) :
    (∏ i : Fin k, (Polynomial.X - Polynomial.C (x i.castSucc)) ^ 2).eval (x j.castSucc) =
      0 := by
  rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma deriv_eval_prod_sq_zero {k : ℕ} (x : Fin (k + 1) → R) (j : Fin k) :
    (Polynomial.derivative
      (∏ i : Fin k, (Polynomial.X - Polynomial.C (x i.castSucc)) ^ 2)).eval (x j.castSucc) =
      0 := by
  rw [Polynomial.derivative_prod_finset,
    show Polynomial.eval (x j.castSucc) = (Polynomial.evalRingHom (x j.castSucc)) from rfl,
    map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change Polynomial.eval (x j.castSucc) _ = 0
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hij : i = j
  · subst hij; simp [Polynomial.derivative_pow]
  · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
      zero_mul]

private lemma vdmProd_succ {k : ℕ} (x : Fin (k + 1) → R) :
    vdmProd x =
      vdmProd (fun i : Fin k ↦ x i.castSucc) * ∏ i : Fin k, (x i.castSucc - x (Fin.last k)) := by
  simp only [vdmProd_def]
  rw [Fin.prod_univ_castSucc]
  have hlast : ∏ j ∈ Finset.Ioi (Fin.last k), (x (Fin.last k) - x j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ absurd (Finset.mem_Ioi.mp hj) (Fin.le_last j).not_gt
  rw [hlast, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hIoi : Finset.Ioi i.castSucc =
      insert (Fin.last k) ((Finset.Ioi i).image Fin.castSucc) := by
    ext j; simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
    refine Fin.lastCases (by simp [Fin.castSucc_lt_last])
      (fun j' ↦ by simp [Fin.castSucc_lt_castSucc_iff]) j
  rw [hIoi, Finset.prod_insert (by simp),
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective k h), mul_comm]

private def confluentStepEquiv (k : ℕ) : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) where
  toFun := Sum.elim (fun a ↦ if a = 0 then ⟨k, by omega⟩ else ⟨2 * k + 1, by omega⟩)
    (fun b ↦ if hb : b.1 < k then ⟨b.1, by omega⟩ else ⟨b.1 + 1, by omega⟩)
  invFun := fun i ↦
    if hi1 : i.1 < k then Sum.inr ⟨i.1, by omega⟩
    else if hi2 : i.1 = k then Sum.inl 0
    else if hi3 : i.1 < 2 * k + 1 then Sum.inr ⟨i.1 - 1, by omega⟩
    else Sum.inl 1
  left_inv := fun s ↦ by
    rcases s with a | b
    · fin_cases a
      · simp
      · have h1 : ¬ 2 * k + 1 < k := by omega
        have h2 : 2 * k + 1 ≠ k := by omega
        simp [h1, h2]
    · by_cases hb : b.1 < k
      · simp [hb]
      · have h1 : ¬ b.1 + 1 < k := by omega
        have h2 : b.1 + 1 ≠ k := by omega
        have h3 : b.1 + 1 < 2 * k + 1 := by omega
        simp [hb, h1, h2, h3]
  right_inv := fun i ↦ by
    ext; dsimp only
    by_cases hi1 : i.1 < k
    · rw [dite_eq_left hi1, Sum.elim_inr]; dsimp only; rw [dite_eq_left hi1]
    · by_cases hi2 : i.1 = k
      · rw [dite_eq_right hi1, dite_eq_left hi2, Sum.elim_inl, ite_eq_left rfl]; exact hi2.symm
      · by_cases hi3 : i.1 < 2 * k + 1
        · have hsub : ¬ i.1 - 1 < k := by omega
          rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_left hi3, Sum.elim_inr]
          dsimp only; rw [dite_eq_right hsub]; dsimp only; omega
        · rw [dite_eq_right hi1, dite_eq_right hi2, dite_eq_right hi3, Sum.elim_inl,
            ite_eq_right one_ne_zero]
          dsimp only; omega

private lemma confluentStepEquiv_inl_zero (k : ℕ) :
    confluentStepEquiv k (Sum.inl 0) = ⟨k, by omega⟩ := rfl

private lemma confluentStepEquiv_inl_one (k : ℕ) :
    confluentStepEquiv k (Sum.inl 1) = ⟨2 * k + 1, by omega⟩ := rfl

private lemma confluentStepEquiv_inr_lt {k : ℕ} {b : Fin (2 * k)} (hb : b.1 < k) :
    confluentStepEquiv k (Sum.inr b) = ⟨b.1, by omega⟩ :=
  dite_eq_left hb

private lemma confluentStepEquiv_inr_ge {k : ℕ} {b : Fin (2 * k)} (hb : ¬ b.1 < k) :
    confluentStepEquiv k (Sum.inr b) = ⟨b.1 + 1, by omega⟩ :=
  dite_eq_right hb

private lemma sign_confluentStepEquiv (k : ℕ) :
    Equiv.Perm.sign
        ((finSumFinEquiv.trans (finCongr (by omega : 2 + 2 * k = 2 * (k + 1)))).symm.trans
          (confluentStepEquiv k)) = (-1 : ℤˣ) ^ (3 * k + 2) := by
  have hl : StrictMono (confluentStepEquiv k ∘ Sum.inl) := by
    intro a b hab
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> [left; right] <;> rfl
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> try exact absurd hab (by decide)
    rw [Function.comp_apply, Function.comp_apply, confluentStepEquiv_inl_zero,
      confluentStepEquiv_inl_one]
    exact Fin.mk_lt_mk.mpr (by omega)
  have hr : StrictMono (confluentStepEquiv k ∘ Sum.inr) := by
    intro a b hab
    simp only [Function.comp_apply, Fin.lt_def] at hab ⊢
    by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
    · rw [confluentStepEquiv_inr_lt ha, confluentStepEquiv_inr_lt hb]; exact hab
    · rw [confluentStepEquiv_inr_lt ha, confluentStepEquiv_inr_ge hb]; dsimp; omega
    · rw [confluentStepEquiv_inr_ge ha, confluentStepEquiv_inr_lt hb]; dsimp; omega
    · rw [confluentStepEquiv_inr_ge ha, confluentStepEquiv_inr_ge hb]; dsimp; omega
  have hsh := TauCeti.sign_shuffle (by omega : 2 + 2 * k = 2 * (k + 1))
    (confluentStepEquiv k) hl hr
  have hs1 : (∑ a : Fin 2, (confluentStepEquiv k (Sum.inl a) : ℕ)) = 3 * k + 1 := by
    rw [Fin.sum_univ_two]
    change (confluentStepEquiv k (Sum.inl 0)).1 + (confluentStepEquiv k (Sum.inl 1)).1 = 3 * k + 1
    rw [confluentStepEquiv_inl_zero, confluentStepEquiv_inl_one]; dsimp; omega
  have hs2 : (∑ a : Fin 2, (a : ℕ)) = 1 := by decide
  rw [hs1, hs2] at hsh; exact hsh

private lemma det_confluentPolyMatrix_monomial : ∀ {N : ℕ} (x : Fin N → R),
    (confluentPolyMatrix (fun k : Fin (2 * N) ↦ (Polynomial.X ^ k.1 : R[X])) x).det =
      (-1 : R) ^ (N * (N + 1) / 2) * vdmProd x ^ 4
  | 0, _ => by simp
  | k + 1, x => by
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · exact Subsingleton.elim _ _
    let Q : R[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (x i.castSucc)) ^ 2
    let P : R[X] := (Polynomial.X - Polynomial.C (x (Fin.last k))) * Q
    have hQ_monic : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow 2
    have hP_monic : P.Monic := (Polynomial.monic_X_sub_C _).mul hQ_monic
    have hQ_deg : Q.natDegree = 2 * k := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ (Polynomial.monic_X_sub_C _).pow 2]
      have hterm : ∀ i : Fin k, ((Polynomial.X - Polynomial.C (x i.castSucc)) ^ 2).natDegree = 2 :=
        fun i ↦ by rw [(Polynomial.monic_X_sub_C _).natDegree_pow 2, Polynomial.natDegree_X_sub_C]
      simp [hterm, mul_comm]
    have hP_deg : P.natDegree = 2 * k + 1 := by
      rw [(Polynomial.monic_X_sub_C _).natDegree_mul hQ_monic, Polynomial.natDegree_X_sub_C,
        hQ_deg, add_comm]
    let q : Fin (2 * (k + 1)) → R[X] := fun r ↦
      if hr : r.1 < 2 * k then Polynomial.X ^ r.1 else if r.1 = 2 * k then Q else P
    have hq_monic : ∀ r, (q r).Monic := fun r ↦ by
      dsimp only [q]; split_ifs <;> [exact Polynomial.monic_X_pow _; exact hQ_monic; exact hP_monic]
    have hq_deg : ∀ r, (q r).natDegree = r.1 := fun r ↦ by
      dsimp only [q]; split_ifs with h1 h2
      · exact Polynomial.natDegree_X_pow _
      · rw [h2, hQ_deg]
      · have hr : r.1 = 2 * k + 1 := by omega
        rw [hr, hP_deg]
    rw [det_confluentPolyMatrix_eq_monomial _ q (fun _ ↦ Polynomial.monic_X_pow _)
      (fun _ ↦ Polynomial.natDegree_X_pow _) hq_monic hq_deg x]
    let M := confluentPolyMatrix q x
    let e_row := confluentStepEquiv k
    let e_col : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
      finSumFinEquiv.trans (finCongr (by omega))
    let τ : Equiv.Perm (Fin (2 * (k + 1))) := e_col.symm.trans e_row
    have hM_det : M.det = (-1 : R) ^ k * (M.submatrix e_row e_col).det := by
      have hsub : M.submatrix e_row e_col = (M.submatrix τ id).submatrix e_col e_col := by
        ext a b; simp [τ]
      rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute, sign_confluentStepEquiv,
        Units.val_pow_eq_pow_val]
      simp only [Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rw [← mul_assoc, ← pow_add,
        neg_one_pow_eq_of_mod_two (by omega : (k + (3 * k + 2)) % 2 = 0 % 2), pow_zero, one_mul]
    have hq_top : ∀ r : Fin (2 * k),
        q ⟨2 * (k + 1) - 1 - (e_col (Sum.inr r)).1, by omega⟩ =
          Polynomial.X ^ (2 * k - 1 - r.1) := fun r ↦ by
      have hc : (e_col (Sum.inr r)).1 = 2 + r.1 := by simp [e_col]; omega
      dsimp only [q]
      rw [dite_eq_left (by omega : 2 * (k + 1) - 1 - (e_col (Sum.inr r)).1 < 2 * k),
        show 2 * (k + 1) - 1 - (e_col (Sum.inr r)).1 = 2 * k - 1 - r.1 by omega]
    have hq_c0 : q ⟨2 * (k + 1) - 1 - (e_col (Sum.inl 0)).1, by omega⟩ = P := by
      have hc : (e_col (Sum.inl 0)).1 = 0 := by simp [e_col]
      dsimp only [q]; rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    have hq_c1 : q ⟨2 * (k + 1) - 1 - (e_col (Sum.inl 1)).1, by omega⟩ = Q := by
      have hc : (e_col (Sum.inl 1)).1 = 1 := by simp [e_col]
      dsimp only [q]; rw [dite_eq_right (by omega), ite_eq_left (by omega)]
    have hM_inr : ∀ (r : Fin (2 * k)) (col : Fin (2 * (k + 1))),
        M (e_row (Sum.inr r)) col =
          if hr : r.1 < k then
            (q ⟨2 * (k + 1) - 1 - col.1, by omega⟩).eval (x (⟨r.1, hr⟩ : Fin k).castSucc)
          else
            (q ⟨2 * (k + 1) - 1 - col.1, by omega⟩).derivative.eval
              (x (⟨r.1 - k, by omega⟩ : Fin k).castSucc) := fun r col ↦ by
      simp only [M, confluentPolyMatrix_apply]
      by_cases hrb : r.1 < k
      · have hval : (e_row (Sum.inr r)).1 = r.1 :=
          congr_arg Fin.val (confluentStepEquiv_inr_lt hrb)
        have hlt : (e_row (Sum.inr r)).1 < k + 1 := by omega
        rw [dite_eq_left hlt, dite_eq_left hrb,
          congr_arg x (Fin.ext hval : ⟨(e_row (Sum.inr r)).1, hlt⟩ = (⟨r.1, hrb⟩ : Fin k).castSucc)]
      · have hval : (e_row (Sum.inr r)).1 = r.1 + 1 :=
          congr_arg Fin.val (confluentStepEquiv_inr_ge hrb)
        have hnlt : ¬ (e_row (Sum.inr r)).1 < k + 1 := by omega
        rw [dite_eq_right hnlt, dite_eq_right hrb,
          congr_arg x (Fin.ext (by dsimp; omega) :
            ⟨(e_row (Sum.inr r)).1 - (k + 1), by omega⟩ = (⟨r.1 - k, by omega⟩ : Fin k).castSucc)]
    have hblock :
        M.submatrix e_row e_col =
          Matrix.fromBlocks
            (Matrix.of fun r c : Fin 2 ↦ M (e_row (Sum.inl r)) (e_col (Sum.inl c)))
            (Matrix.of fun (r : Fin 2) (c : Fin (2 * k)) ↦
              M (e_row (Sum.inl r)) (e_col (Sum.inr c)))
            0
            (confluentPolyMatrix (fun r : Fin (2 * k) ↦ (Polynomial.X ^ r.1 : R[X]))
              (fun i : Fin k ↦ x i.castSucc)) := by
      ext a b; rcases a with r | r <;> rcases b with c | c
      · simp
      · simp
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hM_inr]
        split_ifs with hrb
        · rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
          · rw [hq_c0]; simp only [P, Polynomial.eval_mul]
            rw [show Q.eval (x (⟨r.1, hrb⟩ : Fin k).castSucc) = 0 from
              eval_prod_sq_zero x ⟨r.1, hrb⟩, mul_zero]
          · rw [hq_c1]; exact eval_prod_sq_zero x ⟨r.1, hrb⟩
        · rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
          · rw [hq_c0]
            simp only [P, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
            rw [show Q.eval (x (⟨r.1 - k, by omega⟩ : Fin k).castSucc) = 0 from
              eval_prod_sq_zero x ⟨r.1 - k, by omega⟩,
              show Q.derivative.eval (x (⟨r.1 - k, by omega⟩ : Fin k).castSucc) = 0 from
                deriv_eval_prod_sq_zero x ⟨r.1 - k, by omega⟩,
              mul_zero, mul_zero, add_zero]
          · rw [hq_c1]; exact deriv_eval_prod_sq_zero x ⟨r.1 - k, by omega⟩
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, hM_inr, hq_top c,
          confluentPolyMatrix_apply]
    let B : Matrix (Fin 2) (Fin 2) R :=
      Matrix.of fun r c ↦ M (e_row (Sum.inl r)) (e_col (Sum.inl c))
    have hrow0 : (e_row (Sum.inl 0)).1 = k := congr_arg Fin.val (confluentStepEquiv_inl_zero k)
    have hrow1 : (e_row (Sum.inl 1)).1 = 2 * k + 1 :=
      congr_arg Fin.val (confluentStepEquiv_inl_one k)
    have hlt0 : (e_row (Sum.inl 0)).1 < k + 1 := by omega
    have hnlt1 : ¬ (e_row (Sum.inl 1)).1 < k + 1 := by omega
    have hx0 : x ⟨(e_row (Sum.inl 0)).1, hlt0⟩ = x (Fin.last k) :=
      congr_arg x (Fin.ext (by dsimp; omega))
    have hx1 : x ⟨(e_row (Sum.inl 1)).1 - (k + 1), by omega⟩ = x (Fin.last k) :=
      congr_arg x (Fin.ext (by dsimp; omega))
    have hB00 : B 0 0 = 0 := by
      simp only [B, Matrix.of_apply, M, confluentPolyMatrix_apply, dite_eq_left hlt0, hx0, hq_c0]
      simp [P]
    have hB01 : B 0 1 = ∏ i : Fin k, (x (Fin.last k) - x i.castSucc) ^ 2 := by
      simp only [B, Matrix.of_apply, M, confluentPolyMatrix_apply, dite_eq_left hlt0, hx0, hq_c1]
      simp [Q, Polynomial.eval_prod]
    have hB10 : B 1 0 = ∏ i : Fin k, (x (Fin.last k) - x i.castSucc) ^ 2 := by
      simp only [B, Matrix.of_apply, M, confluentPolyMatrix_apply, dite_eq_right hnlt1, hx1,
        hq_c0]
      simp [P, Q, Polynomial.derivative_mul, Polynomial.eval_prod]
    have hB_det : B.det = - (∏ i : Fin k, (x i.castSucc - x (Fin.last k))) ^ 4 := by
      rw [Matrix.det_fin_two, hB00, hB01, hB10, zero_mul, zero_sub, ← Finset.prod_mul_distrib,
        ← Finset.prod_pow]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hM_det, hblock, Matrix.det_fromBlocks_zero₂₁, hB_det,
      det_confluentPolyMatrix_monomial (fun i : Fin k ↦ x i.castSucc), vdmProd_succ, mul_pow]
    have htri : (k + 1) * (k + 1 + 1) / 2 = (k + 1) + k * (k + 1) / 2 := by
      rw [mul_comm (k + 1) (k + 1 + 1)]
      simpa [Nat.add_sub_cancel, mul_comm] using tri_succ_eq_add_tri (k + 1)
    rw [htri, pow_add, pow_succ]; ring

/-- **Universal confluent Vandermonde determinant**: over any commutative ring `R`, for any
monic polynomials `p : Fin (2 * N) → R[X]` with `(p k).natDegree = k`,
`(confluentPolyMatrix p x).det = (-1 : R) ^ (N * (N + 1) / 2) * vdmProd x ^ 4`. -/
theorem det_confluentPolyMatrix {N : ℕ} (p : Fin (2 * N) → R[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) (x : Fin N → R) :
    (confluentPolyMatrix p x).det =
      (-1 : R) ^ (N * (N + 1) / 2) * vdmProd x ^ 4 := by
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Subsingleton.elim _ _
  rw [det_confluentPolyMatrix_eq_monomial p (fun k ↦ Polynomial.X ^ k.1) h_monic h_deg
    (fun _ ↦ Polynomial.monic_X_pow _) (fun _ ↦ Polynomial.natDegree_X_pow _) x]
  exact det_confluentPolyMatrix_monomial x

/-- Over an integral domain, `confluentPolyMatrix p x` has nonzero determinant iff `x` is
injective. -/
theorem det_confluentPolyMatrix_ne_zero_iff [IsDomain R] {N : ℕ} (p : Fin (2 * N) → R[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) (x : Fin N → R) :
    (confluentPolyMatrix p x).det ≠ 0 ↔ Function.Injective x := by
  have hneg : (-1 : R) ^ (N * (N + 1) / 2) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [det_confluentPolyMatrix p h_monic h_deg x, mul_ne_zero_iff, and_iff_right hneg,
    pow_ne_zero_iff (by norm_num), vdmProd_ne_zero_iff]

/-- Over a field, `confluentPolyMatrix p x` is a unit iff `x` is injective. -/
theorem isUnit_confluentPolyMatrix_iff {K : Type*} [Field K] {N : ℕ} (p : Fin (2 * N) → K[X])
    (h_monic : ∀ k, (p k).Monic) (h_deg : ∀ k, (p k).natDegree = k.1) (x : Fin N → K) :
    IsUnit (confluentPolyMatrix p x) ↔ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_confluentPolyMatrix_ne_zero_iff p h_monic h_deg x]

end ConfluentPoly

/-! ### 3. Low-order concrete witnesses -/

section Witnesses

/-- Concrete `N = 2` witness over `ℤ` for `Matrix.det_monicPoly_rev` with `[1, X + 3]` and
nodes `[2, 7]`. -/
theorem det_monicPoly_rev_witness_two :
    let p : Fin 2 → ℤ[X] := fun k ↦ if k = 0 then 1 else Polynomial.X + Polynomial.C 3
    let x : Fin 2 → ℤ := fun i ↦ if i = 0 then 2 else 7
    (Matrix.of fun i j : Fin 2 ↦ (p ⟨1 - j.1, by omega⟩).eval (x i)).det = -5 ∧
      vdmProd x = -5 := by
  dsimp only
  have hm : ∀ k : Fin 2, (if k = 0 then (1 : ℤ[X]) else Polynomial.X + Polynomial.C 3).Monic :=
    fun k ↦ by fin_cases k <;> [exact Polynomial.monic_one; exact Polynomial.monic_X_add_C 3]
  have hd : ∀ k : Fin 2,
      (if k = 0 then (1 : ℤ[X]) else Polynomial.X + Polynomial.C 3).natDegree = k.1 :=
    fun k ↦ by fin_cases k <;> [simp; exact Polynomial.natDegree_X_add_C 3]
  have hdet := det_monicPoly_rev (fun i : Fin 2 ↦ if i = 0 then (2 : ℤ) else 7)
    (fun k : Fin 2 ↦ if k = 0 then (1 : ℤ[X]) else Polynomial.X + Polynomial.C 3) hm hd
  have hvdm : vdmProd (fun i : Fin 2 ↦ if i = 0 then (2 : ℤ) else 7) = -5 := by
    rw [vdmProd_two]; norm_num
  exact ⟨by simpa [hvdm] using hdet, hvdm⟩

/-- Concrete `N = 1` witness over `ℤ` for `Matrix.det_confluentPolyMatrix` with `[1, X + 4]` at
node `5`. -/
theorem det_confluentPolyMatrix_witness_one :
    let p : Fin 2 → ℤ[X] := fun k ↦ if k = 0 then 1 else Polynomial.X + Polynomial.C 4
    let x : Fin 1 → ℤ := fun _ ↦ 5
    (confluentPolyMatrix p x).det = -1 := by
  dsimp only
  have hm : ∀ k : Fin 2, (if k = 0 then (1 : ℤ[X]) else Polynomial.X + Polynomial.C 4).Monic :=
    fun k ↦ by fin_cases k <;> [exact Polynomial.monic_one; exact Polynomial.monic_X_add_C 4]
  have hd : ∀ k : Fin 2,
      (if k = 0 then (1 : ℤ[X]) else Polynomial.X + Polynomial.C 4).natDegree = k.1 :=
    fun k ↦ by fin_cases k <;> [simp; exact Polynomial.natDegree_X_add_C 4]
  rw [det_confluentPolyMatrix _ hm hd _]; simp

/-- Concrete `N = 2` witness over `ℤ` for `Matrix.det_confluentPolyMatrix` on monomials at
`[1, 4]`. -/
theorem det_confluentPolyMatrix_witness_two :
    let x : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 4
    (confluentPolyMatrix (fun k : Fin 4 ↦ (Polynomial.X ^ k.1 : ℤ[X])) x).det = -81 := by
  dsimp only
  rw [det_confluentPolyMatrix _ (fun _ ↦ Polynomial.monic_X_pow _)
    (fun _ ↦ Polynomial.natDegree_X_pow _) _, vdmProd_two]
  norm_num

end Witnesses

end Matrix

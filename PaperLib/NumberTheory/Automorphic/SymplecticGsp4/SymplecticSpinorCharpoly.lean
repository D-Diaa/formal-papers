/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic Spinor Characteristic Polynomials and Unit-Circle Satake Pairing

Establishes the anti-diagonal $4 \times 4$ symplectic form $J_4$, the Pfaffian determinant identity
$\det M = \nu^2$, the symplectic adjugate formula $M^{\mathrm{adj}} = -\nu J_4 M^T J_4$, the
palindromic degree-$4$ spinor characteristic polynomial over arbitrary commutative rings, and the
archimedean unit-circle Satake pairing $\beta_0 \beta_3 = \beta_1 \beta_2$ for $4 \times 4$ complex
symplectic similitudes whose characteristic roots have common norm $B > 0$, proved under standard
Lean axioms.

## Main definitions

* `symplecticJ4`: anti-diagonal $4 \times 4$ alternating symplectic form $J_4$.
* `IsSymplecticSimilitude4`: symplectic similitude predicate $M^T J_4 M = \nu J_4$.
* `exteriorTrace2`: second exterior trace $\mathrm{tr}(\wedge^2 M)$ on $4 \times 4$ matrices.
* `IsUnitSatakeQuadruple`: genus-$2$ unit-circle symplectic Satake parameter predicate.
* `pfaffian4`: degree-$4$ Pfaffian polynomial $A_{0, 1} A_{2, 3} - A_{0, 2} A_{1, 3} +
  A_{0, 3} A_{1, 2}$.

## Main results

* `pfaffian4_transpose_mul_symplecticJ4_mul`: universal polynomial identity
  $\mathrm{Pf}_4(M^T J_4 M) = \det M$ over commutative rings.
* `det_eq_sq_of_symplecticSimilitude4`: similitude determinant identity $\det M = \nu^2$.
* `adjugate_eq_of_symplecticSimilitude4`: adjugate formula $M^{\mathrm{adj}} = -\nu J_4 M^T J_4$
  for unit similitudes $\nu \in R^\times$.
* `charpoly_eq_of_symplecticSimilitude4`: palindromic degree-$4$ characteristic polynomial formula
  over commutative rings.
* `satakeQuadruple_of_symplecticSimilitude4`: rescaled unit-circle Satake quadruple construction
  over $\mathbb{C}$.
* `symplectic_spinor_charpoly_and_unitSatake`: combined commutative-ring spinor characteristic
  polynomial and complex unit-circle Satake pairing theorem.

## References

* S. Lang, *Algebra*, rev. 3rd ed., Springer, 2002, Chapter XV (§9).
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004, Lecture 16.
* I. Satake, *Theory of spherical functions on reductive algebraic groups over $\mathfrak{p}$-adic
  fields*, *Publ. Math. IHÉS* **18** (1963), 5–69.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly

/-! ### 1. Symplectic Form, Exterior Trace, and Unit-Circle Satake Parameters -/

/-- Anti-diagonal $4 \times 4$ alternating symplectic form $J_4$ pairing $(0, 3)$ and $(1, 2)$ so
standard upper-triangular matrices form a symplectic Borel subgroup. -/
@[expose]
def symplecticJ4 (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]

/-- Symplectic similitude predicate $M^T J_4 M = \nu J_4$ on $4 \times 4$ matrices over `R`. -/
@[expose]
def IsSymplecticSimilitude4 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (ν : R) :
    Prop :=
  M.transpose * symplecticJ4 R * M = ν • symplecticJ4 R

/-- Second exterior trace $\mathrm{tr}(\wedge^2 M) = \sum_{i < j} (M_{i, i} M_{j, j} -
M_{i, j} M_{j, i})$ of a $4 \times 4$ matrix. -/
@[expose]
def exteriorTrace2 {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
    (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1)

/-- Genus-$2$ unit-circle symplectic Satake parameter predicate $\beta_0 \beta_3 = \beta_1 \beta_2$
with $\|\beta_i\| = 1$ for all $i \in \mathrm{Fin}\ 4$. -/
@[expose]
def IsUnitSatakeQuadruple (β : Fin 4 → ℂ) : Prop :=
  β 0 * β 3 = β 1 * β 2 ∧ ∀ idx : Fin 4, ‖β idx‖ = 1

/-- Trivial all-ones producer for `IsUnitSatakeQuadruple`. -/
theorem isUnitSatakeQuadruple_ones : IsUnitSatakeQuadruple (fun _ ↦ 1) :=
  ⟨rfl, fun _ ↦ norm_one⟩

/-! ### 2. Degree-4 Pfaffian and Symplectic Determinant Identity -/

/-- Pfaffian functional $A_{0, 1} A_{2, 3} - A_{0, 2} A_{1, 3} + A_{0, 3} A_{1, 2}$ on $4 \times 4$
matrices over a commutative ring `R`. -/
@[expose]
def pfaffian4 {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) : R :=
  A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2

private theorem pfaffian4_eq {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffian4 A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 :=
  rfl

private theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num [Fin.lt_def]
  ring

private theorem trace_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.trace = A 0 0 + A 1 1 + A 2 2 + A 3 3 := by
  have h : A.trace = ∑ i : Fin 4, A i i := rfl
  rw [h, Fin.sum_univ_four]

private theorem exteriorTrace2_expand {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    exteriorTrace2 M =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
      (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 0 0 * M 3 3 - M 0 3 * M 3 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) +
      (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
      (M 2 2 * M 3 3 - M 2 3 * M 3 2) := by
  have hdef : exteriorTrace2 M =
      ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2),
        (M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1) := rfl
  rw [hdef, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  ring

private theorem symplecticJ4_entries {R : Type*} [CommRing R] :
    symplecticJ4 R 0 0 = 0 ∧ symplecticJ4 R 0 1 = 0 ∧
    symplecticJ4 R 0 2 = 0 ∧ symplecticJ4 R 0 3 = 1 ∧
    symplecticJ4 R 1 0 = 0 ∧ symplecticJ4 R 1 1 = 0 ∧
    symplecticJ4 R 1 2 = 1 ∧ symplecticJ4 R 1 3 = 0 ∧
    symplecticJ4 R 2 0 = 0 ∧ symplecticJ4 R 2 1 = -1 ∧
    symplecticJ4 R 2 2 = 0 ∧ symplecticJ4 R 2 3 = 0 ∧
    symplecticJ4 R 3 0 = -1 ∧ symplecticJ4 R 3 1 = 0 ∧
    symplecticJ4 R 3 2 = 0 ∧ symplecticJ4 R 3 3 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem transpose_mul_symplecticJ4_mul_apply {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    (M.transpose * symplecticJ4 R * M) i j =
      M 0 i * M 3 j + M 1 i * M 2 j - M 2 i * M 1 j - M 3 i * M 0 j := by
  rcases symplecticJ4_entries (R := R) with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue,
    h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  ring

/-- The Pfaffian of the anti-diagonal symplectic form $J_4$ equals $1$. -/
@[simp]
theorem pfaffian4_symplecticJ4 (R : Type*) [CommRing R] :
    pfaffian4 (symplecticJ4 R) = 1 := by
  have h01 : symplecticJ4 R 0 1 = 0 := rfl
  have h02 : symplecticJ4 R 0 2 = 0 := rfl
  have h03 : symplecticJ4 R 0 3 = 1 := rfl
  have h12 : symplecticJ4 R 1 2 = 1 := rfl
  have h13 : symplecticJ4 R 1 3 = 0 := rfl
  have h23 : symplecticJ4 R 2 3 = 0 := rfl
  rw [pfaffian4_eq, h01, h02, h03, h12, h13, h23]
  ring

/-- Scaling the anti-diagonal symplectic form $J_4$ by $c \in R$ scales its Pfaffian by $c^2$. -/
theorem pfaffian4_smul_symplecticJ4 {R : Type*} [CommRing R] (c : R) :
    pfaffian4 (c • symplecticJ4 R) = c ^ 2 := by
  have h01 : symplecticJ4 R 0 1 = 0 := rfl
  have h02 : symplecticJ4 R 0 2 = 0 := rfl
  have h03 : symplecticJ4 R 0 3 = 1 := rfl
  have h12 : symplecticJ4 R 1 2 = 1 := rfl
  have h13 : symplecticJ4 R 1 3 = 0 := rfl
  have h23 : symplecticJ4 R 2 3 = 0 := rfl
  rw [pfaffian4_eq]
  simp only [Matrix.smul_apply, smul_eq_mul, h01, h02, h03, h12, h13, h23]
  ring

/-- Universal Pfaffian congruence identity $\mathrm{Pf}_4(M^T J_4 M) = \det M$ for $4 \times 4$
matrices over any commutative ring `R`. -/
theorem pfaffian4_transpose_mul_symplecticJ4_mul {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    pfaffian4 (M.transpose * symplecticJ4 R * M) = M.det := by
  rw [pfaffian4_eq]
  simp only [transpose_mul_symplecticJ4_mul_apply, det_fin_four]
  ring

/-- Every $4 \times 4$ symplectic similitude $M^T J_4 M = \nu J_4$ over a commutative ring `R`
satisfies $\det M = \nu^2$. -/
theorem det_eq_sq_of_symplecticSimilitude4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) {ν : R} (hM : IsSymplecticSimilitude4 M ν) :
    M.det = ν ^ 2 := by
  have hEq : M.transpose * symplecticJ4 R * M = ν • symplecticJ4 R := hM
  calc
    M.det = pfaffian4 (M.transpose * symplecticJ4 R * M) :=
      (pfaffian4_transpose_mul_symplecticJ4_mul M).symm
    _ = pfaffian4 (ν • symplecticJ4 R) := by rw [hEq]
    _ = ν ^ 2 := pfaffian4_smul_symplecticJ4 ν

/-! ### 3. Symplectic Adjugate Formula and Palindromic Spinor Characteristic Polynomial -/

private theorem forall_fin_four {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro i
  refine Fin.cases h0 (fun j ↦ ?_) i
  refine Fin.cases h1 (fun k ↦ ?_) j
  refine Fin.cases h2 (fun l ↦ ?_) k
  exact Fin.cases h3 (fun m ↦ Fin.elim0 m) l

private theorem symplecticJ4_mul_self {R : Type*} [CommRing R] :
    symplecticJ4 R * symplecticJ4 R = -(1 : Matrix (Fin 4) (Fin 4) R) := by
  rcases symplecticJ4_entries (R := R) with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  refine Matrix.ext (forall_fin_four ?_ ?_ ?_ ?_)
  all_goals
    refine forall_fin_four ?_ ?_ ?_ ?_
    all_goals
      simp [Matrix.mul_apply, Fin.sum_univ_four,
        h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]

private theorem adjugate_trace_fin_four {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.adjugate.trace =
      (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 - M 1 2 * M 2 1 * M 3 3 +
        M 1 2 * M 2 3 * M 3 1 + M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) +
      (M 0 0 * M 2 2 * M 3 3 - M 0 0 * M 2 3 * M 3 2 - M 0 2 * M 2 0 * M 3 3 +
        M 0 2 * M 2 3 * M 3 0 + M 0 3 * M 2 0 * M 3 2 - M 0 3 * M 2 2 * M 3 0) +
      (M 0 0 * M 1 1 * M 3 3 - M 0 0 * M 1 3 * M 3 1 - M 0 1 * M 1 0 * M 3 3 +
        M 0 1 * M 1 3 * M 3 0 + M 0 3 * M 1 0 * M 3 1 - M 0 3 * M 1 1 * M 3 0) +
      (M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0) := by
  rw [trace_fin_four]
  simp only [Fin.isValue, Matrix.adjugate_apply, det_fin_four,
    Matrix.updateRow_apply, Pi.single_apply]
  norm_num [Fin.ext_iff]
  ring

private theorem charpoly_fin_four {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    M.charpoly =
      Polynomial.X ^ 4 - Polynomial.C M.trace * Polynomial.X ^ 3 +
        Polynomial.C (exteriorTrace2 M) * Polynomial.X ^ 2 -
        Polynomial.C M.adjugate.trace * Polynomial.X +
        Polynomial.C M.det := by
  have hchar : M.charpoly = M.charmatrix.det := rfl
  rw [hchar, det_fin_four, trace_fin_four, exteriorTrace2_expand,
    adjugate_trace_fin_four, det_fin_four M]
  simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply,
    map_add, map_sub, map_mul]
  norm_num [Fin.ext_iff]
  ring

private theorem symplecticJ4_conj_transpose_trace {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) :
    (symplecticJ4 R * M.transpose * symplecticJ4 R).trace = -M.trace := by
  rcases symplecticJ4_entries (R := R) with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  rw [trace_fin_four, trace_fin_four]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.isValue,
    h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33]
  ring

/-- For any $4 \times 4$ symplectic similitude $M^T J_4 M = \nu J_4$ with unit multiplier
$\nu \in R^\times$ over a commutative ring `R`, the adjugate equals $-\nu J_4 M^T J_4$. -/
theorem adjugate_eq_of_symplecticSimilitude4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) (hM : IsSymplecticSimilitude4 M (ν : R)) :
    M.adjugate = -((ν : R) • (symplecticJ4 R * M.transpose * symplecticJ4 R)) := by
  let J : Matrix (Fin 4) (Fin 4) R := symplecticJ4 R
  let N : Matrix (Fin 4) (Fin 4) R := -((↑ν⁻¹ : R) • (J * M.transpose * J))
  have hEq : M.transpose * J * M = (ν : R) • J := hM
  have hNM : N * M = 1 := by
    calc
      N * M = -((↑ν⁻¹ : R) • (J * M.transpose * J * M)) := by
        simp only [N, Matrix.neg_mul, Matrix.smul_mul]
      _ = -((↑ν⁻¹ : R) • (J * (M.transpose * J * M))) := by
        simp only [Matrix.mul_assoc]
      _ = -((↑ν⁻¹ : R) • (J * ((ν : R) • J))) := by rw [hEq]
      _ = -((↑ν⁻¹ : R) • ((ν : R) • (J * J))) := by simp only [Matrix.mul_smul]
      _ = -(((↑ν⁻¹ : R) * (ν : R)) • (J * J)) := by rw [smul_smul]
      _ = -((1 : R) • -(1 : Matrix (Fin 4) (Fin 4) R)) := by
        rw [Units.inv_mul, symplecticJ4_mul_self (R := R)]
      _ = 1 := by simp only [one_smul, neg_neg]
  have hdet : M.det = (ν : R) ^ 2 := det_eq_sq_of_symplecticSimilitude4 M hM
  have hunit : (ν : R) ^ 2 * (↑ν⁻¹ : R) = (ν : R) := by
    calc
      (ν : R) ^ 2 * (↑ν⁻¹ : R) = (ν : R) * ((ν : R) * (↑ν⁻¹ : R)) := by ring
      _ = (ν : R) * 1 := by rw [Units.mul_inv]
      _ = (ν : R) := mul_one (ν : R)
  calc
    M.adjugate = 1 * M.adjugate := (Matrix.one_mul M.adjugate).symm
    _ = (N * M) * M.adjugate := by rw [hNM]
    _ = N * (M * M.adjugate) := Matrix.mul_assoc N M M.adjugate
    _ = N * (M.det • 1) := by rw [Matrix.mul_adjugate]
    _ = M.det • N := by simp only [Matrix.mul_smul, Matrix.mul_one]
    _ = ((ν : R) ^ 2) • -((↑ν⁻¹ : R) • (J * M.transpose * J)) := by rw [hdet]
    _ = -(((ν : R) ^ 2 * (↑ν⁻¹ : R)) • (J * M.transpose * J)) := by
      rw [smul_neg, smul_smul]
    _ = -((ν : R) • (J * M.transpose * J)) := by rw [hunit]

/-- Palindromic degree-$4$ spinor characteristic polynomial identity for a symplectic similitude
$M^T J_4 M = \nu J_4$ with $\nu \in R^\times$ over a commutative ring `R`. -/
theorem charpoly_eq_of_symplecticSimilitude4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ) (hM : IsSymplecticSimilitude4 M (ν : R)) :
    M.charpoly =
      Polynomial.X ^ 4 - Polynomial.C M.trace * Polynomial.X ^ 3 +
        Polynomial.C (exteriorTrace2 M) * Polynomial.X ^ 2 -
        Polynomial.C ((ν : R) * M.trace) * Polynomial.X +
        Polynomial.C ((ν : R) ^ 2) := by
  have hdet : M.det = (ν : R) ^ 2 := det_eq_sq_of_symplecticSimilitude4 M hM
  have hadj : M.adjugate = -((ν : R) • (symplecticJ4 R * M.transpose * symplecticJ4 R)) :=
    adjugate_eq_of_symplecticSimilitude4 M ν hM
  have hadj_tr : M.adjugate.trace = (ν : R) * M.trace := by
    rw [hadj, Matrix.trace_neg, Matrix.trace_smul, symplecticJ4_conj_transpose_trace,
      smul_eq_mul]
    ring
  rw [charpoly_fin_four, hadj_tr, hdet]

/-! ### 4. Archimedean Complex Unit-Circle Satake Pairing -/

private theorem coeff_quartic {R : Type*} [CommRing R] (c₃ c₂ c₁ c₀ : R) :
    (Polynomial.X ^ 4 - Polynomial.C c₃ * Polynomial.X ^ 3 +
      Polynomial.C c₂ * Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 3 = -c₃ ∧
    (Polynomial.X ^ 4 - Polynomial.C c₃ * Polynomial.X ^ 3 +
      Polynomial.C c₂ * Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 1 = -c₁ ∧
    (Polynomial.X ^ 4 - Polynomial.C c₃ * Polynomial.X ^ 3 +
      Polynomial.C c₂ * Polynomial.X ^ 2 - Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₀).coeff 0 = c₀ := by
  simp

private theorem satake_of_reordered {B : ℝ} (hB : 0 < B) {tr : ℂ} (γ : Fin 4 → ℂ)
    (hpair : γ 0 * γ 3 = γ 1 * γ 2)
    (hnorm : ∀ idx : Fin 4, ‖γ idx‖ = B)
    (hsum : tr = γ 0 + γ 1 + γ 2 + γ 3) :
    ∃ β : Fin 4 → ℂ,
      IsUnitSatakeQuadruple β ∧ tr = (B : ℂ) * ∑ idx : Fin 4, β idx := by
  let β : Fin 4 → ℂ := fun idx ↦ γ idx / (B : ℂ)
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  refine ⟨β, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [β]
    rw [div_mul_div_comm, hpair, ← div_mul_div_comm]
  · intro idx
    dsimp only [β]
    rw [norm_div, hnorm idx, Complex.norm_of_nonneg hB.le, div_self hB.ne']
  · rw [Fin.sum_univ_four, hsum]
    dsimp only [β]
    calc
      γ 0 + γ 1 + γ 2 + γ 3 =
          ((B : ℂ) * (B : ℂ)⁻¹) * (γ 0 + γ 1 + γ 2 + γ 3) := by
        rw [mul_inv_cancel₀ hB_ne, one_mul]
      _ = (B : ℂ) * (γ 0 / (B : ℂ) + γ 1 / (B : ℂ) + γ 2 / (B : ℂ) + γ 3 / (B : ℂ)) := by
        simp only [div_eq_mul_inv]
        ring

/-- Every complex $4 \times 4$ symplectic similitude $M \in M_4(\mathbb{C})$ with unit multiplier
$\nu \in \mathbb{C}^\times$ whose characteristic polynomial factors into linear factors with roots
of common norm $B > 0$ admits a rescaled unit-circle Satake quadruple $\beta$ satisfying
$\beta_0 \beta_3 = \beta_1 \beta_2$ and $\mathrm{tr}(M) = B \sum_{i = 0}^3 \beta_i$. -/
theorem satakeQuadruple_of_symplecticSimilitude4 {B : ℝ} (hB : 0 < B)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂˣ) (α : Fin 4 → ℂ)
    (hsymp : IsSymplecticSimilitude4 M (ν : ℂ))
    (hchar : M.charpoly = ∏ idx : Fin 4, (Polynomial.X - Polynomial.C (α idx)))
    (hα_norm : ∀ idx : Fin 4, ‖α idx‖ = B) :
    ∃ β : Fin 4 → ℂ,
      IsUnitSatakeQuadruple β ∧ M.trace = (B : ℂ) * ∑ idx : Fin 4, β idx := by
  have hpal := charpoly_eq_of_symplecticSimilitude4 M ν hsymp
  have hprod_exp :
      (∏ idx : Fin 4, (Polynomial.X - Polynomial.C (α idx))) =
        Polynomial.X ^ 4 - Polynomial.C (α 0 + α 1 + α 2 + α 3) * Polynomial.X ^ 3 +
          Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 +
            α 2 * α 3) * Polynomial.X ^ 2 -
          Polynomial.C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 +
            α 1 * α 2 * α 3) * Polynomial.X +
          Polynomial.C (α 0 * α 1 * α 2 * α 3) := by
    rw [Fin.prod_univ_four]
    simp only [map_add, map_mul]
    ring
  have hpoly_eq :
      Polynomial.X ^ 4 - Polynomial.C M.trace * Polynomial.X ^ 3 +
        Polynomial.C (exteriorTrace2 M) * Polynomial.X ^ 2 -
        Polynomial.C ((ν : ℂ) * M.trace) * Polynomial.X +
        Polynomial.C ((ν : ℂ) ^ 2) =
      Polynomial.X ^ 4 - Polynomial.C (α 0 + α 1 + α 2 + α 3) * Polynomial.X ^ 3 +
        Polynomial.C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 +
          α 2 * α 3) * Polynomial.X ^ 2 -
        Polynomial.C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 +
          α 1 * α 2 * α 3) * Polynomial.X +
        Polynomial.C (α 0 * α 1 * α 2 * α 3) := by
    rw [← hpal, hchar, hprod_exp]
  have hL := coeff_quartic M.trace (exteriorTrace2 M) ((ν : ℂ) * M.trace) ((ν : ℂ) ^ 2)
  have hR := coeff_quartic (α 0 + α 1 + α 2 + α 3)
    (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3)
    (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3)
    (α 0 * α 1 * α 2 * α 3)
  have hc3 : -M.trace = -(α 0 + α 1 + α 2 + α 3) := by
    rw [← hL.1, ← hR.1, hpoly_eq]
  have htr : M.trace = α 0 + α 1 + α 2 + α 3 := neg_inj.mp hc3
  have hc1 : -((ν : ℂ) * M.trace) =
      -(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) := by
    rw [← hL.2.1, ← hR.2.1, hpoly_eq]
  have he3 : (ν : ℂ) * (α 0 + α 1 + α 2 + α 3) =
      α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3 := by
    rw [← htr]
    exact neg_inj.mp hc1
  have he4 : α 0 * α 1 * α 2 * α 3 = (ν : ℂ) ^ 2 := by
    rw [← hR.2.2, ← hL.2.2, hpoly_eq]
  have hprod_zero :
      (α 0 * α 1 - (ν : ℂ)) * (α 0 * α 2 - (ν : ℂ)) * (α 0 * α 3 - (ν : ℂ)) = 0 := by
    calc
      (α 0 * α 1 - (ν : ℂ)) * (α 0 * α 2 - (ν : ℂ)) * (α 0 * α 3 - (ν : ℂ)) =
          (α 0 ^ 2 + (ν : ℂ)) * (α 0 * α 1 * α 2 * α 3 - (ν : ℂ) ^ 2) +
            (ν : ℂ) * α 0 * ((ν : ℂ) * (α 0 + α 1 + α 2 + α 3) -
              (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3)) := by
        ring
      _ = 0 := by
        rw [he4, he3]
        ring
  rcases mul_eq_zero.mp hprod_zero with h012 | h03
  · rcases mul_eq_zero.mp h012 with h01 | h02
    · have hp01 : α 0 * α 1 = (ν : ℂ) := sub_eq_zero.mp h01
      have hp23 : α 2 * α 3 = (ν : ℂ) := by
        apply mul_left_cancel₀ ν.ne_zero
        calc
          (ν : ℂ) * (α 2 * α 3) = (α 0 * α 1) * (α 2 * α 3) := by rw [hp01]
          _ = α 0 * α 1 * α 2 * α 3 := by ring
          _ = (ν : ℂ) ^ 2 := he4
          _ = (ν : ℂ) * (ν : ℂ) := sq (ν : ℂ)
      refine satake_of_reordered hB ![α 0, α 2, α 3, α 1] ?_ ?_ ?_
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        change α 0 * α 1 = α 2 * α 3
        rw [hp01, hp23]
      · exact forall_fin_four (hα_norm 0) (hα_norm 2) (hα_norm 3) (hα_norm 1)
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        change M.trace = α 0 + α 2 + α 3 + α 1
        rw [htr]
        ring
    · have hp02 : α 0 * α 2 = (ν : ℂ) := sub_eq_zero.mp h02
      have hp13 : α 1 * α 3 = (ν : ℂ) := by
        apply mul_left_cancel₀ ν.ne_zero
        calc
          (ν : ℂ) * (α 1 * α 3) = (α 0 * α 2) * (α 1 * α 3) := by rw [hp02]
          _ = α 0 * α 1 * α 2 * α 3 := by ring
          _ = (ν : ℂ) ^ 2 := he4
          _ = (ν : ℂ) * (ν : ℂ) := sq (ν : ℂ)
      refine satake_of_reordered hB ![α 0, α 1, α 3, α 2] ?_ ?_ ?_
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        change α 0 * α 2 = α 1 * α 3
        rw [hp02, hp13]
      · exact forall_fin_four (hα_norm 0) (hα_norm 1) (hα_norm 3) (hα_norm 2)
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        change M.trace = α 0 + α 1 + α 3 + α 2
        rw [htr]
        ring
  · have hp03 : α 0 * α 3 = (ν : ℂ) := sub_eq_zero.mp h03
    have hp12 : α 1 * α 2 = (ν : ℂ) := by
      apply mul_left_cancel₀ ν.ne_zero
      calc
        (ν : ℂ) * (α 1 * α 2) = (α 0 * α 3) * (α 1 * α 2) := by rw [hp03]
        _ = α 0 * α 1 * α 2 * α 3 := by ring
        _ = (ν : ℂ) ^ 2 := he4
        _ = (ν : ℂ) * (ν : ℂ) := sq (ν : ℂ)
    refine satake_of_reordered hB α ?_ hα_norm ?_
    · rw [hp03, hp12]
    · exact htr

/-- Pfaffian determinant $\det M = \nu^2$, palindromic degree-$4$ spinor characteristic polynomial
over commutative rings, and complex unit-circle Satake pairing $\beta_0 \beta_3 = \beta_1 \beta_2$
for $4 \times 4$ symplectic similitudes. -/
theorem symplectic_spinor_charpoly_and_unitSatake :
    (∀ {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) (ν : Rˣ),
      IsSymplecticSimilitude4 M (ν : R) →
        M.det = (ν : R) ^ 2 ∧
        M.charpoly =
          Polynomial.X ^ 4 - Polynomial.C M.trace * Polynomial.X ^ 3 +
            Polynomial.C (exteriorTrace2 M) * Polynomial.X ^ 2 -
            Polynomial.C ((ν : R) * M.trace) * Polynomial.X +
            Polynomial.C ((ν : R) ^ 2)) ∧
    (∀ {B : ℝ}, 0 < B →
      ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (ν : ℂˣ) (α : Fin 4 → ℂ),
        IsSymplecticSimilitude4 M (ν : ℂ) →
        M.charpoly = ∏ idx : Fin 4, (Polynomial.X - Polynomial.C (α idx)) →
        (∀ idx : Fin 4, ‖α idx‖ = B) →
        ∃ β : Fin 4 → ℂ,
          IsUnitSatakeQuadruple β ∧ M.trace = (B : ℂ) * ∑ idx : Fin 4, β idx) :=
  ⟨fun M ν hM ↦
      ⟨det_eq_sq_of_symplecticSimilitude4 M hM, charpoly_eq_of_symplecticSimilitude4 M ν hM⟩,
    fun hB M ν α hsymp hchar hα_norm ↦
      satakeQuadruple_of_symplecticSimilitude4 hB M ν α hsymp hchar hα_norm⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly

end

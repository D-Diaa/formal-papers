/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.AscentDescent
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
import PaperLib.LinearAlgebra.Matrix.GroupInverse
import PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge.RangeKernelProjection
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-!
# Drazin Inverse Uniqueness, Fitting Splittings, and Index-1 Group-Inverse Rank Criterion

This module develops the Fitting core–nilpotent decomposition of linear endomorphisms together with
Drazin inverse uniqueness and the index-1 group-inverse rank criterion:

1. **Core and nilpotent parts of an endomorphism**: `PaperLib.LinearAlgebra.Projection.corePartEnd`
   (`A * drazinInverse A * A`) and `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd`
   (`A - corePartEnd A`), together with their algebraic laws (`corePartEnd_add_nilpotentPartEnd`,
   `isGroupInvertible_corePartEnd`, `drazinInverse_corePartEnd`,
   `corePartEnd_mul_nilpotentPartEnd`, `nilpotentPartEnd_mul_corePartEnd`,
   `isNilpotent_nilpotentPartEnd`) and specializations to group-invertible and nilpotent operators.
2. **Drazin inverse uniqueness and Fitting–core–nilpotent splitting**: existence and uniqueness of
   `drazinInverse A`, the Fitting splitting `ker (A ^ d) ⊕ range (A ^ d)` with nilpotent kernel
   restriction and bijective range restriction, and the unique orthogonal core–nilpotent
   decomposition `A = corePartEnd A + nilpotentPartEnd A` under finite ascent and descent
   (`drazinInverse_fittingCoreNilpotent_unique_of_ascent_descent`) and over finite-dimensional
   vector spaces over division rings (`drazinInverse_fittingCoreNilpotent_unique`).
3. **Index-1 group-inverse criteria**: direct-sum complementarity `IsCompl (ker A) (range A)`
   (`groupInverse_exists_iff_isCompl_ker_range`), the finite-dimensional rank stabilization
   criterion `finrank K (range A) = finrank K (range (A ^ 2))`
   (`groupInverse_exists_iff_rankEqRankSq`, `groupInverse_exists_iff_rankEqRankSq_and_isCompl`),
   and the square-matrix equivalence over arbitrary fields
   (`groupInverse_exists_matrix_iff_rankEqRankSq`).

## Main definitions

* `PaperLib.LinearAlgebra.Projection.corePartEnd`: core part `A * drazinInverse A * A` of an
  endomorphism `A : Module.End R E`.
* `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd`: nilpotent part `A - corePartEnd A` of an
  endomorphism `A : Module.End R E`.

## Main results

* `PaperLib.LinearAlgebra.Projection.corePartEnd_def`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_def`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_apply`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_apply`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_zero`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_one`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_zero`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_one`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_add_nilpotentPartEnd`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_add_corePartEnd`.
* `PaperLib.LinearAlgebra.Projection.isDrazinInverseOf_corePartEnd_drazinInverse`,
  `PaperLib.LinearAlgebra.Projection.isGroupInvertible_corePartEnd`,
  `PaperLib.LinearAlgebra.Projection.drazinInverse_corePartEnd`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_corePartEnd`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_mul_nilpotentPartEnd`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_mul_corePartEnd`,
  `PaperLib.LinearAlgebra.Projection.isNilpotent_nilpotentPartEnd`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_eq_self_of_isGroupInvertible`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_eq_zero_of_isGroupInvertible`,
  `PaperLib.LinearAlgebra.Projection.corePartEnd_eq_zero_of_isNilpotent`,
  `PaperLib.LinearAlgebra.Projection.nilpotentPartEnd_eq_self_of_isNilpotent`,
  `PaperLib.LinearAlgebra.Projection.eq_corePartEnd_and_nilpotentPartEnd_of_coreNilpotent`,
  `PaperLib.LinearAlgebra.Projection.existsUnique_coreNilpotent_of_isDrazinInvertible`.
* `PaperLib.LinearAlgebra.Projection.drazinInverse_fittingCoreNilpotent_unique_of_ascent_descent`,
  `PaperLib.LinearAlgebra.Projection.drazinInverse_fittingCoreNilpotent_unique`: Drazin uniqueness,
  Fitting splitting, and unique core–nilpotent decomposition.
* `PaperLib.LinearAlgebra.Projection.groupInverse_exists_iff_isCompl_ker_range`,
  `PaperLib.LinearAlgebra.Projection.groupInverse_exists_iff_rankEqRankSq`,
  `PaperLib.LinearAlgebra.Projection.groupInverse_exists_iff_rankEqRankSq_and_isCompl`,
  `PaperLib.LinearAlgebra.Projection.groupInverse_exists_matrix_iff_rankEqRankSq`: operator and
  matrix group-inverse criteria.

## References

* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, Ch. 4, ISBN 978-0-387-00293-4.
* [S. Lang, *Algebra*][serge_lang_algebra], 3rd ed., Springer, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

Drazin inverse, group inverse, Fitting decomposition, core-nilpotent decomposition, ascent, descent
-/

public section
noncomputable section

namespace PaperLib.LinearAlgebra.Projection

/-! ### Section 1: Core–nilpotent decomposition and Drazin uniqueness -/

section DrazinCoreNilpotent

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Core part `A * drazinInverse A * A` of an endomorphism `A : Module.End R E`. -/
def corePartEnd (A : Module.End R E) : Module.End R E := A * drazinInverse A * A

/-- Nilpotent part `A - corePartEnd A` of an endomorphism `A : Module.End R E`. -/
def nilpotentPartEnd (A : Module.End R E) : Module.End R E := A - corePartEnd A

/-- Definitional formula for `corePartEnd`. -/
theorem corePartEnd_def (A : Module.End R E) : corePartEnd A = A * drazinInverse A * A := by rfl

/-- Definitional formula for `nilpotentPartEnd`. -/
theorem nilpotentPartEnd_def (A : Module.End R E) : nilpotentPartEnd A = A - corePartEnd A := by rfl

/-- Pointwise evaluation of `corePartEnd`. -/
theorem corePartEnd_apply (A : Module.End R E) (x : E) :
    corePartEnd A x = A (drazinInverse A (A x)) := by rfl

/-- Pointwise evaluation of `nilpotentPartEnd`. -/
theorem nilpotentPartEnd_apply (A : Module.End R E) (x : E) :
    nilpotentPartEnd A x = A x - corePartEnd A x := by rfl

/-- Core part of the zero endomorphism is zero. -/
@[simp] theorem corePartEnd_zero : corePartEnd (0 : Module.End R E) = 0 := by
  rw [corePartEnd_def, drazinInverse_zero, mul_zero]

/-- Core part of the identity endomorphism is the identity. -/
@[simp] theorem corePartEnd_one : corePartEnd (1 : Module.End R E) = 1 := by
  rw [corePartEnd_def, drazinInverse_one, mul_one, one_mul]

/-- Nilpotent part of the zero endomorphism is zero. -/
@[simp] theorem nilpotentPartEnd_zero : nilpotentPartEnd (0 : Module.End R E) = 0 := by
  rw [nilpotentPartEnd_def, corePartEnd_zero, sub_zero]

/-- Nilpotent part of the identity endomorphism is zero. -/
@[simp] theorem nilpotentPartEnd_one : nilpotentPartEnd (1 : Module.End R E) = 0 := by
  rw [nilpotentPartEnd_def, corePartEnd_one, sub_self]

/-- Additive recovery `corePartEnd A + nilpotentPartEnd A = A`. -/
@[simp] theorem corePartEnd_add_nilpotentPartEnd (A : Module.End R E) :
    corePartEnd A + nilpotentPartEnd A = A :=
  add_sub_cancel (corePartEnd A) A

/-- Additive recovery `nilpotentPartEnd A + corePartEnd A = A`. -/
theorem nilpotentPartEnd_add_corePartEnd (A : Module.End R E) :
    nilpotentPartEnd A + corePartEnd A = A :=
  sub_add_cancel A (corePartEnd A)

private lemma corePartEnd_mul_drazinInverse (A : Module.End R E) :
    corePartEnd A * drazinInverse A = A * drazinInverse A := by
  rw [corePartEnd_def, mul_assoc A (drazinInverse A) A,
    mul_assoc A (drazinInverse A * A) (drazinInverse A), drazinInverse_mul_self A]

private lemma drazinInverse_mul_corePartEnd (A : Module.End R E) :
    drazinInverse A * corePartEnd A = drazinInverse A * A := by
  rw [corePartEnd_def, ← mul_assoc (drazinInverse A) (A * drazinInverse A) A,
    ← mul_assoc (drazinInverse A) A (drazinInverse A), drazinInverse_mul_self A]

/-- Unconditionally, `drazinInverse A` is a group inverse (index-`1` Drazin inverse) of
`corePartEnd A`. -/
theorem isDrazinInverseOf_corePartEnd_drazinInverse (A : Module.End R E) :
    IsDrazinInverseOf (corePartEnd A) (drazinInverse A) 1 := by
  have hcomm := commute_drazinInverse A
  have hCX := corePartEnd_mul_drazinInverse A
  have hXC := drazinInverse_mul_corePartEnd A
  refine isDrazinInverseOf_iff.mpr ⟨hCX.trans (hcomm.eq.trans hXC.symm), ?_, ?_⟩
  · rw [hXC, drazinInverse_mul_self A]
  · rw [pow_one, mul_assoc (corePartEnd A) (drazinInverse A) (corePartEnd A), hXC, ← mul_assoc, hCX,
      ← corePartEnd_def]

/-- Unconditionally, `corePartEnd A` is group invertible for every `A : Module.End R E`. -/
theorem isGroupInvertible_corePartEnd (A : Module.End R E) :
    IsGroupInvertible (corePartEnd A) :=
  ⟨drazinInverse A, isDrazinInverseOf_corePartEnd_drazinInverse A⟩

/-- Unconditionally, `drazinInverse (corePartEnd A) = drazinInverse A`. -/
@[simp] theorem drazinInverse_corePartEnd (A : Module.End R E) :
    drazinInverse (corePartEnd A) = drazinInverse A :=
  (isDrazinInverseOf_corePartEnd_drazinInverse A).eq_drazinInverse.symm

private lemma corePartEnd_mul_self (A : Module.End R E) :
    corePartEnd A * corePartEnd A = corePartEnd A * A := by
  calc corePartEnd A * corePartEnd A
      = corePartEnd A * (A * drazinInverse A * A) := by nth_rw 2 [corePartEnd_def]
    _ = corePartEnd A * (drazinInverse A * A * A) := by rw [(commute_drazinInverse A).eq]
    _ = (corePartEnd A * drazinInverse A) * A * A := by simp only [mul_assoc]
    _ = (A * drazinInverse A) * A * A := by rw [corePartEnd_mul_drazinInverse A]
    _ = corePartEnd A * A := by rw [← corePartEnd_def]

private lemma self_mul_corePartEnd (A : Module.End R E) :
    corePartEnd A * corePartEnd A = A * corePartEnd A := by
  calc corePartEnd A * corePartEnd A
      = (A * drazinInverse A * A) * corePartEnd A := by nth_rw 1 [corePartEnd_def]
    _ = A * (A * drazinInverse A) * corePartEnd A := by
        rw [mul_assoc A (drazinInverse A) A, ← (commute_drazinInverse A).eq]
    _ = A * A * (drazinInverse A * corePartEnd A) := by simp only [mul_assoc]
    _ = A * A * (drazinInverse A * A) := by rw [drazinInverse_mul_corePartEnd A]
    _ = A * (A * drazinInverse A * A) := by
        rw [mul_assoc A A, ← mul_assoc A (drazinInverse A) A]
    _ = A * corePartEnd A := by rw [← corePartEnd_def]

/-- Right orthogonality `corePartEnd A * nilpotentPartEnd A = 0`. -/
theorem corePartEnd_mul_nilpotentPartEnd (A : Module.End R E) :
    corePartEnd A * nilpotentPartEnd A = 0 := by
  rw [nilpotentPartEnd_def, mul_sub, corePartEnd_mul_self A, sub_self]

/-- Left orthogonality `nilpotentPartEnd A * corePartEnd A = 0`. -/
theorem nilpotentPartEnd_mul_corePartEnd (A : Module.End R E) :
    nilpotentPartEnd A * corePartEnd A = 0 := by
  rw [nilpotentPartEnd_def, sub_mul, self_mul_corePartEnd A, sub_self]

private lemma nilpotentPartEnd_eq_sub_sq_mul_drazinInverse (A : Module.End R E) :
    nilpotentPartEnd A = A - A ^ 2 * drazinInverse A := by
  rw [nilpotentPartEnd_def, corePartEnd_def]
  congr 1
  rw [mul_assoc A (drazinInverse A) A, ← (commute_drazinInverse A).eq, ← mul_assoc, ← sq]

/-- If `A : Module.End R E` is Drazin invertible, then `nilpotentPartEnd A` is nilpotent. -/
theorem isNilpotent_nilpotentPartEnd {A : Module.End R E} (hA : IsDrazinInvertible A) :
    IsNilpotent (nilpotentPartEnd A) := by
  refine ⟨max (drazinIndex A) 1, ?_⟩
  rw [nilpotentPartEnd_eq_sub_sq_mul_drazinInverse]
  exact hA.sub_sq_mul_drazinInverse_pow_max_drazinIndex_one

/-- For a group-invertible endomorphism `A`, `corePartEnd A = A`. -/
theorem corePartEnd_eq_self_of_isGroupInvertible {A : Module.End R E} (hA : IsGroupInvertible A) :
    corePartEnd A = A := by
  obtain ⟨X, hX⟩ := hA
  rw [corePartEnd_def, ← hX.eq_drazinInverse]
  simpa [pow_one] using hX.pow_mul_self

/-- For a group-invertible endomorphism `A`, `nilpotentPartEnd A = 0`. -/
theorem nilpotentPartEnd_eq_zero_of_isGroupInvertible {A : Module.End R E}
    (hA : IsGroupInvertible A) : nilpotentPartEnd A = 0 := by
  rw [nilpotentPartEnd_def, corePartEnd_eq_self_of_isGroupInvertible hA, sub_self]

/-- Idempotence of the core part operator: `corePartEnd (corePartEnd A) = corePartEnd A`. -/
@[simp] theorem corePartEnd_corePartEnd (A : Module.End R E) :
    corePartEnd (corePartEnd A) = corePartEnd A :=
  corePartEnd_eq_self_of_isGroupInvertible (isGroupInvertible_corePartEnd A)

/-- For a nilpotent endomorphism `A`, `corePartEnd A = 0`. -/
theorem corePartEnd_eq_zero_of_isNilpotent {A : Module.End R E} (hA : IsNilpotent A) :
    corePartEnd A = 0 := by
  rw [corePartEnd_def, drazinInverse_of_isNilpotent hA, mul_zero, zero_mul]

/-- For a nilpotent endomorphism `A`, `nilpotentPartEnd A = A`. -/
theorem nilpotentPartEnd_eq_self_of_isNilpotent {A : Module.End R E} (hA : IsNilpotent A) :
    nilpotentPartEnd A = A := by
  rw [nilpotentPartEnd_def, corePartEnd_eq_zero_of_isNilpotent hA, sub_zero]

private lemma ring_add_pow_of_mul_eq_zero {S : Type*} [Semiring S] {x y : S}
    (hxy : x * y = 0) (hyx : y * x = 0) {m : ℕ} (hm : 1 ≤ m) :
    (x + y) ^ m = x ^ m + y ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x + y) (k + 1), ih (Nat.succ_pos k), add_mul, mul_add, mul_add,
      show x ^ (k + 1) * y = 0 by rw [pow_succ, mul_assoc, hxy, mul_zero],
      show y ^ (k + 1) * x = 0 by rw [pow_succ, mul_assoc, hyx, mul_zero],
      add_zero, zero_add, ← pow_succ, ← pow_succ]

/-- **Uniqueness of the orthogonal core–nilpotent decomposition**: if `A = C' + N'` with `C'`
group invertible, `N'` nilpotent, and `C' * N' = N' * C' = 0`, then `C' = corePartEnd A` and
`N' = nilpotentPartEnd A`. -/
theorem eq_corePartEnd_and_nilpotentPartEnd_of_coreNilpotent {A C' N' : Module.End R E}
    (hC' : IsGroupInvertible C') (hN' : IsNilpotent N') (hsum : A = C' + N')
    (hCN' : C' * N' = 0) (hNC' : N' * C' = 0) :
    C' = corePartEnd A ∧ N' = nilpotentPartEnd A := by
  obtain ⟨X', hC'X'⟩ := isGroupInvertible_iff.mp hC'
  have hC'X'C' : C' * X' * C' = C' := by simpa [pow_one] using hC'X'.pow_mul_self
  have hX'C'X' := hC'X'.mul_self
  have hcommC' := hC'X'.commute
  have hX'N' : X' * N' = 0 := by
    rw [← hX'C'X', mul_assoc X' C' X', hcommC'.eq]
    simp only [mul_assoc, hCN', mul_zero]
  have hN'X' : N' * X' = 0 := by
    rw [← hX'C'X', ← hcommC'.eq, ← mul_assoc N', ← mul_assoc N' C', hNC', zero_mul, zero_mul]
  have hAX' : A * X' = C' * X' := by rw [hsum, add_mul, hN'X', add_zero]
  have hX'A : X' * A = X' * C' := by rw [hsum, mul_add, hX'N', add_zero]
  obtain ⟨k, hk⟩ := hN'
  have hNm : N' ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  have hA_p1 : A ^ (k + 1) = C' ^ (k + 1) := by
    rw [hsum, ring_add_pow_of_mul_eq_zero hCN' hNC' (Nat.succ_pos k), hNm, add_zero]
  have hA_p2 : A ^ (k + 2) = C' ^ (k + 2) := by
    rw [hsum, ring_add_pow_of_mul_eq_zero hCN' hNC' (Nat.succ_pos (k + 1)),
      pow_succ N' (k + 1), hNm, zero_mul, add_zero]
  have hX'eq : X' = drazinInverse A := (isDrazinInverseOf_iff_pow_succ_mul.mpr
    ⟨hAX'.trans (hcommC'.eq.trans hX'A.symm), by rw [hX'A, hX'C'X'],
      by rw [hA_p2, hA_p1, hC'X'.pow_succ_mul_eq_pow (Nat.succ_pos k)]⟩).eq_drazinInverse
  have hC'eq : C' = corePartEnd A := by
    rw [corePartEnd_def, ← hX'eq]
    nth_rw 2 [hsum]
    rw [mul_add (A * X'), mul_assoc A X' N', hX'N', mul_zero, add_zero, hAX', hC'X'C']
  exact ⟨hC'eq, by rw [nilpotentPartEnd_def, ← hC'eq, hsum, add_sub_cancel_left]⟩

/-- For any Drazin-invertible endomorphism `A : Module.End R E`,
`(corePartEnd A, nilpotentPartEnd A)` is the unique orthogonal core–nilpotent decomposition of
`A`. -/
theorem existsUnique_coreNilpotent_of_isDrazinInvertible {A : Module.End R E}
    (hA : IsDrazinInvertible A) :
    ∃! p : Module.End R E × Module.End R E,
      IsGroupInvertible p.1 ∧ IsNilpotent p.2 ∧ A = p.1 + p.2 ∧
        p.1 * p.2 = 0 ∧ p.2 * p.1 = 0 :=
  ⟨(corePartEnd A, nilpotentPartEnd A),
    ⟨isGroupInvertible_corePartEnd A, isNilpotent_nilpotentPartEnd hA,
      (corePartEnd_add_nilpotentPartEnd A).symm, corePartEnd_mul_nilpotentPartEnd A,
      nilpotentPartEnd_mul_corePartEnd A⟩,
    fun _ ⟨hp1, hp2, hsum, h12, h21⟩ ↦
      have h := eq_corePartEnd_and_nilpotentPartEnd_of_coreNilpotent hp1 hp2 hsum h12 h21
      Prod.ext h.1 h.2⟩

/-- **Fitting–Drazin uniqueness and core–nilpotent decomposition under finite ascent/descent**:
Uniqueness of `drazinInverse A`, Fitting splitting `ker (A ^ d) ⊕ range (A ^ d)`, and unique
core–nilpotent decomposition `A = corePartEnd A + nilpotentPartEnd A`. -/
theorem drazinInverse_fittingCoreNilpotent_unique_of_ascent_descent {A : Module.End R E}
    (ha : Module.End.HasFiniteAscent A) (hd : Module.End.HasFiniteDescent A) :
    IsDrazinInvertible A ∧
    (∃! D : Module.End R E,
      A ^ (drazinIndex A + 1) * D = A ^ drazinIndex A ∧ D * A * D = D ∧ A * D = D * A) ∧
    (∀ (D : Module.End R E) (k : ℕ),
      A ^ (k + 1) * D = A ^ k → D * A * D = D → A * D = D * A → D = drazinInverse A) ∧
    (A ^ (drazinIndex A + 1) * drazinInverse A = A ^ drazinIndex A ∧
      drazinInverse A * A * drazinInverse A = drazinInverse A ∧
      A * drazinInverse A = drazinInverse A * A) ∧
    IsCompl (LinearMap.ker (A ^ drazinIndex A)) (LinearMap.range (A ^ drazinIndex A)) ∧
    (A.restrict (A.mapsTo_ker_pow (drazinIndex A)) :
      Module.End R (LinearMap.ker (A ^ drazinIndex A))) ^ drazinIndex A = 0 ∧
    Function.Bijective (A.restrict (A.mapsTo_range_pow (drazinIndex A))) ∧
    (∃! p : Module.End R E × Module.End R E,
      IsGroupInvertible p.1 ∧ IsNilpotent p.2 ∧ A = p.1 + p.2 ∧ p.1 * p.2 = 0 ∧ p.2 * p.1 = 0) ∧
    (IsGroupInvertible (corePartEnd A) ∧ IsNilpotent (nilpotentPartEnd A) ∧
      A = corePartEnd A + nilpotentPartEnd A ∧
      corePartEnd A * nilpotentPartEnd A = 0 ∧ nilpotentPartEnd A * corePartEnd A = 0) := by
  have hD := Module.End.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr ⟨ha, hd⟩
  have hd_idx := Module.End.drazinIndex_eq_toNat_ascent hD
  have h_spec := hD.isDrazinInverseOf_drazinInverse
  have h_eqs : A ^ (drazinIndex A + 1) * drazinInverse A = A ^ drazinIndex A ∧
      drazinInverse A * A * drazinInverse A = drazinInverse A ∧
      A * drazinInverse A = drazinInverse A * A :=
    ⟨h_spec.pow_succ_mul_eq_pow le_rfl, h_spec.mul_self, h_spec.commute.eq⟩
  have h_uniq : ∀ (D : Module.End R E) (k : ℕ),
      A ^ (k + 1) * D = A ^ k → D * A * D = D → A * D = D * A → D = drazinInverse A :=
    fun _ _ h1 h2 h3 ↦ (isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨h3, h2, h1⟩).eq_drazinInverse
  refine ⟨hD, ⟨drazinInverse A, h_eqs, fun D ⟨h1, h2, h3⟩ ↦ h_uniq D (drazinIndex A) h1 h2 h3⟩,
    h_uniq, h_eqs, Module.End.isCompl_ker_pow_drazinIndex_range_pow_drazinIndex hD,
    by rw [hd_idx]; exact Module.End.pow_restrict_ker_pow_toNat_ascent_eq_zero,
    by rw [hd_idx]; exact A.bijective_restrict_range_pow_of_stable A.ascent.toNat
        ha.ker_pow_toNat_ascent_succ_eq
        (Module.End.toNat_ascent_eq_toNat_descent ha hd ▸ hd.range_pow_toNat_descent_succ_eq),
    existsUnique_coreNilpotent_of_isDrazinInvertible hD,
    ⟨isGroupInvertible_corePartEnd A, isNilpotent_nilpotentPartEnd hD,
      (corePartEnd_add_nilpotentPartEnd A).symm, corePartEnd_mul_nilpotentPartEnd A,
      nilpotentPartEnd_mul_corePartEnd A⟩⟩

/-- **Fitting–Drazin uniqueness and core–nilpotent decomposition on finite-dimensional spaces**:
Every `A : Module.End K V` over a division ring `K` is Drazin invertible with Fitting splitting
`ker (A ^ d) ⊕ range (A ^ d)` and unique decomposition `A = corePartEnd A + nilpotentPartEnd A`. -/
theorem drazinInverse_fittingCoreNilpotent_unique
    {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Module.End K V) :
    IsDrazinInvertible A ∧
    (∃! D : Module.End K V,
      A ^ (drazinIndex A + 1) * D = A ^ drazinIndex A ∧ D * A * D = D ∧ A * D = D * A) ∧
    (∀ (D : Module.End K V) (k : ℕ),
      A ^ (k + 1) * D = A ^ k → D * A * D = D → A * D = D * A → D = drazinInverse A) ∧
    (A ^ (drazinIndex A + 1) * drazinInverse A = A ^ drazinIndex A ∧
      drazinInverse A * A * drazinInverse A = drazinInverse A ∧
      A * drazinInverse A = drazinInverse A * A) ∧
    IsCompl (LinearMap.ker (A ^ drazinIndex A)) (LinearMap.range (A ^ drazinIndex A)) ∧
    (A.restrict (A.mapsTo_ker_pow (drazinIndex A)) :
      Module.End K (LinearMap.ker (A ^ drazinIndex A))) ^ drazinIndex A = 0 ∧
    Function.Bijective (A.restrict (A.mapsTo_range_pow (drazinIndex A))) ∧
    (∃! p : Module.End K V × Module.End K V,
      IsGroupInvertible p.1 ∧ IsNilpotent p.2 ∧ A = p.1 + p.2 ∧ p.1 * p.2 = 0 ∧ p.2 * p.1 = 0) ∧
    (IsGroupInvertible (corePartEnd A) ∧ IsNilpotent (nilpotentPartEnd A) ∧
      A = corePartEnd A + nilpotentPartEnd A ∧
      corePartEnd A * nilpotentPartEnd A = 0 ∧ nilpotentPartEnd A * corePartEnd A = 0) :=
  drazinInverse_fittingCoreNilpotent_unique_of_ascent_descent
    (Module.End.hasFiniteAscent_of_isNoetherian A) (Module.End.hasFiniteDescent_of_isArtinian A)

end DrazinCoreNilpotent

/-! ### Section 2: Index-1 Group-Inverse Criterion and Witnesses -/

section GroupInverseRankCriterion

/-- **Group-inverse direct-sum criterion**: Over any ring `R`, `A : Module.End R E` is group
invertible if and only if `ker A` and `range A` are complementary submodules of `E`. -/
theorem groupInverse_exists_iff_isCompl_ker_range {R E : Type*} [Ring R]
    [AddCommGroup E] [Module R E] (A : Module.End R E) :
    IsGroupInvertible A ↔ IsCompl (LinearMap.ker A) (LinearMap.range A) :=
  Module.End.isGroupInvertible_iff_isCompl_ker_range

/-- **Index-1 group-inverse rank criterion**: Over any division ring `K`, an endomorphism
`A : Module.End K V` of a finite-dimensional vector space `V` is group invertible if and only if
`Module.finrank K (LinearMap.range A) = Module.finrank K (LinearMap.range (A ^ 2))`. -/
theorem groupInverse_exists_iff_rankEqRankSq {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : Module.End K V) :
    IsGroupInvertible A ↔
      Module.finrank K (LinearMap.range A) = Module.finrank K (LinearMap.range (A ^ 2)) := by
  have ha := Module.End.hasFiniteAscent_of_isNoetherian A
  have hd := Module.End.hasFiniteDescent_of_isArtinian A
  rw [Module.End.isGroupInvertible_iff_ascent_le_one_and_descent_le_one,
    Module.End.ascent_eq_descent ha hd, and_self,
    show A.descent ≤ 1 ↔ LinearMap.range A = LinearMap.range (A ^ 2) by
      simpa only [Nat.cast_one, Module.End.hasDescentAt_iff, pow_one] using
        Module.End.descent_le_natCast_iff A 1]
  exact ⟨fun heq ↦ by rw [heq], fun hfin ↦ (Submodule.eq_of_le_of_finrank_eq
    (by simpa [pow_one] using LinearMap.range_pow_succ_le A 1) hfin.symm).symm⟩

/-- Equivalence of group invertibility, rank stabilization `rk(A) = rk(A ^ 2)`, complementary
Fitting splitting `IsCompl (ker A) (range A)`, and index-1 kernel/range stabilization. -/
theorem groupInverse_exists_iff_rankEqRankSq_and_isCompl {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (A : Module.End K V) :
    (IsGroupInvertible A ↔
        Module.finrank K (LinearMap.range A) = Module.finrank K (LinearMap.range (A ^ 2))) ∧
    (IsGroupInvertible A ↔ IsCompl (LinearMap.ker A) (LinearMap.range A)) ∧
    (IsGroupInvertible A ↔
        LinearMap.ker (A ^ 2) = LinearMap.ker A ∧ LinearMap.range (A ^ 2) = LinearMap.range A) :=
  ⟨groupInverse_exists_iff_rankEqRankSq A, groupInverse_exists_iff_isCompl_ker_range A,
   Module.End.isGroupInvertible_iff_ker_sq_eq_and_range_sq_eq⟩

open PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge in
/-- **Matrix group-inverse criterion**: Over any field `K`, a square matrix `M : Matrix n n K` is
group invertible if and only if `M.rank = (M ^ 2).rank`, and if and only if
`IsCompl (LinearMap.ker M.mulVecLin) (LinearMap.range M.mulVecLin)`. -/
theorem groupInverse_exists_matrix_iff_rankEqRankSq {K n : Type*} [Field K]
    [Fintype n] [DecidableEq n] (M : Matrix n n K) :
    (IsGroupInvertible M ↔ M.rank = (M ^ 2).rank) ∧
    (IsGroupInvertible M ↔ IsCompl (LinearMap.ker M.mulVecLin) (LinearMap.range M.mulVecLin)) :=
  ⟨Matrix.isGroupInvertible_iff_rank_eq_rank_pow_two,
   isGroupInvertible_matrix_iff_isCompl_range_ker.trans isCompl_comm⟩

end GroupInverseRankCriterion

section DrazinGroupWitnesses

private lemma drazinIndex_eq_two_of_not_group {S : Type*} [Ring S] {a d : S}
    (had : IsDrazinInverseOf a d 2) (hng : ¬ IsGroupInvertible a) : drazinIndex a = 2 :=
  le_antisymm had.drazinIndex_le (by
    by_contra hlt
    exact hng (isGroupInvertible_iff.mpr ⟨drazinInverse a,
      (IsDrazinInvertible.isDrazinInverseOf_drazinInverse ⟨d, 2, had⟩).mono (by omega)⟩))

private lemma end_ne_of_apply_coord {K n : Type*} [Field K] {f : Module.End K (n → K)}
    (v : n → K) (i : n) (h : f v i ≠ 0) : f ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; rfl)

private lemma fin2_range_eq_span_e0 {K : Type*} [Field K] (M : Matrix (Fin 2) (Fin 2) K)
    (h1 : ∀ x : Fin 2 → K, ∃ c : K, M.mulVec x = c • ![1, 0])
    (h2 : ∃ v : Fin 2 → K, M.mulVec v = ![1, 0]) :
    LinearMap.range M.mulVecLin = Submodule.span K ({![1, 0]} : Set (Fin 2 → K)) :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact (h1 x).elim fun c hc ↦
      Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩)
    (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr h2)

-- Non-vacuity and separation witness: `diag(1) ⊕ J₂(0)` on `Fin 3 → K` (Drazin index `2`,
-- nontrivial core–nilpotent splitting) and `J₂(0)` on `Fin 2 → K` (pure nilpotent of index `2`).
open PaperLib.LinearAlgebra.Projection.GeneralizedInverseBridge in
example (K : Type*) [Field K] :
    let A : Module.End K (Fin 3 → K) :=
      (Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]).mulVecLin
    let D : Module.End K (Fin 3 → K) :=
      (Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]).mulVecLin
    let N : Module.End K (Fin 2 → K) :=
      (Matrix.of ![![0, 1], ![0, 0]]).mulVecLin
    (A ≠ 0 ∧ ¬ IsNilpotent A ∧ ¬ IsGroupInvertible A ∧
      IsDrazinInvertible A ∧ drazinIndex A = 2 ∧
      drazinInverse A = D ∧ corePartEnd A = D ∧ nilpotentPartEnd A = A - D ∧
      corePartEnd A ≠ 0 ∧ nilpotentPartEnd A ≠ 0 ∧
      corePartEnd A * nilpotentPartEnd A = 0 ∧
      nilpotentPartEnd A ^ 2 = 0 ∧ IsGroupInvertible (corePartEnd A)) ∧
    (N ≠ 0 ∧ N ^ 2 = 0 ∧ IsDrazinInvertible N ∧ drazinIndex N = 2 ∧
      ¬ IsGroupInvertible N ∧ drazinInverse N = 0 ∧
      corePartEnd N = 0 ∧ nilpotentPartEnd N = N) := by
  intro A D N
  let A_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 0, 0]]
  have hA_fix : A ![1, 0, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hA_pow_fix (k : ℕ) : (A ^ k) ![1, 0, 0] = ![1, 0, 0] :=
    Nat.rec (motive := fun n ↦ (A ^ n) ![1, 0, 0] = ![1, 0, 0]) rfl (fun _ ih ↦ by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, hA_fix]) k
  let D_mat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]]
  have hAD := isDrazinInverseOf_mulVecLin_iff.mpr (by
    rw [isDrazinInverseOf_iff, Commute, SemiconjBy, sq]
    refine ⟨?_, ?_, ?_⟩ <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_mat, D_mat, Matrix.mul_apply, Fin.sum_univ_three]) : IsDrazinInverseOf A_mat D_mat 2)
  have hA_not_grp : ¬ IsGroupInvertible A := fun hgrp ↦ by
    obtain ⟨⟨U, hU⟩, -⟩ := (isGroupInvertible_mulVecLin_iff.trans
      isGroupInvertible_iff_exists_sq_mul_and_mul_sq).mp hgrp
    simpa [A_mat, sq, Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hU 1) 2
  have hA_inv : drazinInverse A = D := hAD.eq_drazinInverse.symm
  have hA_core : corePartEnd A = D := by
    rw [corePartEnd_def, hA_inv, show A = A_mat.mulVecLin from rfl,
      show D = D_mat.mulVecLin from rfl, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [A_mat, D_mat, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨-, -, -, -, -, -, -, -, hcore_grp, -, -, hCN, -⟩ :=
    drazinInverse_fittingCoreNilpotent_unique A
  let N_mat : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![0, 0]]
  have hN_ne : N ≠ 0 := end_ne_of_apply_coord ![0, 1] 0
    (by simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hN_sq : N ^ 2 = 0 := by
    rw [sq, Module.End.mul_eq_comp, show N = N_mat.mulVecLin from rfl, ← Matrix.mulVecLin_mul,
      show N_mat * N_mat = 0 by ext i j; fin_cases i <;> fin_cases j <;>
        simp [N_mat, Matrix.mul_apply, Fin.sum_univ_two], Matrix.mulVecLin_zero]
  have hN_drazin0 := IsDrazinInverseOf.zero_of_pow_eq_zero hN_sq
  have hN_not_grp : ¬ IsGroupInvertible N := fun hgrp ↦ by
    obtain ⟨X, hX⟩ := isGroupInvertible_iff.mp hgrp
    exact hN_ne (by simpa [hN_sq] using (hX.pow_succ_mul_eq_pow le_rfl).symm)
  have hN_inv : drazinInverse N = 0 := hN_drazin0.eq_drazinInverse.symm
  have hN_core : corePartEnd N = 0 := by rw [corePartEnd_def, hN_inv, mul_zero, zero_mul]
  exact ⟨⟨end_ne_of_apply_coord ![1, 0, 0] 0 (by rw [hA_fix]; simp), fun ⟨k, hk⟩ ↦
      end_ne_of_apply_coord ![1, 0, 0] 0 (by rw [hA_pow_fix k]; simp) hk, hA_not_grp, ⟨D, 2, hAD⟩,
      drazinIndex_eq_two_of_not_group hAD hA_not_grp, hA_inv, hA_core,
      by rw [nilpotentPartEnd_def, hA_core], end_ne_of_apply_coord ![1, 0, 0] 0 (by
        rw [hA_core]; simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_three]),
      end_ne_of_apply_coord ![0, 0, 1] 1 (by rw [nilpotentPartEnd_apply, hA_core]; simp [A, D]),
      hCN, (by
        rw [nilpotentPartEnd_def, hA_core, sq, Module.End.mul_eq_comp]
        ext v i
        fin_cases i <;> simp [A, D, dotProduct, Fin.sum_univ_three]),
      hcore_grp⟩, ⟨hN_ne, hN_sq, ⟨0, 2, hN_drazin0⟩, drazinIndex_eq_two_of_not_group hN_drazin0
      hN_not_grp, hN_not_grp, hN_inv, hN_core, by rw [nilpotentPartEnd_def, hN_core, sub_zero]⟩⟩

-- Concrete rank-1 singular group-invertible projection `![[1, 1], [0, 0]]` and rank-drop nilpotent
-- Jordan block `![[0, 1], [0, 0]]` over any field `K`.
example (K : Type*) [Field K] :
    let P : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 1], ![0, 0]]
    let N : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1], ![0, 0]]
    IsGroupInvertible P ∧ ¬ IsUnit P ∧ P.rank = 1 ∧ (P ^ 2).rank = 1 ∧
      IsCompl (LinearMap.ker P.mulVecLin) (LinearMap.range P.mulVecLin) ∧ drazinInverse P = P ∧
    ¬ IsGroupInvertible N ∧ N.rank = 1 ∧ (N ^ 2).rank = 0 ∧
      ¬ IsCompl (LinearMap.ker N.mulVecLin) (LinearMap.range N.mulVecLin) ∧
      LinearMap.ker N.mulVecLin = LinearMap.range N.mulVecLin ∧ drazinInverse N = 0 := by
  intro P N
  have hP_idem : IsIdempotentElem P := by
    rw [IsIdempotentElem]; ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_grp := hP_idem.isGroupInvertible
  have he0_ne : (![1, 0] : Fin 2 → K) ≠ 0 :=
    fun h0 ↦ one_ne_zero (α := K) (by simpa using congrFun h0 0)
  have hP_range := fin2_range_eq_span_e0 P (fun x ↦ ⟨x 0 + x 1, funext fun i ↦ by
      fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]⟩)
    ⟨![1, 0], by ext i; fin_cases i <;> simp [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hP_rank : P.rank = 1 := by rw [Matrix.rank, hP_range, finrank_span_singleton he0_ne]
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hN_sq_rank : (N ^ 2).rank = 0 := by simp [hN_sq]
  have hN_range := fin2_range_eq_span_e0 N (fun x ↦ ⟨x 1, funext fun i ↦ by
      fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two, smul_eq_mul]⟩)
    ⟨![0, 1], by ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hN_ker : LinearMap.ker N.mulVecLin = Submodule.span K ({![1, 0]} : Set (Fin 2 → K)) :=
    le_antisymm (fun x hx ↦ Submodule.mem_span_singleton.mpr ⟨x 0, funext fun i ↦ by
        have hx0 := congrFun (LinearMap.mem_ker.mp hx) 0
        simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx0
        fin_cases i <;> simp [hx0, smul_eq_mul]⟩)
      (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr (funext fun i ↦
        by fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two])))
  have hN_rank : N.rank = 1 := by rw [Matrix.rank, hN_range, finrank_span_singleton he0_ne]
  have hN_not_grp : ¬ IsGroupInvertible N := by
    rw [(groupInverse_exists_matrix_iff_rankEqRankSq N).1, hN_rank, hN_sq_rank]; omega
  exact ⟨hP_grp, fun hu ↦ ((Matrix.isUnit_iff_isUnit_det P).mp hu).ne_zero
      (by simp [P, Matrix.det_fin_two]), hP_rank, by rw [sq, hP_idem.eq, hP_rank],
    (groupInverse_exists_matrix_iff_rankEqRankSq P).2.mp hP_grp, hP_idem.drazinInverse_eq_self,
    hN_not_grp, hN_rank, hN_sq_rank, fun h ↦ hN_not_grp
      ((groupInverse_exists_matrix_iff_rankEqRankSq N).2.mpr h), hN_ker.trans hN_range.symm,
    drazinInverse_of_isNilpotent ⟨2, hN_sq⟩⟩

end DrazinGroupWitnesses

end PaperLib.LinearAlgebra.Projection

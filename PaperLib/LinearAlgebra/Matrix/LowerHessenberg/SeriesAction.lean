/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.LowerHessenberg.LocallyFinite
public import PaperLib.LinearAlgebra.Matrix.LowerHessenberg.Linearization
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Data.Nat.Cast.Field

/-!
# Canonical Generator Calculus, Pincherle Identities, and Polynomial–Series Actions

This module extends `PaperLib.Matrix.LowerHessenberg R` with single-diagonal constructors
(`mkDiag`), number and factorial diagonal matrices (`numDiag`, `factorialDiag`), structural and
transpose lemmas for the canonical shift and derivation matrices, integral and divided-power
Pincherle commutation formulas (`divPowDeriv`, `shiftX_pow_mul_divPowDeriv`), canonical
positive-diagonal power-series evaluation homomorphisms at `shiftXTranspose` and `derivD`
(`evalShiftXTranspose`, `evalDerivD`), and the faithful dual representations on polynomials
(`rowOp`, `rowOpAlgHom`) and formal power series (`colSeries`, `colOp`, `colOpAlgHom`) together
with all entrywise and operator generator actions.

## Main definitions

* `PaperLib.Matrix.LowerHessenberg.mkDiag`, `PaperLib.Matrix.LowerHessenberg.numDiag`,
  `PaperLib.Matrix.LowerHessenberg.factorialDiag`, `PaperLib.Matrix.LowerHessenberg.divPowDeriv`:
  single-diagonal constructor, number/factorial diagonals, and divided-power derivations.
* `PaperLib.Matrix.LowerHessenberg.evalShiftXTranspose`,
  `PaperLib.Matrix.LowerHessenberg.evalDerivD`,
  `PaperLib.Matrix.LowerHessenberg.rowOp`, `PaperLib.Matrix.LowerHessenberg.rowOpAlgHom`,
  `PaperLib.Matrix.LowerHessenberg.colSeries`, `PaperLib.Matrix.LowerHessenberg.colOp`,
  `PaperLib.Matrix.LowerHessenberg.colOpAlgHom`: canonical series evaluation and polynomial/series
  operator representations.

## Main results

* `PaperLib.Matrix.LowerHessenberg.inv_factorialDiag`,
  `PaperLib.Matrix.LowerHessenberg.derivD_eq_factorialDiag_conj`,
  `PaperLib.Matrix.LowerHessenberg.derivDTranspose_eq_factorialDiag_conj`,
  `PaperLib.Matrix.LowerHessenberg.derivD_pow_apply_descFactorial`,
  `PaperLib.Matrix.LowerHessenberg.derivDTranspose_pow_apply_descFactorial`,
  `PaperLib.Matrix.LowerHessenberg.shiftX_pow_mul_derivD`,
  `PaperLib.Matrix.LowerHessenberg.shiftX_pow_mul_divPowDeriv`: factorial conjugations,
  descending-factorial power entries, and Pincherle commutation identities.
* `PaperLib.Matrix.LowerHessenberg.factorialDiag_conj_evalPosDiagAlgHom_shiftXTranspose`,
  `PaperLib.Matrix.LowerHessenberg.factorialDiag_conj_evalShiftXTranspose`, and public
  entrywise, row-polynomial, and column-series generator actions.

## References

* Luis Verde-Star, "A linear algebra approach to monomiality and operational methods",
  *Linear Algebra Appl.* (2025), https://doi.org/10.1016/j.laa.2025.07.019.
* Gian-Carlo Rota, David K. Kahaner, and Andrew M. Odlyzko, "On the foundations of combinatorial
  theory. VIII. Finite operator calculus", *J. Math. Anal. Appl.* (1973),
  https://doi.org/10.1016/0022-247x(73)90172-8.
* Steven Roman and Gian-Carlo Rota, "The Umbral Calculus", *Graduate Texts in Mathematics*,
  Springer (1978), https://doi.org/10.1007/978-0-387-72831-5_19.
* Francesco Aldo Costabile, *Modern Umbral Calculus: An Elementary Introduction with Applications
  to Linear Interpolation and Operator Approximation Theory*, De Gruyter (2019),
  https://doi.org/10.1515/9783110652925.
-/

public section

namespace PaperLib.Matrix.LowerHessenberg

open scoped Nat Polynomial PowerSeries

/-! ### 1. Single-diagonal constructor, canonical diagonals, and structural identities -/

section SingleDiagAndGenerators

/-- Construct a single-diagonal generalized lower Hessenberg matrix supported on diagonal `m`
from an entry function `f : ℕ → ℕ → R`. -/
def mkDiag {R : Type*} [Zero R] (m : ℤ) (f : ℕ → ℕ → R) : LowerHessenberg R :=
  ⟨fun j k ↦ if (j : ℤ) - (k : ℤ) = m then f j k else 0, m,
    fun _ _ h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' (ne_of_lt h)⟩

/-- Defining entry function of `mkDiag m f`. -/
theorem mkDiag_def {R : Type*} [Zero R] (m : ℤ) (f : ℕ → ℕ → R) :
    ⇑(mkDiag m f) = fun (j k : ℕ) ↦ if (j : ℤ) - (k : ℤ) = m then f j k else 0 := by
  unfold mkDiag; rfl

/-- Entrywise evaluation of `mkDiag m f`. -/
@[simp, grind =] theorem mkDiag_apply {R : Type*} [Zero R] (m : ℤ) (f : ℕ → ℕ → R) (j k : ℕ) :
    mkDiag m f j k = if (j : ℤ) - (k : ℤ) = m then f j k else 0 := by
  unfold mkDiag; rfl

/-- Every matrix `mkDiag m f` is supported on the single diagonal `m`. -/
theorem isSingleDiagAt_mkDiag {R : Type*} [Zero R] (m : ℤ) (f : ℕ → ℕ → R) :
    (mkDiag m f).IsSingleDiagAt m := isSingleDiagAt_iff.mpr fun _ _ h ↦ by
  rw [mkDiag_apply, ite_eq_right_iff]; exact fun heq ↦ absurd heq h

/-- Every matrix `mkDiag m f` is upper-banded with cutoff `m`. -/
theorem isUpperBanded_mkDiag {R : Type*} [Zero R] (m : ℤ) (f : ℕ → ℕ → R) :
    (mkDiag m f).IsUpperBanded m := isUpperBanded_iff.mpr fun _ _ h ↦ by
  rw [mkDiag_apply, ite_eq_right_iff]; exact fun heq ↦ absurd heq (ne_of_gt h)

/-- Single-diagonal support at `m` implies upper-bandedness with cutoff `m`. -/
theorem IsSingleDiagAt.isUpperBanded {R : Type*} [Zero R] {m : ℤ} {A : LowerHessenberg R}
    (h : A.IsSingleDiagAt m) : A.IsUpperBanded m :=
  isUpperBanded_iff.mpr fun j k hgt ↦ isSingleDiagAt_iff.mp h j k (ne_of_gt hgt)

/-- Every single-diagonal matrix is upper-banded for some integer cutoff. -/
theorem IsSingleDiag.isUpperBanded {R : Type*} [Zero R] {A : LowerHessenberg R}
    (h : A.IsSingleDiag) : ∃ u : ℤ, A.IsUpperBanded u :=
  let ⟨u, hu⟩ := (isSingleDiag_iff.mp h).2
  ⟨u, hu.isUpperBanded⟩

/-- `shiftX` is upper-banded with cutoff `-1`. -/
theorem isUpperBanded_shiftX {R : Type*} [Zero R] [One R] :
    (shiftX : LowerHessenberg R).IsUpperBanded (-1) := isSingleDiagAt_shiftX.isUpperBanded

/-- `shiftXTranspose` is upper-banded with cutoff `1`. -/
theorem isUpperBanded_shiftXTranspose {R : Type*} [Zero R] [One R] :
    (shiftXTranspose : LowerHessenberg R).IsUpperBanded 1 :=
  isSingleDiagAt_shiftXTranspose.isUpperBanded

/-- `projJ0` is upper-banded with cutoff `0`. -/
theorem isUpperBanded_projJ0 {R : Type*} [Zero R] [One R] :
    (projJ0 : LowerHessenberg R).IsUpperBanded 0 := isSingleDiagAt_projJ0.isUpperBanded

/-- `projJ0` expressed as a main-diagonal matrix `diag (fun k ↦ if k = 0 then 0 else 1)`. -/
theorem projJ0_eq_diag {R : Type*} [Zero R] [One R] :
    (projJ0 : LowerHessenberg R) = diag fun k ↦ if k = 0 then 0 else 1 := by
  ext j k
  rw [projJ0_apply, diag_apply]
  rcases eq_or_ne j k with rfl | hjk
  · by_cases hj : j = 0 <;> simp [hj]
  · simp [hjk]

variable (R : Type*) [Semiring R]

/-- The diagonal number matrix `N = diag (fun k ↦ ((k + 1 : ℕ) : R))`. -/
def numDiag : LowerHessenberg R := diag fun k ↦ ((k + 1 : ℕ) : R)

/-- Unfolding identity for `numDiag R`. -/
theorem numDiag_def :
    numDiag R = diag fun k ↦ ((k + 1 : ℕ) : R) := by unfold numDiag; rfl

/-- Entrywise evaluation of `numDiag R`. -/
@[simp, grind =] theorem numDiag_apply (j k : ℕ) :
    numDiag R j k = if j = k then ((j + 1 : ℕ) : R) else 0 := by
  rw [numDiag_def, diag_apply]

/-- The diagonal factorial matrix `F = diag (fun k ↦ ((k ! : ℕ) : R))`. -/
def factorialDiag : LowerHessenberg R := diag fun k ↦ ((k ! : ℕ) : R)

/-- Unfolding identity for `factorialDiag R`. -/
theorem factorialDiag_def :
    factorialDiag R = diag fun k ↦ ((k ! : ℕ) : R) := by unfold factorialDiag; rfl

/-- Entrywise evaluation of `factorialDiag R`. -/
@[simp, grind =] theorem factorialDiag_apply (j k : ℕ) :
    factorialDiag R j k = if j = k then ((j ! : ℕ) : R) else 0 := by
  rw [factorialDiag_def, diag_apply]

variable {R}

/-- `numDiag R` is supported on diagonal `0`. -/
theorem isSingleDiagAt_numDiag : (numDiag R).IsSingleDiagAt 0 := by
  rw [numDiag_def]; exact isSingleDiagAt_diag _

/-- `factorialDiag R` is supported on diagonal `0`. -/
theorem isSingleDiagAt_factorialDiag : (factorialDiag R).IsSingleDiagAt 0 := by
  rw [factorialDiag_def]; exact isSingleDiagAt_diag _

/-- `numDiag R` is upper-banded with cutoff `0`. -/
theorem isUpperBanded_numDiag : (numDiag R).IsUpperBanded 0 := isSingleDiagAt_numDiag.isUpperBanded

/-- `factorialDiag R` is upper-banded with cutoff `0`. -/
theorem isUpperBanded_factorialDiag : (factorialDiag R).IsUpperBanded 0 :=
  isSingleDiagAt_factorialDiag.isUpperBanded

/-- Over a nontrivial semiring, `numDiag R` is single-diagonal with sharp `diagIndex = 0`. -/
theorem isSingleDiag_numDiag [Nontrivial R] : (numDiag R).IsSingleDiag :=
  isSingleDiag_iff.mpr
    ⟨fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (fun M : LowerHessenberg R ↦ M 0 0) h),
      0, isSingleDiagAt_numDiag⟩

/-- Over a nontrivial semiring, `(numDiag R).diagIndex = 0`. -/
@[simp] theorem diagIndex_numDiag [Nontrivial R] : (numDiag R).diagIndex = 0 :=
  isSingleDiagAt_numDiag.diagIndex_eq_of_ne_zero (isSingleDiag_iff.mp isSingleDiag_numDiag).1

/-- Over a nontrivial semiring, `factorialDiag R` is single-diagonal with sharp `diagIndex = 0`.
-/
theorem isSingleDiag_factorialDiag [Nontrivial R] : (factorialDiag R).IsSingleDiag :=
  isSingleDiag_iff.mpr
    ⟨fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (fun M : LowerHessenberg R ↦ M 0 0) h),
      0, isSingleDiagAt_factorialDiag⟩

/-- Over a nontrivial semiring, `(factorialDiag R).diagIndex = 0`. -/
@[simp] theorem diagIndex_factorialDiag [Nontrivial R] : (factorialDiag R).diagIndex = 0 :=
  isSingleDiagAt_factorialDiag.diagIndex_eq_of_ne_zero
    (isSingleDiag_iff.mp isSingleDiag_factorialDiag).1

/-- `derivD` is supported on diagonal `1`. -/
theorem isSingleDiagAt_derivD : (derivD : LowerHessenberg R).IsSingleDiagAt 1 :=
  isSingleDiagAt_iff.mpr fun j k h ↦ by
    rw [derivD_apply, ite_eq_right_iff]; exact fun hjk ↦ absurd (by omega) h

/-- `derivDTranspose` is supported on diagonal `-1`. -/
theorem isSingleDiagAt_derivDTranspose :
    (derivDTranspose : LowerHessenberg R).IsSingleDiagAt (-1) :=
  isSingleDiagAt_iff.mpr fun j k h ↦ by
    rw [derivDTranspose_apply, ite_eq_right_iff]; exact fun hjk ↦ absurd (by omega) h

/-- `derivD` is upper-banded with cutoff `1`. -/
theorem isUpperBanded_derivD : (derivD : LowerHessenberg R).IsUpperBanded 1 :=
  isSingleDiagAt_derivD.isUpperBanded

/-- `derivDTranspose` is upper-banded with cutoff `-1`. -/
theorem isUpperBanded_derivDTranspose :
    (derivDTranspose : LowerHessenberg R).IsUpperBanded (-1) :=
  isSingleDiagAt_derivDTranspose.isUpperBanded

/-- Over a nontrivial semiring, `derivD` is a single-diagonal matrix with `diagIndex = 1`. -/
theorem isSingleDiag_derivD [Nontrivial R] : (derivD : LowerHessenberg R).IsSingleDiag :=
  isSingleDiag_iff.mpr
    ⟨fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (fun M : LowerHessenberg R ↦ M 1 0) h),
      1, isSingleDiagAt_derivD⟩

/-- Over a nontrivial semiring, `(derivD : LowerHessenberg R).diagIndex = 1`. -/
@[simp] theorem diagIndex_derivD [Nontrivial R] : (derivD : LowerHessenberg R).diagIndex = 1 :=
  isSingleDiagAt_derivD.diagIndex_eq_of_ne_zero (isSingleDiag_iff.mp isSingleDiag_derivD).1

/-- Over a nontrivial semiring, `derivDTranspose` is a single-diagonal matrix (`diagIndex = -1`).
-/
theorem isSingleDiag_derivDTranspose [Nontrivial R] :
    (derivDTranspose : LowerHessenberg R).IsSingleDiag :=
  isSingleDiag_iff.mpr
    ⟨fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (fun M : LowerHessenberg R ↦ M 0 1) h),
      -1, isSingleDiagAt_derivDTranspose⟩

/-- Over a nontrivial semiring, `(derivDTranspose : LowerHessenberg R).diagIndex = -1`. -/
@[simp] theorem diagIndex_derivDTranspose [Nontrivial R] :
    (derivDTranspose : LowerHessenberg R).diagIndex = -1 :=
  isSingleDiagAt_derivDTranspose.diagIndex_eq_of_ne_zero
    (isSingleDiag_iff.mp isSingleDiag_derivDTranspose).1

/-- Over any characteristic-zero semiring, `(derivDTranspose ^ r).diagIndex = -r`. -/
theorem diagIndex_derivDTranspose_pow [CharZero R] (r : ℕ) :
    ((derivDTranspose : LowerHessenberg R) ^ r).diagIndex = (-(r : ℤ) : ℤ) := by
  refine diagIndex_eq_coe_iff.mpr ⟨fun j k _ ↦ ?_, 0, r, by omega, ?_⟩
  · rw [derivDTranspose_pow_apply]; split_ifs <;> first | rfl | omega
  · rw [derivDTranspose_pow_apply, ite_eq_left (zero_add r), Nat.one_ascFactorial]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)

/-- The banded transpose of `shiftX` is `shiftXTranspose`. -/
@[simp] theorem bandedTranspose_shiftX {u : ℤ}
    (h : (shiftX : LowerHessenberg R).IsUpperBanded u) :
    (shiftX : LowerHessenberg R).bandedTranspose h = shiftXTranspose := by
  ext j k; simp [eq_comm]

/-- The banded transpose of `shiftXTranspose` is `shiftX`. -/
@[simp] theorem bandedTranspose_shiftXTranspose {u : ℤ}
    (h : (shiftXTranspose : LowerHessenberg R).IsUpperBanded u) :
    (shiftXTranspose : LowerHessenberg R).bandedTranspose h = shiftX := by
  ext j k; simp [eq_comm]

/-- The banded transpose of `derivD` is `derivDTranspose`. -/
@[simp] theorem bandedTranspose_derivD {u : ℤ}
    (h : (derivD : LowerHessenberg R).IsUpperBanded u) :
    (derivD : LowerHessenberg R).bandedTranspose h = derivDTranspose := by
  ext j k; simp [eq_comm]

/-- The banded transpose of `derivDTranspose` is `derivD`. -/
@[simp] theorem bandedTranspose_derivDTranspose {u : ℤ}
    (h : (derivDTranspose : LowerHessenberg R).IsUpperBanded u) :
    (derivDTranspose : LowerHessenberg R).bandedTranspose h = derivD := by
  ext j k; simp [eq_comm]

variable (R)

/-- Identity `shiftX * derivD = numDiag R`. -/
@[simp] theorem shiftX_mul_derivD :
    (shiftX : LowerHessenberg R) * derivD = numDiag R := by
  ext i k; rw [shiftX_mul_derivD_apply, numDiag_apply]

/-- Identity `derivDTranspose * shiftXTranspose = numDiag R`. -/
@[simp] theorem derivDTranspose_mul_shiftXTranspose :
    (derivDTranspose : LowerHessenberg R) * shiftXTranspose = numDiag R := by
  ext i k
  rw [mul_shiftXTranspose_apply, derivDTranspose_apply, numDiag_apply]
  split_ifs with h1 h2 h2
  · simp [show i = k by omega]
  · omega
  · omega
  · rfl

/-- Identity `derivD * shiftX = diag (fun k ↦ (k : R))`. -/
@[simp] theorem derivD_mul_shiftX :
    (derivD : LowerHessenberg R) * shiftX = diag fun k ↦ (k : R) := by
  ext i k; rw [derivD_mul_shiftX_apply, diag_apply]

/-- Identity `shiftXTranspose * derivDTranspose = diag (fun k ↦ (k : R))`. -/
@[simp] theorem shiftXTranspose_mul_derivDTranspose :
    (shiftXTranspose : LowerHessenberg R) * derivDTranspose = diag fun k ↦ (k : R) := by
  ext i k
  rcases i with _ | m
  · simp
  · rw [shiftXTranspose_mul_apply_succ, derivDTranspose_apply, diag_apply]

/-- Semiring Weyl identity `shiftX * derivD = derivD * shiftX + 1`. -/
theorem shiftX_mul_derivD_eq_add_one :
    (shiftX : LowerHessenberg R) * derivD = derivD * shiftX + 1 := by
  ext i k
  simp only [shiftX_mul_derivD, derivD_mul_shiftX, numDiag_apply, add_apply, diag_apply, one_apply]
  split_ifs with h <;> simp [Nat.cast_add, Nat.cast_one]

/-- Semiring Weyl identity
`derivDTranspose * shiftXTranspose = shiftXTranspose * derivDTranspose + 1`. -/
theorem derivDTranspose_mul_shiftXTranspose_eq_add_one :
    (derivDTranspose : LowerHessenberg R) * shiftXTranspose =
      shiftXTranspose * derivDTranspose + 1 := by
  rw [derivDTranspose_mul_shiftXTranspose, shiftXTranspose_mul_derivDTranspose, ← shiftX_mul_derivD,
    ← derivD_mul_shiftX, shiftX_mul_derivD_eq_add_one]

/-- Factorial intertwining `factorialDiag R * shiftXTranspose = derivD * factorialDiag R`. -/
theorem factorialDiag_mul_shiftXTranspose :
    factorialDiag R * shiftXTranspose = derivD * factorialDiag R := by
  ext i k
  rw [factorialDiag_def, diag_mul_apply, mul_diag_apply, shiftXTranspose_apply, derivD_apply]
  split_ifs with h
  · subst h; rw [Nat.factorial_succ, Nat.cast_mul, mul_one]
  · simp

/-- Factorial intertwining `shiftX * factorialDiag R = factorialDiag R * derivDTranspose`. -/
theorem shiftX_mul_factorialDiag :
    (shiftX : LowerHessenberg R) * factorialDiag R = factorialDiag R * derivDTranspose := by
  ext i k
  rw [factorialDiag_def, mul_diag_apply, diag_mul_apply, shiftX_apply, derivDTranspose_apply]
  split_ifs with h
  · rw [show k = i + 1 by omega, Nat.factorial_succ, one_mul, ← Nat.cast_mul, Nat.mul_comm]
  · simp

private lemma descFactorial_add_eq_ascFactorial (k r : ℕ) :
    (k + r).descFactorial r = Nat.ascFactorial (k + 1) r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, Nat.succ_descFactorial_succ, ih, Nat.ascFactorial_succ]
    ring

/-- Descending-factorial entry formula for `derivD ^ r`: `(derivD ^ r) j k = j.descFactorial r`
along `j = k + r`, and `0` elsewhere. -/
theorem derivD_pow_apply_descFactorial (r j k : ℕ) :
    ((derivD : LowerHessenberg R) ^ r) j k =
      if j = k + r then ((j.descFactorial r : ℕ) : R) else 0 := by
  rw [derivD_pow_apply]
  split_ifs with h
  · subst h; rw [descFactorial_add_eq_ascFactorial]
  · rfl

/-- Descending-factorial entry formula for `derivDTranspose ^ r`:
`(derivDTranspose ^ r) j k = k.descFactorial r` along `j + r = k`, and `0` elsewhere. -/
theorem derivDTranspose_pow_apply_descFactorial (r j k : ℕ) :
    ((derivDTranspose : LowerHessenberg R) ^ r) j k =
      if j + r = k then ((k.descFactorial r : ℕ) : R) else 0 := by
  rw [derivDTranspose_pow_apply]
  split_ifs with h
  · subst h; rw [descFactorial_add_eq_ascFactorial]
  · rfl

end SingleDiagAndGenerators

section GeneratorsRing

variable (R : Type*) [Ring R]

/-- Ring Weyl identity `derivDTranspose * shiftXTranspose - shiftXTranspose * derivDTranspose = 1`.
-/
theorem derivDTranspose_mul_shiftXTranspose_sub :
    (derivDTranspose : LowerHessenberg R) * shiftXTranspose -
      shiftXTranspose * derivDTranspose = 1 :=
  sub_eq_iff_eq_add.mpr ((derivDTranspose_mul_shiftXTranspose_eq_add_one R).trans (add_comm _ 1))

/-- Over any `ℚ`-algebra ring, `numDiag R` is a two-sided unit. -/
theorem isUnit_numDiag [Algebra ℚ R] : IsUnit (numDiag R) := by
  rw [numDiag_def, isUnit_diag_iff]
  intro k
  simpa using ((Nat.cast_add_one_pos (α := ℚ) k).ne').isUnit.map (algebraMap ℚ R)

/-- Over any `ℚ`-algebra ring, `factorialDiag R` is a two-sided unit. -/
theorem isUnit_factorialDiag [Algebra ℚ R] : IsUnit (factorialDiag R) := by
  rw [factorialDiag_def, isUnit_diag_iff]
  intro k
  have hq : IsUnit ((k ! : ℕ) : ℚ) := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)).isUnit
  simpa using hq.map (algebraMap ℚ R)

/-- Explicit inverse `(factorialDiag R)⁻¹ = diag (fun k ↦ algebraMap ℚ R (k ! : ℚ)⁻¹)` over any
`ℚ`-algebra ring. -/
theorem inv_factorialDiag [Algebra ℚ R] :
    (factorialDiag R)⁻¹ = diag fun k ↦ algebraMap ℚ R (k ! : ℚ)⁻¹ := by
  have hd : ∀ k : ℕ, IsUnit ((k ! : ℕ) : R) := fun k ↦ by
    have hq : IsUnit ((k ! : ℕ) : ℚ) := (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)).isUnit
    simpa using hq.map (algebraMap ℚ R)
  rw [factorialDiag_def, inv_diag_of_isUnit hd]
  congr 1; funext k
  have hq : ((k ! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hinv : ((k ! : ℕ) : R) * algebraMap ℚ R (k ! : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (k !), ← map_mul, mul_inv_cancel₀ hq, map_one]
  have hinv' : algebraMap ℚ R (k ! : ℚ)⁻¹ * ((k ! : ℕ) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) (k !), ← map_mul, inv_mul_cancel₀ hq, map_one]
  exact Ring.inverse_unit ⟨((k ! : ℕ) : R), algebraMap ℚ R (k ! : ℚ)⁻¹, hinv, hinv'⟩

/-- Over any `ℚ`-algebra ring,
`derivD = factorialDiag R * shiftXTranspose * (factorialDiag R)⁻¹`. -/
theorem derivD_eq_factorialDiag_conj [Algebra ℚ R] :
    (derivD : LowerHessenberg R) = factorialDiag R * shiftXTranspose * (factorialDiag R)⁻¹ := by
  rw [factorialDiag_mul_shiftXTranspose, mul_assoc,
    mul_inv_cancel_of_isUnit (isUnit_factorialDiag R), mul_one]

/-- Over any `ℚ`-algebra ring,
`derivDTranspose = (factorialDiag R)⁻¹ * shiftX * factorialDiag R`. -/
theorem derivDTranspose_eq_factorialDiag_conj [Algebra ℚ R] :
    (derivDTranspose : LowerHessenberg R) =
      (factorialDiag R)⁻¹ * shiftX * factorialDiag R := by
  rw [mul_assoc, shiftX_mul_factorialDiag, ← mul_assoc,
    inv_mul_cancel_of_isUnit (isUnit_factorialDiag R), one_mul]

end GeneratorsRing

/-! ### 2. Integral and divided-power Pincherle commutation formulas -/

section Pincherle

variable {R : Type*} [Ring R]

/-- Integral Pincherle identity `shiftX ^ (m + 1) * derivD - derivD * shiftX ^ (m + 1) =
((m + 1 : ℕ) : R) • shiftX ^ m`. -/
theorem shiftX_pow_succ_mul_derivD (m : ℕ) :
    (shiftX : LowerHessenberg R) ^ (m + 1) * derivD - derivD * shiftX ^ (m + 1) =
      ((m + 1 : ℕ) : R) • shiftX ^ m := by
  induction m with
  | zero => simpa [pow_zero, pow_one, one_smul] using shiftX_mul_derivD_sub_derivD_mul_shiftX
  | succ m ih =>
    have hsplit :
        (shiftX : LowerHessenberg R) ^ (m + 2) * derivD - derivD * shiftX ^ (m + 2) =
          (shiftX : LowerHessenberg R) *
              (shiftX ^ (m + 1) * derivD - derivD * shiftX ^ (m + 1)) +
            (shiftX * derivD - derivD * shiftX) * shiftX ^ (m + 1) := by
      rw [pow_succ' (shiftX : LowerHessenberg R) (m + 1)]
      simp only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel]
    rw [hsplit, ih, shiftX_mul_derivD_sub_derivD_mul_shiftX, one_mul, Nat.cast_smul_eq_nsmul,
      mul_smul_comm, ← pow_succ']
    nth_rw 2 [← one_nsmul ((shiftX : LowerHessenberg R) ^ (m + 1))]
    rw [← add_nsmul, ← Nat.cast_smul_eq_nsmul R]

/-- Integral Pincherle identity `shiftX ^ j * derivD - derivD * shiftX ^ j =
(j : R) • shiftX ^ (j - 1)` for all `j : ℕ`. -/
theorem shiftX_pow_mul_derivD (j : ℕ) :
    (shiftX : LowerHessenberg R) ^ j * derivD - derivD * shiftX ^ j =
      (j : R) • shiftX ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ m => simpa using shiftX_pow_succ_mul_derivD (R := R) m

section DividedPower

variable (R) [Algebra ℚ R]

/-- The divided-power derivation matrix `D^{[k]} = (k!)⁻¹ • derivD ^ k` in `LowerHessenberg R`.
-/
noncomputable def divPowDeriv (k : ℕ) : LowerHessenberg R :=
  (k ! : ℚ)⁻¹ • derivD ^ k

/-- Unfolding identity for `divPowDeriv R k`. -/
theorem divPowDeriv_def (k : ℕ) :
    divPowDeriv R k = (k ! : ℚ)⁻¹ • (derivD : LowerHessenberg R) ^ k := by
  unfold divPowDeriv; rfl

variable {R}

/-- Zero-th divided-power derivation matrix is the identity. -/
@[simp] theorem divPowDeriv_zero : divPowDeriv R 0 = 1 := by simp [divPowDeriv_def]

/-- First divided-power derivation matrix is `derivD`. -/
@[simp] theorem divPowDeriv_one : divPowDeriv R 1 = derivD := by simp [divPowDeriv_def]

/-- Entrywise binomial formula `(divPowDeriv R k) i j = i.choose k` if `i = j + k` and `0`
otherwise. -/
@[simp, grind =] theorem divPowDeriv_apply (k i j : ℕ) :
    divPowDeriv R k i j = if i = j + k then ((i.choose k : ℕ) : R) else 0 := by
  rw [divPowDeriv_def, smul_apply, derivD_pow_apply_descFactorial]
  split_ifs with h
  · rw [Algebra.smul_def]
    have hfac : (i.descFactorial k : ℚ) = (k ! : ℚ) * (i.choose k : ℚ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose i k
    have hne : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show ((i.descFactorial k : ℕ) : R) = algebraMap ℚ R (i.descFactorial k : ℚ) by simp,
      ← map_mul, hfac, inv_mul_cancel_left₀ hne, map_natCast]
  · simp

/-- `divPowDeriv R k` is supported on diagonal `k`. -/
theorem isSingleDiagAt_divPowDeriv (k : ℕ) : (divPowDeriv R k).IsSingleDiagAt k :=
  mul_one (k : ℤ) ▸ (isSingleDiagAt_derivD.pow k).smul _

/-- Over a nontrivial `ℚ`-algebra ring, `divPowDeriv R k` is single-diagonal of index `k`. -/
theorem isSingleDiag_divPowDeriv [Nontrivial R] (k : ℕ) : (divPowDeriv R k).IsSingleDiag := by
  refine isSingleDiag_iff.mpr ⟨fun h ↦ one_ne_zero (α := R) ?_, k, isSingleDiagAt_divPowDeriv k⟩
  have h0 := congrArg (fun M : LowerHessenberg R ↦ M k 0) h
  simp at h0

/-- `divPowDeriv R k` is upper-banded with cutoff `k`. -/
theorem isUpperBanded_divPowDeriv (k : ℕ) : (divPowDeriv R k).IsUpperBanded k :=
  (isSingleDiagAt_divPowDeriv k).isUpperBanded

/-- Over a nontrivial `ℚ`-algebra ring, `(divPowDeriv R k).diagIndex = k`. -/
@[simp] theorem diagIndex_divPowDeriv [Nontrivial R] (k : ℕ) :
    (divPowDeriv R k).diagIndex = k :=
  (isSingleDiagAt_divPowDeriv k).diagIndex_eq_of_ne_zero
    (isSingleDiag_iff.mp (isSingleDiag_divPowDeriv k)).1

private theorem shiftX_mul_divPowDeriv (r : ℕ) :
    (shiftX : LowerHessenberg R) * divPowDeriv R (r + 1) =
      divPowDeriv R (r + 1) * shiftX + divPowDeriv R r := by
  rw [divPowDeriv_def R (r + 1), divPowDeriv_def R r, smul_mul_assoc, mul_smul_comm,
    ← sub_eq_iff_eq_add']
  rw [← smul_sub, shiftX_mul_derivD_pow_succ (R := R) r, add_sub_cancel_left,
    ← map_natCast (algebraMap ℚ R), algebraMap_smul R, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr r.succ_ne_zero), one_mul]

/-- Divided-power Pincherle formula:
`shiftX ^ k * divPowDeriv R j = ∑ i ∈ range (min j k + 1), C(k, i) • (divPowDeriv R (j - i) *
shiftX ^ (k - i))`. -/
theorem shiftX_pow_mul_divPowDeriv (k j : ℕ) :
    (shiftX : LowerHessenberg R) ^ k * divPowDeriv R j =
      ∑ i ∈ Finset.range (min j k + 1),
        (k.choose i) • (divPowDeriv R (j - i) * shiftX ^ (k - i)) := by
  have hsum : ∀ n m : ℕ,
      (∑ i ∈ Finset.range (min m n + 1),
          (n.choose i) • (divPowDeriv R (m - i) * (shiftX : LowerHessenberg R) ^ (n - i))) =
        ∑ i ∈ Finset.range (n + 1),
          if i ≤ m then
            (n.choose i) • (divPowDeriv R (m - i) * (shiftX : LowerHessenberg R) ^ (n - i))
          else 0 := fun n m ↦ by
    rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih j, hsum k j, Finset.mul_sum, hsum (k + 1) j]
    have hterm :
        ∑ i ∈ Finset.range (k + 1),
            (shiftX : LowerHessenberg R) * (if i ≤ j then
              (k.choose i) • (divPowDeriv R (j - i) * shiftX ^ (k - i)) else 0) =
          (∑ i ∈ Finset.range (k + 1), if i ≤ j then
              (k.choose i) • (divPowDeriv R (j - i) * shiftX ^ (k + 1 - i)) else 0) +
            ∑ i ∈ Finset.range (k + 1), if i + 1 ≤ j then
              (k.choose i) • (divPowDeriv R (j - (i + 1)) * shiftX ^ (k - i)) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hd : j - i = (j - (i + 1)) + 1 := by omega
        rw [ite_eq_left hij.le, ite_eq_left hij.le, ite_eq_left (Nat.succ_le_of_lt hij),
          mul_smul_comm, ← mul_assoc, hd, shiftX_mul_divPowDeriv, add_mul, mul_assoc,
          ← pow_succ', show k - i + 1 = k + 1 - i by omega, ← hd, smul_add]
      · simp only [ite_eq_left (le_refl i), ite_eq_right (Nat.not_succ_le_self i), Nat.sub_self,
          divPowDeriv_zero, one_mul, add_zero]
        rw [mul_smul_comm, ← pow_succ', show k - i + 1 = k + 1 - i by omega]
      · simp [not_le.mpr hij, not_le.mpr (Nat.lt_succ_of_lt hij)]
    rw [hterm]
    let L : ℕ → LowerHessenberg R := fun i ↦
      if i ≤ j then (k.choose i) • (divPowDeriv R (j - i) * shiftX ^ (k + 1 - i)) else 0
    let M : ℕ → LowerHessenberg R := fun i ↦
      if i ≤ j then (if i = 0 then 0 else k.choose (i - 1)) •
        (divPowDeriv R (j - i) * shiftX ^ (k + 1 - i)) else 0
    have hL : (∑ i ∈ Finset.range (k + 1), L i) = ∑ i ∈ Finset.range (k + 2), L i := by
      rw [Finset.sum_range_succ L (k + 1)]
      have h0 : L (k + 1) = 0 := by dsimp [L]; simp
      rw [h0, add_zero]
    have hM : (∑ i ∈ Finset.range (k + 1), if i + 1 ≤ j then
          (k.choose i) • (divPowDeriv R (j - (i + 1)) * (shiftX : LowerHessenberg R) ^ (k - i))
          else 0) =
        ∑ i ∈ Finset.range (k + 2), M i := by
      rw [Finset.sum_range_succ' M (k + 1)]
      have h0 : M 0 = 0 := by dsimp [M]; simp
      simp only [h0, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [M]; simp [Nat.succ_sub_succ_eq_sub]
    change (∑ i ∈ Finset.range (k + 1), L i) + _ = _
    rw [hL, hM, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [L, M]
    split_ifs with hij hi0
    · subst hi0; simp
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [← add_smul, Nat.succ_sub_one, Nat.succ_eq_add_one, add_comm (k.choose (r + 1)),
        Nat.choose_succ_succ]
    · simp

end DividedPower

end Pincherle

/-! ### 3. Canonical evaluations at `shiftXTranspose` and `derivD` -/

section CanonicalSeriesEval

section CommSemiring

variable (R : Type*) [CommSemiring R]

/-- Canonical `R`-algebra homomorphism `R⟦X⟧ →ₐ[R] LowerHessenberg R` evaluating `f` at
`shiftXTranspose`. -/
noncomputable def evalShiftXTranspose : R⟦X⟧ →ₐ[R] LowerHessenberg R :=
  evalPosDiagAlgHom shiftXTranspose Int.zero_lt_one isSingleDiagAt_shiftXTranspose

/-- Unfolding identity for `evalShiftXTranspose R`. -/
theorem evalShiftXTranspose_def :
    evalShiftXTranspose R =
      evalPosDiagAlgHom shiftXTranspose Int.zero_lt_one isSingleDiagAt_shiftXTranspose := by
  unfold evalShiftXTranspose; rfl

/-- Canonical `R`-algebra homomorphism `R⟦X⟧ →ₐ[R] LowerHessenberg R` evaluating `f` at `derivD`.
-/
noncomputable def evalDerivD : R⟦X⟧ →ₐ[R] LowerHessenberg R :=
  evalPosDiagAlgHom derivD Int.zero_lt_one isSingleDiagAt_derivD

/-- Unfolding identity for `evalDerivD R`. -/
theorem evalDerivD_def :
    evalDerivD R = evalPosDiagAlgHom derivD Int.zero_lt_one isSingleDiagAt_derivD := by
  unfold evalDerivD; rfl

variable {R}

/-- Evaluating `PowerSeries.X` at `shiftXTranspose` returns `shiftXTranspose`. -/
@[simp] theorem evalShiftXTranspose_X :
    evalShiftXTranspose R PowerSeries.X = shiftXTranspose := by
  rw [evalShiftXTranspose_def, evalPosDiagAlgHom_X]

/-- Evaluating a constant power series at `shiftXTranspose` returns the scalar matrix. -/
@[simp] theorem evalShiftXTranspose_C (r : R) :
    evalShiftXTranspose R (PowerSeries.C r) = algebraMap R (LowerHessenberg R) r := by
  rw [evalShiftXTranspose_def, evalPosDiagAlgHom_C]

/-- Lower-triangular Toeplitz entry formula `evalShiftXTranspose R f i j = coeff (i - j) f` for
`j ≤ i`, and `0` for `i < j`. -/
@[simp, grind =] theorem evalShiftXTranspose_apply (f : R⟦X⟧) (i j : ℕ) :
    evalShiftXTranspose R f i j = if j ≤ i then PowerSeries.coeff (i - j) f else 0 := by
  rw [evalShiftXTranspose_def, evalPosDiagAlgHom_def]
  split_ifs with hji
  · rw [evalPosDiag_apply_of_eq_mul _ shiftXTranspose Int.zero_lt_one
        isSingleDiagAt_shiftXTranspose (q := i - j) (by omega),
      shiftXTranspose_pow_apply, ite_eq_left (by omega), smul_eq_mul, mul_one]
  · exact le_diagIndex_iff.mp (le_diagIndex_evalPosDiag _ _ Int.zero_lt_one _) i j (by omega)

/-- `evalShiftXTranspose R f` has nonnegative diagonal index. -/
theorem le_diagIndex_evalShiftXTranspose (f : R⟦X⟧) :
    ((0 : ℤ) : WithTop ℤ) ≤ (evalShiftXTranspose R f).diagIndex := by
  rw [evalShiftXTranspose_def]; exact le_diagIndex_evalPosDiagAlgHom _ _ _ f

/-- Strict superdiagonal entries of `evalShiftXTranspose R f` vanish. -/
theorem evalShiftXTranspose_apply_of_lt (f : R⟦X⟧) {i j : ℕ} (hij : i < j) :
    evalShiftXTranspose R f i j = 0 := by
  rw [evalShiftXTranspose_apply, ite_eq_right (by omega)]

/-- Evaluating `PowerSeries.X` at `derivD` returns `derivD`. -/
@[simp] theorem evalDerivD_X :
    evalDerivD R PowerSeries.X = derivD := by
  rw [evalDerivD_def, evalPosDiagAlgHom_X]

/-- Evaluating a constant power series at `derivD` returns the scalar matrix. -/
@[simp] theorem evalDerivD_C (r : R) :
    evalDerivD R (PowerSeries.C r) = algebraMap R (LowerHessenberg R) r := by
  rw [evalDerivD_def, evalPosDiagAlgHom_C]

/-- Diagonal entries of `evalDerivD R f` all equal `PowerSeries.constantCoeff f`. -/
@[simp, grind =] theorem evalDerivD_apply_diag (f : R⟦X⟧) (k : ℕ) :
    evalDerivD R f k k = PowerSeries.constantCoeff f := by
  rw [evalDerivD_def, evalPosDiagAlgHom_apply_diag]

/-- Entry formula `evalDerivD R f i j = coeff (i - j) f * i.descFactorial (i - j)` for `j ≤ i`,
and `0` for `i < j`. -/
theorem evalDerivD_apply (f : R⟦X⟧) (i j : ℕ) :
    evalDerivD R f i j =
      if j ≤ i then PowerSeries.coeff (i - j) f * ((i.descFactorial (i - j) : ℕ) : R) else 0 := by
  rw [evalDerivD_def, evalPosDiagAlgHom_def]
  split_ifs with hji
  · rw [evalPosDiag_apply_of_eq_mul _ derivD Int.zero_lt_one isSingleDiagAt_derivD
        (q := i - j) (by omega),
      derivD_pow_apply_descFactorial, ite_eq_left (by omega), smul_eq_mul]
  · exact le_diagIndex_iff.mp (le_diagIndex_evalPosDiag _ _ Int.zero_lt_one _) i j (by omega)

/-- `evalDerivD R f` has nonnegative diagonal index. -/
theorem le_diagIndex_evalDerivD (f : R⟦X⟧) :
    ((0 : ℤ) : WithTop ℤ) ≤ (evalDerivD R f).diagIndex := by
  rw [evalDerivD_def]; exact le_diagIndex_evalPosDiagAlgHom _ _ _ f

/-- Strict superdiagonal entries of `evalDerivD R f` vanish. -/
theorem evalDerivD_apply_of_lt (f : R⟦X⟧) {i j : ℕ} (hij : i < j) :
    evalDerivD R f i j = 0 := by
  rw [evalDerivD_apply, ite_eq_right (by omega)]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Factorial-matrix intertwining `F * evalPosDiagAlgHom shiftXTranspose f * F⁻¹ =
evalPosDiagAlgHom derivD f` over any commutative `ℚ`-algebra `R`. -/
theorem factorialDiag_conj_evalPosDiagAlgHom_shiftXTranspose [Algebra ℚ R] (f : R⟦X⟧) :
    factorialDiag R *
        evalPosDiagAlgHom shiftXTranspose Int.zero_lt_one isSingleDiagAt_shiftXTranspose f *
        (factorialDiag R)⁻¹ =
      evalPosDiagAlgHom derivD Int.zero_lt_one isSingleDiagAt_derivD f :=
  conj_evalPosDiagAlgHom (isUnit_factorialDiag R) Int.zero_lt_one Int.zero_lt_one
    isSingleDiagAt_shiftXTranspose isSingleDiagAt_derivD
    (derivD_eq_factorialDiag_conj R).symm f

/-- `evalShiftXTranspose R f` is invertible lower-triangular iff `PowerSeries.constantCoeff f`
is a unit in `R`. -/
theorem isInvertibleLowerTri_evalShiftXTranspose_iff (f : R⟦X⟧) :
    (evalShiftXTranspose R f).IsInvertibleLowerTri ↔ IsUnit (PowerSeries.constantCoeff f) := by
  rw [evalShiftXTranspose_def]; exact isInvertibleLowerTri_evalPosDiagAlgHom_iff _ _ _ f

/-- Explicit inverse
`(evalShiftXTranspose R f)⁻¹ = evalShiftXTranspose R (PowerSeries.invOfUnit f u)`
when `PowerSeries.constantCoeff f = u`. -/
theorem inv_evalShiftXTranspose (f : R⟦X⟧) (u : Rˣ) (hu : PowerSeries.constantCoeff f = u) :
    (evalShiftXTranspose R f)⁻¹ = evalShiftXTranspose R (PowerSeries.invOfUnit f u) := by
  rw [evalShiftXTranspose_def]; exact inv_evalPosDiagAlgHom _ _ _ f u hu

/-- `evalDerivD R f` is invertible lower-triangular iff `PowerSeries.constantCoeff f` is a unit.
-/
theorem isInvertibleLowerTri_evalDerivD_iff (f : R⟦X⟧) :
    (evalDerivD R f).IsInvertibleLowerTri ↔ IsUnit (PowerSeries.constantCoeff f) := by
  rw [evalDerivD_def]; exact isInvertibleLowerTri_evalPosDiagAlgHom_iff _ _ _ f

/-- Explicit inverse `(evalDerivD R f)⁻¹ = evalDerivD R (PowerSeries.invOfUnit f u)` when
`PowerSeries.constantCoeff f = u`. -/
theorem inv_evalDerivD (f : R⟦X⟧) (u : Rˣ) (hu : PowerSeries.constantCoeff f = u) :
    (evalDerivD R f)⁻¹ = evalDerivD R (PowerSeries.invOfUnit f u) := by
  rw [evalDerivD_def]; exact inv_evalPosDiagAlgHom _ _ _ f u hu

/-- Factorial conjugation identity `F * evalShiftXTranspose R f * F⁻¹ = evalDerivD R f` over any
commutative `ℚ`-algebra `R`. -/
theorem factorialDiag_conj_evalShiftXTranspose [Algebra ℚ R] (f : R⟦X⟧) :
    factorialDiag R * evalShiftXTranspose R f * (factorialDiag R)⁻¹ = evalDerivD R f := by
  rw [evalShiftXTranspose_def, evalDerivD_def]
  exact factorialDiag_conj_evalPosDiagAlgHom_shiftXTranspose f

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, `(evalShiftXTranspose K f)⁻¹ = evalShiftXTranspose K f⁻¹` whenever
`constantCoeff f ≠ 0`. -/
theorem inv_evalShiftXTranspose_field (f : K⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    (evalShiftXTranspose K f)⁻¹ = evalShiftXTranspose K f⁻¹ := by
  rw [evalShiftXTranspose_def]; exact inv_evalPosDiagAlgHom_field _ _ _ f hf

/-- Over a field `K`, `(evalDerivD K f)⁻¹ = evalDerivD K f⁻¹` whenever `constantCoeff f ≠ 0`. -/
theorem inv_evalDerivD_field (f : K⟦X⟧) (hf : PowerSeries.constantCoeff f ≠ 0) :
    (evalDerivD K f)⁻¹ = evalDerivD K f⁻¹ := by
  rw [evalDerivD_def]; exact inv_evalPosDiagAlgHom_field _ _ _ f hf

end Field

end CanonicalSeriesEval

/-! ### 4. Contravariant polynomial and covariant power-series representations -/

section PolySeriesDuality

section Semiring

variable {R : Type*} [Semiring R]

/-- Extensionality via row polynomials: if `A.rowPoly k = B.rowPoly k` for all `k`, then `A = B`.
-/
theorem eq_of_rowPoly_eq {A B : LowerHessenberg R} (h : ∀ k : ℕ, A.rowPoly k = B.rowPoly k) :
    A = B :=
  ext fun k j ↦ by rw [← coeff_rowPoly, ← coeff_rowPoly, h k]

/-- The contravariant right polynomial operator `B^ : R[X] →ₗ[R] R[X]` sending
`X ^ k ↦ B.rowPoly k`. -/
noncomputable def rowOp (B : LowerHessenberg R) : R[X] →ₗ[R] R[X] :=
  Polynomial.lsum fun k ↦
    { toFun := fun c ↦ Polynomial.C c * B.rowPoly k
      map_add' := fun c₁ c₂ ↦ by rw [map_add, add_mul]
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, mul_assoc, Polynomial.C_mul'] }

/-- Unfolding formula for `rowOp B p`. -/
theorem rowOp_def (B : LowerHessenberg R) (p : R[X]) :
    rowOp B p = p.sum fun k c ↦ Polynomial.C c * B.rowPoly k := by unfold rowOp; rfl

/-- Coefficient formula for `rowOp B p`. -/
@[simp, grind =] theorem coeff_rowOp (B : LowerHessenberg R) (p : R[X]) (j : ℕ) :
    (rowOp B p).coeff j = p.sum fun k c ↦ c * B k j := by
  rw [rowOp_def, Polynomial.coeff_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only; rw [Polynomial.coeff_C_mul, coeff_rowPoly]

/-- Action of `rowOp B` on the monomial `X ^ k` returns `B.rowPoly k`. -/
@[simp] theorem rowOp_X_pow (B : LowerHessenberg R) (k : ℕ) :
    rowOp B (Polynomial.X ^ k) = B.rowPoly k := by
  rw [rowOp_def, ← Polynomial.monomial_one_right_eq_X_pow,
    Polynomial.sum_monomial_index _ _ (by simp), map_one, one_mul]

/-- Action of `rowOp B` on a scaled monomial `C c * X ^ k`. -/
theorem rowOp_C_mul_X_pow (B : LowerHessenberg R) (c : R) (k : ℕ) :
    rowOp B (Polynomial.C c * Polynomial.X ^ k) = Polynomial.C c * B.rowPoly k := by
  rw [Polynomial.C_mul', map_smul, rowOp_X_pow, Polynomial.C_mul']

/-- Action of `rowOp B` on `A.rowPoly i` yields `(A * B).rowPoly i`. -/
@[simp] theorem rowOp_rowPoly (A B : LowerHessenberg R) (i : ℕ) :
    rowOp B (A.rowPoly i) = (A * B).rowPoly i := by
  ext j
  rw [coeff_rowOp, coeff_rowPoly, mul_apply_eq_finsum, Polynomial.sum]
  have hsum : (∑ᶠ k : ℕ, A i k * B k j) = ∑ k ∈ (A.rowPoly i).support, A i k * B k j := by
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq] at hk
    exact Polynomial.mem_support_iff.mpr fun h0 ↦ hk (by rw [← coeff_rowPoly, h0, zero_mul])
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_rowPoly]

/-- The identity matrix acts as the identity operator under `rowOp`. -/
@[simp] theorem rowOp_one : rowOp (1 : LowerHessenberg R) = LinearMap.id := by
  apply Polynomial.lhom_ext'; intro k; ext1
  simp [Polynomial.monomial_one_right_eq_X_pow]

/-- Contravariant composition law `rowOp (A * B) = (rowOp B).comp (rowOp A)`. -/
theorem rowOp_mul (A B : LowerHessenberg R) :
    rowOp (A * B) = (rowOp B).comp (rowOp A) := by
  apply Polynomial.lhom_ext'; intro k; ext1
  simp [Polynomial.monomial_one_right_eq_X_pow]

/-- Additivity of `rowOp`. -/
theorem rowOp_add (A B : LowerHessenberg R) : rowOp (A + B) = rowOp A + rowOp B := by
  apply Polynomial.lhom_ext'; intro k; ext1
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
    Polynomial.monomial_one_right_eq_X_pow, rowOp_X_pow]
  ext j; simp

/-- Faithfulness of `B ↦ rowOp B` over any semiring `R`. -/
theorem rowOp_injective : Function.Injective (rowOp (R := R)) := fun A B h ↦ by
  ext k j
  have hk := DFunLike.congr_fun h (Polynomial.X ^ k)
  rw [rowOp_X_pow, rowOp_X_pow] at hk
  simpa using congrArg (fun p : R[X] ↦ p.coeff j) hk

/-- The `j`-th column formal power series `f_j(A)(x) = ∑_{k≥0} A_{k,j} x^k ∈ R⟦X⟧`. -/
def colSeries (A : LowerHessenberg R) (j : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ A k j

/-- Unfolding formula for `A.colSeries j`. -/
theorem colSeries_def (A : LowerHessenberg R) (j : ℕ) :
    A.colSeries j = PowerSeries.mk fun k ↦ A k j := by unfold colSeries; rfl

/-- The `k`-th coefficient of `A.colSeries j` is `A k j`. -/
@[simp, grind =] theorem coeff_colSeries (A : LowerHessenberg R) (j k : ℕ) :
    PowerSeries.coeff k (A.colSeries j) = A k j := by
  rw [colSeries_def, PowerSeries.coeff_mk]

/-- Extensionality via column power series: if `A.colSeries j = B.colSeries j` for all `j`, then
`A = B`. -/
theorem eq_of_colSeries_eq {A B : LowerHessenberg R}
    (h : ∀ j : ℕ, A.colSeries j = B.colSeries j) : A = B :=
  ext fun k j ↦ by rw [← coeff_colSeries, ← coeff_colSeries, h j]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Scalar homogeneity of `rowOp` over a commutative semiring. -/
theorem rowOp_smul (s : R) (B : LowerHessenberg R) : rowOp (s • B) = s • rowOp B := by
  apply Polynomial.lhom_ext'; intro k; ext1
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply,
    Polynomial.monomial_one_right_eq_X_pow, rowOp_X_pow]
  ext j; simp

/-- Contravariant `R`-algebra homomorphism `LowerHessenberg R →ₐ[R] (Module.End R R[X])ᵐᵒᵖ`. -/
noncomputable def rowOpAlgHom : LowerHessenberg R →ₐ[R] (Module.End R R[X])ᵐᵒᵖ where
  toFun B := MulOpposite.op (rowOp B)
  map_one' := congrArg MulOpposite.op rowOp_one
  map_mul' A B := congrArg MulOpposite.op (rowOp_mul A B)
  map_zero' := congrArg MulOpposite.op (by
    ext p j; simp [coeff_rowOp, Polynomial.sum])
  map_add' A B := congrArg MulOpposite.op (rowOp_add A B)
  commutes' r := congrArg MulOpposite.op (by
    rw [Algebra.algebraMap_eq_smul_one, rowOp_smul, rowOp_one, Algebra.algebraMap_eq_smul_one]
    rfl)

/-- Evaluation of `rowOpAlgHom` at `B`. -/
@[simp] theorem rowOpAlgHom_apply (B : LowerHessenberg R) :
    rowOpAlgHom B = MulOpposite.op (rowOp B) := by unfold rowOpAlgHom; rfl

private lemma finsum_apply_mul_eq_sum_range (B : LowerHessenberg R) {m : ℤ}
    (hm : (m : WithTop ℤ) ≤ B.diagIndex) (k : ℕ) (f : ℕ → R) :
    (∑ᶠ j : ℕ, B k j * f j) =
      ∑ j ∈ Finset.range (((k : ℤ) - m).toNat + 1), B k j * f j := by
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  simp only [Function.mem_support, ne_eq] at hj
  simp only [Finset.mem_coe, Finset.mem_range]; by_contra! hle
  exact hj (by rw [le_diagIndex_iff.mp hm k j (by omega), zero_mul])

/-- The covariant left power-series operator `B^∨ : R⟦X⟧ →ₗ[R] R⟦X⟧` acting on column vectors. -/
noncomputable def colOp (B : LowerHessenberg R) : R⟦X⟧ →ₗ[R] R⟦X⟧ where
  toFun g := PowerSeries.mk fun k ↦ ∑ᶠ j : ℕ, B k j * PowerSeries.coeff j g
  map_add' g₁ g₂ := by
    ext k; obtain ⟨m, hm⟩ := B.exists_diag_bound
    have hm' := le_diagIndex_iff.mpr hm
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      finsum_apply_mul_eq_sum_range B hm', finsum_apply_mul_eq_sum_range B hm',
      finsum_apply_mul_eq_sum_range B hm', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_add, mul_add]
  map_smul' r g := by
    ext k; obtain ⟨m, hm⟩ := B.exists_diag_bound
    have hm' := le_diagIndex_iff.mpr hm
    simp only [PowerSeries.coeff_mk, RingHom.id_apply, PowerSeries.coeff_smul, smul_eq_mul]
    rw [finsum_apply_mul_eq_sum_range B hm', finsum_apply_mul_eq_sum_range B hm', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Unfolding formula for `colOp B g`. -/
theorem colOp_def (B : LowerHessenberg R) (g : R⟦X⟧) :
    colOp B g = PowerSeries.mk fun k ↦ ∑ᶠ j : ℕ, B k j * PowerSeries.coeff j g := by
  unfold colOp; rfl

/-- Coefficient formula for `colOp B g`. -/
@[simp, grind =] theorem coeff_colOp (B : LowerHessenberg R) (g : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (colOp B g) = ∑ᶠ j : ℕ, B k j * PowerSeries.coeff j g := by
  rw [colOp_def, PowerSeries.coeff_mk]

/-- Action of `colOp B` on `PowerSeries.X ^ j` returns `B.colSeries j`. -/
@[simp] theorem colOp_X_pow (B : LowerHessenberg R) (j : ℕ) :
    colOp B (PowerSeries.X ^ j) = B.colSeries j := by
  ext k
  rw [coeff_colOp, coeff_colSeries, finsum_eq_single _ j (fun l hl ↦ by
    rw [PowerSeries.coeff_X_pow, ite_eq_right hl, mul_zero])]
  simp

/-- Action of `colOp B` on `A.colSeries l` yields `(B * A).colSeries l`. -/
@[simp] theorem colOp_colSeries (A B : LowerHessenberg R) (l : ℕ) :
    colOp B (A.colSeries l) = (B * A).colSeries l := by
  ext k; simp [mul_apply_eq_finsum]

/-- The identity matrix acts as the identity operator under `colOp`. -/
@[simp] theorem colOp_one : colOp (1 : LowerHessenberg R) = LinearMap.id := by
  ext g k
  rw [LinearMap.id_coe, id_eq, coeff_colOp, finsum_eq_single _ k (fun j hj ↦ by
    rw [one_apply, ite_eq_right (Ne.symm hj), zero_mul])]
  simp

/-- Covariant composition law `colOp (A * B) = (colOp A).comp (colOp B)`. -/
theorem colOp_mul (A B : LowerHessenberg R) :
    colOp (A * B) = (colOp A).comp (colOp B) := by
  ext g i
  obtain ⟨mA, hmA⟩ := A.exists_diag_bound
  obtain ⟨mB, hmB⟩ := B.exists_diag_bound
  have hmA' : (mA : WithTop ℤ) ≤ A.diagIndex := le_diagIndex_iff.mpr hmA
  have hmB' : (mB : WithTop ℤ) ≤ B.diagIndex := le_diagIndex_iff.mpr hmB
  let K := ((i : ℤ) - mA).toNat
  let L := ((K : ℤ) - mB).toNat
  simp only [LinearMap.comp_apply, coeff_colOp]
  rw [finsum_apply_mul_eq_sum_range A hmA' i]
  have hAB : (((mA + mB : ℤ) : WithTop ℤ)) ≤ (A * B).diagIndex := by
    rw [WithTop.coe_add]
    exact (add_le_add hmA' hmB').trans (add_diagIndex_le_diagIndex_mul A B)
  have hLHS : (∑ᶠ l : ℕ, (A * B) i l * PowerSeries.coeff l g) =
      ∑ l ∈ Finset.range (L + 1), (A * B) i l * PowerSeries.coeff l g := by
    refine finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_
    simp only [Function.mem_support, ne_eq] at hl
    simp only [Finset.mem_coe, Finset.mem_range]; by_contra! hle
    exact hl (by rw [le_diagIndex_iff.mp hAB i l (by omega), zero_mul])
  rw [hLHS]
  have hexpL : ∀ l ∈ Finset.range (L + 1),
      (A * B) i l * PowerSeries.coeff l g =
        ∑ k ∈ Finset.range (K + 1), (A i k * B k l) * PowerSeries.coeff l g := fun l _ ↦ by
    rw [mul_apply_eq_sum_of_subset A B i l (s := Finset.range (K + 1)), Finset.sum_mul]
    intro k hk
    have hne := left_ne_zero_of_mul hk
    simp only [Finset.mem_coe, Finset.mem_range]; by_contra! hle
    exact hne (hmA i k (by omega))
  have hexpR : ∀ k ∈ Finset.range (K + 1),
      A i k * (∑ᶠ l : ℕ, B k l * PowerSeries.coeff l g) =
        ∑ l ∈ Finset.range (L + 1), A i k * (B k l * PowerSeries.coeff l g) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hsum : (∑ᶠ l : ℕ, B k l * PowerSeries.coeff l g) =
        ∑ l ∈ Finset.range (L + 1), B k l * PowerSeries.coeff l g := by
      refine finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_
      simp only [Function.mem_support, ne_eq] at hl
      simp only [Finset.mem_coe, Finset.mem_range]; by_contra! hle
      exact hl (by rw [hmB k l (by omega), zero_mul])
    rw [hsum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hexpL, Finset.sum_congr rfl hexpR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Additivity of `colOp`. -/
theorem colOp_add (A B : LowerHessenberg R) : colOp (A + B) = colOp A + colOp B := by
  ext g k
  obtain ⟨m₁, hm₁⟩ := A.exists_diag_bound
  obtain ⟨m₂, hm₂⟩ := B.exists_diag_bound
  have hmA : ((min m₁ m₂ : ℤ) : WithTop ℤ) ≤ A.diagIndex :=
    le_trans (WithTop.coe_le_coe.mpr (min_le_left _ _)) (le_diagIndex_iff.mpr hm₁)
  have hmB : ((min m₁ m₂ : ℤ) : WithTop ℤ) ≤ B.diagIndex :=
    le_trans (WithTop.coe_le_coe.mpr (min_le_right _ _)) (le_diagIndex_iff.mpr hm₂)
  have hmAB : ((min m₁ m₂ : ℤ) : WithTop ℤ) ≤ (A + B).diagIndex :=
    le_trans (le_min hmA hmB) (min_diagIndex_le_diagIndex_add A B)
  simp only [LinearMap.add_apply, map_add, coeff_colOp]
  rw [finsum_apply_mul_eq_sum_range (A + B) hmAB, finsum_apply_mul_eq_sum_range A hmA,
    finsum_apply_mul_eq_sum_range B hmB, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_apply, add_mul]

/-- Scalar homogeneity of `colOp`. -/
theorem colOp_smul (s : R) (B : LowerHessenberg R) : colOp (s • B) = s • colOp B := by
  ext g k
  obtain ⟨m, hm⟩ := B.exists_diag_bound
  have hm' : (m : WithTop ℤ) ≤ B.diagIndex := le_diagIndex_iff.mpr hm
  simp only [LinearMap.smul_apply, PowerSeries.coeff_smul, smul_eq_mul, coeff_colOp]
  rw [finsum_apply_mul_eq_sum_range (s • B) (le_trans hm' (le_diagIndex_smul s B)),
    finsum_apply_mul_eq_sum_range B hm', Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_apply, smul_eq_mul, mul_assoc]

/-- Covariant `R`-algebra homomorphism `LowerHessenberg R →ₐ[R] Module.End R R⟦X⟧`. -/
noncomputable def colOpAlgHom : LowerHessenberg R →ₐ[R] Module.End R R⟦X⟧ where
  toFun := colOp
  map_one' := colOp_one
  map_mul' := colOp_mul
  map_zero' := by ext g k; simp [coeff_colOp]
  map_add' := colOp_add
  commutes' r := by
    change colOp (r • (1 : LowerHessenberg R)) = algebraMap R (Module.End R R⟦X⟧) r
    rw [colOp_smul, colOp_one]
    ext g
    simp [Algebra.algebraMap_eq_smul_one]

/-- Evaluation of `colOpAlgHom` at `B`. -/
@[simp] theorem colOpAlgHom_apply (B : LowerHessenberg R) : colOpAlgHom B = colOp B := by
  unfold colOpAlgHom; rfl

/-- Faithfulness of `B ↦ colOp B` over any commutative semiring `R`. -/
theorem colOp_injective : Function.Injective (colOp (R := R)) := fun A B h ↦ by
  ext k j
  have hj := DFunLike.congr_fun h (PowerSeries.X ^ j)
  rw [colOp_X_pow, colOp_X_pow] at hj
  simpa using congrArg (PowerSeries.coeff k) hj

end CommSemiring

end PolySeriesDuality

/-! ### 5. Entrywise, row-polynomial, and column-series actions of canonical generators -/

section GeneratorActions

section Semiring

variable {R : Type*} [Semiring R]

/-- Zero-th row of `derivD * A` vanishes identically. -/
@[simp, grind =] theorem derivD_mul_apply_zero (A : LowerHessenberg R) (k : ℕ) :
    ((derivD : LowerHessenberg R) * A) 0 k = 0 := by
  rw [mul_apply_eq_sum_of_subset derivD A 0 k (s := ∅)] <;> simp

/-- Entrywise formula for row `i + 1` of `derivD * A`. -/
@[simp, grind =] theorem derivD_mul_apply_succ (A : LowerHessenberg R) (i k : ℕ) :
    ((derivD : LowerHessenberg R) * A) (i + 1) k = ((i + 1 : ℕ) : R) * A i k := by
  rw [mul_apply_eq_finsum, finsum_eq_single _ i fun j hj ↦ by
    rw [derivD_apply, ite_eq_right (by omega), zero_mul]]
  simp

/-- Entrywise formula for `derivDTranspose * A`. -/
@[simp, grind =] theorem derivDTranspose_mul_apply (A : LowerHessenberg R) (i k : ℕ) :
    ((derivDTranspose : LowerHessenberg R) * A) i k = ((i + 1 : ℕ) : R) * A (i + 1) k := by
  rw [mul_apply_eq_finsum, finsum_eq_single _ (i + 1) fun j hj ↦ by
    rw [derivDTranspose_apply, ite_eq_right (by omega), zero_mul]]
  simp

/-- Entrywise formula for `A * derivD`. -/
@[simp, grind =] theorem mul_derivD_apply (A : LowerHessenberg R) (i k : ℕ) :
    (A * (derivD : LowerHessenberg R)) i k = A i (k + 1) * ((k + 1 : ℕ) : R) := by
  rw [mul_apply_eq_finsum, finsum_eq_single _ (k + 1) fun j hj ↦ by
    rw [derivD_apply, ite_eq_right (by omega), mul_zero]]
  simp

/-- Zero-th column of `A * derivDTranspose` vanishes identically. -/
@[simp, grind =] theorem mul_derivDTranspose_apply_zero (A : LowerHessenberg R) (i : ℕ) :
    (A * (derivDTranspose : LowerHessenberg R)) i 0 = 0 := by
  rw [mul_apply_eq_sum_of_subset A derivDTranspose i 0 (s := ∅)] <;> simp

/-- Entrywise formula for column `k + 1` of `A * derivDTranspose`. -/
@[simp, grind =] theorem mul_derivDTranspose_apply_succ (A : LowerHessenberg R) (i k : ℕ) :
    (A * (derivDTranspose : LowerHessenberg R)) i (k + 1) =
      A i k * ((k + 1 : ℕ) : R) := by
  rw [mul_apply_eq_finsum, finsum_eq_single _ k fun j hj ↦ by
    rw [derivDTranspose_apply, ite_eq_right (by omega), mul_zero]]
  simp

/-- Row-polynomial action of `shiftX` is multiplication by `Polynomial.X`. -/
@[simp] theorem rowOp_shiftX (p : R[X]) :
    rowOp (shiftX : LowerHessenberg R) p = Polynomial.X * p := by
  ext j
  rcases j with _ | j
  · simp [coeff_rowOp, Polynomial.sum]
  · rw [coeff_rowOp, Polynomial.coeff_X_mul, Polynomial.sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; simp [Polynomial.notMem_support_iff.mp hj]

/-- Row-polynomial action of `shiftXTranspose` is `Polynomial.divX`. -/
@[simp] theorem rowOp_shiftXTranspose (p : R[X]) :
    rowOp (shiftXTranspose : LowerHessenberg R) p = Polynomial.divX p := by
  ext j
  rw [coeff_rowOp, Polynomial.coeff_divX, Polynomial.sum, Finset.sum_eq_single (j + 1)]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; simp [Polynomial.notMem_support_iff.mp hj]

/-- Row-polynomial action of `derivD` is formal differentiation `Polynomial.derivative`. -/
@[simp] theorem rowOp_derivD (p : R[X]) :
    rowOp (derivD : LowerHessenberg R) p = Polynomial.derivative p := by
  ext j
  rw [coeff_rowOp, Polynomial.coeff_derivative, Polynomial.sum, Finset.sum_eq_single (j + 1)]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; simp [Polynomial.notMem_support_iff.mp hj]

/-- Row-polynomial action of `derivDTranspose` is `p ↦ X * derivative (X * p)`. -/
@[simp] theorem rowOp_derivDTranspose (p : R[X]) :
    rowOp (derivDTranspose : LowerHessenberg R) p =
      Polynomial.X * Polynomial.derivative (Polynomial.X * p) := by
  ext j
  rcases j with _ | j
  · simp [coeff_rowOp, Polynomial.sum]
  · rw [coeff_rowOp, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_X_mul, Polynomial.sum, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; simp [Polynomial.notMem_support_iff.mp hj]

/-- Right multiplication by `shiftXTranspose` applies `Polynomial.divX` to each row polynomial:
`(A * shiftXTranspose).rowPoly k = Polynomial.divX (A.rowPoly k)`. -/
@[simp] theorem rowPoly_mul_shiftXTranspose (A : LowerHessenberg R) (k : ℕ) :
    (A * shiftXTranspose).rowPoly k = Polynomial.divX (A.rowPoly k) := by
  rw [← rowOp_rowPoly, rowOp_shiftXTranspose]

/-- Right multiplication by `derivDTranspose` applies `p ↦ X * derivative (X * p)` to each row
polynomial. -/
@[simp] theorem rowPoly_mul_derivDTranspose (A : LowerHessenberg R) (k : ℕ) :
    (A * derivDTranspose).rowPoly k =
      Polynomial.X * Polynomial.derivative (Polynomial.X * A.rowPoly k) := by
  rw [← rowOp_rowPoly, rowOp_derivDTranspose]

/-- Left multiplication by `derivD` sends `(derivD * A).rowPoly 0 = 0`. -/
theorem rowPoly_derivD_mul_zero (A : LowerHessenberg R) :
    (derivD * A).rowPoly 0 = 0 := by ext j; simp

/-- Left multiplication by `derivD` sends `(derivD * A).rowPoly (k + 1) = (k + 1) • A.rowPoly k`.
-/
theorem rowPoly_derivD_mul_succ (A : LowerHessenberg R) (k : ℕ) :
    (derivD * A).rowPoly (k + 1) = ((k + 1 : ℕ) : R) • A.rowPoly k := by
  ext j; simp [smul_eq_mul]

/-- Unified row-polynomial formula `(derivD * A).rowPoly k = k • A.rowPoly (k - 1)`. -/
theorem rowPoly_derivD_mul (A : LowerHessenberg R) (k : ℕ) :
    (derivD * A).rowPoly k = (k : R) • A.rowPoly (k - 1) := by
  cases k with
  | zero => simp [rowPoly_derivD_mul_zero]
  | succ k => simpa using rowPoly_derivD_mul_succ A k

/-- Right multiplication by `derivDTranspose` sends `(A * derivDTranspose).colSeries 0 = 0`. -/
theorem colSeries_mul_derivDTranspose_zero (A : LowerHessenberg R) :
    (A * derivDTranspose).colSeries 0 = 0 := by ext k; simp

/-- Right multiplication by `derivDTranspose` sends
`(A * derivDTranspose).colSeries (j + 1) = (j + 1) • A.colSeries j`. -/
theorem colSeries_mul_derivDTranspose_succ (A : LowerHessenberg R) (j : ℕ) :
    (A * derivDTranspose).colSeries (j + 1) = ((j + 1 : ℕ) : R) • A.colSeries j := by
  ext k
  rw [coeff_colSeries, mul_derivDTranspose_apply_succ, PowerSeries.coeff_smul, coeff_colSeries,
    smul_eq_mul]
  simpa [Nat.cast_add, Nat.cast_one] using (Nat.cast_commute (j + 1) (A k j)).eq.symm

/-- Unified column-series formula `(A * derivDTranspose).colSeries j = j • A.colSeries (j - 1)`.
-/
theorem colSeries_mul_derivDTranspose (A : LowerHessenberg R) (j : ℕ) :
    (A * derivDTranspose).colSeries j = (j : R) • A.colSeries (j - 1) := by
  cases j with
  | zero => simp [colSeries_mul_derivDTranspose_zero]
  | succ j => simpa using colSeries_mul_derivDTranspose_succ A j

/-- Right multiplication by `shiftXTranspose` shifts column series upward:
`(A * shiftXTranspose).colSeries j = A.colSeries (j + 1)`. -/
theorem colSeries_mul_shiftXTranspose (A : LowerHessenberg R) (j : ℕ) :
    (A * shiftXTranspose).colSeries j = A.colSeries (j + 1) := by
  ext k; simp

/-- Left multiplication by `shiftXTranspose` multiplies each column formal power series by `X`. -/
@[simp] theorem colSeries_shiftXTranspose_mul (A : LowerHessenberg R) (j : ℕ) :
    (shiftXTranspose * A).colSeries j = PowerSeries.X * A.colSeries j := by
  ext k
  rcases k with _ | k
  · simp
  · rw [coeff_colSeries, shiftXTranspose_mul_apply_succ, PowerSeries.coeff_succ_X_mul,
      coeff_colSeries]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Column-series action of `shiftX` shifts coefficients downward by one index. -/
@[simp] theorem colOp_shiftX (g : R⟦X⟧) :
    colOp (shiftX : LowerHessenberg R) g = PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) g := by
  ext k
  rw [coeff_colOp, PowerSeries.coeff_mk, finsum_eq_single _ (k + 1) fun j hj ↦ by
    rw [shiftX_apply, ite_eq_right (by omega), zero_mul]]
  simp

/-- Column-series action of `shiftXTranspose` is multiplication by `PowerSeries.X`. -/
@[simp] theorem colOp_shiftXTranspose (g : R⟦X⟧) :
    colOp (shiftXTranspose : LowerHessenberg R) g = PowerSeries.X * g := by
  ext k
  rcases k with _ | k
  · simp [finsum_eq_zero_of_forall_eq_zero]
  · rw [coeff_colOp, PowerSeries.coeff_succ_X_mul, finsum_eq_single _ k fun j hj ↦ by
      rw [shiftXTranspose_apply, ite_eq_right (by omega), zero_mul]]
    simp

/-- Column-series action of `derivD` is `g ↦ X * derivative (X * g)`. -/
@[simp] theorem colOp_derivD (g : R⟦X⟧) :
    colOp (derivD : LowerHessenberg R) g =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.X * g) := by
  ext k
  rcases k with _ | k
  · simp [finsum_eq_zero_of_forall_eq_zero]
  · rw [coeff_colOp, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_succ_X_mul, finsum_eq_single _ k fun j hj ↦ by
        rw [derivD_apply, ite_eq_right (by omega), zero_mul]]
    simp [mul_comm]

/-- Column-series action of `derivDTranspose` is formal differentiation `PowerSeries.derivative`.
-/
@[simp] theorem colOp_derivDTranspose (g : R⟦X⟧) :
    colOp (derivDTranspose : LowerHessenberg R) g = PowerSeries.derivative g := by
  ext k
  rw [coeff_colOp, PowerSeries.coeff_derivative, finsum_eq_single _ (k + 1) fun j hj ↦ by
    rw [derivDTranspose_apply, ite_eq_right hj.symm, zero_mul]]
  simp [mul_comm]

/-- Left multiplication by `derivD` applies `f ↦ X * derivative (X * f)` to each column series.
-/
@[simp] theorem colSeries_derivD_mul (A : LowerHessenberg R) (j : ℕ) :
    (derivD * A).colSeries j =
      PowerSeries.X * PowerSeries.derivative (PowerSeries.X * A.colSeries j) := by
  rw [← colOp_colSeries, colOp_derivD]

/-- Left multiplication by `derivDTranspose` differentiates each column formal power series. -/
@[simp] theorem colSeries_derivDTranspose_mul (A : LowerHessenberg R) (j : ℕ) :
    (derivDTranspose * A).colSeries j = PowerSeries.derivative (A.colSeries j) := by
  rw [← colOp_colSeries, colOp_derivDTranspose]

end CommSemiring

end GeneratorActions

end PaperLib.Matrix.LowerHessenberg

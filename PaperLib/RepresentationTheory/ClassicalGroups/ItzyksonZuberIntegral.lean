/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.CauchyExponential
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.RepresentationTheory.ClassicalGroups.RationalPieri
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryWeylIntegration
public import PaperLib.RepresentationTheory.Compact.CommutatorIntegral
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Bialternant
import TauCeti.Combinatorics.Young.HookLength.BetaNumbers
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Fin.StrictAnti
import TauCeti.Data.Nat.Factorial.SuperFactorial
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Unitary
import TauCeti.RepresentationTheory.ClassicalGroups.HookContent
import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Irreducible
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import TauCeti.RepresentationTheory.Compact.UnitaryModel
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# The Harish-Chandra--Itzykson--Zuber Integral

This module defines the Harish-Chandra--Itzykson--Zuber (HCIZ) unitary matrix integral
`Matrix.hcizIntegral X Y = ∫_{U(N)} exp(tr(X U Y Uᴴ)) dU` for arbitrary $N \times N$ complex
matrices, establishes its invariance and spectral properties, proves the unitary Haar Schur
orthogonality identity for `Matrix.schurEval`, derives the full Cauchy--Schur character expansion of
`Matrix.hcizIntegral`, and proves the classical Harish-Chandra--Itzykson--Zuber determinant formula
for all $N \in \mathbb{N}$.

## Main declarations

* `Matrix.vandermondeProd`, `Matrix.vandermondeProd_def`, `Matrix.vandermondeProd_fin_zero`,
  `Matrix.vandermondeProd_fin_one`, `Matrix.vandermondeProd_fin_two`,
  `Matrix.vandermondeProd_eq_eval_alternant`, `Matrix.vandermondeProd_ne_zero_iff`:
  the descending-index Vandermonde product $\Delta(x) = \prod_{0 \le i < j < N} (x_i - x_j)$.
* `Matrix.hcizIntegral`, `Matrix.hcizIntegral_def`, `Matrix.hcizIntegral_zero_left`,
  `Matrix.hcizIntegral_zero_right`, `Matrix.hcizIntegral_one_left`,
  `Matrix.hcizIntegral_one_right`, `Matrix.hcizIntegral_smul_left`,
  `Matrix.hcizIntegral_smul_right`, `Matrix.hcizIntegral_add_scalar_left`,
  `Matrix.hcizIntegral_add_scalar_right`, `Matrix.hcizIntegral_conj_left`,
  `Matrix.hcizIntegral_conj_right`, `Matrix.hcizIntegral_symm`,
  `Matrix.hcizIntegral_transpose`, `Matrix.hcizIntegral_of_isHermitian`:
  the HCIZ integral and its algebraic, scaling, conjugation, symmetry, transpose, and spectral
  properties.
* `Matrix.schurEval_one_eq_weylDimension`, `Matrix.schurEval_one_eq_zero_of_lt_colLen`,
  `Matrix.schurEval_one_ne_zero_iff`, `Matrix.integral_haarProb_schurEval_conj`,
  `Matrix.integral_haarProb_unitaryGroup_mul_conj_entry`:
  unitary Haar entry and Schur character integrals.
* `Matrix.harishChandraItzyksonZuber_eq_tsum_schur`,
  `Matrix.harishChandraItzyksonZuber_eq_tsum_schurEval`:
  the Schur character expansion of `Matrix.hcizIntegral X Y` for all $X, Y \in M_N(\mathbb{C})$.
* `YoungDiagram.plancherelLinearWeight_div_weylDimension`,
  `Matrix.harishChandraItzyksonZuber_diagonal`, `Matrix.harishChandraItzyksonZuber_diagonal_div`,
  `Matrix.harishChandraItzyksonZuber_of_isHermitian`,
  `Matrix.harishChandraItzyksonZuber_diagonal_two`, `Matrix.hcizIntegral_two_witness`:
  the Harish-Chandra--Itzykson--Zuber determinant formula for all $N \in \mathbb{N}$ and its
  $N = 2$ specialization.
-/

public section

open MeasureTheory Finset
open scoped BigOperators Nat Matrix

namespace Matrix

/-! ### 1. Descending Vandermonde product -/

section VandermondeProd

variable {R : Type*} [CommRing R]

/-- Descending-index Vandermonde product $\Delta(x) := \prod_{0 \le i < j < N} (x_i - x_j)$ over
any commutative ring `R`. -/
@[expose]
def vandermondeProd {N : ℕ} (x : Fin N → R) : R :=
  ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)

/-- Definitional expansion of `Matrix.vandermondeProd`. -/
theorem vandermondeProd_def {N : ℕ} (x : Fin N → R) :
    Matrix.vandermondeProd x = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j) :=
  rfl

/-- For `N = 0`, `Matrix.vandermondeProd x = 1`. -/
@[simp, grind =]
theorem vandermondeProd_fin_zero (x : Fin 0 → R) : Matrix.vandermondeProd x = 1 := by
  simp [vandermondeProd_def]

/-- For `N = 1`, `Matrix.vandermondeProd x = 1`. -/
@[simp, grind =]
theorem vandermondeProd_fin_one (x : Fin 1 → R) : Matrix.vandermondeProd x = 1 := by
  rw [vandermondeProd_def, Fin.prod_univ_one]
  have h : Finset.Ioi (0 : Fin 1) = ∅ := by ext j; fin_cases j; simp
  rw [h, Finset.prod_empty]

/-- For `N = 2`, `Matrix.vandermondeProd x = x 0 - x 1`. -/
@[simp, grind =]
theorem vandermondeProd_fin_two (x : Fin 2 → R) : Matrix.vandermondeProd x = x 0 - x 1 := by
  rw [vandermondeProd_def, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Evaluation of the staircase alternant polynomial `TauCeti.alternant (Fin N) R (N - 1 - j)`
recovers `Matrix.vandermondeProd`. -/
theorem vandermondeProd_eq_eval_alternant {N : ℕ} (x : Fin N → R) :
    Matrix.vandermondeProd x =
      MvPolynomial.eval x (TauCeti.alternant (Fin N) R fun j ↦ N - 1 - (j : ℕ)) := by
  rw [TauCeti.alternant_staircase_eq_prod_sub, map_prod, vandermondeProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Over an integral domain `R`, `Matrix.vandermondeProd x ≠ 0` iff `x` has pairwise distinct
entries. -/
theorem vandermondeProd_ne_zero_iff [IsDomain R] {N : ℕ} (x : Fin N → R) :
    Matrix.vandermondeProd x ≠ 0 ↔ Function.Injective x := by
  rw [vandermondeProd_def, Finset.prod_ne_zero_iff]
  refine ⟨fun h i j hij ↦ ?_, fun hinj i _ ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hmem := h i (Finset.mem_univ i)
      rw [Finset.prod_ne_zero_iff] at hmem
      exact absurd (sub_eq_zero.mpr hij) (hmem j (Finset.mem_Ioi.mpr hlt))
    · rfl
    · have hmem := h j (Finset.mem_univ j)
      rw [Finset.prod_ne_zero_iff] at hmem
      exact absurd (sub_eq_zero.mpr hij.symm) (hmem i (Finset.mem_Ioi.mpr hgt))
  · rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne (hinj heq)

end VandermondeProd

/-! ### 2. The Harish-Chandra--Itzykson--Zuber integral and its symmetries -/

section HCIZDef

/-- The **Harish-Chandra--Itzykson--Zuber (HCIZ) integral** on $M_N(\mathbb{C})$:
$I_N[X, Y] := \int_{U(N)} \exp(\mathrm{tr}(X U Y U^{\dagger}))\,dU$,
integrated against the normalized Haar probability measure on `Matrix.unitaryGroup (Fin N) ℂ`. -/
@[expose]
noncomputable def hcizIntegral {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
    Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)

/-- Definitional expansion of `Matrix.hcizIntegral`. -/
theorem hcizIntegral_def {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X Y =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) :=
  rfl

/-- Vanishing left argument: $I_N[0, Y] = 1$. -/
@[simp, grind =]
theorem hcizIntegral_zero_left {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral (0 : Matrix (Fin N) (Fin N) ℂ) Y = 1 := by
  rw [hcizIntegral_def]
  simp [MeasureTheory.integral_const]

/-- Vanishing right argument: $I_N[X, 0] = 1$. -/
@[simp, grind =]
theorem hcizIntegral_zero_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  rw [hcizIntegral_def]
  simp [MeasureTheory.integral_const]

private theorem trace_conj_unitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.trace ((U : Matrix (Fin N) (Fin N) ℂ) * A * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      Matrix.trace A := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul]

/-- Identity left argument: $I_N[1, Y] = \exp(\mathrm{tr}\,Y)$. -/
@[simp, grind =]
theorem hcizIntegral_one_left {N : ℕ} (Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral (1 : Matrix (Fin N) (Fin N) ℂ) Y = Complex.exp (Matrix.trace Y) := by
  rw [hcizIntegral_def]
  have h : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace ((1 : Matrix (Fin N) (Fin N) ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ) * Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun _ ↦ Complex.exp (Matrix.trace Y) := by
    funext U
    rw [Matrix.one_mul, trace_conj_unitary]
  rw [h, MeasureTheory.integral_const]
  simp

/-- Identity right argument: $I_N[X, 1] = \exp(\mathrm{tr}\,X)$. -/
@[simp, grind =]
theorem hcizIntegral_one_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X (1 : Matrix (Fin N) (Fin N) ℂ) = Complex.exp (Matrix.trace X) := by
  rw [hcizIntegral_def]
  have h : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) *
        (1 : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun _ ↦ Complex.exp (Matrix.trace X) := by
    funext U
    rw [Matrix.mul_one, Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star,
      Unitary.coe_mul_star_self, Matrix.mul_one]
  rw [h, MeasureTheory.integral_const]
  simp

/-- Scalar transfer in `Matrix.hcizIntegral`: $I_N[c X, Y] = I_N[X, c Y]$. -/
theorem hcizIntegral_smul_left {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral (c • X) Y = Matrix.hcizIntegral X (c • Y) := by
  rw [hcizIntegral_def, hcizIntegral_def]
  congr 1; funext U
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]

/-- Symmetric scalar transfer: $I_N[X, c Y] = I_N[c X, Y]$. -/
theorem hcizIntegral_smul_right {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X (c • Y) = Matrix.hcizIntegral (c • X) Y :=
  (hcizIntegral_smul_left c X Y).symm

/-- Scalar shift on the left: $I_N[X + c \cdot 1, Y] = e^{c\,\mathrm{tr}\,Y} I_N[X, Y]$. -/
theorem hcizIntegral_add_scalar_left {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral (X + c • (1 : Matrix (Fin N) (Fin N) ℂ)) Y =
      Complex.exp (c * Matrix.trace Y) * Matrix.hcizIntegral X Y := by
  rw [hcizIntegral_def, hcizIntegral_def, ← MeasureTheory.integral_const_mul]
  congr 1; funext U
  have htr : Matrix.trace ((X + c • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (U : Matrix (Fin N) (Fin N) ℂ) * Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      c * Matrix.trace Y + Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, trace_conj_unitary, smul_eq_mul]
    ring
  rw [htr, Complex.exp_add]

/-- Scalar shift on the right: $I_N[X, Y + c \cdot 1] = e^{c\,\mathrm{tr}\,X} I_N[X, Y]$. -/
theorem hcizIntegral_add_scalar_right {N : ℕ} (c : ℂ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X (Y + c • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      Complex.exp (c * Matrix.trace X) * Matrix.hcizIntegral X Y := by
  rw [hcizIntegral_def, hcizIntegral_def, ← MeasureTheory.integral_const_mul]
  congr 1; funext U
  have htr : Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) *
      (Y + c • (1 : Matrix (Fin N) (Fin N) ℂ)) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
      c * Matrix.trace X + Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc X (U : Matrix (Fin N) (Fin N) ℂ) (U : Matrix (Fin N) (Fin N) ℂ)ᴴ,
      ← Matrix.star_eq_conjTranspose, ← Unitary.coe_star, Unitary.coe_mul_star_self,
      Matrix.mul_one]
    ring
  rw [htr, Complex.exp_add]

/-- Left unitary conjugation invariance: $I_N[V X V^{\dagger}, Y] = I_N[X, Y]$ for all
$V \in U(N)$. -/
theorem hcizIntegral_conj_left {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral ((V : Matrix (Fin N) (Fin N) ℂ) * X *
      (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) Y = Matrix.hcizIntegral X Y := by
  rw [hcizIntegral_def, hcizIntegral_def]
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (((V : Matrix (Fin N) (Fin N) ℂ) * X *
        (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        Complex.exp (Matrix.trace (X * ((V⁻¹ * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) * Y * ((V⁻¹ * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
    funext U
    have hVinv : ((V⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      simp [Matrix.star_eq_conjTranspose]
    have htr : Matrix.trace (((V : Matrix (Fin N) (Fin N) ℂ) * X *
        (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
        Matrix.trace (X * ((V⁻¹ * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) * Y * ((V⁻¹ * U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
      have hassoc : ((V : Matrix (Fin N) (Fin N) ℂ) * X *
          (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ =
          (V : Matrix (Fin N) (Fin N) ℂ) * (X * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ *
            (U : Matrix (Fin N) (Fin N) ℂ) * Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace_mul_comm (V : Matrix (Fin N) (Fin N) ℂ)]
      congr 1
      simp only [Submonoid.coe_mul, hVinv, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [htr]
  rw [hfun]
  exact integral_unitaryGroup_mul_left
    (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)))
    V⁻¹

/-- Right unitary conjugation invariance: $I_N[X, V Y V^{\dagger}] = I_N[X, Y]$ for all
$V \in U(N)$. -/
theorem hcizIntegral_conj_right {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X ((V : Matrix (Fin N) (Fin N) ℂ) * Y *
      (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) = Matrix.hcizIntegral X Y := by
  rw [hcizIntegral_def, hcizIntegral_def]
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) *
        ((V : Matrix (Fin N) (Fin N) ℂ) * Y * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        Complex.exp (Matrix.trace (X * ((U * V : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) * Y * ((U * V : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
    funext U
    congr 2
    simp only [Submonoid.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hfun]
  exact integral_unitaryGroup_mul_right
    (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)))
    V

/-- Argument symmetry of the HCIZ integral: $I_N[X, Y] = I_N[Y, X]$. -/
theorem hcizIntegral_symm {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X Y = Matrix.hcizIntegral Y X := by
  rw [hcizIntegral_def, hcizIntegral_def]
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        Complex.exp (Matrix.trace (Y * ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) * X * ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
    funext U
    have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
      simp [Matrix.star_eq_conjTranspose]
    have htr : Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
        Matrix.trace (Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * X *
          (U : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
      simp only [Matrix.mul_assoc]
    rw [htr, hUinv, Matrix.conjTranspose_conjTranspose]
  rw [hfun]
  exact integral_unitaryGroup_inv
    (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (Y * (U : Matrix (Fin N) (Fin N) ℂ) * X *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)))

private def entryConjUnitaryHom (N : ℕ) :
    Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin N) ℂ where
  toFun U := ⟨(U : Matrix (Fin N) (Fin N) ℂ).map (starRingEnd ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    refine Matrix.ext fun i j ↦ ?_
    have hU := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.2) i) j
    have hU' := congrArg (starRingEnd ℂ) hU
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hU'⟩
  map_one' := Subtype.ext <| by ext i j; simp [Matrix.one_apply, apply_ite]
  map_mul' U V := Subtype.ext <| by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]

private theorem continuous_entryConjUnitaryHom (N : ℕ) :
    Continuous (entryConjUnitaryHom N) := by
  refine continuous_induced_rng.mpr (continuous_matrix fun i j ↦ ?_)
  exact Complex.continuous_conj.comp
    ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

private theorem entryConjUnitaryHom_involutive (N : ℕ) :
    Function.Involutive (entryConjUnitaryHom N) := fun U ↦ by
  apply Subtype.ext
  ext i j
  simp [entryConjUnitaryHom]

private theorem measurePreserving_entryConjUnitaryHom (N : ℕ) :
    MeasurePreserving (entryConjUnitaryHom N)
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := by
  have hcont := continuous_entryConjUnitaryHom N
  have hsurj : Function.Surjective (entryConjUnitaryHom N) :=
    (entryConjUnitaryHom_involutive N).surjective
  have hinv_map : (Measure.map (entryConjUnitaryHom N)
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map (entryConjUnitaryHom N).toMulHom hcont.measurable hsurj
  refine ⟨hcont.measurable, Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_⟩
  rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ,
    MeasureTheory.measure_univ]

/-- Transpose invariance of the HCIZ integral: $I_N[X^{\mathsf{T}}, Y^{\mathsf{T}}] = I_N[X, Y]$.
-/
theorem hcizIntegral_transpose {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral Xᵀ Yᵀ = Matrix.hcizIntegral X Y := by
  rw [hcizIntegral_def, hcizIntegral_def]
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Complex.exp (Matrix.trace (Xᵀ * (U : Matrix (Fin N) (Fin N) ℂ) * Yᵀ *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        Complex.exp (Matrix.trace (X * ((entryConjUnitaryHom N U : Matrix.unitaryGroup (Fin N) ℂ) :
          Matrix (Fin N) (Fin N) ℂ) * Y * ((entryConjUnitaryHom N U :
          Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
    funext U
    congr 1
    have hconjT : ((entryConjUnitaryHom N U : Matrix.unitaryGroup (Fin N) ℂ) :
        Matrix (Fin N) (Fin N) ℂ) = ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᵀ := by
      ext i j; simp [entryConjUnitaryHom, Matrix.conjTranspose_apply]
    have hHTH : ((U : Matrix (Fin N) (Fin N) ℂ)ᴴ)ᵀᴴ = (U : Matrix (Fin N) (Fin N) ℂ)ᵀ := by
      ext i j; simp
    rw [← Matrix.trace_transpose, hconjT, hHTH]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ X]
    simp only [← Matrix.mul_assoc]
  let eMeas : Matrix.unitaryGroup (Fin N) ℂ ≃ᵐ Matrix.unitaryGroup (Fin N) ℂ :=
    { toFun := entryConjUnitaryHom N
      invFun := entryConjUnitaryHom N
      left_inv := entryConjUnitaryHom_involutive N
      right_inv := entryConjUnitaryHom_involutive N
      measurable_toFun := (continuous_entryConjUnitaryHom N).measurable
      measurable_invFun := (continuous_entryConjUnitaryHom N).measurable }
  have hmp : MeasurePreserving eMeas
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))
      (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    measurePreserving_entryConjUnitaryHom N
  rw [hfun]
  exact hmp.integral_comp' fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
    Complex.exp (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
      (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))

/-- Spectral reduction of `Matrix.hcizIntegral` for Hermitian matrices $X, Y \in M_N(\mathbb{C})$
to diagonal matrices of their eigenvalues. -/
theorem hcizIntegral_of_isHermitian {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    Matrix.hcizIntegral X Y =
      Matrix.hcizIntegral
        (Matrix.diagonal fun i ↦ (hX.eigenvalues i : ℂ))
        (Matrix.diagonal fun i ↦ (hY.eigenvalues i : ℂ)) := by
  have hXeq : X = (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    conv_lhs => rw [hX.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
  have hYeq : Y = (hY.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (hY.eigenvalues i : ℂ)) *
      (hY.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    conv_lhs => rw [hY.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
  conv_lhs => rw [hXeq, hYeq]
  rw [hcizIntegral_conj_left hX.eigenvectorUnitary,
    hcizIntegral_conj_right hY.eigenvectorUnitary]

end HCIZDef

/-! ### 3. Unitary Haar orthogonality and HCIZ Schur character expansion -/

section CharacterExpansion

/-- On the $N \times N$ identity matrix, `Matrix.schurEval μ 1` vanishes when $\ell(\mu) > N$. -/
theorem schurEval_one_eq_zero_of_lt_colLen {N m : ℕ} {μ : m.Partition}
    (hN : N < (YoungDiagram.ofPartition μ).colLen 0) :
    Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ) = 0 :=
  Matrix.schurEval_eq_zero_of_lt_colLen hN 1

/-- On the $N \times N$ identity matrix, when $\ell(\mu) \le N$, `Matrix.schurEval μ 1` equals the
Weyl dimension $s_\mu(1_N) = \dim V_{\mu}(\mathbb{C}^N)$. -/
theorem schurEval_one_eq_weylDimension {N m : ℕ} {μ : m.Partition}
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N) :
    Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ) =
      (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ) := by
  rw [Matrix.schurEval_one]
  have hchar := TauCeti.char_weylFDRepOfShape_ofPartition_diagonal (k := ℂ) (n := N) μ 1
  have hchar' : (TauCeti.weylFDRepOfShape ℂ N (YoungDiagram.ofPartition μ)).character
      (TauCeti.diagGL 1) =
      MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℂ)) (TauCeti.schurPoly (Fin N) ℂ μ) := by
    simpa using hchar
  rw [← hchar']
  have hdiag1 : TauCeti.diagGL (1 : Fin N → ℂˣ) = 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag1, FDRep.char_one]
  change (Module.finrank ℂ ↥(TauCeti.weylModuleOfShape ℂ N
    (YoungDiagram.ofPartition μ)).toSubmodule : ℂ) = _
  rw [TauCeti.finrank_weylModuleOfShape_eq_weylDimension ℂ N hμ]

/-- Characterization of nonvanishing of `Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ)`. -/
theorem schurEval_one_ne_zero_iff {N m : ℕ} (μ : m.Partition) :
    Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ) ≠ 0 ↔
      (YoungDiagram.ofPartition μ).colLen 0 ≤ N := by
  constructor
  · intro hne
    by_contra hlt
    exact hne (schurEval_one_eq_zero_of_lt_colLen (Nat.lt_of_not_le hlt))
  · intro hle
    rw [schurEval_one_eq_weylDimension hle]
    exact Nat.cast_ne_zero.mpr (TauCeti.weylDimension_pos _).ne'

private theorem continuous_schurEval_conj {N m : ℕ} (μ : m.Partition)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by
  refine (Matrix.continuous_schurEval μ).comp ?_
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    continuous_subtype_val.matrix_conjTranspose

private theorem schurEval_eq_char_weylRepOfShape_on_unitary {N m : ℕ} (μ : m.Partition)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    Matrix.schurEval μ (U : Matrix (Fin N) (Fin N) ℂ) =
      (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition μ)).character
        (Unitary.toUnits U) := by
  obtain ⟨θ, hconj⟩ := TauCeti.exists_isConj_unitaryTorusHom U
  obtain ⟨C, hC⟩ := isConj_iff.mp hconj
  have hCmat : (C : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
      ((C⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (TauCeti.unitaryTorusHom (Fin N) θ : Matrix (Fin N) (Fin N) ℂ) := by
    simpa [Submonoid.coe_mul] using congrArg Subtype.val hC
  have hschur : Matrix.schurEval μ (U : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.schurEval μ (TauCeti.unitaryTorusHom (Fin N) θ : Matrix (Fin N) (Fin N) ℂ) := by
    let Cu : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits C
    have hCinv : ((C⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
        (Cu : Matrix (Fin N) (Fin N) ℂ)⁻¹ := by
      rw [← Matrix.coe_units_inv]
      rfl
    rw [← hCmat, hCinv]
    exact (Matrix.schurEval_conj μ (U : Matrix (Fin N) (Fin N) ℂ) Cu).symm
  have hchar : (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition μ)).character
      (Unitary.toUnits U) =
      (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition μ)).character
        (Unitary.toUnits (TauCeti.unitaryTorusHom (Fin N) θ)) := by
    have hCgl : Unitary.toUnits C * Unitary.toUnits U * (Unitary.toUnits C)⁻¹ =
        Unitary.toUnits (TauCeti.unitaryTorusHom (Fin N) θ) := by
      rw [← map_inv, ← map_mul, ← map_mul, hC]
    rw [← hCgl, Representation.char_conj]
  rw [hschur, hchar, TauCeti.coe_unitaryTorusHom, Matrix.schurEval_diagonal,
    TauCeti.toUnits_unitaryTorusHom, TauCeti.char_weylRepOfShape_ofPartition_diagonal]
  rfl

private theorem integral_haarProb_schurEval_conj_unitary {N m : ℕ} (μ : m.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N)
    (X Y : Matrix.unitaryGroup (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Matrix.schurEval μ ((X : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
        (Y : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
        Matrix.schurEval μ (X : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.schurEval μ (Y : Matrix (Fin N) (Fin N) ℂ) := by
  let hpol := TauCeti.isPolynomialRep_weylRepOfShape N (YoungDiagram.ofPartition μ)
  let hrat : TauCeti.IsRationalRep
      (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition μ)) := hpol.isRationalRep
  let _ : Representation.IsIrreducible
      (TauCeti.weylRepOfShape ℂ N (YoungDiagram.ofPartition μ)) :=
    (TauCeti.isIrreducible_weylRepOfShape_iff (k := ℂ) (n := N)
      (YoungDiagram.ofPartition μ)).mpr hμ
  let π₀ := TauCeti.rationalToUnitaryContRep hrat
  have hπ₀ := TauCeti.continuous_rationalToUnitaryContRep hrat
  have hirr₀ : π₀.toRepresentation.IsIrreducible :=
    TauCeti.isIrreducible_rationalToUnitaryContRep hrat
  obtain ⟨e, he⟩ := π₀.exists_isUnitary_congr hπ₀
  let π := ContinuousLinearEquiv.congr e π₀
  have hπ : Continuous π := ContinuousLinearEquiv.continuous_congr e hπ₀
  have hirr : π.toRepresentation.IsIrreducible :=
    ContinuousLinearEquiv.isIrreducible_congr e hirr₀
  have hchar : ∀ V : Matrix.unitaryGroup (Fin N) ℂ,
      ContRepresentation.character π hπ V = Matrix.schurEval μ (V : Matrix (Fin N) (Fin N) ℂ) :=
    fun V ↦ by
      rw [schurEval_eq_char_weylRepOfShape_on_unitary μ V,
        ← TauCeti.character_rationalToUnitaryContRep hrat V]
      have heq : π₀.character hπ₀ V = π.character hπ V := by
        rw [ContRepresentation.character_apply, ContRepresentation.character_apply]
        have hV : (π V : _ →ₗ[ℂ] _) = e.toLinearEquiv.conj (π₀ V : _ →ₗ[ℂ] _) :=
          LinearMap.ext fun z ↦ by simp [π, LinearEquiv.conj_apply]
        rw [hV, LinearMap.trace_conj']
      exact heq.symm
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Matrix.schurEval μ ((X : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
        (Y : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) =
      fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        ContRepresentation.character π hπ (X * U * Y * U⁻¹) := by
    funext U
    rw [hchar (X * U * Y * U⁻¹)]
    simp [Submonoid.coe_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  rw [hfun, ContRepresentation.integral_character_mul_conj π hπ he hirr X Y, hchar X, hchar Y]
  congr 2
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ
      ↥(TauCeti.weylModuleOfShape ℂ N (YoungDiagram.ofPartition μ)).toSubmodule))) =
      TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) := by
    rw [finrank_euclideanSpace_fin, TauCeti.finrank_weylModuleOfShape_eq_weylDimension ℂ N hμ]
  rw [hdim]

private theorem schurEval_left_mul_eq_mvPolynomial {N m : ℕ} (μ : m.Partition)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ P : MvPolynomial (Fin N × Fin N) ℂ,
      ∀ X : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurEval μ (X * M) = MvPolynomial.eval (fun ij ↦ X ij.1 ij.2) P := by
  refine ⟨MvPolynomial.C ((m.factorial : ℂ)⁻¹) *
    ∑ I : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m),
      MvPolynomial.C ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
        ∏ a : Fin m, ∑ k : Fin N, MvPolynomial.X (I (σ a), k) * MvPolynomial.C (M k (I a)),
    fun X ↦ ?_⟩
  rw [Matrix.schurEval_def, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.spechtImmanant_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

private theorem integral_schurEval_left_mul_conj_eq_mvPolynomial {N m : ℕ} (μ : m.Partition)
    (Y : Matrix (Fin N) (Fin N) ℂ) :
    ∃ P : MvPolynomial (Fin N × Fin N) ℂ,
      ∀ X : Matrix (Fin N) (Fin N) ℂ,
        ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
          MvPolynomial.eval (fun ij ↦ X ij.1 ij.2) P := by
  let pTerm (I : Fin m → Fin N) (σ : Equiv.Perm (Fin m)) (k : Fin m → Fin N) :
      MvPolynomial (Fin N × Fin N) ℂ :=
    ∏ a : Fin m, MvPolynomial.X (I (σ a), k a)
  let cTerm (I : Fin m → Fin N) (σ : Equiv.Perm (Fin m)) (k : Fin m → Fin N) : ℂ :=
    (m.factorial : ℂ)⁻¹ * ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        ∏ a : Fin m, ((U : Matrix (Fin N) (Fin N) ℂ) * Y *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (k a) (I a)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)
  refine ⟨∑ I : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m → Fin N,
    MvPolynomial.C (cTerm I σ k) * pTerm I σ k, fun X ↦ ?_⟩
  have hpoint (U : Matrix.unitaryGroup (Fin N) ℂ) :
      Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) =
        ∑ I : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m), ∑ k : Fin m → Fin N,
          ((m.factorial : ℂ)⁻¹ * ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
            ∏ a : Fin m, ((U : Matrix (Fin N) (Fin N) ℂ) * Y *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (k a) (I a)) *
            MvPolynomial.eval (fun ij ↦ X ij.1 ij.2) (pTerm I σ k) := by
    rw [Matrix.schurEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Matrix.spechtImmanant_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : ∏ a : Fin m, (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (I (σ a)) (I a) =
        ∑ k : Fin m → Fin N,
          (∏ a : Fin m, ((U : Matrix (Fin N) (Fin N) ℂ) * Y *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (k a) (I a)) *
          ∏ a : Fin m, X (I (σ a)) (k a) := by
      have hmul_entry (a : Fin m) :
          (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
            (I (σ a)) (I a) =
            ∑ l : Fin N, X (I (σ a)) l *
              ((U : Matrix (Fin N) (Fin N) ℂ) * Y * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
                l (I a) := by
        rw [Matrix.mul_assoc X, Matrix.mul_assoc X, Matrix.mul_apply]
      simp_rw [hmul_entry, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ mul_comm _ _
    simp only [Matrix.submatrix_apply]
    rw [hprod]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [pTerm, map_prod, MvPolynomial.eval_X]
    ring
  have hint_prod (I : Fin m → Fin N) (σ : Equiv.Perm (Fin m)) (k : Fin m → Fin N) :
      Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        ((m.factorial : ℂ)⁻¹ * ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
          ∏ a : Fin m, ((U : Matrix (Fin N) (Fin N) ℂ) * Y *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) (k a) (I a)) *
          MvPolynomial.eval (fun ij ↦ X ij.1 ij.2) (pTerm I σ k))
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_const.mul ?_).mul continuous_const
    exact continuous_finsetProd _ fun a _ ↦
      ((continuous_subtype_val.mul continuous_const).mul
        continuous_subtype_val.matrix_conjTranspose).matrix_elem (k a) (I a)
  simp_rw [hpoint]
  rw [MeasureTheory.integral_finsetSum _ fun I _ ↦
      integrable_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun k _ ↦ hint_prod I σ k]
  simp only [map_sum, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun σ _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_prod I σ k]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_prod I σ k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

private theorem schurEval_right_mul_eq_mvPolynomial {N m : ℕ} (μ : m.Partition)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    ∃ P : MvPolynomial (Fin N × Fin N) ℂ,
      ∀ X : Matrix (Fin N) (Fin N) ℂ,
        Matrix.schurEval μ (M * X) = MvPolynomial.eval (fun ij ↦ X ij.1 ij.2) P := by
  refine ⟨MvPolynomial.C ((m.factorial : ℂ)⁻¹) *
    ∑ I : Fin m → Fin N, ∑ σ : Equiv.Perm (Fin m),
      MvPolynomial.C ((TauCeti.spechtChar μ σ : ℤ) : ℂ) *
        ∏ a : Fin m, ∑ k : Fin N, MvPolynomial.C (M (I (σ a)) k) * MvPolynomial.X (k, I a),
    fun X ↦ ?_⟩
  rw [Matrix.schurEval_def, map_mul, MvPolynomial.eval_C, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Matrix.spechtImmanant_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp [Matrix.submatrix_apply, Matrix.mul_apply]

private theorem schurEval_mul_comm {N m : ℕ} (μ : m.Partition)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.schurEval μ (A * B) = Matrix.schurEval μ (B * A) := by
  obtain ⟨PL, hPL⟩ := schurEval_left_mul_eq_mvPolynomial μ B
  obtain ⟨PR, hPR⟩ := schurEval_right_mul_eq_mvPolynomial μ B
  have heq : PL = PR := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun W hW ↦ by
    rw [← hPL W, ← hPR W]
    let Wu : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
      ⟨W, star W, Unitary.mul_star_self_of_mem hW, Unitary.star_mul_self_of_mem hW⟩
    have h1 : Wu.val * (B * W) * Wu.inv = W * B := by
      change W * (B * W) * star W = W * B
      rw [Matrix.mul_assoc W (B * W), Matrix.mul_assoc B W, Unitary.mul_star_self_of_mem hW,
        Matrix.mul_one]
    rw [← h1]
    exact Matrix.schurEval_conj_units μ (B * W) Wu
  rw [hPL A, heq, ← hPR A]

private theorem integral_haarProb_schurEval_conj_aux {N m : ℕ} (μ : m.Partition)
    (hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
        Matrix.schurEval μ X * Matrix.schurEval μ Y := by
  have hY_unitary (V : Matrix.unitaryGroup (Fin N) ℂ) :
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) *
          (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
        (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
          Matrix.schurEval μ X * Matrix.schurEval μ (V : Matrix (Fin N) (Fin N) ℂ) := by
    obtain ⟨PL, hPL⟩ := integral_schurEval_left_mul_conj_eq_mvPolynomial μ
      (V : Matrix (Fin N) (Fin N) ℂ)
    obtain ⟨PR0, hPR0⟩ := schurEval_left_mul_eq_mvPolynomial μ (1 : Matrix (Fin N) (Fin N) ℂ)
    let cY := (TauCeti.weylDimension
      (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
      Matrix.schurEval μ (V : Matrix (Fin N) (Fin N) ℂ)
    let PR : MvPolynomial (Fin N × Fin N) ℂ := MvPolynomial.C cY * PR0
    have heq : PL = PR := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun W hW ↦ by
      let Wu : Matrix.unitaryGroup (Fin N) ℂ := ⟨W, hW⟩
      have hPR_eval : MvPolynomial.eval (fun ij ↦ W ij.1 ij.2) PR =
          cY * Matrix.schurEval μ W := by
        simp only [PR, map_mul, MvPolynomial.eval_C, ← hPR0 W, Matrix.mul_one]
      rw [← hPL W, hPR_eval]
      have h := integral_haarProb_schurEval_conj_unitary μ hμ Wu V
      change ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Matrix.schurEval μ (W * (U : Matrix (Fin N) (Fin N) ℂ) *
          (V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
        (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
          Matrix.schurEval μ W * Matrix.schurEval μ (V : Matrix (Fin N) (Fin N) ℂ) at h
      rw [h]
      simp only [cY]
      ring
    rw [hPL X, heq]
    simp only [PR, map_mul, MvPolynomial.eval_C, ← hPR0 X, Matrix.mul_one, cY]
    ring
  have hswap (A B : Matrix (Fin N) (Fin N) ℂ) :
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Matrix.schurEval μ (A * (U : Matrix (Fin N) (Fin N) ℂ) * B *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        Matrix.schurEval μ (B * (U : Matrix (Fin N) (Fin N) ℂ) * A *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := by
    have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        Matrix.schurEval μ (A * (U : Matrix (Fin N) (Fin N) ℂ) * B *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) =
        fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
          Matrix.schurEval μ (B * ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
            Matrix (Fin N) (Fin N) ℂ) * A * ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) :
            Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
      funext U
      have hUinv : ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
        simp [Matrix.star_eq_conjTranspose]
      rw [hUinv, Matrix.conjTranspose_conjTranspose]
      let UuInv : (Matrix (Fin N) (Fin N) ℂ)ˣ := Unitary.toUnits U⁻¹
      calc Matrix.schurEval μ (A * (U : Matrix (Fin N) (Fin N) ℂ) * B *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
          = Matrix.schurEval μ (A * ((U : Matrix (Fin N) (Fin N) ℂ) * B *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.schurEval μ (((U : Matrix (Fin N) (Fin N) ℂ) * B *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) * A) := schurEval_mul_comm μ _ _
        _ = Matrix.schurEval μ (UuInv.val * (((U : Matrix (Fin N) (Fin N) ℂ) * B *
              (U : Matrix (Fin N) (Fin N) ℂ)ᴴ) * A) * UuInv.inv) :=
            (Matrix.schurEval_conj_units μ _ UuInv).symm
        _ = Matrix.schurEval μ (B * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ * A *
              (U : Matrix (Fin N) (Fin N) ℂ)) := by
            have h1 : UuInv.val = (U : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
              change ((U⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = _
              exact hUinv
            have h2 : UuInv.inv = (U : Matrix (Fin N) (Fin N) ℂ) := by
              change ((U⁻¹⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = _
              simp
            rw [h1, h2]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
                (U : Matrix (Fin N) (Fin N) ℂ),
              ← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self, Matrix.one_mul]
    rw [hfun]
    exact integral_unitaryGroup_inv (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      Matrix.schurEval μ (B * (U : Matrix (Fin N) (Fin N) ℂ) * A *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))
  obtain ⟨PL, hPL⟩ := integral_schurEval_left_mul_conj_eq_mvPolynomial μ X
  obtain ⟨PR0, hPR0⟩ := schurEval_left_mul_eq_mvPolynomial μ (1 : Matrix (Fin N) (Fin N) ℂ)
  let cX := (TauCeti.weylDimension
    (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ * Matrix.schurEval μ X
  let PR : MvPolynomial (Fin N × Fin N) ℂ := MvPolynomial.C cX * PR0
  have heq : PL = PR := MvPolynomial.eq_of_eval_eq_on_unitaryGroup fun W hW ↦ by
    let Wu : Matrix.unitaryGroup (Fin N) ℂ := ⟨W, hW⟩
    have hPR_eval : MvPolynomial.eval (fun ij ↦ W ij.1 ij.2) PR =
        cX * Matrix.schurEval μ W := by
      simp only [PR, map_mul, MvPolynomial.eval_C, ← hPR0 W, Matrix.mul_one]
    rw [← hPL W, hPR_eval]
    calc ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
          Matrix.schurEval μ (W * (U : Matrix (Fin N) (Fin N) ℂ) * X *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
          ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)
        = ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
            Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) *
              (Wu : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
            ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := hswap W X
      _ = (TauCeti.weylDimension
            (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ)⁻¹ *
            Matrix.schurEval μ X * Matrix.schurEval μ (Wu : Matrix (Fin N) (Fin N) ℂ) :=
          hY_unitary Wu
  rw [hswap X Y, hPL Y, heq]
  simp only [PR, map_mul, MvPolynomial.eval_C, ← hPR0 Y, Matrix.mul_one, cX]

/-- **Unitary Haar orthogonality of matrix Schur evaluations**: for any partition $\mu \vdash m$
and $X, Y \in M_N(\mathbb{C})$,
$\int_{U(N)} s_\mu(X U Y U^{\dagger})\,dU = s_\mu(1_N)^{-1} s_\mu(X) s_\mu(Y)$,
taking the value `0` when $\ell(\mu) > N$ via $0^{-1} = 0$. -/
theorem integral_haarProb_schurEval_conj {N m : ℕ} (μ : m.Partition)
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
        Matrix.schurEval μ X * Matrix.schurEval μ Y := by
  by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N
  · rw [schurEval_one_eq_weylDimension hμ]
    exact integral_haarProb_schurEval_conj_aux μ hμ X Y
  · have hlt : N < (YoungDiagram.ofPartition μ).colLen 0 := Nat.lt_of_not_le hμ
    simp [Matrix.schurEval_eq_zero_of_lt_colLen hlt]

/-- **Schur character expansion of the HCIZ integral** (`s_μ(1_N)` form):
$I_N[X, Y] = \sum_{m=0}^{\infty} \sum_{\mu \vdash m} d_\mu s_\mu(1_N)^{-1} s_\mu(X) s_\mu(Y)$.
-/
theorem harishChandraItzyksonZuber_eq_tsum_schurEval {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X Y =
      ∑' m : ℕ, ∑ μ : m.Partition,
        ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) *
          (Matrix.schurEval μ (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ *
          Matrix.schurEval μ X * Matrix.schurEval μ Y := by
  let F (m : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) : ℂ :=
    ∑ μ : m.Partition,
      ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) *
        Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
  have hcont_tr : Continuous (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      ‖Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)‖) := by
    refine Continuous.norm ?_
    simp only [Matrix.trace, Matrix.diag_apply]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact (((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
      continuous_subtype_val.matrix_conjTranspose).matrix_elem i i
  obtain ⟨B, hB⟩ := (isCompact_range hcont_tr).bddAbove
  let M : ℝ := max B 0
  have htr_le (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ‖Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)‖ ≤ M :=
    le_max_of_le_left (hB ⟨U, rfl⟩)
  have hF_eq (m : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
      F m U = (Matrix.trace (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)) ^ m / (m.factorial : ℂ) :=
    Matrix.sum_complex_plancherelLinearWeight_mul_schurEval _
  have hF_cont (m : ℕ) : Continuous (F m) :=
    continuous_finsetSum _ fun μ _ ↦ continuous_const.mul (continuous_schurEval_conj μ X Y)
  have hF_int (m : ℕ) : Integrable (F m) (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    (hF_cont m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF_norm_le (m : ℕ) (U : Matrix.unitaryGroup (Fin N) ℂ) :
      ‖F m U‖ ≤ M ^ m / (m.factorial : ℝ) := by
    rw [hF_eq, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (htr_le U) m)
      (Nat.cast_nonneg _)
  have hF_sum : Summable (fun m : ℕ ↦
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ, ‖F m U‖
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial M)
    have hint_le := integral_mono_of_nonneg
      (μ := TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ))
      (ae_of_all _ fun _ ↦ norm_nonneg _)
      (integrable_const (M ^ m / (m.factorial : ℝ)))
      (ae_of_all _ fun U ↦ hF_norm_le m U)
    simpa [MeasureTheory.integral_const, MeasureTheory.measure_univ] using hint_le
  have hhciz : Matrix.hcizIntegral X Y =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ, ∑' m : ℕ, F m U
        ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) := by
    rw [hcizIntegral_def]
    congr 1; funext U
    exact Matrix.complex_exp_trace_eq_tsum_schur _
  rw [hhciz, ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun m ↦ ?_
  have hint_term (μ : m.Partition) :
      Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) *
          Matrix.schurEval μ (X * (U : Matrix (Fin N) (Fin N) ℂ) * Y *
            (U : Matrix (Fin N) (Fin N) ℂ)ᴴ))
        (TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) :=
    (continuous_const.mul (continuous_schurEval_conj μ X Y)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [MeasureTheory.integral_finsetSum _ fun μ _ ↦ hint_term μ]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_haarProb_schurEval_conj μ X Y]
  ring

/-- **Schur character expansion of the HCIZ integral** (Weyl-dimension form):
$I_N[X, Y] = \sum_{m=0}^{\infty} \sum_{\mu \vdash m,\ \ell(\mu) \le N}
\frac{d_\mu}{\dim_N(\mu)} s_\mu(X) s_\mu(Y)$. -/
theorem harishChandraItzyksonZuber_eq_tsum_schur {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.hcizIntegral X Y =
      ∑' m : ℕ, ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
        ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) /
          (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ) *
          Matrix.schurEval μ X * Matrix.schurEval μ Y := by
  rw [harishChandraItzyksonZuber_eq_tsum_schurEval]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.sum_filter_of_ne
    (p := fun μ : m.Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ N)]
  · refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    rw [schurEval_one_eq_weylDimension (Finset.mem_filter.mp hμ).2, div_eq_mul_inv]
  · intro μ _ hne
    by_contra hle
    exact hne (by simp [Matrix.schurEval_eq_zero_of_lt_colLen (Nat.lt_of_not_le hle)])

end CharacterExpansion

end Matrix

/-! ### 4. Ratio `d_μ / dim_N(μ)` and the HCIZ determinant formula -/

namespace YoungDiagram

/-- **Ratio of Plancherel weight to Weyl dimension in beta-numbers**: for any Young diagram
$\mu$ with $\ell(\mu) \le N$,
$d_\mu / \dim_N(\mu) = (N-1)!_ / \prod_{i=0}^{N-1} (\mu_i + N - 1 - i)!$,
where $(N-1)!_ = \prod_{k=0}^{N-1} k!$. -/
theorem plancherelLinearWeight_div_weylDimension {N : ℕ} (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ N) :
    μ.plancherelLinearWeight /
        (TauCeti.weylDimension (TauCeti.weightOfShape N μ) : ℝ) =
      ((N - 1).superFactorial : ℝ) /
        ∏ i : Fin N, ((μ.betaNumber N i)! : ℝ) := by
  have hprod_cells :
      (∏ c ∈ μ.cells, (N + c.2 - c.1)) * (N - 1).superFactorial =
        ∏ i ∈ Finset.range N, (μ.betaNumber N i)! := by
    have hsf_eq : (N - 1).superFactorial = ∏ i ∈ Finset.range N, (N - 1 - i)! := by
      rw [Finset.prod_range_reflect (fun i ↦ i !) N]
      cases N with
      | zero => simp
      | succ m => exact (Nat.prod_range_succ_factorial m).symm
    rw [YoungDiagram.prod_cells_eq_prod_range μ hμ, hsf_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i < N := Finset.mem_range.mp hi
    have hrow : ∏ j ∈ Finset.range (μ.rowLen i), (N + j - i) =
        (N - 1 - i + 1).ascFactorial (μ.rowLen i) := by
      rw [Nat.ascFactorial_eq_prod_range]
      refine Finset.prod_congr rfl fun j _ ↦ by omega
    rw [mul_comm, hrow, Nat.factorial_mul_ascFactorial, YoungDiagram.betaNumber_def, Nat.add_comm]
  have hhook :
      TauCeti.weylDimension (TauCeti.weightOfShape N μ) * μ.hookProd * (N - 1).superFactorial =
        ∏ i : Fin N, (μ.betaNumber N i)! := by
    rw [μ.hookProd_def, TauCeti.weylDimension_weightOfShape_mul_prod_hookLength hμ, hprod_cells,
      ← Fin.prod_univ_eq_prod_range]
  have hweyl_ne : (TauCeti.weylDimension (TauCeti.weightOfShape N μ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.weylDimension_pos _).ne'
  have hhook_ne : (μ.hookProd : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr μ.hookProd_pos.ne'
  have hbeta_ne : (∏ i : Fin N, ((μ.betaNumber N i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [μ.plancherelLinearWeight_eq_inv_hookProd]
  field_simp [hweyl_ne, hhook_ne, hbeta_ne]
  have hhook_real :
      ((N - 1).superFactorial : ℝ) *
          (TauCeti.weylDimension (TauCeti.weightOfShape N μ) : ℝ) * (μ.hookProd : ℝ) =
        ∏ i : Fin N, ((μ.betaNumber N i)! : ℝ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hhook
    push_cast at hcast
    linarith [hcast]
  nlinarith [hhook_real]

end YoungDiagram

namespace Matrix

section HCIZDeterminant

private def finSnocEquiv (n : ℕ) : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) where
  toFun p := Fin.snoc p.1 p.2
  invFun k := (fun j : Fin n ↦ k j.castSucc, k (Fin.last n))
  left_inv p := by ext <;> simp
  right_inv k := by
    ext i
    induction i using Fin.lastCases <;> simp

private theorem summable_norm_pi_fin_prod {N : ℕ} (f : Fin N → ℕ → ℂ)
    (hf : ∀ j : Fin N, Summable fun k : ℕ ↦ ‖f j k‖) :
    Summable fun k : Fin N → ℕ ↦ ∏ j : Fin N, ‖f j (k j)‖ := by
  induction N with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1 : Summable fun k : Fin n → ℕ ↦ ‖∏ j : Fin n, ‖f j.castSucc (k j)‖‖ := by
      simpa [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)] using
        ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)
    have h2 : Summable fun m : ℕ ↦ ‖‖f (Fin.last n) m‖‖ := by
      simpa [norm_norm] using hf (Fin.last n)
    have hmul := summable_mul_of_summable_norm h1 h2
    refine (finSnocEquiv n).summable_iff.mp ?_
    refine hmul.congr fun p ↦ ?_
    simp [finSnocEquiv, Fin.prod_univ_castSucc]

private theorem prod_tsum_fin_eq_tsum_fun_prod {N : ℕ} (f : Fin N → ℕ → ℂ)
    (hf : ∀ j : Fin N, Summable fun k : ℕ ↦ ‖f j k‖) :
    ∏ j : Fin N, (∑' k : ℕ, f j k) = ∑' k : Fin N → ℕ, ∏ j : Fin N, f j (k j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hnorm : Summable fun k : Fin n → ℕ ↦ ‖∏ j : Fin n, f j.castSucc (k j)‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_norm_pi_fin_prod (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc))
      rw [norm_prod]
    rw [Fin.prod_univ_castSucc, ih (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc),
      tsum_mul_tsum_of_summable_norm hnorm (hf (Fin.last n)),
      ← (finSnocEquiv n).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    simp [finSnocEquiv, Fin.prod_univ_castSucc]

private theorem sigma_partition_ext {N m₁ m₂ : ℕ}
    {μ₁ : {μ : m₁.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}}
    {μ₂ : {μ : m₂.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}}
    (hm : m₁ = m₂) (hdiag : YoungDiagram.ofPartition μ₁.1 = YoungDiagram.ofPartition μ₂.1) :
    (⟨m₁, μ₁⟩ : Σ m : ℕ, {μ : m.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}) =
      ⟨m₂, μ₂⟩ := by
  subst hm
  congr 1
  exact Subtype.ext (YoungDiagram.ofPartition_injective hdiag)

private def partitionStrictAntiEquiv (N : ℕ) :
    (Σ m : ℕ, {μ : m.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}) ≃
      {β : Fin N → ℕ // StrictAnti β} where
  toFun p := ⟨fun j ↦ (YoungDiagram.ofPartition p.2.1).betaNumber N j,
    (YoungDiagram.ofPartition p.2.1).strictAnti_betaNumber N⟩
  invFun β := ⟨(TauCeti.betaDiagram β.2).card,
    ⟨TauCeti.shapePartition (TauCeti.betaDiagram β.2), by
      rw [TauCeti.ofPartition_shapePartition]
      exact TauCeti.betaDiagram_colLen_le β.2⟩⟩
  left_inv := by
    rintro ⟨m, ⟨μ, hμ⟩⟩
    have hdiag : TauCeti.betaDiagram
        ((YoungDiagram.ofPartition μ).strictAnti_betaNumber N) =
        YoungDiagram.ofPartition μ :=
      YoungDiagram.eq_of_betaNumber_eq (TauCeti.betaDiagram_colLen_le _) hμ
        fun i hi ↦ TauCeti.betaDiagram_betaNumber _ ⟨i, hi⟩
    have hm : (TauCeti.betaDiagram
        ((YoungDiagram.ofPartition μ).strictAnti_betaNumber N)).card = m := by
      rw [hdiag, YoungDiagram.card_ofPartition]
    refine sigma_partition_ext hm ?_
    rw [TauCeti.ofPartition_shapePartition]
    exact hdiag
  right_inv β := by
    apply Subtype.ext
    funext j
    simp [TauCeti.ofPartition_shapePartition, TauCeti.betaDiagram_betaNumber]

private def strictAntiPermEquivInj (N : ℕ) :
    {β : Fin N → ℕ // StrictAnti β} × Equiv.Perm (Fin N) ≃
      {g : Fin N → ℕ // Function.Injective g} where
  toFun p := ⟨p.1.1 ∘ p.2, p.1.2.injective.comp p.2.injective⟩
  invFun g :=
    (⟨g.1 ∘ Tuple.sortDesc g.1, g.2.strictAnti_sortDesc⟩, (Tuple.sortDesc g.1)⁻¹)
  left_inv := by
    rintro ⟨⟨β, hβ⟩, τ⟩
    have hanti1 : StrictAnti ((β ∘ τ) ∘ Tuple.sortDesc (β ∘ τ)) :=
      (hβ.injective.comp τ.injective).strictAnti_sortDesc
    have hanti2 : StrictAnti ((β ∘ τ) ∘ ⇑τ⁻¹) := by
      have hcomp : ((β ∘ τ) ∘ ⇑τ⁻¹) = β := by
        funext i; simp
      rw [hcomp]
      exact hβ
    have hperm : Tuple.sortDesc (β ∘ τ) = τ⁻¹ := hanti1.perm_eq hanti2
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change (β ∘ τ) (Tuple.sortDesc (β ∘ τ) i) = β i
      rw [hperm]
      simp
    · change (Tuple.sortDesc (β ∘ τ))⁻¹ = τ
      rw [hperm, inv_inv]
  right_inv g := by
    apply Subtype.ext
    funext i
    simp

private theorem schurEval_diagonal_eq_eval_diagramSchurPoly {N m : ℕ} (μ : m.Partition)
    (x : Fin N → ℂ) :
    Matrix.schurEval μ (Matrix.diagonal x) =
      MvPolynomial.eval x (TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition μ)) := by
  rw [Matrix.schurEval_diagonal, TauCeti.schurPoly_eq_rename, MvPolynomial.eval_rename]
  have hren : MvPolynomial.rename (Fintype.equivFin (Fin N)).symm
      (TauCeti.diagramSchurPoly (Fintype.card (Fin N)) ℂ (YoungDiagram.ofPartition μ)) =
      TauCeti.diagramSchurPoly N ℂ (YoungDiagram.ofPartition μ) :=
    TauCeti.rename_diagramSchurPoly (YoungDiagram.ofPartition μ) (Fintype.equivFin (Fin N)).symm
  rw [← MvPolynomial.eval_rename, hren]

private theorem tsum_strictAnti_alternant_div_factorial_eq_det {N : ℕ} (x y : Fin N → ℂ) :
    (Summable fun β : {β : Fin N → ℕ // StrictAnti β} ↦
      ‖(∏ j : Fin N, ((β.1 j).factorial : ℂ)⁻¹) *
        MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ β.1) *
        MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ β.1)‖) ∧
    ((∑' β : {β : Fin N → ℕ // StrictAnti β},
      (∏ j : Fin N, ((β.1 j).factorial : ℂ)⁻¹) *
        MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ β.1) *
        MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ β.1)) =
      (Matrix.of fun i j : Fin N ↦ Complex.exp (x i * y j)).det) := by
  let F (σ : Equiv.Perm (Fin N)) (g : Fin N → ℕ) : ℂ :=
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j : Fin N, ((x (σ j) * y j) ^ g j / ((g j).factorial : ℂ))
  have hF_summable (σ : Equiv.Perm (Fin N)) :
      Summable fun g : Fin N → ℕ ↦ ‖F σ g‖ := by
    have hf : ∀ j : Fin N, Summable fun k : ℕ ↦
        ‖(x (σ j) * y j) ^ k / (k.factorial : ℂ)‖ := fun j ↦ by
      simpa [norm_div, norm_pow, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖x (σ j) * y j‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_)
      (summable_norm_pi_fin_prod _ hf)
    have hsign_norm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    dsimp only [F]
    rw [norm_mul, hsign_norm, one_mul, norm_prod]
  obtain ⟨G, hG_def⟩ :
      ∃ G : (Fin N → ℕ) → ℂ, ∀ g : Fin N → ℕ,
        G g = (∏ j : Fin N, ((g j).factorial : ℂ)⁻¹) *
          MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ g) * ∏ j : Fin N, y j ^ g j :=
    ⟨_, fun _ ↦ rfl⟩
  have hG_eq_sum (g : Fin N → ℕ) : G g = ∑ σ : Equiv.Perm (Fin N), F σ g := by
    have haltern : MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ g) =
        ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Fin N, x (σ j) ^ g j := by
      rw [TauCeti.alternant_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def]
    rw [hG_def, haltern, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod_split :
        ∏ j : Fin N, ((x (σ j) * y j) ^ g j / ((g j).factorial : ℂ)) =
          (∏ j : Fin N, ((g j).factorial : ℂ)⁻¹) *
            (∏ j : Fin N, x (σ j) ^ g j) * (∏ j : Fin N, y j ^ g j) := by
      simp_rw [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib]
      ring
    simp only [F, hprod_split]
    ring
  have hdet_eq :
      (Matrix.of fun i j : Fin N ↦ Complex.exp (x i * y j)).det = ∑' g : Fin N → ℕ, G g := by
    rw [Matrix.det_apply]
    have hterm (σ : Equiv.Perm (Fin N)) :
        (Equiv.Perm.sign σ • ∏ j : Fin N, Complex.exp (x (σ j) * y j)) =
          ∑' g : Fin N → ℕ, F σ g := by
      have hf : ∀ j : Fin N, Summable fun k : ℕ ↦
          ‖(x (σ j) * y j) ^ k / (k.factorial : ℂ)‖ := fun j ↦ by
        simpa [norm_div, norm_pow, Complex.norm_natCast] using
          Real.summable_pow_div_factorial ‖x (σ j) * y j‖
      have hexp (j : Fin N) :
          Complex.exp (x (σ j) * y j) =
            ∑' k : ℕ, (x (σ j) * y j) ^ k / (k.factorial : ℂ) := by
        rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      simp_rw [hexp, prod_tsum_fin_eq_tsum_fun_prod _ hf, Units.smul_def, zsmul_eq_mul,
        ← tsum_mul_left]
      rfl
    simp_rw [Matrix.of_apply, hterm, ← Summable.tsum_finsetSum (fun σ _ ↦ (hF_summable σ).of_norm),
      hG_eq_sum]
  have hG_summable : Summable fun g : Fin N → ℕ ↦ ‖G g‖ := by
    have hsum_F : Summable fun g : Fin N → ℕ ↦ ∑ σ : Equiv.Perm (Fin N), ‖F σ g‖ :=
      summable_sum fun σ _ ↦ hF_summable σ
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun g ↦ ?_) hsum_F
    rw [hG_eq_sum]
    exact norm_sum_le _ _
  have hG_inj : ∑' g : Fin N → ℕ, G g =
      ∑' g : {g : Fin N → ℕ // Function.Injective g}, G g.1 := by
    rw [← tsum_subtype_eq_of_support_subset (s := {g : Fin N → ℕ | Function.Injective g})
      (fun g hg ↦ by
        by_contra hinj
        exact hg (by simp [hG_def, TauCeti.alternant_eq_zero_of_not_injective hinj]))]
    rfl
  obtain ⟨B, hB_def⟩ :
      ∃ B : {β : Fin N → ℕ // StrictAnti β} → ℂ, ∀ β : {β : Fin N → ℕ // StrictAnti β},
        B β = (∏ j : Fin N, ((β.1 j).factorial : ℂ)⁻¹) *
          MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ β.1) *
          MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ β.1) :=
    ⟨_, fun _ ↦ rfl⟩
  have hnorm_prod : Summable fun p : {β : Fin N → ℕ // StrictAnti β} × Equiv.Perm (Fin N) ↦
      ‖G (p.1.1 ∘ p.2)‖ :=
    (strictAntiPermEquivInj N).summable_iff.mpr (hG_summable.subtype _)
  have hB_eq (β : {β : Fin N → ℕ // StrictAnti β}) :
      (∑' τ : Equiv.Perm (Fin N), G (β.1 ∘ τ)) = B β := by
    have haltern_y : MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ β.1) =
        ∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j : Fin N, y j ^ (β.1 (τ j)) := by
      have hy : MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ β.1) =
          ∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ j : Fin N, y (τ j) ^ (β.1 j) := by
        rw [TauCeti.alternant_eq_sum, map_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ by simp [Units.smul_def]
      rw [hy]
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun τ ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
      congr 1
      refine Fintype.prod_equiv τ _ _ fun j ↦ by simp
    rw [tsum_fintype, hB_def, haltern_y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hfac : ∏ j : Fin N, (((β.1 ∘ τ) j).factorial : ℂ)⁻¹ =
        ∏ j : Fin N, ((β.1 j).factorial : ℂ)⁻¹ :=
      Fintype.prod_equiv τ _ _ fun j ↦ rfl
    have halt_x : MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ (β.1 ∘ τ)) =
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ β.1) := by
      rw [TauCeti.alternant_comp_perm, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]
    have hprod_y : (∏ j : Fin N, y j ^ (β.1 ∘ τ) j) = ∏ j : Fin N, y j ^ β.1 (τ j) := rfl
    simp only [hG_def, hfac, halt_x, hprod_y]
    ring
  have hB_summable : Summable fun β : {β : Fin N → ℕ // StrictAnti β} ↦ ‖B β‖ := by
    have hsum_τ : Summable fun β : {β : Fin N → ℕ // StrictAnti β} ↦
        ∑ τ : Equiv.Perm (Fin N), ‖G (β.1 ∘ τ)‖ :=
      summable_sum
        (f := fun (τ : Equiv.Perm (Fin N)) (β : {β : Fin N → ℕ // StrictAnti β}) ↦ ‖G (β.1 ∘ τ)‖)
        fun τ _ ↦ hG_summable.comp_injective fun β₁ β₂ (h : β₁.1 ∘ τ = β₂.1 ∘ τ) ↦
          Subtype.ext (funext fun j ↦ by simpa using congrFun h (τ.symm j))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun β ↦ ?_) hsum_τ
    rw [← hB_eq β, tsum_fintype]
    exact norm_sum_le _ _
  have hG_split :
      ∑' g : {g : Fin N → ℕ // Function.Injective g}, G g.1 =
        ∑' β : {β : Fin N → ℕ // StrictAnti β}, B β := by
    have hprod_eq :
        ∑' p : {β : Fin N → ℕ // StrictAnti β} × Equiv.Perm (Fin N), G (p.1.1 ∘ p.2) =
          ∑' β : {β : Fin N → ℕ // StrictAnti β}, ∑' τ : Equiv.Perm (Fin N), G (β.1 ∘ τ) :=
      Summable.tsum_prod' hnorm_prod.of_norm fun β ↦ (hasSum_fintype _).summable
    rw [← (strictAntiPermEquivInj N).tsum_eq]
    exact hprod_eq.trans (tsum_congr hB_eq)
  simp_rw [← hB_def]
  exact ⟨hB_summable, (hG_split.symm.trans hG_inj.symm).trans hdet_eq.symm⟩

/-- **Harish-Chandra--Itzykson--Zuber determinant formula** (division-free form) for arbitrary
diagonal matrices $\mathrm{diag}(x), \mathrm{diag}(y) \in M_N(\mathbb{C})$:
$\Delta(x)\,\Delta(y)\,I_N[\mathrm{diag}(x), \mathrm{diag}(y)] =
(N-1)!_ \,\det\!\left(e^{x_i y_j}\right)_{i, j \in \mathrm{Fin}\,N}$. -/
theorem harishChandraItzyksonZuber_diagonal {N : ℕ} (x y : Fin N → ℂ) :
    Matrix.vandermondeProd x * Matrix.vandermondeProd y *
        Matrix.hcizIntegral (Matrix.diagonal x) (Matrix.diagonal y) =
      ((N - 1).superFactorial : ℂ) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (x i * y j)).det := by
  obtain ⟨hB_summable, hB_det⟩ := tsum_strictAnti_alternant_div_factorial_eq_det x y
  let H (p : Σ m : ℕ, {μ : m.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}) : ℂ :=
    ((YoungDiagram.ofPartition p.2.1).plancherelLinearWeight : ℂ) /
        (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition p.2.1)) : ℂ) *
      (Matrix.schurEval p.2.1 (Matrix.diagonal x) * Matrix.vandermondeProd x) *
      (Matrix.schurEval p.2.1 (Matrix.diagonal y) * Matrix.vandermondeProd y)
  have hH_eq (p : Σ m : ℕ, {μ : m.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}) :
      H p = ((N - 1).superFactorial : ℂ) *
        ((∏ j : Fin N, (((partitionStrictAntiEquiv N p).1 j).factorial : ℂ)⁻¹) *
          MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ (partitionStrictAntiEquiv N p).1) *
          MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ (partitionStrictAntiEquiv N p).1)) := by
    have hrat := congrArg (Complex.ofRealHom)
      (YoungDiagram.plancherelLinearWeight_div_weylDimension (YoungDiagram.ofPartition p.2.1) p.2.2)
    simp only [map_div₀, map_prod, map_natCast, Complex.ofRealHom_eq_coe] at hrat
    have hbx := congrArg (MvPolynomial.eval x)
      (TauCeti.diagramSchurPoly_mul_alternant N (YoungDiagram.ofPartition p.2.1) p.2.2)
    rw [map_mul, ← vandermondeProd_eq_eval_alternant,
      ← schurEval_diagonal_eq_eval_diagramSchurPoly] at hbx
    have hby := congrArg (MvPolynomial.eval y)
      (TauCeti.diagramSchurPoly_mul_alternant N (YoungDiagram.ofPartition p.2.1) p.2.2)
    rw [map_mul, ← vandermondeProd_eq_eval_alternant,
      ← schurEval_diagonal_eq_eval_diagramSchurPoly] at hby
    dsimp only [H, partitionStrictAntiEquiv, Equiv.coe_fn_mk]
    rw [hrat, hbx, hby]
    simp only [div_eq_mul_inv, Finset.prod_inv_distrib]
    ring
  have hH_summable : Summable H := by
    have h1 : Summable fun p ↦ ((N - 1).superFactorial : ℂ) *
        ((∏ j : Fin N, (((partitionStrictAntiEquiv N p).1 j).factorial : ℂ)⁻¹) *
          MvPolynomial.eval x (TauCeti.alternant (Fin N) ℂ (partitionStrictAntiEquiv N p).1) *
          MvPolynomial.eval y (TauCeti.alternant (Fin N) ℂ (partitionStrictAntiEquiv N p).1)) :=
      ((partitionStrictAntiEquiv N).summable_iff.mpr hB_summable.of_norm).mul_left _
    exact h1.congr fun p ↦ (hH_eq p).symm
  rw [harishChandraItzyksonZuber_eq_tsum_schur, ← tsum_mul_left]
  have htsum_lhs :
      (∑' m : ℕ, Matrix.vandermondeProd x * Matrix.vandermondeProd y *
        ∑ μ ∈ Finset.univ.filter (fun μ : m.Partition ↦
            (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
          ((YoungDiagram.ofPartition μ).plancherelLinearWeight : ℂ) /
            (TauCeti.weylDimension (TauCeti.weightOfShape N (YoungDiagram.ofPartition μ)) : ℂ) *
            Matrix.schurEval μ (Matrix.diagonal x) *
            Matrix.schurEval μ (Matrix.diagonal y)) =
        ∑' p : (Σ m : ℕ, {μ : m.Partition // (YoungDiagram.ofPartition μ).colLen 0 ≤ N}), H p := by
    rw [Summable.tsum_sigma' (fun m ↦ (hasSum_fintype _).summable) hH_summable]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype, Finset.mul_sum, Finset.sum_subtype (Finset.univ.filter _)
      (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [H]
    ring
  rw [htsum_lhs, tsum_congr hH_eq, tsum_mul_left]
  congr 1
  exact ((partitionStrictAntiEquiv N).tsum_eq _).trans hB_det

/-- **Harish-Chandra--Itzykson--Zuber determinant formula** (quotient form) for diagonal matrices
with pairwise distinct diagonal entries:
$I_N[\mathrm{diag}(x), \mathrm{diag}(y)] =
\frac{(N-1)!_ \,\det(e^{x_i y_j})_{i,j}}{\Delta(x)\,\Delta(y)}$. -/
theorem harishChandraItzyksonZuber_diagonal_div {N : ℕ} {x y : Fin N → ℂ}
    (hx : Function.Injective x) (hy : Function.Injective y) :
    Matrix.hcizIntegral (Matrix.diagonal x) (Matrix.diagonal y) =
      ((N - 1).superFactorial : ℂ) *
        (Matrix.of fun i j : Fin N ↦ Complex.exp (x i * y j)).det /
        (Matrix.vandermondeProd x * Matrix.vandermondeProd y) := by
  have hx0 : Matrix.vandermondeProd x ≠ 0 := (vandermondeProd_ne_zero_iff x).mpr hx
  have hy0 : Matrix.vandermondeProd y ≠ 0 := (vandermondeProd_ne_zero_iff y).mpr hy
  rw [eq_div_iff (mul_ne_zero hx0 hy0), mul_comm, harishChandraItzyksonZuber_diagonal]

/-- **Harish-Chandra--Itzykson--Zuber determinant formula for Hermitian matrices**: for any
Hermitian matrices $X, Y \in M_N(\mathbb{C})$ with eigenvalues $\lambda(X), \lambda(Y)$,
$\Delta(\lambda(X))\,\Delta(\lambda(Y))\,I_N[X, Y] =
(N-1)!_ \,\det(e^{\lambda_i(X) \lambda_j(Y)})_{i, j}$. -/
theorem harishChandraItzyksonZuber_of_isHermitian {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    Matrix.vandermondeProd (fun i ↦ (hX.eigenvalues i : ℂ)) *
        Matrix.vandermondeProd (fun i ↦ (hY.eigenvalues i : ℂ)) *
        Matrix.hcizIntegral X Y =
      ((N - 1).superFactorial : ℂ) *
        (Matrix.of fun i j : Fin N ↦
          Complex.exp ((hX.eigenvalues i : ℂ) * (hY.eigenvalues j : ℂ))).det := by
  rw [hcizIntegral_of_isHermitian hX hY]
  exact harishChandraItzyksonZuber_diagonal _ _

/-- **$N = 2$ specialization of the HCIZ determinant formula**: for $x, y : \mathrm{Fin}\,2 \to
\mathbb{C}$ with $x_0 \ne x_1$ and $y_0 \ne y_1$,
$I_2[\mathrm{diag}(x), \mathrm{diag}(y)] =
\frac{e^{x_0 y_0 + x_1 y_1} - e^{x_0 y_1 + x_1 y_0}}{(x_0 - x_1)(y_0 - y_1)}$. -/
theorem harishChandraItzyksonZuber_diagonal_two {x y : Fin 2 → ℂ}
    (hx : x 0 ≠ x 1) (hy : y 0 ≠ y 1) :
    Matrix.hcizIntegral (Matrix.diagonal x) (Matrix.diagonal y) =
      (Complex.exp (x 0 * y 0 + x 1 * y 1) - Complex.exp (x 0 * y 1 + x 1 * y 0)) /
        ((x 0 - x 1) * (y 0 - y 1)) := by
  have hx_inj : Function.Injective x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hy_inj : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [harishChandraItzyksonZuber_diagonal_div hx_inj hy_inj, vandermondeProd_fin_two,
    vandermondeProd_fin_two]
  have hsf : (2 - 1).superFactorial = 1 := by decide
  rw [hsf, Nat.cast_one, one_mul, Matrix.det_fin_two, Matrix.of_apply, Matrix.of_apply,
    Matrix.of_apply, Matrix.of_apply, ← Complex.exp_add, ← Complex.exp_add]

open scoped Matrix.Norms.L2Operator in
/-- **Weingarten degree-1 unitary Haar orthogonality**: for $N \ge 1$ and $i, j, k, l \in
\mathrm{Fin}\,N$,
$\int_{U(N)} U_{ij} \overline{U_{lk}}\,dU = \delta_{jk}\delta_{il} / N$. -/
theorem integral_haarProb_unitaryGroup_mul_conj_entry {N : ℕ} (i j k l : Fin N) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) i j *
        star ((U : Matrix (Fin N) (Fin N) ℂ) l k)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      if j = k ∧ i = l then (N : ℂ)⁻¹ else 0 := by
  have : Nonempty (Fin N) := ⟨i⟩
  let applyCLM : Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i l
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        change ‖M i l‖ ≤ 1 * ‖M‖
        rw [one_mul]
        exact norm_apply_le_l2_opNorm M i l
  have happly (M : Matrix (Fin N) (Fin N) ℂ) : applyCLM M = M i l := rfl
  have htwirl := congrArg applyCLM (Matrix.haarTwirl_eq_trace_smul_one (Matrix.single j k (1 : ℂ)))
  rw [Matrix.haarTwirl_def] at htwirl
  have hint_comm : applyCLM (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
      (U : Matrix (Fin N) (Fin N) ℂ) * Matrix.single j k (1 : ℂ) *
        (U : Matrix (Fin N) (Fin N) ℂ)ᴴ
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        applyCLM ((U : Matrix (Fin N) (Fin N) ℂ) * Matrix.single j k (1 : ℂ) *
          (U : Matrix (Fin N) (Fin N) ℂ)ᴴ)
      ∂TauCeti.haarProb (Matrix.unitaryGroup (Fin N) ℂ) :=
    (applyCLM.integral_comp_comm (Matrix.integrable_unitaryGroup_conj _)).symm
  rw [hint_comm] at htwirl
  have hmul (V : Matrix (Fin N) (Fin N) ℂ) :
      applyCLM (V * Matrix.single j k (1 : ℂ) * Vᴴ) = V i j * star (V l k) := by
    rw [happly]
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [haj.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · intro b _ hbk
      have h0 : ∑ a : Fin N, V i a * (if j = a ∧ k = b then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [hbk.symm]
      rw [h0, zero_mul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hmul] at htwirl
  rw [htwirl, happly]
  have htr : (Matrix.single j k (1 : ℂ)).trace = if j = k then 1 else 0 := by
    rw [Matrix.trace, Finset.sum_eq_single j]
    · simp [Matrix.single_apply, eq_comm]
    · intro x _ hxj; simp [hxj.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [Matrix.smul_apply, htr, Fintype.card_fin, smul_eq_mul]
  by_cases hjk : j = k <;> by_cases hil : i = l <;>
    simp [hjk, hil, Matrix.one_apply, one_div]

/-- Non-vacuity witness on $U(2)$ evaluating `Matrix.hcizIntegral` at distinct diagonal matrices
$\mathrm{diag}(1, 0)$ and $\mathrm{diag}(2, 0)$ to $(e^2 - 1) / 2$. -/
theorem hcizIntegral_two_witness :
    Matrix.hcizIntegral (Matrix.diagonal ![1, 0]) (Matrix.diagonal ![2, 0]) =
      (Complex.exp 2 - 1) / 2 := by
  rw [harishChandraItzyksonZuber_diagonal_two (by simp) (by simp)]
  norm_num

end HCIZDeterminant

end Matrix

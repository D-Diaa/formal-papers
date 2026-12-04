/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genus-2 Siegel Upper Half-Space, Symplectic Block Action, and Automorphy Cocycle

This module constructs the genus-$2$ Siegel upper half-space $\mathbb{H}_2$, block-matrix
representations of $\mathrm{Sp}_4(R)$ and its Siegel ($\Gamma_0^{(2)}(N)$) and Borel--Iwahori
($\Gamma_B^{(2)}(N)$) congruence subgroups, invertibility of the automorphy factor $C Z + D \in
\mathrm{GL}_2(\mathbb{C})$, the symplectic Möbius action $\gamma \cdot Z = (A Z + B)(C Z + D)^{-1}$
on $\mathbb{H}_2$, and the exact automorphy cocycle law
$J(\gamma_1 \gamma_2, Z) = J(\gamma_1, \gamma_2 \cdot Z) J(\gamma_2, Z)$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `IsSiegelUpperHalf2`, `SiegelUpperHalfSpace2`, `siegelBasePoint`: symmetric complex $2 \times 2$
  matrices with positive-definite imaginary part, and the base point $i I_2 \in \mathbb{H}_2$.
* `Sp4Block`, `IsSp4Block`, `Sp4Block.one`, `Sp4Block.negOne`, `Sp4Block.mul`, `Sp4Block.map`:
  pure-data $2 \times 2$ block matrices, symplectic defining relations, and block multiplication.
* `IsGamma0Siegel`, `IsGammaBorelSiegel`: Siegel congruence subgroup $\Gamma_0^{(2)}(N)$ and
  Borel--Iwahori congruence subgroup $\Gamma_B^{(2)}(N) \le \Gamma_0^{(2)}(N)$.
* `automorphyMat`, `automorphyFactorGL`, `siegelAct`: automorphy matrix $C Z + D$, its unit
  realization in $\mathrm{GL}_2(\mathbb{C})$, and the Möbius action on $\mathbb{H}_2$.

## Main results

* `isSp4Block_one_and_negOne`, `isSp4Block_mul`, `negOne_mem_gammaBorelSiegel`,
  `gammaBorel_diag11_unit`: algebraic closure of $\mathrm{Sp}_4$ blocks and invertibility of the
  Borel diagonal entry $D_{1, 1} \bmod N$.
* `det_automorphyMat_ne_zero`: unconditional nonvanishing $\det(C Z + D) \ne 0$ for all
  $\gamma \in \mathrm{Sp}_4(\mathbb{R})$ and $Z \in \mathbb{H}_2$.
* `siegelAct_one`, `siegelAct_and_factor_neg_one`, `automorphyFactorGL_and_siegelAct_mul`:
  identity, central negation, associativity, and exact $\mathrm{Sp}_4$ automorphy cocycle law.

## References

* E. Freitag, *Siegelsche Modulfunktionen*, Grundlehren der mathematischen Wissenschaften **254**,
  Springer-Verlag, Berlin, 1983, Chapter I.
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **22**, Springer-Verlag, Berlin, 1990, Chapter V.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Genus-2 Siegel Upper Half-Space $\mathbb{H}_2$ and $\mathrm{Sp}_4$ Block Matrices -/

section SiegelHalfSpaceDefs

/-- Predicate cutting out the genus-$2$ Siegel upper half-space $\mathbb{H}_2$:
symmetric $2 \times 2$ complex matrices $Z = Z^{\mathsf{T}}$ with positive-definite imaginary part.
-/
@[expose] def IsSiegelUpperHalf2 (Z : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Z.transpose = Z ∧
    ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < ∑ i : Fin 2, ∑ j : Fin 2, v i * (Z i j).im * v j

/-- The genus-$2$ Siegel upper half-space $\mathbb{H}_2$. -/
abbrev SiegelUpperHalfSpace2 : Type :=
  { Z : Matrix (Fin 2) (Fin 2) ℂ // IsSiegelUpperHalf2 Z }

/-- The canonical base point $i I_2 \in \mathbb{H}_2$. -/
@[expose] def siegelBasePoint : SiegelUpperHalfSpace2 :=
  ⟨Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ), by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        v i * ((Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j).im * v j) =
        v 0 ^ 2 + v 1 ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, Fin.zero_ne_one, Fin.zero_ne_one.symm, mul_one, mul_zero,
        Complex.I_im, Complex.zero_im, zero_mul, add_zero]
      ring
    rw [hsum]
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (funext fun k ↦ by fin_cases k <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]⟩

/-- Pure-data $2 \times 2$-block carrier $(A, B, C, D)$ for $4 \times 4$ matrices over `R`. -/
@[ext]
structure Sp4Block (R : Type*) where
  /-- Upper-left $2 \times 2$ block $A$. -/
  A : Matrix (Fin 2) (Fin 2) R
  /-- Upper-right $2 \times 2$ block $B$. -/
  B : Matrix (Fin 2) (Fin 2) R
  /-- Lower-left $2 \times 2$ block $C$. -/
  C : Matrix (Fin 2) (Fin 2) R
  /-- Lower-right $2 \times 2$ block $D$. -/
  D : Matrix (Fin 2) (Fin 2) R

/-- Symplectic defining relations $\gamma^{\mathsf{T}} J \gamma = J$ for a block matrix
$\gamma = \bigl(\begin{smallmatrix} A & B \\ C & D \end{smallmatrix}\bigr)$:
$A^{\mathsf{T}} C = C^{\mathsf{T}} A$, $B^{\mathsf{T}} D = D^{\mathsf{T}} B$, and
$A^{\mathsf{T}} D - C^{\mathsf{T}} B = I_2$. -/
@[expose] def IsSp4Block {R : Type*} [CommRing R] (γ : Sp4Block R) : Prop :=
  γ.A.transpose * γ.C = γ.C.transpose * γ.A ∧
    γ.B.transpose * γ.D = γ.D.transpose * γ.B ∧
    γ.A.transpose * γ.D - γ.C.transpose * γ.B = 1

/-- Identity $4 \times 4$ block matrix $I_4$. -/
@[expose] def Sp4Block.one {R : Type*} [Zero R] [One R] : Sp4Block R :=
  ⟨1, 0, 0, 1⟩

/-- Central negation $-I_4$ in block form. -/
@[expose] def Sp4Block.negOne {R : Type*} [CommRing R] : Sp4Block R :=
  ⟨-1, 0, 0, -1⟩

/-- Block multiplication of $2 \times 2$ block matrices. -/
@[expose] def Sp4Block.mul {R : Type*} [CommRing R] (γ₁ γ₂ : Sp4Block R) : Sp4Block R :=
  ⟨γ₁.A * γ₂.A + γ₁.B * γ₂.C, γ₁.A * γ₂.B + γ₁.B * γ₂.D,
   γ₁.C * γ₂.A + γ₁.D * γ₂.C, γ₁.C * γ₂.B + γ₁.D * γ₂.D⟩

/-- Ring-homomorphism entrywise map on `Sp4Block`. -/
@[expose] def Sp4Block.map {R S : Type*} (f : R → S) (γ : Sp4Block R) : Sp4Block S :=
  ⟨γ.A.map f, γ.B.map f, γ.C.map f, γ.D.map f⟩

@[simp] theorem Sp4Block.one_A {R : Type*} [Zero R] [One R] :
    (Sp4Block.one : Sp4Block R).A = 1 := rfl

@[simp] theorem Sp4Block.one_B {R : Type*} [Zero R] [One R] :
    (Sp4Block.one : Sp4Block R).B = 0 := rfl

@[simp] theorem Sp4Block.one_C {R : Type*} [Zero R] [One R] :
    (Sp4Block.one : Sp4Block R).C = 0 := rfl

@[simp] theorem Sp4Block.one_D {R : Type*} [Zero R] [One R] :
    (Sp4Block.one : Sp4Block R).D = 1 := rfl

@[simp] theorem Sp4Block.negOne_A {R : Type*} [CommRing R] :
    (Sp4Block.negOne : Sp4Block R).A = -1 := rfl

@[simp] theorem Sp4Block.negOne_B {R : Type*} [CommRing R] :
    (Sp4Block.negOne : Sp4Block R).B = 0 := rfl

@[simp] theorem Sp4Block.negOne_C {R : Type*} [CommRing R] :
    (Sp4Block.negOne : Sp4Block R).C = 0 := rfl

@[simp] theorem Sp4Block.negOne_D {R : Type*} [CommRing R] :
    (Sp4Block.negOne : Sp4Block R).D = -1 := rfl

@[simp] theorem Sp4Block.map_A {R S : Type*} (f : R → S) (γ : Sp4Block R) :
    (γ.map f).A = γ.A.map f := rfl

@[simp] theorem Sp4Block.map_B {R S : Type*} (f : R → S) (γ : Sp4Block R) :
    (γ.map f).B = γ.B.map f := rfl

@[simp] theorem Sp4Block.map_C {R S : Type*} (f : R → S) (γ : Sp4Block R) :
    (γ.map f).C = γ.C.map f := rfl

@[simp] theorem Sp4Block.map_D {R S : Type*} (f : R → S) (γ : Sp4Block R) :
    (γ.map f).D = γ.D.map f := rfl

/-- Siegel congruence subgroup $\Gamma_0^{(2)}(N) \le \mathrm{Sp}_4(\mathbb{Z})$ cut out by
$C \equiv 0 \pmod{N}$. -/
@[expose] def IsGamma0Siegel (N : ℕ) (γ : Sp4Block ℤ) : Prop :=
  IsSp4Block γ ∧ ∀ i j : Fin 2, (N : ℤ) ∣ γ.C i j

/-- Borel--Iwahori congruence subgroup $\Gamma_B^{(2)}(N) \le \Gamma_0^{(2)}(N)$ cut out by
$C \equiv 0$, $A_{0, 1} \equiv 0$, and $D_{1, 0} \equiv 0 \pmod{N}$. -/
@[expose] def IsGammaBorelSiegel (N : ℕ) (γ : Sp4Block ℤ) : Prop :=
  IsGamma0Siegel N γ ∧ (N : ℤ) ∣ γ.A 0 1 ∧ (N : ℤ) ∣ γ.D 1 0

/-- Both $I_4$ and $-I_4$ satisfy `IsSp4Block` over any commutative ring `R`. -/
theorem isSp4Block_one_and_negOne {R : Type*} [CommRing R] :
    IsSp4Block (Sp4Block.one (R := R)) ∧ IsSp4Block (Sp4Block.negOne (R := R)) := by
  refine ⟨⟨by simp [Sp4Block.one], by simp [Sp4Block.one], by simp [Sp4Block.one]⟩,
    ⟨by simp [Sp4Block.negOne], by simp [Sp4Block.negOne], by simp [Sp4Block.negOne]⟩⟩

/-- Both $I_4$ and $-I_4$ lie in $\Gamma_B^{(2)}(N) \le \Gamma_0^{(2)}(N)$ for every level `N`. -/
theorem negOne_mem_gammaBorelSiegel (N : ℕ) :
    IsGammaBorelSiegel N Sp4Block.negOne ∧ IsGamma0Siegel N Sp4Block.negOne := by
  have h0 : IsGamma0Siegel N Sp4Block.negOne :=
    ⟨isSp4Block_one_and_negOne.2, fun _ _ ↦ by simp [Sp4Block.negOne]⟩
  exact ⟨⟨h0, by simp [Sp4Block.negOne], by simp [Sp4Block.negOne]⟩, h0⟩

private lemma sp4_sym_block_mul {R : Type*} [CommRing R]
    {A B C D X Y : Matrix (Fin 2) (Fin 2) R}
    (hAC : A.transpose * C = C.transpose * A)
    (hBD : B.transpose * D = D.transpose * B)
    (hAD : A.transpose * D - C.transpose * B = 1)
    (hDA : D.transpose * A - B.transpose * C = 1)
    (hXY : X.transpose * Y = Y.transpose * X) :
    (A * X + B * Y).transpose * (C * X + D * Y) =
      (C * X + D * Y).transpose * (A * X + B * Y) := by
  apply sub_eq_zero.mp
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  calc _ = X.transpose * ((A.transpose * C - C.transpose * A) * X) +
        X.transpose * ((A.transpose * D - C.transpose * B) * Y) -
        Y.transpose * ((D.transpose * A - B.transpose * C) * X) +
        Y.transpose * ((B.transpose * D - D.transpose * B) * Y) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = X.transpose * Y - Y.transpose * X := by
          rw [sub_eq_zero.mpr hAC, sub_eq_zero.mpr hBD, hAD, hDA]
          simp
    _ = 0 := sub_eq_zero.mpr hXY

/-- `IsSp4Block` is closed under block multiplication `Sp4Block.mul`. -/
theorem isSp4Block_mul {R : Type*} [CommRing R] {γ₁ γ₂ : Sp4Block R}
    (h₁ : IsSp4Block γ₁) (h₂ : IsSp4Block γ₂) : IsSp4Block (γ₁.mul γ₂) := by
  rcases h₁ with ⟨hAC1, hBD1, hAD1⟩
  rcases h₂ with ⟨hAC2, hBD2, hAD2⟩
  have hDA1 : γ₁.D.transpose * γ₁.A - γ₁.B.transpose * γ₁.C = 1 := by
    have ht := congrArg Matrix.transpose hAD1
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using ht
  refine ⟨sp4_sym_block_mul hAC1 hBD1 hAD1 hDA1 hAC2,
    sp4_sym_block_mul hAC1 hBD1 hAD1 hDA1 hBD2, ?_⟩
  change (γ₁.A * γ₂.A + γ₁.B * γ₂.C).transpose *
      (γ₁.C * γ₂.B + γ₁.D * γ₂.D) -
    (γ₁.C * γ₂.A + γ₁.D * γ₂.C).transpose *
      (γ₁.A * γ₂.B + γ₁.B * γ₂.D) = 1
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  calc _ = γ₂.A.transpose *
        ((γ₁.A.transpose * γ₁.C - γ₁.C.transpose * γ₁.A) * γ₂.B) +
        γ₂.A.transpose *
          ((γ₁.A.transpose * γ₁.D - γ₁.C.transpose * γ₁.B) * γ₂.D) -
        γ₂.C.transpose *
          ((γ₁.D.transpose * γ₁.A - γ₁.B.transpose * γ₁.C) * γ₂.B) +
        γ₂.C.transpose *
          ((γ₁.B.transpose * γ₁.D - γ₁.D.transpose * γ₁.B) * γ₂.D) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = γ₂.A.transpose * γ₂.D - γ₂.C.transpose * γ₂.B := by
          rw [sub_eq_zero.mpr hAC1, sub_eq_zero.mpr hBD1, hAD1, hDA1]
          simp
    _ = 1 := hAD2

/-- On $\Gamma_B^{(2)}(N)$, the lower-right entry $D_{1, 1} \bmod N$ is invertible in
$\mathbb{Z}/N\mathbb{Z}$ with inverse $A_{1, 1} \bmod N$. -/
theorem gammaBorel_diag11_unit {N : ℕ} {γ : Sp4Block ℤ} (hγ : IsGammaBorelSiegel N γ) :
    ((γ.A 1 1 : ZMod N) * (γ.D 1 1 : ZMod N)) = 1 := by
  rcases hγ with ⟨⟨⟨_, _, hAD⟩, hC⟩, hA01, _⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ (M 1 1 : ZMod N)) hAD
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_two, Fin.isValue, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_one] at h11
  have hcast : ∀ z : ℤ, (N : ℤ) ∣ z → (z : ZMod N) = 0 := fun z hz ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd z N).mpr hz
  rw [hcast _ hA01, hcast _ (hC 0 1), hcast _ (hC 1 1)] at h11
  simpa using h11

end SiegelHalfSpaceDefs

/-! ### 2. Invertibility of $C Z + D$, Möbius Action, and Automorphy Cocycle Law -/

section SiegelMobiusCocycle

/-- Automorphy factor $C Z + D \in M_2(\mathbb{C})$ of a real block matrix at $Z \in \mathbb{H}_2$.
-/
@[expose] noncomputable def automorphyMat (γ : Sp4Block ℝ) (Z : SiegelUpperHalfSpace2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  γ.C.map (algebraMap ℝ ℂ) * Z.1 + γ.D.map (algebraMap ℝ ℂ)

private lemma map_rc_zero :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 0 := by
  ext _ _; simp

private lemma map_rc_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma map_rc_add (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (P + Q).map (algebraMap ℝ ℂ) = P.map (algebraMap ℝ ℂ) + Q.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private lemma map_rc_sub (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (P - Q).map (algebraMap ℝ ℂ) = P.map (algebraMap ℝ ℂ) - Q.map (algebraMap ℝ ℂ) := by
  ext i j; simp

private lemma map_rc_mul (P Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (P * Q).map (algebraMap ℝ ℂ) = P.map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_rc_neg_one :
    (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exists_null_vec_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hdet : M.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : M 0 0 = 0
  · by_cases h01 : M 0 1 = 0
    · by_cases h10 : M 1 0 = 0
      · refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h10]
      · refine ⟨![M 1 1, -M 1 0], fun h ↦ h10 (neg_eq_zero.mp (congrFun h 1)), ?_⟩
        ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · refine ⟨![M 0 1, -M 0 0], fun h ↦ h01 (congrFun h 0), ?_⟩
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet
  · refine ⟨![M 0 1, -M 0 0], fun h ↦ h00 (neg_eq_zero.mp (congrFun h 1)), ?_⟩
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet

private lemma real_symm_hermitian_pos {Z : SiegelUpperHalfSpace2} (v : Fin 2 → ℂ)
    (hv : v ≠ 0) :
    0 < (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((Z.1 i j).im : ℂ) * v j).re := by
  have hsym : ∀ i j : Fin 2, (Z.1 i j).im = (Z.1 j i).im := fun i j ↦ by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M i j).im) Z.2.1
    simpa [Matrix.transpose_apply] using h.symm
  let x : Fin 2 → ℝ := fun i ↦ (v i).re
  let y : Fin 2 → ℝ := fun i ↦ (v i).im
  have hre : (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((Z.1 i j).im : ℂ) * v j).re =
      (∑ i : Fin 2, ∑ j : Fin 2, x i * (Z.1 i j).im * x j) +
      (∑ i : Fin 2, ∑ j : Fin 2, y i * (Z.1 i j).im * y j) := by
    have h01 := hsym 0 1
    simp only [x, y, Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linarith [h01]
  rw [hre]
  have hx_nonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, x i * (Z.1 i j).im * x j := by
    by_cases hx : x = 0
    · simp [hx]
    · exact (Z.2.2 x hx).le
  have hy_nonneg : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, y i * (Z.1 i j).im * y j := by
    by_cases hy : y = 0
    · simp [hy]
    · exact (Z.2.2 y hy).le
  by_cases hx : x = 0
  · have hy : y ≠ 0 :=
      fun hy0 ↦ hv (funext fun i ↦ Complex.ext (congrFun hx i) (congrFun hy0 i))
    linarith [Z.2.2 y hy]
  · linarith [Z.2.2 x hx]

private lemma sp4_hermitian_pullback {γ : Sp4Block ℝ} (hγ : IsSp4Block γ)
    (Z : SiegelUpperHalfSpace2) :
    let A := γ.A.map (algebraMap ℝ ℂ)
    let B := γ.B.map (algebraMap ℝ ℂ)
    let C := γ.C.map (algebraMap ℝ ℂ)
    let D := γ.D.map (algebraMap ℝ ℂ)
    (A * Z.1 + B).conjTranspose * (C * Z.1 + D) -
      (C * Z.1 + D).conjTranspose * (A * Z.1 + B) = Z.1.conjTranspose - Z.1 := by
  intro A B C D
  have hreal_ct : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M.map (algebraMap ℝ ℂ)).conjTranspose = M.transpose.map (algebraMap ℝ ℂ) := by
    intro M
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rcases hγ with ⟨hAC, hBD, hAD⟩
  have hDA : γ.D.transpose * γ.A - γ.B.transpose * γ.C = 1 := by
    have ht := congrArg Matrix.transpose hAD
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using ht
  have hAC_C : A.conjTranspose * C - C.conjTranspose * A = 0 := by
    simp only [A, C, hreal_ct, ← map_rc_mul, ← map_rc_sub, sub_eq_zero.mpr hAC, map_rc_zero]
  have hBD_C : B.conjTranspose * D - D.conjTranspose * B = 0 := by
    simp only [B, D, hreal_ct, ← map_rc_mul, ← map_rc_sub, sub_eq_zero.mpr hBD, map_rc_zero]
  have hAD_C : A.conjTranspose * D - C.conjTranspose * B = 1 := by
    simp only [A, B, C, D, hreal_ct, ← map_rc_mul, ← map_rc_sub, hAD, map_rc_one]
  have hDA_C : D.conjTranspose * A - B.conjTranspose * C = 1 := by
    simp only [A, B, C, D, hreal_ct, ← map_rc_mul, ← map_rc_sub, hDA, map_rc_one]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_assoc]
  calc _ = Z.1.conjTranspose * ((A.conjTranspose * C - C.conjTranspose * A) * Z.1) +
        Z.1.conjTranspose * (A.conjTranspose * D - C.conjTranspose * B) -
        (D.conjTranspose * A - B.conjTranspose * C) * Z.1 +
        (B.conjTranspose * D - D.conjTranspose * B) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
          abel
    _ = Z.1.conjTranspose - Z.1 := by
          rw [hAC_C, hBD_C, hAD_C, hDA_C]
          simp

private lemma sym_conjTranspose_sub_eq_im {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hsym : W.transpose = W) :
    W.conjTranspose - W = (-2 * Complex.I) • W.map (fun z ↦ (z.im : ℂ)) := by
  ext i j
  have h := congrArg (fun P : Matrix (Fin 2) (Fin 2) ℂ ↦ P i j) hsym
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.transpose_apply] at h ⊢
  rw [h]
  apply Complex.ext
  · simp
  · simp; ring

/-- **Invertibility of the Siegel automorphy factor**: for every
$\gamma \in \mathrm{Sp}_4(\mathbb{R})$ and $Z \in \mathbb{H}_2$, $\det(C Z + D) \ne 0$. -/
theorem det_automorphyMat_ne_zero {γ : Sp4Block ℝ} (hγ : IsSp4Block γ)
    (Z : SiegelUpperHalfSpace2) : (automorphyMat γ Z).det ≠ 0 := by
  intro hdet0
  obtain ⟨v, hv_ne, hv_mul⟩ := exists_null_vec_fin2 hdet0
  have hpull := sp4_hermitian_pullback hγ Z
  have hzero : dotProduct (star v) ((Z.1.conjTranspose - Z.1) *ᵥ v) = 0 := by
    rw [← hpull]
    change dotProduct (star v)
      (((γ.A.map (algebraMap ℝ ℂ) * Z.1 + γ.B.map (algebraMap ℝ ℂ)).conjTranspose *
          automorphyMat γ Z -
        (automorphyMat γ Z).conjTranspose *
          (γ.A.map (algebraMap ℝ ℂ) * Z.1 + γ.B.map (algebraMap ℝ ℂ))) *ᵥ v) = 0
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero,
      dotProduct_zero, zero_sub, neg_eq_zero, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hstar : star v ᵥ* (automorphyMat γ Z).conjTranspose = 0 := by
      have h := congrArg star hv_mul
      simpa [Matrix.star_mulVec] using h
    rw [hstar, zero_dotProduct]
  rw [sym_conjTranspose_sub_eq_im Z.2.1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hzero
  have hdot0 : dotProduct (star v) (Z.1.map (fun z ↦ (z.im : ℂ)) *ᵥ v) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by simp [Complex.I_ne_zero])
  have hpos := real_symm_hermitian_pos (Z := Z) v hv_ne
  have heq_sum : dotProduct (star v) (Z.1.map (fun z ↦ (z.im : ℂ)) *ᵥ v) =
      ∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((Z.1 i j).im : ℂ) * v j := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
      mul_assoc]
  rw [heq_sum] at hdot0
  rw [hdot0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Invertible automorphy factor $J(\gamma, Z) = C Z + D \in \mathrm{GL}_2(\mathbb{C})$. -/
@[expose] noncomputable def automorphyFactorGL {γ : Sp4Block ℝ} (hγ : IsSp4Block γ)
    (Z : SiegelUpperHalfSpace2) : GL (Fin 2) ℂ :=
  Matrix.nonsingInvUnit (automorphyMat γ Z)
    (isUnit_iff_ne_zero.mpr (det_automorphyMat_ne_zero hγ Z))

/-- Underlying matrix of `automorphyFactorGL`. -/
@[simp]
theorem automorphyFactorGL_val {γ : Sp4Block ℝ} (hγ : IsSp4Block γ)
    (Z : SiegelUpperHalfSpace2) :
    (automorphyFactorGL hγ Z).val = automorphyMat γ Z :=
  rfl

/-- Automorphy matrix of $I_4$ is identically $I_2$. -/
@[simp]
theorem automorphyMat_one (Z : SiegelUpperHalfSpace2) :
    automorphyMat Sp4Block.one Z = 1 := by
  change (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) * Z.1 +
    (1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 1
  rw [map_rc_zero, map_rc_one, Matrix.zero_mul, zero_add]

/-- Möbius action $\gamma \cdot Z = (A Z + B)(C Z + D)^{-1} \in \mathbb{H}_2$ of
$\mathrm{Sp}_4(\mathbb{R})$ on the genus-$2$ Siegel upper half-space. -/
@[expose] noncomputable def siegelAct {γ : Sp4Block ℝ} (hγ : IsSp4Block γ)
    (Z : SiegelUpperHalfSpace2) : SiegelUpperHalfSpace2 :=
  let A := γ.A.map (algebraMap ℝ ℂ)
  let B := γ.B.map (algebraMap ℝ ℂ)
  let M := automorphyFactorGL hγ Z
  let W : Matrix (Fin 2) (Fin 2) ℂ := (A * Z.1 + B) * (M⁻¹).val
  ⟨W, by
    have hMM : M.val * (M⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hMinvM : (M⁻¹).val * M.val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hWM : W * M.val = A * Z.1 + B := by
      dsimp only [W]
      rw [Matrix.mul_assoc, hMinvM, Matrix.mul_one]
    have hsym : W.transpose = W := by
      have hM_sym : M.val.transpose * (A * Z.1 + B) = (A * Z.1 + B).transpose * M.val := by
        rcases hγ with ⟨hAC, hBD, hAD⟩
        have hDA : γ.D.transpose * γ.A - γ.B.transpose * γ.C = 1 := by
          have ht := congrArg Matrix.transpose hAD
          simpa [Matrix.transpose_sub, Matrix.transpose_mul] using ht
        have htr : ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
            (P.map (algebraMap ℝ ℂ)).transpose = P.transpose.map (algebraMap ℝ ℂ) := by
          intro P
          ext i j; simp
        let C := γ.C.map (algebraMap ℝ ℂ)
        let D := γ.D.map (algebraMap ℝ ℂ)
        have hAC_C : C.transpose * A = A.transpose * C := by
          simp only [A, C, htr, ← map_rc_mul, hAC]
        have hBD_C : D.transpose * B = B.transpose * D := by
          simp only [B, D, htr, ← map_rc_mul, hBD]
        have hAD_C : A.transpose * D - C.transpose * B = 1 := by
          simp only [A, B, C, D, htr, ← map_rc_mul, ← map_rc_sub, hAD, map_rc_one]
        have hDA_C : D.transpose * A - B.transpose * C = 1 := by
          simp only [A, B, C, D, htr, ← map_rc_mul, ← map_rc_sub, hDA, map_rc_one]
        change (C * Z.1 + D).transpose * (A * Z.1 + B) = (A * Z.1 + B).transpose * (C * Z.1 + D)
        apply sub_eq_zero.mp
        simp only [Matrix.transpose_add, Matrix.transpose_mul, Z.2.1, Matrix.add_mul,
          Matrix.mul_add, Matrix.mul_assoc]
        calc _ = Z.1 * ((C.transpose * A - A.transpose * C) * Z.1) +
              (D.transpose * A - B.transpose * C) * Z.1 -
              Z.1 * (A.transpose * D - C.transpose * B) +
              (D.transpose * B - B.transpose * D) := by
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
                abel
          _ = 0 := by
                rw [sub_eq_zero.mpr hAC_C, sub_eq_zero.mpr hBD_C, hAD_C, hDA_C]
                simp
      have h1 : (M⁻¹).val.transpose * (M.val.transpose * (A * Z.1 + B)) * (M⁻¹).val =
          (M⁻¹).val.transpose * ((A * Z.1 + B).transpose * M.val) * (M⁻¹).val := by
        rw [hM_sym]
      have hMt : (M⁻¹).val.transpose * M.val.transpose = 1 := by
        rw [← Matrix.transpose_mul, hMM, Matrix.transpose_one]
      have hL : (M⁻¹).val.transpose * (M.val.transpose * (A * Z.1 + B)) * (M⁻¹).val = W := by
        rw [← Matrix.mul_assoc, hMt, Matrix.one_mul]
      have hR : (M⁻¹).val.transpose * ((A * Z.1 + B).transpose * M.val) * (M⁻¹).val =
          W.transpose := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hMM, Matrix.mul_one, ← Matrix.transpose_mul]
      exact (hL.symm.trans h1).trans hR |>.symm
    refine ⟨hsym, fun u hu ↦ ?_⟩
    let v : Fin 2 → ℂ := (M⁻¹).val *ᵥ fun i ↦ (u i : ℂ)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hMv := congrArg (M.val *ᵥ ·) hv0
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, Matrix.mulVec_zero] at hMv
      apply hu
      funext i
      exact Complex.ofReal_eq_zero.mp (congrFun hMv i)
    have hMv_eq : M.val *ᵥ v = fun i ↦ (u i : ℂ) := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hWct : M.val.conjTranspose * (W.conjTranspose - W) * M.val = Z.1.conjTranspose - Z.1 := by
      have h1 : M.val.conjTranspose * W.conjTranspose = (A * Z.1 + B).conjTranspose := by
        rw [← Matrix.conjTranspose_mul, hWM]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, Matrix.mul_assoc, hWM]
      exact sp4_hermitian_pullback hγ Z
    have hdot_eq : dotProduct (star (fun i ↦ (u i : ℂ))) ((W.conjTranspose - W) *ᵥ
        (fun i ↦ (u i : ℂ))) =
        dotProduct (star v) ((Z.1.conjTranspose - Z.1) *ᵥ v) := by
      rw [← hMv_eq, Matrix.star_mulVec, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hWct]
    rw [sym_conjTranspose_sub_eq_im hsym, sym_conjTranspose_sub_eq_im Z.2.1,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hdot_eq
    have hcancel := mul_left_cancel₀
      (by simp [Complex.I_ne_zero] : (-2 * Complex.I : ℂ) ≠ 0) hdot_eq
    have hre := congrArg Complex.re hcancel
    have hpos := real_symm_hermitian_pos (Z := Z) v hv_ne
    have hL : (dotProduct (star (fun i ↦ (u i : ℂ)))
        (W.map (fun z ↦ (z.im : ℂ)) *ᵥ fun i ↦ (u i : ℂ))).re =
        ∑ i : Fin 2, ∑ j : Fin 2, u i * (W i j).im * u j := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Fin.sum_univ_two,
        Fin.isValue, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hR : (dotProduct (star v) (Z.1.map (fun z ↦ (z.im : ℂ)) *ᵥ v)).re =
        (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * ((Z.1 i j).im : ℂ) * v j).re := by
      congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, Finset.mul_sum,
        mul_assoc]
    rw [hL, hR] at hre
    linarith⟩

/-- Identity action law `siegelAct isSp4Block_one_and_negOne.1 Z = Z`. -/
theorem siegelAct_one (Z : SiegelUpperHalfSpace2) :
    siegelAct isSp4Block_one_and_negOne.1 Z = Z := by
  apply Subtype.ext
  have hM : automorphyFactorGL isSp4Block_one_and_negOne.1 Z = 1 := by
    apply Units.ext
    rw [automorphyFactorGL_val]
    simp [automorphyMat, Sp4Block.one]
  change (Sp4Block.one.A.map (algebraMap ℝ ℂ) * Z.1 + Sp4Block.one.B.map (algebraMap ℝ ℂ)) *
      ((automorphyFactorGL isSp4Block_one_and_negOne.1 Z)⁻¹).val = Z.1
  rw [hM, inv_one, Units.val_one]
  simp [Sp4Block.one]

/-- Central negation acts trivially on $\mathbb{H}_2$: $(-I_4) \cdot Z = Z$, with automorphy factor
$J(-I_4, Z) = -I_2$. -/
theorem siegelAct_and_factor_neg_one (Z : SiegelUpperHalfSpace2) :
    siegelAct isSp4Block_one_and_negOne.2 Z = Z ∧
      automorphyFactorGL isSp4Block_one_and_negOne.2 Z = -1 := by
  have hM : automorphyFactorGL isSp4Block_one_and_negOne.2 Z = -1 := by
    apply Units.ext
    rw [automorphyFactorGL_val]
    change (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) * Z.1 +
      (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) = -1
    rw [map_rc_zero, map_rc_neg_one, Matrix.zero_mul, zero_add]
  refine ⟨Subtype.ext ?_, hM⟩
  change (Sp4Block.negOne.A.map (algebraMap ℝ ℂ) * Z.1 +
      Sp4Block.negOne.B.map (algebraMap ℝ ℂ)) *
      ((automorphyFactorGL isSp4Block_one_and_negOne.2 Z)⁻¹).val = Z.1
  have hinv : ((-1 : GL (Fin 2) ℂ)⁻¹).val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul : ((-1 : GL (Fin 2) ℂ)⁻¹) * (-1 : GL (Fin 2) ℂ) = 1 := inv_mul_cancel _
    have hneg : (-1 : GL (Fin 2) ℂ) * (-1 : GL (Fin 2) ℂ) = 1 := by apply Units.ext; simp
    have heq : ((-1 : GL (Fin 2) ℂ)⁻¹) = -1 := mul_right_cancel (hmul.trans hneg.symm)
    rw [heq]; simp
  rw [hM, hinv]
  change ((-(1 : Matrix (Fin 2) (Fin 2) ℝ)).map (algebraMap ℝ ℂ) * Z.1 +
    (0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) * (-1) = Z.1
  rw [map_rc_neg_one, map_rc_zero]
  simp

/-- **Exact Automorphy Cocycle Law and Group Action Associativity**:
for $\gamma_1, \gamma_2 \in \mathrm{Sp}_4(\mathbb{R})$ and $Z \in \mathbb{H}_2$,
$J(\gamma_1 \gamma_2, Z) = J(\gamma_1, \gamma_2 \cdot Z) J(\gamma_2, Z)$ and
$(\gamma_1 \gamma_2) \cdot Z = \gamma_1 \cdot (\gamma_2 \cdot Z)$. -/
theorem automorphyFactorGL_and_siegelAct_mul {γ₁ γ₂ : Sp4Block ℝ}
    (h₁ : IsSp4Block γ₁) (h₂ : IsSp4Block γ₂) (Z : SiegelUpperHalfSpace2) :
    automorphyFactorGL (isSp4Block_mul h₁ h₂) Z =
        automorphyFactorGL h₁ (siegelAct h₂ Z) * automorphyFactorGL h₂ Z ∧
      siegelAct (isSp4Block_mul h₁ h₂) Z = siegelAct h₁ (siegelAct h₂ Z) := by
  let M₂ := automorphyFactorGL h₂ Z
  let M₁ := automorphyFactorGL h₁ (siegelAct h₂ Z)
  have hcancel : ((automorphyFactorGL h₂ Z)⁻¹).val *
      (γ₂.C.map (algebraMap ℝ ℂ) * Z.1 + γ₂.D.map (algebraMap ℝ ℂ)) = 1 := by
    have h : ((automorphyFactorGL h₂ Z)⁻¹).val * (automorphyFactorGL h₂ Z).val = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa [automorphyMat] using h
  have hcocycle : automorphyFactorGL (isSp4Block_mul h₁ h₂) Z = M₁ * M₂ := by
    apply Units.ext
    rw [Units.val_mul, automorphyFactorGL_val]
    change automorphyMat (γ₁.mul γ₂) Z =
      automorphyMat γ₁ (siegelAct h₂ Z) * automorphyMat γ₂ Z
    simp only [automorphyMat, siegelAct, Sp4Block.mul, map_rc_add, map_rc_mul]
    conv_rhs => rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hcancel, Matrix.mul_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  refine ⟨hcocycle, Subtype.ext ?_⟩
  have hnum :
      ((γ₁.mul γ₂).A.map (algebraMap ℝ ℂ) * Z.1 +
          (γ₁.mul γ₂).B.map (algebraMap ℝ ℂ)) =
        (γ₁.A.map (algebraMap ℝ ℂ) * (siegelAct h₂ Z).1 +
          γ₁.B.map (algebraMap ℝ ℂ)) * M₂.val := by
    simp only [M₂, automorphyFactorGL_val, automorphyMat, siegelAct, Sp4Block.mul,
      map_rc_add, map_rc_mul]
    conv_rhs => rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hcancel, Matrix.mul_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  change ((γ₁.mul γ₂).A.map (algebraMap ℝ ℂ) * Z.1 +
      (γ₁.mul γ₂).B.map (algebraMap ℝ ℂ)) *
      ((automorphyFactorGL (isSp4Block_mul h₁ h₂) Z)⁻¹).val =
    (γ₁.A.map (algebraMap ℝ ℂ) * (siegelAct h₂ Z).1 +
      γ₁.B.map (algebraMap ℝ ℂ)) * (M₁⁻¹).val
  rw [hnum, hcocycle, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc M₂.val (M₂⁻¹).val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

end SiegelMobiusCocycle

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

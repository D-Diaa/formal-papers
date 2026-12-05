/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.SymplecticGroup
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaTheta

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Humbert Surfaces on the Genus-Two Siegel Threefold

Formalizes Humbert singular binary quadratic relations and Humbert surfaces $H_{\Delta}$ in the
genus-$2$ Siegel upper half-space $\mathbb{H}_{2}$ (van der Geer, *Hilbert Modular Surfaces*,
Ch. IX, §2; Freitag, *Siegelsche Modulfunktionen*; Igusa 1962/1972; Bruinier–van der Geer–
Harder–Zagier):

1. **Siegel Upper Half-Space $\mathbb{H}_{2}$ & $\mathrm{Sp}_{4}(\mathbb{Z})$ Action**:
   defines `SymMat2`, `IsInSiegelUpperHalf2`, proves $\det(C\tau + D) \neq 0$, symmetry and
   positivity preservation, and the left group action `sp4ZAct`.
2. **Humbert Relations & $\mathrm{Sp}_{4}(\mathbb{Z})$-Equivariance**: defines `HumbertForm`
   ($a\tau_{1} + b\tau_{2} + c\tau_{3} + d(\tau_{2}^{2} - \tau_{1}\tau_{3}) + e = 0$),
   discriminant $\Delta = b^{2} - 4ac - 4de \equiv 0, 1 \pmod{4}$, primitivity, skew-symmetric
   matrix realization `humbertSkewMat`, division-free integer action `sp4ZActHumbert`, exact
   discriminant/primitivity invariance, and equivariance
   $h^{\gamma}(\tau) = \det(C\tau + D)\,h(\gamma \cdot \tau)$.
3. **Real Multiplication & Complete $\mathrm{Sp}_{4}(\mathbb{Z})$ Normal-Form Classification**:
   constructs the Rosati-symmetric endomorphism $E(h)$ satisfying
   $E(h)^{2} - b E(h) + (ac + de) I_{4} = 0$ and holomorphic compatibility iff $h(\tau) = 0$;
   proves nonemptiness of $H_{\Delta}$ and Euclidean descent of every primitive positive-
   discriminant Humbert form to the canonical normal form $(1, 0, -\Delta/4, 0, 0)$ or
   $(1, 1, -(\Delta-1)/4, 0, 0)$.
4. **Canonical Loci $H_{1}$, $H_{4}$, and Igusa Thetanullwerte Bridge**: characterizes $H_{1}$
   ($\tau_{2} = 0$, fixed by `sp4Neg2`), $H_{4}$ ($\tau_{1} = \tau_{3}$, fixed by `sp4Swap`),
   their intersection $H_{1} \cap H_{4}$, exact order-$2$ vanishing of $\chi_{10}$ along $H_{1}$,
   and invariance of the Igusa generators and Riemann ideal under the mod-$2$ image of `sp4Swap`.
-/

open Matrix Finset
open scoped BigOperators Matrix

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

public section

/-! ### Section 1: Genus-Two Siegel Upper Half-Space and $\mathrm{Sp}_{4}(\mathbb{Z})$ Action -/

/-- Symmetric $2 \times 2$ matrix coordinates $\tau = (\tau_{1}, \tau_{2}, \tau_{3})$ representing
$\begin{pmatrix}\tau_{1} & \tau_{2} \\ \tau_{2} & \tau_{3}\end{pmatrix}$. -/
abbrev SymMat2 (R : Type*) : Type _ := R × R × R

/-- Convert `SymMat2 R` to a $2 \times 2$ symmetric matrix. -/
@[expose] def symMat2ToMatrix {R : Type*} (τ : SymMat2 R) : Matrix (Fin 2) (Fin 2) R :=
  !![τ.1, τ.2.1; τ.2.1, τ.2.2]

/-- Extract the upper-triangular coordinates of a $2 \times 2$ matrix into `SymMat2 R`. -/
@[expose] def matrixToSymMat2 {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) : SymMat2 R :=
  (M 0 0, M 0 1, M 1 1)

@[simp] theorem symMat2ToMatrix_transpose {R : Type*} (τ : SymMat2 R) :
    (symMat2ToMatrix τ)ᵀ = symMat2ToMatrix τ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem matrixToSymMat2_symMat2ToMatrix {R : Type*} (τ : SymMat2 R) :
    matrixToSymMat2 (symMat2ToMatrix τ) = τ := rfl

theorem symMat2ToMatrix_matrixToSymMat2 {R : Type*} {M : Matrix (Fin 2) (Fin 2) R}
    (hM : Mᵀ = M) : symMat2ToMatrix (matrixToSymMat2 M) = M := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 1 => rfl
  | 1, 0 => exact congrFun (congrFun hM 1) 0

/-- Membership in the genus-$2$ Siegel upper half-space $\mathbb{H}_{2}$: $\mathrm{Im}(\tau)$
is positive definite, i.e., $\mathrm{Im}(\tau_{1}) > 0$ and
$\mathrm{Im}(\tau_{1})\mathrm{Im}(\tau_{3}) - \mathrm{Im}(\tau_{2})^{2} > 0$. -/
@[expose] def IsInSiegelUpperHalf2 (τ : SymMat2 ℂ) : Prop :=
  0 < τ.1.im ∧ 0 < τ.1.im * τ.2.2.im - τ.2.1.im ^ 2

theorem isInSiegelUpperHalf2_im_third_pos {τ : SymMat2 ℂ} (hτ : IsInSiegelUpperHalf2 τ) :
    0 < τ.2.2.im := by
  nlinarith [hτ.1, hτ.2, sq_nonneg τ.2.1.im]

private def imMatC (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  T.map fun z => (z.im : ℂ)

private lemma sub_conjTranspose_eq_two_I_smul {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : Tᵀ = T) :
    T - Tᴴ = (2 * Complex.I) • imMatC T := by
  ext i j
  have hsym : T j i = T i j := congrFun (congrFun hT i) j
  simp only [Matrix.sub_apply, conjTranspose_apply, Matrix.smul_apply, imMatC, Matrix.map_apply,
    smul_eq_mul, hsym, RCLike.star_def]
  apply Complex.ext
  · simp
  · simp; ring

private lemma hermitian_im_pos {τ : SymMat2 ℂ} (hτ : IsInSiegelUpperHalf2 τ)
    {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < (dotProduct (star v) (imMatC (symMat2ToMatrix τ) *ᵥ v)).re := by
  have hcalc : (dotProduct (star v) (imMatC (symMat2ToMatrix τ) *ᵥ v)).re =
      τ.1.im * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * τ.2.1.im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      τ.2.2.im * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
    simp only [dotProduct, mulVec, imMatC, symMat2ToMatrix, Fin.sum_univ_two, Pi.star_apply,
      RCLike.star_def, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcalc]
  have hident : τ.1.im * (τ.1.im * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * τ.2.1.im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      τ.2.2.im * ((v 1).re ^ 2 + (v 1).im ^ 2)) =
      (τ.1.im * (v 0).re + τ.2.1.im * (v 1).re) ^ 2 +
      (τ.1.im * (v 0).im + τ.2.1.im * (v 1).im) ^ 2 +
      (τ.1.im * τ.2.2.im - τ.2.1.im ^ 2) * ((v 1).re ^ 2 + (v 1).im ^ 2) := by ring
  have hpos_prod : 0 < τ.1.im * (τ.1.im * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      2 * τ.2.1.im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      τ.2.2.im * ((v 1).re ^ 2 + (v 1).im ^ 2)) := by
    rw [hident]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun h0 => hv (funext fun i => by fin_cases i <;> assumption)
      have hreim : (v 0).re ^ 2 + (v 0).im ^ 2 > 0 := by
        by_contra hle; push Not at hle
        have hr0 : (v 0).re = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
        have hi0 : (v 0).im = 0 := by nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
        exact hv0 (Complex.ext hr0 hi0)
      rw [hv1]; simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      have : (τ.1.im * (v 0).re) ^ 2 + (τ.1.im * (v 0).im) ^ 2 =
          τ.1.im ^ 2 * ((v 0).re ^ 2 + (v 0).im ^ 2) := by ring
      rw [this]; exact mul_pos (sq_pos_of_pos hτ.1) hreim
    · have hreim : (v 1).re ^ 2 + (v 1).im ^ 2 > 0 := by
        by_contra hle; push Not at hle
        have hr0 : (v 1).re = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
        have hi0 : (v 1).im = 0 := by nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
        exact hv1 (Complex.ext hr0 hi0)
      have h3 := mul_pos hτ.2 hreim
      nlinarith [sq_nonneg (τ.1.im * (v 0).re + τ.2.1.im * (v 1).re),
        sq_nonneg (τ.1.im * (v 0).im + τ.2.1.im * (v 1).im)]
  nlinarith [hτ.1]

/-- The four $2 \times 2$ integer blocks of $\gamma \in \mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] def sp4BlockA (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  γ.1.toBlocks₁₁

/-- Upper-right $2 \times 2$ block $B$ of $\gamma \in \mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] def sp4BlockB (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  γ.1.toBlocks₁₂

/-- Lower-left $2 \times 2$ block $C$ of $\gamma \in \mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] def sp4BlockC (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  γ.1.toBlocks₂₁

/-- Lower-right $2 \times 2$ block $D$ of $\gamma \in \mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] def sp4BlockD (γ : symplecticGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  γ.1.toBlocks₂₂

theorem sp4Block_fromBlocks (γ : symplecticGroup (Fin 2) ℤ) :
    fromBlocks (sp4BlockA γ) (sp4BlockB γ) (sp4BlockC γ) (sp4BlockD γ) = γ.1 :=
  fromBlocks_toBlocks γ.1

theorem sp4Block_symplectic_rel (γ : symplecticGroup (Fin 2) ℤ) :
    (sp4BlockA γ)ᵀ * sp4BlockC γ = (sp4BlockC γ)ᵀ * sp4BlockA γ ∧
    (sp4BlockB γ)ᵀ * sp4BlockD γ = (sp4BlockD γ)ᵀ * sp4BlockB γ ∧
    (sp4BlockA γ)ᵀ * sp4BlockD γ - (sp4BlockC γ)ᵀ * sp4BlockB γ = 1 := by
  have h := γ.2; rw [← sp4Block_fromBlocks γ] at h
  exact SymplecticGroup.fromBlocks_mem_iff.mp h

/-- Complex numerator $A\tau + B$ and automorphy factor $C\tau + D$. -/
@[expose] noncomputable def sp4NumC (γ : symplecticGroup (Fin 2) ℤ) (τ : SymMat2 ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (sp4BlockA γ).map Int.cast * symMat2ToMatrix τ + (sp4BlockB γ).map Int.cast

/-- Automorphy factor matrix $C\tau + D$ for $\gamma \in \mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] noncomputable def sp4FactorC (γ : symplecticGroup (Fin 2) ℤ) (τ : SymMat2 ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (sp4BlockC γ).map Int.cast * symMat2ToMatrix τ + (sp4BlockD γ).map Int.cast

private lemma intMap_mul {m n p : Type*} [Fintype n] (A : Matrix m n ℤ) (B : Matrix n p ℤ) :
    (A * B).map (Int.cast : ℤ → ℂ) = A.map Int.cast * B.map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

private lemma intMap_add {m n : Type*} (A B : Matrix m n ℤ) :
    (A + B).map (Int.cast : ℤ → ℂ) = A.map Int.cast + B.map Int.cast := by
  ext i j; simp

private lemma intMap_sub {m n : Type*} (A B : Matrix m n ℤ) :
    (A - B).map (Int.cast : ℤ → ℂ) = A.map Int.cast - B.map Int.cast := by
  ext i j; simp

private lemma map_int_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (M.map (Int.cast : ℤ → ℂ))ᴴ = Mᵀ.map Int.cast := by
  ext i j; simp [conjTranspose_apply]

private lemma sp4_block_rel_C (γ : symplecticGroup (Fin 2) ℤ) :
    (sp4BlockA γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockC γ).map Int.cast =
      (sp4BlockC γ)ᵀ.map Int.cast * (sp4BlockA γ).map Int.cast ∧
    (sp4BlockB γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockD γ).map Int.cast =
      (sp4BlockD γ)ᵀ.map Int.cast * (sp4BlockB γ).map Int.cast ∧
    (sp4BlockA γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockD γ).map Int.cast -
      (sp4BlockC γ)ᵀ.map Int.cast * (sp4BlockB γ).map Int.cast = 1 ∧
    (sp4BlockD γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockA γ).map Int.cast -
      (sp4BlockB γ)ᵀ.map Int.cast * (sp4BlockC γ).map Int.cast = 1 := by
  obtain ⟨hAC, hBD, hAD⟩ := sp4Block_symplectic_rel γ
  have hACc : (sp4BlockA γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockC γ).map Int.cast =
      (sp4BlockC γ)ᵀ.map Int.cast * (sp4BlockA γ).map Int.cast := by
    rw [← intMap_mul, ← intMap_mul, hAC]
  have hBDc : (sp4BlockB γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockD γ).map Int.cast =
      (sp4BlockD γ)ᵀ.map Int.cast * (sp4BlockB γ).map Int.cast := by
    rw [← intMap_mul, ← intMap_mul, hBD]
  have hADc : (sp4BlockA γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockD γ).map Int.cast -
      (sp4BlockC γ)ᵀ.map Int.cast * (sp4BlockB γ).map Int.cast = 1 := by
    rw [← intMap_mul, ← intMap_mul, ← intMap_sub, hAD]; ext i j
    simp [Matrix.one_apply, apply_ite]
  have hDAc : (sp4BlockD γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockA γ).map Int.cast -
      (sp4BlockB γ)ᵀ.map Int.cast * (sp4BlockC γ).map Int.cast = 1 := by
    have ht := congrArg Matrix.transpose hADc
    simp only [transpose_sub, transpose_mul, transpose_one, ← Matrix.transpose_map,
      transpose_transpose] at ht; exact ht
  exact ⟨hACc, hBDc, hADc, hDAc⟩

private lemma sp4_hermitian_identity (γ : symplecticGroup (Fin 2) ℤ) (τ : SymMat2 ℂ) :
    (sp4FactorC γ τ)ᴴ * sp4NumC γ τ - (sp4NumC γ τ)ᴴ * sp4FactorC γ τ =
      (2 * Complex.I) • imMatC (symMat2ToMatrix τ) := by
  obtain ⟨hACc, hBDc, hADc, hDAc⟩ := sp4_block_rel_C γ
  set A := (sp4BlockA γ).map (Int.cast : ℤ → ℂ)
  set B := (sp4BlockB γ).map (Int.cast : ℤ → ℂ)
  set C := (sp4BlockC γ).map (Int.cast : ℤ → ℂ)
  set D := (sp4BlockD γ).map (Int.cast : ℤ → ℂ)
  set T := symMat2ToMatrix τ
  have hA : Aᴴ = (sp4BlockA γ)ᵀ.map Int.cast := map_int_conjTranspose _
  have hB : Bᴴ = (sp4BlockB γ)ᵀ.map Int.cast := map_int_conjTranspose _
  have hC : Cᴴ = (sp4BlockC γ)ᵀ.map Int.cast := map_int_conjTranspose _
  have hD : Dᴴ = (sp4BlockD γ)ᵀ.map Int.cast := map_int_conjTranspose _
  rw [← sub_conjTranspose_eq_two_I_smul (symMat2ToMatrix_transpose τ)]
  simp only [sp4FactorC, sp4NumC, conjTranspose_add, conjTranspose_mul]
  calc (Tᴴ * Cᴴ + Dᴴ) * (A * T + B) - (Tᴴ * Aᴴ + Bᴴ) * (C * T + D)
      = Tᴴ * (Cᴴ * A - Aᴴ * C) * T + Tᴴ * (Cᴴ * B - Aᴴ * D) +
          (Dᴴ * A - Bᴴ * C) * T + (Dᴴ * B - Bᴴ * D) := by noncomm_ring
    _ = Tᴴ * 0 * T + Tᴴ * (-1) + 1 * T + 0 := by
        rw [hA, hB, hC, hD, hACc, sub_self, hBDc, sub_self, hDAc,
          show (sp4BlockC γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockB γ).map Int.cast -
            (sp4BlockA γ)ᵀ.map Int.cast * (sp4BlockD γ).map Int.cast = -1 by
              rw [← neg_sub, hADc]]
    _ = T - Tᴴ := by noncomm_ring

private lemma sp4_symm_identity (γ : symplecticGroup (Fin 2) ℤ) (τ : SymMat2 ℂ) :
    (sp4NumC γ τ)ᵀ * sp4FactorC γ τ = (sp4FactorC γ τ)ᵀ * sp4NumC γ τ := by
  obtain ⟨hACc, hBDc, hADc, hDAc⟩ := sp4_block_rel_C γ
  set A := (sp4BlockA γ).map (Int.cast : ℤ → ℂ)
  set B := (sp4BlockB γ).map (Int.cast : ℤ → ℂ)
  set C := (sp4BlockC γ).map (Int.cast : ℤ → ℂ)
  set D := (sp4BlockD γ).map (Int.cast : ℤ → ℂ)
  set T := symMat2ToMatrix τ
  apply sub_eq_zero.mp
  simp only [sp4NumC, sp4FactorC, transpose_add, transpose_mul, symMat2ToMatrix_transpose]
  calc (T * Aᵀ + Bᵀ) * (C * T + D) - (T * Cᵀ + Dᵀ) * (A * T + B)
      = T * (Aᵀ * C - Cᵀ * A) * T + T * (Aᵀ * D - Cᵀ * B) +
          (Bᵀ * C - Dᵀ * A) * T + (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = T * 0 * T + T * 1 + (-1) * T + 0 := by
        simp only [A, B, C, D, ← Matrix.transpose_map, hACc, sub_self, hBDc, hADc,
          show (sp4BlockB γ)ᵀ.map (Int.cast : ℤ → ℂ) * (sp4BlockC γ).map Int.cast -
            (sp4BlockD γ)ᵀ.map Int.cast * (sp4BlockA γ).map Int.cast = -1 by
              rw [← neg_sub, hDAc]]
    _ = 0 := by noncomm_ring

/-- Nonvanishing of the automorphy determinant $\det(C\tau + D)$ on $\mathbb{H}_{2}$. -/
theorem sp4FactorC_det_ne_zero (γ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) : (sp4FactorC γ τ).det ≠ 0 := by
  intro hdet
  set Y := sp4FactorC γ τ
  have hex : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ Y *ᵥ v = 0 := by
    rw [Matrix.det_fin_two] at hdet
    by_cases h0 : Y 0 0 ≠ 0 ∨ Y 0 1 ≠ 0
    · refine ⟨![Y 0 1, -Y 0 0], fun h => h0.elim
        (fun ha => ha (by have := congrFun h 1; simpa using this))
        (fun hb => hb (by have := congrFun h 0; simpa using this)), ?_⟩
      ext i; match i with
      | 0 => simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      | 1 => simp [mulVec, dotProduct, Fin.sum_univ_two]; linear_combination -hdet
    · push Not at h0
      by_cases h1 : Y 1 0 ≠ 0 ∨ Y 1 1 ≠ 0
      · refine ⟨![Y 1 1, -Y 1 0], fun h => h1.elim
          (fun ha => ha (by have := congrFun h 1; simpa using this))
          (fun hb => hb (by have := congrFun h 0; simpa using this)), ?_⟩
        ext i; match i with
        | 0 => simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        | 1 => simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
      · push Not at h1
        refine ⟨![1, 0], fun h => by have := congrFun h 0; simp at this, ?_⟩
        ext i; match i with
        | 0 => simp [mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        | 1 => simp [mulVec, dotProduct, Fin.sum_univ_two, h1.1, h1.2]
  obtain ⟨v, hv, hYv⟩ := hex
  have hzero : dotProduct (star v)
      (((sp4FactorC γ τ)ᴴ * sp4NumC γ τ - (sp4NumC γ τ)ᴴ * sp4FactorC γ τ) *ᵥ v) = 0 := by
    rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hYv, mulVec_zero,
      dotProduct_zero, sub_zero, dotProduct_mulVec]
    have hstar : vecMul (star v) (sp4FactorC γ τ)ᴴ = 0 := by
      have := congrArg star hYv
      simpa [star_mulVec, star_zero] using this
    rw [hstar, zero_dotProduct]
  rw [sp4_hermitian_identity, smul_mulVec, dotProduct_smul, smul_eq_mul] at hzero
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hdot : dotProduct (star v) (imMatC (symMat2ToMatrix τ) *ᵥ v) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h2I
  have hpos := hermitian_im_pos hτ hv
  rw [hdot, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Left Möbius action $\gamma \cdot \tau = (A\tau + B)(C\tau + D)^{-1}$ of
$\mathrm{Sp}_{4}(\mathbb{Z})$ on `SymMat2 ℂ`. -/
@[expose] noncomputable def sp4ZAct (γ : symplecticGroup (Fin 2) ℤ) (τ : SymMat2 ℂ) : SymMat2 ℂ :=
  matrixToSymMat2 (sp4NumC γ τ * (sp4FactorC γ τ)⁻¹)

theorem symMat2ToMatrix_sp4ZAct (γ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) :
    symMat2ToMatrix (sp4ZAct γ τ) = sp4NumC γ τ * (sp4FactorC γ τ)⁻¹ := by
  refine symMat2ToMatrix_matrixToSymMat2 ?_
  have hu : IsUnit (sp4FactorC γ τ).det := isUnit_iff_ne_zero.mpr (sp4FactorC_det_ne_zero γ hτ)
  have hY : sp4FactorC γ τ * (sp4FactorC γ τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  calc (sp4NumC γ τ * (sp4FactorC γ τ)⁻¹)ᵀ
      = ((sp4FactorC γ τ)⁻¹)ᵀ * (sp4NumC γ τ)ᵀ * 1 := by rw [transpose_mul, Matrix.mul_one]
    _ = ((sp4FactorC γ τ)⁻¹)ᵀ * ((sp4NumC γ τ)ᵀ * sp4FactorC γ τ) * (sp4FactorC γ τ)⁻¹ := by
        rw [← hY]; noncomm_ring
    _ = ((sp4FactorC γ τ)⁻¹)ᵀ * ((sp4FactorC γ τ)ᵀ * sp4NumC γ τ) * (sp4FactorC γ τ)⁻¹ := by
        rw [sp4_symm_identity]
    _ = (sp4FactorC γ τ * (sp4FactorC γ τ)⁻¹)ᵀ * (sp4NumC γ τ * (sp4FactorC γ τ)⁻¹) := by
        rw [transpose_mul]; noncomm_ring
    _ = sp4NumC γ τ * (sp4FactorC γ τ)⁻¹ := by rw [hY, transpose_one, Matrix.one_mul]

/-- The $\mathrm{Sp}_{4}(\mathbb{Z})$ Möbius action preserves $\mathbb{H}_{2}$. -/
theorem sp4ZAct_mem_siegelUpperHalf2 (γ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) : IsInSiegelUpperHalf2 (sp4ZAct γ τ) := by
  have hu : IsUnit (sp4FactorC γ τ).det := isUnit_iff_ne_zero.mpr (sp4FactorC_det_ne_zero γ hτ)
  have hY : sp4FactorC γ τ * (sp4FactorC γ τ)⁻¹ = 1 := mul_nonsing_inv _ hu
  have hYi : (sp4FactorC γ τ)⁻¹ * sp4FactorC γ τ = 1 := nonsing_inv_mul _ hu
  have hZeq : symMat2ToMatrix (sp4ZAct γ τ) = sp4NumC γ τ * (sp4FactorC γ τ)⁻¹ :=
    symMat2ToMatrix_sp4ZAct γ hτ
  have him : imMatC (symMat2ToMatrix (sp4ZAct γ τ)) =
      ((sp4FactorC γ τ)⁻¹)ᴴ * imMatC (symMat2ToMatrix τ) * (sp4FactorC γ τ)⁻¹ := by
    have h2 : (2 * Complex.I) • imMatC (symMat2ToMatrix (sp4ZAct γ τ)) =
        (2 * Complex.I) •
          (((sp4FactorC γ τ)⁻¹)ᴴ * imMatC (symMat2ToMatrix τ) * (sp4FactorC γ τ)⁻¹) := by
      rw [← sub_conjTranspose_eq_two_I_smul (symMat2ToMatrix_transpose _), hZeq,
        ← smul_mul_assoc, ← mul_smul_comm, ← sp4_hermitian_identity γ τ, conjTranspose_mul]
      have hYh : ((sp4FactorC γ τ)⁻¹)ᴴ * (sp4FactorC γ τ)ᴴ = 1 := by
        rw [← conjTranspose_mul, hY, conjTranspose_one]
      calc sp4NumC γ τ * (sp4FactorC γ τ)⁻¹ - ((sp4FactorC γ τ)⁻¹)ᴴ * (sp4NumC γ τ)ᴴ
          = 1 * (sp4NumC γ τ * (sp4FactorC γ τ)⁻¹) -
              ((sp4FactorC γ τ)⁻¹)ᴴ * (sp4NumC γ τ)ᴴ * 1 := by
              rw [Matrix.one_mul, Matrix.mul_one]
        _ = ((sp4FactorC γ τ)⁻¹)ᴴ * (sp4FactorC γ τ)ᴴ * (sp4NumC γ τ * (sp4FactorC γ τ)⁻¹) -
              ((sp4FactorC γ τ)⁻¹)ᴴ * (sp4NumC γ τ)ᴴ *
                (sp4FactorC γ τ * (sp4FactorC γ τ)⁻¹) := by rw [hYh, hY]
        _ = ((sp4FactorC γ τ)⁻¹)ᴴ *
              ((sp4FactorC γ τ)ᴴ * sp4NumC γ τ - (sp4NumC γ τ)ᴴ * sp4FactorC γ τ) *
              (sp4FactorC γ τ)⁻¹ := by noncomm_ring
    exact smul_right_injective _ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h2
  refine ⟨?_, ?_⟩
  · let e0 : Fin 2 → ℂ := ![1, 0]
    let w : Fin 2 → ℂ := (sp4FactorC γ τ)⁻¹ *ᵥ e0
    have hw : w ≠ 0 := fun h0 => by
      have := congrArg (sp4FactorC γ τ *ᵥ ·) h0
      rw [mulVec_mulVec, hY, one_mulVec, mulVec_zero] at this
      have h0' := congrFun this 0; simp [e0] at h0'
    have h00 : (sp4ZAct γ τ).1.im =
        (dotProduct (star w) (imMatC (symMat2ToMatrix τ) *ᵥ w)).re := by
      have he : dotProduct (star e0) (imMatC (symMat2ToMatrix (sp4ZAct γ τ)) *ᵥ e0) =
          ((sp4ZAct γ τ).1.im : ℂ) := by
        simp [e0, dotProduct, mulVec, imMatC, symMat2ToMatrix, Fin.sum_univ_two]
      have hrew : dotProduct (star e0) (imMatC (symMat2ToMatrix (sp4ZAct γ τ)) *ᵥ e0) =
          dotProduct (star w) (imMatC (symMat2ToMatrix τ) *ᵥ w) := by
        rw [him, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show vecMul (star e0) ((sp4FactorC γ τ)⁻¹)ᴴ = star w by
            simp [w, star_mulVec]]
      rw [← hrew, he, Complex.ofReal_re]
    rw [h00]; exact hermitian_im_pos hτ hw
  · have hdet := congrArg Matrix.det him
    rw [det_mul, det_mul, det_conjTranspose] at hdet
    have hre := congrArg Complex.re hdet
    have hlhs : (imMatC (symMat2ToMatrix (sp4ZAct γ τ))).det.re =
        (sp4ZAct γ τ).1.im * (sp4ZAct γ τ).2.2.im - (sp4ZAct γ τ).2.1.im ^ 2 := by
      simp [Matrix.det_fin_two, imMatC, symMat2ToMatrix]; ring
    have htau : (imMatC (symMat2ToMatrix τ)).det =
        ((τ.1.im * τ.2.2.im - τ.2.1.im ^ 2 : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two, imMatC, symMat2ToMatrix]; ring
    have hdne : ((sp4FactorC γ τ)⁻¹).det ≠ 0 := by
      intro h0; have := congrArg Matrix.det hYi; rw [det_mul, h0, zero_mul, det_one] at this
      exact zero_ne_one this
    have hnorm : 0 < ((sp4FactorC γ τ)⁻¹).det.re ^ 2 + ((sp4FactorC γ τ)⁻¹).det.im ^ 2 := by
      by_contra hle; push Not at hle
      have hr : ((sp4FactorC γ τ)⁻¹).det.re = 0 := by
        nlinarith [sq_nonneg ((sp4FactorC γ τ)⁻¹).det.re]
      have hi : ((sp4FactorC γ τ)⁻¹).det.im = 0 := by
        nlinarith [sq_nonneg ((sp4FactorC γ τ)⁻¹).det.im]
      exact hdne (Complex.ext hr hi)
    have hrhs : (star ((sp4FactorC γ τ)⁻¹).det * (imMatC (symMat2ToMatrix τ)).det *
        ((sp4FactorC γ τ)⁻¹).det).re =
        (((sp4FactorC γ τ)⁻¹).det.re ^ 2 + ((sp4FactorC γ τ)⁻¹).det.im ^ 2) *
          (τ.1.im * τ.2.2.im - τ.2.1.im ^ 2) := by
      rw [htau]; simp only [RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hlhs, hrhs] at hre; rw [hre]; exact mul_pos hnorm hτ.2

@[simp] theorem sp4ZAct_one (τ : SymMat2 ℂ) : sp4ZAct 1 τ = τ := by
  have hA : sp4BlockA 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB : sp4BlockB 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC : sp4BlockC 1 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hD : sp4BlockD 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp [sp4ZAct, sp4NumC, sp4FactorC, hA, hB, hC, hD]

theorem sp4FactorC_mul (γ₁ γ₂ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) :
    sp4FactorC (γ₁ * γ₂) τ = sp4FactorC γ₁ (sp4ZAct γ₂ τ) * sp4FactorC γ₂ τ := by
  have hmul : (γ₁ * γ₂).1 =
      fromBlocks (sp4BlockA γ₁ * sp4BlockA γ₂ + sp4BlockB γ₁ * sp4BlockC γ₂)
        (sp4BlockA γ₁ * sp4BlockB γ₂ + sp4BlockB γ₁ * sp4BlockD γ₂)
        (sp4BlockC γ₁ * sp4BlockA γ₂ + sp4BlockD γ₁ * sp4BlockC γ₂)
        (sp4BlockC γ₁ * sp4BlockB γ₂ + sp4BlockD γ₁ * sp4BlockD γ₂) := by
    change γ₁.1 * γ₂.1 = _
    rw [← sp4Block_fromBlocks γ₁, ← sp4Block_fromBlocks γ₂, fromBlocks_multiply]
  have hC : sp4BlockC (γ₁ * γ₂) = sp4BlockC γ₁ * sp4BlockA γ₂ + sp4BlockD γ₁ * sp4BlockC γ₂ := by
    rw [sp4BlockC, hmul]; rfl
  have hD : sp4BlockD (γ₁ * γ₂) = sp4BlockC γ₁ * sp4BlockB γ₂ + sp4BlockD γ₁ * sp4BlockD γ₂ := by
    rw [sp4BlockD, hmul]; rfl
  have hu := isUnit_iff_ne_zero.mpr (sp4FactorC_det_ne_zero γ₂ hτ)
  rw [sp4FactorC, sp4FactorC, symMat2ToMatrix_sp4ZAct γ₂ hτ, hC, hD]
  simp only [intMap_add, intMap_mul]
  calc ((sp4BlockC γ₁).map Int.cast * (sp4BlockA γ₂).map Int.cast +
          (sp4BlockD γ₁).map Int.cast * (sp4BlockC γ₂).map Int.cast) * symMat2ToMatrix τ +
        ((sp4BlockC γ₁).map Int.cast * (sp4BlockB γ₂).map Int.cast +
          (sp4BlockD γ₁).map Int.cast * (sp4BlockD γ₂).map Int.cast)
      = (sp4BlockC γ₁).map Int.cast * sp4NumC γ₂ τ +
          (sp4BlockD γ₁).map Int.cast * sp4FactorC γ₂ τ := by
        simp only [sp4NumC, sp4FactorC]; noncomm_ring
    _ = ((sp4BlockC γ₁).map Int.cast * (sp4NumC γ₂ τ * (sp4FactorC γ₂ τ)⁻¹) +
          (sp4BlockD γ₁).map Int.cast) * sp4FactorC γ₂ τ := by
        rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]

theorem sp4ZAct_mul (γ₁ γ₂ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) :
    sp4ZAct (γ₁ * γ₂) τ = sp4ZAct γ₁ (sp4ZAct γ₂ τ) := by
  have hmul : (γ₁ * γ₂).1 =
      fromBlocks (sp4BlockA γ₁ * sp4BlockA γ₂ + sp4BlockB γ₁ * sp4BlockC γ₂)
        (sp4BlockA γ₁ * sp4BlockB γ₂ + sp4BlockB γ₁ * sp4BlockD γ₂)
        (sp4BlockC γ₁ * sp4BlockA γ₂ + sp4BlockD γ₁ * sp4BlockC γ₂)
        (sp4BlockC γ₁ * sp4BlockB γ₂ + sp4BlockD γ₁ * sp4BlockD γ₂) := by
    change γ₁.1 * γ₂.1 = _
    rw [← sp4Block_fromBlocks γ₁, ← sp4Block_fromBlocks γ₂, fromBlocks_multiply]
  have hA : sp4BlockA (γ₁ * γ₂) = sp4BlockA γ₁ * sp4BlockA γ₂ + sp4BlockB γ₁ * sp4BlockC γ₂ := by
    rw [sp4BlockA, hmul]; rfl
  have hB : sp4BlockB (γ₁ * γ₂) = sp4BlockA γ₁ * sp4BlockB γ₂ + sp4BlockB γ₁ * sp4BlockD γ₂ := by
    rw [sp4BlockB, hmul]; rfl
  have hu2 := isUnit_iff_ne_zero.mpr (sp4FactorC_det_ne_zero γ₂ hτ)
  have hnum : sp4NumC (γ₁ * γ₂) τ = sp4NumC γ₁ (sp4ZAct γ₂ τ) * sp4FactorC γ₂ τ := by
    rw [sp4NumC, sp4NumC, symMat2ToMatrix_sp4ZAct γ₂ hτ, hA, hB]
    simp only [intMap_add, intMap_mul]
    calc ((sp4BlockA γ₁).map Int.cast * (sp4BlockA γ₂).map Int.cast +
            (sp4BlockB γ₁).map Int.cast * (sp4BlockC γ₂).map Int.cast) * symMat2ToMatrix τ +
          ((sp4BlockA γ₁).map Int.cast * (sp4BlockB γ₂).map Int.cast +
            (sp4BlockB γ₁).map Int.cast * (sp4BlockD γ₂).map Int.cast)
        = (sp4BlockA γ₁).map Int.cast * sp4NumC γ₂ τ +
            (sp4BlockB γ₁).map Int.cast * sp4FactorC γ₂ τ := by
          simp only [sp4NumC, sp4FactorC]; noncomm_ring
      _ = ((sp4BlockA γ₁).map Int.cast * (sp4NumC γ₂ τ * (sp4FactorC γ₂ τ)⁻¹) +
            (sp4BlockB γ₁).map Int.cast) * sp4FactorC γ₂ τ := by
          rw [add_mul, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hu2, Matrix.mul_one]
  rw [sp4ZAct, sp4ZAct, hnum, sp4FactorC_mul γ₁ γ₂ hτ, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    Matrix.mul_assoc (sp4NumC γ₁ _), mul_nonsing_inv _ hu2, Matrix.mul_one]

/-! ### Section 2: Humbert Singular Relations, Skew Realization, and Equivariance -/

/-- A genus-$2$ Humbert singular relation
$a\tau_{1} + b\tau_{2} + c\tau_{3} + d(\tau_{2}^{2} - \tau_{1}\tau_{3}) + e = 0$. -/
@[ext] structure HumbertForm where
  /-- Coefficient of $\tau_{1}$ in the Humbert singular relation. -/
  a : ℤ
  /-- Coefficient of $\tau_{2}$ in the Humbert singular relation. -/
  b : ℤ
  /-- Coefficient of $\tau_{3}$ in the Humbert singular relation. -/
  c : ℤ
  /-- Coefficient of $\tau_{2}^{2} - \tau_{1}\tau_{3}$ in the Humbert singular relation. -/
  d : ℤ
  /-- Constant term of the Humbert singular relation. -/
  e : ℤ
deriving DecidableEq

/-- The discriminant $\Delta(h) = b^{2} - 4ac - 4de$ of a Humbert form. -/
@[expose] def humbertDisc (h : HumbertForm) : ℤ := h.b ^ 2 - 4 * h.a * h.c - 4 * h.d * h.e

/-- The integer content $\gcd(|a|, |b|, |c|, |d|, |e|)$ of a Humbert form. -/
@[expose] def humbertContent (h : HumbertForm) : ℕ :=
  Nat.gcd h.a.natAbs (Nat.gcd h.b.natAbs (Nat.gcd h.c.natAbs (Nat.gcd h.d.natAbs h.e.natAbs)))

/-- Primitivity of a Humbert form: $\gcd(a, b, c, d, e) = 1$. -/
@[expose] def IsPrimitiveHumbert (h : HumbertForm) : Prop := humbertContent h = 1

theorem isPrimitiveHumbert_iff_dvd (h : HumbertForm) :
    IsPrimitiveHumbert h ↔
      ∀ g : ℤ, g ∣ h.a → g ∣ h.b → g ∣ h.c → g ∣ h.d → g ∣ h.e → IsUnit g := by
  constructor
  · intro hp g ha hb hc hd he
    have hdvd : g.natAbs ∣ humbertContent h :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha)
        (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hb)
          (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hc)
            (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd) (Int.natAbs_dvd_natAbs.mpr he))))
    rw [hp, Nat.dvd_one] at hdvd; exact Int.isUnit_iff_natAbs_eq.mpr hdvd
  · intro hall
    have ha : (humbertContent h : ℤ) ∣ h.a := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hb : (humbertContent h : ℤ) ∣ h.b :=
      Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    have hc : (humbertContent h : ℤ) ∣ h.c := Int.natCast_dvd.mpr
      (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    have hd : (humbertContent h : ℤ) ∣ h.d := Int.natCast_dvd.mpr
      (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))))
    have he : (humbertContent h : ℤ) ∣ h.e := Int.natCast_dvd.mpr
      (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))))
    have hu := hall _ ha hb hc hd he
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu; exact hu

/-- Every Humbert discriminant satisfies $\Delta \equiv 0, 1 \pmod{4}$. -/
theorem humbertDisc_mod_four (h : HumbertForm) : humbertDisc h % 4 = 0 ∨ humbertDisc h % 4 = 1 := by
  unfold humbertDisc
  have hb : h.b % 4 = 0 ∨ h.b % 4 = 1 ∨ h.b % 4 = 2 ∨ h.b % 4 = 3 := by omega
  have hsq : h.b ^ 2 % 4 = (h.b % 4) ^ 2 % 4 := by rw [sq, sq, Int.mul_emod]
  have hm : (h.b ^ 2 - 4 * h.a * h.c - 4 * h.d * h.e) % 4 = h.b ^ 2 % 4 := by
    rw [show h.b ^ 2 - 4 * h.a * h.c - 4 * h.d * h.e =
        h.b ^ 2 + 4 * (-(h.a * h.c + h.d * h.e)) by ring, Int.add_mul_emod_self_left]
  rw [hm, hsq]; rcases hb with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

/-- Evaluation of the Humbert equation $a\tau_{1} + b\tau_{2} + c\tau_{3} +
d(\tau_{2}^{2} - \tau_{1}\tau_{3}) + e$. -/
@[expose] def humbertEval (h : HumbertForm) (τ : SymMat2 ℂ) : ℂ :=
  (h.a : ℂ) * τ.1 + (h.b : ℂ) * τ.2.1 + (h.c : ℂ) * τ.2.2 +
    (h.d : ℂ) * (τ.2.1 ^ 2 - τ.1 * τ.2.2) + (h.e : ℂ)

/-- Zero locus in $\mathbb{H}_{2}$ of a single Humbert relation $h$. -/
@[expose] def humbertLocus (h : HumbertForm) : Set (SymMat2 ℂ) :=
  {τ | IsInSiegelUpperHalf2 τ ∧ humbertEval h τ = 0}

/-- The Humbert surface $H_{\Delta} \subset \mathbb{H}_{2}$ of primitive relations with
discriminant $\Delta$. -/
@[expose] def humbertSurface (Δ : ℤ) : Set (SymMat2 ℂ) :=
  {τ | IsInSiegelUpperHalf2 τ ∧ ∃ h : HumbertForm,
    IsPrimitiveHumbert h ∧ humbertDisc h = Δ ∧ humbertEval h τ = 0}

/-- The canonical $4 \times 4$ skew-symmetric integer matrix $M(h)$ attached to a Humbert form. -/
@[expose] def humbertSkewMat (h : HumbertForm) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![0, -2 * h.d; 2 * h.d, 0] !![-h.b, 2 * h.a; -2 * h.c, h.b]
    !![h.b, 2 * h.c; -2 * h.a, -h.b] !![0, 2 * h.e; -2 * h.e, 0]

@[simp] theorem humbertSkewMat_transpose (h : HumbertForm) :
    (humbertSkewMat h)ᵀ = -humbertSkewMat h := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> simp [humbertSkewMat]

theorem humbertSkewMat_injective : Function.Injective humbertSkewMat := fun h₁ h₂ heq => by
  have ha := congrFun (congrFun heq (Sum.inl 0)) (Sum.inr 1)
  have hb := congrFun (congrFun heq (Sum.inl 1)) (Sum.inr 1)
  have hc := congrFun (congrFun heq (Sum.inl 1)) (Sum.inr 0)
  have hd := congrFun (congrFun heq (Sum.inl 1)) (Sum.inl 0)
  have he := congrFun (congrFun heq (Sum.inr 0)) (Sum.inr 1)
  simp only [humbertSkewMat, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb hc hd he
  ext <;> omega

theorem J_mul_humbertSkewMat_sq (h : HumbertForm) :
    (Matrix.J (Fin 2) ℤ * humbertSkewMat h) ^ 2 = humbertDisc h • (1 : Matrix _ _ ℤ) := by
  rw [sq]; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, humbertSkewMat, humbertDisc, Matrix.mul_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two] <;> ring

/-- Plücker alternating pairing on $\mathbb{Z}^{4}$ encoding the division-free
$\mathrm{Sp}_{4}(\mathbb{Z})$-action on Humbert forms. -/
@[expose] def humbertPluckerPair (h : HumbertForm) (u v : Fin 2 ⊕ Fin 2 → ℤ) : ℤ :=
  -h.d * (u (Sum.inl 0) * v (Sum.inl 1) - u (Sum.inl 1) * v (Sum.inl 0)) +
  h.a * (u (Sum.inl 0) * v (Sum.inr 1) - u (Sum.inr 1) * v (Sum.inl 0)) -
  h.c * (u (Sum.inl 1) * v (Sum.inr 0) - u (Sum.inr 0) * v (Sum.inl 1)) +
  h.e * (u (Sum.inr 0) * v (Sum.inr 1) - u (Sum.inr 1) * v (Sum.inr 0)) +
  h.b * (u (Sum.inl 1) * v (Sum.inr 1) - u (Sum.inr 1) * v (Sum.inl 1))

private def jPair (u v : Fin 2 ⊕ Fin 2 → ℤ) : ℤ :=
  (u (Sum.inr 0) * v (Sum.inl 0) - u (Sum.inl 0) * v (Sum.inr 0)) +
  (u (Sum.inr 1) * v (Sum.inl 1) - u (Sum.inl 1) * v (Sum.inr 1))

private lemma quad_humbertSkewMat (h : HumbertForm) (u v : Fin 2 ⊕ Fin 2 → ℤ) :
    ∑ r : Fin 2 ⊕ Fin 2, ∑ s : Fin 2 ⊕ Fin 2, u r * humbertSkewMat h r s * v s =
      2 * humbertPluckerPair h u v + h.b * jPair u v := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, humbertSkewMat, humbertPluckerPair, jPair,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Division-free integer right action of $\mathrm{Sp}_{4}(\mathbb{Z})$ on `HumbertForm`. -/
@[expose] def sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm) : HumbertForm :=
  let c0 : Fin 2 ⊕ Fin 2 → ℤ := fun r => γ.1 r (Sum.inl 0)
  let c1 : Fin 2 ⊕ Fin 2 → ℤ := fun r => γ.1 r (Sum.inl 1)
  let c2 : Fin 2 ⊕ Fin 2 → ℤ := fun r => γ.1 r (Sum.inr 0)
  let c3 : Fin 2 ⊕ Fin 2 → ℤ := fun r => γ.1 r (Sum.inr 1)
  ⟨humbertPluckerPair h c0 c3, 2 * humbertPluckerPair h c1 c3 - h.b,
    -humbertPluckerPair h c1 c2, -humbertPluckerPair h c0 c1, humbertPluckerPair h c2 c3⟩

/-- Fundamental skew-matrix equivariance $M(h^{\gamma}) = \gamma^{\mathsf{T}} M(h) \gamma$. -/
theorem humbertSkewMat_sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm) :
    humbertSkewMat (sp4ZActHumbert γ h) = γ.1ᵀ * humbertSkewMat h * γ.1 := by
  have hj : ∀ i j : Fin 2 ⊕ Fin 2,
      jPair (fun r => γ.1 r i) (fun r => γ.1 r j) = Matrix.J (Fin 2) ℤ i j := fun i j => by
    have hsp := congrFun (congrFun (SymplecticGroup.mem_iff'.mp γ.2) i) j
    have h1 : jPair (fun r => γ.1 r i) (fun r => γ.1 r j) =
        (γ.1ᵀ * Matrix.J (Fin 2) ℤ * γ.1) i j := by
      simp only [jPair, Matrix.mul_apply, transpose_apply, Matrix.J, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
        ite_true, Fin.reduceEq, ite_false]
      ring
    exact h1.trans hsp
  have hentry : ∀ i j : Fin 2 ⊕ Fin 2,
      (γ.1ᵀ * humbertSkewMat h * γ.1) i j =
        2 * humbertPluckerPair h (fun r => γ.1 r i) (fun r => γ.1 r j) +
          h.b * Matrix.J (Fin 2) ℤ i j := by
    intro i j
    rw [← hj i j, ← quad_humbertSkewMat]
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hskew : (γ.1ᵀ * humbertSkewMat h * γ.1)ᵀ = -(γ.1ᵀ * humbertSkewMat h * γ.1) := by
    simp [transpose_mul, Matrix.mul_assoc]
  have htr : Matrix.trace (Matrix.J (Fin 2) ℤ * (γ.1ᵀ * humbertSkewMat h * γ.1)) = 0 := by
    have hcyc : Matrix.trace (Matrix.J (Fin 2) ℤ * (γ.1ᵀ * humbertSkewMat h * γ.1)) =
        Matrix.trace ((γ.1 * Matrix.J (Fin 2) ℤ * γ.1ᵀ) * humbertSkewMat h) := by
      rw [show Matrix.J (Fin 2) ℤ * (γ.1ᵀ * humbertSkewMat h * γ.1) =
          (Matrix.J (Fin 2) ℤ * γ.1ᵀ * humbertSkewMat h) * γ.1 by noncomm_ring,
        Matrix.trace_mul_comm]
      congr 1; noncomm_ring
    rw [hcyc, SymplecticGroup.mem_iff.mp γ.2]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.J, humbertSkewMat,
      Fintype.sum_sum_type, Fin.sum_univ_two]
  have h02_13 : (γ.1ᵀ * humbertSkewMat h * γ.1) (Sum.inl 0) (Sum.inr 0) +
      (γ.1ᵀ * humbertSkewMat h * γ.1) (Sum.inl 1) (Sum.inr 1) = 0 := by
    set M' := γ.1ᵀ * humbertSkewMat h * γ.1
    have h20 : M' (Sum.inr 0) (Sum.inl 0) = -M' (Sum.inl 0) (Sum.inr 0) := by
      simpa [M', transpose_apply] using congrFun (congrFun hskew (Sum.inl 0)) (Sum.inr 0)
    have h31 : M' (Sum.inr 1) (Sum.inl 1) = -M' (Sum.inl 1) (Sum.inr 1) := by
      simpa [M', transpose_apply] using congrFun (congrFun hskew (Sum.inl 1)) (Sum.inr 1)
    have htr' : Matrix.trace (Matrix.J (Fin 2) ℤ * M') = 0 := htr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.J, Fintype.sum_sum_type,
      Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
      Fin.reduceEq, ite_true, ite_false, zero_mul, one_mul, neg_mul, add_zero, zero_add] at htr'
    linarith
  have hp_anti : ∀ u v, humbertPluckerPair h v u = -humbertPluckerPair h u v := fun u v => by
    unfold humbertPluckerPair; ring
  have hp_self : ∀ u, humbertPluckerPair h u u = 0 := fun u => by unfold humbertPluckerPair; ring
  have h13 := hentry (Sum.inl 1) (Sum.inr 1)
  simp only [Matrix.J, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply_eq] at h13
  have h20 : (γ.1ᵀ * humbertSkewMat h * γ.1) (Sum.inr 0) (Sum.inl 0) =
      -(γ.1ᵀ * humbertSkewMat h * γ.1) (Sum.inl 0) (Sum.inr 0) := by
    simpa [transpose_apply] using congrFun (congrFun hskew (Sum.inl 0)) (Sum.inr 0)
  ext i j
  rcases i with i | i <;> rcases j with j | j
  all_goals match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      conv_lhs => simp only [humbertSkewMat, sp4ZActHumbert, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one]
      first
      | linarith
      | (rw [hentry]
         simp only [Matrix.J, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
           fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
           Fin.reduceEq, ite_true, ite_false]
         first | (rw [hp_self]; ring) | (rw [hp_anti]; ring))

@[simp] theorem sp4ZActHumbert_one (h : HumbertForm) : sp4ZActHumbert 1 h = h :=
  humbertSkewMat_injective (by rw [humbertSkewMat_sp4ZActHumbert]; simp)

theorem sp4ZActHumbert_mul (γ₁ γ₂ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm) :
    sp4ZActHumbert (γ₁ * γ₂) h = sp4ZActHumbert γ₂ (sp4ZActHumbert γ₁ h) :=
  humbertSkewMat_injective (by
    simp only [humbertSkewMat_sp4ZActHumbert, Submonoid.coe_mul, transpose_mul]
    noncomm_ring)

/-- Exact discriminant invariance $\Delta(h^{\gamma}) = \Delta(h)$ under
$\mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[simp] theorem humbertDisc_sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm) :
    humbertDisc (sp4ZActHumbert γ h) = humbertDisc h := by
  have hJM : Matrix.J (Fin 2) ℤ * humbertSkewMat (sp4ZActHumbert γ h) =
      (γ⁻¹).1 * (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * γ.1 := by
    rw [humbertSkewMat_sp4ZActHumbert, SymplecticGroup.coe_inv]
    calc Matrix.J (Fin 2) ℤ * (γ.1ᵀ * humbertSkewMat h * γ.1)
        = (-(Matrix.J (Fin 2) ℤ * Matrix.J (Fin 2) ℤ)) *
            (Matrix.J (Fin 2) ℤ * γ.1ᵀ * humbertSkewMat h * γ.1) := by
            rw [Matrix.J_squared, neg_neg, Matrix.one_mul]; noncomm_ring
      _ = ((-Matrix.J (Fin 2) ℤ) * γ.1ᵀ * Matrix.J (Fin 2) ℤ) *
            (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * γ.1 := by
            have hcomm : γ.1ᵀ * Matrix.J (Fin 2) ℤ * Matrix.J (Fin 2) ℤ = -γ.1ᵀ := by
              rw [Matrix.mul_assoc, Matrix.J_squared]; simp
            calc (-(Matrix.J (Fin 2) ℤ * Matrix.J (Fin 2) ℤ)) *
                  (Matrix.J (Fin 2) ℤ * γ.1ᵀ * humbertSkewMat h * γ.1)
                = Matrix.J (Fin 2) ℤ * (-(Matrix.J (Fin 2) ℤ * Matrix.J (Fin 2) ℤ)) *
                    γ.1ᵀ * humbertSkewMat h * γ.1 := by noncomm_ring
              _ = Matrix.J (Fin 2) ℤ * (1 : Matrix _ _ ℤ) * γ.1ᵀ * humbertSkewMat h * γ.1 := by
                    rw [Matrix.J_squared, neg_neg]
              _ = Matrix.J (Fin 2) ℤ * γ.1ᵀ * humbertSkewMat h * γ.1 := by rw [Matrix.mul_one]
              _ = (-Matrix.J (Fin 2) ℤ) * (-γ.1ᵀ) * humbertSkewMat h * γ.1 := by noncomm_ring
              _ = (-Matrix.J (Fin 2) ℤ) * (γ.1ᵀ * Matrix.J (Fin 2) ℤ * Matrix.J (Fin 2) ℤ) *
                    humbertSkewMat h * γ.1 := by rw [hcomm]
              _ = _ := by noncomm_ring
  have hsq : (Matrix.J (Fin 2) ℤ * humbertSkewMat (sp4ZActHumbert γ h)) ^ 2 =
      humbertDisc h • (1 : Matrix _ _ ℤ) := by
    rw [hJM, sq]
    calc (γ⁻¹).1 * (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * γ.1 *
          ((γ⁻¹).1 * (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * γ.1)
        = (γ⁻¹).1 * (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * (γ.1 * (γ⁻¹).1) *
            (Matrix.J (Fin 2) ℤ * humbertSkewMat h) * γ.1 := by noncomm_ring
      _ = (γ⁻¹).1 * ((Matrix.J (Fin 2) ℤ * humbertSkewMat h) ^ 2) * γ.1 := by
            rw [show γ.1 * (γ⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel γ),
              Matrix.mul_one, sq]; noncomm_ring
      _ = (γ⁻¹).1 * (humbertDisc h • (1 : Matrix _ _ ℤ)) * γ.1 := by rw [J_mul_humbertSkewMat_sq]
      _ = humbertDisc h • ((γ⁻¹).1 * γ.1) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = humbertDisc h • (1 : Matrix _ _ ℤ) := by
            rw [show (γ⁻¹).1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ)]
  rw [J_mul_humbertSkewMat_sq] at hsq
  have h00 := congrFun (congrFun hsq (Sum.inl 0)) (Sum.inl 0)
  simpa using h00

private lemma dvd_sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm) {g : ℤ}
    (ha : g ∣ h.a) (hb : g ∣ h.b) (hc : g ∣ h.c) (hd : g ∣ h.d) (he : g ∣ h.e) :
    g ∣ (sp4ZActHumbert γ h).a ∧ g ∣ (sp4ZActHumbert γ h).b ∧
    g ∣ (sp4ZActHumbert γ h).c ∧ g ∣ (sp4ZActHumbert γ h).d ∧
    g ∣ (sp4ZActHumbert γ h).e := by
  have hp : ∀ u v, g ∣ humbertPluckerPair h u v := fun u v => by
    unfold humbertPluckerPair
    exact dvd_add (dvd_add (dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hd) _)
      (dvd_mul_of_dvd_left ha _)) (dvd_mul_of_dvd_left hc _))
      (dvd_mul_of_dvd_left he _)) (dvd_mul_of_dvd_left hb _)
  dsimp only [sp4ZActHumbert]
  exact ⟨hp _ _, dvd_sub (dvd_mul_of_dvd_right (hp _ _) 2) hb,
    dvd_neg.mpr (hp _ _), dvd_neg.mpr (hp _ _), hp _ _⟩

/-- Exact preservation of primitivity under $\mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[simp] theorem isPrimitiveHumbert_sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ)
    (h : HumbertForm) : IsPrimitiveHumbert (sp4ZActHumbert γ h) ↔ IsPrimitiveHumbert h := by
  simp only [isPrimitiveHumbert_iff_dvd]
  constructor
  · intro h1 g ha hb hc hd he
    obtain ⟨a', b', c', d', e'⟩ := dvd_sp4ZActHumbert γ h ha hb hc hd he
    exact h1 g a' b' c' d' e'
  · intro h1 g ha hb hc hd he
    obtain ⟨a', b', c', d', e'⟩ := dvd_sp4ZActHumbert γ⁻¹ (sp4ZActHumbert γ h) ha hb hc hd he
    rw [← sp4ZActHumbert_mul, mul_inv_cancel, sp4ZActHumbert_one] at a' b' c' d' e'
    exact h1 g a' b' c' d' e'

/-- Column period matrix $\begin{pmatrix}\tau \\ I_{2}\end{pmatrix}$ of a genus-$2$ abelian
surface $A_{\tau}$. -/
@[expose] def humbertPeriodCol (τ : SymMat2 ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r j => match r with
    | Sum.inl i => symMat2ToMatrix τ i j
    | Sum.inr i => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j

private lemma periodCol_quad (h : HumbertForm) (τ : SymMat2 ℂ) :
    (humbertPeriodCol τ)ᵀ * (humbertSkewMat h).map Int.cast * humbertPeriodCol τ =
      !![0, 2 * humbertEval h τ; -(2 * humbertEval h τ), 0] := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
    simp [humbertPeriodCol, humbertSkewMat, humbertEval, symMat2ToMatrix, Matrix.mul_apply,
      Function.swap, Fintype.sum_sum_type, Fin.sum_univ_two]; ring

private lemma sp4_mul_periodCol (γ : symplecticGroup (Fin 2) ℤ) {τ : SymMat2 ℂ}
    (hτ : IsInSiegelUpperHalf2 τ) :
    γ.1.map (Int.cast : ℤ → ℂ) * humbertPeriodCol τ =
      humbertPeriodCol (sp4ZAct γ τ) * sp4FactorC γ τ := by
  have hu := isUnit_iff_ne_zero.mpr (sp4FactorC_det_ne_zero γ hτ)
  have htop : symMat2ToMatrix (sp4ZAct γ τ) * sp4FactorC γ τ = sp4NumC γ τ := by
    rw [symMat2ToMatrix_sp4ZAct γ hτ, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  ext r j
  rcases r with i | i
  · have h1 := congrFun (congrFun htop i) j
    rw [Matrix.mul_apply, sp4NumC, Matrix.add_apply, Matrix.mul_apply] at h1
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, humbertPeriodCol, Matrix.of_apply,
      Matrix.map_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simpa [sp4BlockA, sp4BlockB, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂] using h1.symm
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, humbertPeriodCol, Matrix.of_apply,
      Matrix.map_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sp4FactorC,
      Matrix.add_apply, sp4BlockC, sp4BlockD, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]

/-- Exact $\mathrm{Sp}_{4}(\mathbb{Z})$-equivariance of Humbert equations:
$h^{\gamma}(\tau) = \det(C\tau + D)\,h(\gamma \cdot \tau)$. -/
theorem humbertEval_sp4ZActHumbert (γ : symplecticGroup (Fin 2) ℤ) (h : HumbertForm)
    {τ : SymMat2 ℂ} (hτ : IsInSiegelUpperHalf2 τ) :
    humbertEval (sp4ZActHumbert γ h) τ = (sp4FactorC γ τ).det * humbertEval h (sp4ZAct γ τ) := by
  have hmat : (humbertPeriodCol τ)ᵀ * (humbertSkewMat (sp4ZActHumbert γ h)).map Int.cast *
        humbertPeriodCol τ =
      (sp4FactorC γ τ)ᵀ * !![0, 2 * humbertEval h (sp4ZAct γ τ);
        -(2 * humbertEval h (sp4ZAct γ τ)), 0] * sp4FactorC γ τ := by
    rw [humbertSkewMat_sp4ZActHumbert, ← periodCol_quad h (sp4ZAct γ τ)]
    have hmap : (γ.1ᵀ * humbertSkewMat h * γ.1).map (Int.cast : ℤ → ℂ) =
        (γ.1.map (Int.cast : ℤ → ℂ))ᵀ * (humbertSkewMat h).map (Int.cast : ℤ → ℂ) *
          γ.1.map (Int.cast : ℤ → ℂ) := by
      rw [intMap_mul, intMap_mul, Matrix.transpose_map]
    rw [hmap]
    set P := humbertPeriodCol τ
    set G := γ.1.map (Int.cast : ℤ → ℂ)
    set M := (humbertSkewMat h).map (Int.cast : ℤ → ℂ)
    set P' := humbertPeriodCol (sp4ZAct γ τ)
    set F := sp4FactorC γ τ
    have hp : G * P = P' * F := sp4_mul_periodCol γ hτ
    calc Pᵀ * (Gᵀ * M * G) * P
        = Pᵀ * (Gᵀ * (M * (G * P))) := by
          rw [Matrix.mul_assoc Pᵀ (Gᵀ * M * G) P, Matrix.mul_assoc (Gᵀ * M) G P,
            Matrix.mul_assoc Gᵀ M (G * P)]
      _ = (G * P)ᵀ * (M * (G * P)) := by rw [← Matrix.mul_assoc Pᵀ Gᵀ, ← transpose_mul G P]
      _ = (P' * F)ᵀ * (M * (P' * F)) := by rw [hp]
      _ = Fᵀ * (P'ᵀ * M * P') * F := by
          rw [transpose_mul P' F, Matrix.mul_assoc Fᵀ P'ᵀ, ← Matrix.mul_assoc P'ᵀ M (P' * F),
            ← Matrix.mul_assoc (P'ᵀ * M) P' F, ← Matrix.mul_assoc Fᵀ (P'ᵀ * M * P') F]
  rw [periodCol_quad] at hmat
  have h01 := congrFun (congrFun hmat 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, transpose_apply] at h01
  have h2 : (2 : ℂ) * humbertEval (sp4ZActHumbert γ h) τ =
      (2 : ℂ) * ((sp4FactorC γ τ 0 0 * sp4FactorC γ τ 1 1 -
        sp4FactorC γ τ 0 1 * sp4FactorC γ τ 1 0) * humbertEval h (sp4ZAct γ τ)) := by
    linear_combination h01
  rw [Matrix.det_fin_two]
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2

/-- $\mathrm{Sp}_{4}(\mathbb{Z})$-invariance of every Humbert surface $H_{\Delta}$. -/
theorem sp4ZAct_mem_humbertSurface_iff (γ : symplecticGroup (Fin 2) ℤ) (Δ : ℤ)
    {τ : SymMat2 ℂ} (hτ : IsInSiegelUpperHalf2 τ) :
    sp4ZAct γ τ ∈ humbertSurface Δ ↔ τ ∈ humbertSurface Δ := by
  constructor
  · rintro ⟨_, h, hp, hd, hev⟩
    refine ⟨hτ, sp4ZActHumbert γ h, (isPrimitiveHumbert_sp4ZActHumbert γ h).mpr hp,
      by rw [humbertDisc_sp4ZActHumbert, hd], ?_⟩
    rw [humbertEval_sp4ZActHumbert γ h hτ, hev, mul_zero]
  · rintro ⟨_, h, hp, hd, hev⟩
    refine ⟨sp4ZAct_mem_siegelUpperHalf2 γ hτ, sp4ZActHumbert γ⁻¹ h,
      (isPrimitiveHumbert_sp4ZActHumbert γ⁻¹ h).mpr hp,
      by rw [humbertDisc_sp4ZActHumbert, hd], ?_⟩
    have hinv := humbertEval_sp4ZActHumbert γ (sp4ZActHumbert γ⁻¹ h) hτ
    rw [← sp4ZActHumbert_mul, inv_mul_cancel, sp4ZActHumbert_one, hev] at hinv
    exact (mul_eq_zero.mp hinv.symm).resolve_left (sp4FactorC_det_ne_zero γ hτ)

/-! ### Section 3: Real Multiplication Endomorphism & Complete $\mathrm{Sp}_{4}(\mathbb{Z})$
Normal-Form Classification -/

/-- The integral Rosati-symmetric endomorphism $E(h)$ satisfying
$2E(h) = b I_{4} - J M(h)$ and $E(h)^{2} - b E(h) + (ac + de) I_{4} = 0$. -/
@[expose] def humbertEndo (h : HumbertForm) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fromBlocks !![h.b, h.c; -h.a, 0] !![0, h.e; -h.e, 0]
    !![0, h.d; -h.d, 0] !![h.b, -h.a; h.c, 0]

theorem two_smul_humbertEndo (h : HumbertForm) :
    (2 : ℤ) • humbertEndo h = h.b • 1 - Matrix.J (Fin 2) ℤ * humbertSkewMat h := by
  ext i j; rcases i with i | i <;> rcases j with j | j
  all_goals match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
        humbertEndo, humbertSkewMat, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.zero_apply, Matrix.neg_apply, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, Fin.reduceEq, ite_true, ite_false]
      ring

/-- Rosati symmetry $E(h)^{\mathsf{T}} J = J E(h)$ of the Humbert endomorphism. -/
theorem humbertEndo_rosati (h : HumbertForm) :
    (humbertEndo h)ᵀ * Matrix.J (Fin 2) ℤ = Matrix.J (Fin 2) ℤ * humbertEndo h := by
  ext i j; rcases i with i | i <;> rcases j with j | j
  all_goals match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [humbertEndo, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Quadratic minimal identity $E(h)^{2} - b E(h) + (ac + de) I_{4} = 0$ (discriminant $\Delta$). -/
theorem humbertEndo_charPoly (h : HumbertForm) :
    humbertEndo h ^ 2 - h.b • humbertEndo h + (h.a * h.c + h.d * h.e) • (1 : Matrix _ _ ℤ) = 0 := by
  rw [sq]; ext i j; rcases i with i | i <;> rcases j with j | j
  all_goals match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, humbertEndo, Matrix.mul_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Fin.reduceEq,
        ite_true, ite_false]
      ring

/-- Row period annihilator $\begin{pmatrix}I_{2} & -\tau\end{pmatrix}$ of $A_{\tau}$. -/
@[expose] def humbertPeriodRow (τ : SymMat2 ℂ) : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.of fun i r => match r with
    | Sum.inl j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    | Sum.inr j => -symMat2ToMatrix τ i j

/-- Holomorphic compatibility: $E(h)$ preserves the period lattice of $A_{\tau}$ iff
$h(\tau) = 0$. -/
theorem humbertEndo_holomorphic_iff (h : HumbertForm) (τ : SymMat2 ℂ) :
    humbertPeriodRow τ * (humbertEndo h).map (Int.cast : ℤ → ℂ) * humbertPeriodCol τ = 0 ↔
      humbertEval h τ = 0 := by
  have hcalc : humbertPeriodRow τ * (humbertEndo h).map (Int.cast : ℤ → ℂ) * humbertPeriodCol τ =
      !![0, humbertEval h τ; -humbertEval h τ, 0] := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [humbertPeriodRow, humbertPeriodCol, humbertEndo, humbertEval, symMat2ToMatrix,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]; ring
  rw [hcalc]
  constructor
  · intro h0; simpa using congrFun (congrFun h0 0) 1
  · intro h0; ext i j; match i, j with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [h0]

/-! #### Explicit $\mathrm{Sp}_{4}(\mathbb{Z})$ Generators and Euclidean Descent -/

/-- Elementary $\mathrm{Sp}_{4}(\mathbb{Z})$ generators for Euclidean reduction of Humbert forms. -/
@[expose] def sp4T1 (k : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 1 !![k, 0; 0, 0] 0 1, SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, ?_, by simp⟩; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Upper-triangular translation shifting $\tau_{3}$ by $k$ in $\mathrm{Sp}_{4}(\mathbb{Z})$. -/
@[expose] def sp4T2 (k : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 1 !![0, 0; 0, k] 0 1, SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, ?_, by simp⟩; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Upper-triangular off-diagonal translation shifting $\tau_{2}$ by $k$. -/
@[expose] def sp4T12 (k : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 1 !![0, k; k, 0] 0 1, SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, ?_, by simp⟩; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Lower-triangular symplectic unipotent generator parameterized by $k \in \mathbb{Z}$. -/
@[expose] def sp4LowerT2 (k : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks 1 0 !![0, 0; 0, -k] 1, SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨?_, by simp, by simp⟩; ext i j; fin_cases i <;> fin_cases j <;> simp)⟩

/-- Block-diagonal Levi unipotent element of $\mathrm{Sp}_{4}(\mathbb{Z})$ with parameter $k$. -/
@[expose] def sp4U12 (k : ℤ) : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![1, k; 0, 1] 0 0 !![1, 0; -k, 1], SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Symplectic inversion matrix acting as $S$ on the first genus-$1$ factor. -/
@[expose] def sp4J1 : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![0, 0; 0, 1] !![-1, 0; 0, 0] !![1, 0; 0, 0] !![0, 0; 0, 1],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by
      refine ⟨?_, ?_, ?_⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))⟩

/-- Symplectic inversion matrix acting as $S$ on the second genus-$1$ factor. -/
@[expose] def sp4J2 : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![1, 0; 0, 0] !![0, 0; 0, -1] !![0, 0; 0, 1] !![1, 0; 0, 0],
    SymplecticGroup.fromBlocks_mem_iff.mpr (by
      refine ⟨?_, ?_, ?_⟩ <;>
        (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]))⟩

/-- Block-diagonal involution swapping the two diagonal entries $\tau_{1}, \tau_{3}$. -/
@[expose] def sp4Swap : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![0, 1; 1, 0] 0 0 !![0, 1; 1, 0], SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

/-- Block-diagonal involution negating the second basis vector and $\tau_{2}$. -/
@[expose] def sp4Neg2 : symplecticGroup (Fin 2) ℤ :=
  ⟨fromBlocks !![1, 0; 0, -1] 0 0 !![1, 0; 0, -1], SymplecticGroup.fromBlocks_mem_iff.mpr (by
    refine ⟨by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])⟩

@[simp] theorem sp4ZActHumbert_sp4T1 (k : ℤ) (h : HumbertForm) :
    sp4ZActHumbert (sp4T1 k) h = ⟨h.a, h.b, h.c - k * h.d, h.d, h.e + k * h.a⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4T1, humbertPluckerPair]; simp) <;> ring

@[simp] theorem sp4ZActHumbert_sp4T2 (k : ℤ) (h : HumbertForm) :
    sp4ZActHumbert (sp4T2 k) h = ⟨h.a - k * h.d, h.b, h.c, h.d, h.e + k * h.c⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4T2, humbertPluckerPair]; simp) <;> ring

@[simp] theorem sp4ZActHumbert_sp4T12 (k : ℤ) (h : HumbertForm) :
    sp4ZActHumbert (sp4T12 k) h =
      ⟨h.a, h.b + 2 * k * h.d, h.c, h.d, h.e + k * h.b + k ^ 2 * h.d⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4T12, humbertPluckerPair]; simp) <;> ring

@[simp] theorem sp4ZActHumbert_sp4LowerT2 (k : ℤ) (h : HumbertForm) :
    sp4ZActHumbert (sp4LowerT2 k) h = ⟨h.a, h.b, h.c - k * h.e, h.d + k * h.a, h.e⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4LowerT2, humbertPluckerPair]; simp) <;> ring

@[simp] theorem sp4ZActHumbert_sp4U12 (k : ℤ) (h : HumbertForm) :
    sp4ZActHumbert (sp4U12 k) h =
      ⟨h.a, h.b + 2 * k * h.a, h.c + k * h.b + k ^ 2 * h.a, h.d, h.e⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4U12, humbertPluckerPair]; simp) <;> ring

@[simp] theorem sp4ZActHumbert_sp4J1 (h : HumbertForm) :
    sp4ZActHumbert sp4J1 h = ⟨h.e, h.b, h.d, -h.c, -h.a⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4J1, humbertPluckerPair]; simp); ring

@[simp] theorem sp4ZActHumbert_sp4J2 (h : HumbertForm) :
    sp4ZActHumbert sp4J2 h = ⟨h.d, h.b, h.e, -h.a, -h.c⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4J2, humbertPluckerPair]; simp); ring

@[simp] theorem sp4ZActHumbert_sp4Swap (h : HumbertForm) :
    sp4ZActHumbert sp4Swap h = ⟨-h.c, -h.b, -h.a, -h.d, -h.e⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4Swap, humbertPluckerPair]; simp)

@[simp] theorem sp4ZActHumbert_sp4Neg2 (h : HumbertForm) :
    sp4ZActHumbert sp4Neg2 h = ⟨-h.a, h.b, -h.c, -h.d, -h.e⟩ := by
  ext <;> (dsimp only [sp4ZActHumbert, sp4Neg2, humbertPluckerPair]; simp); ring

/-- Canonical normal form for primitive Humbert relations of discriminant
$\Delta \equiv 0, 1 \pmod{4}$: $(1, 0, -\Delta/4, 0, 0)$ or $(1, 1, -(\Delta-1)/4, 0, 0)$. -/
@[expose] def canonicalHumbertForm (Δ : ℤ) : HumbertForm :=
  if Δ % 4 = 0 then ⟨1, 0, -(Δ / 4), 0, 0⟩ else ⟨1, 1, -((Δ - 1) / 4), 0, 0⟩

theorem isPrimitiveHumbert_canonicalHumbertForm (Δ : ℤ) :
    IsPrimitiveHumbert (canonicalHumbertForm Δ) := by
  unfold canonicalHumbertForm IsPrimitiveHumbert humbertContent
  split_ifs <;> simp

theorem humbertDisc_canonicalHumbertForm {Δ : ℤ} (hmod : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    humbertDisc (canonicalHumbertForm Δ) = Δ := by
  unfold canonicalHumbertForm humbertDisc
  rcases hmod with h0 | h1
  · simp only [h0, ↓reduceIte]; omega
  · simp only [show Δ % 4 ≠ 0 by omega, ↓reduceIte]; omega

/-- Nonemptiness of the Humbert surface $H_{\Delta}$ for every discriminant $\Delta > 0$ with
$\Delta \equiv 0, 1 \pmod{4}$. -/
theorem humbertSurface_nonempty {Δ : ℤ} (hpos : 0 < Δ) (hmod : Δ % 4 = 0 ∨ Δ % 4 = 1) :
    (humbertSurface Δ).Nonempty := by
  rcases hmod with h0 | h1
  · let k : ℤ := Δ / 4
    have hk : 0 < k := by omega
    refine ⟨((k : ℂ) * Complex.I, 0, Complex.I), ⟨?_, ?_⟩, canonicalHumbertForm Δ,
      isPrimitiveHumbert_canonicalHumbertForm Δ, humbertDisc_canonicalHumbertForm (Or.inl h0), ?_⟩
    · simpa using (Int.cast_pos (R := ℝ)).mpr hk
    · simp only [Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.intCast_im,
        Complex.I_re, mul_zero, add_zero, Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero]
      exact (Int.cast_pos (R := ℝ)).mpr hk
    · simp only [canonicalHumbertForm, h0, ↓reduceIte, humbertEval, Int.cast_one, Int.cast_zero,
        Int.cast_neg, one_mul, zero_mul, add_zero, neg_mul]
      ring
  · let k : ℤ := (Δ - 1) / 4
    have hk : 0 ≤ k := by omega
    refine ⟨(((2 * k + 1 : ℤ) : ℂ) * Complex.I, -Complex.I, 2 * Complex.I), ⟨?_, ?_⟩,
      canonicalHumbertForm Δ, isPrimitiveHumbert_canonicalHumbertForm Δ,
      humbertDisc_canonicalHumbertForm (Or.inr h1), ?_⟩
    · simp only [Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.intCast_im,
        Complex.I_re, mul_zero, add_zero]
      exact_mod_cast (by omega : (0 : ℤ) < 2 * k + 1)
    · simp only [Complex.mul_im, Complex.intCast_re, Complex.I_im, mul_one, Complex.intCast_im,
        Complex.I_re, mul_zero, add_zero, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; nlinarith
    · simp only [canonicalHumbertForm, show Δ % 4 ≠ 0 by omega, ↓reduceIte, humbertEval,
        Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        one_mul, zero_mul, add_zero]
      ring

private def minPos2 (x y : ℕ) : ℕ := if x = 0 then y else if y = 0 then x else min x y

private lemma minPos2_le_left {x y : ℕ} (hx : 0 < x) : minPos2 x y ≤ x := by
  unfold minPos2; split_ifs <;> omega

private lemma minPos2_le_right {x y : ℕ} (hy : 0 < y) : minPos2 x y ≤ y := by
  unfold minPos2; split_ifs <;> omega

private lemma minPos2_eq_left_or_right (x y : ℕ) : minPos2 x y = x ∨ minPos2 x y = y := by
  unfold minPos2; split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl rfl
  · rcases le_total x y with hle | hle
    · exact Or.inl (min_eq_left hle)
    · exact Or.inr (min_eq_right hle)

private def humbertMeasure (h : HumbertForm) : ℕ :=
  minPos2 (minPos2 h.a.natAbs h.c.natAbs) (minPos2 h.d.natAbs h.e.natAbs)

private lemma humbertMeasure_pos_of_e {h : HumbertForm} (he : h.e ≠ 0) :
    0 < humbertMeasure h := by
  have : h.e.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr he
  unfold humbertMeasure minPos2; split_ifs <;> omega

private lemma humbertMeasure_pos_of_d {h : HumbertForm} (hd : h.d ≠ 0) :
    0 < humbertMeasure h := by
  have : h.d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  unfold humbertMeasure minPos2; split_ifs <;> omega

private lemma humbertMeasure_le_e {h : HumbertForm} (he : h.e ≠ 0) :
    humbertMeasure h ≤ h.e.natAbs := by
  have hpos : 0 < h.e.natAbs := Int.natAbs_pos.mpr he
  have h1 : minPos2 h.d.natAbs h.e.natAbs ≤ h.e.natAbs := minPos2_le_right hpos
  have h2 : 0 < minPos2 h.d.natAbs h.e.natAbs := by
    unfold minPos2; split_ifs <;> omega
  exact le_trans (minPos2_le_right h2) h1

private lemma humbertMeasure_le_d {h : HumbertForm} (hd : h.d ≠ 0) :
    humbertMeasure h ≤ h.d.natAbs := by
  have hpos : 0 < h.d.natAbs := Int.natAbs_pos.mpr hd
  have h1 : minPos2 h.d.natAbs h.e.natAbs ≤ h.d.natAbs := minPos2_le_left hpos
  have h2 : 0 < minPos2 h.d.natAbs h.e.natAbs := by
    unfold minPos2; split_ifs <;> omega
  exact le_trans (minPos2_le_right h2) h1

private lemma exists_sp4Z_eq_canonical_of_measure_pos :
    ∀ n : ℕ, 0 < n → ∀ h : HumbertForm, IsPrimitiveHumbert h → humbertMeasure h = n →
      ∃ γ : symplecticGroup (Fin 2) ℤ,
        sp4ZActHumbert γ h = canonicalHumbertForm (humbertDisc h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn h hprim hmeas
    have hcase : h.a.natAbs = n ∨ h.c.natAbs = n ∨ h.d.natAbs = n ∨ h.e.natAbs = n := by
      rcases minPos2_eq_left_or_right (minPos2 h.a.natAbs h.c.natAbs)
          (minPos2 h.d.natAbs h.e.natAbs) with hL | hR
      · rcases minPos2_eq_left_or_right h.a.natAbs h.c.natAbs with ha | hc
        · exact Or.inl (by rw [← hmeas, humbertMeasure, hL, ha])
        · exact Or.inr (Or.inl (by rw [← hmeas, humbertMeasure, hL, hc]))
      · rcases minPos2_eq_left_or_right h.d.natAbs h.e.natAbs with hd | he
        · exact Or.inr (Or.inr (Or.inl (by rw [← hmeas, humbertMeasure, hR, hd])))
        · exact Or.inr (Or.inr (Or.inr (by rw [← hmeas, humbertMeasure, hR, he])))
    have hrot : ∃ γ₁ : symplecticGroup (Fin 2) ℤ, (sp4ZActHumbert γ₁ h).a = (n : ℤ) := by
      have hmove : ∃ γ₀ : symplecticGroup (Fin 2) ℤ, (sp4ZActHumbert γ₀ h).a.natAbs = n := by
        rcases hcase with ha | hc | hd | he
        · exact ⟨1, by simpa using ha⟩
        · exact ⟨sp4Swap, by simp [hc]⟩
        · exact ⟨sp4J2, by simp [hd]⟩
        · exact ⟨sp4J1, by simp [he]⟩
      obtain ⟨γ₀, hγ₀⟩ := hmove
      by_cases hneg : (sp4ZActHumbert γ₀ h).a < 0
      · refine ⟨γ₀ * sp4Neg2, ?_⟩
        rw [sp4ZActHumbert_mul, sp4ZActHumbert_sp4Neg2]; dsimp; omega
      · exact ⟨γ₀, by omega⟩
    obtain ⟨γ₁, ha1⟩ := hrot
    set h1 := sp4ZActHumbert γ₁ h
    have hprim1 : IsPrimitiveHumbert h1 := (isPrimitiveHumbert_sp4ZActHumbert γ₁ h).mpr hprim
    have hdisc1 : humbertDisc h1 = humbertDisc h := humbertDisc_sp4ZActHumbert γ₁ h
    have reduce_from : ∀ (γ' : symplecticGroup (Fin 2) ℤ),
        0 < humbertMeasure (sp4ZActHumbert γ' h1) →
        humbertMeasure (sp4ZActHumbert γ' h1) < n →
        ∃ γ : symplecticGroup (Fin 2) ℤ,
          sp4ZActHumbert γ h = canonicalHumbertForm (humbertDisc h) := fun γ' hpos' hlt' => by
      obtain ⟨γ'', hγ''⟩ := ih _ hlt' hpos' (sp4ZActHumbert γ' h1)
        ((isPrimitiveHumbert_sp4ZActHumbert γ' h1).mpr hprim1) rfl
      refine ⟨γ₁ * γ' * γ'', ?_⟩
      rw [sp4ZActHumbert_mul, sp4ZActHumbert_mul, hγ'', humbertDisc_sp4ZActHumbert, hdisc1]
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    -- Step 1: reduce e modulo a = n using sp4T1
    let qe : ℤ := -(h1.e / (n : ℤ))
    set h2 := sp4ZActHumbert (sp4T1 qe) h1
    have ha2 : h2.a = (n : ℤ) := by simp [h2, ha1]
    have he2 : h2.e = h1.e % (n : ℤ) := by
      simp only [h2, sp4ZActHumbert_sp4T1, ha1, qe]
      have hdiv := Int.mul_ediv_add_emod h1.e (n : ℤ)
      linarith
    have he2_range : 0 ≤ h2.e ∧ h2.e < (n : ℤ) := by
      rw [he2]; exact ⟨Int.emod_nonneg _ (ne_of_gt hnZ), Int.emod_lt_of_pos _ hnZ⟩
    by_cases he2_nz : h2.e ≠ 0
    · exact reduce_from (sp4T1 qe) (humbertMeasure_pos_of_e he2_nz)
        (lt_of_le_of_lt (humbertMeasure_le_e he2_nz) (by omega : h2.e.natAbs < n))
    · push Not at he2_nz
      -- Step 2: e = 0; reduce d modulo a = n using sp4LowerT2
      let qd : ℤ := -(h2.d / (n : ℤ))
      set h3 := sp4ZActHumbert (sp4LowerT2 qd) h2
      have ha3 : h3.a = (n : ℤ) := by simp [h3, ha2]
      have he3 : h3.e = 0 := by simp [h3, he2_nz]
      have hd3 : h3.d = h2.d % (n : ℤ) := by
        simp only [h3, sp4ZActHumbert_sp4LowerT2, ha2, qd]
        have hdiv := Int.mul_ediv_add_emod h2.d (n : ℤ)
        linarith
      have hd3_range : 0 ≤ h3.d ∧ h3.d < (n : ℤ) := by
        rw [hd3]; exact ⟨Int.emod_nonneg _ (ne_of_gt hnZ), Int.emod_lt_of_pos _ hnZ⟩
      by_cases hd3_nz : h3.d ≠ 0
      · refine reduce_from (sp4T1 qe * sp4LowerT2 qd) ?_ ?_
        · rw [sp4ZActHumbert_mul]; exact humbertMeasure_pos_of_d hd3_nz
        · rw [sp4ZActHumbert_mul]
          exact lt_of_le_of_lt (humbertMeasure_le_d hd3_nz) (by omega : h3.d.natAbs < n)
      · push Not at hd3_nz
        -- Now h3 has a = n, d = 0, e = 0
        have hprim3 : IsPrimitiveHumbert h3 := by
          have hprim2 := (isPrimitiveHumbert_sp4ZActHumbert (sp4T1 qe) h1).mpr hprim1
          exact (isPrimitiveHumbert_sp4ZActHumbert (sp4LowerT2 qd) h2).mpr hprim2
        by_cases hn1 : n = 1
        · -- Base case a = 1, d = 0, e = 0: reduce b mod 2 via sp4U12
          let qb : ℤ := -(h3.b / 2)
          set h4 := sp4ZActHumbert (sp4U12 qb) h3
          have hdisc4 : humbertDisc h4 = humbertDisc h := by
            simp only [h4, h3, h2, humbertDisc_sp4ZActHumbert, hdisc1]
          have ha4 : h4.a = 1 := by simp [h4, ha3, hn1]
          have hd4 : h4.d = 0 := by simp [h4, hd3_nz]
          have he4 : h4.e = 0 := by simp [h4, he3]
          have hb4 : h4.b = h3.b % 2 := by
            simp only [h4, sp4ZActHumbert_sp4U12, ha3, hn1, qb]
            have _ := Int.mul_ediv_add_emod h3.b 2; omega
          have hb4_cases : h4.b = 0 ∨ h4.b = 1 := by rw [hb4]; omega
          refine ⟨γ₁ * sp4T1 qe * sp4LowerT2 qd * sp4U12 qb, ?_⟩
          rw [sp4ZActHumbert_mul, sp4ZActHumbert_mul, sp4ZActHumbert_mul]
          change h4 = canonicalHumbertForm (humbertDisc h)
          rw [← hdisc4]; unfold canonicalHumbertForm humbertDisc
          rcases hb4_cases with hb0 | hb1
          · have hmod0 : (h4.b ^ 2 - 4 * h4.a * h4.c - 4 * h4.d * h4.e) % 4 = 0 := by
              rw [hb0, ha4, hd4, he4]; omega
            simp only [hmod0, ↓reduceIte]
            ext <;> simp [ha4, hb0, hd4, he4]; omega
          · have hmod1 : (h4.b ^ 2 - 4 * h4.a * h4.c - 4 * h4.d * h4.e) % 4 ≠ 0 := by
              rw [hb1, ha4, hd4, he4]; omega
            simp only [hmod1, ↓reduceIte]
            ext <;> simp [ha4, hb1, hd4, he4]; omega
        · -- Step 3: n > 1, d = 0, e = 0; either c % n ≠ 0 or b % n ≠ 0 by primitivity
          by_cases hc_nz : h3.c % (n : ℤ) ≠ 0
          · let qc : ℤ := -(h3.c / (n : ℤ))
            let γc := sp4T1 qe * sp4LowerT2 qd * sp4T2 1 * sp4T1 qc
            have hec : (sp4ZActHumbert γc h1).e = h3.c % (n : ℤ) := by
              simp only [γc, sp4ZActHumbert_mul]; change (sp4ZActHumbert (sp4T1 qc)
                (sp4ZActHumbert (sp4T2 1) h3)).e = _
              simp only [sp4ZActHumbert_sp4T2, sp4ZActHumbert_sp4T1, ha3, hd3_nz, he3, qc]
              have hdiv := Int.mul_ediv_add_emod h3.c (n : ℤ); linarith
            have hrange : 0 ≤ (sp4ZActHumbert γc h1).e ∧ (sp4ZActHumbert γc h1).e < (n : ℤ) := by
              rw [hec]; exact ⟨Int.emod_nonneg _ (ne_of_gt hnZ), Int.emod_lt_of_pos _ hnZ⟩
            have henz : (sp4ZActHumbert γc h1).e ≠ 0 := by rw [hec]; exact hc_nz
            exact reduce_from γc (humbertMeasure_pos_of_e henz)
              (lt_of_le_of_lt (humbertMeasure_le_e henz) (by omega))
          · push Not at hc_nz
            have hb_nz : h3.b % (n : ℤ) ≠ 0 := by
              intro hb0
              have hu := (isPrimitiveHumbert_iff_dvd h3).mp hprim3 (n : ℤ)
                (by rw [ha3]) (Int.dvd_of_emod_eq_zero hb0) (Int.dvd_of_emod_eq_zero hc_nz)
                (by rw [hd3_nz]; exact dvd_zero _) (by rw [he3]; exact dvd_zero _)
              rw [Int.isUnit_iff_natAbs_eq] at hu; exact hn1 (by simpa using hu)
            let qb : ℤ := -(h3.b / (n : ℤ))
            let γb := sp4T1 qe * sp4LowerT2 qd * sp4T12 1 * sp4T1 qb
            have heb : (sp4ZActHumbert γb h1).e = h3.b % (n : ℤ) := by
              simp only [γb, sp4ZActHumbert_mul]; change (sp4ZActHumbert (sp4T1 qb)
                (sp4ZActHumbert (sp4T12 1) h3)).e = _
              simp only [sp4ZActHumbert_sp4T12, sp4ZActHumbert_sp4T1, ha3, hd3_nz, he3, qb]
              have hdiv := Int.mul_ediv_add_emod h3.b (n : ℤ); linarith
            have hrange : 0 ≤ (sp4ZActHumbert γb h1).e ∧ (sp4ZActHumbert γb h1).e < (n : ℤ) := by
              rw [heb]; exact ⟨Int.emod_nonneg _ (ne_of_gt hnZ), Int.emod_lt_of_pos _ hnZ⟩
            have henz : (sp4ZActHumbert γb h1).e ≠ 0 := by rw [heb]; exact hb_nz
            exact reduce_from γb (humbertMeasure_pos_of_e henz)
              (lt_of_le_of_lt (humbertMeasure_le_e henz) (by omega))

/-- Complete $\mathrm{Sp}_{4}(\mathbb{Z})$ normal-form theorem (Humbert; van der Geer Ch. IX,
Prop. 2.1): every primitive Humbert form of positive discriminant is $\mathrm{Sp}_{4}(\mathbb{Z})$-
equivalent to `canonicalHumbertForm (humbertDisc h)`. -/
theorem exists_sp4Z_eq_canonicalHumbertForm (h : HumbertForm) (hprim : IsPrimitiveHumbert h)
    (hpos : 0 < humbertDisc h) :
    ∃ γ : symplecticGroup (Fin 2) ℤ, sp4ZActHumbert γ h = canonicalHumbertForm (humbertDisc h) := by
  by_cases hm : 0 < humbertMeasure h
  · exact exists_sp4Z_eq_canonical_of_measure_pos (humbertMeasure h) hm h hprim rfl
  · have hzero : h.a = 0 ∧ h.c = 0 ∧ h.d = 0 ∧ h.e = 0 := by
      have hm0 : humbertMeasure h = 0 := Nat.eq_zero_of_not_pos hm
      unfold humbertMeasure minPos2 at hm0
      split_ifs at hm0 <;> exact ⟨by omega, by omega, by omega, by omega⟩
    have hbne : h.b ≠ 0 := by
      intro hb0; rw [humbertDisc, hzero.1, hzero.2.1, hzero.2.2.1, hzero.2.2.2, hb0] at hpos
      omega
    set h' := sp4ZActHumbert (sp4T12 1) h
    have he' : h'.e = h.b := by simp [h', hzero.2.2.1, hzero.2.2.2]
    have hm' : 0 < humbertMeasure h' := humbertMeasure_pos_of_e (by rw [he']; exact hbne)
    obtain ⟨γ', hγ'⟩ := exists_sp4Z_eq_canonical_of_measure_pos (humbertMeasure h') hm' h'
      ((isPrimitiveHumbert_sp4ZActHumbert _ _).mpr hprim) rfl
    refine ⟨sp4T12 1 * γ', ?_⟩
    rw [sp4ZActHumbert_mul, hγ', humbertDisc_sp4ZActHumbert]

/-- Every Humbert surface $H_{\Delta}$ ($\Delta > 0$, $\Delta \equiv 0, 1 \pmod{4}$) is the single
$\mathrm{Sp}_{4}(\mathbb{Z})$-orbit of the canonical locus `canonicalHumbertForm Δ`. -/
theorem mem_humbertSurface_iff_exists_sp4Z_canonical {Δ : ℤ} (hpos : 0 < Δ)
    (hmod : Δ % 4 = 0 ∨ Δ % 4 = 1) {τ : SymMat2 ℂ} :
    τ ∈ humbertSurface Δ ↔
      IsInSiegelUpperHalf2 τ ∧
        ∃ γ : symplecticGroup (Fin 2) ℤ,
          sp4ZAct γ τ ∈ humbertLocus (canonicalHumbertForm Δ) := by
  constructor
  · rintro ⟨hτ, h, hprim, rfl, hev⟩
    obtain ⟨γ, hγ⟩ := exists_sp4Z_eq_canonicalHumbertForm h hprim hpos
    refine ⟨hτ, γ⁻¹, sp4ZAct_mem_siegelUpperHalf2 γ⁻¹ hτ, ?_⟩
    have heq := humbertEval_sp4ZActHumbert γ⁻¹ (canonicalHumbertForm (humbertDisc h)) hτ
    conv_lhs at heq => rw [← hγ]
    rw [← sp4ZActHumbert_mul, mul_inv_cancel, sp4ZActHumbert_one, hev] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (sp4FactorC_det_ne_zero γ⁻¹ hτ)
  · rintro ⟨hτ, γ, _, hev⟩
    refine ⟨hτ, sp4ZActHumbert γ (canonicalHumbertForm Δ),
      (isPrimitiveHumbert_sp4ZActHumbert _ _).mpr (isPrimitiveHumbert_canonicalHumbertForm Δ),
      by rw [humbertDisc_sp4ZActHumbert, humbertDisc_canonicalHumbertForm hmod], ?_⟩
    rw [humbertEval_sp4ZActHumbert γ _ hτ, hev, mul_zero]

/-! ### Section 4: Canonical Loci $H_{1}$, $H_{4}$, and Igusa Thetanullwerte Bridge -/

/-- Canonical diagonal product relation $H_{1}$ ($\tau_{2} = 0$, discriminant $\Delta = 1$). -/
@[expose] def humbertFormH1 : HumbertForm := ⟨0, 1, 0, 0, 0⟩

/-- Canonical diagonal involution relation $H_{4}$ ($\tau_{1} = \tau_{3}$, discriminant
$\Delta = 4$). -/
@[expose] def humbertFormH4 : HumbertForm := ⟨1, 0, -1, 0, 0⟩

@[simp] theorem humbertDisc_humbertFormH1 : humbertDisc humbertFormH1 = 1 := rfl

@[simp] theorem humbertDisc_humbertFormH4 : humbertDisc humbertFormH4 = 4 := rfl

theorem isPrimitiveHumbert_humbertFormH1 : IsPrimitiveHumbert humbertFormH1 := rfl

theorem isPrimitiveHumbert_humbertFormH4 : IsPrimitiveHumbert humbertFormH4 := rfl

theorem sp4ZActHumbert_h1_to_canonical :
    sp4ZActHumbert (sp4T12 1 * sp4J1) humbertFormH1 = canonicalHumbertForm 1 := by
  rw [sp4ZActHumbert_mul, sp4ZActHumbert_sp4T12, sp4ZActHumbert_sp4J1]; decide

theorem humbertFormH4_eq_canonical : humbertFormH4 = canonicalHumbertForm 4 := rfl

@[simp] theorem sp4ZAct_sp4Neg2 (τ : SymMat2 ℂ) :
    sp4ZAct sp4Neg2 τ = (τ.1, -τ.2.1, τ.2.2) := by
  have hD : (sp4FactorC sp4Neg2 τ) = !![1, 0; 0, -1] := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [sp4FactorC, sp4BlockC, sp4BlockD, sp4Neg2]
  have hDinv : (!![(1 : ℂ), 0; 0, -1])⁻¹ = !![1, 0; 0, -1] :=
    Matrix.inv_eq_right_inv (by ext i j; match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hN : sp4NumC sp4Neg2 τ = !![τ.1, τ.2.1; -τ.2.1, -τ.2.2] := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [sp4NumC, sp4BlockA, sp4BlockB, sp4Neg2, symMat2ToMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
  simp [sp4ZAct, matrixToSymMat2, hD, hDinv, hN, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem sp4ZAct_sp4Swap (τ : SymMat2 ℂ) :
    sp4ZAct sp4Swap τ = (τ.2.2, τ.2.1, τ.1) := by
  have hD : sp4FactorC sp4Swap τ = !![0, 1; 1, 0] := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [sp4FactorC, sp4BlockC, sp4BlockD, sp4Swap]
  have hDinv : (!![(0 : ℂ), 1; 1, 0])⁻¹ = !![0, 1; 1, 0] :=
    Matrix.inv_eq_right_inv (by ext i j; match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hN : sp4NumC sp4Swap τ = !![τ.2.1, τ.2.2; τ.1, τ.2.1] := by
    ext i j; match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 =>
      simp [sp4NumC, sp4BlockA, sp4BlockB, sp4Swap, symMat2ToMatrix, Matrix.mul_apply,
        Fin.sum_univ_two]
  simp [sp4ZAct, matrixToSymMat2, hD, hDinv, hN, Matrix.mul_apply, Fin.sum_univ_two]

/-- Characterization of the canonical product locus $H_{1}$ ($\tau_{2} = 0$) and its
involution stabilizer `sp4Neg2`. -/
theorem mem_humbertLocus_H1_iff (τ : SymMat2 ℂ) :
    τ ∈ humbertLocus humbertFormH1 ↔ IsInSiegelUpperHalf2 τ ∧ τ.2.1 = 0 := by
  simp [humbertLocus, humbertFormH1, humbertEval]

theorem mem_humbertLocus_H1_iff_fixed_neg2 (τ : SymMat2 ℂ) :
    τ ∈ humbertLocus humbertFormH1 ↔ IsInSiegelUpperHalf2 τ ∧ sp4ZAct sp4Neg2 τ = τ := by
  rcases τ with ⟨τ₁, τ₂, τ₃⟩
  rw [mem_humbertLocus_H1_iff, sp4ZAct_sp4Neg2]
  constructor
  · rintro ⟨hτ, h0⟩; dsimp at h0; exact ⟨hτ, by simp [h0]⟩
  · rintro ⟨hτ, heq⟩
    have h2 : -τ₂ = τ₂ := congrArg (fun p : SymMat2 ℂ => p.2.1) heq
    exact ⟨hτ, by
      have : (2 : ℂ) * τ₂ = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero⟩

/-- Characterization of the canonical diagonal locus $H_{4}$ ($\tau_{1} = \tau_{3}$) and its
involution stabilizer `sp4Swap`. -/
theorem mem_humbertLocus_H4_iff (τ : SymMat2 ℂ) :
    τ ∈ humbertLocus humbertFormH4 ↔ IsInSiegelUpperHalf2 τ ∧ τ.1 = τ.2.2 := by
  simp [humbertLocus, humbertFormH4, humbertEval, add_neg_eq_zero]

theorem mem_humbertLocus_H4_iff_fixed_swap (τ : SymMat2 ℂ) :
    τ ∈ humbertLocus humbertFormH4 ↔ IsInSiegelUpperHalf2 τ ∧ sp4ZAct sp4Swap τ = τ := by
  rcases τ with ⟨τ₁, τ₂, τ₃⟩
  rw [mem_humbertLocus_H4_iff, sp4ZAct_sp4Swap]
  constructor
  · rintro ⟨hτ, h13⟩; dsimp at h13; exact ⟨hτ, by simp [h13]⟩
  · rintro ⟨hτ, heq⟩; exact ⟨hτ, (congrArg Prod.fst heq).symm⟩

/-- Intersection $H_{1} \cap H_{4}$: square product abelian surfaces $E_{\tau_{1}} \times
E_{\tau_{1}}$. -/
theorem mem_humbertLocus_H1_inter_H4_iff (τ : SymMat2 ℂ) :
    τ ∈ humbertLocus humbertFormH1 ∩ humbertLocus humbertFormH4 ↔
      IsInSiegelUpperHalf2 τ ∧ τ.2.1 = 0 ∧ τ.1 = τ.2.2 := by
  simp only [Set.mem_inter_iff, mem_humbertLocus_H1_iff, mem_humbertLocus_H4_iff]
  tauto

/-- $H_{1}$ is the $\mathrm{Sp}_{4}(\mathbb{Z})$-orbit of the diagonal product locus
$\{\tau_{2} = 0\}$. -/
theorem mem_humbertSurface_one_iff (τ : SymMat2 ℂ) :
    τ ∈ humbertSurface 1 ↔
      IsInSiegelUpperHalf2 τ ∧
        ∃ γ : symplecticGroup (Fin 2) ℤ, sp4ZAct γ τ ∈ humbertLocus humbertFormH1 := by
  rw [mem_humbertSurface_iff_exists_sp4Z_canonical (by decide : (0 : ℤ) < 1)
    (Or.inr (by decide))]
  refine and_congr_right fun hτ => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ⟩
    refine ⟨(sp4T12 1 * sp4J1) * γ, sp4ZAct_mem_siegelUpperHalf2 _ hτ, ?_⟩
    rw [sp4ZAct_mul _ _ hτ]
    have h := humbertEval_sp4ZActHumbert (sp4T12 1 * sp4J1) humbertFormH1
      (sp4ZAct_mem_siegelUpperHalf2 γ hτ)
    rw [sp4ZActHumbert_h1_to_canonical, hγ.2] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (sp4FactorC_det_ne_zero _ (sp4ZAct_mem_siegelUpperHalf2 γ hτ))
  · rintro ⟨γ, hγ⟩
    refine ⟨(sp4T12 1 * sp4J1)⁻¹ * γ, sp4ZAct_mem_siegelUpperHalf2 _ hτ, ?_⟩
    have h := humbertEval_sp4ZActHumbert (sp4T12 1 * sp4J1) humbertFormH1
      (sp4ZAct_mem_siegelUpperHalf2 ((sp4T12 1 * sp4J1)⁻¹ * γ) hτ)
    rw [sp4ZActHumbert_h1_to_canonical, ← sp4ZAct_mul _ _ hτ, ← mul_assoc, mul_inv_cancel,
      one_mul, hγ.2, mul_zero] at h
    exact h

/-- $H_{4}$ is the $\mathrm{Sp}_{4}(\mathbb{Z})$-orbit of the diagonal locus
$\{\tau_{1} = \tau_{3}\}$. -/
theorem mem_humbertSurface_four_iff (τ : SymMat2 ℂ) :
    τ ∈ humbertSurface 4 ↔
      IsInSiegelUpperHalf2 τ ∧
        ∃ γ : symplecticGroup (Fin 2) ℤ, sp4ZAct γ τ ∈ humbertLocus humbertFormH4 := by
  simpa [humbertFormH4_eq_canonical] using
    mem_humbertSurface_iff_exists_sp4Z_canonical (Δ := 4) (by decide) (Or.inl (by decide)) (τ := τ)

/-- Modulo-$2$ reduction homomorphism $\mathrm{Sp}_{4}(\mathbb{Z}) \to
\mathrm{Sp}_{4}(\mathbb{F}_{2})$. -/
@[expose] def sp4ZToZMod2 : symplecticGroup (Fin 2) ℤ →* symplecticGroup (Fin 2) (ZMod 2) where
  toFun γ := ⟨(Int.castRingHom (ZMod 2)).mapMatrix γ.1,
    SymplecticGroup.map_mem γ.2 (Int.castRingHom (ZMod 2))⟩
  map_one' := Subtype.ext (RingHom.map_one _)
  map_mul' _ _ := Subtype.ext (RingHom.map_mul _ _ _)

/-- Exact order-$2$ vanishing of the Igusa cusp form $\chi_{10}$ along the diagonal product locus
$H_{1}$ ($\theta_{(1,1;1,1)} = 0$), together with the genus-$1$ product pullbacks
$(E_{4}^{(1)} E_{4}^{(2)}, E_{6}^{(1)} E_{6}^{(2)}, 0, \Delta^{(1)} \Delta^{(2)})$. -/
theorem igusaChi10_order_two_along_H1 :
    thetaVar ev1111 ^ 2 ∣ igusaChi10 ∧
    ¬ thetaVar ev1111 ^ 3 ∣ igusaChi10 ∧
    diagH1Eval igusaChi10SqQ = 0 ∧
    diagH1Eval igusaPsi4Q = genus1E4 (MvPolynomial.X 0) (MvPolynomial.X 1) *
      genus1E4 (MvPolynomial.X 2) (MvPolynomial.X 3) ∧
    diagH1Eval igusaPsi6Q = genus1E6 (MvPolynomial.X 0) (MvPolynomial.X 1) *
      genus1E6 (MvPolynomial.X 2) (MvPolynomial.X 3) ∧
    diagH1Eval igusaChi12Q = genus1Delta (MvPolynomial.X 0) (MvPolynomial.X 1) *
      genus1Delta (MvPolynomial.X 2) (MvPolynomial.X 3) := by
  have h := diagH1Eval_riemann_and_igusa
  exact ⟨thetaVar_ev1111_sq_dvd_igusaChi10, not_thetaVar_ev1111_cube_dvd_igusaChi10,
    h.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- The mod-$2$ image of the $H_{4}$-involution `sp4Swap` fixes all four Igusa quartic generators
and preserves the formal Riemann quartic ideal. -/
theorem sp4Swap_preserves_igusa_and_riemann :
    sp4QuarticAct (sp4ZToZMod2 sp4Swap) igusaPsi4Q = igusaPsi4Q ∧
    sp4QuarticAct (sp4ZToZMod2 sp4Swap) igusaPsi6Q = igusaPsi6Q ∧
    sp4QuarticAct (sp4ZToZMod2 sp4Swap) igusaChi10SqQ = igusaChi10SqQ ∧
    sp4QuarticAct (sp4ZToZMod2 sp4Swap) igusaChi12Q = igusaChi12Q ∧
    ∀ P ∈ riemannQuarticIdeal, sp4QuarticAct (sp4ZToZMod2 sp4Swap) P ∈ riemannQuarticIdeal :=
  ⟨sp4QuarticAct_igusaPsi4Q _, sp4QuarticAct_igusaPsi6Q _, sp4QuarticAct_igusaChi10SqQ _,
    sp4QuarticAct_igusaChi12Q _, fun _ hP => sp4QuarticAct_mem_riemannQuarticIdeal _ hP⟩

end

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Fourier.ZMod

/-!
# Character Orthogonality and Gauss-Sum Norm Squared for Primitive Dirichlet Characters

For a positive modulus $D$ and a complex Dirichlet character $\chi$ modulo $D$, the classical
Gauss sum attached to the canonical additive character $a \mapsto \exp(2\pi i a / D)$ on
$\mathbb{Z}/D\mathbb{Z}$ governs the root number and functional equation of $L(s, \chi)$ as well
as local Weil-index and lattice Gauss-sum norms. When $\chi$ is primitive and $D \ge 2$, the
complete character sum over $\mathbb{Z}/D\mathbb{Z}$ vanishes and the Gauss sum has squared
Euclidean norm equal to $D$.

## Main declarations

* `WeilGaussNorm.sum_eq_zero_of_isPrimitive`: complete character-sum
  orthogonality $\sum_{a \in \mathbb{Z}/D\mathbb{Z}} \chi(a) = 0$ for primitive $\chi$ with
  $D \ge 2$.
* `WeilGaussNorm.sum_mul_exp_eq_gaussSum_stdAddChar`: identification
  of the exponential sum $\sum_{a \in \mathbb{Z}/D\mathbb{Z}} \chi(a) \exp(2\pi i a / D)$ with the
  character Gauss sum attached to the standard additive character on $\mathbb{Z}/D\mathbb{Z}$.
* `WeilGaussNorm.norm_gaussSum_sq_of_isPrimitive`: exact squared-norm
  identity $\|\tau(\chi)\|^2 = D$ for any primitive complex Dirichlet character modulo $D \ge 1$,
  proved via discrete Fourier inversion on $\mathbb{Z}/D\mathbb{Z}$.
* `WeilGaussNorm.primitive_char_sum_zero_and_gaussSum_norm_sq`: combined orthogonality and
  exponential Gauss-sum norm-squared theorem for primitive complex Dirichlet characters of modulus
  $D \ge 2$.
* `WeilGaussNorm.level_one_gaussSum_and_sum`: sharpness witness at
  modulus $D = 1$, where every Dirichlet character is primitive with Gauss-sum norm squared $1$
  yet has complete character sum equal to $1 \ne 0$.
* `WeilGaussNorm.mod_four_principal_gaussSum_sq`: sharpness witness at
  composite modulus $D = 4$, where the principal character fails primitivity, has complete
  character sum $2 \ne 0$, and has vanishing exponential Gauss sum of squared norm $0 \ne 4$.
-/

public section

open Finset Complex
open scoped BigOperators Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.WeilGaussNorm

/-- Pointwise equality between the standard complex additive character on $\mathbb{Z}/D\mathbb{Z}$
and $\exp(2\pi i a / D)$ evaluated at the canonical residue representative $0 \le a < D$. -/
private theorem stdAddChar_eq_exp_val {D : ℕ} [NeZero D] (a : ZMod D) :
    ZMod.stdAddChar a =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (D : ℝ))) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_assoc]

/-- For a primitive complex Dirichlet character $\chi$ of modulus $D \ge 2$, the sum of $\chi(a)$
over all residue classes $a \in \mathbb{Z}/D\mathbb{Z}$ vanishes. -/
theorem sum_eq_zero_of_isPrimitive
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) (χ : DirichletCharacter ℂ D) (hprim : χ.IsPrimitive) :
    ∑ a : ZMod D, χ a = 0 := by
  have hne : χ ≠ 1 := by
    intro h1
    have hcond : χ.conductor = D := (DirichletCharacter.isPrimitive_def χ).mp hprim
    rw [h1, DirichletCharacter.conductor_one] at hcond
    omega
  exact MulChar.sum_eq_zero_of_ne_one hne

/-- For any positive modulus $D$ and any complex Dirichlet character $\chi$ modulo $D$, the
exponential sum $\sum_{a \in \mathbb{Z}/D\mathbb{Z}} \chi(a) \exp(2\pi i a / D)$ coincides with
the algebraic Gauss sum attached to $\chi$ and the standard additive character. -/
theorem sum_mul_exp_eq_gaussSum_stdAddChar
    {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) :
    (∑ a : ZMod D,
      χ a * Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (D : ℝ)))) =
      gaussSum χ ZMod.stdAddChar := by
  rw [gaussSum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [stdAddChar_eq_exp_val]

/-- For any positive modulus $D$ and any primitive complex Dirichlet character $\chi$ modulo $D$,
the Gauss sum attached to the standard additive character satisfies $\|\tau(\chi)\|^2 = D$. -/
theorem norm_gaussSum_sq_of_isPrimitive
    {D : ℕ} [NeZero D] (χ : DirichletCharacter ℂ D) (hprim : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (D : ℝ) := by
  have hdft :
      ZMod.dft (⇑χ) =
        fun k : ZMod D ↦ (χ⁻¹ (-1) * gaussSum χ ZMod.stdAddChar) * χ⁻¹ k := by
    ext k
    rw [hprim.fourierTransform_eq_inv_mul_gaussSum k, ← neg_one_mul k, map_mul, mul_right_comm]
  have hinv : ZMod.dft (ZMod.dft (⇑χ)) (-1) = (D : ℂ) := by
    have hdft2 := congr_fun (ZMod.dft_dft (⇑χ)) (-1 : ZMod D)
    rw [smul_eq_mul, neg_neg, MulChar.map_one, mul_one] at hdft2
    exact hdft2
  have hrhs :
      ZMod.dft (ZMod.dft (⇑χ)) (-1) =
        ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdft]
    have hcmul :=
      congr_fun (ZMod.dft_const_mul (χ⁻¹ (-1) * gaussSum χ ZMod.stdAddChar) (⇑χ⁻¹)) (-1 : ZMod D)
    rw [hcmul, hprim.inv.fourierTransform_eq_inv_mul_gaussSum (-1 : ZMod D)]
    rw [inv_inv, neg_neg, MulChar.map_one, one_mul, gaussSum_inv_eq_conj]
    have hunit : χ⁻¹ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply isUnit_neg_one]
    calc
      (χ⁻¹ (-1) * gaussSum χ ZMod.stdAddChar) *
          (χ (-1) * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar)) =
          (χ⁻¹ (-1) * χ (-1)) *
            (gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar)) := by
        ring
      _ = gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) := by
        rw [hunit, one_mul]
      _ = ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heqC : ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) = ((D : ℝ) : ℂ) := by
    rw [← hrhs, hinv, Complex.ofReal_natCast]
  exact Complex.ofReal_inj.mp heqC

/-- For any integer $D \ge 2$ and any primitive complex Dirichlet character $\chi$ modulo $D$, the
complete character sum over $\mathbb{Z}/D\mathbb{Z}$ vanishes and the exponential Gauss sum
$\sum_{a \in \mathbb{Z}/D\mathbb{Z}} \chi(a) \exp(2\pi i a / D)$ has squared norm equal to $D$. -/
theorem primitive_char_sum_zero_and_gaussSum_norm_sq
    {D : ℕ} [NeZero D] (hD2 : 2 ≤ D) (χ : DirichletCharacter ℂ D) (hprim : χ.IsPrimitive) :
    (∑ a : ZMod D, χ a = 0) ∧
      ‖∑ a : ZMod D,
        χ a * Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (D : ℝ)))‖ ^ 2 = (D : ℝ) := by
  refine ⟨sum_eq_zero_of_isPrimitive hD2 χ hprim, ?_⟩
  rw [sum_mul_exp_eq_gaussSum_stdAddChar]
  exact norm_gaussSum_sq_of_isPrimitive χ hprim

/-- At modulus $D = 1$, every complex Dirichlet character is primitive and has exponential Gauss
sum of squared norm $1$, whereas its complete character sum equals $1 \ne 0$, confirming sharpness
of the hypothesis $2 \le D$ for character-sum vanishing. -/
theorem level_one_gaussSum_and_sum (χ : DirichletCharacter ℂ 1) :
    χ.IsPrimitive ∧
      (∑ a : ZMod 1, χ a = 1) ∧
      ‖∑ a : ZMod 1,
        χ a * Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (1 : ℝ)))‖ ^ 2 = (1 : ℝ) := by
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.level_one χ]
    exact DirichletCharacter.isPrimitive_one_level_one
  have h1 : ∀ a : ZMod 1, χ a = 1 := fun a ↦ by
    rw [Subsingleton.elim a 1, MulChar.map_one]
  have hsum : ∑ a : ZMod 1, χ a = 1 := by
    rw [Fintype.sum_unique]
    exact h1 _
  refine ⟨hprim, hsum, ?_⟩
  have h1cast : ((1 : ℕ) : ℝ) = (1 : ℝ) := Nat.cast_one
  rw [← h1cast, sum_mul_exp_eq_gaussSum_stdAddChar]
  exact norm_gaussSum_sq_of_isPrimitive χ hprim

/-- Explicit four-term expansion of a complex sum over $\mathbb{Z}/4\mathbb{Z}$. -/
private theorem sum_zmod_four (f : ZMod 4 → ℂ) :
    ∑ a : ZMod 4, f a = f 0 + f 1 + f 2 + f 3 := by
  classical
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hlt : a.val < 4 := ZMod.val_lt a
    have hcast : ((a.val : ℕ) : ZMod 4) = a := ZMod.natCast_zmod_val a
    rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3) with h | h | h | h
    · left
      rw [← hcast, h, Nat.cast_zero]
    · right
      left
      rw [← hcast, h, Nat.cast_one]
    · right
      right
      left
      rw [← hcast, h]
      norm_num
    · right
      right
      right
      rw [← hcast, h]
      norm_num
  have h0not : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hv : (0 : ZMod 4).val = (1 : ZMod 4).val := congrArg ZMod.val h
      change 0 = 1 at hv
      omega
    · intro h
      have hv : (0 : ZMod 4).val = (2 : ZMod 4).val := congrArg ZMod.val h
      change 0 = 2 at hv
      omega
    · intro h
      have hv : (0 : ZMod 4).val = (3 : ZMod 4).val := congrArg ZMod.val h
      change 0 = 3 at hv
      omega
  have h1not : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h
      have hv : (1 : ZMod 4).val = (2 : ZMod 4).val := congrArg ZMod.val h
      change 1 = 2 at hv
      omega
    · intro h
      have hv : (1 : ZMod 4).val = (3 : ZMod 4).val := congrArg ZMod.val h
      change 1 = 3 at hv
      omega
  have h2not : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by
    simp only [Finset.mem_singleton]
    intro h
    have hv : (2 : ZMod 4).val = (3 : ZMod 4).val := congrArg ZMod.val h
    change 2 = 3 at hv
    omega
  rw [huniv, Finset.sum_insert h0not, Finset.sum_insert h1not, Finset.sum_insert h2not,
    Finset.sum_singleton]
  ring

/-- In $\mathbb{Z}/4\mathbb{Z}$, the residue class $2$ is nonzero and not a unit, and the standard
additive character sends $2$ to $-1$. -/
private theorem mod_four_two_properties :
    (2 : ZMod 4) ≠ 0 ∧ ¬ IsUnit (2 : ZMod 4) ∧ ZMod.stdAddChar (2 : ZMod 4) = -1 := by
  have h2ne0 : (2 : ZMod 4) ≠ 0 := by
    intro h20
    have hval : (2 : ZMod 4).val = (0 : ZMod 4).val := congrArg ZMod.val h20
    change 2 = 0 at hval
    omega
  have h2notUnit : ¬ IsUnit (2 : ZMod 4) := by
    intro hu
    have hmul : (2 : ZMod 4) * (2 : ZMod 4) = 0 := by
      have h4 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
      calc
        (2 : ZMod 4) * (2 : ZMod 4) = ((4 : ℕ) : ZMod 4) := by norm_num
        _ = 0 := h4
    exact h2ne0 (hu.mul_left_eq_zero.mp hmul)
  have hchar2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
    have hsq : ZMod.stdAddChar (2 : ZMod 4) ^ 2 = 1 := by
      rw [sq, ← AddChar.map_add_eq_mul]
      have hadd : (2 : ZMod 4) + (2 : ZMod 4) = 0 := by
        have h4 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
        calc
          (2 : ZMod 4) + (2 : ZMod 4) = ((4 : ℕ) : ZMod 4) := by norm_num
          _ = 0 := h4
      rw [hadd, AddChar.map_zero_eq_one]
    have hne1 : ZMod.stdAddChar (2 : ZMod 4) ≠ 1 := by
      intro h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 4))] at h1
      exact h2ne0 (ZMod.injective_stdAddChar h1)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  exact ⟨h2ne0, h2notUnit, hchar2⟩

/-- At composite modulus $D = 4$, the principal Dirichlet character fails to be primitive, has
complete character sum $2 \ne 0$, and has vanishing exponential Gauss sum of squared norm
$0 \ne 4$, confirming sharpness of the primitivity hypothesis. -/
theorem mod_four_principal_gaussSum_sq :
    ¬ (1 : DirichletCharacter ℂ 4).IsPrimitive ∧
      (∑ a : ZMod 4, (1 : DirichletCharacter ℂ 4) a = 2) ∧
      ‖∑ a : ZMod 4,
        (1 : DirichletCharacter ℂ 4) a *
          Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) / (4 : ℝ)))‖ ^ 2 = 0 := by
  obtain ⟨_, h2notUnit, hchar2⟩ := mod_four_two_properties
  have hnotPrim : ¬ (1 : DirichletCharacter ℂ 4).IsPrimitive := by
    intro hprim
    have hcond : (1 : DirichletCharacter ℂ 4).conductor = 4 :=
      (DirichletCharacter.isPrimitive_def (1 : DirichletCharacter ℂ 4)).mp hprim
    rw [DirichletCharacter.conductor_one] at hcond
    omega
  have h0 : (1 : DirichletCharacter ℂ 4) 0 = 0 :=
    DirichletCharacter.map_zero' (1 : DirichletCharacter ℂ 4) (by norm_num)
  have h1 : (1 : DirichletCharacter ℂ 4) 1 = 1 := MulChar.map_one (1 : DirichletCharacter ℂ 4)
  have h2 : (1 : DirichletCharacter ℂ 4) 2 = 0 :=
    MulChar.map_nonunit (1 : DirichletCharacter ℂ 4) h2notUnit
  have h3eq : (3 : ZMod 4) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := ZMod.natCast_self 4
    calc
      (3 : ZMod 4) + 1 = ((4 : ℕ) : ZMod 4) := by norm_num
      _ = 0 := h4
  have h3 : (1 : DirichletCharacter ℂ 4) 3 = 1 := by
    rw [h3eq]
    exact MulChar.one_apply isUnit_neg_one
  have hsum : ∑ a : ZMod 4, (1 : DirichletCharacter ℂ 4) a = 2 := by
    rw [sum_zmod_four, h0, h1, h2, h3]
    norm_num
  have hgauss : gaussSum (1 : DirichletCharacter ℂ 4) ZMod.stdAddChar = 0 := by
    rw [gaussSum, sum_zmod_four, h0, h1, h2, h3]
    have h3add : (3 : ZMod 4) = (1 : ZMod 4) + (2 : ZMod 4) := by norm_num
    rw [h3add, AddChar.map_add_eq_mul, hchar2]
    ring
  refine ⟨hnotPrim, hsum, ?_⟩
  have h4cast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
  rw [← h4cast, sum_mul_exp_eq_gaussSum_stdAddChar, hgauss, norm_zero, zero_pow two_ne_zero]

end PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.WeilGaussNorm

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Spin-S Operators, Rodrigues Rotations, and Lattice Embeddings

Finite-dimensional matrix representation of quantum spin-$S$ systems
($S = \mathrm{twoS}/2 \in \frac{1}{2}\mathbb{N}$), spatial $\mathrm{SO}(3)$ rotations,
multi-site lattice embeddings, and the Lie--Trotter trace domination inequality.

## Main definitions

* `QuantumSpin.spinVal`: spin quantum number $S = \mathrm{twoS} / 2$.
* `QuantumSpin.spinPlus`, `QuantumSpin.spinMinus`: spin raising and lowering matrices $S^\pm$.
* `QuantumSpin.spinOp`, `QuantumSpin.vecSpinOp`: Cartesian spin matrices $S^{(k)}$ and $a \cdot S$.
* `QuantumSpin.rodriguesRotate`, `QuantumSpin.spinRotation`: Rodrigues rotation and
  $\exp(-i \, a \cdot S) \in \mathrm{U}(2S + 1)$.
* `QuantumSpin.siteOp`, `QuantumSpin.piSumEquiv`, `QuantumSpin.siteProdUnitary`: lattice embeddings.
* `QuantumSpin.EntryDom`: entrywise domination $|A_{ij}| \le \mathrm{Re}(B_{ij})$.

## Main results

* `QuantumSpin.norm_spinOp_two_entry_le_spinOp_one`: $|S^{(2)}_{ij}| \le \mathrm{Re}(S^{(1)}_{ij})$.
* `QuantumSpin.comm_vecSpinOp`, `QuantumSpin.spinOp_casimir`: $\mathfrak{su}(2)$ relations.
* `QuantumSpin.exp_neg_I_smul_vecSpinOp_mul_exp`: unitary conjugation of $b \cdot S$ by $a \cdot S$.
* `QuantumSpin.exists_unitary_spinFlip`, `QuantumSpin.exists_unitary_spinPerm`: sign flips & perms.
* `QuantumSpin.lieTrotter_add`, `QuantumSpin.norm_trace_mul_exp_diagonal_add_le`: Lie--Trotter.
-/

@[expose] public section

open scoped ComplexConjugate Kronecker Matrix

namespace QuantumSpin

private lemma fin_three_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp

/-! ### Single-site spin-S operators -/

/-- The spin quantum number $S = \mathrm{twoS} / 2$ associated with `twoS : ℕ`. -/
noncomputable def spinVal (twoS : ℕ) : ℝ := (twoS : ℝ) / 2

/-- Definitional equation for `spinVal`. -/
theorem spinVal_def (twoS : ℕ) : spinVal twoS = (twoS : ℝ) / 2 := rfl

/-- Spin zero has quantum number `0`. -/
@[simp] theorem spinVal_zero : spinVal 0 = 0 := by simp [spinVal]

/-- The spin quantum number is nonnegative. -/
theorem spinVal_nonneg (twoS : ℕ) : 0 ≤ spinVal twoS := by rw [spinVal_def]; positivity

/-- For `0 < twoS`, the spin quantum number is strictly positive. -/
theorem spinVal_pos {twoS : ℕ} (h : 0 < twoS) : 0 < spinVal twoS := by rw [spinVal_def]; positivity

private lemma spinWeight_nonneg (twoS : ℕ) (j : Fin (twoS + 1)) :
    0 ≤ (j : ℝ) * ((twoS + 1 : ℝ) - (j : ℝ)) := by
  have hj : (j : ℝ) ≤ twoS := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

/-- The spin-$S$ raising operator $S^+$ on `Fin (twoS + 1)`. -/
noncomputable def spinPlus (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  Matrix.of fun (i j : Fin (twoS + 1)) ↦
    if (i : ℕ) + 1 = (j : ℕ) then (Real.sqrt ((j : ℝ) * ((twoS + 1 : ℝ) - (j : ℝ))) : ℂ) else 0

/-- Definitional equation for `spinPlus`. -/
theorem spinPlus_def (twoS : ℕ) :
    spinPlus twoS = Matrix.of fun (i j : Fin (twoS + 1)) ↦ if (i : ℕ) + 1 = (j : ℕ) then
        (Real.sqrt ((j : ℝ) * ((twoS + 1 : ℝ) - (j : ℝ))) : ℂ) else 0 := rfl

/-- Entry formula for `spinPlus`. -/
@[simp] theorem spinPlus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    spinPlus twoS i j = if (i : ℕ) + 1 = (j : ℕ) then
        (Real.sqrt ((j : ℝ) * ((twoS + 1 : ℝ) - (j : ℝ))) : ℂ) else 0 := rfl

/-- The spin-$S$ lowering operator $S^- = (S^+)^*$. -/
noncomputable def spinMinus (twoS : ℕ) : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
  (spinPlus twoS)ᴴ

/-- Definitional equation for `spinMinus`. -/
theorem spinMinus_def (twoS : ℕ) : spinMinus twoS = (spinPlus twoS)ᴴ := rfl

/-- Entry formula for `spinMinus`. -/
@[simp] theorem spinMinus_apply (twoS : ℕ) (i j : Fin (twoS + 1)) :
    spinMinus twoS i j = if (j : ℕ) + 1 = (i : ℕ) then
        (Real.sqrt ((i : ℝ) * ((twoS + 1 : ℝ) - (i : ℝ))) : ℂ) else 0 := by
  simp only [spinMinus, Matrix.conjTranspose_apply, spinPlus_apply]; split_ifs <;> simp

/-- The conjugate transpose of `spinPlus` is `spinMinus`. -/
@[simp] theorem spinPlus_conjTranspose (twoS : ℕ) : (spinPlus twoS)ᴴ = spinMinus twoS := rfl

/-- The conjugate transpose of `spinMinus` is `spinPlus`. -/
@[simp] theorem spinMinus_conjTranspose (twoS : ℕ) : (spinMinus twoS)ᴴ = spinPlus twoS :=
  Matrix.conjTranspose_conjTranspose _

/-- Every entry of `spinPlus` has nonnegative real part. -/
theorem spinPlus_nonneg_re (twoS : ℕ) (i j : Fin (twoS + 1)) : 0 ≤ (spinPlus twoS i j).re := by
  rw [spinPlus_apply]
  split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re, Real.sqrt_nonneg, le_refl]

/-- Every entry of `spinPlus` has zero imaginary part. -/
theorem spinPlus_im_zero (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (spinPlus twoS i j).im = 0 := by rw [spinPlus_apply]; split_ifs <;> simp

/-- Every entry of `spinMinus` has nonnegative real part. -/
theorem spinMinus_nonneg_re (twoS : ℕ) (i j : Fin (twoS + 1)) : 0 ≤ (spinMinus twoS i j).re := by
  rw [spinMinus_apply]
  split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re, Real.sqrt_nonneg, le_refl]

/-- Every entry of `spinMinus` has zero imaginary part. -/
theorem spinMinus_im_zero (twoS : ℕ) (i j : Fin (twoS + 1)) :
    (spinMinus twoS i j).im = 0 := by rw [spinMinus_apply]; split_ifs <;> simp

/-- The three Cartesian spin-$S$ operators $S^{(1)}, S^{(2)}, S^{(3)}$ indexed by `Fin 3`. -/
noncomputable def spinOp (twoS : ℕ) : Fin 3 → Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ
  | 0 => (1 / 2 : ℂ) • (spinPlus twoS + spinMinus twoS)
  | 1 => (-Complex.I / 2) • (spinPlus twoS - spinMinus twoS)
  | 2 => Matrix.diagonal (fun i : Fin (twoS + 1) ↦ ((spinVal twoS - (i : ℝ)) : ℂ))

/-- Formula for the first Cartesian spin operator $S^{(1)}$. -/
@[simp] theorem spinOp_zero (twoS : ℕ) :
    spinOp twoS 0 = (1 / 2 : ℂ) • (spinPlus twoS + spinMinus twoS) := rfl

/-- Formula for the second Cartesian spin operator $S^{(2)}$. -/
@[simp] theorem spinOp_one (twoS : ℕ) :
    spinOp twoS 1 = (-Complex.I / 2) • (spinPlus twoS - spinMinus twoS) := rfl

/-- Formula for the third Cartesian spin operator $S^{(3)}$. -/
@[simp] theorem spinOp_two (twoS : ℕ) : spinOp twoS 2 =
    Matrix.diagonal (fun i : Fin (twoS + 1) ↦ ((spinVal twoS - (i : ℝ)) : ℂ)) := rfl

/-- Definitional characterization of `spinOp`. -/
theorem spinOp_def (twoS : ℕ) : spinOp twoS = ![(1 / 2 : ℂ) • (spinPlus twoS + spinMinus twoS),
    (-Complex.I / 2) • (spinPlus twoS - spinMinus twoS),
    Matrix.diagonal (fun i : Fin (twoS + 1) ↦ ((spinVal twoS - (i : ℝ)) : ℂ))] := by
  ext k i j; rcases fin_three_eq k with rfl | rfl | rfl <;> rfl

/-- Every entry of $S^{(1)}$ has nonnegative real part. -/
theorem spinOp_one_entry_re_nonneg (twoS : ℕ) (i j : Fin (twoS + 1)) :
    0 ≤ (spinOp twoS 0 i j).re := by
  simp only [spinOp_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  exact mul_nonneg (by norm_num)
    (add_nonneg (spinPlus_nonneg_re twoS i j) (spinMinus_nonneg_re twoS i j))

/-- The first Cartesian spin operator $S^{(1)}$ is entrywise real. -/
theorem spinOp_one_conj (twoS : ℕ) : (spinOp twoS 0).map star = spinOp twoS 0 := by
  ext i j
  simp only [Matrix.map_apply, spinOp_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [Complex.star_def, Complex.conj_eq_iff_im,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.add_im,
    spinPlus_im_zero, spinMinus_im_zero, add_zero, mul_zero]

/-- Multiplying $S^{(2)}$ by $i$ gives an entrywise real matrix:
$i S^{(2)} = \frac{1}{2}(S^+ - S^-)$. -/
theorem I_smul_spinOp_two_eq (twoS : ℕ) :
    Complex.I • spinOp twoS 1 = (1 / 2 : ℂ) • (spinPlus twoS - spinMinus twoS) := by
  rw [spinOp_one, smul_smul]; congr 1
  rw [show Complex.I * (-Complex.I / 2) = -(Complex.I * Complex.I) / 2 by ring, Complex.I_mul_I]
  norm_num

/-- The matrix $i S^{(2)}$ is entrywise real. -/
theorem I_smul_spinOp_two_conj (twoS : ℕ) :
    (Complex.I • spinOp twoS 1).map star = Complex.I • spinOp twoS 1 := by
  rw [I_smul_spinOp_two_eq]; ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [Complex.star_def, Complex.conj_eq_iff_im,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.sub_im,
    spinPlus_im_zero, spinMinus_im_zero, sub_zero, mul_zero]

/-- The third Cartesian spin operator $S^{(3)}$ is entrywise real. -/
theorem spinOp_three_conj (twoS : ℕ) : (spinOp twoS 2).map star = spinOp twoS 2 := by
  ext i j; simp only [Matrix.map_apply, spinOp_two, Matrix.diagonal_apply]; split_ifs <;> simp

/-- Entrywise domination $|S^{(2)}_{ij}| \le \mathrm{Re}(S^{(1)}_{ij})$ for all $i, j$. -/
theorem norm_spinOp_two_entry_le_spinOp_one (twoS : ℕ) (i j : Fin (twoS + 1)) :
    ‖spinOp twoS 1 i j‖ ≤ (spinOp twoS 0 i j).re := by
  have hp : spinPlus twoS i j = ((spinPlus twoS i j).re : ℂ) :=
    Complex.ext rfl (spinPlus_im_zero twoS i j)
  have hm : spinMinus twoS i j = ((spinMinus twoS i j).re : ℂ) :=
    Complex.ext rfl (spinMinus_im_zero twoS i j)
  have h1 : spinOp twoS 1 i j = (-Complex.I / 2) *
      (((spinPlus twoS i j).re - (spinMinus twoS i j).re : ℝ) : ℂ) := by
    simp only [spinOp_one, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [hp, hm]; push_cast; rfl
  have h0 : (spinOp twoS 0 i j).re =
      (1 / 2 : ℝ) * ((spinPlus twoS i j).re + (spinMinus twoS i j).re) := by
    simp only [spinOp_zero, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.add_re]
  rw [h1, norm_mul, Complex.norm_real, h0, show ‖-Complex.I / 2‖ = (1 / 2 : ℝ) by
      rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_ofNat]]
  exact mul_le_mul_of_nonneg_left
    (abs_le.mpr ⟨by linarith [spinPlus_nonneg_re twoS i j, spinMinus_nonneg_re twoS i j],
      by linarith [spinPlus_nonneg_re twoS i j, spinMinus_nonneg_re twoS i j]⟩) (by norm_num)

/-- Every Cartesian spin operator $S^{(k)}$ is Hermitian. -/
theorem isHermitian_spinOp (twoS : ℕ) (k : Fin 3) : (spinOp twoS k).IsHermitian := by
  rcases fin_three_eq k with rfl | rfl | rfl
  · rw [Matrix.IsHermitian, spinOp_zero, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      spinPlus_conjTranspose, spinMinus_conjTranspose, add_comm (spinMinus twoS) (spinPlus twoS)]
    congr 1; simp
  · rw [Matrix.IsHermitian, spinOp_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      spinPlus_conjTranspose, spinMinus_conjTranspose,
      show star (-Complex.I / 2 : ℂ) = -(-Complex.I / 2) by
        simp only [Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]; ring,
      neg_smul, ← smul_neg, neg_sub]
  · rw [Matrix.IsHermitian, spinOp_two, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

/-- Every Cartesian spin operator $S^{(k)}$ has trace zero. -/
theorem trace_spinOp (twoS : ℕ) (k : Fin 3) : (spinOp twoS k).trace = 0 := by
  rcases fin_three_eq k with rfl | rfl | rfl
  · simp [Matrix.trace, spinPlus_apply, spinMinus_apply]
  · simp [Matrix.trace, spinPlus_apply, spinMinus_apply]
  · simp only [spinOp_two, Matrix.trace_diagonal, spinVal, ← Complex.ofReal_sub,
      ← Complex.ofReal_sum, ← Complex.ofReal_zero, Complex.ofReal_inj]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (twoS : ℝ) / 2 - (i : ℝ))]
    have href : ∑ x ∈ Finset.range (twoS + 1), ((twoS : ℝ) / 2 - (x : ℝ)) =
        ∑ x ∈ Finset.range (twoS + 1), -((twoS : ℝ) / 2 - (x : ℝ)) := by
      conv_lhs => rw [← Finset.sum_range_reflect (fun x : ℕ ↦ (twoS : ℝ) / 2 - (x : ℝ))
        (twoS + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [show twoS + 1 - 1 - x = twoS - x by omega,
        Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))]; ring
    rw [Finset.sum_neg_distrib] at href; linarith

/-- The vector spin operator $a \cdot S = \sum_{k=0}^2 a_k S^{(k)}$ for $a \in \mathbb{R}^3$. -/
noncomputable def vecSpinOp (twoS : ℕ) (a : Fin 3 → ℝ) :
    Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ := ∑ k : Fin 3, (a k : ℂ) • spinOp twoS k

/-- Definitional equation for `vecSpinOp`. -/
theorem vecSpinOp_def (twoS : ℕ) (a : Fin 3 → ℝ) :
    vecSpinOp twoS a = ∑ k : Fin 3, (a k : ℂ) • spinOp twoS k := rfl

/-- `vecSpinOp` vanishes on the zero vector. -/
@[simp] theorem vecSpinOp_zero (twoS : ℕ) : vecSpinOp twoS 0 = 0 := by simp [vecSpinOp]

/-- `vecSpinOp` is additive in the vector argument. -/
@[simp] theorem vecSpinOp_add (twoS : ℕ) (a b : Fin 3 → ℝ) :
    vecSpinOp twoS (a + b) = vecSpinOp twoS a + vecSpinOp twoS b := by
  simp [vecSpinOp, add_smul, Finset.sum_add_distrib]

/-- `vecSpinOp` preserves subtraction in the vector argument. -/
@[simp] theorem vecSpinOp_sub (twoS : ℕ) (a b : Fin 3 → ℝ) :
    vecSpinOp twoS (a - b) = vecSpinOp twoS a - vecSpinOp twoS b := by
  simp [vecSpinOp, sub_smul, Finset.sum_sub_distrib]

/-- `vecSpinOp` preserves negation in the vector argument. -/
@[simp] theorem vecSpinOp_neg (twoS : ℕ) (a : Fin 3 → ℝ) :
    vecSpinOp twoS (-a) = -vecSpinOp twoS a := by
  simp [vecSpinOp, Finset.sum_neg_distrib]

/-- `vecSpinOp` is $\mathbb{R}$-homogeneous in the vector argument. -/
@[simp] theorem vecSpinOp_smul (twoS : ℕ) (c : ℝ) (a : Fin 3 → ℝ) :
    vecSpinOp twoS (c • a) = (c : ℂ) • vecSpinOp twoS a := by
  simp only [vecSpinOp, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul,
    ← Finset.smul_sum]

/-- Evaluating `vecSpinOp` on a standard basis vector gives a scalar multiple of `spinOp`. -/
@[simp] theorem vecSpinOp_single (twoS : ℕ) (k : Fin 3) (c : ℝ) :
    vecSpinOp twoS (Pi.single k c) = (c : ℂ) • spinOp twoS k := by
  rw [vecSpinOp, Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

private lemma vecSpinOp_sum {ι : Type*} (s : Finset ι) (twoS : ℕ) (f : ι → Fin 3 → ℝ) :
    vecSpinOp twoS (∑ i ∈ s, f i) = ∑ i ∈ s, vecSpinOp twoS (f i) := by
  rw [vecSpinOp]; simp_rw [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]; rfl

/-- Every vector spin operator $a \cdot S$ is Hermitian. -/
theorem isHermitian_vecSpinOp (twoS : ℕ) (a : Fin 3 → ℝ) : (vecSpinOp twoS a).IsHermitian := by
  rw [Matrix.IsHermitian, vecSpinOp, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_smul, (isHermitian_spinOp twoS k).eq]; simp

/-- Every vector spin operator $a \cdot S$ has trace zero. -/
theorem trace_vecSpinOp (twoS : ℕ) (a : Fin 3 → ℝ) : (vecSpinOp twoS a).trace = 0 := by
  simp [vecSpinOp, Matrix.trace_sum, Matrix.trace_smul, trace_spinOp]

/-- For spin-$1/2$ (`twoS = 1`), `vecSpinOp 1 a` equals $\frac{1}{2}$ times `TauCeti.pauli a`. -/
theorem vecSpinOp_one_eq_half_pauli (a : Fin 3 → ℝ) :
    vecSpinOp 1 a = (1 / 2 : ℂ) • TauCeti.pauli a := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [vecSpinOp, Fin.sum_univ_three, TauCeti.pauli_apply, spinVal] <;> ring

private lemma spinPlus_mul_spinMinus (twoS : ℕ) : spinPlus twoS * spinMinus twoS =
    Matrix.diagonal (fun i : Fin (twoS + 1) ↦ (((i : ℝ) + 1) * ((twoS : ℝ) - (i : ℝ)) : ℂ)) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hi : (i : ℕ) < twoS
    · let k₀ : Fin (twoS + 1) := ⟨(i : ℕ) + 1, Nat.succ_lt_succ hi⟩
      rw [Finset.sum_eq_single k₀]
      · simp only [spinPlus_apply, spinMinus_apply, show (i : ℕ) + 1 = (k₀ : ℕ) from rfl,
          ↓reduceIte]
        have hk_cast : ((k₀ : ℕ) : ℝ) = (i : ℝ) + 1 := by
          change (((i : ℕ) + 1 : ℕ) : ℝ) = (i : ℝ) + 1; push_cast; rfl
        have hnonneg := spinWeight_nonneg twoS k₀
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul hnonneg, Real.sqrt_mul_self hnonneg, hk_cast]
        push_cast; ring
      · intro k _ hk
        rw [spinPlus_apply, ite_eq_right fun h : (i : ℕ) + 1 = (k : ℕ) ↦ hk (Fin.ext h.symm),
          zero_mul]
      · simp
    · have hieq : (i : ℕ) = twoS := by omega
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [spinPlus_apply, ite_eq_right fun h : (i : ℕ) + 1 = k.1 ↦ by omega, zero_mul], hieq]
      simp
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (i : ℕ) + 1 = (k : ℕ)
    · rw [spinMinus_apply,
        ite_eq_right fun h : (j : ℕ) + 1 = (k : ℕ) ↦ hij (Fin.ext (by omega)), mul_zero]
    · rw [spinPlus_apply, ite_eq_right hik, zero_mul]

private lemma spinMinus_mul_spinPlus (twoS : ℕ) : spinMinus twoS * spinPlus twoS =
    Matrix.diagonal (fun i : Fin (twoS + 1) ↦ ((i : ℝ) * ((twoS : ℝ) + 1 - (i : ℝ)) : ℂ)) := by
  ext i j; rw [Matrix.mul_apply, Matrix.diagonal_apply]; by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]
    by_cases hi : 0 < (i : ℕ)
    · let k₀ : Fin (twoS + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hk₀ : (k₀ : ℕ) = (i : ℕ) - 1 := rfl
      rw [Finset.sum_eq_single k₀]
      · simp only [spinMinus_apply, spinPlus_apply,
          show (k₀ : ℕ) + 1 = (i : ℕ) from Nat.sub_add_cancel hi, ↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (spinWeight_nonneg twoS i),
          Real.sqrt_mul_self (spinWeight_nonneg twoS i)]; push_cast; ring_nf
      · intro k _ hk
        rw [spinMinus_apply,
          ite_eq_right fun h : (k : ℕ) + 1 = (i : ℕ) ↦ hk (Fin.ext (by omega)), zero_mul]
      · simp
    · have hi0 : (i : ℕ) = 0 := by omega
      rw [Finset.sum_eq_zero fun k _ ↦ by
        rw [spinMinus_apply, ite_eq_right fun h : k.1 + 1 = (i : ℕ) ↦ by omega, zero_mul], hi0]
      simp
  · rw [ite_eq_right hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) + 1 = (i : ℕ)
    · rw [spinPlus_apply,
        ite_eq_right fun h : (k : ℕ) + 1 = (j : ℕ) ↦ hij (Fin.ext (by omega)), mul_zero]
    · rw [spinMinus_apply, ite_eq_right hki, zero_mul]

/-- Ladder commutator identity: $[S^+, S^-] = 2 S^{(3)}$. -/
theorem spinPlus_mul_spinMinus_sub (twoS : ℕ) :
    spinPlus twoS * spinMinus twoS - spinMinus twoS * spinPlus twoS = (2 : ℂ) • spinOp twoS 2 := by
  rw [spinPlus_mul_spinMinus, spinMinus_mul_spinPlus, spinOp_two]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, spinVal]
  split_ifs
  · push_cast; ring
  · ring

private lemma comm_spinOp_two_spinPlus (twoS : ℕ) :
    spinOp twoS 2 * spinPlus twoS - spinPlus twoS * spinOp twoS 2 = spinPlus twoS := by
  ext i j; simp only [spinOp_two, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    spinPlus_apply, spinVal]; split_ifs with h
  · rw [show (j : ℝ) = (i : ℝ) + 1 by exact_mod_cast h.symm]; push_cast; ring
  · ring

private lemma comm_spinOp_two_spinMinus (twoS : ℕ) :
    spinOp twoS 2 * spinMinus twoS - spinMinus twoS * spinOp twoS 2 = -spinMinus twoS := by
  ext i j; simp only [spinOp_two, Matrix.sub_apply, Matrix.neg_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, spinMinus_apply, spinVal]; split_ifs with h
  · rw [show (i : ℝ) = (j : ℝ) + 1 by exact_mod_cast h.symm]; push_cast; ring
  · ring

/-- Cyclic commutation relation $[S^{(1)}, S^{(2)}] = i S^{(3)}$. -/
theorem comm_spinOp_zero_one (twoS : ℕ) :
    spinOp twoS 0 * spinOp twoS 1 - spinOp twoS 1 * spinOp twoS 0 = Complex.I • spinOp twoS 2 := by
  have hsub : spinOp twoS 0 * spinOp twoS 1 - spinOp twoS 1 * spinOp twoS 0 =
      (Complex.I / 2 : ℂ) •
        (spinPlus twoS * spinMinus twoS - spinMinus twoS * spinPlus twoS) := by
    rw [spinOp_zero, spinOp_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul,
      show (1 / 2 : ℂ) * (-Complex.I / 2) = -(Complex.I / 4 : ℂ) by ring,
      show (-Complex.I / 2 : ℂ) * (1 / 2) = -(Complex.I / 4 : ℂ) by ring,
      ← smul_sub, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.mul_add]
    rw [show ∀ a b c d : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ,
        (a - b + (c - d)) - (a + b - (c + d)) = (-2 : ℂ) • (b - c) from fun a b c d ↦ by
      rw [show (-2 : ℂ) • (b - c) = -((2 : ℂ) • (b - c)) from neg_smul 2 (b - c), two_smul]; abel,
      smul_smul]; congr 1; ring
  rw [hsub, spinPlus_mul_spinMinus_sub, smul_smul]; congr 1; ring

/-- Cyclic commutation relation $[S^{(3)}, S^{(1)}] = i S^{(2)}$. -/
theorem comm_spinOp_two_zero (twoS : ℕ) :
    spinOp twoS 2 * spinOp twoS 0 - spinOp twoS 0 * spinOp twoS 2 = Complex.I • spinOp twoS 1 := by
  have h1 : spinOp twoS 2 * spinOp twoS 0 - spinOp twoS 0 * spinOp twoS 2 = (1 / 2 : ℂ) •
        ((spinOp twoS 2 * spinPlus twoS - spinPlus twoS * spinOp twoS 2) +
         (spinOp twoS 2 * spinMinus twoS - spinMinus twoS * spinOp twoS 2)) := by
    rw [spinOp_zero, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_add, Matrix.add_mul]
    congr 1; abel
  rw [h1, comm_spinOp_two_spinPlus, comm_spinOp_two_spinMinus, I_smul_spinOp_two_eq, sub_eq_add_neg]

/-- Cyclic commutation relation $[S^{(2)}, S^{(3)}] = i S^{(1)}$. -/
theorem comm_spinOp_one_two (twoS : ℕ) :
    spinOp twoS 1 * spinOp twoS 2 - spinOp twoS 2 * spinOp twoS 1 = Complex.I • spinOp twoS 0 := by
  have h1 : spinOp twoS 1 * spinOp twoS 2 - spinOp twoS 2 * spinOp twoS 1 = (Complex.I / 2 : ℂ) •
        ((spinOp twoS 2 * spinPlus twoS - spinPlus twoS * spinOp twoS 2) -
         (spinOp twoS 2 * spinMinus twoS - spinMinus twoS * spinOp twoS 2)) := by
    rw [spinOp_one, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
      show (-Complex.I / 2 : ℂ) = -(Complex.I / 2) by ring, neg_smul, ← smul_neg]
    congr 1; noncomm_ring
  rw [h1, comm_spinOp_two_spinPlus, comm_spinOp_two_spinMinus, sub_neg_eq_add, spinOp_zero,
    smul_smul]; congr 1; ring

private lemma comm_spinOp_basis (twoS : ℕ) (j k : Fin 3) :
    spinOp twoS j * spinOp twoS k - spinOp twoS k * spinOp twoS j =
      Complex.I • vecSpinOp twoS (Pi.single j 1 ⨯₃ Pi.single k 1) := by
  have h01 := comm_spinOp_zero_one twoS; have h12 := comm_spinOp_one_two twoS
  have h20 := comm_spinOp_two_zero twoS
  rcases fin_three_eq j with rfl | rfl | rfl <;> rcases fin_three_eq k with rfl | rfl | rfl
  · simp
  · simpa [cross_apply, vecSpinOp, Fin.sum_univ_three] using h01
  · have h02 : spinOp twoS 0 * spinOp twoS 2 - spinOp twoS 2 * spinOp twoS 0 =
        -(Complex.I • spinOp twoS 1) := by rw [← h20, neg_sub]
    simpa [cross_apply, vecSpinOp, Fin.sum_univ_three] using h02
  · rw [show spinOp twoS 1 * spinOp twoS 0 - spinOp twoS 0 * spinOp twoS 1 =
        -(Complex.I • spinOp twoS 2) by rw [← h01, neg_sub]]
    ext i m; by_cases him : i = m
    · simp [cross_apply, vecSpinOp, Fin.sum_univ_three, him]; ring
    · simp [cross_apply, vecSpinOp, Fin.sum_univ_three, him]
  · simp
  · simpa [cross_apply, vecSpinOp, Fin.sum_univ_three] using h12
  · simpa [cross_apply, vecSpinOp, Fin.sum_univ_three] using h20
  · have h21 : spinOp twoS 2 * spinOp twoS 1 - spinOp twoS 1 * spinOp twoS 2 =
        -(Complex.I • spinOp twoS 0) := by rw [← h12, neg_sub]
    simpa [cross_apply, vecSpinOp, Fin.sum_univ_three, add_comm] using h21
  · simp

/-- General vector spin commutation relation:
$[a \cdot S, b \cdot S] = i (a \times b) \cdot S$ for all $a, b \in \mathbb{R}^3$. -/
theorem comm_vecSpinOp (twoS : ℕ) (a b : Fin 3 → ℝ) :
    vecSpinOp twoS a * vecSpinOp twoS b - vecSpinOp twoS b * vecSpinOp twoS a =
      Complex.I • vecSpinOp twoS (a ⨯₃ b) := by
  have hmul : ∀ u v : Fin 3 → ℝ, vecSpinOp twoS u * vecSpinOp twoS v =
      ∑ j : Fin 3, ∑ k : Fin 3, ((u j * v k : ℝ) : ℂ) • (spinOp twoS j * spinOp twoS k) := by
    intro u v
    simp only [vecSpinOp, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (v k : ℂ) (u j : ℂ)]
  rw [hmul a b, hmul b a]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∑ j : Fin 3,
      ((∑ k : Fin 3, ((a j * b k : ℝ) : ℂ) • (spinOp twoS j * spinOp twoS k)) -
       (∑ k : Fin 3, ((b k * a j : ℝ) : ℂ) • (spinOp twoS k * spinOp twoS j))) =
      Complex.I • vecSpinOp twoS (∑ j : Fin 3, ∑ k : Fin 3,
        (a j * b k) • (Pi.single j 1 ⨯₃ Pi.single k 1)) := by
    simp_rw [vecSpinOp_sum, Finset.smul_sum, vecSpinOp_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (b k) (a j), ← smul_sub, comm_spinOp_basis, smul_comm]
  rw [hinner]; congr 2; ext i; fin_cases i <;> simp [cross_apply, Fin.sum_univ_three] <;> ring

/-- The spin-$S$ Casimir identity $\sum_{k=0}^2 (S^{(k)})^2 = S(S + 1) I$. -/
theorem spinOp_casimir (twoS : ℕ) :
    ∑ k : Fin 3, spinOp twoS k ^ 2 = ((spinVal twoS * (spinVal twoS + 1) : ℝ) : ℂ) • 1 := by
  have h01 : spinOp twoS 0 ^ 2 + spinOp twoS 1 ^ 2 =
      (1 / 2 : ℂ) • (spinPlus twoS * spinMinus twoS + spinMinus twoS * spinPlus twoS) := by
    rw [sq, sq, spinOp_zero, spinOp_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, smul_smul, show (1 / 2 : ℂ) * (1 / 2) = (1 / 4 : ℂ) by ring,
      show (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = -(1 / 4 : ℂ) by
        rw [show (-Complex.I / 2 : ℂ) * (-Complex.I / 2) = (Complex.I * Complex.I) / 4 by ring,
          Complex.I_mul_I]; ring,
      neg_smul, ← sub_eq_add_neg, ← smul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    rw [show ∀ a b c d : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ,
        (a + b + (c + d)) - (a - b - (c - d)) = (2 : ℂ) • (b + c) from fun a b c d ↦ by
      rw [two_smul]; abel, smul_smul]; congr 1; ring
  rw [Fin.sum_univ_three, h01, spinPlus_mul_spinMinus, spinMinus_mul_spinPlus, sq, spinOp_two]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, spinVal]; split_ifs
  · push_cast; ring
  · ring

/-! ### Rodrigues spin rotations and unitary conjugation -/

private lemma dotProduct_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (a i)

private lemma dotProduct_self_eq_zero (a : Fin 3 → ℝ) : a ⬝ᵥ a = 0 ↔ a = 0 := by
  rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (a i))]
  simp [funext_iff]

/-- The Euclidean norm $\sqrt{a \cdot a}$ on $\mathbb{R}^3$. -/
noncomputable def euclidNorm (a : Fin 3 → ℝ) : ℝ := Real.sqrt (a ⬝ᵥ a)

/-- The Euclidean norm of `0` is `0`. -/
@[simp] theorem euclidNorm_zero : euclidNorm 0 = 0 := by simp [euclidNorm]

/-- The Euclidean norm is nonnegative. -/
theorem euclidNorm_nonneg (a : Fin 3 → ℝ) : 0 ≤ euclidNorm a := Real.sqrt_nonneg _

/-- The square of the Euclidean norm is the self dot product. -/
@[simp] theorem euclidNorm_sq (a : Fin 3 → ℝ) : euclidNorm a ^ 2 = a ⬝ᵥ a :=
  Real.sq_sqrt (dotProduct_self_nonneg a)

/-- Scaling property of the Euclidean norm: `euclidNorm (s • a) = |s| * euclidNorm a`. -/
theorem euclidNorm_smul (s : ℝ) (a : Fin 3 → ℝ) : euclidNorm (s • a) = |s| * euclidNorm a := by
  rw [euclidNorm, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, euclidNorm]

/-- The Euclidean norm vanishes if and only if the vector is `0`. -/
@[simp] theorem euclidNorm_eq_zero_iff (a : Fin 3 → ℝ) : euclidNorm a = 0 ↔ a = 0 := by
  rw [euclidNorm, Real.sqrt_eq_zero (dotProduct_self_nonneg a), dotProduct_self_eq_zero]

/-- Rodrigues' rotation formula rotating `b` around axis `a` by angle `euclidNorm a`:
$\cos\|a\|\,b + \mathrm{sinc}\|a\|\,(a \times b) + \frac{1 - \cos\|a\|}{\|a\|^2}(a \cdot b)\,a$. -/
noncomputable def rodriguesRotate (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.cos (euclidNorm a) • b + Real.sinc (euclidNorm a) • (a ⨯₃ b) +
    ((1 - Real.cos (euclidNorm a)) / euclidNorm a ^ 2) • ((a ⬝ᵥ b) • a)

/-- Definitional equation for `rodriguesRotate`. -/
theorem rodriguesRotate_def (a b : Fin 3 → ℝ) : rodriguesRotate a b =
    Real.cos (euclidNorm a) • b + Real.sinc (euclidNorm a) • (a ⨯₃ b) +
      ((1 - Real.cos (euclidNorm a)) / euclidNorm a ^ 2) • ((a ⬝ᵥ b) • a) := rfl

/-- Rotating by the zero vector is the identity. -/
@[simp] theorem rodriguesRotate_zero_left (b : Fin 3 → ℝ) : rodriguesRotate 0 b = b := by
  simp [rodriguesRotate]

/-- Rotating the zero vector gives `0`. -/
@[simp] theorem rodriguesRotate_zero_right (a : Fin 3 → ℝ) : rodriguesRotate a 0 = 0 := by
  simp [rodriguesRotate]

private lemma rodriguesRotate_smul_eq (a b : Fin 3 → ℝ) (ha : a ≠ 0) (s : ℝ) :
    rodriguesRotate (s • a) b =
      Real.cos (s * euclidNorm a) • b + (Real.sin (s * euclidNorm a) / euclidNorm a) • (a ⨯₃ b) +
        ((1 - Real.cos (s * euclidNorm a)) / euclidNorm a ^ 2) • ((a ⬝ᵥ b) • a) := by
  set θ := euclidNorm a; have hθ0 : 0 ≤ θ := euclidNorm_nonneg a
  have hθ : θ ≠ 0 := mt (euclidNorm_eq_zero_iff a).mp ha
  have hcos : Real.cos (|s| * θ) = Real.cos (s * θ) := by
    conv_lhs => rw [← abs_of_nonneg hθ0, ← abs_mul, Real.cos_abs]
  rw [rodriguesRotate, euclidNorm_smul s a, hcos]
  have hcross : (s • a) ⨯₃ b = s • (a ⨯₃ b) := by ext i; fin_cases i <;> simp [cross_apply]
  have hsinc : Real.sinc (|s| * θ) • ((s • a) ⨯₃ b) = (Real.sin (s * θ) / θ) • (a ⨯₃ b) := by
    rw [hcross, smul_smul]; congr 1
    by_cases hs : s = 0
    · simp [hs]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero (abs_ne_zero.mpr hs) hθ)]
      rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
      · rw [abs_of_neg hs_neg, neg_mul, Real.sin_neg]; field_simp [hs, hθ]
      · rw [abs_of_pos hs_pos]; field_simp [hs, hθ]
  have hproj : ((1 - Real.cos (s * θ)) / (|s| * θ) ^ 2) • (((s • a) ⬝ᵥ b) • (s • a)) =
      ((1 - Real.cos (s * θ)) / θ ^ 2) • ((a ⬝ᵥ b) • a) := by
    ext i; simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]
    by_cases hs : s = 0
    · simp [hs]
    · rw [mul_pow, sq_abs]; field_simp [hs, hθ]
  rw [hsinc, hproj]

/-- Derivative of the one-parameter Rodrigues family $s \mapsto \mathrm{rodriguesRotate}(s a, b)$:
$\frac{d}{ds} \mathrm{rodriguesRotate}(s a, b) = a \times \mathrm{rodriguesRotate}(s a, b)$. -/
theorem hasDerivAt_rodriguesRotate (a b : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ rodriguesRotate (t • a) b) (a ⨯₃ rodriguesRotate (s • a) b) s := by
  by_cases ha : a = 0
  · subst ha; simpa using hasDerivAt_const s b
  · set θ := euclidNorm a; have hθ : θ ≠ 0 := mt (euclidNorm_eq_zero_iff a).mp ha
    rw [show (fun t : ℝ ↦ rodriguesRotate (t • a) b) = fun t : ℝ ↦
        Real.cos (t * θ) • b + (Real.sin (t * θ) / θ) • (a ⨯₃ b) +
          ((1 - Real.cos (t * θ)) / θ ^ 2) • ((a ⬝ᵥ b) • a) from
      funext (rodriguesRotate_smul_eq a b ha)]
    have hlin : HasDerivAt (fun t : ℝ ↦ t * θ) θ s := by simpa using (hasDerivAt_id s).mul_const θ
    have hcos := hlin.cos
    convert ((hcos.smul_const b).add (hlin.sin.div_const θ |>.smul_const (a ⨯₃ b))).add
      (((hasDerivAt_const s (1 : ℝ)).sub hcos).div_const (θ ^ 2) |>.smul_const
        ((a ⬝ᵥ b) • a)) using 1
    rw [rodriguesRotate_smul_eq a b ha s]
    simp only [map_add, map_smul, cross_self, smul_zero, add_zero]
    have hcc : a ⨯₃ (a ⨯₃ b) = (a ⬝ᵥ b) • a - (euclidNorm a ^ 2) • b := by
      rw [euclidNorm_sq]; ext i
      rcases fin_three_eq i with rfl | rfl | rfl <;>
        simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    rw [hcc]; ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [show euclidNorm a ≠ 0 from hθ]; ring

/-- Unitary conjugation of `vecSpinOp twoS b` by `exp (-i • vecSpinOp twoS a)` implements
`rodriguesRotate a b`: $\exp(-i \, a \cdot S) (b \cdot S) \exp(i \, a \cdot S) =
\mathrm{rodriguesRotate}(a, b) \cdot S$. -/
theorem exp_neg_I_smul_vecSpinOp_mul_exp (twoS : ℕ) (a b : Fin 3 → ℝ) :
    NormedSpace.exp (-(Complex.I • vecSpinOp twoS a)) * vecSpinOp twoS b *
      NormedSpace.exp (Complex.I • vecSpinOp twoS a) = vecSpinOp twoS (rodriguesRotate a b) := by
  open scoped Matrix.Norms.L2Operator in
  let instR : NormedAlgebra ℝ (Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  let instQ : NormedAlgebra ℚ (Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  let A : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ := Complex.I • vecSpinOp twoS a
  let L₀ : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
    { toFun := vecSpinOp twoS, map_add' := vecSpinOp_add twoS, map_smul' := fun c x ↦ by simp }
  let L : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ :=
    { toLinearMap := L₀, cont := LinearMap.continuous_of_finiteDimensional L₀ }
  let F : ℝ → Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ := fun s ↦
    NormedSpace.exp (s • A) * L (rodriguesRotate (s • a) b) * NormedSpace.exp (s • (-A))
  have hF : ∀ s : ℝ, HasDerivAt F 0 s := fun s ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ L (rodriguesRotate (t • a) b))
        (vecSpinOp twoS (a ⨯₃ rodriguesRotate (s • a) b)) s :=
      L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rodriguesRotate a b s)
    have hcomm : vecSpinOp twoS (a ⨯₃ rodriguesRotate (s • a) b) =
        L (rodriguesRotate (s • a) b) * A - A * L (rodriguesRotate (s • a) b) := by
      have hc := congrArg (fun M ↦ Complex.I • M)
        (comm_vecSpinOp twoS a (rodriguesRotate (s • a) b))
      simp only [smul_smul, Complex.I_mul_I, neg_one_smul, smul_sub] at hc
      dsimp only [L, L₀, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
      rw [← (Matrix.smul_mul _ _ _ : A * vecSpinOp twoS (rodriguesRotate (s • a) b) = _),
        ← (Matrix.mul_smul _ _ _ : vecSpinOp twoS (rodriguesRotate (s • a) b) * A = _)] at hc
      exact (neg_eq_iff_eq_neg.mp hc.symm).trans (neg_sub _ _)
    rw [hcomm] at h2; exact (((hasDerivAt_exp_smul_const A s).fun_mul h2).fun_mul
      (hasDerivAt_exp_smul_const' (-A) s)).congr_deriv (by noncomm_ring)
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hF s).differentiableAt) (fun s ↦ (hF s).deriv) 1 0
  simp only [F, L, L₀, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, one_smul,
    zero_smul, NormedSpace.exp_zero, rodriguesRotate_zero_left, Matrix.one_mul,
    Matrix.mul_one] at hconst
  have hexp_inv : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (-A) * vecSpinOp twoS b * NormedSpace.exp A
      = NormedSpace.exp (-A) * (NormedSpace.exp A * vecSpinOp twoS (rodriguesRotate a b) *
          NormedSpace.exp (-A)) * NormedSpace.exp A := by rw [hconst]
    _ = (NormedSpace.exp (-A) * NormedSpace.exp A) * vecSpinOp twoS (rodriguesRotate a b) *
          (NormedSpace.exp (-A) * NormedSpace.exp A) := by simp only [Matrix.mul_assoc]
    _ = vecSpinOp twoS (rodriguesRotate a b) := by rw [hexp_inv, Matrix.one_mul, Matrix.mul_one]

/-- The unitary operator $\exp(-i \, a \cdot S) \in \mathrm{U}(2S + 1)$ for `rodriguesRotate a`. -/
noncomputable def spinRotation (twoS : ℕ) (a : Fin 3 → ℝ) :
    Matrix.unitaryGroup (Fin (twoS + 1)) ℂ :=
  ⟨NormedSpace.exp (-(Complex.I • vecSpinOp twoS a)), by
    open scoped Matrix.Norms.L2Operator in
    let instR : NormedAlgebra ℝ (Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) :=
      Matrix.l2OpNormedAlgebraReal
    let instQ : NormedAlgebra ℚ (Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) :=
      NormedAlgebra.restrictScalars ℚ ℝ _
    refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_smul, (isHermitian_vecSpinOp twoS a).eq]; simp⟩

/-- The underlying matrix of `spinRotation twoS a` is $\exp(-i \, a \cdot S)$. -/
@[simp] theorem coe_spinRotation (twoS : ℕ) (a : Fin 3 → ℝ) :
    (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) =
      NormedSpace.exp (-(Complex.I • vecSpinOp twoS a)) := rfl

/-- The adjoint matrix of `spinRotation twoS a` is $\exp(i \, a \cdot S)$. -/
theorem star_coe_spinRotation (twoS : ℕ) (a : Fin 3 → ℝ) :
    star (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) =
      NormedSpace.exp (Complex.I • vecSpinOp twoS a) := by
  rw [coe_spinRotation, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, (isHermitian_vecSpinOp twoS a).eq]; simp

/-- Conjugating `vecSpinOp twoS b` by `spinRotation twoS a` gives
`vecSpinOp twoS (rodriguesRotate a b)`. -/
theorem spinRotation_conj_vecSpinOp (twoS : ℕ) (a b : Fin 3 → ℝ) :
    (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) * vecSpinOp twoS b *
      star (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) =
        vecSpinOp twoS (rodriguesRotate a b) := by
  rw [star_coe_spinRotation, coe_spinRotation]; exact exp_neg_I_smul_vecSpinOp_mul_exp twoS a b

/-- For spin-$1/2$, `TauCeti.pauliRotation (spinRotation 1 a)` acts by `rodriguesRotate a`. -/
theorem pauliRotation_spinRotation_mulVec (a b : Fin 3 → ℝ) :
    TauCeti.pauliRotation (spinRotation 1 a) *ᵥ b = rodriguesRotate a b := by
  refine TauCeti.pauli_injective ?_; rw [TauCeti.pauli_pauliRotation_mulVec]
  have h1 : TauCeti.pauli b = (2 : ℂ) • vecSpinOp 1 b := by
    rw [vecSpinOp_one_eq_half_pauli, smul_smul]; norm_num
  have h2 : TauCeti.pauli (rodriguesRotate a b) = (2 : ℂ) • vecSpinOp 1 (rodriguesRotate a b) := by
    rw [vecSpinOp_one_eq_half_pauli, smul_smul]; norm_num
  rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, spinRotation_conj_vecSpinOp]

private lemma spinRotation_conj_single (twoS : ℕ) (a : Fin 3 → ℝ) (k : Fin 3) :
    (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) * spinOp twoS k *
      star (spinRotation twoS a : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) =
        vecSpinOp twoS (rodriguesRotate a (Pi.single k 1)) := by
  rw [show spinOp twoS k = vecSpinOp twoS (Pi.single k 1) by simp, spinRotation_conj_vecSpinOp]

private lemma euclidNorm_single (j : Fin 3) (s : ℝ) : euclidNorm (Pi.single j s) = |s| := by
  rw [euclidNorm, dotProduct, Fin.sum_univ_three]
  rcases fin_three_eq j with rfl | rfl | rfl <;> simp [← sq, Real.sqrt_sq_eq_abs]

private lemma dotProduct_single_single (j k : Fin 3) (s : ℝ) :
    Pi.single j s ⬝ᵥ Pi.single k (1 : ℝ) = if j = k then s else 0 := by
  rw [dotProduct, Fin.sum_univ_three]
  rcases fin_three_eq j with rfl | rfl | rfl <;> rcases fin_three_eq k with rfl | rfl | rfl <;> simp

private lemma rodriguesRotate_single_self (j : Fin 3) {s : ℝ} (hs : s ≠ 0) :
    rodriguesRotate (Pi.single j s) (Pi.single j 1) = Pi.single j 1 := by
  rw [rodriguesRotate, euclidNorm_single, dotProduct_single_single, ite_eq_left rfl, Real.cos_abs]
  have hcross : Pi.single j s ⨯₃ Pi.single j (1 : ℝ) = 0 := by
    rcases fin_three_eq j with rfl | rfl | rfl <;> ext i <;>
      rcases fin_three_eq i with rfl | rfl | rfl <;> simp [cross_apply]
  have hs2 : s • Pi.single j s = (s * s) • Pi.single j (1 : ℝ) := by
    ext i; simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]; split_ifs <;> ring
  rw [hcross, smul_zero, add_zero, hs2, smul_smul, sq_abs,
    show (1 - Real.cos s) / s ^ 2 * (s * s) = 1 - Real.cos s by
      rw [← sq]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hs), ← add_smul, add_sub_cancel, one_smul]

private lemma rodriguesRotate_single_ne {j k : Fin 3} (hjk : j ≠ k) (s : ℝ) :
    rodriguesRotate (Pi.single j s) (Pi.single k 1) =
      Real.cos s • Pi.single k 1 + Real.sinc |s| • (Pi.single j s ⨯₃ Pi.single k 1) := by
  rw [rodriguesRotate, euclidNorm_single, dotProduct_single_single, ite_eq_right hjk, zero_smul,
    smul_zero, add_zero, Real.cos_abs]

private lemma rodriguesRotate_pi_single (j k : Fin 3) :
    rodriguesRotate (Pi.single j Real.pi) (Pi.single k 1) =
      (if j = k then (1 : ℝ) else -1) • Pi.single k 1 := by
  by_cases hjk : j = k
  · subst hjk; simp [rodriguesRotate_single_self j Real.pi_ne_zero]
  · rw [rodriguesRotate_single_ne hjk Real.pi, show Real.sinc |Real.pi| = 0 by
      rw [abs_of_pos Real.pi_pos, Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div],
      zero_smul, add_zero, Real.cos_pi, ite_eq_right hjk]

/-- Every proper sign flip $\sigma \in \{\pm 1\}^3$ ($\sigma_0 \sigma_1 \sigma_2 = 1$) lifts to
$\mathrm{U}(2S + 1)$. -/
theorem exists_unitary_spinFlip (twoS : ℕ) (σ : Fin 3 → ℝ)
    (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (hprod : σ 0 * σ 1 * σ 2 = 1) :
    ∃ W : Matrix.unitaryGroup (Fin (twoS + 1)) ℂ,
      ∀ k : Fin 3, (W : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) * spinOp twoS k *
        star (W : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) = (σ k : ℂ) • spinOp twoS k := by
  rcases hσ 0 with h0 | h0 <;> rcases hσ 1 with h1 | h1 <;> rcases hσ 2 with h2 | h2
  · exact ⟨1, fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp [h0, h1, h2]⟩
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · refine ⟨spinRotation twoS (Pi.single 0 Real.pi), fun k ↦ ?_⟩
    rw [spinRotation_conj_single, rodriguesRotate_pi_single, vecSpinOp_smul, vecSpinOp_single]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod
  · refine ⟨spinRotation twoS (Pi.single 1 Real.pi), fun k ↦ ?_⟩
    rw [spinRotation_conj_single, rodriguesRotate_pi_single, vecSpinOp_smul, vecSpinOp_single]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · refine ⟨spinRotation twoS (Pi.single 2 Real.pi), fun k ↦ ?_⟩
    rw [spinRotation_conj_single, rodriguesRotate_pi_single, vecSpinOp_smul, vecSpinOp_single]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod

private lemma rodriguesRotate_axis_halfPi {j k : Fin 3} (hjk : j ≠ k) (s : ℝ)
    (hs : s = Real.pi / 2 ∨ s = -(Real.pi / 2)) : rodriguesRotate (Pi.single j s) (Pi.single k 1) =
      (2 / Real.pi) • (Pi.single j s ⨯₃ Pi.single k 1) := by
  have hcos : Real.cos s = 0 := by rcases hs with rfl | rfl <;> simp
  have hsinc : Real.sinc |s| = 2 / Real.pi := by
    rcases hs with rfl | rfl
    · rw [abs_of_pos (by positivity), Real.sinc_of_ne_zero (by positivity),
        Real.sin_pi_div_two]; ring
    · rw [abs_neg, abs_of_pos (by positivity), Real.sinc_of_ne_zero (by positivity),
        Real.sin_pi_div_two]; ring
  rw [rodriguesRotate_single_ne hjk s, hcos, zero_smul, zero_add, hsinc]

private lemma rodriguesRotate_halfPi_basis (j k : Fin 3) (s : ℝ)
    (hs : s = Real.pi / 2 ∨ s = -(Real.pi / 2)) :
    rodriguesRotate (Pi.single j s) (Pi.single k 1) =
      if j = k then Pi.single k 1 else (2 / Real.pi) • (Pi.single j s ⨯₃ Pi.single k 1) := by
  by_cases hjk : j = k
  · subst hjk; rw [ite_eq_left rfl, rodriguesRotate_single_self j
      (by rcases hs with rfl | rfl <;> norm_num [Real.pi_ne_zero])]
  · rw [ite_eq_right hjk, rodriguesRotate_axis_halfPi hjk s hs]

private lemma rodriguesRotate_halfPi_e0 (k : Fin 3) :
    rodriguesRotate (Pi.single 0 (Real.pi / 2)) (Pi.single k 1) =
      ![Pi.single 0 (1 : ℝ), Pi.single 2 1, Pi.single 1 (-1)] k := by
  rw [rodriguesRotate_halfPi_basis 0 k _ (Or.inl rfl)]
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rcases fin_three_eq k with rfl | rfl | rfl <;> ext i <;>
    rcases fin_three_eq i with rfl | rfl | rfl <;> simp [cross_apply, hpi]

private lemma rodriguesRotate_negHalfPi_e1 (k : Fin 3) :
    rodriguesRotate (Pi.single 1 (-(Real.pi / 2))) (Pi.single k 1) =
      ![Pi.single 2 (1 : ℝ), Pi.single 1 1, Pi.single 0 (-1)] k := by
  rw [rodriguesRotate_halfPi_basis 1 k _ (Or.inr rfl)]
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rcases fin_three_eq k with rfl | rfl | rfl <;> ext i <;>
    rcases fin_three_eq i with rfl | rfl | rfl <;> simp [cross_apply, hpi]

private lemma rodriguesRotate_halfPi_e2 (k : Fin 3) :
    rodriguesRotate (Pi.single 2 (Real.pi / 2)) (Pi.single k 1) =
      ![Pi.single 1 (1 : ℝ), Pi.single 0 (-1), Pi.single 2 1] k := by
  rw [rodriguesRotate_halfPi_basis 2 k _ (Or.inl rfl)]
  have hpi : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
  rcases fin_three_eq k with rfl | rfl | rfl <;> ext i <;>
    rcases fin_three_eq i with rfl | rfl | rfl <;> simp [cross_apply, hpi]

private lemma unitary_mul_conj_assoc {n : Type*} [Fintype n] [DecidableEq n]
    (U₁ U₂ : Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ((U₁ * U₂ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * M *
      star ((U₁ * U₂ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U₁ : Matrix n n ℂ) *
        ((U₂ : Matrix n n ℂ) * M * star (U₂ : Matrix n n ℂ)) * star (U₁ : Matrix n n ℂ) := by
  simp [Submonoid.coe_mul, star_mul, mul_assoc]

/-- Every permutation $\rho \in S_3$ lifts up to signs $\tau \in \{\pm 1\}^3$ ($\tau_2 = 1$) to
$\mathrm{U}(2S + 1)$. -/
theorem exists_unitary_spinPerm (twoS : ℕ) (ρ : Equiv.Perm (Fin 3)) :
    ∃ (V : Matrix.unitaryGroup (Fin (twoS + 1)) ℂ) (τ : Fin 3 → ℝ),
      (∀ k, τ k = 1 ∨ τ k = -1) ∧ τ 2 = 1 ∧
        ∀ k : Fin 3, (V : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) * spinOp twoS (ρ⁻¹ k) *
          star (V : Matrix (Fin (twoS + 1)) (Fin (twoS + 1)) ℂ) = (τ k : ℂ) • spinOp twoS k := by
  let Ux := spinRotation twoS (Pi.single 0 (Real.pi / 2))
  let Uy := spinRotation twoS (Pi.single 1 (-(Real.pi / 2)))
  let Uz := spinRotation twoS (Pi.single 2 (Real.pi / 2))
  have hUx : ∀ k : Fin 3, (Ux : Matrix _ _ ℂ) * spinOp twoS k * star (Ux : Matrix _ _ ℂ) =
      ![spinOp twoS 0, spinOp twoS 2, -spinOp twoS 1] k := fun k ↦ by
    rw [spinRotation_conj_single, rodriguesRotate_halfPi_e0]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [add_comm]
  have hUy : ∀ k : Fin 3, (Uy : Matrix _ _ ℂ) * spinOp twoS k * star (Uy : Matrix _ _ ℂ) =
      ![spinOp twoS 2, spinOp twoS 1, -spinOp twoS 0] k := fun k ↦ by
    rw [spinRotation_conj_single, rodriguesRotate_negHalfPi_e1]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [add_comm]
  have hUz : ∀ k : Fin 3, (Uz : Matrix _ _ ℂ) * spinOp twoS k * star (Uz : Matrix _ _ ℂ) =
      ![spinOp twoS 1, -spinOp twoS 0, spinOp twoS 2] k := fun k ↦ by
    rw [spinRotation_conj_single, rodriguesRotate_halfPi_e2]
    rcases fin_three_eq k with rfl | rfl | rfl <;> simp [add_comm]
  have perm_inv_eq : ∀ a b : Fin 3, ρ a = b → ρ⁻¹ b = a := fun a b h ↦ by
    rw [← h]; exact ρ.symm_apply_apply a
  rcases fin_three_eq (ρ 0) with h0 | h0 | h0 <;>
    rcases fin_three_eq (ρ 1) with h1 | h1 | h1 <;>
    rcases fin_three_eq (ρ 2) with h2 | h2 | h2
  all_goals try exact absurd (ρ.injective (h0.trans h1.symm)) (by decide)
  all_goals try exact absurd (ρ.injective (h0.trans h2.symm)) (by decide)
  all_goals try exact absurd (ρ.injective (h1.trans h2.symm)) (by decide)
  · refine ⟨1, ![1, 1, 1], fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp, rfl,
      fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · simp [perm_inv_eq 0 0 h0]
    · simp [perm_inv_eq 1 1 h1]
    · simp [perm_inv_eq 2 2 h2]
  · refine ⟨Ux, ![1, -1, 1], fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp, rfl,
      fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · rw [perm_inv_eq 0 0 h0, hUx 0]; simp
    · rw [perm_inv_eq 2 1 h2, hUx 2]; simp [add_comm]
    · rw [perm_inv_eq 1 2 h1, hUx 1]; simp
  · refine ⟨Uz, ![-1, 1, 1], fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp, rfl,
      fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · rw [perm_inv_eq 1 0 h1, hUz 1]; simp [add_comm]
    · rw [perm_inv_eq 0 1 h0, hUz 0]; simp
    · rw [perm_inv_eq 2 2 h2, hUz 2]; simp
  · refine ⟨Uz * Ux, ![1, 1, 1], fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp,
      rfl, fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · rw [perm_inv_eq 2 0 h2, unitary_mul_conj_assoc, hUx 2]
      change (Uz : Matrix _ _ ℂ) * (-spinOp twoS 1) * star (Uz : Matrix _ _ ℂ) = _
      rw [Matrix.mul_neg, Matrix.neg_mul, hUz 1]; simp
    · rw [perm_inv_eq 0 1 h0, unitary_mul_conj_assoc, hUx 0]
      change (Uz : Matrix _ _ ℂ) * spinOp twoS 0 * star (Uz : Matrix _ _ ℂ) = _; rw [hUz 0]; simp
    · rw [perm_inv_eq 1 2 h1, unitary_mul_conj_assoc, hUx 1]
      change (Uz : Matrix _ _ ℂ) * spinOp twoS 2 * star (Uz : Matrix _ _ ℂ) = _; rw [hUz 2]; simp
  · refine ⟨Ux * Uz, ![-1, -1, 1],
      fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp, rfl, fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · rw [perm_inv_eq 1 0 h1, unitary_mul_conj_assoc, hUz 1]
      change (Ux : Matrix _ _ ℂ) * (-spinOp twoS 0) * star (Ux : Matrix _ _ ℂ) = _
      rw [Matrix.mul_neg, Matrix.neg_mul, hUx 0]; simp [add_comm]
    · rw [perm_inv_eq 2 1 h2, unitary_mul_conj_assoc, hUz 2]
      change (Ux : Matrix _ _ ℂ) * spinOp twoS 2 * star (Ux : Matrix _ _ ℂ) = _
      rw [hUx 2]; simp [add_comm]
    · rw [perm_inv_eq 0 2 h0, unitary_mul_conj_assoc, hUz 0]
      change (Ux : Matrix _ _ ℂ) * spinOp twoS 1 * star (Ux : Matrix _ _ ℂ) = _; rw [hUx 1]; simp
  · refine ⟨Uy, ![-1, 1, 1], fun k ↦ by rcases fin_three_eq k with rfl | rfl | rfl <;> simp, rfl,
      fun k ↦ ?_⟩
    rcases fin_three_eq k with rfl | rfl | rfl
    · rw [perm_inv_eq 2 0 h2, hUy 2]; simp [add_comm]
    · rw [perm_inv_eq 1 1 h1, hUy 1]; simp
    · rw [perm_inv_eq 0 2 h0, hUy 0]; simp

/-! ### Multi-site spin operator embeddings -/

/-- Embeds a single-site operator `A : Matrix (Fin n) (Fin n) ℂ` at site `x : Λ` into the
multi-site configuration space `Λ → Fin n`, acting as the identity on all sites `y ≠ x`. -/
noncomputable def siteOp {Λ : Type*} (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Λ → Fin n) (Λ → Fin n) ℂ :=
  let _ := Classical.propDecidable
  Matrix.of (fun σ τ ↦ if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0)

/-- Definitional equation for `siteOp`. -/
theorem siteOp_def {Λ : Type*} (n : ℕ) (x : Λ) (A : Matrix (Fin n) (Fin n) ℂ) :
    siteOp n x A = let _ := Classical.propDecidable
      Matrix.of (fun σ τ ↦ if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0) := rfl

/-- Entry of `siteOp` when configurations agree off site `x`. -/
theorem siteOp_apply_of_agree {Λ : Type*} (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) {σ τ : Λ → Fin n} (h : ∀ y, y ≠ x → σ y = τ y) :
    siteOp n x A σ τ = A (σ x) (τ x) := by
  change (let _ := Classical.propDecidable;
    if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0) = _; split_ifs; rfl

/-- Entry of `siteOp` vanishes when configurations differ at some site `y ≠ x`. -/
theorem siteOp_apply_of_ne {Λ : Type*} (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) {σ τ : Λ → Fin n} {y : Λ} (hy : y ≠ x) (hσ : σ y ≠ τ y) :
    siteOp n x A σ τ = 0 := by
  change (let _ := Classical.propDecidable;
    if ∀ z, z ≠ x → σ z = τ z then A (σ x) (τ x) else 0) = _
  split_ifs with h
  · exact absurd (h y hy) hσ
  · rfl

/-- Entry evaluation of `siteOp` for any decidable instance on off-site agreement. -/
theorem siteOp_apply {Λ : Type*} (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) (σ τ : Λ → Fin n) [Decidable (∀ y, y ≠ x → σ y = τ y)] :
    siteOp n x A σ τ = if ∀ y, y ≠ x → σ y = τ y then A (σ x) (τ x) else 0 := by
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x A h, ite_eq_left h]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h
    rw [siteOp_apply_of_ne n x A hy hσ, ite_eq_right fun hall ↦ hσ (hall y hy)]

/-- Embedding the identity operator gives the multi-site identity. -/
@[simp] theorem siteOp_one {Λ : Type*} (n : ℕ) [DecidableEq (Λ → Fin n)] (x : Λ) :
    siteOp n x (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext σ τ; by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x 1 h]
    by_cases hx : σ x = τ x
    · rw [hx, Matrix.one_apply_eq,
        show σ = τ from funext fun y ↦ by by_cases hy : y = x <;> [exact hy ▸ hx; exact h y hy],
        Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hx, Matrix.one_apply_ne fun heq ↦ hx (congrFun heq x)]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h
    rw [siteOp_apply_of_ne n x 1 hy hσ, Matrix.one_apply_ne fun heq ↦ hσ (congrFun heq y)]

/-- Embedding the zero operator gives zero. -/
@[simp] theorem siteOp_zero {Λ : Type*} (n : ℕ) (x : Λ) :
    siteOp n x (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  ext σ τ; by_cases h : ∀ y, y ≠ x → σ y = τ y
  · simp [siteOp_apply_of_agree n x 0 h]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h; simp [siteOp_apply_of_ne n x 0 hy hσ]

/-- `siteOp` is additive in the single-site operator. -/
theorem siteOp_add {Λ : Type*} (n : ℕ) (x : Λ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    siteOp n x (A + B) = siteOp n x A + siteOp n x B := by
  ext σ τ; by_cases h : ∀ y, y ≠ x → σ y = τ y
  · simp [siteOp_apply_of_agree n x _ h]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h; simp [siteOp_apply_of_ne n x _ hy hσ]

/-- `siteOp` commutes with scalar multiplication. -/
theorem siteOp_smul {Λ : Type*} (n : ℕ) (x : Λ) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) : siteOp n x (c • A) = c • siteOp n x A := by
  ext σ τ; by_cases h : ∀ y, y ≠ x → σ y = τ y
  · simp [siteOp_apply_of_agree n x _ h]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h; simp [siteOp_apply_of_ne n x _ hy hσ]

private def piSplitAtEquiv {Λ : Type*} [DecidableEq Λ] (n : ℕ) (x : Λ) :
    (Λ → Fin n) ≃ Fin n × ({y : Λ // y ≠ x} → Fin n) where
  toFun σ := (σ x, fun y ↦ σ y.1)
  invFun p y := if h : y = x then p.1 else p.2 ⟨y, h⟩
  left_inv σ := by ext y; by_cases h : y = x <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun y ↦ by simp [y.2])

/-- Single-site operator embedding is multiplicative at the same site. -/
@[simp] theorem siteOp_mul {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ) (x : Λ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : siteOp n x A * siteOp n x B = siteOp n x (A * B) := by
  classical
  ext σ τ; rw [Matrix.mul_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x (A * B) h, Matrix.mul_apply]
    let F : (Λ → Fin n) → ℂ := fun η ↦ siteOp n x A σ η * siteOp n x B η τ
    have hcomp := ((piSplitAtEquiv n x).symm.sum_comp F).symm
    change ∑ η, F η = _; rw [hcomp, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    let ψ₀ : {y : Λ // y ≠ x} → Fin n := fun y ↦ σ y.1
    have hsingle : (∑ ψ : {y : Λ // y ≠ x} → Fin n, F ((piSplitAtEquiv n x).symm (k, ψ))) =
        F ((piSplitAtEquiv n x).symm (k, ψ₀)) := Finset.sum_eq_single ψ₀ (fun ψ _ hψ ↦ by
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hψ; dsimp only [F]
      rw [siteOp_apply_of_ne n x A y.2 (by simpa [piSplitAtEquiv, y.2, ψ₀] using hy.symm),
        zero_mul]) (by simp)
    rw [hsingle]; dsimp only [F]
    rw [siteOp_apply_of_agree n x A (fun y hy ↦ by simp [piSplitAtEquiv, hy, ψ₀]),
      siteOp_apply_of_agree n x B (fun y hy ↦ by simp [piSplitAtEquiv, hy, ψ₀, h y hy])]
    simp [piSplitAtEquiv]
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h
    rw [siteOp_apply_of_ne n x (A * B) hy hσ]; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : σ y = ρ y
    · rw [siteOp_apply_of_ne n x B hy (fun heq ↦ hσ (hρ.trans heq)), mul_zero]
    · rw [siteOp_apply_of_ne n x A hy hρ, zero_mul]

/-- `siteOp` commutes with conjugate transpose. -/
@[simp] theorem siteOp_conjTranspose {Λ : Type*} (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) : (siteOp n x A)ᴴ = siteOp n x Aᴴ := by
  ext σ τ; rw [Matrix.conjTranspose_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x A (fun y hy ↦ (h y hy).symm), siteOp_apply_of_agree n x Aᴴ h]; rfl
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h
    rw [siteOp_apply_of_ne n x A hy hσ.symm, siteOp_apply_of_ne n x Aᴴ hy hσ, star_zero]

/-- `siteOp` preserves Hermiticity. -/
theorem IsHermitian.siteOp {Λ : Type*} {n : ℕ} {x : Λ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (QuantumSpin.siteOp n x A).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp_conjTranspose, hA.eq]

private lemma siteOp_mul_siteOp_of_ne {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)
    {x y : Λ} (hxy : x ≠ y) (A B : Matrix (Fin n) (Fin n) ℂ) (σ τ : Λ → Fin n) :
    (siteOp n x A * siteOp n y B) σ τ = let _ := Classical.propDecidable
      if ∀ z, z ≠ x → z ≠ y → σ z = τ z then A (σ x) (τ x) * B (σ y) (τ y) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · rw [ite_eq_left h]
    let ρ₁ : Λ → Fin n := Function.update σ x (τ x)
    rw [Finset.sum_eq_single ρ₁]
    · rw [siteOp_apply_of_agree n x A (fun z hz ↦ (Function.update_of_ne hz _ _).symm),
        siteOp_apply_of_agree n y B (fun z hz ↦
          if hzx : z = x then hzx ▸ (by simp [ρ₁]) else by simp [ρ₁, hzx, h z hzx hz])]
      simp [ρ₁, hxy.symm]
    · intro ρ _ hρ; obtain ⟨z, hz⟩ := Function.ne_iff.mp hρ; by_cases hzx : z = x
      · subst hzx; rw [siteOp_apply_of_ne n y B hxy (by simpa [ρ₁] using hz), mul_zero]
      · rw [siteOp_apply_of_ne n x A hzx (by simpa [ρ₁, hzx] using hz.symm), zero_mul]
    · simp
  · rw [ite_eq_right h]; push Not at h; obtain ⟨z, hzx, hzy, hσ⟩ := h
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : σ z = ρ z
    · rw [siteOp_apply_of_ne n y B hzy (fun heq ↦ hσ (hρ.trans heq)), mul_zero]
    · rw [siteOp_apply_of_ne n x A hzx hρ, zero_mul]

/-- Operators embedded at distinct lattice sites commute. -/
theorem siteOp_commute_of_ne {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)
    {x y : Λ} (hxy : x ≠ y) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Commute (siteOp n x A) (siteOp n y B) := by
  rw [Commute, SemiconjBy]; ext σ τ
  rw [siteOp_mul_siteOp_of_ne n hxy A B σ τ, siteOp_mul_siteOp_of_ne n hxy.symm B A σ τ]
  by_cases h : ∀ z, z ≠ x → z ≠ y → σ z = τ z
  · rw [ite_eq_left h, ite_eq_left (fun z hzy hzx ↦ h z hzx hzy), mul_comm]
  · rw [ite_eq_right h, ite_eq_right (fun h2 ↦ h fun z hzx hzy ↦ h2 z hzy hzx)]

/-- `siteOp` commutes with entrywise complex conjugation. -/
theorem siteOp_map_conj {Λ : Type*} (n : ℕ) (x : Λ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (siteOp n x A).map star = siteOp n x (A.map star) := by
  ext σ τ; rw [Matrix.map_apply]
  by_cases h : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x A h, siteOp_apply_of_agree n x (A.map star) h]; rfl
  · push Not at h; obtain ⟨y, hy, hσ⟩ := h
    rw [siteOp_apply_of_ne n x A hy hσ, siteOp_apply_of_ne n x (A.map star) hy hσ, star_zero]

/-- Trace formula: $\mathrm{Tr}(\mathrm{siteOp}_n(x, A)) = n^{|\Lambda| - 1} \mathrm{Tr}(A)$. -/
theorem siteOp_trace {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ) (x : Λ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (siteOp n x A).trace = (n ^ (Fintype.card Λ - 1) : ℂ) * A.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag_apply]
  let F : (Λ → Fin n) → ℂ := fun σ ↦ A (σ x) (σ x)
  simp_rw [show ∀ σ : Λ → Fin n, siteOp n x A σ σ = F σ from
    fun σ ↦ siteOp_apply_of_agree n x A fun _ _ ↦ rfl]
  have hcomp := ((piSplitAtEquiv n x).symm.sum_comp F).symm; change ∑ σ, F σ = _
  rw [hcomp, Fintype.sum_prod_type]
  have hterm : ∀ k : Fin n,
      (∑ ψ : {y : Λ // y ≠ x} → Fin n, F ((piSplitAtEquiv n x).symm (k, ψ))) =
      (n ^ (Fintype.card Λ - 1) : ℂ) * A k k := fun k ↦ by
    simp_rw [show ∀ ψ : {y : Λ // y ≠ x} → Fin n,
        F ((piSplitAtEquiv n x).symm (k, ψ)) = A k k from fun ψ ↦ by simp [F, piSplitAtEquiv],
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      show Fintype.card {y : Λ // y ≠ x} = Fintype.card Λ - 1 by
        rw [Fintype.card_subtype_compl]; simp, nsmul_eq_mul]
    norm_cast
  simp_rw [hterm, ← Finset.mul_sum]

/-- Equivalence between configurations on `Λ₁ ⊕ Λ₂` and pairs of configurations on `Λ₁` and `Λ₂`. -/
def piSumEquiv (Λ₁ Λ₂ : Type*) (n : ℕ) : ((Λ₁ ⊕ Λ₂) → Fin n) ≃ (Λ₁ → Fin n) × (Λ₂ → Fin n) where
  toFun σ := (fun x ↦ σ (Sum.inl x), fun y ↦ σ (Sum.inr y))
  invFun p := Sum.elim p.1 p.2
  left_inv σ := by ext z; rcases z with z | z <;> rfl
  right_inv p := by ext <;> rfl

/-- Reindexing `siteOp n (Sum.inl x) A` via `piSumEquiv` gives `siteOp n x A ⊗ₖ 1`. -/
theorem reindex_siteOp_inl {Λ₁ Λ₂ : Type*} (n : ℕ)
    [DecidableEq (Λ₂ → Fin n)] (x : Λ₁) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (piSumEquiv Λ₁ Λ₂ n) (piSumEquiv Λ₁ Λ₂ n) (siteOp n (Sum.inl x) A) =
      siteOp n x A ⊗ₖ (1 : Matrix (Λ₂ → Fin n) (Λ₂ → Fin n) ℂ) := by
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piSumEquiv,
    Equiv.coe_fn_symm_mk, Matrix.kronecker_apply]
  by_cases h2 : σ₂ = τ₂
  · subst h2; simp only [Matrix.one_apply_eq, mul_one]
    by_cases h1 : ∀ x', x' ≠ x → σ₁ x' = τ₁ x'
    · rw [siteOp_apply_of_agree n (Sum.inl x) A (fun z hz ↦ by
          rcases z with x' | y' <;> [exact h1 x' fun heq ↦ hz (congrArg Sum.inl heq); rfl]),
        siteOp_apply_of_agree n x A h1]; rfl
    · push Not at h1; obtain ⟨x', hx', hσ⟩ := h1
      rw [siteOp_apply_of_ne n (Sum.inl x) A (fun heq ↦ hx' (Sum.inl.inj heq)) hσ,
        siteOp_apply_of_ne n x A hx' hσ]
  · obtain ⟨y', hy'⟩ := Function.ne_iff.mp h2
    rw [siteOp_apply_of_ne n (Sum.inl x) A Sum.inr_ne_inl hy', Matrix.one_apply_ne h2, mul_zero]

/-- Reindexing `siteOp n (Sum.inr y) B` via `piSumEquiv` gives `1 ⊗ₖ siteOp n y B`. -/
theorem reindex_siteOp_inr {Λ₁ Λ₂ : Type*} (n : ℕ)
    [DecidableEq (Λ₁ → Fin n)] (y : Λ₂) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (piSumEquiv Λ₁ Λ₂ n) (piSumEquiv Λ₁ Λ₂ n) (siteOp n (Sum.inr y) B) =
      (1 : Matrix (Λ₁ → Fin n) (Λ₁ → Fin n) ℂ) ⊗ₖ siteOp n y B := by
  ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, piSumEquiv,
    Equiv.coe_fn_symm_mk, Matrix.kronecker_apply]
  by_cases h1 : σ₁ = τ₁
  · subst h1; simp only [Matrix.one_apply_eq, one_mul]
    by_cases h2 : ∀ y', y' ≠ y → σ₂ y' = τ₂ y'
    · rw [siteOp_apply_of_agree n (Sum.inr y) B (fun z hz ↦ by
          rcases z with x' | y' <;> [rfl; exact h2 y' fun heq ↦ hz (congrArg Sum.inr heq)]),
        siteOp_apply_of_agree n y B h2]; rfl
    · push Not at h2; obtain ⟨y', hy', hσ⟩ := h2
      rw [siteOp_apply_of_ne n (Sum.inr y) B (fun heq ↦ hy' (Sum.inr.inj heq)) hσ,
        siteOp_apply_of_ne n y B hy' hσ]
  · obtain ⟨x', hx'⟩ := Function.ne_iff.mp h1
    rw [siteOp_apply_of_ne n (Sum.inr y) B Sum.inl_ne_inr hx', Matrix.one_apply_ne h1, zero_mul]

/-- Underlying matrix of the tensor-product unitary `siteProdUnitary`. -/
def siteProdMatrix {Λ : Type*} [Fintype Λ] (n : ℕ) (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix (Λ → Fin n) (Λ → Fin n) ℂ :=
  Matrix.of fun σ τ ↦ ∏ y : Λ, (U y : Matrix (Fin n) (Fin n) ℂ) (σ y) (τ y)

private lemma siteProdMatrix_apply {Λ : Type*} [Fintype Λ] (n : ℕ)
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) (σ τ : Λ → Fin n) :
    siteProdMatrix n U σ τ = ∏ y : Λ, (U y : Matrix (Fin n) (Fin n) ℂ) (σ y) (τ y) := rfl

private lemma star_siteProdMatrix_apply {Λ : Type*} [Fintype Λ] (n : ℕ)
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) (σ τ : Λ → Fin n) : star (siteProdMatrix n U) σ τ =
      ∏ y : Λ, star ((U y : Matrix (Fin n) (Fin n) ℂ) (τ y) (σ y)) := by
  simp [Matrix.star_apply, siteProdMatrix_apply, star_prod]

/-- The tensor-product matrix `siteProdMatrix n U` satisfies `M * star M = 1`. -/
theorem siteProdMatrix_mul_star {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) :
    siteProdMatrix n U * star (siteProdMatrix n U) = 1 := by
  ext σ τ; rw [Matrix.mul_apply]
  simp_rw [siteProdMatrix_apply, star_siteProdMatrix_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun (y : Λ) (k : Fin n) ↦
    (U y : Matrix (Fin n) (Fin n) ℂ) (σ y) k * star ((U y : Matrix (Fin n) (Fin n) ℂ) (τ y) k)]
  have hsite : ∀ y : Λ, (∑ k : Fin n, (U y : Matrix (Fin n) (Fin n) ℂ) (σ y) k *
        star ((U y : Matrix (Fin n) (Fin n) ℂ) (τ y) k)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) (σ y) (τ y) := fun y ↦ by
    simpa [Matrix.mul_apply, Matrix.star_apply] using
      congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp (U y).2) (σ y) (τ y)
  simp_rw [hsite]; by_cases hστ : σ = τ
  · subst hστ; simp
  · obtain ⟨y, hy⟩ := Function.ne_iff.mp hστ
    rw [Matrix.one_apply_ne hστ]; exact Finset.prod_eq_zero (Finset.mem_univ y) (by simp [hy])

/-- Tensor product of local unitaries $U : \Lambda \to \mathrm{U}(n)$ as a unitary matrix. -/
def siteProdUnitary {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {n : ℕ}
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) : Matrix.unitaryGroup (Λ → Fin n) ℂ :=
  ⟨siteProdMatrix n U, Matrix.mem_unitaryGroup_iff.mpr (siteProdMatrix_mul_star n U)⟩

private lemma siteProdMatrix_mul_siteOp {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) (x : Λ) (A : Matrix (Fin n) (Fin n) ℂ)
    (σ η : Λ → Fin n) : (siteProdMatrix n U * siteOp n x A) σ η =
      (∑ k : Fin n, (U x : Matrix (Fin n) (Fin n) ℂ) (σ x) k * A k (η x)) *
        ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (η y.1) := by
  classical
  rw [Matrix.mul_apply]
  let F : (Λ → Fin n) → ℂ := fun ξ ↦ siteProdMatrix n U σ ξ * siteOp n x A ξ η
  have hcomp := ((piSplitAtEquiv n x).symm.sum_comp F).symm; change ∑ ξ, F ξ = _
  rw [hcomp, Fintype.sum_prod_type]; let ψ₀ : {y : Λ // y ≠ x} → Fin n := fun y ↦ η y.1
  have hsingle : ∀ k : Fin n, (∑ ψ : {y : Λ // y ≠ x} → Fin n,
      F ((piSplitAtEquiv n x).symm (k, ψ))) = F ((piSplitAtEquiv n x).symm (k, ψ₀)) := fun k ↦
    Finset.sum_eq_single ψ₀ (fun ψ _ hψ ↦ by
      obtain ⟨y, hy⟩ := Function.ne_iff.mp hψ; dsimp only [F]
      rw [siteOp_apply_of_ne n x A y.2 (by simpa [piSplitAtEquiv, y.2, ψ₀] using hy), mul_zero])
      (by simp)
  simp_rw [hsingle]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [F]
  rw [siteOp_apply_of_agree n x A (fun y hy ↦ by simp [piSplitAtEquiv, hy, ψ₀]),
    siteProdMatrix_apply, Fintype.prod_eq_mul_prod_subtype_ne
      (fun y ↦ (U y : Matrix (Fin n) (Fin n) ℂ) (σ y) ((piSplitAtEquiv n x).symm (k, ψ₀) y)) x]
  have hxval : (piSplitAtEquiv n x).symm (k, ψ₀) x = k := by simp [piSplitAtEquiv]
  have hprod : ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1)
      ((piSplitAtEquiv n x).symm (k, ψ₀) y.1) =
      ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (η y.1) :=
    Finset.prod_congr rfl fun y _ ↦ by simp [piSplitAtEquiv, y.2, ψ₀]
  rw [hxval, hprod]; ring

/-- Conjugating `siteOp n x A` by `siteProdUnitary U` acts locally by `(U x) * A * star (U x)`. -/
theorem unitary_siteProd {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (n : ℕ)
    (U : Λ → Matrix.unitaryGroup (Fin n) ℂ) (x : Λ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (siteProdUnitary U : Matrix (Λ → Fin n) (Λ → Fin n) ℂ) * siteOp n x A *
      star (siteProdUnitary U : Matrix (Λ → Fin n) (Λ → Fin n) ℂ) = siteOp n x
        ((U x : Matrix (Fin n) (Fin n) ℂ) * A * star (U x : Matrix (Fin n) (Fin n) ℂ)) := by
  classical
  ext σ τ; change (siteProdMatrix n U * siteOp n x A * star (siteProdMatrix n U)) σ τ = _
  rw [Matrix.mul_apply]
  let F : (Λ → Fin n) → ℂ := fun η ↦
    ((∑ k : Fin n, (U x : Matrix (Fin n) (Fin n) ℂ) (σ x) k * A k (η x)) *
      ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (η y.1)) *
      star (siteProdMatrix n U) η τ
  simp_rw [show ∀ η,
      (siteProdMatrix n U * siteOp n x A) σ η * star (siteProdMatrix n U) η τ = F η from
    fun η ↦ congrArg (· * star (siteProdMatrix n U) η τ) (siteProdMatrix_mul_siteOp n U x A σ η)]
  have hcomp := ((piSplitAtEquiv n x).symm.sum_comp F).symm; change ∑ η, F η = _
  rw [hcomp, Fintype.sum_prod_type]
  have hinner : ∀ m : Fin n,
      (∑ ψ : {y : Λ // y ≠ x} → Fin n, F ((piSplitAtEquiv n x).symm (m, ψ))) =
      (∑ k : Fin n, (U x : Matrix (Fin n) (Fin n) ℂ) (σ x) k * A k m) *
        star ((U x : Matrix (Fin n) (Fin n) ℂ) (τ x) m) *
        ∏ y : {y : Λ // y ≠ x}, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (τ y.1)) := fun m ↦ by
    have hterm : ∀ ψ : {y : Λ // y ≠ x} → Fin n, F ((piSplitAtEquiv n x).symm (m, ψ)) =
        ((∑ k : Fin n, (U x : Matrix (Fin n) (Fin n) ℂ) (σ x) k * A k m) *
          star ((U x : Matrix (Fin n) (Fin n) ℂ) (τ x) m)) * ∏ y : {y : Λ // y ≠ x},
            ((U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (ψ y) *
              star ((U y.1 : Matrix (Fin n) (Fin n) ℂ) (τ y.1) (ψ y))) := fun ψ ↦ by
      dsimp only [F]
      rw [star_siteProdMatrix_apply, Fintype.prod_eq_mul_prod_subtype_ne (fun y ↦
        star ((U y : Matrix (Fin n) (Fin n) ℂ) (τ y) ((piSplitAtEquiv n x).symm (m, ψ) y))) x]
      have hxval : (piSplitAtEquiv n x).symm (m, ψ) x = m := by simp [piSplitAtEquiv]
      have hp1 : ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1)
          ((piSplitAtEquiv n x).symm (m, ψ) y.1) =
          ∏ y : {y : Λ // y ≠ x}, (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (ψ y) :=
        Finset.prod_congr rfl fun y _ ↦ by simp [piSplitAtEquiv, y.2]
      have hp2 : ∏ y : {y : Λ // y ≠ x}, star ((U y.1 : Matrix (Fin n) (Fin n) ℂ) (τ y.1)
          ((piSplitAtEquiv n x).symm (m, ψ) y.1)) =
          ∏ y : {y : Λ // y ≠ x}, star ((U y.1 : Matrix (Fin n) (Fin n) ℂ) (τ y.1) (ψ y)) :=
        Finset.prod_congr rfl fun y _ ↦ by simp [piSplitAtEquiv, y.2]
      rw [hxval, hp1, hp2, Finset.prod_mul_distrib]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (y : {y : Λ // y ≠ x}) (r : Fin n) ↦
      (U y.1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) r *
        star ((U y.1 : Matrix (Fin n) (Fin n) ℂ) (τ y.1) r)]
    congr 1; refine Finset.prod_congr rfl fun y _ ↦ ?_
    simpa [Matrix.mul_apply, Matrix.star_apply] using
      congr_fun₂ (Matrix.mem_unitaryGroup_iff.mp (U y.1).2) (σ y.1) (τ y.1)
  simp_rw [hinner, ← Finset.sum_mul]; by_cases hagree : ∀ y, y ≠ x → σ y = τ y
  · rw [siteOp_apply_of_agree n x _ hagree]
    have hprod1 : ∏ y : {y : Λ // y ≠ x}, (1 : Matrix (Fin n) (Fin n) ℂ) (σ y.1) (τ y.1) = 1 :=
      Finset.prod_eq_one fun y _ ↦ by rw [hagree y.1 y.2, Matrix.one_apply_eq]
    rw [hprod1, mul_one]; simp only [Matrix.mul_apply, Matrix.star_apply]
  · push Not at hagree; obtain ⟨y, hy, hσ⟩ := hagree
    rw [siteOp_apply_of_ne n x _ hy hσ]
    have hprod0 : ∏ z : {z : Λ // z ≠ x}, (1 : Matrix (Fin n) (Fin n) ℂ) (σ z.1) (τ z.1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (⟨y, hy⟩ : {z : Λ // z ≠ x})) (Matrix.one_apply_ne hσ)
    rw [hprod0, mul_zero]

/-! ### Lie--Trotter formula and entrywise domination -/

section LieTrotter

open scoped Matrix.Norms.L2Operator

private lemma norm_exp_sub_one_sub_le {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℂ) :
    ‖NormedSpace.exp A - (1 + A)‖ ≤ (2⁻¹ : ℝ) * ‖A‖ ^ 2 * Real.exp ‖A‖ := by
  let instR : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let instQ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h2 : (1 : Matrix α α ℂ) + A =
      ∑ i ∈ Finset.range 2, ((Nat.factorial i : ℝ)⁻¹) • A ^ i := by simp [Finset.sum_range_succ]
  have htail : HasSum (fun m : ℕ ↦ ((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2))
      (NormedSpace.exp A - (1 + A)) := by
    have h := (hasSum_nat_add_iff' (f := fun i : ℕ ↦ ((Nat.factorial i : ℝ)⁻¹) • A ^ i) 2).mpr
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
    rwa [← h2] at h
  have hbound : HasSum (fun m : ℕ ↦ ((2⁻¹ : ℝ) * ‖A‖ ^ 2) * ((Nat.factorial m : ℝ)⁻¹ * ‖A‖ ^ m))
      (((2⁻¹ : ℝ) * ‖A‖ ^ 2) * Real.exp ‖A‖) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖).mul_left
      ((2⁻¹ : ℝ) * ‖A‖ ^ 2)
  have hterm : ∀ m : ℕ, ‖((Nat.factorial (m + 2) : ℝ)⁻¹) • A ^ (m + 2)‖ ≤
      ((2⁻¹ : ℝ) * ‖A‖ ^ 2) * ((Nat.factorial m : ℝ)⁻¹ * ‖A‖ ^ m) := fun m ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : ‖A ^ (m + 2)‖ ≤ ‖A‖ ^ 2 * ‖A‖ ^ m := by
      rw [add_comm, pow_add]
      refine (norm_mul_le _ _).trans (mul_le_mul (norm_pow_le' A (by norm_num))
        (by cases m with
          | zero => simpa using (Matrix.l2_opNorm_one_le : ‖(1 : Matrix α α ℂ)‖ ≤ 1)
          | succ k => exact norm_pow_le' A k.succ_pos) (norm_nonneg _) (sq_nonneg _))
    have hfact : (Nat.factorial (m + 2) : ℝ)⁻¹ ≤ (2⁻¹ : ℝ) * (Nat.factorial m : ℝ)⁻¹ := by
      have h2m : 2 * Nat.factorial m ≤ Nat.factorial (m + 2) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)))
      rw [← one_div, ← one_div, ← one_div, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h2m)
    exact (mul_le_mul hfact hpow (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← htail.tsum_eq]; exact (norm_tsum_le_tsum_norm htail.summable.norm).trans
    ((htail.summable.norm.tsum_le_tsum hterm hbound.summable).trans hbound.tsum_eq.le)

private lemma norm_pow_sub_pow_le {α : Type*} [Fintype α] [DecidableEq α] {X Y : Matrix α α ℂ}
    {R : ℝ} (hR1 : 1 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) (N : ℕ) :
    ‖X ^ N - Y ^ N‖ ≤ (N : ℝ) * R ^ N * ‖X - Y‖ := by
  have hYpow : ∀ k : ℕ, ‖Y ^ k‖ ≤ R ^ k := fun k ↦ by cases k with
    | zero => simpa using (Matrix.l2_opNorm_one_le : ‖(1 : Matrix α α ℂ)‖ ≤ 1)
    | succ m => exact (norm_pow_le' Y m.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _)
  induction N with | zero => simp | succ N ih =>
    rw [show X ^ (N + 1) - Y ^ (N + 1) = (X - Y) * Y ^ N + X * (X ^ N - Y ^ N) by
      rw [pow_succ', pow_succ']; noncomm_ring]
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    have hRN : R ^ N ≤ R ^ (N + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hR0 N) hR1
    have h1 : ‖(X - Y) * Y ^ N‖ ≤ R ^ (N + 1) * ‖X - Y‖ := (norm_mul_le _ _).trans <|
      (mul_le_mul_of_nonneg_left (hYpow N) (norm_nonneg _)).trans <| by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hRN (norm_nonneg _)
    have h2 : ‖X * (X ^ N - Y ^ N)‖ ≤ (N : ℝ) * R ^ (N + 1) * ‖X - Y‖ := (norm_mul_le _ _).trans <|
      (mul_le_mul hX ih (norm_nonneg _) hR0).trans_eq <| by rw [pow_succ']; ring
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_); push_cast; ring

end LieTrotter

/-- **Lie--Trotter product formula** for complex matrices:
$\lim_{N \to \infty} \big(\exp(N^{-1} P)(1 + N^{-1} Q)\big)^N = \exp(P + Q)$. -/
theorem lieTrotter_add {α : Type*} [Fintype α] [DecidableEq α] (P Q : Matrix α α ℂ) :
    Filter.Tendsto (fun N : ℕ ↦ (NormedSpace.exp (((N : ℝ)⁻¹) • P) * (1 + ((N : ℝ)⁻¹) • Q)) ^ N)
      Filter.atTop (nhds (NormedSpace.exp (P + Q))) := by
  open scoped Matrix.Norms.L2Operator in
  let instR : NormedAlgebra ℝ (Matrix α α ℂ) := Matrix.l2OpNormedAlgebraReal
  let instQ : NormedAlgebra ℚ (Matrix α α ℂ) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let M : ℝ := ‖P‖ + ‖Q‖; have hM0 : 0 ≤ M := by positivity
  let K : ℝ := (2⁻¹ : ℝ) * ‖P‖ ^ 2 * Real.exp M + ‖P‖ * ‖Q‖ +
    (2⁻¹ : ℝ) * (‖P‖ + ‖Q‖) ^ 2 * Real.exp M
  have hbound : ∀ᶠ N : ℕ in Filter.atTop,
      ‖(NormedSpace.exp (((N : ℝ)⁻¹) • P) * (1 + ((N : ℝ)⁻¹) • Q)) ^ N -
        NormedSpace.exp (P + Q)‖ ≤ (Real.exp M * K) / (N : ℝ) := by
    rw [Filter.eventually_atTop]; refine ⟨1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    let t : ℝ := (N : ℝ)⁻¹; have ht0 : 0 ≤ t := inv_nonneg.mpr hNpos.le
    have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
    let X : Matrix α α ℂ := NormedSpace.exp (t • P) * (1 + t • Q)
    let Y : Matrix α α ℂ := NormedSpace.exp (t • (P + Q))
    have hYN : Y ^ N = NormedSpace.exp (P + Q) := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hNne,
        one_smul]
    let R : ℝ := Real.exp (t * M); have hR1 : 1 ≤ R := Real.one_le_exp (mul_nonneg ht0 hM0)
    have hQ : ‖(1 : Matrix α α ℂ) + t • Q‖ ≤ Real.exp (t * ‖Q‖) := by
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0, add_comm]
      exact (add_le_add_right Matrix.l2_opNorm_one_le _).trans (Real.add_one_le_exp _)
    have hXnorm : ‖X‖ ≤ R := by
      have hP : ‖NormedSpace.exp (t • P)‖ ≤ Real.exp (t * ‖P‖) := by
        simpa [norm_smul, Real.norm_of_nonneg ht0] using
          TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le : ‖(1 : Matrix α α ℂ)‖ ≤ 1) (t • P)
      refine (norm_mul_le _ _).trans ((mul_le_mul hP hQ (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_); rw [← Real.exp_add, ← mul_add]
    have hYnorm : ‖Y‖ ≤ R := by
      have hPQ : ‖t • (P + Q)‖ ≤ t * M := by
        rw [norm_smul, Real.norm_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_left (norm_add_le P Q) ht0
      exact (TauCeti.norm_exp_le_exp_norm (Matrix.l2_opNorm_one_le : ‖(1 : Matrix α α ℂ)‖ ≤ 1)
        (t • (P + Q))).trans (Real.exp_le_exp.mpr hPQ)
    have hXY : ‖X - Y‖ ≤ K * t ^ 2 := by
      have hPQ : t • (P + Q) = t • P + t • Q := smul_add t P Q
      have hid : X - Y =
          (NormedSpace.exp (t • P) - (1 + t • P)) * (1 + t • Q) + (t • P) * (t • Q) -
          (NormedSpace.exp (t • P + t • Q) - (1 + t • P + t • Q)) := by
        dsimp [X, Y]; simp only [hPQ, mul_add, add_mul, sub_mul, mul_one, one_mul]; abel
      rw [hid, add_assoc (1 : Matrix α α ℂ) (t • P) (t • Q)]
      have hterm1 : ‖(NormedSpace.exp (t • P) - (1 + t • P)) * (1 + t • Q)‖ ≤
          ((2⁻¹ : ℝ) * ‖P‖ ^ 2 * Real.exp M) * t ^ 2 := by
        have hp1 := norm_exp_sub_one_sub_le (t • P); rw [norm_smul, Real.norm_of_nonneg ht0] at hp1
        refine (norm_mul_le _ _).trans
          ((mul_le_mul hp1 hQ (norm_nonneg _) (by positivity)).trans ?_)
        calc (2⁻¹ : ℝ) * (t * ‖P‖) ^ 2 * Real.exp (t * ‖P‖) * Real.exp (t * ‖Q‖)
            = ((2⁻¹ : ℝ) * ‖P‖ ^ 2 * (Real.exp (t * ‖P‖) * Real.exp (t * ‖Q‖))) * t ^ 2 := by
              ring
          _ ≤ ((2⁻¹ : ℝ) * ‖P‖ ^ 2 * Real.exp M) * t ^ 2 := by
              gcongr; rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
              exact mul_le_of_le_one_left hM0 ht1
      have hterm2 : ‖(t • P) * (t • Q)‖ ≤ (‖P‖ * ‖Q‖) * t ^ 2 :=
        (norm_mul_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0]; ring)
      have hterm3 : ‖NormedSpace.exp (t • P + t • Q) - (1 + (t • P + t • Q))‖ ≤
          ((2⁻¹ : ℝ) * (‖P‖ + ‖Q‖) ^ 2 * Real.exp M) * t ^ 2 := by
        rw [← hPQ]; refine (norm_exp_sub_one_sub_le (t • (P + Q))).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht0]
        calc (2⁻¹ : ℝ) * (t * ‖P + Q‖) ^ 2 * Real.exp (t * ‖P + Q‖)
            ≤ (2⁻¹ : ℝ) * (t * (‖P‖ + ‖Q‖)) ^ 2 * Real.exp M := by
              gcongr
              · exact norm_add_le P Q
              · exact (mul_le_mul_of_nonneg_left (norm_add_le P Q) ht0).trans
                  (mul_le_of_le_one_left hM0 ht1)
          _ = ((2⁻¹ : ℝ) * (‖P‖ + ‖Q‖) ^ 2 * Real.exp M) * t ^ 2 := by ring
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) hterm3).trans ?_)
      refine (add_le_add (add_le_add hterm1 hterm2) le_rfl).trans_eq ?_; dsimp [K]; ring
    rw [← hYN]
    have hRN : R ^ N = Real.exp M := by
      dsimp [R]; rw [← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
    refine (norm_pow_sub_pow_le hR1 hXnorm hYnorm N).trans ?_
    rw [hRN]; refine (mul_le_mul_of_nonneg_left hXY (by positivity)).trans_eq ?_
    dsimp [t]; field_simp [hNne]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Entrywise domination `EntryDom A B`: `‖A i j‖ ≤ (B i j).re` and `(B i j).im = 0`. -/
def EntryDom {α : Type*} (A B : Matrix α α ℂ) : Prop :=
  ∀ i j, ‖A i j‖ ≤ (B i j).re ∧ (B i j).im = 0

/-- Every entry of the dominating matrix `B` in `EntryDom A B` has nonnegative real part. -/
theorem EntryDom.re_nonneg {α : Type*} {A B : Matrix α α ℂ} (h : EntryDom A B) (i j : α) :
    0 ≤ (B i j).re := (norm_nonneg (A i j)).trans (h i j).1

/-- Every entry of the dominating matrix `B` in `EntryDom A B` has zero imaginary part. -/
theorem EntryDom.im_zero {α : Type*} {A B : Matrix α α ℂ} (h : EntryDom A B) (i j : α) :
    (B i j).im = 0 := (h i j).2

/-- Entrywise domination holds for the identity matrix `EntryDom 1 1`. -/
theorem EntryDom.one {α : Type*} [DecidableEq α] : EntryDom (1 : Matrix α α ℂ) 1 := by
  intro i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Entrywise domination is preserved under matrix addition. -/
theorem EntryDom.add {α : Type*} {A₁ B₁ A₂ B₂ : Matrix α α ℂ}
    (h₁ : EntryDom A₁ B₁) (h₂ : EntryDom A₂ B₂) : EntryDom (A₁ + A₂) (B₁ + B₂) := by
  intro i j; exact ⟨(norm_add_le (A₁ i j) (A₂ i j)).trans (add_le_add (h₁ i j).1 (h₂ i j).1),
    by simp [(h₁ i j).2, (h₂ i j).2]⟩

/-- Entrywise domination is preserved under scaling by a nonnegative real number. -/
theorem EntryDom.smul_nonneg {α : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix α α ℂ}
    (h : EntryDom A B) : EntryDom (c • A) (c • B) := by
  intro i j; refine ⟨?_, ?_⟩
  · simp only [Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (h i j).1 hc
  · rw [Matrix.smul_apply, Complex.real_smul, Complex.im_ofReal_mul, (h i j).2, mul_zero]

/-- Entrywise domination is preserved under matrix multiplication. -/
theorem EntryDom.mul {α : Type*} [Fintype α] {A₁ B₁ A₂ B₂ : Matrix α α ℂ}
    (h₁ : EntryDom A₁ B₁) (h₂ : EntryDom A₂ B₂) : EntryDom (A₁ * A₂) (B₁ * B₂) := by
  intro i j; refine ⟨?_, by simp [Matrix.mul_apply, (h₁ _ _).2, (h₂ _ _).2]⟩
  simp only [Matrix.mul_apply, Complex.re_sum, Complex.mul_re, (h₁ _ _).2, (h₂ _ _).2,
    mul_zero, sub_zero]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]; exact mul_le_mul (h₁ i k).1 (h₂ k j).1 (norm_nonneg _) (h₁.re_nonneg i k)

/-- Entrywise domination is preserved under natural-number powers. -/
theorem EntryDom.pow {α : Type*} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (h : EntryDom A B) (n : ℕ) : EntryDom (A ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using EntryDom.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- The exponential of a real diagonal matrix dominates itself entrywise. -/
theorem EntryDom.exp_diagonal {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ) :
    EntryDom (NormedSpace.exp (Matrix.diagonal (fun a ↦ (d a : ℂ))))
      (NormedSpace.exp (Matrix.diagonal (fun a ↦ (d a : ℂ)))) := by
  rw [Matrix.exp_diagonal]; intro i j; rw [Matrix.diagonal_apply]; split_ifs
  · rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_re]; simp
  · simp

/-- Entrywise domination implies the trace modulus inequality `‖A.trace‖ ≤ B.trace.re`. -/
theorem EntryDom.norm_trace_le {α : Type*} [Fintype α] {A B : Matrix α α ℂ} (h : EntryDom A B) :
    ‖A.trace‖ ≤ B.trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (h i i).1)

/-- **Lie--Trotter trace domination**: `‖(O * exp (D + K)).trace‖ ≤ (Opos * exp (D + K)).trace.re`
for real diagonal `D` and `EntryDom K K`. -/
theorem norm_trace_mul_exp_diagonal_add_le {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℝ)
    (K O Opos : Matrix α α ℂ) (hK : EntryDom K K) (hO : EntryDom O Opos) :
    ‖(O * NormedSpace.exp (Matrix.diagonal (fun a ↦ (d a : ℂ)) + K)).trace‖ ≤
      (Opos * NormedSpace.exp (Matrix.diagonal (fun a ↦ (d a : ℂ)) + K)).trace.re := by
  let D : Matrix α α ℂ := Matrix.diagonal (fun a ↦ (d a : ℂ))
  have hMdom : ∀ N : ℕ,
      EntryDom ((NormedSpace.exp (((N : ℝ)⁻¹) • D) * (1 + ((N : ℝ)⁻¹) • K)) ^ N)
        ((NormedSpace.exp (((N : ℝ)⁻¹) • D) * (1 + ((N : ℝ)⁻¹) • K)) ^ N) := fun N ↦ by
    have hD : EntryDom (NormedSpace.exp (((N : ℝ)⁻¹) • D))
        (NormedSpace.exp (((N : ℝ)⁻¹) • D)) := by
      rw [show ((N : ℝ)⁻¹) • D = Matrix.diagonal (fun a ↦ (((N : ℝ)⁻¹ * d a : ℝ) : ℂ)) by
        ext i j; simp [D, Matrix.diagonal_apply, Complex.real_smul]]
      exact EntryDom.exp_diagonal (fun a ↦ (N : ℝ)⁻¹ * d a)
    exact (hD.mul (EntryDom.one.add (hK.smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))))).pow N
  have htend := lieTrotter_add D K
  have htr : Continuous (Matrix.trace : Matrix α α ℂ → ℂ) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.traceLinearMap α ℂ ℂ)
  exact le_of_tendsto_of_tendsto'
    (((htr.comp (continuous_const.mul continuous_id)).norm).tendsto _ |>.comp htend)
    ((Complex.continuous_re.comp (htr.comp (continuous_const.mul continuous_id))).tendsto _ |>.comp
      htend) fun N ↦ (hO.mul (hMdom N)).norm_trace_le

end QuantumSpin

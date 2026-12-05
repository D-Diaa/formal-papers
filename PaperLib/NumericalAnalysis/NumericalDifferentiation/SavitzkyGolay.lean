/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import PaperLib.NumericalAnalysis.FiniteDifference.Stencil

/-!
# Savitzky–Golay Local Polynomial Differentiation and Discrete Gaussian Smoothing

Algebraic, variational, and total-variation theory of symmetric Savitzky–Golay local least-squares
polynomial filters and normalized discrete Gaussian smoothers on uniform one-dimensional grids,
verified under standard Lean axioms:
1. **Symmetric window offsets and nodes (`sgOffset`, `sgNode`)**: monotonicity, injectivity,
   reflection antisymmetry under `Fin.rev`, and zero-sum / quadratic-moment identities.
2. **Local Vandermonde and Gram matrices (`sgVandermonde`, `sgGram`, `sgPolyCoeff`)**: Vandermonde
   injectivity (`h ≠ 0`, `d ≤ 2 * w`), Gram positive definiteness, and unique least-squares fit.
3. **Savitzky–Golay FIR stencils (`sgStencilWeight`, `savitzkyGolaySlide`,
   `savitzkyGolayClamped`)**: interior agreement, exact `iteratedDeriv s P` reproduction (`s = 0`,
   `s = 1` `deriv P`), reflection parity, and closed-form linear-regression (`d = 1`) weights.
4. **Discrete Gaussian smoothing and `TVD` bounds (`gaussianKernelRaw`, `gaussianKernelWeight`,
   `gaussianSmoothSlide`, `gaussianSmoothClamped`)**: positivity, partition of unity, symmetry,
   `σ = 0` Kronecker delta, constant/affine preservation, monotonicity, and sliding/clamped `TVD`
   bounds.

## Main definitions

* `PaperLib.NumericalDifferentiation.sgOffset`, `PaperLib.NumericalDifferentiation.sgNode`,
  `PaperLib.NumericalDifferentiation.sgVandermonde`, `PaperLib.NumericalDifferentiation.sgGram`,
  `PaperLib.NumericalDifferentiation.sgPolyCoeff`.
* `PaperLib.NumericalDifferentiation.sgStencilWeight`,
  `PaperLib.NumericalDifferentiation.savitzkyGolaySlide`,
  `PaperLib.NumericalDifferentiation.clampGridIndex`,
  `PaperLib.NumericalDifferentiation.savitzkyGolayClamped`.
* `PaperLib.NumericalDifferentiation.gaussianKernelRaw`,
  `PaperLib.NumericalDifferentiation.gaussianKernelWeight`,
  `PaperLib.NumericalDifferentiation.gaussianSmoothSlide`,
  `PaperLib.NumericalDifferentiation.gaussianSmoothClamped`.

## Main results

* `PaperLib.NumericalDifferentiation.posDef_sgGram`,
  `PaperLib.NumericalDifferentiation.isUnit_det_sgGram`,
  `PaperLib.NumericalDifferentiation.sum_sq_sgVandermonde_mulVec_sub_eq`,
  `PaperLib.NumericalDifferentiation.existsUnique_sgPolyCoeff_minimizer`.
* `PaperLib.NumericalDifferentiation.savitzkyGolayClamped_eq_savitzkyGolaySlide`,
  `PaperLib.NumericalDifferentiation.savitzkyGolaySlide_eq_iteratedDeriv_of_poly`,
  `PaperLib.NumericalDifferentiation.sgStencilWeight_rev`,
  `PaperLib.NumericalDifferentiation.sgStencilWeight_one_zero`,
  `PaperLib.NumericalDifferentiation.sgStencilWeight_one_one`.
* `PaperLib.NumericalDifferentiation.totalVariation_gaussianSmoothSlide_le`,
  `PaperLib.NumericalDifferentiation.totalVariation_gaussianSmoothClamped_le`,
  `PaperLib.NumericalDifferentiation.sgStencilWeight_fin3_one_one`,
  `PaperLib.NumericalDifferentiation.savitzkyGolaySlide_quadratic_deriv`.

## References

* A. Savitzky and M. J. E. Golay, *Smoothing and differentiation of data by simplified least
  squares procedures*, Analytical Chemistry 36(8) (1964), 1627–1639.
* W. H. Press, S. A. Teukolsky, W. T. Vetterling, and B. P. Flannery, *Numerical Recipes: The Art
  of Scientific Computing*, 3rd ed., Cambridge University Press, 2007, Chapter 14 (§14.8).
* T. Lindeberg, *Scale-space for discrete signals*, IEEE Transactions on Pattern Analysis and
  Machine Intelligence 12(3) (1990), 234–254.

## Tags

numerical differentiation, Savitzky-Golay filter, local polynomial regression, discrete Gaussian
smoothing, total variation diminishing
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.NumericalDifferentiation

open _root_.NumericalAnalysis (polyEvalLinearEquiv polynomial_eval_add_eq_sum_derivative
  iteratedDeriv_polynomial_eval)

/-! ### 1. Symmetric Window Offsets and Stencil Nodes -/

section WindowNodes

/-- Centered integer offset `i - w ∈ {-w, …, w}` on a symmetric stencil window `Fin (2 * w + 1)`. -/
@[expose] def sgOffset (w : ℕ) (i : Fin (2 * w + 1)) : ℤ := (i.val : ℤ) - (w : ℤ)

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgOffset`. -/
theorem sgOffset_def (w : ℕ) (i : Fin (2 * w + 1)) : sgOffset w i = (i.val : ℤ) - (w : ℤ) := rfl

/-- At the center index `w`, the symmetric offset vanishes. -/
@[simp, grind =] theorem sgOffset_center (w : ℕ) : sgOffset w ⟨w, by omega⟩ = 0 := by
  simp [sgOffset]

/-- On a single-point window `w = 0`, the unique offset vanishes. -/
@[simp, grind =] theorem sgOffset_zero_left (i : Fin (2 * 0 + 1)) : sgOffset 0 i = 0 := by
  simp [sgOffset]

/-- Reversing the window index negates `sgOffset`. -/
@[simp, grind =] theorem sgOffset_rev (w : ℕ) (i : Fin (2 * w + 1)) :
    sgOffset w (Fin.rev i) = -sgOffset w i := by simp only [sgOffset, Fin.val_rev]; omega

/-- `sgOffset w` is strictly monotone on `Fin (2 * w + 1)`. -/
theorem strictMono_sgOffset (w : ℕ) : StrictMono (sgOffset w) := fun _ _ hij ↦ by
  simp only [sgOffset]; linarith [Int.ofNat_lt.mpr hij]

/-- `sgOffset w` is injective on `Fin (2 * w + 1)`. -/
theorem sgOffset_injective (w : ℕ) : Function.Injective (sgOffset w) :=
  (strictMono_sgOffset w).injective

/-- The integer sum of `sgOffset w` across the symmetric window vanishes. -/
@[simp, grind =] theorem sum_sgOffset (w : ℕ) : ∑ i : Fin (2 * w + 1), sgOffset w i = 0 := by
  have hrev := (Equiv.sum_comp Fin.revPerm (sgOffset w)).symm
  simp only [Fin.revPerm_apply, sgOffset_rev, Finset.sum_neg_distrib] at hrev; omega

/-- The real-cast sum of `sgOffset w` across the symmetric window vanishes. -/
@[simp] theorem sum_cast_sgOffset (w : ℕ) : ∑ i : Fin (2 * w + 1), (sgOffset w i : ℝ) = 0 := by
  exact_mod_cast sum_sgOffset w

/-- For positive half-width `1 ≤ w`, the sum of squared offsets is strictly positive. -/
theorem sum_sq_sgOffset_pos {w : ℕ} (hw : 1 ≤ w) :
    0 < ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2 := by
  let i₀ : Fin (2 * w + 1) := ⟨0, by omega⟩
  have hi₀_int : sgOffset w i₀ ≠ 0 := by simp only [i₀, sgOffset]; omega
  exact lt_of_lt_of_le (sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hi₀_int))
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (sgOffset w j : ℝ)) (Finset.mem_univ i₀))

private theorem six_mul_sum_sq_range (w : ℕ) :
    6 * ∑ m ∈ Finset.range (w + 1), (m : ℝ) ^ 2 = (w : ℝ) * (w + 1) * (2 * w + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring

/-- Closed-form quadratic-moment identity for symmetric offsets:
`3 * ∑ j, (sgOffset w j : ℝ) ^ 2 = w * (w + 1) * (2 * w + 1)`. -/
theorem sum_sq_sgOffset (w : ℕ) :
    3 * ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2 = (w : ℝ) * (w + 1) * (2 * w + 1) := by
  have hsum : ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2 =
      2 * ∑ m ∈ Finset.range (w + 1), (m : ℝ) ^ 2 := by
    induction w with
    | zero => simp
    | succ w ih =>
        have hsucc : ∑ j : Fin (2 * (w + 1) + 1), (sgOffset (w + 1) j : ℝ) ^ 2 =
            ∑ m ∈ Finset.range (2 * (w + 1) + 1), ((m : ℝ) - (w + 1 : ℝ)) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sgOffset, Int.cast_sub, Int.cast_natCast]
          push_cast; ring
        have hih : ∑ m ∈ Finset.range (2 * w + 1), ((m : ℝ) - (w : ℝ)) ^ 2 =
            2 * ∑ m ∈ Finset.range (w + 1), (m : ℝ) ^ 2 := by
          rw [← ih, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [sgOffset, Int.cast_sub, Int.cast_natCast]
        rw [hsucc, show 2 * (w + 1) + 1 = (2 * w + 1 + 1) + 1 from by omega,
          Finset.sum_range_succ, Finset.sum_range_succ']
        have hshift : ∑ x ∈ Finset.range (2 * w + 1), (((x + 1 : ℕ) : ℝ) - (w + 1 : ℝ)) ^ 2 =
            ∑ x ∈ Finset.range (2 * w + 1), ((x : ℝ) - (w : ℝ)) ^ 2 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          push_cast; ring
        have hrhs : ∑ m ∈ Finset.range (w + 1 + 1), (m : ℝ) ^ 2 =
            ∑ m ∈ Finset.range (w + 1), (m : ℝ) ^ 2 + ((w + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_range_succ _ (w + 1)
        rw [hshift, hih, hrhs]
        push_cast
        ring
  rw [hsum, ← mul_assoc]
  simpa [show (3 : ℝ) * 2 = 6 by norm_num] using six_mul_sum_sq_range w

/-- Centered local grid node `(sgOffset w i : ℝ) * h` of step size `h` on `Fin (2 * w + 1)`. -/
@[expose] def sgNode (h : ℝ) (w : ℕ) (i : Fin (2 * w + 1)) : ℝ := (sgOffset w i : ℝ) * h

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgNode`. -/
theorem sgNode_def (h : ℝ) (w : ℕ) (i : Fin (2 * w + 1)) :
    sgNode h w i = (sgOffset w i : ℝ) * h := rfl

/-- At zero grid spacing `h = 0`, all local stencil nodes collapse to `0`. -/
@[simp, grind =] theorem sgNode_zero_step (w : ℕ) (i : Fin (2 * w + 1)) : sgNode 0 w i = 0 := by
  simp [sgNode]

/-- The center node `i = w` of the local stencil is `0`. -/
@[simp, grind =] theorem sgNode_center (h : ℝ) (w : ℕ) : sgNode h w ⟨w, by omega⟩ = 0 := by
  simp [sgNode]

/-- Reversing the window index negates `sgNode h w`. -/
@[simp, grind =] theorem sgNode_rev (h : ℝ) (w : ℕ) (i : Fin (2 * w + 1)) :
    sgNode h w (Fin.rev i) = -sgNode h w i := by simp [sgNode]

/-- For positive grid spacing `0 < h`, `sgNode h w` is strictly monotone on `Fin (2 * w + 1)`. -/
theorem strictMono_sgNode {h : ℝ} (hh : 0 < h) (w : ℕ) : StrictMono (sgNode h w) :=
  fun _ _ hij ↦ mul_lt_mul_of_pos_right (Int.cast_lt.mpr (strictMono_sgOffset w hij)) hh

/-- For nonzero grid spacing `h ≠ 0`, `sgNode h w` is injective on `Fin (2 * w + 1)`. -/
theorem sgNode_injective {h : ℝ} (hh : h ≠ 0) (w : ℕ) : Function.Injective (sgNode h w) :=
  fun _ _ hij ↦ sgOffset_injective w (Int.cast_injective (mul_right_cancel₀ hh hij))

/-- The sum of the symmetric stencil nodes vanishes. -/
@[simp, grind =] theorem sum_sgNode (h : ℝ) (w : ℕ) : ∑ i : Fin (2 * w + 1), sgNode h w i = 0 := by
  simp [sgNode, ← Finset.sum_mul]

end WindowNodes

/-! ### 2. Local Polynomial Vandermonde, Gram Matrix, and Least-Squares Fit -/

section VandermondeAndGram

/-- The `(2 * w + 1) × (d + 1)` local monomial Vandermonde matrix `((sgNode h w i) ^ j.val)`. -/
@[expose] def sgVandermonde (h : ℝ) (w d : ℕ) : Matrix (Fin (2 * w + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ (sgNode h w i) ^ j.val

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgVandermonde`. -/
theorem sgVandermonde_def (h : ℝ) (w d : ℕ) :
    sgVandermonde h w d = Matrix.of fun i j ↦ (sgNode h w i) ^ j.val := rfl

/-- Entrywise evaluation of `PaperLib.NumericalDifferentiation.sgVandermonde`. -/
@[simp, grind =] theorem sgVandermonde_apply (h : ℝ) (w d : ℕ) (i : Fin (2 * w + 1))
    (j : Fin (d + 1)) : sgVandermonde h w d i j = (sgNode h w i) ^ j.val := rfl

/-- Evaluating `(sgVandermonde h w d).mulVec c` at `i` evaluates `∑ j, c j * t ^ j` at
`sgNode h w i`. -/
theorem sgVandermonde_mulVec_apply (h : ℝ) (w d : ℕ) (c : Fin (d + 1) → ℝ)
    (i : Fin (2 * w + 1)) :
    (sgVandermonde h w d).mulVec c i = ∑ j : Fin (d + 1), c j * (sgNode h w i) ^ j.val := by
  simp only [Matrix.mulVec, dotProduct, sgVandermonde_apply, mul_comm]

private theorem degree_sum_monomial_fin_lt {d m : ℕ} (hm : d < m) (c : Fin (d + 1) → ℝ) :
    (∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val).degree < (m : WithBot ℕ) := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe m)]
  intro j _; refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le j.val (c j)) ?_
  rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.mpr (lt_of_lt_of_le j.isLt hm)

/-- For nonzero step size `h ≠ 0` and polynomial degree `d ≤ 2 * w`, `(sgVandermonde h w d).mulVec`
is injective. -/
theorem sgVandermonde_mulVec_injective {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w) :
    Function.Injective (sgVandermonde h w d).mulVec := by
  intro c₁ c₂ heq
  let c : Fin (d + 1) → ℝ := c₁ - c₂
  have hmul : (sgVandermonde h w d).mulVec c = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
  let p : ℝ[X] := ∑ j : Fin (d + 1), Polynomial.C (c j) * Polynomial.X ^ j.val
  have hp_deg : p.degree < Fintype.card (Fin (2 * w + 1)) := by
    rw [Fintype.card_fin, Nat.cast_withBot]
    exact degree_sum_monomial_fin_lt (Nat.lt_succ_of_le hd) c
  let pSub : Polynomial.degreeLT ℝ (Fintype.card (Fin (2 * w + 1))) :=
    ⟨p, Polynomial.mem_degreeLT.mpr hp_deg⟩
  have heval : polyEvalLinearEquiv (sgNode h w) (sgNode_injective hh w) pSub =
      0 := by
    ext i; have hi := congrFun hmul i; rw [Pi.zero_apply, sgVandermonde_mulVec_apply] at hi
    simpa [pSub, p, Polynomial.eval_finsetSum] using hi
  have hp_zero : p = 0 := congrArg Subtype.val <|
    (polyEvalLinearEquiv (sgNode h w) (sgNode_injective hh w)).map_eq_zero_iff.mp
      heval
  ext j
  have hcoeff : p.coeff j.val = c j := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        ite_eq_right_iff]
      exact fun hjb ↦ absurd (Fin.ext hjb.symm) hbj
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hczero : c j = 0 := by rw [← hcoeff, hp_zero, Polynomial.coeff_zero]
  exact sub_eq_zero.mp hczero

/-- The `(d + 1) × (d + 1)` Savitzky–Golay Gram matrix
`(sgVandermonde h w d)ᵀ * sgVandermonde h w d`. -/
@[expose] def sgGram (h : ℝ) (w d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (sgVandermonde h w d)ᵀ * sgVandermonde h w d

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgGram`. -/
theorem sgGram_def (h : ℝ) (w d : ℕ) :
    sgGram h w d = (sgVandermonde h w d)ᵀ * sgVandermonde h w d := rfl

/-- Entrywise moment formula for `PaperLib.NumericalDifferentiation.sgGram`. -/
@[simp, grind =] theorem sgGram_apply (h : ℝ) (w d : ℕ) (j₁ j₂ : Fin (d + 1)) :
    sgGram h w d j₁ j₂ = ∑ i : Fin (2 * w + 1), (sgNode h w i) ^ (j₁.val + j₂.val) := by
  simp only [sgGram, Matrix.mul_apply, Matrix.transpose_apply, sgVandermonde_apply, ← pow_add]

private theorem dotProduct_sgGram_mulVec (h : ℝ) (w d : ℕ) (x : Fin (d + 1) → ℝ) :
    star x ⬝ᵥ (sgGram h w d *ᵥ x) =
      ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec x i) ^ 2 := by
  rw [star_trivial, sgGram_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  simp only [dotProduct, sq]

/-- For `h ≠ 0` and `d ≤ 2 * w`, `sgGram h w d` is strictly positive definite. -/
theorem posDef_sgGram {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w) :
    (sgGram h w d).PosDef := by
  have hHerm : (sgGram h w d).IsHermitian := by
    rw [sgGram_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.isHermitian_conjTranspose_mul_self (sgVandermonde h w d)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun x hx ↦ ?_⟩
  rw [dotProduct_sgGram_mulVec]
  have hmul_ne : (sgVandermonde h w d).mulVec x ≠ 0 := fun hzero ↦ by
    rw [← Matrix.mulVec_zero (sgVandermonde h w d)] at hzero
    exact hx (sgVandermonde_mulVec_injective hh hd hzero)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hmul_ne
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

/-- For `h ≠ 0` and `d ≤ 2 * w`, the determinant of `sgGram h w d` is a unit in `ℝ`. -/
theorem isUnit_det_sgGram {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w) :
    IsUnit (sgGram h w d).det := isUnit_iff_ne_zero.mpr (posDef_sgGram hh hd).det_pos.ne'

/-- Local least-squares polynomial coefficient vector
`(sgGram h w d)⁻¹.mulVec ((sgVandermonde h w d)ᵀ.mulVec u)` fitted to window samples `u`. -/
@[expose] noncomputable def sgPolyCoeff (h : ℝ) (w d : ℕ) (u : Fin (2 * w + 1) → ℝ) :
    Fin (d + 1) → ℝ :=
  (sgGram h w d)⁻¹.mulVec ((sgVandermonde h w d)ᵀ.mulVec u)

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgPolyCoeff`. -/
theorem sgPolyCoeff_def (h : ℝ) (w d : ℕ) (u : Fin (2 * w + 1) → ℝ) :
    sgPolyCoeff h w d u = (sgGram h w d)⁻¹.mulVec ((sgVandermonde h w d)ᵀ.mulVec u) := rfl

/-- Fitting the zero sample vector yields the zero polynomial coefficient vector. -/
@[simp, grind =] theorem sgPolyCoeff_zero (h : ℝ) (w d : ℕ) : sgPolyCoeff h w d 0 = 0 := by
  simp [sgPolyCoeff]

/-- Additivity of `sgPolyCoeff` in the local sample vector `u`. -/
theorem sgPolyCoeff_add (h : ℝ) (w d : ℕ) (u₁ u₂ : Fin (2 * w + 1) → ℝ) :
    sgPolyCoeff h w d (u₁ + u₂) = sgPolyCoeff h w d u₁ + sgPolyCoeff h w d u₂ := by
  simp [sgPolyCoeff, Matrix.mulVec_add]

/-- Scalar homogeneity of `sgPolyCoeff` in the local sample vector `u`. -/
theorem sgPolyCoeff_smul (h : ℝ) (w d : ℕ) (α : ℝ) (u : Fin (2 * w + 1) → ℝ) :
    sgPolyCoeff h w d (α • u) = α • sgPolyCoeff h w d u := by
  simp [sgPolyCoeff, Matrix.mulVec_smul]

/-- Exact recovery of polynomial coefficients when `h ≠ 0` and `d ≤ 2 * w`. -/
theorem sgPolyCoeff_mulVec_sgVandermonde {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (c : Fin (d + 1) → ℝ) : sgPolyCoeff h w d ((sgVandermonde h w d).mulVec c) = c := by
  rw [sgPolyCoeff_def, Matrix.mulVec_mulVec c (sgVandermonde h w d)ᵀ (sgVandermonde h w d),
    ← sgGram_def, Matrix.mulVec_mulVec c (sgGram h w d)⁻¹ (sgGram h w d),
    Matrix.nonsing_inv_mul _ (isUnit_det_sgGram hh hd), Matrix.one_mulVec]

/-- Normal-equation identity `(sgGram h w d).mulVec (sgPolyCoeff h w d u) = Vᵀ u` for `h ≠ 0` and
`d ≤ 2 * w`. -/
theorem sgGram_mulVec_sgPolyCoeff {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) :
    (sgGram h w d).mulVec (sgPolyCoeff h w d u) = (sgVandermonde h w d)ᵀ.mulVec u := by
  rw [sgPolyCoeff_def, Matrix.mulVec_mulVec _ (sgGram h w d) (sgGram h w d)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_det_sgGram hh hd), Matrix.one_mulVec]

/-- Pythagorean least-squares residual decomposition around `sgPolyCoeff h w d u` when `h ≠ 0` and
`d ≤ 2 * w`. -/
theorem sum_sq_sgVandermonde_mulVec_sub_eq {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) (c : Fin (d + 1) → ℝ) :
    ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec c i - u i) ^ 2 =
      ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec (sgPolyCoeff h w d u) i - u i) ^ 2 +
        ∑ i : Fin (2 * w + 1),
          ((sgVandermonde h w d).mulVec (c - sgPolyCoeff h w d u) i) ^ 2 := by
  let V := sgVandermonde h w d; let c₀ := sgPolyCoeff h w d u; let δ := c - c₀
  have horth_vec : Vᵀ.mulVec (V.mulVec c₀ - u) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec c₀ Vᵀ V, ← sgGram_def,
      sgGram_mulVec_sgPolyCoeff hh hd u, sub_self]
  have hcross : ∑ i : Fin (2 * w + 1), V.mulVec δ i * (V.mulVec c₀ i - u i) = 0 := by
    calc ∑ i : Fin (2 * w + 1), V.mulVec δ i * (V.mulVec c₀ i - u i)
        = ∑ i : Fin (2 * w + 1), ∑ j : Fin (d + 1), δ j * (V i j * (V.mulVec c₀ i - u i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (∑ j : Fin (d + 1), V i j * δ j) * (V.mulVec c₀ i - u i) = _
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin (d + 1), δ j * ∑ i : Fin (2 * w + 1), V i j * (V.mulVec c₀ i - u i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ j : Fin (d + 1), δ j * (Vᵀ.mulVec (V.mulVec c₀ - u) j) := rfl
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [congrFun horth_vec j, Pi.zero_apply, mul_zero]
  have hsplit : ∀ i : Fin (2 * w + 1),
      (V.mulVec c i - u i) ^ 2 = (V.mulVec c₀ i - u i) ^ 2 + (V.mulVec δ i) ^ 2 +
        2 * (V.mulVec δ i * (V.mulVec c₀ i - u i)) := fun i ↦ by
    have hc : V.mulVec c i = V.mulVec c₀ i + V.mulVec δ i := by
      have hadd : c = c₀ + δ := by simp [δ]
      rw [hadd, Matrix.mulVec_add, Pi.add_apply]
    rw [hc]; ring
  change ∑ i : Fin (2 * w + 1), (V.mulVec c i - u i) ^ 2 =
    ∑ i : Fin (2 * w + 1), (V.mulVec c₀ i - u i) ^ 2 + ∑ i : Fin (2 * w + 1), (V.mulVec δ i) ^ 2
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, mul_zero, add_zero]

/-- For `h ≠ 0` and `d ≤ 2 * w`, `sgPolyCoeff h w d u` globally minimizes the local least-squares
polynomial residual objective. -/
theorem sum_sq_sgPolyCoeff_le {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) (c : Fin (d + 1) → ℝ) :
    ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec (sgPolyCoeff h w d u) i - u i) ^ 2 ≤
      ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec c i - u i) ^ 2 := by
  rw [sum_sq_sgVandermonde_mulVec_sub_eq hh hd u c]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict global optimality of `sgPolyCoeff h w d u` against any distinct `c ≠ sgPolyCoeff h w d u`
when `h ≠ 0` and `d ≤ 2 * w`. -/
theorem sum_sq_sgPolyCoeff_lt_of_ne {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) {c : Fin (d + 1) → ℝ} (hc : c ≠ sgPolyCoeff h w d u) :
    ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec (sgPolyCoeff h w d u) i - u i) ^ 2 <
      ∑ i : Fin (2 * w + 1), ((sgVandermonde h w d).mulVec c i - u i) ^ 2 := by
  rw [sum_sq_sgVandermonde_mulVec_sub_eq hh hd u c]
  have hmul_ne : (sgVandermonde h w d).mulVec (c - sgPolyCoeff h w d u) ≠ 0 := fun hzero ↦ by
    rw [← Matrix.mulVec_zero (sgVandermonde h w d)] at hzero
    exact hc (sub_eq_zero.mp (sgVandermonde_mulVec_injective hh hd hzero))
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hmul_ne
  have hexcess_pos : 0 < ∑ i : Fin (2 * w + 1),
      ((sgVandermonde h w d).mulVec (c - sgPolyCoeff h w d u) i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
  linarith

/-- Characterization of `sgPolyCoeff h w d u` as the unique global minimizer of the local
least-squares objective when `h ≠ 0` and `d ≤ 2 * w`. -/
theorem eq_sgPolyCoeff_iff_forall_sum_sq_le {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) (c : Fin (d + 1) → ℝ) :
    (∀ c' : Fin (d + 1) → ℝ,
      ∑ i, ((sgVandermonde h w d).mulVec c i - u i) ^ 2 ≤
        ∑ i, ((sgVandermonde h w d).mulVec c' i - u i) ^ 2) ↔ c = sgPolyCoeff h w d u := by
  refine ⟨fun hmin ↦ ?_, fun heq ↦ heq ▸ sum_sq_sgPolyCoeff_le hh hd u⟩
  by_contra hne
  exact not_lt_of_ge (hmin (sgPolyCoeff h w d u)) (sum_sq_sgPolyCoeff_lt_of_ne hh hd u hne)

/-- Existence and uniqueness of the global minimizer `sgPolyCoeff h w d u` when `h ≠ 0` and
`d ≤ 2 * w`. -/
theorem existsUnique_sgPolyCoeff_minimizer {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    (u : Fin (2 * w + 1) → ℝ) : ∃! c : Fin (d + 1) → ℝ, ∀ c' : Fin (d + 1) → ℝ,
      ∑ i, ((sgVandermonde h w d).mulVec c i - u i) ^ 2 ≤
        ∑ i, ((sgVandermonde h w d).mulVec c' i - u i) ^ 2 :=
  ⟨sgPolyCoeff h w d u, sum_sq_sgPolyCoeff_le hh hd u,
    fun c hc ↦ (eq_sgPolyCoeff_iff_forall_sum_sq_le hh hd u c).mp hc⟩

end VandermondeAndGram

/-! ### 3. Savitzky–Golay FIR Stencils, Sliding/Clamped Operators, and Exactness -/

section StencilsAndOperators

/-- Savitzky–Golay FIR stencil weight vector of half-width `w`, polynomial degree `d`, step size
`h`, and derivative order `s` (`0` when `d < s`). -/
@[expose] noncomputable def sgStencilWeight (h : ℝ) (w d s : ℕ) : Fin (2 * w + 1) → ℝ :=
  if hs : s ≤ d then fun i ↦ (s.factorial : ℝ) *
    ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) ⟨s, Nat.lt_succ_of_le hs⟩ i else 0

/-- Definitional formula for `PaperLib.NumericalDifferentiation.sgStencilWeight`. -/
theorem sgStencilWeight_def (h : ℝ) (w d s : ℕ) :
    sgStencilWeight h w d s = if hs : s ≤ d then fun i ↦ (s.factorial : ℝ) *
      ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) ⟨s, Nat.lt_succ_of_le hs⟩ i else 0 := rfl

/-- Evaluation of `sgStencilWeight h w d s i` when `s ≤ d`. -/
theorem sgStencilWeight_apply_of_le (h : ℝ) (w : ℕ) {d s : ℕ} (hs : s ≤ d)
    (i : Fin (2 * w + 1)) : sgStencilWeight h w d s i = (s.factorial : ℝ) *
      ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) ⟨s, Nat.lt_succ_of_le hs⟩ i := by
  simp [sgStencilWeight, hs]

/-- For derivative orders exceeding the polynomial degree (`d < s`), `sgStencilWeight` vanishes. -/
@[simp, grind =] theorem sgStencilWeight_of_gt (h : ℝ) (w : ℕ) {d s : ℕ} (hs : d < s) :
    sgStencilWeight h w d s = 0 := by simp [sgStencilWeight, Nat.not_le_of_gt hs]

/-- Inner product of `sgStencilWeight h w d s` (`s ≤ d`) with `u` extracts `s! * c_s(u)`. -/
theorem sum_sgStencilWeight_mul_eq_sgPolyCoeff (h : ℝ) (w : ℕ) {d s : ℕ} (hs : s ≤ d)
    (u : Fin (2 * w + 1) → ℝ) : ∑ i, sgStencilWeight h w d s i * u i =
      (s.factorial : ℝ) * sgPolyCoeff h w d u ⟨s, Nat.lt_succ_of_le hs⟩ := by
  simp only [sgStencilWeight_apply_of_le h w hs, mul_assoc, ← Finset.mul_sum]
  congr 1; rw [sgPolyCoeff_def, Matrix.mulVec_mulVec]; rfl

/-- Discrete polynomial moment conditions for `sgStencilWeight` when `h ≠ 0`, `s ≤ d`, and
`d ≤ 2 * w`. -/
theorem sum_sgStencilWeight_mul_sgNode_pow {h : ℝ} (hh : h ≠ 0) {w d s : ℕ} (hs : s ≤ d)
    (hd : d ≤ 2 * w) (j : Fin (d + 1)) :
    ∑ i, sgStencilWeight h w d s i * (sgNode h w i) ^ j.val =
      if s = j.val then (s.factorial : ℝ) else 0 := by
  let e : Fin (d + 1) → ℝ := Pi.single j 1
  have hvand : ∀ i, (sgNode h w i) ^ j.val = (sgVandermonde h w d).mulVec e i := fun i ↦ by
    rw [sgVandermonde_mulVec_apply, Finset.sum_eq_single j]
    · simp [e]
    · intro b _ hbj; simp [e, Pi.single_eq_of_ne hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc ∑ i, sgStencilWeight h w d s i * (sgNode h w i) ^ j.val
      = ∑ i, sgStencilWeight h w d s i * ((sgVandermonde h w d).mulVec e i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hvand i]
    _ = (s.factorial : ℝ) *
          sgPolyCoeff h w d ((sgVandermonde h w d).mulVec e) ⟨s, Nat.lt_succ_of_le hs⟩ :=
        sum_sgStencilWeight_mul_eq_sgPolyCoeff h w hs _
    _ = (s.factorial : ℝ) * e ⟨s, Nat.lt_succ_of_le hs⟩ := by
        rw [sgPolyCoeff_mulVec_sgVandermonde hh hd]
    _ = if s = j.val then (s.factorial : ℝ) else 0 := by
        dsimp only [e]; by_cases hsj : (⟨s, Nat.lt_succ_of_le hs⟩ : Fin (d + 1)) = j
        · subst hsj; simp
        · simp [Pi.single_eq_of_ne hsj, show s ≠ j.val from fun hEq ↦ hsj (Fin.ext hEq)]

/-- Partition of unity for the Savitzky–Golay smoothing stencil (`s = 0`) when `h ≠ 0` and
`d ≤ 2 * w`. -/
theorem sum_sgStencilWeight_zero {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w) :
    ∑ i, sgStencilWeight h w d 0 i = 1 := by
  simpa using sum_sgStencilWeight_mul_sgNode_pow hh (Nat.zero_le d) hd ⟨0, Nat.zero_lt_succ d⟩

/-- Zero-sum property of every Savitzky–Golay derivative stencil (`1 ≤ s`) when `h ≠ 0` and
`d ≤ 2 * w`. -/
theorem sum_sgStencilWeight_eq_zero_of_pos {h : ℝ} (hh : h ≠ 0) {w d s : ℕ} (hs_pos : 1 ≤ s)
    (hd : d ≤ 2 * w) : ∑ i, sgStencilWeight h w d s i = 0 := by
  by_cases hs : s ≤ d
  · simpa [show s ≠ 0 by omega] using
      sum_sgStencilWeight_mul_sgNode_pow hh hs hd ⟨0, Nat.zero_lt_succ d⟩
  · simp [sgStencilWeight_of_gt h w (Nat.lt_of_not_ge hs)]

/-- Interior sliding Savitzky–Golay operator mapping `m + 2 * w` uniform grid samples to the `m`
interior derivative or smoothing estimates. -/
@[expose] noncomputable def savitzkyGolaySlide (h : ℝ) (w d s : ℕ) {m : ℕ}
    (y : Fin (m + 2 * w) → ℝ) : Fin m → ℝ :=
  fun k ↦ ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * y ⟨k.val + i.val, by omega⟩

/-- Definitional formula for `PaperLib.NumericalDifferentiation.savitzkyGolaySlide`. -/
theorem savitzkyGolaySlide_def (h : ℝ) (w d s : ℕ) {m : ℕ} (y : Fin (m + 2 * w) → ℝ) :
    savitzkyGolaySlide h w d s y =
      fun k ↦ ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * y ⟨k.val + i.val, by omega⟩ := rfl

/-- Pointwise evaluation of `PaperLib.NumericalDifferentiation.savitzkyGolaySlide`. -/
@[grind =] theorem savitzkyGolaySlide_apply (h : ℝ) (w d s : ℕ) {m : ℕ}
    (y : Fin (m + 2 * w) → ℝ) (k : Fin m) : savitzkyGolaySlide h w d s y k =
      ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * y ⟨k.val + i.val, by omega⟩ := rfl

/-- Additivity of `savitzkyGolaySlide` in `y`. -/
theorem savitzkyGolaySlide_add (h : ℝ) (w d s : ℕ) {m : ℕ} (y₁ y₂ : Fin (m + 2 * w) → ℝ) :
    savitzkyGolaySlide h w d s (y₁ + y₂) =
      savitzkyGolaySlide h w d s y₁ + savitzkyGolaySlide h w d s y₂ := by
  ext; simp only [savitzkyGolaySlide_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `savitzkyGolaySlide` in `y`. -/
theorem savitzkyGolaySlide_smul (h : ℝ) (w d s : ℕ) {m : ℕ} (α : ℝ) (y : Fin (m + 2 * w) → ℝ) :
    savitzkyGolaySlide h w d s (α • y) = α • savitzkyGolaySlide h w d s y := by
  ext k; simp only [savitzkyGolaySlide_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Endpoint-clamped grid index clamping `k + i - w` onto `Fin (n + 1)`. -/
@[expose] def clampGridIndex (n w k i : ℕ) : Fin (n + 1) :=
  ⟨if k + i ≤ w then 0 else min n (k + i - w), by split_ifs <;> omega⟩

/-- Definitional formula for `PaperLib.NumericalDifferentiation.clampGridIndex`. -/
theorem clampGridIndex_def (n w k i : ℕ) : clampGridIndex n w k i =
    ⟨if k + i ≤ w then 0 else min n (k + i - w), by split_ifs <;> omega⟩ := rfl

/-- Underlying natural-number value of `PaperLib.NumericalDifferentiation.clampGridIndex`. -/
@[simp, grind =] theorem val_clampGridIndex (n w k i : ℕ) :
    (clampGridIndex n w k i).val = if k + i ≤ w then 0 else min n (k + i - w) := rfl

/-- At interior indices `w ≤ k` and `k + w ≤ n`, `clampGridIndex` equals `k - w + i.val`. -/
theorem clampGridIndex_eq_of_interior {n w k : ℕ} (hk₁ : w ≤ k) (hk₂ : k + w ≤ n)
    (i : Fin (2 * w + 1)) : clampGridIndex n w k i.val = ⟨k - w + i.val, by omega⟩ := by
  ext; simp only [val_clampGridIndex]; split_ifs <;> omega

/-- Endpoint-clamped Savitzky–Golay operator preserving the full grid dimension `Fin (n + 1)`. -/
@[expose] noncomputable def savitzkyGolayClamped (h : ℝ) (w d s : ℕ) {n : ℕ}
    (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * y (clampGridIndex n w k.val i.val)

/-- Definitional formula for `PaperLib.NumericalDifferentiation.savitzkyGolayClamped`. -/
theorem savitzkyGolayClamped_def (h : ℝ) (w d s : ℕ) {n : ℕ} (y : Fin (n + 1) → ℝ) :
    savitzkyGolayClamped h w d s y = fun k ↦ ∑ i : Fin (2 * w + 1),
      sgStencilWeight h w d s i * y (clampGridIndex n w k.val i.val) := rfl

/-- Pointwise evaluation of `PaperLib.NumericalDifferentiation.savitzkyGolayClamped`. -/
@[grind =] theorem savitzkyGolayClamped_apply (h : ℝ) (w d s : ℕ) {n : ℕ}
    (y : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : savitzkyGolayClamped h w d s y k =
      ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * y (clampGridIndex n w k.val i.val) := rfl

/-- Additivity of `savitzkyGolayClamped` in `y`. -/
theorem savitzkyGolayClamped_add (h : ℝ) (w d s : ℕ) {n : ℕ} (y₁ y₂ : Fin (n + 1) → ℝ) :
    savitzkyGolayClamped h w d s (y₁ + y₂) =
      savitzkyGolayClamped h w d s y₁ + savitzkyGolayClamped h w d s y₂ := by
  ext; simp only [savitzkyGolayClamped_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `savitzkyGolayClamped` in `y`. -/
theorem savitzkyGolayClamped_smul (h : ℝ) (w d s : ℕ) {n : ℕ} (α : ℝ) (y : Fin (n + 1) → ℝ) :
    savitzkyGolayClamped h w d s (α • y) = α • savitzkyGolayClamped h w d s y := by
  ext k; simp only [savitzkyGolayClamped_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Interior agreement between `savitzkyGolayClamped` and `savitzkyGolaySlide` when `w ≤ k.val`
and `k.val + w ≤ n`. -/
theorem savitzkyGolayClamped_eq_savitzkyGolaySlide (h : ℝ) (w d s : ℕ) {n : ℕ}
    (y : Fin (n + 1) → ℝ) {k : Fin (n + 1)} (hk₁ : w ≤ k.val) (hk₂ : k.val + w ≤ n) :
    savitzkyGolayClamped h w d s y k = savitzkyGolaySlide h w d s (m := n + 1 - 2 * w)
      (fun r ↦ y ⟨r.val, by omega⟩) ⟨k.val - w, by omega⟩ :=
  Finset.sum_congr rfl fun i _ ↦ by rw [clampGridIndex_eq_of_interior hk₁ hk₂ i]

/-- **Local Exact Polynomial Reproduction Theorem**: for `h ≠ 0`, `s ≤ d`, `d ≤ 2 * w`, any
polynomial function `P : ℝ → ℝ` with `P t = ∑ j : Fin (d + 1), a j * t ^ j.val`, and any
center point `t₀ : ℝ`,
`∑ i, sgStencilWeight h w d s i * P (t₀ + sgNode h w i) = iteratedDeriv s P t₀`. -/
theorem sum_sgStencilWeight_mul_poly_eq_iteratedDeriv {h : ℝ} (hh : h ≠ 0) {w d s : ℕ}
    (hs : s ≤ d) (hd : d ≤ 2 * w) {P : ℝ → ℝ} {a : Fin (d + 1) → ℝ}
    (hP : ∀ t : ℝ, P t = ∑ j : Fin (d + 1), a j * t ^ j.val) (t₀ : ℝ) :
    ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * P (t₀ + sgNode h w i) =
      iteratedDeriv s P t₀ := by
  let p : ℝ[X] := ∑ j : Fin (d + 1), Polynomial.C (a j) * Polynomial.X ^ j.val
  have hp_eval : ∀ t : ℝ, P t = p.eval t := fun t ↦ by
    rw [hP t]; simp [p, Polynomial.eval_finsetSum]
  have hp_deg : p.degree < (d + 1 : ℕ) := by
    rw [Nat.cast_withBot]; exact degree_sum_monomial_fin_lt (Nat.lt_succ_self d) a
  let c : Fin (d + 1) → ℝ :=
    fun j ↦ (j.val.factorial : ℝ)⁻¹ * (Polynomial.derivative^[j.val] p).eval t₀
  let u : Fin (2 * w + 1) → ℝ := fun i ↦ P (t₀ + sgNode h w i)
  have hu_eq : u = (sgVandermonde h w d).mulVec c := by
    ext i
    calc u i
        = p.eval (t₀ + sgNode h w i) := hp_eval (t₀ + sgNode h w i)
      _ = ∑ r ∈ Finset.range (d + 1),
            ((r.factorial : ℝ)⁻¹ * (sgNode h w i) ^ r) * (Polynomial.derivative^[r] p).eval t₀ :=
          polynomial_eval_add_eq_sum_derivative p hp_deg t₀ (sgNode h w i)
      _ = ∑ j : Fin (d + 1), c j * (sgNode h w i) ^ j.val := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
      _ = (sgVandermonde h w d).mulVec c i := (sgVandermonde_mulVec_apply h w d c i).symm
  calc ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * P (t₀ + sgNode h w i)
      = (s.factorial : ℝ) * sgPolyCoeff h w d u ⟨s, Nat.lt_succ_of_le hs⟩ :=
        sum_sgStencilWeight_mul_eq_sgPolyCoeff h w hs u
    _ = (s.factorial : ℝ) * c ⟨s, Nat.lt_succ_of_le hs⟩ := by
        rw [hu_eq, sgPolyCoeff_mulVec_sgVandermonde hh hd]
    _ = (Polynomial.derivative^[s] p).eval t₀ := by
        have hfac : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
        simp [c, mul_inv_cancel_left₀ hfac]
    _ = iteratedDeriv s P t₀ := by
        rw [← iteratedDeriv_polynomial_eval p s t₀,
          show P = fun t ↦ p.eval t from funext hp_eval]

/-- **Exact Polynomial Reproduction Theorem for Savitzky–Golay Stencils**: for `h ≠ 0`, `s ≤ d`,
`d ≤ 2 * w`, and any polynomial function `P : ℝ → ℝ` with `P t = ∑ j : Fin (d + 1), a j * t ^ j`,
sampling `y r = P ((r.val : ℝ) * h)` gives
`savitzkyGolaySlide h w d s y k = iteratedDeriv s P (((k.val + w : ℕ) : ℝ) * h)`. -/
theorem savitzkyGolaySlide_eq_iteratedDeriv_of_poly {h : ℝ} (hh : h ≠ 0) {w d s : ℕ}
    (hs : s ≤ d) (hd : d ≤ 2 * w) {P : ℝ → ℝ} {a : Fin (d + 1) → ℝ}
    (hP : ∀ t : ℝ, P t = ∑ j : Fin (d + 1), a j * t ^ j.val) {m : ℕ}
    {y : Fin (m + 2 * w) → ℝ} (hy : ∀ r : Fin (m + 2 * w), y r = P ((r.val : ℝ) * h))
    (k : Fin m) :
    savitzkyGolaySlide h w d s y k = iteratedDeriv s P (((k.val + w : ℕ) : ℝ) * h) := by
  let t₀ : ℝ := ((k.val + w : ℕ) : ℝ) * h
  have hsum : savitzkyGolaySlide h w d s y k =
      ∑ i : Fin (2 * w + 1), sgStencilWeight h w d s i * P (t₀ + sgNode h w i) := by
    rw [savitzkyGolaySlide_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hnode : ((k.val + i.val : ℕ) : ℝ) * h = t₀ + sgNode h w i := by
      simp only [t₀, sgNode, sgOffset, Nat.cast_add, Int.cast_sub, Int.cast_natCast]; ring
    rw [hy ⟨k.val + i.val, by omega⟩, hnode]
  exact hsum.trans (sum_sgStencilWeight_mul_poly_eq_iteratedDeriv hh hs hd hP t₀)

/-- Direct monomial-sum form of the Exact Polynomial Reproduction Theorem for
`savitzkyGolaySlide`. -/
theorem savitzkyGolaySlide_poly_eq_iteratedDeriv {h : ℝ} (hh : h ≠ 0) {w d s : ℕ}
    (hs : s ≤ d) (hd : d ≤ 2 * w) (a : Fin (d + 1) → ℝ) {m : ℕ} (k : Fin m) :
    savitzkyGolaySlide h w d s
        (fun r : Fin (m + 2 * w) ↦ ∑ j : Fin (d + 1), a j * ((r.val : ℝ) * h) ^ j.val) k =
      iteratedDeriv s (fun t : ℝ ↦ ∑ j : Fin (d + 1), a j * t ^ j.val)
        (((k.val + w : ℕ) : ℝ) * h) :=
  savitzkyGolaySlide_eq_iteratedDeriv_of_poly hh hs hd (fun _ ↦ rfl) (fun _ ↦ rfl) k

/-- Specialization at `s = 0`: exact local polynomial evaluation reproduction. -/
theorem savitzkyGolaySlide_zero_eq_eval_of_poly {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd : d ≤ 2 * w)
    {P : ℝ → ℝ} {a : Fin (d + 1) → ℝ} (hP : ∀ t : ℝ, P t = ∑ j : Fin (d + 1), a j * t ^ j.val)
    {m : ℕ} {y : Fin (m + 2 * w) → ℝ} (hy : ∀ r : Fin (m + 2 * w), y r = P ((r.val : ℝ) * h))
    (k : Fin m) : savitzkyGolaySlide h w d 0 y k = P (((k.val + w : ℕ) : ℝ) * h) := by
  simpa [iteratedDeriv_zero] using
    savitzkyGolaySlide_eq_iteratedDeriv_of_poly hh (Nat.zero_le d) hd hP hy k

/-- Specialization at `s = 1`: exact first-derivative `deriv P` reproduction. -/
theorem savitzkyGolaySlide_one_eq_deriv_of_poly {h : ℝ} (hh : h ≠ 0) {w d : ℕ} (hd₁ : 1 ≤ d)
    (hd : d ≤ 2 * w) {P : ℝ → ℝ} {a : Fin (d + 1) → ℝ}
    (hP : ∀ t : ℝ, P t = ∑ j : Fin (d + 1), a j * t ^ j.val) {m : ℕ} {y : Fin (m + 2 * w) → ℝ}
    (hy : ∀ r : Fin (m + 2 * w), y r = P ((r.val : ℝ) * h)) (k : Fin m) :
    savitzkyGolaySlide h w d 1 y k = deriv P (((k.val + w : ℕ) : ℝ) * h) := by
  simpa [iteratedDeriv_one] using
    savitzkyGolaySlide_eq_iteratedDeriv_of_poly hh hd₁ hd hP hy k

/-- Closed-form diagonal formula for the linear-regression Gram matrix `sgGram h w 1`. -/
theorem sgGram_one (h : ℝ) (w : ℕ) :
    sgGram h w 1 = Matrix.diagonal
      ![(2 * w + 1 : ℝ), h ^ 2 * ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2] := by
  ext a b; fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, sgGram_apply, Fin.val_zero, add_zero, pow_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero]
    push_cast; rfl
  · simp
  · simp
  · simp only [Fin.mk_one, sgGram_apply, Fin.val_one, Nat.reduceAdd, sgNode, mul_pow,
      ← Finset.sum_mul, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

private theorem inv_sgGram_one {h : ℝ} (hh : h ≠ 0) {w : ℕ} (hw : 1 ≤ w) :
    (sgGram h w 1)⁻¹ = Matrix.diagonal
      ![(2 * w + 1 : ℝ)⁻¹, (h ^ 2 * ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2)⁻¹] := by
  let S₀ : ℝ := (2 * w + 1 : ℝ); let S₂ : ℝ := ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2
  have hS₀ : S₀ ≠ 0 := by positivity
  have hh2S₂ : h ^ 2 * S₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hh) (sum_sq_sgOffset_pos hw).ne'
  refine Matrix.inv_eq_right_inv ?_
  rw [sgGram_one, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin 2 ↦ (![S₀, h ^ 2 * S₂] i) * (![S₀⁻¹, (h ^ 2 * S₂)⁻¹] i)) = 1 := by
    ext i; fin_cases i
    · exact mul_inv_cancel₀ hS₀
    · exact mul_inv_cancel₀ hh2S₂
  rw [hdiag]; simp

/-- Reflection parity of Savitzky–Golay stencil weights: for `h ≠ 0` and `d ≤ 2 * w`, reversing the
window index multiplies `sgStencilWeight h w d s` by `(-1) ^ s`. -/
theorem sgStencilWeight_rev {h : ℝ} (hh : h ≠ 0) {w d s : ℕ} (hd : d ≤ 2 * w)
    (i : Fin (2 * w + 1)) :
    sgStencilWeight h w d s (Fin.rev i) = (-1 : ℝ) ^ s * sgStencilWeight h w d s i := by
  by_cases hs : s ≤ d
  · let J : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.diagonal fun j ↦ (-1 : ℝ) ^ j.val
    have hJJ : J * J = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b
      by_cases hab : a = b
      · subst hab; simp [← pow_add, ← two_mul]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
    have hJT : Jᵀ = J := Matrix.diagonal_transpose _
    have hVJ : (sgVandermonde h w d).submatrix Fin.rev id = sgVandermonde h w d * J := by
      ext a b
      rw [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, sgVandermonde_apply,
        sgVandermonde_apply, sgNode_rev, neg_eq_neg_one_mul, mul_pow]
      ring
    have hG_conj : J * sgGram h w d * J = sgGram h w d := by
      have hsub : ((sgVandermonde h w d).submatrix Fin.rev id)ᵀ *
          (sgVandermonde h w d).submatrix Fin.rev id = sgGram h w d := by
        ext j₁ j₂
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          sgVandermonde_apply, sgGram_apply, ← pow_add]
        exact Equiv.sum_comp Fin.revPerm fun a ↦ (sgNode h w a) ^ (j₁.val + j₂.val)
      calc J * sgGram h w d * J
          = Jᵀ * (sgVandermonde h w d)ᵀ * (sgVandermonde h w d * J) := by
              rw [hJT, sgGram_def, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]
        _ = (sgVandermonde h w d * J)ᵀ * (sgVandermonde h w d * J) := by
              rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((sgVandermonde h w d).submatrix Fin.rev id)ᵀ *
              (sgVandermonde h w d).submatrix Fin.rev id := by rw [hVJ]
        _ = sgGram h w d := hsub
    have hGinv_conj : J * (sgGram h w d)⁻¹ * J = (sgGram h w d)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      calc sgGram h w d * (J * (sgGram h w d)⁻¹ * J)
          = (J * sgGram h w d * J) * (J * (sgGram h w d)⁻¹ * J) := by rw [hG_conj]
        _ = J * (sgGram h w d * (J * J) * (sgGram h w d)⁻¹) * J := by
            simp only [Matrix.mul_assoc]
        _ = J * (sgGram h w d * (sgGram h w d)⁻¹) * J := by rw [hJJ, Matrix.mul_one]
        _ = J * 1 * J := by rw [Matrix.mul_nonsing_inv _ (isUnit_det_sgGram hh hd)]
        _ = 1 := by rw [Matrix.mul_one, hJJ]
    have hGV_rev :
        ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) ⟨s, Nat.lt_succ_of_le hs⟩ (Fin.rev i) =
          (-1 : ℝ) ^ s *
            ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) ⟨s, Nat.lt_succ_of_le hs⟩ i := by
      have hcol : (((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ).submatrix id Fin.rev) =
          J * ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) := by
        calc (((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ).submatrix id Fin.rev)
            = (sgGram h w d)⁻¹ * ((sgVandermonde h w d).submatrix Fin.rev id)ᵀ := by
              ext a b; simp [Matrix.mul_apply]
          _ = (J * (sgGram h w d)⁻¹ * J) * (J * (sgVandermonde h w d)ᵀ) := by
              rw [hGinv_conj, hVJ, Matrix.transpose_mul, hJT]
          _ = J * ((sgGram h w d)⁻¹ * ((J * J) * (sgVandermonde h w d)ᵀ)) := by
              simp only [Matrix.mul_assoc]
          _ = J * ((sgGram h w d)⁻¹ * (sgVandermonde h w d)ᵀ) := by rw [hJJ, Matrix.one_mul]
      have hpt := congrFun (congrFun hcol ⟨s, Nat.lt_succ_of_le hs⟩) i
      simpa [J, Matrix.diagonal_mul] using hpt
    rw [sgStencilWeight_apply_of_le h w hs, sgStencilWeight_apply_of_le h w hs, hGV_rev]
    ring
  · have hlt : d < s := Nat.lt_of_not_ge hs
    simp [sgStencilWeight_of_gt h w hlt]

/-- **Closed-Form Linear-Regression Smoothing Stencil (`d = 1, s = 0`)**: for `1 ≤ w` and
`h ≠ 0`, `sgStencilWeight h w 1 0 i` is the uniform average `(2 * w + 1 : ℝ)⁻¹`. -/
theorem sgStencilWeight_one_zero {h : ℝ} (hh : h ≠ 0) {w : ℕ} (hw : 1 ≤ w)
    (i : Fin (2 * w + 1)) : sgStencilWeight h w 1 0 i = (2 * w + 1 : ℝ)⁻¹ := by
  rw [sgStencilWeight_apply_of_le h w (Nat.zero_le 1) i, inv_sgGram_one hh hw, Matrix.mul_apply,
    Fin.sum_univ_two]
  have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le 1)⟩ : Fin 2) = 0 := rfl
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [h0, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ h01]
  simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_mul, add_zero, Matrix.cons_val_zero,
    Matrix.transpose_apply, sgVandermonde_apply, Fin.val_zero, pow_zero, mul_one]

/-- **Closed-Form Linear-Regression Derivative Stencil (`d = 1`)**: for `1 ≤ w` and `h ≠ 0`,
`sgStencilWeight h w 1 1 i` equals `(sgOffset w i : ℝ)` divided by
`h * ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2`. -/
theorem sgStencilWeight_one_one {h : ℝ} (hh : h ≠ 0) {w : ℕ} (hw : 1 ≤ w)
    (i : Fin (2 * w + 1)) : sgStencilWeight h w 1 1 i =
      (sgOffset w i : ℝ) / (h * ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2) := by
  let S₂ : ℝ := ∑ j : Fin (2 * w + 1), (sgOffset w j : ℝ) ^ 2
  have hS₂ : S₂ ≠ 0 := (sum_sq_sgOffset_pos hw).ne'
  rw [sgStencilWeight_apply_of_le h w le_rfl i, inv_sgGram_one hh hw, Matrix.mul_apply,
    Fin.sum_univ_two]
  have h1 : (⟨1, Nat.lt_succ_of_le le_rfl⟩ : Fin 2) = 1 := rfl
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  rw [h1, Matrix.diagonal_apply_ne _ h01, Matrix.diagonal_apply_eq]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, zero_mul, zero_add, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.transpose_apply, sgVandermonde_apply, Fin.val_one, pow_one,
    sgNode_def]
  change (h ^ 2 * S₂)⁻¹ * ((sgOffset w i : ℝ) * h) = (sgOffset w i : ℝ) / (h * S₂)
  field_simp [hh, hS₂]

end StencilsAndOperators

/-! ### 4. Discrete Gaussian Kernel Smoothing and Total-Variation Diminishing Bounds -/

section DiscreteGaussianSmoothing

/-- Unnormalized discrete Gaussian kernel weight on `Fin (2 * wG + 1)` with standard deviation `σ`
(Kronecker delta at the window center `wG` when `σ = 0`). -/
@[expose] noncomputable def gaussianKernelRaw (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) : ℝ :=
  if σ = 0 then (if i.val = wG then 1 else 0)
  else Real.exp (-((sgOffset wG i : ℝ) ^ 2) / (2 * σ ^ 2))

/-- Definitional formula for `PaperLib.NumericalDifferentiation.gaussianKernelRaw`. -/
theorem gaussianKernelRaw_def (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelRaw σ wG i = if σ = 0 then (if i.val = wG then 1 else 0)
      else Real.exp (-((sgOffset wG i : ℝ) ^ 2) / (2 * σ ^ 2)) := rfl

/-- At `σ = 0`, `gaussianKernelRaw` is the Kronecker delta at `wG`. -/
@[simp, grind =] theorem gaussianKernelRaw_zero_sigma (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelRaw 0 wG i = if i.val = wG then 1 else 0 := by simp [gaussianKernelRaw]

/-- Formula for `gaussianKernelRaw σ wG i` when `σ ≠ 0`. -/
theorem gaussianKernelRaw_of_ne_zero {σ : ℝ} (hσ : σ ≠ 0) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelRaw σ wG i = Real.exp (-((sgOffset wG i : ℝ) ^ 2) / (2 * σ ^ 2)) := by
  simp [gaussianKernelRaw, hσ]

/-- At the center index `wG`, `gaussianKernelRaw σ wG` evaluates to `1`. -/
@[simp, grind =] theorem gaussianKernelRaw_center (σ : ℝ) (wG : ℕ) :
    gaussianKernelRaw σ wG ⟨wG, by omega⟩ = 1 := by
  by_cases hσ : σ = 0 <;> simp [gaussianKernelRaw, hσ]

/-- Nonnegativity of `gaussianKernelRaw` for all `σ`, `wG`, and `i`. -/
theorem gaussianKernelRaw_nonneg (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    0 ≤ gaussianKernelRaw σ wG i := by
  by_cases hσ : σ = 0
  · subst hσ; simp only [gaussianKernelRaw_zero_sigma]; split_ifs <;> positivity
  · rw [gaussianKernelRaw_of_ne_zero hσ]; exact Real.exp_nonneg _

/-- Strict positivity of `gaussianKernelRaw` whenever `σ ≠ 0`. -/
theorem gaussianKernelRaw_pos {σ : ℝ} (hσ : σ ≠ 0) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    0 < gaussianKernelRaw σ wG i := by rw [gaussianKernelRaw_of_ne_zero hσ]; exact Real.exp_pos _

/-- Reflection symmetry of `gaussianKernelRaw` under `Fin.rev`. -/
@[simp, grind =] theorem gaussianKernelRaw_rev (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelRaw σ wG (Fin.rev i) = gaussianKernelRaw σ wG i := by
  by_cases hσ : σ = 0
  · subst hσ; simp only [gaussianKernelRaw_zero_sigma, Fin.val_rev]
    have heq : (2 * wG - i.val = wG) ↔ (i.val = wG) := by omega
    simp [heq]
  · simp [gaussianKernelRaw_of_ne_zero hσ]

/-- At `σ = 0`, the unnormalized Gaussian kernel sums to `1`. -/
@[grind =] theorem sum_gaussianKernelRaw_zero_sigma (wG : ℕ) :
    ∑ j : Fin (2 * wG + 1), gaussianKernelRaw 0 wG j = 1 := by
  let c : Fin (2 * wG + 1) := ⟨wG, by omega⟩
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro j _ hj; simp [show j.val ≠ wG from fun h ↦ hj (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ c) hmem

/-- Strict positivity of the normalization denominator `∑ j, gaussianKernelRaw σ wG j`. -/
theorem sum_gaussianKernelRaw_pos (σ : ℝ) (wG : ℕ) :
    0 < ∑ j : Fin (2 * wG + 1), gaussianKernelRaw σ wG j := by
  let c : Fin (2 * wG + 1) := ⟨wG, by omega⟩
  have hc : (0 : ℝ) < gaussianKernelRaw σ wG c := by simp [c]
  exact lt_of_lt_of_le hc
    (Finset.single_le_sum (fun j _ ↦ gaussianKernelRaw_nonneg σ wG j) (Finset.mem_univ c))

/-- Normalized discrete Gaussian kernel weight on `Fin (2 * wG + 1)`. -/
@[expose] noncomputable def gaussianKernelWeight (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) : ℝ :=
  gaussianKernelRaw σ wG i / ∑ j : Fin (2 * wG + 1), gaussianKernelRaw σ wG j

/-- Definitional formula for `PaperLib.NumericalDifferentiation.gaussianKernelWeight`. -/
theorem gaussianKernelWeight_def (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelWeight σ wG i =
      gaussianKernelRaw σ wG i / ∑ j : Fin (2 * wG + 1), gaussianKernelRaw σ wG j := rfl

/-- Nonnegativity of `gaussianKernelWeight` for all `σ`, `wG`, and `i`. -/
theorem gaussianKernelWeight_nonneg (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    0 ≤ gaussianKernelWeight σ wG i :=
  div_nonneg (gaussianKernelRaw_nonneg σ wG i) (sum_gaussianKernelRaw_pos σ wG).le

/-- Strict positivity of `gaussianKernelWeight` whenever `σ ≠ 0`. -/
theorem gaussianKernelWeight_pos {σ : ℝ} (hσ : σ ≠ 0) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    0 < gaussianKernelWeight σ wG i :=
  div_pos (gaussianKernelRaw_pos hσ wG i) (sum_gaussianKernelRaw_pos σ wG)

/-- Partition of unity for `gaussianKernelWeight`. -/
@[simp, grind =] theorem sum_gaussianKernelWeight (σ : ℝ) (wG : ℕ) :
    ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i = 1 := by
  simp only [gaussianKernelWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (sum_gaussianKernelRaw_pos σ wG).ne'

/-- Reflection symmetry of `gaussianKernelWeight` under `Fin.rev`. -/
@[simp, grind =] theorem gaussianKernelWeight_rev (σ : ℝ) (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelWeight σ wG (Fin.rev i) = gaussianKernelWeight σ wG i := by
  simp [gaussianKernelWeight]

/-- At `σ = 0`, `gaussianKernelWeight 0 wG` reduces to the Kronecker delta at center `wG`. -/
@[simp, grind =] theorem gaussianKernelWeight_zero_sigma (wG : ℕ) (i : Fin (2 * wG + 1)) :
    gaussianKernelWeight 0 wG i = if i.val = wG then 1 else 0 := by
  rw [gaussianKernelWeight_def, sum_gaussianKernelRaw_zero_sigma, gaussianKernelRaw_zero_sigma,
    div_one]

/-- Vanishing first moment of `gaussianKernelWeight` against `sgOffset`. -/
@[simp] theorem sum_gaussianKernelWeight_mul_sgOffset (σ : ℝ) (wG : ℕ) :
    ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i * (sgOffset wG i : ℝ) = 0 := by
  have hrev :=
    (Equiv.sum_comp Fin.revPerm fun i ↦ gaussianKernelWeight σ wG i * (sgOffset wG i : ℝ)).symm
  simp only [Fin.revPerm_apply, gaussianKernelWeight_rev, sgOffset_rev, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib] at hrev; linarith

/-- Interior sliding discrete Gaussian smoother mapping `m + 2 * wG` samples to `m` values. -/
@[expose] noncomputable def gaussianSmoothSlide (σ : ℝ) (wG : ℕ) {m : ℕ}
    (v : Fin (m + 2 * wG) → ℝ) : Fin m → ℝ :=
  fun k ↦ ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i * v ⟨k.val + i.val, by omega⟩

/-- Definitional formula for `PaperLib.NumericalDifferentiation.gaussianSmoothSlide`. -/
theorem gaussianSmoothSlide_def (σ : ℝ) (wG : ℕ) {m : ℕ} (v : Fin (m + 2 * wG) → ℝ) :
    gaussianSmoothSlide σ wG v = fun k ↦ ∑ i : Fin (2 * wG + 1),
      gaussianKernelWeight σ wG i * v ⟨k.val + i.val, by omega⟩ := rfl

/-- Pointwise evaluation of `PaperLib.NumericalDifferentiation.gaussianSmoothSlide`. -/
@[grind =] theorem gaussianSmoothSlide_apply (σ : ℝ) (wG : ℕ) {m : ℕ}
    (v : Fin (m + 2 * wG) → ℝ) (k : Fin m) : gaussianSmoothSlide σ wG v k =
      ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i * v ⟨k.val + i.val, by omega⟩ := rfl

/-- Additivity of `gaussianSmoothSlide` in `v`. -/
theorem gaussianSmoothSlide_add (σ : ℝ) (wG : ℕ) {m : ℕ} (v₁ v₂ : Fin (m + 2 * wG) → ℝ) :
    gaussianSmoothSlide σ wG (v₁ + v₂) =
      gaussianSmoothSlide σ wG v₁ + gaussianSmoothSlide σ wG v₂ := by
  ext; simp only [gaussianSmoothSlide_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `gaussianSmoothSlide` in `v`. -/
theorem gaussianSmoothSlide_smul (σ : ℝ) (wG : ℕ) {m : ℕ} (α : ℝ) (v : Fin (m + 2 * wG) → ℝ) :
    gaussianSmoothSlide σ wG (α • v) = α • gaussianSmoothSlide σ wG v := by
  ext k; simp only [gaussianSmoothSlide_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At `σ = 0`, `gaussianSmoothSlide` evaluates `v` at the window center `k + wG`. -/
@[grind =] theorem gaussianSmoothSlide_zero_sigma (wG : ℕ) {m : ℕ}
    (v : Fin (m + 2 * wG) → ℝ) (k : Fin m) :
    gaussianSmoothSlide 0 wG v k = v ⟨k.val + wG, by omega⟩ := by
  let c : Fin (2 * wG + 1) := ⟨wG, by omega⟩
  rw [gaussianSmoothSlide_apply, Finset.sum_eq_single c]
  · simp [c]
  · intro i _ hi; simp [show i.val ≠ wG from fun h ↦ hi (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ c) hmem

/-- Constant preservation for `gaussianSmoothSlide`. -/
@[simp] theorem gaussianSmoothSlide_const (σ : ℝ) (wG : ℕ) {m : ℕ} (c : ℝ) :
    gaussianSmoothSlide σ wG (fun _ : Fin (m + 2 * wG) ↦ c) = fun _ ↦ c := by
  ext; simp [gaussianSmoothSlide_apply, ← Finset.sum_mul]

/-- Interior affine preservation for `gaussianSmoothSlide`: every affine grid profile
`r ↦ a + b * r` is reproduced identically at every interior index `k`. -/
theorem gaussianSmoothSlide_affine (σ : ℝ) (wG : ℕ) {m : ℕ} (a b : ℝ) (k : Fin m) :
    gaussianSmoothSlide σ wG (fun r : Fin (m + 2 * wG) ↦ a + b * (r.val : ℝ)) k =
      a + b * ((k.val + wG : ℕ) : ℝ) := by
  rw [gaussianSmoothSlide_apply]
  have hsplit : ∀ i : Fin (2 * wG + 1),
      gaussianKernelWeight σ wG i * (a + b * ((k.val + i.val : ℕ) : ℝ)) =
        gaussianKernelWeight σ wG i * (a + b * ((k.val + wG : ℕ) : ℝ)) +
          b * (gaussianKernelWeight σ wG i * (sgOffset wG i : ℝ)) := fun i ↦ by
    simp only [sgOffset, Nat.cast_add, Int.cast_sub, Int.cast_natCast]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_gaussianKernelWeight, sum_gaussianKernelWeight_mul_sgOffset]; ring

/-- Monotonicity of `gaussianSmoothSlide` in the sample vector `v`. -/
@[gcongr] theorem gaussianSmoothSlide_mono (σ : ℝ) (wG : ℕ) {m : ℕ}
    {v₁ v₂ : Fin (m + 2 * wG) → ℝ} (hv : v₁ ≤ v₂) :
    gaussianSmoothSlide σ wG v₁ ≤ gaussianSmoothSlide σ wG v₂ := fun k ↦
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hv ⟨k.val + i.val, by omega⟩) (gaussianKernelWeight_nonneg σ wG i)

/-- Endpoint-clamped discrete Gaussian smoother preserving the grid dimension `Fin (n + 1)`. -/
@[expose] noncomputable def gaussianSmoothClamped (σ : ℝ) (wG : ℕ) {n : ℕ}
    (v : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun k ↦ ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i * v (clampGridIndex n wG k.val i.val)

/-- Definitional formula for `PaperLib.NumericalDifferentiation.gaussianSmoothClamped`. -/
theorem gaussianSmoothClamped_def (σ : ℝ) (wG : ℕ) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    gaussianSmoothClamped σ wG v = fun k ↦ ∑ i : Fin (2 * wG + 1),
      gaussianKernelWeight σ wG i * v (clampGridIndex n wG k.val i.val) := rfl

/-- Pointwise evaluation of `PaperLib.NumericalDifferentiation.gaussianSmoothClamped`. -/
@[grind =] theorem gaussianSmoothClamped_apply (σ : ℝ) (wG : ℕ) {n : ℕ}
    (v : Fin (n + 1) → ℝ) (k : Fin (n + 1)) : gaussianSmoothClamped σ wG v k =
      ∑ i : Fin (2 * wG + 1),
        gaussianKernelWeight σ wG i * v (clampGridIndex n wG k.val i.val) := rfl

/-- Additivity of `gaussianSmoothClamped` in `v`. -/
theorem gaussianSmoothClamped_add (σ : ℝ) (wG : ℕ) {n : ℕ} (v₁ v₂ : Fin (n + 1) → ℝ) :
    gaussianSmoothClamped σ wG (v₁ + v₂) =
      gaussianSmoothClamped σ wG v₁ + gaussianSmoothClamped σ wG v₂ := by
  ext; simp only [gaussianSmoothClamped_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `gaussianSmoothClamped` in `v`. -/
theorem gaussianSmoothClamped_smul (σ : ℝ) (wG : ℕ) {n : ℕ} (α : ℝ) (v : Fin (n + 1) → ℝ) :
    gaussianSmoothClamped σ wG (α • v) = α • gaussianSmoothClamped σ wG v := by
  ext k; simp only [gaussianSmoothClamped_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- At `σ = 0`, `gaussianSmoothClamped 0 wG` is the identity operator on `Fin (n + 1) → ℝ`. -/
@[simp, grind =] theorem gaussianSmoothClamped_zero_sigma (wG : ℕ) {n : ℕ}
    (v : Fin (n + 1) → ℝ) : gaussianSmoothClamped 0 wG v = v := by
  ext k; let c : Fin (2 * wG + 1) := ⟨wG, by omega⟩
  rw [gaussianSmoothClamped_apply, Finset.sum_eq_single c]
  · have hclamp : clampGridIndex n wG k.val wG = k := by
      ext; simp only [val_clampGridIndex]; split_ifs <;> omega
    simp [c, hclamp]
  · intro i _ hi; simp [show i.val ≠ wG from fun h ↦ hi (Fin.ext h)]
  · intro hmem; exact absurd (Finset.mem_univ c) hmem

/-- Constant preservation for `gaussianSmoothClamped`. -/
@[simp] theorem gaussianSmoothClamped_const (σ : ℝ) (wG : ℕ) {n : ℕ} (c : ℝ) :
    gaussianSmoothClamped σ wG (fun _ : Fin (n + 1) ↦ c) = fun _ ↦ c := by
  ext; simp [gaussianSmoothClamped_apply, ← Finset.sum_mul]

/-- Monotonicity of `gaussianSmoothClamped` in the sample vector `v`. -/
@[gcongr] theorem gaussianSmoothClamped_mono (σ : ℝ) (wG : ℕ) {n : ℕ}
    {v₁ v₂ : Fin (n + 1) → ℝ} (hv : v₁ ≤ v₂) :
    gaussianSmoothClamped σ wG v₁ ≤ gaussianSmoothClamped σ wG v₂ := fun k ↦
  Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hv (clampGridIndex n wG k.val i.val))
      (gaussianKernelWeight_nonneg σ wG i)

private lemma abs_sum_gaussianKernelWeight_mul_sub_le (σ : ℝ) (wG : ℕ)
    (a b : Fin (2 * wG + 1) → ℝ) :
    |∑ i, gaussianKernelWeight σ wG i * a i - ∑ i, gaussianKernelWeight σ wG i * b i| ≤
      ∑ i, gaussianKernelWeight σ wG i * |a i - b i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq <| Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (gaussianKernelWeight_nonneg σ wG i)]

/-- **Total-Variation Diminishing (`TVD`) Bound for `gaussianSmoothSlide`** (on
`Fin (m + 1 + 2 * wG)`): sliding Gaussian smoothing never increases discrete total variation. -/
theorem totalVariation_gaussianSmoothSlide_le (σ : ℝ) (wG : ℕ) {m : ℕ}
    (v : Fin (m + 1 + 2 * wG) → ℝ) :
    ∑ k : Fin m, |gaussianSmoothSlide σ wG v k.castSucc - gaussianSmoothSlide σ wG v k.succ| ≤
      ∑ r : Fin (m + 2 * wG), |v (r.castSucc.cast (by omega)) - v (r.succ.cast (by omega))| := by
  have hshift : ∀ i : Fin (2 * wG + 1),
      ∑ k : Fin m, |v ⟨k.val + i.val, by omega⟩ - v ⟨k.val + 1 + i.val, by omega⟩| ≤
        ∑ r : Fin (m + 2 * wG),
          |v (r.castSucc.cast (by omega)) - v (r.succ.cast (by omega))| := fun i ↦ by
    let emb : Fin m ↪ Fin (m + 2 * wG) := ⟨fun k ↦ ⟨k.val + i.val, by omega⟩, fun k₁ k₂ heq ↦ by
      simp only [Fin.mk.injEq] at heq; ext; omega⟩
    have hrew : ∑ k : Fin m, |v ⟨k.val + i.val, by omega⟩ - v ⟨k.val + 1 + i.val, by omega⟩| =
        ∑ r ∈ Finset.univ.map emb,
          |v (r.castSucc.cast (by omega)) - v (r.succ.cast (by omega))| := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hemb : (emb k).val = k.val + i.val := rfl
      have h1 : ((emb k).castSucc.cast (by omega) : Fin (m + 1 + 2 * wG)) =
        ⟨k.val + i.val, by omega⟩ := rfl
      have h2 : ((emb k).succ.cast (by omega) : Fin (m + 1 + 2 * wG)) =
          ⟨k.val + 1 + i.val, by omega⟩ := by
        ext; simp only [Fin.val_cast, Fin.val_succ, hemb]; omega
      rw [h1, h2]
    rw [hrew]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
  calc ∑ k : Fin m, |gaussianSmoothSlide σ wG v k.castSucc - gaussianSmoothSlide σ wG v k.succ|
      ≤ ∑ k : Fin m, ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          |v ⟨k.val + i.val, by omega⟩ - v ⟨k.val + 1 + i.val, by omega⟩| :=
        Finset.sum_le_sum fun k _ ↦ abs_sum_gaussianKernelWeight_mul_sub_le σ wG _ _
    _ = ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          ∑ k : Fin m, |v ⟨k.val + i.val, by omega⟩ - v ⟨k.val + 1 + i.val, by omega⟩| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          ∑ r : Fin (m + 2 * wG), |v (r.castSucc.cast (by omega)) - v (r.succ.cast (by omega))| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hshift i) (gaussianKernelWeight_nonneg σ wG i)
    _ = ∑ r : Fin (m + 2 * wG), |v (r.castSucc.cast (by omega)) - v (r.succ.cast (by omega))| := by
        rw [← Finset.sum_mul, sum_gaussianKernelWeight, one_mul]

/-- Cast-free RHS formulation of the sliding Total-Variation Diminishing (`TVD`) bound on
`Fin (m + 2 * wG + 1)`. -/
theorem totalVariation_gaussianSmoothSlide_cast_le (σ : ℝ) (wG : ℕ) {m : ℕ}
    (v : Fin (m + 2 * wG + 1) → ℝ) :
    let v' : Fin (m + 1 + 2 * wG) → ℝ := fun r ↦ v (r.cast (by omega))
    ∑ k : Fin m, |gaussianSmoothSlide σ wG v' k.castSucc - gaussianSmoothSlide σ wG v' k.succ| ≤
      ∑ r : Fin (m + 2 * wG), |v r.castSucc - v r.succ| := by
  intro v'
  refine (totalVariation_gaussianSmoothSlide_le σ wG v').trans_eq <|
    Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (r.castSucc.cast (by omega) : Fin (m + 1 + 2 * wG)).cast (by omega) = r.castSucc := by
    ext; simp
  have h2 : (r.succ.cast (by omega) : Fin (m + 1 + 2 * wG)).cast (by omega) = r.succ := by
    ext; simp
  dsimp only [v']; rw [h1, h2]

private theorem sum_abs_sub_clampGridIndex_le (n wG i : ℕ) (v : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, |v (clampGridIndex n wG k.val i) - v (clampGridIndex n wG (k.val + 1) i)| ≤
      ∑ r : Fin n, |v r.castSucc - v r.succ| := by
  classical
  let S : Finset (Fin n) :=
    Finset.univ.filter fun k : Fin n ↦ wG ≤ k.val + i ∧ k.val + i < wG + n
  have hfilter :
      ∑ k : Fin n, |v (clampGridIndex n wG k.val i) - v (clampGridIndex n wG (k.val + 1) i)| =
        ∑ k ∈ S, |v (clampGridIndex n wG k.val i) - v (clampGridIndex n wG (k.val + 1) i)| := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hkS ↦ ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hkS
    have heq : clampGridIndex n wG k.val i = clampGridIndex n wG (k.val + 1) i := by
      ext; simp only [val_clampGridIndex]; split_ifs <;> omega
    simp [heq]
  let φ : Fin n → Fin n := fun k ↦
    if hk : wG ≤ k.val + i ∧ k.val + i < wG + n then ⟨k.val + i - wG, by omega⟩ else k
  have hinj : Set.InjOn φ S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h₁ : wG ≤ k₁.val + i ∧ k₁.val + i < wG + n := (Finset.mem_filter.mp hk₁).2
    have h₂ : wG ≤ k₂.val + i ∧ k₂.val + i < wG + n := (Finset.mem_filter.mp hk₂).2
    have hφ₁ : (φ k₁).val = k₁.val + i - wG := by simp [φ, h₁]
    have hφ₂ : (φ k₂).val = k₂.val + i - wG := by simp [φ, h₂]
    have hval : k₁.val + i - wG = k₂.val + i - wG := by
      rw [← hφ₁, ← hφ₂, congrArg Fin.val heq]
    exact Fin.ext (by linarith [Nat.sub_add_cancel h₁.1, Nat.sub_add_cancel h₂.1, hval])
  have hterm : ∀ k ∈ S,
      |v (clampGridIndex n wG k.val i) - v (clampGridIndex n wG (k.val + 1) i)| =
        |v (φ k).castSucc - v (φ k).succ| := fun k hkS ↦ by
    have hk : wG ≤ k.val + i ∧ k.val + i < wG + n := (Finset.mem_filter.mp hkS).2
    have hφ : (φ k).val = k.val + i - wG := by simp [φ, hk]
    have hc₀ : clampGridIndex n wG k.val i = (φ k).castSucc := by
      ext; simp only [val_clampGridIndex, Fin.val_castSucc, hφ]; split_ifs <;> omega
    have hc₁ : clampGridIndex n wG (k.val + 1) i = (φ k).succ := by
      ext; simp only [val_clampGridIndex, Fin.val_succ, hφ]; split_ifs <;> omega
    rw [hc₀, hc₁]
  rw [hfilter, Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := fun r : Fin n ↦ |v r.castSucc - v r.succ|) hinj]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- **Total-Variation Diminishing (`TVD`) Bound for `gaussianSmoothClamped`**: endpoint-clamped
discrete Gaussian smoothing never increases the total variation on `Fin (n + 1)`. -/
theorem totalVariation_gaussianSmoothClamped_le (σ : ℝ) (wG : ℕ) {n : ℕ} (v : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, |gaussianSmoothClamped σ wG v k.castSucc - gaussianSmoothClamped σ wG v k.succ| ≤
      ∑ k : Fin n, |v k.castSucc - v k.succ| := by
  calc ∑ k : Fin n,
        |gaussianSmoothClamped σ wG v k.castSucc - gaussianSmoothClamped σ wG v k.succ|
      ≤ ∑ k : Fin n, ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          |v (clampGridIndex n wG k.val i.val) - v (clampGridIndex n wG (k.val + 1) i.val)| :=
        Finset.sum_le_sum fun k _ ↦ abs_sum_gaussianKernelWeight_mul_sub_le σ wG _ _
    _ = ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          ∑ k : Fin n,
            |v (clampGridIndex n wG k.val i.val) - v (clampGridIndex n wG (k.val + 1) i.val)| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin (2 * wG + 1), gaussianKernelWeight σ wG i *
          ∑ r : Fin n, |v r.castSucc - v r.succ| :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sum_abs_sub_clampGridIndex_le n wG i.val v)
            (gaussianKernelWeight_nonneg σ wG i)
    _ = ∑ r : Fin n, |v r.castSucc - v r.succ| := by
        rw [← Finset.sum_mul, sum_gaussianKernelWeight, one_mul]

/-- **Normalized Total-Variation Diminishing (`TVD`) Bound for `gaussianSmoothClamped`**:
dividing by the grid size `n + 1` preserves the normalized discrete total variation on
`Fin (n + 1)`. -/
theorem meanTotalVariation_gaussianSmoothClamped_le (σ : ℝ) (wG : ℕ) {n : ℕ}
    (v : Fin (n + 1) → ℝ) :
    (n + 1 : ℝ)⁻¹ * ∑ k : Fin n,
        |gaussianSmoothClamped σ wG v k.castSucc - gaussianSmoothClamped σ wG v k.succ| ≤
      (n + 1 : ℝ)⁻¹ * ∑ k : Fin n, |v k.castSucc - v k.succ| :=
  mul_le_mul_of_nonneg_left (totalVariation_gaussianSmoothClamped_le σ wG v) (by positivity)

end DiscreteGaussianSmoothing

/-! ### 5. Classical Low-Order Stencils (`w = 1, d = 1` and `w = 2, d = 2`) -/

section ConcreteWitnesses

/-- Concrete 3-point (`w = 1, d = 1`) Savitzky–Golay first-derivative stencil recovering the
classical second-order central difference `![-1 / (2 * h), 0, 1 / (2 * h)]` for `h ≠ 0`. -/
theorem sgStencilWeight_fin3_one_one {h : ℝ} (hh : h ≠ 0) :
    sgStencilWeight h 1 1 1 = ![-1 / (2 * h), 0, 1 / (2 * h)] := by
  ext i; rw [sgStencilWeight_one_one hh le_rfl i]
  have hsum : ∑ j : Fin (2 * 1 + 1), (sgOffset 1 j : ℝ) ^ 2 = 2 := by
    rw [Fin.sum_univ_three]; simp only [sgOffset]; norm_num
  rw [hsum]
  have h0 : (sgOffset 1 0 : ℝ) = -1 := by simp [sgOffset]
  have h2 : (sgOffset 1 2 : ℝ) = 1 := by simp [sgOffset]
  fin_cases i
  · dsimp only; change (sgOffset 1 0 : ℝ) / (h * 2) = -1 / (2 * h); rw [h0]; ring
  · simp [sgOffset]
  · dsimp only; change (sgOffset 1 2 : ℝ) / (h * 2) = 1 / (2 * h); rw [h2]; ring

/-- Concrete 5-point (`w = 2, d = 2`) quadratic Savitzky–Golay smoothing reproduction (`s = 0`). -/
theorem savitzkyGolaySlide_quadratic_eval {h : ℝ} (hh : h ≠ 0) (a₀ a₁ a₂ : ℝ) {m : ℕ}
    (k : Fin m) :
    savitzkyGolaySlide h 2 2 0
        (fun r : Fin (m + 2 * 2) ↦
          a₀ + a₁ * ((r.val : ℝ) * h) + a₂ * ((r.val : ℝ) * h) ^ 2) k =
      a₀ + a₁ * (((k.val + 2 : ℕ) : ℝ) * h) + a₂ * (((k.val + 2 : ℕ) : ℝ) ^ 2 * h ^ 2) := by
  let P : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
  have hP : ∀ t : ℝ, P t = ∑ j : Fin 3, (![a₀, a₁, a₂] : Fin 3 → ℝ) j * t ^ j.val := fun t ↦ by
    simp [P, Fin.sum_univ_three]
  have hexact := savitzkyGolaySlide_zero_eq_eval_of_poly (w := 2) (d := 2) hh (by omega) hP
    (m := m) (y := fun r ↦ P ((r.val : ℝ) * h)) (fun _ ↦ rfl) k
  rw [hexact]; dsimp only [P]; ring

/-- Concrete 5-point (`w = 2, d = 2`) quadratic Savitzky–Golay first-derivative reproduction
(`s = 1`): sampling any quadratic `P(t) = a₀ + a₁ t + a₂ t²` on a uniform grid of step `h ≠ 0`
reproduces `P'((k + 2) h) = a₁ + 2 a₂ (k + 2) h` identically. -/
theorem savitzkyGolaySlide_quadratic_deriv {h : ℝ} (hh : h ≠ 0) (a₀ a₁ a₂ : ℝ) {m : ℕ}
    (k : Fin m) : savitzkyGolaySlide h 2 2 1
      (fun r : Fin (m + 2 * 2) ↦ a₀ + a₁ * ((r.val : ℝ) * h) + a₂ * ((r.val : ℝ) * h) ^ 2) k =
      a₁ + 2 * a₂ * (((k.val + 2 : ℕ) : ℝ) * h) := by
  let P : ℝ → ℝ := fun t ↦ a₀ + a₁ * t + a₂ * t ^ 2
  have hP : ∀ t : ℝ, P t = ∑ j : Fin 3, (![a₀, a₁, a₂] : Fin 3 → ℝ) j * t ^ j.val := fun t ↦ by
    simp [P, Fin.sum_univ_three]
  have hexact := savitzkyGolaySlide_one_eq_deriv_of_poly (w := 2) (d := 2) hh (by omega)
    (by omega) hP (m := m) (y := fun r ↦ P ((r.val : ℝ) * h)) (fun _ ↦ rfl) k
  let t₀ : ℝ := ((k.val + 2 : ℕ) : ℝ) * h
  have hderiv : HasDerivAt P (a₁ + 2 * a₂ * t₀) t₀ := by
    have h₂ : HasDerivAt (fun t : ℝ ↦ a₁ * t) (a₁ * 1) t₀ := (hasDerivAt_id t₀).const_mul a₁
    have h₃ : HasDerivAt (fun t : ℝ ↦ a₂ * t ^ 2) (a₂ * (2 * t₀ ^ (2 - 1))) t₀ :=
      (hasDerivAt_pow 2 t₀).const_mul a₂
    convert ((hasDerivAt_const t₀ a₀).add h₂).add h₃ using 1; ring
  rw [hexact, hderiv.deriv]

end ConcreteWitnesses
end PaperLib.NumericalDifferentiation

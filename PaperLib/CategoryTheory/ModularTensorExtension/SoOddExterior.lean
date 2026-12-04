/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddGeneric
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Root-of-Unity Matching and Exterior Generating Polynomial

This file establishes two key ingredients for specializing the generic $U_q(\mathfrak{so}_{2r+1})$
representation theory to the root of unity $s_0 = \exp(\pi i / (4(k + 2r - 1)))$:

1. Exact identification of `soOddRootUnit r k` powers and `soOddCharEvalUnit` evaluations with
   the Kac--Peterson twists, quantum dimensions, alcove-wall vanishing, and normalized $S$-matrix.
2. The exterior generating polynomial identity on $\Lambda^j(\mathbb{C}^{2r+1})$ ($0 \le j \le r$),
   extended by continuity to all $\theta \in \mathbb{R}^r$, yielding $\dim V(\Lambda^j) =
   \binom{2r+1}{j}$ and universal separation of the closed alcove $\overline{\mathcal{A}}$ by
   $(\chi_S, \chi_{\Lambda^0}, \dots, \chi_{\Lambda^r})$.
-/

@[expose] public section

namespace CategoryTheory

open Polynomial
open scoped Matrix Kronecker

/-! ### 1. Exact Root-of-Unity Matching -/

section RootMatching

/-- Shifted level parameter $m = k + 2r - 1$ for affine $\mathfrak{so}_{2r+1}$. -/
def soOddLevelM (r k : ℕ) : ℕ := k + 2 * r - 1

lemma soOddLevelM_def (r k : ℕ) : soOddLevelM r k = k + 2 * r - 1 := rfl

lemma soOddLevelM_pos {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) : 0 < soOddLevelM r k := by
  rw [soOddLevelM_def]; omega

lemma soOddLevelM_cast_int {r k : ℕ} (hr : 2 ≤ r) :
    (soOddLevelM r k : ℤ) = (k : ℤ) + 2 * (r : ℤ) - 1 := by
  rw [soOddLevelM_def]; omega

lemma soOddLevelM_cast_real {r k : ℕ} (hr : 2 ≤ r) :
    (soOddLevelM r k : ℝ) = (k : ℝ) + 2 * (r : ℝ) - 1 := by
  have h := soOddLevelM_cast_int (k := k) hr
  exact_mod_cast h

lemma soOddLevelM_cast_complex {r k : ℕ} (hr : 2 ≤ r) :
    (soOddLevelM r k : ℂ) = (k : ℂ) + 2 * (r : ℂ) - 1 := by
  have h := soOddLevelM_cast_int (k := k) hr
  exact_mod_cast h

/-- Root-of-unity specialization parameter $s_0 = \exp(\pi i / (4m)) \in \mathbb{C}$. -/
noncomputable def soOddRootVal (r k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (4 * (soOddLevelM r k : ℂ)))

lemma soOddRootVal_def (r k : ℕ) :
    soOddRootVal r k = Complex.exp (Real.pi * Complex.I / (4 * (soOddLevelM r k : ℂ))) := rfl

lemma soOddRootVal_ne_zero (r k : ℕ) : soOddRootVal r k ≠ 0 :=
  Complex.exp_ne_zero _

/-- Root-of-unity unit $s_0 \in \mathbb{C}^\times$. -/
noncomputable def soOddRootUnit (r k : ℕ) : ℂˣ :=
  Units.mk0 (soOddRootVal r k) (soOddRootVal_ne_zero r k)

@[simp]
lemma soOddRootUnit_val (r k : ℕ) : (soOddRootUnit r k : ℂ) = soOddRootVal r k := rfl

lemma soOddRootUnit_zpow (r k : ℕ) (n : ℤ) :
    ((soOddRootUnit r k ^ n : ℂˣ) : ℂ) =
      Complex.exp ((n : ℂ) * (Real.pi * Complex.I / (4 * (soOddLevelM r k : ℂ)))) := by
  rw [Units.val_zpow_eq_zpow_val, soOddRootUnit_val, soOddRootVal_def, ← Complex.exp_int_mul]

/-- Angular coordinate $\theta_a = \pi \mu_a / (2m)$ for root-of-unity evaluation. -/
noncomputable def soOddRootTheta (r k : ℕ) (μ : Fin r → ℤ) : Fin r → ℝ :=
  fun a ↦ Real.pi * (μ a : ℝ) / (2 * (soOddLevelM r k : ℝ))

lemma soOddRootTheta_apply (r k : ℕ) (μ : Fin r → ℤ) (a : Fin r) :
    soOddRootTheta r k μ a = Real.pi * (μ a : ℝ) / (2 * (soOddLevelM r k : ℝ)) := rfl

/-- Exact Casimir ribbon twist match at $s_0$: $s_0^{C(w)} = \theta_w^{\mathrm{KP}}$. -/
theorem soOddRootUnit_casimir {r k : ℕ} (hr : 2 ≤ r) (w : soOddAlcove r k) :
    ((soOddRootUnit r k ^ soOddCasimir r w.1 : ℂˣ) : ℂ) = soOddTwist r k w := by
  rw [soOddRootUnit_zpow, soOddTwist_def, ← soOddLevelM_cast_complex hr]
  congr 1
  have hcas : (soOddCasimir r w.1 : ℂ) =
      ∑ a : Fin r, (w.1 a : ℂ) * ((w.1 a : ℂ) + 2 * (2 * (r : ℂ) - 2 * (a.1 : ℂ) - 1)) := by
    rw [soOddCasimir_def, soOddWeightDot_apply, soOddWeightDot_apply]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [soOddTwoRho_def]
    push_cast
    ring
  rw [hcas]
  ring

/-- `soOddCharEvalUnit` at `soOddRootUnit r k` agrees with `soOddCharEval` at `soOddRootTheta`. -/
theorem soOddCharEvalUnit_root_eq_charEval (r k : ℕ) (μ : Fin r → ℤ)
    (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    soOddCharEvalUnit (soOddRootUnit r k) μ χ = soOddCharEval r (soOddRootTheta r k μ) χ := by
  induction χ using AddMonoidAlgebra.induction_on with
  | of ν =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    simp only [soOddCharEvalUnit_single, Int.cast_one, one_mul]
    have hL : (((soOddRootUnit r k ^ 2) ^ soOddWeightDot r μ ν : ℂˣ) : ℂ) =
        Complex.exp (Complex.I * ∑ a : Fin r, (ν a : ℂ) * (soOddRootTheta r k μ a : ℂ)) := by
      have hsq : ((soOddRootUnit r k ^ 2) ^ soOddWeightDot r μ ν : ℂˣ) =
          soOddRootUnit r k ^ (2 * soOddWeightDot r μ ν) := by
        rw [← zpow_natCast (soOddRootUnit r k) 2, ← zpow_mul]; simp
      rw [hsq, soOddRootUnit_zpow]
      congr 1
      rw [soOddWeightDot_apply]
      push_cast
      simp_rw [soOddRootTheta_apply]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    rw [hL]
    change _ = (AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _ (AddMonoidAlgebra.single ν (1 : ℤ)))
    simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | smul c f hf =>
    have hsm : c • f = ((c : ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ)) * f := by
      simp [zsmul_eq_mul]
    rw [hsm, map_mul, map_mul, map_intCast, map_intCast, hf]

/-- Evaluating `soOddWeylNum r ν` at `soOddRootUnit r k` gives `(2i)^r * soOddSinDet`. -/
theorem soOddCharEvalUnit_root_weylNum (r k : ℕ) (ν μ : Fin r → ℤ) :
    soOddCharEvalUnit (soOddRootUnit r k) μ (soOddWeylNum r ν) =
      (2 * Complex.I) ^ r * (soOddSinDet r (soOddLevelM r k) ν μ : ℂ) := by
  rw [soOddCharEvalUnit_root_eq_charEval, soOddCharEval_weylNum, soOddSinDet_def]
  congr 3
  ext a b
  simp only [Matrix.of_apply, soOddRootTheta_apply]
  congr 1
  ring

private lemma soOddTwiceShifted_eq_add_twoRho (r k : ℕ) (w : soOddAlcove r k) :
    soOddTwiceShifted r k w = w.1 + soOddTwoRho r := by
  ext a
  rw [soOddTwiceShifted_def, Pi.add_apply, soOddTwoRho_def]

private lemma soOddSinDet_unit_ne_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k) :
    soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) ≠ 0 := by
  have hkp := (soOddSMatrixKP_unit_pos hr hk w).ne'
  rw [soOddSMatrixKP_symm, soOddSMatrixKP_def, ← soOddLevelM_cast_real hr] at hkp
  intro h0
  apply hkp
  have hdet : Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
        (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
    rw [soOddSinDet_def]
    congr 1
    ext a b
    simp only [Matrix.of_apply, soOddTwiceShifted_eq_add_twoRho, soOddUnit_val, zero_add]
  rw [hdet, h0, mul_zero]

private lemma soOddCharEvalUnit_root_weylDen_ne_zero {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (w : soOddAlcove r k) :
    soOddCharEvalUnit (soOddRootUnit r k) (w.1 + soOddTwoRho r) (soOddWeylDen r) ≠ 0 := by
  rw [soOddWeylDen_def, soOddCharEvalUnit_root_weylNum]
  refine mul_ne_zero (pow_ne_zero r (mul_ne_zero two_ne_zero Complex.I_ne_zero)) ?_
  have hsym : soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (w.1 + soOddTwoRho r) =
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
    rw [soOddSinDet_def, soOddSinDet_def, ← Matrix.det_transpose]
    congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ring
  rw [hsym]
  exact Complex.ofReal_ne_zero.mpr (soOddSinDet_unit_ne_zero hr hk w)

/-- Quantum dimension match at $s_0$ for any alcoved character satisfying the Weyl character
formula. -/
theorem soOddCharEvalUnit_root_qdim {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w : soOddAlcove r k)
    {χ : AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : χ * soOddWeylDen r = soOddWeylNum r (w.1 + soOddTwoRho r)) :
    soOddCharEvalUnit (soOddRootUnit r k) (soOddTwoRho r) χ = (soOddQDim r k w : ℂ) := by
  have hden0 : soOddCharEvalUnit (soOddRootUnit r k) (soOddTwoRho r) (soOddWeylDen r) ≠ 0 := by
    simpa [soOddUnit_val] using soOddCharEvalUnit_root_weylDen_ne_zero hr hk (soOddUnit r k)
  apply mul_right_cancel₀ hden0
  rw [← map_mul, hχ, soOddWeylDen_def, soOddCharEvalUnit_root_weylNum,
    soOddCharEvalUnit_root_weylNum]
  have hq : soOddQDim r k w * soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) =
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
    rw [soOddQDim_def, soOddSMatrix_def, soOddSMatrixKP_symm, soOddSMatrixKP_def,
      soOddSMatrixKP_def, ← soOddLevelM_cast_real hr]
    set c : ℝ := (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) /
      (soOddLevelM r k : ℝ) ^ ((r : ℝ) / 2)
    have hc0 : c ≠ 0 := by
      have hm : (0 : ℝ) < (soOddLevelM r k : ℝ) := Nat.cast_pos.mpr (soOddLevelM_pos hr hk)
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
        (Real.rpow_pos_of_pos hm _).ne'
    have h1 : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
          (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
        soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
      rw [soOddSinDet_def]; congr 1; ext a b
      simp [soOddTwiceShifted_eq_add_twoRho]
    have h2 : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k (soOddUnit r k) a : ℝ) *
          (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
        soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) := by
      rw [soOddSinDet_def]; congr 1; ext a b
      simp [soOddTwiceShifted_eq_add_twoRho]
    rw [h1, h2]
    have hd0 : soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) ≠ 0 := by
      simpa [soOddUnit_val] using soOddSinDet_unit_ne_zero hr hk (soOddUnit r k)
    field_simp [hc0, hd0]
  have hqC : (soOddQDim r k w : ℂ) *
      (soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) : ℂ) =
      (soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) : ℂ) := by
    exact_mod_cast hq
  linear_combination -(2 * Complex.I) ^ r * hqC

/-- Boundary vanishing at $s_0$: any character whose shifted highest weight lies on the affine wall
$\mu_0 + \mu_1 = 2m$ has vanishing quantum dimension at $s_0$. -/
theorem soOddCharEvalUnit_root_wall_qdim {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) {v : Fin r → ℤ}
    (hwall : (v + soOddTwoRho r) ⟨0, by omega⟩ + (v + soOddTwoRho r) ⟨1, by omega⟩ =
      2 * (soOddLevelM r k : ℤ))
    {χ : AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : χ * soOddWeylDen r = soOddWeylNum r (v + soOddTwoRho r)) :
    soOddCharEvalUnit (soOddRootUnit r k) (soOddTwoRho r) χ = 0 := by
  have hden0 : soOddCharEvalUnit (soOddRootUnit r k) (soOddTwoRho r) (soOddWeylDen r) ≠ 0 := by
    simpa [soOddUnit_val] using soOddCharEvalUnit_root_weylDen_ne_zero hr hk (soOddUnit r k)
  apply mul_right_cancel₀ hden0
  rw [zero_mul, ← map_mul, hχ, soOddCharEvalUnit_root_weylNum]
  have hdet0 : soOddSinDet r (soOddLevelM r k) (v + soOddTwoRho r) (soOddTwoRho r) = 0 := by
    rw [soOddSinDet_def]
    have hw := soOddWall_det_eq_zero hr hk (v + soOddTwoRho r)
      (by rwa [soOddLevelM_cast_int hr] at hwall)
    convert hw using 2
    ext a b
    simp only [Matrix.of_apply, soOddTwoRho_def, soOddLevelM_cast_real hr]
    push_cast
    rfl
  rw [hdet0, Complex.ofReal_zero, mul_zero]

/-- Normalized $S$-matrix match at $s_0$: `qdim(w) * χ_v(w + 2ρ) = soOddSMatrix r k w v`. -/
theorem soOddCharEvalUnit_root_sMatrix {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (w v : soOddAlcove r k)
    {χw χv : AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hw : χw * soOddWeylDen r = soOddWeylNum r (w.1 + soOddTwoRho r))
    (hv : χv * soOddWeylDen r = soOddWeylNum r (v.1 + soOddTwoRho r)) :
    soOddCharEvalUnit (soOddRootUnit r k) (soOddTwoRho r) χw *
      soOddCharEvalUnit (soOddRootUnit r k) (w.1 + soOddTwoRho r) χv =
      (soOddSMatrix r k w v : ℂ) := by
  rw [soOddCharEvalUnit_root_qdim hr hk w hw]
  have hden0 : soOddCharEvalUnit (soOddRootUnit r k) (w.1 + soOddTwoRho r) (soOddWeylDen r) ≠ 0 :=
    soOddCharEvalUnit_root_weylDen_ne_zero hr hk w
  apply mul_right_cancel₀ hden0
  rw [mul_assoc, ← map_mul, hv, soOddWeylDen_def, soOddCharEvalUnit_root_weylNum,
    soOddCharEvalUnit_root_weylNum]
  have hsym1 : soOddSinDet r (soOddLevelM r k) (v.1 + soOddTwoRho r) (w.1 + soOddTwoRho r) =
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (v.1 + soOddTwoRho r) := by
    rw [soOddSinDet_def, soOddSinDet_def, ← Matrix.det_transpose]
    congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ring
  have hsym2 : soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (w.1 + soOddTwoRho r) =
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
    rw [soOddSinDet_def, soOddSinDet_def, ← Matrix.det_transpose]
    congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ring
  rw [hsym1, hsym2]
  have hreal : soOddQDim r k w *
      soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (v.1 + soOddTwoRho r) =
      soOddSMatrix r k w v *
        soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
    rw [soOddQDim_def, soOddSMatrix_def, soOddSMatrix_def, soOddSMatrixKP_symm r k (soOddUnit r k),
      soOddSMatrixKP_def, soOddSMatrixKP_def, soOddSMatrixKP_def, ← soOddLevelM_cast_real hr]
    set c : ℝ := (-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) /
      (soOddLevelM r k : ℝ) ^ ((r : ℝ) / 2)
    have h1 : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
          (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
        soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) := by
      rw [soOddSinDet_def]; congr 1; ext a b; simp [soOddTwiceShifted_eq_add_twoRho]
    have h2 : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k (soOddUnit r k) a : ℝ) *
          (soOddTwiceShifted r k (soOddUnit r k) b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
        soOddSinDet r (soOddLevelM r k) (soOddTwoRho r) (soOddTwoRho r) := by
      rw [soOddSinDet_def]; congr 1; ext a b; simp [soOddTwiceShifted_eq_add_twoRho]
    have h3 : Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
          (soOddTwiceShifted r k v b : ℝ) / (2 * (soOddLevelM r k : ℝ)))) =
        soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (v.1 + soOddTwoRho r) := by
      simp only [soOddSinDet_def, soOddTwiceShifted_eq_add_twoRho]
    rw [h1, h2, h3]
    ring
  have hC : (soOddQDim r k w : ℂ) *
      (soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (v.1 + soOddTwoRho r) : ℂ) =
      (soOddSMatrix r k w v : ℂ) *
        (soOddSinDet r (soOddLevelM r k) (w.1 + soOddTwoRho r) (soOddTwoRho r) : ℂ) := by
    exact_mod_cast hreal
  linear_combination (2 * Complex.I) ^ r * hC

/-- Trigonometric product formula for the spinor character `soOddSpinorChar r`. -/
theorem soOddCharEval_spinor (r : ℕ) (θ : Fin r → ℝ) :
    soOddCharEval r θ (soOddSpinorChar r) = ∏ a : Fin r, ((2 * Real.cos (θ a) : ℝ) : ℂ) := by
  rw [soOddSpinorChar_def, map_sum]
  have hterm : ∀ ε : Fin r → Bool,
      soOddCharEval r θ (AddMonoidAlgebra.single (fun a ↦ if ε a then (-1 : ℤ) else 1) 1) =
        ∏ a : Fin r, Complex.exp (Complex.I * (if ε a then (-1 : ℂ) else 1) * (θ a : ℂ)) := by
    intro ε
    change (AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _ (AddMonoidAlgebra.single _ (1 : ℤ))) = _
    simp only [AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      one_zsmul, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    cases ε a <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (a : Fin r) (b : Bool) ↦
    Complex.exp (Complex.I * (if b then (-1 : ℂ) else 1) * (θ a : ℂ)))]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos]
  have h1 : Complex.I * -1 * (θ a : ℂ) = -(θ a : ℂ) * Complex.I := by ring
  have h2 : Complex.I * (θ a : ℂ) = (θ a : ℂ) * Complex.I := by ring
  rw [h1, h2]
  ring

end RootMatching

/-! ### 2. Exterior Generating Polynomial and Universal Separation of $\overline{\mathcal{A}}$ -/

section ExteriorAndSeparation

/-- Doubled highest weight $\Lambda^j = (2, \dots, 2, 0, \dots, 0)$ of the $j$-th exterior power
representation ($0 \le j \le r$). -/
def soOddExtWt (r : ℕ) (j : Fin (r + 1)) : Fin r → ℤ :=
  fun a ↦ if a.1 < j.1 then 2 else 0

lemma soOddExtWt_apply (r : ℕ) (j : Fin (r + 1)) (a : Fin r) :
    soOddExtWt r j a = if a.1 < j.1 then 2 else 0 := rfl

lemma isSoOddDom_soOddExtWt (r : ℕ) (j : Fin (r + 1)) : IsSoOddDom r (soOddExtWt r j) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [soOddExtWt_apply]; split_ifs <;> decide
  · simp only [soOddExtWt_apply]; split_ifs <;> omega
  · simp only [soOddExtWt_apply]; have hlt : a.1 ≤ b.1 := hab; split_ifs <;> omega

/-- Monic Chebyshev-type polynomials over `ℂ` satisfying
`sin((2n + 1) θ) = sin θ * Q_n(2 cos(2 θ))` and
`Q_n(-(z + z⁻¹)) * z^n * (z + 1) = (-1)^n * (z^(2n + 1) + 1)`. -/
private noncomputable def chebOddPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 => Polynomial.X * chebOddPoly (n + 1) - chebOddPoly n

private lemma chebOddPoly_monic_and_deg :
    ∀ n : ℕ, (chebOddPoly n).Monic ∧ (chebOddPoly n).natDegree = n
  | 0 => ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
  | 1 => ⟨Polynomial.monic_X_add_C 1, Polynomial.natDegree_X_add_C 1⟩
  | n + 2 => by
    have ⟨hm1, hd1⟩ := chebOddPoly_monic_and_deg (n + 1)
    have ⟨hm0, hd0⟩ := chebOddPoly_monic_and_deg n
    have hmX : (Polynomial.X * chebOddPoly (n + 1)).Monic := Polynomial.monic_X.mul hm1
    have hdX : (Polynomial.X * chebOddPoly (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hm1.ne_zero, Polynomial.natDegree_X, hd1,
        add_comm]
    have hlt : (chebOddPoly n).degree < (Polynomial.X * chebOddPoly (n + 1)).degree := by
      rw [Polynomial.degree_eq_natDegree hm0.ne_zero, Polynomial.degree_eq_natDegree hmX.ne_zero,
        hd0, hdX]
      exact_mod_cast (by omega : n < n + 2)
    refine ⟨by simpa [chebOddPoly] using hmX.sub_of_left hlt, ?_⟩
    rw [chebOddPoly, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega), hdX]

private lemma sin_odd_mul_eq_chebOddPoly (n : ℕ) (θ : ℝ) :
    (Real.sin ((2 * (n : ℝ) + 1) * θ) : ℂ) =
      (Real.sin θ : ℂ) * (chebOddPoly n).eval ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebOddPoly]
    | 1 =>
      simp only [chebOddPoly, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one]
      have hR : Real.sin ((2 * (1 : ℝ) + 1) * θ) =
          Real.sin θ * (2 * Real.cos (2 * θ) + 1) := by
        have h3 : (2 * (1 : ℝ) + 1) * θ = 2 * θ + θ := by ring
        rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]; ring
      exact_mod_cast hR
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [chebOddPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hsumR : Real.sin ((2 * ((m + 2 : ℕ) : ℝ) + 1) * θ) +
            Real.sin ((2 * (m : ℝ) + 1) * θ) =
          2 * Real.cos (2 * θ) * Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) := by
        have ha : (2 * ((m + 2 : ℕ) : ℝ) + 1) * θ =
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ + 2 * θ := by push_cast; ring
        have hb : (2 * (m : ℝ) + 1) * θ =
            (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ - 2 * θ := by push_cast; ring
        rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
      have hsumC : (Real.sin ((2 * ((m + 2 : ℕ) : ℝ) + 1) * θ) : ℂ) +
            (Real.sin ((2 * (m : ℝ) + 1) * θ) : ℂ) =
          ((2 * Real.cos (2 * θ) : ℝ) : ℂ) *
            (Real.sin ((2 * ((m + 1 : ℕ) : ℝ) + 1) * θ) : ℂ) := by
        exact_mod_cast hsumR
      rw [h1, h0] at hsumC
      linear_combination hsumC

private lemma chebOddPoly_eval_neg_add_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (chebOddPoly n).eval (-(z + z⁻¹)) * (z ^ n * (z + 1)) =
      (-1 : ℂ) ^ n * (z ^ (2 * n + 1) + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [chebOddPoly]
    | 1 =>
      simp only [chebOddPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, pow_one]
      field_simp [hz]; ring
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [chebOddPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have hmul : -(z + z⁻¹) * (z ^ (m + 2) * (z + 1)) =
          -(z ^ 2 + 1) * (z ^ (m + 1) * (z + 1)) := by
        field_simp [hz]; ring
      have hpow : z ^ (m + 2) * (z + 1) = z ^ 2 * (z ^ m * (z + 1)) := by
        rw [pow_add]; ring
      calc (-(z + z⁻¹) * (chebOddPoly (m + 1)).eval (-(z + z⁻¹)) -
              (chebOddPoly m).eval (-(z + z⁻¹))) * (z ^ (m + 2) * (z + 1))
          = (chebOddPoly (m + 1)).eval (-(z + z⁻¹)) * (-(z + z⁻¹) * (z ^ (m + 2) * (z + 1))) -
              (chebOddPoly m).eval (-(z + z⁻¹)) * (z ^ (m + 2) * (z + 1)) := by ring
        _ = -(z ^ 2 + 1) * ((chebOddPoly (m + 1)).eval (-(z + z⁻¹)) * (z ^ (m + 1) * (z + 1))) -
              z ^ 2 * ((chebOddPoly m).eval (-(z + z⁻¹)) * (z ^ m * (z + 1))) := by
            rw [hmul, hpow]; ring
        _ = -(z ^ 2 + 1) * ((-1 : ℂ) ^ (m + 1) * (z ^ (2 * (m + 1) + 1) + 1)) -
              z ^ 2 * ((-1 : ℂ) ^ m * (z ^ (2 * m + 1) + 1)) := by rw [h1, h0]
        _ = (-1 : ℂ) ^ (m + 2) * (z ^ (2 * (m + 2) + 1) + 1) := by
            have hp1 : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
            have hp2 : (-1 : ℂ) ^ (m + 2) = (-1 : ℂ) ^ m := by
              rw [pow_add]; norm_num
            have hz1 : z ^ (2 * (m + 1) + 1) = z ^ 2 * z ^ (2 * m + 1) := by
              rw [← pow_add]; congr 1; omega
            have hz2 : z ^ (2 * (m + 2) + 1) = z ^ 4 * z ^ (2 * m + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [hp1, hp2, hz1, hz2]
            ring

private lemma fin_rev_succAbove_revPerm (r : ℕ) (j : Fin (r + 1)) (b : Fin r) :
    2 * (((Fin.rev j).succAbove (Fin.revPerm b)).1 : ℤ) + 1 =
      (soOddExtWt r j + soOddTwoRho r) b := by
  rw [Pi.add_apply, soOddExtWt_apply, soOddTwoRho_def]
  simp only [Fin.revPerm_apply, Fin.succAbove]
  by_cases hlt : (Fin.rev b).castSucc < Fin.rev j
  · simp only [hlt, ↓reduceIte, Fin.val_castSucc, Fin.val_rev]
    have hge : ¬ b.1 < j.1 := by
      have : r - (b.1 + 1) < r - j.1 := by simpa [Fin.lt_def, Fin.val_rev] using hlt
      omega
    simp only [hge, ↓reduceIte]
    omega
  · simp only [hlt, ↓reduceIte, Fin.val_succ, Fin.val_rev]
    have hlt' : b.1 < j.1 := by
      have : ¬ (r - (b.1 + 1) < r - j.1) := by simpa [Fin.lt_def, Fin.val_rev] using hlt
      omega
    simp only [hlt', ↓reduceIte]
    omega

private lemma soOddExt_gen_pointwise_of_det_ne_zero {r : ℕ}
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    (θ : Fin r → ℝ)
    (hdet : Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) ≠ 0)
    {z : ℂ} (hz : z ≠ 0) :
    ∑ j : Fin (r + 1), soOddCharEval r θ (χ j) * (z ^ j.1 + z ^ (2 * r + 1 - j.1)) =
      (1 + z) * ∏ a : Fin r, (1 + ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * z + z ^ 2) := by
  let x : Fin r → ℂ := fun a ↦ ((2 * Real.cos (2 * θ a) : ℝ) : ℂ)
  let y : ℂ := -(z + z⁻¹)
  let v : Fin (r + 1) → ℂ := Fin.snoc x y
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
    Matrix.of fun i c ↦ (chebOddPoly c.1).eval (v i)
  let P0 : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun a b ↦ (chebOddPoly b.1).eval (x a)
  let sgn : ℂ := ((Equiv.Perm.sign (Fin.revPerm (n := r)) : ℤ) : ℂ)
  have hD_fact :
      ((Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) : ℝ) : ℂ) =
      (∏ a : Fin r, (Real.sin (θ a) : ℂ)) * sgn * P0.det := by
    have hmat :
        Matrix.of (fun a b : Fin r ↦
          (Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a) : ℂ)) =
        Matrix.diagonal (fun a ↦ (Real.sin (θ a) : ℂ)) * P0.submatrix id Fin.revPerm := by
      ext a b
      simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq,
        Fin.revPerm_apply, Fin.val_rev, P0, x]
      have hcoeff :
          (2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) = (2 * ((r - (b.1 + 1) : ℕ) : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega : b.1 + 1 ≤ r)]; push_cast; ring
      rw [hcoeff, sin_odd_mul_eq_chebOddPoly]
    have hcast :
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) : ℝ) : ℂ) =
        Matrix.det (Matrix.of fun a b : Fin r ↦
          (Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a) : ℂ)) := by
      change Complex.ofRealHom (Matrix.det _) = _
      rw [RingHom.map_det]; rfl
    rw [hcast, hmat, Matrix.det_mul, Matrix.det_diagonal]
    have hsub : (P0.submatrix id Fin.revPerm).det = sgn * P0.det := by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
        Matrix.det_transpose]
    rw [hsub]; ring
  have hDC_ne : ((Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hdet
  have hsin_ne : (∏ a : Fin r, (Real.sin (θ a) : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hD_fact; exact hDC_ne hD_fact
  have hsgn_ne : sgn ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hD_fact; exact hDC_ne hD_fact
  have hP0_ne : P0.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD_fact; exact hDC_ne hD_fact
  have hminor : ∀ j : Fin (r + 1),
      (A.submatrix Fin.castSucc (Fin.rev j).succAbove).det =
        soOddCharEval r θ (χ j) * P0.det := by
    intro j
    have hNj :
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a)) : ℝ) : ℂ) =
        (∏ a : Fin r, (Real.sin (θ a) : ℂ)) * sgn *
          (A.submatrix Fin.castSucc (Fin.rev j).succAbove).det := by
      have hmat :
          Matrix.of (fun a b : Fin r ↦
            (Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a) : ℂ)) =
          Matrix.diagonal (fun a ↦ (Real.sin (θ a) : ℂ)) *
            (A.submatrix Fin.castSucc (Fin.rev j).succAbove).submatrix id Fin.revPerm := by
        ext a b
        simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.submatrix_apply, id_eq, A, v,
          Fin.snoc_castSucc]
        have hidx : (((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) =
            2 * ((((Fin.rev j).succAbove (Fin.revPerm b)).1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (fin_rev_succAbove_revPerm r j b).symm
        rw [hidx, sin_odd_mul_eq_chebOddPoly]
      have hcast :
          ((Matrix.det (Matrix.of fun a b : Fin r ↦
            Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a)) : ℝ) : ℂ) =
          Matrix.det (Matrix.of fun a b : Fin r ↦
            (Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a) : ℂ)) := by
        change Complex.ofRealHom (Matrix.det _) = _
        rw [RingHom.map_det]; rfl
      rw [hcast, hmat, Matrix.det_mul, Matrix.det_diagonal]
      have hsub : ((A.submatrix Fin.castSucc (Fin.rev j).succAbove).submatrix id Fin.revPerm).det =
          sgn * (A.submatrix Fin.castSucc (Fin.rev j).succAbove).det := by
        rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
          Matrix.det_transpose]
      rw [hsub]; ring
    have hev := congrArg (soOddCharEval r θ) (hχ j)
    rw [map_mul, soOddWeylDen_def, soOddCharEval_weylNum, soOddCharEval_weylNum] at hev
    have h2I : (2 * Complex.I : ℂ) ^ r ≠ 0 :=
      pow_ne_zero r (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    have htrD : Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((soOddTwoRho r a : ℝ) * θ b)) =
        Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) := by
      rw [← Matrix.det_transpose]
      congr 1; ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply, soOddTwoRho_def]
      push_cast; rfl
    have htrN : Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((((soOddExtWt r j + soOddTwoRho r) a : ℤ) : ℝ) * θ b)) =
        Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a)) := by
      rw [← Matrix.det_transpose]; rfl
    rw [htrD, htrN] at hev
    have hev2 : soOddCharEval r θ (χ j) *
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * θ a)) : ℝ) : ℂ) =
        ((Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((((soOddExtWt r j + soOddTwoRho r) b : ℤ) : ℝ) * θ a)) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ h2I
      linear_combination hev
    rw [hD_fact, hNj] at hev2
    apply mul_left_cancel₀ (mul_ne_zero hsin_ne hsgn_ne)
    linear_combination -hev2
  have hAdet_vand : A.det = P0.det * ∏ a : Fin r, (y - x a) := by
    have hA : A.det = (Matrix.vandermonde v).det :=
      (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
        (fun i : Fin (r + 1) ↦ chebOddPoly i.1)
        (fun i ↦ (chebOddPoly_monic_and_deg i.1).2)
        (fun i ↦ (chebOddPoly_monic_and_deg i.1).1)).symm
    have hP0 : P0.det = (Matrix.vandermonde x).det :=
      (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde x (fun i : Fin r ↦ chebOddPoly i.1)
        (fun i ↦ (chebOddPoly_monic_and_deg i.1).2)
        (fun i ↦ (chebOddPoly_monic_and_deg i.1).1)).symm
    rw [hA, hP0, Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_castSucc]
    have hlast : (∏ j ∈ Finset.Ioi (Fin.last r), (v j - v (Fin.last r))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      exact absurd (Finset.mem_Ioi.mp hj) (not_lt.mpr (Fin.le_last j))
    rw [hlast, mul_one]
    have hsplit : ∀ a : Fin r,
        (∏ j ∈ Finset.Ioi a.castSucc, (v j - v a.castSucc)) =
          (∏ b ∈ Finset.Ioi a, (x b - x a)) * (y - x a) := fun a ↦ by
      have hset : Finset.Ioi a.castSucc =
          insert (Fin.last r) ((Finset.Ioi a).image Fin.castSucc) := by
        ext j
        simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
        refine Fin.lastCases ?_ (fun b ↦ ?_) j
        · simp [Fin.castSucc_lt_last]
        · simp only [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last b).ne, false_or]
          exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨c, hc, heq⟩ ↦ (Fin.castSucc_injective r heq) ▸ hc⟩
      have hnotmem : Fin.last r ∉ (Finset.Ioi a).image Fin.castSucc := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro b _ h
        exact (Fin.castSucc_lt_last b).ne h
      rw [hset, Finset.prod_insert hnotmem,
        Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective r h)]
      simp only [v, Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
    simp_rw [hsplit, Finset.prod_mul_distrib]
  have hAdet_row : A.det =
      ∑ j : Fin (r + 1), (-1 : ℂ) ^ (r + (Fin.rev j).1) *
        (chebOddPoly (Fin.rev j).1).eval y * (soOddCharEval r θ (χ j) * P0.det) := by
    rw [Matrix.det_succ_row A (Fin.last r)]
    refine Fintype.sum_equiv (Fin.revPerm (n := r + 1)) _ _ fun j ↦ ?_
    have hsub_eq : A.submatrix (Fin.last r).succAbove j.succAbove =
        A.submatrix Fin.castSucc j.succAbove := by
      ext a b; simp [Fin.succAbove_last]
    have hmin := hminor (Fin.rev j)
    rw [Fin.rev_rev] at hmin
    rw [hsub_eq, hmin]
    simp only [Fin.revPerm_apply, Fin.rev_rev, A, v, Matrix.of_apply, Fin.snoc_last, Fin.val_last]
  have hcore :
      ∑ j : Fin (r + 1), (-1 : ℂ) ^ (r + (Fin.rev j).1) *
        (chebOddPoly (Fin.rev j).1).eval y * soOddCharEval r θ (χ j) =
      ∏ a : Fin r, (y - x a) := by
    apply mul_right_cancel₀ hP0_ne
    rw [Finset.sum_mul]
    calc ∑ j : Fin (r + 1), (-1 : ℂ) ^ (r + (Fin.rev j).1) *
            (chebOddPoly (Fin.rev j).1).eval y * soOddCharEval r θ (χ j) * P0.det
        = A.det := by rw [hAdet_row]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∏ a : Fin r, (y - x a)) * P0.det := by rw [hAdet_vand, mul_comm]
  have hmul := congrArg (fun t ↦ (-z) ^ r * (1 + z) * t) hcore
  have hR : (-z) ^ r * (1 + z) * ∏ a : Fin r, (y - x a) =
      (1 + z) * ∏ a : Fin r, (1 + x a * z + z ^ 2) := by
    have hprod : (-z) ^ r * ∏ a : Fin r, (y - x a) = ∏ a : Fin r, (1 + x a * z + z ^ 2) := by
      have hconst : (-z) ^ r = ∏ _ : Fin r, (-z) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      simp only [y]; field_simp [hz]; ring
    calc (-z) ^ r * (1 + z) * ∏ a : Fin r, (y - x a)
        = (1 + z) * ((-z) ^ r * ∏ a : Fin r, (y - x a)) := by ring
      _ = _ := by rw [hprod]
  rw [Finset.mul_sum] at hmul
  rw [← hR, ← hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcj : (Fin.rev j).1 = r - j.1 := by simp [Fin.val_rev]
  have hcheb := chebOddPoly_eval_neg_add_inv (r - j.1) hz
  have hpow_z : z ^ r = z ^ j.1 * z ^ (r - j.1) := by
    rw [← pow_add]; congr 1; omega
  have hpow_neg : (-1 : ℂ) ^ r * (-1 : ℂ) ^ (r + (r - j.1)) = (-1 : ℂ) ^ (r - j.1) := by
    rw [← pow_add, show r + (r + (r - j.1)) = 2 * r + (r - j.1) by omega, pow_add, pow_mul]
    norm_num
  have hpow_neg2 : (-1 : ℂ) ^ (r - j.1) * (-1 : ℂ) ^ (r - j.1) = 1 := by
    rw [← mul_pow]; norm_num
  have hexp : z ^ j.1 * (z ^ (2 * (r - j.1) + 1) + 1) = z ^ j.1 + z ^ (2 * r + 1 - j.1) := by
    rw [mul_add, mul_one, ← pow_add, add_comm]
    congr 2; omega
  rw [hcj]
  calc soOddCharEval r θ (χ j) * (z ^ j.1 + z ^ (2 * r + 1 - j.1))
      = soOddCharEval r θ (χ j) *
          ((-1 : ℂ) ^ (r - j.1) * ((-1 : ℂ) ^ (r - j.1) *
            (z ^ (2 * (r - j.1) + 1) + 1)) * z ^ j.1) := by
        rw [← hexp]
        calc soOddCharEval r θ (χ j) * (z ^ j.1 * (z ^ (2 * (r - j.1) + 1) + 1))
            = soOddCharEval r θ (χ j) *
                (((-1 : ℂ) ^ (r - j.1) * (-1 : ℂ) ^ (r - j.1)) *
                  (z ^ (2 * (r - j.1) + 1) + 1) * z ^ j.1) := by rw [hpow_neg2]; ring
          _ = _ := by ring
    _ = soOddCharEval r θ (χ j) *
          ((-1 : ℂ) ^ (r - j.1) *
            ((chebOddPoly (r - j.1)).eval y * (z ^ (r - j.1) * (z + 1))) * z ^ j.1) := by
        rw [← hcheb]
    _ = ((-1 : ℂ) ^ r * z ^ r) * (1 + z) *
          ((-1 : ℂ) ^ (r + (r - j.1)) * (chebOddPoly (r - j.1)).eval y *
            soOddCharEval r θ (χ j)) := by
        rw [hpow_z, ← hpow_neg]; ring
    _ = (-z) ^ r * (1 + z) *
          ((-1 : ℂ) ^ (r + (r - j.1)) * (chebOddPoly (r - j.1)).eval y *
            soOddCharEval r θ (χ j)) := by
        rw [show (-z) ^ r = (-1 : ℂ) ^ r * z ^ r by rw [← mul_pow]; simp]

private lemma exists_pos_sin_add_mul_ne_zero (d c : ℝ) (hc : c ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε → Real.sin (d + c * t) ≠ 0 := by
  by_cases hd : Real.sin d = 0
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hd
    refine ⟨Real.pi / |c|, div_pos Real.pi_pos (abs_pos.mpr hc), fun t ht0 htε hsin0 ↦ ?_⟩
    have hsin_eq : |Real.sin (d + c * t)| = Real.sin (|c| * t) := by
      have h1 : d + c * t = c * t + m * Real.pi := by linarith
      rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · rw [abs_of_neg hneg]
        have hpos' : 0 < (-c) * t := mul_pos (neg_pos.mpr hneg) ht0
        have hlt : (-c) * t < Real.pi := by
          have := (lt_div_iff₀ (abs_pos.mpr hc)).mp htε
          rwa [abs_of_neg hneg, mul_comm] at this
        have hsin_pos : 0 < Real.sin ((-c) * t) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt
        rw [show c * t = -((-c) * t) by ring, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
      · rw [abs_of_pos hpos]
        have hpos' : 0 < c * t := mul_pos hpos ht0
        have hlt : c * t < Real.pi := by
          have := (lt_div_iff₀ (abs_pos.mpr hc)).mp htε
          rwa [abs_of_pos hpos, mul_comm] at this
        exact abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hpos' hlt)
    have hpos' : 0 < |c| * t := mul_pos (abs_pos.mpr hc) ht0
    have hlt : |c| * t < Real.pi := by
      have := (lt_div_iff₀ (abs_pos.mpr hc)).mp htε
      linarith
    have hgt : 0 < Real.sin (|c| * t) := Real.sin_pos_of_pos_of_lt_pi hpos' hlt
    rw [hsin0, abs_zero] at hsin_eq
    linarith
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.sin (d + c * t)) 0 :=
      (Real.continuous_sin.comp
        (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
    have hne0 : (fun t : ℝ ↦ Real.sin (d + c * t)) 0 ≠ 0 := by simpa using hd
    have hev := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne0)
    obtain ⟨ε, hε, hball⟩ := hev
    refine ⟨ε, hε, fun t ht0 htε ↦ hball ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htε

private lemma continuous_sum_C {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_C {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_soOddCharEval (r : ℕ) (χ : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    Continuous (fun θ : Fin r → ℝ ↦ soOddCharEval r θ χ) := by
  induction χ using AddMonoidAlgebra.induction_on with
  | of ν =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
    have hfn : (fun θ : Fin r → ℝ ↦ soOddCharEval r θ (AddMonoidAlgebra.single ν (1 : ℤ))) =
        fun θ ↦ Complex.exp (Complex.I * ∑ a : Fin r, (ν a : ℂ) * (θ a : ℂ)) := by
      ext θ
      change (AddMonoidAlgebra.lift ℤ ℂ (Fin r → ℤ) _ (AddMonoidAlgebra.single ν (1 : ℤ))) = _
      simp
    rw [hfn]
    refine Complex.continuous_exp.comp (continuous_const.mul (continuous_sum_C _ _ fun a _ ↦ ?_))
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | smul c f hf =>
    have hsm : c • f = ((c : ℤ) : AddMonoidAlgebra ℤ (Fin r → ℤ)) * f := by simp [zsmul_eq_mul]
    simp_rw [hsm, map_mul, map_intCast]
    exact continuous_const.mul hf

/-- **Exterior Generating Polynomial Identity** (valid for ALL $\theta \in \mathbb{R}^r$, including
alcove walls and $\theta = 0$):
$$\sum_{j=0}^{r} \chi_{\Lambda^j}(\theta)\bigl(X^j + X^{2r+1-j}\bigr) =
  (1 + X) \prod_{a=0}^{r-1}\bigl(1 + 2\cos(2\theta_a) X + X^2\bigr) \in \mathbb{C}[X].$$ -/
theorem soOddExt_generating_poly (r : ℕ)
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    (θ : Fin r → ℝ) :
    ∑ j : Fin (r + 1), Polynomial.C (soOddCharEval r θ (χ j)) *
        (Polynomial.X ^ j.1 + Polynomial.X ^ (2 * r + 1 - j.1)) =
      (1 + Polynomial.X) *
        ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2) := by
  have hpoint : ∀ z : ℂ, z ≠ 0 →
      ∑ j : Fin (r + 1), soOddCharEval r θ (χ j) * (z ^ j.1 + z ^ (2 * r + 1 - j.1)) =
        (1 + z) * ∏ a : Fin r, (1 + ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * z + z ^ 2) := by
    intro z hz
    let γ : ℝ → Fin r → ℝ := fun t a ↦ θ a + ((a.1 : ℝ) + 1) * t
    have hγ_cont : Continuous γ :=
      continuous_pi fun a ↦ continuous_const.add (continuous_const.mul continuous_id)
    have h1 : ∀ a : Fin r, ∃ ε > 0, ∀ t, 0 < t → t < ε → Real.sin (γ t a) ≠ 0 := fun a ↦
      exists_pos_sin_add_mul_ne_zero (θ a) ((a.1 : ℝ) + 1) (by positivity)
    have h2 : ∀ p : {p : Fin r × Fin r // p.1 < p.2},
        ∃ ε > 0, ∀ t, 0 < t → t < ε → Real.sin (γ t p.1.1 - γ t p.1.2) ≠ 0 := fun p ↦ by
      have hc : (((p.1.1.1 : ℝ) + 1) - ((p.1.2.1 : ℝ) + 1)) ≠ 0 := by
        have hlt : (p.1.1.1 : ℝ) < (p.1.2.1 : ℝ) := Nat.cast_lt.mpr p.2
        linarith
      obtain ⟨ε, hε, hne⟩ := exists_pos_sin_add_mul_ne_zero (θ p.1.1 - θ p.1.2) _ hc
      refine ⟨ε, hε, fun t ht0 htε ↦ ?_⟩
      have harg : γ t p.1.1 - γ t p.1.2 =
          (θ p.1.1 - θ p.1.2) + (((p.1.1.1 : ℝ) + 1) - ((p.1.2.1 : ℝ) + 1)) * t := by
        simp only [γ]; ring
      rw [harg]; exact hne t ht0 htε
    have h3 : ∀ p : {p : Fin r × Fin r // p.1 < p.2},
        ∃ ε > 0, ∀ t, 0 < t → t < ε → Real.sin (γ t p.1.1 + γ t p.1.2) ≠ 0 := fun p ↦ by
      have hc : (((p.1.1.1 : ℝ) + 1) + ((p.1.2.1 : ℝ) + 1)) ≠ 0 := by positivity
      obtain ⟨ε, hε, hne⟩ := exists_pos_sin_add_mul_ne_zero (θ p.1.1 + θ p.1.2) _ hc
      refine ⟨ε, hε, fun t ht0 htε ↦ ?_⟩
      have harg : γ t p.1.1 + γ t p.1.2 =
          (θ p.1.1 + θ p.1.2) + (((p.1.1.1 : ℝ) + 1) + ((p.1.2.1 : ℝ) + 1)) * t := by
        simp only [γ]; ring
      rw [harg]; exact hne t ht0 htε
    let S : Finset ℝ :=
      {1} ∪ Finset.univ.image (fun a ↦ (h1 a).choose) ∪
        Finset.univ.image (fun p ↦ (h2 p).choose) ∪
        Finset.univ.image (fun p ↦ (h3 p).choose)
    have hSne : S.Nonempty := ⟨1, by simp [S]⟩
    let ε₀ : ℝ := S.min' hSne
    have hε₀_pos : 0 < ε₀ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      simp only [S, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and] at hy
      rcases hy with (((rfl | ⟨a, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
      · exact zero_lt_one
      · exact (h1 a).choose_spec.1
      · exact (h2 p).choose_spec.1
      · exact (h3 p).choose_spec.1
    have hdet_ne : ∀ t : ℝ, 0 < t → t < ε₀ →
        Matrix.det (Matrix.of fun a b : Fin r ↦
          Real.sin ((2 * (r : ℝ) - 2 * (b.1 : ℝ) - 1) * γ t a)) ≠ 0 := fun t ht0 htε ↦ by
      rw [det_sin_odd_mul_eq_prod]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_))
        (Finset.prod_ne_zero_iff.mpr fun a _ ↦ Finset.prod_ne_zero_iff.mpr fun b hb ↦ ?_)
      · have hle : ε₀ ≤ (h1 a).choose := Finset.min'_le _ _ (by simp [S])
        exact (h1 a).choose_spec.2 t ht0 (lt_of_lt_of_le htε hle)
      · let p : {p : Fin r × Fin r // p.1 < p.2} := ⟨(a, b), Finset.mem_Ioi.mp hb⟩
        have hle2 : ε₀ ≤ (h2 p).choose := Finset.min'_le _ _ (by simp [S])
        have hle3 : ε₀ ≤ (h3 p).choose := Finset.min'_le _ _ (by simp [S])
        exact mul_ne_zero ((h2 p).choose_spec.2 t ht0 (lt_of_lt_of_le htε hle2))
          ((h3 p).choose_spec.2 t ht0 (lt_of_lt_of_le htε hle3))
    let f : ℝ → ℂ := fun t ↦
      ∑ j : Fin (r + 1), soOddCharEval r (γ t) (χ j) * (z ^ j.1 + z ^ (2 * r + 1 - j.1))
    let g : ℝ → ℂ := fun t ↦
      (1 + z) * ∏ a : Fin r, (1 + ((2 * Real.cos (2 * γ t a) : ℝ) : ℂ) * z + z ^ 2)
    have hf_cont : Continuous f :=
      continuous_sum_C _ _ fun j _ ↦
        ((continuous_soOddCharEval r (χ j)).comp hγ_cont).mul continuous_const
    have hg_cont : Continuous g :=
      continuous_const.mul (continuous_prod_C _ _ fun a _ ↦
        (continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul ((continuous_apply a).comp hγ_cont))))).mul
          continuous_const)).add continuous_const)
    let seq : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (0 : ℝ)) := by
      have h1' : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq, div_eq_mul_inv] using h1'.const_mul ε₀
    have hfg_seq : ∀ n : ℕ, f (seq n) = g (seq n) := fun n ↦ by
      have hpos : 0 < seq n := div_pos hε₀_pos (by positivity)
      have hlt : seq n < ε₀ := by
        rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      exact soOddExt_gen_pointwise_of_det_ne_zero hχ (γ (seq n)) (hdet_ne (seq n) hpos hlt) hz
    have htf : Filter.Tendsto (f ∘ seq) Filter.atTop (nhds (f 0)) :=
      (hf_cont.tendsto 0).comp hseq_tend
    have htg : Filter.Tendsto (g ∘ seq) Filter.atTop (nhds (g 0)) :=
      (hg_cont.tendsto 0).comp hseq_tend
    have hfg_fun : f ∘ seq = g ∘ seq := funext hfg_seq
    have hfg0 : f 0 = g 0 := tendsto_nhds_unique htf (hfg_fun ▸ htg)
    have hγ0 : γ 0 = θ := by ext a; simp [γ]
    simpa [f, g, hγ0] using hfg0
  apply Polynomial.funext
  intro z
  have hevL : (∑ j : Fin (r + 1), Polynomial.C (soOddCharEval r θ (χ j)) *
      (Polynomial.X ^ j.1 + Polynomial.X ^ (2 * r + 1 - j.1))).eval z =
      ∑ j : Fin (r + 1), soOddCharEval r θ (χ j) * (z ^ j.1 + z ^ (2 * r + 1 - j.1)) := by
    change (Polynomial.evalRingHom z) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hevR : ((1 + Polynomial.X) *
      ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
        Polynomial.X ^ 2)).eval z =
      (1 + z) * ∏ a : Fin r, (1 + ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * z + z ^ 2) := by
    change (Polynomial.evalRingHom z) _ = _
    rw [map_mul, map_prod]
    simp
  rw [hevL, hevR]
  by_cases hz : z = 0
  · subst hz
    let seqC : ℕ → ℂ := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq : Filter.Tendsto seqC Filter.atTop (nhds (0 : ℂ)) := by
      have hR : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hC := (Complex.continuous_ofReal.tendsto 0).comp hR
      rw [Complex.ofReal_zero] at hC
      exact hC
    let fz : ℂ → ℂ := fun w ↦
      ∑ j : Fin (r + 1), soOddCharEval r θ (χ j) * (w ^ j.1 + w ^ (2 * r + 1 - j.1))
    let gz : ℂ → ℂ := fun w ↦
      (1 + w) * ∏ a : Fin r, (1 + ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * w + w ^ 2)
    have hfz : Continuous fz :=
      continuous_sum_C _ _ fun j _ ↦
        continuous_const.mul ((continuous_pow j.1).add (continuous_pow (2 * r + 1 - j.1)))
    have hgz : Continuous gz :=
      (continuous_const.add continuous_id).mul (continuous_prod_C _ _ fun a _ ↦
        (continuous_const.add (continuous_const.mul continuous_id)).add (continuous_pow 2))
    have hne : ∀ n : ℕ, seqC n ≠ 0 := fun n ↦
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))
    have heq_fun : fz ∘ seqC = gz ∘ seqC := funext fun n ↦ hpoint (seqC n) (hne n)
    have ht1 : Filter.Tendsto (fz ∘ seqC) Filter.atTop (nhds (fz 0)) := (hfz.tendsto 0).comp hseq
    have ht2 : Filter.Tendsto (gz ∘ seqC) Filter.atTop (nhds (gz 0)) := (hgz.tendsto 0).comp hseq
    exact tendsto_nhds_unique ht1 (heq_fun ▸ ht2)
  · exact hpoint z hz

/-- Extracting the coefficient of $X^1$ from `soOddExt_generating_poly` gives
$\chi_{\Lambda^1}(\theta) = 1 + \sum_{a=0}^{r-1} 2\cos(2\theta_a)$. -/
theorem soOddExt_one_eval {r : ℕ} (hr : 1 ≤ r)
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    (θ : Fin r → ℝ) :
    soOddCharEval r θ (χ ⟨1, by omega⟩) =
      1 + ∑ a : Fin r, ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) := by
  have hpoly := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (soOddExt_generating_poly r hχ θ)
  have hL : (∑ j : Fin (r + 1), Polynomial.C (soOddCharEval r θ (χ j)) *
      (Polynomial.X ^ j.1 + Polynomial.X ^ (2 * r + 1 - j.1))).coeff 1 =
      soOddCharEval r θ (χ ⟨1, by omega⟩) := by
    have hsum : (∑ j : Fin (r + 1), Polynomial.C (soOddCharEval r θ (χ j)) *
        (Polynomial.X ^ j.1 + Polynomial.X ^ (2 * r + 1 - j.1))).coeff 1 =
        ∑ j : Fin (r + 1), (Polynomial.C (soOddCharEval r θ (χ j)) *
          (Polynomial.X ^ j.1 + Polynomial.X ^ (2 * r + 1 - j.1))).coeff 1 :=
      map_sum (Polynomial.lcoeff ℂ 1) _ _
    rw [hsum, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (r + 1))]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have hne : (1 : ℕ) ≠ 2 * r := by omega
      simp [hne]
    · intro j _ hj
      have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
      have hj2 : (1 : ℕ) ≠ 2 * r + 1 - j.1 := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hj1, hj2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR_prod : ∀ s : Finset (Fin r),
      (∏ a ∈ s, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2)).coeff 0 = 1 ∧
      (∏ a ∈ s, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2)).coeff 1 = ∑ a ∈ s, ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have h0 : (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2).coeff 0 = 1 := by simp [Polynomial.coeff_X_pow]
      have h1 : (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2).coeff 1 = ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) := by
        simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
      refine ⟨by rw [Polynomial.mul_coeff_zero, h0, ih.1, mul_one], ?_⟩
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, h0, h1, ih.1, ih.2]
      ring
  have hR : ((1 + Polynomial.X) *
      ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
        Polynomial.X ^ 2)).coeff 1 =
      1 + ∑ a : Fin r, ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) := by
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, Nat.sub_self, (hR_prod Finset.univ).1, (hR_prod Finset.univ).2,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X, ite_true, one_ne_zero,
      ite_false]
    ring
  rw [hL, hR] at hpoly
  exact hpoly

/-- Evaluation of any exterior character at $\theta = 0$ equals $\binom{2r+1}{j}$. -/
theorem soOddExt_zero_eval (r : ℕ)
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    (j : Fin (r + 1)) :
    soOddCharEval r 0 (χ j) = (Nat.choose (2 * r + 1) j.1 : ℂ) := by
  have hpoly := congrArg (fun p : Polynomial ℂ ↦ p.coeff j.1) (soOddExt_generating_poly r hχ 0)
  have hL : (∑ i : Fin (r + 1), Polynomial.C (soOddCharEval r 0 (χ i)) *
      (Polynomial.X ^ i.1 + Polynomial.X ^ (2 * r + 1 - i.1))).coeff j.1 =
      soOddCharEval r 0 (χ j) := by
    have hsum : (∑ i : Fin (r + 1), Polynomial.C (soOddCharEval r 0 (χ i)) *
        (Polynomial.X ^ i.1 + Polynomial.X ^ (2 * r + 1 - i.1))).coeff j.1 =
        ∑ i : Fin (r + 1), (Polynomial.C (soOddCharEval r 0 (χ i)) *
          (Polynomial.X ^ i.1 + Polynomial.X ^ (2 * r + 1 - i.1))).coeff j.1 :=
      map_sum (Polynomial.lcoeff ℂ j.1) _ _
    rw [hsum, Finset.sum_eq_single j]
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow]
      have hne : j.1 ≠ 2 * r + 1 - j.1 := by omega
      simp [hne]
    · intro i _ hi
      have hij : j.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
      have hi2 : j.1 ≠ 2 * r + 1 - i.1 := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hij, hi2]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : ((1 + Polynomial.X) *
      ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * (0 : Fin r → ℝ) a) : ℝ) : ℂ) *
        Polynomial.X + Polynomial.X ^ 2)).coeff j.1 =
      (Nat.choose (2 * r + 1) j.1 : ℂ) := by
    have hfac : ∀ a : Fin r,
        (1 + Polynomial.C ((2 * Real.cos (2 * (0 : Fin r → ℝ) a) : ℝ) : ℂ) *
          Polynomial.X + Polynomial.X ^ 2 : Polynomial ℂ) = (Polynomial.X + 1) ^ 2 := fun a ↦ by
      simp only [Pi.zero_apply, mul_zero, Real.cos_zero, mul_one, Complex.ofReal_ofNat, map_ofNat]
      ring
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [show (1 + Polynomial.X : Polynomial ℂ) * (Polynomial.X + 1) ^ (2 * r) =
        (Polynomial.X + 1) ^ (2 * r + 1) by rw [pow_succ]; ring]
    rw [Polynomial.coeff_X_add_one_pow]
  rw [hL, hR] at hpoly
  exact hpoly

/-- Closed alcove predicate $\overline{\mathcal{A}} = \mathcal{A} \cup \partial\mathcal{A}$:
dominant weights satisfying $w_0 + w_1 \le 2k + 2$. -/
def IsSoOddBarAlcove (r k : ℕ) (w : Fin r → ℤ) : Prop :=
  IsSoOddDom r w ∧ (∀ h : 1 < r, w ⟨0, by omega⟩ + w ⟨1, h⟩ ≤ 2 * (k : ℤ) + 2)

/-- Adding any spinor weight to an alcoved weight $w \in \mathcal{A}$ stays in
$\overline{\mathcal{A}}$, and either stays in $\mathcal{A}$ or hits the affine wall
$(v + 2\rho)_0 + (v + 2\rho)_1 = 2m$. -/
lemma isSoOddBarAlcove_of_alcove_add_spinorWt {r k : ℕ} (hr : 2 ≤ r) (w : soOddAlcove r k)
    (b : Fin r → Bool) (hdom : IsSoOddDom r (w.1 + spinorWt r b)) :
    IsSoOddBarAlcove r k (w.1 + spinorWt r b) ∧
      (IsSoOddAlcove r k (w.1 + spinorWt r b) ∨
        ((w.1 + spinorWt r b) + soOddTwoRho r) ⟨0, by omega⟩ +
          ((w.1 + spinorWt r b) + soOddTwoRho r) ⟨1, by omega⟩ =
          2 * (soOddLevelM r k : ℤ)) := by
  have hw01 := w.2.2.2.2 (by omega : 1 < r)
  have hsum_le : (w.1 + spinorWt r b) ⟨0, by omega⟩ + (w.1 + spinorWt r b) ⟨1, by omega⟩ ≤
      2 * (k : ℤ) + 2 := by
    simp only [Pi.add_apply, spinorWt_apply]
    cases b ⟨0, by omega⟩ <;> cases b ⟨1, by omega⟩ <;> omega
  refine ⟨⟨hdom, fun _ ↦ hsum_le⟩, ?_⟩
  have hpar := hdom.1 ⟨0, by omega⟩ ⟨1, by omega⟩
  by_cases hle2k : (w.1 + spinorWt r b) ⟨0, by omega⟩ + (w.1 + spinorWt r b) ⟨1, by omega⟩ ≤
      2 * (k : ℤ)
  · left
    refine ⟨hdom.1, fun a ↦ ⟨hdom.2.1 a, ?_⟩, hdom.2.2, fun _ ↦ hle2k⟩
    have ha0 := hdom.2.2 ⟨0, by omega⟩ a (Nat.zero_le a.1)
    have h1ge := hdom.2.1 ⟨1, by omega⟩
    omega
  · right
    have heq : (w.1 + spinorWt r b) ⟨0, by omega⟩ + (w.1 + spinorWt r b) ⟨1, by omega⟩ =
        2 * (k : ℤ) + 2 := by omega
    simp only [Pi.add_apply] at heq
    simp only [Pi.add_apply, soOddTwoRho_def]
    rw [soOddLevelM_cast_int hr]
    omega

private lemma antitone_eq_of_map_val_eq {r : ℕ} {g h : Fin r → ℤ}
    (hg : Antitone g) (hh : Antitone h)
    (heq : Finset.univ.val.map g = Finset.univ.val.map h) : g = h := by
  have hcard : ∀ x : ℤ,
      (Finset.univ.filter fun i : Fin r ↦ x < g i).card =
        (Finset.univ.filter fun i : Fin r ↦ x < h i).card := fun x ↦ by
    have h1 : (Finset.univ.filter fun i : Fin r ↦ x < g i).card =
        ((Finset.univ.val.map g).filter (fun y ↦ x < y)).card := by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    have h2 : (Finset.univ.filter fun i : Fin r ↦ x < h i).card =
        ((Finset.univ.val.map h).filter (fun y ↦ x < y)).card := by
      rw [Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, h2, heq]
  have hiff : ∀ (f : Fin r → ℤ), Antitone f → ∀ (a : Fin r) (x : ℤ),
      x < f a ↔ a.1 < (Finset.univ.filter fun i : Fin r ↦ x < f i).card := by
    intro f hf a x
    constructor
    · intro hxa
      have hsub : (Finset.univ.filter fun i : Fin r ↦ i ≤ a) ⊆
          Finset.univ.filter fun i : Fin r ↦ x < f i := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact lt_of_lt_of_le hxa (hf hi)
      have hle := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter fun i : Fin r ↦ i ≤ a).card = a.1 + 1 := by
        have hbij : (Finset.univ.filter fun i : Fin r ↦ i ≤ a).card =
            (Finset.range (a.1 + 1)).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range]; exact Nat.lt_succ_of_le hi
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.le_of_lt_succ hn
        rw [hbij, Finset.card_range]
      omega
    · intro hlt
      by_contra hle
      push Not at hle
      have hsub : (Finset.univ.filter fun i : Fin r ↦ x < f i) ⊆
          Finset.univ.filter fun i : Fin r ↦ i < a := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hge
        push Not at hge
        exact absurd (lt_of_lt_of_le hi (hf hge)) (not_lt.mpr hle)
      have hle' := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter fun i : Fin r ↦ i < a).card = a.1 := by
        have hbij : (Finset.univ.filter fun i : Fin r ↦ i < a).card = (Finset.range a.1).card := by
          refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h) ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [Finset.mem_range]; exact hi
          · intro n hn
            rw [Finset.mem_range] at hn
            refine ⟨⟨n, by omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn
        rw [hbij, Finset.card_range]
      omega
  funext a
  have h1 := (hiff g hg a (g a - 1)).mp (by omega)
  rw [hcard] at h1
  have hga : g a - 1 < h a := (hiff h hh a (g a - 1)).mpr h1
  have h2 := (hiff h hh a (h a - 1)).mp (by omega)
  rw [← hcard] at h2
  have hha : h a - 1 < g a := (hiff g hg a (h a - 1)).mpr h2
  omega

/-- **Universal Separation of $\overline{\mathcal{A}}$**: the $r + 2$ characters
$(\chi_S, \chi_{\Lambda^0}, \dots, \chi_{\Lambda^r})$ evaluated at `soOddRootUnit r k` separate
every pair of distinct weights in $\overline{\mathcal{A}} = \mathcal{A} \cup \partial\mathcal{A}$.
-/
theorem soOddBarAlcove_separated {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    {w₁ w₂ : Fin r → ℤ} (hw₁ : IsSoOddBarAlcove r k w₁) (hw₂ : IsSoOddBarAlcove r k w₂)
    (hext : ∀ j : Fin (r + 1),
      soOddCharEvalUnit (soOddRootUnit r k) (w₁ + soOddTwoRho r) (χ j) =
        soOddCharEvalUnit (soOddRootUnit r k) (w₂ + soOddTwoRho r) (χ j))
    (hspin : soOddCharEvalUnit (soOddRootUnit r k) (w₁ + soOddTwoRho r) (soOddSpinorChar r) =
      soOddCharEvalUnit (soOddRootUnit r k) (w₂ + soOddTwoRho r) (soOddSpinorChar r)) :
    w₁ = w₂ := by
  let m : ℕ := soOddLevelM r k
  have hm_pos : 0 < m := soOddLevelM_pos hr hk
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let μ₁ : Fin r → ℤ := w₁ + soOddTwoRho r
  let μ₂ : Fin r → ℤ := w₂ + soOddTwoRho r
  let θ₁ : Fin r → ℝ := soOddRootTheta r k μ₁
  let θ₂ : Fin r → ℝ := soOddRootTheta r k μ₂
  have hpoly1 := soOddExt_generating_poly r hχ θ₁
  have hpoly2 := soOddExt_generating_poly r hχ θ₂
  have hext' : ∀ j : Fin (r + 1), soOddCharEval r θ₁ (χ j) = soOddCharEval r θ₂ (χ j) := fun j ↦ by
    simpa only [soOddCharEvalUnit_root_eq_charEval] using hext j
  have hprod_eq :
      ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ₁ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2) =
      ∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ₂ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2) := by
    have h1pX : (1 + Polynomial.X : Polynomial ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) h0
      simp [Polynomial.coeff_one] at this
    apply mul_left_cancel₀ h1pX
    rw [← hpoly1, ← hpoly2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hext' j]
  have hfac : ∀ t : ℝ,
      (1 + Polynomial.C ((2 * Real.cos t : ℝ) : ℂ) * Polynomial.X + Polynomial.X ^ 2 :
        Polynomial ℂ) =
      (Polynomial.X - Polynomial.C (-Complex.exp (Complex.I * (t : ℂ)))) *
        (Polynomial.X - Polynomial.C (-Complex.exp (-(Complex.I * (t : ℂ))))) := fun t ↦ by
    have hcos : ((2 * Real.cos t : ℝ) : ℂ) =
        Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ))) := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := by ring
      have h2 : -((t : ℂ) * Complex.I) = -(t : ℂ) * Complex.I := by ring
      rw [h1, h2]; ring
    have hprod1 : Complex.exp (Complex.I * (t : ℂ)) * Complex.exp (-(Complex.I * (t : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hcos, map_add]
    have hC1 : Polynomial.C (Complex.exp (Complex.I * (t : ℂ))) *
        Polynomial.C (Complex.exp (-(Complex.I * (t : ℂ)))) = 1 := by
      rw [← map_mul, hprod1, map_one]
    calc (1 : Polynomial ℂ) +
            (Polynomial.C (Complex.exp (Complex.I * (t : ℂ))) +
              Polynomial.C (Complex.exp (-(Complex.I * (t : ℂ))))) * Polynomial.X +
            Polynomial.X ^ 2
        = Polynomial.C (Complex.exp (Complex.I * (t : ℂ))) *
            Polynomial.C (Complex.exp (-(Complex.I * (t : ℂ)))) +
            (Polynomial.C (Complex.exp (Complex.I * (t : ℂ))) +
              Polynomial.C (Complex.exp (-(Complex.I * (t : ℂ))))) * Polynomial.X +
            Polynomial.X ^ 2 := by rw [hC1]
      _ = _ := by rw [map_neg, map_neg]; ring
  have hroots_eq : ∀ θ : Fin r → ℝ,
      ((∏ a : Fin r, (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2)).roots).map (fun z : ℂ ↦ -z.re) =
        Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ a)) +
          Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ a)) := fun θ ↦ by
    have hnz : ∀ a : Fin r,
        (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2 : Polynomial ℂ) ≠ 0 := fun a ↦ by
      rw [hfac]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hnz a)]
    have hterm : ∀ a : Fin r,
        (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
          Polynomial.X ^ 2 : Polynomial ℂ).roots.map (fun z : ℂ ↦ -z.re) =
        {Real.cos (2 * θ a), Real.cos (2 * θ a)} := fun a ↦ by
      rw [hfac, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      simp only [Multiset.map_add, Multiset.map_singleton, Complex.neg_re, neg_neg]
      have hr1 : (Complex.exp (Complex.I * ((2 * θ a : ℝ) : ℂ))).re = Real.cos (2 * θ a) := by
        rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re (2 * θ a)
      have hr2 : (Complex.exp (-(Complex.I * ((2 * θ a : ℝ) : ℂ)))).re = Real.cos (2 * θ a) := by
        rw [show -(Complex.I * ((2 * θ a : ℝ) : ℂ)) = ((-(2 * θ a) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [hr1, hr2]; rfl
    rw [Multiset.map_bind]
    have hbind : (Finset.univ : Finset (Fin r)).val.bind (fun a ↦
          (1 + Polynomial.C ((2 * Real.cos (2 * θ a) : ℝ) : ℂ) * Polynomial.X +
            Polynomial.X ^ 2 : Polynomial ℂ).roots.map (fun z : ℂ ↦ -z.re)) =
        (Finset.univ : Finset (Fin r)).val.bind
          (fun a ↦ ({Real.cos (2 * θ a), Real.cos (2 * θ a)} : Multiset ℝ)) :=
      Multiset.bind_congr fun a _ ↦ hterm a
    rw [hbind]
    have hdup : ∀ s : Multiset (Fin r),
        s.bind (fun a ↦ ({Real.cos (2 * θ a), Real.cos (2 * θ a)} : Multiset ℝ)) =
        s.map (fun a ↦ Real.cos (2 * θ a)) + s.map (fun a ↦ Real.cos (2 * θ a)) := fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.cons_bind, ih, Multiset.map_cons]
        change (Real.cos (2 * θ a) ::ₘ Real.cos (2 * θ a) ::ₘ 0) + _ = _
        rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add, Multiset.cons_add,
          Multiset.add_cons]
    exact hdup Finset.univ.val
  have hcos_multiset :
      Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₁ a)) =
        Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₂ a)) := by
    have h2eq : Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₁ a)) +
          Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₁ a)) =
        Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₂ a)) +
          Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₂ a)) := by
      rw [← hroots_eq θ₁, ← hroots_eq θ₂, hprod_eq]
    classical
    ext y
    have hc := congrArg (Multiset.count y) h2eq
    simp only [Multiset.count_add] at hc
    omega
  let fold : ℤ → ℤ := fun x ↦ if x ≤ (m : ℤ) then x else 2 * (m : ℤ) - x
  have hbounds : ∀ (w : Fin r → ℤ), IsSoOddBarAlcove r k w →
      let μ := w + soOddTwoRho r
      (∀ a : Fin r, 0 < μ a ∧ μ a < 2 * (m : ℤ)) ∧
      (∀ a : Fin r, 0 < a.1 → μ a < (m : ℤ)) ∧
      Antitone (fun a : Fin r ↦ fold (μ a)) := by
    intro w hw μ
    have hpos : ∀ a : Fin r, 0 < μ a := fun a ↦ by
      simp only [μ, Pi.add_apply, soOddTwoRho_def]
      have hge := hw.1.2.1 a; have ha : a.1 < r := a.2; omega
    have hdec : ∀ a b : Fin r, a < b → μ b < μ a := fun a b hab ↦ by
      simp only [μ, Pi.add_apply, soOddTwoRho_def]
      have hle := hw.1.2.2 a b hab.le; have hlt : a.1 < b.1 := hab; omega
    have h01 : μ ⟨0, by omega⟩ + μ ⟨1, by omega⟩ ≤ 2 * (m : ℤ) := by
      simp only [μ, Pi.add_apply, soOddTwoRho_def, m]
      rw [soOddLevelM_cast_int hr]
      have h := hw.2 (by omega : 1 < r)
      omega
    have hlt_m : ∀ a : Fin r, 0 < a.1 → μ a < (m : ℤ) := fun a ha ↦ by
      have ha1 : μ a ≤ μ ⟨1, by omega⟩ := by
        rcases eq_or_lt_of_le (show (⟨1, by omega⟩ : Fin r) ≤ a from ha) with h1a | hlt
        · rw [← h1a]
        · exact (hdec _ _ hlt).le
      have h0gt1 : μ ⟨1, by omega⟩ < μ ⟨0, by omega⟩ :=
        hdec ⟨0, by omega⟩ ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
      omega
    have hlt_2m : ∀ a : Fin r, μ a < 2 * (m : ℤ) := fun a ↦ by
      by_cases ha : a.1 = 0
      · have heq : a = ⟨0, by omega⟩ := Fin.ext ha
        rw [heq]; have := hpos ⟨1, by omega⟩; omega
      · have := hlt_m a (by omega); omega
    refine ⟨fun a ↦ ⟨hpos a, hlt_2m a⟩, hlt_m, fun a b hab ↦ ?_⟩
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · have : a = b := Fin.ext (by omega); rw [this]
      · have ha0 : a = ⟨0, by omega⟩ := Fin.ext ha
        have hbm : μ b < (m : ℤ) := hlt_m b (by omega)
        have hb1 : μ b ≤ μ ⟨1, by omega⟩ := by
          have h1le : (⟨1, by omega⟩ : Fin r) ≤ b := by
            change (1 : ℕ) ≤ b.1; omega
          rcases eq_or_lt_of_le h1le with h1b | hlt
          · rw [← h1b]
          · exact (hdec _ _ hlt).le
        have hba : μ b < μ a := hdec a b (lt_of_le_of_ne hab (fun h ↦ hb (h ▸ ha)))
        simp only [fold, show μ b ≤ (m : ℤ) from hbm.le, ↓reduceIte]
        rw [ha0] at hba ⊢
        split_ifs <;> omega
    · have ham : μ a < (m : ℤ) := hlt_m a (by omega)
      have hbm : μ b < (m : ℤ) := hlt_m b (by omega)
      simp only [fold, show μ a ≤ (m : ℤ) from ham.le, show μ b ≤ (m : ℤ) from hbm.le, ↓reduceIte]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hdec a b hlt).le
  have ⟨hb1, hltm1, hanti1⟩ := hbounds w₁ hw₁
  have ⟨hb2, hltm2, hanti2⟩ := hbounds w₂ hw₂
  have hb1' : ∀ a : Fin r, 0 < μ₁ a ∧ μ₁ a < 2 * (m : ℤ) := hb1
  have hb2' : ∀ a : Fin r, 0 < μ₂ a ∧ μ₂ a < 2 * (m : ℤ) := hb2
  have hcos_fold : ∀ (x : ℤ),
      Real.cos (2 * (Real.pi * (x : ℝ) / (2 * (m : ℝ)))) =
        Real.cos (Real.pi * (fold x : ℝ) / (m : ℝ)) := fun x ↦ by
    have h1 : 2 * (Real.pi * (x : ℝ) / (2 * (m : ℝ))) = Real.pi * (x : ℝ) / (m : ℝ) := by ring
    rw [h1]
    simp only [fold]
    split_ifs
    · rfl
    · push_cast
      have h2 : Real.pi * (2 * (m : ℝ) - (x : ℝ)) / (m : ℝ) =
          2 * Real.pi - Real.pi * (x : ℝ) / (m : ℝ) := by
        field_simp [hmR_pos.ne']
      rw [h2, Real.cos_two_pi_sub]
  have hcos_inj : ∀ {x y : ℤ}, 0 ≤ x → x ≤ (m : ℤ) → 0 ≤ y → y ≤ (m : ℤ) →
      Real.cos (Real.pi * (x : ℝ) / (m : ℝ)) = Real.cos (Real.pi * (y : ℝ) / (m : ℝ)) → x = y := by
    intro x y hx0 hxm hy0 hym heq
    have hx_mem : Real.pi * (x : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by exact_mod_cast hx0)) hmR_pos.le, ?_⟩
      rw [div_le_iff₀ hmR_pos]
      have : (x : ℝ) ≤ (m : ℝ) := by exact_mod_cast hxm
      nlinarith [Real.pi_pos]
    have hy_mem : Real.pi * (y : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by exact_mod_cast hy0)) hmR_pos.le, ?_⟩
      rw [div_le_iff₀ hmR_pos]
      have : (y : ℝ) ≤ (m : ℝ) := by exact_mod_cast hym
      nlinarith [Real.pi_pos]
    have harg := Real.strictAntiOn_cos.injOn hx_mem hy_mem heq
    have hxyR : (x : ℝ) = (y : ℝ) := by
      have hmul := congrArg (· * (m : ℝ)) harg
      rw [div_mul_cancel₀ _ hmR_pos.ne', div_mul_cancel₀ _ hmR_pos.ne'] at hmul
      exact mul_left_cancel₀ Real.pi_ne_zero hmul
    exact_mod_cast hxyR
  have hfold_multiset :
      Finset.univ.val.map (fun a : Fin r ↦ fold (μ₁ a)) =
        Finset.univ.val.map (fun a : Fin r ↦ fold (μ₂ a)) := by
    classical
    ext y
    by_cases hy : 0 ≤ y ∧ y ≤ (m : ℤ)
    · have hc1 : Multiset.count y (Finset.univ.val.map (fun a : Fin r ↦ fold (μ₁ a))) =
          Multiset.count (Real.cos (Real.pi * (y : ℝ) / (m : ℝ)))
            (Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₁ a))) := by
        rw [Multiset.count_map, Multiset.count_map]
        congr 1
        refine Multiset.filter_congr fun a _ ↦ ?_
        have hcf : Real.cos (2 * θ₁ a) = Real.cos (Real.pi * (fold (μ₁ a) : ℝ) / (m : ℝ)) := by
          simpa only [θ₁, soOddRootTheta_apply] using hcos_fold (μ₁ a)
        rw [hcf]
        have hf1 : 0 ≤ fold (μ₁ a) ∧ fold (μ₁ a) ≤ (m : ℤ) := by
          have := hb1' a; simp only [fold]; split_ifs <;> omega
        exact ⟨fun h ↦ by rw [h], fun h ↦ hcos_inj hy.1 hy.2 hf1.1 hf1.2 h⟩
      have hc2 : Multiset.count y (Finset.univ.val.map (fun a : Fin r ↦ fold (μ₂ a))) =
          Multiset.count (Real.cos (Real.pi * (y : ℝ) / (m : ℝ)))
            (Finset.univ.val.map (fun a : Fin r ↦ Real.cos (2 * θ₂ a))) := by
        rw [Multiset.count_map, Multiset.count_map]
        congr 1
        refine Multiset.filter_congr fun a _ ↦ ?_
        have hcf : Real.cos (2 * θ₂ a) = Real.cos (Real.pi * (fold (μ₂ a) : ℝ) / (m : ℝ)) := by
          simpa only [θ₂, soOddRootTheta_apply] using hcos_fold (μ₂ a)
        rw [hcf]
        have hf2 : 0 ≤ fold (μ₂ a) ∧ fold (μ₂ a) ≤ (m : ℤ) := by
          have := hb2' a; simp only [fold]; split_ifs <;> omega
        exact ⟨fun h ↦ by rw [h], fun h ↦ hcos_inj hy.1 hy.2 hf2.1 hf2.2 h⟩
      rw [hc1, hc2, hcos_multiset]
    · have h01 : Multiset.count y (Finset.univ.val.map (fun a : Fin r ↦ fold (μ₁ a))) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem
        have := hb1' a
        apply hy
        rw [← ha]; simp only [fold]; split_ifs <;> omega
      have h02 : Multiset.count y (Finset.univ.val.map (fun a : Fin r ↦ fold (μ₂ a))) = 0 := by
        rw [Multiset.count_eq_zero]
        intro hmem
        obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hmem
        have := hb2' a
        apply hy
        rw [← ha]; simp only [fold]; split_ifs <;> omega
      rw [h01, h02]
  have hfold_eq : (fun a : Fin r ↦ fold (μ₁ a)) = (fun a : Fin r ↦ fold (μ₂ a)) :=
    antitone_eq_of_map_val_eq hanti1 hanti2 hfold_multiset
  have hrest : ∀ a : Fin r, 0 < a.1 → μ₁ a = μ₂ a := fun a ha ↦ by
    have hfa := congrFun hfold_eq a
    have h1 := hltm1 a ha
    have h2 := hltm2 a ha
    simp only [fold, show μ₁ a ≤ (m : ℤ) from h1.le, show μ₂ a ≤ (m : ℤ) from h2.le,
      ↓reduceIte] at hfa
    exact hfa
  have h0_cases : μ₁ ⟨0, by omega⟩ = μ₂ ⟨0, by omega⟩ ∨
      μ₁ ⟨0, by omega⟩ + μ₂ ⟨0, by omega⟩ = 2 * (m : ℤ) := by
    have hf0 := congrFun hfold_eq ⟨0, by omega⟩
    simp only [fold] at hf0
    split_ifs at hf0 <;> omega
  have hμ_eq : μ₁ = μ₂ := by
    funext a
    by_cases ha : a.1 = 0
    · have heq : a = ⟨0, by omega⟩ := Fin.ext ha
      rw [heq]
      rcases h0_cases with hEq | hSum
      · exact hEq
      · by_contra hne
        rw [soOddCharEvalUnit_root_eq_charEval, soOddCharEvalUnit_root_eq_charEval,
          soOddCharEval_spinor, soOddCharEval_spinor] at hspin
        have hreal_sp : (∏ b : Fin r, 2 * Real.cos (θ₁ b)) =
            ∏ b : Fin r, 2 * Real.cos (θ₂ b) := by
          have hC : ((∏ b : Fin r, 2 * Real.cos (θ₁ b) : ℝ) : ℂ) =
              ((∏ b : Fin r, 2 * Real.cos (θ₂ b) : ℝ) : ℂ) := by
            simpa only [Complex.ofReal_prod] using hspin
          exact Complex.ofReal_injective hC
        have htail_pos : ∀ b ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r),
            0 < 2 * Real.cos (θ₁ b) := fun b hb ↦ by
          have hb0 : 0 < b.1 := by
            have hne0 : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
            have : b.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
            omega
          have hlt := hltm1 b hb0
          have hpos := (hb1' b).1
          have hθ_pos : 0 < θ₁ b :=
            div_pos (mul_pos Real.pi_pos (by exact_mod_cast hpos)) (by positivity)
          have hθ_lt : θ₁ b < Real.pi / 2 := by
            simp only [θ₁, soOddRootTheta_apply]
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have : (μ₁ b : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            nlinarith [Real.pi_pos]
          have hcpos : 0 < Real.cos (θ₁ b) :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩
          linarith
        have htail_eq :
            ∏ b ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), 2 * Real.cos (θ₁ b) =
              ∏ b ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), 2 * Real.cos (θ₂ b) := by
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hb0 : 0 < b.1 := by
            have hne0 : b ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hb).1
            have : b.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
            omega
          simp only [θ₁, θ₂, soOddRootTheta_apply, hrest b hb0]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r)),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin r)),
          ← htail_eq] at hreal_sp
        have htail_ne :
            (∏ b ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin r), 2 * Real.cos (θ₁ b)) ≠ 0 :=
          (Finset.prod_pos htail_pos).ne'
        have hcos0 : Real.cos (θ₁ ⟨0, by omega⟩) = Real.cos (θ₂ ⟨0, by omega⟩) := by
          have h1 := mul_right_cancel₀ htail_ne hreal_sp
          linarith
        have hθ2_eq : θ₂ ⟨0, by omega⟩ = Real.pi - θ₁ ⟨0, by omega⟩ := by
          change Real.pi * (μ₂ ⟨0, by omega⟩ : ℝ) / (2 * (m : ℝ)) =
            Real.pi - Real.pi * (μ₁ ⟨0, by omega⟩ : ℝ) / (2 * (m : ℝ))
          have hsumR : (μ₁ ⟨0, by omega⟩ : ℝ) + (μ₂ ⟨0, by omega⟩ : ℝ) = 2 * (m : ℝ) := by
            exact_mod_cast hSum
          have hsub : (μ₂ ⟨0, by omega⟩ : ℝ) = 2 * (m : ℝ) - (μ₁ ⟨0, by omega⟩ : ℝ) := by
            linarith
          rw [hsub]
          field_simp [hmR_pos.ne']
        rw [hθ2_eq, Real.cos_pi_sub] at hcos0
        have hcos_zero : Real.cos (θ₁ ⟨0, by omega⟩) = 0 := by linarith
        have hne_m : μ₁ ⟨0, by omega⟩ ≠ (m : ℤ) := by omega
        have h0_b := hb1' ⟨0, by omega⟩
        rcases lt_or_gt_of_ne hne_m with hlt | hgt
        · have hθ_pos : 0 < θ₁ ⟨0, by omega⟩ :=
            div_pos (mul_pos Real.pi_pos (by exact_mod_cast h0_b.1)) (by positivity)
          have hθ_lt : θ₁ ⟨0, by omega⟩ < Real.pi / 2 := by
            simp only [θ₁, soOddRootTheta_apply]
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have : (μ₁ ⟨0, by omega⟩ : ℝ) < (m : ℝ) := by exact_mod_cast hlt
            nlinarith [Real.pi_pos]
          exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt⟩).ne' hcos_zero
        · have hθ_gt : Real.pi / 2 < θ₁ ⟨0, by omega⟩ := by
            simp only [θ₁, soOddRootTheta_apply]
            rw [div_lt_div_iff₀ (by positivity) (by positivity)]
            have : (m : ℝ) < (μ₁ ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hgt
            nlinarith [Real.pi_pos]
          have hθ_lt : θ₁ ⟨0, by omega⟩ < Real.pi := by
            simp only [θ₁, soOddRootTheta_apply]
            rw [div_lt_iff₀ (by positivity)]
            have : (μ₁ ⟨0, by omega⟩ : ℝ) < 2 * (m : ℝ) := by exact_mod_cast h0_b.2
            nlinarith [Real.pi_pos]
          have hneg : Real.cos (θ₁ ⟨0, by omega⟩) < 0 := by
            rw [← neg_pos, ← Real.cos_pi_sub]
            exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
          exact hneg.ne hcos_zero
    · exact hrest a (by omega)
  funext a
  have ha := congrFun hμ_eq a
  simp only [μ₁, μ₂, Pi.add_apply] at ha
  omega

end ExteriorAndSeparation

end CategoryTheory

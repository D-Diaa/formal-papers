/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Recursive Symmetric Directional Differences: Algebra, Polynomial Exactness, and $C^1$ Integrals

Defines the first-order symmetric directional difference `ContDiff.symmDirDiff` and the recursive
$n$-th order symmetric directional difference operator `ContDiff.recSymmDiffOp`, establishes the
$2^n$-point sign-sum expansion, linearity, scaling covariance, and $\mathfrak{S}_n$ permutation
invariance, proves exact vanishing and factorial evaluation on affine maps, multilinear diagonals,
and univariate polynomials, and proves the first-order symmetric interval integral representation
and Fr\'echet regularity of `ContDiff.recSymmDiffOp`.

## Main declarations

* `ContDiff.symmDirDiff`, `ContDiff.symmDirDiff_def`, `ContDiff.symmDirDiff_apply`,
  `ContDiff.symmDirDiff_zero_step`, `ContDiff.symmDirDiff_zero_dir`,
  `ContDiff.symmDirDiff_neg_step`, `ContDiff.symmDirDiff_neg_dir`,
  `ContDiff.symmDirDiff_smul_dir`, `ContDiff.symmDirDiff_const`, `ContDiff.symmDirDiff_add`,
  `ContDiff.symmDirDiff_neg`, `ContDiff.symmDirDiff_sub`, `ContDiff.symmDirDiff_smul`,
  `ContDiff.symmDirDiff_affine`.
* `ContDiff.recSymmDiffOp`, `ContDiff.recSymmDiffOp_def`, `ContDiff.recSymmDiffOp_zero`,
  `ContDiff.recSymmDiffOp_succ`, `ContDiff.recSymmDiffOp_one`, `ContDiff.recSymmDiffOp_two`,
  `ContDiff.recSymmDiffOp_three`, `ContDiff.recSymmDiffOp_eq_signSum`,
  `ContDiff.recSymmDiffOp_const`, `ContDiff.recSymmDiffOp_add`, `ContDiff.recSymmDiffOp_neg`,
  `ContDiff.recSymmDiffOp_sub`, `ContDiff.recSymmDiffOp_smul`,
  `ContDiff.recSymmDiffOp_smul_dirs`, `ContDiff.recSymmDiffOp_comp_equiv`,
  `ContDiff.recSymmDiffOp_affine_eq_zero`,
  `ContDiff.recSymmDiffOp_multilinear_diag_eq_zero_of_lt`,
  `ContDiff.recSymmDiffOp_multilinear_diag_eq`,
  `ContDiff.recSymmDiffOp_continuousMultilinear_diag_eq_zero_of_lt`,
  `ContDiff.recSymmDiffOp_continuousMultilinear_diag_eq`,
  `ContDiff.recSymmDiffOp_polynomial_eq_zero_of_natDegree_lt`,
  `ContDiff.recSymmDiffOp_polynomial_eq_factorial_mul`.
* `ContDiff.symmDirDiff_eq_integral_of_contDiffAt`, `ContDiff.symmDirDiff_eq_integral`,
  `ContDiff.symmDirDiff_eq_integral_of_contDiffOn`,
  `ContDiff.symmDirDiff_eq_integral_of_contDiffOn_ball`,
  `ContDiff.hasFDerivAt_recSymmDiffOp`, `ContDiff.fderiv_recSymmDiffOp_apply`,
  `ContDiff.contDiffAt_recSymmDiffOp`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped ContDiff Topology

namespace ContDiff

/-! ### 1. First-order and recursive symmetric directional difference operators -/

section AlgebraicOperators

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

/-- First-order symmetric directional difference quotient of `f : E → F` at base point `u` in
direction `v` with step `ε`: `(2 * ε)⁻¹ • (f (u + ε • v) - f (u - ε • v))`. -/
def symmDirDiff (f : E → F) (ε : ℝ) (v : E) (u : E) : F :=
  (2 * ε)⁻¹ • (f (u + ε • v) - f (u - ε • v))

/-- Definitional unfolding of `ContDiff.symmDirDiff`. -/
theorem symmDirDiff_def (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff f ε v u = (2 * ε)⁻¹ • (f (u + ε • v) - f (u - ε • v)) := by
  rw [symmDirDiff]

/-- Pointwise evaluation formula for `ContDiff.symmDirDiff`. -/
@[simp, grind =]
theorem symmDirDiff_apply (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff f ε v u = (2 * ε)⁻¹ • (f (u + ε • v) - f (u - ε • v)) := by
  rw [symmDirDiff]

@[simp high]
theorem symmDirDiff_zero_step (f : E → F) (v u : E) : symmDirDiff f 0 v u = 0 := by
  simp

@[simp high]
theorem symmDirDiff_zero_dir (f : E → F) (ε : ℝ) (u : E) : symmDirDiff f ε 0 u = 0 := by
  simp

theorem symmDirDiff_neg_step (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff f (-ε) v u = symmDirDiff f ε v u := by
  simp only [symmDirDiff_def, mul_neg, inv_neg, neg_smul, sub_neg_eq_add]
  rw [← sub_eq_add_neg, ← smul_neg, neg_sub]

theorem symmDirDiff_neg_dir (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff f ε (-v) u = -symmDirDiff f ε v u := by
  simp only [symmDirDiff_def, smul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [← smul_neg, neg_sub]

theorem symmDirDiff_smul_dir (f : E → F) (ε c : ℝ) (v u : E) :
    symmDirDiff f ε (c • v) u = c • symmDirDiff f (c * ε) v u := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hε : ε = 0
    · subst hε; simp
    · simp only [symmDirDiff_def, smul_smul]
      have hscal : (2 * ε)⁻¹ = c * (2 * (c * ε))⁻¹ := by field_simp [hc, hε]
      rw [hscal, mul_comm ε c]

theorem symmDirDiff_smul_step (f : E → F) {c : ℝ} (hc : c ≠ 0) (ε : ℝ) (v u : E) :
    symmDirDiff f (c * ε) v u = c⁻¹ • symmDirDiff f ε (c • v) u := by
  rw [symmDirDiff_smul_dir, smul_smul, inv_mul_cancel₀ hc, one_smul]

@[simp high]
theorem symmDirDiff_const (c : F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun _ : E ↦ c) ε v u = 0 := by
  simp

@[simp high]
theorem symmDirDiff_zero (ε : ℝ) (v u : E) :
    symmDirDiff (0 : E → F) ε v u = 0 := by
  simp

theorem symmDirDiff_add (f g : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ f x + g x) ε v u = symmDirDiff f ε v u + symmDirDiff g ε v u := by
  simp only [symmDirDiff_def, ← smul_add]
  congr 1
  abel

theorem symmDirDiff_neg (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ -f x) ε v u = -symmDirDiff f ε v u := by
  simp only [symmDirDiff_def, ← smul_neg]
  congr 1
  abel

theorem symmDirDiff_sub (f g : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ f x - g x) ε v u = symmDirDiff f ε v u - symmDirDiff g ε v u := by
  simp only [symmDirDiff_def, ← smul_sub]
  congr 1
  abel

theorem symmDirDiff_smul (c : ℝ) (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ c • f x) ε v u = c • symmDirDiff f ε v u := by
  simp only [symmDirDiff_def, ← smul_sub, smul_comm _ c]

theorem symmDirDiff_comp_linearMap (L : F →ₗ[ℝ] G) (f : E → F) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ L (f x)) ε v u = L (symmDirDiff f ε v u) := by
  simp only [symmDirDiff_def, map_smul, map_sub]

theorem symmDirDiff_comp_add (f : E → F) (a : E) (ε : ℝ) (v u : E) :
    symmDirDiff (fun x ↦ f (x + a)) ε v u = symmDirDiff f ε v (u + a) := by
  simp only [symmDirDiff_def]
  rw [show u + ε • v + a = u + a + ε • v by abel,
    show u - ε • v + a = u + a - ε • v by abel]

theorem symmDirDiff_affine (L : E →ₗ[ℝ] F) (b : F) {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    symmDirDiff (fun x ↦ L x + b) ε v u = L v := by
  simp only [symmDirDiff_def, map_add, map_sub, map_smul]
  have hsub : L u + ε • L v + b - (L u - ε • L v + b) = (2 * ε) • L v := by
    rw [mul_smul, two_smul]
    abel
  rw [hsub, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hε), one_smul]

/-- Recursive `n`-th order symmetric directional difference operator of `f : E → F` with step
sizes `ε : Fin n → ℝ` and directions `v : Fin n → E` evaluated at `u : E`. -/
def recSymmDiffOp (f : E → F) : (n : ℕ) → (Fin n → ℝ) → (Fin n → E) → E → F
  | 0, _, _, u => f u
  | n + 1, ε, v, u =>
      symmDirDiff (recSymmDiffOp f n (Fin.init ε) (Fin.init v)) (ε (Fin.last n)) (v (Fin.last n)) u

/-- Characterization of `ContDiff.recSymmDiffOp` at base order `0` and successor order `n + 1`. -/
theorem recSymmDiffOp_def (f : E → F) :
    (∀ ε v u, recSymmDiffOp f 0 ε v u = f u) ∧
      ∀ n ε v u, recSymmDiffOp f (n + 1) ε v u =
        symmDirDiff (recSymmDiffOp f n (Fin.init ε) (Fin.init v))
          (ε (Fin.last n)) (v (Fin.last n)) u :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

@[simp, grind =]
theorem recSymmDiffOp_zero (f : E → F) (ε : Fin 0 → ℝ) (v : Fin 0 → E) (u : E) :
    recSymmDiffOp f 0 ε v u = f u :=
  rfl

@[grind =]
theorem recSymmDiffOp_succ (f : E → F) (n : ℕ) (ε : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E)
    (u : E) :
    recSymmDiffOp f (n + 1) ε v u =
      symmDirDiff (recSymmDiffOp f n (Fin.init ε) (Fin.init v))
        (ε (Fin.last n)) (v (Fin.last n)) u :=
  rfl

/-- Explicit order-1 formula for `ContDiff.recSymmDiffOp`. -/
theorem recSymmDiffOp_one (f : E → F) (ε : Fin 1 → ℝ) (v : Fin 1 → E) (u : E) :
    recSymmDiffOp f 1 ε v u = symmDirDiff f (ε 0) (v 0) u :=
  rfl

theorem recSymmDiffOp_one_apply (f : E → F) (ε : Fin 1 → ℝ) (v : Fin 1 → E) (u : E) :
    recSymmDiffOp f 1 ε v u = (2 * ε 0)⁻¹ • (f (u + ε 0 • v 0) - f (u - ε 0 • v 0)) :=
  rfl

/-- Explicit 4-term order-2 formula for `ContDiff.recSymmDiffOp`. -/
theorem recSymmDiffOp_two (f : E → F) (ε : Fin 2 → ℝ) (v : Fin 2 → E) (u : E) :
    recSymmDiffOp f 2 ε v u =
      (4 * ε 0 * ε 1)⁻¹ •
        (f (u + ε 0 • v 0 + ε 1 • v 1) - f (u - ε 0 • v 0 + ε 1 • v 1) -
          f (u + ε 0 • v 0 - ε 1 • v 1) + f (u - ε 0 • v 0 - ε 1 • v 1)) := by
  rw [recSymmDiffOp_succ, symmDirDiff_def]
  change (2 * ε 1)⁻¹ •
    ((2 * ε 0)⁻¹ • (f (u + ε 1 • v 1 + ε 0 • v 0) - f (u + ε 1 • v 1 - ε 0 • v 0)) -
      (2 * ε 0)⁻¹ • (f (u - ε 1 • v 1 + ε 0 • v 0) - f (u - ε 1 • v 1 - ε 0 • v 0))) = _
  rw [← smul_sub, smul_smul]
  have hcoeff : (2 * ε 1)⁻¹ * (2 * ε 0)⁻¹ = (4 * ε 0 * ε 1)⁻¹ := by
    rw [← mul_inv]; congr 1; ring
  rw [hcoeff]
  congr 1
  have h1 : u + ε 1 • v 1 + ε 0 • v 0 = u + ε 0 • v 0 + ε 1 • v 1 := by abel
  have h2 : u + ε 1 • v 1 - ε 0 • v 0 = u - ε 0 • v 0 + ε 1 • v 1 := by abel
  have h3 : u - ε 1 • v 1 + ε 0 • v 0 = u + ε 0 • v 0 - ε 1 • v 1 := by abel
  have h4 : u - ε 1 • v 1 - ε 0 • v 0 = u - ε 0 • v 0 - ε 1 • v 1 := by abel
  rw [h1, h2, h3, h4]
  abel

/-- Explicit 4-term order-2 formula in explicit vector notation `![ε₁, ε₂]` and `![v₁, v₂]`. -/
theorem recSymmDiffOp_two_vec (f : E → F) (ε₁ ε₂ : ℝ) (v₁ v₂ u : E) :
    recSymmDiffOp f 2 ![ε₁, ε₂] ![v₁, v₂] u =
      (4 * ε₁ * ε₂)⁻¹ •
        (f (u + ε₁ • v₁ + ε₂ • v₂) - f (u - ε₁ • v₁ + ε₂ • v₂) -
          f (u + ε₁ • v₁ - ε₂ • v₂) + f (u - ε₁ • v₁ - ε₂ • v₂)) :=
  recSymmDiffOp_two f ![ε₁, ε₂] ![v₁, v₂] u

/-- Explicit 8-term order-3 formula for `ContDiff.recSymmDiffOp`. -/
theorem recSymmDiffOp_three (f : E → F) (ε : Fin 3 → ℝ) (v : Fin 3 → E) (u : E) :
    recSymmDiffOp f 3 ε v u =
      (8 * ε 0 * ε 1 * ε 2)⁻¹ •
        (f (u + ε 0 • v 0 + ε 1 • v 1 + ε 2 • v 2) -
          f (u - ε 0 • v 0 + ε 1 • v 1 + ε 2 • v 2) -
          f (u + ε 0 • v 0 - ε 1 • v 1 + ε 2 • v 2) +
          f (u - ε 0 • v 0 - ε 1 • v 1 + ε 2 • v 2) -
          f (u + ε 0 • v 0 + ε 1 • v 1 - ε 2 • v 2) +
          f (u - ε 0 • v 0 + ε 1 • v 1 - ε 2 • v 2) +
          f (u + ε 0 • v 0 - ε 1 • v 1 - ε 2 • v 2) -
          f (u - ε 0 • v 0 - ε 1 • v 1 - ε 2 • v 2)) := by
  rw [recSymmDiffOp_succ, symmDirDiff_def]
  have h2a := recSymmDiffOp_two f (Fin.init ε) (Fin.init v) (u + ε (Fin.last 2) • v (Fin.last 2))
  have h2b := recSymmDiffOp_two f (Fin.init ε) (Fin.init v) (u - ε (Fin.last 2) • v (Fin.last 2))
  rw [h2a, h2b]
  simp only [Fin.init, Fin.last, Fin.castSucc_zero, Fin.castSucc_one]
  rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, ← smul_sub, smul_smul,
    show (2 * ε 2)⁻¹ * (4 * ε 0 * ε 1)⁻¹ = (8 * ε 0 * ε 1 * ε 2)⁻¹ by rw [← mul_inv]; ring_nf]
  congr 1
  rw [show u + ε 2 • v 2 + ε 0 • v 0 + ε 1 • v 1 = u + ε 0 • v 0 + ε 1 • v 1 + ε 2 • v 2 by abel,
    show u + ε 2 • v 2 - ε 0 • v 0 + ε 1 • v 1 = u - ε 0 • v 0 + ε 1 • v 1 + ε 2 • v 2 by abel,
    show u + ε 2 • v 2 + ε 0 • v 0 - ε 1 • v 1 = u + ε 0 • v 0 - ε 1 • v 1 + ε 2 • v 2 by abel,
    show u + ε 2 • v 2 - ε 0 • v 0 - ε 1 • v 1 = u - ε 0 • v 0 - ε 1 • v 1 + ε 2 • v 2 by abel,
    show u - ε 2 • v 2 + ε 0 • v 0 + ε 1 • v 1 = u + ε 0 • v 0 + ε 1 • v 1 - ε 2 • v 2 by abel,
    show u - ε 2 • v 2 - ε 0 • v 0 + ε 1 • v 1 = u - ε 0 • v 0 + ε 1 • v 1 - ε 2 • v 2 by abel,
    show u - ε 2 • v 2 + ε 0 • v 0 - ε 1 • v 1 = u + ε 0 • v 0 - ε 1 • v 1 - ε 2 • v 2 by abel,
    show u - ε 2 • v 2 - ε 0 • v 0 - ε 1 • v 1 = u - ε 0 • v 0 - ε 1 • v 1 - ε 2 • v 2 by abel]
  abel

private def boolSnocEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun σ := (Fin.init σ, σ (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv σ := by
    ext i
    refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i
  right_inv p := by ext <;> simp [Fin.init]

/-- General $2^n$-term sign-sum expansion of `ContDiff.recSymmDiffOp` over `σ : Fin n → Bool`. -/
theorem recSymmDiffOp_eq_signSum (f : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n ε v u =
      ((2 : ℝ) ^ n * ∏ i : Fin n, ε i)⁻¹ •
        ∑ σ : Fin n → Bool, (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
          f (u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i) := by
  induction n generalizing u with
  | zero => simp [recSymmDiffOp_zero]
  | succ n ih =>
    rw [recSymmDiffOp_succ, symmDirDiff_def, ih, ih, ← smul_sub, smul_smul]
    have hcoeff :
        (2 * ε (Fin.last n))⁻¹ * ((2 : ℝ) ^ n * ∏ i : Fin n, Fin.init ε i)⁻¹ =
          ((2 : ℝ) ^ (n + 1) * ∏ i : Fin (n + 1), ε i)⁻¹ := by
      rw [← mul_inv, Fin.prod_univ_castSucc]
      congr 1
      change 2 * ε (Fin.last n) * ((2 : ℝ) ^ n * ∏ i : Fin n, ε i.castSucc) = _
      rw [pow_succ]; ring
    rw [hcoeff]
    congr 1
    rw [← Equiv.sum_comp (boolSnocEquiv n).symm, Fintype.sum_prod_type]
    have hsplit :
        (∑ x : Fin n → Bool, ∑ y : Bool,
          (∏ i : Fin (n + 1), if (boolSnocEquiv n).symm (x, y) i then (1 : ℝ) else -1) •
            f (u + ∑ i : Fin (n + 1),
              ((if (boolSnocEquiv n).symm (x, y) i then (1 : ℝ) else -1) * ε i) • v i)) =
          ∑ x : Fin n → Bool,
            ((∏ i : Fin n, if x i then (1 : ℝ) else -1) •
              f (u + ε (Fin.last n) • v (Fin.last n) +
                ∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc) -
            (∏ i : Fin n, if x i then (1 : ℝ) else -1) •
              f (u - ε (Fin.last n) • v (Fin.last n) +
                ∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc)) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_bool]
      dsimp only [boolSnocEquiv, Equiv.coe_fn_symm_mk]
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte, Bool.false_eq_true, one_mul,
        mul_one, neg_mul, mul_neg, neg_smul]
      rw [show u + (∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc +
            ε (Fin.last n) • v (Fin.last n)) =
          u + ε (Fin.last n) • v (Fin.last n) +
            ∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc by abel,
        show u + (∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc +
            -(ε (Fin.last n) • v (Fin.last n))) =
          u - ε (Fin.last n) • v (Fin.last n) +
            ∑ i : Fin n, ((if x i then (1 : ℝ) else -1) * ε i.castSucc) • v i.castSucc by abel,
        ← sub_eq_add_neg, sub_eq_add_neg u (ε (Fin.last n) • v (Fin.last n))]
    rw [hsplit, Finset.sum_sub_distrib]
    congr 1

@[simp high]
theorem recSymmDiffOp_const (c : F) (n : ℕ) (ε : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E)
    (u : E) : recSymmDiffOp (fun _ : E ↦ c) (n + 1) ε v u = 0 := by
  induction n generalizing u with
  | zero => simp [recSymmDiffOp_succ]
  | succ n ih =>
    rw [recSymmDiffOp_succ,
      show recSymmDiffOp (fun _ : E ↦ c) (n + 1) (Fin.init ε) (Fin.init v) = fun _ ↦ 0 from
        funext (ih _ _), symmDirDiff_const]

theorem recSymmDiffOp_const_of_pos (c : F) {n : ℕ} (hn : 0 < n) (ε : Fin n → ℝ) (v : Fin n → E)
    (u : E) : recSymmDiffOp (fun _ : E ↦ c) n ε v u = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact recSymmDiffOp_const c m ε v u

@[simp high]
theorem recSymmDiffOp_zero_fun (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (0 : E → F) n ε v u = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact recSymmDiffOp_const 0 n ε v u

theorem recSymmDiffOp_add (f g : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ f x + g x) n ε v u =
      recSymmDiffOp f n ε v u + recSymmDiffOp g n ε v u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ f x + g x) n (Fin.init ε) (Fin.init v) =
        fun x ↦ recSymmDiffOp f n (Fin.init ε) (Fin.init v) x +
          recSymmDiffOp g n (Fin.init ε) (Fin.init v) x from funext (ih _ _)]
    exact symmDirDiff_add _ _ _ _ _

theorem recSymmDiffOp_neg (f : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ -f x) n ε v u = -recSymmDiffOp f n ε v u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ -f x) n (Fin.init ε) (Fin.init v) =
        fun x ↦ -recSymmDiffOp f n (Fin.init ε) (Fin.init v) x from funext (ih _ _)]
    exact symmDirDiff_neg _ _ _ _

theorem recSymmDiffOp_sub (f g : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ f x - g x) n ε v u =
      recSymmDiffOp f n ε v u - recSymmDiffOp g n ε v u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ f x - g x) n (Fin.init ε) (Fin.init v) =
        fun x ↦ recSymmDiffOp f n (Fin.init ε) (Fin.init v) x -
          recSymmDiffOp g n (Fin.init ε) (Fin.init v) x from funext (ih _ _)]
    exact symmDirDiff_sub _ _ _ _ _

theorem recSymmDiffOp_smul (c : ℝ) (f : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ c • f x) n ε v u = c • recSymmDiffOp f n ε v u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ c • f x) n (Fin.init ε) (Fin.init v) =
        fun x ↦ c • recSymmDiffOp f n (Fin.init ε) (Fin.init v) x from funext (ih _ _)]
    exact symmDirDiff_smul _ _ _ _ _

theorem recSymmDiffOp_comp_linearMap (L : F →ₗ[ℝ] G) (f : E → F) (n : ℕ) (ε : Fin n → ℝ)
    (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ L (f x)) n ε v u = L (recSymmDiffOp f n ε v u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ L (f x)) n (Fin.init ε) (Fin.init v) =
        fun x ↦ L (recSymmDiffOp f n (Fin.init ε) (Fin.init v) x) from funext (ih _ _)]
    exact symmDirDiff_comp_linearMap L _ _ _ _

theorem recSymmDiffOp_comp_add (f : E → F) (a : E) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E)
    (u : E) :
    recSymmDiffOp (fun x ↦ f (x + a)) n ε v u = recSymmDiffOp f n ε v (u + a) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ,
      show recSymmDiffOp (fun x ↦ f (x + a)) n (Fin.init ε) (Fin.init v) =
        fun x ↦ recSymmDiffOp f n (Fin.init ε) (Fin.init v) (x + a) from funext (ih _ _)]
    exact symmDirDiff_comp_add _ a _ _ _

theorem recSymmDiffOp_eq_zero_of_step_eq_zero (f : E → F) {n : ℕ} {ε : Fin n → ℝ}
    (i₀ : Fin n) (hε : ε i₀ = 0) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n ε v u = 0 := by
  rw [recSymmDiffOp_eq_signSum]
  simp [Finset.prod_eq_zero (Finset.mem_univ i₀) hε]

theorem recSymmDiffOp_smul_dirs (f : E → F) (n : ℕ) (c ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n ε (fun i ↦ c i • v i) u =
      (∏ i : Fin n, c i) • recSymmDiffOp f n (fun i ↦ c i * ε i) v u := by
  induction n generalizing u with
  | zero => simp [recSymmDiffOp_zero]
  | succ n ih =>
    rw [recSymmDiffOp_succ, recSymmDiffOp_succ]
    have hfn : recSymmDiffOp f n (Fin.init ε) (Fin.init fun i ↦ c i • v i) =
        fun x ↦ (∏ i : Fin n, Fin.init c i) •
          recSymmDiffOp f n (Fin.init fun i ↦ c i * ε i) (Fin.init v) x :=
      funext (ih (Fin.init c) (Fin.init ε) (Fin.init v))
    rw [hfn, symmDirDiff_smul, symmDirDiff_smul_dir, smul_smul, Fin.prod_univ_castSucc]
    rfl

theorem recSymmDiffOp_unit_step (f : E → F) (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n (fun _ ↦ 1) (fun i ↦ ε i • v i) u =
      (∏ i : Fin n, ε i) • recSymmDiffOp f n ε v u := by
  simpa using recSymmDiffOp_smul_dirs f n ε (fun _ ↦ 1) v u

theorem recSymmDiffOp_eq_inv_prod_unit_step (f : E → F) {n : ℕ} {ε : Fin n → ℝ}
    (hε : ∀ i, ε i ≠ 0) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n ε v u =
      (∏ i : Fin n, ε i)⁻¹ • recSymmDiffOp f n (fun _ ↦ 1) (fun i ↦ ε i • v i) u := by
  rw [recSymmDiffOp_unit_step, smul_smul,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hε i), one_smul]

/-- Permutation invariance of `ContDiff.recSymmDiffOp` under any index bijection `Fin n ≃ Fin n`.
-/
theorem recSymmDiffOp_comp_equiv (f : E → F) {n : ℕ} (σ : Fin n ≃ Fin n)
    (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp f n (ε ∘ σ) (v ∘ σ) u = recSymmDiffOp f n ε v u := by
  rw [recSymmDiffOp_eq_signSum, recSymmDiffOp_eq_signSum]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ ε]
  congr 1
  let Φ : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr σ.symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : (∏ i : Fin n, if Φ τ i then (1 : ℝ) else -1) =
      ∏ i : Fin n, if τ i then (1 : ℝ) else -1 :=
    Equiv.prod_comp σ (fun i ↦ if τ i then (1 : ℝ) else -1)
  have h2 : (∑ i : Fin n, ((if Φ τ i then (1 : ℝ) else -1) * ε (σ i)) • v (σ i)) =
      ∑ i : Fin n, ((if τ i then (1 : ℝ) else -1) * ε i) • v i := by
    have hterm : ∀ i : Fin n,
        ((if Φ τ i then (1 : ℝ) else -1) * ε (σ i)) • v (σ i) =
          ((if τ (σ i) then (1 : ℝ) else -1) * ε (σ i)) • v (σ i) := fun i ↦ by
      simp [Φ]
    simp_rw [hterm]
    exact Equiv.sum_comp σ (fun j ↦ ((if τ j then (1 : ℝ) else -1) * ε j) • v j)
  rw [h1, h2]

theorem recSymmDiffOp_eq_zero_of_dir_eq_zero (f : E → F) {n : ℕ} (ε : Fin n → ℝ)
    {v : Fin n → E} (i₀ : Fin n) (hv : v i₀ = 0) (u : E) :
    recSymmDiffOp f n ε v u = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₀).ne'
  subst hm
  rw [← recSymmDiffOp_comp_equiv f (Equiv.swap i₀ (Fin.last m)) ε v u, recSymmDiffOp_succ,
    show (v ∘ Equiv.swap i₀ (Fin.last m)) (Fin.last m) = 0 by simp [hv], symmDirDiff_zero_dir]

/-! ### 2. Exactness on constants, affine maps, multilinear maps, and polynomials -/

theorem recSymmDiffOp_affine_one (L : E →ₗ[ℝ] F) (b : F) {ε : Fin 1 → ℝ} (hε : ε 0 ≠ 0)
    (v : Fin 1 → E) (u : E) :
    recSymmDiffOp (fun x ↦ L x + b) 1 ε v u = L (v 0) := by
  rw [recSymmDiffOp_one]
  exact symmDirDiff_affine L b hε (v 0) u

private lemma recSymmDiffOp_affine_add_two (L : E →ₗ[ℝ] F) (b : F) (k : ℕ)
    (ε : Fin (k + 2) → ℝ) (v : Fin (k + 2) → E) (u : E) :
    recSymmDiffOp (fun x ↦ L x + b) (k + 2) ε v u = 0 := by
  induction k generalizing u with
  | zero =>
    rw [recSymmDiffOp_succ]
    by_cases hε0 : ε 0 = 0
    · exact recSymmDiffOp_eq_zero_of_step_eq_zero _ 0 hε0 v u
    · have hinner : recSymmDiffOp (fun x ↦ L x + b) 1 (Fin.init ε) (Fin.init v) =
          fun _ ↦ L (v 0) := funext fun y ↦ recSymmDiffOp_affine_one L b hε0 (Fin.init v) y
      rw [hinner, symmDirDiff_const]
  | succ k ih =>
    rw [recSymmDiffOp_succ]
    have hinner : recSymmDiffOp (fun x ↦ L x + b) (k + 2) (Fin.init ε) (Fin.init v) =
        fun _ ↦ 0 := funext fun y ↦ ih (Fin.init ε) (Fin.init v) y
    rw [hinner, symmDirDiff_const]

theorem recSymmDiffOp_affine_eq_zero (L : E →ₗ[ℝ] F) (b : F) {n : ℕ} (hn : 2 ≤ n)
    (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ L x + b) n ε v u = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact recSymmDiffOp_affine_add_two L b k ε v u

private def multilinearSignCount {m n : ℕ} (r : Fin m → Option (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun a : Fin m ↦ r a = some i).card

private lemma sum_multilinearSignCount_le {m n : ℕ} (r : Fin m → Option (Fin n)) :
    ∑ i : Fin n, multilinearSignCount r i ≤ m := by
  have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint
      (fun i ↦ Finset.univ.filter fun a : Fin m ↦ r a = some i) := by
    intro i _ j _ hij
    rw [Function.onFun_apply, Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_filter] at ha hb
    exact hij (Option.some.inj (ha.2.symm.trans hb.2))
  simp only [multilinearSignCount]
  rw [← Finset.card_biUnion (s := Finset.univ)
    (fun i _ j _ hij ↦ hdisj (Set.mem_univ i) (Set.mem_univ j) hij)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

private lemma multilinear_coeff_prod {m n : ℕ} (r : Fin m → Option (Fin n)) (w : Fin n → ℝ) :
    (∏ a : Fin m, Option.elim (r a) 1 w) = ∏ i : Fin n, w i ^ multilinearSignCount r i := by
  have heq : ∀ a : Fin m, Option.elim (r a) 1 w = ∏ i : Fin n, if r a = some i then w i else 1 := by
    intro a; cases r a with
    | none => simp
    | some j => simp
  simp_rw [heq]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp only [multilinearSignCount]

private lemma multilinear_diag_sigma_term {m n : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ E) F) (ε : Fin n → ℝ) (v : Fin n → E)
    (u : E) (σ : Fin n → Bool) :
    (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
        M (fun _ : Fin m ↦ u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i) =
      ∑ r : Fin m → Option (Fin n),
        ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
          ∏ i : Fin n, (if σ i then (1 : ℝ) else -1) ^ (1 + multilinearSignCount r i)) •
          M (fun a ↦ Option.elim (r a) u v) := by
  have hsum : u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i =
      ∑ k : Option (Fin n),
        (Option.elim k (1 : ℝ) fun i ↦ (if σ i then (1 : ℝ) else -1) * ε i) •
          Option.elim k u v := by
    simp [Fintype.sum_option]
  rw [show (fun _ : Fin m ↦ u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i) =
      fun _ : Fin m ↦ ∑ k : Option (Fin n),
        (Option.elim k (1 : ℝ) fun i ↦ (if σ i then (1 : ℝ) else -1) * ε i) •
          Option.elim k u v by rw [hsum]]
  rw [M.map_sum, Finset.smul_sum]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [M.map_smul_univ, smul_smul]
  congr 1
  simp only [RingHom.id_apply]
  rw [multilinear_coeff_prod r (fun i ↦ (if σ i then (1 : ℝ) else -1) * ε i),
    ← Finset.prod_mul_distrib]
  have hpow : ∀ i : Fin n, (if σ i then (1 : ℝ) else -1) *
      ((if σ i then (1 : ℝ) else -1) * ε i) ^ multilinearSignCount r i =
      ε i ^ multilinearSignCount r i *
        (if σ i then (1 : ℝ) else -1) ^ (1 + multilinearSignCount r i) := fun i ↦ by
    rw [mul_pow, pow_add, pow_one]; ring
  simp_rw [hpow]
  exact Finset.prod_mul_distrib

private lemma multilinear_diag_signSum_expansion {m n : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ E) F) (ε : Fin n → ℝ) (v : Fin n → E)
    (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u =
      ((2 : ℝ) ^ n * ∏ i : Fin n, ε i)⁻¹ •
        ∑ r : Fin m → Option (Fin n),
          ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
            ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) •
            M (fun a ↦ Option.elim (r a) u v) := by
  rw [recSymmDiffOp_eq_signSum]
  congr 1
  rw [Fintype.sum_congr _ _ (multilinear_diag_sigma_term M ε v u), Finset.sum_comm]
  have hprod_sum : ∀ r : Fin m → Option (Fin n),
      (∑ σ : Fin n → Bool,
        ∏ i : Fin n, (if σ i then (1 : ℝ) else -1) ^ (1 + multilinearSignCount r i)) =
        ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i)) := by
    intro r
    let g : Fin n → Bool → ℝ := fun i b ↦
      (if b then (1 : ℝ) else -1) ^ (1 + multilinearSignCount r i)
    have h := (Fintype.prod_sum g).symm
    change (∑ σ : Fin n → Bool, ∏ i : Fin n, g i (σ i)) = _
    rw [h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [g]
  refine Fintype.sum_congr _ _ fun r ↦ ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, hprod_sum r]

/-- Exact vanishing of `ContDiff.recSymmDiffOp` of order `n` on the diagonal `x ↦ M (fun _ ↦ x)`
of any multilinear map of arity `m < n`. -/
theorem recSymmDiffOp_multilinear_diag_eq_zero_of_lt {m n : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ E) F) (hmn : m < n) (ε : Fin n → ℝ)
    (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u = 0 := by
  rw [multilinear_diag_signSum_expansion]
  have hzero : ∀ r : Fin m → Option (Fin n),
      ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i)) = 0 := by
    intro r
    have hex : ∃ i : Fin n, multilinearSignCount r i = 0 := by
      by_contra hne
      push Not at hne
      have hge : ∀ i : Fin n, 1 ≤ multilinearSignCount r i := fun i ↦
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (hne i))
      have hsum : n ≤ ∑ i : Fin n, multilinearSignCount r i := by
        calc n = ∑ _i : Fin n, 1 := by simp
          _ ≤ ∑ i : Fin n, multilinearSignCount r i := Finset.sum_le_sum fun i _ ↦ hge i
      have hle := sum_multilinearSignCount_le r
      omega
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]
  simp [hzero]

private lemma odd_multilinearSignCount_eq_one_iff {n : ℕ} {r : Fin n → Option (Fin n)}
    (hr : ∀ i : Fin n, Odd (multilinearSignCount r i)) :
    ∃ σ : Equiv.Perm (Fin n), r = fun a ↦ some (σ a) := by
  have hc1 : ∀ i : Fin n, multilinearSignCount r i = 1 := by
    have hge : ∀ i : Fin n, 1 ≤ multilinearSignCount r i := fun i ↦ (hr i).pos
    have hle : ∑ i : Fin n, multilinearSignCount r i ≤ n := sum_multilinearSignCount_le r
    have heq : (∑ _i : Fin n, (1 : ℕ)) = ∑ i : Fin n, multilinearSignCount r i :=
      le_antisymm (Finset.sum_le_sum fun i _ ↦ hge i) (by simpa using hle)
    intro i
    exact ((Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hge j)).mp heq i (Finset.mem_univ i)).symm
  have hex : ∀ i : Fin n, ∃! a : Fin n, r a = some i := fun i ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hc1 i)
    have ha_mem : a ∈ Finset.univ.filter fun b : Fin n ↦ r b = some i := by
      rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, (Finset.mem_filter.mp ha_mem).2, fun b hb ↦ ?_⟩
    exact Finset.mem_singleton.mp (ha ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)
  choose inv hinv _ using hex
  have hfin_inj : Function.Injective inv := fun i j hij ↦ by
    have h1 := hinv i; have h2 := hinv j; rw [hij] at h1
    exact Option.some.inj (h1.symm.trans h2)
  let eInv : Equiv.Perm (Fin n) :=
    Equiv.ofBijective inv ((Fintype.bijective_iff_injective_and_card inv).mpr ⟨hfin_inj, rfl⟩)
  refine ⟨eInv.symm, funext fun a ↦ ?_⟩
  have ha := hinv (eInv.symm a)
  rwa [show inv (eInv.symm a) = eInv (eInv.symm a) from rfl, eInv.apply_symm_apply] at ha

/-- Exact permutation-sum evaluation of `ContDiff.recSymmDiffOp` of order `n` on the diagonal
`x ↦ M (fun _ ↦ x)` of an `n`-multilinear map. -/
theorem recSymmDiffOp_multilinear_diag_eq {n : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) F) {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0)
    (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u =
      ∑ σ : Equiv.Perm (Fin n), M (v ∘ σ) := by
  rw [multilinear_diag_signSum_expansion]
  have hvanish : ∀ r : Fin n → Option (Fin n),
      ¬ (∀ i : Fin n, Odd (multilinearSignCount r i)) →
        (∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) = 0 := by
    intro r hnot; push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [pow_add, pow_one, hi₀.neg_one_pow]; norm_num
  have hfilt :
      (∑ r : Fin n → Option (Fin n),
        ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
          ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) •
          M (fun a ↦ Option.elim (r a) u v)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin n → Option (Fin n) ↦
          ∀ i : Fin n, Odd (multilinearSignCount r i)),
          ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
            ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) •
            M (fun a ↦ Option.elim (r a) u v) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin n → Option (Fin n) ↦ ∀ i : Fin n, Odd (multilinearSignCount r i))]
    have hzero : ∑ r ∈ Finset.univ.filter (fun r : Fin n → Option (Fin n) ↦
        ¬∀ i : Fin n, Odd (multilinearSignCount r i)),
        ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
          ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) •
          M (fun a ↦ Option.elim (r a) u v) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [hvanish r (Finset.mem_filter.mp hr).2, mul_zero, zero_smul]
    rw [hzero, add_zero]
  have hsum_perm :
      (∑ r ∈ Finset.univ.filter (fun r : Fin n → Option (Fin n) ↦
          ∀ i : Fin n, Odd (multilinearSignCount r i)),
        ((∏ i : Fin n, ε i ^ multilinearSignCount r i) *
          ∏ i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + multilinearSignCount r i))) •
          M (fun a ↦ Option.elim (r a) u v)) =
        ∑ σ : Equiv.Perm (Fin n), ((2 : ℝ) ^ n * ∏ i : Fin n, ε i) • M (v ∘ σ) := by
    refine (Finset.sum_bij (fun σ _ ↦ fun a ↦ some (σ a)) ?_ ?_ ?_ ?_).symm
    · intro σ _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
      have heq : (Finset.univ.filter fun a : Fin n ↦ some (σ a) = some i) = {σ.symm i} := by
        ext a; simp [Equiv.eq_symm_apply]
      rw [multilinearSignCount, heq, Finset.card_singleton]
      exact odd_one
    · intro σ₁ _ σ₂ _ h; exact Equiv.ext fun a ↦ Option.some.inj (congrFun h a)
    · intro r hr
      obtain ⟨σ, rfl⟩ := odd_multilinearSignCount_eq_one_iff (Finset.mem_filter.mp hr).2
      exact ⟨σ, Finset.mem_univ σ, rfl⟩
    · intro σ _
      have hc : ∀ i : Fin n, multilinearSignCount (fun a ↦ some (σ a)) i = 1 := fun i ↦ by
        have heq : (Finset.univ.filter fun a : Fin n ↦ some (σ a) = some i) = {σ.symm i} := by
          ext a; simp [Equiv.eq_symm_apply]
        rw [multilinearSignCount, heq, Finset.card_singleton]
      simp_rw [hc, pow_one]
      have htwo : ∏ _i : Fin n, ((1 : ℝ) + (-1 : ℝ) ^ (1 + 1)) = (2 : ℝ) ^ n := by norm_num
      rw [htwo, mul_comm (∏ i : Fin n, ε i) ((2 : ℝ) ^ n)]
      rfl
  rw [hfilt, hsum_perm, ← Finset.smul_sum, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero n two_ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hε i)), one_smul]

/-- Exact factorial multiple for `ContDiff.recSymmDiffOp` on the diagonal of a symmetric
`n`-multilinear map. -/
theorem recSymmDiffOp_multilinear_diag_eq_factorial_smul {n : ℕ}
    (M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ E) F)
    (hMsymm : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → E), M (w ∘ σ) = M w)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u = (n.factorial : ℝ) • M v := by
  rw [recSymmDiffOp_multilinear_diag_eq M hε v u]
  simp_rw [hMsymm _ v]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]

private def prodMultilinear (m : ℕ) : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m ↦ ℝ) ℝ where
  toFun x := ∏ i : Fin m, x i
  map_update_add' x i a b := by simp [Finset.prod_update_of_mem, add_mul]
  map_update_smul' x i c a := by simp [Finset.prod_update_of_mem, mul_assoc]

private lemma prodMultilinear_symm (m : ℕ) (σ : Equiv.Perm (Fin m)) (w : Fin m → ℝ) :
    prodMultilinear m (w ∘ σ) = prodMultilinear m w :=
  Equiv.prod_comp σ w

private lemma recSymmDiffOp_finset_sum {α : Type*} (s : Finset α) (f : α → E → F)
    (n : ℕ) (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ ∑ a ∈ s, f a x) n ε v u =
      ∑ a ∈ s, recSymmDiffOp (f a) n ε v u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change recSymmDiffOp (0 : E → F) n ε v u = 0
    exact recSymmDiffOp_zero_fun n ε v u
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [recSymmDiffOp_add, ih]

private lemma recSymmDiffOp_pow_eq_zero_of_lt {k n : ℕ} (hk : k < n) (ε : Fin n → ℝ)
    (v : Fin n → ℝ) (u : ℝ) :
    recSymmDiffOp (fun t : ℝ ↦ t ^ k) n ε v u = 0 := by
  simpa [prodMultilinear] using
    recSymmDiffOp_multilinear_diag_eq_zero_of_lt (prodMultilinear k) hk ε v u

/-- Exact vanishing of `ContDiff.recSymmDiffOp` of order `n` on univariate polynomials of degree
strictly less than `n`. -/
theorem recSymmDiffOp_polynomial_eq_zero_of_natDegree_lt (P : Polynomial ℝ) {n : ℕ}
    (hdeg : P.natDegree < n) (ε : Fin n → ℝ) (v : Fin n → ℝ) (u : ℝ) :
    recSymmDiffOp (fun t ↦ P.eval t) n ε v u = 0 := by
  have heval : (fun t ↦ P.eval t) = fun t ↦ ∑ k ∈ P.support, P.coeff k • t ^ k :=
    funext fun t ↦ by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; rfl
  rw [heval, recSymmDiffOp_finset_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [recSymmDiffOp_smul,
    recSymmDiffOp_pow_eq_zero_of_lt ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hdeg),
    smul_zero]

/-- Exact evaluation of `ContDiff.recSymmDiffOp` of order `n` on `t ↦ t ^ n`. -/
theorem recSymmDiffOp_pow_eq_factorial_mul (n : ℕ) {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0)
    (v : Fin n → ℝ) (u : ℝ) :
    recSymmDiffOp (fun t : ℝ ↦ t ^ n) n ε v u = (n.factorial : ℝ) * ∏ i : Fin n, v i := by
  simpa [prodMultilinear, smul_eq_mul] using
    recSymmDiffOp_multilinear_diag_eq_factorial_smul (prodMultilinear n)
      (prodMultilinear_symm n) hε v u

/-- Exact evaluation of `ContDiff.recSymmDiffOp` of order `n` on univariate polynomials of degree
at most `n`. -/
theorem recSymmDiffOp_polynomial_eq_factorial_mul (P : Polynomial ℝ) {n : ℕ}
    (hdeg : P.natDegree ≤ n) {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → ℝ) (u : ℝ) :
    recSymmDiffOp (fun t ↦ P.eval t) n ε v u =
      (n.factorial : ℝ) * P.coeff n * ∏ i : Fin n, v i := by
  have heval : (fun t ↦ P.eval t) = fun t ↦ ∑ k ∈ P.support, P.coeff k • t ^ k :=
    funext fun t ↦ by rw [Polynomial.eval_eq_sum, Polynomial.sum_def]; rfl
  rw [heval, recSymmDiffOp_finset_sum]
  by_cases hn : n ∈ P.support
  · rw [← Finset.add_sum_erase _ _ hn, recSymmDiffOp_smul,
      recSymmDiffOp_pow_eq_factorial_mul n hε v u]
    have hrest : ∑ k ∈ P.support.erase n, recSymmDiffOp (fun t ↦ P.coeff k • t ^ k) n ε v u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_erase] at hk
        rw [recSymmDiffOp_smul, recSymmDiffOp_pow_eq_zero_of_lt
          (lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp k hk.2).trans hdeg) hk.1),
          smul_zero]
    rw [hrest, add_zero, smul_eq_mul]; ring
  · have hc : P.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    have hzero : ∑ k ∈ P.support, recSymmDiffOp (fun t ↦ P.coeff k • t ^ k) n ε v u = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hne : k ≠ n := fun h ↦ hn (h ▸ hk)
        rw [recSymmDiffOp_smul, recSymmDiffOp_pow_eq_zero_of_lt
          (lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg) hne), smul_zero]
    rw [hzero, hc, mul_zero, zero_mul]

end AlgebraicOperators

/-! ### 3. Symmetric integral representation and $\mathcal{O}(\varepsilon^2)$ convergence -/

section IntegralAndConvergence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem recSymmDiffOp_continuousMultilinear_diag_eq_zero_of_lt {m n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ E) F) (hmn : m < n)
    (ε : Fin n → ℝ) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u = 0 :=
  recSymmDiffOp_multilinear_diag_eq_zero_of_lt M.toMultilinearMap hmn ε v u

theorem recSymmDiffOp_continuousMultilinear_diag_eq {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F) {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0)
    (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u =
      ∑ σ : Equiv.Perm (Fin n), M (v ∘ σ) :=
  recSymmDiffOp_multilinear_diag_eq M.toMultilinearMap hε v u

theorem recSymmDiffOp_continuousMultilinear_diag_eq_factorial_smul {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) F)
    (hMsymm : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → E), M (w ∘ σ) = M w)
    {ε : Fin n → ℝ} (hε : ∀ i, ε i ≠ 0) (v : Fin n → E) (u : E) :
    recSymmDiffOp (fun x ↦ M (fun _ ↦ x)) n ε v u = (n.factorial : ℝ) • M v :=
  recSymmDiffOp_multilinear_diag_eq_factorial_smul M.toMultilinearMap hMsymm hε v u

/-- **First-order symmetric integral representation** along a segment on which `f` is `C¹`. -/
theorem symmDirDiff_eq_integral_of_contDiffAt [CompleteSpace F] {f : E → F} {u v : E}
    {ε : ℝ} (hε : ε ≠ 0)
    (hf : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ 1 f (u + (s * ε) • v)) :
    symmDirDiff f ε v u =
      (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1, fderiv ℝ f (u + (s * ε) • v) v := by
  let g : ℝ → F := fun s ↦ f (u + (s * ε) • v)
  let g' : ℝ → F := fun s ↦ ε • fderiv ℝ f (u + (s * ε) • v) v
  have hg_deriv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt g (g' s) s := fun s hs ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
    have hline : HasDerivAt (fun t : ℝ ↦ u + (t * ε) • v) (ε • v) s := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * ε) (1 * ε) s := (hasDerivAt_id' s).mul_const ε
      rw [one_mul] at hm
      simpa only [add_zero] using (hm.smul_const v).const_add u
    have hd : HasFDerivAt f (fderiv ℝ f (u + (s * ε) • v)) (u + (s * ε) • v) :=
      ((hf s hs).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [g, g', Function.comp_def, map_smul] using hd.comp_hasDerivAt s hline
  have hg'_cont : ContinuousOn g' (Set.uIcc (-1 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    intro s hs
    have hcont_fd : ContinuousAt (fderiv ℝ f) (u + (s * ε) • v) :=
      (hf s hs).continuousAt_fderiv one_ne_zero
    have hcomp : ContinuousAt (fun t : ℝ ↦ fderiv ℝ f (u + (t * ε) • v)) s :=
      hcont_fd.comp (f := fun t : ℝ ↦ u + (t * ε) • v) (by fun_prop)
    have hev : ContinuousAt (fun t : ℝ ↦ fderiv ℝ f (u + (t * ε) • v) v) s :=
      (ContinuousLinearMap.apply ℝ F v).continuous.continuousAt.comp hcomp
    exact (hev.const_smul ε).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_cont.intervalIntegrable
  have hdiff : f (u + ε • v) - f (u - ε • v) =
      ε • ∫ s in (-1 : ℝ)..1, fderiv ℝ f (u + (s * ε) • v) v := by
    have hg1 : g 1 = f (u + ε • v) := by simp [g]
    have hg_neg1 : g (-1) = f (u - ε • v) := by simp [g, sub_eq_add_neg]
    rw [← hg1, ← hg_neg1, ← hftc, ← intervalIntegral.integral_smul]
  rw [symmDirDiff_def, hdiff, smul_smul]
  congr 1
  field_simp [hε]

/-- **First-order symmetric integral representation** for globally `C¹` functions. -/
theorem symmDirDiff_eq_integral [CompleteSpace F] {f : E → F} (hf : ContDiff ℝ 1 f)
    {ε : ℝ} (hε : ε ≠ 0) (v u : E) :
    symmDirDiff f ε v u =
      (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1, fderiv ℝ f (u + (s * ε) • v) v :=
  symmDirDiff_eq_integral_of_contDiffAt hε fun _ _ ↦ hf.contDiffAt

/-- **First-order symmetric integral representation** on an open set `U` containing the segment
between `u - ε • v` and `u + ε • v`. -/
theorem symmDirDiff_eq_integral_of_contDiffOn [CompleteSpace F] {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) {u v : E} {ε : ℝ} (hε : ε ≠ 0)
    (hseg : ∀ s ∈ Set.Icc (-1 : ℝ) 1, u + (s * ε) • v ∈ U) :
    symmDirDiff f ε v u =
      (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1, fderiv ℝ f (u + (s * ε) • v) v :=
  symmDirDiff_eq_integral_of_contDiffAt hε fun s hs ↦ hf.contDiffAt (hU.mem_nhds (hseg s hs))

/-- **First-order symmetric integral representation** on an open ball `Metric.ball u R`. -/
theorem symmDirDiff_eq_integral_of_contDiffOn_ball [CompleteSpace F] {f : E → F} {u v : E}
    {R ε : ℝ} (hf : ContDiffOn ℝ 1 f (Metric.ball u R)) (hε : ε ≠ 0) (hR : |ε| * ‖v‖ < R) :
    symmDirDiff f ε v u =
      (1 / 2 : ℝ) • ∫ s in (-1 : ℝ)..1, fderiv ℝ f (u + (s * ε) • v) v := by
  refine symmDirDiff_eq_integral_of_contDiffOn Metric.isOpen_ball hf hε fun s hs ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
    mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg ε) (norm_nonneg v)) (abs_le.mpr hs)).trans_lt
    hR

theorem hasFDerivAt_recSymmDiffOp {f : E → F} {n : ℕ} {ε : Fin n → ℝ} {v : Fin n → E}
    {u : E}
    (hf : ∀ σ : Fin n → Bool,
      DifferentiableAt ℝ f (u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)) :
    HasFDerivAt (recSymmDiffOp f n ε v) (recSymmDiffOp (fderiv ℝ f) n ε v u) u := by
  rw [show recSymmDiffOp f n ε v = fun x ↦ ((2 : ℝ) ^ n * ∏ i : Fin n, ε i)⁻¹ •
      ∑ σ : Fin n → Bool, (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
        f (x + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i) from
      funext fun x ↦ recSymmDiffOp_eq_signSum f n ε v x]
  rw [recSymmDiffOp_eq_signSum (fderiv ℝ f) n ε v u]
  have hsum : HasFDerivAt
      (fun x ↦ ∑ σ : Fin n → Bool, (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
        f (x + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i))
      (∑ σ : Fin n → Bool, (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
        fderiv ℝ f (u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)) u := by
    refine HasFDerivAt.fun_sum (𝕜 := ℝ) fun σ _ ↦ ?_
    have htr : HasFDerivAt
        (fun x ↦ x + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)
        (ContinuousLinearMap.id ℝ E) u :=
      (hasFDerivAt_id u).add_const (∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)
    exact ((hf σ).hasFDerivAt.comp u htr).const_smul
      (∏ i : Fin n, if σ i then (1 : ℝ) else -1)
  exact hsum.const_smul ((2 : ℝ) ^ n * ∏ i : Fin n, ε i)⁻¹

theorem fderiv_recSymmDiffOp_apply {f : E → F} {n : ℕ} {ε : Fin n → ℝ} {v : Fin n → E}
    {u : E} (w : E)
    (hf : ∀ σ : Fin n → Bool,
      DifferentiableAt ℝ f (u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)) :
    fderiv ℝ (recSymmDiffOp f n ε v) u w =
      recSymmDiffOp (fun z ↦ fderiv ℝ f z w) n ε v u := by
  rw [(hasFDerivAt_recSymmDiffOp hf).fderiv]
  let ev : (E →L[ℝ] F) →ₗ[ℝ] F :=
    { toFun := fun L ↦ L w
      map_add' := fun L₁ L₂ ↦ rfl
      map_smul' := fun c L ↦ rfl }
  exact (recSymmDiffOp_comp_linearMap ev (fderiv ℝ f) n ε v u).symm

theorem contDiffAt_recSymmDiffOp {f : E → F} {m : ℕ∞ω} {n : ℕ} {ε : Fin n → ℝ}
    {v : Fin n → E} {u : E}
    (hf : ∀ σ : Fin n → Bool,
      ContDiffAt ℝ m f (u + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i)) :
    ContDiffAt ℝ m (recSymmDiffOp f n ε v) u := by
  rw [show recSymmDiffOp f n ε v = fun x ↦ ((2 : ℝ) ^ n * ∏ i : Fin n, ε i)⁻¹ •
      ∑ σ : Fin n → Bool, (∏ i : Fin n, if σ i then (1 : ℝ) else -1) •
        f (x + ∑ i : Fin n, ((if σ i then (1 : ℝ) else -1) * ε i) • v i) from
      funext fun x ↦ recSymmDiffOp_eq_signSum f n ε v x]
  refine ContDiffAt.const_smul _ ?_
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.const_smul _ ?_
  exact (hf σ).comp u (contDiffAt_id.add contDiffAt_const)


end IntegralAndConvergence

end ContDiff

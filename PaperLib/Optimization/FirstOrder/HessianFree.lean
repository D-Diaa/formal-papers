/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hessian-Free Inequalities for Functions with Lipschitz Continuous Hessian

Discrete, two-point trapezoidal, continuous, and velocity-integrated Hessian-free inequalities for
functions `f : E → ℝ` on a real Hilbert space `E` satisfying
`PaperLib.Optimization.HasLipschitzHessian M f`:

1. **Discrete Hessian-free inequality (`Optimization.hessianFree_norm_gradient_sum_sub_le`)**:
   for convex combinations `∑ i ∈ s, lam i • z i`, bounds
   `‖gradient f (∑ i ∈ s, lam i • z i) - ∑ i ∈ s, lam i • gradient f (z i)‖` by
   `(M / 2) * ∑ i ∈ s, lam i * ‖z i - z̄‖ ^ 2` and by the ordered pairwise sum
   `(M / 2) * ∑ i ∈ s, ∑ j ∈ s with i < j, lam i * lam j * ‖z i - z j‖ ^ 2`
   (including `Fin n` and double-sum forms).
2. **Two-point trapezoidal Hessian-free inequality
   (`Optimization.hessianFree_abs_sub_sub_half_inner_add_le`)**:
   `|f x - f y - (1 / 2) * ⟪gradient f x + gradient f y, x - y⟫| ≤ (M / 12) * ‖x - y‖ ^ 3`,
   together with the one-sided form `Optimization.hessianFree_sub_le_half_inner_add_cubic`.
3. **Continuous Hessian-free inequality
   (`Optimization.hessianFree_norm_gradient_intervalIntegral_sub_le`)**:
   for nonnegative `IntervalIntegrable` weights `w` with `∫ s in a..b, w s = 1` and continuous
   trajectories `z` on `[a, b]`, bounds
   `‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖` in terms of
   variance, square double integrals, triangular iterated integrals, and product set integrals.
4. **Velocity-integrated trajectory bridges**:
   continuous and discrete velocity kernels (`Optimization.hessianFreeContKernel`,
   `Optimization.hessianFreeDiscKernel`) and trajectory-velocity gradient bounds
   `Optimization.hessianFree_norm_gradient_intervalIntegral_le_add_kernel` and
   `Optimization.hessianFree_norm_gradient_sum_le_add_kernel`.
5. **Non-vacuity and sharpness witnesses**: exact attainment of `M / 12` on `x ↦ x ^ 3 / 6`,
   sharpness refutation for every `c < M / 12`, and multivariate `EuclideanSpace ℝ (Fin 2)`
   witnesses.

## Main declarations

- **Discrete Hessian-free inequalities**:
  `Optimization.convex_combination_pairwise_norm_sq`,
  `Optimization.hessianFree_norm_gradient_sum_sub_le`,
  `Optimization.hessianFree_norm_gradient_sum_sub_le_half_sum_lt`,
  `Optimization.hessianFree_norm_gradient_fin_sum_sub_le`.
- **Two-point trapezoidal inequalities**:
  `Optimization.hessianFree_abs_sub_sub_half_inner_add_le`,
  `Optimization.hessianFree_sub_le_half_inner_add_cubic`.
- **Continuous Hessian-free inequalities**:
  `Optimization.hessianFree_norm_gradient_intervalIntegral_sub_le`,
  `Optimization.hessianFree_norm_gradient_intervalIntegral_sub_le_double`,
  `Optimization.hessianFree_norm_gradient_intervalIntegral_sub_le_iter`,
  `Optimization.hessianFree_norm_gradient_intervalIntegral_sub_le_set`.
- **Velocity kernels and trajectory bridges**:
  `Optimization.hessianFreeContKernel`, `Optimization.hessianFreeContKernel_def`,
  `Optimization.hessianFreeContKernel_nonneg`, `Optimization.hessianFreeDiscKernel`,
  `Optimization.hessianFreeDiscKernel_def`, `Optimization.hessianFreeDiscKernel_nonneg`,
  `Optimization.hessianFree_norm_gradient_intervalIntegral_le_add_kernel`,
  `Optimization.hessianFree_norm_gradient_sum_le_add_kernel`.
- **Witnesses**:
  `Optimization.hessianFree_trapezoid_cube_sharp`,
  `Optimization.not_hessianFree_trapezoid_of_lt`,
  `Optimization.hessianFree_finTwo_witness`,
  `Optimization.hessianFree_finTwo_witness_ineqs`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace BigOperators

namespace Optimization

/-! ### 1. Variance and ordered-sum algebraic identities -/

section VarianceAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pairwise squared-distance identity for an affine combination `∑ i ∈ s, lam i = 1`:
`∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z i - z j‖ ^ 2 = 2 * ∑ i ∈ s, lam i * ‖z i - z̄‖ ^ 2`. -/
theorem convex_combination_pairwise_norm_sq {ι : Type*} (s : Finset ι) (lam : ι → ℝ)
    (z : ι → E) (hlam_sum : ∑ i ∈ s, lam i = 1) :
    ∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z i - z j‖ ^ 2 =
      2 * ∑ i ∈ s, lam i * ‖z i - ∑ k ∈ s, lam k • z k‖ ^ 2 := by
  set zbar : E := ∑ k ∈ s, lam k • z k
  have hzero : ∑ i ∈ s, lam i • (z i - zbar) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum, one_smul, sub_self,
      zbar]
  have hexp : ∀ i ∈ s, ∀ j ∈ s,
      lam i * lam j * ‖z i - z j‖ ^ 2 =
        lam i * lam j * ‖z i - zbar‖ ^ 2 -
          2 * ⟪lam i • (z i - zbar), lam j • (z j - zbar)⟫ +
          lam i * lam j * ‖z j - zbar‖ ^ 2 := by
    intro i _ j _
    have hsub : z i - z j = (z i - zbar) - (z j - zbar) := by abel
    rw [hsub, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
    ring
  calc ∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z i - z j‖ ^ 2
      = ∑ i ∈ s, ∑ j ∈ s,
          (lam i * lam j * ‖z i - zbar‖ ^ 2 -
            2 * ⟪lam i • (z i - zbar), lam j • (z j - zbar)⟫ +
            lam i * lam j * ‖z j - zbar‖ ^ 2) :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hexp i hi j hj
    _ = (∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z i - zbar‖ ^ 2) -
          (∑ i ∈ s, ∑ j ∈ s, 2 * ⟪lam i • (z i - zbar), lam j • (z j - zbar)⟫) +
          (∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z j - zbar‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (∑ i ∈ s, lam i * ‖z i - zbar‖ ^ 2) - 0 +
          (∑ j ∈ s, lam j * ‖z j - zbar‖ ^ 2) := by
        have hterm1 : (∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z i - zbar‖ ^ 2) =
            ∑ i ∈ s, lam i * ‖z i - zbar‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : ∑ j ∈ s, lam i * lam j * ‖z i - zbar‖ ^ 2 =
              (lam i * ‖z i - zbar‖ ^ 2) * ∑ j ∈ s, lam j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [h1, hlam_sum, mul_one]
        have hterm2 : (∑ i ∈ s, ∑ j ∈ s, 2 * ⟪lam i • (z i - zbar), lam j • (z j - zbar)⟫) =
            0 := by
          have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * ⟪lam i • (z i - zbar), lam j • (z j - zbar)⟫ =
              2 * ⟪∑ i ∈ s, lam i • (z i - zbar), ∑ j ∈ s, lam j • (z j - zbar)⟫ := by
            simp_rw [← Finset.mul_sum, sum_inner, inner_sum]
          rw [h2, hzero, inner_zero_left, mul_zero]
        have hterm3 : (∑ i ∈ s, ∑ j ∈ s, lam i * lam j * ‖z j - zbar‖ ^ 2) =
            ∑ j ∈ s, lam j * ‖z j - zbar‖ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h3 : ∑ i ∈ s, lam i * lam j * ‖z j - zbar‖ ^ 2 =
              (lam j * ‖z j - zbar‖ ^ 2) * ∑ i ∈ s, lam i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h3, hlam_sum, mul_one]
        rw [hterm1, hterm2, hterm3]
    _ = 2 * ∑ i ∈ s, lam i * ‖z i - zbar‖ ^ 2 := by ring

private lemma ordered_double_sum_eq_half {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (g : ι → ι → ℝ) (hsymm : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    ∑ i ∈ s, ∑ j ∈ s with i < j, g i j = (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, g i j := by
  have hsplit : ∀ i ∈ s,
      ∑ j ∈ s, g i j =
        (∑ j ∈ s with i < j, g i j) + g i i + (∑ j ∈ s with j < i, g i j) := by
    intro i hi
    have hlt : ∑ j ∈ s with i < j, g i j + ∑ j ∈ s with ¬ (i < j), g i j = ∑ j ∈ s, g i j :=
      Finset.sum_filter_add_sum_filter_not s (fun j ↦ i < j) (g i)
    have hle : ∑ j ∈ s with ¬ (i < j), g i j =
        g i i + ∑ j ∈ s with j < i, g i j := by
      have h1 : (s.filter fun j ↦ ¬ (i < j)) = insert i (s.filter fun j ↦ j < i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
        constructor
        · rintro ⟨hj, hji⟩
          rcases lt_or_eq_of_le hji with hlt' | rfl
          · exact Or.inr ⟨hj, hlt'⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hj, hji⟩)
          · exact ⟨hi, le_rfl⟩
          · exact ⟨hj, hji.le⟩
      rw [h1, Finset.sum_insert (by simp)]
    linarith
  have htot : ∑ i ∈ s, ∑ j ∈ s, g i j =
      (∑ i ∈ s, ∑ j ∈ s with i < j, g i j) +
        (∑ i ∈ s, ∑ j ∈ s with j < i, g i j) := by
    calc ∑ i ∈ s, ∑ j ∈ s, g i j
        = ∑ i ∈ s, ((∑ j ∈ s with i < j, g i j) + 0 + (∑ j ∈ s with j < i, g i j)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hsplit i hi, hdiag i]
      _ = (∑ i ∈ s, ∑ j ∈ s with i < j, g i j) +
            (∑ i ∈ s, ∑ j ∈ s with j < i, g i j) := by
          simp [Finset.sum_add_distrib]
  have hswap : ∑ i ∈ s, ∑ j ∈ s with j < i, g i j =
      ∑ j ∈ s, ∑ i ∈ s with j < i, g j i := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [hsymm]
  linarith

end VarianceAlgebra

/-! ### 2. Continuous and discrete velocity kernels -/

section Kernels

/-- Continuous velocity kernel
`F_w(a, b; τ) = ∫_{a}^{τ} ∫_{τ}^{b} w(s₁) w(s₂) (s₂ - s₁) ds₂ ds₁`. -/
def hessianFreeContKernel (w : ℝ → ℝ) (a b τ : ℝ) : ℝ :=
  ∫ s₁ in a..τ, ∫ s₂ in τ..b, w s₁ * w s₂ * (s₂ - s₁)

/-- Definitional unfolding of `Optimization.hessianFreeContKernel`. -/
theorem hessianFreeContKernel_def (w : ℝ → ℝ) (a b τ : ℝ) :
    hessianFreeContKernel w a b τ =
      ∫ s₁ in a..τ, ∫ s₂ in τ..b, w s₁ * w s₂ * (s₂ - s₁) := rfl

@[simp, grind =]
theorem hessianFreeContKernel_left (w : ℝ → ℝ) (a b : ℝ) :
    hessianFreeContKernel w a b a = 0 := by
  simp [hessianFreeContKernel]

@[simp, grind =]
theorem hessianFreeContKernel_right (w : ℝ → ℝ) (a b : ℝ) :
    hessianFreeContKernel w a b b = 0 := by
  simp [hessianFreeContKernel]

/-- Nonnegativity of `hessianFreeContKernel` on `[a, b]` when `w ≥ 0` on `[a, b]`. -/
theorem hessianFreeContKernel_nonneg {w : ℝ → ℝ} {a b τ : ℝ} (haτ : a ≤ τ) (hτb : τ ≤ b)
    (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s) :
    0 ≤ hessianFreeContKernel w a b τ := by
  rw [hessianFreeContKernel_def]
  refine intervalIntegral.integral_nonneg haτ fun s₁ hs₁ ↦ ?_
  refine intervalIntegral.integral_nonneg hτb fun s₂ hs₂ ↦ ?_
  have hs₁_mem : s₁ ∈ Icc a b := ⟨hs₁.1, hs₁.2.trans hτb⟩
  have hs₂_mem : s₂ ∈ Icc a b := ⟨haτ.trans hs₂.1, hs₂.2⟩
  exact mul_nonneg (mul_nonneg (hw_nn s₁ hs₁_mem) (hw_nn s₂ hs₂_mem))
    (sub_nonneg.2 (hs₁.2.trans hs₂.1))

/-- Discrete velocity kernel
`F_w(m, n; τ) = ∑_{s₁ = m}^{τ} ∑_{s₂ = τ + 1}^{n - 1} w(s₁) w(s₂) (s₂ - s₁)`. -/
def hessianFreeDiscKernel (w : ℕ → ℝ) (m n τ : ℕ) : ℝ :=
  ∑ s₁ ∈ Finset.Icc m τ, ∑ s₂ ∈ Finset.Ico (τ + 1) n, w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ))

/-- Definitional unfolding of `Optimization.hessianFreeDiscKernel`. -/
theorem hessianFreeDiscKernel_def (w : ℕ → ℝ) (m n τ : ℕ) :
    hessianFreeDiscKernel w m n τ =
      ∑ s₁ ∈ Finset.Icc m τ, ∑ s₂ ∈ Finset.Ico (τ + 1) n, w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ)) :=
  rfl

@[simp, grind =]
theorem hessianFreeDiscKernel_of_le {w : ℕ → ℝ} {m n τ : ℕ} (h : n ≤ τ + 1) :
    hessianFreeDiscKernel w m n τ = 0 := by
  simp [hessianFreeDiscKernel, Finset.Ico_eq_empty_of_le h]

/-- Nonnegativity of `hessianFreeDiscKernel` when `w ≥ 0` on `Finset.Ico m n`. -/
theorem hessianFreeDiscKernel_nonneg {w : ℕ → ℝ} {m n τ : ℕ}
    (hw_nn : ∀ s ∈ Finset.Ico m n, 0 ≤ w s) :
    0 ≤ hessianFreeDiscKernel w m n τ := by
  rw [hessianFreeDiscKernel_def]
  refine Finset.sum_nonneg fun s₁ hs₁ ↦ Finset.sum_nonneg fun s₂ hs₂ ↦ ?_
  rw [Finset.mem_Icc] at hs₁
  rw [Finset.mem_Ico] at hs₂
  have hs₁_lt : s₁ < s₂ := lt_of_le_of_lt hs₁.2 (Nat.lt_of_succ_le hs₂.1)
  have hs₁_mem : s₁ ∈ Finset.Ico m n := Finset.mem_Ico.2 ⟨hs₁.1, hs₁_lt.trans hs₂.2⟩
  have hs₂_mem : s₂ ∈ Finset.Ico m n :=
    Finset.mem_Ico.2 ⟨hs₁.1.trans (hs₁_lt.le), hs₂.2⟩
  exact mul_nonneg (mul_nonneg (hw_nn s₁ hs₁_mem) (hw_nn s₂ hs₂_mem))
    (sub_nonneg.2 (Nat.cast_le.2 hs₁_lt.le))

end Kernels

/-! ### 3. Core Hessian-free inequalities on real Hilbert spaces -/

open TauCeti PaperLib.Optimization

section CoreHessianFree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Discrete Hessian-free inequality (variance form).**
For any convex combination `z̄ = ∑ i ∈ s, lam i • z i` (`lam i ≥ 0`, `∑ i ∈ s, lam i = 1`),
`‖∇ f z̄ - ∑ i ∈ s, lam i • ∇ f (z i)‖ ≤ (M / 2) * ∑ i ∈ s, lam i * ‖z i - z̄‖ ^ 2`. -/
theorem hessianFree_norm_gradient_sum_sub_le {M : ℝ} {f : E → ℝ} (hf : HasLipschitzHessian M f)
    {ι : Type*} (s : Finset ι) (lam : ι → ℝ) (z : ι → E)
    (hlam_nn : ∀ i ∈ s, 0 ≤ lam i) (hlam_sum : ∑ i ∈ s, lam i = 1) :
    ‖gradient f (∑ i ∈ s, lam i • z i) - ∑ i ∈ s, lam i • gradient f (z i)‖ ≤
      (M / 2) * ∑ i ∈ s, lam i * ‖z i - ∑ j ∈ s, lam j • z j‖ ^ 2 := by
  set zbar : E := ∑ i ∈ s, lam i • z i
  let H := hessianOperator f zbar
  have hH_sum : ∑ i ∈ s, lam i • H (z i - zbar) = 0 := by
    have hlin : ∑ i ∈ s, lam i • H (z i - zbar) = H (∑ i ∈ s, lam i • (z i - zbar)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
    rw [hlin]
    have hzero : ∑ i ∈ s, lam i • (z i - zbar) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum, one_smul, sub_self,
        zbar]
    rw [hzero, map_zero]
  have hgrad_id : ∑ i ∈ s, lam i • gradient f (z i) - gradient f zbar =
      ∑ i ∈ s, lam i • (gradient f (z i) - gradient f zbar - H (z i - zbar)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hlam_sum, one_smul]
    rw [hH_sum, sub_zero]
  calc ‖gradient f zbar - ∑ i ∈ s, lam i • gradient f (z i)‖
      = ‖∑ i ∈ s, lam i • gradient f (z i) - gradient f zbar‖ := norm_sub_rev _ _
    _ = ‖∑ i ∈ s, lam i • (gradient f (z i) - gradient f zbar - H (z i - zbar))‖ := by
        rw [hgrad_id]
    _ ≤ ∑ i ∈ s, ‖lam i • (gradient f (z i) - gradient f zbar - H (z i - zbar))‖ :=
        norm_sum_le _ _
    _ = ∑ i ∈ s, lam i * ‖gradient f (z i) - gradient f zbar - H (z i - zbar)‖ := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hlam_nn i hi)]
    _ ≤ ∑ i ∈ s, lam i * ((M / 2) * ‖z i - zbar‖ ^ 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left (hf.norm_gradient_sub_sub_hessian_le zbar (z i))
          (hlam_nn i hi)
    _ = (M / 2) * ∑ i ∈ s, lam i * ‖z i - zbar‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Discrete Hessian-free inequality (ordered pairwise form).**
For any linearly ordered finite set `s`, `lam i ≥ 0`, `∑ i ∈ s, lam i = 1`, bounds
`‖∇ f (∑ i ∈ s, lam i • z i) - ∑ i ∈ s, lam i • ∇ f (z i)‖` by
`(M / 2) * ∑ i ∈ s, ∑ j ∈ s with i < j, lam i * lam j * ‖z i - z j‖ ^ 2`. -/
theorem hessianFree_norm_gradient_sum_sub_le_half_sum_lt {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (lam : ι → ℝ) (z : ι → E) (hlam_nn : ∀ i ∈ s, 0 ≤ lam i)
    (hlam_sum : ∑ i ∈ s, lam i = 1) :
    ‖gradient f (∑ i ∈ s, lam i • z i) - ∑ i ∈ s, lam i • gradient f (z i)‖ ≤
      (M / 2) * ∑ i ∈ s, ∑ j ∈ s with i < j, lam i * lam j * ‖z i - z j‖ ^ 2 := by
  have h1 := hessianFree_norm_gradient_sum_sub_le hf s lam z hlam_nn hlam_sum
  have hvar := convex_combination_pairwise_norm_sq s lam z hlam_sum
  have hord := ordered_double_sum_eq_half s
    (fun i j ↦ lam i * lam j * ‖z i - z j‖ ^ 2)
    (fun i j ↦ by rw [norm_sub_rev]; ring)
    (fun i ↦ by simp)
  have heq : ∑ i ∈ s, lam i * ‖z i - ∑ k ∈ s, lam k • z k‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s with i < j, lam i * lam j * ‖z i - z j‖ ^ 2 := by linarith
  rwa [heq] at h1

/-- **Discrete Hessian-free inequality on `Fin n` (Marumo–Takeda form).** -/
theorem hessianFree_norm_gradient_fin_sum_sub_le {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {n : ℕ} (lam : Fin n → ℝ) (z : Fin n → E)
    (hlam_nn : ∀ i : Fin n, 0 ≤ lam i) (hlam_sum : ∑ i : Fin n, lam i = 1) :
    ‖gradient f (∑ i : Fin n, lam i • z i) - ∑ i : Fin n, lam i • gradient f (z i)‖ ≤
      (M / 2) * ∑ i : Fin n, ∑ j : Fin n with i < j, lam i * lam j * ‖z i - z j‖ ^ 2 :=
  hessianFree_norm_gradient_sum_sub_le_half_sum_lt hf Finset.univ lam z
    (fun i _ ↦ hlam_nn i) hlam_sum

/-- **Two-point trapezoidal Hessian-free inequality (two-sided form).**
For `f : E → ℝ` with `M`-Lipschitz continuous Hessian and any `x, y : E`,
`|f x - f y - (1 / 2) * ⟪gradient f x + gradient f y, x - y⟫| ≤ (M / 12) * ‖x - y‖ ^ 3`. -/
theorem hessianFree_abs_sub_sub_half_inner_add_le {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) (x y : E) :
    |f x - f y - (1 / 2 : ℝ) * ⟪gradient f x + gradient f y, x - y⟫| ≤
      (M / 12) * ‖x - y‖ ^ 3 := by
  let d : E := x - y
  let γ : ℝ → E := fun t ↦ y + t • d
  let m : E := y + (1 / 2 : ℝ) • d
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradient f (γ t), d⟫
  let G : ℝ → ℝ := fun t ↦ (t - 1 / 2) * ψ t - φ t
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ d t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦ by
    have hg : HasFDerivAt f (innerSL ℝ (gradient f (γ t))) (γ t) :=
      (hasGradientAt_iff_hasFDerivAt.1 (hf.differentiable (γ t)).hasGradientAt).congr_fderiv
        (by ext v; simp)
    simpa [φ, ψ, Function.comp_def] using hg.comp_hasDerivAt t (hγ_deriv t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ⟪hessianOperator f (γ t) d, d⟫ t := fun t ↦ by
    have hg : HasDerivAt (fun s ↦ gradient f (γ s)) (hessianOperator f (γ t) d) t := by
      simpa only [Function.comp_def, fderiv_gradient] using
        (hf.differentiable_gradient (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    simpa [ψ] using hg.inner ℝ (hasDerivAt_const t d)
  have hG_deriv : ∀ t : ℝ,
      HasDerivAt G ((t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫) t := fun t ↦ by
    have hmul : HasDerivAt (fun s ↦ (s - 1 / 2) * ψ s)
        (1 * ψ t + (t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫) t :=
      ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).mul (hψ_deriv t)
    have hsub : HasDerivAt G ((1 * ψ t + (t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫) - ψ t) t :=
      hmul.sub (hφ_deriv t)
    exact hsub.congr_deriv (by ring)
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫) volume 0 1 := by
    have hcont : Continuous fun t : ℝ ↦ (t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫ :=
      (continuous_id.sub continuous_const).mul
        (((hf.continuous_hessian.comp (by fun_prop)).clm_apply continuous_const).inner
          continuous_const)
    exact hcont.intervalIntegrable 0 1
  have hftc : G 1 - G 0 =
      ∫ t in (0 : ℝ)..1, (t - 1 / 2) * ⟪hessianOperator f (γ t) d, d⟫ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t) hint).symm
  have hG_eq : G 1 - G 0 =
      (1 / 2 : ℝ) * ⟪gradient f x + gradient f y, d⟫ - (f x - f y) := by
    have hγ1 : γ 1 = x := by simp [γ, d]
    have hγ0 : γ 0 = y := by simp [γ]
    simp only [G, φ, ψ, hγ1, hγ0, inner_add_left]
    ring
  have hzero : ∫ t in (0 : ℝ)..1, (t - 1 / 2) * ⟪hessianOperator f m d, d⟫ = 0 := by
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
      integral_id]
    norm_num
  have hint_c : IntervalIntegrable
      (fun t : ℝ ↦ (t - 1 / 2) * ⟪hessianOperator f m d, d⟫) volume 0 1 :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable 0 1
  have hrem : (1 / 2 : ℝ) * ⟪gradient f x + gradient f y, d⟫ - (f x - f y) =
      ∫ t in (0 : ℝ)..1, (t - 1 / 2) *
        ⟪(hessianOperator f (γ t) - hessianOperator f m) d, d⟫ := by
    rw [← hG_eq, hftc, ← sub_zero (∫ t in (0 : ℝ)..1, _)]
    nth_rw 2 [← hzero]
    rw [← intervalIntegral.integral_sub hint hint_c]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [inner_sub_left, mul_sub]
  rw [← abs_neg, neg_sub, hrem, ← Real.norm_eq_abs]
  have hbound : ‖∫ t in (0 : ℝ)..1,
      (t - 1 / 2) * ⟪(hessianOperator f (γ t) - hessianOperator f m) d, d⟫‖ ≤
      ∫ t in (0 : ℝ)..1, M * (t - 1 / 2) ^ 2 * ‖d‖ ^ 3 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ M * (t - 1 / 2) ^ 2 * ‖d‖ ^ 3).intervalIntegrable 0 1)
    filter_upwards with t _
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff : γ t - m = (t - 1 / 2) • d := by
      simp only [γ, m]; rw [sub_smul]; abel
    have hcs : |⟪(hessianOperator f (γ t) - hessianOperator f m) d, d⟫| ≤
        (M * |t - 1 / 2| * ‖d‖) * ‖d‖ * ‖d‖ := by
      calc |⟪(hessianOperator f (γ t) - hessianOperator f m) d, d⟫|
          ≤ ‖(hessianOperator f (γ t) - hessianOperator f m) d‖ * ‖d‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ (‖hessianOperator f (γ t) - hessianOperator f m‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M * ‖γ t - m‖ * ‖d‖) * ‖d‖ := by
            gcongr; exact hf.lipschitz_hessian (γ t) m
        _ = (M * |t - 1 / 2| * ‖d‖) * ‖d‖ * ‖d‖ := by
            rw [hdiff, norm_smul, Real.norm_eq_abs]; ring
    calc |t - 1 / 2| * |⟪(hessianOperator f (γ t) - hessianOperator f m) d, d⟫|
        ≤ |t - 1 / 2| * ((M * |t - 1 / 2| * ‖d‖) * ‖d‖ * ‖d‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = M * (t - 1 / 2) ^ 2 * ‖d‖ ^ 3 := by rw [← sq_abs (t - 1 / 2)]; ring
  refine hbound.trans_eq ?_
  have hint_sq : ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) ^ 2 = (1 / 12 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 3 / 3) ((t - 1 / 2) ^ 2) t := fun t _ ↦ by
      convert (((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).pow 3).div_const 3 using 1; ring
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 2 : ℝ) ^ 2).intervalIntegrable 0 1)
    norm_num at heq ⊢
    exact heq
  calc ∫ t in (0 : ℝ)..1, M * (t - 1 / 2) ^ 2 * ‖d‖ ^ 3
      = (M * ‖d‖ ^ 3) * ∫ t in (0 : ℝ)..1, (t - 1 / 2 : ℝ) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    _ = (M / 12) * ‖d‖ ^ 3 := by rw [hint_sq]; ring

/-- **Two-point trapezoidal Hessian-free inequality (one-sided upper bound).** -/
theorem hessianFree_sub_le_half_inner_add_cubic {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) (x y : E) :
    f x - f y ≤ (1 / 2 : ℝ) * ⟪gradient f x + gradient f y, x - y⟫ + (M / 12) * ‖x - y‖ ^ 3 := by
  linarith [(abs_le.1 (hessianFree_abs_sub_sub_half_inner_add_le hf x y)).2]

end CoreHessianFree

/-! ### 4. Continuous Hessian-free inequalities and trajectory-velocity bridges -/

section ContinuousHessianFree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma intervalIntegrable_smul_continuousOn {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ w s • g s) volume a b :=
  hw.smul_continuousOn (by rwa [uIcc_of_le hab])

private lemma intervalIntegrable_mul_continuousOn {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun s ↦ w s * g s) volume a b :=
  hw.mul_continuousOn (by rwa [uIcc_of_le hab])

private lemma prod_integrable_of_intervalIntegrable_continuousOn {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw : IntervalIntegrable w volume a b)
    {h : ℝ × ℝ → ℝ} (hh : ContinuousOn h (Icc a b ×ˢ Icc a b)) :
    Integrable (fun p : ℝ × ℝ ↦ w p.1 * w p.2 * h p)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hwμ : Integrable w μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hw
  have hS : SFinite μ := inferInstance
  have hprod : Integrable (fun p : ℝ × ℝ ↦ w p.1 * w p.2) (μ.prod μ) := hwμ.mul_prod hwμ
  have hh_meas : AEStronglyMeasurable h (μ.prod μ) := by
    have hm : AEStronglyMeasurable (Set.indicator (Icc a b ×ˢ Icc a b) h) volume := by
      rw [aestronglyMeasurable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
      exact hh.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)
    have hres : AEStronglyMeasurable h
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      rw [Measure.prod_restrict]
      exact hm.restrict.congr (ae_restrict_of_forall_mem
        (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦
        Set.indicator_of_mem
          (⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩ : p ∈ Icc a b ×ˢ Icc a b) h)
    exact hres
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hh.norm
  have hbound : ∀ᵐ p ∂(μ.prod μ), ‖h p‖ ≤ C := by
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
    exact hC (Set.mem_image_of_mem (norm ∘ h)
      (⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩ : p ∈ Icc a b ×ˢ Icc a b))
  simpa only [mul_assoc] using (hprod.mul_bdd hh_meas hbound)

private lemma intervalIntegral_double_eq_two_mul_upper {a b : ℝ} (hab : a ≤ b)
    {K : ℝ → ℝ → ℝ} (hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))))
    (hK_symm : ∀ s₁ s₂, K s₁ s₂ = K s₂ s₁) :
    ∫ s₁ in a..b, ∫ s₂ in a..b, K s₁ s₂ = 2 * ∫ s₁ in a..b, ∫ s₂ in s₁..b, K s₁ s₂ := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let T' : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hT_meas : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  have hT'_meas : MeasurableSet T' := measurableSet_le measurable_snd measurable_fst
  have hdiag : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_left
      (measurableSet_eq_fun measurable_fst measurable_snd)) |>.2 ?_
    refine Eventually.of_forall fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    change μ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [hpre]
    have hle : μ {x} ≤ volume {x} := Measure.restrict_apply_le (Ioc a b) {x}
    exact le_antisymm (hle.trans_eq (measure_singleton x)) (zero_le)
  have hI_lhs : ∫ s₁ in a..b, ∫ s₂ in a..b, K s₁ s₂ =
      ∫ p : ℝ × ℝ, Function.uncurry K p ∂(μ.prod μ) := by
    rw [MeasureTheory.integral_prod (Function.uncurry K) hK_int,
      intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with s₁
    exact intervalIntegral.integral_of_le hab
  have hI_tri : ∫ s₁ in a..b, ∫ s₂ in s₁..b, K s₁ s₂ =
      ∫ p in T, Function.uncurry K p ∂(μ.prod μ) := by
    rw [← MeasureTheory.integral_indicator hT_meas,
      MeasureTheory.integral_prod (T.indicator (Function.uncurry K))
        (hK_int.indicator hT_meas),
      intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun s₁ hs₁ ↦ ?_
    dsimp only
    rw [intervalIntegral.integral_of_le hs₁.2]
    have hIoc_eq : volume.restrict (Ioc s₁ b) = μ.restrict (Ioi s₁) := by
      rw [Measure.restrict_restrict measurableSet_Ioi]
      congr 1; ext t
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi, and_congr_right_iff, iff_and_self]
      exact fun h _ ↦ hs₁.1.trans h
    rw [hIoc_eq, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae ?_
    have hs1_null : μ {s₁} = 0 := by
      have hle : μ {s₁} ≤ volume {s₁} := Measure.restrict_apply_le (Ioc a b) {s₁}
      exact le_antisymm (hle.trans_eq (measure_singleton s₁)) (zero_le)
    have hne : ∀ᵐ s₂ ∂μ, s₂ ≠ s₁ := by
      rw [ae_iff]; simp [hs1_null]
    filter_upwards [hne] with s₂ hs₂
    by_cases hle : s₁ ≤ s₂
    · have hgt : s₁ < s₂ := lt_of_le_of_ne hle (Ne.symm hs₂)
      simp [T, hgt, hle]
    · have hnot : ¬ (s₁ < s₂) := fun h ↦ hle h.le
      simp [T, hle, hnot]
  have hswap_tri : ∫ p in T', Function.uncurry K p ∂(μ.prod μ) =
      ∫ p in T, Function.uncurry K p ∂(μ.prod μ) := by
    let F' : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ T'.indicator (Function.uncurry K) (s₁, s₂)
    have hF' : Integrable (Function.uncurry F') (μ.prod μ) := hK_int.indicator hT'_meas
    rw [← MeasureTheory.integral_indicator hT'_meas, ← MeasureTheory.integral_indicator hT_meas,
      MeasureTheory.integral_prod (T'.indicator (Function.uncurry K))
        (hK_int.indicator hT'_meas),
      MeasureTheory.integral_prod (T.indicator (Function.uncurry K))
        (hK_int.indicator hT_meas),
      show (fun x ↦ ∫ (y : ℝ), T'.indicator (Function.uncurry K) (x, y) ∂μ) =
        fun x ↦ ∫ (y : ℝ), F' x y ∂μ from rfl,
      MeasureTheory.integral_integral_swap hF']
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s₂ ↦
      MeasureTheory.integral_congr_ae (Eventually.of_forall fun s₁ ↦ ?_))
    simp only [F', Set.indicator_apply, Set.mem_ofPred_eq, T, T', Function.uncurry_apply_pair]
    split_ifs with h <;> simp [hK_symm s₁ s₂]
  have hunion : T ∪ T' = Set.univ := Set.ext fun p ↦ by
    simp only [T, T', Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total p.1 p.2
  have hinter : (μ.prod μ) (T ∩ T') = 0 := by
    refine measure_mono_null (fun p hp ↦ le_antisymm hp.1 hp.2) hdiag
  have hae : AEDisjoint (μ.prod μ) T T' := hinter
  have htot := MeasureTheory.setIntegral_union₀ hae hT'_meas.nullMeasurableSet
    hK_int.integrableOn hK_int.integrableOn
  rw [hunion, MeasureTheory.setIntegral_univ] at htot
  change ∫ p : ℝ × ℝ, Function.uncurry K p ∂(μ.prod μ) =
      ∫ p in T, Function.uncurry K p ∂(μ.prod μ) +
        ∫ p in T', Function.uncurry K p ∂(μ.prod μ) at htot
  linarith

private lemma double_intervalIntegral_norm_sq {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {z : ℝ → E} (hz_cont : ContinuousOn z (Icc a b)) :
    ∫ s₁ in a..b, ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 =
      2 * ∫ s in a..b, w s * ‖z s - ∫ t in a..b, w t • z t‖ ^ 2 := by
  set zbar : E := ∫ t in a..b, w t • z t
  have h_diff_int : IntervalIntegrable (fun s ↦ w s • (z s - zbar)) volume a b :=
    intervalIntegrable_smul_continuousOn hab hw_int (hz_cont.sub continuousOn_const)
  have h_zero : ∫ s in a..b, w s • (z s - zbar) = 0 := by
    have heq : (fun s ↦ w s • (z s - zbar)) = (fun s ↦ w s • z s - w s • zbar) := by
      ext s; rw [smul_sub]
    rw [heq, intervalIntegral.integral_sub
      (intervalIntegrable_smul_continuousOn hab hw_int hz_cont)
      (hw_int.smul_continuousOn continuousOn_const),
      intervalIntegral.integral_smul_const, hw_one, one_smul, sub_self]
  have h_inner_zero : ∀ s₁ : ℝ,
      ∫ s₂ in a..b, w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫ = 0 := fun s₁ ↦ by
    have heq : (fun s₂ ↦ w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫) =
        fun s₂ ↦ w s₁ * (innerSL ℝ (z s₁ - zbar)) (w s₂ • (z s₂ - zbar)) := by
      ext s₂
      change w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫ =
        w s₁ * ⟪z s₁ - zbar, w s₂ • (z s₂ - zbar)⟫
      rw [real_inner_smul_right]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      (innerSL ℝ (z s₁ - zbar)).intervalIntegral_comp_comm h_diff_int, h_zero, map_zero, mul_zero]
  have h_norm_int : IntervalIntegrable (fun s ↦ w s * ‖z s - zbar‖ ^ 2) volume a b :=
    intervalIntegrable_mul_continuousOn hab hw_int
      ((hz_cont.sub continuousOn_const).norm.pow 2)
  set I := ∫ s in a..b, w s * ‖z s - zbar‖ ^ 2
  have h_in : ∀ s₁ : ℝ,
      ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 =
        w s₁ * ‖z s₁ - zbar‖ ^ 2 + w s₁ * I := fun s₁ ↦ by
    have h_sub_int : IntervalIntegrable
        (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2 -
          2 * (w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫)) volume a b := by
      have hfst : IntervalIntegrable (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2) volume a b := by
        have : (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2) =
            fun s₂ ↦ (w s₁ * ‖z s₁ - zbar‖ ^ 2) * w s₂ := by ext s₂; ring
        rw [this]; exact IntervalIntegrable.const_mul hw_int _
      have hsnd : IntervalIntegrable
          (fun s₂ ↦ 2 * (w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫)) volume a b := by
        have : (fun s₂ ↦ 2 * (w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫)) =
            fun s₂ ↦ 2 * w s₁ * (w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫) := by ext s₂; ring
        rw [this]
        exact IntervalIntegrable.const_mul (intervalIntegrable_mul_continuousOn hab hw_int
          (continuousOn_const.inner (hz_cont.sub continuousOn_const))) _
      exact hfst.sub hsnd
    have h_sq_int : IntervalIntegrable (fun s₂ ↦ w s₁ * w s₂ * ‖z s₂ - zbar‖ ^ 2) volume a b := by
      have : (fun s₂ ↦ w s₁ * w s₂ * ‖z s₂ - zbar‖ ^ 2) =
          fun s₂ ↦ w s₁ * (w s₂ * ‖z s₂ - zbar‖ ^ 2) := by ext s₂; ring
      rw [this]; exact IntervalIntegrable.const_mul h_norm_int (w s₁)
    have h_eq : (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2) =
        fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2 -
          2 * (w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫) +
          w s₁ * w s₂ * ‖z s₂ - zbar‖ ^ 2 := by
      ext s₂
      have hdiff : z s₁ - z s₂ = (z s₁ - zbar) - (z s₂ - zbar) := by abel
      rw [hdiff, norm_sub_sq_real]
      ring
    rw [h_eq, intervalIntegral.integral_add h_sub_int h_sq_int,
      intervalIntegral.integral_sub
        (by
          have : (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2) =
              fun s₂ ↦ (w s₁ * ‖z s₁ - zbar‖ ^ 2) * w s₂ := by ext s₂; ring
          rw [this]; exact IntervalIntegrable.const_mul hw_int _)
        (by
          have : (fun s₂ ↦ 2 * (w s₁ * w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫)) =
              fun s₂ ↦ 2 * w s₁ * (w s₂ * ⟪z s₁ - zbar, z s₂ - zbar⟫) := by ext s₂; ring
          rw [this]
          exact IntervalIntegrable.const_mul (intervalIntegrable_mul_continuousOn hab hw_int
            (continuousOn_const.inner (hz_cont.sub continuousOn_const))) _),
      show (fun s₂ ↦ w s₁ * w s₂ * ‖z s₁ - zbar‖ ^ 2) =
        fun s₂ ↦ (w s₁ * ‖z s₁ - zbar‖ ^ 2) * w s₂ from funext fun s₂ ↦ by ring,
      intervalIntegral.integral_const_mul, hw_one, mul_one,
      intervalIntegral.integral_const_mul, h_inner_zero s₁, mul_zero, sub_zero,
      show (fun s₂ ↦ w s₁ * w s₂ * ‖z s₂ - zbar‖ ^ 2) =
        fun s₂ ↦ w s₁ * (w s₂ * ‖z s₂ - zbar‖ ^ 2) from funext fun s₂ ↦ by ring,
      intervalIntegral.integral_const_mul]
  calc ∫ s₁ in a..b, ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2
      = ∫ s₁ in a..b, (w s₁ * ‖z s₁ - zbar‖ ^ 2 + w s₁ * I) :=
        intervalIntegral.integral_congr fun s₁ _ ↦ h_in s₁
    _ = I + (∫ s₁ in a..b, w s₁ * I) :=
        intervalIntegral.integral_add h_norm_int (IntervalIntegrable.mul_const hw_int I)
    _ = I + (∫ s₁ in a..b, w s₁) * I := by rw [intervalIntegral.integral_mul_const]
    _ = 2 * I := by rw [hw_one, one_mul]; ring

/-- **Continuous Hessian-free inequality (variance form).**
For `f` with `M`-Lipschitz continuous Hessian, `a ≤ b`, nonnegative integrable `w` with
`∫ s in a..b, w s = 1`, and continuous `z` on `[a, b]`, bounds
`‖∇ f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • ∇ f (z s)‖` by
`(M / 2) * ∫ s in a..b, w s * ‖z s - ∫ t in a..b, w t • z t‖ ^ 2`. -/
theorem hessianFree_norm_gradient_intervalIntegral_sub_le {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {z : ℝ → E} (hz_cont : ContinuousOn z (Icc a b)) :
    ‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖ ≤
      (M / 2) * ∫ s in a..b, w s * ‖z s - ∫ t in a..b, w t • z t‖ ^ 2 := by
  set zbar : E := ∫ s in a..b, w s • z s
  let H := hessianOperator f zbar
  have h_diff_int : IntervalIntegrable (fun s ↦ w s • (z s - zbar)) volume a b :=
    intervalIntegrable_smul_continuousOn hab hw_int (hz_cont.sub continuousOn_const)
  have hH_zero : ∫ s in a..b, w s • H (z s - zbar) = 0 := by
    have heq : (fun s ↦ w s • H (z s - zbar)) = fun s ↦ H (w s • (z s - zbar)) := by
      ext s; rw [map_smul]
    rw [heq, H.intervalIntegral_comp_comm h_diff_int]
    have hlin : ∫ s in a..b, w s • (z s - zbar) = 0 := by
      have hsub : (fun s ↦ w s • (z s - zbar)) = fun s ↦ w s • z s - w s • zbar := by
        ext s; rw [smul_sub]
      rw [hsub, intervalIntegral.integral_sub
        (intervalIntegrable_smul_continuousOn hab hw_int hz_cont)
        (hw_int.smul_continuousOn continuousOn_const),
        intervalIntegral.integral_smul_const, hw_one, one_smul, sub_self]
    rw [hlin, map_zero]
  have hgrad_cont : ContinuousOn (fun s ↦ gradient f (z s)) (Icc a b) :=
    hf.differentiable_gradient.continuous.comp_continuousOn hz_cont
  have hwgrad_int : IntervalIntegrable (fun s ↦ w s • gradient f (z s)) volume a b :=
    intervalIntegrable_smul_continuousOn hab hw_int hgrad_cont
  have hH_int : IntervalIntegrable (fun s ↦ w s • H (z s - zbar)) volume a b :=
    intervalIntegrable_smul_continuousOn hab hw_int
      (H.continuous.comp_continuousOn (hz_cont.sub continuousOn_const))
  have hid : (∫ s in a..b, w s • gradient f (z s)) - gradient f zbar =
      ∫ s in a..b, w s • (gradient f (z s) - gradient f zbar - H (z s - zbar)) := by
    have h1 : ∫ s in a..b, w s • (gradient f (z s) - gradient f zbar - H (z s - zbar)) =
        (∫ s in a..b, w s • (gradient f (z s) - gradient f zbar)) -
          ∫ s in a..b, w s • H (z s - zbar) := by
      have heq : (fun s ↦ w s • (gradient f (z s) - gradient f zbar - H (z s - zbar))) =
          fun s ↦ w s • (gradient f (z s) - gradient f zbar) - w s • H (z s - zbar) := by
        ext s; rw [smul_sub]
      rw [heq]
      exact intervalIntegral.integral_sub
        (intervalIntegrable_smul_continuousOn hab hw_int (hgrad_cont.sub continuousOn_const))
        hH_int
    have h2 : ∫ s in a..b, w s • (gradient f (z s) - gradient f zbar) =
        (∫ s in a..b, w s • gradient f (z s)) - gradient f zbar := by
      have heq : (fun s ↦ w s • (gradient f (z s) - gradient f zbar)) =
          fun s ↦ w s • gradient f (z s) - w s • gradient f zbar := by
        ext s; rw [smul_sub]
      rw [heq, intervalIntegral.integral_sub hwgrad_int
        (hw_int.smul_continuousOn continuousOn_const),
        intervalIntegral.integral_smul_const, hw_one, one_smul]
    rw [h1, h2, hH_zero, sub_zero]
  rw [norm_sub_rev, hid]
  have hrhs_int : IntervalIntegrable (fun s ↦ w s * ((M / 2) * ‖z s - zbar‖ ^ 2)) volume a b :=
    intervalIntegrable_mul_continuousOn hab hw_int
      (continuousOn_const.mul ((hz_cont.sub continuousOn_const).norm.pow 2))
  calc ‖∫ s in a..b, w s • (gradient f (z s) - gradient f zbar - H (z s - zbar))‖
      ≤ ∫ s in a..b, ‖w s • (gradient f (z s) - gradient f zbar - H (z s - zbar))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ s in a..b, w s * ((M / 2) * ‖z s - zbar‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hab ?_ hrhs_int fun s hs ↦ ?_
        · exact (intervalIntegrable_smul_continuousOn hab hw_int
            ((hgrad_cont.sub continuousOn_const).sub
              (H.continuous.comp_continuousOn (hz_cont.sub continuousOn_const)))).norm
        · rw [norm_smul, Real.norm_of_nonneg (hw_nn s hs)]
          exact mul_le_mul_of_nonneg_left (hf.norm_gradient_sub_sub_hessian_le zbar (z s))
            (hw_nn s hs)
    _ = (M / 2) * ∫ s in a..b, w s * ‖z s - zbar‖ ^ 2 := by
        have heq : (fun s ↦ w s * ((M / 2) * ‖z s - zbar‖ ^ 2)) =
            fun s ↦ (M / 2) * (w s * ‖z s - zbar‖ ^ 2) := by ext s; ring
        rw [heq, intervalIntegral.integral_const_mul]

/-- **Continuous Hessian-free inequality (double-integral square form).** -/
theorem hessianFree_norm_gradient_intervalIntegral_sub_le_double {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {z : ℝ → E} (hz_cont : ContinuousOn z (Icc a b)) :
    ‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖ ≤
      (M / 4) * ∫ s₁ in a..b, ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 := by
  have h1 := hessianFree_norm_gradient_intervalIntegral_sub_le hf hab hw_nn hw_int hw_one hz_cont
  have h2 := double_intervalIntegral_norm_sq hab hw_int hw_one hz_cont
  have h_eq : (M / 4) * ∫ s₁ in a..b, ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 =
      (M / 2) * ∫ s in a..b, w s * ‖z s - ∫ t in a..b, w t • z t‖ ^ 2 := by rw [h2]; ring
  rwa [h_eq]

/-- **Continuous Hessian-free inequality (triangular iterated integral form).** -/
theorem hessianFree_norm_gradient_intervalIntegral_sub_le_iter {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {z : ℝ → E} (hz_cont : ContinuousOn z (Icc a b)) :
    ‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖ ≤
      (M / 2) * ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 := by
  have h1 :=
    hessianFree_norm_gradient_intervalIntegral_sub_le_double hf hab hw_nn hw_int hw_one hz_cont
  have hK_int : Integrable (Function.uncurry fun s₁ s₂ ↦ w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    refine prod_integrable_of_intervalIntegrable_continuousOn hab hw_int ?_
    have hz1 : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1) (Icc a b ×ˢ Icc a b) :=
      hz_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hz2 : ContinuousOn (fun p : ℝ × ℝ ↦ z p.2) (Icc a b ×ˢ Icc a b) :=
      hz_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact (hz1.sub hz2).norm.pow 2
  have hsplit := intervalIntegral_double_eq_two_mul_upper hab hK_int
    (fun s₁ s₂ ↦ by rw [norm_sub_rev]; ring)
  have h_eq : (M / 2) * ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 =
      (M / 4) * ∫ s₁ in a..b, ∫ s₂ in a..b, w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2 := by
    rw [hsplit]; ring
  rwa [h_eq]

/-- **Continuous Hessian-free inequality (triangular set-integral form).**
Bounds `‖∇ f (∫_a^b w(s) z(s) ds) - ∫_a^b w(s) ∇ f(z(s)) ds‖` by
`(M / 2) * ∫ p in A, w p.1 * w p.2 * ‖z p.1 - z p.2‖ ^ 2`
over `A = {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}`. -/
theorem hessianFree_norm_gradient_intervalIntegral_sub_le_set {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {z : ℝ → E} (hz_cont : ContinuousOn z (Icc a b)) :
    ‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖ ≤
      (M / 2) * ∫ p in {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b},
        w p.1 * w p.2 * ‖z p.1 - z p.2‖ ^ 2 := by
  have hiter :=
    hessianFree_norm_gradient_intervalIntegral_sub_le_iter hf hab hw_nn hw_int hw_one hz_cont
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b}
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let K : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ w s₁ * w s₂ * ‖z s₁ - z s₂‖ ^ 2
  have heq_set : ∫ s₁ in a..b, ∫ s₂ in s₁..b, K s₁ s₂ = ∫ p in A, K p.1 p.2 := by
    have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
      refine prod_integrable_of_intervalIntegrable_continuousOn hab hw_int ?_
      have hz1 : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1) (Icc a b ×ˢ Icc a b) :=
        hz_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
      have hz2 : ContinuousOn (fun p : ℝ × ℝ ↦ z p.2) (Icc a b ×ˢ Icc a b) :=
        hz_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
      exact (hz1.sub hz2).norm.pow 2
    have h_tri : ∫ s₁ in a..b, ∫ s₂ in s₁..b, K s₁ s₂ =
        ∫ p in T, Function.uncurry K p ∂(μ.prod μ) := by
      have hT_meas : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
      rw [← MeasureTheory.integral_indicator hT_meas,
        MeasureTheory.integral_prod (T.indicator (Function.uncurry K))
          (hK_int.indicator hT_meas),
        intervalIntegral.integral_of_le hab]
      refine MeasureTheory.integral_congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s₁ hs₁ ↦ ?_
      dsimp only
      rw [intervalIntegral.integral_of_le hs₁.2]
      have hIoc_eq : volume.restrict (Ioc s₁ b) = μ.restrict (Ioi s₁) := by
        rw [Measure.restrict_restrict measurableSet_Ioi]
        congr 1; ext t
        simp only [mem_Ioc, mem_inter_iff, mem_Ioi, and_congr_right_iff, iff_and_self]
        exact fun h _ ↦ hs₁.1.trans h
      rw [hIoc_eq, ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae ?_
      have hs1_null : μ {s₁} = 0 := by
        have hle : μ {s₁} ≤ volume {s₁} := Measure.restrict_apply_le (Ioc a b) {s₁}
        exact le_antisymm (hle.trans_eq (measure_singleton s₁)) (zero_le)
      have hne : ∀ᵐ s₂ ∂μ, s₂ ≠ s₁ := by rw [ae_iff]; simp [hs1_null]
      filter_upwards [hne] with s₂ hs₂
      by_cases hle : s₁ ≤ s₂
      · simp [T, lt_of_le_of_ne hle (Ne.symm hs₂), hle]
      · have hnot : ¬ (s₁ < s₂) := fun h ↦ hle h.le
        simp [T, hle, hnot]
    rw [h_tri]
    have hvol_eq : μ.prod μ = volume.restrict (Ioc a b ×ˢ Ioc a b) := by
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hvol_eq, Measure.restrict_restrict (measurableSet_le measurable_fst measurable_snd)]
    have hA_ae : (Ioc a b ×ˢ Ioc a b) ∩ T =ᵐ[volume] A := by
      have hprod_ae : (Ioc a b ×ˢ Ioc a b : Set (ℝ × ℝ)) =ᵐ[volume] Icc a b ×ˢ Icc a b := by
        refine ae_eq_set.2 ⟨?_, ?_⟩
        · rw [Set.sdiff_eq_empty.2 (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self),
            measure_empty]
        · have hsub : (Icc a b ×ˢ Icc a b) \ (Ioc a b ×ˢ Ioc a b) ⊆
              (({a} ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ {a})) := by
            rintro ⟨x, y⟩ ⟨⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩, hnot⟩
            simp only [mem_prod, mem_Ioc, not_and_or, not_lt] at hnot
            rcases hnot with (h1 | h2) | (h3 | h4)
            · exact Or.inl ⟨by simp [le_antisymm h1 ha1], trivial⟩
            · exact absurd hb1 h2
            · exact Or.inr ⟨trivial, by simp [le_antisymm h3 ha2]⟩
            · exact absurd hb2 h4
          have hnull1 : (volume : Measure (ℝ × ℝ)) ({a} ×ˢ (univ : Set ℝ)) = 0 := by
            rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, measure_singleton, zero_mul]
          have hnull2 : (volume : Measure (ℝ × ℝ)) ((univ : Set ℝ) ×ˢ {a}) = 0 := by
            rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, measure_singleton, mul_zero]
          exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
      have hinter : ((Icc a b ×ˢ Icc a b) ∩ T : Set (ℝ × ℝ)) = A := by
        ext p; simp only [A, T, mem_inter_iff, mem_prod, mem_Icc, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨⟨ha1, _⟩, ⟨_, hb2⟩⟩, h12⟩; exact ⟨ha1, h12, hb2⟩
        · rintro ⟨ha1, h12, hb2⟩; exact ⟨⟨⟨ha1, h12.trans hb2⟩, ⟨ha1.trans h12, hb2⟩⟩, h12⟩
      simpa only [hinter] using hprod_ae.inter (EventuallyEqSet.rfl : T =ᵐ[volume] T)
    have hT_inter : T ∩ (Ioc a b ×ˢ Ioc a b) = (Ioc a b ×ˢ Ioc a b) ∩ T := Set.inter_comm _ _
    rw [hT_inter, Measure.restrict_congr_set hA_ae]
    rfl
  change ‖gradient f (∫ s in a..b, w s • z s) - ∫ s in a..b, w s • gradient f (z s)‖ ≤
      (M / 2) * ∫ p in A, K p.1 p.2
  rw [← heq_set]
  exact hiter

private lemma ae_eq_Ioc_of_subset {s t u : Set ℝ} (h1 : s ⊆ t) (h2 : t ⊆ u)
    (hsu : s =ᵐ[volume] u) : t =ᵐ[volume] s := by
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ show x ∈ u \ s from ⟨h2 hx.1, hx.2⟩) ?_
    exact (ae_eq_set.1 hsu.symm).1
  · simp [Set.sdiff_eq_empty.2 h1]

private lemma setIntegral_Ioc_inter_Icc_of_le {a b s₁ s₂ : ℝ} (hs₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ b) (h : ℝ → ℝ) :
    ∫ τ in Ioc a b, (Icc s₁ s₂).indicator h τ = ∫ τ in s₁..s₂, h τ := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hs₁₂]
  have hsub1 : (Ioc s₁ s₂ : Set ℝ) ⊆ Ioc a b ∩ Icc s₁ s₂ := fun τ hτ ↦
    ⟨⟨hs₁.trans_lt hτ.1, hτ.2.trans hs₂⟩, ⟨hτ.1.le, hτ.2⟩⟩
  have hsub2 : (Ioc a b ∩ Icc s₁ s₂ : Set ℝ) ⊆ Icc s₁ s₂ := inter_subset_right
  rw [Measure.restrict_congr_set
    (ae_eq_Ioc_of_subset hsub1 hsub2 (Ioc_ae_eq_Icc (μ := volume)))]

private lemma setIntegral_Ioc_inter_Ici_of_mem {a b τ : ℝ} (hτ : τ ∈ Icc a b) (h : ℝ → ℝ) :
    ∫ s in Ioc a b, (Ici τ).indicator h s = ∫ s in τ..b, h s := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ici, intervalIntegral.integral_of_le hτ.2]
  have hsub1 : (Ioc τ b : Set ℝ) ⊆ Ioc a b ∩ Ici τ := fun s hs ↦
    ⟨⟨hτ.1.trans_lt hs.1, hs.2⟩, hs.1.le⟩
  have hsub2 : (Ioc a b ∩ Ici τ : Set ℝ) ⊆ Icc τ b := fun s hs ↦ ⟨hs.2, hs.1.2⟩
  rw [Measure.restrict_congr_set
    (ae_eq_Ioc_of_subset hsub1 hsub2 (Ioc_ae_eq_Icc (μ := volume)))]

private lemma setIntegral_Ioc_inter_Iic_of_mem {a b τ : ℝ} (hτ : τ ∈ Icc a b) (h : ℝ → ℝ) :
    ∫ s in Ioc a b, (Iic τ).indicator h s = ∫ s in a..τ, h s := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hτ.1]
  have hsub1 : (Ioc a τ : Set ℝ) ⊆ Ioc a b ∩ Iic τ := fun s hs ↦
    ⟨⟨hs.1, hs.2.trans hτ.2⟩, hs.2⟩
  have hsub2 : (Ioc a b ∩ Iic τ : Set ℝ) ⊆ Icc a τ := fun s hs ↦ ⟨hs.1.1.le, hs.2⟩
  rw [Measure.restrict_congr_set
    (ae_eq_Ioc_of_subset hsub1 hsub2 (Ioc_ae_eq_Icc (μ := volume)))]

private def velKernelIntegrand (w g : ℝ → ℝ) (s₁ s₂ τ : ℝ) : ℝ :=
  if s₁ ≤ τ ∧ τ ≤ s₂ then w s₁ * w s₂ * (s₂ - s₁) * g τ else 0

private lemma velKernelIntegrand_base_integrable {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    (hg_cont : ContinuousOn g (Icc a b)) :
    let μ := volume.restrict (Ioc a b)
    Integrable w μ ∧ Integrable (fun s ↦ w s * s) μ ∧ Integrable g μ :=
  ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hw_int,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegrable_mul_continuousOn hab hw_int continuousOn_id),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 (hg_cont.intervalIntegrable_of_Icc hab)⟩

private lemma velKernelIntegrand_integrable_prod {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    (hg_cont : ContinuousOn g (Icc a b)) :
    let μ := volume.restrict (Ioc a b)
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ velKernelIntegrand w g q.1.1 q.2 q.1.2)
      ((μ.prod μ).prod μ) := by
  intro μ
  have hS_fin : SFinite μ := inferInstance
  obtain ⟨hwμ, hwsμ, hgμ⟩ := velKernelIntegrand_base_integrable hab hw_int hg_cont
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 ≤ q.1.2 ∧ q.1.2 ≤ q.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_fst.fst measurable_fst.snd).inter
      (measurableSet_le measurable_fst.snd measurable_snd)
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ velKernelIntegrand w g q.1.1 q.2 q.1.2) =
      S.indicator (fun q ↦ (w q.1.1 * g q.1.2) * (w q.2 * q.2) -
        ((w q.1.1 * q.1.1) * g q.1.2) * w q.2) := by
    ext q
    simp only [velKernelIntegrand, Set.indicator_apply, Set.mem_ofPred_eq, S]
    split_ifs <;> ring
  rw [heq]
  exact (((hwμ.mul_prod hgμ).mul_prod hwsμ).sub ((hwsμ.mul_prod hgμ).mul_prod hwμ)).indicator hS

private lemma velKernelIntegrand_integrableOn_snd_tau {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    (hg_cont : ContinuousOn g (Icc a b)) (s₁ : ℝ) :
    IntegrableOn (Function.uncurry fun s₂ τ ↦ velKernelIntegrand w g s₁ s₂ τ)
      (uIoc a b ×ˢ uIoc a b) := by
  let μ := volume.restrict (Ioc a b)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, uIoc_of_le hab]
  obtain ⟨hwμ, hwsμ, hgμ⟩ := velKernelIntegrand_base_integrable hab hw_int hg_cont
  let S : Set (ℝ × ℝ) := {p | s₁ ≤ p.2 ∧ p.2 ≤ p.1}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have heq : Function.uncurry (fun s₂ τ ↦ velKernelIntegrand w g s₁ s₂ τ) =
      S.indicator (fun p : ℝ × ℝ ↦ (w s₁ * (w p.1 * p.1)) * g p.2 -
        ((w s₁ * s₁) * w p.1) * g p.2) := by
    ext ⟨s₂, τ⟩
    simp only [Function.uncurry_apply_pair, velKernelIntegrand, Set.indicator_apply,
      Set.mem_ofPred_eq, S]
    split_ifs <;> ring
  rw [heq]
  exact (((hwsμ.const_mul (w s₁)).mul_prod hgμ).sub
    ((hwμ.const_mul (w s₁ * s₁)).mul_prod hgμ)).indicator hS

private lemma velKernelIntegrand_integrable_prod_tau {a b : ℝ} (hab : a ≤ b)
    {w g : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    (hg_cont : ContinuousOn g (Icc a b)) :
    let μ := volume.restrict (Ioc a b)
    Integrable (fun q : (ℝ × ℝ) × ℝ ↦ velKernelIntegrand w g q.1.1 q.1.2 q.2)
      ((μ.prod μ).prod μ) := by
  intro μ
  have hS_fin : SFinite μ := inferInstance
  obtain ⟨hwμ, hwsμ, hgμ⟩ := velKernelIntegrand_base_integrable hab hw_int hg_cont
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 ≤ q.2 ∧ q.2 ≤ q.1.2}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_fst.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd)
  have heq : (fun q : (ℝ × ℝ) × ℝ ↦ velKernelIntegrand w g q.1.1 q.1.2 q.2) =
      S.indicator (fun q ↦ (w q.1.1 * (w q.1.2 * q.1.2)) * g q.2 -
        ((w q.1.1 * q.1.1) * w q.1.2) * g q.2) := by
    ext q
    simp only [velKernelIntegrand, Set.indicator_apply, Set.mem_ofPred_eq, S]
    split_ifs <;> ring
  rw [heq]
  exact (((hwμ.mul_prod hwsμ).mul_prod hgμ).sub ((hwsμ.mul_prod hwμ).mul_prod hgμ)).indicator hS

private lemma velKernelIntegrand_tau_eq {a b s₁ s₂ : ℝ} (hab : a ≤ b) (hs₁ : s₁ ∈ Icc a b)
    (hs₂ : s₂ ∈ Icc a b) {w g : ℝ → ℝ} :
    ∫ τ in a..b, velKernelIntegrand w g s₁ s₂ τ =
      if s₁ ≤ s₂ then w s₁ * w s₂ * (s₂ - s₁) * ∫ τ in s₁..s₂, g τ else 0 := by
  rw [intervalIntegral.integral_of_le hab]
  split_ifs with hs₁₂
  · have hind : (fun τ ↦ velKernelIntegrand w g s₁ s₂ τ) =
        (Icc s₁ s₂).indicator (fun τ ↦ w s₁ * w s₂ * (s₂ - s₁) * g τ) := by
      ext τ; simp only [velKernelIntegrand, Set.indicator_apply, mem_Icc]
    rw [hind, setIntegral_Ioc_inter_Icc_of_le hs₁.1 hs₁₂ hs₂.2,
      intervalIntegral.integral_const_mul]
  · have hzero : (fun τ ↦ velKernelIntegrand w g s₁ s₂ τ) = fun _ ↦ 0 := by
      ext τ; simp only [velKernelIntegrand, ite_eq_right_iff]
      intro ⟨h1, h2⟩; exact absurd (h1.trans h2) hs₁₂
    rw [hzero, MeasureTheory.integral_zero]

private lemma velKernelIntegrand_inner_eq_lhs {a b s₁ : ℝ} (hab : a ≤ b) (hs₁ : s₁ ∈ Icc a b)
    {w g : ℝ → ℝ} :
    ∫ s₂ in a..b, ∫ τ in a..b, velKernelIntegrand w g s₁ s₂ τ =
      ∫ s₂ in s₁..b, w s₁ * w s₂ * (s₂ - s₁) * ∫ τ in s₁..s₂, g τ := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_Ioc_inter_Ici_of_mem hs₁]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₂ hs₂ ↦ ?_
  rw [velKernelIntegrand_tau_eq hab hs₁ ⟨hs₂.1.le, hs₂.2⟩]
  simp only [Set.indicator_apply, mem_Ici]

private lemma velKernelIntegrand_inner_eq_rhs {a b τ : ℝ} (hab : a ≤ b) (hτ : τ ∈ Icc a b)
    {w g : ℝ → ℝ} :
    ∫ s₁ in a..b, ∫ s₂ in a..b, velKernelIntegrand w g s₁ s₂ τ =
      Optimization.hessianFreeContKernel w a b τ * g τ := by
  rw [intervalIntegral.integral_of_le hab, Optimization.hessianFreeContKernel_def,
    ← intervalIntegral.integral_mul_const, ← setIntegral_Ioc_inter_Iic_of_mem hτ]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₁ _ ↦ ?_
  simp only [Set.indicator_apply, mem_Iic, intervalIntegral.integral_of_le hab]
  split_ifs with hs₁τ
  · rw [← setIntegral_Ioc_inter_Ici_of_mem hτ, ← MeasureTheory.integral_mul_const]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₂ _ ↦ ?_
    simp only [velKernelIntegrand, Set.indicator_apply, mem_Ici, hs₁τ, true_and]
    split_ifs <;> ring
  · have hzero : (fun s₂ ↦ velKernelIntegrand w g s₁ s₂ τ) = fun _ ↦ 0 := by
      ext s₂; simp only [velKernelIntegrand, ite_eq_right_iff]
      intro ⟨h1, _⟩; exact absurd h1 hs₁τ
    rw [hzero, MeasureTheory.integral_zero]

private lemma fubini_velocity_kernel_eq {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_int : IntervalIntegrable w volume a b)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Icc a b)) :
    ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * (s₂ - s₁) * (∫ τ in s₁..s₂, g τ) =
      ∫ τ in a..b, Optimization.hessianFreeContKernel w a b τ * g τ := by
  let μ := volume.restrict (Ioc a b)
  have hS_fin : SFinite μ := inferInstance
  have hG := velKernelIntegrand_integrable_prod hab hw_int hg_cont
  have h_outer : IntegrableOn
      (Function.uncurry fun s₁ τ ↦ ∫ s₂ in a..b, velKernelIntegrand w g s₁ s₂ τ)
      (uIoc a b ×ˢ uIoc a b) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, uIoc_of_le hab]
    simpa only [Function.uncurry_def, intervalIntegral.integral_of_le hab] using
      hG.integral_prod_left
  calc ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * (s₂ - s₁) * (∫ τ in s₁..s₂, g τ)
      = ∫ s₁ in a..b, ∫ s₂ in a..b, ∫ τ in a..b, velKernelIntegrand w g s₁ s₂ τ := by
        refine intervalIntegral.integral_congr fun s₁ hs₁ ↦ ?_
        rw [uIcc_of_le hab] at hs₁
        exact (velKernelIntegrand_inner_eq_lhs hab hs₁).symm
    _ = ∫ s₁ in a..b, ∫ τ in a..b, ∫ s₂ in a..b, velKernelIntegrand w g s₁ s₂ τ := by
        refine intervalIntegral.integral_congr fun s₁ _ ↦ ?_
        exact MeasureTheory.intervalIntegral_intervalIntegral_swap
          (velKernelIntegrand_integrableOn_snd_tau hab hw_int hg_cont s₁)
    _ = ∫ τ in a..b, ∫ s₁ in a..b, ∫ s₂ in a..b, velKernelIntegrand w g s₁ s₂ τ :=
        MeasureTheory.intervalIntegral_intervalIntegral_swap h_outer
    _ = ∫ τ in a..b, Optimization.hessianFreeContKernel w a b τ * g τ := by
        refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
        rw [uIcc_of_le hab] at hτ
        exact velKernelIntegrand_inner_eq_rhs hab hτ

/-- **Continuous trajectory-velocity Hessian-free inequality.**
For `f : E → ℝ` with `M`-Lipschitz Hessian, `a ≤ b`, nonnegative `w` with `∫_a^b w = 1`, and
trajectory `x : ℝ → E` differentiable along `[a, b]` with continuous velocity `xdot`:
`‖∇ f (∫_a^b w(τ) x(τ) dτ)‖ ≤ ‖∫_a^b w(τ) ∇ f(x(τ)) dτ‖ +
(M / 2) * ∫_a^b F_w(a, b; τ) ‖xdot(τ)‖² dτ`. -/
theorem hessianFree_norm_gradient_intervalIntegral_le_add_kernel {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℝ} (hw_nn : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hw_int : IntervalIntegrable w volume a b) (hw_one : ∫ s in a..b, w s = 1)
    {x xdot : ℝ → E} (hx_cont : ContinuousOn x (Icc a b))
    (hxdot_cont : ContinuousOn xdot (Icc a b))
    (hx_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt x (xdot τ) (Icc a b) τ) :
    ‖gradient f (∫ τ in a..b, w τ • x τ)‖ ≤
      ‖∫ τ in a..b, w τ • gradient f (x τ)‖ +
        (M / 2) * ∫ τ in a..b, hessianFreeContKernel w a b τ * ‖xdot τ‖ ^ 2 := by
  have hbase :=
    hessianFree_norm_gradient_intervalIntegral_sub_le_iter hf hab hw_nn hw_int hw_one hx_cont
  have htri : ‖gradient f (∫ τ in a..b, w τ • x τ)‖ ≤
      ‖∫ τ in a..b, w τ • gradient f (x τ)‖ +
        ‖gradient f (∫ τ in a..b, w τ • x τ) - ∫ τ in a..b, w τ • gradient f (x τ)‖ := by
    calc ‖gradient f (∫ τ in a..b, w τ • x τ)‖
        = ‖(∫ τ in a..b, w τ • gradient f (x τ)) +
            (gradient f (∫ τ in a..b, w τ • x τ) - ∫ τ in a..b, w τ • gradient f (x τ))‖ := by
          abel_nf
      _ ≤ ‖∫ τ in a..b, w τ • gradient f (x τ)‖ +
            ‖gradient f (∫ τ in a..b, w τ • x τ) - ∫ τ in a..b, w τ • gradient f (x τ)‖ :=
          norm_add_le _ _
  have hseg : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ →
      ‖x s₁ - x s₂‖ ^ 2 ≤ (s₂ - s₁) * ∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2 := by
    intro s₁ hs₁ s₂ hs₂ hs₁₂
    have hint_xd : IntervalIntegrable xdot volume s₁ s₂ :=
      (hxdot_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)).intervalIntegrable_of_Icc hs₁₂
    have hint_sq : IntervalIntegrable (fun τ ↦ ‖xdot τ‖ ^ 2) volume s₁ s₂ :=
      ((hxdot_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)).norm.pow 2).intervalIntegrable_of_Icc hs₁₂
    have hint_nrm : IntervalIntegrable (fun τ ↦ ‖xdot τ‖) volume s₁ s₂ :=
      (hxdot_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)).norm.intervalIntegrable_of_Icc hs₁₂
    have hftc : x s₂ - x s₁ = ∫ τ in s₁..s₂, xdot τ := by
      refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs₁₂
        (hx_cont.mono (Icc_subset_Icc hs₁.1 hs₂.2)) (fun τ hτ ↦ ?_) hint_xd).symm
      obtain ⟨hτ1, hτ2⟩ := Set.mem_Ioo.1 hτ
      exact ((hx_deriv τ ⟨hs₁.1.trans (le_of_lt hτ1), (le_of_lt hτ2).trans hs₂.2⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hs₁.1 hτ1)
          (lt_of_lt_of_le hτ2 hs₂.2))).hasDerivWithinAt
    have hnrm : ‖x s₁ - x s₂‖ ≤ ∫ τ in s₁..s₂, ‖xdot τ‖ := by
      rw [norm_sub_rev, hftc]
      exact intervalIntegral.norm_integral_le_integral_norm hs₁₂
    set L : ℝ := s₂ - s₁
    set I : ℝ := ∫ τ in s₁..s₂, ‖xdot τ‖
    have hquad : 0 ≤ L * (L * (∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2) - I ^ 2) := by
      have hnn : 0 ≤ ∫ τ in s₁..s₂, (L * ‖xdot τ‖ - I) ^ 2 :=
        intervalIntegral.integral_nonneg hs₁₂ fun τ _ ↦ sq_nonneg _
      have hexp : ∫ τ in s₁..s₂, (L * ‖xdot τ‖ - I) ^ 2 =
          L ^ 2 * (∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2) - 2 * L * I * I + I ^ 2 * L := by
        have h1 : (fun τ ↦ (L * ‖xdot τ‖ - I) ^ 2) =
            fun τ ↦ L ^ 2 * ‖xdot τ‖ ^ 2 - 2 * L * I * ‖xdot τ‖ + I ^ 2 := by ext τ; ring
        rw [h1, intervalIntegral.integral_add
          ((hint_sq.const_mul _).sub (hint_nrm.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub (hint_sq.const_mul _) (hint_nrm.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [L, I]
        ring
      have hsame : L ^ 2 * (∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2) - 2 * L * I * I + I ^ 2 * L =
          L * (L * (∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2) - I ^ 2) := by ring
      linarith
    rcases eq_or_lt_of_le (sub_nonneg.2 hs₁₂) with h0 | hpos
    · have hs12_eq : s₁ = s₂ := by linarith
      subst hs12_eq; simp
    · have hI_le : I ^ 2 ≤ L * ∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2 := by
        nlinarith [div_nonneg hquad hpos.le,
          mul_div_cancel₀ (L * (∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2) - I ^ 2) hpos.ne']
      calc ‖x s₁ - x s₂‖ ^ 2 ≤ I ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnrm 2
        _ ≤ L * ∫ τ in s₁..s₂, ‖xdot τ‖ ^ 2 := hI_le
  let μ := volume.restrict (Ioc a b)
  have hS_fin : SFinite μ := inferInstance
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  have hT : MeasurableSet T := measurableSet_le measurable_fst measurable_snd
  let K₁ : ℝ × ℝ → ℝ := T.indicator fun p ↦ w p.1 * w p.2 * ‖x p.1 - x p.2‖ ^ 2
  have hK₁_int : Integrable K₁ (μ.prod μ) := by
    refine (prod_integrable_of_intervalIntegrable_continuousOn hab hw_int ?_).indicator hT
    have hx1 : ContinuousOn (fun p : ℝ × ℝ ↦ x p.1) (Icc a b ×ˢ Icc a b) :=
      hx_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    have hx2 : ContinuousOn (fun p : ℝ × ℝ ↦ x p.2) (Icc a b ×ˢ Icc a b) :=
      hx_cont.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
    exact (hx1.sub hx2).norm.pow 2
  let g : ℝ → ℝ := fun τ ↦ ‖xdot τ‖ ^ 2
  have hg_cont : ContinuousOn g (Icc a b) := hxdot_cont.norm.pow 2
  let K₂' : ℝ × ℝ → ℝ := fun p ↦ ∫ τ in a..b, velKernelIntegrand w g p.1 p.2 τ
  have hK₂'_int : Integrable K₂' (μ.prod μ) := by
    have hGt := velKernelIntegrand_integrable_prod_tau hab hw_int hg_cont
    simpa only [K₂', intervalIntegral.integral_of_le hab] using hGt.integral_prod_left
  have hmono_ae : K₁ ≤ᵐ[μ.prod μ] K₂' := by
    have hmem : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Ioc a b ×ˢ Ioc a b := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hp1 : p.1 ∈ Icc a b := ⟨hp.1.1.le, hp.1.2⟩
    have hp2 : p.2 ∈ Icc a b := ⟨hp.2.1.le, hp.2.2⟩
    simp only [K₁, K₂', Set.indicator_apply, Set.mem_ofPred_eq, T,
      velKernelIntegrand_tau_eq hab hp1 hp2]
    split_ifs with hp12
    · have hle := hseg p.1 hp1 p.2 hp2 hp12
      have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (hw_nn p.1 hp1) (hw_nn p.2 hp2))
      linarith
    · exact le_rfl
  have hK₁_eq : ∫ p : ℝ × ℝ, K₁ p ∂(μ.prod μ) =
      ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * ‖x s₁ - x s₂‖ ^ 2 := by
    rw [MeasureTheory.integral_prod K₁ hK₁_int, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₁ hs₁ ↦ ?_
    rw [← setIntegral_Ioc_inter_Ici_of_mem ⟨hs₁.1.le, hs₁.2⟩]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₂ _ ↦ ?_
    simp [K₁, T, Set.indicator_apply]
  have hK₂'_eq : ∫ p : ℝ × ℝ, K₂' p ∂(μ.prod μ) =
      ∫ τ in a..b, Optimization.hessianFreeContKernel w a b τ * ‖xdot τ‖ ^ 2 := by
    rw [MeasureTheory.integral_prod K₂' hK₂'_int, intervalIntegral.integral_of_le hab]
    have heq : ∫ s₁ in Ioc a b, ∫ s₂ in Ioc a b, K₂' (s₁, s₂) =
        ∫ s₁ in a..b, ∫ s₂ in s₁..b, w s₁ * w s₂ * (s₂ - s₁) * ∫ τ in s₁..s₂, g τ := by
      rw [intervalIntegral.integral_of_le hab]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s₁ hs₁ ↦ ?_
      rw [← intervalIntegral.integral_of_le hab]
      exact velKernelIntegrand_inner_eq_lhs hab ⟨hs₁.1.le, hs₁.2⟩
    rw [heq, fubini_velocity_kernel_eq hab hw_int hg_cont, intervalIntegral.integral_of_le hab]
  have hint_mono := MeasureTheory.integral_mono_ae hK₁_int hK₂'_int hmono_ae
  rw [hK₁_eq, hK₂'_eq] at hint_mono
  have hm := mul_le_mul_of_nonneg_left hint_mono (div_nonneg hf.nonneg zero_le_two)
  linarith

end ContinuousHessianFree

/-! ### 5. Discrete trajectory-velocity bridge -/

section DiscreteTrajectoryBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Discrete trajectory-velocity Hessian-free inequality.**
For `f : E → ℝ` with `M`-Lipschitz continuous Hessian, `m, n : ℕ`, nonnegative discrete weights
`w` summing to `1` on `Finset.Ico m n` (forcing `m < n`), and any sequence `x : ℕ → E`:
`‖∇ f (∑_{τ=m}^{n-1} w τ • x τ)‖ ≤ ‖∑_{τ=m}^{n-1} w τ • ∇ f (x τ)‖ +
(M / 2) * ∑_{τ=m}^{n-2} F_w(m, n; τ) * ‖x (τ + 1) - x τ‖ ^ 2`. -/
theorem hessianFree_norm_gradient_sum_le_add_kernel {M : ℝ} {f : E → ℝ}
    (hf : HasLipschitzHessian M f) {m n : ℕ} {w : ℕ → ℝ} (hw_nn : ∀ τ ∈ Finset.Ico m n, 0 ≤ w τ)
    (hw_sum : ∑ τ ∈ Finset.Ico m n, w τ = 1) (x : ℕ → E) :
    ‖gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ)‖ ≤
      ‖∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)‖ +
        (M / 2) * ∑ τ ∈ Finset.Ico m (n - 1),
          hessianFreeDiscKernel w m n τ * ‖x (τ + 1) - x τ‖ ^ 2 := by
  have hbase :=
    hessianFree_norm_gradient_sum_sub_le_half_sum_lt hf (Finset.Ico m n) w x hw_nn hw_sum
  have htri : ‖gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ)‖ ≤
      ‖∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)‖ +
        ‖gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ) -
          ∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)‖ := by
    calc ‖gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ)‖
        = ‖(∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)) +
            (gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ) -
              ∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ))‖ := by abel_nf
      _ ≤ ‖∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)‖ +
            ‖gradient f (∑ τ ∈ Finset.Ico m n, w τ • x τ) -
              ∑ τ ∈ Finset.Ico m n, w τ • gradient f (x τ)‖ := norm_add_le _ _
  have hseg : ∀ s₁ s₂ : ℕ, s₁ < s₂ →
      ‖x s₁ - x s₂‖ ^ 2 ≤ ((s₂ : ℝ) - (s₁ : ℝ)) *
        ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ ^ 2 := by
    intro s₁ s₂ hs₁₂
    have htelesc : x s₂ - x s₁ = ∑ τ ∈ Finset.Ico s₁ s₂, (x (τ + 1) - x τ) := by
      refine Nat.le_induction (by simp) (fun k hk ih ↦ ?_) s₂ hs₁₂.le
      rw [Finset.sum_Ico_succ_top hk, ← ih]
      abel
    have hnorm : ‖x s₁ - x s₂‖ ≤ ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ := by
      rw [norm_sub_rev, htelesc]; exact norm_sum_le _ _
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ico s₁ s₂)
      (f := fun τ ↦ ‖x (τ + 1) - x τ‖)
    rw [Nat.card_Ico] at hcs
    have hcast : ((s₂ - s₁ : ℕ) : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := by
      rw [Nat.cast_sub hs₁₂.le]
    calc ‖x s₁ - x s₂‖ ^ 2 ≤ (∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ((s₂ : ℝ) - (s₁ : ℝ)) * ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ ^ 2 := by
          simpa only [hcast] using hcs
  have hsum_le : ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n with s₁ < s₂,
      w s₁ * w s₂ * ‖x s₁ - x s₂‖ ^ 2 ≤
      ∑ τ ∈ Finset.Ico m (n - 1),
        hessianFreeDiscKernel w m n τ * ‖x (τ + 1) - x τ‖ ^ 2 := by
    have h1 : ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n with s₁ < s₂,
        w s₁ * w s₂ * ‖x s₁ - x s₂‖ ^ 2 ≤
        ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n with s₁ < s₂,
          w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ)) *
            ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ ^ 2 := by
      refine Finset.sum_le_sum fun s₁ hs₁ ↦ Finset.sum_le_sum fun s₂ hs₂ ↦ ?_
      rw [Finset.mem_filter] at hs₂
      have hmul := mul_le_mul_of_nonneg_left (hseg s₁ s₂ hs₂.2)
        (mul_nonneg (hw_nn s₁ hs₁) (hw_nn s₂ hs₂.1))
      linarith
    have h2 : ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n with s₁ < s₂,
        w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ)) *
          ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ ^ 2 =
        ∑ τ ∈ Finset.Ico m (n - 1),
          hessianFreeDiscKernel w m n τ * ‖x (τ + 1) - x τ‖ ^ 2 := by
      let f3 : ℕ → ℕ → ℕ → ℝ := fun s₁ s₂ τ ↦
        if m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n then
          w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ)) * ‖x (τ + 1) - x τ‖ ^ 2
        else 0
      have hL : ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n with s₁ < s₂,
          w s₁ * w s₂ * ((s₂ : ℝ) - (s₁ : ℝ)) *
            ∑ τ ∈ Finset.Ico s₁ s₂, ‖x (τ + 1) - x τ‖ ^ 2 =
          ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n,
            ∑ τ ∈ Finset.Ico m (n - 1), f3 s₁ s₂ τ := by
        refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
        rw [Finset.mem_Ico] at hs₁ hs₂
        by_cases hs₁₂ : s₁ < s₂
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hs₁₂ h), Finset.mul_sum]
          have hsub : Finset.Ico s₁ s₂ ⊆ Finset.Ico m (n - 1) := by
            intro τ hτ
            rw [Finset.mem_Ico] at hτ ⊢
            exact ⟨hs₁.1.trans hτ.1, by omega⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
            rw [Finset.mem_Ico] at hτ
            have hcond : m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n :=
              ⟨hs₁.1, hτ.1, hτ.2, hs₂.2⟩
            dsimp only [f3]
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hcond h)]
          · intro τ _ hτ_not
            rw [Finset.mem_Ico] at hτ_not
            have hnot : ¬ (m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n) := by omega
            dsimp only [f3]
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)]
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hs₁₂)]
          refine (Finset.sum_eq_zero fun τ _ ↦ ?_).symm
          have hnot : ¬ (m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n) := by omega
          dsimp only [f3]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)]
      have hR : ∑ τ ∈ Finset.Ico m (n - 1),
          hessianFreeDiscKernel w m n τ * ‖x (τ + 1) - x τ‖ ^ 2 =
          ∑ τ ∈ Finset.Ico m (n - 1), ∑ s₁ ∈ Finset.Ico m n,
            ∑ s₂ ∈ Finset.Ico m n, f3 s₁ s₂ τ := by
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        rw [hessianFreeDiscKernel_def, Finset.sum_mul]
        rw [Finset.mem_Ico] at hτ
        have hsub1 : Finset.Icc m τ ⊆ Finset.Ico m n := fun s₁ hs₁ ↦ by
          rw [Finset.mem_Icc] at hs₁
          rw [Finset.mem_Ico]
          exact ⟨hs₁.1, lt_of_le_of_lt hs₁.2 (lt_of_lt_of_le hτ.2 (Nat.sub_le n 1))⟩
        rw [← Finset.sum_subset hsub1]
        · refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
          rw [Finset.mem_Icc] at hs₁
          rw [Finset.sum_mul]
          have hsub2 : Finset.Ico (τ + 1) n ⊆ Finset.Ico m n := fun s₂ hs₂ ↦ by
            rw [Finset.mem_Ico] at hs₂ ⊢
            exact ⟨hs₁.1.trans (hs₁.2.trans (Nat.le_trans (Nat.le_succ τ) hs₂.1)), hs₂.2⟩
          rw [← Finset.sum_subset hsub2]
          · refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
            rw [Finset.mem_Ico] at hs₂
            have hcond : m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n :=
              ⟨hs₁.1, hs₁.2, hs₂.1, hs₂.2⟩
            dsimp only [f3]
            rw [ite_eq_left_iff.2 (fun h ↦ absurd hcond h)]
          · intro s₂ _ hs₂_not
            rw [Finset.mem_Ico] at hs₂_not
            have hnot : ¬ (m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n) := by omega
            dsimp only [f3]
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)]
        · intro s₁ _ hs₁_not
          rw [Finset.mem_Icc] at hs₁_not
          refine Finset.sum_eq_zero fun s₂ _ ↦ ?_
          have hnot : ¬ (m ≤ s₁ ∧ s₁ ≤ τ ∧ τ + 1 ≤ s₂ ∧ s₂ < n) := by omega
          dsimp only [f3]
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnot)]
      rw [hL, hR]
      calc ∑ s₁ ∈ Finset.Ico m n, ∑ s₂ ∈ Finset.Ico m n, ∑ τ ∈ Finset.Ico m (n - 1), f3 s₁ s₂ τ
          = ∑ s₁ ∈ Finset.Ico m n, ∑ τ ∈ Finset.Ico m (n - 1),
              ∑ s₂ ∈ Finset.Ico m n, f3 s₁ s₂ τ :=
            Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_comm
        _ = ∑ τ ∈ Finset.Ico m (n - 1), ∑ s₁ ∈ Finset.Ico m n,
              ∑ s₂ ∈ Finset.Ico m n, f3 s₁ s₂ τ := Finset.sum_comm
    exact h1.trans_eq h2
  nlinarith [hf.nonneg]

end DiscreteTrajectoryBridge

/-! ### 6. Non-vacuity and sharpness witnesses -/

/-- Exact attainment of the `M / 12` trapezoidal bound on `x ↦ x ^ 3 / 6` at `x = 1`, `y = 0`. -/
theorem hessianFree_trapezoid_cube_sharp :
    HasLipschitzHessian 1 (fun y : ℝ ↦ y ^ 3 / 6) ∧
      |(1 : ℝ) ^ 3 / 6 - 0 ^ 3 / 6 -
        (1 / 2 : ℝ) * ⟪gradient (fun y : ℝ ↦ y ^ 3 / 6) 1 +
          gradient (fun y : ℝ ↦ y ^ 3 / 6) 0, (1 : ℝ) - 0⟫| =
        (1 / 12 : ℝ) * ‖(1 : ℝ) - 0‖ ^ 3 := by
  refine ⟨hasLipschitzHessian_cube_div_six, ?_⟩
  have hg : ∀ x : ℝ, gradient (fun y : ℝ ↦ y ^ 3 / 6) x = x ^ 2 / 2 := fun x ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
    exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient
  simp only [hg]
  norm_num

/-- Sharpness of `M / 12` on `ℝ`: for every `M > 0` and every `c < M / 12`, there exist a
function `f : ℝ → ℝ` with `M`-Lipschitz Hessian and points `x, y : ℝ` violating the bound
with constant `c`. -/
theorem not_hessianFree_trapezoid_of_lt {M c : ℝ} (hM : 0 < M) (hc : c < M / 12) :
    ∃ (f : ℝ → ℝ) (x y : ℝ), HasLipschitzHessian M f ∧
      c * ‖x - y‖ ^ 3 < |f x - f y - (1 / 2 : ℝ) * ⟪gradient f x + gradient f y, x - y⟫| := by
  let f : ℝ → ℝ := fun z ↦ M * (z ^ 3 / 6)
  have hf_grad : ∀ z : ℝ, gradient f z = M * (z ^ 2 / 2) := fun z ↦ by
    have hd : HasDerivAt f (M * (z ^ 2 / 2)) z := by
      convert ((hasDerivAt_pow 3 z).div_const 6).const_mul M using 1; ring
    exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient
  have hf_hess : ∀ z : ℝ, hessianOperator f z = (M * z) • ContinuousLinearMap.id ℝ ℝ := fun z ↦ by
    rw [← fderiv_gradient, show gradient f = fun u : ℝ ↦ M * (u ^ 2 / 2) from funext hf_grad]
    have hd : HasDerivAt (fun u : ℝ ↦ M * (u ^ 2 / 2)) (M * z) z := by
      convert ((hasDerivAt_pow 2 z).div_const 2).const_mul M using 1; ring
    exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).fderiv
  have hf_lip : HasLipschitzHessian M f := by
    refine ⟨hM.le, fun z ↦ (((hasDerivAt_pow 3 z).div_const 6).const_mul M).differentiableAt,
      ?_, fun x y ↦ ?_⟩
    · rw [show gradient f = fun u : ℝ ↦ M * (u ^ 2 / 2) from funext hf_grad]
      exact fun z ↦ (((hasDerivAt_pow 2 z).div_const 2).const_mul M).differentiableAt
    · rw [hf_hess x, hf_hess y, ← sub_smul, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos hM]
      rfl
  refine ⟨f, 1, 0, hf_lip, ?_⟩
  simp only [hf_grad, f]
  norm_num
  rw [abs_of_neg (by linarith)]
  linarith

/-- Non-vacuous multivariate witness on `EuclideanSpace ℝ (Fin 2)` with positive `M = 1`. -/
theorem hessianFree_finTwo_witness :
    HasLipschitzHessian (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 3 / 6) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3 / 6
  let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hf_deriv : ∀ x, HasFDerivAt f (((x 0) ^ 2 / 2) • p) x := fun x ↦ by
    have hp : HasFDerivAt p p x := p.hasFDerivAt
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) ((x 0) ^ 2 / 2) (x 0) := by
      convert (hasDerivAt_pow 3 (x 0)).div_const 6 using 1; ring
    simpa [f, p, Function.comp_def, smul_eq_mul] using hpow.comp_hasFDerivAt x hp
  have hgrad_eq : ∀ x, gradient f x = ((x 0) ^ 2 / 2) • e := by
    intro x
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hf_deriv x).fderiv]
    ext v
    simp [p, e, EuclideanSpace.inner_single_left]
  refine ⟨zero_le_one, fun x ↦ (hf_deriv x).differentiableAt, ?_, ?_⟩
  · rw [show gradient f = fun x ↦ ((x 0) ^ 2 / 2) • e from funext hgrad_eq]
    intro x
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 0) (x 0) := by
      convert (hasDerivAt_pow 2 (x 0)).div_const 2 using 1; ring
    exact ((hpow.comp_hasFDerivAt x p.hasFDerivAt).smul_const e).differentiableAt
  · intro x y
    have hhess : ∀ z, hessianOperator f z = ((z 0) • p).smulRight e := fun z ↦ by
      rw [← fderiv_gradient,
        show gradient f = fun u ↦ ((u 0) ^ 2 / 2) • e from funext hgrad_eq]
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (z 0) (z 0) := by
        convert (hasDerivAt_pow 2 (z 0)).div_const 2 using 1; ring
      exact ((hpow.comp_hasFDerivAt z p.hasFDerivAt).smul_const e).fderiv
    have hdiff : hessianOperator f x - hessianOperator f y = ((x 0 - y 0) • p).smulRight e := by
      rw [hhess x, hhess y]; ext v i; simp; ring
    rw [hdiff, ContinuousLinearMap.norm_smulRight_apply]
    have hsingle : ‖e‖ = 1 := by simp [e]
    have hp_norm : ‖p‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simpa [p, one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hxy : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    calc ‖((x 0 - y 0) • p)‖ * ‖e‖
        = |x 0 - y 0| * ‖p‖ * 1 := by
          rw [norm_smul, Real.norm_eq_abs, hsingle]
      _ ≤ ‖x - y‖ * 1 * 1 := by gcongr
      _ = 1 * ‖x - y‖ := by ring

/-- Non-collinear discrete and continuous Hessian-free inequality witnesses on
`EuclideanSpace ℝ (Fin 2)` for `f(x) = (x 0) ^ 3 / 6`. -/
theorem hessianFree_finTwo_witness_ineqs :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 3 / 6
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let z : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀ + e₁, -e₀ + e₁]
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ t • e₀ + e₁
    (‖gradient f (∑ i : Fin 2, lam i • z i) - ∑ i : Fin 2, lam i • gradient f (z i)‖ ≤
        (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2 with i < j, lam i * lam j * ‖z i - z j‖ ^ 2) ∧
      (‖gradient f (∫ s in (0 : ℝ)..1, (1 : ℝ) • γ s) -
          ∫ s in (0 : ℝ)..1, (1 : ℝ) • gradient f (γ s)‖ ≤
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (1 : ℝ) *
          ‖γ s - ∫ u in (0 : ℝ)..1, (1 : ℝ) • γ u‖ ^ 2) :=
  ⟨hessianFree_norm_gradient_fin_sum_sub_le hessianFree_finTwo_witness _ _
      (Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩) (by simp [Fin.sum_univ_two]; norm_num),
    hessianFree_norm_gradient_intervalIntegral_sub_le hessianFree_finTwo_witness zero_le_one
      (fun _ _ ↦ zero_le_one) intervalIntegrable_const (by simp)
      (((continuous_id.smul continuous_const).add continuous_const).continuousOn)⟩

end Optimization

end

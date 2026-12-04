/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.HeatKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Heat Convolution Derivatives and Uniform Gaussian Decay

This module develops the differential calculus and Gaussian decay estimates for Euclidean heat
convolutions $w(x, t) = (K_t * f)(x)$:

1. **Explicit heat kernel derivatives (`heatKernelDx`, `heatKernelDxx`, `heatKernelDt`,
   `heatKernelDxt`, `heatKernelDtt`)**: exact pointwise differentiation formulas, the
   pointwise heat equation $\sum_i \partial_i^2 K_t = \partial_t K_t$, and polynomial-Gaussian
   pointwise bounds.
2. **Differentiation under the integral sign (`hasDerivAt_heatConv_coord`,
   `hasDerivAt_heatConv_time`, `hasDerivAt_heatConvDx_coord`, `hasDerivAt_heatConvDx_time`,
   `hasDerivAt_heatConvDt_coord`, `hasDerivAt_heatConvDt_time`)**: valid for all continuous
   functions of at-most-linear growth (`HasLinearGrowth`).
3. **Joint continuity and uniform Gaussian decay (`continuousAt_heatPolyConv`,
   `gaussian_bound_heatPolyConv`)**: for functions with Gaussian decay (`HasGaussianDecay`),
   the heat convolution and its derivatives up to order two preserve Gaussian decay
   uniformly on compact time intervals $[t_1, t_2] \subset (0, \infty)$.
-/

public section

open scoped BigOperators
open MeasureTheory Set Filter Topology Real

namespace MeasureTheory

/-! ## 1. Explicit Heat Kernel Derivatives and Pointwise Bounds -/

section HeatKernelDerivs

/-- First spatial partial derivative $\partial_i K_t(z)$. -/
@[expose]
noncomputable def heatKernelDx (n : ℕ) (i : Fin n) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(z i) / (2 * t) * heatKernel n t z

/-- Second spatial partial derivative $\partial_j \partial_i K_t(z)$. -/
@[expose]
noncomputable def heatKernelDxx (n : ℕ) (i j : Fin n) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (z i * z j / (4 * t ^ 2) - if i = j then 1 / (2 * t) else 0) * heatKernel n t z

/-- First time derivative $\partial_t K_t(z)$. -/
@[expose]
noncomputable def heatKernelDt (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) * heatKernel n t z

/-- Mixed derivative $\partial_t \partial_i K_t(z) = \partial_i \partial_t K_t(z)$. -/
@[expose]
noncomputable def heatKernelDxt (n : ℕ) (i : Fin n) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (z i / (2 * t ^ 2) + -(z i) / (2 * t) * (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))) *
    heatKernel n t z

/-- Second time derivative $\partial_t^2 K_t(z)$. -/
@[expose]
noncomputable def heatKernelDtt (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (-(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
    (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2) * heatKernel n t z

theorem heatKernelDx_def (n : ℕ) (i : Fin n) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDx n i t z = -(z i) / (2 * t) * heatKernel n t z := rfl

theorem heatKernelDxx_def (n : ℕ) (i j : Fin n) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDxx n i j t z =
      (z i * z j / (4 * t ^ 2) - if i = j then 1 / (2 * t) else 0) * heatKernel n t z := rfl

theorem heatKernelDt_def (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDt n t z = (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) * heatKernel n t z := rfl

theorem heatKernelDxt_def (n : ℕ) (i : Fin n) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDxt n i t z =
      (z i / (2 * t ^ 2) + -(z i) / (2 * t) * (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))) *
        heatKernel n t z := rfl

theorem heatKernelDtt_def (n : ℕ) (t : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDtt n t z =
      (-(‖z‖ ^ 2) / (2 * t ^ 3) + (n : ℝ) / (2 * t ^ 2) +
        (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t)) ^ 2) * heatKernel n t z := rfl

@[simp] theorem heatKernelDx_zero (n : ℕ) (i : Fin n) (t : ℝ) :
    heatKernelDx n i t 0 = 0 := by
  simp [heatKernelDx]

@[simp] theorem heatKernelDxt_zero (n : ℕ) (i : Fin n) (t : ℝ) :
    heatKernelDxt n i t 0 = 0 := by
  simp [heatKernelDxt]

/-- Symmetry of second spatial partial derivatives of the heat kernel. -/
theorem heatKernelDxx_comm (n : ℕ) (i j : Fin n) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    heatKernelDxx n i j t z = heatKernelDxx n j i t z := by
  unfold heatKernelDxx
  by_cases h : i = j
  · subst h; ring
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte]; ring

/-- Pointwise heat equation for the heat kernel: $\sum_i \partial_i^2 K_t = \partial_t K_t$. -/
theorem sum_heatKernelDxx_diag_eq_heatKernelDt {n : ℕ} (t : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, heatKernelDxx n i i t z = heatKernelDt n t z := by
  unfold heatKernelDxx heatKernelDt
  simp only [↓reduceIte]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.sum_div]
  have hsq : ∑ i : Fin n, z i * z i = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hsq]; ring

theorem hasDerivAt_heatKernel_coord {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun h : ℝ ↦ heatKernel n t (z + h • EuclideanSpace.single i (1 : ℝ)))
      (heatKernelDx n i t z) 0 := by
  simp only [heatKernelDx_def, heatKernel_def]
  have h1 : HasDerivAt (fun h : ℝ ↦ -(‖z + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) / (4 * t))
      (-(2 * z i) / (4 * t)) 0 := ((hasDerivAt_norm_sq_coord z i).neg).div_const (4 * t)
  have h2 : HasDerivAt
      (fun h : ℝ ↦ (√(4 * Real.pi * t))⁻¹ ^ n *
        Real.exp (-(‖z + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) / (4 * t)))
      ((√(4 * Real.pi * t))⁻¹ ^ n *
        (Real.exp (-(‖z + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2) / (4 * t)) *
          (-(2 * z i) / (4 * t)))) 0 :=
    (h1.exp).const_mul ((√(4 * Real.pi * t))⁻¹ ^ n)
  convert h2 using 1
  simp only [zero_smul, add_zero]
  have hrat : -(2 * z i) / (4 * t) = -(z i) / (2 * t) := by
    field_simp [ht.ne']; ring
  rw [hrat]; ring

theorem hasDerivAt_heatKernel_time {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ heatKernel n s z) (heatKernelDt n t z) t := by
  simp only [heatKernelDt_def, heatKernel_def]
  have h4t : 0 < 4 * Real.pi * t := by positivity
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(4 * Real.pi * s))
      ((4 * Real.pi) / (2 * √(4 * Real.pi * t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi)
    have hcomp := (Real.hasDerivAt_sqrt h4t.ne').comp t hlin
    simpa only [Function.comp_def] using hcomp.congr_deriv (by ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ (√(4 * Real.pi * s))⁻¹)
      (-((4 * Real.pi) / (2 * √(4 * Real.pi * t))) / (√(4 * Real.pi * t)) ^ 2) t :=
    hsqrt.inv (Real.sqrt_pos.mpr h4t).ne'
  have hpow : HasDerivAt (fun s : ℝ ↦ (√(4 * Real.pi * s))⁻¹ ^ n)
      (-(n : ℝ) / (2 * t) * (√(4 * Real.pi * t))⁻¹ ^ n) t := by
    convert hinv.fun_pow n using 1
    cases n with
    | zero => simp
    | succ m =>
      have hsq : √(4 * Real.pi * t) ^ 2 = 4 * Real.pi * t := Real.sq_sqrt h4t.le
      have hne1 : √(4 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr h4t).ne'
      have hne2 : t ≠ 0 := ht.ne'
      have hne3 : Real.pi ≠ 0 := Real.pi_pos.ne'
      simp only [Nat.add_sub_cancel]
      rw [pow_succ, hsq]
      field_simp [hne1, hne2, hne3]
  have harg : HasDerivAt (fun s : ℝ ↦ -(‖z‖ ^ 2) / (4 * s)) (‖z‖ ^ 2 / (4 * t ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by
      simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
    convert (hasDerivAt_const t (-(‖z‖ ^ 2))).fun_div hden (by positivity) using 1
    field_simp [ht.ne']; ring
  convert hpow.fun_mul harg.exp using 1
  ring

theorem hasDerivAt_heatKernelDx_coord {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    HasDerivAt (fun h : ℝ ↦ heatKernelDx n i t (z + h • EuclideanSpace.single j (1 : ℝ)))
      (heatKernelDxx n i j t z) 0 := by
  unfold heatKernelDx heatKernelDxx
  have hcoord : HasDerivAt (fun h : ℝ ↦ -((z + h • EuclideanSpace.single j (1 : ℝ)) i) / (2 * t))
      (-(if i = j then (1 : ℝ) else 0) / (2 * t)) 0 := by
    have hlin : (fun h : ℝ ↦ -((z + h • EuclideanSpace.single j (1 : ℝ)) i) / (2 * t)) =
        fun h ↦ -(z i + h * (if i = j then (1 : ℝ) else 0)) / (2 * t) := by
      ext h
      simp [EuclideanSpace.single, PiLp.single_apply]
    rw [hlin]
    have hd : HasDerivAt (fun h : ℝ ↦ z i + h * (if i = j then (1 : ℝ) else 0))
        (if i = j then (1 : ℝ) else 0) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (z i)).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (if i = j then (1 : ℝ) else 0))
    exact (hd.neg).div_const (2 * t)
  convert hcoord.fun_mul (hasDerivAt_heatKernel_coord ht z j) using 1
  simp only [zero_smul, add_zero, heatKernelDx]
  split_ifs <;> (field_simp [ht.ne']; ring)

theorem hasDerivAt_heatKernelDx_time {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun s : ℝ ↦ heatKernelDx n i s z) (heatKernelDxt n i t z) t := by
  unfold heatKernelDx heatKernelDxt
  have h1 : HasDerivAt (fun s : ℝ ↦ -(z i) / (2 * s)) (z i / (2 * t ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert (hasDerivAt_const t (-(z i))).fun_div hden (by positivity) using 1
    field_simp [ht.ne']; ring
  convert h1.fun_mul (hasDerivAt_heatKernel_time ht z) using 1
  unfold heatKernelDt
  field_simp [ht.ne']

theorem hasDerivAt_heatKernelDt_coord {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    HasDerivAt (fun h : ℝ ↦ heatKernelDt n t (z + h • EuclideanSpace.single i (1 : ℝ)))
      (heatKernelDxt n i t z) 0 := by
  unfold heatKernelDt heatKernelDxt
  have h1 : HasDerivAt
      (fun h : ℝ ↦ ‖z + h • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 / (4 * t ^ 2) -
        (n : ℝ) / (2 * t))
      (2 * z i / (4 * t ^ 2)) 0 :=
    ((hasDerivAt_norm_sq_coord z i).div_const (4 * t ^ 2)).sub_const _
  convert h1.fun_mul (hasDerivAt_heatKernel_coord ht z i) using 1
  simp only [zero_smul, add_zero, heatKernelDx]
  field_simp [ht.ne']; ring

theorem hasDerivAt_heatKernelDt_time {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s : ℝ ↦ heatKernelDt n s z) (heatKernelDtt n t z) t := by
  unfold heatKernelDt heatKernelDtt
  have h1 : HasDerivAt (fun s : ℝ ↦ ‖z‖ ^ 2 / (4 * s ^ 2)) (-(‖z‖ ^ 2) / (2 * t ^ 3)) t := by
    have hden : HasDerivAt (fun s : ℝ ↦ 4 * s ^ 2) (8 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (4 : ℝ) using 1; ring
    convert (hasDerivAt_const t (‖z‖ ^ 2)).fun_div hden (by positivity) using 1
    field_simp [ht.ne']; ring
  have h2 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) / (2 * s)) (-(n : ℝ) / (2 * t ^ 2)) t := by
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    convert (hasDerivAt_const t (n : ℝ)).fun_div hden (by positivity) using 1
    field_simp [ht.ne']; ring
  convert (h1.fun_sub h2).fun_mul (hasDerivAt_heatKernel_time ht z) using 1
  unfold heatKernelDt
  ring

/-- Uniform envelope for the heat kernel on `[t₁, t₂]`. -/
theorem heatKernel_le_of_Icc {n : ℕ} {t₁ t₂ s : ℝ} (ht₁ : 0 < t₁) (hs : s ∈ Icc t₁ t₂)
    (z : EuclideanSpace ℝ (Fin n)) :
    heatKernel n s z ≤ (√(4 * Real.pi * t₁))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t₂)) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs.1
  have ht₂ : 0 < t₂ := lt_of_lt_of_le hs_pos hs.2
  simp only [heatKernel_def]
  have h1 : (√(4 * Real.pi * s))⁻¹ ^ n ≤ (√(4 * Real.pi * t₁))⁻¹ ^ n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hs.1]))
  have h2 : Real.exp (-(‖z‖ ^ 2) / (4 * s)) ≤ Real.exp (-(‖z‖ ^ 2) / (4 * t₂)) := by
    apply Real.exp_le_exp.mpr
    have hdiv : ‖z‖ ^ 2 / (4 * t₂) ≤ ‖z‖ ^ 2 / (4 * s) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
    have hr1 : -(‖z‖ ^ 2) / (4 * s) = -(‖z‖ ^ 2 / (4 * s)) := by ring
    have hr2 : -(‖z‖ ^ 2) / (4 * t₂) = -(‖z‖ ^ 2 / (4 * t₂)) := by ring
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

private lemma abs_coord_le_norm {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |z i| ≤ ‖z‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma norm_pow_le_one_add_pow {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    {k m : ℕ} (hkm : k ≤ m) :
    ‖z‖ ^ k ≤ 1 + ‖z‖ ^ m := by
  rcases le_total ‖z‖ 1 with h | h
  · have h1 : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) h
    linarith [pow_nonneg (norm_nonneg z) m]
  · have h2 : ‖z‖ ^ k ≤ ‖z‖ ^ m := pow_le_pow_right₀ h hkm
    linarith

/-- Pointwise polynomial bound for the prefactor of `heatKernelDx`. -/
theorem abs_poly_heatKernelDx_le {n : ℕ} (i : Fin n) {t₁ s : ℝ} (ht₁ : 0 < t₁) (hs : t₁ ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |-(z i) / (2 * s)| ≤ (1 / (2 * t₁)) * (1 + ‖z‖ ^ 1) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs
  rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s), pow_one]
  have h1 : |z i| / (2 * s) ≤ ‖z‖ / (2 * t₁) :=
    div_le_div₀ (norm_nonneg z) (abs_coord_le_norm z i) (by positivity) (by linarith)
  have h2 : ‖z‖ / (2 * t₁) = (1 / (2 * t₁)) * ‖z‖ := by ring
  have hc : 0 ≤ 1 / (2 * t₁) := by positivity
  nlinarith

/-- Pointwise polynomial bound for the prefactor of `heatKernelDxx`. -/
theorem abs_poly_heatKernelDxx_le {n : ℕ} (i j : Fin n) {t₁ s : ℝ} (ht₁ : 0 < t₁) (hs : t₁ ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |z i * z j / (4 * s ^ 2) - (if i = j then 1 / (2 * s) else 0)| ≤
      (1 / (4 * t₁ ^ 2) + 1 / (2 * t₁)) * (1 + ‖z‖ ^ 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs
  have h1 : |z i * z j / (4 * s ^ 2)| ≤ ‖z‖ ^ 2 / (4 * t₁ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * s ^ 2)]
    refine div_le_div₀ (sq_nonneg ‖z‖) ?_ (by positivity) (by nlinarith)
    have hi := abs_coord_le_norm z i
    have hj := abs_coord_le_norm z j
    nlinarith [abs_nonneg (z i), abs_nonneg (z j)]
  have h2 : |(if i = j then (1 : ℝ) / (2 * s) else 0)| ≤ 1 / (2 * t₁) := by
    split_ifs
    · rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    · rw [abs_zero]; positivity
  have htri := abs_sub (z i * z j / (4 * s ^ 2)) (if i = j then 1 / (2 * s) else 0)
  have ha : 0 ≤ 1 / (4 * t₁ ^ 2) := by positivity
  have hb : 0 ≤ 1 / (2 * t₁) := by positivity
  have hr : ‖z‖ ^ 2 / (4 * t₁ ^ 2) = 1 / (4 * t₁ ^ 2) * ‖z‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖z‖]

/-- Pointwise polynomial bound for the prefactor of `heatKernelDt`. -/
theorem abs_poly_heatKernelDt_le {n : ℕ} {t₁ s : ℝ} (ht₁ : 0 < t₁) (hs : t₁ ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)| ≤
      (1 / (4 * t₁ ^ 2) + (n : ℝ) / (2 * t₁)) * (1 + ‖z‖ ^ 2) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs
  have h1 : |‖z‖ ^ 2 / (4 * s ^ 2)| ≤ ‖z‖ ^ 2 / (4 * t₁ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have h2 : |(n : ℝ) / (2 * s)| ≤ (n : ℝ) / (2 * t₁) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have htri := abs_sub (‖z‖ ^ 2 / (4 * s ^ 2)) ((n : ℝ) / (2 * s))
  have ha : 0 ≤ 1 / (4 * t₁ ^ 2) := by positivity
  have hb : 0 ≤ (n : ℝ) / (2 * t₁) := by positivity
  have hr : ‖z‖ ^ 2 / (4 * t₁ ^ 2) = 1 / (4 * t₁ ^ 2) * ‖z‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖z‖]

/-- Pointwise polynomial bound for the prefactor of `heatKernelDxt`. -/
theorem abs_poly_heatKernelDxt_le {n : ℕ} (i : Fin n) {t₁ s : ℝ} (ht₁ : 0 < t₁) (hs : t₁ ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |z i / (2 * s ^ 2) + -(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))| ≤
      (1 / (2 * t₁ ^ 2) + 1 / (8 * t₁ ^ 3) + (n : ℝ) / (4 * t₁ ^ 2)) * (1 + ‖z‖ ^ 3) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs
  have hzi : |z i| ≤ ‖z‖ := abs_coord_le_norm z i
  have h1 : |z i / (2 * s ^ 2)| ≤ (1 / (2 * t₁ ^ 2)) * ‖z‖ := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have h := div_le_div₀ (norm_nonneg z) hzi (by positivity)
      (by nlinarith : 2 * t₁ ^ 2 ≤ 2 * s ^ 2)
    linarith [show ‖z‖ / (2 * t₁ ^ 2) = (1 / (2 * t₁ ^ 2)) * ‖z‖ by ring]
  have h2 : |-(z i) / (2 * s)| ≤ (1 / (2 * t₁)) * ‖z‖ := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s)]
    have h := div_le_div₀ (norm_nonneg z) hzi (by positivity) (by linarith : 2 * t₁ ≤ 2 * s)
    linarith [show ‖z‖ / (2 * t₁) = (1 / (2 * t₁)) * ‖z‖ by ring]
  have h3 : |‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)| ≤
      (1 / (4 * t₁ ^ 2)) * ‖z‖ ^ 2 + (n : ℝ) / (2 * t₁) := by
    have ha : |‖z‖ ^ 2 / (4 * s ^ 2)| ≤ (1 / (4 * t₁ ^ 2)) * ‖z‖ ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have h := div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity)
        (by nlinarith : 4 * t₁ ^ 2 ≤ 4 * s ^ 2)
      linarith [show ‖z‖ ^ 2 / (4 * t₁ ^ 2) = (1 / (4 * t₁ ^ 2)) * ‖z‖ ^ 2 by ring]
    have hb : |(n : ℝ) / (2 * s)| ≤ (n : ℝ) / (2 * t₁) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
    exact (abs_sub _ _).trans (add_le_add ha hb)
  have hmul : |-(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))| ≤
      (1 / (8 * t₁ ^ 3)) * ‖z‖ ^ 3 + ((n : ℝ) / (4 * t₁ ^ 2)) * ‖z‖ := by
    rw [abs_mul]
    have h := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    calc |-(z i) / (2 * s)| * |‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)|
        ≤ (1 / (2 * t₁) * ‖z‖) * (1 / (4 * t₁ ^ 2) * ‖z‖ ^ 2 + (n : ℝ) / (2 * t₁)) := h
      _ = 1 / (8 * t₁ ^ 3) * ‖z‖ ^ 3 + (n : ℝ) / (4 * t₁ ^ 2) * ‖z‖ := by ring
  have h13 : ‖z‖ ≤ 1 + ‖z‖ ^ 3 := by
    simpa [pow_one] using norm_pow_le_one_add_pow z (k := 1) (m := 3) (by decide)
  have h33 : ‖z‖ ^ 3 ≤ 1 + ‖z‖ ^ 3 := by linarith
  have hc1 : 0 ≤ 1 / (2 * t₁ ^ 2) := by positivity
  have hc2 : 0 ≤ 1 / (8 * t₁ ^ 3) := by positivity
  have hc3 : 0 ≤ (n : ℝ) / (4 * t₁ ^ 2) := by positivity
  calc |z i / (2 * s ^ 2) + -(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))|
      ≤ |z i / (2 * s ^ 2)| +
          |-(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))| := abs_add_le _ _
    _ ≤ (1 / (2 * t₁ ^ 2)) * ‖z‖ +
          ((1 / (8 * t₁ ^ 3)) * ‖z‖ ^ 3 + ((n : ℝ) / (4 * t₁ ^ 2)) * ‖z‖) := add_le_add h1 hmul
    _ ≤ (1 / (2 * t₁ ^ 2)) * (1 + ‖z‖ ^ 3) +
          ((1 / (8 * t₁ ^ 3)) * (1 + ‖z‖ ^ 3) + ((n : ℝ) / (4 * t₁ ^ 2)) * (1 + ‖z‖ ^ 3)) := by
          gcongr
    _ = (1 / (2 * t₁ ^ 2) + 1 / (8 * t₁ ^ 3) + (n : ℝ) / (4 * t₁ ^ 2)) * (1 + ‖z‖ ^ 3) := by ring

/-- Pointwise polynomial bound for the prefactor of `heatKernelDtt`. -/
theorem abs_poly_heatKernelDtt_le {n : ℕ} {t₁ s : ℝ} (ht₁ : 0 < t₁) (hs : t₁ ≤ s)
    (z : EuclideanSpace ℝ (Fin n)) :
    |-(‖z‖ ^ 2) / (2 * s ^ 3) + (n : ℝ) / (2 * s ^ 2) +
        (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2| ≤
      (1 / (2 * t₁ ^ 3) + (n : ℝ) / (2 * t₁ ^ 2) +
        1 / (8 * t₁ ^ 4) + (n : ℝ) ^ 2 / (2 * t₁ ^ 2)) * (1 + ‖z‖ ^ 4) := by
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs
  have hs3 : t₁ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ ht₁.le hs 3
  have hs4 : t₁ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ ht₁.le hs 4
  have h1 : |-(‖z‖ ^ 2) / (2 * s ^ 3)| ≤ (1 / (2 * t₁ ^ 3)) * ‖z‖ ^ 2 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 3)]
    have h := div_le_div_of_nonneg_left (sq_nonneg ‖z‖) (by positivity)
      (by linarith : 2 * t₁ ^ 3 ≤ 2 * s ^ 3)
    linarith [show ‖z‖ ^ 2 / (2 * t₁ ^ 3) = (1 / (2 * t₁ ^ 3)) * ‖z‖ ^ 2 by ring]
  have h2 : |(n : ℝ) / (2 * s ^ 2)| ≤ (n : ℝ) / (2 * t₁ ^ 2) := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by nlinarith)
  have h3 : |(‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2| ≤
      (1 / (8 * t₁ ^ 4)) * ‖z‖ ^ 4 + (n : ℝ) ^ 2 / (2 * t₁ ^ 2) := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hsq : (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2 ≤
        2 * (‖z‖ ^ 2 / (4 * s ^ 2)) ^ 2 + 2 * ((n : ℝ) / (2 * s)) ^ 2 := by
      nlinarith [sq_nonneg (‖z‖ ^ 2 / (4 * s ^ 2) + (n : ℝ) / (2 * s))]
    have ha : 2 * (‖z‖ ^ 2 / (4 * s ^ 2)) ^ 2 ≤ (1 / (8 * t₁ ^ 4)) * ‖z‖ ^ 4 := by
      have heq : 2 * (‖z‖ ^ 2 / (4 * s ^ 2)) ^ 2 = ‖z‖ ^ 4 / (8 * s ^ 4) := by ring
      rw [heq]
      have h := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) 4) (by positivity)
        (by linarith : 8 * t₁ ^ 4 ≤ 8 * s ^ 4)
      linarith [show ‖z‖ ^ 4 / (8 * t₁ ^ 4) = (1 / (8 * t₁ ^ 4)) * ‖z‖ ^ 4 by ring]
    have hb : 2 * ((n : ℝ) / (2 * s)) ^ 2 ≤ (n : ℝ) ^ 2 / (2 * t₁ ^ 2) := by
      have heq : 2 * ((n : ℝ) / (2 * s)) ^ 2 = (n : ℝ) ^ 2 / (2 * s ^ 2) := by ring
      rw [heq]
      exact div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) (by positivity) (by nlinarith)
    linarith
  have h24 : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 4 := norm_pow_le_one_add_pow z (k := 2) (m := 4) (by decide)
  have h04 : (1 : ℝ) ≤ 1 + ‖z‖ ^ 4 := by linarith [pow_nonneg (norm_nonneg z) 4]
  have h44 : ‖z‖ ^ 4 ≤ 1 + ‖z‖ ^ 4 := by linarith
  have hc1 : 0 ≤ 1 / (2 * t₁ ^ 3) := by positivity
  have hc2 : 0 ≤ (n : ℝ) / (2 * t₁ ^ 2) := by positivity
  have hc3 : 0 ≤ 1 / (8 * t₁ ^ 4) := by positivity
  have hc4 : 0 ≤ (n : ℝ) ^ 2 / (2 * t₁ ^ 2) := by positivity
  have htri1 := abs_add_le (-(‖z‖ ^ 2) / (2 * s ^ 3) + (n : ℝ) / (2 * s ^ 2))
    ((‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2)
  have htri2 := abs_add_le (-(‖z‖ ^ 2) / (2 * s ^ 3)) ((n : ℝ) / (2 * s ^ 2))
  calc |-(‖z‖ ^ 2) / (2 * s ^ 3) + (n : ℝ) / (2 * s ^ 2) +
          (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2|
      ≤ (1 / (2 * t₁ ^ 3)) * ‖z‖ ^ 2 + (n : ℝ) / (2 * t₁ ^ 2) * 1 +
          ((1 / (8 * t₁ ^ 4)) * ‖z‖ ^ 4 + (n : ℝ) ^ 2 / (2 * t₁ ^ 2) * 1) := by linarith
    _ ≤ (1 / (2 * t₁ ^ 3)) * (1 + ‖z‖ ^ 4) + (n : ℝ) / (2 * t₁ ^ 2) * (1 + ‖z‖ ^ 4) +
          ((1 / (8 * t₁ ^ 4)) * (1 + ‖z‖ ^ 4) + (n : ℝ) ^ 2 / (2 * t₁ ^ 2) * (1 + ‖z‖ ^ 4)) := by
          gcongr
    _ = _ := by ring

end HeatKernelDerivs

/-! ## 2. Heat Convolution and Linear-Growth Differentiation -/

section HeatConvDefs

/-- Heat convolution $(K_t * f)(x) = \int_{\mathbb{R}^n} K_t(x - y) f(y)\,dy$. -/
@[expose]
noncomputable def heatConv (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n t (x - y) * f y

/-- Spatial derivative $\partial_i (K_t * f)(x)$. -/
@[expose]
noncomputable def heatConvDx (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDx n i t (x - y) * f y

/-- Second spatial derivative $\partial_j \partial_i (K_t * f)(x)$. -/
@[expose]
noncomputable def heatConvDxx (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDxx n i j t (x - y) * f y

/-- Time derivative $\partial_t (K_t * f)(x)$. -/
@[expose]
noncomputable def heatConvDt (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDt n t (x - y) * f y

/-- Mixed derivative $\partial_t \partial_i (K_t * f)(x)$. -/
@[expose]
noncomputable def heatConvDxt (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDxt n i t (x - y) * f y

/-- Second time derivative $\partial_t^2 (K_t * f)(x)$. -/
@[expose]
noncomputable def heatConvDtt (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDtt n t (x - y) * f y

theorem heatConv_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConv n f x t = ∫ y : EuclideanSpace ℝ (Fin n), heatKernel n t (x - y) * f y := rfl

theorem heatConvDx_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDx n f i x t =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDx n i t (x - y) * f y := rfl

theorem heatConvDxx_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDxx n f i j x t =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDxx n i j t (x - y) * f y := rfl

theorem heatConvDt_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDt n f x t = ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDt n t (x - y) * f y := rfl

theorem heatConvDxt_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDxt n f i x t =
      ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDxt n i t (x - y) * f y := rfl

theorem heatConvDtt_def (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDtt n f x t = ∫ y : EuclideanSpace ℝ (Fin n), heatKernelDtt n t (x - y) * f y := rfl

@[simp] theorem heatConv_zero_fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConv n (fun _ ↦ 0) x t = 0 := by
  simp [heatConv]

@[simp] theorem heatConvDx_zero_fun (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDx n (fun _ ↦ 0) i x t = 0 := by
  simp [heatConvDx]

@[simp] theorem heatConvDxx_zero_fun (n : ℕ) (i j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDxx n (fun _ ↦ 0) i j x t = 0 := by
  simp [heatConvDxx]

@[simp] theorem heatConvDt_zero_fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDt n (fun _ ↦ 0) x t = 0 := by
  simp [heatConvDt]

@[simp] theorem heatConvDxt_zero_fun (n : ℕ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDxt n (fun _ ↦ 0) i x t = 0 := by
  simp [heatConvDxt]

@[simp] theorem heatConvDtt_zero_fun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConvDtt n (fun _ ↦ 0) x t = 0 := by
  simp [heatConvDtt]

/-- Continuous function of at most linear growth on $\mathbb{R}^n$. -/
@[expose]
def HasLinearGrowth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * (1 + ‖x‖)

/-- Continuous function with Gaussian decay on $\mathbb{R}^n$. -/
@[expose]
def HasGaussianDecay {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Continuous f ∧ ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ x, |f x| ≤ C * Real.exp (-b * ‖x‖ ^ 2)

/-- Every function with Gaussian decay has at most linear growth. -/
theorem HasGaussianDecay.hasLinearGrowth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) : HasLinearGrowth f := by
  rcases hf with ⟨hcont, C, b, hC, hb, hbd⟩
  refine ⟨hcont, C, hC, fun x ↦ ?_⟩
  have h1 := hbd x
  have hexp : Real.exp (-b * ‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
  have h2 : C * Real.exp (-b * ‖x‖ ^ 2) ≤ C := by nlinarith
  nlinarith [norm_nonneg x]

/-- Every globally Lipschitz function has at most linear growth. -/
theorem hasLinearGrowth_of_lipschitz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) : HasLinearGrowth f := by
  have hcont : Continuous f := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hy
    calc |f y - f x| ≤ L * ‖y - x‖ := hlip y x
      _ ≤ (L + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  refine ⟨hcont, |f 0| + L, by positivity, fun x ↦ ?_⟩
  have h0 := hlip x 0
  rw [sub_zero] at h0
  have htri : |f x| ≤ |f 0| + |f x - f 0| := by
    have : f x = f 0 + (f x - f 0) := by ring
    conv_lhs => rw [this]
    exact abs_add_le _ _
  nlinarith [abs_nonneg (f 0), norm_nonneg x]

/-- Integrability of `(1 + ‖x - y‖^m) * exp(-b ‖x - y‖^2) * |f y|` for linear-growth `f`. -/
theorem integrable_poly_exp_linear {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) (m : ℕ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖x - y‖ ^ m) * Real.exp (-b * ‖x - y‖ ^ 2) * |f y|) := by
  rcases hf with ⟨hcont, C, hC, hbd⟩
  have hf_sub : ∀ y, |f y| ≤ C * (1 + ‖x‖ + ‖x - y‖) := fun y ↦ by
    have h1 := hbd y
    have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
      have hy : y = x - (x - y) := by abel
      calc ‖y‖ = ‖x - (x - y)‖ := congrArg norm hy
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
    nlinarith
  have h0 := integrable_exp_neg_mul_norm_sq (n := n) hb
  have h1 := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) 1 hb
  have hm := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) m hb
  have hm1 := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) (m + 1) hb
  have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      C * (1 + ‖x‖) * Real.exp (-b * ‖z‖ ^ 2) +
      C * (‖z‖ ^ 1 * Real.exp (-b * ‖z‖ ^ 2)) +
      C * (1 + ‖x‖) * (‖z‖ ^ m * Real.exp (-b * ‖z‖ ^ 2)) +
      C * (‖z‖ ^ (m + 1) * Real.exp (-b * ‖z‖ ^ 2))) :=
    (((h0.const_mul _).add (h1.const_mul _)).add (hm.const_mul _)).add (hm1.const_mul _)
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      C * (1 + ‖x‖) * Real.exp (-b * ‖x - y‖ ^ 2) +
      C * (‖x - y‖ ^ 1 * Real.exp (-b * ‖x - y‖ ^ 2)) +
      C * (1 + ‖x‖) * (‖x - y‖ ^ m * Real.exp (-b * ‖x - y‖ ^ 2)) +
      C * (‖x - y‖ ^ (m + 1) * Real.exp (-b * ‖x - y‖ ^ 2))) :=
    hdom_z.comp_sub_left x
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfy := hf_sub y
  have hpos : 0 ≤ (1 + ‖x - y‖ ^ m) * Real.exp (-b * ‖x - y‖ ^ 2) := by positivity
  calc (1 + ‖x - y‖ ^ m) * Real.exp (-b * ‖x - y‖ ^ 2) * |f y|
      ≤ (1 + ‖x - y‖ ^ m) * Real.exp (-b * ‖x - y‖ ^ 2) * (C * (1 + ‖x‖ + ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left hfy hpos
    _ = _ := by rw [pow_succ, pow_one]; ring

/-- Quadratic shift inequality for Gaussian domination on `B(x₀, r) × [t₁, t₂]`. -/
theorem exp_neg_div_le_shift {n : ℕ} {x x₀ y : EuclideanSpace ℝ (Fin n)} {r t t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (h1 : t₁ ≤ t) (h2 : t ≤ t₂) (hx : ‖x - x₀‖ ≤ r) :
    Real.exp (-(‖x - y‖ ^ 2) / (4 * t)) ≤
      Real.exp (r ^ 2 / (4 * t₁)) * Real.exp (-(1 / (8 * t₂)) * ‖x₀ - y‖ ^ 2) := by
  have ht : 0 < t := lt_of_lt_of_le ht₁ h1
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht h2
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri : ‖x₀ - y‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    have heq : x₀ - y = (x - y) - (x - x₀) := by abel
    calc ‖x₀ - y‖ = ‖(x - y) - (x - x₀)‖ := congrArg norm heq
      _ ≤ ‖x - y‖ + ‖x - x₀‖ := norm_sub_le _ _
  have hsq : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * r ^ 2 := by
    have htri2 : ‖x₀ - y‖ ≤ ‖x - y‖ + r := by linarith
    have h0 : 0 ≤ r := le_trans (norm_nonneg _) hx
    nlinarith [sq_nonneg (‖x - y‖ - r), norm_nonneg (x₀ - y)]
  have hhalf : ‖x₀ - y‖ ^ 2 / 2 - r ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith
  have hstep1 : -(‖x - y‖ ^ 2) / (4 * t) ≤ r ^ 2 / (4 * t) - ‖x₀ - y‖ ^ 2 / (8 * t) := by
    have h4t : 0 < 4 * t := by positivity
    rw [show r ^ 2 / (4 * t) - ‖x₀ - y‖ ^ 2 / (8 * t) =
      (r ^ 2 - ‖x₀ - y‖ ^ 2 / 2) / (4 * t) by ring]
    exact div_le_div_of_nonneg_right (by linarith) h4t.le
  have hstep2 : r ^ 2 / (4 * t) ≤ r ^ 2 / (4 * t₁) :=
    div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
  have hstep3 : ‖x₀ - y‖ ^ 2 / (8 * t₂) ≤ ‖x₀ - y‖ ^ 2 / (8 * t) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hrew : -(1 / (8 * t₂)) * ‖x₀ - y‖ ^ 2 = -(‖x₀ - y‖ ^ 2 / (8 * t₂)) := by ring
  linarith

/-- Translation form of `heatConv`: $(K_t * f)(x) = \int K_t(z) f(x - z)\,dz$. -/
theorem heatConv_eq_sub {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatConv n f x t = ∫ z : EuclideanSpace ℝ (Fin n), heatKernel n t z * f (x - z) := by
  unfold heatConv
  have h := integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t z * f (x - z)) volume x
  simpa only [sub_sub_cancel] using h

/-- Pointwise polynomial bound for `‖x - y‖ ^ k` when `‖x - x₀‖ ≤ 1`. -/
theorem norm_sub_pow_le_of_dist_le_one {n : ℕ} {x x₀ y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x - x₀‖ ≤ 1) (k : ℕ) :
    ‖x - y‖ ^ k ≤ 2 ^ k * (1 + ‖x₀ - y‖ ^ k) := by
  have htri : ‖x - y‖ ≤ 1 + ‖x₀ - y‖ := by
    have heq : x - y = (x - x₀) + (x₀ - y) := by abel
    rw [heq]; linarith [norm_add_le (x - x₀) (x₀ - y)]
  have hmax : 1 + ‖x₀ - y‖ ≤ 2 * max 1 ‖x₀ - y‖ := by
    linarith [le_max_left (1 : ℝ) ‖x₀ - y‖, le_max_right (1 : ℝ) ‖x₀ - y‖]
  calc ‖x - y‖ ^ k ≤ (2 * max 1 ‖x₀ - y‖) ^ k :=
        pow_le_pow_left₀ (norm_nonneg _) (htri.trans hmax) k
    _ = 2 ^ k * (max 1 ‖x₀ - y‖) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (1 + ‖x₀ - y‖ ^ k) := by
        gcongr
        rcases le_total 1 ‖x₀ - y‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg (x₀ - y)) k]

/-- Generic integrability of `P(x - y) * K_t(x - y) * f(y)` when `|P(z)| ≤ A (1 + ‖z‖^m)`. -/
theorem integrable_heatPoly_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) {P : EuclideanSpace ℝ (Fin n) → ℝ} {A : ℝ} {m : ℕ}
    (hP_cont : Continuous P) (hP_bd : ∀ z, |P z| ≤ A * (1 + ‖z‖ ^ m))
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ P (x - y) * heatKernel n t (x - y) * f y) := by
  have hcont : Continuous f := hf.1
  have hA : 0 ≤ A := by
    have h0 := hP_bd 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ m := by positivity
    nlinarith [abs_nonneg (P 0)]
  set C : ℝ := A * (√(4 * Real.pi * t))⁻¹ ^ n
  have hdom := (integrable_poly_exp_linear hf x m (b := 1 / (4 * t)) (by positivity)).const_mul C
  have haesm : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ P (x - y) * heatKernel n t (x - y) * f y) volume := by
    simp only [heatKernel_def]; fun_prop
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos ht _)]
  simp only [heatKernel_def]
  have harg : -(‖x - y‖ ^ 2) / (4 * t) = -(1 / (4 * t)) * ‖x - y‖ ^ 2 := by ring
  rw [harg]
  have h1 := hP_bd (x - y)
  dsimp only [C]
  calc |P (x - y)| *
          ((√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(1 / (4 * t)) * ‖x - y‖ ^ 2)) * |f y|
      ≤ (A * (1 + ‖x - y‖ ^ m)) *
        ((√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(1 / (4 * t)) * ‖x - y‖ ^ 2)) * |f y| := by
        gcongr
    _ = A * (√(4 * Real.pi * t))⁻¹ ^ n *
        ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (4 * t)) * ‖x - y‖ ^ 2) * |f y|) := by ring

theorem integrable_heatKernel_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n t (x - y) * f y) := by
  simpa using integrable_heatPoly_mul hf (P := fun _ ↦ (1 : ℝ)) (A := 1) (m := 0)
    continuous_const (fun _ ↦ by norm_num) x ht

theorem integrable_heatKernelDx_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernelDx n i t (x - y) * f y) :=
  integrable_heatPoly_mul hf (P := fun z ↦ -(z i) / (2 * t)) (A := 1 / (2 * t)) (m := 1)
    (by fun_prop) (fun z ↦ abs_poly_heatKernelDx_le i ht le_rfl z) x ht

theorem integrable_heatKernelDxx_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernelDxx n i j t (x - y) * f y) :=
  integrable_heatPoly_mul hf
    (P := fun z ↦ z i * z j / (4 * t ^ 2) - (if i = j then 1 / (2 * t) else 0))
    (A := 1 / (4 * t ^ 2) + 1 / (2 * t)) (m := 2) (by fun_prop)
    (fun z ↦ abs_poly_heatKernelDxx_le i j ht le_rfl z) x ht

theorem integrable_heatKernelDt_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernelDt n t (x - y) * f y) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernelDt n t (x - y) * f y) =
      fun y ↦ ∑ i : Fin n, heatKernelDxx n i i t (x - y) * f y := by
    ext y; rw [← sum_heatKernelDxx_diag_eq_heatKernelDt, Finset.sum_mul]
  rw [hfun]
  exact integrable_finsetSum _ fun i _ ↦ integrable_heatKernelDxx_mul hf i i x ht

/-- The heat convolution satisfies the heat equation
$\sum_i \partial_i^2 (K_t * f) = \partial_t (K_t * f)$. -/
theorem sum_heatConvDxx_diag_eq_heatConvDt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    ∑ i : Fin n, heatConvDxx n f i i x t = heatConvDt n f x t := by
  unfold heatConvDxx heatConvDt
  rw [← integral_finsetSum _ fun i _ ↦ integrable_heatKernelDxx_mul hf i i x ht]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul, sum_heatKernelDxx_diag_eq_heatKernelDt]

/-- Generic coordinate differentiation lemma for polynomial-heat convolutions. -/
theorem hasDerivAt_heatPoly_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t)
    {K K' : EuclideanSpace ℝ (Fin n) → ℝ} {A : ℝ} {m : ℕ}
    (hK_cont : Continuous K) (hK'_cont : Continuous K')
    (hK_int : Integrable (fun y ↦ K (x - y) * f y))
    (hK'_bd : ∀ z, |K' z| ≤ A * (1 + ‖z‖ ^ m) * Real.exp (-(‖z‖ ^ 2) / (4 * t)))
    (hK_deriv : ∀ z,
      HasDerivAt (fun h : ℝ ↦ K (z + h • EuclideanSpace.single i (1 : ℝ))) (K' z) 0) :
    HasDerivAt (fun h : ℝ ↦ ∫ y, K (x + h • EuclideanSpace.single i (1 : ℝ) - y) * f y)
      (∫ y, K' (x - y) * f y) 0 := by
  have hcont : Continuous f := hf.1
  have hA : 0 ≤ A := by
    have h0 := hK'_bd 0
    have hpos : (0 : ℝ) < (1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ m) *
        Real.exp (-(‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) / (4 * t)) := by positivity
    nlinarith [abs_nonneg (K' 0)]
  set C : ℝ := A * (2 ^ m + 1) * Real.exp (1 / (4 * t))
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      C * ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (8 * t)) * ‖x - y‖ ^ 2) * |f y|)) :=
    (integrable_poly_exp_linear hf x m (b := 1 / (8 * t)) (by positivity)).const_mul C
  suffices hres : HasDerivAt
      (fun h : ℝ ↦ ∫ y, K (x + h • EuclideanSpace.single i (1 : ℝ) - y) * f y)
      (∫ y, K' (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) - y) * f y) 0 by
    simpa [zero_smul, add_zero] using hres
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun h y ↦ K (x + h • EuclideanSpace.single i (1 : ℝ) - y) * f y)
    (F' := fun h y ↦ K' (x + h • EuclideanSpace.single i (1 : ℝ) - y) * f y)
    (x₀ := (0 : ℝ)) (s := Ioo (-1 : ℝ) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun h ↦ by fun_prop)
    (by simpa [zero_smul, add_zero] using hK_int)
    (by fun_prop)
    (Filter.Eventually.of_forall fun y h hh ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun y h _ ↦ ?_)).2
  · rw [Real.norm_eq_abs, abs_mul]
    have hdist : ‖(x + h • EuclideanSpace.single i (1 : ℝ)) - x‖ ≤ 1 := by
      have : (x + h • EuclideanSpace.single i (1 : ℝ)) - x =
          h • EuclideanSpace.single i (1 : ℝ) := by abel
      rw [this, norm_smul, Real.norm_eq_abs, norm_single_one, mul_one]
      exact abs_le.mpr ⟨hh.1.le, hh.2.le⟩
    have h1 := hK'_bd (x + h • EuclideanSpace.single i (1 : ℝ) - y)
    have hpow : 1 + ‖x + h • EuclideanSpace.single i (1 : ℝ) - y‖ ^ m ≤
        (2 ^ m + 1) * (1 + ‖x - y‖ ^ m) := by
      have h2 := norm_sub_pow_le_of_dist_le_one (y := y) hdist m
      nlinarith [pow_nonneg (norm_nonneg (x - y)) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    have hexp := exp_neg_div_le_shift (x := x + h • EuclideanSpace.single i (1 : ℝ))
      (x₀ := x) (y := y) (r := 1) ht le_rfl le_rfl hdist
    rw [one_pow] at hexp
    dsimp only [C]
    calc |K' (x + h • EuclideanSpace.single i (1 : ℝ) - y)| * |f y|
        ≤ (A * (1 + ‖x + h • EuclideanSpace.single i (1 : ℝ) - y‖ ^ m) *
            Real.exp (-(‖x + h • EuclideanSpace.single i (1 : ℝ) - y‖ ^ 2) / (4 * t))) * |f y| := by
            gcongr
      _ ≤ (A * ((2 ^ m + 1) * (1 + ‖x - y‖ ^ m)) *
            (Real.exp (1 / (4 * t)) * Real.exp (-(1 / (8 * t)) * ‖x - y‖ ^ 2))) * |f y| := by
            gcongr
      _ = _ := by ring
  · have hshift : ∀ s : ℝ, x + s • EuclideanSpace.single i (1 : ℝ) - y =
        (x + h • EuclideanSpace.single i (1 : ℝ) - y) +
          (s - h) • EuclideanSpace.single i (1 : ℝ) := fun s ↦ by
      rw [sub_smul]; abel
    have h0 : HasDerivAt
        (fun u : ℝ ↦ K ((x + h • EuclideanSpace.single i (1 : ℝ) - y) +
          u • EuclideanSpace.single i (1 : ℝ)))
        (K' (x + h • EuclideanSpace.single i (1 : ℝ) - y)) ((fun s : ℝ ↦ s - h) h) := by
      simpa [sub_self] using hK_deriv (x + h • EuclideanSpace.single i (1 : ℝ) - y)
    have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - h) h h0 ((hasDerivAt_id' h).sub_const h)
    have h0' : HasDerivAt
        (fun s : ℝ ↦ K (x + s • EuclideanSpace.single i (1 : ℝ) - y))
        (K' (x + h • EuclideanSpace.single i (1 : ℝ) - y)) h := by
      simpa only [Function.comp_def, mul_one] using hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only [Function.comp_def]; rw [hshift s])
    exact h0'.mul_const (f y)

/-- Generic time differentiation lemma for polynomial-heat convolutions. -/
theorem hasDerivAt_heatPoly_time {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t)
    {K K' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {A : ℝ} {m : ℕ}
    (hK_cont : ∀ s, 0 < s → Continuous (K s))
    (hK'_cont : Continuous (K' t))
    (hK_int : Integrable (fun y ↦ K t (x - y) * f y))
    (hK'_bd : ∀ s ∈ Ioo (t / 2) (3 * t / 2), ∀ z,
      |K' s z| ≤ A * (1 + ‖z‖ ^ m) * Real.exp (-(‖z‖ ^ 2) / (6 * t)))
    (hK_deriv : ∀ s ∈ Ioo (t / 2) (3 * t / 2), ∀ z, HasDerivAt (fun τ ↦ K τ z) (K' s z) s) :
    HasDerivAt (fun s : ℝ ↦ ∫ y, K s (x - y) * f y) (∫ y, K' t (x - y) * f y) t := by
  have hcont : Continuous f := hf.1
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      A * ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (6 * t)) * ‖x - y‖ ^ 2) * |f y|)) :=
    (integrable_poly_exp_linear hf x m (b := 1 / (6 * t)) (by positivity)).const_mul A
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y ↦ K s (x - y) * f y)
    (F' := fun s y ↦ K' s (x - y) * f y)
    (x₀ := t) (s := Ioo (t / 2) (3 * t / 2))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hKc := hK_cont s hs
      exact ((hKc.comp (continuous_const.sub continuous_id)).mul hcont).aestronglyMeasurable)
    hK_int
    (((hK'_cont.comp (continuous_const.sub continuous_id)).mul hcont).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y s hs ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun y s hs ↦ (hK_deriv s hs (x - y)).mul_const (f y))).2
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hK'_bd s hs (x - y)
  have harg : -(‖x - y‖ ^ 2) / (6 * t) = -(1 / (6 * t)) * ‖x - y‖ ^ 2 := by ring
  rw [harg] at h1
  calc |K' s (x - y)| * |f y|
      ≤ (A * (1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (6 * t)) * ‖x - y‖ ^ 2)) * |f y| := by gcongr
    _ = _ := by ring

theorem hasDerivAt_heatConv_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun h : ℝ ↦ heatConv n f (x + h • EuclideanSpace.single i (1 : ℝ)) t)
      (heatConvDx n f i x t) 0 := by
  refine hasDerivAt_heatPoly_coord hf i x ht
    (K := heatKernel n t) (K' := heatKernelDx n i t)
    (A := 1 / (2 * t) * (√(4 * Real.pi * t))⁻¹ ^ n) (m := 1)
    (by change Continuous (fun z ↦ heatKernel n t z); simp only [heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDx_def, heatKernel_def]; fun_prop)
    (integrable_heatKernel_mul hf x ht)
    (fun z ↦ ?_) (fun z ↦ hasDerivAt_heatKernel_coord ht z i)
  unfold heatKernelDx
  rw [abs_mul, abs_of_pos (heatKernel_pos ht z)]
  have hp := abs_poly_heatKernelDx_le i ht le_rfl z
  have hk := heatKernel_le_of_Icc ht ⟨le_rfl, le_rfl⟩ z
  calc |-(z i) / (2 * t)| * heatKernel n t z
      ≤ ((1 / (2 * t)) * (1 + ‖z‖ ^ 1)) *
        ((√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg ht z) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_heatConv_time {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ heatConv n f x s) (heatConvDt n f x t) t := by
  have ht1 : 0 < t / 2 := by positivity
  refine hasDerivAt_heatPoly_time hf x ht
    (K := heatKernel n) (K' := heatKernelDt n)
    (A := (1 / (4 * (t / 2) ^ 2) + (n : ℝ) / (2 * (t / 2))) *
      (√(4 * Real.pi * (t / 2)))⁻¹ ^ n) (m := 2)
    (fun s _ ↦ by
      change Continuous (fun z ↦ heatKernel n s z)
      simp only [heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDt_def, heatKernel_def]; fun_prop)
    (integrable_heatKernel_mul hf x ht)
    (fun s hs z ↦ ?_) (fun s hs z ↦ hasDerivAt_heatKernel_time (lt_trans ht1 hs.1) z)
  have hs_pos : 0 < s := lt_trans ht1 hs.1
  unfold heatKernelDt
  rw [abs_mul, abs_of_pos (heatKernel_pos hs_pos z)]
  have hp := abs_poly_heatKernelDt_le (n := n) ht1 hs.1.le z
  have hk := heatKernel_le_of_Icc (t₂ := 3 * t / 2) ht1 ⟨hs.1.le, hs.2.le⟩ z
  have h46 : 4 * (3 * t / 2) = 6 * t := by ring
  rw [h46] at hk
  calc |‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)| * heatKernel n s z
      ≤ ((1 / (4 * (t / 2) ^ 2) + (n : ℝ) / (2 * (t / 2))) * (1 + ‖z‖ ^ 2)) *
        ((√(4 * Real.pi * (t / 2)))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (6 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg hs_pos z) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_heatConvDx_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun h : ℝ ↦ heatConvDx n f i (x + h • EuclideanSpace.single j (1 : ℝ)) t)
      (heatConvDxx n f i j x t) 0 := by
  refine hasDerivAt_heatPoly_coord hf j x ht
    (K := heatKernelDx n i t) (K' := heatKernelDxx n i j t)
    (A := (1 / (4 * t ^ 2) + 1 / (2 * t)) * (√(4 * Real.pi * t))⁻¹ ^ n) (m := 2)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDx_def, heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDxx_def, heatKernel_def]; fun_prop)
    (integrable_heatKernelDx_mul hf i x ht)
    (fun z ↦ ?_) (fun z ↦ hasDerivAt_heatKernelDx_coord ht z i j)
  unfold heatKernelDxx
  rw [abs_mul, abs_of_pos (heatKernel_pos ht z)]
  have hp := abs_poly_heatKernelDxx_le i j ht le_rfl z
  have hk := heatKernel_le_of_Icc ht ⟨le_rfl, le_rfl⟩ z
  calc |z i * z j / (4 * t ^ 2) - if i = j then 1 / (2 * t) else 0| * heatKernel n t z
      ≤ ((1 / (4 * t ^ 2) + 1 / (2 * t)) * (1 + ‖z‖ ^ 2)) *
        ((√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg ht z) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_heatConvDx_time {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ heatConvDx n f i x s) (heatConvDxt n f i x t) t := by
  have ht1 : 0 < t / 2 := by positivity
  refine hasDerivAt_heatPoly_time hf x ht
    (K := heatKernelDx n i) (K' := heatKernelDxt n i)
    (A := (1 / (2 * (t / 2) ^ 2) + 1 / (8 * (t / 2) ^ 3) + (n : ℝ) / (4 * (t / 2) ^ 2)) *
      (√(4 * Real.pi * (t / 2)))⁻¹ ^ n) (m := 3)
    (fun s _ ↦ by
      change Continuous (fun z ↦ _)
      simp only [heatKernelDx_def, heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDxt_def, heatKernel_def]; fun_prop)
    (integrable_heatKernelDx_mul hf i x ht)
    (fun s hs z ↦ ?_) (fun s hs z ↦ hasDerivAt_heatKernelDx_time (lt_trans ht1 hs.1) z i)
  have hs_pos : 0 < s := lt_trans ht1 hs.1
  unfold heatKernelDxt
  rw [abs_mul, abs_of_pos (heatKernel_pos hs_pos z)]
  have hp := abs_poly_heatKernelDxt_le i ht1 hs.1.le z
  have hk := heatKernel_le_of_Icc (t₂ := 3 * t / 2) ht1 ⟨hs.1.le, hs.2.le⟩ z
  have h46 : 4 * (3 * t / 2) = 6 * t := by ring
  rw [h46] at hk
  calc |z i / (2 * s ^ 2) + -(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))| *
          heatKernel n s z
      ≤ ((1 / (2 * (t / 2) ^ 2) + 1 / (8 * (t / 2) ^ 3) + (n : ℝ) / (4 * (t / 2) ^ 2)) *
          (1 + ‖z‖ ^ 3)) *
        ((√(4 * Real.pi * (t / 2)))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (6 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg hs_pos z) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_heatConvDt_coord {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun h : ℝ ↦ heatConvDt n f (x + h • EuclideanSpace.single i (1 : ℝ)) t)
      (heatConvDxt n f i x t) 0 := by
  refine hasDerivAt_heatPoly_coord hf i x ht
    (K := heatKernelDt n t) (K' := heatKernelDxt n i t)
    (A := (1 / (2 * t ^ 2) + 1 / (8 * t ^ 3) + (n : ℝ) / (4 * t ^ 2)) *
      (√(4 * Real.pi * t))⁻¹ ^ n) (m := 3)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDt_def, heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDxt_def, heatKernel_def]; fun_prop)
    (integrable_heatKernelDt_mul hf x ht)
    (fun z ↦ ?_) (fun z ↦ hasDerivAt_heatKernelDt_coord ht z i)
  unfold heatKernelDxt
  rw [abs_mul, abs_of_pos (heatKernel_pos ht z)]
  have hp := abs_poly_heatKernelDxt_le i ht le_rfl z
  have hk := heatKernel_le_of_Icc ht ⟨le_rfl, le_rfl⟩ z
  calc |z i / (2 * t ^ 2) + -(z i) / (2 * t) * (‖z‖ ^ 2 / (4 * t ^ 2) - (n : ℝ) / (2 * t))| *
          heatKernel n t z
      ≤ ((1 / (2 * t ^ 2) + 1 / (8 * t ^ 3) + (n : ℝ) / (4 * t ^ 2)) * (1 + ‖z‖ ^ 3)) *
        ((√(4 * Real.pi * t))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (4 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg ht z) (by positivity)
    _ = _ := by ring

theorem hasDerivAt_heatConvDt_time {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ heatConvDt n f x s) (heatConvDtt n f x t) t := by
  have ht1 : 0 < t / 2 := by positivity
  refine hasDerivAt_heatPoly_time hf x ht
    (K := heatKernelDt n) (K' := heatKernelDtt n)
    (A := (1 / (2 * (t / 2) ^ 3) + (n : ℝ) / (2 * (t / 2) ^ 2) +
        1 / (8 * (t / 2) ^ 4) + (n : ℝ) ^ 2 / (2 * (t / 2) ^ 2)) *
      (√(4 * Real.pi * (t / 2)))⁻¹ ^ n) (m := 4)
    (fun s _ ↦ by
      change Continuous (fun z ↦ _)
      simp only [heatKernelDt_def, heatKernel_def]; fun_prop)
    (by change Continuous (fun z ↦ _); simp only [heatKernelDtt_def, heatKernel_def]; fun_prop)
    (integrable_heatKernelDt_mul hf x ht)
    (fun s hs z ↦ ?_) (fun s hs z ↦ hasDerivAt_heatKernelDt_time (lt_trans ht1 hs.1) z)
  have hs_pos : 0 < s := lt_trans ht1 hs.1
  unfold heatKernelDtt
  rw [abs_mul, abs_of_pos (heatKernel_pos hs_pos z)]
  have hp := abs_poly_heatKernelDtt_le (n := n) ht1 hs.1.le z
  have hk := heatKernel_le_of_Icc (t₂ := 3 * t / 2) ht1 ⟨hs.1.le, hs.2.le⟩ z
  have h46 : 4 * (3 * t / 2) = 6 * t := by ring
  rw [h46] at hk
  calc |-(‖z‖ ^ 2) / (2 * s ^ 3) + (n : ℝ) / (2 * s ^ 2) +
          (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2| * heatKernel n s z
      ≤ ((1 / (2 * (t / 2) ^ 3) + (n : ℝ) / (2 * (t / 2) ^ 2) +
          1 / (8 * (t / 2) ^ 4) + (n : ℝ) ^ 2 / (2 * (t / 2) ^ 2)) * (1 + ‖z‖ ^ 4)) *
        ((√(4 * Real.pi * (t / 2)))⁻¹ ^ n * Real.exp (-(‖z‖ ^ 2) / (6 * t))) :=
        mul_le_mul hp hk (heatKernel_nonneg hs_pos z) (by positivity)
    _ = _ := by ring

end HeatConvDefs

/-! ## 3. Joint Continuity and Uniform Gaussian Decay -/

section ContinuityAndDecay

/-- Generic joint continuity in `(x, t)` for polynomial-heat convolutions. -/
theorem continuousAt_heatPolyConv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {A : ℝ} {m : ℕ}
    (hP_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ P q.1 q.2) (Ioi 0 ×ˢ univ))
    (hP_bd : ∀ s ∈ Icc (t₀ / 2) (3 * t₀ / 2), ∀ z, |P s z| ≤ A * (1 + ‖z‖ ^ m)) :
    ContinuousAt
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∫ y, P p.2 (p.1 - y) * heatKernel n p.2 (p.1 - y) * f y)
      (x₀, t₀) := by
  have hcont : Continuous f := hf.1
  set t₁ : ℝ := t₀ / 2
  set t₂ : ℝ := 3 * t₀ / 2
  have ht₁ : 0 < t₁ := by positivity
  have ht₂ : 0 < t₂ := by positivity
  have hA : 0 ≤ A := by
    have h0 := hP_bd t₀ ⟨by dsimp only [t₁]; linarith, by dsimp only [t₂]; linarith⟩ 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ m := by positivity
    nlinarith [abs_nonneg (P t₀ 0)]
  set C : ℝ := A * (2 ^ m + 1) * (√(4 * Real.pi * t₁))⁻¹ ^ n * Real.exp (1 / (4 * t₁))
  have hbound_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      C * ((1 + ‖x₀ - y‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖x₀ - y‖ ^ 2) * |f y|)) :=
    (integrable_poly_exp_linear hf x₀ m (b := 1 / (8 * t₂)) (by positivity)).const_mul C
  have hnhds : Metric.ball x₀ 1 ×ˢ Ioo t₁ t₂ ∈ 𝓝 (x₀, t₀) :=
    prod_mem_nhds (Metric.ball_mem_nhds x₀ zero_lt_one)
      (Ioo_mem_nhds (by dsimp [t₁]; linarith) (by dsimp [t₂]; linarith))
  refine continuousAt_of_dominated (bound := fun y ↦
      C * ((1 + ‖x₀ - y‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖x₀ - y‖ ^ 2) * |f y|))
    ?_ ?_ hbound_int ?_
  · filter_upwards [hnhds] with p hp
    have hp2 : 0 < p.2 := lt_trans ht₁ hp.2.1
    have hPc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ P p.2 (p.1 - y)) := by
      have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (p.2, p.1 - y)) :=
        continuous_const.prodMk (continuous_const.sub continuous_id)
      exact hP_cont.comp_continuous h1 fun y ↦ ⟨hp2, mem_univ _⟩
    have hKc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ heatKernel n p.2 (p.1 - y)) := by
      simp only [heatKernel_def]; fun_prop
    exact ((hPc.mul hKc).mul hcont).aestronglyMeasurable
  · filter_upwards [hnhds] with p hp
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hp2 : 0 < p.2 := lt_trans ht₁ hp.2.1
    have hpx : ‖p.1 - x₀‖ ≤ 1 := by
      have h := hp.1
      rw [Metric.mem_ball, dist_eq_norm] at h; exact h.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hp2 _)]
    simp only [heatKernel_def]
    have hP1 := hP_bd p.2 ⟨hp.2.1.le, hp.2.2.le⟩ (p.1 - y)
    have hpow1 : 1 + ‖p.1 - y‖ ^ m ≤ (2 ^ m + 1) * (1 + ‖x₀ - y‖ ^ m) := by
      have h2 := norm_sub_pow_le_of_dist_le_one (y := y) hpx m
      nlinarith [pow_nonneg (norm_nonneg (x₀ - y)) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
    have hpow2 : (√(4 * Real.pi * p.2))⁻¹ ^ n ≤ (√(4 * Real.pi * t₁))⁻¹ ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hp.2.1]))
    have hexp := exp_neg_div_le_shift (x := p.1) (x₀ := x₀) (y := y) (r := 1)
      ht₁ hp.2.1.le hp.2.2.le hpx
    rw [one_pow] at hexp
    dsimp only [C]
    calc |P p.2 (p.1 - y)| *
          ((√(4 * Real.pi * p.2))⁻¹ ^ n * Real.exp (-(‖p.1 - y‖ ^ 2) / (4 * p.2))) * |f y|
        ≤ (A * ((2 ^ m + 1) * (1 + ‖x₀ - y‖ ^ m))) *
          ((√(4 * Real.pi * t₁))⁻¹ ^ n *
            (Real.exp (1 / (4 * t₁)) * Real.exp (-(1 / (8 * t₂)) * ‖x₀ - y‖ ^ 2))) * |f y| := by
          gcongr
          exact hP1.trans (mul_le_mul_of_nonneg_left hpow1 hA)
      _ = _ := by ring
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    have h1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ P p.2 (p.1 - y)) (x₀, t₀) := by
      have hmap : Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.2, p.1 - y)) :=
        continuous_snd.prodMk (continuous_fst.sub continuous_const)
      have hmem : Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))) ∈ 𝓝 (t₀, x₀ - y) :=
        (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩
      exact ContinuousAt.comp
        (g := fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ P q.1 q.2)
        (f := fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (p.2, p.1 - y))
        (hP_cont.continuousAt hmem) hmap.continuousAt
    have h2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        heatKernel n p.2 (p.1 - y)) (x₀, t₀) := by
      simp only [heatKernel_def]
      have h4ne : (4 * t₀ : ℝ) ≠ 0 := by positivity
      have hsq : √(4 * Real.pi * t₀) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hc1 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          (√(4 * Real.pi * p.2))⁻¹ ^ n) (x₀, t₀) := by
        have hbase : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
            √(4 * Real.pi * p.2)) (x₀, t₀) := by fun_prop
        exact (hbase.inv₀ hsq).pow n
      have hc2 : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
          Real.exp (-(‖p.1 - y‖ ^ 2) / (4 * p.2))) (x₀, t₀) := by
        have hnum : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ -(‖p.1 - y‖ ^ 2))
            (x₀, t₀) := by fun_prop
        have hden : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ 4 * p.2) (x₀, t₀) := by
          fun_prop
        exact Real.continuous_exp.continuousAt.comp (hnum.div hden h4ne)
      exact hc1.mul hc2
    exact (h1.mul h2).mul continuousAt_const

theorem continuousAt_heatConv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConv n f p.1 p.2) (x₀, t₀) := by
  simpa [heatConv] using continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun _ _ ↦ (1 : ℝ)) (A := 1) (m := 0) continuousOn_const (fun _ _ _ ↦ by norm_num)

theorem continuousAt_heatConvDx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConvDx n f i p.1 p.2) (x₀, t₀) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  refine continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun s z ↦ -(z i) / (2 * s)) (A := 1 / (2 * (t₀ / 2))) (m := 1)
    ?_ (fun s hs z ↦ abs_poly_heatKernelDx_le i ht1 hs.1 z)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ ?_
  exact (mul_pos two_pos hq.1).ne'

theorem continuousAt_heatConvDxx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i j : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConvDxx n f i j p.1 p.2) (x₀, t₀) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  refine continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun s z ↦ z i * z j / (4 * s ^ 2) - if i = j then 1 / (2 * s) else 0)
    (A := 1 / (4 * (t₀ / 2) ^ 2) + 1 / (2 * (t₀ / 2))) (m := 2)
    ?_ (fun s hs z ↦ abs_poly_heatKernelDxx_le i j ht1 hs.1 z)
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i * q.2 j / (4 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h2 : ContinuousOn
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ if i = j then (1 : ℝ) / (2 * q.1) else 0)
      (Ioi 0 ×ˢ univ) := by
    split_ifs
    · exact ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ (mul_pos two_pos hq.1).ne'
    · exact continuousOn_const
  exact h1.sub h2

theorem continuousAt_heatConvDt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConvDt n f p.1 p.2) (x₀, t₀) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  refine continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun s z ↦ ‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))
    (A := 1 / (4 * (t₀ / 2) ^ 2) + (n : ℝ) / (2 * (t₀ / 2))) (m := 2)
    ?_ (fun s hs z ↦ abs_poly_heatKernelDt_le (n := n) ht1 hs.1 z)
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖q.2‖ ^ 2 / (4 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) / (2 * q.1))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ (mul_pos two_pos hq.1).ne'
  exact h1.sub h2

theorem continuousAt_heatConvDxt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (i : Fin n) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConvDxt n f i p.1 p.2) (x₀, t₀) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  refine continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun s z ↦
      z i / (2 * s ^ 2) + -(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)))
    (A := 1 / (2 * (t₀ / 2) ^ 2) + 1 / (8 * (t₀ / 2) ^ 3) + (n : ℝ) / (4 * (t₀ / 2) ^ 2)) (m := 3)
    ?_ (fun s hs z ↦ abs_poly_heatKernelDxt_le i ht1 hs.1 z)
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ q.2 i / (2 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ -(q.2 i) / (2 * q.1))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ (mul_pos two_pos hq.1).ne'
  have h3 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖q.2‖ ^ 2 / (4 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h4 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) / (2 * q.1))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ (mul_pos two_pos hq.1).ne'
  exact h1.add (h2.mul (h3.sub h4))

theorem continuousAt_heatConvDtt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasLinearGrowth f) (x₀ : EuclideanSpace ℝ (Fin n)) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ heatConvDtt n f p.1 p.2) (x₀, t₀) := by
  have ht1 : 0 < t₀ / 2 := by positivity
  refine continuousAt_heatPolyConv hf x₀ ht₀
    (P := fun s z ↦ -(‖z‖ ^ 2) / (2 * s ^ 3) + (n : ℝ) / (2 * s ^ 2) +
      (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)) ^ 2)
    (A := 1 / (2 * (t₀ / 2) ^ 3) + (n : ℝ) / (2 * (t₀ / 2) ^ 2) +
      1 / (8 * (t₀ / 2) ^ 4) + (n : ℝ) ^ 2 / (2 * (t₀ / 2) ^ 2)) (m := 4)
    ?_ (fun s hs z ↦ abs_poly_heatKernelDtt_le (n := n) ht1 hs.1 z)
  have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ -(‖q.2‖ ^ 2) / (2 * q.1 ^ 3))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h2 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) / (2 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h3 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ ‖q.2‖ ^ 2 / (4 * q.1 ^ 2))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq ↦ by
      have : 0 < q.1 := hq.1; positivity
  have h4 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin n) ↦ (n : ℝ) / (2 * q.1))
      (Ioi 0 ×ˢ univ) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun q hq ↦ (mul_pos two_pos hq.1).ne'
  exact (h1.add h2).add ((h3.sub h4).pow 2)

/-- Uniform Gaussian decay bound on `[t₁, t₂]` for any polynomial-heat convolution of a
function with Gaussian decay. -/
theorem gaussian_bound_heatPolyConv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {P : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {t₁ t₂ A : ℝ} {m : ℕ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    (hP_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |P s z| ≤ A * (1 + ‖z‖ ^ m)) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ∀ s ∈ Icc t₁ t₂,
        |∫ y, P s (x - y) * heatKernel n s (x - y) * f y| ≤ M * Real.exp (-β * ‖x‖ ^ 2) := by
  rcases hf with ⟨_, C_f, b_f, hCf, hbf, hf_bd⟩
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ ht₁₂
  have hA : 0 ≤ A := by
    have h0 := hP_bd t₁ ⟨le_rfl, ht₁₂⟩ 0
    have hpos : (0 : ℝ) < 1 + ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ m := by positivity
    nlinarith [abs_nonneg (P t₁ 0)]
  set β : ℝ := min b_f (1 / (8 * t₂)) / 2
  have hβ : 0 < β := half_pos (lt_min hbf (by positivity))
  set I_m : ℝ := ∫ z : EuclideanSpace ℝ (Fin n),
    (1 + ‖z‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖z‖ ^ 2)
  have hIm_int : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (1 + ‖z‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖z‖ ^ 2)) := by
    have h0 := integrable_exp_neg_mul_norm_sq (n := n) (b := 1 / (8 * t₂)) (by positivity)
    have hm := integrable_norm_pow_mul_exp_neg_mul_sq (n := n) m (b := 1 / (8 * t₂)) (by positivity)
    convert h0.add hm using 1; ext z; simp only [Pi.add_apply]; ring
  have hIm_nn : 0 ≤ I_m := integral_nonneg fun z ↦ by positivity
  set M : ℝ := A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * I_m
  refine ⟨M, β, by positivity, hβ, fun x s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_of_lt_of_le ht₁ hs.1
  have hdom_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      (A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * Real.exp (-β * ‖x‖ ^ 2)) *
        ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖x - y‖ ^ 2))) :=
    (hIm_int.comp_sub_left x).const_mul _
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      ‖P s (x - y) * heatKernel n s (x - y) * f y‖ ≤
        (A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * Real.exp (-β * ‖x‖ ^ 2)) *
          ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖x - y‖ ^ 2)) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (heatKernel_pos hs_pos _)]
    simp only [heatKernel_def]
    have h1 := hP_bd s hs (x - y)
    have h2 : (√(4 * Real.pi * s))⁻¹ ^ n ≤ (√(4 * Real.pi * t₁))⁻¹ ^ n := by
      refine pow_le_pow_left₀ (by positivity) ?_ n
      exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos, hs.1]))
    have h3 := hf_bd y
    have hexp_split : Real.exp (-(‖x - y‖ ^ 2) / (4 * s)) * Real.exp (-b_f * ‖y‖ ^ 2) ≤
        Real.exp (-β * ‖x‖ ^ 2) * Real.exp (-(1 / (8 * t₂)) * ‖x - y‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        have h : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          have : x = (x - y) + y := by abel
          calc ‖x‖ = ‖(x - y) + y‖ := congrArg norm this
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        nlinarith [sq_nonneg (‖x - y‖ - ‖y‖), norm_nonneg x]
      have hβ1 : 2 * β ≤ b_f := by dsimp only [β]; linarith [min_le_left b_f (1 / (8 * t₂))]
      have hβ2 : 2 * β ≤ 1 / (8 * t₂) := by
        dsimp only [β]; linarith [min_le_right b_f (1 / (8 * t₂))]
      have hs_div : ‖x - y‖ ^ 2 / (4 * t₂) ≤ ‖x - y‖ ^ 2 / (4 * s) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
      have hrew1 : -(‖x - y‖ ^ 2) / (4 * s) = -(‖x - y‖ ^ 2 / (4 * s)) := by ring
      have hrew2 : ‖x - y‖ ^ 2 / (4 * t₂) = (1 / (8 * t₂)) * ‖x - y‖ ^ 2 +
          (1 / (8 * t₂)) * ‖x - y‖ ^ 2 := by ring
      nlinarith [sq_nonneg ‖x - y‖, sq_nonneg ‖y‖]
    calc |P s (x - y)| * ((√(4 * Real.pi * s))⁻¹ ^ n * Real.exp (-(‖x - y‖ ^ 2) / (4 * s))) *
          |f y|
        ≤ (A * (1 + ‖x - y‖ ^ m)) *
          ((√(4 * Real.pi * t₁))⁻¹ ^ n * Real.exp (-(‖x - y‖ ^ 2) / (4 * s))) *
          (C_f * Real.exp (-b_f * ‖y‖ ^ 2)) := by gcongr
      _ = A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * (1 + ‖x - y‖ ^ m) *
          (Real.exp (-(‖x - y‖ ^ 2) / (4 * s)) * Real.exp (-b_f * ‖y‖ ^ 2)) := by ring
      _ ≤ A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * (1 + ‖x - y‖ ^ m) *
          (Real.exp (-β * ‖x‖ ^ 2) * Real.exp (-(1 / (8 * t₂)) * ‖x - y‖ ^ 2)) := by gcongr
      _ = _ := by ring
  calc |∫ y, P s (x - y) * heatKernel n s (x - y) * f y|
      = ‖∫ y, P s (x - y) * heatKernel n s (x - y) * f y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, (A * (√(4 * Real.pi * t₁))⁻¹ ^ n * C_f * Real.exp (-β * ‖x‖ ^ 2)) *
          ((1 + ‖x - y‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖x - y‖ ^ 2)) :=
        norm_integral_le_of_norm_le hdom_int (Filter.Eventually.of_forall hpt)
    _ = M * Real.exp (-β * ‖x‖ ^ 2) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            (1 + ‖z‖ ^ m) * Real.exp (-(1 / (8 * t₂)) * ‖z‖ ^ 2)) volume x]
        dsimp only [M, I_m]; ring

theorem gaussian_bound_heatConv {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ s ∈ Icc t₁ t₂, |heatConv n f x s| ≤ M * Real.exp (-β * ‖x‖ ^ 2) := by
  simpa [heatConv] using gaussian_bound_heatPolyConv hf (P := fun _ _ ↦ (1 : ℝ)) (A := 1) (m := 0)
    ht₁ ht₁₂ (fun _ _ _ ↦ by norm_num)

theorem gaussian_bound_heatConvDx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (i : Fin n) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ s ∈ Icc t₁ t₂, |heatConvDx n f i x s| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
  gaussian_bound_heatPolyConv hf (P := fun s z ↦ -(z i) / (2 * s))
    (A := 1 / (2 * t₁)) (m := 1) ht₁ ht₁₂ (fun _ hs z ↦ abs_poly_heatKernelDx_le i ht₁ hs.1 z)

theorem gaussian_bound_heatConvDxx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (i j : Fin n) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ s ∈ Icc t₁ t₂, |heatConvDxx n f i j x s| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
  gaussian_bound_heatPolyConv hf
    (P := fun s z ↦ z i * z j / (4 * s ^ 2) - if i = j then 1 / (2 * s) else 0)
    (A := 1 / (4 * t₁ ^ 2) + 1 / (2 * t₁)) (m := 2) ht₁ ht₁₂
    (fun _ hs z ↦ abs_poly_heatKernelDxx_le i j ht₁ hs.1 z)

theorem gaussian_bound_heatConvDt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ s ∈ Icc t₁ t₂, |heatConvDt n f x s| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
  gaussian_bound_heatPolyConv hf (P := fun s z ↦ ‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s))
    (A := 1 / (4 * t₁ ^ 2) + (n : ℝ) / (2 * t₁)) (m := 2) ht₁ ht₁₂
    (fun _ hs z ↦ abs_poly_heatKernelDt_le (n := n) ht₁ hs.1 z)

theorem gaussian_bound_heatConvDxt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (i : Fin n) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∃ M β : ℝ, 0 ≤ M ∧ 0 < β ∧
      ∀ x, ∀ s ∈ Icc t₁ t₂, |heatConvDxt n f i x s| ≤ M * Real.exp (-β * ‖x‖ ^ 2) :=
  gaussian_bound_heatPolyConv hf
    (P := fun s z ↦
      z i / (2 * s ^ 2) + -(z i) / (2 * s) * (‖z‖ ^ 2 / (4 * s ^ 2) - (n : ℝ) / (2 * s)))
    (A := 1 / (2 * t₁ ^ 2) + 1 / (8 * t₁ ^ 3) + (n : ℝ) / (4 * t₁ ^ 2)) (m := 3) ht₁ ht₁₂
    (fun _ hs z ↦ abs_poly_heatKernelDxt_le i ht₁ hs.1 z)

theorem hasGaussianDecay_heatConvDx {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) (i : Fin n) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasGaussianDecay (fun x ↦ heatConvDx n f i x t₀) := by
  obtain ⟨M, β, hM, hβ, hbd⟩ := gaussian_bound_heatConvDx hf i ht₀ le_rfl
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, M, β, hM, hβ,
    fun x ↦ hbd x t₀ ⟨le_rfl, le_rfl⟩⟩
  exact (continuousAt_heatConvDx hf.hasLinearGrowth i x ht₀).comp
    (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t₀))
    (continuous_id.prodMk continuous_const).continuousAt

theorem hasGaussianDecay_heatConvDt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasGaussianDecay f) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasGaussianDecay (fun x ↦ heatConvDt n f x t₀) := by
  obtain ⟨M, β, hM, hβ, hbd⟩ := gaussian_bound_heatConvDt hf ht₀ le_rfl
  refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, M, β, hM, hβ,
    fun x ↦ hbd x t₀ ⟨le_rfl, le_rfl⟩⟩
  exact (continuousAt_heatConvDt hf.hasLinearGrowth x ht₀).comp
    (f := fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t₀))
    (continuous_id.prodMk continuous_const).continuousAt

end ContinuityAndDecay

end MeasureTheory
